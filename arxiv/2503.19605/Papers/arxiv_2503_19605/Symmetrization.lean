module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19605.Defs

/-!
# Symmetrization and Expected Uniform Deviation Bounds

Develops coordinate independence on `n`-fold product probability spaces, the Rademacher
symmetrization identity on `(Fin n → Ω) × (Fin n → Ω)`, the expected supremum bound via ghost
samples, and the normalized expected uniform deviation inequality $\mathbb{E}[\mathrm{UD}_n] \le
2\mathfrak{R}_n$.

## Main declarations

- `Papers.«arxiv-2503.19605».iIndepFun_eval_comp_pi`: mutual independence of coordinate
  evaluations `fun ω : Fin n → Ω ↦ X (ω k)` under `Measure.pi (fun _ : Fin n ↦ μ)`.
- `Papers.«arxiv-2503.19605».abs_symmetrization_equation`: integral symmetrization identity
  equating the expected supremum of two-sample differences to the Rademacher-sign-averaged
  expected supremum over `(Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)`.
- `Papers.«arxiv-2503.19605».expectation_le_rademacher`: expected unnormalized uniform deviation
  bound `≤ (2 * (n : ℝ)) * rademacherComplexity n f μ X`.
- `Papers.«arxiv-2503.19605».uniform_deviation_expectation_le_two_smul_rademacher_complexity`:
  normalized expected uniform deviation bound `≤ 2 * rademacherComplexity n f μ X` for `0 < n`.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Sections 4 and 7):
- `iIndepFun_eval_comp_pi` (Section 7)
- `abs_symmetrization_equation` (Section 4)
- `expectation_le_rademacher` (Section 4)
- `uniform_deviation_expectation_le_two_smul_rademacher_complexity` (Section 4)
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2503_19605

/-! ### 1. Coordinate Independence on Product Probability Spaces -/

/-- Coordinate evaluations `fun ω : Fin n → Ω ↦ X (ω k)` of a measurable random variable `X : Ω → α`
are mutually independent under the `n`-fold product probability measure
`Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem iIndepFun_eval_comp_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X) (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun k (ω : Fin n → Ω) ↦ X (ω k))
      (Measure.pi fun _ : Fin n ↦ μ) :=
  ProbabilityTheory.iIndepFun_pi (fun _ : Fin n ↦ hX.aemeasurable)

/-- Distinct coordinate evaluations `X (ω k₁)` and `X (ω k₂)` (`k₁ ≠ k₂`) are independent under
the `n`-fold product probability measure `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem indepFun_eval_comp_pi_of_ne {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    ProbabilityTheory.IndepFun (fun ω : Fin n → Ω ↦ X (ω k₁)) (fun ω : Fin n → Ω ↦ X (ω k₂))
      (Measure.pi fun _ : Fin n ↦ μ) :=
  (iIndepFun_eval_comp_pi μ hX n).indepFun hne

/-- Each coordinate evaluation `fun ω : Fin n → Ω ↦ X (ω k)` under `Measure.pi (fun _ ↦ μ)` has
the same distribution as `X` under `μ`. -/
theorem identDistrib_eval_comp_pi {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {n : ℕ} (k : Fin n) :
    ProbabilityTheory.IdentDistrib (fun ω : Fin n → Ω ↦ X (ω k)) X
      (Measure.pi fun _ : Fin n ↦ μ) μ where
  aemeasurable_fst := (hX.comp (measurable_pi_apply k)).aemeasurable
  aemeasurable_snd := hX.aemeasurable
  map_eq := by
    change Measure.map (X ∘ Function.eval k) (Measure.pi fun _ : Fin n ↦ μ) = Measure.map X μ
    rw [← Measure.map_map hX (measurable_pi_apply k),
      (measurePreserving_eval (fun _ : Fin n ↦ μ) k).map_eq]

/-! ### 2. Coordinate-Swap Involutions and Integral Symmetrization Identity -/

/-- Coordinatewise sample swap on `(Fin n → Ω) × (Fin n → Ω)` indexed by `σ : Signs n`: at each
coordinate `k`, entries are preserved when `(σ k : ℤ) = 1` and swapped when `(σ k : ℤ) = -1`. -/
private def signSwap {Ω : Type*} {n : ℕ} (σ : Signs n)
    (p : (Fin n → Ω) × (Fin n → Ω)) : (Fin n → Ω) × (Fin n → Ω) :=
  (fun k ↦ if (σ k : ℤ) = 1 then p.1 k else p.2 k,
   fun k ↦ if (σ k : ℤ) = 1 then p.2 k else p.1 k)

/-- `signSwap σ` preserves the product measure
`(Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)`. -/
private lemma signSwap_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (σ : Signs n) :
    MeasurePreserving (signSwap (Ω := Ω) σ)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin n)
  let step (k : Fin n) : Ω × Ω → Ω × Ω := if (σ k : ℤ) = 1 then id else Prod.swap
  have hstep : ∀ k : Fin n, MeasurePreserving (step k) (μ.prod μ) (μ.prod μ) := fun k ↦ by
    by_cases hk : (σ k : ℤ) = 1
    · simp [step, hk, MeasurePreserving.id]
    · simp [step, hk, Measure.measurePreserving_swap]
  have hpi :
      MeasurePreserving (fun z : Fin n → Ω × Ω ↦ fun k ↦ step k (z k))
        (Measure.pi fun _ : Fin n ↦ μ.prod μ) (Measure.pi fun _ : Fin n ↦ μ.prod μ) :=
    measurePreserving_pi _ _ hstep
  have he := measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n) (fun _ ↦ μ) (fun _ ↦ μ)
  have hcomp :
      (e ∘ (fun z : Fin n → Ω × Ω ↦ fun k ↦ step k (z k)) ∘ e.symm) = signSwap (Ω := Ω) σ := by
    ext p k <;> by_cases hk : (σ k : ℤ) = 1 <;>
      simp [e, step, signSwap, hk, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← hcomp]
  exact he.comp (hpi.comp he.symm)

/-- Swapping coordinates according to `σ` multiplies the `k`-th sample difference by
`((σ k : ℤ) : ℝ)`. -/
private lemma sub_signSwap_eq {α Ω : Type*} {n : ℕ} (σ : Signs n)
    (f : α → ℝ) (X : Ω → α) (p : (Fin n → Ω) × (Fin n → Ω)) (k : Fin n) :
    f (X ((signSwap σ p).1 k)) - f (X ((signSwap σ p).2 k)) =
      ((σ k : ℤ) : ℝ) * (f (X (p.1 k)) - f (X (p.2 k))) := by
  rcases sign_val_eq_neg_one_or_one σ k with h | h
  · have h1 : (σ k : ℤ) ≠ 1 := by
      intro hEq
      have : ((σ k : ℤ) : ℝ) = 1 := by exact_mod_cast hEq
      linarith
    simp only [signSwap, h1, ↓reduceIte, h]
    ring
  · have h1 : (σ k : ℤ) = 1 := by exact_mod_cast h
    simp only [signSwap, h1, ↓reduceIte, Int.cast_one, one_mul]

/-- Uniform bound on the absolute difference of two `n`-sample sums when `|f i z| ≤ b`. -/
private lemma abs_sum_sub_le {ι α Ω : Type*} {n : ℕ} {f : ι → α → ℝ} {X : Ω → α}
    {b : ℝ} (hf' : ∀ i z, |f i z| ≤ b)
    (p : (Fin n → Ω) × (Fin n → Ω)) (i : ι) :
    |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))| ≤ (n : ℝ) * (2 * b) := by
  calc
    |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))|
      ≤ ∑ k : Fin n, |f i (X (p.1 k)) - f i (X (p.2 k))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (2 * b) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          linarith [abs_sub (f i (X (p.1 k))) (f i (X (p.2 k))),
            hf' i (X (p.1 k)), hf' i (X (p.2 k))]
    _ = (n : ℝ) * (2 * b) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Measurability of the symmetrized supremum over a countable family `{f i ∘ X}`. -/
private lemma measurable_iSup_abs_sum_sub {ι α Ω : Type*} [MeasurableSpace Ω] [Countable ι]
    {n : ℕ} {f : ι → α → ℝ} {X : Ω → α} (hf : ∀ i, Measurable (f i ∘ X)) :
    Measurable fun p : (Fin n → Ω) × (Fin n → Ω) ↦
      ⨆ i, |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))| := by
  refine Measurable.iSup fun i ↦ ?_
  have hsum : Measurable fun p : (Fin n → Ω) × (Fin n → Ω) ↦
      ∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k))) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have h1 : Measurable fun p : (Fin n → Ω) × (Fin n → Ω) ↦ f i (X (p.1 k)) :=
      (hf i).comp ((measurable_pi_apply k).comp measurable_fst)
    have h2 : Measurable fun p : (Fin n → Ω) × (Fin n → Ω) ↦ f i (X (p.2 k)) :=
      (hf i).comp ((measurable_pi_apply k).comp measurable_snd)
    exact h1.sub h2
  exact hsum.norm

/-- Integrability of the two-sample supremum difference under `(μn).prod (μn)`. -/
private lemma integrable_iSup_abs_sum_sub {ι α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] [Countable ι]
    {n : ℕ} {f : ι → α → ℝ} {X : Ω → α} (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b) :
    Integrable
      (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
        ⨆ i, |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))|)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  refine Integrable.of_bound (measurable_iSup_abs_sum_sub hf).aestronglyMeasurable
    ((n : ℝ) * (2 * b)) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg]
  · exact Real.iSup_le (fun i ↦ abs_sum_sub_le hf' p i) (by positivity)
  · exact le_ciSup_of_le
      ⟨(n : ℝ) * (2 * b), forall_mem_range.mpr fun i ↦ abs_sum_sub_le hf' p i⟩
      (Classical.arbitrary ι) (abs_nonneg _)

/-- Averaging `G₀ ∘ T c` over a finite nonempty family of `ν`-measure-preserving maps `T c`
reproduces `∫ p, G₀ p ∂ν`. -/
private lemma integral_avg_measurePreserving {β γ : Type*} [MeasurableSpace β]
    [Fintype γ] [Nonempty γ] (ν : Measure β) (T : γ → β → β)
    (hT : ∀ c : γ, MeasurePreserving (T c) ν ν)
    {G₀ : β → ℝ} (hG₀ : Integrable G₀ ν) :
    ∫ p, G₀ p ∂ν =
      ∫ p, (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, G₀ (T c p) ∂ν := by
  have hcard_ne : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint : ∀ c : γ, Integrable (fun p ↦ G₀ (T c p)) ν := fun c ↦
    (hT c).integrable_comp_of_integrable hG₀
  have heq : ∀ c : γ, ∫ p, G₀ (T c p) ∂ν = ∫ p, G₀ p ∂ν := fun c ↦ by
    conv_rhs => rw [← (hT c).map_eq]
    exact (integral_map (hT c).measurable.aemeasurable
      ((hT c).map_eq.symm ▸ hG₀.aestronglyMeasurable)).symm
  calc
    ∫ p, G₀ p ∂ν
      = (Fintype.card γ : ℝ)⁻¹ * ((Fintype.card γ : ℝ) * ∫ p, G₀ p ∂ν) := by
          rw [inv_mul_cancel_left₀ hcard_ne]
    _ = (Fintype.card γ : ℝ)⁻¹ * ∑ _c : γ, ∫ p, G₀ p ∂ν := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, ∫ p, G₀ (T c p) ∂ν := by
          congr 1
          exact Finset.sum_congr rfl fun c _ ↦ (heq c).symm
    _ = (Fintype.card γ : ℝ)⁻¹ * ∫ p, ∑ c : γ, G₀ (T c p) ∂ν := by
          rw [integral_finsetSum Finset.univ fun c _ ↦ hint c]
    _ = ∫ p, (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, G₀ (T c p) ∂ν := by
          rw [integral_const_mul]

/-- **Integral Symmetrization Identity**: the expected supremum of differences between two
independent `n`-samples equals the Rademacher-averaged expected supremum of signed differences. -/
theorem abs_symmetrization_equation {ι α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] [Countable ι]
    (n : ℕ) (f : ι → α → ℝ) (X : Ω → α) (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b) :
    ∫ p : (Fin n → Ω) × (Fin n → Ω),
      ⨆ i, |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))|
      ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) =
    ∫ p : (Fin n → Ω) × (Fin n → Ω),
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))|
      ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let _ : Nonempty (Signs n) := ⟨fun _ ↦ ⟨1, by simp⟩⟩
  rw [integral_avg_measurePreserving
    ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
    (signSwap (Ω := Ω)) (signSwap_measurePreserving μ)
    (integrable_iSup_abs_sum_sub μ hf hb hf')]
  congr 1
  ext p
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  ext i
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ sub_signSwap_eq σ (f i) X p k

/-! ### 3. Ghost-Sample Desymmetrization and Expected Supremum Bound -/

/-- Integrability of `fun ω ↦ f i (X ω)` under `μ` when `f i ∘ X` is measurable and bounded. -/
private lemma integrable_comp_of_bdd {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : α → ℝ} {X : Ω → α}
    (hg : Measurable (g ∘ X)) {b : ℝ} (hg' : ∀ z, |g z| ≤ b) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  refine Integrable.of_bound hg.aestronglyMeasurable b (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hg' (X ω)

/-- Expected empirical sum `∑ k : Fin n, g (X (ω' k))` under `Measure.pi (fun _ : Fin n ↦ μ)`
equals `(n : ℝ) * ∫ ω', g (X ω') ∂μ`. -/
private lemma integral_pi_sum_eq_natCast_mul {α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {g : α → ℝ} {X : Ω → α}
    (hg : Measurable (g ∘ X)) {b : ℝ} (hg' : ∀ z, |g z| ≤ b) :
    ∫ ω' : Fin n → Ω, ∑ k : Fin n, g (X (ω' k)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (n : ℝ) * ∫ ω', g (X ω') ∂μ := by
  set μn := Measure.pi fun _ : Fin n ↦ μ
  have hint_k : ∀ k : Fin n, Integrable (fun ω' : Fin n → Ω ↦ g (X (ω' k))) μn := fun k ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μ) k).integrable_comp_of_integrable
      (integrable_comp_of_bdd hg hg')
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  have heach : ∀ k : Fin n,
      ∫ ω' : Fin n → Ω, g (X (ω' k)) ∂μn = ∫ ω', g (X ω') ∂μ := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) k
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (integrable_comp_of_bdd hg hg').aestronglyMeasurable).symm
  simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Ghost-sample bound: for any fixed sample `ω : Fin n → Ω`, the supremum deviation from the
population expectation is bounded by the expectation over a ghost sample `ω' : Fin n → Ω` of the
supremum two-sample difference. -/
private lemma iSup_abs_sum_sub_exp_le_integral {ι α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {f : ι → α → ℝ} {X : Ω → α}
    [Nonempty ι] [Countable ι] (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b) (ω : Fin n → Ω) :
    (⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|) ≤
      ∫ ω' : Fin n → Ω,
        (⨆ j, |∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k)))|)
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  set μn := Measure.pi fun _ : Fin n ↦ μ
  have hrhs_meas :
      Measurable fun ω' : Fin n → Ω ↦
        ⨆ j, |∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k)))| := by
    refine Measurable.iSup fun j ↦ ?_
    have hsum : Measurable fun ω' : Fin n → Ω ↦
        ∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k))) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.sub ((hf j).comp (measurable_pi_apply k))
    exact hsum.norm
  have hrhs_int :
      Integrable
        (fun ω' : Fin n → Ω ↦ ⨆ j, |∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k)))|) μn := by
    refine Integrable.of_bound hrhs_meas.aestronglyMeasurable ((n : ℝ) * (2 * b))
      (ae_of_all _ fun ω' ↦ ?_)
    rw [Real.norm_of_nonneg]
    · exact Real.iSup_le (fun j ↦ abs_sum_sub_le hf' (ω, ω') j) (by positivity)
    · exact le_ciSup_of_le
        ⟨(n : ℝ) * (2 * b), forall_mem_range.mpr fun j ↦ abs_sum_sub_le hf' (ω, ω') j⟩
        (Classical.arbitrary ι) (abs_nonneg _)
  refine Real.iSup_le (fun i ↦ ?_) (integral_nonneg fun ω' ↦ le_ciSup_of_le
    ⟨(n : ℝ) * (2 * b), forall_mem_range.mpr fun j ↦ abs_sum_sub_le hf' (ω, ω') j⟩
    (Classical.arbitrary ι) (abs_nonneg _))
  have hint_g : Integrable (fun ω' : Fin n → Ω ↦ ∑ k : Fin n, f i (X (ω' k))) μn :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) k).integrable_comp_of_integrable
        (integrable_comp_of_bdd (hf i) (hf' i))
  have hint_diff :
      Integrable (fun ω' : Fin n → Ω ↦ ∑ k : Fin n, (f i (X (ω k)) - f i (X (ω' k)))) μn := by
    have heq :
        (fun ω' : Fin n → Ω ↦ ∑ k : Fin n, (f i (X (ω k)) - f i (X (ω' k)))) =
          fun ω' : Fin n → Ω ↦ (∑ k : Fin n, f i (X (ω k))) - ∑ k : Fin n, f i (X (ω' k)) := by
      ext ω'
      rw [Finset.sum_sub_distrib]
    rw [heq]
    exact (integrable_const _).sub hint_g
  have hrepr :
      ∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ =
        ∫ ω' : Fin n → Ω, ∑ k : Fin n, (f i (X (ω k)) - f i (X (ω' k))) ∂μn := by
    simp_rw [Finset.sum_sub_distrib]
    rw [integral_sub (integrable_const _) hint_g, integral_const,
      integral_pi_sum_eq_natCast_mul (hf i) (hf' i)]
    simp
  calc
    |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|
      = |∫ ω' : Fin n → Ω, ∑ k : Fin n, (f i (X (ω k)) - f i (X (ω' k))) ∂μn| := by
          rw [hrepr]
    _ ≤ ∫ ω' : Fin n → Ω, |∑ k : Fin n, (f i (X (ω k)) - f i (X (ω' k)))| ∂μn :=
          abs_integral_le_integral_abs
    _ ≤ ∫ ω' : Fin n → Ω, (⨆ j, |∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k)))|) ∂μn := by
          refine integral_mono hint_diff.abs hrhs_int fun ω' ↦ ?_
          exact le_ciSup
            ⟨(n : ℝ) * (2 * b), forall_mem_range.mpr fun j ↦ abs_sum_sub_le hf' (ω, ω') j⟩ i

/-- Scaling relation between `(n : ℝ) * empiricalRademacherComplexity n f (X ∘ ω)` and the
unnormalized Rademacher-averaged supremum. -/
private lemma natCast_mul_empiricalRademacherComplexity_eq {ι α Ω : Type*} [Nonempty ι]
    (n : ℕ) (f : ι → α → ℝ) (X : Ω → α) (ω : Fin n → Ω) :
    (n : ℝ) * empiricalRademacherComplexity n f (X ∘ ω) =
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (ω k))| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalRademacherComplexity_def]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalRademacherComplexity_def]
  have hmul_sum :
      (n : ℝ) * ((Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n, ⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i ((X ∘ ω) k)|) =
        (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n,
            (n : ℝ) * (⨆ i, |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (ω k))|) := by
    rw [mul_left_comm, Finset.mul_sum]
    rfl
  rw [hmul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Real.mul_iSup_of_nonneg hnR.le
    (fun i ↦ |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (ω k))|)]
  congr 1
  ext i
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le), ← mul_assoc,
    mul_inv_cancel₀ hnR.ne', one_mul]

/-- Integrability of `fun ω ↦ empiricalRademacherComplexity n f (X ∘ ω)` under `μn`. -/
private lemma integrable_empiricalRademacherComplexity_comp {ι α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι]
    {n : ℕ} {f : ι → α → ℝ} {X : Ω → α} (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i z, |f i z| ≤ b) :
    Integrable (fun ω : Fin n → Ω ↦ empiricalRademacherComplexity n f (X ∘ ω))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  have hmeas : Measurable fun ω : Fin n → Ω ↦ empiricalRademacherComplexity n f (X ∘ ω) := by
    simp_rw [empiricalRademacherComplexity_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_)
    refine Measurable.iSup fun i ↦ ?_
    have hinner : Measurable fun ω : Fin n → Ω ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i ((X ∘ ω) k) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((hf i).comp (measurable_pi_apply k)))
    exact hinner.norm
  refine Integrable.of_bound hmeas.aestronglyMeasurable b (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg
    (empiricalRademacherComplexity_nonneg hb (S := X ∘ ω) fun i k ↦ hf' i (X (ω k)))]
  exact empiricalRademacherComplexity_le_of_bdd hb (S := X ∘ ω) fun i k ↦ hf' i (X (ω k))

/-- **Expected Supremum Bound (Wainwright-style ULLN in expectation)**: the expected unnormalized
uniform deviation over an i.i.d. sample of size `n` is at most `(2 * n) * rademacherComplexity`. -/
theorem expectation_le_rademacher {ι α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {f : ι → α → ℝ} {X : Ω → α}
    [Nonempty ι] [Countable ι] (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ (i : ι) (z : α), |f i z| ≤ b) :
    ∫ ω : Fin n → Ω,
      ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|
      ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      (2 * (n : ℝ)) * rademacherComplexity n f μ X := by
  set μn := Measure.pi fun _ : Fin n ↦ μ
  set ν := μn.prod μn
  have hlhs_meas :
      Measurable fun ω : Fin n → Ω ↦
        ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| := by
    refine Measurable.iSup fun i ↦ ?_
    have hdiff : Measurable fun ω : Fin n → Ω ↦
        (∑ k : Fin n, f i (X (ω k))) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (hf i).comp (measurable_pi_apply k)).sub measurable_const
    exact hdiff.norm
  have hlhs_int :
      Integrable
        (fun ω : Fin n → Ω ↦
          ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|) μn := by
    refine Integrable.of_bound hlhs_meas.aestronglyMeasurable ((n : ℝ) * (2 * b))
      (ae_of_all _ fun ω ↦ ?_)
    have hbdd_i : ∀ i : ι,
        |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| ≤ (n : ℝ) * (2 * b) := by
      intro i
      have hint_i := integrable_comp_of_bdd (μ := μ) (hf i) (hf' i)
      have habs_int : |∫ ω', f i (X ω') ∂μ| ≤ b := by
        calc
          |∫ ω', f i (X ω') ∂μ| ≤ ∫ ω', |f i (X ω')| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _ω' : Ω, b ∂μ :=
              integral_mono hint_i.abs (integrable_const (μ := μ) b) fun ω' ↦ hf' i (X ω')
          _ = b := by rw [integral_const (μ := μ) b]; simp
      calc
        |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|
          ≤ |∑ k : Fin n, f i (X (ω k))| + |(n : ℝ) * ∫ ω', f i (X ω') ∂μ| := abs_sub _ _
        _ ≤ (∑ k : Fin n, |f i (X (ω k))|) + (n : ℝ) * |∫ ω', f i (X ω') ∂μ| := by
              rw [abs_mul, Nat.abs_cast n]
              exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ _k : Fin n, b) + (n : ℝ) * b :=
              add_le_add (Finset.sum_le_sum fun k _ ↦ hf' i (X (ω k)))
                (mul_le_mul_of_nonneg_left habs_int (Nat.cast_nonneg n))
        _ = (n : ℝ) * (2 * b) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
    rw [Real.norm_of_nonneg]
    · exact Real.iSup_le hbdd_i (by positivity)
    · exact le_ciSup_of_le ⟨(n : ℝ) * (2 * b), forall_mem_range.mpr hbdd_i⟩
        (Classical.arbitrary ι) (abs_nonneg _)
  have hG₀_int := integrable_iSup_abs_sum_sub (n := n) μ hf hb hf'
  have hstep1 :
      (∫ ω : Fin n → Ω,
          ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| ∂μn) ≤
        ∫ p : (Fin n → Ω) × (Fin n → Ω),
          ⨆ i, |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))| ∂ν := by
    calc
      (∫ ω : Fin n → Ω,
          ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| ∂μn)
        ≤ ∫ ω : Fin n → Ω, ∫ ω' : Fin n → Ω,
            (⨆ j, |∑ k : Fin n, (f j (X (ω k)) - f j (X (ω' k)))|) ∂μn ∂μn :=
          integral_mono hlhs_int hG₀_int.integral_prod_left fun ω ↦
            iSup_abs_sum_sub_exp_le_integral hf hb hf' ω
      _ = ∫ p : (Fin n → Ω) × (Fin n → Ω),
            ⨆ i, |∑ k : Fin n, (f i (X (p.1 k)) - f i (X (p.2 k)))| ∂ν :=
          (integral_prod _ hG₀_int).symm
  have hstep2 := abs_symmetrization_equation μ n f X hf hb hf'
  have hrad_int := integrable_empiricalRademacherComplexity_comp (μ := μ) (n := n) hf hb hf'
  have hpt3 : ∀ p : (Fin n → Ω) × (Fin n → Ω),
      (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n, ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))| ≤
        (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.1) +
          (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.2) := by
    intro p
    rw [natCast_mul_empiricalRademacherComplexity_eq n f X p.1,
      natCast_mul_empiricalRademacherComplexity_eq n f X p.2, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hbdd1 : BddAbove (range fun i : ι ↦ |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.1 k))|) := by
      refine ⟨(n : ℝ) * b, forall_mem_range.mpr fun i ↦ ?_⟩
      calc
        |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.1 k))|
          ≤ ∑ k : Fin n, |((σ k : ℤ) : ℝ) * f i (X (p.1 k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, b := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              rcases sign_val_eq_neg_one_or_one σ k with h | h <;> simp [h, hf' i (X (p.1 k))]
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hbdd2 : BddAbove (range fun i : ι ↦ |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.2 k))|) := by
      refine ⟨(n : ℝ) * b, forall_mem_range.mpr fun i ↦ ?_⟩
      calc
        |∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.2 k))|
          ≤ ∑ k : Fin n, |((σ k : ℤ) : ℝ) * f i (X (p.2 k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, b := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              rcases sign_val_eq_neg_one_or_one σ k with h | h <;> simp [h, hf' i (X (p.2 k))]
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    refine Real.iSup_le (fun i ↦ ?_) (add_nonneg
      (le_ciSup_of_le hbdd1 (Classical.arbitrary ι) (abs_nonneg _))
      (le_ciSup_of_le hbdd2 (Classical.arbitrary ι) (abs_nonneg _)))
    have hsplit :
        (∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))) =
          (∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.1 k))) -
            (∑ k : Fin n, ((σ k : ℤ) : ℝ) * f i (X (p.2 k))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (le_ciSup hbdd1 i) (le_ciSup hbdd2 i))
  have hs_int :
      Integrable
        (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
          (Fintype.card (Signs n) : ℝ)⁻¹ *
            ∑ σ : Signs n,
              ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))|) ν := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun σ _ ↦ ?_) _
    have hmp := signSwap_measurePreserving μ σ
    have hcomp : Integrable (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
        ⨆ i, |∑ k : Fin n, (f i (X ((signSwap σ p).1 k)) - f i (X ((signSwap σ p).2 k)))|) ν :=
      hmp.integrable_comp_of_integrable hG₀_int
    refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
    refine iSup_congr fun i ↦ congrArg abs ?_
    exact Finset.sum_congr rfl fun k _ ↦ sub_signSwap_eq σ (f i) X p k
  have hrhs1_int :
      Integrable (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
        (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.1)) ν :=
    (hrad_int.const_mul (n : ℝ)).comp_fst μn
  have hrhs2_int :
      Integrable (fun p : (Fin n → Ω) × (Fin n → Ω) ↦
        (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.2)) ν :=
    (hrad_int.const_mul (n : ℝ)).comp_snd μn
  have hstep3 :
      (∫ p : (Fin n → Ω) × (Fin n → Ω),
          (Fintype.card (Signs n) : ℝ)⁻¹ *
            ∑ σ : Signs n,
              ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))| ∂ν) ≤
        (2 * (n : ℝ)) * rademacherComplexity n f μ X := by
    calc
      (∫ p, (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ : Signs n,
            ⨆ i, |∑ k : Fin n, ((σ k : ℤ) : ℝ) * (f i (X (p.1 k)) - f i (X (p.2 k)))| ∂ν)
        ≤ ∫ p, ((n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.1) +
            (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.2)) ∂ν :=
          integral_mono hs_int (hrhs1_int.add hrhs2_int) hpt3
      _ = (∫ p, (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.1) ∂ν) +
            (∫ p, (n : ℝ) * empiricalRademacherComplexity n f (X ∘ p.2) ∂ν) :=
          integral_add hrhs1_int hrhs2_int
      _ = (n : ℝ) * rademacherComplexity n f μ X + (n : ℝ) * rademacherComplexity n f μ X := by
          rw [integral_prod _ hrhs1_int, integral_prod_symm _ hrhs2_int]
          simp only [integral_const_mul, integral_const (μ := μn), probReal_univ, one_smul,
            rademacherComplexity_def]
          rfl
      _ = (2 * (n : ℝ)) * rademacherComplexity n f μ X := by ring
  exact hstep1.trans (hstep2.symm ▸ hstep3)

/-! ### 4. Normalized Expected Uniform Deviation Bound -/

/-- For `0 < n`, `uniformDeviation n f μ X (X ∘ ω)` factors out `(n : ℝ)⁻¹` from the unnormalized
supremum deviation. -/
theorem uniformDeviation_eq_inv_mul_iSup {ι α Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (X : Ω → α) (ω : Fin n → Ω) :
    uniformDeviation n f μ X (X ∘ ω) =
      (n : ℝ)⁻¹ * ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [uniformDeviation_def]
  have hterm : ∀ i : ι,
      |(n : ℝ)⁻¹ * ∑ k : Fin n, f i ((X ∘ ω) k) - ∫ ω', f i (X ω') ∂μ| =
        (n : ℝ)⁻¹ * |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ| := fun i ↦ by
    have hfactor :
        (n : ℝ)⁻¹ * ∑ k : Fin n, f i ((X ∘ ω) k) - ∫ ω', f i (X ω') ∂μ =
          (n : ℝ)⁻¹ * (∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ) := by
      simp only [Function.comp_apply, mul_sub, inv_mul_cancel_left₀ hnR.ne']
    rw [hfactor, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
  simp_rw [hterm]
  rw [← Real.mul_iSup_of_nonneg (inv_nonneg.mpr hnR.le)
    (fun i ↦ |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|)]

/-- **Expected Generalization Gap Bound**: for `0 < n`, the expected uniform deviation over an
i.i.d. sample of size `n` is at most `2 * rademacherComplexity n f μ X`. -/
theorem uniform_deviation_expectation_le_two_smul_rademacher_complexity
    {ι α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : ι → α → ℝ) (X : Ω → α)
    [Nonempty ι] [Countable ι] (hf : ∀ i, Measurable (f i ∘ X))
    {b : ℝ} (hb : 0 ≤ b) (hf' : ∀ i x, |f i x| ≤ b) :
    ∫ ω : Fin n → Ω, uniformDeviation n f μ X (X ∘ ω) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      2 * rademacherComplexity n f μ X := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp_rw [uniformDeviation_eq_inv_mul_iSup hn f X]
  rw [integral_const_mul]
  calc
    (n : ℝ)⁻¹ *
        ∫ ω : Fin n → Ω,
          ⨆ i, |∑ k : Fin n, f i (X (ω k)) - (n : ℝ) * ∫ ω', f i (X ω') ∂μ|
          ∂(Measure.pi fun _ : Fin n ↦ μ)
      ≤ (n : ℝ)⁻¹ * ((2 * (n : ℝ)) * rademacherComplexity n f μ X) :=
        mul_le_mul_of_nonneg_left (expectation_le_rademacher hf hb hf')
          (inv_nonneg.mpr hnR.le)
    _ = 2 * rademacherComplexity n f μ X := by
        rw [← mul_assoc, mul_left_comm, inv_mul_cancel₀ hnR.ne', mul_one]

end Papers.arxiv_2503_19605
