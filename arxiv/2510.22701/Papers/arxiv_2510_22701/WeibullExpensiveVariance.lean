module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_22701.ExpConcentration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Sharp Variance Bounds for Expensive Matched Costs

Efron–Stein resampling variance bounds for the expensive individual Weibull$(d)$ matched edge
costs $\widetilde{Y}_{n-r+1}$ (Lemma 4.5) and sharp Minkowski variance bounds
for the expensive-edge cost $W_{n,3} = \sum_{k=m_n+1}^n \widetilde{Y}_k$ across the regimes
$1 < d < 2$, $d = 2$, and $d > 2$ (Lemma 4.4), proved under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.variance_weibullMatchedCost_le`: Lemma 4.5,
  $\mathrm{Var}(\widetilde{Y}_{n-r+1}) \le C r^{-1 - 2/d}$ for $d > 1$ and $1 \le r \le n/3$.
* `Papers.arxiv_2510_22701.variance_expensiveCost_le_const`,
  `Papers.arxiv_2510_22701.variance_expensiveCost_le_log_sq`,
  `Papers.arxiv_2510_22701.variance_expensiveCost_le_rpow`: Lemma 4.4 across
  the regimes $1 < d < 2$, $d = 2$, and $d > 2$.
* `Papers.arxiv_2510_22701.tendsto_variance_expensiveCost_div_log_zero`: vanishing scaled
  variance $\mathrm{Var}(W_{n,3}) / \log n \to 0$ when $d = 2$ and $(\log \kappa_n)^2 / \log n \to
  0$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
Section 4, Lemma 4.4 and Lemma 4.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Square-Integrability and Minkowski Variance Bound -/

private lemma memLp_two_weibullMatchedCost {d : ℝ} (hd : 0 < d) (n k : ℕ) :
    MemLp (weibullMatchedCost (n := n) d k) 2 (expResampleMeasure n) := by
  refine (memLp_two_iff_integrable_sq
    (measurable_weibullMatchedCost d k).aestronglyMeasurable).mpr ?_
  refine (integrable_weibullMatchedCost_rpow two_pos hd k).congr ?_
  filter_upwards with ω
  exact Real.rpow_natCast (weibullMatchedCost d k ω) 2

private lemma abs_covariance_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ Real.sqrt (Var[X; μ]) * Real.sqrt (Var[Y; μ]) := by
  by_cases hX0 : Var[X; μ] = 0
  · have hae : ∀ᵐ ω ∂μ, X ω = μ[X] := ae_eq_integral_of_variance_eq_zero hX hX0
    have hcov0 : cov[X, Y; μ] = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    simp [hcov0, hX0]
  · have hXpos : 0 < Var[X; μ] := (variance_nonneg X μ).lt_of_ne' hX0
    let a : ℝ := Var[X; μ]
    let b : ℝ := Var[Y; μ]
    let c : ℝ := cov[X, Y; μ]
    let t : ℝ := c / a
    have hXsub : MemLp (fun ω ↦ X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
    have hYsub : MemLp (fun ω ↦ Y ω - μ[Y]) 2 μ := hY.sub (memLp_const _)
    let f₁ : Ω → ℝ := fun ω ↦ t ^ 2 * (X ω - μ[X]) ^ 2
    let f₂ : Ω → ℝ := fun ω ↦ 2 * t * ((X ω - μ[X]) * (Y ω - μ[Y]))
    let f₃ : Ω → ℝ := fun ω ↦ (Y ω - μ[Y]) ^ 2
    have h1 : Integrable f₁ μ := hXsub.integrable_sq.const_mul _
    have h2 : Integrable f₂ μ := (hXsub.integrable_mul hYsub).const_mul _
    have h3 : Integrable f₃ μ := hYsub.integrable_sq
    have h0 : 0 ≤ ∫ ω, (t * (X ω - μ[X]) - (Y ω - μ[Y])) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (t * (X ω - μ[X]) - (Y ω - μ[Y])) ^ 2) =
        fun ω ↦ (f₁ ω - f₂ ω) + f₃ ω := funext fun _ ↦ by dsimp [f₁, f₂, f₃]; ring
    have hint_eq : ∫ ω, ((f₁ ω - f₂ ω) + f₃ ω) ∂μ = t ^ 2 * a - 2 * t * c + b := by
      have h12 : Integrable (fun ω ↦ f₁ ω - f₂ ω) μ := h1.sub h2
      rw [integral_add h12 h3, integral_sub h1 h2]
      simp only [f₁, f₂, f₃, integral_const_mul, ← variance_eq_integral hX.aemeasurable,
        ← variance_eq_integral hY.aemeasurable]
      change t ^ 2 * a - 2 * t * c + b = t ^ 2 * a - 2 * t * c + b
      rfl
    rw [hexp, hint_eq] at h0
    have hquad : t ^ 2 * a - 2 * t * c + b = b - c ^ 2 / a := by
      dsimp [t]; field_simp [hXpos.ne']; ring
    rw [hquad] at h0
    have hcsq : c ^ 2 ≤ a * b :=
      ((div_le_iff₀ hXpos).mp (sub_nonneg.mp h0)).trans_eq (mul_comm b a)
    calc |c| = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hcsq
      _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul hXpos.le b

private lemma variance_fun_sum_le_sq_sum_sqrt {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) {Z : ι → Ω → ℝ}
    (hZ : ∀ i ∈ s, MemLp (Z i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] ≤ (∑ i ∈ s, Real.sqrt (Var[Z i; μ])) ^ 2 := by
  rw [variance_fun_sum' hZ]
  calc ∑ i ∈ s, ∑ j ∈ s, cov[Z i, Z j; μ]
      ≤ ∑ i ∈ s, ∑ j ∈ s, Real.sqrt (Var[Z i; μ]) * Real.sqrt (Var[Z j; μ]) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul (hZ i hi) (hZ j hj))
    _ = (∑ i ∈ s, Real.sqrt (Var[Z i; μ])) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-! ### Prefix $\sigma$-Algebras and Efron–Stein Resampling Inequality -/

private abbrev prefixSigma (n k : ℕ) : MeasurableSpace (ExpResampleSample n) :=
  MeasurableSpace.comap (expPrefix (n := n) k) inferInstance

private lemma measurable_expPrefix_local {n : ℕ} (k : ℕ) :
    Measurable (expPrefix (n := n) k) := by
  refine Measurable.of_eval fun i : Fin n ↦ ?_
  by_cases hi : i.1 < k
  · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) =
        (fun x : ExpSample n ↦ x i) ∘ Prod.fst := by ext ω; simp [expPrefix_def, hi]
    rw [hfn]; exact (measurable_pi_apply i).comp measurable_fst
  · have hfn : (fun ω : ExpResampleSample n ↦ expPrefix k ω i) = fun _ ↦ 0 := by
      ext ω; simp [expPrefix_def, hi]
    rw [hfn]; exact measurable_const

private lemma prefixSigma_le (n k : ℕ) :
    prefixSigma n k ≤ (inferInstance : MeasurableSpace (ExpResampleSample n)) :=
  measurable_iff_comap_le.mp (measurable_expPrefix_local (n := n) k)

private lemma prefixSigma_mono {n j k : ℕ} (hjk : j ≤ k) :
    prefixSigma n j ≤ prefixSigma n k := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  let trunc : ExpSample n → ExpSample n := fun x i ↦ if i.1 < j then x i else 0
  have htrunc : Measurable trunc := Measurable.of_eval fun i : Fin n ↦ by
    by_cases hi : i.1 < j
    · have hfn : (fun x : ExpSample n ↦ trunc x i) = Function.eval i := by ext x; simp [trunc, hi]
      rw [hfn]; exact measurable_pi_apply i
    · have hfn : (fun x : ExpSample n ↦ trunc x i) = fun _ ↦ 0 := by ext x; simp [trunc, hi]
      rw [hfn]; exact measurable_const
  refine ⟨trunc ⁻¹' t, ht.preimage htrunc, ?_⟩
  ext ω; simp only [Set.mem_preimage]
  have heq : trunc (expPrefix k ω) = expPrefix j ω := by
    ext i
    by_cases hi : i.1 < j
    · have hik : i.1 < k := lt_of_lt_of_le hi hjk
      simp [trunc, expPrefix_def, hi, hik]
    · simp [trunc, expPrefix_def, hi]
  rw [heq]

private lemma prefixSigma_zero_eq_bot (n : ℕ) : prefixSigma n 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro s hs
  rcases hs with ⟨t, _, rfl⟩
  by_cases h0 : (0 : ExpSample n) ∈ t
  · have heq : (expPrefix (n := n) 0) ⁻¹' t = Set.univ := by ext ω; simp [h0]
    rw [heq]; exact @MeasurableSet.univ _ ⊥
  · have heq : (expPrefix (n := n) 0) ⁻¹' t = ∅ := by ext ω; simp [h0]
    rw [heq]; exact @MeasurableSet.empty _ ⊥

private lemma eq_of_stronglyMeasurable_comap {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] {φ : γ → α} {ψ : γ → β}
    (hψ : StronglyMeasurable[MeasurableSpace.comap φ inferInstance] ψ) {x y : γ}
    (hxy : φ x = φ y) : ψ x = ψ y := by
  let _ : MeasurableSpace γ := MeasurableSpace.comap φ inferInstance
  have hsf : ∀ s : SimpleFunc γ β, s x = s y := by
    intro s
    obtain ⟨t, _, ht⟩ := s.measurableSet_fiber' (s x)
    have hx : x ∈ φ ⁻¹' t := by rw [ht]; rfl
    have hy : y ∈ φ ⁻¹' t := by simpa only [Set.mem_preimage, hxy] using hx
    rw [ht] at hy
    exact hy.symm
  exact tendsto_nhds_unique (hψ.tendsto_approx x)
    ((hψ.tendsto_approx y).congr fun n ↦ (hsf (hψ.approx n)).symm)

private lemma stronglyMeasurable_prefixSigma_weibullMatchedCost {n m : ℕ} (d : ℝ) :
    StronglyMeasurable[prefixSigma n m] (weibullMatchedCost (n := n) d m) := by
  let g : ExpSample n → ℝ := fun x ↦
    (∑ i ∈ Finset.Icc 1 m, if hk : 1 ≤ i ∧ i ≤ n then x ⟨i - 1, by omega⟩ else 0) ^ (1 / d)
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun i _ ↦ by
      by_cases hk : 1 ≤ i ∧ i ≤ n
      · simpa [hk] using measurable_pi_apply (⟨i - 1, by omega⟩ : Fin n)
      · simp [hk]).pow_const (1 / d)
  have hcomp : weibullMatchedCost (n := n) d m = g ∘ expPrefix m := by
    funext ω
    simp only [g, Function.comp_apply, weibullMatchedCost_def, expMatchedCost_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    rw [expStep_def]
    by_cases hk : 1 ≤ i ∧ i ≤ n
    · have hlt : (⟨i - 1, by omega⟩ : Fin n).1 < m := by dsimp; omega
      simp [hk, expPrefix_def, hlt]
    · simp [hk]
  rw [hcomp]
  exact hg.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)

private lemma isProb_expIncrementMeasure (n : ℕ) :
    IsProbabilityMeasure (expIncrementMeasure n) := by
  rw [expIncrementMeasure_def]
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (((n : ℝ) - j.1) ^ 2)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr j.2; positivity)
  infer_instance

private noncomputable def resampleSplitSuccEquiv (m' : ℕ) (i₀ : Fin (m' + 1)) :
    ExpResampleSample (m' + 1) ≃ᵐ ℝ × (ExpSample m' × ExpSample (m' + 1)) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀).prodCongr
    (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc

private lemma resampleSplitSuccEquiv_apply {m' : ℕ} (i₀ : Fin (m' + 1))
    (ω : ExpResampleSample (m' + 1)) :
    resampleSplitSuccEquiv m' i₀ ω =
      (ω.1 i₀, (fun j : Fin m' ↦ ω.1 (i₀.succAbove j), ω.2)) := rfl

private lemma resampleSplitSuccEquiv_symm_eq {m' : ℕ} (i₀ : Fin (m' + 1)) (t : ℝ)
    (q : ExpSample m' × ExpSample (m' + 1)) :
    (resampleSplitSuccEquiv m' i₀).symm (t, q) = (i₀.insertNth t q.1, q.2) := rfl

private lemma measurePreserving_resampleSplitSuccEquiv (m' : ℕ) (i₀ : Fin (m' + 1)) :
    MeasurePreserving (resampleSplitSuccEquiv m' i₀) (expResampleMeasure (m' + 1))
      ((expMeasure (((m' + 1 : ℕ) - i₀.1 : ℝ) ^ 2)).prod
        ((Measure.pi fun j : Fin m' ↦
            expMeasure (((m' + 1 : ℕ) - (i₀.succAbove j).1 : ℝ) ^ 2)).prod
          (expIncrementMeasure (m' + 1)))) := by
  let μ₀ : Fin (m' + 1) → Measure ℝ := fun j ↦ expMeasure (((m' + 1 : ℕ) - j.1 : ℝ) ^ 2)
  have hprob : ∀ j : Fin (m' + 1), IsProbabilityMeasure (μ₀ j) := fun j ↦
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr j.2; positivity)
  have hprob_inc : IsProbabilityMeasure (expIncrementMeasure (m' + 1)) :=
    isProb_expIncrementMeasure (m' + 1)
  have h0 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀)
      (expIncrementMeasure (m' + 1))
      ((μ₀ i₀).prod (Measure.pi fun j : Fin m' ↦ μ₀ (i₀.succAbove j))) := by
    rw [expIncrementMeasure_def]
    exact measurePreserving_piFinSuccAbove μ₀ i₀
  have h1 : MeasurePreserving
      (Prod.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀)) id)
      (expResampleMeasure (m' + 1))
      (((μ₀ i₀).prod (Measure.pi fun j : Fin m' ↦ μ₀ (i₀.succAbove j))).prod
        (expIncrementMeasure (m' + 1))) := by
    rw [expResampleMeasure_def]
    exact h0.prod (MeasurePreserving.id (expIncrementMeasure (m' + 1)))
  have h2 : MeasurePreserving MeasurableEquiv.prodAssoc
      (((μ₀ i₀).prod (Measure.pi fun j : Fin m' ↦ μ₀ (i₀.succAbove j))).prod
        (expIncrementMeasure (m' + 1)))
      ((μ₀ i₀).prod ((Measure.pi fun j : Fin m' ↦ μ₀ (i₀.succAbove j)).prod
        (expIncrementMeasure (m' + 1)))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hfun : (⇑(resampleSplitSuccEquiv m' i₀) :
      ExpResampleSample (m' + 1) → ℝ × (ExpSample m' × ExpSample (m' + 1))) =
      ⇑MeasurableEquiv.prodAssoc ∘
        Prod.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀)) id := by
    funext ⟨x, y⟩; rfl
  rw [hfun]
  exact h2.comp h1

private lemma indepFun_coord_prod_succAbove {m' : ℕ} (i₀ : Fin (m' + 1)) :
    IndepFun (fun ω : ExpResampleSample (m' + 1) ↦ (ω.1 i₀, ω.2))
      (fun ω : ExpResampleSample (m' + 1) ↦ fun j : Fin m' ↦ ω.1 (i₀.succAbove j))
      (expResampleMeasure (m' + 1)) := by
  let μ₀ : Fin (m' + 1) → Measure ℝ := fun j ↦ expMeasure (((m' + 1 : ℕ) - j.1 : ℝ) ^ 2)
  have hprob : ∀ j : Fin (m' + 1), IsProbabilityMeasure (μ₀ j) := fun j ↦
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr j.2; positivity)
  have hprob_inc : IsProbabilityMeasure (expIncrementMeasure (m' + 1)) :=
    isProb_expIncrementMeasure (m' + 1)
  let ν₁ := (μ₀ i₀).prod (expIncrementMeasure (m' + 1))
  let ν₂ := Measure.pi fun j : Fin m' ↦ μ₀ (i₀.succAbove j)
  let e : ExpResampleSample (m' + 1) → (ℝ × ExpSample (m' + 1)) × ExpSample m' :=
    ⇑MeasurableEquiv.prodAssoc.symm ∘
      (Prod.map id Prod.swap ∘ ⇑(resampleSplitSuccEquiv m' i₀))
  have hmp : MeasurePreserving e (expResampleMeasure (m' + 1)) (ν₁.prod ν₂) := by
    have h2 : MeasurePreserving (Prod.map id (Prod.swap :
          ExpSample m' × ExpSample (m' + 1) → ExpSample (m' + 1) × ExpSample m'))
        ((μ₀ i₀).prod (ν₂.prod (expIncrementMeasure (m' + 1))))
        ((μ₀ i₀).prod ((expIncrementMeasure (m' + 1)).prod ν₂)) :=
      (MeasurePreserving.id _).prod MeasureTheory.Measure.measurePreserving_swap
    have h3 : MeasurePreserving MeasurableEquiv.prodAssoc.symm
        ((μ₀ i₀).prod ((expIncrementMeasure (m' + 1)).prod ν₂)) (ν₁.prod ν₂) :=
      MeasurePreserving.symm MeasurableEquiv.prodAssoc
        ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    exact h3.comp (h2.comp (measurePreserving_resampleSplitSuccEquiv m' i₀))
  have hind : IndepFun
      (Prod.fst : (ℝ × ExpSample (m' + 1)) × ExpSample m' → ℝ × ExpSample (m' + 1))
      Prod.snd (ν₁.prod ν₂) :=
    indepFun_prod measurable_id measurable_id
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hs' : MeasurableSet
      ((Prod.fst : (ℝ × ExpSample (m' + 1)) × ExpSample m' → ℝ × ExpSample (m' + 1)) ⁻¹' s) :=
    hs.preimage measurable_fst
  have ht' : MeasurableSet
      ((Prod.snd : (ℝ × ExpSample (m' + 1)) × ExpSample m' → ExpSample m') ⁻¹' t) :=
    ht.preimage measurable_snd
  have hpre1 : (fun ω : ExpResampleSample (m' + 1) ↦ (ω.1 i₀, ω.2)) ⁻¹' s =
      e ⁻¹' (Prod.fst ⁻¹' s) := rfl
  have hpre2 : (fun ω : ExpResampleSample (m' + 1) ↦
        fun j : Fin m' ↦ ω.1 (i₀.succAbove j)) ⁻¹' t = e ⁻¹' (Prod.snd ⁻¹' t) := rfl
  rw [hpre1, hpre2, ← Set.preimage_inter, hmp.measure_preimage (hs'.inter ht').nullMeasurableSet,
    hmp.measure_preimage hs'.nullMeasurableSet, hmp.measure_preimage ht'.nullMeasurableSet]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

private lemma expSwap_involution (n k : ℕ) (ω : ExpResampleSample n) :
    expSwap n k (expSwap n k ω) = ω := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [expSwap_def, expSwap_def]; split_ifs
    apply Prod.ext <;> funext i <;> by_cases hi : i = ⟨k - 1, by omega⟩ <;> simp [hi]
  · rw [expSwap_def, expSwap_def]; simp [hk]

private noncomputable def expSwapEquiv (n k : ℕ) :
    ExpResampleSample n ≃ᵐ ExpResampleSample n where
  toFun := expSwap n k
  invFun := expSwap n k
  left_inv := expSwap_involution n k
  right_inv := expSwap_involution n k
  measurable_toFun := (measurePreserving_expSwap n k).measurable
  measurable_invFun := (measurePreserving_expSwap n k).measurable

private lemma expSwap_fst_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ω : ExpResampleSample n) (j : Fin n) :
    (expSwap n k ω).1 j = if j = ⟨k - 1, by omega⟩ then ω.2 j else ω.1 j := by
  rw [expSwap_def]
  have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  by_cases hj : j = ⟨k - 1, by omega⟩
  · subst hj; simp [hk]
  · simp [hk, hj]

private lemma expStep_eq_of_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ω : ExpResampleSample n) : expStep (n := n) k ω = ω.1 ⟨k - 1, by omega⟩ := by
  rw [expStep_def]; simp [hk1, hkn]

private lemma expStepCopy_eq_of_mem {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ω : ExpResampleSample n) : expStepCopy (n := n) k ω = ω.2 ⟨k - 1, by omega⟩ := by
  rw [expStepCopy_def]; simp [hk1, hkn]

private lemma integral_comp_expSwap_mul_condExpDiff_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {g Δ : ExpResampleSample n → ℝ} (hg_mem : MemLp g 2 (expResampleMeasure n))
    (hg_fst : ∀ ω₁ ω₂ : ExpResampleSample n, ω₁.1 = ω₂.1 → g ω₁ = g ω₂)
    (hΔ_mem : MemLp Δ 2 (expResampleMeasure n))
    (hΔ_sm : StronglyMeasurable[prefixSigma n k] Δ)
    (hΔ_zero : (expResampleMeasure n)[Δ | prefixSigma n (k - 1)] =ᵐ[expResampleMeasure n] 0) :
    ∫ ω, g (expSwap n k ω) * Δ ω ∂expResampleMeasure n = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let μ := expResampleMeasure (m' + 1)
  let i₀ : Fin (m' + 1) := ⟨k - 1, by omega⟩
  let μ₀ := expMeasure (((m' + 1 : ℕ) - i₀.1 : ℝ) ^ 2)
  have hprob_i₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr i₀.2; positivity)
  let ν_ne : Measure (ExpSample m') :=
    Measure.pi fun j : Fin m' ↦ expMeasure (((m' + 1 : ℕ) - (i₀.succAbove j).1 : ℝ) ^ 2)
  have hprob_ne : ∀ j : Fin m',
      IsProbabilityMeasure (expMeasure (((m' + 1 : ℕ) - (i₀.succAbove j).1 : ℝ) ^ 2)) :=
    fun j ↦ isProbabilityMeasure_expMeasure
      (by have := Nat.cast_lt (α := ℝ).mpr (i₀.succAbove j).2; positivity)
  let ν_q := ν_ne.prod (expIncrementMeasure (m' + 1))
  let e := resampleSplitSuccEquiv m' i₀
  have hmp : MeasurePreserving e μ (μ₀.prod ν_q) := measurePreserving_resampleSplitSuccEquiv m' i₀
  have hG_eq : ∀ t : ℝ, ∀ q : ExpSample m' × ExpSample (m' + 1),
      g (expSwap (m' + 1) k (e.symm (t, q))) = g (expSwap (m' + 1) k (e.symm (0, q))) := by
    intro t q
    refine hg_fst _ _ ?_
    ext j
    rw [expSwap_fst_apply hk1 hkn, expSwap_fst_apply hk1 hkn]
    dsimp only [e]
    rw [resampleSplitSuccEquiv_symm_eq, resampleSplitSuccEquiv_symm_eq]
    by_cases hj : j = i₀
    · have hji : j = ⟨k - 1, by omega⟩ := hj
      simp [hji]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
      have hne : i₀.succAbove a ≠ ⟨k - 1, by omega⟩ := hj
      simp [hne, Fin.insertNth_apply_succAbove]
  let G : ExpSample m' × ExpSample (m' + 1) → ℝ :=
    fun q ↦ g (expSwap (m' + 1) k (e.symm (0, q)))
  let H : ExpSample m' × ExpSample (m' + 1) → ℝ :=
    fun q ↦ ∫ t, Δ (e.symm (t, q)) ∂μ₀
  let H_amb : ExpResampleSample (m' + 1) → ℝ := fun ω ↦ H (e ω).2
  have hpref_k1 : ∀ t : ℝ, ∀ q : ExpSample m' × ExpSample (m' + 1),
      expPrefix (k - 1) (e.symm (t, q)) = expPrefix (k - 1) (e.symm (0, q)) := fun t q ↦ by
    ext j
    rw [expPrefix_def, expPrefix_def]
    by_cases hj_lt : j.1 < k - 1
    · have hj_ne : j ≠ i₀ := fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp [i₀] at hval; omega
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj_ne
      dsimp only [e]
      simp [hj_lt, resampleSplitSuccEquiv_symm_eq, Fin.insertNth_apply_succAbove]
    · simp [hj_lt]
  have hH_sm : StronglyMeasurable[prefixSigma (m' + 1) (k - 1)] H_amb := by
    let ins : ExpSample (m' + 1) → ℝ → ExpSample (m' + 1) := fun x t j ↦
      if j = i₀ then t else if j.1 < k - 1 then x j else 0
    have hins : Measurable (fun p : ExpSample (m' + 1) × ℝ ↦
        (ins p.1 p.2, (0 : ExpSample (m' + 1)))) :=
      (Measurable.of_eval fun j ↦ by
        by_cases hj : j = i₀
        · rw [show (fun p : ExpSample (m' + 1) × ℝ ↦ ins p.1 p.2 j) = Prod.snd by
            ext p; simp [ins, hj]]; exact measurable_snd
        · by_cases hlt : j.1 < k - 1
          · rw [show (fun p : ExpSample (m' + 1) × ℝ ↦ ins p.1 p.2 j) =
              (fun x : ExpSample (m' + 1) ↦ x j) ∘ Prod.fst by ext p; simp [ins, hj, hlt]]
            exact (measurable_pi_apply j).comp measurable_fst
          · rw [show (fun p : ExpSample (m' + 1) × ℝ ↦ ins p.1 p.2 j) = fun _ ↦ 0 by
              ext p; simp [ins, hj, hlt]]; exact measurable_const).prodMk measurable_const
    let F : ExpSample (m' + 1) → ℝ → ℝ := fun x t ↦ Δ (ins x t, 0)
    have hF_sm : StronglyMeasurable (Function.uncurry F) :=
      (hΔ_sm.mono (prefixSigma_le (m' + 1) k)).comp_measurable hins
    have hF_int : StronglyMeasurable (fun x : ExpSample (m' + 1) ↦ ∫ t, F x t ∂μ₀) :=
      hF_sm.integral_prod_right
    have hH_eq : H_amb = (fun x : ExpSample (m' + 1) ↦ ∫ t, F x t ∂μ₀) ∘ expPrefix (k - 1) := by
      ext ω; simp only [H_amb, H, Function.comp_apply]; congr 1; ext t
      refine eq_of_stronglyMeasurable_comap hΔ_sm ?_
      ext j; rw [expPrefix_def, expPrefix_def]
      by_cases hlt : j.1 < k
      · simp only [hlt]
        by_cases hj : j = i₀
        · subst hj; simp [e, resampleSplitSuccEquiv_symm_eq, Fin.insertNth_apply_same, ins]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
          have hj_lt1 : (i₀.succAbove a).1 < k - 1 := by
            have hne : (i₀.succAbove a).1 ≠ k - 1 := fun h ↦ hj (Fin.ext h)
            omega
          simp [e, resampleSplitSuccEquiv_symm_eq, resampleSplitSuccEquiv_apply,
            Fin.insertNth_apply_succAbove, ins, hj, hj_lt1, expPrefix_def]
      · simp [hlt]
    rw [hH_eq]; exact hF_int.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hΔ_int : Integrable Δ μ := hΔ_mem.integrable one_le_two
  have hH_int_q : Integrable H ν_q :=
    (hmp.symm.integrable_comp_of_integrable hΔ_int).integral_prod_right
  have hH_int : Integrable H_amb μ :=
    (measurePreserving_snd.comp hmp).integrable_comp_of_integrable hH_int_q
  have hH_ae_zero : H_amb =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (prefixSigma_le (m' + 1) (k - 1)) hΔ_int
      (fun _ _ _ ↦ hH_int.integrableOn) (fun s hs _ ↦ ?_)
      hH_sm.aestronglyMeasurable).trans hΔ_zero
    have hs_amb : MeasurableSet s := prefixSigma_le (m' + 1) (k - 1) s hs
    rcases hs with ⟨t₀, _, rfl⟩
    rw [← integral_indicator hs_amb, ← integral_indicator hs_amb]
    calc ∫ ω, (expPrefix (k - 1) ⁻¹' t₀).indicator H_amb ω ∂μ
        = ∫ p, (expPrefix (k - 1) ⁻¹' t₀).indicator H_amb (e.symm p) ∂(μ₀.prod ν_q) :=
          (hmp.symm.integral_comp' _).symm
      _ = ∫ q, ∫ t, (expPrefix (k - 1) ⁻¹' t₀).indicator H_amb (e.symm (t, q)) ∂μ₀ ∂ν_q :=
          integral_prod_symm _ (hmp.symm.integrable_comp_of_integrable (hH_int.indicator hs_amb))
      _ = ∫ q, (expPrefix (k - 1) ⁻¹' t₀).indicator (fun _ ↦ (1 : ℝ)) (e.symm (0, q)) *
            H q ∂ν_q := by
          classical
          refine integral_congr_ae (.of_forall fun q ↦ ?_)
          have hpt : ∀ t : ℝ, (expPrefix (k - 1) ⁻¹' t₀).indicator H_amb (e.symm (t, q)) =
              (expPrefix (k - 1) ⁻¹' t₀).indicator (fun _ ↦ (1 : ℝ)) (e.symm (0, q)) * H q := by
            intro t
            have hmem : (e.symm (t, q) ∈ expPrefix (k - 1) ⁻¹' t₀) =
                (e.symm (0, q) ∈ expPrefix (k - 1) ⁻¹' t₀) :=
              propext (by simp only [Set.mem_preimage, hpref_k1 t q])
            rw [Set.indicator_apply, Set.indicator_apply, hmem]; split_ifs
            · simp [H_amb]
            · simp
          simp_rw [hpt, integral_const, probReal_univ, one_smul]
      _ = ∫ q, ∫ t, (expPrefix (k - 1) ⁻¹' t₀).indicator Δ (e.symm (t, q)) ∂μ₀ ∂ν_q := by
          classical
          refine integral_congr_ae (.of_forall fun q ↦ ?_)
          have hpt : ∀ t : ℝ, (expPrefix (k - 1) ⁻¹' t₀).indicator Δ (e.symm (t, q)) =
              (expPrefix (k - 1) ⁻¹' t₀).indicator (fun _ ↦ (1 : ℝ)) (e.symm (0, q)) *
                Δ (e.symm (t, q)) := fun t ↦ by
            have hmem : (e.symm (t, q) ∈ expPrefix (k - 1) ⁻¹' t₀) =
                (e.symm (0, q) ∈ expPrefix (k - 1) ⁻¹' t₀) :=
              propext (by simp only [Set.mem_preimage, hpref_k1 t q])
            rw [Set.indicator_apply, Set.indicator_apply, hmem]; split_ifs
            · ring
            · simp
          simp_rw [hpt, integral_const_mul]; rfl
      _ = ∫ p, (expPrefix (k - 1) ⁻¹' t₀).indicator Δ (e.symm p) ∂(μ₀.prod ν_q) :=
          (integral_prod_symm _
            (hmp.symm.integrable_comp_of_integrable (hΔ_int.indicator hs_amb))).symm
      _ = ∫ ω, (expPrefix (k - 1) ⁻¹' t₀).indicator Δ ω ∂μ := hmp.symm.integral_comp' _
  have hH_q_zero : H =ᵐ[ν_q] 0 := by
    have hmp_snd : MeasurePreserving (Prod.snd ∘ e) μ ν_q := measurePreserving_snd.comp hmp
    have hm : AEStronglyMeasurable H ν_q := hH_int_q.aestronglyMeasurable
    have hsub : H =ᵐ[ν_q] hm.mk H := hm.ae_eq_mk
    have hcomp2 : ∀ᵐ ω ∂μ, hm.mk H ((Prod.snd ∘ e) ω) = 0 := by
      filter_upwards [hH_ae_zero, hmp_snd.quasiMeasurePreserving.ae hsub] with ω h1 h2
      exact h2.symm.trans h1
    have hset : MeasurableSet {q | hm.mk H q = 0} :=
      hm.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
    have hzero_mk : ∀ᵐ q ∂μ.map (Prod.snd ∘ e), hm.mk H q = 0 := by
      rw [ae_map_iff hmp_snd.measurable.aemeasurable hset]
      exact hcomp2
    rw [hmp_snd.map_eq] at hzero_mk
    exact hsub.trans hzero_mk
  have hg_sw_mem : MemLp (g ∘ expSwap (m' + 1) k) 2 μ :=
    hg_mem.comp_measurePreserving (measurePreserving_expSwap (m' + 1) k)
  have hprod_int : Integrable (fun ω ↦ g (expSwap (m' + 1) k ω) * Δ ω) μ :=
    hg_sw_mem.integrable_mul hΔ_mem
  have hprod_e : Integrable (fun p : ℝ × (ExpSample m' × ExpSample (m' + 1)) ↦
      g (expSwap (m' + 1) k (e.symm p)) * Δ (e.symm p)) (μ₀.prod ν_q) :=
    hmp.symm.integrable_comp_of_integrable hprod_int
  calc ∫ ω, g (expSwap (m' + 1) k ω) * Δ ω ∂μ
      = ∫ p, g (expSwap (m' + 1) k (e.symm p)) * Δ (e.symm p) ∂(μ₀.prod ν_q) :=
        (hmp.symm.integral_comp' _).symm
    _ = ∫ q, ∫ t, g (expSwap (m' + 1) k (e.symm (t, q))) * Δ (e.symm (t, q)) ∂μ₀ ∂ν_q :=
        integral_prod_symm _ hprod_e
    _ = ∫ q, G q * H q ∂ν_q := by
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        dsimp only [G, H]
        simp_rw [hG_eq _ q, integral_const_mul]
    _ = ∫ _ : ExpSample m' × ExpSample (m' + 1), (0 : ℝ) ∂ν_q :=
        integral_congr_ae (hH_q_zero.mono fun q (hq : H q = 0) ↦ by simp [hq])
    _ = 0 := integral_zero _ ℝ

private noncomputable def condExpDiff (n k : ℕ) (f : ExpResampleSample n → ℝ)
    (ω : ExpResampleSample n) : ℝ :=
  (expResampleMeasure n)[f | prefixSigma n k] ω -
    (expResampleMeasure n)[f | prefixSigma n (k - 1)] ω

private lemma memLp_condExp_prefixSigma {n j : ℕ} {f : ExpResampleSample n → ℝ}
    (hf : MemLp f 2 (expResampleMeasure n)) :
    MemLp ((expResampleMeasure n)[f | prefixSigma n j]) 2 (expResampleMeasure n) :=
  hf.condExp one_le_two

private lemma memLp_condExpDiff {n k : ℕ} {f : ExpResampleSample n → ℝ}
    (hf : MemLp f 2 (expResampleMeasure n)) :
    MemLp (condExpDiff n k f) 2 (expResampleMeasure n) :=
  (memLp_condExp_prefixSigma hf).sub (memLp_condExp_prefixSigma hf)

private lemma stronglyMeasurable_condExpDiff {n k : ℕ} (f : ExpResampleSample n → ℝ) :
    StronglyMeasurable[prefixSigma n k] (condExpDiff n k f) :=
  stronglyMeasurable_condExp.sub
    (stronglyMeasurable_condExp.mono (prefixSigma_mono (Nat.sub_le k 1)))

private lemma condExpDiff_cond_zero {n : ℕ} {f : ExpResampleSample n → ℝ} {k : ℕ}
    (_ : 1 ≤ k) :
    (expResampleMeasure n)[condExpDiff n k f | prefixSigma n (k - 1)] =ᵐ[expResampleMeasure n]
      0 := by
  have hsub : condExpDiff n k f =
      (expResampleMeasure n)[f | prefixSigma n k] -
        (expResampleMeasure n)[f | prefixSigma n (k - 1)] := rfl
  rw [hsub]
  refine (condExp_sub integrable_condExp integrable_condExp _).trans ?_
  have h1 : (expResampleMeasure n)[(expResampleMeasure n)[f | prefixSigma n k] |
      prefixSigma n (k - 1)] =ᵐ[expResampleMeasure n]
      (expResampleMeasure n)[f | prefixSigma n (k - 1)] :=
    condExp_condExp_of_le (prefixSigma_mono (Nat.sub_le k 1)) (prefixSigma_le n k)
  have h2 : (expResampleMeasure n)[(expResampleMeasure n)[f | prefixSigma n (k - 1)] |
      prefixSigma n (k - 1)] = (expResampleMeasure n)[f | prefixSigma n (k - 1)] :=
    condExp_of_stronglyMeasurable (prefixSigma_le n (k - 1)) stronglyMeasurable_condExp
      integrable_condExp
  filter_upwards [h1] with ω hω
  change (expResampleMeasure n)[(expResampleMeasure n)[f | prefixSigma n k] |
      prefixSigma n (k - 1)] ω -
    (expResampleMeasure n)[(expResampleMeasure n)[f | prefixSigma n (k - 1)] |
      prefixSigma n (k - 1)] ω = 0
  rw [hω, h2, sub_self]

private lemma variance_eq_sum_condExpDiff_sq {n m : ℕ} {d : ℝ} (hd : 0 < d) :
    let μ := expResampleMeasure n
    let f := weibullMatchedCost (n := n) d m
    Var[f; μ] = ∑ k ∈ Finset.Icc 1 m, ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ := by
  intro μ f
  have hf_mem : MemLp f 2 μ := memLp_two_weibullMatchedCost hd n m
  have hf_int : Integrable f μ := hf_mem.integrable one_le_two
  have hE0 : μ[f | prefixSigma n 0] = fun _ ↦ ∫ ω, f ω ∂μ := by
    rw [prefixSigma_zero_eq_bot n, condExp_bot]
  have hEm : μ[f | prefixSigma n m] = f :=
    condExp_of_stronglyMeasurable (prefixSigma_le n m)
      (stronglyMeasurable_prefixSigma_weibullMatchedCost d) hf_int
  have hΔ_mem : ∀ k : ℕ, MemLp (condExpDiff n k f) 2 μ := fun _ ↦ memLp_condExpDiff hf_mem
  have hΔ_sm : ∀ k : ℕ, StronglyMeasurable[prefixSigma n k] (condExpDiff n k f) :=
    fun _ ↦ stronglyMeasurable_condExpDiff f
  have hΔ_int_zero : ∀ {k : ℕ}, 1 ≤ k → ∫ ω, condExpDiff n k f ω ∂μ = 0 := @fun k hk1 ↦ by
    rw [← integral_condExp (prefixSigma_le n (k - 1)),
      integral_congr_ae (condExpDiff_cond_zero hk1)]
    simp
  have hcov_zero : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → j ≠ k →
      cov[condExpDiff n j f, condExpDiff n k f; μ] = 0 := by
    have hlt : ∀ a b : ℕ, 1 ≤ a → a < b →
        cov[condExpDiff n a f, condExpDiff n b f; μ] = 0 := by
      intro a b ha hab
      have hm := prefixSigma_le n (b - 1)
      have ha_sm : StronglyMeasurable[prefixSigma n (b - 1)] (condExpDiff n a f) :=
        (hΔ_sm a).mono (prefixSigma_mono (by omega))
      have hprod_int : Integrable (condExpDiff n a f * condExpDiff n b f) μ :=
        (hΔ_mem a).integrable_mul (hΔ_mem b)
      have hcond : μ[condExpDiff n a f * condExpDiff n b f | prefixSigma n (b - 1)] =ᵐ[μ] 0 :=
        (condExp_mul_of_stronglyMeasurable_left ha_sm hprod_int
          ((hΔ_mem b).integrable one_le_two)).trans
            ((condExpDiff_cond_zero (f := f) (k := b) (by omega)).mono fun ω hω ↦ by
              change condExpDiff n a f ω *
                (expResampleMeasure n)[condExpDiff n b f | prefixSigma n (b - 1)] ω = 0
              rw [hω, Pi.zero_apply, mul_zero])
      have hmul0 : ∫ ω, condExpDiff n a f ω * condExpDiff n b f ω ∂μ = 0 := by
        change ∫ ω, (condExpDiff n a f * condExpDiff n b f) ω ∂μ = 0
        rw [← integral_condExp hm, integral_congr_ae hcond]; simp
      rw [covariance_eq_sub (hΔ_mem a) (hΔ_mem b), hΔ_int_zero ha,
        hΔ_int_zero (by omega), zero_mul, sub_zero]
      exact hmul0
    intro j k hj hk hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hlt j k hj h
    · rw [covariance_comm]; exact hlt k j hk h
  have htel : ∀ ω, ∑ k ∈ Finset.Icc 1 m, condExpDiff n k f ω = f ω - ∫ ω', f ω' ∂μ :=
      fun ω ↦ by
    have hgen : ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 r, condExpDiff n k f ω =
        μ[f | prefixSigma n r] ω - μ[f | prefixSigma n 0] ω := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        simp only [condExpDiff, Nat.add_sub_cancel]; ring
    rw [hgen m, hEm, hE0]
  calc Var[f; μ]
      = Var[fun ω ↦ f ω - ∫ ω', f ω' ∂μ; μ] :=
        (variance_sub_const hf_mem.aestronglyMeasurable _).symm
    _ = Var[fun ω ↦ ∑ k ∈ Finset.Icc 1 m, condExpDiff n k f ω; μ] := by simp_rw [htel]
    _ = ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
          cov[condExpDiff n j f, condExpDiff n k f; μ] :=
        variance_fun_sum' fun k _ ↦ hΔ_mem k
    _ = ∑ k ∈ Finset.Icc 1 m, cov[condExpDiff n k f, condExpDiff n k f; μ] := by
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_eq_single j
          (fun k hk hkj ↦
            hcov_zero (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1 hkj.symm)
          (fun h ↦ False.elim (h hj))
    _ = ∑ k ∈ Finset.Icc 1 m, ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [covariance_self (hΔ_mem k).aemeasurable,
          variance_of_integral_eq_zero (hΔ_mem k).aemeasurable
            (hΔ_int_zero (Finset.mem_Icc.mp hk).1)]

private lemma l2_half_resampling_algebra {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D Δ Δ' : Ω → ℝ} (hD : MemLp D 2 μ) (hΔ : MemLp Δ 2 μ) (hΔ' : MemLp Δ' 2 μ)
    (h_Δ'sq : ∫ ω, (Δ' ω) ^ 2 ∂μ = ∫ ω, (Δ ω) ^ 2 ∂μ)
    (h_DΔ : ∫ ω, D ω * Δ ω ∂μ = ∫ ω, (Δ ω) ^ 2 ∂μ)
    (h_DΔ' : ∫ ω, D ω * Δ' ω ∂μ = -(∫ ω, (Δ ω) ^ 2 ∂μ))
    (h_ΔΔ' : ∫ ω, Δ ω * Δ' ω ∂μ = 0) :
    ∫ ω, (Δ ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) * ∫ ω, (D ω) ^ 2 ∂μ := by
  have h0_le : 0 ≤ ∫ ω, (D ω - (Δ ω - Δ' ω)) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hDΔ : Integrable (fun ω ↦ D ω * Δ ω) μ := hD.integrable_mul hΔ
  have hDΔ' : Integrable (fun ω ↦ D ω * Δ' ω) μ := hD.integrable_mul hΔ'
  have hΔΔ' : Integrable (fun ω ↦ Δ ω * Δ' ω) μ := hΔ.integrable_mul hΔ'
  have hsub_int : Integrable (fun ω ↦ D ω * Δ ω - D ω * Δ' ω) μ := hDΔ.sub hDΔ'
  have hi_sq : Integrable (fun ω ↦ (D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2)) μ :=
    hD.integrable_sq.add (hΔ.integrable_sq.add hΔ'.integrable_sq)
  have hi_cr : Integrable (fun ω ↦ (D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω) μ :=
    hsub_int.add hΔΔ'
  have hexp : (fun ω ↦ (D ω - (Δ ω - Δ' ω)) ^ 2) = fun ω ↦
      ((D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2)) - 2 * ((D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω) :=
    funext fun _ ↦ by ring
  rw [hexp, integral_sub hi_sq (hi_cr.const_mul 2)] at h0_le
  have hint_sq : ∫ ω, ((D ω) ^ 2 + ((Δ ω) ^ 2 + (Δ' ω) ^ 2)) ∂μ =
      (∫ ω, (D ω) ^ 2 ∂μ) + ((∫ ω, (Δ ω) ^ 2 ∂μ) + (∫ ω, (Δ' ω) ^ 2 ∂μ)) :=
    (integral_add hD.integrable_sq (hΔ.integrable_sq.add hΔ'.integrable_sq)).trans
      (congrArg _ (integral_add hΔ.integrable_sq hΔ'.integrable_sq))
  have hint_cr : ∫ ω, 2 * ((D ω * Δ ω - D ω * Δ' ω) + Δ ω * Δ' ω) ∂μ =
      2 * (((∫ ω, D ω * Δ ω ∂μ) - (∫ ω, D ω * Δ' ω ∂μ)) + (∫ ω, Δ ω * Δ' ω ∂μ)) := by
    rw [integral_const_mul, integral_add hsub_int hΔΔ', integral_sub hDΔ hDΔ']
  rw [hint_sq, hint_cr, h_DΔ, h_DΔ', h_ΔΔ', h_Δ'sq] at h0_le
  linarith

private lemma integral_self_mul_condExpDiff {n k : ℕ} (hk1 : 1 ≤ k)
    {f : ExpResampleSample n → ℝ} (hf_mem : MemLp f 2 (expResampleMeasure n)) :
    ∫ ω, f ω * condExpDiff n k f ω ∂expResampleMeasure n =
      ∫ ω, (condExpDiff n k f ω) ^ 2 ∂expResampleMeasure n := by
  have hf_int : Integrable f (expResampleMeasure n) := hf_mem.integrable one_le_two
  have hEk_mem : ∀ j : ℕ, MemLp ((expResampleMeasure n)[f | prefixSigma n j]) 2
      (expResampleMeasure n) := fun _ ↦ memLp_condExp_prefixSigma hf_mem
  have hΔ_mem : MemLp (condExpDiff n k f) 2 (expResampleMeasure n) := memLp_condExpDiff hf_mem
  have hΔ_sm : StronglyMeasurable[prefixSigma n k] (condExpDiff n k f) :=
    stronglyMeasurable_condExpDiff f
  have h1 : ∫ ω, f ω * condExpDiff n k f ω ∂expResampleMeasure n =
      ∫ ω, (expResampleMeasure n)[f | prefixSigma n k] ω * condExpDiff n k f ω
        ∂expResampleMeasure n := by
    change ∫ ω, (f * condExpDiff n k f) ω ∂expResampleMeasure n =
      ∫ ω, ((expResampleMeasure n)[f | prefixSigma n k] * condExpDiff n k f) ω
        ∂expResampleMeasure n
    rw [← integral_condExp (prefixSigma_le n k), integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_right hΔ_sm (hf_mem.integrable_mul hΔ_mem) hf_int)]
  have h2 : ∫ ω, (expResampleMeasure n)[f | prefixSigma n (k - 1)] ω * condExpDiff n k f ω
      ∂expResampleMeasure n = 0 := by
    change ∫ ω, ((expResampleMeasure n)[f | prefixSigma n (k - 1)] * condExpDiff n k f) ω
        ∂expResampleMeasure n = 0
    rw [← integral_condExp (prefixSigma_le n (k - 1)), integral_congr_ae
      ((condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        ((hEk_mem (k - 1)).integrable_mul hΔ_mem) (hΔ_mem.integrable one_le_two)).trans
          ((condExpDiff_cond_zero (f := f) hk1).mono fun ω hω ↦ by
            change (expResampleMeasure n)[f | prefixSigma n (k - 1)] ω *
              (expResampleMeasure n)[condExpDiff n k f | prefixSigma n (k - 1)] ω = 0
            rw [hω, Pi.zero_apply, mul_zero]))]
    simp
  have hp1 : Integrable (fun ω ↦ (expResampleMeasure n)[f | prefixSigma n k] ω *
      condExpDiff n k f ω) (expResampleMeasure n) := (hEk_mem k).integrable_mul hΔ_mem
  have hp2 : Integrable (fun ω ↦ (expResampleMeasure n)[f | prefixSigma n (k - 1)] ω *
      condExpDiff n k f ω) (expResampleMeasure n) := (hEk_mem (k - 1)).integrable_mul hΔ_mem
  have heq : (fun ω ↦ (condExpDiff n k f ω) ^ 2) = fun ω ↦
      (expResampleMeasure n)[f | prefixSigma n k] ω * condExpDiff n k f ω -
        (expResampleMeasure n)[f | prefixSigma n (k - 1)] ω * condExpDiff n k f ω :=
    funext fun ω ↦ by dsimp [condExpDiff]; ring
  rw [heq, integral_sub hp1 hp2, h1, h2, sub_zero]

private lemma condExpDiff_sq_le_half_resampling {n m k : ℕ} {d : ℝ} (hd : 0 < d)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let μ := expResampleMeasure n
    let f := weibullMatchedCost (n := n) d m
    ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ ≤ (1 / 2 : ℝ) * ∫ ω, (f ω - f (expSwap n k ω)) ^ 2 ∂μ := by
  intro μ f
  have hf_mem : MemLp f 2 μ := memLp_two_weibullMatchedCost hd n m
  have hf_fst : ∀ ω₁ ω₂ : ExpResampleSample n, ω₁.1 = ω₂.1 → f ω₁ = f ω₂ := fun ω₁ ω₂ h ↦ by
    simp only [f, weibullMatchedCost_def, expMatchedCost_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expStep_def, expStep_def, h]
  have hΔ_mem : MemLp (condExpDiff n k f) 2 μ := memLp_condExpDiff hf_mem
  have hΔ_sm : StronglyMeasurable[prefixSigma n k] (condExpDiff n k f) :=
    stronglyMeasurable_condExpDiff f
  have hΔ_cond := condExpDiff_cond_zero (f := f) (k := k) hk1
  let D : ExpResampleSample n → ℝ := fun ω ↦ f ω - f (expSwap n k ω)
  let Δ' : ExpResampleSample n → ℝ := condExpDiff n k f ∘ expSwap n k
  have hmp_sw := measurePreserving_expSwap n k
  have hmp_eq : MeasurePreserving (⇑(expSwapEquiv n k)) (expResampleMeasure n)
      (expResampleMeasure n) := hmp_sw
  have hfk_mem : MemLp (f ∘ expSwap n k) 2 μ := hf_mem.comp_measurePreserving hmp_sw
  have hD_mem : MemLp D 2 μ := hf_mem.sub hfk_mem
  have hΔ'_mem : MemLp Δ' 2 μ := hΔ_mem.comp_measurePreserving hmp_sw
  have h_fΔ : ∫ ω, f ω * condExpDiff n k f ω ∂μ = ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ :=
    integral_self_mul_condExpDiff hk1 hf_mem
  have h_fkΔ : ∫ ω, f (expSwap n k ω) * condExpDiff n k f ω ∂μ = 0 :=
    integral_comp_expSwap_mul_condExpDiff_eq_zero hk1 hkn hf_mem hf_fst hΔ_mem hΔ_sm hΔ_cond
  have h_DΔ : ∫ ω, D ω * condExpDiff n k f ω ∂μ = ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ := by
    have hp1 : Integrable (fun ω ↦ f ω * condExpDiff n k f ω) μ := hf_mem.integrable_mul hΔ_mem
    have hp2 : Integrable (fun ω ↦ f (expSwap n k ω) * condExpDiff n k f ω) μ :=
      hfk_mem.integrable_mul hΔ_mem
    have heq : (fun ω ↦ D ω * condExpDiff n k f ω) =
        fun ω ↦ f ω * condExpDiff n k f ω - f (expSwap n k ω) * condExpDiff n k f ω :=
      funext fun ω ↦ by dsimp [D]; ring
    rw [heq, integral_sub hp1 hp2, h_fΔ, h_fkΔ, sub_zero]
  have h_DΔ' : ∫ ω, D ω * Δ' ω ∂μ = -(∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ) := by
    have hD_sw : ∀ ω, D (expSwap n k ω) = -D ω := fun ω ↦ by
      dsimp [D]; rw [expSwap_involution]; ring
    have hcomp : ∫ ω, D (expSwapEquiv n k ω) * condExpDiff n k f (expSwapEquiv n k ω) ∂μ =
        ∫ ω, D ω * condExpDiff n k f ω ∂μ :=
      hmp_eq.integral_comp' (fun ω ↦ D ω * condExpDiff n k f ω)
    have hneg : (fun ω ↦ D (expSwapEquiv n k ω) * condExpDiff n k f (expSwapEquiv n k ω)) =
        fun ω ↦ -(D ω * Δ' ω) := funext fun ω ↦ by
      change D (expSwap n k ω) * condExpDiff n k f (expSwap n k ω) = -(D ω * Δ' ω)
      rw [hD_sw ω]; dsimp [Δ']; ring
    rw [hneg, integral_neg, h_DΔ] at hcomp
    linarith
  have h_Δ'sq : ∫ ω, (Δ' ω) ^ 2 ∂μ = ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ := by
    change ∫ ω, (condExpDiff n k f (expSwapEquiv n k ω)) ^ 2 ∂μ =
      ∫ ω, (condExpDiff n k f ω) ^ 2 ∂μ
    exact hmp_eq.integral_comp' (fun ω ↦ (condExpDiff n k f ω) ^ 2)
  have h_ΔΔ' : ∫ ω, condExpDiff n k f ω * Δ' ω ∂μ = 0 := by
    have hΔ_fst : ∀ ω₁ ω₂ : ExpResampleSample n,
        ω₁.1 = ω₂.1 → condExpDiff n k f ω₁ = condExpDiff n k f ω₂ :=
      fun ω₁ ω₂ h ↦ eq_of_stronglyMeasurable_comap hΔ_sm (by ext i; simp [expPrefix_def, h])
    have h0 := integral_comp_expSwap_mul_condExpDiff_eq_zero hk1 hkn hΔ_mem hΔ_fst
      hΔ_mem hΔ_sm hΔ_cond
    rw [show (fun ω ↦ condExpDiff n k f ω * Δ' ω) =
        fun ω ↦ condExpDiff n k f (expSwap n k ω) * condExpDiff n k f ω from
          funext fun ω ↦ mul_comm _ _]
    exact h0
  exact l2_half_resampling_algebra hD_mem hΔ_mem hΔ'_mem h_Δ'sq h_DΔ h_DΔ' h_ΔΔ'

private lemma variance_weibullMatchedCost_le_half_sum_resampled {n m : ℕ} {d : ℝ}
    (hd : 0 < d) (hmn : m ≤ n) :
    Var[weibullMatchedCost (n := n) d m; expResampleMeasure n] ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m,
        ∫ ω, (weibullMatchedCost (n := n) d m ω -
          weibullMatchedCost (n := n) d m (expSwap n k ω)) ^ 2 ∂expResampleMeasure n := by
  rw [variance_eq_sum_condExpDiff_sq hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  exact condExpDiff_sq_le_half_resampling hd (Finset.mem_Icc.mp hk).1
    ((Finset.mem_Icc.mp hk).2.trans hmn)

/-! ### Gamma Inverse Moments, Log-Convexity Ratio, and Lemma 4.5 -/

private lemma rpow_sub_rpow_abs_le_mvt {d S x y : ℝ} (hd : 1 < d) (hS : 0 < S)
    (hx : 0 < x) (hy : 0 < y) :
    |(S + x) ^ (1 / d) - (S + y) ^ (1 / d)| ≤ (1 / d) * S ^ (-(1 - 1 / d)) * |x - y| := by
  suffices hmono : ∀ a b : ℝ, S < a → a ≤ b →
      b ^ (1 / d) - a ^ (1 / d) ≤ (1 / d) * S ^ (-(1 - 1 / d)) * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (by linarith) (by linarith)
          (by positivity))), neg_sub, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      simpa [show S + y - (S + x) = y - x by ring] using
        hmono (S + x) (S + y) (by linarith) (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith)
          (by positivity))), abs_of_nonneg (sub_nonneg.mpr hyx)]
      simpa [show S + x - (S + y) = x - y by ring] using
        hmono (S + y) (S + x) (by linarith) (by linarith)
  intro a b ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ha_pos : 0 < a := lt_trans hS ha
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / d)) _ hlt
      (fun t ht ↦ (Real.continuousAt_rpow_const t (1 / d)
        (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos ht.1).ne'))
    have hdiff : b ^ (1 / d) - a ^ (1 / d) = (1 / d) * c ^ (1 / d - 1) * (b - a) := by
      have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
      linarith
    have hc_pow : c ^ (1 / d - 1) ≤ S ^ (-(1 - 1 / d)) := by
      have h1d : 1 / d ≤ 1 := (div_le_one (by linarith)).mpr hd.le
      rw [show (1 / d - 1 : ℝ) = -(1 - 1 / d) by ring]
      exact Real.rpow_le_rpow_of_nonpos hS (lt_trans ha hc.1).le (by linarith)
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_pow (by positivity)) (sub_nonneg.mpr hlt.le)

private lemma integral_sq_expStep_sub_expStepCopy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, (expStep (n := n) k ω - expStepCopy (n := n) k ω) ^ 2 ∂expResampleMeasure n =
      2 * (((n - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  let μ := expResampleMeasure n
  let rate : ℝ := ((n - k + 1 : ℕ) : ℝ) ^ 2
  have hrate : 0 < rate := by positivity
  have hX := hasLaw_expStep (n := n) hk1 hkn
  have hY := hasLaw_expStepCopy (n := n) hk1 hkn
  have hX_mem : MemLp (expStep (n := n) k) 2 μ :=
    hX.memLp (TauCeti.Probability.memLp_id_expMeasure hrate)
  have hY_mem : MemLp (expStepCopy (n := n) k) 2 μ :=
    hY.memLp (TauCeti.Probability.memLp_id_expMeasure hrate)
  have hind : IndepFun (expStep (n := n) k) (expStepCopy (n := n) k) μ := by
    have hk : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
    have h1 : expStep (n := n) k = (fun x : ExpSample n ↦ x ⟨k - 1, by omega⟩) ∘ Prod.fst := by
      funext ω; rw [expStep_def]; simp [hk]
    have h2 : expStepCopy (n := n) k = (fun x : ExpSample n ↦ x ⟨k - 1, by omega⟩) ∘ Prod.snd := by
      funext ω; rw [expStepCopy_def]; simp [hk]
    dsimp [μ]
    rw [h1, h2, expResampleMeasure_def]
    exact indepFun_prod (measurable_pi_apply _) (measurable_pi_apply _)
  have hint0 : ∫ ω, (expStep (n := n) k ω - expStepCopy (n := n) k ω) ∂μ = 0 := by
    rw [integral_sub (hX_mem.integrable one_le_two) (hY_mem.integrable one_le_two),
      show ∫ ω, expStep (n := n) k ω ∂μ = μ[expStep (n := n) k] from rfl,
      show ∫ ω, expStepCopy (n := n) k ω ∂μ = μ[expStepCopy (n := n) k] from rfl,
      hX.integral_eq, hY.integral_eq, sub_self]
  have hvar : Var[expStep (n := n) k - expStepCopy (n := n) k; μ] =
      2 * (((n - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    have hneg : IndepFun (expStep (n := n) k) (-expStepCopy (n := n) k) μ := hind.neg_right
    have hadd := hneg.variance_fun_add hX_mem hY_mem.neg
    rw [show (fun ω ↦ expStep (n := n) k ω + (-expStepCopy (n := n) k) ω) =
        expStep (n := n) k - expStepCopy (n := n) k from rfl,
      variance_neg, hX.variance_eq, hY.variance_eq,
      TauCeti.Probability.variance_id_expMeasure hrate] at hadd
    have hpow : (rate ^ 2)⁻¹ = (((n - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by dsimp [rate]; ring
    rw [hadd, hpow]; ring
  rw [← hvar, variance_of_integral_eq_zero ((hX_mem.sub hY_mem).aemeasurable) hint0]
  rfl

private lemma gamma_sub_div_gamma_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ C > 0, ∀ r : ℕ, 1 ≤ r →
      Real.Gamma (2 * (r : ℝ) - α) / Real.Gamma (2 * (r : ℝ)) ≤ C * (r : ℝ) ^ (-α) := by
  let C : ℝ := max (Real.Gamma (2 - α)) ((2 : ℝ) ^ α)
  refine ⟨C, lt_max_of_lt_left (Real.Gamma_pos_of_pos (by linarith)), fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [Nat.cast_one, mul_one, Real.one_rpow, Real.Gamma_two, div_one]
    exact le_max_left _ _
  · have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hr2 : 2 ≤ r)
    let s : ℝ := 2 * (r : ℝ) - α
    have hs1_pos : 0 < s - 1 := by dsimp [s]; linarith
    have hsa_pos : 0 < s + α := by dsimp [s]; linarith
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs1_pos hsa_pos
      (div_pos hα0 (by linarith : 0 < 1 + α)) (div_pos one_pos (by linarith : 0 < 1 + α))
      (by field_simp; ring)
    rw [show α / (1 + α) * (s - 1) + 1 / (1 + α) * (s + α) = s by field_simp; ring] at hconv
    have hGs_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
    have hGs1_pos : 0 < Real.Gamma (s - 1) := Real.Gamma_pos_of_pos hs1_pos
    have hGsa_pos : 0 < Real.Gamma (s + α) := Real.Gamma_pos_of_pos hsa_pos
    have hpow := Real.rpow_le_rpow hGs_pos.le hconv (by linarith : 0 ≤ 1 + α)
    rw [Real.mul_rpow (Real.rpow_nonneg hGs1_pos.le _) (Real.rpow_nonneg hGsa_pos.le _),
      ← Real.rpow_mul hGs1_pos.le, ← Real.rpow_mul hGsa_pos.le,
      show α / (1 + α) * (1 + α) = α by field_simp,
      show 1 / (1 + α) * (1 + α) = 1 by field_simp, Real.rpow_one] at hpow
    have hGs_eq : Real.Gamma s = (s - 1) * Real.Gamma (s - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one hs1_pos.ne'
    have hGs1_pow : Real.Gamma (s - 1) ^ α = Real.Gamma s ^ α / (s - 1) ^ α := by
      rw [hGs_eq, Real.mul_rpow hs1_pos.le hGs1_pos.le,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs1_pos α).ne']
    rw [Real.rpow_add hGs_pos, Real.rpow_one, mul_comm (Real.Gamma s) _, hGs1_pow] at hpow
    have hdiv_le : Real.Gamma s ≤ Real.Gamma (s + α) / (s - 1) ^ α :=
      le_of_mul_le_mul_left (hpow.trans_eq (by ring)) (Real.rpow_pos_of_pos hGs_pos α)
    have hratio_s : Real.Gamma s / Real.Gamma (s + α) ≤ ((s - 1) ^ α)⁻¹ := by
      rw [div_le_iff₀ hGsa_pos]; simpa [inv_mul_eq_div] using hdiv_le
    have hinv_le : ((s - 1) ^ α)⁻¹ ≤ (((r : ℝ) / 2) ^ α)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) (by dsimp [s]; linarith) hα0.le)
    have hrew : (((r : ℝ) / 2) ^ α)⁻¹ = (2 : ℝ) ^ α * (r : ℝ) ^ (-α) := by
      rw [Real.div_rpow (by positivity) (by positivity), inv_div,
        Real.rpow_neg (by positivity), div_eq_mul_inv]
    rw [show s + α = 2 * (r : ℝ) by dsimp [s]; ring] at hratio_s
    exact hratio_s.trans ((hinv_le.trans_eq hrew).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))

private lemma sum_Icc_inv_pow_four_le (r n : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc r n, (((j : ℝ) ^ 4)⁻¹) ≤ (8 / 3 : ℝ) * (r : ℝ) ^ (-3 : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rcases lt_or_ge n r with hnr | hrn
  · rw [Finset.Icc_eq_empty_of_lt hnr, Finset.sum_empty]; positivity
  · have hterm : ∀ j : ℕ, 1 ≤ j →
        ((j : ℝ) ^ 4)⁻¹ ≤
          (1 / 3 : ℝ) * ((((j : ℝ) - 1 / 2) ^ 3)⁻¹ - (((j : ℝ) + 1 / 2) ^ 3)⁻¹) := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have ha : 0 < (j : ℝ) - 1 / 2 := by linarith
      have hb : 0 < (j : ℝ) + 1 / 2 := by linarith
      have hrew : (((j : ℝ) - 1 / 2) ^ 3)⁻¹ - (((j : ℝ) + 1 / 2) ^ 3)⁻¹ =
          (3 * (j : ℝ) ^ 2 + 1 / 4) / (((j : ℝ) - 1 / 2) ^ 3 * ((j : ℝ) + 1 / 2) ^ 3) := by
        rw [inv_sub_inv (pow_pos ha 3).ne' (pow_pos hb 3).ne']; ring
      have hmain : 3 * ((j : ℝ) ^ 4)⁻¹ ≤
          (3 * (j : ℝ) ^ 2 + 1 / 4) / (((j : ℝ) - 1 / 2) ^ 3 * ((j : ℝ) + 1 / 2) ^ 3) := by
        rw [show 3 * ((j : ℝ) ^ 4)⁻¹ = (3 * (j : ℝ) ^ 2) / ((j : ℝ) ^ 2) ^ 3 by
          have hj0 : (j : ℝ) ≠ 0 := by linarith
          field_simp]
        exact div_le_div₀ (by positivity) (by linarith) (by positivity)
          ((show ((j : ℝ) - 1 / 2) ^ 3 * ((j : ℝ) + 1 / 2) ^ 3 = ((j : ℝ) ^ 2 - 1 / 4) ^ 3 by
            ring) ▸ pow_le_pow_left₀ (by nlinarith) (by linarith) 3)
      linarith
    have htel : ∀ m : ℕ, r ≤ m →
        ∑ j ∈ Finset.Icc r m, (((j : ℝ) ^ 4)⁻¹) ≤
          (1 / 3 : ℝ) * ((((r : ℝ) - 1 / 2) ^ 3)⁻¹ - (((m : ℝ) + 1 / 2) ^ 3)⁻¹) := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => simp only [Finset.Icc_self, Finset.sum_singleton]; exact hterm r hr
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hstep := hterm (m + 1) (by omega)
        rw [show ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring] at hstep
        linarith
    have h1 := htel n hrn
    have hn_pos : 0 < (((n : ℝ) + 1 / 2) ^ 3)⁻¹ := by positivity
    have h2 : (((r : ℝ) - 1 / 2) ^ 3)⁻¹ ≤ (((r : ℝ) / 2) ^ 3)⁻¹ := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    have h3 : (1 / 3 : ℝ) * (((r : ℝ) / 2) ^ 3)⁻¹ = (8 / 3 : ℝ) * (r : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      ring
    linarith

private lemma tail_sub_rpow_integral_le {d : ℝ} (hd : 1 < d) (C_Γ : ℝ)
    (hΓ : ∀ r : ℕ, 1 ≤ r →
      Real.Gamma (2 * (r : ℝ) - 2 * (1 - 1 / d)) / Real.Gamma (2 * (r : ℝ)) ≤
        C_Γ * (r : ℝ) ^ (-(2 * (1 - 1 / d))))
    {n r k : ℕ} (hr : 1 ≤ r) (h3r : 3 * r ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ n - r + 1) :
    let m : ℕ := n - r + 1
    let S : ExpResampleSample n → ℝ := fun ω ↦ ∑ i ∈ (Finset.Icc 1 m).erase k, expStep i ω
    let α : ℝ := 2 * (1 - 1 / d)
    Integrable (fun ω ↦ (S ω) ^ (-α)) (expResampleMeasure n) ∧
      (∀ᵐ ω ∂expResampleMeasure n, 0 < S ω) ∧
      ∫ ω, (S ω) ^ (-α) ∂expResampleMeasure n ≤ (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α := by
  intro m S α
  have hd0 : 0 < d := by linarith
  have h1d_lt1 : 1 / d < 1 := (div_lt_one hd0).mpr hd
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt2 : α < 2 := by dsimp [α]; linarith [div_pos one_pos hd0]
  let T : Finset ℕ :=
    if k ≤ n - 3 * r then Finset.Icc (n - 3 * r + 2) m
    else (Finset.Icc (n - 3 * r + 1) m).erase k
  have hT_sub : T ⊆ (Finset.Icc 1 m).erase k := by
    intro i hi; dsimp [T] at hi; split_ifs at hi with hk3
    · rw [Finset.mem_Icc] at hi
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hi.2⟩⟩
    · have := Finset.mem_erase.mp hi; rw [Finset.mem_Icc] at this
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_Icc.mpr ⟨by omega, this.2.2⟩⟩
  have hT_card : T.card = 2 * r := by
    dsimp [T]; split_ifs with hk3
    · rw [Nat.card_Icc]; dsimp [m]; omega
    · have hkmem : k ∈ Finset.Icc (n - 3 * r + 1) m := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
      rw [Finset.card_erase_of_mem hkmem, Nat.card_Icc]; dsimp [m]; omega
  let U : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 + 1 ∈ T
  have hU_mem : ∀ {i}, i ∈ T → 1 ≤ i ∧ i ≤ n := fun hi ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_erase.mp (hT_sub hi)).2
    exact ⟨this.1, this.2.trans (by dsimp [m]; omega)⟩
  have hU_card : U.card = 2 * r := by
    rw [← hT_card]
    refine Finset.card_bij (fun j _ ↦ j.1 + 1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := hU_mem hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp; rwa [Nat.sub_add_cancel hi1]⟩,
        by dsimp; exact Nat.sub_add_cancel hi1⟩
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let Z : Fin n → ExpResampleSample n → ℝ :=
    fun j ω ↦ ((n - j.1 : ℝ) ^ 2) * expStep (n := n) (j.1 + 1) ω
  let G : ExpResampleSample n → ℝ := fun ω ↦ ∑ j ∈ U, Z j ω
  have hZ_ind : iIndepFun Z (expResampleMeasure n) :=
    (iIndepFun_expStep n).comp (fun j x ↦ ((n - j.1 : ℝ) ^ 2) * x) fun j ↦ measurable_const_mul _
  have hZ_law : ∀ j ∈ U, HasLaw (Z j) (gammaMeasure 1 1) (expResampleMeasure n) := fun j _ ↦ by
    have hj_pos : (0 : ℝ) < (n - j.1 : ℝ) ^ 2 := by
      have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2; positivity
    have hstep_law : HasLaw (expStep (n := n) (j.1 + 1)) (expMeasure ((n - j.1 : ℝ) ^ 2))
        (expResampleMeasure n) := by
      have h1 := hasLaw_expStep (n := n) (k := j.1 + 1) (by omega) (by omega)
      have hcast : (((n - (j.1 + 1) + 1 : ℕ) : ℝ) ^ 2) = (n - j.1 : ℝ) ^ 2 := by
        rw [show n - (j.1 + 1) + 1 = n - j.1 by omega, Nat.cast_sub j.2.le]
      rwa [hcast] at h1
    have hscaled : HasLaw (Z j) ((expMeasure ((n - j.1 : ℝ) ^ 2)).map (((n - j.1 : ℝ) ^ 2) * ·))
        (expResampleMeasure n) :=
      (hasLaw_map (measurable_const_mul _).aemeasurable).comp hstep_law
    rwa [TauCeti.Probability.expMeasure_map_const_mul hj_pos, div_self hj_pos.ne'] at hscaled
  have hG_law : HasLaw G (gammaMeasure (2 * (r : ℝ)) 1) (expResampleMeasure n) := by
    have h := hZ_ind.hasLaw_sum_gammaMeasure (s := U) one_pos hU_ne (fun _ _ ↦ one_pos) hZ_law
    have hshape : (∑ _ ∈ U, (1 : ℝ)) = 2 * (r : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hU_card]; push_cast; ring
    rwa [hshape] at h
  have hG_ae_pos : ∀ᵐ ω ∂expResampleMeasure n, 0 < G ω :=
    (hG_law.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_gammaMeasure _ _)
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ measurable_expStep i
  have hG_eq_T : ∀ ω, G ω = ∑ i ∈ T, (((n - i + 1 : ℕ) : ℝ) ^ 2) * expStep (n := n) i ω := by
    intro ω; dsimp [G, Z]
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) fun j _ ↦ ?_
    · obtain ⟨hi1, hin⟩ := hU_mem hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; rwa [Nat.sub_add_cancel hi1]⟩,
        by dsimp; exact Nat.sub_add_cancel hi1⟩
    · rw [show n - (j.1 + 1) + 1 = n - j.1 by omega, Nat.cast_sub j.2.le]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hG_le_S : ∀ᵐ ω ∂expResampleMeasure n, G ω ≤ ((3 * r : ℕ) : ℝ) ^ 2 * S ω := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i] with ω hω
    rw [hG_eq_T ω]
    have h1 : ∑ i ∈ T, (((n - i + 1 : ℕ) : ℝ) ^ 2) * expStep (n := n) i ω ≤
        ∑ i ∈ T, ((3 * r : ℕ) : ℝ) ^ 2 * expStep (n := n) i ω := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) 2) (hω i)
      dsimp [T] at hi; split_ifs at hi with hk3
      · rw [Finset.mem_Icc] at hi; omega
      · have := Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2; omega
    have h2 : ∑ i ∈ T, expStep (n := n) i ω ≤ S ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ ↦ hω i
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hS_ae_pos : ∀ᵐ ω ∂expResampleMeasure n, 0 < S ω := by
    filter_upwards [hG_ae_pos, hG_le_S] with ω hG hle
    have hpos : 0 < ((3 * r : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hdom_le : ∀ᵐ ω ∂expResampleMeasure n,
      (S ω) ^ (-α) ≤ ((3 * r : ℕ) : ℝ) ^ (2 * α) * (G ω) ^ (-α) := by
    filter_upwards [hG_ae_pos, hS_ae_pos, hG_le_S] with ω hG _ hle
    have hpos3 : (0 : ℝ) < ((3 * r : ℕ) : ℝ) := by positivity
    have hSG := (div_le_iff₀' (sq_pos_of_pos hpos3)).mpr hle
    have hrpow : (S ω) ^ (-α) ≤ (G ω / ((3 * r : ℕ) : ℝ) ^ 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hG (sq_pos_of_pos hpos3)) hSG (neg_nonpos.mpr hα_pos.le)
    refine hrpow.trans_eq ?_
    rw [Real.div_rpow hG.le (sq_nonneg _), div_eq_mul_inv, ← Real.rpow_neg (sq_nonneg _),
      neg_neg, ← Real.rpow_natCast ((3 * r : ℕ) : ℝ) 2, ← Real.rpow_mul hpos3.le, Nat.cast_ofNat]
    ring
  have hnr_lt : -(2 * (r : ℝ)) < -α := by
    have : (2 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
    linarith
  have hint_g : Integrable (fun x : ℝ ↦ x ^ (-α)) (gammaMeasure (2 * (r : ℝ)) 1) :=
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff (by positivity) one_pos (-α)).mpr hnr_lt
  have hint_G : Integrable (fun ω ↦ (G ω) ^ (-α)) (expResampleMeasure n) := by
    simpa only [Function.comp_def] using hG_law.integrable_comp hint_g
  have hint_S : Integrable (fun ω ↦ (S ω) ^ (-α)) (expResampleMeasure n) := by
    refine (hint_G.const_mul (((3 * r : ℕ) : ℝ) ^ (2 * α))).mono'
      (hS_meas.pow_const (-α)).aestronglyMeasurable ?_
    filter_upwards [hS_ae_pos, hdom_le] with ω hS _
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hS.le _)]
  refine ⟨hint_S, hS_ae_pos, ?_⟩
  have heval_G : ∫ ω, (G ω) ^ (-α) ∂expResampleMeasure n =
      Real.Gamma (2 * (r : ℝ) - α) / Real.Gamma (2 * (r : ℝ)) := by
    have hcomp := hG_law.integral_comp hint_g.aestronglyMeasurable
    simp only [Function.comp_def] at hcomp
    rw [hcomp, TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) one_pos hnr_lt,
      Real.one_rpow, one_mul, sub_eq_add_neg]
  have h3r_pow : ((3 * r : ℕ) : ℝ) ^ (2 * α) = 3 ^ (2 * α) * (r : ℝ) ^ (2 * α) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc ∫ ω, (S ω) ^ (-α) ∂expResampleMeasure n
      ≤ ∫ ω, ((3 * r : ℕ) : ℝ) ^ (2 * α) * (G ω) ^ (-α) ∂expResampleMeasure n :=
        integral_mono_ae hint_S (hint_G.const_mul _) hdom_le
    _ = ((3 * r : ℕ) : ℝ) ^ (2 * α) *
          (Real.Gamma (2 * (r : ℝ) - α) / Real.Gamma (2 * (r : ℝ))) := by
        rw [integral_const_mul, heval_G]
    _ ≤ (3 ^ (2 * α) * (r : ℝ) ^ (2 * α)) * (C_Γ * (r : ℝ) ^ (-α)) := by
        rw [h3r_pow]; exact mul_le_mul_of_nonneg_left (hΓ r hr) (by positivity)
    _ = (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α := by
        rw [show (3 ^ (2 * α) * (r : ℝ) ^ (2 * α)) * (C_Γ * (r : ℝ) ^ (-α)) =
            (3 ^ (2 * α) * C_Γ) * ((r : ℝ) ^ (2 * α) * (r : ℝ) ^ (-α)) by ring,
          ← Real.rpow_add hr_pos, show 2 * α + -α = α by ring]

/-- Lemma 4.5: for $d > 1$, there exists $C > 0$ such that
$\mathrm{Var}(\widetilde{Y}_{n-r+1}) \le C r^{-1 - 2/d}$ for all $n, r \in \mathbb{N}$ with
$1 \le r$ and $3 r \le n$. -/
theorem variance_weibullMatchedCost_le {d : ℝ} (hd : 1 < d) :
    ∃ C > 0, ∀ (n r : ℕ), 1 ≤ r → 3 * r ≤ n →
      Var[weibullMatchedCost (n := n) d (n - r + 1); expResampleMeasure n] ≤
        C * (r : ℝ) ^ (-1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  let α : ℝ := 2 * (1 - 1 / d)
  have hα0 : 0 < α := by dsimp [α]; linarith [(div_lt_one hd0).mpr hd]
  have hα2 : α < 2 := by dsimp [α]; linarith [div_pos one_pos hd0]
  obtain ⟨C_Γ, hC_Γ, hΓ⟩ := gamma_sub_div_gamma_le hα0 hα2
  let C : ℝ := (8 / (3 * d ^ 2)) * (3 : ℝ) ^ (2 * α) * C_Γ
  refine ⟨C, by positivity, fun n r hr h3r ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let m : ℕ := m' + 1 - r + 1
  have hmn : m ≤ m' + 1 := by dsimp [m]; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hes := variance_weibullMatchedCost_le_half_sum_resampled (n := m' + 1) (m := m) hd0 hmn
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      ∫ ω, (weibullMatchedCost (n := m' + 1) d m ω -
        weibullMatchedCost (n := m' + 1) d m (expSwap (m' + 1) k ω)) ^ 2
          ∂expResampleMeasure (m' + 1) ≤
        (1 / d ^ 2) * (2 * (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹) *
          ((3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hkn : k ≤ m' + 1 := hkm.trans hmn
    let i₀ : Fin (m' + 1) := ⟨k - 1, by omega⟩
    let S : ExpResampleSample (m' + 1) → ℝ :=
      fun ω ↦ ∑ i ∈ (Finset.Icc 1 m).erase k, expStep i ω
    obtain ⟨hS_int, hS_ae_pos, hS_bound⟩ := tail_sub_rpow_integral_le hd C_Γ hΓ hr h3r hk1 hkm
    have hS_meas : Measurable (fun ω : ExpResampleSample (m' + 1) ↦ (S ω) ^ (-α)) :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_expStep i).pow_const (-α)
    have hdiff_meas : Measurable (fun ω ↦
        (expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2) :=
      ((measurable_expStep k).sub (measurable_expStepCopy k)).pow_const 2
    have hdiff_int : Integrable (fun ω ↦
        (expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2)
        (expResampleMeasure (m' + 1)) := by
      have hrate : (0 : ℝ) < ((m' + 1 - k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hX := (hasLaw_expStep (n := m' + 1) hk1 hkn).memLp
        (TauCeti.Probability.memLp_id_expMeasure hrate)
      have hY := (hasLaw_expStepCopy (n := m' + 1) hk1 hkn).memLp
        (TauCeti.Probability.memLp_id_expMeasure hrate)
      exact (hX.sub hY).integrable_sq
    have hind : IndepFun
        (fun ω ↦ (expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2)
        (fun ω ↦ (S ω) ^ (-α)) (expResampleMeasure (m' + 1)) := by
      let φ : ℝ × ExpSample (m' + 1) → ℝ := fun p ↦ (p.1 - p.2 i₀) ^ 2
      let ψ : ExpSample m' → ℝ := fun u ↦
        (∑ i ∈ (Finset.Icc 1 m).erase k,
          if hi : 1 ≤ i ∧ i ≤ m' + 1 then
            (i₀.insertNth (0 : ℝ) u : ExpSample (m' + 1)) ⟨i - 1, by omega⟩
          else 0) ^ (-α)
      have hφ_m : Measurable φ := by fun_prop
      have hins_m : Measurable
          (fun u : ExpSample m' ↦ (i₀.insertNth (0 : ℝ) u : ExpSample (m' + 1))) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀).symm.measurable.comp
          (measurable_const.prodMk measurable_id : Measurable fun u : ExpSample m' ↦ ((0 : ℝ), u))
      have hψ_m : Measurable ψ :=
        (Finset.measurable_sum _ fun i _ ↦ by
          by_cases hi : 1 ≤ i ∧ i ≤ m' + 1
          · have hfn : (fun u : ExpSample m' ↦ if hi' : 1 ≤ i ∧ i ≤ m' + 1 then
                (i₀.insertNth (0 : ℝ) u : ExpSample (m' + 1)) ⟨i - 1, by omega⟩ else 0) =
                (fun x : ExpSample (m' + 1) ↦ x ⟨i - 1, by omega⟩) ∘
                  (fun u ↦ (i₀.insertNth (0 : ℝ) u : ExpSample (m' + 1))) :=
              funext fun u ↦ by simp [hi]
            rw [hfn]; exact (measurable_pi_apply _).comp hins_m
          · simp [hi]).pow_const (-α)
      have hL : (fun ω ↦ (expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2) =
          φ ∘ fun ω ↦ (ω.1 i₀, ω.2) := funext fun ω ↦ by
        simp only [Function.comp_apply, φ, i₀, expStep_eq_of_mem hk1 hkn,
          expStepCopy_eq_of_mem hk1 hkn]
      have hR : (fun ω ↦ (S ω) ^ (-α)) =
          ψ ∘ fun ω ↦ fun j : Fin m' ↦ ω.1 (i₀.succAbove j) := by
        funext ω; simp only [Function.comp_apply, ψ, S]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
        have hin : i ≤ m' + 1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2.trans hmn
        have hne : (⟨i - 1, by omega⟩ : Fin (m' + 1)) ≠ i₀ := fun heq ↦ by
          have := Finset.ne_of_mem_erase hi
          have hval := congrArg Fin.val heq; dsimp [i₀] at hval; omega
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
        rw [expStep_eq_of_mem hi1 hin]
        simp [hi1, hin, ← ha, Fin.insertNth_apply_succAbove]
      rw [hL, hR]
      exact (indepFun_coord_prod_succAbove i₀).comp hφ_m hψ_m
    have hprod_int : Integrable (fun ω ↦ (1 / d ^ 2) *
          ((expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2 * (S ω) ^ (-α)))
        (expResampleMeasure (m' + 1)) :=
      (hind.integrable_mul hdiff_int hS_int).const_mul (1 / d ^ 2)
    have hLHS_int : Integrable (fun ω ↦ (weibullMatchedCost (n := m' + 1) d m ω -
          weibullMatchedCost (n := m' + 1) d m (expSwap (m' + 1) k ω)) ^ 2)
        (expResampleMeasure (m' + 1)) :=
      ((memLp_two_weibullMatchedCost hd0 (m' + 1) m).sub
        ((memLp_two_weibullMatchedCost hd0 (m' + 1) m).comp_measurePreserving
          (measurePreserving_expSwap (m' + 1) k))).integrable_sq
    have hpt_ae : ∀ᵐ ω ∂expResampleMeasure (m' + 1),
        (weibullMatchedCost (n := m' + 1) d m ω -
          weibullMatchedCost (n := m' + 1) d m (expSwap (m' + 1) k ω)) ^ 2 ≤
          (1 / d ^ 2) *
            ((expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2 * (S ω) ^ (-α)) := by
      filter_upwards [hS_ae_pos, ae_pos_expStep hk1 hkn, ae_pos_expStepCopy hk1 hkn] with
        ω hS hx hy
      have hY1 : expMatchedCost (n := m' + 1) m ω = S ω + expStep (n := m' + 1) k ω := by
        rw [expMatchedCost_def, ← Finset.sum_erase_add _ _ hk]
      have hY2 : expMatchedCost (n := m' + 1) m (expSwap (m' + 1) k ω) =
          S ω + expStepCopy (n := m' + 1) k ω := by
        rw [expMatchedCost_def, ← Finset.sum_erase_add _ _ hk]
        have hstep_k : expStep (n := m' + 1) k (expSwap (m' + 1) k ω) =
            expStepCopy (n := m' + 1) k ω := by
          rw [expStep_eq_of_mem hk1 hkn, expStepCopy_eq_of_mem hk1 hkn, expSwap_fst_apply hk1 hkn]
          simp
        have hsum_eq : ∑ i ∈ (Finset.Icc 1 m).erase k,
              expStep (n := m' + 1) i (expSwap (m' + 1) k ω) = S ω := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
          have hin : i ≤ m' + 1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2.trans hmn
          have hne_fin : (⟨i - 1, by omega⟩ : Fin (m' + 1)) ≠ ⟨k - 1, by omega⟩ := fun heq ↦ by
            have := Finset.ne_of_mem_erase hi
            have hval := congrArg Fin.val heq; dsimp at hval; omega
          rw [expStep_eq_of_mem hi1 hin, expStep_eq_of_mem hi1 hin, expSwap_fst_apply hk1 hkn]
          simp [hne_fin]
        rw [hstep_k, hsum_eq]
      rw [weibullMatchedCost_def, weibullMatchedCost_def, hY1, hY2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (rpow_sub_rpow_abs_le_mvt hd hS hx hy) 2
      rw [sq_abs] at hsq
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (S ω ^ _) 2, ← Real.rpow_mul hS.le,
        show -(1 - 1 / d) * (2 : ℕ) = -α by dsimp [α]; ring, one_div_pow, sq_abs]
      ring
    calc ∫ ω, (weibullMatchedCost (n := m' + 1) d m ω -
            weibullMatchedCost (n := m' + 1) d m (expSwap (m' + 1) k ω)) ^ 2
          ∂expResampleMeasure (m' + 1)
        ≤ ∫ ω, (1 / d ^ 2) *
            ((expStep (n := m' + 1) k ω - expStepCopy (n := m' + 1) k ω) ^ 2 * (S ω) ^ (-α))
            ∂expResampleMeasure (m' + 1) := integral_mono_ae hLHS_int hprod_int hpt_ae
      _ = (1 / d ^ 2) * (2 * (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹) *
            (∫ ω, (S ω) ^ (-α) ∂expResampleMeasure (m' + 1)) := by
          rw [integral_const_mul, hind.integral_fun_mul_eq_mul_integral
            hdiff_meas.aestronglyMeasurable hS_meas.aestronglyMeasurable,
            integral_sq_expStep_sub_expStepCopy hk1 hkn]; ring
      _ ≤ (1 / d ^ 2) * (2 * (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹) *
            ((3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hS_bound (by positivity)
  have hsum_terms : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m,
      ∫ ω, (weibullMatchedCost (n := m' + 1) d m ω -
        weibullMatchedCost (n := m' + 1) d m (expSwap (m' + 1) k ω)) ^ 2
          ∂expResampleMeasure (m' + 1) ≤
      ((1 / d ^ 2) * (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) *
        ∑ k ∈ Finset.Icc 1 m, (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    have h1 := Finset.sum_le_sum hterm
    rw [show ∑ k ∈ Finset.Icc 1 m, (1 / d ^ 2) * (2 * (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹) *
        ((3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) =
        2 * ((1 / d ^ 2) * (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) *
          ∑ k ∈ Finset.Icc 1 m, (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring] at h1
    linarith
  have hreidx : ∑ k ∈ Finset.Icc 1 m, (((m' + 1 - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ =
      ∑ j ∈ Finset.Icc r (m' + 1), (((j : ℝ) ^ 4)⁻¹) :=
    Finset.sum_bij (fun k _ ↦ m' + 1 - k + 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; dsimp [m] at hk; omega))
      (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; dsimp [m] at h₁ h₂; omega)
      (fun j hj ↦ ⟨m' + 1 - j + 1,
        Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; dsimp [m]; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ rfl
  have hsum4 := hreidx ▸ sum_Icc_inv_pow_four_le r (m' + 1) hr
  have hcomb : ((1 / d ^ 2) * (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) *
      ((8 / 3 : ℝ) * (r : ℝ) ^ (-3 : ℝ)) = C * (r : ℝ) ^ (-1 - 2 / d) := by
    rw [show ((1 / d ^ 2) * (3 ^ (2 * α) * C_Γ) * (r : ℝ) ^ α) *
          ((8 / 3 : ℝ) * (r : ℝ) ^ (-3 : ℝ)) =
        C * ((r : ℝ) ^ α * (r : ℝ) ^ (-3 : ℝ)) by dsimp [C]; ring,
      ← Real.rpow_add hr_pos, show α + -3 = -1 - 2 / d by dsimp [α]; ring]
  exact hes.trans (hsum_terms.trans
    ((mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq hcomb))

/-! ### Lemma 4.4: Expensive-Edge Variance Across All Regimes -/

private lemma expensiveCost_eq_sum_sub {d : ℝ} {n κ : ℕ} (hκn : κ ≤ n)
    (ω : ExpResampleSample n) :
    expensiveCost (n := n) d κ ω =
      ∑ r ∈ Finset.Icc 1 κ, weibullMatchedCost (n := n) d (n - r + 1) ω := by
  rw [expensiveCost_def, bulkCutoff_def]
  symm
  refine Finset.sum_bij (fun r _ ↦ n - r + 1)
    (fun r hr ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega))
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun k hk ↦ ⟨n - k + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    fun _ _ ↦ rfl

private lemma variance_expensiveCost_le_const_mul_sum_sq {d : ℝ} (hd : 1 < d) :
    ∃ C₀ > 0, ∀ (n κ : ℕ), 3 * κ ≤ n →
      Var[expensiveCost (n := n) d κ; expResampleMeasure n] ≤
        C₀ * (∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d)) ^ 2 := by
  have hd0 : 0 < d := by linarith
  obtain ⟨C₀, hC₀_pos, hvar_r⟩ := variance_weibullMatchedCost_le hd
  refine ⟨C₀, hC₀_pos, fun n κ h3κ ↦ ?_⟩
  have hκn : κ ≤ n := by omega
  have hexp : expensiveCost (n := n) d κ =
      fun ω ↦ ∑ r ∈ Finset.Icc 1 κ, weibullMatchedCost (n := n) d (n - r + 1) ω :=
    funext (expensiveCost_eq_sum_sub hκn)
  rw [hexp]
  have hmink := variance_fun_sum_le_sq_sum_sqrt (Finset.Icc 1 κ)
    (fun r _ ↦ memLp_two_weibullMatchedCost hd0 n (n - r + 1))
  have hterm : ∀ r ∈ Finset.Icc 1 κ,
      Real.sqrt (Var[weibullMatchedCost (n := n) d (n - r + 1); expResampleMeasure n]) ≤
        Real.sqrt C₀ * (r : ℝ) ^ (-1 / 2 - 1 / d) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have h3r : 3 * r ≤ n := by have := (Finset.mem_Icc.mp hr).2; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    refine (Real.sqrt_le_sqrt (hvar_r n r hr1 h3r)).trans_eq ?_
    rw [Real.sqrt_mul hC₀_pos.le]
    simp_rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hr_pos.le]
    congr 2; ring
  have hsum_le : ∑ r ∈ Finset.Icc 1 κ,
      Real.sqrt (Var[weibullMatchedCost (n := n) d (n - r + 1); expResampleMeasure n]) ≤
      Real.sqrt C₀ * ∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  calc Var[fun ω ↦ ∑ r ∈ Finset.Icc 1 κ, weibullMatchedCost (n := n) d (n - r + 1) ω;
          expResampleMeasure n]
      ≤ (∑ r ∈ Finset.Icc 1 κ,
          Real.sqrt (Var[weibullMatchedCost (n := n) d (n - r + 1); expResampleMeasure n])) ^ 2 :=
        hmink
    _ ≤ (Real.sqrt C₀ * ∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2
    _ = C₀ * (∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC₀_pos.le]

private lemma rpow_sub_one_le_mvt_local {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≤ 1) {j : ℕ}
    (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤
      -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ q) _
    (by exact_mod_cast Nat.lt_succ_self j : (j : ℝ) < ((j + 1 : ℕ) : ℝ))
    (fun x hx ↦ (Real.continuousAt_rpow_const x q
      (Or.inl (lt_of_lt_of_le hj_pos hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hj_pos hx.1).ne'))
  rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hslope
  calc ((j + 1 : ℕ) : ℝ) ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hj_pos hc.1) hc.2.le (sub_nonpos.mpr hq1)
    _ = (1 / q) * (q * c ^ (q - 1)) := by field_simp
    _ = -(1 / q) * (j : ℝ) ^ q - (-(1 / q) * ((j + 1 : ℕ) : ℝ) ^ q) := by rw [hslope]; ring

private lemma sum_Icc_succ_le_sub_local {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℝ)
    (hterm : ∀ j : ℕ, a ≤ j → j < b → f (j + 1) ≤ g j - g (j + 1)) :
    ∑ j ∈ Finset.Icc (a + 1) b, f j ≤ g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [ih fun j hj1 hj2 ↦ hterm j hj1 (by omega), hterm b hab (Nat.lt_succ_self b)]

/-- Lemma 4.4 (`\label{LvarL}`, regime $1 < d < 2$): there exists $C > 0$ such that
$\mathrm{Var}(W_{n,3}) \le C$ for all $n, \kappa$ with $1 \le \kappa$ and $3\kappa \le n$. -/
theorem variance_expensiveCost_le_const {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) :
    ∃ C > 0, ∀ (n κ : ℕ), 1 ≤ κ → 3 * κ ≤ n →
      Var[expensiveCost (n := n) d κ; expResampleMeasure n] ≤ C := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 / 2 - 1 / d
  have hq_neg : q < 0 := by
    have : (1 / 2 : ℝ) < 1 / d := one_div_lt_one_div_of_lt hd0 hd2
    dsimp [q]; linarith
  obtain ⟨C₀, hC₀_pos, hvar⟩ := variance_expensiveCost_le_const_mul_sum_sq hd1
  let B : ℝ := 1 - 1 / q
  have hB_pos : 0 < B := by dsimp [B]; linarith [div_neg_of_pos_of_neg one_pos hq_neg]
  refine ⟨C₀ * B ^ 2, by positivity, fun n κ hκ h3κ ↦ ?_⟩
  have hsplit : Finset.Icc 1 κ = insert 1 (Finset.Icc 2 κ) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 κ := by simp
  have hsum_tail : ∑ r ∈ Finset.Icc 2 κ, (r : ℝ) ^ (-1 / 2 - 1 / d) ≤ -(1 / q) := by
    have hle := sum_Icc_succ_le_sub_local hκ (fun r ↦ (r : ℝ) ^ (-1 / 2 - 1 / d))
      (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j hj _ ↦ by
        rw [show (-1 / 2 - 1 / d : ℝ) = q - 1 by dsimp [q]; ring]
        exact rpow_sub_one_le_mvt_local hq_neg.ne (by linarith) hj
    have hnn : 0 ≤ -(1 / q) * (κ : ℝ) ^ q := mul_nonneg
      (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one hq_neg.le))
      (Real.rpow_nonneg (Nat.cast_nonneg κ) _)
    rw [Nat.cast_one, Real.one_rpow, mul_one] at hle; linarith
  have hsum_le : ∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d) ≤ B := by
    rw [hsplit, Finset.sum_insert hnot, Nat.cast_one, Real.one_rpow]; dsimp [B]; linarith
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hsum_le 2
  exact (hvar n κ h3κ).trans (mul_le_mul_of_nonneg_left hsq hC₀_pos.le)

/-- Lemma 4.4 (`\label{LvarL}`, regime $d = 2$): there exists $C > 0$ such that
$\mathrm{Var}(W_{n,3}) \le C (\log \kappa)^2$ for all $n, \kappa$ with $2 \le \kappa$ and
$3\kappa \le n$. -/
theorem variance_expensiveCost_le_log_sq :
    ∃ C > 0, ∀ (n κ : ℕ), 2 ≤ κ → 3 * κ ≤ n →
      Var[expensiveCost (n := n) 2 κ; expResampleMeasure n] ≤ C * (Real.log (κ : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hvar⟩ := variance_expensiveCost_le_const_mul_sum_sq one_lt_two
  let K : ℝ := 1 + (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ * K ^ 2, by dsimp [K]; positivity, fun n κ hκ h3κ ↦ ?_⟩
  have hsplit : Finset.Icc 1 κ = insert 1 (Finset.Icc 2 κ) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have htail : ∑ r ∈ Finset.Icc 2 κ, (r : ℝ) ^ (-1 / 2 - 1 / (2 : ℝ)) ≤ Real.log (κ : ℝ) := by
    have hle := sum_Icc_succ_le_sub_local (by omega : 1 ≤ κ)
      (fun r ↦ (r : ℝ) ^ (-1 / 2 - 1 / (2 : ℝ))) (fun j ↦ -Real.log (j : ℝ)) fun j hj _ ↦ by
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
        rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
        have hinv : ((j + 1 : ℕ) : ℝ) ^ (-1 / 2 - 1 / (2 : ℝ)) =
            1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          rw [show (-1 / 2 - 1 / (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
          push_cast; field_simp; ring
        linarith
    rw [Nat.cast_one, Real.log_one] at hle; linarith
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (κ : ℝ) := by
    rw [← inv_mul_cancel₀ hlog2_pos.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hκ))
      (inv_nonneg.mpr hlog2_pos.le)
  have hsum_le : ∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / (2 : ℝ)) ≤
      K * Real.log (κ : ℝ) := by
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    dsimp [K]; linarith
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hsum_le 2
  rw [mul_pow] at hsq
  exact (hvar n κ h3κ).trans ((mul_le_mul_of_nonneg_left hsq hC₀_pos.le).trans_eq (by ring))

/-- Lemma 4.4 (`\label{LvarL}`, regime $d > 2$): there exists $C > 0$ such that
$\mathrm{Var}(W_{n,3}) \le C \kappa^{1 - 2/d}$ for all $n, \kappa$ with $1 \le \kappa$ and
$3\kappa \le n$. -/
theorem variance_expensiveCost_le_rpow {d : ℝ} (hd : 2 < d) :
    ∃ C > 0, ∀ (n κ : ℕ), 1 ≤ κ → 3 * κ ≤ n →
      Var[expensiveCost (n := n) d κ; expResampleMeasure n] ≤ C * (κ : ℝ) ^ (1 - 2 / d) := by
  have hd0 : 0 < d := by linarith
  let q : ℝ := 1 / 2 - 1 / d
  have hq_pos : 0 < q := by
    have : 1 / d < (1 / 2 : ℝ) := one_div_lt_one_div_of_lt (by positivity) hd
    dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith [div_pos one_pos hd0]
  obtain ⟨C₀, hC₀_pos, hvar⟩ := variance_expensiveCost_le_const_mul_sum_sq (d := d) (by linarith)
  refine ⟨C₀ / q ^ 2, by positivity, fun n κ _ h3κ ↦ ?_⟩
  have hsum_le : ∑ r ∈ Finset.Icc 1 κ, (r : ℝ) ^ (-1 / 2 - 1 / d) ≤ (1 / q) * (κ : ℝ) ^ q := by
    have hle := sum_Icc_succ_le_sub_local (Nat.zero_le κ)
      (fun r ↦ (r : ℝ) ^ (-1 / 2 - 1 / d)) (fun j ↦ -(1 / q) * (j : ℝ) ^ q) fun j _ _ ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rw [Nat.zero_add, Nat.cast_one, Real.one_rpow, Real.one_rpow, Nat.cast_zero,
            Real.zero_rpow hq_pos.ne', mul_zero, mul_one, zero_sub, neg_neg]
          exact (one_le_div hq_pos).mpr hq_lt1.le
        · rw [show (-1 / 2 - 1 / d : ℝ) = q - 1 by dsimp [q]; ring]
          exact rpow_sub_one_le_mvt_local hq_pos.ne' hq_lt1.le hj_pos
    rw [Nat.zero_add, Nat.cast_zero, Real.zero_rpow hq_pos.ne', mul_zero, zero_sub,
      neg_mul, neg_neg] at hle
    exact hle
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hsum_le 2
  have hκ_sq : ((κ : ℝ) ^ q) ^ 2 = (κ : ℝ) ^ (1 - 2 / d) := by
    rw [← Real.rpow_natCast ((κ : ℝ) ^ q) 2, ← Real.rpow_mul (Nat.cast_nonneg κ)]
    congr 1; dsimp [q]; ring
  rw [mul_pow, hκ_sq] at hsq
  exact (hvar n κ h3κ).trans ((mul_le_mul_of_nonneg_left hsq hC₀_pos.le).trans_eq
    (by rw [one_div_pow]; ring))

/-- Vanishing of the log-rescaled variance $\mathrm{Var}(W_{n,3}) / \log n \to 0$ when $d = 2$,
$\kappa_n \to \infty$, $\kappa_n / n \to 0$, and $(\log \kappa_n)^2 / \log n \to 0$. -/
theorem tendsto_variance_expensiveCost_div_log_zero {κ : ℕ → ℕ}
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hκ_log_sq : Tendsto (fun n ↦ (Real.log (κ n : ℝ)) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      Var[expensiveCost (n := n) 2 (κ n); expResampleMeasure n] / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hvar⟩ := variance_expensiveCost_le_log_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hκ_log_sq.const_mul C)
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (variance_nonneg _ _) (Real.log_natCast_nonneg n)) ?_
  filter_upwards [eventually_ge_atTop 2, hκ_top.eventually_ge_atTop 2,
    hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn2 hκ2 hκ_ratio
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h3κn : 3 * κ n ≤ n := by
    have hlt : 3 * (κ n : ℝ) < (n : ℝ) := by linarith [(div_lt_iff₀ hn_pos).mp hκ_ratio]
    exact_mod_cast hlt.le
  exact (div_le_div_of_nonneg_right (hvar n (κ n) (Nat.ofNat_le_cast.mp hκ2) h3κn)
    hlog_pos.le).trans_eq (by ring)

end Papers.arxiv_2510_22701
