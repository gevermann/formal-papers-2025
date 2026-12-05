module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2505_08957.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): Importance Sampling, Claims 5.4–5.5, and Rejection Sampling

Formalization of the importance-sampling and rejection-sampling lemmas in Section 5 (L902–1036)
of Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`):
- **Lemma 5.1 (`lemma_general`)**: General importance-sampling Chebyshev bound for `t` i.i.d.
  samples drawn from an `f`-Chamfer distribution `P` with `h`-approximate distances.
- **Conditions 5.2 & 5.3 (`QuadTreeSucceeds`, `QuadTreeSucceedsOn`, `TournamentSucceeds`,
  `TournamentPointwiseSucceeds`)**.
- **Claim 5.4 (`claim_P`, `claim_P_on_event`)**: Markov's inequality yields a
  `(1 / (50 D))`-Chamfer distribution with probability `≥ 9 / 10` (or `≥ μ.real G - 1 / 10` on
  Theorem 3.5's event `G`).
- **Claim 5.5 (`claim_D'`)**: With `q ≥ 10^4 D`, `Pr[D' ≥ CH / 2] ≥ 9 / 10` conditioned on
  Claim 5.4.
- **Lemma 5.6 (`lemma_size`)**: Chebyshev lower-tail bound for the number of accepted rejection
  samples (repairing the paper's Markov citation on L1016).
- **Lemma 5.7 (`lemma_equivalent`, `rejTrial_eq_bernoulli_bind`, `extractFirstS_prob_eq`)**:
  Exact i.i.d. `(1/2)`-Chamfer law `Q(a) = D'(a) / ∑ D'(a₀)` for accepted rejection samples under
  a deterministic upper bound `M` (repairing the data-dependent `M` in Figure 3 Line 4).

## Main definitions

* `Papers.arxiv_2505_08957.pmfExpect`, `weightsToPMF`, `bernoulliPMF`, `rejTrial`,
  `firstTrueIndices`, `extractFirstS`, `importanceEst`.
* `Papers.arxiv_2505_08957.QuadTreeSucceeds`, `QuadTreeSucceedsOn`, `TournamentSucceeds`,
  `TournamentPointwiseSucceeds`.

## Main results

* `Papers.arxiv_2505_08957.lemma_general` (Lemma 5.1).
* `Papers.arxiv_2505_08957.claim_P`, `claim_P_on_event` (Claim 5.4), `claim_D'` (Claim 5.5).
* `Papers.arxiv_2505_08957.lemma_size` (Lemma 5.6), `lemma_equivalent` (Lemma 5.7),
  `extractFirstS_prob_eq`.
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Finite-PMF Expectation, Variance, Chebyshev, and I.I.D. Moment Identities -/

/-- Real-valued expectation of `g` under a finite `PMF`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * g a

/-- Definitional sum formula for `pmfExpect`. -/
theorem pmfExpect_eq {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) :
    pmfExpect μ g = ∑ a : α, (μ a).toReal * g a := by rfl

/-- Total real probability mass of a finite `PMF` equals `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑ a : α, μ a = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact μ.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Expectation of a constant under a finite `PMF`. -/
theorem pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Linearity of `pmfExpect` under addition. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun a ↦ g₁ a + g₂ a) = pmfExpect μ g₁ + pmfExpect μ g₂ := by
  unfold pmfExpect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

/-- Linearity of `pmfExpect` under subtraction. -/
theorem pmfExpect_sub {α : Type*} [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun a ↦ g₁ a - g₂ a) = pmfExpect μ g₁ - pmfExpect μ g₂ := by
  unfold pmfExpect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib (f := fun a ↦ (μ a).toReal * g₁ a)
    (g := fun a ↦ (μ a).toReal * g₂ a)

/-- Linearity of `pmfExpect` under left scalar multiplication. -/
theorem pmfExpect_mul_left {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    pmfExpect μ (fun a ↦ c * g a) = c * pmfExpect μ g := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Monotonicity of `pmfExpect`. -/
theorem pmfExpect_mono {α : Type*} [Fintype α] (μ : PMF α) {g₁ g₂ : α → ℝ}
    (h : ∀ a, g₁ a ≤ g₂ a) : pmfExpect μ g₁ ≤ pmfExpect μ g₂ :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Markov's inequality for a nonnegative function on a finite `PMF`. -/
theorem pmf_markov {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) {τ : ℝ} (hτ : 0 < τ) :
    (μ.toOuterMeasure {a | τ ≤ g a}).toReal ≤ pmfExpect μ g / τ := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, le_div_iff₀ hτ, Finset.sum_mul]
  unfold pmfExpect
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with ha
  · exact mul_le_mul_of_nonneg_left ha ENNReal.toReal_nonneg
  · rw [zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hg a)

/-- Chebyshev's inequality for a finite `PMF`. -/
theorem pmf_chebyshev {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) (m : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (μ.toOuterMeasure {a | δ ≤ |g a - m|}).toReal ≤
      pmfExpect μ (fun a ↦ (g a - m) ^ 2) / δ ^ 2 := by
  have hsub : {a | δ ≤ |g a - m|} ⊆ {a | δ ^ 2 ≤ (g a - m) ^ 2} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc δ ^ 2 ≤ |g a - m| ^ 2 := pow_le_pow_left₀ hδ.le ha 2
      _ = (g a - m) ^ 2 := sq_abs _
  have hmono : (μ.toOuterMeasure {a | δ ≤ |g a - m|}).toReal ≤
      (μ.toOuterMeasure {a | δ ^ 2 ≤ (g a - m) ^ 2}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono hsub)
  exact le_trans hmono (pmf_markov μ (fun a ↦ sq_nonneg _) (sq_pos_of_pos hδ))

/-- Expectation of a single coordinate under `Cslib.Probability.PMF.iid P t`. -/
theorem pmfExpect_iid_eval {α : Type*} [Fintype α] (P : PMF α) {t : ℕ} (i : Fin t) (φ : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.iid P t) (fun x ↦ φ (x i)) = pmfExpect P φ := by
  unfold pmfExpect
  have hprod_toReal : ∀ x : Fin t → α,
      ((Cslib.Probability.PMF.iid P t) x).toReal = ∏ k : Fin t, (P (x k)).toReal := fun x ↦ by
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
  simp_rw [hprod_toReal]
  have hrew : ∀ x : Fin t → α,
      (∏ k : Fin t, (P (x k)).toReal) * φ (x i) =
      ∏ k : Fin t, (P (x k)).toReal * (if k = i then φ (x k) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [Finset.prod_ite_eq']
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (k : Fin t) (a : α) ↦
    (P a).toReal * (if k = i then φ a else 1))]
  have hterm : ∀ k : Fin t,
      (∑ a : α, (P a).toReal * (if k = i then φ a else 1)) =
      if k = i then ∑ a : α, (P a).toReal * φ a else 1 := by
    intro k
    by_cases hk : k = i
    · simp [hk]
    · simp [hk, pmf_sum_toReal_eq_one]
  simp_rw [hterm]
  simp [Finset.prod_ite_eq']

/-- Independence of distinct coordinates `i ≠ j` under `Cslib.Probability.PMF.iid P t`. -/
theorem pmfExpect_iid_mul_ne {α : Type*} [Fintype α] (P : PMF α) {t : ℕ} {i j : Fin t}
    (hij : i ≠ j) (φ : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.iid P t) (fun x ↦ φ (x i) * φ (x j)) =
      (pmfExpect P φ) ^ 2 := by
  unfold pmfExpect
  have hprod_toReal : ∀ x : Fin t → α,
      ((Cslib.Probability.PMF.iid P t) x).toReal = ∏ k : Fin t, (P (x k)).toReal := fun x ↦ by
    rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
  simp_rw [hprod_toReal]
  have hrew : ∀ x : Fin t → α,
      (∏ k : Fin t, (P (x k)).toReal) * (φ (x i) * φ (x j)) =
      ∏ k : Fin t, (P (x k)).toReal *
        (if k = i then φ (x k) else if k = j then φ (x k) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    simp only [hij.symm, ↓reduceIte]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then φ (x k) else if k = j then φ (x k) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, mul_one]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (k : Fin t) (a : α) ↦
    (P a).toReal * (if k = i then φ a else if k = j then φ a else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hi_eq : (∑ a : α, (P a).toReal * (if i = i then φ a else if i = j then φ a else 1)) =
      ∑ a : α, (P a).toReal * φ a := by simp
  have hj_eq : (∑ a : α, (P a).toReal * (if j = i then φ a else if j = j then φ a else 1)) =
      ∑ a : α, (P a).toReal * φ a := by simp [hij.symm]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      (∑ a : α, (P a).toReal * (if k = i then φ a else if k = j then φ a else 1)) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hk1, hk2, pmf_sum_toReal_eq_one]
  rw [hi_eq, hj_eq, hrest, mul_one, sq]

/-- Exact mean of the sample average of `t` i.i.d. draws from `P`. -/
theorem pmfExpect_iid_avg {α : Type*} [Fintype α] (P : PMF α) {t : ℕ} (ht : 1 ≤ t) (φ : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.iid P t) (fun x ↦ (∑ i : Fin t, φ (x i)) / (t : ℝ)) =
      pmfExpect P φ := by
  have hsum : pmfExpect (Cslib.Probability.PMF.iid P t) (fun x ↦ ∑ i : Fin t, φ (x i)) =
      (t : ℝ) * pmfExpect P φ := by
    rw [pmfExpect_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have heach : ∀ i : Fin t,
        ∑ x : Fin t → α, ((Cslib.Probability.PMF.iid P t) x).toReal * φ (x i) =
          pmfExpect P φ := fun i ↦ pmfExpect_iid_eval P i φ
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiv : (fun x : Fin t → α ↦ (∑ i : Fin t, φ (x i)) / (t : ℝ)) =
      fun x ↦ (t : ℝ)⁻¹ * ∑ i : Fin t, φ (x i) := by
    funext x; rw [div_eq_inv_mul]
  rw [hdiv, pmfExpect_mul_left, hsum]
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exact variance of the sample average of `t` i.i.d. draws from `P`:
`Var((1/t) ∑ φ(x_i)) = (E[φ^2] - E[φ]^2) / t`. -/
theorem pmfVar_iid_avg {α : Type*} [Fintype α] (P : PMF α) {t : ℕ} (ht : 1 ≤ t) (φ : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.iid P t)
        (fun x ↦ ((∑ i : Fin t, φ (x i)) / (t : ℝ) - pmfExpect P φ) ^ 2) =
      (pmfExpect P (fun a ↦ φ a ^ 2) - (pmfExpect P φ) ^ 2) / (t : ℝ) := by
  set μ := pmfExpect P φ
  let ψ : α → ℝ := fun a ↦ φ a - μ
  have hψ_mean : pmfExpect P ψ = 0 := by
    dsimp only [ψ]
    rw [pmfExpect_sub, pmfExpect_const, sub_self]
  have hψ_sq : pmfExpect P (fun a ↦ ψ a ^ 2) = pmfExpect P (fun a ↦ φ a ^ 2) - μ ^ 2 := by
    have hexp : (fun a ↦ ψ a ^ 2) = fun a ↦ φ a ^ 2 - 2 * μ * φ a + μ ^ 2 := by
      funext a; dsimp only [ψ]; ring
    rw [hexp, pmfExpect_add, pmfExpect_sub, pmfExpect_const,
      show (fun a ↦ 2 * μ * φ a) = fun a ↦ (2 * μ) * φ a from rfl, pmfExpect_mul_left]
    ring
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hdiff : ∀ x : Fin t → α,
      ((∑ i : Fin t, φ (x i)) / (t : ℝ) - μ) ^ 2 =
        ((t : ℝ) ^ 2)⁻¹ * (∑ i : Fin t, ∑ j : Fin t, ψ (x i) * ψ (x j)) := by
    intro x
    have h1 : (∑ i : Fin t, φ (x i)) / (t : ℝ) - μ = (∑ i : Fin t, ψ (x i)) / (t : ℝ) := by
      simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1, div_pow, div_eq_inv_mul]
    congr 1
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hdiff]
  rw [pmfExpect_mul_left]
  have hdouble : pmfExpect (Cslib.Probability.PMF.iid P t)
      (fun x ↦ ∑ i : Fin t, ∑ j : Fin t, ψ (x i) * ψ (x j)) =
      (t : ℝ) * pmfExpect P (fun a ↦ ψ a ^ 2) := by
    rw [pmfExpect_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have houter : ∀ i : Fin t,
        (∑ x : Fin t → α, ∑ j : Fin t,
          ((Cslib.Probability.PMF.iid P t) x).toReal * (ψ (x i) * ψ (x j))) =
        pmfExpect P (fun a ↦ ψ a ^ 2) := by
      intro i
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin t,
          (∑ x : Fin t → α,
            ((Cslib.Probability.PMF.iid P t) x).toReal * (ψ (x i) * ψ (x j))) =
          if j = i then pmfExpect P (fun a ↦ ψ a ^ 2) else 0 := by
        intro j
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, ← sq]
          exact pmfExpect_iid_eval P j (fun a ↦ ψ a ^ 2)
        · simp only [hij, ↓reduceIte]
          have hne : i ≠ j := Ne.symm hij
          have := pmfExpect_iid_mul_ne P hne ψ
          rw [hψ_mean, zero_pow (by norm_num)] at this
          exact this
      simp_rw [hinner]
      simp
    simp_rw [houter]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble, hψ_sq]
  field_simp

/-! ### Lemma 5.1: General Importance-Sampling Estimator Bound -/

/-- Importance-sampling Chamfer estimator from `t` samples `x : Fin t → {a // a ∈ A}`:
`CH̃ = (1 / t) * ∑_{i ∈ [t]} optTilde (x i) / P(x i)` (Lemma 5.1, L911). -/
noncomputable def importanceEst {d t : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (optTilde : {a // a ∈ A} → ℝ) (x : Fin t → {a // a ∈ A}) : ℝ :=
  (∑ i : Fin t, optTilde (x i) / (P (x i)).toReal) / (t : ℝ)

/-- Explicit sum formula for `importanceEst`. -/
theorem importanceEst_eq {d t : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (optTilde : {a // a ∈ A} → ℝ) (x : Fin t → {a // a ∈ A}) :
    importanceEst P optTilde x =
      (∑ i : Fin t, optTilde (x i) / (P (x i)).toReal) / (t : ℝ) := by rfl

/-- **Lemma 5.1 (`lemma_general`, Section 5, L908–929)**:
Let `P` be an `f`-Chamfer distribution on `A` (`0 < f`, `0 < CH(A, B)`), let `h ≥ 1`, and let
`optTilde : {a // a ∈ A} → ℝ` satisfy `opt_a ≤ optTilde a ≤ h * opt_a` for all `a ∈ A`. Then for
`t ≥ 1` i.i.d. samples from `P` and any `0 < κ < 1`,
`Pr[CH̃ ≤ (1 - κ) CH] + Pr[CH̃ ≥ (1 + κ) h CH] ≤ (h^2 / f - 1) / (t * κ^2)`. -/
theorem lemma_general {d t : ℕ} (ht : 1 ≤ t) {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (hCH : 0 < chamferDist A B hB) {f h κ : ℝ} (hf : 0 < f) (hh : 1 ≤ h)
    (hκ0 : 0 < κ)
    (P : PMF {a // a ∈ A}) (hP : IsChamferDist A B hB f P)
    (optTilde : {a // a ∈ A} → ℝ)
    (hopt : ∀ a : {a // a ∈ A}, optDist B hB a.1 ≤ optTilde a ∧ optTilde a ≤ h * optDist B hB a.1) :
    ((Cslib.Probability.PMF.iid P t).toOuterMeasure
        {x | importanceEst P optTilde x ≤ (1 - κ) * chamferDist A B hB}).toReal +
      ((Cslib.Probability.PMF.iid P t).toOuterMeasure
        {x | (1 + κ) * h * chamferDist A B hB ≤ importanceEst P optTilde x}).toReal ≤
      (h ^ 2 / f - 1) / ((t : ℝ) * κ ^ 2) := by
  set CH := chamferDist A B hB
  have hP_div : ∀ a : {a // a ∈ A}, f * optDist B hB a.1 ≤ (P a).toReal * CH := by
    intro a
    have h1 := (isChamferDist_iff_div hCH).mp hP a
    rw [mul_div_assoc', div_le_iff₀ hCH] at h1
    exact h1
  let φ : {a // a ∈ A} → ℝ := fun a ↦ optTilde a / (P a).toReal
  have hPφ : ∀ a : {a // a ∈ A}, (P a).toReal * φ a = optTilde a := by
    intro a
    by_cases hpa : (P a).toReal = 0
    · have hopt0 : optDist B hB a.1 = 0 := by
        have h1 := hP_div a
        rw [hpa, zero_mul] at h1
        have hnn := optDist_nonneg B hB a.1
        nlinarith
      have ht0 : optTilde a = 0 := by
        have ⟨hlo, hhi⟩ := hopt a
        rw [hopt0, mul_zero] at hhi
        rw [hopt0] at hlo
        linarith
      simp [φ, hpa, ht0]
    · dsimp only [φ]
      exact mul_div_cancel₀ _ hpa
  have hμ_eq : pmfExpect P φ = ∑ a : {a // a ∈ A}, optTilde a := by
    unfold pmfExpect
    exact Finset.sum_congr rfl fun a _ ↦ hPφ a
  have hCH_eq : CH = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
    dsimp only [CH]
    rw [chamferDist_eq_sum]
    exact (Finset.sum_attach A (fun a ↦ optDist B hB a)).symm
  have hμ_ge : CH ≤ pmfExpect P φ := by
    rw [hμ_eq, hCH_eq]
    exact Finset.sum_le_sum fun a _ ↦ (hopt a).1
  have hμ_le : pmfExpect P φ ≤ h * CH := by
    rw [hμ_eq, hCH_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ (hopt a).2
  have hsec : pmfExpect P (fun a ↦ φ a ^ 2) ≤ (h ^ 2 / f) * CH ^ 2 := by
    have hpt : ∀ a : {a // a ∈ A},
        (P a).toReal * φ a ^ 2 ≤ (h / f) * CH * optTilde a := by
      intro a
      by_cases hpa : (P a).toReal = 0
      · have hopt0 : optDist B hB a.1 = 0 := by
          have h1 := hP_div a; rw [hpa, zero_mul] at h1
          have := optDist_nonneg B hB a.1; nlinarith
        have ht0 : optTilde a = 0 := by
          have ⟨hlo, hhi⟩ := hopt a; rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
        simp [hpa, ht0]
      · have hpa_pos : 0 < (P a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpa)
        have hopt_nn : 0 ≤ optDist B hB a.1 := optDist_nonneg B hB a.1
        have hot_nn : 0 ≤ optTilde a := le_trans hopt_nn (hopt a).1
        have h1 : (P a).toReal * φ a ^ 2 = optTilde a ^ 2 / (P a).toReal := by
          dsimp only [φ]; field_simp
        rw [h1, div_le_iff₀ hpa_pos]
        have h2 := hP_div a
        have h3 : optTilde a ≤ h * optDist B hB a.1 := (hopt a).2
        have h4 : f * optTilde a ≤ h * ((P a).toReal * CH) := by nlinarith
        have h5 : optTilde a * (f * optTilde a) ≤ optTilde a * (h * ((P a).toReal * CH)) :=
          mul_le_mul_of_nonneg_left h4 hot_nn
        have hf_ne : f ≠ 0 := hf.ne'
        have h6 : (h / f) * CH * optTilde a * (P a).toReal =
            optTilde a * (h * ((P a).toReal * CH)) / f := by field_simp
        rw [h6, le_div_iff₀ hf]
        linarith
    calc pmfExpect P (fun a ↦ φ a ^ 2)
        ≤ ∑ a : {a // a ∈ A}, (h / f) * CH * optTilde a := Finset.sum_le_sum fun a _ ↦ hpt a
      _ = (h / f) * CH * ∑ a : {a // a ∈ A}, optTilde a := (Finset.mul_sum _ _ _).symm
      _ = (h / f) * CH * pmfExpect P φ := by rw [hμ_eq]
      _ ≤ (h / f) * CH * (h * CH) := mul_le_mul_of_nonneg_left hμ_le (by positivity)
      _ = (h ^ 2 / f) * CH ^ 2 := by ring
  have hvar : pmfExpect (Cslib.Probability.PMF.iid P t)
      (fun x ↦ (importanceEst P optTilde x - pmfExpect P φ) ^ 2) ≤
      ((h ^ 2 / f - 1) * CH ^ 2) / (t : ℝ) := by
    have heq : importanceEst P optTilde = fun x ↦ (∑ i : Fin t, φ (x i)) / (t : ℝ) := rfl
    rw [heq, pmfVar_iid_avg P ht φ]
    have hμ2 : CH ^ 2 ≤ (pmfExpect P φ) ^ 2 := pow_le_pow_left₀ hCH.le hμ_ge 2
    have hnum : pmfExpect P (fun a ↦ φ a ^ 2) - (pmfExpect P φ) ^ 2 ≤
        (h ^ 2 / f - 1) * CH ^ 2 := by linarith
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg t)
  set μP := Cslib.Probability.PMF.iid P t
  let E₁ : Set (Fin t → {a // a ∈ A}) := {x | importanceEst P optTilde x ≤ (1 - κ) * CH}
  let E₂ : Set (Fin t → {a // a ∈ A}) := {x | (1 + κ) * h * CH ≤ importanceEst P optTilde x}
  let E_all : Set (Fin t → {a // a ∈ A}) :=
    {x | κ * CH ≤ |importanceEst P optTilde x - pmfExpect P φ|}
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [E₁, E₂, Set.mem_ofPred_eq] at hx1 hx2
    nlinarith
  have hsub : E₁ ∪ E₂ ⊆ E_all := by
    intro x hx
    simp only [Set.mem_union, E₁, E₂, E_all, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with hx1 | hx2
    · rw [le_abs]; right; linarith
    · rw [le_abs]; left; nlinarith
  have hadd : (μP.toOuterMeasure E₁).toReal + (μP.toOuterMeasure E₂).toReal =
      (μP.toOuterMeasure (E₁ ∪ E₂)).toReal := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x ∈ E₁
    · have h2 : x ∉ E₂ := Set.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : x ∈ E₂ <;> simp [h1, h2]
  have hmono : (μP.toOuterMeasure (E₁ ∪ E₂)).toReal ≤ (μP.toOuterMeasure E_all).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μP _)
      (μP.toOuterMeasure.mono hsub)
  have hcheb := pmf_chebyshev μP (importanceEst P optTilde) (pmfExpect P φ) (mul_pos hκ0 hCH)
  have hfin : ((h ^ 2 / f - 1) * CH ^ 2) / (t : ℝ) / (κ * CH) ^ 2 =
      (h ^ 2 / f - 1) / ((t : ℝ) * κ ^ 2) := by
    have hCH_ne : CH ≠ 0 := hCH.ne'
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hκ_ne : κ ≠ 0 := hκ0.ne'
    field_simp
  calc (μP.toOuterMeasure E₁).toReal + (μP.toOuterMeasure E₂).toReal
      = (μP.toOuterMeasure (E₁ ∪ E₂)).toReal := hadd
    _ ≤ (μP.toOuterMeasure E_all).toReal := hmono
    _ ≤ pmfExpect μP (fun x ↦ (importanceEst P optTilde x - pmfExpect P φ) ^ 2) / (κ * CH) ^ 2 :=
        hcheb
    _ ≤ ((h ^ 2 / f - 1) * CH ^ 2) / (t : ℝ) / (κ * CH) ^ 2 :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = (h ^ 2 / f - 1) / ((t : ℝ) * κ ^ 2) := hfin

/-! ### Weight-Proportional PMFs, Conditions 5.2–5.3, and Claims 5.4–5.5 -/

/-- Construct a `PMF` on a finite type proportional to nonnegative weights `w` with positive sum. -/
noncomputable def weightsToPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nn : ∀ a, 0 ≤ w a) (hw_pos : 0 < ∑ a : α, w a) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a / ∑ b : α, w b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hw_nn a) hw_pos.le),
      ← Finset.sum_div, div_self hw_pos.ne', ENNReal.ofReal_one])

/-- Real probability mass of `weightsToPMF`. -/
theorem weightsToPMF_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nn : ∀ a, 0 ≤ w a) (hw_pos : 0 < ∑ a : α, w a) (a : α) :
    (weightsToPMF w hw_nn hw_pos a).toReal = w a / ∑ b : α, w b := by
  unfold weightsToPMF
  simp only [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hw_nn a) hw_pos.le)

/-- **Condition 5.2 (`QuadTreeSucceeds`, Section 5, L968–970)**:
For every `a ∈ A`, the `QuadTree` upper bound `D ω a ≥ opt_a` satisfies
`E[D_a] ≤ 5 * D_bound * opt_a`. -/
def QuadTreeSucceeds {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty) (D_bound : ℝ)
    (D : Ω → {a // a ∈ A} → ℝ) : Prop :=
  (∀ ω a, optDist B hB a.1 ≤ D ω a) ∧
  (∀ a, Integrable (fun ω ↦ D ω a) μ) ∧
  (∀ a, ∫ ω, D ω a ∂μ ≤ 5 * D_bound * optDist B hB a.1)

/-- Truncated version of Condition 5.2 on an event `G ⊆ Ω` (directly matching Theorem 3.5's
high-probability event `G` with `μ.real G ≥ 1 - 2 / n`). -/
def QuadTreeSucceedsOn {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω) (G : Set Ω)
    (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty) (D_bound : ℝ)
    (D : Ω → {a // a ∈ A} → ℝ) : Prop :=
  MeasurableSet G ∧
  (∀ ω a, optDist B hB a.1 ≤ D ω a) ∧
  (∀ a, IntegrableOn (fun ω ↦ D ω a) G μ) ∧
  (∀ a, ∫ ω in G, D ω a ∂μ ≤ 5 * D_bound * optDist B hB a.1)

/-- Constructor for `QuadTreeSucceedsOn`. -/
theorem quadTreeSucceedsOn_of {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {G : Set Ω} {A B : Finset (Fin d → ℝ)} {hB : B.Nonempty} {D_bound : ℝ}
    {D : Ω → {a // a ∈ A} → ℝ}
    (hG : MeasurableSet G) (hge : ∀ ω a, optDist B hB a.1 ≤ D ω a)
    (hint : ∀ a, IntegrableOn (fun ω ↦ D ω a) G μ)
    (hexp : ∀ a, ∫ ω in G, D ω a ∂μ ≤ 5 * D_bound * optDist B hB a.1) :
    QuadTreeSucceedsOn μ G A B hB D_bound D :=
  ⟨hG, hge, hint, hexp⟩

/-- **Condition 5.3 (`TournamentSucceeds`, Section 5, L972–974)**:
On a queried tuple `x : Fin q → {a // a ∈ A}`, `Tournament` produces `2`-approximate nearest-
neighbor distances `opt_{x_i} ≤ D'(x_i) ≤ 2 * opt_{x_i}` for all `i : Fin q`. -/
def TournamentSucceeds {d q : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (x : Fin q → {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) : Prop :=
  ∀ i : Fin q, optDist B hB (x i).1 ≤ D' (x i) ∧ D' (x i) ≤ 2 * optDist B hB (x i).1

/-- Pointwise `2`-approximation predicate `∀ a ∈ A, opt_a ≤ D' a ≤ 2 * opt_a`. -/
def TournamentPointwiseSucceeds {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (D' : {a // a ∈ A} → ℝ) : Prop :=
  ∀ a : {a // a ∈ A}, optDist B hB a.1 ≤ D' a ∧ D' a ≤ 2 * optDist B hB a.1

/-- Unfolding lemma for `TournamentPointwiseSucceeds`. -/
theorem tournamentPointwiseSucceeds_iff {d : ℕ} {A B : Finset (Fin d → ℝ)} {hB : B.Nonempty}
    {D' : {a // a ∈ A} → ℝ} :
    TournamentPointwiseSucceeds A B hB D' ↔
      ∀ a : {a // a ∈ A}, optDist B hB a.1 ≤ D' a ∧ D' a ≤ 2 * optDist B hB a.1 := by rfl

/-- If `D` upper-bounds `optDist` pointwise and `∑ D ≤ 50 * D_bound * CH`, then `weightsToPMF D`
is a `(1 / (50 * D_bound))`-Chamfer distribution (proof body of Claim 5.4, L989–990). -/
theorem weightsToPMF_isChamferDist {d : ℕ} {A B : Finset (Fin d → ℝ)} {hB : B.Nonempty}
    {D_bound : ℝ} (hD_pos : 0 < D_bound) (hCH : 0 < chamferDist A B hB)
    (D : {a // a ∈ A} → ℝ) (hge : ∀ a, optDist B hB a.1 ≤ D a)
    (hsum_le : ∑ a : {a // a ∈ A}, D a ≤ 50 * D_bound * chamferDist A B hB) :
    have hnn : ∀ a, 0 ≤ D a := fun a ↦ le_trans (optDist_nonneg B hB a.1) (hge a)
    have hsum_pos : 0 < ∑ a : {a // a ∈ A}, D a := by
      have hCH_eq : chamferDist A B hB = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
        rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
      calc 0 < chamferDist A B hB := hCH
        _ = ∑ a : {a // a ∈ A}, optDist B hB a.1 := hCH_eq
        _ ≤ ∑ a : {a // a ∈ A}, D a := Finset.sum_le_sum fun a _ ↦ hge a
    IsChamferDist A B hB (1 / (50 * D_bound)) (weightsToPMF D hnn hsum_pos) := by
  intro hnn hsum_pos
  rw [isChamferDist_iff_div hCH]
  intro a
  rw [weightsToPMF_toReal, mul_div_assoc', div_le_iff₀ hCH]
  have h1 : (1 / (50 * D_bound)) * optDist B hB a.1 ≤
      (1 / (50 * D_bound)) * D a :=
    mul_le_mul_of_nonneg_left (hge a) (by positivity)
  have h2 : (1 / (50 * D_bound)) * D a ≤
      (D a / ∑ b : {a // a ∈ A}, D b) * chamferDist A B hB := by
    rw [div_mul_eq_mul_div (D a), le_div_iff₀ hsum_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (hnn a)
    have hD_ne : 50 * D_bound ≠ 0 := by positivity
    calc 1 / (50 * D_bound) * D a * ∑ b : {a // a ∈ A}, D b
        = (1 / (50 * D_bound)) * (D a * ∑ b : {a // a ∈ A}, D b) := by ring
      _ ≤ (1 / (50 * D_bound)) * (D a * (50 * D_bound * chamferDist A B hB)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = D a * chamferDist A B hB := by field_simp
  exact le_trans h1 h2

/-- **Claim 5.4 (`claim_P_on_event`, truncated on event `G`, Section 5, L984–991)**:
Under `QuadTreeSucceedsOn μ G A B hB D_bound D`, on a subset of `G` of probability at least
`μ.real G - 1 / 10`, the total estimate satisfies `∑ D ω ≤ 50 * D_bound * CH(A, B)` (so
`weightsToPMF (D ω)` is a `(1 / (50 * D_bound))`-Chamfer distribution). -/
theorem claim_P_on_event {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : Set Ω}
    {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty) (hCH : 0 < chamferDist A B hB)
    {D_bound : ℝ} (hD_pos : 0 < D_bound) (D : Ω → {a // a ∈ A} → ℝ)
    (hQT : QuadTreeSucceedsOn μ G A B hB D_bound D) :
    μ.real G - 1 / 10 ≤
      μ.real {ω ∈ G | ∑ a : {a // a ∈ A}, D ω a ≤ 50 * D_bound * chamferDist A B hB} := by
  obtain ⟨hG_meas, hge, hint, hexp⟩ := hQT
  let S_tot : Ω → ℝ := fun ω ↦ ∑ a : {a // a ∈ A}, D ω a
  have hS_nn : ∀ ω, 0 ≤ S_tot ω := fun ω ↦
    Finset.sum_nonneg fun a _ ↦ le_trans (optDist_nonneg B hB a.1) (hge ω a)
  have hS_int : IntegrableOn S_tot G μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦ hint a
  have hS_exp : ∫ ω in G, S_tot ω ∂μ ≤ 5 * D_bound * chamferDist A B hB := by
    have hsum_int : ∫ ω in G, S_tot ω ∂μ = ∑ a : {a // a ∈ A}, ∫ ω in G, D ω a ∂μ :=
      MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint a
    rw [hsum_int]
    have hCH_eq : chamferDist A B hB = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
      rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
    calc ∑ a : {a // a ∈ A}, ∫ ω in G, D ω a ∂μ
        ≤ ∑ a : {a // a ∈ A}, (5 * D_bound * optDist B hB a.1) :=
          Finset.sum_le_sum fun a _ ↦ hexp a
      _ = 5 * D_bound * ∑ a : {a // a ∈ A}, optDist B hB a.1 := (Finset.mul_sum _ _ _).symm
      _ = 5 * D_bound * chamferDist A B hB := by rw [hCH_eq]
  set τ := 50 * D_bound * chamferDist A B hB
  have hτ_pos : 0 < τ := by positivity
  -- Markov on μ.restrict G
  have hmarkov : τ * (μ.restrict G).real {ω | τ < S_tot ω} ≤ ∫ ω in G, S_tot ω ∂μ := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict G)
      (Filter.Eventually.of_forall hS_nn) hS_int τ
    have hsub : {ω | τ < S_tot ω} ⊆ {ω | τ ≤ S_tot ω} := fun ω (hω : τ < S_tot ω) ↦ le_of_lt hω
    have hmono : (μ.restrict G).real {ω | τ < S_tot ω} ≤
        (μ.restrict G).real {ω | τ ≤ S_tot ω} := measureReal_mono hsub
    exact le_trans (mul_le_mul_of_nonneg_left hmono hτ_pos.le) h1
  have hbad_le : (μ.restrict G).real {ω | τ < S_tot ω} ≤ 1 / 10 := by
    have h1 : τ * (μ.restrict G).real {ω | τ < S_tot ω} ≤ 5 * D_bound * chamferDist A B hB :=
      le_trans hmarkov hS_exp
    have h2 : (μ.restrict G).real {ω | τ < S_tot ω} ≤ (5 * D_bound * chamferDist A B hB) / τ :=
      (le_div_iff₀' hτ_pos).mpr h1
    have hsimp : (5 * D_bound * chamferDist A B hB) / τ = 1 / 10 := by
      dsimp only [τ]; field_simp; ring
    linarith
  have hrest_eq : (μ.restrict G).real {ω | τ < S_tot ω} = μ.real {ω ∈ G | τ < S_tot ω} := by
    rw [Measure.real_def, Measure.real_def, Measure.restrict_apply' hG_meas, Set.inter_comm]
    rfl
  have hunion_eq : G = {ω ∈ G | S_tot ω ≤ τ} ∪ {ω ∈ G | τ < S_tot ω} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hG
      rcases le_or_gt (S_tot ω) τ with h | h
      · exact Or.inl ⟨hG, h⟩
      · exact Or.inr ⟨hG, h⟩
    · rintro (⟨hG, _⟩ | ⟨hG, _⟩) <;> exact hG
  have hsubadd : μ.real G ≤ μ.real {ω ∈ G | S_tot ω ≤ τ} + μ.real {ω ∈ G | τ < S_tot ω} := by
    calc μ.real G
        = μ.real ({ω ∈ G | S_tot ω ≤ τ} ∪ {ω ∈ G | τ < S_tot ω}) := by rw [← hunion_eq]
      _ ≤ μ.real {ω ∈ G | S_tot ω ≤ τ} + μ.real {ω ∈ G | τ < S_tot ω} :=
          measureReal_union_le _ _
  linarith

/-- **Claim 5.4 (`claim_P`, Section 5, L984–991)**:
Under Condition 5.2 (`QuadTreeSucceeds`), with probability at least `9 / 10`,
`∑ D ω ≤ 50 * D_bound * CH(A, B)` and hence `weightsToPMF (D ω)` is a
`(1 / (50 * D_bound))`-Chamfer distribution. -/
theorem claim_P {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty) (hCH : 0 < chamferDist A B hB)
    {D_bound : ℝ} (hD_pos : 0 < D_bound) (D : Ω → {a // a ∈ A} → ℝ)
    (hQT : QuadTreeSucceeds μ A B hB D_bound D) :
    (9 / 10 : ℝ) ≤
      μ.real {ω | ∑ a : {a // a ∈ A}, D ω a ≤ 50 * D_bound * chamferDist A B hB} := by
  have hOn : QuadTreeSucceedsOn μ Set.univ A B hB D_bound D :=
    ⟨MeasurableSet.univ, hQT.1, fun a ↦ (hQT.2.1 a).integrableOn,
      fun a ↦ by simpa [Measure.restrict_univ] using hQT.2.2 a⟩
  have h := claim_P_on_event μ hB hCH hD_pos D hOn
  rw [probReal_univ] at h
  have hset : {ω ∈ (Set.univ : Set Ω) |
      ∑ a : {a // a ∈ A}, D ω a ≤ 50 * D_bound * chamferDist A B hB} =
      {ω | ∑ a : {a // a ∈ A}, D ω a ≤ 50 * D_bound * chamferDist A B hB} := by
    ext ω; simp
  rw [hset] at h
  linarith

/-- **Claim 5.5 (`claim_D'`, Section 5, L993–999)**:
Given a `(1 / (50 * D_bound))`-Chamfer distribution `P`, `2`-approximate distances `D'`, and
`q ≥ 10^4 * D_bound` (`D_bound ≥ 1`, `q ≥ 1`), the importance estimator
`D'_est = importanceEst P D' x` satisfies `CH(A, B) / 2 ≤ D'_est` with probability at least
`9 / 10` (hence `≥ 4 / 5` jointly with Claim 5.4). -/
theorem claim_D' {d q : ℕ} (hq_pos : 1 ≤ q) {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (hCH : 0 < chamferDist A B hB) {D_bound : ℝ} (hD_ge1 : 1 ≤ D_bound)
    (hq : 10000 * D_bound ≤ (q : ℝ))
    (P : PMF {a // a ∈ A}) (hP : IsChamferDist A B hB (1 / (50 * D_bound)) P)
    (D' : {a // a ∈ A} → ℝ) (hD' : TournamentPointwiseSucceeds A B hB D') :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.iid P q).toOuterMeasure
        {x | chamferDist A B hB / 2 ≤ importanceEst P D' x}).toReal := by
  have hD_pos : 0 < D_bound := by linarith
  have hgen := lemma_general hq_pos hB hCH (f := 1 / (50 * D_bound)) (h := 2) (κ := 1 / 2)
    (by positivity) (by norm_num) (by norm_num) P hP D' (tournamentPointwiseSucceeds_iff.mp hD')
  have h2nn : 0 ≤ ((Cslib.Probability.PMF.iid P q).toOuterMeasure
      {x | (1 + 1 / 2) * 2 * chamferDist A B hB ≤ importanceEst P D' x}).toReal :=
    ENNReal.toReal_nonneg
  have hlo : ((Cslib.Probability.PMF.iid P q).toOuterMeasure
      {x | importanceEst P D' x ≤ (1 - 1 / 2) * chamferDist A B hB}).toReal ≤ 1 / 10 := by
    have h1 : ((2 : ℝ) ^ 2 / (1 / (50 * D_bound)) - 1) / ((q : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ 1 / 10 := by
      have hnum : (2 : ℝ) ^ 2 / (1 / (50 * D_bound)) - 1 = 200 * D_bound - 1 := by field_simp; ring
      rw [hnum, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid P q) {x | chamferDist A B hB / 2 ≤ importanceEst P D' x}
  have hsub : {x : Fin q → {a // a ∈ A} | chamferDist A B hB / 2 ≤ importanceEst P D' x}ᶜ ⊆
      {x : Fin q → {a // a ∈ A} |
        importanceEst P D' x ≤ (1 - 1 / 2) * chamferDist A B hB} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    simp only [Set.mem_ofPred_eq]
    linarith
  have hmono : ((Cslib.Probability.PMF.iid P q).toOuterMeasure
      {x | chamferDist A B hB / 2 ≤ importanceEst P D' x}ᶜ).toReal ≤
      ((Cslib.Probability.PMF.iid P q).toOuterMeasure
        {x | importanceEst P D' x ≤ (1 - 1 / 2) * chamferDist A B hB}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid P q).toOuterMeasure.mono hsub)
  linarith

/-! ### Rejection Sampling Primitives, Lemma 5.6, and Lemma 5.7 -/

/-- Bernoulli `PMF` on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- Probability of `true` under `bernoulliPMF`. -/
theorem bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  unfold bernoulliPMF
  simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal hp0]

/-- Probability of `false` under `bernoulliPMF`. -/
theorem bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  unfold bernoulliPMF
  simp [PMF.ofFintype_apply, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Single rejection-sampling trial: draw `a ~ P`, then accept (`true`) with probability `acc a`. -/
noncomputable def rejTrial {α : Type*} (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) : PMF (α × Bool) :=
  P.bind fun a ↦ (bernoulliPMF (acc a) (h0 a) (h1 a)).map fun b ↦ (a, b)

/-- Explicit point-mass formula for `rejTrial`. -/
theorem rejTrial_apply_toReal {α : Type*} (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) (a : α) (b : Bool) :
    (rejTrial P acc h0 h1 (a, b)).toReal =
      (P a).toReal * (if b then acc a else 1 - acc a) := by
  classical
  unfold rejTrial
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
    simp only [Prod.mk.injEq, true_and]
    cases b
    · simp [bernoulliPMF_false]
    · simp [bernoulliPMF_true]
  · intro x hxa
    have hax : a ≠ x := Ne.symm hxa
    simp [PMF.map_apply, hax]

/-- Acceptance probability `p_acc = ∑ a, P(a) * acc(a)` of a single rejection-sampling trial. -/
theorem rejTrial_accept_prob {α : Type*} [Fintype α] (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) :
    ((rejTrial P acc h0 h1).toOuterMeasure {z | z.2 = true}).toReal =
      pmfExpect P acc := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [rejTrial_apply_toReal]

/-- **Factorization of `rejTrial`**: when `p_acc = ∑ a, P(a) * acc(a) > 0`, a single rejection trial
is identically a draw of `b ~ Bernoulli(p_acc)` followed by `a ~ Q` (if `b = true`, where
`Q(a) = P(a) * acc(a) / p_acc`) or `a ~ Q_rej` (if `b = false`). -/
theorem rejTrial_eq_bernoulli_bind {α : Type*} [Fintype α] (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1)
    (hp_pos : 0 < pmfExpect P acc) :
    have hp_le1 : pmfExpect P acc ≤ 1 := by
      calc pmfExpect P acc ≤ pmfExpect P (fun _ ↦ 1) := pmfExpect_mono P h1
        _ = 1 := pmfExpect_const P 1
    let Q := weightsToPMF (fun a ↦ (P a).toReal * acc a)
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (h0 a)) (pmfExpect_eq P acc ▸ hp_pos)
    ∃ Q_rej : PMF α,
      rejTrial P acc h0 h1 =
        (bernoulliPMF (pmfExpect P acc) hp_pos.le hp_le1).bind fun b ↦
          (if b then Q else Q_rej).map fun a ↦ (a, b) := by
  intro hp_le1 Q
  classical
  set p := pmfExpect P acc
  by_cases hp1 : p = 1
  · refine ⟨Q, ?_⟩
    ext ⟨a, b⟩
    have hne1 := PMF.apply_ne_top (rejTrial P acc h0 h1) (a, b)
    have hne2 := PMF.apply_ne_top ((bernoulliPMF p hp_pos.le hp_le1).bind fun b' ↦
      (if b' then Q else Q).map fun a' ↦ (a', b')) (a, b)
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, rejTrial_apply_toReal]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun b' _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hterm : ∀ b' : Bool,
        (bernoulliPMF p hp_pos.le hp_le1 b' *
          ((if b' then Q else Q).map fun a' ↦ (a', b')) (a, b)).toReal =
        if b' = b then (bernoulliPMF p hp_pos.le hp_le1 b).toReal * (Q a).toReal else 0 := by
      intro b'
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
      by_cases hbb : b' = b
      · subst hbb
        simp only [↓reduceIte, Prod.mk.injEq, and_true, ite_self]
        rw [Finset.sum_ite_eq]; simp
      · have hbb' : b ≠ b' := Ne.symm hbb
        simp [hbb, hbb']
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    cases b
    · rw [bernoulliPMF_false, hp1, sub_self, zero_mul]
      have hrem : ∑ x : α, (P x).toReal * (1 - acc x) = 0 := by
        have := pmfExpect_sub P (fun _ ↦ 1) acc
        rw [pmfExpect_const, show pmfExpect P acc = p from rfl, hp1, sub_self] at this
        simpa [pmfExpect] using this
      have hzero : (P a).toReal * (1 - acc a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (by linarith [h1 x])).mp hrem a (Finset.mem_univ a)
      simpa using hzero
    · rw [bernoulliPMF_true]
      dsimp only [Q]
      rw [weightsToPMF_toReal]
      have : p ≠ 0 := hp_pos.ne'
      change (P a).toReal * acc a = p * ((P a).toReal * acc a / p)
      field_simp
  · have hq_pos : 0 < ∑ a : α, (P a).toReal * (1 - acc a) := by
      have h1' : ∑ a : α, (P a).toReal * (1 - acc a) = 1 - p := by
        have := pmfExpect_sub P (fun _ ↦ 1) acc
        rw [pmfExpect_const] at this
        simpa [pmfExpect, p] using this
      rw [h1']; exact sub_pos.mpr (lt_of_le_of_ne hp_le1 hp1)
    let Q_rej := weightsToPMF (fun a ↦ (P a).toReal * (1 - acc a))
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (by linarith [h1 a])) hq_pos
    refine ⟨Q_rej, ?_⟩
    ext ⟨a, b⟩
    have hne1 := PMF.apply_ne_top (rejTrial P acc h0 h1) (a, b)
    have hne2 := PMF.apply_ne_top ((bernoulliPMF p hp_pos.le hp_le1).bind fun b' ↦
      (if b' then Q else Q_rej).map fun a' ↦ (a', b')) (a, b)
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, rejTrial_apply_toReal]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun b' _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hterm : ∀ b' : Bool,
        (bernoulliPMF p hp_pos.le hp_le1 b' *
          ((if b' then Q else Q_rej).map fun a' ↦ (a', b')) (a, b)).toReal =
        if b' = b then
          (bernoulliPMF p hp_pos.le hp_le1 b).toReal * ((if b then Q else Q_rej) a).toReal
        else 0 := by
      intro b'
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
      by_cases hbb : b' = b
      · subst hbb
        simp only [↓reduceIte, Prod.mk.injEq, and_true]
        rw [Finset.sum_ite_eq]; simp
      · have hbb' : b ≠ b' := Ne.symm hbb
        simp [hbb, hbb']
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    cases b
    · rw [bernoulliPMF_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Q_rej]
      rw [weightsToPMF_toReal]
      have h1' : ∑ x : α, (P x).toReal * (1 - acc x) = 1 - p := by
        have := pmfExpect_sub P (fun _ ↦ 1) acc
        rw [pmfExpect_const] at this
        simpa [pmfExpect, p] using this
      rw [h1']
      have hne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
      field_simp
    · rw [bernoulliPMF_true]
      simp only [↓reduceIte]
      dsimp only [Q]
      rw [weightsToPMF_toReal]
      have : p ≠ 0 := hp_pos.ne'
      change (P a).toReal * acc a = p * ((P a).toReal * acc a / p)
      field_simp

/-- **Lemma 5.7 (`lemma_equivalent`, Section 5, L1021–1035, repaired with deterministic `M`)**:
Given a `(1 / (50 D))`-Chamfer (or any `P` with `∀ a, opt_a > 0 → P(a) > 0`), `2`-approximate
distances `D'` (`TournamentPointwiseSucceeds`), and a deterministic acceptance probability
`acc a = D' a / (M * D'_est * P(a))` (`≤ 1`, with `0 < M`, `0 < D'_est`), conditional on
acceptance the drawn point has exact law `Q(a) = D'(a) / ∑_{a₀} D'(a₀)`, which is a
`(1 / 2)`-Chamfer distribution. -/
theorem lemma_equivalent {d : ℕ} {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (hCH : 0 < chamferDist A B hB)
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (hD' : TournamentPointwiseSucceeds A B hB D')
    (hsupp : ∀ a : {a // a ∈ A}, 0 < optDist B hB a.1 → 0 < (P a).toReal)
    {M D'_est : ℝ} (hM : 0 < M) (hD'_est : 0 < D'_est)
    (acc : {a // a ∈ A} → ℝ)
    (hacc_eq : ∀ a, acc a = if (P a).toReal = 0 then 0 else D' a / (M * D'_est * (P a).toReal))
    (hacc_le1 : ∀ a, acc a ≤ 1) :
    have hacc_nn : ∀ a, 0 ≤ acc a := fun a ↦ by
      rw [hacc_eq a]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (le_trans (optDist_nonneg B hB a.1)
            ((tournamentPointwiseSucceeds_iff.mp hD') a).1)
          (mul_nonneg (mul_nonneg hM.le hD'_est.le) ENNReal.toReal_nonneg)
    have hD'_nn : ∀ a, 0 ≤ D' a := fun a ↦
      le_trans (optDist_nonneg B hB a.1) ((tournamentPointwiseSucceeds_iff.mp hD') a).1
    have hZ_pos : 0 < ∑ a : {a // a ∈ A}, D' a := by
      have hCH_eq : chamferDist A B hB = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
        rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
      calc 0 < chamferDist A B hB := hCH
        _ = ∑ a : {a // a ∈ A}, optDist B hB a.1 := hCH_eq
        _ ≤ ∑ a : {a // a ∈ A}, D' a :=
            Finset.sum_le_sum fun a _ ↦ ((tournamentPointwiseSucceeds_iff.mp hD') a).1
    have hp_eq : pmfExpect P acc = (∑ a : {a // a ∈ A}, D' a) / (M * D'_est) := by
      unfold pmfExpect
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hacc_eq a]
      split_ifs with hp0
      · have hopt0 : optDist B hB a.1 = 0 := by
          by_contra hne
          have hpos := lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne)
          linarith [hsupp a hpos]
        have hD'0 : D' a = 0 := by
          have ⟨hlo, hhi⟩ := (tournamentPointwiseSucceeds_iff.mp hD') a
          rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
        simp [hp0, hD'0]
      · field_simp
    have hacc_ex : ∃ z ∈ {z : {a // a ∈ A} × Bool | z.2 = true},
        z ∈ (rejTrial P acc hacc_nn hacc_le1).support := by
      rw [← Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff, rejTrial_accept_prob, hp_eq]
      positivity
    ((rejTrial P acc hacc_nn hacc_le1).filter {z | z.2 = true} hacc_ex).map Prod.fst =
        weightsToPMF D' hD'_nn hZ_pos ∧
      IsChamferDist A B hB (1 / 2) (weightsToPMF D' hD'_nn hZ_pos) := by
  intro hacc_nn hD'_nn hZ_pos hp_eq hacc_ex
  constructor
  · ext a
    have hne1 := PMF.apply_ne_top
      (((rejTrial P acc hacc_nn hacc_le1).filter {z | z.2 = true} hacc_ex).map Prod.fst) a
    have hne2 := PMF.apply_ne_top (weightsToPMF D' hD'_nn hZ_pos) a
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, weightsToPMF_toReal, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum (fun z _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ z
        · exact ENNReal.zero_ne_top)]
    rw [Fintype.sum_prod_type]
    have hsum_eq : (∑ x : {a // a ∈ A}, ∑ b : Bool,
        (if a = (x, b).1 then
          ((rejTrial P acc hacc_nn hacc_le1).filter {z | z.2 = true} hacc_ex) (x, b)
        else 0).toReal) =
        ∑ x : {a // a ∈ A},
          if x = a then
            ((rejTrial P acc hacc_nn hacc_le1) (a, true)).toReal /
              ((rejTrial P acc hacc_nn hacc_le1).toOuterMeasure {z | z.2 = true}).toReal
          else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fintype.sum_bool]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, Cslib.Probability.PMF.filter_apply_toReal, Set.mem_ofPred_eq,
          Bool.false_eq_true, add_zero]
      · have hax : a ≠ x := Ne.symm hxa
        simp [hxa, hax]
    trans ∑ x : {a // a ∈ A},
        if x = a then
          ((rejTrial P acc hacc_nn hacc_le1) (a, true)).toReal /
            ((rejTrial P acc hacc_nn hacc_le1).toOuterMeasure {z | z.2 = true}).toReal
        else 0
    · refine (Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> rfl).trans hsum_eq
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, rejTrial_apply_toReal, rejTrial_accept_prob, hp_eq]
    rw [hacc_eq a]
    split_ifs with hp0
    · have hopt0 : optDist B hB a.1 = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne)
        linarith [hsupp a hpos]
      have hD'0 : D' a = 0 := by
        have ⟨hlo, hhi⟩ := (tournamentPointwiseSucceeds_iff.mp hD') a
        rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
      simp [hp0, hD'0]
    · have hMD_ne : M * D'_est ≠ 0 := by positivity
      have hZ_ne : ∑ b : {a // a ∈ A}, D' b ≠ 0 := hZ_pos.ne'
      field_simp
  · rw [isChamferDist_iff_div hCH]
    intro a
    rw [weightsToPMF_toReal, mul_div_assoc', div_le_iff₀ hCH]
    have hZ_le : ∑ b : {a // a ∈ A}, D' b ≤ 2 * chamferDist A B hB := by
      have hCH_eq : chamferDist A B hB = ∑ b : {a // a ∈ A}, optDist B hB b.1 := by
        rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
      rw [hCH_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ ↦ ((tournamentPointwiseSucceeds_iff.mp hD') b).2
    rw [div_mul_eq_mul_div (D' a), le_div_iff₀ hZ_pos]
    have hopt_nn : 0 ≤ optDist B hB a.1 := optDist_nonneg B hB a.1
    have hlo : optDist B hB a.1 ≤ D' a := ((tournamentPointwiseSucceeds_iff.mp hD') a).1
    nlinarith

/-- **Lemma 5.6 (`lemma_size`, Chebyshev lower tail on accepted trials, Section 5, L1003–1017)**:
For `q ≥ 1` i.i.d. rejection-sampling trials with per-trial acceptance probability `p_acc > 0`,
if `2 * s ≤ q * p_acc`, then the probability of strictly fewer than `s` accepted samples is at
most `4 / (q * p_acc)`. -/
theorem lemma_size {α : Type*} [Fintype α] (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) {q s : ℕ} (hq : 1 ≤ q)
    (hp_pos : 0 < pmfExpect P acc) (hs_le : 2 * (s : ℝ) ≤ (q : ℝ) * pmfExpect P acc) :
    ((Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q).toOuterMeasure
        {z : Fin q → α × Bool |
          (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card < s}).toReal ≤
      4 / ((q : ℝ) * pmfExpect P acc) := by
  set p := pmfExpect P acc
  set T := rejTrial P acc h0 h1
  let ind : α × Bool → ℝ := fun z ↦ if z.2 = true then 1 else 0
  have hind_mean : pmfExpect T ind = p := by
    unfold pmfExpect
    rw [Fintype.sum_prod_type]
    change ∑ a : α, ∑ b : Bool, (T (a, b)).toReal * (if b = true then 1 else 0) = p
    have hinner : ∀ a : α,
        (∑ b : Bool, (T (a, b)).toReal * (if b = true then 1 else 0)) = (P a).toReal * acc a := by
      intro a; simp [T, rejTrial_apply_toReal]
    simp_rw [hinner]; rfl
  have hind_sq : pmfExpect T (fun z ↦ ind z ^ 2) = p := by
    have heq : (fun z : α × Bool ↦ ind z ^ 2) = ind := by
      funext ⟨_, b⟩; cases b <;> simp [ind]
    rw [heq, hind_mean]
  have hvar : pmfExpect (Cslib.Probability.PMF.iid T q)
      (fun z ↦ ((∑ i : Fin q, ind (z i)) / (q : ℝ) - p) ^ 2) ≤ p / (q : ℝ) := by
    rw [← hind_mean, pmfVar_iid_avg T hq ind, hind_mean, hind_sq]
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg q)
  have hsub : {z : Fin q → α × Bool |
      (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card < s} ⊆
      {z : Fin q → α × Bool | p / 2 ≤ |(∑ i : Fin q, ind (z i)) / (q : ℝ) - p|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hcard : ∑ i : Fin q, ind (z i) =
        ((Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [ind]; split_ifs <;> simp
    rw [hcard, le_abs]; right
    have hlt : ((Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card : ℝ) < (s : ℝ) := by
      exact_mod_cast hz
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hdiv : ((Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card : ℝ) / (q : ℝ) ≤
        p / 2 := by
      rw [div_le_iff₀ hq_pos]
      linarith
    linarith
  have hmono : ((Cslib.Probability.PMF.iid T q).toOuterMeasure
      {z | (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card < s}).toReal ≤
      ((Cslib.Probability.PMF.iid T q).toOuterMeasure
        {z | p / 2 ≤ |(∑ i : Fin q, ind (z i)) / (q : ℝ) - p|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid T q).toOuterMeasure.mono hsub)
  have hcheb := pmf_chebyshev (Cslib.Probability.PMF.iid T q)
    (fun z ↦ (∑ i : Fin q, ind (z i)) / (q : ℝ)) p (half_pos hp_pos)
  have hcalc : (p / (q : ℝ)) / (p / 2) ^ 2 = 4 / ((q : ℝ) * p) := by
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  calc ((Cslib.Probability.PMF.iid T q).toOuterMeasure
          {z | (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card < s}).toReal
      ≤ ((Cslib.Probability.PMF.iid T q).toOuterMeasure
          {z | p / 2 ≤ |(∑ i : Fin q, ind (z i)) / (q : ℝ) - p|}).toReal := hmono
    _ ≤ pmfExpect (Cslib.Probability.PMF.iid T q)
          (fun z ↦ ((∑ i : Fin q, ind (z i)) / (q : ℝ) - p) ^ 2) / (p / 2) ^ 2 := hcheb
    _ ≤ (p / (q : ℝ)) / (p / 2) ^ 2 := div_le_div_of_nonneg_right hvar (by positivity)
    _ = 4 / ((q : ℝ) * p) := hcalc

/-! ### Exact Distribution of the First `s` Accepted Samples (`extractFirstS`) -/

/-- Index embedding of the first `s` `true` positions of a Boolean vector `b : Fin q → Bool`
(assuming `s ≤ #{i | b i = true}`), built from the sorted list of accepted indices. -/
def firstTrueIndices {q s : ℕ} (b : Fin q → Bool)
    (h : s ≤ (Finset.univ.filter fun i : Fin q ↦ b i = true).card) : Fin s ↪ Fin q :=
  let L := (Finset.univ.filter fun i : Fin q ↦ b i = true).sort (· ≤ ·)
  have hlen : s ≤ L.length := by
    simpa [L, Finset.length_sort] using h
  have hnd : L.Nodup := Finset.sort_nodup _ _
  { toFun := fun j ↦ L[j.val]'(lt_of_lt_of_le j.isLt hlen)
    inj' := fun j₁ j₂ heq ↦ by
      have hval := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext hval }

/-- Every index returned by `firstTrueIndices` has `b i = true`. -/
theorem firstTrueIndices_eq_true {q s : ℕ} (b : Fin q → Bool)
    (h : s ≤ (Finset.univ.filter fun i : Fin q ↦ b i = true).card) (j : Fin s) :
    b (firstTrueIndices b h j) = true := by
  dsimp only [firstTrueIndices]
  have hmem : ((Finset.univ.filter fun i : Fin q ↦ b i = true).sort (· ≤ ·))[j.val]'(by
      simpa [Finset.length_sort] using lt_of_lt_of_le j.isLt h) ∈
      (Finset.univ.filter fun i : Fin q ↦ b i = true).sort (· ≤ ·) :=
    List.getElem_mem _
  rw [Finset.mem_sort, Finset.mem_filter] at hmem
  exact hmem.2

/-- Extract the first `s` accepted points from `q` rejection-sampling trials (returning `none`
when fewer than `s` trials are accepted, matching Figure 3 Line 4). -/
def extractFirstS {α : Type*} {q : ℕ} (s : ℕ) (z : Fin q → α × Bool) :
    Option (Fin s → α) :=
  if h : s ≤ (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card then
    some (fun j : Fin s ↦ (z (firstTrueIndices (fun i ↦ (z i).2) h j)).1)
  else none

/-- Explicit branch formula for `extractFirstS`. -/
theorem extractFirstS_eq {α : Type*} {q : ℕ} (s : ℕ) (z : Fin q → α × Bool) :
    extractFirstS s z =
      if h : s ≤ (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card then
        some (fun j : Fin s ↦ (z (firstTrueIndices (fun i ↦ (z i).2) h j)).1)
      else none := by rfl

/-- Marginal of a product `piFin` along an embedding `e : Fin s ↪ Fin q` whose image coordinates
all equal `Q`: the induced law on `Fin s → α` is identically `iid Q s`. -/
private theorem piFin_extract_embedding_prob {α : Type*} [Finite α] {q s : ℕ}
    (μ : Fin q → PMF α) (Q : PMF α) (e : Fin s ↪ Fin q) (he : ∀ j : Fin s, μ (e j) = Q)
    (E : Set (Fin s → α)) :
    ((Cslib.Probability.PMF.piFin μ).toOuterMeasure {x : Fin q →
      α | (fun j ↦ x (e j)) ∈ E}).toReal =
      ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E).toReal := by
  let : Fintype α := Fintype.ofFinite α
  classical
  let T : Finset (Fin q) := Finset.univ.image e
  let rest := {i : Fin q // i ∉ T}
  let splitEquiv : (Fin q → α) ≃ (Fin s → α) × (rest → α) :=
    { toFun := fun x ↦ (fun j ↦ x (e j), fun r ↦ x r.1)
      invFun := fun p i ↦
        if hi : i ∈ T then
          p.1 (Finset.mem_image.mp hi).choose
        else
          p.2 ⟨i, hi⟩
      left_inv := fun x ↦ by
        funext i
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceDIte]
          have hspec := (Finset.mem_image.mp hi).choose_spec
          rw [hspec.2]
        · simp [hi]
      right_inv := fun ⟨y, z⟩ ↦ by
        ext j
        · have hj : e j ∈ T := Finset.mem_image_of_mem e (Finset.mem_univ j)
          simp only [hj, ↓reduceDIte]
          have hspec := (Finset.mem_image.mp hj).choose_spec
          rw [e.injective hspec.2]
        · simp [j.2] }
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum_eq : ∑ x : Fin q → α,
      (if (fun j ↦ x (e j)) ∈ E then ((Cslib.Probability.PMF.piFin μ) x).toReal else 0) =
      ∑ p : (Fin s → α) × (rest → α),
        (if p.1 ∈ E then
          (∏ j : Fin s, (Q (p.1 j)).toReal) * (∏ r : rest, (μ r.1 (p.2 r)).toReal) else 0) := by
    refine Fintype.sum_equiv splitEquiv _ _ fun x ↦ ?_
    simp only [splitEquiv, Equiv.coe_fn_mk]
    split_ifs
    · rw [Cslib.Probability.PMF.piFin_apply, ENNReal.toReal_prod]
      have hpart : (∏ i : Fin q, (μ i (x i)).toReal) =
          (∏ i ∈ T, (μ i (x i)).toReal) * (∏ i ∈ Finset.univ \ T, (μ i (x i)).toReal) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff),
          Finset.union_sdiff_of_subset (Finset.subset_univ T)]
      rw [hpart]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ h ↦ e.injective h)]
        refine Finset.prod_congr rfl fun j _ ↦ by rw [he j]
      · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_sdiff.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩
        · intro _ _; rfl
    · rfl
  trans ∑ p : (Fin s → α) × (rest → α),
      (if p.1 ∈ E then
        (∏ j : Fin s, (Q (p.1 j)).toReal) * (∏ r : rest, (μ r.1 (p.2 r)).toReal) else 0)
  · exact (Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.mem_ofPred_eq]).trans hsum_eq
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y : Fin s → α,
      (∑ z : rest → α, if y ∈ E then
        (∏ j : Fin s, (Q (y j)).toReal) * (∏ r : rest, (μ r.1 (z r)).toReal) else 0) =
      if y ∈ E then ((Cslib.Probability.PMF.iid Q s) y).toReal else 0 := by
    intro y
    split_ifs with hy
    · rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (r : rest) (a : α) ↦ (μ r.1 a).toReal)]
      have hone : ∏ r : rest, ∑ a : α, (μ r.1 a).toReal = 1 :=
        Finset.prod_eq_one fun r _ ↦ pmf_sum_toReal_eq_one (μ r.1)
      rw [hone, mul_one, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    · simp
  simp_rw [hinner]

/-- **Exact joint distribution of `extractFirstS`**: for `q` i.i.d. rejection-sampling trials
(`rejTrial P acc` with `p_acc > 0`), the probability that at least `s` trials are accepted AND the
first `s` accepted samples lie in an event `E` equals `Pr[N_acc ≥ s] * Pr_{iid Q s}[E]`! -/
theorem extractFirstS_prob_eq {α : Type*} [Fintype α] (P : PMF α) (acc : α → ℝ)
    (h0 : ∀ a, 0 ≤ acc a) (h1 : ∀ a, acc a ≤ 1) {q s : ℕ}
    (hp_pos : 0 < pmfExpect P acc) (E : Set (Fin s → α)) :
    let Q := weightsToPMF (fun a ↦ (P a).toReal * acc a)
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (h0 a)) (pmfExpect_eq P acc ▸ hp_pos)
    ((Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q).toOuterMeasure
        {z : Fin q → α × Bool | ∃ y ∈ E, extractFirstS s z = some y}).toReal =
      ((Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q).toOuterMeasure
        {z : Fin q → α × Bool |
          s ≤ (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card}).toReal *
      ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E).toReal := by
  intro Q
  classical
  have hp_le1 : pmfExpect P acc ≤ 1 :=
    le_trans (pmfExpect_mono P h1) (le_of_eq (pmfExpect_const P 1))
  obtain ⟨Q_rej, hfac⟩ := rejTrial_eq_bernoulli_bind P acc h0 h1 hp_pos
  set B := bernoulliPMF (pmfExpect P acc) hp_pos.le hp_le1
  let K : Bool → PMF (α × Bool) := fun b ↦ (if b then Q else Q_rej).map fun a ↦ (a, b)
  have hiid_eq : Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q =
      (Cslib.Probability.PMF.iid B q).bind fun b ↦ Cslib.Probability.PMF.piFin fun i ↦ K (b i) := by
    rw [hfac, ← Cslib.Probability.PMF.piFin_const, ← Cslib.Probability.PMF.piFin_const,
      ← Cslib.Probability.PMF.piFin_bind]
  have hLHS : ((Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q).toOuterMeasure
      {z | ∃ y ∈ E, extractFirstS s z = some y}).toReal =
      ∑ b : Fin q → Bool, ((Cslib.Probability.PMF.iid B q) b).toReal *
        (if s ≤ (Finset.univ.filter fun i : Fin q ↦ b i = true).card then
          ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E).toReal else 0) := by
    rw [hiid_eq, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    let μb : Fin q → PMF α := fun i ↦ if b i then Q else Q_rej
    have hmap : Cslib.Probability.PMF.piFin (fun i ↦ K (b i)) =
        (Cslib.Probability.PMF.piFin μb).map (fun x i ↦ (x i, b i)) := by
      exact Cslib.Probability.PMF.piFin_map μb (fun i a ↦ (a, b i))
    rw [hmap, Cslib.Probability.PMF.sum_map_mul]
    by_cases hcard : s ≤ (Finset.univ.filter fun i : Fin q ↦ b i = true).card
    · simp only [hcard, ↓reduceIte]
      have hcond : ∀ x : Fin q → α,
          ((∃ y ∈ E, extractFirstS s (fun i ↦ (x i, b i)) = some y) ↔
            (fun j ↦ x (firstTrueIndices b hcard j)) ∈ E) := by
        intro x
        simp only [extractFirstS, hcard, ↓reduceDIte, Option.some.injEq, exists_eq_right']
      have hsum : ∑ x : Fin q → α,
          ((Cslib.Probability.PMF.piFin μb) x).toReal *
            (if (fun i ↦ (x i, b i)) ∈ {z | ∃ y ∈ E, extractFirstS s z = some y} then 1 else 0) =
          ((Cslib.Probability.PMF.piFin μb).toOuterMeasure
            {x | (fun j ↦ x (firstTrueIndices b hcard j)) ∈ E}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Set.mem_ofPred_eq, hcond x]
      rw [hsum]
      refine piFin_extract_embedding_prob μb Q (firstTrueIndices b hcard) (fun j ↦ ?_) E
      dsimp only [μb]
      rw [firstTrueIndices_eq_true b hcard j]
      simp
    · simp only [hcard, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnone : extractFirstS s (fun i ↦ (x i, b i)) = none := by
        simp [extractFirstS, hcard]
      simp [hnone]
  have hRHS_acc : ((Cslib.Probability.PMF.iid (rejTrial P acc h0 h1) q).toOuterMeasure
      {z | s ≤ (Finset.univ.filter fun i : Fin q ↦ (z i).2 = true).card}).toReal =
      ∑ b : Fin q → Bool, ((Cslib.Probability.PMF.iid B q) b).toReal *
        (if s ≤ (Finset.univ.filter fun i : Fin q ↦ b i = true).card then 1 else 0) := by
    rw [hiid_eq, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    let μb : Fin q → PMF α := fun i ↦ if b i then Q else Q_rej
    have hmap : Cslib.Probability.PMF.piFin (fun i ↦ K (b i)) =
        (Cslib.Probability.PMF.piFin μb).map (fun x i ↦ (x i, b i)) :=
      Cslib.Probability.PMF.piFin_map μb (fun i a ↦ (a, b i))
    rw [hmap, Cslib.Probability.PMF.sum_map_mul]
    simp only [Set.mem_ofPred_eq, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  rw [hLHS, hRHS_acc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring


end Papers.arxiv_2505_08957
