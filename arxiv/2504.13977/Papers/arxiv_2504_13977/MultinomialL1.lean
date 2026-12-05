module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Debiased Pearson's $\chi^2$ Test and Multinomial $\ell_1$ Separation Rates

Formalization of the debiased Pearson's $\chi^2$ test statistic and its $\ell_1$ minimax
separation guarantee (`\label{eq:fingerprint_test}` and `\label{thm:multinomial_l1_rates}`,
reproving Theorem 3.2 of Balakrishnan–Wasserman 2019 directly on multinomial fingerprints via
order-2 U-statistics without external axioms or Poissonization) for Lucas Kania, Larry Wasserman,
and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`,
Section 3.2, lines 343–351).

## Main declarations

* Debiased $\chi^2$ test: `fingerprintWeight`, `debiasedChi2Stat`, `debiasedPearsonTest`,
  `sum_fingerprintWeight_le_two`, `debiasedPearsonTest_valid`.
* Order-2 U-statistic identity and Hoeffding variance decomposition: `observedFingerprint_le`,
  `sum_observedFingerprint_Iic`, `normKrawtchouk_two_observedFingerprint_eq_uStat`, `chi2Kernel`,
  `mul_debiasedChi2Stat_eq_uStat`, `uStat_expectation`, `uStat_variance_eq`, `uStat_variance_le`.
* First- and second-order kernel bounds: `chi2Kernel_sigma1_sq_le`, `chi2Kernel_sigma2_sq_le`,
  `debiasedChi2Stat_expectation`, `debiasedChi2Stat_variance_le`.
* Main rate theorem: `multinomial_l1_rates`.

## Source correspondence

* Section 3.2 (`\label{sec:debiased_pearson_test}`): Equations `(344)`–`(347)`,
  `\label{eq:fingerprint_test}`, and `\label{thm:multinomial_l1_rates}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Debiased Pearson's $\chi^2$ Statistic and Test -/

/-- Variance-floor weight `max (1 / (t + 1)) (μ_{b_{j,t}(π₀)})` in the debiased $\chi^2$
denominator. -/
def fingerprintWeight (t : ℕ) (π₀ : MixingDist) (j : ℕ) : ℝ :=
  max (1 / ((t : ℝ) + 1)) (muVal (expectedFingerprint t π₀ j))

/-- Unfolding lemma for `fingerprintWeight`. -/
theorem fingerprintWeight_def (t : ℕ) (π₀ : MixingDist) (j : ℕ) :
    fingerprintWeight t π₀ j =
      max (1 / ((t : ℝ) + 1)) (muVal (expectedFingerprint t π₀ j)) := rfl

/-- Positivity of `fingerprintWeight`. -/
theorem fingerprintWeight_pos (t : ℕ) (π₀ : MixingDist) (j : ℕ) :
    0 < fingerprintWeight t π₀ j :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Lower bound `(t + 1)⁻¹ ≤ fingerprintWeight t π₀ j`. -/
theorem one_div_add_one_le_fingerprintWeight (t : ℕ) (π₀ : MixingDist) (j : ℕ) :
    1 / ((t : ℝ) + 1) ≤ fingerprintWeight t π₀ j :=
  le_max_left _ _

/-- Lower bound `muVal (expectedFingerprint t π₀ j) ≤ fingerprintWeight t π₀ j`. -/
theorem muVal_expectedFingerprint_le_fingerprintWeight (t : ℕ) (π₀ : MixingDist) (j : ℕ) :
    muVal (expectedFingerprint t π₀ j) ≤ fingerprintWeight t π₀ j :=
  le_max_right _ _

/-- Total denominator weight bound `∑ j ∈ Iic t, fingerprintWeight t π₀ j ≤ 2`. -/
theorem sum_fingerprintWeight_le_two (t : ℕ) (π₀ : MixingDist) :
    ∑ j ∈ Finset.Iic t, fingerprintWeight t π₀ j ≤ 2 := by
  have hpt : ∀ j ∈ Finset.Iic t,
      fingerprintWeight t π₀ j ≤ 1 / ((t : ℝ) + 1) + expectedFingerprint t π₀ j := fun j _ ↦ by
    have hmu0 := muVal_nonneg (expectedFingerprint_nonneg t π₀ j)
      (expectedFingerprint_le_one t π₀ j)
    have hmup : muVal (expectedFingerprint t π₀ j) ≤ expectedFingerprint t π₀ j := by
      rw [muVal_apply]; nlinarith [expectedFingerprint_nonneg t π₀ j]
    exact (max_le_add_of_nonneg (by positivity) hmu0).trans (by linarith)
  calc ∑ j ∈ Finset.Iic t, fingerprintWeight t π₀ j
      ≤ ∑ j ∈ Finset.Iic t, (1 / ((t : ℝ) + 1) + expectedFingerprint t π₀ j) :=
        Finset.sum_le_sum hpt
    _ = 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_one_div_cancel (by positivity), sum_expectedFingerprint_Iic]; norm_num

/-- Debiased Pearson's $\chi^2$ test statistic `ℓ̂_2(X)` (eq. 344). -/
def debiasedChi2Stat (n t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) : ℝ :=
  (1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
    normKrawtchouk 2 (observedFingerprint x j) (expectedFingerprint t π₀ j) n /
      fingerprintWeight t π₀ j

/-- Unfolding lemma for `debiasedChi2Stat`. -/
theorem debiasedChi2Stat_def (n t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    debiasedChi2Stat n t π₀ x = (1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
      normKrawtchouk 2 (observedFingerprint x j) (expectedFingerprint t π₀ j) n /
        fingerprintWeight t π₀ j := rfl

/-- Evaluation formula for `debiasedChi2Stat`. -/
theorem debiasedChi2Stat_apply (n t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    debiasedChi2Stat n t π₀ x = (1 / ((t : ℝ) + 1)) * ∑ j ∈ Finset.Iic t,
      normKrawtchouk 2 (observedFingerprint x j) (expectedFingerprint t π₀ j) n /
        fingerprintWeight t π₀ j := rfl

/-- Measurability of `debiasedChi2Stat n t π₀` on the countable domain `Fin n → ℕ`. -/
theorem measurable_debiasedChi2Stat (n t : ℕ) (π₀ : MixingDist) :
    Measurable (debiasedChi2Stat n t π₀) :=
  measurable_of_countable _

/-- Debiased Pearson's $\chi^2$ test rejecting when `debiasedChi2Stat` strictly exceeds its
`1 - α` null quantile. -/
def debiasedPearsonTest (n t : ℕ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide
    (debiasedChi2Stat n t π₀ x > quantile (iidMarginalMeasure n t π₀) (debiasedChi2Stat n t π₀) α)

/-- Unfolding lemma for `debiasedPearsonTest`. -/
theorem debiasedPearsonTest_def (n t : ℕ) (π₀ : MixingDist) (α : ℝ) (x : Fin n → ℕ) :
    debiasedPearsonTest n t π₀ α x = decide
      (debiasedChi2Stat n t π₀ x >
        quantile (iidMarginalMeasure n t π₀) (debiasedChi2Stat n t π₀) α) := rfl

/-- Level-`α` Type I error validity of `debiasedPearsonTest` for any `0 < α`. -/
theorem debiasedPearsonTest_valid (n t : ℕ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) := by
  have hval := quantile_test_valid (n := n) (t := t) (D₀ := {π₀})
    (T := debiasedChi2Stat n t π₀) hα
    ⟨quantile (iidMarginalMeasure n t π₀) (debiasedChi2Stat n t π₀) α,
      fun _ ⟨π₂, hπ₂, hq⟩ ↦ by rw [Set.mem_singleton_iff.mp hπ₂] at hq; exact hq.le⟩
  intro π₁ hπ₁
  have heq : sSup {q : ℝ | ∃ π₂ ∈ ({π₀} : Set MixingDist),
      q = quantile (iidMarginalMeasure n t π₂) (debiasedChi2Stat n t π₀) α} =
      quantile (iidMarginalMeasure n t π₀) (debiasedChi2Stat n t π₀) α := by
    rw [show {q : ℝ | ∃ π₂ ∈ ({π₀} : Set MixingDist),
      q = quantile (iidMarginalMeasure n t π₂) (debiasedChi2Stat n t π₀) α} =
      {quantile (iidMarginalMeasure n t π₀) (debiasedChi2Stat n t π₀) α} by ext; simp,
      csSup_singleton]
  simpa only [debiasedPearsonTest_def, heq] using hval π₁ hπ₁

/-! ### Order-2 U-Statistic Identity and Variance Decomposition -/

/-- Each observed fingerprint count `observedFingerprint x j` is at most `n`. -/
theorem observedFingerprint_le {n : ℕ} (x : Fin n → ℕ) (j : ℕ) :
    observedFingerprint x j ≤ n := by
  rw [observedFingerprint_def]
  exact (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega :
    ∑ i : Fin n, (if x i = j then 1 else 0) ≤ ∑ _ : Fin n, 1).trans_eq (by simp)

/-- If every sample coordinate satisfies `x i ≤ t`, the observed fingerprints over `0..t` sum
to `n`. -/
theorem sum_observedFingerprint_Iic {n t : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t) :
    ∑ j ∈ Finset.Iic t, observedFingerprint x j = n := by
  simp_rw [observedFingerprint_def]; rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    simp [Finset.sum_ite_eq, Finset.mem_Iic.mpr (hx i)] :
      ∑ i : Fin n, ∑ j ∈ Finset.Iic t, (if x i = j then 1 else 0) = ∑ _ : Fin n, 1).trans
    (by simp)

/-- Order-2 U-statistic identity for `normKrawtchouk 2 (observedFingerprint x j) p n` when
`2 ≤ n`. -/
theorem normKrawtchouk_two_observedFingerprint_eq_uStat {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ)
    (j : ℕ) (p : ℝ) :
    normKrawtchouk 2 (observedFingerprint x j) p n =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          ((if x a = j then (1 : ℝ) else 0) - p) * ((if x b = j then (1 : ℝ) else 0) - p) := by
  let u : Fin n → ℝ := fun a ↦ if x a = j then (1 : ℝ) else 0
  have hsum_u : ∑ a : Fin n, u a = (observedFingerprint x j : ℝ) := by
    rw [observedFingerprint_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp [u]; split_ifs <;> simp
  have hsum_sq : ∑ a : Fin n, (u a - p) ^ 2 =
      (observedFingerprint x j : ℝ) * (1 - 2 * p) + (n : ℝ) * p ^ 2 := by
    simp_rw [show ∀ a : Fin n, (u a - p) ^ 2 = u a * (1 - 2 * p) + p ^ 2 from
      fun a ↦ by dsimp [u]; split_ifs <;> ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum_dbl :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (u a - p) * (u b - p)) =
        ((observedFingerprint x j : ℝ) - (n : ℝ) * p) ^ 2 - (n : ℝ) * p ^ 2 -
          (observedFingerprint x j : ℝ) * (1 - 2 * p) := by
    have hinner (a : Fin n) :
        (∑ b ∈ Finset.univ.erase a, (u a - p) * (u b - p)) =
          (u a - p) * ((observedFingerprint x j : ℝ) - (n : ℝ) * p) - (u a - p) ^ 2 := by
      have htot : (∑ b : Fin n, (u a - p) * (u b - p)) =
          (u a - p) * ((observedFingerprint x j : ℝ) - (n : ℝ) * p) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_u, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith [Finset.add_sum_erase Finset.univ (fun b ↦ (u a - p) * (u b - p))
        (Finset.mem_univ a), show (u a - p) * (u a - p) = (u a - p) ^ 2 by ring]
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum_u,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq]; ring
  rw [normKrawtchouk_two hn (observedFingerprint_le x j) p, div_eq_inv_mul, hsum_dbl, mul_comm]

/-- Symmetric order-2 U-statistic kernel associated with `debiasedChi2Stat`. -/
def chi2Kernel (t : ℕ) (π₀ : MixingDist) (u v : ℕ) : ℝ :=
  ∑ j ∈ Finset.Iic t,
    ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) *
      ((if v = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) / fingerprintWeight t π₀ j

/-- Unfolding lemma for `chi2Kernel`. -/
theorem chi2Kernel_def (t : ℕ) (π₀ : MixingDist) (u v : ℕ) :
    chi2Kernel t π₀ u v = ∑ j ∈ Finset.Iic t,
      ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) *
        ((if v = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) /
          fingerprintWeight t π₀ j := rfl

/-- Symmetry of `chi2Kernel`. -/
theorem chi2Kernel_symm (t : ℕ) (π₀ : MixingDist) (u v : ℕ) :
    chi2Kernel t π₀ u v = chi2Kernel t π₀ v u := by
  rw [chi2Kernel_def, chi2Kernel_def]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact U-statistic representation of `((t : ℝ) + 1) * debiasedChi2Stat n t π₀ x` for
`2 ≤ n`. -/
theorem mul_debiasedChi2Stat_eq_uStat {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π₀ : MixingDist)
    (x : Fin n → ℕ) :
    ((t : ℝ) + 1) * debiasedChi2Stat n t π₀ x =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, chi2Kernel t π₀ (x a) (x b) := by
  rw [debiasedChi2Stat_def, ← mul_assoc, mul_one_div_cancel (by positivity : (t : ℝ) + 1 ≠ 0),
    one_mul]
  simp_rw [normKrawtchouk_two_observedFingerprint_eq_uStat hn, div_eq_mul_inv, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  simp_rw [← div_eq_mul_inv, Finset.sum_div, chi2Kernel_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Every function `F : (Fin k → ℕ) → ℝ` lies in `L^r` under `iidMarginalMeasure k t π`. -/
theorem memLp_iidMarginalMeasure (k t : ℕ) (π : MixingDist) (F : (Fin k → ℕ) → ℝ)
    (r : ℝ≥0∞) : MemLp F r (iidMarginalMeasure k t π) := by
  let S : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.Iic t
  refine MemLp.of_bound (measurable_of_countable F).aestronglyMeasurable (∑ w ∈ S, |F w|) ?_
  filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure k t π)] with z hz
  rw [Real.norm_eq_abs]; exact Finset.single_le_sum (f := fun w ↦ |F w|) (fun _ _ ↦ abs_nonneg _)
    (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (hz i))

/-- Pushing forward `iidMarginalMeasure n t π` along an embedding `e : Fin k ↪ Fin n` recovers
`iidMarginalMeasure k t π`. -/
theorem map_iidMarginalMeasure_embedding {n k : ℕ} (t : ℕ) (π : MixingDist)
    (e : Fin k ↪ Fin n) :
    (iidMarginalMeasure n t π).map (fun x i ↦ x (e i)) = iidMarginalMeasure k t π := by
  let φ : (Fin n → ℕ) → (Fin k → ℕ) := fun x i ↦ x (e i)
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  rw [iidMarginalMeasure_def]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
  let t' : Fin n → Set ℕ := fun j ↦ ⋂ (i : Fin k) (_ : e i = j), s i
  have hpre : φ ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t' := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, φ, t']
    exact ⟨fun h j i hij ↦ hij ▸ h i, fun h i ↦ h (e i) i rfl⟩
  rw [hpre, Measure.pi_pi]
  let im : Finset (Fin n) := Finset.univ.image e
  rw [← Finset.prod_mul_prod_compl im]
  have him : (∏ j ∈ im, marginalMeasure t π (t' j)) = ∏ i : Fin k, marginalMeasure t π (s i) := by
    rw [Finset.prod_image fun a _ b _ hab ↦ e.injective hab]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; ext y; simp [t', e.injective.eq_iff]
  have hcompl : (∏ j ∈ imᶜ, marginalMeasure t π (t' j)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : ∀ i : Fin k, e i ≠ j := fun i heq ↦
      (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    rw [show t' j = Set.univ by ext y; simp [t', hnot], measure_univ]
  rw [him, hcompl, mul_one]

/-- Expectation of a `k`-coordinate projection along `e : Fin k ↪ Fin n` under
`iidMarginalMeasure n t π`. -/
theorem integral_iidMarginalMeasure_comp_embedding {n k : ℕ} (t : ℕ) (π : MixingDist)
    (e : Fin k ↪ Fin n) (F : (Fin k → ℕ) → ℝ) :
    ∫ x, F (fun i ↦ x (e i)) ∂(iidMarginalMeasure n t π) =
      ∫ z, F z ∂(iidMarginalMeasure k t π) := by
  have hφ : AEMeasurable (fun x : Fin n → ℕ ↦ fun i : Fin k ↦ x (e i))
      (iidMarginalMeasure n t π) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)).aemeasurable
  rw [← map_iidMarginalMeasure_embedding t π e,
    integral_map hφ (measurable_of_countable F).aestronglyMeasurable]

private lemma integral_iidMarginalMeasure_succ (k t : ℕ) (π : MixingDist)
    (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∫ z, F z ∂(iidMarginalMeasure (k + 1) t π) =
      ∫ u, ∫ w, F (Fin.cons u w) ∂(iidMarginalMeasure k t π) ∂(marginalMeasure t π) := by
  let ν : Measure ℕ := marginalMeasure t π
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
  have hint0 : Integrable F (Measure.pi fun _ : Fin (k + 1) ↦ ν) := by
    simpa [iidMarginalMeasure_def] using
      (memLp_iidMarginalMeasure (k + 1) t π F 1).integrable le_rfl
  have hint : Integrable (fun p : ℕ × (Fin k → ℕ) ↦ F (Fin.cons p.1 p.2))
      (ν.prod (Measure.pi fun _ : Fin k ↦ ν)) := by
    simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero] using mp.symm.integrable_comp_of_integrable hint0
  rw [iidMarginalMeasure_def, ← mp.symm.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, cast_eq]
  rw [integral_prod _ hint, iidMarginalMeasure_def]

private lemma integral_iidMarginalMeasure_one (t : ℕ) (π : MixingDist) (f : ℕ → ℝ) :
    ∫ z : Fin 1 → ℕ, f (z 0) ∂(iidMarginalMeasure 1 t π) = ∫ u, f u ∂(marginalMeasure t π) := by
  rw [integral_iidMarginalMeasure_succ 0 t π fun z ↦ f (z 0)]
  simp only [Fin.cons_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_iidMarginalMeasure_two (t : ℕ) (π : MixingDist) (f : ℕ → ℕ → ℝ) :
    ∫ z : Fin 2 → ℕ, f (z 0) (z 1) ∂(iidMarginalMeasure 2 t π) =
      ∫ u, ∫ v, f u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
  rw [integral_iidMarginalMeasure_succ 1 t π fun z ↦ f (z 0) (z 1)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans
    (integral_iidMarginalMeasure_one t π (f u)))
  rw [Fin.cons_zero, show (1 : Fin 2) = Fin.succ 0 from by decide, Fin.cons_succ]

private lemma integral_iidMarginalMeasure_three (t : ℕ) (π : MixingDist) (f : ℕ → ℕ → ℕ → ℝ) :
    ∫ z : Fin 3 → ℕ, f (z 0) (z 1) (z 2) ∂(iidMarginalMeasure 3 t π) =
      ∫ u, ∫ v, ∫ w, f u v w ∂(marginalMeasure t π) ∂(marginalMeasure t π)
        ∂(marginalMeasure t π) := by
  rw [integral_iidMarginalMeasure_succ 2 t π fun z ↦ f (z 0) (z 1) (z 2)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans
    (integral_iidMarginalMeasure_two t π (f u)))
  rw [Fin.cons_zero, show (1 : Fin 3) = Fin.succ 0 from by decide, Fin.cons_succ,
    show (2 : Fin 3) = Fin.succ 1 from by decide, Fin.cons_succ]

private lemma integral_iidMarginalMeasure_four (t : ℕ) (π : MixingDist)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∫ z : Fin 4 → ℕ, f (z 0) (z 1) (z 2) (z 3) ∂(iidMarginalMeasure 4 t π) =
      ∫ u, ∫ v, ∫ w, ∫ y, f u v w y ∂(marginalMeasure t π) ∂(marginalMeasure t π)
        ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
  rw [integral_iidMarginalMeasure_succ 3 t π fun z ↦ f (z 0) (z 1) (z 2) (z 3)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans
    (integral_iidMarginalMeasure_three t π (f u)))
  rw [Fin.cons_zero, show (1 : Fin 4) = Fin.succ 0 from by decide, Fin.cons_succ,
    show (2 : Fin 4) = Fin.succ 1 from by decide, Fin.cons_succ,
    show (3 : Fin 4) = Fin.succ 2 from by decide, Fin.cons_succ]

/-- Expectation of an order-2 U-statistic under `iidMarginalMeasure n t π` (`2 ≤ n`). -/
theorem uStat_expectation {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π : MixingDist) (g : ℕ → ℕ → ℝ) :
    ∫ x, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (x a) (x b) ∂(iidMarginalMeasure n t π) =
      ∫ u, ∫ v, g u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hint (a b : Fin n) : Integrable (fun x : Fin n → ℕ ↦ g (x a) (x b))
      (iidMarginalMeasure n t π) := (memLp_iidMarginalMeasure n t π _ 1).integrable le_rfl
  rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ hint a b]
  have hterm (a b : Fin n) (hb : b ∈ Finset.univ.erase a) :
      ∫ x : Fin n → ℕ, g (x a) (x b) ∂(iidMarginalMeasure n t π) =
        ∫ u, ∫ v, g u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
    let e : Fin 2 ↪ Fin n := ⟨![a, b], fun i j hij ↦ by
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      fin_cases i <;> fin_cases j <;> simp_all [hba.symm]⟩
    exact (integral_iidMarginalMeasure_comp_embedding t π e fun z ↦ g (z 0) (z 1)).trans
      (integral_iidMarginalMeasure_two t π g)
  have hinner (a : Fin n) :
      ∫ x, ∑ b ∈ Finset.univ.erase a, g (x a) (x b) ∂(iidMarginalMeasure n t π) =
        ((n : ℝ) - 1) * ∫ u, ∫ v, g u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
    rw [integral_finsetSum _ fun b _ ↦ hint a b, Finset.sum_congr rfl fun b hb ↦ hterm a b hb,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0, hn1]

private lemma integral_ker_mul_ker {n t : ℕ} (π : MixingDist) (g0 : ℕ → ℕ → ℝ)
    (hsym : ∀ u v, g0 u v = g0 v u)
    (hzero : ∫ u, ∫ v, g0 u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) = 0)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ x : Fin n → ℕ, g0 (x a) (x b) * g0 (x c) (x d) ∂(iidMarginalMeasure n t π) =
      (if c = a ∧ d = b then
          ∫ u, ∫ v, g0 u v ^ 2 ∂(marginalMeasure t π) ∂(marginalMeasure t π) else 0) +
        (if c = b ∧ d = a then
          ∫ u, ∫ v, g0 u v ^ 2 ∂(marginalMeasure t π) ∂(marginalMeasure t π) else 0) +
        (if c = a ∧ d ≠ b then
          ∫ u, (∫ v, g0 u v ∂(marginalMeasure t π)) ^ 2 ∂(marginalMeasure t π) else 0) +
        (if c = b ∧ d ≠ a then
          ∫ u, (∫ v, g0 u v ∂(marginalMeasure t π)) ^ 2 ∂(marginalMeasure t π) else 0) +
        (if d = a ∧ c ≠ b then
          ∫ u, (∫ v, g0 u v ∂(marginalMeasure t π)) ^ 2 ∂(marginalMeasure t π) else 0) +
        (if d = b ∧ c ≠ a then
          ∫ u, (∫ v, g0 u v ∂(marginalMeasure t π)) ^ 2 ∂(marginalMeasure t π) else 0) := by
  let ν := marginalMeasure t π
  let s1 := ∫ u, (∫ v, g0 u v ∂ν) ^ 2 ∂ν
  let s2 := ∫ u, ∫ v, g0 u v ^ 2 ∂ν ∂ν
  have h2 (p q : Fin n) (hpq : p ≠ q) :
      ∫ x : Fin n → ℕ, g0 (x p) (x q) ^ 2 ∂(iidMarginalMeasure n t π) = s2 := by
    let e : Fin 2 ↪ Fin n := ⟨![p, q], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hpq.symm]⟩
    exact (integral_iidMarginalMeasure_comp_embedding t π e fun z ↦ g0 (z 0) (z 1) ^ 2).trans
      (integral_iidMarginalMeasure_two t π fun u v ↦ g0 u v ^ 2)
  have h3 (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
      ∫ x : Fin n → ℕ, g0 (x p) (x q) * g0 (x p) (x r) ∂(iidMarginalMeasure n t π) = s1 := by
    let e : Fin 3 ↪ Fin n := ⟨![p, q, r], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [hpq.symm, hpr.symm, hqr.symm]⟩
    rw [show ∫ x : Fin n → ℕ, g0 (x p) (x q) * g0 (x p) (x r) ∂(iidMarginalMeasure n t π) =
      ∫ u, ∫ v, ∫ w, g0 u v * g0 u w ∂ν ∂ν ∂ν from
        (integral_iidMarginalMeasure_comp_embedding t π e
          fun z ↦ g0 (z 0) (z 1) * g0 (z 0) (z 2)).trans
          (integral_iidMarginalMeasure_three t π fun u v w ↦ g0 u v * g0 u w)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      simp_rw [integral_const_mul]; rw [integral_mul_const, ← sq])
  have h4 (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
      ∫ x : Fin n → ℕ, g0 (x a) (x b) * g0 (x c) (x d) ∂(iidMarginalMeasure n t π) = 0 := by
    let e : Fin 4 ↪ Fin n := ⟨![a, b, c, d], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [hab.symm, hcd.symm, hac.symm, had.symm, hbc.symm, hbd.symm]⟩
    rw [show ∫ x : Fin n → ℕ, g0 (x a) (x b) * g0 (x c) (x d) ∂(iidMarginalMeasure n t π) =
      ∫ u, ∫ v, ∫ w, ∫ y, g0 u v * g0 w y ∂ν ∂ν ∂ν ∂ν from
        (integral_iidMarginalMeasure_comp_embedding t π e
          fun z ↦ g0 (z 0) (z 1) * g0 (z 2) (z 3)).trans
          (integral_iidMarginalMeasure_four t π fun u v w y ↦ g0 u v * g0 w y)]
    dsimp only [ν]; simp_rw [integral_const_mul, hzero, mul_zero, integral_zero]
  by_cases hca : c = a
  · subst hca; by_cases hdb : d = b
    · subst hdb
      simp only [true_and, hcd, Ne.symm hcd, ne_eq, not_true_eq_false,
        and_false, false_and, ↓reduceIte, add_zero]
      simp_rw [← sq]; exact h2 c d hcd
    · simp only [true_and, hab, hcd.symm, hdb, ne_eq, not_false_eq_true,
        and_false, false_and, ↓reduceIte, add_zero, zero_add]
      exact h3 c b d hab hcd (Ne.symm hdb)
  · by_cases hcb : c = b
    · subst hcb; by_cases hda : d = a
      · subst hda
        simp only [hab, hcd, ne_eq, not_false_eq_true, not_true_eq_false,
          true_and, false_and, and_false, ↓reduceIte, add_zero, zero_add]
        rw [show (fun x : Fin n → ℕ ↦ g0 (x d) (x c) * g0 (x c) (x d)) =
          fun x ↦ g0 (x d) (x c) ^ 2 from funext fun x ↦ by rw [hsym (x c) (x d), sq]]
        exact h2 d c hab
      · simp only [hca, hcd.symm, hda, ne_eq, not_false_eq_true, true_and,
          false_and, and_false, ↓reduceIte, add_zero, zero_add]
        rw [show (fun x : Fin n → ℕ ↦ g0 (x a) (x c) * g0 (x c) (x d)) =
          fun x ↦ g0 (x c) (x a) * g0 (x c) (x d) from funext fun x ↦ by rw [hsym (x a) (x c)]]
        exact h3 c a d (Ne.symm hab) hcd (Ne.symm hda)
    · by_cases hda : d = a
      · subst hda
        simp only [hab, hcd, hcb, ne_eq, not_false_eq_true, true_and,
          false_and, and_false, ↓reduceIte, add_zero, zero_add]
        rw [show (fun x : Fin n → ℕ ↦ g0 (x d) (x b) * g0 (x c) (x d)) =
          fun x ↦ g0 (x d) (x b) * g0 (x d) (x c) from funext fun x ↦ by rw [hsym (x c) (x d)]]
        exact h3 d b c hab (Ne.symm hcd) (Ne.symm hcb)
      · by_cases hdb : d = b
        · subst hdb
          simp only [hca, hcd, hda, ne_eq, not_false_eq_true, true_and,
            false_and, and_false, ↓reduceIte, add_zero, zero_add]
          rw [show (fun x : Fin n → ℕ ↦ g0 (x a) (x d) * g0 (x c) (x d)) =
            fun x ↦ g0 (x d) (x a) * g0 (x d) (x c) from
              funext fun x ↦ by rw [hsym (x a) (x d), hsym (x c) (x d)]]
          exact h3 d a c (Ne.symm hab) (Ne.symm hcd) (Ne.symm hca)
        · simp only [hca, hcb, hda, hdb, false_and, ↓reduceIte, add_zero]
          exact h4 (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb)

private lemma sum_erase_card_sub_two {n : ℕ} (hn : 2 ≤ n) (p q : Fin n) (hpq : p ≠ q) :
    (((Finset.univ.erase p).erase q).card : ℝ) = (n : ℝ) - 2 := by
  have hcard : ((Finset.univ.erase p).erase q).card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]; omega
  rw [hcard, Nat.cast_sub hn]; norm_num

private lemma sum_pair_eq_point {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (val : ℝ) :
    ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k, (if k = p ∧ d = q then val else 0) = val := by
  have h1 (k : Fin n) : ∑ d ∈ Finset.univ.erase k, (if k = p ∧ d = q then val else 0) =
      if k = p then val else 0 := by by_cases hkp : k = p <;> simp [hkp, hpq.symm]
  simp_rw [h1]; simp

private lemma sum_pair_ind_left {n : ℕ} (hn : 2 ≤ n) (p q : Fin n) (hpq : p ≠ q) (val : ℝ) :
    ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k, (if k = p ∧ d ≠ q then val else 0) =
      ((n : ℝ) - 2) * val := by
  have h1 (k : Fin n) : ∑ d ∈ Finset.univ.erase k, (if k = p ∧ d ≠ q then val else 0) =
      if k = p then ((n : ℝ) - 2) * val else 0 := by
    by_cases hkp : k = p
    · subst hkp; simp only [true_and, ↓reduceIte]
      rw [← Finset.sum_filter, show (Finset.univ.erase k).filter (· ≠ q) =
          (Finset.univ.erase k).erase q by ext d; simp [and_comm],
        Finset.sum_const, nsmul_eq_mul, sum_erase_card_sub_two hn k q hpq]
    · simp [hkp]
  simp_rw [h1]; simp

private lemma sum_pair_ind_right {n : ℕ} (hn : 2 ≤ n) (p q : Fin n) (hpq : p ≠ q) (val : ℝ) :
    ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k, (if d = p ∧ k ≠ q then val else 0) =
      ((n : ℝ) - 2) * val := by
  have hsub (f : Fin n → Fin n → ℝ) :
      ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k, f k d =
        (∑ k : Fin n, ∑ d : Fin n, f k d) - ∑ k : Fin n, f k k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (f k) (Finset.mem_univ k))
  rw [hsub, Finset.sum_comm, ← hsub (fun d k ↦ if d = p ∧ k ≠ q then val else 0)]
  exact sum_pair_ind_left hn p q hpq val

/-- Exact Hoeffding variance identity for any symmetric order-2 U-statistic under
`iidMarginalMeasure n t π` when `2 ≤ n`. -/
theorem uStat_variance_eq {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π : MixingDist) (g : ℕ → ℕ → ℝ)
    (hsym : ∀ u v, g u v = g v u) :
    let ν := marginalMeasure t π
    let μ := ∫ u, ∫ v, g u v ∂ν ∂ν
    let g₁ := fun u ↦ ∫ v, (g u v - μ) ∂ν
    let s1 := ∫ u, g₁ u ^ 2 ∂ν
    let s2 := ∫ u, ∫ v, (g u v - μ) ^ 2 ∂ν ∂ν
    variance (fun x : Fin n → ℕ ↦
        ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (x a) (x b))
        (iidMarginalMeasure n t π) =
      (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * s1 +
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) * s2 := by
  intro ν μ g₁ s1 s2
  let P := iidMarginalMeasure n t π
  let c := ((n : ℝ) * ((n : ℝ) - 1))⁻¹
  let U : (Fin n → ℕ) → ℝ := fun x ↦ c * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (x a) (x b)
  let g0 : ℕ → ℕ → ℝ := fun u v ↦ g u v - μ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hsym' : ∀ u v, g0 u v = g0 v u := fun u v ↦ by simp [g0, hsym u v]
  have hzero : ∫ u, ∫ v, g0 u v ∂ν ∂ν = 0 := by
    have h1 (u : ℕ) : ∫ v, g0 u v ∂ν = (∫ v, g u v ∂ν) - μ := by
      simp only [g0]; rw [integral_sub (integrable_marginalMeasure t π _) (integrable_const μ),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [h1]; rw [integral_sub (integrable_marginalMeasure t π _) (integrable_const μ),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hcard : ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, (1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 (a : Fin n) : ∑ _ ∈ Finset.univ.erase a, (1 : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcenter (x : Fin n → ℕ) :
      U x - ∫ y, U y ∂P = c * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g0 (x a) (x b) := by
    rw [uStat_expectation t hn π g]
    have hmu : μ = c * ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, μ := by
      rw [show ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, μ =
        (∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, (1 : ℝ)) * μ by simp_rw [Finset.sum_mul, one_mul],
        hcard, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hn0 hn1), one_mul]
    calc U x - μ
        = c * (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (x a) (x b)) -
            c * (∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, μ) := by rw [← hmu]
      _ = c * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (g (x a) (x b) - μ) := by
          rw [← mul_sub]; congr 1; simp_rw [← Finset.sum_sub_distrib]
  change variance U P = _; rw [variance_eq_integral (measurable_of_countable U).aemeasurable]
  simp_rw [hcenter, mul_pow, integral_const_mul]
  have hsq (x : Fin n → ℕ) :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g0 (x a) (x b)) ^ 2 =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k,
          g0 (x a) (x b) * g0 (x k) (x d) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have hint (a b k d : Fin n) :
      Integrable (fun x : Fin n → ℕ ↦ g0 (x a) (x b) * g0 (x k) (x d)) P :=
    (memLp_iidMarginalMeasure n t π _ 1).integrable le_rfl
  simp_rw [hsq]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun d _ ↦ hint a b k d]
  have hinner_ab (a b : Fin n) (hb : b ∈ Finset.univ.erase a) :
      ∫ x : Fin n → ℕ, ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k,
          g0 (x a) (x b) * g0 (x k) (x d) ∂P = 4 * ((n : ℝ) - 2) * s1 + 2 * s2 := by
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun d _ ↦ hint a b k d]
    simp_rw [fun k ↦ integral_finsetSum _ fun d _ ↦ hint a b k d]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun d hd ↦
      integral_ker_mul_ker π g0 hsym' hzero hab (Finset.mem_erase.mp hd).1.symm]
    simp_rw [Finset.sum_add_distrib]
    rw [sum_pair_eq_point a b hab s2, sum_pair_eq_point b a hab.symm s2,
      sum_pair_ind_left hn a b hab s1, sum_pair_ind_left hn b a hab.symm s1,
      sum_pair_ind_right hn a b hab s1, sum_pair_ind_right hn b a hab.symm s1]; ring
  have ha (a : Fin n) :
      ∫ x : Fin n → ℕ, ∑ b ∈ Finset.univ.erase a,
          ∑ k : Fin n, ∑ d ∈ Finset.univ.erase k, g0 (x a) (x b) * g0 (x k) (x d) ∂P =
        ((n : ℝ) - 1) * (4 * ((n : ℝ) - 2) * s1 + 2 * s2) := by
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun d _ ↦ hint a b k d,
      Finset.sum_congr rfl fun b hb ↦ hinner_ab a b hb, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [c]; field_simp [hn0, hn1]

/-- Upper-bound Hoeffding variance inequality for any symmetric order-2 U-statistic under
`iidMarginalMeasure n t π` when `2 ≤ n`. -/
theorem uStat_variance_le {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π : MixingDist) (g : ℕ → ℕ → ℝ)
    (hsym : ∀ u v, g u v = g v u) :
    let ν := marginalMeasure t π
    let μ := ∫ u, ∫ v, g u v ∂ν ∂ν
    let g₁ := fun u ↦ ∫ v, (g u v - μ) ∂ν
    let s1 := ∫ u, g₁ u ^ 2 ∂ν
    let s2 := ∫ u, ∫ v, (g u v - μ) ^ 2 ∂ν ∂ν
    variance (fun x : Fin n → ℕ ↦
        ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, g (x a) (x b))
        (iidMarginalMeasure n t π) ≤
      (4 / (n : ℝ)) * s1 + (2 / ((n : ℝ) * ((n : ℝ) - 1))) * s2 := by
  intro ν μ g₁ s1 s2
  rw [uStat_variance_eq t hn π g hsym]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : 0 ≤ s1 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcoeff : 4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
  linarith [mul_le_mul_of_nonneg_right hcoeff hs1]

/-! ### First- and Second-Order Bounds for `chi2Kernel` -/

/-- Cauchy–Schwarz bound relating the $\ell_1$ fingerprint discrepancy to the weighted $\ell_2$
discrepancy `m`. -/
theorem sum_abs_sub_sq_le (t : ℕ) (π π₀ : MixingDist) :
    (∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j|) ^ 2 ≤
      2 * ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  let w := fingerprintWeight t π₀
  let Δ := fun j ↦ expectedFingerprint t π j - expectedFingerprint t π₀ j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic t)
    (fun j ↦ Real.sqrt (w j)) (fun j ↦ |Δ j| / Real.sqrt (w j))
  have hlhs : ∑ j ∈ Finset.Iic t, Real.sqrt (w j) * (|Δ j| / Real.sqrt (w j)) =
      ∑ j ∈ Finset.Iic t, |Δ j| := Finset.sum_congr rfl fun j _ ↦
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (fingerprintWeight_pos t π₀ j)).ne'
  have hw_sq : ∑ j ∈ Finset.Iic t, Real.sqrt (w j) ^ 2 = ∑ j ∈ Finset.Iic t, w j :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (fingerprintWeight_pos t π₀ j).le
  have hm_sq : ∑ j ∈ Finset.Iic t, (|Δ j| / Real.sqrt (w j)) ^ 2 =
      ∑ j ∈ Finset.Iic t, Δ j ^ 2 / w j := Finset.sum_congr rfl fun j _ ↦ by
    rw [div_pow, sq_abs, Real.sq_sqrt (fingerprintWeight_pos t π₀ j).le]
  rw [hlhs, hw_sq, hm_sq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (sum_fingerprintWeight_le_two t π₀)
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le))

/-- The $\ell_1$ distance between two expected fingerprints over `0..t` is at most `2`. -/
theorem sum_abs_sub_expectedFingerprint_le_two (t : ℕ) (π π₀ : MixingDist) :
    ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j| ≤ 2 := by
  calc ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j|
      ≤ ∑ j ∈ Finset.Iic t, (expectedFingerprint t π j + expectedFingerprint t π₀ j) :=
        Finset.sum_le_sum fun j _ ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg (expectedFingerprint_nonneg t π j),
            abs_of_nonneg (expectedFingerprint_nonneg t π₀ j)])
    _ = 2 := by rw [Finset.sum_add_distrib, sum_expectedFingerprint_Iic,
        sum_expectedFingerprint_Iic]; norm_num

private lemma integral_ind_sub_expectedFingerprint (t : ℕ) (π₀ π : MixingDist) {j : ℕ}
    (hj : j ∈ Finset.Iic t) :
    ∫ v, ((if v = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) ∂(marginalMeasure t π) =
      expectedFingerprint t π j - expectedFingerprint t π₀ j := by
  rw [integral_marginalMeasure]
  simp_rw [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_expectedFingerprint_Iic, one_mul]
  congr 1; rw [Finset.sum_eq_single j (fun _ _ hvj ↦ by simp [hvj]) (fun h ↦ absurd hj h)]; simp

/-- Conditional expectation `∫ v, chi2Kernel t π₀ u v ∂(marginalMeasure t π)`. -/
theorem integral_chi2Kernel_right (t : ℕ) (π₀ π : MixingDist) (u : ℕ) :
    ∫ v, chi2Kernel t π₀ u v ∂(marginalMeasure t π) =
      ∑ j ∈ Finset.Iic t,
        ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) *
          (expectedFingerprint t π j - expectedFingerprint t π₀ j) /
            fingerprintWeight t π₀ j := by
  simp_rw [chi2Kernel_def]; rw [integral_finsetSum _ fun j _ ↦ integrable_marginalMeasure t π _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have heq : (fun v : ℕ ↦ ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) *
        ((if v = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) /
          fingerprintWeight t π₀ j) = fun v ↦ (((if u = j then (1 : ℝ) else 0) -
        expectedFingerprint t π₀ j) / fingerprintWeight t π₀ j) *
        ((if v = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) := by ext v; ring
  rw [heq, integral_const_mul, integral_ind_sub_expectedFingerprint t π₀ π hj]; ring

/-- Double expectation `∫ u, ∫ v, chi2Kernel t π₀ u v ∂(marginalMeasure t π)
∂(marginalMeasure t π)`. -/
theorem integral_integral_chi2Kernel (t : ℕ) (π₀ π : MixingDist) :
    ∫ u, ∫ v, chi2Kernel t π₀ u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) =
      ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  simp_rw [integral_chi2Kernel_right]
  rw [integral_finsetSum _ fun j _ ↦ integrable_marginalMeasure t π _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have heq : (fun u : ℕ ↦ ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) *
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) /
          fingerprintWeight t π₀ j) = fun u ↦ ((expectedFingerprint t π j -
        expectedFingerprint t π₀ j) / fingerprintWeight t π₀ j) *
        ((if u = j then (1 : ℝ) else 0) - expectedFingerprint t π₀ j) := by ext u; ring
  rw [heq, integral_const_mul, integral_ind_sub_expectedFingerprint t π₀ π hj]; ring

/-- Expectation of `((t : ℝ) + 1) * debiasedChi2Stat n t π₀ x` under `iidMarginalMeasure n t π`
for `2 ≤ n`. -/
theorem debiasedChi2Stat_expectation {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π₀ π : MixingDist) :
    ∫ x, ((t : ℝ) + 1) * debiasedChi2Stat n t π₀ x ∂(iidMarginalMeasure n t π) =
      ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  simp_rw [mul_debiasedChi2Stat_eq_uStat t hn π₀]
  rw [uStat_expectation t hn π (chi2Kernel t π₀), integral_integral_chi2Kernel]

/-- Under the null `π₀`, `debiasedChi2Stat n t π₀` has expectation `0` for `2 ≤ n`. -/
@[simp]
theorem debiasedChi2Stat_self_expectation {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π₀ : MixingDist) :
    ∫ x, debiasedChi2Stat n t π₀ x ∂(iidMarginalMeasure n t π₀) = 0 := by
  have hexp := debiasedChi2Stat_expectation t hn π₀ π₀
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero] at hexp
  rw [integral_const_mul, mul_eq_zero] at hexp; exact hexp.resolve_left (by positivity)

private lemma expectedFingerprint_div_weight_le_two {t j : ℕ} {π₀ : MixingDist}
    (hp : expectedFingerprint t π₀ j ≤ 1 / 2) :
    expectedFingerprint t π₀ j / fingerprintWeight t π₀ j ≤ 2 := by
  have hmu : expectedFingerprint t π₀ j / 2 ≤ muVal (expectedFingerprint t π₀ j) := by
    rw [muVal_apply]; nlinarith [expectedFingerprint_nonneg t π₀ j]
  exact (div_le_iff₀ (fingerprintWeight_pos t π₀ j)).mpr
    (by linarith [muVal_expectedFingerprint_le_fingerprintWeight t π₀ j])

private lemma one_sub_expectedFingerprint_div_weight_le_two {t j : ℕ} {π₀ : MixingDist}
    (hp : 1 / 2 ≤ expectedFingerprint t π₀ j) :
    (1 - expectedFingerprint t π₀ j) / fingerprintWeight t π₀ j ≤ 2 := by
  have hmu : (1 - expectedFingerprint t π₀ j) / 2 ≤ muVal (expectedFingerprint t π₀ j) := by
    rw [muVal_apply]; nlinarith [expectedFingerprint_le_one t π₀ j]
  exact (div_le_iff₀ (fingerprintWeight_pos t π₀ j)).mpr
    (by linarith [muVal_expectedFingerprint_le_fingerprintWeight t π₀ j])

private lemma expectedFingerprint_le_half_of_gt {t j jstar : ℕ} {π₀ : MixingDist}
    (hj : j ∈ Finset.Iic t) (hjs : jstar ∈ Finset.Iic t) (hne : j ≠ jstar)
    (hgt : 1 / 2 < expectedFingerprint t π₀ jstar) :
    expectedFingerprint t π₀ j ≤ 1 / 2 := by
  have hdisj : ({j, jstar} : Finset ℕ) ⊆ Finset.Iic t := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact (Finset.mem_singleton.mp hx) ▸ hjs
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hdisj
    (fun x _ _ ↦ expectedFingerprint_nonneg t π₀ x)
  rw [Finset.sum_pair hne, sum_expectedFingerprint_Iic] at hle; linarith

private lemma inv_fingerprintWeight_le (t : ℕ) (π₀ : MixingDist) (u : ℕ) :
    (fingerprintWeight t π₀ u)⁻¹ ≤ (t : ℝ) + 1 := by
  rw [inv_le_iff_one_le_mul₀ (fingerprintWeight_pos t π₀ u)]
  exact ((div_le_iff₀ (by positivity : 0 < (t : ℝ) + 1)).mp
    (one_div_add_one_le_fingerprintWeight t π₀ u)).trans_eq (mul_comm _ _)

private lemma chi2Kernel_shift_bound (t : ℕ) (π₀ π : MixingDist) (cstar : ℝ) :
    let ν := marginalMeasure t π
    let μ := ∫ u, ∫ v, chi2Kernel t π₀ u v ∂ν ∂ν
    let g₁ := fun u ↦ ∫ v, (chi2Kernel t π₀ u v - μ) ∂ν
    let c := fun j ↦ (expectedFingerprint t π j - expectedFingerprint t π₀ j) /
      fingerprintWeight t π₀ j
    ∫ u, g₁ u ^ 2 ∂ν ≤ ∑ u ∈ Finset.Iic t, expectedFingerprint t π u * (c u - cstar) ^ 2 := by
  intro ν μ g₁ c
  let p := expectedFingerprint t π₀
  let q := expectedFingerprint t π
  let w := fingerprintWeight t π₀
  have hμ_decomp : μ = (∑ j ∈ Finset.Iic t, q j * c j) - ∑ j ∈ Finset.Iic t, p j * c j := by
    change ∫ u, ∫ v, chi2Kernel t π₀ u v ∂ν ∂ν = _
    rw [integral_integral_chi2Kernel, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c, q, p]; ring
  have hg₁_eq (u : ℕ) (hu : u ∈ Finset.Iic t) : g₁ u = c u - ∑ j ∈ Finset.Iic t, q j * c j := by
    have h1 : g₁ u = (∫ v, chi2Kernel t π₀ u v ∂ν) - μ := by
      dsimp [g₁]; rw [integral_sub (integrable_marginalMeasure t π _) (integrable_const μ)]
      simp [ν, integral_const, probReal_univ]
    have hpt (j : ℕ) : ((if u = j then (1 : ℝ) else 0) - p j) * (q j - p j) / w j =
        (if j = u then c j else 0) - p j * c j := by
      dsimp [c, q, p]; by_cases huj : u = j
      · subst huj; simp; ring
      · simp [huj, Ne.symm huj]; ring
    rw [h1, integral_chi2Kernel_right, hμ_decomp]
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single u (fun _ _ hju ↦ by simp [hju]) (fun hnu ↦ absurd hu hnu)]; simp
  let Y : ℕ → ℝ := fun u ↦ c u - cstar
  let ebar := ∑ j ∈ Finset.Iic t, q j * Y j
  have hq_sum : ∑ j ∈ Finset.Iic t, q j = 1 := sum_expectedFingerprint_Iic t π
  have hg₁_Y (u : ℕ) (hu : u ∈ Finset.Iic t) : g₁ u = Y u - ebar := by
    have hsum : ∑ j ∈ Finset.Iic t, q j * (c j - cstar) =
        (∑ j ∈ Finset.Iic t, q j * c j) - cstar := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    rw [hg₁_eq u hu]; simp only [ebar, Y, hsum]; ring
  rw [integral_marginalMeasure, Finset.sum_congr rfl fun u hu ↦ by rw [smul_eq_mul, hg₁_Y u hu]]
  have hpt (u : ℕ) : q u * (Y u - ebar) ^ 2 =
      q u * Y u ^ 2 - 2 * ebar * (q u * Y u) + ebar ^ 2 * q u := by ring
  have hexpand : ∑ u ∈ Finset.Iic t, q u * (Y u - ebar) ^ 2 =
      (∑ u ∈ Finset.Iic t, q u * Y u ^ 2) - ebar ^ 2 := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum]
    change (∑ u ∈ Finset.Iic t, q u * Y u ^ 2) - 2 * ebar * ebar + ebar ^ 2 * 1 = _; ring
  rw [hexpand]; linarith [sq_nonneg ebar]

/-- First-order Hoeffding variance bound for `chi2Kernel t π₀` under `marginalMeasure t π`,
handling both `∀ j ≤ t, p_j ≤ 1/2` and the heavy-bin split `∃ j* ≤ t, 1/2 < p_{j*}`. -/
theorem chi2Kernel_sigma1_sq_le (t : ℕ) (π₀ π : MixingDist) :
    let ν := marginalMeasure t π
    let μ := ∫ u, ∫ v, chi2Kernel t π₀ u v ∂ν ∂ν
    let g₁ := fun u ↦ ∫ v, (chi2Kernel t π₀ u v - μ) ∂ν
    let m := ∑ j ∈ Finset.Iic t,
      (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 / fingerprintWeight t π₀ j
    ∫ u, g₁ u ^ 2 ∂ν ≤ 8 * m + 4 * Real.sqrt ((t : ℝ) + 1) * m * Real.sqrt m := by
  intro ν μ g₁ m
  let p := expectedFingerprint t π₀
  let q := expectedFingerprint t π
  let Δ := fun j ↦ q j - p j
  let w := fingerprintWeight t π₀
  let c := fun j ↦ Δ j / w j
  let k := (t : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hm_nn : 0 ≤ m :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
  have hc_abs (u : ℕ) (hu : u ∈ Finset.Iic t) : |c u| ≤ Real.sqrt k * Real.sqrt m := by
    have hterm : Δ u ^ 2 / w u ≤ m := Finset.single_le_sum (f := fun j ↦ Δ j ^ 2 / w j)
      (fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le) hu
    have hcu2 : c u ^ 2 ≤ k * m := by
      calc c u ^ 2 = (Δ u ^ 2 / w u) * (w u)⁻¹ := by dsimp [c]; ring
        _ ≤ m * k := mul_le_mul hterm (inv_fingerprintWeight_le t π₀ u)
            (inv_nonneg.mpr (fingerprintWeight_pos t π₀ u).le) hm_nn
        _ = k * m := mul_comm _ _
    rw [← Real.sqrt_mul hk_pos.le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcu2
  have hdelta_c_sq (u : ℕ) (hu : u ∈ Finset.Iic t) :
      Δ u * c u ^ 2 ≤ Real.sqrt k * Real.sqrt m * (Δ u ^ 2 / w u) := by
    have hw := fingerprintWeight_pos t π₀ u
    have h2 : |Δ u| * c u ^ 2 = |c u| * (Δ u ^ 2 / w u) := by
      dsimp [c]; rw [abs_div, abs_of_pos hw]; ring
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (h2 ▸ mul_le_mul_of_nonneg_right (hc_abs u hu) (div_nonneg (sq_nonneg _) hw.le))
  have hS_bound (S : Finset ℕ) (hS : S ⊆ Finset.Iic t) (hSle : ∀ u ∈ S, p u ≤ 1 / 2) :
      ∑ u ∈ S, q u * c u ^ 2 ≤ 2 * m + Real.sqrt k * m * Real.sqrt m := by
    have hsplit (u : ℕ) : q u * c u ^ 2 = p u * c u ^ 2 + Δ u * c u ^ 2 := by dsimp [Δ]; ring
    have hnn (j : ℕ) : 0 ≤ Δ j ^ 2 / w j :=
      div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
    have hp : ∑ u ∈ S, p u * c u ^ 2 ≤ 2 * m := by
      calc ∑ u ∈ S, p u * c u ^ 2 ≤ ∑ u ∈ S, 2 * (Δ u ^ 2 / w u) := Finset.sum_le_sum fun u hu ↦ by
            have := expectedFingerprint_div_weight_le_two (hSle u hu)
            have h0 := hnn u
            have heq : p u * c u ^ 2 = (p u / w u) * (Δ u ^ 2 / w u) := by dsimp [c]; ring
            nlinarith
        _ ≤ ∑ u ∈ Finset.Iic t, 2 * (Δ u ^ 2 / w u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ mul_nonneg (by norm_num) (hnn j)
        _ = 2 * m := by rw [← Finset.mul_sum]
    have hΔ : ∑ u ∈ S, Δ u * c u ^ 2 ≤ Real.sqrt k * m * Real.sqrt m := by
      calc ∑ u ∈ S, Δ u * c u ^ 2 ≤ ∑ u ∈ S, Real.sqrt k * Real.sqrt m * (Δ u ^ 2 / w u) :=
            Finset.sum_le_sum fun u hu ↦ hdelta_c_sq u (hS hu)
        _ ≤ ∑ u ∈ Finset.Iic t, Real.sqrt k * Real.sqrt m * (Δ u ^ 2 / w u) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ mul_nonneg (by positivity) (hnn j)
        _ = Real.sqrt k * m * Real.sqrt m := by rw [← Finset.mul_sum]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]; linarith
  by_cases hheavy : ∃ jstar ∈ Finset.Iic t, 1 / 2 < p jstar
  · obtain ⟨jstar, hjs_mem, hjs_gt⟩ := hheavy
    refine (chi2Kernel_shift_bound t π₀ π (c jstar)).trans ?_
    rw [← Finset.add_sum_erase (Finset.Iic t) (fun u ↦ q u * (c u - c jstar) ^ 2) hjs_mem]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    have hle1 : ∑ u ∈ (Finset.Iic t).erase jstar, q u * (c u - c jstar) ^ 2 ≤
        (∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c u ^ 2) +
          ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c jstar ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun u _ ↦ ?_
      have := expectedFingerprint_nonneg t π u; nlinarith [sq_nonneg (c u + c jstar)]
    have hpart1 : ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c u ^ 2 ≤
        4 * m + 2 * Real.sqrt k * m * Real.sqrt m := by
      rw [show ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c u ^ 2 =
        2 * ∑ u ∈ (Finset.Iic t).erase jstar, q u * c u ^ 2 by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      linarith [hS_bound _ (Finset.erase_subset _ _) fun u hu ↦
        expectedFingerprint_le_half_of_gt (Finset.erase_subset _ _ hu) hjs_mem
          (Finset.mem_erase.mp hu).1 hjs_gt]
    have hpart2 : ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c jstar ^ 2 ≤
        4 * m + 2 * Real.sqrt k * m * Real.sqrt m := by
      have hsum_q : ∑ u ∈ (Finset.Iic t).erase jstar, q u = 1 - q jstar := by
        linarith [Finset.add_sum_erase (Finset.Iic t) q hjs_mem, sum_expectedFingerprint_Iic t π]
      have hfactor : ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c jstar ^ 2 =
          2 * c jstar ^ 2 * ((1 - p jstar) - Δ jstar) := by
        rw [show ∑ u ∈ (Finset.Iic t).erase jstar, 2 * q u * c jstar ^ 2 =
          (∑ u ∈ (Finset.Iic t).erase jstar, q u) * (2 * c jstar ^ 2) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_q]
        dsimp [Δ]; ring
      have hjs0 : 0 ≤ Δ jstar ^ 2 / w jstar :=
        div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ jstar).le
      have hjs_m : Δ jstar ^ 2 / w jstar ≤ m := Finset.single_le_sum (f := fun j ↦ Δ j ^ 2 / w j)
        (fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le) hjs_mem
      have hA : 2 * c jstar ^ 2 * (1 - p jstar) ≤ 4 * m := by
        have h1p := one_sub_expectedFingerprint_div_weight_le_two hjs_gt.le
        have heq : 2 * c jstar ^ 2 * (1 - p jstar) =
            2 * ((1 - p jstar) / w jstar) * (Δ jstar ^ 2 / w jstar) := by dsimp [c]; ring
        nlinarith
      have hB : -(2 * c jstar ^ 2 * Δ jstar) ≤ 2 * Real.sqrt k * m * Real.sqrt m := by
        have h3 : 2 * c jstar ^ 2 * |Δ jstar| = 2 * |c jstar| * (Δ jstar ^ 2 / w jstar) := by
          dsimp [c]; rw [abs_div, abs_of_pos (fingerprintWeight_pos t π₀ jstar)]; ring
        have h1 : -(2 * c jstar ^ 2 * Δ jstar) ≤ 2 * |c jstar| * (Δ jstar ^ 2 / w jstar) := by
          nlinarith [neg_le_abs (Δ jstar), show 0 ≤ c jstar ^ 2 from sq_nonneg _]
        have h2 : 2 * |c jstar| * (Δ jstar ^ 2 / w jstar) ≤ 2 * (Real.sqrt k * Real.sqrt m) * m :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc_abs jstar hjs_mem) (by norm_num))
            hjs_m hjs0 (by positivity)
        linarith [show 2 * (Real.sqrt k * Real.sqrt m) * m = 2 * Real.sqrt k * m * Real.sqrt m
          by ring]
      rw [hfactor, mul_sub]; linarith
    linarith
  · push Not at hheavy
    refine (chi2Kernel_shift_bound t π₀ π 0).trans ?_
    have hnn : 0 ≤ Real.sqrt k * m * Real.sqrt m := by positivity
    simpa only [sub_zero] using (hS_bound _ Finset.Subset.rfl hheavy).trans (by linarith)

/-- Closed-form decomposition of `chi2Kernel t π₀ u v` for `u, v ≤ t`. -/
theorem chi2Kernel_eq_of_mem {t u v : ℕ} (hu : u ∈ Finset.Iic t) (hv : v ∈ Finset.Iic t)
    (π₀ : MixingDist) :
    chi2Kernel t π₀ u v =
      (if u = v then (fingerprintWeight t π₀ u)⁻¹ else 0) -
        expectedFingerprint t π₀ u / fingerprintWeight t π₀ u -
        expectedFingerprint t π₀ v / fingerprintWeight t π₀ v +
        ∑ j ∈ Finset.Iic t, expectedFingerprint t π₀ j ^ 2 / fingerprintWeight t π₀ j := by
  rw [chi2Kernel_def]
  let p := expectedFingerprint t π₀
  let w := fingerprintWeight t π₀
  change ∑ j ∈ Finset.Iic t,
      ((if u = j then (1 : ℝ) else 0) - p j) * ((if v = j then (1 : ℝ) else 0) - p j) / w j = _
  have hpt (j : ℕ) :
      ((if u = j then (1 : ℝ) else 0) - p j) * ((if v = j then (1 : ℝ) else 0) - p j) / w j =
        ((if j = u ∧ u = v then (w u)⁻¹ else 0) - (if j = u then p u / w u else 0)) -
          (if j = v then p v / w v else 0) + p j ^ 2 / w j := by
    by_cases hju : u = j <;> by_cases hjv : v = j
    · subst hju; simp [hjv]; ring
    · subst hju; simp [hjv, Ne.symm hjv]; ring
    · subst hjv; simp [hju, Ne.symm hju]; ring
    · simp [hju, hjv, Ne.symm hju, Ne.symm hjv]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ j ∈ Finset.Iic t, (if j = u ∧ u = v then (w u)⁻¹ else 0) =
      if u = v then (w u)⁻¹ else 0 := by
    by_cases huv : u = v
    · subst huv; simp [hu]
    · simp [huv]
  rw [hs1]; simp [hu, hv]; rfl

private lemma chi2Kernel_diag_term_le {t u : ℕ} {π₀ π : MixingDist}
    (hpu : expectedFingerprint t π₀ u ≤ 1 / 2) :
    expectedFingerprint t π u ^ 2 / fingerprintWeight t π₀ u ^ 2 ≤
      8 + 2 * ((t : ℝ) + 1) * ((expectedFingerprint t π u - expectedFingerprint t π₀ u) ^ 2 /
        fingerprintWeight t π₀ u) := by
  let p := expectedFingerprint t π₀ u
  let q := expectedFingerprint t π u
  let w := fingerprintWeight t π₀ u
  have hw := fingerprintWeight_pos t π₀ u
  have hqu2 : q ^ 2 ≤ 2 * p ^ 2 + 2 * (q - p) ^ 2 := by nlinarith [sq_nonneg (2 * p - q)]
  have hp_sq : p ^ 2 / w ^ 2 ≤ 4 := by
    rw [← div_pow]; have := expectedFingerprint_div_weight_le_two hpu
    nlinarith [div_nonneg (expectedFingerprint_nonneg t π₀ u) hw.le]
  have hΔ_sq : (q - p) ^ 2 / w ^ 2 ≤ ((t : ℝ) + 1) * ((q - p) ^ 2 / w) := by
    calc (q - p) ^ 2 / w ^ 2 = ((q - p) ^ 2 / w) * w⁻¹ := by ring
      _ ≤ ((q - p) ^ 2 / w) * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_left
          (inv_fingerprintWeight_le t π₀ u) (div_nonneg (sq_nonneg _) hw.le)
      _ = ((t : ℝ) + 1) * ((q - p) ^ 2 / w) := mul_comm _ _
  linarith [div_le_div_of_nonneg_right hqu2 (sq_nonneg w),
    show (2 * p ^ 2 + 2 * (q - p) ^ 2) / w ^ 2 =
      2 * (p ^ 2 / w ^ 2) + 2 * ((q - p) ^ 2 / w ^ 2) by ring]

private lemma chi2Kernel_heavy_row_abs_le {t jstar v : ℕ} {π₀ : MixingDist}
    (hjs_mem : jstar ∈ Finset.Iic t) (hv : v ∈ Finset.Iic t)
    (hjs_gt : 1 / 2 < expectedFingerprint t π₀ jstar)
    (hR0 : 0 ≤ ∑ j ∈ (Finset.Iic t).erase jstar,
      expectedFingerprint t π₀ j ^ 2 / fingerprintWeight t π₀ j)
    (hR1 : ∑ j ∈ (Finset.Iic t).erase jstar,
      expectedFingerprint t π₀ j ^ 2 / fingerprintWeight t π₀ j ≤ 1) :
    |chi2Kernel t π₀ jstar v| ≤ 3 := by
  let p := expectedFingerprint t π₀
  let w := fingerprintWeight t π₀
  let R := ∑ j ∈ (Finset.Iic t).erase jstar, p j ^ 2 / w j
  have hSp : ∑ j ∈ Finset.Iic t, p j ^ 2 / w j = p jstar ^ 2 / w jstar + R :=
    (Finset.add_sum_erase (Finset.Iic t) (fun j ↦ p j ^ 2 / w j) hjs_mem).symm
  rw [chi2Kernel_eq_of_mem hjs_mem hv π₀, hSp]
  by_cases hvj : v = jstar
  · subst hvj
    rw [show (if v = v then (w v)⁻¹ else 0) - p v / w v - p v / w v +
        (p v ^ 2 / w v + R) = (1 - p v) ^ 2 / w v + R by simp; ring]
    have h1pv : 0 ≤ 1 - p v := sub_nonneg.mpr (expectedFingerprint_le_one t π₀ v)
    have h1 : (1 - p v) * ((1 - p v) / w v) ≤ (1 / 2) * 2 := mul_le_mul (by linarith)
      (one_sub_expectedFingerprint_div_weight_le_two hjs_gt.le)
      (div_nonneg h1pv (fingerprintWeight_pos t π₀ v).le) (by norm_num)
    have h0 : 0 ≤ (1 - p v) ^ 2 / w v := div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ v).le
    have h1' : (1 - p v) ^ 2 / w v ≤ 1 := by
      rw [show (1 - p v) ^ 2 / w v = (1 - p v) * ((1 - p v) / w v) by ring]; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [show (if jstar = v then (w jstar)⁻¹ else 0) - p jstar / w jstar - p v / w v +
        (p jstar ^ 2 / w jstar + R) =
        -(p jstar * (1 - p jstar) / w jstar) - p v / w v + R by simp [Ne.symm hvj]; ring]
    have hmu1 : 0 ≤ p jstar * (1 - p jstar) / w jstar := div_nonneg (muVal_nonneg
      (expectedFingerprint_nonneg t π₀ jstar) (expectedFingerprint_le_one t π₀ jstar))
      (fingerprintWeight_pos t π₀ jstar).le
    have hmu2 : p jstar * (1 - p jstar) / w jstar ≤ 1 :=
      (div_le_one (fingerprintWeight_pos t π₀ jstar)).mpr
        (muVal_expectedFingerprint_le_fingerprintWeight t π₀ jstar)
    have hpv0 : 0 ≤ p v / w v :=
      div_nonneg (expectedFingerprint_nonneg t π₀ v) (fingerprintWeight_pos t π₀ v).le
    have hpv2 := expectedFingerprint_div_weight_le_two
      (expectedFingerprint_le_half_of_gt hv hjs_mem hvj hjs_gt)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma chi2Kernel_offdiag_B_sq_le {t u v : ℕ} {π₀ : MixingDist} {R : ℝ}
    (hpu : expectedFingerprint t π₀ u ≤ 1 / 2) (hpv : expectedFingerprint t π₀ v ≤ 1 / 2)
    (hR0 : 0 ≤ R) (hR2 : R ≤ 2) :
    (-expectedFingerprint t π₀ u / fingerprintWeight t π₀ u -
      expectedFingerprint t π₀ v / fingerprintWeight t π₀ v + R) ^ 2 ≤ 16 := by
  have hpu0 : 0 ≤ expectedFingerprint t π₀ u / fingerprintWeight t π₀ u :=
    div_nonneg (expectedFingerprint_nonneg t π₀ u) (fingerprintWeight_pos t π₀ u).le
  have hpv0 : 0 ≤ expectedFingerprint t π₀ v / fingerprintWeight t π₀ v :=
    div_nonneg (expectedFingerprint_nonneg t π₀ v) (fingerprintWeight_pos t π₀ v).le
  have hpu2 := expectedFingerprint_div_weight_le_two hpu
  have hpv2 := expectedFingerprint_div_weight_le_two hpv
  have habs := abs_le.mpr (⟨by linarith, by linarith⟩ :
    -4 ≤ -(expectedFingerprint t π₀ u / fingerprintWeight t π₀ u) -
      expectedFingerprint t π₀ v / fingerprintWeight t π₀ v + R ∧ _)
  rw [← neg_div] at habs; linarith [sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2]

private lemma chi2Kernel_diag_sum_le (t : ℕ) (π₀ π : MixingDist) (S : Finset ℕ)
    (hS : S ⊆ Finset.Iic t) (hSle : ∀ u ∈ S, expectedFingerprint t π₀ u ≤ 1 / 2) :
    ∑ u ∈ S, ∑ v ∈ S,
        expectedFingerprint t π u * expectedFingerprint t π v *
          (if u = v then (fingerprintWeight t π₀ u)⁻¹ ^ 2 else 0) ≤
      8 * ((t : ℝ) + 1) + 2 * ((t : ℝ) + 1) * ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  let q := expectedFingerprint t π
  let p := expectedFingerprint t π₀
  let w := fingerprintWeight t π₀
  let k := (t : ℝ) + 1
  have hdiag (u : ℕ) (hu : u ∈ S) :
      ∑ v ∈ S, q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) = q u ^ 2 / w u ^ 2 := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu.symm]) (fun hnu ↦ absurd hu hnu)]
    simp; ring
  calc ∑ u ∈ S, ∑ v ∈ S, q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0)
      = ∑ u ∈ S, q u ^ 2 / w u ^ 2 := Finset.sum_congr rfl hdiag
    _ ≤ ∑ u ∈ S, (8 + 2 * k * ((q u - p u) ^ 2 / w u)) :=
        Finset.sum_le_sum fun u hu ↦ chi2Kernel_diag_term_le (hSle u hu)
    _ ≤ ∑ u ∈ Finset.Iic t, (8 + 2 * k * ((q u - p u) ^ 2 / w u)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ ↦ by
          have : 0 ≤ (q j - p j) ^ 2 / w j :=
            div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
          positivity
    _ = 8 * k + 2 * k * ∑ j ∈ Finset.Iic t, (q j - p j) ^ 2 / w j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Iic, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]; change k * 8 + 2 * k * _ = _; ring

private lemma sum_sq_div_weight_le {t : ℕ} {π₀ : MixingDist} {S : Finset ℕ}
    (hSle : ∀ j ∈ S, expectedFingerprint t π₀ j ≤ 1 / 2) :
    ∑ j ∈ S, expectedFingerprint t π₀ j ^ 2 / fingerprintWeight t π₀ j ≤
      2 * ∑ j ∈ S, expectedFingerprint t π₀ j := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hdiv := expectedFingerprint_div_weight_le_two (hSle j hj)
  have heq : expectedFingerprint t π₀ j ^ 2 / fingerprintWeight t π₀ j =
      expectedFingerprint t π₀ j * (expectedFingerprint t π₀ j / fingerprintWeight t π₀ j) := by
    ring
  nlinarith [expectedFingerprint_nonneg t π₀ j]

private lemma chi2Kernel_sigma2_heavy (t : ℕ) (π₀ π : MixingDist) {jstar : ℕ}
    (hjs_mem : jstar ∈ Finset.Iic t) (hjs_gt : 1 / 2 < expectedFingerprint t π₀ jstar) :
    ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t,
        expectedFingerprint t π u * expectedFingerprint t π v * chi2Kernel t π₀ u v ^ 2 ≤
      178 * ((t : ℝ) + 1) + 12 * ((t : ℝ) + 1) * ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  let p := expectedFingerprint t π₀
  let q := expectedFingerprint t π
  let Δ := fun j ↦ q j - p j
  let w := fingerprintWeight t π₀
  let k := (t : ℝ) + 1
  let m := ∑ j ∈ Finset.Iic t, Δ j ^ 2 / w j
  let S' := (Finset.Iic t).erase jstar
  let R := ∑ j ∈ S', p j ^ 2 / w j
  have hk_ge1 : 1 ≤ k := by dsimp [k]; linarith [show (0 : ℝ) ≤ t by positivity]
  have hm_nn : 0 ≤ m :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
  have hR0 : 0 ≤ R :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
  have hS'_le : ∀ j ∈ S', p j ≤ 1 / 2 := fun j hj ↦ expectedFingerprint_le_half_of_gt
    (Finset.erase_subset _ _ hj) hjs_mem (Finset.mem_erase.mp hj).1 hjs_gt
  have hsum_p : ∑ j ∈ S', p j = 1 - p jstar := by
    linarith [Finset.add_sum_erase (Finset.Iic t) p hjs_mem, sum_expectedFingerprint_Iic t π₀]
  have hR1 : R ≤ 1 := by
    linarith [sum_sq_div_weight_le hS'_le, hsum_p]
  have hSp : ∑ j ∈ Finset.Iic t, p j ^ 2 / w j = p jstar ^ 2 / w jstar + R :=
    (Finset.add_sum_erase (Finset.Iic t) (fun j ↦ p j ^ 2 / w j) hjs_mem).symm
  have hsum_q : ∑ u ∈ S', q u = 1 - q jstar := by
    linarith [Finset.add_sum_erase (Finset.Iic t) q hjs_mem, sum_expectedFingerprint_Iic t π]
  have hsplit_all :
      ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t, q u * q v * chi2Kernel t π₀ u v ^ 2 =
        (∑ v ∈ Finset.Iic t, q jstar * q v * chi2Kernel t π₀ jstar v ^ 2) +
          (∑ u ∈ S', q u * q jstar * chi2Kernel t π₀ u jstar ^ 2) +
          ∑ u ∈ S', ∑ v ∈ S', q u * q v * chi2Kernel t π₀ u v ^ 2 := by
    rw [← Finset.add_sum_erase (Finset.Iic t)
      (fun u ↦ ∑ v ∈ Finset.Iic t, q u * q v * chi2Kernel t π₀ u v ^ 2) hjs_mem]
    have hinner (u : ℕ) : ∑ v ∈ Finset.Iic t, q u * q v * chi2Kernel t π₀ u v ^ 2 =
        q u * q jstar * chi2Kernel t π₀ u jstar ^ 2 +
          ∑ v ∈ S', q u * q v * chi2Kernel t π₀ u v ^ 2 :=
      (Finset.add_sum_erase (Finset.Iic t) (fun v ↦ q u * q v * chi2Kernel t π₀ u v ^ 2)
        hjs_mem).symm
    simp_rw [hinner, Finset.sum_add_distrib, add_assoc]; dsimp only [S']
  have hrow_pt (v : ℕ) (hv : v ∈ Finset.Iic t) :
      q jstar * q v * chi2Kernel t π₀ jstar v ^ 2 ≤ 9 * q v := by
    have habs := abs_le.mp (chi2Kernel_heavy_row_abs_le hjs_mem hv hjs_gt hR0 hR1)
    have hsq : chi2Kernel t π₀ jstar v ^ 2 ≤ 9 := by linarith [sq_le_sq' habs.1 habs.2]
    nlinarith [expectedFingerprint_nonneg t π v, expectedFingerprint_nonneg t π jstar,
      expectedFingerprint_le_one t π jstar, mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (expectedFingerprint_nonneg t π jstar) (expectedFingerprint_nonneg t π v))]
  have hrow : ∑ v ∈ Finset.Iic t, q jstar * q v * chi2Kernel t π₀ jstar v ^ 2 ≤ 9 :=
    (Finset.sum_le_sum hrow_pt).trans_eq
      (by rw [← Finset.mul_sum, sum_expectedFingerprint_Iic, mul_one])
  have hcol : ∑ u ∈ S', q u * q jstar * chi2Kernel t π₀ u jstar ^ 2 ≤ 9 := by
    have hq_sum : ∑ u ∈ Finset.Iic t, q u = 1 := sum_expectedFingerprint_Iic t π
    calc ∑ u ∈ S', q u * q jstar * chi2Kernel t π₀ u jstar ^ 2
        ≤ ∑ u ∈ S', 9 * q u := Finset.sum_le_sum fun u hu ↦ by
            have hle := hrow_pt u (Finset.erase_subset _ _ hu)
            rwa [chi2Kernel_symm, mul_comm (q jstar) (q u)] at hle
      _ ≤ ∑ u ∈ Finset.Iic t, 9 * q u := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun u _ _ ↦ mul_nonneg (by norm_num)
            (expectedFingerprint_nonneg t π u)
      _ = 9 := by rw [← Finset.mul_sum, hq_sum, mul_one]
  have hpt_uv (u v : ℕ) (hu : u ∈ S') (hv : v ∈ S') :
      q u * q v * chi2Kernel t π₀ u v ^ 2 ≤
        3 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) +
          48 * q u * q v + 3 * q u * q v * (p jstar ^ 2 / w jstar) ^ 2 := by
    rw [chi2Kernel_eq_of_mem (Finset.erase_subset _ _ hu) (Finset.erase_subset _ _ hv) π₀, hSp]
    let A := if u = v then (w u)⁻¹ else 0
    let B := -p u / w u - p v / w v + R
    let C := p jstar ^ 2 / w jstar
    have h3sq : (A + B + C) ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2 := by
      nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
    have hA2 : A ^ 2 = if u = v then (w u)⁻¹ ^ 2 else 0 := by dsimp [A]; split_ifs <;> simp
    have hB2 : B ^ 2 ≤ 16 :=
      chi2Kernel_offdiag_B_sq_le (hS'_le u hu) (hS'_le v hv) hR0 (by linarith)
    have hq0 := mul_nonneg (expectedFingerprint_nonneg t π u) (expectedFingerprint_nonneg t π v)
    rw [show (if u = v then (w u)⁻¹ else 0) - p u / w u - p v / w v + (C + R) = A + B + C by
      dsimp [A, B, C]; ring]
    have hmul := mul_le_mul_of_nonneg_left h3sq hq0
    rw [hA2] at hmul; nlinarith [mul_le_mul_of_nonneg_left hB2 hq0]
  have hT1 : ∑ u ∈ S', ∑ v ∈ S', 3 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) ≤
      24 * k + 6 * k * m := by
    rw [show ∑ u ∈ S', ∑ v ∈ S', 3 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) =
      3 * ∑ u ∈ S', ∑ v ∈ S', q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) by
        simp_rw [mul_assoc, ← Finset.mul_sum]]
    linarith [chi2Kernel_diag_sum_le t π₀ π S' (Finset.erase_subset _ _) hS'_le]
  have hT2 : ∑ u ∈ S', ∑ v ∈ S', 48 * q u * q v ≤ 48 * k := by
    have hq_nn : 0 ≤ ∑ u ∈ S', q u := Finset.sum_nonneg fun u _ ↦ expectedFingerprint_nonneg t π u
    have hq_le : ∑ u ∈ S', q u ≤ 1 := by
      rw [hsum_q]; linarith [expectedFingerprint_nonneg t π jstar]
    rw [show ∑ u ∈ S', ∑ v ∈ S', 48 * q u * q v = 48 * (∑ u ∈ S', q u) * (∑ v ∈ S', q v) by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]]
    nlinarith
  have hT3 : ∑ u ∈ S', ∑ v ∈ S', 3 * q u * q v * (p jstar ^ 2 / w jstar) ^ 2 ≤
      24 * k + 6 * k * m := by
    have hfac : ∑ u ∈ S', ∑ v ∈ S', 3 * q u * q v * (p jstar ^ 2 / w jstar) ^ 2 =
        3 * ((1 - q jstar) * (p jstar ^ 2 / w jstar)) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_q]; ring
    have h1q : 0 ≤ 1 - q jstar := sub_nonneg.mpr (expectedFingerprint_le_one t π jstar)
    have hw_pos := fingerprintWeight_pos t π₀ jstar
    have h1w : (1 - q jstar) * (p jstar ^ 2 / w jstar) ≤ 2 + |Δ jstar| / w jstar := by
      have hp1 : p jstar ^ 2 ≤ 1 := pow_le_one₀ (expectedFingerprint_nonneg t π₀ jstar)
        (expectedFingerprint_le_one t π₀ jstar)
      have hle1 : (1 - q jstar) * (p jstar ^ 2 / w jstar) ≤ (1 - q jstar) / w jstar := by
        linarith [mul_le_mul_of_nonneg_left hp1 (div_nonneg h1q hw_pos.le),
          show (1 - q jstar) * (p jstar ^ 2 / w jstar) = ((1 - q jstar) / w jstar) * p jstar ^ 2
            by ring]
      have h1p := one_sub_expectedFingerprint_div_weight_le_two hjs_gt.le
      have hneg : -(Δ jstar / w jstar) ≤ |Δ jstar| / w jstar := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hw_pos.le
      linarith [show (1 - q jstar) / w jstar = (1 - p jstar) / w jstar - Δ jstar / w jstar by
        dsimp [Δ]; ring]
    have hc2 : (|Δ jstar| / w jstar) ^ 2 ≤ k * m := by
      have hterm : Δ jstar ^ 2 / w jstar ≤ m := Finset.single_le_sum (f := fun j ↦ Δ j ^ 2 / w j)
        (fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le) hjs_mem
      calc (|Δ jstar| / w jstar) ^ 2 = (Δ jstar ^ 2 / w jstar) * (w jstar)⁻¹ := by
            rw [div_pow, sq_abs]; ring
        _ ≤ m * k := mul_le_mul hterm (inv_fingerprintWeight_le t π₀ jstar)
            (inv_nonneg.mpr hw_pos.le) hm_nn
        _ = k * m := mul_comm _ _
    have h0 := pow_le_pow_left₀ (mul_nonneg h1q (div_nonneg (sq_nonneg _) hw_pos.le)) h1w 2
    have h1 : (2 + |Δ jstar| / w jstar) ^ 2 ≤ 8 + 2 * (|Δ jstar| / w jstar) ^ 2 := by
      nlinarith [sq_nonneg (2 - |Δ jstar| / w jstar)]
    rw [hfac]; nlinarith
  have hmain : ∑ u ∈ S', ∑ v ∈ S', q u * q v * chi2Kernel t π₀ u v ^ 2 ≤ 96 * k + 12 * k * m := by
    have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpt_uv u v hu hv
    simp_rw [Finset.sum_add_distrib] at hsum; linarith
  rw [hsplit_all]; linarith

private lemma chi2Kernel_sigma2_light (t : ℕ) (π₀ π : MixingDist)
    (hheavy : ∀ j ∈ Finset.Iic t, expectedFingerprint t π₀ j ≤ 1 / 2) :
    ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t,
        expectedFingerprint t π u * expectedFingerprint t π v * chi2Kernel t π₀ u v ^ 2 ≤
      178 * ((t : ℝ) + 1) + 12 * ((t : ℝ) + 1) * ∑ j ∈ Finset.Iic t,
        (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 /
          fingerprintWeight t π₀ j := by
  let p := expectedFingerprint t π₀
  let q := expectedFingerprint t π
  let w := fingerprintWeight t π₀
  let k := (t : ℝ) + 1
  let m := ∑ j ∈ Finset.Iic t, (q j - p j) ^ 2 / w j
  have hk_ge1 : 1 ≤ k := by dsimp [k]; linarith [show (0 : ℝ) ≤ t by positivity]
  have hm_nn : 0 ≤ m :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le
  have hSp : ∑ j ∈ Finset.Iic t, p j ^ 2 / w j ≤ 2 :=
    (sum_sq_div_weight_le hheavy).trans_eq (by rw [sum_expectedFingerprint_Iic, mul_one])
  have hpt_uv (u v : ℕ) (hu : u ∈ Finset.Iic t) (hv : v ∈ Finset.Iic t) :
      q u * q v * chi2Kernel t π₀ u v ^ 2 ≤
        2 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) + 32 * q u * q v := by
    rw [chi2Kernel_eq_of_mem hu hv π₀]
    let A := if u = v then (w u)⁻¹ else 0
    let B := -p u / w u - p v / w v + ∑ j ∈ Finset.Iic t, p j ^ 2 / w j
    have h2sq : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 = if u = v then (w u)⁻¹ ^ 2 else 0 := by dsimp [A]; split_ifs <;> simp
    have hB2 : B ^ 2 ≤ 16 := chi2Kernel_offdiag_B_sq_le (hheavy u hu) (hheavy v hv)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (fingerprintWeight_pos t π₀ j).le) hSp
    have hq0 := mul_nonneg (expectedFingerprint_nonneg t π u) (expectedFingerprint_nonneg t π v)
    rw [show (if u = v then (w u)⁻¹ else 0) - p u / w u - p v / w v +
      ∑ j ∈ Finset.Iic t, p j ^ 2 / w j = A + B by dsimp [A, B]; ring]
    have hmul := mul_le_mul_of_nonneg_left h2sq hq0
    rw [hA2] at hmul; nlinarith [mul_le_mul_of_nonneg_left hB2 hq0]
  have hT1 : ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t,
        2 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) ≤ 16 * k + 4 * k * m := by
    rw [show ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t,
        2 * q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0) =
      2 * ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t, q u * q v * (if u = v then (w u)⁻¹ ^ 2 else 0)
        by simp_rw [mul_assoc, ← Finset.mul_sum]]
    linarith [chi2Kernel_diag_sum_le t π₀ π (Finset.Iic t) Finset.Subset.rfl hheavy]
  have hT2 : ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t, 32 * q u * q v = 32 := by
    have hq_sum : ∑ u ∈ Finset.Iic t, q u = 1 := sum_expectedFingerprint_Iic t π
    simp_rw [mul_assoc, ← Finset.mul_sum, hq_sum, mul_one]; rw [hq_sum, mul_one]
  have hsum := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpt_uv u v hu hv
  simp_rw [Finset.sum_add_distrib] at hsum
  have hk_m0 : 0 ≤ k * m := mul_nonneg (by positivity) hm_nn; linarith

/-- Second-order Hoeffding variance bound for `chi2Kernel t π₀` under `marginalMeasure t π`. -/
theorem chi2Kernel_sigma2_sq_le (t : ℕ) (π₀ π : MixingDist) :
    let ν := marginalMeasure t π
    let μ := ∫ u, ∫ v, chi2Kernel t π₀ u v ∂ν ∂ν
    let m := ∑ j ∈ Finset.Iic t,
      (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 / fingerprintWeight t π₀ j
    ∫ u, ∫ v, (chi2Kernel t π₀ u v - μ) ^ 2 ∂ν ∂ν ≤
      178 * ((t : ℝ) + 1) + 12 * ((t : ℝ) + 1) * m := by
  intro ν μ m
  have hvar_le_sq : ∫ u, ∫ v, (chi2Kernel t π₀ u v - μ) ^ 2 ∂ν ∂ν ≤
      ∫ u, ∫ v, chi2Kernel t π₀ u v ^ 2 ∂ν ∂ν := by
    have hm : Measurable (fun z : Fin 2 → ℕ ↦ chi2Kernel t π₀ (z 0) (z 1)) :=
      measurable_of_countable _
    have hvar := variance_le_expectation_sq (μ := iidMarginalMeasure 2 t π) hm.aestronglyMeasurable
    dsimp only [Pi.pow_apply] at hvar
    rwa [variance_eq_integral hm.aemeasurable,
      integral_iidMarginalMeasure_two t π (chi2Kernel t π₀),
      integral_iidMarginalMeasure_two t π (fun u v ↦ (chi2Kernel t π₀ u v - μ) ^ 2),
      integral_iidMarginalMeasure_two t π (fun u v ↦ chi2Kernel t π₀ u v ^ 2)] at hvar
  refine hvar_le_sq.trans ?_
  have hexp_sum : ∫ u, ∫ v, chi2Kernel t π₀ u v ^ 2 ∂ν ∂ν =
      ∑ u ∈ Finset.Iic t, ∑ v ∈ Finset.Iic t,
        expectedFingerprint t π u * expectedFingerprint t π v * chi2Kernel t π₀ u v ^ 2 := by
    rw [integral_marginalMeasure]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_mul, integral_marginalMeasure, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_eq_mul, mul_assoc]
  rw [hexp_sum]
  by_cases hheavy : ∃ jstar ∈ Finset.Iic t, 1 / 2 < expectedFingerprint t π₀ jstar
  · obtain ⟨jstar, hjs_mem, hjs_gt⟩ := hheavy; exact chi2Kernel_sigma2_heavy t π₀ π hjs_mem hjs_gt
  · push Not at hheavy; exact chi2Kernel_sigma2_light t π₀ π hheavy

/-- Variance bound for `((t : ℝ) + 1) * debiasedChi2Stat n t π₀` under `iidMarginalMeasure n t π`
for `2 ≤ n`. -/
theorem debiasedChi2Stat_variance_le {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π₀ π : MixingDist) :
    let m := ∑ j ∈ Finset.Iic t,
      (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 / fingerprintWeight t π₀ j
    let k := (t : ℝ) + 1
    variance (fun x ↦ k * debiasedChi2Stat n t π₀ x) (iidMarginalMeasure n t π) ≤
      (4 / (n : ℝ)) * (8 * m + 4 * Real.sqrt k * m * Real.sqrt m) +
        (4 / (n : ℝ) ^ 2) * (178 * k + 12 * k * m) := by
  intro m k
  rw [show (fun x : Fin n → ℕ ↦ k * debiasedChi2Stat n t π₀ x) = fun x ↦
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
      chi2Kernel t π₀ (x a) (x b) from funext fun x ↦ mul_debiasedChi2Stat_eq_uStat t hn π₀ x]
  have hvar := uStat_variance_le t hn π (chi2Kernel t π₀) (chi2Kernel_symm t π₀)
  have hs1 := chi2Kernel_sigma1_sq_le t π₀ π
  have hs2 := chi2Kernel_sigma2_sq_le t π₀ π
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_le : 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
  have hs2_nn : 0 ≤ ∫ u, ∫ v, (chi2Kernel t π₀ u v -
      ∫ a, ∫ b, chi2Kernel t π₀ a b ∂(marginalMeasure t π) ∂(marginalMeasure t π)) ^ 2
        ∂(marginalMeasure t π) ∂(marginalMeasure t π) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 4 / (n : ℝ))
  have h2 := mul_le_mul hden_le hs2 hs2_nn (by positivity); linarith

/-- Null variance bound for `((t : ℝ) + 1) * debiasedChi2Stat n t π₀` under
`iidMarginalMeasure n t π₀` for `2 ≤ n`. -/
theorem debiasedChi2Stat_self_variance_le {n : ℕ} (t : ℕ) (hn : 2 ≤ n) (π₀ : MixingDist) :
    variance (fun x ↦ ((t : ℝ) + 1) * debiasedChi2Stat n t π₀ x)
        (iidMarginalMeasure n t π₀) ≤
      712 * ((t : ℝ) + 1) / (n : ℝ) ^ 2 := by
  have h := debiasedChi2Stat_variance_le t hn π₀ π₀
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, mul_zero, add_zero, Real.sqrt_zero] at h
  exact h.trans_eq (by ring)

/-! ### Minimax $\ell_1$ Separation Rate (`thm:multinomial_l1_rates`) -/

/-- Scaling property of the upper quantile: `quantile P (fun x ↦ c * T x) α = c * quantile P T α`
for `0 < c`, `0 < α < 1`, and measurable `T`. -/
theorem quantile_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : Measurable T) {α c : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hc : 0 < c) :
    quantile P (fun x ↦ c * T x) α = c * quantile P T α := by
  obtain ⟨hne1, hbdd1⟩ := quantile_set_nonempty_bddBelow (P := P) (measurable_const.mul hT) hα₀ hα₁
  obtain ⟨hne2, hbdd2⟩ := quantile_set_nonempty_bddBelow (P := P) hT hα₀ hα₁
  have heq_set (u : ℝ) : (P.real {x | c * T x > u} ≤ α) ↔ (P.real {x | T x > u / c} ≤ α) := by
    rw [show ({x : Ω | c * T x > u} : Set Ω) = {x : Ω | T x > u / c} by
      ext x; simp only [Set.mem_ofPred_eq, gt_iff_lt, div_lt_iff₀' hc]]
  rw [quantile_def, quantile_def]; refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]; refine le_csInf hne2 fun v hv ↦ ?_
    rw [div_le_iff₀' hc]; refine csInf_le hbdd1 ?_
    change P.real {x | c * T x > c * v} ≤ α
    rw [heq_set, mul_div_cancel_left₀ _ hc.ne']; exact hv
  · refine le_csInf hne1 fun u hu ↦ ?_
    rw [← le_div_iff₀' hc]; refine csInf_le hbdd2 ?_
    change P.real {x | T x > u / c} ≤ α; exact (heq_set u).mp hu

private lemma multinomial_l1_rate_algebra {α β C n t m v0 v1 : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hC_ge4 : 4 ≤ C)
    (hC_rhs : 100 * (α ^ (-(1 / 4 : ℝ)) + β ^ (-(1 / 2 : ℝ))) ≤ C)
    (hn2 : 2 ≤ n) (ht1 : 1 ≤ t) (hm_pos : 0 < m)
    (hm_lb : C ^ 2 * (Real.sqrt t / n) / 2 ≤ m) (hsep_ub : C ^ 2 * (Real.sqrt t / n) ≤ 4)
    (hv0_nn : 0 ≤ v0) (hv0 : v0 ≤ 712 * (t + 1) / n ^ 2) (hv1_nn : 0 ≤ v1)
    (hv1 : v1 ≤ (4 / n) * (8 * m + 4 * Real.sqrt (t + 1) * m * Real.sqrt m) +
      (4 / n ^ 2) * (178 * (t + 1) + 12 * (t + 1) * m)) :
    Real.sqrt (v0 / α) < m / 3 ∧ Real.sqrt (v1 / β) < m / 4 := by
  let k : ℝ := t + 1
  let r : ℝ := Real.sqrt t / n
  have hk_pos : 0 < k := by linarith
  have hk_le : k ≤ 2 * t := by dsimp [k]; linarith
  have hr_pos : 0 < r := by positivity
  have hC_pos : 0 < C := by linarith
  have hr_ub : r ≤ 4 / C ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hr_le_m : r ≤ 2 * m / C ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hr2_eq : r ^ 2 = t / n ^ 2 := by dsimp [r]; rw [div_pow, Real.sq_sqrt (by linarith)]
  have hk_n2_m2 : k / n ^ 2 ≤ 8 * m ^ 2 / C ^ 4 := by
    calc k / n ^ 2 ≤ 2 * (t / n ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hk_le (by positivity)
      _ = 2 * r ^ 2 := by rw [hr2_eq]
      _ ≤ 2 * (2 * m / C ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le_m 2) (by norm_num)
      _ = 8 * m ^ 2 / C ^ 4 := by ring
  have hk_n2_m : k / n ^ 2 ≤ 16 * m / C ^ 4 := by
    calc k / n ^ 2 ≤ 2 * (t / n ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hk_le (by positivity)
      _ = 2 * (r * r) := by rw [← hr2_eq, sq]
      _ ≤ 2 * ((4 / C ^ 2) * (2 * m / C ^ 2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hr_ub hr_le_m hr_pos.le (by positivity)) (by norm_num)
      _ = 16 * m / C ^ 4 := by ring
  have hsk_m2 : Real.sqrt k / n ≤ 4 * Real.sqrt m / C ^ 2 := by
    have hsq := Real.sqrt_le_sqrt hk_n2_m
    rwa [Real.sqrt_div hk_pos.le, Real.sqrt_sq (by linarith : 0 ≤ n), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsq
  have hC_alpha : 10 ^ 8 ≤ C ^ 4 * α := by
    have : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ₀ _
    have hp := pow_le_pow_left₀ (by positivity) (by linarith : 100 * α ^ (-(1 / 4 : ℝ)) ≤ C) 4
    have hpow : (α ^ (-(1 / 4 : ℝ))) ^ 4 = α⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα₀.le]; norm_num [Real.rpow_neg_one]
    rw [mul_pow, hpow] at hp
    have hm := mul_le_mul_of_nonneg_right hp hα₀.le
    rw [mul_assoc, inv_mul_cancel₀ hα₀.ne', mul_one] at hm; linarith
  have hC_beta : 10000 ≤ C ^ 2 * β := by
    have : 0 < α ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hα₀ _
    have hp := pow_le_pow_left₀ (by positivity) (by linarith : 100 * β ^ (-(1 / 2 : ℝ)) ≤ C) 2
    have hpow : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ₀.le]; norm_num [Real.rpow_neg_one]
    rw [mul_pow, hpow] at hp
    have hm := mul_le_mul_of_nonneg_right hp hβ₀.le
    rw [mul_assoc, inv_mul_cancel₀ hβ₀.ne', mul_one] at hm; linarith
  have hC4_beta : 160000 ≤ C ^ 4 * β := by
    have hC2 : 16 ≤ C ^ 2 := by nlinarith
    calc (160000 : ℝ) = 16 * 10000 := by norm_num
      _ ≤ C ^ 2 * (C ^ 2 * β) := mul_le_mul hC2 hC_beta (by norm_num) (by positivity)
      _ = C ^ 4 * β := by ring
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  refine ⟨?_, ?_⟩
  · have hv0' : v0 ≤ 5696 * m ^ 2 / C ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hk_n2_m2 (by norm_num : (0 : ℝ) ≤ 712)
      dsimp [k] at h; linarith [show 712 * ((t + 1) / n ^ 2) = 712 * (t + 1) / n ^ 2 by ring,
        show 712 * (8 * m ^ 2 / C ^ 4) = 5696 * m ^ 2 / C ^ 4 by ring]
    have h3 : v0 / α < (m / 3) ^ 2 := by
      calc v0 / α ≤ 5696 * m ^ 2 / (C ^ 4 * α) :=
            (div_le_div_of_nonneg_right hv0' hα₀.le).trans_eq (by ring)
        _ ≤ 5696 * m ^ 2 / 10 ^ 8 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hC_alpha
        _ = (5696 / 10 ^ 8) * m ^ 2 := by ring
        _ < (1 / 9) * m ^ 2 := mul_lt_mul_of_pos_right (by norm_num) hm2
        _ = (m / 3) ^ 2 := by ring
    rw [← Real.sqrt_sq (by linarith : 0 ≤ m / 3)]
    exact Real.sqrt_lt_sqrt (div_nonneg hv0_nn hα₀.le) h3
  · have hnm : 1 / (n * m) ≤ 2 / C ^ 2 := by
      have hs1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
      have hm := mul_le_mul_of_nonneg_left hm_lb (by linarith : 0 ≤ n)
      have hr : n * (C ^ 2 * r / 2) = (C ^ 2 / 2) * Real.sqrt t := by
        dsimp [r]; field_simp [(by linarith : n ≠ 0)]
      rw [hr] at hm; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hm_n : 32 * m / n ≤ 64 * m ^ 2 / C ^ 2 := by
      calc 32 * m / n = 32 * m ^ 2 * (1 / (n * m)) := by
            field_simp [(by linarith : n ≠ 0), hm_pos.ne']
        _ ≤ 32 * m ^ 2 * (2 / C ^ 2) := mul_le_mul_of_nonneg_left hnm (by positivity)
        _ = 64 * m ^ 2 / C ^ 2 := by ring
    have hsk_m : 16 * Real.sqrt k * m * Real.sqrt m / n ≤ 64 * m ^ 2 / C ^ 2 := by
      calc 16 * Real.sqrt k * m * Real.sqrt m / n = 16 * (Real.sqrt k / n) * m * Real.sqrt m := by
            ring
        _ ≤ 16 * (4 * Real.sqrt m / C ^ 2) * m * Real.sqrt m := by gcongr
        _ = 64 * m * (Real.sqrt m * Real.sqrt m) / C ^ 2 := by ring
        _ = 64 * m ^ 2 / C ^ 2 := by rw [Real.mul_self_sqrt hm_pos.le]; ring
    have h712 : 712 * k / n ^ 2 ≤ 5696 * m ^ 2 / C ^ 4 := by
      calc 712 * k / n ^ 2 = 712 * (k / n ^ 2) := by ring
        _ ≤ 712 * (8 * m ^ 2 / C ^ 4) := mul_le_mul_of_nonneg_left hk_n2_m2 (by norm_num)
        _ = 5696 * m ^ 2 / C ^ 4 := by ring
    have h48 : 48 * k * m / n ^ 2 ≤ 768 * m ^ 2 / C ^ 4 := by
      calc 48 * k * m / n ^ 2 = 48 * (k / n ^ 2) * m := by ring
        _ ≤ 48 * (16 * m / C ^ 4) * m := by gcongr
        _ = 768 * m ^ 2 / C ^ 4 := by ring
    have hv1_ub : v1 ≤ 128 * m ^ 2 / C ^ 2 + 6464 * m ^ 2 / C ^ 4 := by
      calc v1 ≤ 32 * m / n + 16 * Real.sqrt k * m * Real.sqrt m / n +
            712 * k / n ^ 2 + 48 * k * m / n ^ 2 := hv1.trans_eq (by ring)
        _ ≤ 64 * m ^ 2 / C ^ 2 + 64 * m ^ 2 / C ^ 2 +
            5696 * m ^ 2 / C ^ 4 + 768 * m ^ 2 / C ^ 4 := by gcongr
        _ = 128 * m ^ 2 / C ^ 2 + 6464 * m ^ 2 / C ^ 4 := by ring
    have hV1_lt : v1 / β < (m / 4) ^ 2 := by
      calc v1 / β ≤ 128 * m ^ 2 / (C ^ 2 * β) + 6464 * m ^ 2 / (C ^ 4 * β) :=
            (div_le_div_of_nonneg_right hv1_ub hβ₀.le).trans_eq (by ring)
        _ ≤ 128 * m ^ 2 / 10000 + 6464 * m ^ 2 / 160000 :=
            add_le_add (div_le_div_of_nonneg_left (by positivity) (by norm_num) hC_beta)
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) hC4_beta)
        _ = (128 / 10000 + 6464 / 160000) * m ^ 2 := by ring
        _ < (1 / 16) * m ^ 2 := mul_lt_mul_of_pos_right (by norm_num) hm2
        _ = (m / 4) ^ 2 := by ring
    rw [← Real.sqrt_sq (by linarith : 0 ≤ m / 4)]
    exact Real.sqrt_lt_sqrt (div_nonneg hv1_nn hβ₀.le) hV1_lt

/-- Minimax $\ell_1$ separation guarantee for the debiased Pearson's $\chi^2$ test: for any
`α ∈ (0, 1)` and `β > 0`, there exists `C > 0` such that whenever `2 ≤ n`, `1 ≤ t`, and
`ε ≥ C * t ^ (1 / 4) / √n`, the test `debiasedPearsonTest n t π₀ α` has Type I error `≤ α`
and Type II error `≤ β` against every alternative `π` with
`∑ j ∈ Iic t, |b_{j,t}(π) - b_{j,t}(π₀)| ≥ ε`. -/
theorem multinomial_l1_rates {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → ∀ (π₀ : MixingDist) (ε : ℝ),
      C * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n ≤ ε →
      ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) ∧
      ∀ π : MixingDist,
        ε ≤ ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j| →
        (iidMarginalMeasure n t π).real {x | debiasedPearsonTest n t π₀ α x = false} ≤ β := by
  let C : ℝ := max 4 (100 * (α ^ (-(1 / 4 : ℝ)) + β ^ (-(1 / 2 : ℝ))))
  have hC_ge4 : 4 ≤ C := le_max_left _ _
  have hC_rhs : 100 * (α ^ (-(1 / 4 : ℝ)) + β ^ (-(1 / 2 : ℝ))) ≤ C := le_max_right _ _
  refine ⟨C, by linarith, fun n t hn ht π₀ ε hε ↦ ⟨debiasedPearsonTest_valid n t π₀ hα₀,
    fun π hπ ↦ ?_⟩⟩
  by_cases hε2 : 2 < ε
  · exfalso; linarith [sum_abs_sub_expectedFingerprint_le_two t π π₀]
  push Not at hε2
  let k : ℝ := (t : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let m : ℝ := ∑ j ∈ Finset.Iic t,
    (expectedFingerprint t π j - expectedFingerprint t π₀ j) ^ 2 / fingerprintWeight t π₀ j
  have hsep_nn : 0 ≤ C * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n := by positivity
  have ht_rpow_sq : ((t : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (t : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]; norm_num
  have hsep_sq : C ^ 2 * (Real.sqrt (t : ℝ) / (n : ℝ)) ≤ ε ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hε
    have hlhs : (C * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n) ^ 2 =
        C ^ 2 * (Real.sqrt (t : ℝ) / (n : ℝ)) := by
      rw [div_pow, mul_pow, ht_rpow_sq, Real.sq_sqrt (by linarith)]; ring
    linarith
  have hsep_ub : C ^ 2 * (Real.sqrt (t : ℝ) / (n : ℝ)) ≤ 4 := by nlinarith
  have hm_lb : C ^ 2 * (Real.sqrt (t : ℝ) / (n : ℝ)) / 2 ≤ m := by
    have hsq := sq_le_sq' (by linarith) hπ
    linarith [hsep_sq, hsq.trans (sum_abs_sub_sq_le t π π₀)]
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lb
  let T : (Fin n → ℕ) → ℝ := fun x ↦ k * debiasedChi2Stat n t π₀ x
  let P₀ := iidMarginalMeasure n t π₀
  let P₁ := iidMarginalMeasure n t π
  have hE0 : ∫ x, T x ∂P₀ = 0 := by
    dsimp [T, P₀]; rw [debiasedChi2Stat_expectation t hn π₀ π₀]; simp
  have hE1 : ∫ x, T x ∂P₁ = m := debiasedChi2Stat_expectation t hn π₀ π
  obtain ⟨hV0_sqrt, hV1_sqrt⟩ := multinomial_l1_rate_algebra hα₀ hβ₀ hC_ge4 hC_rhs hn2 ht1 hm_pos
    hm_lb hsep_ub (variance_nonneg _ _) (debiasedChi2Stat_self_variance_le t hn π₀)
    (variance_nonneg _ _) (debiasedChi2Stat_variance_le t hn π₀ π)
  have hsSup_eq (f : Measure (Fin n → ℕ) → ℝ) (P : Measure (Fin n → ℕ)) :
      sSup {u : ℝ | ∃ Q ∈ ({P} : Set (Measure (Fin n → ℕ))), u = f Q} = f P := by simp
  have hsInf_eq (f : Measure (Fin n → ℕ) → ℝ) (P : Measure (Fin n → ℕ)) :
      sInf {u : ℝ | ∃ Q ∈ ({P} : Set (Measure (Fin n → ℕ))), u = f Q} = f P := by simp
  have hsep_stat : sSup {u : ℝ | ∃ P ∈ ({P₀} : Set (Measure (Fin n → ℕ))),
        u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} <
      sInf {r : ℝ | ∃ P ∈ ({P₁} : Set (Measure (Fin n → ℕ))),
        r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)} := by
    rw [hsSup_eq _ P₀, hsInf_eq _ P₁, hE0, hE1]
    have h0 : Real.sqrt (variance T P₀ / α) < m / 3 := hV0_sqrt
    have h1 : Real.sqrt (variance T P₁ / β) < m / 4 := hV1_sqrt
    linarith
  have hdom := mean_difference_dominates_std ⟨P₀, Set.mem_singleton P₀⟩
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; dsimp [P₀]; infer_instance)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; dsimp [P₁]; infer_instance)
    (measurable_of_countable T)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; exact memLp_iidMarginalMeasure n t π₀ T 2)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; exact memLp_iidMarginalMeasure n t π T 2)
    hα₀ hα₁ hβ₀ (by simp [bddAbove_singleton]) (by simp [bddBelow_singleton]) hsep_stat
  have htest_eq :
      {x : Fin n → ℕ | decide (T x > sSup {q : ℝ | ∃ P ∈ ({P₀} : Set (Measure (Fin n → ℕ))),
        q = quantile P T α}) = false} =
      {x : Fin n → ℕ | debiasedPearsonTest n t π₀ α x = false} := by
    rw [hsSup_eq (fun P ↦ quantile P T α) P₀]; ext x
    simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, gt_iff_lt, not_lt,
      debiasedPearsonTest_def, T, P₀,
      quantile_const_mul (measurable_debiasedChi2Stat n t π₀) hα₀ hα₁ hk_pos]
    exact ⟨fun h ↦ le_of_mul_le_mul_left h hk_pos, fun h ↦ mul_le_mul_of_nonneg_left h hk_pos.le⟩
  exact htest_eq ▸ hdom.2 P₁ (Set.mem_singleton P₁)

end

end Papers.arxiv_2504_13977
