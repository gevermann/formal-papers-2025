module

/- Source paper attribution (adapted work):
Title: Finite Version of the q-Analogue of de Finetti's Theorem
Authors: Adyan Dordzhiev
Source: arXiv:2506.01176 (v1), https://arxiv.org/abs/2506.01176
Copyright: Copyright (c) 2025 Adyan Dordzhiev
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2506_01176.ClassicalFinite
public import Papers.arxiv_2506_01176.QExchangeable

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2506_01176.RateEstimates
import TauCeti.Probability.Moments.CompactDeterminacy
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Finite and Infinite $q$-Bernoulli Laws, $\Delta_q$ Mixtures, and Moment Injectivity

This module formalizes the compact parameter set $\Delta_q = \{1, q, q^2, \dots\} \cup \{0\}$, the
finite and infinite $q$-Bernoulli measures $\nu^q_x$ on $\{0, 1\}^n$ and $\{0, 1\}^\infty$, their
prefix-marginal consistency and cylinder evaluations, finite and infinite $q$-de Finetti mixtures
$\int_{\Delta_q} \nu^q_x \, d\mu(x)$, and moment injectivity of the infinite $q$-de Finetti map for
Adyan Dordzhiev, *Finite Version of the $q$-Analogue of de Finetti's Theorem*
(`arXiv:2506.01176v1`):

1. **The $q$-interval $\Delta_q$**: `Papers.arxiv_2506_01176.qInterval`, membership and $[0, 1]$
   bounds, compactness (`Papers.arxiv_2506_01176.isCompact_qInterval`,
   `Papers.arxiv_2506_01176.compactSpace_qInterval`) and closedness
   (`Papers.arxiv_2506_01176.isClosed_qInterval`) for $q \in (0, 1)$.
2. **Finite $q$-Bernoulli measures $\nu^q_x$ on $\{0, 1\}^n$**: split-word cylinder weight
   `Papers.arxiv_2506_01176.qBernoulliSplitWeight`, its 1-step Pascal recurrence
   `Papers.arxiv_2506_01176.qBernoulliSplitWeight_succ_recurrence`, the finite measure
   `Papers.arxiv_2506_01176.qBernoulliFinite`, $q$-exchangeability, prefix-projection
   consistency `Papers.arxiv_2506_01176.map_finPrefixProj_qBernoulliFinite`, continuity and Giry
   measurability on `qInterval q`, and marginal split-word evaluation at $x = q^{n_1}$.
3. **Infinite $q$-Bernoulli measures $\nu^q_x$ on $\{0, 1\}^\infty$**: Kolmogorov extension
   `Papers.arxiv_2506_01176.qBernoulliInf` from
   `Papers.arxiv_2506_01176.qBernoulliProjectiveFamily`, prefix marginals
   `Papers.arxiv_2506_01176.map_prefixProj_qBernoulliInf`, infinite $q$-exchangeability,
   uniqueness from split-word cylinders
   `Papers.arxiv_2506_01176.eq_qBernoulliInf_of_cylinder_splitBoolWord`, and Giry measurability
   `Papers.arxiv_2506_01176.measurable_qBernoulliInf`.
4. **Finite and infinite $q$-de Finetti mixtures and moment injectivity**:
   `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite`,
   `Papers.arxiv_2506_01176.qDeFinettiMixtureInf`, linearity and prefix compatibility, the
   all-zeros moment identity
   `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_real_splitBoolWord_zero`, and injectivity of
   the infinite mixture map `Papers.arxiv_2506_01176.qDeFinettiMixtureInf_injective`.

## Main declarations

* `Papers.arxiv_2506_01176.qInterval`, `Papers.arxiv_2506_01176.qInterval_def`,
  `Papers.arxiv_2506_01176.mem_qInterval_iff`, `Papers.arxiv_2506_01176.zero_mem_qInterval`,
  `Papers.arxiv_2506_01176.one_mem_qInterval`, `Papers.arxiv_2506_01176.pow_mem_qInterval`,
  `Papers.arxiv_2506_01176.qInterval_subset_Icc`,
  `Papers.arxiv_2506_01176.isCompact_qInterval`, `Papers.arxiv_2506_01176.isClosed_qInterval`,
  `Papers.arxiv_2506_01176.compactSpace_qInterval`
* `Papers.arxiv_2506_01176.qBernoulliSplitWeight`,
  `Papers.arxiv_2506_01176.qBernoulliSplitWeight_nonneg`,
  `Papers.arxiv_2506_01176.qBernoulliSplitWeight_succ_recurrence`
* `Papers.arxiv_2506_01176.qBernoulliFinite`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_singleton`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_real_singleton`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_real_splitBoolWord`,
  `Papers.arxiv_2506_01176.isQExchangeable_qBernoulliFinite`,
  `Papers.arxiv_2506_01176.map_finPrefixProj_qBernoulliFinite`,
  `Papers.arxiv_2506_01176.isProbabilityMeasure_qBernoulliFinite`,
  `Papers.arxiv_2506_01176.continuous_qBernoulliFinite_real_singleton`,
  `Papers.arxiv_2506_01176.continuous_qBernoulliFinite_real_apply`,
  `Papers.arxiv_2506_01176.measurable_qBernoulliFinite`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_pow_real_splitBoolWord`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_map_finPrefixProj_real_splitBoolWord`
* `Papers.arxiv_2506_01176.qBernoulliProjectiveFamily`,
  `Papers.arxiv_2506_01176.qBernoulliInf`,
  `Papers.arxiv_2506_01176.map_prefixProj_qBernoulliInf`,
  `Papers.arxiv_2506_01176.isProbabilityMeasure_qBernoulliInf`,
  `Papers.arxiv_2506_01176.isQExchangeableInf_qBernoulliInf`,
  `Papers.arxiv_2506_01176.qBernoulliInf_real_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.eq_qBernoulliInf_of_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.measurable_qBernoulliInf`
* `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureInf`,
  `Papers.arxiv_2506_01176.map_finPrefixProj_qDeFinettiMixtureFinite`,
  `Papers.arxiv_2506_01176.map_prefixProj_qDeFinettiMixtureInf`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_real_splitBoolWord_zero`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureInf_injective`

## Source correspondence

* `main.tex` (`arXiv:2506.01176v1`), Section 2.1: `Papers.arxiv_2506_01176.qInterval`,
  `Papers.arxiv_2506_01176.isCompact_qInterval`,
  `Papers.arxiv_2506_01176.qBernoulliSplitWeight`, `Papers.arxiv_2506_01176.qBernoulliFinite`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_real_splitBoolWord`,
  `Papers.arxiv_2506_01176.eq_qBernoulliFinite_of_real_splitBoolWord`,
  `Papers.arxiv_2506_01176.qBernoulliInf`,
  `Papers.arxiv_2506_01176.qBernoulliInf_real_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.eq_qBernoulliInf_of_cylinder_splitBoolWord`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureInf`.
* `main.tex` (`arXiv:2506.01176v1`), Section 2.3:
  `Papers.arxiv_2506_01176.qBernoulliFinite_pow_real_splitBoolWord`,
  `Papers.arxiv_2506_01176.qBernoulliFinite_map_finPrefixProj_real_splitBoolWord`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.1:
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_apply`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_real_apply`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_finsetSum`,
  `Papers.arxiv_2506_01176.map_finPrefixProj_qDeFinettiMixtureFinite`.
* `main.tex` (`arXiv:2506.01176v1`), Section 3.3:
  `Papers.arxiv_2506_01176.qDeFinettiMixtureFinite_real_splitBoolWord_zero`,
  `Papers.arxiv_2506_01176.qDeFinettiMixtureInf_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_01176

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. The $q$-interval $\Delta_q = \{1, q, q^2, \dots\} \cup \{0\}$ -/

section QInterval

/-- The $q$-analogue $\Delta_q = \{1, q, q^2, \dots\} \cup \{0\}$ of the unit interval $[0, 1]$. -/
def qInterval (q : ℝ) : Set ℝ := insert 0 (Set.range fun m : ℕ ↦ q ^ m)

/-- Definitional unfolding of `qInterval q`. -/
theorem qInterval_def (q : ℝ) : qInterval q = insert 0 (Set.range fun m : ℕ ↦ q ^ m) := rfl

/-- Membership characterization for `qInterval q`. -/
@[simp, grind =] theorem mem_qInterval_iff {q x : ℝ} :
    x ∈ qInterval q ↔ x = 0 ∨ ∃ m : ℕ, q ^ m = x := by
  simp [qInterval_def]

/-- Classical decidability of membership in `qInterval q` for guarded measure definitions. -/
noncomputable instance instDecidableMemQInterval (q x : ℝ) : Decidable (x ∈ qInterval q) :=
  Classical.propDecidable _

/-- `0` belongs to `qInterval q` for every `q : ℝ`. -/
theorem zero_mem_qInterval (q : ℝ) : (0 : ℝ) ∈ qInterval q := Or.inl rfl

/-- `1 = q ^ 0` belongs to `qInterval q` for every `q : ℝ`. -/
theorem one_mem_qInterval (q : ℝ) : (1 : ℝ) ∈ qInterval q := Or.inr ⟨0, pow_zero q⟩

/-- Every natural power `q ^ m` belongs to `qInterval q`. -/
theorem pow_mem_qInterval (q : ℝ) (m : ℕ) : q ^ m ∈ qInterval q := Or.inr ⟨m, rfl⟩

/-- For `0 ≤ q` and `q ≤ 1`, `qInterval q` is contained in `[0, 1]`. -/
theorem qInterval_subset_Icc {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    qInterval q ⊆ Set.Icc 0 1 := by
  rintro x (rfl | ⟨m, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨pow_nonneg hq₀ m, pow_le_one₀ hq₀ hq₁⟩

/-- For `0 < q < 1`, `qInterval q` is compact in `ℝ` since `q ^ m → 0` as `m → ∞`. -/
theorem isCompact_qInterval {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : IsCompact (qInterval q) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).isCompact_insert_range

/-- For `0 < q < 1`, `qInterval q` is a closed subset of `ℝ`. -/
theorem isClosed_qInterval {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : IsClosed (qInterval q) :=
  (isCompact_qInterval hq₀ hq₁).isClosed

/-- Subtype compactness of `qInterval q` for `0 < q < 1`. -/
theorem compactSpace_qInterval {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    CompactSpace (qInterval q) :=
  isCompact_iff_compactSpace.mp (isCompact_qInterval hq₀ hq₁)

end QInterval

/-! ### 2. Finite $q$-Bernoulli laws $\nu^q_x$ on $\{0, 1\}^n$ -/

section FiniteQBernoulli

/-- Split-word cylinder weight $q^{-k(n - k)} x^{n - k} (x; q^{-1})_k$ assigned by $\nu^q_x$ to the
canonical split word $s_{n, k}$ with $k$ initial ones followed by $n - k$ zeros. -/
noncomputable def qBernoulliSplitWeight (q x : ℝ) (n k : ℕ) : ℝ :=
  q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) * x ^ (n - k) * QAnalogue.qPochhammer x q⁻¹ k

/-- Definitional unfolding of `qBernoulliSplitWeight`. -/
theorem qBernoulliSplitWeight_def (q x : ℝ) (n k : ℕ) :
    qBernoulliSplitWeight q x n k =
      q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) * x ^ (n - k) * QAnalogue.qPochhammer x q⁻¹ k := rfl

/-- At `k = 0`, `qBernoulliSplitWeight q x n 0 = x ^ n`. -/
@[simp, grind =] theorem qBernoulliSplitWeight_zero_right (q x : ℝ) (n : ℕ) :
    qBernoulliSplitWeight q x n 0 = x ^ n := by
  simp [qBernoulliSplitWeight_def]

/-- At `(n, k) = (0, 0)`, `qBernoulliSplitWeight q x 0 0 = 1`. -/
theorem qBernoulliSplitWeight_zero_zero (q x : ℝ) : qBernoulliSplitWeight q x 0 0 = 1 := by simp

/-- At `n = 0`, `qBernoulliSplitWeight q x 0 k = q ^ (k ^ 2 : ℤ) * (x; q⁻¹)_k`. -/
@[simp, grind =] theorem qBernoulliSplitWeight_zero_left (q x : ℝ) (k : ℕ) :
    qBernoulliSplitWeight q x 0 k = q ^ ((k : ℤ) ^ 2) * QAnalogue.qPochhammer x q⁻¹ k := by
  rw [qBernoulliSplitWeight_def, Nat.zero_sub, pow_zero, mul_one]
  congr 2; ring

private lemma qPochhammer_zero_first (a : ℝ) (k : ℕ) : QAnalogue.qPochhammer 0 a k = 1 := by
  simp [QAnalogue.qPochhammer_def]

/-- At `x = 0` and `k = n`, `qBernoulliSplitWeight q 0 n n = 1`. -/
@[simp, grind =] theorem qBernoulliSplitWeight_self_zero_param (q : ℝ) (n : ℕ) :
    qBernoulliSplitWeight q 0 n n = 1 := by
  rw [qBernoulliSplitWeight_def, sub_self, mul_zero, neg_zero, zpow_zero, Nat.sub_self, pow_zero,
    qPochhammer_zero_first, mul_one, mul_one]

/-- At `x = 0` and `k < n`, `qBernoulliSplitWeight q 0 n k = 0`. -/
@[simp, grind =] theorem qBernoulliSplitWeight_zero_param_of_lt (q : ℝ) {n k : ℕ} (hk : k < n) :
    qBernoulliSplitWeight q 0 n k = 0 := by
  rw [qBernoulliSplitWeight_def, zero_pow (Nat.sub_ne_zero_of_lt hk), mul_zero, zero_mul]

/-- For `0 < q < 1` and `x ∈ qInterval q`, `qBernoulliSplitWeight q x n k` is nonnegative. -/
theorem qBernoulliSplitWeight_nonneg {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) (n k : ℕ) : 0 ≤ qBernoulliSplitWeight q x n k := by
  rw [qBernoulliSplitWeight_def]
  have hz : 0 ≤ q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) := zpow_nonneg hq₀.le _
  rcases hx with rfl | ⟨m, rfl⟩
  · rw [qPochhammer_zero_first, mul_one]
    exact mul_nonneg hz (pow_nonneg le_rfl _)
  · exact mul_nonneg (mul_nonneg hz (pow_nonneg (pow_nonneg hq₀.le m) _))
      (qPochhammer_pow_inv_nonneg hq₀ hq₁ m k)

private lemma qBernoulliSplitWeight_succ_left {q : ℝ} (hq : 0 < q) (x : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    qBernoulliSplitWeight q x (n + 1) k =
      (x * q ^ (-(k : ℤ))) * qBernoulliSplitWeight q x n k := by
  rw [qBernoulliSplitWeight_def, qBernoulliSplitWeight_def,
    show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  have hexp : -((k : ℤ) * (((n + 1 : ℕ) : ℤ) - (k : ℤ))) =
      (-(k : ℤ)) + (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) := by push_cast; ring
  rw [hexp, zpow_add₀ hq.ne']
  ring

private lemma pow_mul_qBernoulliSplitWeight_succ_succ {q : ℝ} (hq : 0 < q) (x : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    q ^ (n - k) * qBernoulliSplitWeight q x (n + 1) (k + 1) =
      (1 - x * q ^ (-(k : ℤ))) * qBernoulliSplitWeight q x n k := by
  rw [qBernoulliSplitWeight_def, qBernoulliSplitWeight_def, Nat.succ_sub_succ_eq_sub,
    QAnalogue.qPochhammer_succ_right, show (q⁻¹) ^ k = q ^ (-(k : ℤ)) by
      rw [zpow_neg, zpow_natCast, inv_pow]]
  have hpow : q ^ (n - k) *
      q ^ (-(((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) =
        q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) := by
    rw [← zpow_natCast q (n - k), ← zpow_add₀ hq.ne', Nat.cast_sub hk]
    congr 1; push_cast; ring
  calc q ^ (n - k) * (q ^ (-(((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) *
        x ^ (n - k) * (QAnalogue.qPochhammer x q⁻¹ k * (1 - x * q ^ (-(k : ℤ)))))
      = (1 - x * q ^ (-(k : ℤ))) *
          ((q ^ (n - k) *
            q ^ (-(((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            x ^ (n - k) * QAnalogue.qPochhammer x q⁻¹ k) := by ring
    _ = (1 - x * q ^ (-(k : ℤ))) *
          (q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) * x ^ (n - k) *
            QAnalogue.qPochhammer x q⁻¹ k) := by rw [hpow]

/-- Fundamental 1-step Pascal recurrence for `qBernoulliSplitWeight` when `0 < q` and `k ≤ n`. -/
theorem qBernoulliSplitWeight_succ_recurrence {q : ℝ} (hq : 0 < q) (x : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    qBernoulliSplitWeight q x (n + 1) k +
      q ^ (n - k) * qBernoulliSplitWeight q x (n + 1) (k + 1) =
    qBernoulliSplitWeight q x n k := by
  rw [qBernoulliSplitWeight_succ_left hq x hk, pow_mul_qBernoulliSplitWeight_succ_succ hq x hk]
  ring

/-- Finite $q$-Bernoulli measure $\nu^q_x$ on `Fin n → Bool`, guarded to return `0` outside the
parameter domain `0 < q ∧ q < 1 ∧ x ∈ qInterval q`. -/
noncomputable def qBernoulliFinite (q x : ℝ) (n : ℕ) : Measure (Fin n → Bool) :=
  if 0 < q ∧ q < 1 ∧ x ∈ qInterval q then
    ∑ w : Fin n → Bool,
      ENNReal.ofReal (q ^ wordCoinv w * qBernoulliSplitWeight q x n (trueCount w)) •
        Measure.dirac w
  else 0

/-- Definitional unfolding of `qBernoulliFinite`. -/
theorem qBernoulliFinite_def (q x : ℝ) (n : ℕ) :
    qBernoulliFinite q x n =
      if 0 < q ∧ q < 1 ∧ x ∈ qInterval q then
        ∑ w : Fin n → Bool,
          ENNReal.ofReal (q ^ wordCoinv w * qBernoulliSplitWeight q x n (trueCount w)) •
            Measure.dirac w
      else 0 := rfl

/-- Outside `0 < q ∧ q < 1 ∧ x ∈ qInterval q`, `qBernoulliFinite q x n` is the zero measure. -/
@[grind =] theorem qBernoulliFinite_of_invalid {q x : ℝ} {n : ℕ}
    (h : ¬ (0 < q ∧ q < 1 ∧ x ∈ qInterval q)) : qBernoulliFinite q x n = 0 :=
  ite_eq_right h

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → Measure α) (t : Set α) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]

/-- Singleton mass of `qBernoulliFinite q x n` for `0 < q < 1` and `x ∈ qInterval q`. -/
@[simp, grind =] theorem qBernoulliFinite_singleton {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {n : ℕ} (w : Fin n → Bool) :
    qBernoulliFinite q x n {w} =
      ENNReal.ofReal (q ^ wordCoinv w * qBernoulliSplitWeight q x n (trueCount w)) := by
  rw [qBernoulliFinite_def, ite_eq_left ⟨hq₀, hq₁, hx⟩, finset_sum_measure_apply,
    Finset.sum_eq_single w]
  · simp
  · intro v _ hvw
    simp [Measure.dirac_apply' v (measurableSet_singleton w), Ne.symm hvw]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ w))

/-- Every `qBernoulliFinite q x n` is a finite measure on `Fin n → Bool`. -/
instance isFiniteMeasure_qBernoulliFinite (q x : ℝ) (n : ℕ) :
    IsFiniteMeasure (qBernoulliFinite q x n) := by
  by_cases h : 0 < q ∧ q < 1 ∧ x ∈ qInterval q
  · refine ⟨?_⟩
    rw [qBernoulliFinite_def, ite_eq_left h, finset_sum_measure_apply, lt_top_iff_ne_top]
    refine ENNReal.sum_ne_top.mpr fun w _ ↦ ?_
    simp
  · rw [qBernoulliFinite_of_invalid h]; infer_instance

/-- Real singleton mass of `qBernoulliFinite q x n` for `0 < q < 1` and `x ∈ qInterval q`. -/
@[simp, grind =] theorem qBernoulliFinite_real_singleton {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {n : ℕ} (w : Fin n → Bool) :
    (qBernoulliFinite q x n).real {w} =
      q ^ wordCoinv w * qBernoulliSplitWeight q x n (trueCount w) := by
  rw [measureReal_def, qBernoulliFinite_singleton hq₀ hq₁ hx w]
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq₀.le _)
    (qBernoulliSplitWeight_nonneg hq₀ hq₁ hx n (trueCount w)))

/-- Real singleton mass of `qBernoulliFinite q x n` at the canonical split word `splitBoolWord n k`
for `0 < q < 1`, `x ∈ qInterval q`, and `k ≤ n`. -/
theorem qBernoulliFinite_real_splitBoolWord {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {n k : ℕ} (hk : k ≤ n) :
    (qBernoulliFinite q x n).real {splitBoolWord n k} = qBernoulliSplitWeight q x n k := by
  rw [qBernoulliFinite_real_singleton hq₀ hq₁ hx, wordCoinv_splitBoolWord, pow_zero, one_mul,
    trueCount_splitBoolWord hk]

/-- Every `qBernoulliFinite q x n` satisfies `IsQExchangeable q`. -/
theorem isQExchangeable_qBernoulliFinite (q x : ℝ) (n : ℕ) :
    IsQExchangeable q (qBernoulliFinite q x n) := by
  by_cases h : 0 < q ∧ q < 1 ∧ x ∈ qInterval q
  · obtain ⟨hq₀, hq₁, hx⟩ := h
    rw [isQExchangeable_iff_singleton_eq_splitBoolWord hq₀]
    intro w
    rw [qBernoulliFinite_singleton hq₀ hq₁ hx w,
      qBernoulliFinite_singleton hq₀ hq₁ hx (splitBoolWord n (trueCount w)),
      wordCoinv_splitBoolWord, pow_zero, one_mul, trueCount_splitBoolWord (trueCount_le w),
      ENNReal.ofReal_mul (pow_nonneg hq₀.le _)]
  · rw [qBernoulliFinite_of_invalid h]
    exact isQExchangeable_zero_measure q n

/-- Finite-horizon uniqueness characterization of `qBernoulliFinite q x n`: any finite
$q$-exchangeable measure on `Fin n → Bool` (`0 < q < 1`, `x ∈ qInterval q`) whose real masses on
`splitBoolWord n k` (`k ≤ n`) equal `qBernoulliSplitWeight q x n k` coincides with
`qBernoulliFinite q x n`. -/
theorem eq_qBernoulliFinite_of_real_splitBoolWord {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {n : ℕ} {P : Measure (Fin n → Bool)} [IsFiniteMeasure P]
    (hP : IsQExchangeable q P)
    (hsplit : ∀ ⦃k : ℕ⦄, k ≤ n → P.real {splitBoolWord n k} = qBernoulliSplitWeight q x n k) :
    P = qBernoulliFinite q x n := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [← ofReal_measureReal (μ := P) (s := {w}),
    ← ofReal_measureReal (μ := qBernoulliFinite q x n) (s := {w}),
    (isQExchangeable_iff_real_singleton_eq_splitBoolWord hq₀ P).mp hP w,
    hsplit (trueCount_le w), qBernoulliFinite_real_singleton hq₀ hq₁ hx w]

/-- One-step prefix consistency of `qBernoulliFinite`: projecting from `n + 1` coordinates onto the
first `n` coordinates recovers `qBernoulliFinite q x n` for all `q, x : ℝ` and `n : ℕ`. -/
theorem map_finPrefixProj_succ_qBernoulliFinite (q x : ℝ) (n : ℕ) :
    (qBernoulliFinite q x (n + 1)).map (finPrefixProj (Nat.le_succ n)) =
      qBernoulliFinite q x n := by
  by_cases h : 0 < q ∧ q < 1 ∧ x ∈ qInterval q
  · obtain ⟨hq₀, hq₁, hx⟩ := h
    refine Measure.ext_of_singleton fun u ↦ ?_
    have hpre : finPrefixProj (Nat.le_succ n) ⁻¹' {u} = {Fin.snoc u false, Fin.snoc u true} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
      refine ⟨fun hw ↦ ?_, ?_⟩
      · have hinit : Fin.init w = u := by
          ext i
          simpa [Fin.init, finPrefixProj_apply,
            show i.castLE (Nat.le_succ n) = i.castSucc from rfl] using congrFun hw i
        have hsnoc := (Fin.snoc_init_self w).symm
        rw [hinit] at hsnoc
        cases hb : w (Fin.last n)
        · exact Or.inl (by simpa [hb] using hsnoc)
        · exact Or.inr (by simpa [hb] using hsnoc)
      · rintro (rfl | rfl) <;> ext i <;>
          simp [finPrefixProj_apply, show i.castLE (Nat.le_succ n) = i.castSucc from rfl]
    have hne : (Fin.snoc u false : Fin (n + 1) → Bool) ≠ Fin.snoc u true := fun heq ↦ by
      have hlast := congrFun heq (Fin.last n); simp at hlast
    rw [Measure.map_apply (measurable_finPrefixProj _) (measurableSet_singleton u), hpre,
      Set.insert_eq, measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton _),
      qBernoulliFinite_singleton hq₀ hq₁ hx (Fin.snoc u false),
      qBernoulliFinite_singleton hq₀ hq₁ hx (Fin.snoc u true),
      qBernoulliFinite_singleton hq₀ hq₁ hx u,
      wordCoinv_snoc, wordCoinv_snoc, trueCount_snoc, trueCount_snoc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have ha : 0 ≤ q ^ wordCoinv u * qBernoulliSplitWeight q x (n + 1) (trueCount u) :=
      mul_nonneg (pow_nonneg hq₀.le _)
        (qBernoulliSplitWeight_nonneg hq₀ hq₁ hx (n + 1) (trueCount u))
    have hb : 0 ≤ q ^ (wordCoinv u + (n - trueCount u)) *
        qBernoulliSplitWeight q x (n + 1) (trueCount u + 1) :=
      mul_nonneg (pow_nonneg hq₀.le _)
        (qBernoulliSplitWeight_nonneg hq₀ hq₁ hx (n + 1) (trueCount u + 1))
    rw [← ENNReal.ofReal_add ha hb]
    congr 1
    rw [pow_add, mul_assoc, ← mul_add, qBernoulliSplitWeight_succ_recurrence hq₀ x (trueCount_le u)]
  · rw [qBernoulliFinite_of_invalid h, qBernoulliFinite_of_invalid h, Measure.map_zero]

/-- Prefix consistency of `qBernoulliFinite` for all `k ≤ n`: projecting `qBernoulliFinite q x n`
onto its initial `k` coordinates yields `qBernoulliFinite q x k`. -/
@[simp, grind =] theorem map_finPrefixProj_qBernoulliFinite {q x : ℝ} {n k : ℕ} (hkn : k ≤ n) :
    (qBernoulliFinite q x n).map (finPrefixProj hkn) = qBernoulliFinite q x k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    rw [finPrefixProj_self hkn, Measure.map_id]
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hkn' | rfl
    · have hcomp : finPrefixProj hkn =
          finPrefixProj (α := Bool) hkn' ∘ finPrefixProj (Nat.le_succ n) :=
        (finPrefixProj_comp _ _).symm
      rw [hcomp, ← Measure.map_map (measurable_finPrefixProj _) (measurable_finPrefixProj _),
        map_finPrefixProj_succ_qBernoulliFinite, ih hkn']
    · rw [finPrefixProj_self hkn, Measure.map_id]

/-- For `0 < q < 1` and `x ∈ qInterval q`, `qBernoulliFinite q x n` is a probability measure on
`Fin n → Bool`. -/
theorem isProbabilityMeasure_qBernoulliFinite {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) (n : ℕ) : IsProbabilityMeasure (qBernoulliFinite q x n) := by
  refine ⟨?_⟩
  have h0 : qBernoulliFinite q x 0 Set.univ = 1 := by
    have huniv : (Set.univ : Set (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w; simp [Subsingleton.elim w Fin.elim0]
    rw [huniv, qBernoulliFinite_singleton hq₀ hq₁ hx Fin.elim0, wordCoinv_zero, pow_zero,
      show trueCount (Fin.elim0 : Fin 0 → Bool) = 0 by simp,
      qBernoulliSplitWeight_zero_zero, mul_one, ENNReal.ofReal_one]
  rw [← Set.preimage_univ (f := finPrefixProj (α := Bool) (Nat.zero_le n)),
    ← Measure.map_apply (measurable_finPrefixProj (Nat.zero_le n)) MeasurableSet.univ,
    map_finPrefixProj_qBernoulliFinite (Nat.zero_le n), h0]

/-- Continuity of the real singleton mass `x ↦ (qBernoulliFinite q x.1 n).real {w}` on
`qInterval q` for `0 < q < 1`. -/
theorem continuous_qBernoulliFinite_real_singleton {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ)
    (w : Fin n → Bool) :
    Continuous (fun x : qInterval q ↦ (qBernoulliFinite q x.1 n).real {w}) := by
  have heq : (fun x : qInterval q ↦ (qBernoulliFinite q x.1 n).real {w}) =
      fun x : qInterval q ↦
        q ^ wordCoinv w *
          (q ^ (-((trueCount w : ℤ) * ((n : ℤ) - (trueCount w : ℤ)))) *
            (x : ℝ) ^ (n - trueCount w) *
            ∏ i ∈ Finset.range (trueCount w), (1 - (x : ℝ) * (q⁻¹) ^ i)) := by
    ext x
    rw [qBernoulliFinite_real_singleton hq₀ hq₁ x.2 w, qBernoulliSplitWeight_def,
      QAnalogue.qPochhammer_def]
  rw [heq]
  refine continuous_const.mul ((continuous_const.mul (continuous_subtype_val.pow _)).mul ?_)
  exact continuous_finsetProd _ fun _ _ ↦
    continuous_const.sub (continuous_subtype_val.mul continuous_const)

/-- Continuity of `x ↦ (qBernoulliFinite q x.1 n).real A` on `qInterval q` (`0 < q < 1`) for any
event `A : Set (Fin n → Bool)`. -/
theorem continuous_qBernoulliFinite_real_apply {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ)
    (A : Set (Fin n → Bool)) :
    Continuous (fun x : qInterval q ↦ (qBernoulliFinite q x.1 n).real A) := by
  have heq : (fun x : qInterval q ↦ (qBernoulliFinite q x.1 n).real A) =
      fun x : qInterval q ↦
        ∑ w ∈ A.toFinite.toFinset, (qBernoulliFinite q x.1 n).real {w} := by
    ext x
    conv_lhs => rw [← (Set.toFinite A).coe_toFinset, ← sum_measureReal_singleton]
  rw [heq]
  exact continuous_finsetSum _ fun w _ ↦
    continuous_qBernoulliFinite_real_singleton hq₀ hq₁ n w

/-- Giry measurability of `x ↦ qBernoulliFinite q x.1 n` on `qInterval q` for every `q : ℝ` and
`n : ℕ`. -/
@[fun_prop] theorem measurable_qBernoulliFinite (q : ℝ) (n : ℕ) :
    Measurable (fun x : qInterval q ↦ qBernoulliFinite q x.1 n) := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨hq₀, hq₁⟩ := hq
    refine Measure.measurable_measure.mpr fun s _ ↦ ?_
    have hs : (fun x : qInterval q ↦ qBernoulliFinite q x.1 n s) =
        fun x : qInterval q ↦ ENNReal.ofReal ((qBernoulliFinite q x.1 n).real s) := by
      ext x; exact (ofReal_measureReal (μ := qBernoulliFinite q x.1 n) (s := s)).symm
    rw [hs]
    exact ENNReal.measurable_ofReal.comp
      (continuous_qBernoulliFinite_real_apply hq₀ hq₁ n s).measurable
  · have hzero : (fun x : qInterval q ↦ qBernoulliFinite q x.1 n) = fun _ ↦ 0 := by
      ext1 x
      exact qBernoulliFinite_of_invalid fun h ↦ hq ⟨h.1, h.2.1⟩
    rw [hzero]; exact measurable_const

/-- Evaluation of `(qBernoulliFinite q (q ^ n₁) n).real {splitBoolWord n k}` for `0 < q < 1` and
`k ≤ n`: equals `q ^ ((n₁ - k) * (n - k)) * (q ^ n₁; q⁻¹)_k`. -/
theorem qBernoulliFinite_pow_real_splitBoolWord {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n₁ : ℕ)
    {n k : ℕ} (hk : k ≤ n) :
    (qBernoulliFinite q (q ^ n₁) n).real {splitBoolWord n k} =
      q ^ (((n₁ : ℤ) - (k : ℤ)) * ((n : ℤ) - (k : ℤ))) *
        QAnalogue.qPochhammer (q ^ n₁) q⁻¹ k := by
  rw [qBernoulliFinite_real_splitBoolWord hq₀ hq₁ (pow_mem_qInterval q n₁) hk,
    qBernoulliSplitWeight_def, ← pow_mul, ← zpow_natCast q (n₁ * (n - k)),
    ← zpow_add₀ hq₀.ne', Nat.cast_mul, Nat.cast_sub hk]
  congr 2; ring

/-- Prefix-marginal probability of `qBernoulliFinite q (q ^ n₁) n` (`0 < q < 1`, `k ≤ n`,
`k₁ ≤ k`) at `splitBoolWord k k₁`: equals `q ^ ((n₁ - k₁) * (k - k₁)) * (q ^ n₁; q⁻¹)_{k₁}`. -/
theorem qBernoulliFinite_map_finPrefixProj_real_splitBoolWord {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n k k₁ : ℕ} (n₁ : ℕ) (hkn : k ≤ n) (hk₁ : k₁ ≤ k) :
    ((qBernoulliFinite q (q ^ n₁) n).map (finPrefixProj hkn)).real {splitBoolWord k k₁} =
      q ^ (((n₁ : ℤ) - (k₁ : ℤ)) * ((k : ℤ) - (k₁ : ℤ))) *
        QAnalogue.qPochhammer (q ^ n₁) q⁻¹ k₁ := by
  rw [map_finPrefixProj_qBernoulliFinite hkn]
  exact qBernoulliFinite_pow_real_splitBoolWord hq₀ hq₁ n₁ hk₁

end FiniteQBernoulli

/-! ### 3. Infinite $q$-Bernoulli laws $\nu^q_x$ on $\{0, 1\}^\infty$ -/

section InfiniteQBernoulli

private def finsetCoordProj (I : Finset ℕ) (w : Fin (I.sup (· + 1)) → Bool) : (i : I) → Bool :=
  fun i ↦ w ⟨i.1, Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) i.2)⟩

private lemma measurable_finsetCoordProj (I : Finset ℕ) : Measurable (finsetCoordProj I) :=
  Measurable.of_eval fun i ↦
    measurable_pi_apply
      (⟨i.1, Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) i.2)⟩ : Fin (I.sup (· + 1)))

/-- Finite-dimensional coordinate marginal of the $q$-Bernoulli family on `I : Finset ℕ`, obtained
by pushing `qBernoulliFinite q x (I.sup (· + 1))` forward onto `I`. -/
noncomputable def qBernoulliProjectiveFamily (q x : ℝ) (I : Finset ℕ) :
    Measure ((i : I) → Bool) :=
  (qBernoulliFinite q x (I.sup (· + 1))).map
    (fun w i ↦ w ⟨i.1, Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) i.2)⟩)

/-- Definitional unfolding of `qBernoulliProjectiveFamily`. -/
theorem qBernoulliProjectiveFamily_def (q x : ℝ) (I : Finset ℕ) :
    qBernoulliProjectiveFamily q x I =
      (qBernoulliFinite q x (I.sup (· + 1))).map
        (fun w i ↦ w ⟨i.1, Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) i.2)⟩) := rfl

private lemma qBernoulliProjectiveFamily_eq_map_finsetCoordProj (q x : ℝ) (I : Finset ℕ) :
    qBernoulliProjectiveFamily q x I =
      (qBernoulliFinite q x (I.sup (· + 1))).map (finsetCoordProj I) := rfl

/-- Every marginal `qBernoulliProjectiveFamily q x I` is a finite measure. -/
instance isFiniteMeasure_qBernoulliProjectiveFamily (q x : ℝ) (I : Finset ℕ) :
    IsFiniteMeasure (qBernoulliProjectiveFamily q x I) := by
  rw [qBernoulliProjectiveFamily_def]; infer_instance

/-- `qBernoulliProjectiveFamily q x` forms a projective measure family over `Finset ℕ` for all
`q, x : ℝ`. -/
theorem isProjectiveMeasureFamily_qBernoulliProjectiveFamily (q x : ℝ) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Bool) (qBernoulliProjectiveFamily q x) := by
  intro I J hJI
  have hsup : J.sup (· + 1) ≤ I.sup (· + 1) := Finset.sup_mono hJI
  dsimp only
  rw [qBernoulliProjectiveFamily_eq_map_finsetCoordProj q x I,
    qBernoulliProjectiveFamily_eq_map_finsetCoordProj q x J,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ Bool) hJI)
      (measurable_finsetCoordProj I),
    show Finset.restrict₂ (π := fun _ : ℕ ↦ Bool) hJI ∘ finsetCoordProj I =
      finsetCoordProj J ∘ finPrefixProj hsup from rfl,
    ← Measure.map_map (measurable_finsetCoordProj J) (measurable_finPrefixProj hsup),
    map_finPrefixProj_qBernoulliFinite hsup]

/-- Infinite $q$-Bernoulli measure $\nu^q_x$ on `ℕ → Bool`, defined as the Kolmogorov projective
limit of `qBernoulliProjectiveFamily q x` when `0 < q < 1` and `x ∈ qInterval q`, and `0`
otherwise. -/
noncomputable def qBernoulliInf (q x : ℝ) : Measure (ℕ → Bool) :=
  if 0 < q ∧ q < 1 ∧ x ∈ qInterval q then
    MeasureTheory.projectiveLimitExtension (α := fun _ : ℕ ↦ Bool) (qBernoulliProjectiveFamily q x)
      (isProjectiveMeasureFamily_qBernoulliProjectiveFamily q x)
  else 0

/-- Definitional unfolding of `qBernoulliInf`. -/
theorem qBernoulliInf_def (q x : ℝ) :
    qBernoulliInf q x =
      if 0 < q ∧ q < 1 ∧ x ∈ qInterval q then
        MeasureTheory.projectiveLimitExtension (α := fun _ : ℕ ↦ Bool)
          (qBernoulliProjectiveFamily q x)
          (isProjectiveMeasureFamily_qBernoulliProjectiveFamily q x)
      else 0 := rfl

/-- Outside `0 < q ∧ q < 1 ∧ x ∈ qInterval q`, `qBernoulliInf q x` is the zero measure. -/
@[grind =] theorem qBernoulliInf_of_invalid {q x : ℝ}
    (h : ¬ (0 < q ∧ q < 1 ∧ x ∈ qInterval q)) : qBernoulliInf q x = 0 :=
  ite_eq_right h

/-- Every `qBernoulliInf q x` is a finite measure on `ℕ → Bool`. -/
instance isFiniteMeasure_qBernoulliInf (q x : ℝ) : IsFiniteMeasure (qBernoulliInf q x) := by
  by_cases h : 0 < q ∧ q < 1 ∧ x ∈ qInterval q
  · rw [qBernoulliInf_def, ite_eq_left h]; infer_instance
  · rw [qBernoulliInf_of_invalid h]; infer_instance

/-- Pushing `qBernoulliInf q x` forward along `TauCeti.Probability.prefixProj Bool n` recovers
`qBernoulliFinite q x n` for all `q, x : ℝ` and `n : ℕ`. -/
@[simp, grind =] theorem map_prefixProj_qBernoulliInf (q x : ℝ) (n : ℕ) :
    (qBernoulliInf q x).map (TauCeti.Probability.prefixProj Bool n) = qBernoulliFinite q x n := by
  by_cases h : 0 < q ∧ q < 1 ∧ x ∈ qInterval q
  · rw [qBernoulliInf_def, ite_eq_left h]
    let e : ((j : Finset.range n) → Bool) → (Fin n → Bool) :=
      fun u i ↦ u ⟨i.1, Finset.mem_range.mpr i.2⟩
    have he : Measurable e := Measurable.of_eval fun i ↦
      measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range n)
    have hcomp : TauCeti.Probability.prefixProj Bool n = e ∘ (Finset.range n).restrict := by
      ext ω i; simp [e, TauCeti.Probability.prefixProj_apply]
    have hn : n ≤ (Finset.range n).sup (· + 1) := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ m =>
        exact Finset.le_sup (f := (· + 1)) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    rw [hcomp, ← Measure.map_map he (Finset.measurable_restrict (Finset.range n)),
      MeasureTheory.map_restrict_projectiveLimit,
      qBernoulliProjectiveFamily_eq_map_finsetCoordProj,
      Measure.map_map he (measurable_finsetCoordProj (Finset.range n)),
      show e ∘ finsetCoordProj (Finset.range n) = finPrefixProj hn from rfl,
      map_finPrefixProj_qBernoulliFinite hn]
  · rw [qBernoulliInf_of_invalid h, qBernoulliFinite_of_invalid h, Measure.map_zero]

/-- For `0 < q < 1` and `x ∈ qInterval q`, `qBernoulliInf q x` is a probability measure on
`ℕ → Bool`. -/
theorem isProbabilityMeasure_qBernoulliInf {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) : IsProbabilityMeasure (qBernoulliInf q x) := by
  refine ⟨?_⟩
  have h0 : IsProbabilityMeasure (qBernoulliFinite q x 0) :=
    isProbabilityMeasure_qBernoulliFinite hq₀ hq₁ hx 0
  rw [← Set.preimage_univ (f := TauCeti.Probability.prefixProj Bool 0),
    ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ,
    map_prefixProj_qBernoulliInf, h0.measure_univ]

/-- Every `qBernoulliInf q x` satisfies `IsQExchangeableInf q`. -/
theorem isQExchangeableInf_qBernoulliInf (q x : ℝ) : IsQExchangeableInf q (qBernoulliInf q x) := by
  by_cases hq : 0 < q
  · rw [isQExchangeableInf_iff_forall_prefix hq]
    intro n
    rw [map_prefixProj_qBernoulliInf]
    exact isQExchangeable_qBernoulliFinite q x n
  · rw [qBernoulliInf_of_invalid fun h ↦ hq h.1]
    intro n w i
    simp

/-- Standard split-word cylinder evaluation for `qBernoulliInf q x` (`0 < q < 1`,
`x ∈ qInterval q`, `k ≤ n`). -/
theorem qBernoulliInf_real_cylinder_splitBoolWord {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {n k : ℕ} (hk : k ≤ n) :
    ((qBernoulliInf q x).map (TauCeti.Probability.prefixProj Bool n)).real {splitBoolWord n k} =
      q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) * x ^ (n - k) *
        QAnalogue.qPochhammer x q⁻¹ k := by
  rw [map_prefixProj_qBernoulliInf, qBernoulliFinite_real_splitBoolWord hq₀ hq₁ hx hk,
    qBernoulliSplitWeight_def]

/-- Uniqueness characterization of `qBernoulliInf q x` on `ℕ → Bool`: any finite $q$-exchangeable
measure `P` (`0 < q < 1`, `x ∈ qInterval q`) whose prefix cylinder values at `splitBoolWord n k`
(`k ≤ n`) equal $q^{-k(n - k)} x^{n - k} (x; q^{-1})_k$ coincides with `qBernoulliInf q x`. -/
theorem eq_qBernoulliInf_of_cylinder_splitBoolWord {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hx : x ∈ qInterval q) {P : Measure (ℕ → Bool)} [IsFiniteMeasure P]
    (hP : IsQExchangeableInf q P)
    (hcyl : ∀ ⦃n k : ℕ⦄, k ≤ n →
      ((P.map (TauCeti.Probability.prefixProj Bool n)).real {splitBoolWord n k}) =
        q ^ (-((k : ℤ) * ((n : ℤ) - (k : ℤ)))) * x ^ (n - k) *
          QAnalogue.qPochhammer x q⁻¹ k) :
    P = qBernoulliInf q x := by
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  rw [map_prefixProj_qBernoulliInf]
  exact eq_qBernoulliFinite_of_real_splitBoolWord hq₀ hq₁ hx
    ((isQExchangeableInf_iff_forall_prefix hq₀ P).mp hP n)
    fun _ hk ↦ (hcyl hk).trans (qBernoulliSplitWeight_def q x n _).symm

/-- Giry measurability of `x ↦ qBernoulliInf q x.1` on `qInterval q` for every `q : ℝ`. -/
@[fun_prop] theorem measurable_qBernoulliInf (q : ℝ) :
    Measurable (fun x : qInterval q ↦ qBernoulliInf q x.1) := by
  by_cases hq : 0 < q ∧ q < 1
  · obtain ⟨hq₀, hq₁⟩ := hq
    let _ : ∀ x : qInterval q, IsProbabilityMeasure (qBernoulliInf q x.1) :=
      fun x ↦ isProbabilityMeasure_qBernoulliInf hq₀ hq₁ x.2
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (MeasureTheory.generateFrom_measurableCylinders (α := fun _ : ℕ ↦ Bool)).symm
      MeasureTheory.isPiSystem_measurableCylinders fun s hs ↦ ?_
    obtain ⟨I, S, hS, rfl⟩ := (MeasureTheory.mem_measurableCylinders s).mp hs
    have heval : (fun x : qInterval q ↦ qBernoulliInf q x.1 (MeasureTheory.cylinder I S)) =
        fun x : qInterval q ↦
          qBernoulliFinite q x.1 (I.sup (· + 1)) (finsetCoordProj I ⁻¹' S) := by
      ext x
      rw [qBernoulliInf_def, ite_eq_left ⟨hq₀, hq₁, x.2⟩,
        MeasureTheory.projectiveLimit_cylinder _ _ I hS,
        qBernoulliProjectiveFamily_eq_map_finsetCoordProj,
        Measure.map_apply (measurable_finsetCoordProj I) hS]
    rw [heval]
    exact (Measure.measurable_coe (measurable_finsetCoordProj I hS)).comp
      (measurable_qBernoulliFinite q (I.sup (· + 1)))
  · have hzero : (fun x : qInterval q ↦ qBernoulliInf q x.1) = fun _ ↦ 0 := by
      ext1 x
      exact qBernoulliInf_of_invalid fun h ↦ hq ⟨h.1, h.2.1⟩
    rw [hzero]; exact measurable_const

end InfiniteQBernoulli

/-! ### 4. Finite and infinite $q$-de Finetti mixtures and moment injectivity -/

section QDeFinettiMixtures

/-- Finite $q$-de Finetti mixture $\mathbb{P}_{\mu, n} = \int_{\Delta_q} \nu^q_x \, d\mu(x)$ on
`Fin n → Bool` directed by a Borel measure `μ` on `qInterval q`. -/
noncomputable def qDeFinettiMixtureFinite (q : ℝ) (μ : Measure (qInterval q)) (n : ℕ) :
    Measure (Fin n → Bool) :=
  μ.bind fun x ↦ qBernoulliFinite q x.1 n

/-- Definitional unfolding of `qDeFinettiMixtureFinite`. -/
theorem qDeFinettiMixtureFinite_def (q : ℝ) (μ : Measure (qInterval q)) (n : ℕ) :
    qDeFinettiMixtureFinite q μ n = μ.bind fun x ↦ qBernoulliFinite q x.1 n := rfl

/-- Lebesgue-integral evaluation of `qDeFinettiMixtureFinite q μ n` on a measurable event
`A : Set (Fin n → Bool)`. -/
theorem qDeFinettiMixtureFinite_apply (q : ℝ) (μ : Measure (qInterval q)) (n : ℕ)
    {A : Set (Fin n → Bool)} (hA : MeasurableSet A) :
    qDeFinettiMixtureFinite q μ n A = ∫⁻ x : qInterval q, qBernoulliFinite q x.1 n A ∂μ :=
  Measure.bind_apply hA (measurable_qBernoulliFinite q n).aemeasurable

/-- Bochner-integral evaluation of `(qDeFinettiMixtureFinite q μ n).real` on a measurable event
`A : Set (Fin n → Bool)`. -/
theorem qDeFinettiMixtureFinite_real_apply (q : ℝ) (μ : Measure (qInterval q)) (n : ℕ)
    {A : Set (Fin n → Bool)} (hA : MeasurableSet A) :
    (qDeFinettiMixtureFinite q μ n).real A =
      ∫ x : qInterval q, (qBernoulliFinite q x.1 n).real A ∂μ := by
  have hm : Measurable fun x : qInterval q ↦ qBernoulliFinite q x.1 n A :=
    (Measure.measurable_coe hA).comp (measurable_qBernoulliFinite q n)
  rw [measureReal_def, qDeFinettiMixtureFinite_apply q μ n hA,
    ← integral_toReal hm.aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Directing `qDeFinettiMixtureFinite` by `Measure.dirac x` recovers `qBernoulliFinite q x.1 n`. -/
@[simp, grind =] theorem qDeFinettiMixtureFinite_dirac (q : ℝ) (x : qInterval q) (n : ℕ) :
    qDeFinettiMixtureFinite q (Measure.dirac x) n = qBernoulliFinite q x.1 n :=
  Measure.dirac_bind (measurable_qBernoulliFinite q n) x

/-- Directing `qDeFinettiMixtureFinite` by `0` gives the zero measure. -/
@[simp, grind =] theorem qDeFinettiMixtureFinite_zero (q : ℝ) (n : ℕ) :
    qDeFinettiMixtureFinite q 0 n = 0 :=
  Measure.bind_zero_left _

/-- Additivity of `qDeFinettiMixtureFinite` in the directing measure. -/
@[simp, grind =] theorem qDeFinettiMixtureFinite_add (q : ℝ) (μ ν : Measure (qInterval q))
    (n : ℕ) :
    qDeFinettiMixtureFinite q (μ + ν) n =
      qDeFinettiMixtureFinite q μ n + qDeFinettiMixtureFinite q ν n := by
  rw [qDeFinettiMixtureFinite_def, qDeFinettiMixtureFinite_def, qDeFinettiMixtureFinite_def,
    ← Measure.sum_cond μ ν,
    Measure.bind_sum _ _ (measurable_qBernoulliFinite q n).aemeasurable, Measure.sum_bool]
  rfl

/-- Scalar homogeneity of `qDeFinettiMixtureFinite` in the directing measure. -/
@[simp, grind =] theorem qDeFinettiMixtureFinite_smul (q : ℝ) (c : ℝ≥0∞)
    (μ : Measure (qInterval q)) (n : ℕ) :
    qDeFinettiMixtureFinite q (c • μ) n = c • qDeFinettiMixtureFinite q μ n :=
  Measure.bind_smul c μ (measurable_qBernoulliFinite q n).aemeasurable

/-- Linearity of `qDeFinettiMixtureFinite` over finite weighted sums of directing measures. -/
theorem qDeFinettiMixtureFinite_finsetSum {ι : Type*} (q : ℝ) (s : Finset ι) (α : ι → ℝ≥0∞)
    (μ : ι → Measure (qInterval q)) (n : ℕ) :
    qDeFinettiMixtureFinite q (∑ i ∈ s, α i • μ i) n =
      ∑ i ∈ s, α i • qDeFinettiMixtureFinite q (μ i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, qDeFinettiMixtureFinite_add, qDeFinettiMixtureFinite_smul, ih,
      Finset.sum_insert hj]

/-- For `0 < q < 1` and a probability measure `μ` on `qInterval q`,
`qDeFinettiMixtureFinite q μ n` is a probability measure on `Fin n → Bool`. -/
theorem isProbabilityMeasure_qDeFinettiMixtureFinite {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (μ : Measure (qInterval q)) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (qDeFinettiMixtureFinite q μ n) :=
  isProbabilityMeasure_bind (measurable_qBernoulliFinite q n).aemeasurable
    (.of_forall fun x ↦ isProbabilityMeasure_qBernoulliFinite hq₀ hq₁ x.2 n)

/-- When `μ` is a finite measure on `qInterval q`, `qDeFinettiMixtureFinite q μ n` is finite. -/
instance isFiniteMeasure_qDeFinettiMixtureFinite (q : ℝ) (μ : Measure (qInterval q))
    [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (qDeFinettiMixtureFinite q μ n) := by
  refine ⟨?_⟩
  rw [qDeFinettiMixtureFinite_apply q μ n MeasurableSet.univ]
  by_cases hq : 0 < q ∧ q < 1
  · have h1 : ∀ x : qInterval q, qBernoulliFinite q x.1 n Set.univ = 1 := fun x ↦
      (isProbabilityMeasure_qBernoulliFinite hq.1 hq.2 x.2 n).measure_univ
    simp_rw [h1, lintegral_one]
    exact measure_lt_top μ Set.univ
  · have h0 : ∀ x : qInterval q, qBernoulliFinite q x.1 n Set.univ = 0 := fun x ↦ by
      rw [qBernoulliFinite_of_invalid fun h ↦ hq ⟨h.1, h.2.1⟩]; simp
    simp [h0]

/-- Every finite $q$-de Finetti mixture `qDeFinettiMixtureFinite q μ n` is $q$-exchangeable. -/
theorem isQExchangeable_qDeFinettiMixtureFinite (q : ℝ) (μ : Measure (qInterval q)) (n : ℕ) :
    IsQExchangeable q (qDeFinettiMixtureFinite q μ n) := fun σ w ↦ by
  rw [qDeFinettiMixtureFinite_apply q μ n (measurableSet_singleton _),
    qDeFinettiMixtureFinite_apply q μ n (measurableSet_singleton _)]
  simp_rw [isQExchangeable_qBernoulliFinite q _ n σ w]
  exact lintegral_const_mul _
    ((Measure.measurable_coe (measurableSet_singleton w)).comp (measurable_qBernoulliFinite q n))

/-- Prefix consistency of `qDeFinettiMixtureFinite`: projecting onto the first `k ≤ n` coordinates
yields `qDeFinettiMixtureFinite q μ k`. -/
@[simp, grind =] theorem map_finPrefixProj_qDeFinettiMixtureFinite {q : ℝ}
    (μ : Measure (qInterval q)) {n k : ℕ} (hkn : k ≤ n) :
    (qDeFinettiMixtureFinite q μ n).map (finPrefixProj hkn) = qDeFinettiMixtureFinite q μ k := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_finPrefixProj hkn) hA,
    qDeFinettiMixtureFinite_apply _ _ _ (measurable_finPrefixProj hkn hA),
    qDeFinettiMixtureFinite_apply _ _ _ hA]
  exact lintegral_congr fun x ↦ by
    rw [← Measure.map_apply (measurable_finPrefixProj hkn) hA,
      map_finPrefixProj_qBernoulliFinite hkn]

/-- Infinite $q$-de Finetti mixture $\mathbb{P}_\mu = \int_{\Delta_q} \nu^q_x \, d\mu(x)$ on
`ℕ → Bool` directed by a Borel measure `μ` on `qInterval q`. -/
noncomputable def qDeFinettiMixtureInf (q : ℝ) (μ : Measure (qInterval q)) : Measure (ℕ → Bool) :=
  μ.bind fun x ↦ qBernoulliInf q x.1

/-- Definitional unfolding of `qDeFinettiMixtureInf`. -/
theorem qDeFinettiMixtureInf_def (q : ℝ) (μ : Measure (qInterval q)) :
    qDeFinettiMixtureInf q μ = μ.bind fun x ↦ qBernoulliInf q x.1 := rfl

/-- Lebesgue-integral evaluation of `qDeFinettiMixtureInf q μ` on a measurable event
`A : Set (ℕ → Bool)`. -/
theorem qDeFinettiMixtureInf_apply (q : ℝ) (μ : Measure (qInterval q))
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    qDeFinettiMixtureInf q μ A = ∫⁻ x : qInterval q, qBernoulliInf q x.1 A ∂μ :=
  Measure.bind_apply hA (measurable_qBernoulliInf q).aemeasurable

/-- Bochner-integral evaluation of `(qDeFinettiMixtureInf q μ).real` on a measurable event
`A : Set (ℕ → Bool)`. -/
theorem qDeFinettiMixtureInf_real_apply (q : ℝ) (μ : Measure (qInterval q))
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    (qDeFinettiMixtureInf q μ).real A = ∫ x : qInterval q, (qBernoulliInf q x.1).real A ∂μ := by
  have hm : Measurable fun x : qInterval q ↦ qBernoulliInf q x.1 A :=
    (Measure.measurable_coe hA).comp (measurable_qBernoulliInf q)
  rw [measureReal_def, qDeFinettiMixtureInf_apply q μ hA,
    ← integral_toReal hm.aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Directing `qDeFinettiMixtureInf` by `Measure.dirac x` recovers `qBernoulliInf q x.1`. -/
@[simp, grind =] theorem qDeFinettiMixtureInf_dirac (q : ℝ) (x : qInterval q) :
    qDeFinettiMixtureInf q (Measure.dirac x) = qBernoulliInf q x.1 :=
  Measure.dirac_bind (measurable_qBernoulliInf q) x

/-- Directing `qDeFinettiMixtureInf` by `0` gives the zero measure. -/
@[simp, grind =] theorem qDeFinettiMixtureInf_zero (q : ℝ) : qDeFinettiMixtureInf q 0 = 0 :=
  Measure.bind_zero_left _

/-- Additivity of `qDeFinettiMixtureInf` in the directing measure. -/
@[simp, grind =] theorem qDeFinettiMixtureInf_add (q : ℝ) (μ ν : Measure (qInterval q)) :
    qDeFinettiMixtureInf q (μ + ν) = qDeFinettiMixtureInf q μ + qDeFinettiMixtureInf q ν := by
  rw [qDeFinettiMixtureInf_def, qDeFinettiMixtureInf_def, qDeFinettiMixtureInf_def,
    ← Measure.sum_cond μ ν,
    Measure.bind_sum _ _ (measurable_qBernoulliInf q).aemeasurable, Measure.sum_bool]
  rfl

/-- Scalar homogeneity of `qDeFinettiMixtureInf` in the directing measure. -/
@[simp, grind =] theorem qDeFinettiMixtureInf_smul (q : ℝ) (c : ℝ≥0∞)
    (μ : Measure (qInterval q)) :
    qDeFinettiMixtureInf q (c • μ) = c • qDeFinettiMixtureInf q μ :=
  Measure.bind_smul c μ (measurable_qBernoulliInf q).aemeasurable

/-- Linearity of `qDeFinettiMixtureInf` over finite weighted sums of directing measures. -/
theorem qDeFinettiMixtureInf_finsetSum {ι : Type*} (q : ℝ) (s : Finset ι) (α : ι → ℝ≥0∞)
    (μ : ι → Measure (qInterval q)) :
    qDeFinettiMixtureInf q (∑ i ∈ s, α i • μ i) =
      ∑ i ∈ s, α i • qDeFinettiMixtureInf q (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, qDeFinettiMixtureInf_add, qDeFinettiMixtureInf_smul, ih,
      Finset.sum_insert hj]

/-- For `0 < q < 1` and a probability measure `μ` on `qInterval q`, `qDeFinettiMixtureInf q μ` is a
probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_qDeFinettiMixtureInf {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (μ : Measure (qInterval q)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (qDeFinettiMixtureInf q μ) :=
  isProbabilityMeasure_bind (measurable_qBernoulliInf q).aemeasurable
    (.of_forall fun x ↦ isProbabilityMeasure_qBernoulliInf hq₀ hq₁ x.2)

/-- When `μ` is a finite measure on `qInterval q`, `qDeFinettiMixtureInf q μ` is finite. -/
instance isFiniteMeasure_qDeFinettiMixtureInf (q : ℝ) (μ : Measure (qInterval q))
    [IsFiniteMeasure μ] : IsFiniteMeasure (qDeFinettiMixtureInf q μ) := by
  refine ⟨?_⟩
  rw [qDeFinettiMixtureInf_apply q μ MeasurableSet.univ]
  by_cases hq : 0 < q ∧ q < 1
  · have h1 : ∀ x : qInterval q, qBernoulliInf q x.1 Set.univ = 1 := fun x ↦
      (isProbabilityMeasure_qBernoulliInf hq.1 hq.2 x.2).measure_univ
    simp_rw [h1, lintegral_one]
    exact measure_lt_top μ Set.univ
  · have h0 : ∀ x : qInterval q, qBernoulliInf q x.1 Set.univ = 0 := fun x ↦ by
      rw [qBernoulliInf_of_invalid fun h ↦ hq ⟨h.1, h.2.1⟩]; simp
    simp [h0]

/-- Projecting `qDeFinettiMixtureInf q μ` onto the first `n` coordinates recovers
`qDeFinettiMixtureFinite q μ n`. -/
@[simp, grind =] theorem map_prefixProj_qDeFinettiMixtureInf (q : ℝ) (μ : Measure (qInterval q))
    (n : ℕ) :
    (qDeFinettiMixtureInf q μ).map (TauCeti.Probability.prefixProj Bool n) =
      qDeFinettiMixtureFinite q μ n := by
  have hm : Measurable (TauCeti.Probability.prefixProj Bool n) :=
    TauCeti.Probability.measurable_prefixProj n
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, qDeFinettiMixtureInf_apply _ _ (hm hA),
    qDeFinettiMixtureFinite_apply _ _ _ hA]
  exact lintegral_congr fun x ↦ by
    rw [← Measure.map_apply hm hA, map_prefixProj_qBernoulliInf]

/-- Every infinite $q$-de Finetti mixture `qDeFinettiMixtureInf q μ` satisfies
`IsQExchangeableInf q`. -/
theorem isQExchangeableInf_qDeFinettiMixtureInf (q : ℝ) (μ : Measure (qInterval q)) :
    IsQExchangeableInf q (qDeFinettiMixtureInf q μ) := by
  by_cases hq : 0 < q
  · rw [isQExchangeableInf_iff_forall_prefix hq]
    intro n
    rw [map_prefixProj_qDeFinettiMixtureInf]
    exact isQExchangeable_qDeFinettiMixtureFinite q μ n
  · intro n w i
    have hzero : qDeFinettiMixtureFinite q μ (n + 2) = 0 := by
      refine Measure.ext fun A hA ↦ ?_
      rw [qDeFinettiMixtureFinite_apply q μ (n + 2) hA]
      have h0 : ∀ x : qInterval q, qBernoulliFinite q x.1 (n + 2) A = 0 := fun x ↦ by
        rw [qBernoulliFinite_of_invalid fun h ↦ hq h.1]; simp
      simp [h0]
    rw [map_prefixProj_qDeFinettiMixtureInf, hzero]
    simp

/-- All-zeros moment identity: for `0 < q < 1`, the real probability assigned by
`qDeFinettiMixtureFinite q μ n` to the all-zeros word `splitBoolWord n 0` equals the `n`-th power
moment `∫ x : qInterval q, (x : ℝ) ^ n ∂μ`. -/
theorem qDeFinettiMixtureFinite_real_splitBoolWord_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (μ : Measure (qInterval q)) (n : ℕ) :
    (qDeFinettiMixtureFinite q μ n).real {splitBoolWord n 0} =
      ∫ x : qInterval q, (x : ℝ) ^ n ∂μ := by
  rw [qDeFinettiMixtureFinite_real_apply q μ n (measurableSet_singleton (splitBoolWord n 0))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [qBernoulliFinite_real_splitBoolWord hq₀ hq₁ x.2 (Nat.zero_le n),
    qBernoulliSplitWeight_zero_right]

/-- Moment injectivity of the infinite $q$-de Finetti mixture map: for `0 < q < 1`, any two finite
Borel measures `μ, ν` on `qInterval q` with `qDeFinettiMixtureInf q μ = qDeFinettiMixtureInf q ν`
are equal. -/
theorem qDeFinettiMixtureInf_injective {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {μ ν : Measure (qInterval q)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : qDeFinettiMixtureInf q μ = qDeFinettiMixtureInf q ν) : μ = ν := by
  have hcomp : IsCompact (qInterval q) := isCompact_qInterval hq₀ hq₁
  have hmeas : MeasurableSet (qInterval q) := hcomp.isClosed.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : qInterval q → ℝ) :=
    MeasurableEmbedding.subtype_coe hmeas
  refine hemb.map_injective ?_
  have hsupp : ∀ ρ : Measure (qInterval q),
      (ρ.map (Subtype.val : qInterval q → ℝ)) (qInterval q)ᶜ = 0 := fun ρ ↦ by
    rw [Measure.map_apply measurable_subtype_coe hmeas.compl]
    have hempty : (Subtype.val : qInterval q → ℝ) ⁻¹' (qInterval q)ᶜ = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support hcomp
      (hsupp μ) (hsupp ν) fun n ↦ ?_
  rw [hemb.integral_map, hemb.integral_map,
    ← qDeFinettiMixtureFinite_real_splitBoolWord_zero hq₀ hq₁ μ n,
    ← qDeFinettiMixtureFinite_real_splitBoolWord_zero hq₀ hq₁ ν n,
    ← map_prefixProj_qDeFinettiMixtureInf, ← map_prefixProj_qDeFinettiMixtureInf, h]

end QDeFinettiMixtures

end Papers.arxiv_2506_01176
