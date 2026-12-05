module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skorski, Francisco-Javier Soto, Onur
   Günlü, "Exact Bias of Linear TRNG Correctors -- Spectral Approach", arXiv:2509.26393 (v2),
   https://arxiv.org/abs/2509.26393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.Probability.Concentration.EmpiricalPMF
public import PaperLib.Probability.DiscreteRandomMatrix.FiniteLocalRing
public import Papers.arxiv_2509_26393.SpectralNormBounds
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Performance and Concentration of Random Linear TRNG Correctors

This module formalizes the random-code analysis of linear True Random Number Generator (TRNG)
correctors over $\mathbb{F}_2$ supporting `arXiv:2509.26393v2` (`ISITmain.tex`, Section 4.5),
covering both the random parity-check
($H$-model) and random generator ($G$-model) ensembles using the canonical carriers
`ProbabilityTheory.uniformMatrixPMF`, `ProbabilityTheory.pmfExpect`, `ProbabilityTheory.pmfVar`,
and `PMF.uniformFintype`:

1. **Finite probability, variance, covariance, and Chebyshev's inequality**: `pmfProb`, `pmfCov`,
   variance identities for `ProbabilityTheory.pmfVar`, finite union bound `pmfProb_exists_le_sum`,
   and absolute and relative Chebyshev concentration inequalities `pmfProb_abs_sub_exp_gt_le` and
   `pmfProb_abs_sub_exp_gt_mul_le`.
2. **Random parity-check and generator code foundations**: exact singleton and pairwise-independent
   syndrome probabilities (`hModel_prob_mem_checkedBy`, `hModel_prob_mem_checkedBy_and`), expected
   weight distribution (`hModel_expected_weightDistribution`,
   `hModel_expected_weightDistribution_le_one_of_gv`), Gilbert–Varshamov minimum-distance tail
   bounds in both ensembles (`hModel_gilbert_varshamov`, `gModel_gilbert_varshamov`), and
   vanishing cross-covariances and variance bounds (`hModel_cov_weightDistribution_eq_zero`,
   `hModel_var_weightDistribution_le`).
3. **Average squared $\ell_2$ distance and Chebyshev concentration**: `hModelL2Fun`,
   `chebyshevRelBound`, exact expected squared $\ell_2$ distance `hModel_expected_l2`, variance
   bounds `hModel_var_l2_eq` and `hModel_var_l2_le`, relative Chebyshev concentration
   `hModel_chebyshev_rel_bound`, exact $G$-model expectation `gModel_expected_l2_eq`,
   $G$-model/$H$-model discrepancy bounds (`abs_gModel_expected_l2_sub_hModel_le`,
   `abs_gModel_expected_l2_sub_hModel_le_inv_two_pow`), the repaired exponential-decay threshold
   `chebyshevCriticalRate` (`tendsto_chebyshevRelBound_zero_of_gt`,
   `tendsto_chebyshevRelBound_atTop_of_lt`), and the joint non-vacuity witness
   `randomCodes_joint_nonvacuity_witness`.

## Main declarations

* `pmfProb`, `pmfProb_uniformMatrixPMF`, `pmfVar_eq_exp_sq_sub_sq_exp`, `pmfVar_const_mul`,
  `pmfVar_add_const`, `pmfCov`, `pmfVar_sum_eq_sum_cov`, `pmfVar_sum_eq_sum_of_cov_eq_zero`,
  `pmfProb_exists_le_sum`, `pmfProb_abs_sub_exp_gt_le`, `pmfProb_abs_sub_exp_gt_mul_le`.
* `hModel_prob_mem_checkedBy`, `hModel_prob_mem_checkedBy_and`,
  `hModel_expected_weightDistribution`, `hModel_expected_weightDistribution_le_one_of_gv`,
  `gModel_prob_vecMul_eq`, `hModel_gilbert_varshamov`, `hModel_gilbert_varshamov_hammingMinDist`,
  `gModel_gilbert_varshamov`, `hModel_cov_weightDistribution_eq_zero`,
  `hModel_var_weightDistribution_le`.
* `hModelL2Fun`, `hModelL2Fun_eq_l2NormSq`, `chebyshevRelBound`, `hModel_expected_l2`,
  `hModel_var_l2_eq`, `hModel_var_l2_le`, `hModel_chebyshev_rel_bound`, `gModel_expected_l2_eq`,
  `gModel_expected_l2_sub_hModel_eq`, `abs_gModel_expected_l2_sub_hModel_le`,
  `abs_gModel_expected_l2_sub_hModel_le_inv_two_pow`, `gModel_expected_l2_sub_hModel_formula`,
  `chebyshevCriticalRate`, `tendsto_chebyshevRelBound_zero_of_gt`,
  `tendsto_chebyshevRelBound_atTop_of_lt`, `randomCodes_joint_nonvacuity_witness`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 4.5 (`Optimality Discussion`, citing Barg–Forney and Debris–Alazard) and supporting
  random-code ensemble analysis (originally detailed in v1 Appendix A, omitted from
  `ISITmain.tex` v2 due to ISIT page limits): Gilbert–Varshamov random code distance bounds,
  average squared $\ell_2$ distance to uniform, variance bound via weight-shell covariance and
  variance identities, and Chebyshev relative concentration threshold.

## Formalization Notes

1. Over uniform $G \in \mathbb{F}_2^{k \times n}$ with i.i.d. $\mathrm{Bern}(q)$ inputs
   ($\delta = 1 - 2q$), the exact $G$-model expected squared $\ell_2$ distance is
   $(1 - 2^{-k}) 2^{-n} (1 + \delta^2)^n$ (`gModel_expected_l2_eq`), differing from the
   $H$-model formula $2^{-n}((1+\delta^2)^n - 1)$ (`hModel_expected_l2`) by
   $2^{-n}(1 - 2^{-k}(1+\delta^2)^n)$ (`gModel_expected_l2_sub_hModel_eq`), which is bounded
   by $2^{-n}$ under $(1 + \delta^2)^n \le 2^k$
   (`abs_gModel_expected_l2_sub_hModel_le_inv_two_pow`).
2. For `chebyshevRelBound`, since the numerator carries $2^{n - k}$, exponential decay to $0$
   holds for $k / n > 1 - \log_2((1 + \delta^2)^2 / (1 + \delta^4))$
   (`tendsto_chebyshevRelBound_zero_of_gt`), whereas for
   $k / n < 1 - \log_2((1 + \delta^2)^2 / (1 + \delta^4))$ the bound diverges to $+\infty$
   (`tendsto_chebyshevRelBound_atTop_of_lt`).
-/

public section

namespace Papers.arxiv_2509_26393

open Matrix Filter
open scoped BigOperators ENNReal Topology

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> revert h <;> decide

private lemma zmod_two_add_eq_iff {a b c : ZMod 2} : a + b = c ↔ a = c + b := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> decide

private lemma ico_one_succ_eq_Icc (n : ℕ) : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
  ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma sum_erase_eq_sum_subtype_ne {n : ℕ} (i₀ : Fin n) (g : Fin n → ZMod 2)
    (f : {i : Fin n // i ≠ i₀} → ZMod 2) (h : ∀ j : {i : Fin n // i ≠ i₀}, g j.1 = f j) :
    (∑ i ∈ Finset.univ.erase i₀, g i) = ∑ j : {i : Fin n // i ≠ i₀}, f j :=
  Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, Subtype.ext rfl⟩)
    (fun i hi ↦ h ⟨i, (Finset.mem_erase.mp hi).1⟩)

private lemma sum_erase_erase_eq_sum_subtype_ne_two {n : ℕ} {i₁ i₂ : Fin n}
    (g : Fin n → ZMod 2) (f : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂} → ZMod 2)
    (h : ∀ j : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}, g j.1 = f j) :
    (∑ i ∈ (Finset.univ.erase i₁).erase i₂, g i) =
      ∑ j : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}, f j :=
  Finset.sum_bij
    (fun i hi ↦ ⟨i, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
      (Finset.mem_erase.mp hi).1⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr
      ⟨j.2.2, Finset.mem_erase.mpr ⟨j.2.1, Finset.mem_univ j.1⟩⟩, Subtype.ext rfl⟩)
    (fun i hi ↦
      h ⟨i, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩⟩)

private lemma card_subtype_ne {n : ℕ} (i₀ : Fin n) :
    Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
  have hbij : Fintype.card {i : Fin n // i ≠ i₀} = (Finset.univ.erase i₀).card :=
    Finset.card_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

private lemma card_subtype_ne_two {n : ℕ} {i₁ i₂ : Fin n} (hne : i₂ ≠ i₁) :
    Fintype.card {i : Fin n // i ≠ i₁ ∧ i ≠ i₂} = n - 2 := by
  have hbij : Fintype.card {i : Fin n // i ≠ i₁ ∧ i ≠ i₂} =
      ((Finset.univ.erase i₁).erase i₂).card :=
    Finset.card_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2.2, Finset.mem_erase.mpr ⟨j.2.1, Finset.mem_univ j.1⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        (Finset.mem_erase.mp hi).1⟩⟩, Finset.mem_univ _, rfl⟩)
  have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩
  rw [hbij, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ i₁),
    Finset.card_univ, Fintype.card_fin]; omega

private lemma inv_two_pow_sub_eq_div {k n : ℕ} (hk : k ≤ n) :
    ((2 : ℝ) ^ (n - k))⁻¹ = (2 : ℝ) ^ k / (2 : ℝ) ^ n := by
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]; field_simp

/-! ### Finite Probability, Variance, Covariance, and Chebyshev's Inequality -/

section FiniteProbability

private noncomputable abbrev unifMatPMF (r c : ℕ) : PMF (Matrix (Fin r) (Fin c) (ZMod 2)) :=
  ProbabilityTheory.uniformMatrixPMF r c (ZMod 2)

private lemma toReal_uniformMatrixPMF_bits_apply (r c : ℕ)
    (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (unifMatPMF r c M).toReal = ((2 : ℝ) ^ (r * c))⁻¹ := by
  rw [ProbabilityTheory.uniformMatrixPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change ((Fintype.card (Fin r → Fin c → ZMod 2) : ℝ))⁻¹ = _
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_mul, mul_comm c r]

/-- Finite event probability $\mathbf{P}_P[p] = \sum_{\omega \in \Omega} \mathbf{1}_{p(\omega)}
P(\omega)$ under a probability mass function on a finite type $\Omega$. -/
noncomputable def pmfProb {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop)
    [DecidablePred p] : ℝ :=
  ∑ ω : Ω, if p ω then (P ω).toReal else 0

/-- Definitional unfolding of `pmfProb`. -/
lemma pmfProb_def {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop) [DecidablePred p] :
    pmfProb P p = ∑ ω : Ω, if p ω then (P ω).toReal else 0 := by unfold pmfProb; rfl

/-- Congruence of `pmfProb` under pointwise equivalence of predicates. -/
lemma pmfProb_congr {Ω : Type*} [Fintype Ω] (P : PMF Ω) {p q : Ω → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ ω, p ω ↔ q ω) : pmfProb P p = pmfProb P q := by
  simp only [pmfProb_def]; exact Finset.sum_congr rfl fun ω _ ↦ if_congr (h ω) rfl rfl

/-- Probability of the constantly true event is `1`. -/
@[simp] lemma pmfProb_const_true {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    pmfProb P (fun _ ↦ True) = 1 := by simp [pmfProb_def, P.sum_toReal_eq_one]

/-- Probability of the constantly false event is `0`. -/
@[simp] lemma pmfProb_const_false {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    pmfProb P (fun _ ↦ False) = 0 := by simp [pmfProb_def]

/-- Every finite event probability is nonnegative. -/
lemma pmfProb_nonneg {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop) [DecidablePred p] :
    0 ≤ pmfProb P p := by
  rw [pmfProb_def]; exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> positivity

/-- Every finite event probability is at most `1`. -/
lemma pmfProb_le_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop) [DecidablePred p] :
    pmfProb P p ≤ 1 := by
  rw [pmfProb_def, ← P.sum_toReal_eq_one]
  exact Finset.sum_le_sum fun ω _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Monotonicity of `pmfProb` under pointwise implication. -/
lemma pmfProb_mono {Ω : Type*} [Fintype Ω] (P : PMF Ω) {p q : Ω → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ ω, p ω → q ω) : pmfProb P p ≤ pmfProb P q := by
  rw [pmfProb_def, pmfProb_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with hp hq hq
  · exact le_rfl
  · exact absurd (h ω hp) hq
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Complement probability formula $1 - \mathbf{P}_P[p] = \mathbf{P}_P[\neg p]$. -/
lemma one_sub_pmfProb {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop)
    [DecidablePred p] [DecidablePred fun ω ↦ ¬ p ω] :
    1 - pmfProb P p = pmfProb P (fun ω ↦ ¬ p ω) := by
  rw [pmfProb_def, pmfProb_def, ← P.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : p ω <;> simp [h]

/-- Finite union bound $\mathbf{P}_P[\exists i \in s,\, p_i] \le \sum_{i \in s} \mathbf{P}_P[p_i]$.
-/
lemma pmfProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (P : PMF Ω) (s : Finset ι)
    (p : ι → Ω → Prop) [∀ i, DecidablePred (p i)] [DecidablePred fun ω ↦ ∃ i ∈ s, p i ω] :
    pmfProb P (fun ω ↦ ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, pmfProb P (p i) := by
  simp only [pmfProb_def]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with hex
  · obtain ⟨i₀, hi₀, hp₀⟩ := hex
    simpa [hp₀] using Finset.single_le_sum
      (f := fun i ↦ if p i ω then (P ω).toReal else 0)
      (fun i _ ↦ by split_ifs <;> positivity) hi₀
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

/-- Under `ProbabilityTheory.uniformMatrixPMF r c (ZMod 2)`, the probability of an event `p`
equals its cardinality fraction $|\{M \mid p(M)\}| \cdot 2^{-rc}$. -/
lemma pmfProb_uniformMatrixPMF (r c : ℕ) (p : Matrix (Fin r) (Fin c) (ZMod 2) → Prop)
    [DecidablePred p] :
    pmfProb (ProbabilityTheory.uniformMatrixPMF r c (ZMod 2)) p =
      ((Finset.univ.filter p).card : ℝ) * ((2 : ℝ) ^ (r * c))⁻¹ := by
  rw [pmfProb_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [toReal_uniformMatrixPMF_bits_apply]; by_cases h : p M <;> simp [h]

private lemma pmfProb_uniformMatrixPMF_of_equiv {r c : ℕ} {α : Type*} [Fintype α]
    (p : Matrix (Fin r) (Fin c) (ZMod 2) → Prop) [DecidablePred p]
    (e : {M : Matrix (Fin r) (Fin c) (ZMod 2) // p M} ≃ α) :
    pmfProb (unifMatPMF r c) p = (Fintype.card α : ℝ) * ((2 : ℝ) ^ (r * c))⁻¹ := by
  rw [pmfProb_uniformMatrixPMF, ← Fintype.card_subtype, Fintype.card_congr e]

/-- Variance expansion $\mathrm{Var}_P(f) = \mathbf{E}_P[f^2] - \mathbf{E}_P[f]^2$. -/
lemma pmfVar_eq_exp_sq_sub_sq_exp {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) :
    ProbabilityTheory.pmfVar P f =
      ProbabilityTheory.pmfExpect P (fun ω ↦ (f ω) ^ 2) -
        (ProbabilityTheory.pmfExpect P f) ^ 2 := by
  rw [ProbabilityTheory.pmfVar_apply]
  have hterm : ∀ ω : Ω, (P ω).toReal * (f ω - ProbabilityTheory.pmfExpect P f) ^ 2 =
      (P ω).toReal * (f ω) ^ 2 - 2 * ProbabilityTheory.pmfExpect P f * ((P ω).toReal * f ω) +
        (ProbabilityTheory.pmfExpect P f) ^ 2 * (P ω).toReal := fun ω ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← ProbabilityTheory.pmfExpect_apply, P.sum_toReal_eq_one]; ring

/-- Quadratic scaling of variance: $\mathrm{Var}_P(c f) = c^2 \mathrm{Var}_P(f)$. -/
lemma pmfVar_const_mul {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    ProbabilityTheory.pmfVar P (fun ω ↦ c * f ω) = c ^ 2 * ProbabilityTheory.pmfVar P f := by
  rw [ProbabilityTheory.pmfVar_apply, ProbabilityTheory.pmfVar_apply, pmfExpect_const_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Translation invariance of variance: $\mathrm{Var}_P(f + c) = \mathrm{Var}_P(f)$. -/
lemma pmfVar_add_const {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    ProbabilityTheory.pmfVar P (fun ω ↦ f ω + c) = ProbabilityTheory.pmfVar P f := by
  rw [ProbabilityTheory.pmfVar_apply, ProbabilityTheory.pmfVar_apply, pmfExpect_add,
    pmfExpect_const]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Finite covariance $\mathrm{Cov}_P(f, g) = \mathbf{E}_P[(f - \mathbf{E}_P[f])
(g - \mathbf{E}_P[g])]$ on a finite type $\Omega$. -/
noncomputable def pmfCov {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f g : Ω → ℝ) : ℝ :=
  ProbabilityTheory.pmfExpect P
    (fun ω ↦ (f ω - ProbabilityTheory.pmfExpect P f) * (g ω - ProbabilityTheory.pmfExpect P g))

/-- Definitional unfolding of `pmfCov`. -/
lemma pmfCov_def {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f g : Ω → ℝ) :
    pmfCov P f g = ProbabilityTheory.pmfExpect P (fun ω ↦
      (f ω - ProbabilityTheory.pmfExpect P f) * (g ω - ProbabilityTheory.pmfExpect P g)) := by
  unfold pmfCov; rfl

/-- Covariance expansion $\mathrm{Cov}_P(f, g) = \mathbf{E}_P[f g] - \mathbf{E}_P[f]\,
\mathbf{E}_P[g]$. -/
lemma pmfCov_eq_exp_mul_sub_mul {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f g : Ω → ℝ) :
    pmfCov P f g = ProbabilityTheory.pmfExpect P (fun ω ↦ f ω * g ω) -
      ProbabilityTheory.pmfExpect P f * ProbabilityTheory.pmfExpect P g := by
  rw [pmfCov_def]; nth_rw 1 [ProbabilityTheory.pmfExpect_apply]
  have hterm : ∀ ω : Ω, (P ω).toReal *
      ((f ω - ProbabilityTheory.pmfExpect P f) * (g ω - ProbabilityTheory.pmfExpect P g)) =
      (P ω).toReal * (f ω * g ω) - ProbabilityTheory.pmfExpect P g * ((P ω).toReal * f ω) -
        ProbabilityTheory.pmfExpect P f * ((P ω).toReal * g ω) +
        ProbabilityTheory.pmfExpect P f * ProbabilityTheory.pmfExpect P g * (P ω).toReal :=
    fun ω ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← ProbabilityTheory.pmfExpect_apply, P.sum_toReal_eq_one]; ring

/-- Self-covariance equals variance: $\mathrm{Cov}_P(f, f) = \mathrm{Var}_P(f)$. -/
@[simp] lemma pmfCov_self {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) :
    pmfCov P f f = ProbabilityTheory.pmfVar P f := by
  rw [pmfCov_def, ProbabilityTheory.pmfExpect_apply, ProbabilityTheory.pmfVar_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Left scalar linearity of covariance. -/
lemma pmfCov_const_mul_left {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) (f g : Ω → ℝ) :
    pmfCov P (fun ω ↦ c * f ω) g = c * pmfCov P f g := by
  rw [pmfCov_def, pmfCov_def, pmfExpect_const_mul]
  conv_rhs => rw [← pmfExpect_const_mul]
  exact congrArg (ProbabilityTheory.pmfExpect P) (funext fun ω ↦ by ring)

/-- Right scalar linearity of covariance. -/
lemma pmfCov_const_mul_right {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) (c : ℝ) (g : Ω → ℝ) :
    pmfCov P f (fun ω ↦ c * g ω) = c * pmfCov P f g := by
  rw [pmfCov_def, pmfCov_def, pmfExpect_const_mul]
  conv_rhs => rw [← pmfExpect_const_mul]
  exact congrArg (ProbabilityTheory.pmfExpect P) (funext fun ω ↦ by ring)

/-- Variance of a finite sum equals the double sum of pairwise covariances. -/
lemma pmfVar_sum_eq_sum_cov {Ω ι : Type*} [Fintype Ω] (P : PMF Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    ProbabilityTheory.pmfVar P (fun ω ↦ ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, ∑ j ∈ s, pmfCov P (f i) (f j) := by
  rw [ProbabilityTheory.pmfVar_apply]
  have hexp_sum : ProbabilityTheory.pmfExpect P (fun ω ↦ ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, ProbabilityTheory.pmfExpect P (f i) := by
    simp only [ProbabilityTheory.pmfExpect_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hexp_sum]
  have hpoint : ∀ ω : Ω, (P ω).toReal *
      ((∑ i ∈ s, f i ω) - ∑ i ∈ s, ProbabilityTheory.pmfExpect P (f i)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (P ω).toReal *
        ((f i ω - ProbabilityTheory.pmfExpect P (f i)) *
          (f j ω - ProbabilityTheory.pmfExpect P (f j))) := fun ω ↦ by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp_rw [hpoint]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← ProbabilityTheory.pmfExpect_apply, ← pmfCov_def]

/-- Variance of a sum of pairwise uncorrelated observables equals the sum of their variances. -/
lemma pmfVar_sum_eq_sum_of_cov_eq_zero {Ω ι : Type*} [Fintype Ω] (P : PMF Ω)
    (s : Finset ι) (f : ι → Ω → ℝ)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → pmfCov P (f i) (f j) = 0) :
    ProbabilityTheory.pmfVar P (fun ω ↦ ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, ProbabilityTheory.pmfVar P (f i) := by
  classical
  rw [pmfVar_sum_eq_sum_cov]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase s _ hi, pmfCov_self,
    Finset.sum_eq_zero fun j hj ↦ hcov i hi j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj).symm, add_zero]

/-- **Chebyshev's inequality** for finite probability mass functions: for $t > 0$,
$\mathbf{P}_P[|f - \mathbf{E}_P[f]| > t] \le \mathrm{Var}_P(f) / t^2$. -/
theorem pmfProb_abs_sub_exp_gt_le {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ)
    {t : ℝ} (ht : 0 < t) [DecidablePred fun ω ↦ t < |f ω - ProbabilityTheory.pmfExpect P f|] :
    pmfProb P (fun ω ↦ t < |f ω - ProbabilityTheory.pmfExpect P f|) ≤
      ProbabilityTheory.pmfVar P f / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), pmfProb_def, ProbabilityTheory.pmfVar_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h
  · have hsq : t ^ 2 ≤ (f ω - ProbabilityTheory.pmfExpect P f) ^ 2 := by
      rw [← sq_abs (f ω - ProbabilityTheory.pmfExpect P f)]; exact pow_le_pow_left₀ ht.le h.le 2
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  · rw [zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- **Relative Chebyshev inequality**: when $\mu = \mathbf{E}_P[f] > 0$ and $\varepsilon > 0$,
$\mathbf{P}_P[|f - \mu| > \varepsilon \mu] \le \mathrm{Var}_P(f) / (\varepsilon^2 \mu^2)$. -/
theorem pmfProb_abs_sub_exp_gt_mul_le {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ)
    (hμ : 0 < ProbabilityTheory.pmfExpect P f) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred fun ω ↦
      ε * ProbabilityTheory.pmfExpect P f < |f ω - ProbabilityTheory.pmfExpect P f|] :
    pmfProb P (fun ω ↦
        ε * ProbabilityTheory.pmfExpect P f < |f ω - ProbabilityTheory.pmfExpect P f|) ≤
      ProbabilityTheory.pmfVar P f / (ε ^ 2 * (ProbabilityTheory.pmfExpect P f) ^ 2) := by
  have h := pmfProb_abs_sub_exp_gt_le P f (mul_pos hε hμ); rwa [mul_pow] at h

end FiniteProbability

/-! ### Random Parity-Check ($H$-Model) and Random Generator ($G$-Model) Foundations -/

section RandomCodeFoundations

private def hModelSingletonEquiv {r n : ℕ} (x : Fin n → ZMod 2) (i₀ : Fin n) (hx₀ : x i₀ = 1) :
    {H : Matrix (Fin r) (Fin n) (ZMod 2) // H *ᵥ x = 0} ≃
      (Fin r → {i : Fin n // i ≠ i₀} → ZMod 2) where
  toFun H r' j := H.1 r' j.1
  invFun A :=
    ⟨Matrix.of fun r' i ↦
      if hi : i = i₀ then ∑ j : {j : Fin n // j ≠ i₀}, A r' j * x j.1 else A r' ⟨i, hi⟩, by
      ext r'
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [Matrix.of_apply, ↓reduceDIte, hx₀, mul_one]
      rw [sum_erase_eq_sum_subtype_ne i₀ _ (fun j ↦ A r' j * x j.1) (fun j ↦ by simp [j.2]),
        zmod_two_add_self, Pi.zero_apply]⟩
  left_inv H := by
    rcases H with ⟨H, hH⟩; ext r' i; simp only [Matrix.of_apply]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceDIte]
      have hrow : (H *ᵥ x) r' = 0 := congrFun hH r'
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        hx₀, mul_one, sum_erase_eq_sum_subtype_ne i _ (fun j ↦ H r' j.1 * x j.1) (fun _ ↦ rfl)]
        at hrow
      exact (zmod_two_eq_of_add_eq_zero hrow).symm
    · simp [hi]
  right_inv A := by ext r' j; simp [j.2]

/-- **Singleton syndrome probability ($H$-model)**: for any nonzero $x \in \mathbb{F}_2^n$, a
uniformly random $(n - k) \times n$ parity-check matrix $H$ checks $x$ with probability
$2^{-(n - k)}$. -/
theorem hModel_prob_mem_checkedBy {k n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦ x ∈ H.checkedBy] :
    pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (fun H ↦ x ∈ H.checkedBy) =
      ((2 : ℝ) ^ (n - k))⁻¹ := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hx₀ : x i₀ = 1 := (zmod_two_eq_zero_or_one (x i₀)).resolve_left hi₀
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀))
  rw [pmfProb_congr (unifMatPMF (n - k) n) (fun H ↦ Matrix.mem_checkedBy_iff),
    pmfProb_uniformMatrixPMF_of_equiv _ (hModelSingletonEquiv x i₀ hx₀)]
  simp only [Fintype.card_pi, card_subtype_ne i₀, Fintype.card_fin, ZMod.card,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (n - k) * (n - 1) + (n - k) = (n - k) * n := by
    calc (n - k) * (n - 1) + (n - k) = (n - k) * (n - 1 + 1) := by ring
      _ = (n - k) * n := by rw [Nat.sub_add_cancel hn1]
  have hpow : (2 : ℝ) ^ ((n - k) * n) = (2 : ℝ) ^ ((n - k) * (n - 1)) * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, hmul]
  rw [hpow, ← pow_mul, mul_comm (n - 1) (n - k)]; field_simp

/-- Equivalent form of `hModel_prob_mem_checkedBy` written as $2^k / 2^n$ when $k \le n$. -/
theorem hModel_prob_mem_checkedBy_eq_div {k n : ℕ} (hk : k ≤ n) {x : Fin n → ZMod 2}
    (hx : x ≠ 0)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦ x ∈ H.checkedBy] :
    pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (fun H ↦ x ∈ H.checkedBy) =
      (2 : ℝ) ^ k / (2 : ℝ) ^ n :=
  (hModel_prob_mem_checkedBy hx).trans (inv_two_pow_sub_eq_div hk)

private def hModelPairEquiv {r n : ℕ} (x y : Fin n → ZMod 2) (i₁ i₂ : Fin n)
    (hx₁ : x i₁ = 1) (hy₁ : y i₁ = 0) (hy₂ : y i₂ = 1) (hne : i₂ ≠ i₁) :
    {H : Matrix (Fin r) (Fin n) (ZMod 2) // H *ᵥ x = 0 ∧ H *ᵥ y = 0} ≃
      (Fin r → {i : Fin n // i ≠ i₁ ∧ i ≠ i₂} → ZMod 2) where
  toFun H r' j := H.1 r' j.1
  invFun A :=
    let v₂ : Fin r → ZMod 2 := fun r' ↦ ∑ j : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}, A r' j * y j.1
    let v₁ : Fin r → ZMod 2 :=
      fun r' ↦ v₂ r' * x i₂ + ∑ j : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}, A r' j * x j.1
    let H : Matrix (Fin r) (Fin n) (ZMod 2) := Matrix.of fun r' i ↦
      if h1 : i = i₁ then v₁ r' else if h2 : i = i₂ then v₂ r' else A r' ⟨i, ⟨h1, h2⟩⟩
    ⟨H, by
      have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩
      constructor
      · ext r'
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hmem2,
          sum_erase_erase_eq_sum_subtype_ne_two (i₁ := i₁) (i₂ := i₂) _
            (fun j ↦ A r' j * x j.1) (fun j ↦ by simp [H, j.2.1, j.2.2]),
          show H r' i₁ * x i₁ = v₁ r' by simp [H, hx₁],
          show H r' i₂ * x i₂ = v₂ r' * x i₂ by simp [H, hne]]
        change v₁ r' + v₁ r' = 0; exact zmod_two_add_self (v₁ r')
      · ext r'
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hmem2,
          sum_erase_erase_eq_sum_subtype_ne_two (i₁ := i₁) (i₂ := i₂) _
            (fun j ↦ A r' j * y j.1) (fun j ↦ by simp [H, j.2.1, j.2.2]),
          show H r' i₁ * y i₁ = 0 by simp [H, hy₁],
          show H r' i₂ * y i₂ = v₂ r' by simp [H, hne, hy₂], zero_add]
        exact zmod_two_add_self (v₂ r')⟩
  left_inv H := by
    rcases H with ⟨H, hHx, hHy⟩
    have hmem2 : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩
    ext r' i; simp only [Matrix.of_apply]
    have hv₂ : H r' i₂ = ∑ j : {i : Fin n // i ≠ i₁ ∧ i ≠ i₂}, H r' j.1 * y j.1 := by
      have hrow : (H *ᵥ y) r' = 0 := congrFun hHy r'
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hmem2, hy₁, mul_zero, zero_add, hy₂,
        mul_one, sum_erase_erase_eq_sum_subtype_ne_two (i₁ := i₁) (i₂ := i₂) _
          (fun j ↦ H r' j.1 * y j.1) (fun _ ↦ rfl)] at hrow
      exact zmod_two_eq_of_add_eq_zero hrow
    by_cases h1 : i = i₁
    · subst h1; simp only [↓reduceDIte]
      have hrow : (H *ᵥ x) r' = 0 := congrFun hHx r'
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ hmem2, hx₁, mul_one,
        sum_erase_erase_eq_sum_subtype_ne_two (i₁ := i) (i₂ := i₂) _
          (fun j ↦ H r' j.1 * x j.1) (fun _ ↦ rfl)] at hrow
      have hrow' : H r' i + ((∑ j : {i_1 : Fin n // i_1 ≠ i ∧ i_1 ≠ i₂},
          H r' j.1 * y j.1) * x i₂ +
          ∑ j : {i_1 : Fin n // i_1 ≠ i ∧ i_1 ≠ i₂}, H r' j.1 * x j.1) = 0 := by
        simpa [hv₂] using hrow
      exact (zmod_two_eq_of_add_eq_zero hrow').symm
    · by_cases h2 : i = i₂
      · subst h2; simp [h1, hv₂]
      · simp [h1, h2]
  right_inv A := by ext r' j; simp [j.2.1, j.2.2]

/-- **Pairwise syndrome independence ($H$-model)**: for distinct nonzero words
$x, y \in \mathbb{F}_2^n$, the events $x \in \ker(H)$ and $y \in \ker(H)$ are independent, with
joint probability $(2^{-(n - k)})^2$. -/
theorem hModel_prob_mem_checkedBy_and {k n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦
      x ∈ H.checkedBy ∧ y ∈ H.checkedBy] :
    pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy) = (((2 : ℝ) ^ (n - k))⁻¹) ^ 2 := by
  classical
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hx
  have hx₁ : x i₁ = 1 := (zmod_two_eq_zero_or_one (x i₁)).resolve_left hi₁
  let y' : Fin n → ZMod 2 := y - y i₁ • x
  have hy'₁ : y' i₁ = 0 := by simp [y', hx₁]
  have hy'_ne : y' ≠ 0 := by
    intro h0
    rcases zmod_two_eq_zero_or_one (y i₁) with hy0 | hy1
    · apply hy; ext i; have hi := congrFun h0 i
      simp only [y', hy0, zero_smul, sub_zero, Pi.zero_apply] at hi; exact hi
    · apply hxy; ext i; have hi := congrFun h0 i
      simp only [y', hy1, one_smul, Pi.zero_apply] at hi; exact (sub_eq_zero.mp hi).symm
  obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hy'_ne
  have hy'₂ : y' i₂ = 1 := (zmod_two_eq_zero_or_one (y' i₂)).resolve_left hi₂
  have hne : i₂ ≠ i₁ := fun heq ↦ by rw [heq, hy'₁] at hy'₂; exact absurd hy'₂ (by decide)
  have hiff : ∀ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
      (x ∈ H.checkedBy ∧ y ∈ H.checkedBy) ↔ (H *ᵥ x = 0 ∧ H *ᵥ y' = 0) := fun H ↦ by
    rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    · simp only [y', Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2, smul_zero, sub_self]
    · simp only [y', Matrix.mulVec_sub, Matrix.mulVec_smul, h1, smul_zero, sub_zero] at h2; exact h2
  rw [pmfProb_congr (unifMatPMF (n - k) n) hiff,
    pmfProb_uniformMatrixPMF_of_equiv _ (hModelPairEquiv x y' i₁ i₂ hx₁ hy'₁ hy'₂ hne)]
  simp only [Fintype.card_pi, card_subtype_ne_two hne, Fintype.card_fin, ZMod.card,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  have hn2 : 2 ≤ n := by
    have hlt1 : i₁.1 < n := i₁.2; have hlt2 : i₂.1 < n := i₂.2
    have hval : i₂.1 ≠ i₁.1 := fun h ↦ hne (Fin.ext h); omega
  have hmul : (n - k) * (n - 2) + 2 * (n - k) = (n - k) * n := by
    calc (n - k) * (n - 2) + 2 * (n - k) = (n - k) * (n - 2 + 2) := by ring
      _ = (n - k) * n := by rw [Nat.sub_add_cancel hn2]
  have hpow : (2 : ℝ) ^ ((n - k) * n) =
      (2 : ℝ) ^ ((n - k) * (n - 2)) * (2 : ℝ) ^ (2 * (n - k)) := by rw [← pow_add, hmul]
  rw [hpow, ← pow_mul, mul_comm (n - 2) (n - k), mul_comm 2 (n - k), pow_mul (2 : ℝ) (n - k) 2]
  field_simp

private lemma weightDistribution_checkedBy_eq_sum_hammingSphere {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) (j : ℕ) [DecidablePred (· ∈ H.checkedBy)] :
    ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ) =
      ∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
        if x ∈ H.checkedBy then (1 : ℝ) else 0 := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), Finset.card_filter, Nat.cast_sum]
  have hfilt : (Set.toFinite (H.checkedBy : Set (Fin n → ZMod 2))).toFinset =
      Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x ∈ H.checkedBy) := by ext x; simp
  have hsphere : Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ hammingNorm x = j) =
      TauCeti.hammingSphere (0 : Fin n → ZMod 2) j := by
    ext x; simp [TauCeti.mem_hammingSphere, hammingDist_zero_left]
  rw [hfilt, Finset.sum_filter, ← hsphere, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ H.checkedBy <;> by_cases hw : hammingNorm x = j <;> simp [hx, hw]

private lemma pmfExpect_indicator_eq_pmfProb {Ω : Type*} [Fintype Ω] (P : PMF Ω) (p : Ω → Prop)
    [DecidablePred p] :
    ProbabilityTheory.pmfExpect P (fun ω ↦ if p ω then (1 : ℝ) else 0) = pmfProb P p := by
  rw [ProbabilityTheory.pmfExpect_apply, pmfProb_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring

/-- **Expected weight distribution ($H$-model)**: for $k \le n$ and $j \ge 1$, the expected
number of weight-$j$ codewords in $\ker(H)$ for uniform $H \in \mathbb{F}_2^{(n-k) \times n}$ is
$2^{k - n} \binom{n}{j}$. -/
theorem hModel_expected_weightDistribution {k n j : ℕ} (hk : k ≤ n) (hj : 1 ≤ j) :
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) =
      (2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose j : ℝ) := by
  classical
  simp_rw [weightDistribution_checkedBy_eq_sum_hammingSphere, ProbabilityTheory.pmfExpect_apply,
    Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
      (∑ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
        (unifMatPMF (n - k) n H).toReal * if x ∈ H.checkedBy then (1 : ℝ) else 0) =
      (2 : ℝ) ^ k / (2 : ℝ) ^ n := by
    intro x hx; rw [← ProbabilityTheory.pmfExpect_apply, pmfExpect_indicator_eq_pmfProb]
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have hw := TauCeti.mem_hammingSphere.mp hx; rw [h0, hammingDist_self] at hw; omega
    exact hModel_prob_mem_checkedBy_eq_div hk hx0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def]
  simp only [Fintype.card_fin, ZMod.card, Nat.add_one_sub_one, one_pow, mul_one, nsmul_eq_mul]; ring

private def gModelVecMulEquiv {k n : ℕ} (m : Fin k → ZMod 2) (v : Fin n → ZMod 2)
    (r₀ : Fin k) (hm₀ : m r₀ = 1) :
    {G : Matrix (Fin k) (Fin n) (ZMod 2) // m ᵥ* G = v} ≃
      ({r : Fin k // r ≠ r₀} → Fin n → ZMod 2) where
  toFun G r j := G.1 r.1 j
  invFun A :=
    ⟨Matrix.of fun r j ↦
      if hr : r = r₀ then v j + ∑ s : {s : Fin k // s ≠ r₀}, m s.1 * A s j else A ⟨r, hr⟩ j, by
      ext j
      rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp only [Matrix.of_apply, ↓reduceDIte, hm₀, one_mul]
      rw [sum_erase_eq_sum_subtype_ne r₀ _ (fun s ↦ m s.1 * A s j) (fun s ↦ by simp [s.2]),
        add_assoc, zmod_two_add_self, add_zero]⟩
  left_inv G := by
    rcases G with ⟨G, hG⟩; ext r j; simp only [Matrix.of_apply]
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceDIte]
      have hcol : (m ᵥ* G) j = v j := congrFun hG j
      rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        hm₀, one_mul, sum_erase_eq_sum_subtype_ne r _ (fun s ↦ m s.1 * G s.1 j) (fun _ ↦ rfl)]
        at hcol
      exact (zmod_two_add_eq_iff.mp hcol).symm
    · simp [hr]
  right_inv A := by ext s j; simp [s.2]

/-- **Uniformity of nonzero encodings ($G$-model)**: for any nonzero message
$m \in \mathbb{F}_2^k$ and any word $v \in \mathbb{F}_2^n$, a uniformly random generator matrix
$G \in \mathbb{F}_2^{k \times n}$ satisfies $m G = v$ with probability $2^{-n}$. -/
theorem gModel_prob_vecMul_eq {k n : ℕ} {m : Fin k → ZMod 2} (hm : m ≠ 0) (v : Fin n → ZMod 2) :
    pmfProb (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2)) (fun G ↦ m ᵥ* G = v) =
      ((2 : ℝ) ^ n)⁻¹ := by
  classical
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hm
  have hm₀ : m r₀ = 1 := (zmod_two_eq_zero_or_one (m r₀)).resolve_left hr₀
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ r₀))
  rw [pmfProb_uniformMatrixPMF_of_equiv _ (gModelVecMulEquiv m v r₀ hm₀)]
  simp only [Fintype.card_pi, card_subtype_ne r₀, Fintype.card_fin, ZMod.card,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (k - 1) * n + n = k * n := by
    calc (k - 1) * n + n = (k - 1 + 1) * n := by ring
      _ = k * n := by rw [Nat.sub_add_cancel hk1]
  have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ ((k - 1) * n) * (2 : ℝ) ^ n := by rw [← pow_add, hmul]
  rw [hpow, ← pow_mul, mul_comm n (k - 1)]; field_simp

private lemma hammingBallVolume_pred_le_rpow_qaryEntropyBase {n d : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hd_half : (d : ℝ) / n ≤ 1 / 2) :
    (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hsub_le : ((d - 1 : ℕ) : ℝ) / n ≤ (d : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) hn0.le
  have hhalf : (1 / 2 : ℝ) = 1 - 1 / (2 : ℝ) := by norm_num
  have hball := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn
    (hsub_le.trans (hd_half.trans_eq hhalf))
  have hent := (Real.qaryEntropyBase_strictMonoOn (by decide)).monotoneOn
    ⟨by positivity, hsub_le.trans (hd_half.trans_eq hhalf)⟩
    ⟨by positivity, hd_half.trans_eq hhalf⟩ hsub_le
  exact hball.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hent hn0.le))

private lemma two_pow_entropy_sub_eq_rpow {k n d : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : (k : ℝ) / n = 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) * ((2 : ℝ) ^ n)⁻¹) =
      (2 : ℝ) ^ (-η * n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hk_eq : (k : ℝ) = (1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η) * n :=
    (div_eq_iff hn0.ne').mp hη
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
  congr 1; linarith

/-- **Expected weight-shell Gilbert–Varshamov bound ($H$-model)**: for $k \le n$, $1 \le n$,
$1 \le d \le n$, and rate $k / n = 1 - h_2(d / n) - \eta$, the expected number of weight-$d$
codewords satisfies $\mathbf{E}_H[A_d(\ker H)] \le 2^{-\eta n}$ (and $\le 1$ when
$0 \le \eta$). -/
theorem hModel_expected_weightDistribution_le_one_of_gv {k n d : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {η : ℝ}
    (hη : (k : ℝ) / n = 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η) :
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)) ≤
      (2 : ℝ) ^ (-η * n) ∧
      (0 ≤ η →
        ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
          (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)) ≤ 1) := by
  have hsphere := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hn hdn
  rw [TauCeti.hammingSphereVolume_def] at hsphere
  simp only [Nat.add_one_sub_one, one_pow, mul_one, Nat.cast_ofNat] at hsphere
  have hle : ProbabilityTheory.pmfExpect (unifMatPMF (n - k) n)
      (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution d : ℝ)) ≤
      (2 : ℝ) ^ (-η * n) := by
    rw [hModel_expected_weightDistribution hk hd1]
    calc (2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose d : ℝ)
        ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ n * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hsphere (by positivity)
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) *
            ((2 : ℝ) ^ n)⁻¹) := by ring
      _ = (2 : ℝ) ^ (-η * n) := two_pow_entropy_sub_eq_rpow hn hη
  refine ⟨hle, fun hη0 ↦ hle.trans ?_⟩
  have hexp : -η * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη0)
    (Nat.cast_nonneg n)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_zero 2)

/-- **Gilbert–Varshamov random code minimum-distance bound ($H$-model)**: for $k \le n$,
$n \ge 1$, $d / n \le 1 / 2$, and $k / n = 1 - h_2(d / n) - \eta$, a uniformly random
$(n - k) \times n$ parity-check matrix $H$ defines a code $\ker(H)$ with all nonzero codewords
of Hamming weight at least $d$ with probability at least $1 - 2^{-\eta n}$. -/
theorem hModel_gilbert_varshamov {k n d : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (hd : (d : ℝ) / n ≤ 1 / 2) {η : ℝ}
    (hη : (k : ℝ) / n = 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦
      ∀ c ∈ H.checkedBy, c ≠ 0 → d ≤ hammingNorm c] :
    1 - (2 : ℝ) ^ (-η * n) ≤
      pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ∀ c ∈ H.checkedBy, c ≠ 0 → d ≤ hammingNorm c) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [pmfProb_congr (unifMatPMF (n - k) n) (q := fun _ ↦ True) (fun _ ↦ by simp),
      pmfProb_const_true]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-η * (n : ℝ))]
  · let B : Finset (Fin n → ZMod 2) := (TauCeti.hammingBall (0 : Fin n → ZMod 2) (d - 1)).erase 0
    have hcomp : ∀ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
        (¬ ∀ c ∈ H.checkedBy, c ≠ 0 → d ≤ hammingNorm c) ↔ ∃ x ∈ B, x ∈ H.checkedBy := fun H ↦ by
      refine ⟨fun hnot ↦ ?_, fun ⟨x, hx, hxc⟩ hall ↦ ?_⟩
      · push Not at hnot; obtain ⟨c, hc, hc0, hlt⟩ := hnot
        refine ⟨c, Finset.mem_erase.mpr ⟨hc0, TauCeti.mem_hammingBall.mpr ?_⟩, hc⟩
        rw [hammingDist_zero_left]; omega
      · have hle := TauCeti.mem_hammingBall.mp (Finset.mem_erase.mp hx).2
        rw [hammingDist_zero_left] at hle
        have hge := hall x hxc (Finset.mem_erase.mp hx).1; omega
    have hbad : pmfProb (unifMatPMF (n - k) n)
        (fun H ↦ ¬ ∀ c ∈ H.checkedBy, c ≠ 0 → d ≤ hammingNorm c) ≤ (2 : ℝ) ^ (-η * n) := by
      rw [pmfProb_congr (unifMatPMF (n - k) n) hcomp]
      have hunion := pmfProb_exists_le_sum (unifMatPMF (n - k) n) B (fun x H ↦ x ∈ H.checkedBy)
      have hsum : ∑ x ∈ B, pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy) =
          (B.card : ℝ) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ n)⁻¹) := by
        rw [Finset.sum_congr rfl fun x hx ↦
          hModel_prob_mem_checkedBy_eq_div hk (Finset.mem_erase.mp hx).1, Finset.sum_const,
          nsmul_eq_mul, div_eq_mul_inv]
      have hcard_le : (B.card : ℝ) ≤ (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) := by
        have hsub : B.card ≤ (TauCeti.hammingBall (0 : Fin n → ZMod 2) (d - 1)).card :=
          Finset.card_erase_le
        rw [TauCeti.card_hammingBall, Fintype.card_fin, ZMod.card] at hsub
        exact_mod_cast hsub
      calc pmfProb (unifMatPMF (n - k) n) (fun H ↦ ∃ x ∈ B, x ∈ H.checkedBy)
          ≤ (B.card : ℝ) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ n)⁻¹) := hunion.trans_eq hsum
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) *
              ((2 : ℝ) ^ k * ((2 : ℝ) ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_right
              (hcard_le.trans (hammingBallVolume_pred_le_rpow_qaryEntropyBase hn hd1 hd))
              (by positivity)
        _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) *
              ((2 : ℝ) ^ n)⁻¹) := by ring
        _ = (2 : ℝ) ^ (-η * n) := two_pow_entropy_sub_eq_rpow hn hη
    have hcompl := one_sub_pmfProb (unifMatPMF (n - k) n)
      (fun H ↦ ∀ c ∈ H.checkedBy, c ≠ 0 → d ≤ hammingNorm c)
    linarith

/-- Minimum-distance formulation of `hModel_gilbert_varshamov` when $1 \le k$, ensuring
$\dim \ker(H) \ge k \ge 1$ so $\ker(H)$ is nontrivial for every parity-check matrix $H$. -/
theorem hModel_gilbert_varshamov_hammingMinDist {k n d : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hn : 1 ≤ n) (hd : (d : ℝ) / n ≤ 1 / 2) {η : ℝ}
    (hη : (k : ℝ) / n = 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦
      d ≤ Set.hammingMinDist (H.checkedBy : Set (Fin n → ZMod 2))] :
    1 - (2 : ℝ) ^ (-η * n) ≤
      pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ d ≤ Set.hammingMinDist (H.checkedBy : Set (Fin n → ZMod 2))) := by
  classical
  refine (hModel_gilbert_varshamov hk hn hd hη).trans (pmfProb_mono _ fun H hH ↦ ?_)
  have hdim := Matrix.finrank_checkedBy H
  have hrank : H.rank ≤ n - k := by simpa using Matrix.rank_le_card_height H
  rw [Fintype.card_fin] at hdim
  have hpos : 0 < Module.finrank (ZMod 2) H.checkedBy := by omega
  have hbot : H.checkedBy ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  have hadd : H.checkedBy.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := H.checkedBy.toAddSubgroup) hadd).mpr hH

/-- **Gilbert–Varshamov random code minimum-distance bound ($G$-model)**: for $d / n \le 1 / 2$
and $k / n = 1 - h_2(d / n) - \eta$, a uniformly random $k \times n$ generator matrix $G$ maps
every nonzero message $m \in \mathbb{F}_2^k$ to a codeword $m G$ of weight at least $d$ with
probability at least $1 - 2^{-\eta n}$. -/
theorem gModel_gilbert_varshamov {k n d : ℕ} (hd : (d : ℝ) / n ≤ 1 / 2) {η : ℝ}
    (hη : (k : ℝ) / n = 1 - Real.qaryEntropyBase 2 ((d : ℝ) / n) - η) :
    1 - (2 : ℝ) ^ (-η * n) ≤
      pmfProb (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ ∀ m : Fin k → ZMod 2, m ≠ 0 → d ≤ hammingNorm (m ᵥ* G)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, sub_self]; exact pmfProb_nonneg _ _
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rw [pmfProb_congr (unifMatPMF k n) (q := fun _ ↦ True) (fun _ ↦ by simp), pmfProb_const_true]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-η * (n : ℝ))]
  · let M : Finset (Fin k → ZMod 2) := Finset.univ.erase 0
    let B : Finset (Fin n → ZMod 2) := TauCeti.hammingBall (0 : Fin n → ZMod 2) (d - 1)
    have hcomp : ∀ G : Matrix (Fin k) (Fin n) (ZMod 2),
        (¬ ∀ m : Fin k → ZMod 2, m ≠ 0 → d ≤ hammingNorm (m ᵥ* G)) ↔
          ∃ m ∈ M, m ᵥ* G ∈ B := fun G ↦ by
      refine ⟨fun hnot ↦ ?_, fun ⟨m, hm, hmb⟩ hall ↦ ?_⟩
      · push Not at hnot; obtain ⟨m, hm0, hlt⟩ := hnot
        refine ⟨m, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩, TauCeti.mem_hammingBall.mpr ?_⟩
        rw [hammingDist_zero_left]; omega
      · have hle := TauCeti.mem_hammingBall.mp hmb; rw [hammingDist_zero_left] at hle
        have hge := hall m (Finset.mem_erase.mp hm).1; omega
    have hsingle : ∀ m ∈ M, pmfProb (unifMatPMF k n) (fun G ↦ m ᵥ* G ∈ B) ≤
        (TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := fun m hm ↦ by
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
      rw [pmfProb_congr (unifMatPMF k n) (q := fun G ↦ ∃ v ∈ B, m ᵥ* G = v)
        (fun G ↦ ⟨fun h ↦ ⟨m ᵥ* G, h, rfl⟩, fun ⟨v, hv, heq⟩ ↦ heq ▸ hv⟩)]
      refine (pmfProb_exists_le_sum (unifMatPMF k n) B (fun v G ↦ m ᵥ* G = v)).trans_eq ?_
      rw [Finset.sum_congr rfl fun v _ ↦ gModel_prob_vecMul_eq hm0 v,
        Finset.sum_const, nsmul_eq_mul]
      dsimp only [B]; rw [TauCeti.card_hammingBall, Fintype.card_fin, ZMod.card]
    have hbad : pmfProb (unifMatPMF k n)
        (fun G ↦ ¬ ∀ m : Fin k → ZMod 2, m ≠ 0 → d ≤ hammingNorm (m ᵥ* G)) ≤
          (2 : ℝ) ^ (-η * n) := by
      rw [pmfProb_congr (unifMatPMF k n) hcomp]
      have hunion := pmfProb_exists_le_sum (unifMatPMF k n) M (fun m G ↦ m ᵥ* G ∈ B)
      have hsum : ∑ m ∈ M, pmfProb (unifMatPMF k n) (fun G ↦ m ᵥ* G ∈ B) ≤
          (M.card : ℝ) * ((TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) * ((2 : ℝ) ^ n)⁻¹) :=
        (Finset.sum_le_sum hsingle).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hM_le : (M.card : ℝ) ≤ (2 : ℝ) ^ k := by
        have hsub : M.card ≤ (Finset.univ : Finset (Fin k → ZMod 2)).card := Finset.card_erase_le
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsub
        exact_mod_cast hsub
      calc pmfProb (unifMatPMF k n) (fun G ↦ ∃ m ∈ M, m ᵥ* G ∈ B)
          ≤ (M.card : ℝ) * ((TauCeti.hammingBallVolume 2 n (d - 1) : ℝ) * ((2 : ℝ) ^ n)⁻¹) :=
            hunion.trans hsum
        _ ≤ (2 : ℝ) ^ k *
              ((2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ((d : ℝ) / n)) * ((2 : ℝ) ^ n)⁻¹) :=
            mul_le_mul hM_le (mul_le_mul_of_nonneg_right
              (hammingBallVolume_pred_le_rpow_qaryEntropyBase hn hd1 hd) (by positivity))
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (-η * n) := two_pow_entropy_sub_eq_rpow hn hη
    have hcompl := one_sub_pmfProb (unifMatPMF k n)
      (fun G ↦ ∀ m : Fin k → ZMod 2, m ≠ 0 → d ≤ hammingNorm (m ᵥ* G))
    linarith

private lemma pmfExpect_weightDistribution_mul_weightDistribution {k n i j : ℕ}
    [∀ x y : Fin n → ZMod 2, DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦
      x ∈ H.checkedBy ∧ y ∈ H.checkedBy] :
    ProbabilityTheory.pmfExpect (unifMatPMF (n - k) n)
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution i : ℝ) *
          ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) =
      ∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) i,
        ∑ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
          pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy) := by
  classical
  simp_rw [weightDistribution_checkedBy_eq_sum_hammingSphere, ProbabilityTheory.pmfExpect_apply]
  have hpoint : ∀ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
      (unifMatPMF (n - k) n H).toReal *
          ((∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) i,
              if x ∈ H.checkedBy then (1 : ℝ) else 0) *
            (∑ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
              if y ∈ H.checkedBy then (1 : ℝ) else 0)) =
        ∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) i,
          ∑ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
            (unifMatPMF (n - k) n H).toReal *
              if x ∈ H.checkedBy ∧ y ∈ H.checkedBy then (1 : ℝ) else 0 := fun H ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hx : x ∈ H.checkedBy <;> by_cases hy : y ∈ H.checkedBy <;> simp [hx, hy]
  simp_rw [hpoint]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [← ProbabilityTheory.pmfExpect_apply, pmfExpect_indicator_eq_pmfProb]

/-- **Vanishing weight-shell cross-covariance ($H$-model)**: for $k \le n$ and distinct positive
weights $i \ne j$ ($i, j \ge 1$), the weight-distribution counts $A_i(\ker H)$ and
$A_j(\ker H)$ have zero covariance. -/
theorem hModel_cov_weightDistribution_eq_zero {k n i j : ℕ} (hk : k ≤ n) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hij : i ≠ j) :
    pmfCov (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution i : ℝ))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) = 0 := by
  classical
  rw [pmfCov_eq_exp_mul_sub_mul, pmfExpect_weightDistribution_mul_weightDistribution,
    hModel_expected_weightDistribution hk hi, hModel_expected_weightDistribution hk hj]
  have hterm : ∀ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) i,
      ∀ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
        pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy) =
          (((2 : ℝ) ^ (n - k))⁻¹) ^ 2 := by
    intro x hx y hy
    have hwx := TauCeti.mem_hammingSphere.mp hx; have hwy := TauCeti.mem_hammingSphere.mp hy
    rw [hammingDist_zero_left] at hwx hwy
    exact hModel_prob_mem_checkedBy_and (fun h0 ↦ by rw [h0, hammingNorm_zero] at hwx; omega)
      (fun h0 ↦ by rw [h0, hammingNorm_zero] at hwy; omega)
      (fun heq ↦ hij (hwx.symm.trans ((congrArg hammingNorm heq).trans hwy)))
  have hsum :
      (∑ x ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) i,
        ∑ y ∈ TauCeti.hammingSphere (0 : Fin n → ZMod 2) j,
          pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy)) =
      (n.choose i : ℝ) * (n.choose j : ℝ) * (((2 : ℝ) ^ (n - k))⁻¹) ^ 2 := by
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl (hterm x hx)]
    simp only [Finset.sum_const, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def,
      Fintype.card_fin, ZMod.card, Nat.add_one_sub_one, one_pow, mul_one, nsmul_eq_mul]; ring
  rw [hsum, ← inv_two_pow_sub_eq_div hk]; ring

/-- **Weight-shell variance bound ($H$-model)**: for $k \le n$ and $j \ge 1$, the variance of the
weight-$j$ codeword count $A_j(\ker H)$ is bounded above by its expectation. -/
theorem hModel_var_weightDistribution_le {k n j : ℕ} (hk : k ≤ n) (hj : 1 ≤ j) :
    ProbabilityTheory.pmfVar (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) ≤
      ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) := by
  classical
  set S := TauCeti.hammingSphere (0 : Fin n → ZMod 2) j; set p : ℝ := ((2 : ℝ) ^ (n - k))⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsq : ProbabilityTheory.pmfExpect (unifMatPMF (n - k) n)
      (fun H ↦ (((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) ^ 2) =
      (S.card : ℝ) * p + (S.card : ℝ) * ((S.card : ℝ) - 1) * p ^ 2 := by
    simp_rw [sq]; rw [pmfExpect_weightDistribution_mul_weightDistribution]
    have hinner : ∀ x ∈ S,
        (∑ y ∈ S, pmfProb (unifMatPMF (n - k) n)
          (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy)) = p + ((S.card : ℝ) - 1) * p ^ 2 := by
      intro x hx; rw [← Finset.add_sum_erase S _ hx]
      have hwx := TauCeti.mem_hammingSphere.mp hx; rw [hammingDist_zero_left] at hwx
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwx; omega
      have hdiag : pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ x ∈ H.checkedBy) =
          p := by
        rw [pmfProb_congr (unifMatPMF (n - k) n) (fun _ ↦ and_self_iff)]
        exact hModel_prob_mem_checkedBy hx0
      have hoff : ∑ y ∈ S.erase x,
          pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy) =
          ((S.card : ℝ) - 1) * p ^ 2 := by
        have hconst : ∀ y ∈ S.erase x,
            pmfProb (unifMatPMF (n - k) n) (fun H ↦ x ∈ H.checkedBy ∧ y ∈ H.checkedBy) =
              p ^ 2 := fun y hy ↦ by
          have hwy := TauCeti.mem_hammingSphere.mp (Finset.mem_of_mem_erase hy)
          rw [hammingDist_zero_left] at hwy
          exact hModel_prob_mem_checkedBy_and hx0
            (fun h0 ↦ by rw [h0, hammingNorm_zero] at hwy; omega)
            (Finset.ne_of_mem_erase hy).symm
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hx,
          Nat.cast_sub (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x, hx⟩)), Nat.cast_one]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring
  have hexp : ProbabilityTheory.pmfExpect (unifMatPMF (n - k) n)
      (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) =
      (S.card : ℝ) * p := by
    rw [hModel_expected_weightDistribution hk hj, ← inv_two_pow_sub_eq_div hk]
    dsimp only [S, p]; rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
    simp only [Fintype.card_fin, ZMod.card, Nat.add_one_sub_one, one_pow, mul_one]; ring
  rw [pmfVar_eq_exp_sq_sub_sq_exp, hsq, hexp]
  have hvar_eq : (S.card : ℝ) * p + (S.card : ℝ) * ((S.card : ℝ) - 1) * p ^ 2 -
      ((S.card : ℝ) * p) ^ 2 = ((S.card : ℝ) * p) * (1 - p) := by ring
  rw [hvar_eq]; exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hp0) (by linarith)

end RandomCodeFoundations

/-! ### Average Squared $\ell_2$ Distance, Chebyshev Concentration, and Asymptotic Threshold -/

section AverageL2AndChebyshev

/-- Squared $\ell_2$-distance functional $H \mapsto 2^{-k}(W_{\ker(H)}(\delta^2) - 1)$ on
parity-check matrices $H \in \mathbb{F}_2^{(n-k) \times n}$. -/
noncomputable def hModelL2Fun (n k : ℕ) (δ : ℝ) (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * (Polynomial.eval (δ ^ 2)
    ((H.checkedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1)

/-- Definitional unfolding of `hModelL2Fun`. -/
lemma hModelL2Fun_def (n k : ℕ) (δ : ℝ) (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) :
    hModelL2Fun n k δ H = ((2 : ℝ) ^ k)⁻¹ * (Polynomial.eval (δ ^ 2)
      ((H.checkedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) := by
  unfold hModelL2Fun; rfl

@[simp, grind =]
lemma hModelL2Fun_apply (n k : ℕ) (δ : ℝ) (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) :
    hModelL2Fun n k δ H = ((2 : ℝ) ^ k)⁻¹ * (Polynomial.eval (δ ^ 2)
      ((H.checkedBy : Set (Fin n → ZMod 2)).weightPolynomial.map (Int.castRingHom ℝ)) - 1) := by
  unfold hModelL2Fun; rfl

/-- Expansion of `hModelL2Fun n k δ H` over positive weights $1 \le j \le n$. -/
lemma hModelL2Fun_eq_sum_Icc (n k : ℕ) (δ : ℝ) (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) :
    hModelL2Fun n k δ H = ((2 : ℝ) ^ k)⁻¹ * ∑ j ∈ Finset.Icc 1 n,
      ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ) * (δ ^ 2) ^ j := by
  rw [hModelL2Fun_apply, eval_weightPolynomial_eq_sum_range,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have h0 : (H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero H.checkedBy.zero_mem
  rw [h0, ico_one_succ_eq_Icc]; simp only [Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]

/-- Connection between `hModelL2Fun` and the actual squared $\ell_2$ output distance when `G` is a
full-rank $k \times n$ generator matrix for `H.checkedBy` (`G.rank = k`). -/
theorem hModelL2Fun_eq_l2NormSq {k n : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hG : H.checkedBy.IsGeneratorMatrix G)
    (hr : G.rank = k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ : δ = 1 - 2 * q) :
    hModelL2Fun n k δ H = l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
      (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) := by
  have hcode : (G.generatedBy : Set (Fin n → ZMod 2)) = (H.checkedBy : Set (Fin n → ZMod 2)) :=
    congrArg SetLike.coe (TauCeti.LinearCode.isGeneratorMatrix_def H.checkedBy G |>.mp hG)
  have hδ'0 : 0 ≤ |δ| := abs_nonneg δ
  have hδ'1 : |δ| ≤ 1 := by rw [hδ, abs_le]; constructor <;> linarith
  have hiid_norm := (l2_iid_of_rank_eq G hr hδ'0 hδ'1).2
  have h1 := l2_eq_of_abs_bias_eq G (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)
    (δ := |δ|) (fun _ ↦ by rw [hδ])
  have h2 := l2_eq_of_abs_bias_eq G (fun _ ↦ (1 - |δ|) / 2)
    (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    (δ := |δ|) (fun _ ↦ by rw [show 1 - 2 * ((1 - |δ|) / 2) = |δ| by ring, abs_of_nonneg hδ'0])
  have hnorm_eq :
      l2Norm ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) = Real.sqrt (hModelL2Fun n k δ H) := by
    rw [iidBernoulliPMF_def, h1, ← h2, ← iidBernoulliPMF_def, hiid_norm, hcode, sq_abs,
      ← hModelL2Fun_apply]
  have hsq := congrArg (· ^ 2) hnorm_eq
  have hnonneg : 0 ≤ hModelL2Fun n k δ H := by
    rw [hModelL2Fun_apply]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_eval_weightPolynomial H.checkedBy.zero_mem (sq_nonneg _)))
  rw [l2Norm_sq, Real.sq_sqrt hnonneg] at hsq; exact hsq.symm

/-- Relative Chebyshev concentration upper-bound expression
$\frac{2^{n - k}((1 + \delta^4)^n - 1)}{\varepsilon^2 ((1 + \delta^2)^n - 1)^2}$. -/
noncomputable def chebyshevRelBound (n k : ℕ) (δ ε : ℝ) : ℝ :=
  (2 : ℝ) ^ n / (2 : ℝ) ^ k * ((1 + δ ^ 4) ^ n - 1) / (ε ^ 2 * ((1 + δ ^ 2) ^ n - 1) ^ 2)

/-- Definitional unfolding of `chebyshevRelBound`. -/
lemma chebyshevRelBound_def (n k : ℕ) (δ ε : ℝ) :
    chebyshevRelBound n k δ ε =
      (2 : ℝ) ^ n / (2 : ℝ) ^ k * ((1 + δ ^ 4) ^ n - 1) / (ε ^ 2 * ((1 + δ ^ 2) ^ n - 1) ^ 2) := by
  unfold chebyshevRelBound; rfl

@[simp, grind =]
lemma chebyshevRelBound_apply (n k : ℕ) (δ ε : ℝ) :
    chebyshevRelBound n k δ ε =
      (2 : ℝ) ^ n / (2 : ℝ) ^ k * ((1 + δ ^ 4) ^ n - 1) / (ε ^ 2 * ((1 + δ ^ 2) ^ n - 1) ^ 2) := by
  unfold chebyshevRelBound; rfl

private lemma sum_Icc_choose_mul_pow (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * x ^ j) = (1 + x) ^ n - 1 := by
  have hbinom : (1 + x) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * x ^ j := by
    rw [add_comm 1 x, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [hbinom, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), ico_one_succ_eq_Icc]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_left]

/-- **Expected squared $\ell_2$ distance ($H$-model)**: for $k \le n$ and any
$\delta \in \mathbb{R}$, $\mathbf{E}_H[\mathrm{hModelL2Fun}(n, k, \delta, H)] =
2^{-n}((1 + \delta^2)^n - 1)$. -/
theorem hModel_expected_l2 {k n : ℕ} (hk : k ≤ n) (δ : ℝ) :
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (hModelL2Fun n k δ) = ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1) := by
  rw [ProbabilityTheory.pmfExpect_apply]
  simp_rw [hModelL2Fun_eq_sum_Icc, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (∑ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
        (unifMatPMF (n - k) n H).toReal * (((2 : ℝ) ^ k)⁻¹ *
          (((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ) * (δ ^ 2) ^ j))) =
      ((2 : ℝ) ^ n)⁻¹ * ((n.choose j : ℝ) * (δ ^ 2) ^ j) := by
    intro j hj
    have hmul : ∀ H : Matrix (Fin (n - k)) (Fin n) (ZMod 2),
        (unifMatPMF (n - k) n H).toReal * (((2 : ℝ) ^ k)⁻¹ *
          (((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ) * (δ ^ 2) ^ j)) =
          ((unifMatPMF (n - k) n H).toReal *
            ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) *
            (((2 : ℝ) ^ k)⁻¹ * (δ ^ 2) ^ j) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.sum_mul, ← ProbabilityTheory.pmfExpect_apply,
      hModel_expected_weightDistribution hk (Finset.mem_Icc.mp hj).1]; field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_choose_mul_pow]

/-- **Exact variance decomposition of `hModelL2Fun` ($H$-model)**: because distinct weight-shell
counts are uncorrelated, $\mathrm{Var}_H(\mathrm{hModelL2Fun}(n, k, \delta, H)) =
2^{-2k} \sum_{j = 1}^n \delta^{4j} \mathrm{Var}_H(A_j(\ker H))$. -/
theorem hModel_var_l2_eq {k n : ℕ} (hk : k ≤ n) (δ : ℝ) :
    ProbabilityTheory.pmfVar (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (hModelL2Fun n k δ) =
      (((2 : ℝ) ^ k)⁻¹) ^ 2 *
        ∑ j ∈ Finset.Icc 1 n, (δ ^ 4) ^ j *
          ProbabilityTheory.pmfVar (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
            (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)) := by
  have hfun : hModelL2Fun n k δ =
      fun H ↦ ((2 : ℝ) ^ k)⁻¹ * ∑ j ∈ Finset.Icc 1 n,
        (δ ^ 2) ^ j * ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ) := by
    ext H; rw [hModelL2Fun_eq_sum_Icc]
    exact congrArg (((2 : ℝ) ^ k)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hfun, pmfVar_const_mul]; congr 1
  rw [pmfVar_sum_eq_sum_of_cov_eq_zero]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pmfVar_const_mul]; congr 1; rw [← pow_mul, ← pow_mul]; ring_nf
  · intro i hi j hj hij
    rw [pmfCov_const_mul_left, pmfCov_const_mul_right,
      hModel_cov_weightDistribution_eq_zero hk (Finset.mem_Icc.mp hi).1
        (Finset.mem_Icc.mp hj).1 hij, mul_zero, mul_zero]

/-- **Variance upper bound for squared $\ell_2$ distance ($H$-model)**: for $k \le n$ and any
$\delta \in \mathbb{R}$,
$\mathrm{Var}_H(\mathrm{hModelL2Fun}(n, k, \delta, H)) \le 2^{-(n + k)}((1 + \delta^4)^n - 1)$. -/
theorem hModel_var_l2_le {k n : ℕ} (hk : k ≤ n) (δ : ℝ) :
    ProbabilityTheory.pmfVar (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (hModelL2Fun n k δ) ≤ ((2 : ℝ) ^ (n + k))⁻¹ * ((1 + δ ^ 4) ^ n - 1) := by
  rw [hModel_var_l2_eq hk δ]
  have hsum_le :
      (∑ j ∈ Finset.Icc 1 n, (δ ^ 4) ^ j *
        ProbabilityTheory.pmfVar (unifMatPMF (n - k) n)
          (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ))) ≤
      (2 : ℝ) ^ k / (2 : ℝ) ^ n * ((1 + δ ^ 4) ^ n - 1) := by
    calc (∑ j ∈ Finset.Icc 1 n, (δ ^ 4) ^ j *
            ProbabilityTheory.pmfVar (unifMatPMF (n - k) n)
              (fun H ↦ ((H.checkedBy : Set (Fin n → ZMod 2)).weightDistribution j : ℝ)))
        ≤ ∑ j ∈ Finset.Icc 1 n,
            (δ ^ 4) ^ j * ((2 : ℝ) ^ k / (2 : ℝ) ^ n * (n.choose j : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            ((hModel_var_weightDistribution_le hk (Finset.mem_Icc.mp hj).1).trans_eq
              (hModel_expected_weightDistribution hk (Finset.mem_Icc.mp hj).1))
            (pow_nonneg (by positivity) j)
      _ = (2 : ℝ) ^ k / (2 : ℝ) ^ n * ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (δ ^ 4) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (2 : ℝ) ^ k / (2 : ℝ) ^ n * ((1 + δ ^ 4) ^ n - 1) := by rw [sum_Icc_choose_mul_pow]
  refine (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq ?_; rw [pow_add]; field_simp

/-- **Chebyshev relative concentration bound ($H$-model)**: for $k \le n$, $n \ge 1$,
$\delta \ne 0$, and $\varepsilon > 0$, the relative deviation probability
$\mathbf{P}_H[|Z - \mathbf{E}[Z]| > \varepsilon \mathbf{E}[Z]]$ is at most
`chebyshevRelBound n k δ ε`. -/
theorem hModel_chebyshev_rel_bound {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ : δ ≠ 0) (hε : 0 < ε)
    [DecidablePred fun H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) ↦
      ε * ProbabilityTheory.pmfExpect
          (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (hModelL2Fun n k δ) <
        |hModelL2Fun n k δ H -
          ProbabilityTheory.pmfExpect
            (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (hModelL2Fun n k δ)|] :
    pmfProb (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2))
        (fun H ↦ ε * ProbabilityTheory.pmfExpect
            (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (hModelL2Fun n k δ) <
          |hModelL2Fun n k δ H -
            ProbabilityTheory.pmfExpect
              (ProbabilityTheory.uniformMatrixPMF (n - k) n (ZMod 2)) (hModelL2Fun n k δ)|) ≤
      chebyshevRelBound n k δ ε := by
  have hexp := hModel_expected_l2 hk δ
  have hsub_pos : 0 < (1 + δ ^ 2) ^ n - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith [sq_pos_of_ne_zero hδ]) (by omega))
  have hμ_pos : 0 < ProbabilityTheory.pmfExpect (unifMatPMF (n - k) n) (hModelL2Fun n k δ) := by
    rw [hexp]; positivity
  have hden_pos : 0 < ε ^ 2 * (ProbabilityTheory.pmfExpect
      (unifMatPMF (n - k) n) (hModelL2Fun n k δ)) ^ 2 := by positivity
  refine (pmfProb_abs_sub_exp_gt_mul_le (unifMatPMF (n - k) n)
    (hModelL2Fun n k δ) hμ_pos hε).trans
    ((div_le_div_of_nonneg_right (hModel_var_l2_le hk δ) hden_pos.le).trans_eq ?_)
  rw [hexp, chebyshevRelBound_def, pow_add]; field_simp [hε.ne', hsub_pos.ne']

/-! ### Exact $G$-Model Expectation and Asymptotic Threshold (Errata) -/

private lemma pmfExpect_comp_eq_sum_pmfProb {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : PMF Ω) (φ : Ω → α) (f : α → ℝ) :
    ProbabilityTheory.pmfExpect P (fun ω ↦ f (φ ω)) =
      ∑ a : α, pmfProb P (fun ω ↦ φ ω = a) * f a := by
  classical
  rw [ProbabilityTheory.pmfExpect_apply,
    ← Finset.sum_fiberwise Finset.univ φ (fun ω ↦ (P ω).toReal * f (φ ω))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pmfProb_def, Finset.sum_mul, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : φ ω = a <;> simp [h]

private lemma sum_univ_pow_hammingNorm (n : ℕ) (a : ℝ) :
    (∑ v : Fin n → ZMod 2, a ^ hammingNorm v) = (1 + a) ^ n := by
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have hprod : (∑ v : Fin n → ZMod 2, a ^ hammingNorm v) =
      ∑ v : Fin n → ZMod 2, ∏ i : Fin n, a ^ (v i).val := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hammingNorm, Finset.card_filter, Finset.prod_pow_eq_pow_sum]
    exact congrArg (a ^ ·) (Finset.sum_congr rfl fun i _ ↦ by
      rcases zmod_two_eq_zero_or_one (v i) with hv | hv <;> simp [hv, h0, h1])
  rw [hprod, ← Fintype.prod_sum (fun (_ : Fin n) (b : ZMod 2) ↦ a ^ b.val)]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsingle : (∑ b : ZMod 2, a ^ b.val) = 1 + a := by
    rw [huniv, Finset.sum_pair (by decide)]; simp [h0, h1]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Exact $G$-model expected squared $\ell_2$ distance**: for any $k, n \in \mathbb{N}$ and
i.i.d. $\mathrm{Bern}(q)$ inputs with $\delta = 1 - 2q$, we have
$\mathbf{E}_G[\|\mathbf{P}_{GX} - \mathbf{P}_{U_k}\|_2^2] = (1 - 2^{-k}) 2^{-n} (1 + \delta^2)^n$.
-/
theorem gModel_expected_l2_eq (k n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ : ℝ} (hδ : δ = 1 - 2 * q) :
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) =
      (1 - ((2 : ℝ) ^ k)⁻¹) * ((2 : ℝ) ^ n)⁻¹ * (1 + δ ^ 2) ^ n := by
  classical
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1v : (1 : ZMod 2).val = 1 := by decide
  have hpoint : ∀ G : Matrix (Fin k) (Fin n) (ZMod 2),
      l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
        (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      ((2 : ℝ) ^ k)⁻¹ * ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
        (δ ^ 2) ^ hammingNorm (rowCombo G S) := fun G ↦ by
    rw [iidBernoulliPMF_def, l2_distance G (fun _ ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)]
    have hpow := sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy G
      (fun c ↦ ∏ i : Fin n, (δ ^ 2) ^ (c i).val)
    have hrank : G.rank ≤ k := by simpa using Matrix.rank_le_card_height G
    have hsplit_pow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - G.rank) * (2 : ℝ) ^ G.rank := by
      rw [← pow_add, Nat.sub_add_cancel hrank]
    have hrewrite : ((2 : ℝ) ^ G.rank)⁻¹ *
          (∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset,
            ∏ i : Fin n, ((1 - 2 * q) ^ 2) ^ (c i).val) =
        ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k), ∏ i : Fin n, (δ ^ 2) ^ (rowCombo G S i).val := by
      rw [← hδ, hpow, hsplit_pow]; field_simp
    rw [hrewrite, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k))),
      show (∏ i : Fin n, (δ ^ 2) ^ (rowCombo G ∅ i).val) = 1 by simp,
      mul_add, mul_one, add_sub_cancel_left]
    refine congrArg (((2 : ℝ) ^ k)⁻¹ * ·) (Finset.sum_congr rfl fun S _ ↦ ?_)
    rw [hammingNorm, Finset.card_filter, Finset.prod_pow_eq_pow_sum]
    exact congrArg ((δ ^ 2) ^ ·) (Finset.sum_congr rfl fun i _ ↦ by
      rcases zmod_two_eq_zero_or_one (rowCombo G S i) with hc | hc <;> simp [hc, h0, h1v])
  simp_rw [hpoint]; rw [ProbabilityTheory.pmfExpect_apply]
  have hfactor : ∀ G : Matrix (Fin k) (Fin n) (ZMod 2),
      (unifMatPMF k n G).toReal * (((2 : ℝ) ^ k)⁻¹ *
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), (δ ^ 2) ^ hammingNorm (rowCombo G S)) =
        ((2 : ℝ) ^ k)⁻¹ * ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
          (unifMatPMF k n G).toReal * (δ ^ 2) ^ hammingNorm (rowCombo G S) := fun G ↦ by
    rw [← mul_assoc, mul_comm ((unifMatPMF k n G).toReal), mul_assoc, Finset.mul_sum]
  simp_rw [hfactor]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hterm : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin k)),
      (∑ G : Matrix (Fin k) (Fin n) (ZMod 2),
        (unifMatPMF k n G).toReal * (δ ^ 2) ^ hammingNorm (rowCombo G S)) =
      ((2 : ℝ) ^ n)⁻¹ * (1 + δ ^ 2) ^ n := by
    intro S hS
    obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hm_ne : subsetIndicator S ≠ 0 := fun hzero ↦ by
      have hr := congrFun hzero r₀; simp [subsetIndicator_apply, hr₀] at hr
    have hrow : ∀ G : Matrix (Fin k) (Fin n) (ZMod 2),
        rowCombo G S = subsetIndicator S ᵥ* G := fun G ↦ by
      ext j; rw [rowCombo_def, Finset.sum_apply, Matrix.vecMul_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        subsetIndicator_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hrow, ← ProbabilityTheory.pmfExpect_apply]
    rw [pmfExpect_comp_eq_sum_pmfProb (unifMatPMF k n)
      (fun G ↦ subsetIndicator S ᵥ* G) (fun v ↦ (δ ^ 2) ^ hammingNorm v)]
    simp_rw [fun v ↦ gModel_prob_vecMul_eq hm_ne v, ← Finset.mul_sum, sum_univ_pow_hammingNorm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ (∅ : Finset (Fin k))),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- Exact discrepancy between the $G$-model expected squared $\ell_2$ distance and the $H$-model
expression $2^{-n}((1 + \delta^2)^n - 1)$. -/
theorem gModel_expected_l2_sub_hModel_eq (k n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ : ℝ} (hδ : δ = 1 - 2 * q) :
    ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) -
      ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1) =
      ((2 : ℝ) ^ n)⁻¹ * (1 - ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n) := by
  rw [gModel_expected_l2_eq k n q hq0 hq1 hδ]; ring

/-- Triangle bound on the absolute discrepancy between the $G$-model and $H$-model expected squared
$\ell_2$ distances:
$|\mathbf{E}_G[\|\mathbf{P}_{GX} - \mathbf{P}_{U_k}\|_2^2] - 2^{-n}((1+\delta^2)^n - 1)| \le
2^{-n}(1 + 2^{-k}(1+\delta^2)^n)$. -/
theorem abs_gModel_expected_l2_sub_hModel_le (k n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {δ : ℝ} (hδ : δ = 1 - 2 * q) :
    |ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) -
      ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1)| ≤
      ((2 : ℝ) ^ n)⁻¹ * (1 + ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n) := by
  rw [gModel_expected_l2_sub_hModel_eq k n q hq0 hq1 hδ, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |1 - ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n|
      = |1 + -(((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n)| := by ring_nf
    _ ≤ |(1 : ℝ)| + |-(((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n)| := abs_add_le _ _
    _ = 1 + ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n := by
        rw [abs_one, abs_neg, abs_of_nonneg (by positivity)]

/-- Under the small-term condition $(1 + \delta^2)^n \le 2^k$, the absolute discrepancy between the
$G$-model and $H$-model expected squared $\ell_2$ distances is at most $2^{-n}$. -/
theorem abs_gModel_expected_l2_sub_hModel_le_inv_two_pow (k n : ℕ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {δ : ℝ} (hδ : δ = 1 - 2 * q) (hsmall : (1 + δ ^ 2) ^ n ≤ (2 : ℝ) ^ k) :
    |ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n q hq0 hq1)).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) -
      ((2 : ℝ) ^ n)⁻¹ * ((1 + δ ^ 2) ^ n - 1)| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  rw [gModel_expected_l2_sub_hModel_eq k n q hq0 hq1 hδ, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
  have hle1 : ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n ≤ 1 := (inv_mul_le_one₀ (by positivity)).mpr hsmall
  have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n := by positivity
  have habs : |1 - ((2 : ℝ) ^ k)⁻¹ * (1 + δ ^ 2) ^ n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith
  simpa using mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)

/-- Concrete witness evaluations of `gModel_expected_l2_eq` at $\delta = 0$ ($q = 1 / 2$) and
$\delta = 1$ ($q = 0$) for any $k \ge 1$, demonstrating the non-negligible gap against
$2^{-n}((1 + \delta^2)^n - 1)$. -/
theorem gModel_expected_l2_sub_hModel_formula {k n : ℕ} (hk : 1 ≤ k) :
    (ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n (1 / 2)
          (by norm_num) (by norm_num))).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) =
      (1 - ((2 : ℝ) ^ k)⁻¹) * ((2 : ℝ) ^ n)⁻¹ ∧
    0 < (1 - ((2 : ℝ) ^ k)⁻¹) * ((2 : ℝ) ^ n)⁻¹ ∧
    ((2 : ℝ) ^ n)⁻¹ * ((1 + (0 : ℝ) ^ 2) ^ n - 1) = 0) ∧
    (ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF k n (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF n 0
          (by norm_num) (by norm_num))).toProbDist -
          (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist)) =
      1 - ((2 : ℝ) ^ k)⁻¹ ∧
    ((2 : ℝ) ^ n)⁻¹ * ((1 + (1 : ℝ) ^ 2) ^ n - 1) = 1 - ((2 : ℝ) ^ n)⁻¹) := by
  have hinv_lt : ((2 : ℝ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  have hn0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine ⟨⟨?_, mul_pos (sub_pos.mpr hinv_lt) (by positivity), by simp⟩, ⟨?_, ?_⟩⟩
  · simpa using gModel_expected_l2_eq k n (1 / 2) (by norm_num) (by norm_num) (δ := 0) (by norm_num)
  · rw [gModel_expected_l2_eq k n 0 (by norm_num) (by norm_num) (δ := 1) (by norm_num)]
    norm_num [← mul_pow]
  · norm_num [← mul_pow]; field_simp [hn0]

/-- Critical rate threshold $R_c(\delta) = 1 - \log_2\!\left(\frac{(1 + \delta^2)^2}
{1 + \delta^4}\right)$ governing exponential decay versus blowup of `chebyshevRelBound`. -/
noncomputable def chebyshevCriticalRate (δ : ℝ) : ℝ :=
  1 - Real.logb 2 ((1 + δ ^ 2) ^ 2 / (1 + δ ^ 4))

/-- Definitional unfolding of `chebyshevCriticalRate`. -/
lemma chebyshevCriticalRate_def (δ : ℝ) :
    chebyshevCriticalRate δ = 1 - Real.logb 2 ((1 + δ ^ 2) ^ 2 / (1 + δ ^ 4)) := by
  unfold chebyshevCriticalRate; rfl

private lemma rpow_chebyshevCriticalRate_sub (δ R₀ : ℝ) :
    (2 : ℝ) ^ (chebyshevCriticalRate δ - R₀) =
      (2 : ℝ) ^ (1 - R₀) * (1 + δ ^ 4) / (1 + δ ^ 2) ^ 2 := by
  have ha : 0 < 1 + δ ^ 2 := by positivity
  have hb : 0 < 1 + δ ^ 4 := by positivity
  have hlog : (2 : ℝ) ^ Real.logb 2 ((1 + δ ^ 2) ^ 2 / (1 + δ ^ 4)) =
      (1 + δ ^ 2) ^ 2 / (1 + δ ^ 4) := Real.rpow_logb zero_lt_two (by norm_num) (by positivity)
  rw [chebyshevCriticalRate_def,
    show 1 - Real.logb 2 ((1 + δ ^ 2) ^ 2 / (1 + δ ^ 4)) - R₀ =
      (1 - R₀) - Real.logb 2 ((1 + δ ^ 2) ^ 2 / (1 + δ ^ 4)) by ring,
    Real.rpow_sub zero_lt_two, hlog]; field_simp [ha.ne', hb.ne']

/-- **Exponential decay above the critical rate (repaired threshold)**: when $\delta > 0$,
$\varepsilon > 0$, and $k(n) \ge R_0 n$ eventually for some $R_0 > R_c(\delta)$,
`chebyshevRelBound n (k n) δ ε` decays exponentially to $0$. -/
theorem tendsto_chebyshevRelBound_zero_of_gt {δ ε R₀ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hR : chebyshevCriticalRate δ < R₀) (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, R₀ * (n : ℝ) ≤ (k n : ℝ)) :
    (∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
        ∀ᶠ n : ℕ in atTop, chebyshevRelBound n (k n) δ ε ≤ C * r ^ n) ∧
      Tendsto (fun n : ℕ ↦ chebyshevRelBound n (k n) δ ε) atTop (nhds 0) := by
  set a : ℝ := 1 + δ ^ 2; set b : ℝ := 1 + δ ^ 4
  set r : ℝ := (2 : ℝ) ^ (chebyshevCriticalRate δ - R₀); set C : ℝ := 4 / ε ^ 2
  have ha_gt : 1 < a := by dsimp [a]; linarith [sq_pos_of_pos hδ]
  have hb_gt : 1 < b := by dsimp [b]; linarith [pow_pos hδ 4]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 := by
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hR)
  have ha_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ a ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt ha_gt).eventually (eventually_ge_atTop 2)
  have hbound : ∀ᶠ n : ℕ in atTop, chebyshevRelBound n (k n) δ ε ≤ C * r ^ n := by
    filter_upwards [hk, ha_ev] with n hkn han
    have h2kn : (2 : ℝ) ^ n / (2 : ℝ) ^ (k n) ≤ ((2 : ℝ) ^ (1 - R₀)) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) (k n),
        ← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - R₀)) n,
        ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hb_nn : 0 ≤ b ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ hb_gt.le)
    have ha_sq : (a ^ n / 2) ^ 2 ≤ (a ^ n - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hden_pos : 0 < ε ^ 2 * (a ^ n / 2) ^ 2 := by positivity
    rw [chebyshevRelBound_def]
    calc (2 : ℝ) ^ n / (2 : ℝ) ^ (k n) * (b ^ n - 1) / (ε ^ 2 * (a ^ n - 1) ^ 2)
        ≤ ((2 : ℝ) ^ (1 - R₀)) ^ n * b ^ n / (ε ^ 2 * (a ^ n - 1) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul h2kn (by linarith) hb_nn (by positivity))
            (by positivity)
      _ ≤ ((2 : ℝ) ^ (1 - R₀)) ^ n * b ^ n / (ε ^ 2 * (a ^ n / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos
            (mul_le_mul_of_nonneg_left ha_sq (sq_nonneg ε))
      _ = C * (((2 : ℝ) ^ (1 - R₀) * b / a ^ 2) ^ n) := by
          dsimp only [C]; rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
          have hAn : a ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) (by positivity)
          field_simp [hε.ne', hAn]; ring
      _ = C * r ^ n := by congr 2; exact (rpow_chebyshevCriticalRate_sub δ R₀).symm
  refine ⟨⟨r, ⟨hr_pos, hr_lt⟩, C, by positivity, hbound⟩, ?_⟩
  have hlim_hi : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [chebyshevRelBound_def]
  have hb_nn : 0 ≤ (1 + δ ^ 4) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith [pow_pos hδ 4]))
  positivity

/-- **Exponential blowup below the critical rate**: when $\delta > 0$, $\varepsilon > 0$, and
$k(n) \le R_0 n$ eventually for some $R_0 < R_c(\delta)$, `chebyshevRelBound n (k n) δ ε`
diverges to $+\infty$. -/
theorem tendsto_chebyshevRelBound_atTop_of_lt {δ ε R₀ : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hR : R₀ < chebyshevCriticalRate δ) (k : ℕ → ℕ)
    (hk : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ R₀ * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ chebyshevRelBound n (k n) δ ε) atTop atTop := by
  set a : ℝ := 1 + δ ^ 2; set b : ℝ := 1 + δ ^ 4
  set r : ℝ := (2 : ℝ) ^ (chebyshevCriticalRate δ - R₀); set C : ℝ := 1 / (2 * ε ^ 2)
  have ha_gt : 1 < a := by dsimp [a]; linarith [sq_pos_of_pos hδ]
  have hb_gt : 1 < b := by dsimp [b]; linarith [pow_pos hδ 4]
  have hr_gt : 1 < r := by simpa [r] using Real.one_lt_rpow one_lt_two (sub_pos.mpr hR)
  have hb_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ b ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hb_gt).eventually (eventually_ge_atTop 2)
  have hlim_lo : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlim_lo
  filter_upwards [hk, hb_ev, eventually_ge_atTop 1] with n hkn hbn hn1
  have h2kn : ((2 : ℝ) ^ (1 - R₀)) ^ n ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ (k n) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) (k n),
      ← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - R₀)) n,
      ← Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ha_pos : 0 < a ^ n - 1 := sub_pos.mpr (one_lt_pow₀ ha_gt (by omega))
  have ha_sq : (a ^ n - 1) ^ 2 ≤ (a ^ n) ^ 2 := pow_le_pow_left₀ ha_pos.le (by linarith) 2
  have hden1 : 0 < ε ^ 2 * (a ^ n - 1) ^ 2 := by positivity
  rw [chebyshevRelBound_def]
  calc C * r ^ n
      = C * (((2 : ℝ) ^ (1 - R₀) * b / a ^ 2) ^ n) := by
        congr 2; exact rpow_chebyshevCriticalRate_sub δ R₀
    _ = ((2 : ℝ) ^ (1 - R₀)) ^ n * (b ^ n / 2) / (ε ^ 2 * (a ^ n) ^ 2) := by
          dsimp only [C]; rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
          have hAn : a ^ n ≠ 0 := pow_ne_zero n (by positivity); field_simp [hε.ne', hAn]
    _ ≤ ((2 : ℝ) ^ (1 - R₀)) ^ n * (b ^ n / 2) / (ε ^ 2 * (a ^ n - 1) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden1
            (mul_le_mul_of_nonneg_left ha_sq (sq_nonneg ε))
    _ ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ (k n) * (b ^ n - 1) / (ε ^ 2 * (a ^ n - 1) ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul h2kn (by linarith) (by positivity) (by positivity)) hden1.le

/-- **Joint non-vacuity witness for Appendix A**: exhibits non-degenerate parameters where
(1) at $(k, n, q, \delta, \varepsilon) = (3, 4, 0, 1, 1)$, the expected squared $\ell_2$ distance
is strictly positive, the relative Chebyshev upper bound lies strictly in $(0, 1)$, and both the
Chebyshev relative concentration inequality and exact $G$-model expectation identity hold; and
(2) at $(k, n, d) = (1, 8, 1)$ with excess rate $\eta = 1 - h_2(1/8) - 1/8 > 0$, the
Gilbert–Varshamov tail bound $1 - 2^{-\eta n}$ is strictly positive. -/
theorem randomCodes_joint_nonvacuity_witness :
    let P4 := ProbabilityTheory.uniformMatrixPMF (4 - 3) 4 (ZMod 2)
    let Z4 := hModelL2Fun 4 3 1
    (0 < ProbabilityTheory.pmfExpect P4 Z4 ∧
      0 < chebyshevRelBound 4 3 1 1 ∧ chebyshevRelBound 4 3 1 1 < 1 ∧
      pmfProb P4 (fun H ↦ 1 * ProbabilityTheory.pmfExpect P4 Z4 <
        |Z4 H - ProbabilityTheory.pmfExpect P4 Z4|) ≤ chebyshevRelBound 4 3 1 1 ∧
      ProbabilityTheory.pmfExpect (ProbabilityTheory.uniformMatrixPMF 3 4 (ZMod 2))
        (fun G ↦ l2NormSq ((outputDist G (iidBernoulliPMF 4 0
          (by norm_num) (by norm_num))).toProbDist -
          (PMF.uniformFintype (Fin 3 → ZMod 2)).toProbDist)) =
        (1 - ((2 : ℝ) ^ 3)⁻¹) * ((2 : ℝ) ^ 4)⁻¹ * (1 + (1 : ℝ) ^ 2) ^ 4) ∧
    (let η : ℝ := 1 - Real.qaryEntropyBase 2 ((1 : ℝ) / 8) - (1 : ℝ) / 8;
      (1 : ℝ) / 8 = 1 - Real.qaryEntropyBase 2 ((1 : ℝ) / 8) - η ∧
      0 < η ∧ 0 < 1 - (2 : ℝ) ^ (-η * (8 : ℕ))) := by
  classical
  dsimp only
  have hexp : ProbabilityTheory.pmfExpect (unifMatPMF (4 - 3) 4) (hModelL2Fun 4 3 1) =
      (15 : ℝ) / 16 := by rw [hModel_expected_l2 (by omega) 1]; norm_num
  have hcheb_eq : chebyshevRelBound 4 3 1 1 = (2 : ℝ) / 15 := by
    rw [chebyshevRelBound_def]; norm_num
  have hcheb_bound := hModel_chebyshev_rel_bound (k := 3) (n := 4) (by omega) (by omega)
    (δ := 1) (ε := 1) one_ne_zero zero_lt_one
  have hg := gModel_expected_l2_eq 3 4 0 (by norm_num) (by norm_num) (δ := 1) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog78 : -Real.log (7 / 8) < (1 : ℝ) / 7 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7) (by norm_num)
    rw [← Real.log_inv]; norm_num; linarith
  have hent_lt : Real.qaryEntropyBase 2 ((1 : ℝ) / 8) < 7 / 8 := by
    rw [Real.qaryEntropyBase_eq_logb]; simp only [Nat.cast_ofNat, Real.logb]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero, zero_sub,
      show (1 : ℝ) / 8 = (8 : ℝ)⁻¹ by norm_num, Real.log_inv, hlog8,
      show (1 : ℝ) - (8 : ℝ)⁻¹ = 7 / 8 by norm_num]
    have h2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at h; exact h
    have hnum : (8 : ℝ)⁻¹ * (3 * Real.log 2) - (7 / 8) * Real.log (7 / 8) <
        (7 / 8) * Real.log 2 := by linarith
    have hdiv : ((8 : ℝ)⁻¹ * (3 * Real.log 2) - (7 / 8) * Real.log (7 / 8)) / Real.log 2 <
        7 / 8 := (div_lt_iff₀ hlog2_pos).mpr hnum
    convert hdiv using 1; ring
  set η : ℝ := 1 - Real.qaryEntropyBase 2 ((1 : ℝ) / 8) - (1 : ℝ) / 8
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hexp_neg : -η * ((8 : ℕ) : ℝ) < 0 := by simp only [Nat.cast_ofNat]; nlinarith
  have hrpow_lt : (2 : ℝ) ^ (-η * ((8 : ℕ) : ℝ)) < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_neg).trans_eq (Real.rpow_zero 2)
  refine ⟨⟨?_, ?_, ?_, hcheb_bound, hg⟩, ⟨by ring, hη_pos, sub_pos.mpr hrpow_lt⟩⟩ <;>
    simp only [hexp, hcheb_eq] <;> norm_num

end AverageL2AndChebyshev

end Papers.arxiv_2509_26393
