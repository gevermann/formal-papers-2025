module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, "On the lattice
   property of the Koopman operator spectrum", arXiv:2507.23498 (v1),
   https://arxiv.org/abs/2507.23498. Original paper copyright (c) 2025 Jason J. Bramburger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Flow
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Canonical Constructions and Counterexample Models for `arXiv:2507.23498v1`

Shared mathematical objects used across the formalization of Jason J. Bramburger,
*On the lattice property of the Koopman operator spectrum* (`arXiv:2507.23498v1`), inside
`namespace Papers.arxiv_2507_23498`:

1. **Geometric probability measure on `ℕ`**: `geometricOneFourthMeasure`, assigning weight
   `(3 / 4) * (1 / 4) ^ n` to `{n}`, for the non-measure-preserving shift `Nat.succ`.
2. **Five-state non-ergodic permutation system**: `finFiveUniformMeasure` and
   `permTwoThreeCycle : Equiv.Perm (Fin 5)` decomposing `{0, 1, 2, 3, 4}` into a 2-cycle and a
   3-cycle.
3. **Truncated observable map**: `truncObs`, matching the piecewise truncation `(3.2)` with bounds
   `1 / k ≤ |truncObs m k y| ≤ m` and measurability.
4. **Unit-interval probability restriction and singular power observable**:
   `unitIntervalProbMeasure` (`volume.restrict (Set.Ioc 0 1)`) and `invCbrtOnIoc` (`x ^ (-1 / 3)`
   on `(0, 1]`).
5. **Finite-state Markov matrices and kernel Koopman operator**:
   `koopmanExampleMarkovMat` (`[[9 / 10, 1 / 10], [1 / 2, 1 / 2]]`),
   `koopmanRankOneMarkovMat` (`[[1, 0], [1, 0]]`), and `markovKernelKoopman`.
6. **Irrational rotation flow**: `circleIrrationalFlow` on `AddCircle (1 : ℝ)` by `t * √2`.

## Main declarations

- `Papers.arxiv_2507_23498.geometricOneFourthMeasure`,
  `Papers.arxiv_2507_23498.finFiveUniformMeasure`,
  `Papers.arxiv_2507_23498.permTwoThreeCycle`,
  `Papers.arxiv_2507_23498.measurePreserving_permTwoThreeCycle`.
- `Papers.arxiv_2507_23498.truncObs`, `Papers.arxiv_2507_23498.abs_truncObs_le`,
  `Papers.arxiv_2507_23498.abs_truncObs_ge`,
  `Papers.arxiv_2507_23498.measurable_truncObs`.
- `Papers.arxiv_2507_23498.unitIntervalProbMeasure`,
  `Papers.arxiv_2507_23498.invCbrtOnIoc`.
- `Papers.arxiv_2507_23498.koopmanExampleMarkovMat`,
  `Papers.arxiv_2507_23498.koopmanRankOneMarkovMat`,
  `Papers.arxiv_2507_23498.markovKernelKoopman`.
- `Papers.arxiv_2507_23498.circleIrrationalFlow`.

## Source correspondence

Corresponds to `KoopSpec.tex` (`arXiv:2507.23498v1`):

- Section 1 (lines 94–103): `unitIntervalProbMeasure`, `invCbrtOnIoc`.
- Section 2 (lines 140–162, Eqs. (2.2)–(2.3)): `circleIrrationalFlow`, `markovKernelKoopman`,
  `koopmanExampleMarkovMat`, `koopmanRankOneMarkovMat`.
- Section 3 (lines 191–212, Eq. (3.2)): `truncObs`, `abs_truncObs_le`, `abs_truncObs_ge`,
  `measurable_truncObs`.
- Counterexample domains for Section 1 (`thm:Main`, Corollary 1.2) and Section 2 (line 155):
  `geometricOneFourthMeasure`, `finFiveUniformMeasure`, `permTwoThreeCycle`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for compiled-source discrepancies).
-/

public section

namespace Papers.arxiv_2507_23498

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Geometric probability measure on `ℕ` -/

/-- Geometric probability measure on `ℕ` with weights `μ {n} = (3 / 4) * (1 / 4) ^ n`. -/
noncomputable def geometricOneFourthMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n) • Measure.dirac n

/-- Definitional expansion of `Papers.arxiv_2507_23498.geometricOneFourthMeasure`. -/
lemma geometricOneFourthMeasure_def :
    geometricOneFourthMeasure =
      Measure.sum fun n : ℕ ↦ ((3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n) • Measure.dirac n := by
  rfl

/-- Weight of a singleton `{n}` under `geometricOneFourthMeasure`. -/
@[simp, grind =]
theorem geometricOneFourthMeasure_singleton (n : ℕ) :
    geometricOneFourthMeasure {n} = (3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n := by
  rw [geometricOneFourthMeasure_def, Measure.sum_apply _ (measurableSet_singleton n)]
  have hsingle (m : ℕ) :
      (((3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ m) • Measure.dirac m) ({n} : Set ℕ) =
        if m = n then (3 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' m (measurableSet_singleton n),
      Set.indicator_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn]
  simp_rw [hsingle, tsum_ite_eq]

instance instIsProbabilityMeasureGeometricOneFourthMeasure :
    IsProbabilityMeasure geometricOneFourthMeasure where
  measure_univ := by
    rw [geometricOneFourthMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h4ne : (1 - 1 / 4 : ℝ≥0∞) ≠ 0 := fun h0 ↦ by
      have hle : (1 : ℝ≥0∞) ≤ 1 / 4 := tsub_eq_zero_iff_le.mp h0
      norm_num at hle
    have h34_top : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top h34_top (ENNReal.inv_ne_top.mpr h4ne)) ENNReal.one_ne_top).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num

/-! ### 2. Uniform measure on `Fin 5` and permutation `permTwoThreeCycle` -/

/-- Uniform probability measure on `Fin 5`, assigning weight `1 / 5` to each state. -/
noncomputable def finFiveUniformMeasure : Measure (Fin 5) :=
  (5 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional expansion of `finFiveUniformMeasure`. -/
lemma finFiveUniformMeasure_def :
    finFiveUniformMeasure = (5 : ℝ≥0∞)⁻¹ • Measure.count := by
  rfl

instance instIsProbabilityMeasureFinFiveUniformMeasure :
    IsProbabilityMeasure finFiveUniformMeasure where
  measure_univ := by
    rw [finFiveUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_natCard, Nat.card_fin]
    simp [ENNReal.inv_mul_cancel]

/-- Weight of a singleton `{i}` under `finFiveUniformMeasure`. -/
@[simp, grind =]
theorem finFiveUniformMeasure_singleton (i : Fin 5) :
    finFiveUniformMeasure {i} = (5 : ℝ≥0∞)⁻¹ := by
  rw [finFiveUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Permutation on `Fin 5` swapping `0 ↔ 1` and cycling `2 ↦ 3 ↦ 4 ↦ 2`. -/
def permTwoThreeCycle : Equiv.Perm (Fin 5) where
  toFun i := match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 2
  invFun i := match i with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 2 | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `permTwoThreeCycle` at `0`. -/
@[simp] theorem permTwoThreeCycle_zero : permTwoThreeCycle 0 = 1 := by rfl
/-- Evaluation of `permTwoThreeCycle` at `1`. -/
@[simp] theorem permTwoThreeCycle_one : permTwoThreeCycle 1 = 0 := by rfl
/-- Evaluation of `permTwoThreeCycle` at `2`. -/
@[simp] theorem permTwoThreeCycle_two : permTwoThreeCycle 2 = 3 := by rfl
/-- Evaluation of `permTwoThreeCycle` at `3`. -/
@[simp] theorem permTwoThreeCycle_three : permTwoThreeCycle 3 = 4 := by rfl
/-- Evaluation of `permTwoThreeCycle` at `4`. -/
@[simp] theorem permTwoThreeCycle_four : permTwoThreeCycle 4 = 2 := by rfl

/-- `permTwoThreeCycle` preserves `finFiveUniformMeasure`. -/
theorem measurePreserving_permTwoThreeCycle :
    MeasurePreserving permTwoThreeCycle finFiveUniformMeasure finFiveUniformMeasure := by
  refine ⟨measurable_of_finite permTwoThreeCycle, ?_⟩
  refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
  rw [Measure.map_apply (measurable_of_finite permTwoThreeCycle) (measurableSet_singleton j)]
  have hpre : permTwoThreeCycle ⁻¹' ({j} : Set (Fin 5)) = {permTwoThreeCycle.symm j} := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [hpre, finFiveUniformMeasure_singleton, finFiveUniformMeasure_singleton]

/-! ### 3. Truncated observable function `(3.2)` -/

/-- Piecewise truncation function matching `(3.2)` in Section 3 for integers `m, k ≥ 1`, clamping
values outside `[-m, m]` to `±m` and values in `[-1 / k, 1 / k]` away from `0` to `±1 / k`. -/
noncomputable def truncObs (m k : ℕ) (y : ℝ) : ℝ :=
  if (m : ℝ) ≤ y then (m : ℝ)
  else if (1 / (k : ℝ)) < y then y
  else if 0 ≤ y then 1 / (k : ℝ)
  else if -(1 / (k : ℝ)) ≤ y then -(1 / (k : ℝ))
  else if -(m : ℝ) < y then y
  else -(m : ℝ)

/-- Definitional unfolding of `truncObs`. -/
lemma truncObs_def (m k : ℕ) (y : ℝ) :
    truncObs m k y =
      if (m : ℝ) ≤ y then (m : ℝ)
      else if (1 / (k : ℝ)) < y then y
      else if 0 ≤ y then 1 / (k : ℝ)
      else if -(1 / (k : ℝ)) ≤ y then -(1 / (k : ℝ))
      else if -(m : ℝ) < y then y
      else -(m : ℝ) := by
  rfl

/-- Evaluation of `truncObs` when `0 ≤ y < 1 / k` and `1 ≤ m`, `1 ≤ k`. -/
theorem truncObs_of_nonneg_of_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {y : ℝ}
    (hy0 : 0 ≤ y) (hyk : y < 1 / (k : ℝ)) : truncObs m k y = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1k_le_m : 1 / (k : ℝ) ≤ m := by
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact ((div_le_one hk_pos).mpr hk_ge).trans hm_ge
  have hnot_m : ¬ (m : ℝ) ≤ y := by linarith
  have hnot_k : ¬ (1 / (k : ℝ)) < y := by linarith
  rw [truncObs_def]
  simp only [hnot_m, hnot_k, hy0, ↓reduceIte]

/-- Evaluation of `truncObs` when `-1 / k ≤ y < 0` and `1 ≤ m`, `1 ≤ k`. -/
theorem truncObs_of_neg_of_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {y : ℝ}
    (hyk : -(1 / (k : ℝ)) ≤ y) (hy0 : y < 0) : truncObs m k y = -(1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1k_pos : 0 < 1 / (k : ℝ) := by positivity
  have hnot_m : ¬ (m : ℝ) ≤ y := by linarith
  have hnot_k : ¬ (1 / (k : ℝ)) < y := by linarith
  have hnot_0 : ¬ 0 ≤ y := by linarith
  rw [truncObs_def]
  simp only [hnot_m, hnot_k, hnot_0, hyk, ↓reduceIte]

/-- Upper uniform bound `|truncObs m k y| ≤ m` for `1 ≤ m` and `1 ≤ k`. -/
theorem abs_truncObs_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (y : ℝ) :
    |truncObs m k y| ≤ m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1k_le_m : 1 / (k : ℝ) ≤ m := ((div_le_one hk_pos).mpr hk_ge).trans hm_ge
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1k_pos : 0 < 1 / (k : ℝ) := by positivity
  rw [truncObs_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact abs_le.mpr ⟨by linarith, le_rfl⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, h1k_le_m⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lower uniform bound `1 / k ≤ |truncObs m k y|` for `1 ≤ m` and `1 ≤ k`. -/
theorem abs_truncObs_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (y : ℝ) :
    1 / (k : ℝ) ≤ |truncObs m k y| := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1k_le_m : 1 / (k : ℝ) ≤ m := ((div_le_one hk_pos).mpr hk_ge).trans hm_ge
  have h1k_pos : 0 < 1 / (k : ℝ) := by positivity
  rw [truncObs_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact h1k_le_m.trans (le_abs_self _)
  · exact h2.le.trans (le_abs_self _)
  · rw [abs_of_pos h1k_pos]
  · rw [abs_neg, abs_of_pos h1k_pos]
  · have hy_neg : y < -(1 / (k : ℝ)) := lt_of_not_ge h4
    exact le_trans (by linarith) (neg_le_abs y)
  · exact h1k_le_m.trans (by rw [abs_neg]; exact le_abs_self _)

/-- `truncObs m k` is Borel measurable. -/
theorem measurable_truncObs (m k : ℕ) : Measurable (truncObs m k) := by
  have hid : Measurable (id : ℝ → ℝ) := measurable_id
  rw [funext (truncObs_def m k)]
  refine Measurable.ite (measurableSet_le measurable_const hid) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_const hid) hid ?_
  refine Measurable.ite (measurableSet_le measurable_const hid) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_const hid) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_const hid) hid measurable_const

/-! ### 4. Unit interval probability measure and `x ^ (-1 / 3)` observable -/

/-- Normalized Lebesgue probability measure on `(0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Definitional expansion of `unitIntervalProbMeasure`. -/
lemma unitIntervalProbMeasure_def :
    unitIntervalProbMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rfl

instance instIsProbabilityMeasureUnitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure where
  measure_univ := by
    rw [unitIntervalProbMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

/-- Complex-valued observable `x ↦ x ^ (-1 / 3)` supported on `(0, 1]`. -/
noncomputable def invCbrtOnIoc (x : ℝ) : ℂ :=
  if x ∈ Set.Ioc (0 : ℝ) 1 then ((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) else 0

/-- Definitional expansion of `invCbrtOnIoc`. -/
lemma invCbrtOnIoc_def (x : ℝ) :
    invCbrtOnIoc x = if x ∈ Set.Ioc (0 : ℝ) 1 then ((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) else 0 := by
  rfl

/-- Evaluation of `invCbrtOnIoc` on `(0, 1]`. -/
@[simp]
lemma invCbrtOnIoc_apply_of_mem {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    invCbrtOnIoc x = ((x ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
  rw [invCbrtOnIoc_def, ite_eq_left_iff]
  exact fun hnot ↦ False.elim (hnot hx)

/-- Evaluation of `invCbrtOnIoc` outside `(0, 1]`. -/
@[simp]
lemma invCbrtOnIoc_apply_of_notMem {x : ℝ} (hx : x ∉ Set.Ioc (0 : ℝ) 1) :
    invCbrtOnIoc x = 0 := by
  rw [invCbrtOnIoc_def, ite_eq_right_iff]
  exact fun hmem ↦ False.elim (hx hmem)

/-! ### 5. Finite-state Markov transition matrices and stochastic Koopman action -/

/-- Two-state row-stochastic transition matrix `[[9 / 10, 1 / 10], [1 / 2, 1 / 2]]` from
Example `(2.3)` of Section 2. -/
noncomputable def koopmanExampleMarkovMat : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 9 / 10
      | 0, 1 => 1 / 10
      | 1, 0 => 1 / 2
      | 1, 1 => 1 / 2,
    (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      fin_cases i <;> simp <;> norm_num⟩⟩

/-- Definitional expansion of the underlying matrix of `koopmanExampleMarkovMat`. -/
lemma koopmanExampleMarkovMat_def (i j : Fin 2) :
    koopmanExampleMarkovMat.val i j =
      match i, j with
      | 0, 0 => (9 / 10 : ℝ≥0)
      | 0, 1 => 1 / 10
      | 1, 0 => 1 / 2
      | 1, 1 => 1 / 2 := by
  rfl

/-- `(0, 0)` entry of `koopmanExampleMarkovMat`. -/
@[simp] theorem koopmanExampleMarkovMat_0_0 :
    koopmanExampleMarkovMat.val 0 0 = (9 / 10 : ℝ≥0) := by rfl
/-- `(0, 1)` entry of `koopmanExampleMarkovMat`. -/
@[simp] theorem koopmanExampleMarkovMat_0_1 :
    koopmanExampleMarkovMat.val 0 1 = (1 / 10 : ℝ≥0) := by rfl
/-- `(1, 0)` entry of `koopmanExampleMarkovMat`. -/
@[simp] theorem koopmanExampleMarkovMat_1_0 :
    koopmanExampleMarkovMat.val 1 0 = (1 / 2 : ℝ≥0) := by rfl
/-- `(1, 1)` entry of `koopmanExampleMarkovMat`. -/
@[simp] theorem koopmanExampleMarkovMat_1_1 :
    koopmanExampleMarkovMat.val 1 1 = (1 / 2 : ℝ≥0) := by rfl

/-- Rank-one two-state row-stochastic transition matrix `[[1, 0], [1, 0]]`, whose spectrum `{0, 1}`
is multiplicatively closed despite having eigenvalue `0` with `‖0‖ ≠ 1`. -/
noncomputable def koopmanRankOneMarkovMat : Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun _ j : Fin 2 ↦
      match j with
      | 0 => 1
      | 1 => 0,
    (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      fin_cases i <;> simp⟩⟩

/-- Definitional expansion of `koopmanRankOneMarkovMat`. -/
lemma koopmanRankOneMarkovMat_def (i j : Fin 2) :
    koopmanRankOneMarkovMat.val i j =
      match j with
      | 0 => (1 : ℝ≥0)
      | 1 => 0 := by
  rfl

/-- `(i, 0)` entry of `koopmanRankOneMarkovMat`. -/
@[simp] theorem koopmanRankOneMarkovMat_col0 (i : Fin 2) :
    koopmanRankOneMarkovMat.val i 0 = (1 : ℝ≥0) := by rfl
/-- `(i, 1)` entry of `koopmanRankOneMarkovMat`. -/
@[simp] theorem koopmanRankOneMarkovMat_col1 (i : Fin 2) :
    koopmanRankOneMarkovMat.val i 1 = (0 : ℝ≥0) := by rfl

/-- Discrete-time stochastic Koopman operator induced by a finite row-stochastic matrix
`P : Matrix.rowStochastic ℝ≥0 α`, acting on `f : α → ℂ` via the Markov kernel conditional
expectation `i ↦ ∫ j, f j ∂(P.toKernel i)`. -/
noncomputable def markovKernelKoopman {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (f : α → ℂ) (i : α) : ℂ :=
  ∫ j, f j ∂(Matrix.rowStochastic.toKernel P i)

/-- Definitional expansion of `markovKernelKoopman`. -/
lemma markovKernelKoopman_def {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (f : α → ℂ) :
    markovKernelKoopman P f = fun i ↦ ∫ j, f j ∂(Matrix.rowStochastic.toKernel P i) := by
  rfl

/-- Pointwise evaluation of `markovKernelKoopman`. -/
@[simp, grind =]
lemma markovKernelKoopman_apply {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Matrix.rowStochastic ℝ≥0 α) (f : α → ℂ) (i : α) :
    markovKernelKoopman P f i = ∫ j, f j ∂(Matrix.rowStochastic.toKernel P i) := by
  rfl

/-! ### 6. Irrational circle flow -/

/-- Continuous-time irrational circle flow `Φ t x = (t * √2 mod 1) + x` on `AddCircle (1 : ℝ)`,
generating an ergodic measure-preserving one-parameter semigroup. -/
noncomputable def circleIrrationalFlow : Flow ℝ (AddCircle (1 : ℝ)) where
  toFun t x := ((t * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x
  cont' := by
    have hcont_l : Continuous fun p : ℝ × AddCircle (1 : ℝ) ↦
        ((p.1 * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) :=
      (AddCircle.continuous_mk' 1).comp (continuous_fst.mul continuous_const)
    exact hcont_l.add continuous_snd
  map_add' t s x := by
    simp only [add_mul, QuotientAddGroup.mk_add, add_assoc]
  map_zero' x := by
    simp

/-- Definitional expansion of `circleIrrationalFlow`. -/
lemma circleIrrationalFlow_def (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleIrrationalFlow t x = ((t * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  rfl

/-- Pointwise evaluation of `circleIrrationalFlow`. -/
@[simp, grind =]
lemma circleIrrationalFlow_apply (t : ℝ) (x : AddCircle (1 : ℝ)) :
    circleIrrationalFlow t x = ((t * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  rfl

end Papers.arxiv_2507_23498
