module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11099.RatioAndTVFunctional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# `(γ, δ)`-Partition and `(γ, δ)`-Discretization of Valid Ratios

Construction and analysis of the `(γ, δ)`-partition of `[0, ∞)` and the conditional-expectation
`(γ, δ)`-discretization of valid ratios from `arXiv:2503.11099v1` (*Approximating the Total
Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava).

## Main declarations

* `gdNumSteps`, `gdEndpoint`, `GdCell`, `gdCellEquivSum`, `card_gdCell`, `gdCellRank`,
  `gdCellOrderEquiv`: step count `m = 1 + ⌈log(1 / γ) / log(1 + δ)⌉`, partition endpoints `a_k`,
  finite cell index type of cardinality `2 * m + 1`, signed integer cell rank, and monotone
  numerical-order equivalence `GdCell m ≃ Fin (2 * m + 1)`.
* `gdCellSet`, `gdPartition`, `gdCellIndex`, `pairwiseDisjoint_gdCellSet`,
  `mem_gdCellSet_iff_gdCellIndex_eq`, `iUnion_gdCellSet_eq_Ici`, `measurable_gdCellIndex`,
  `abs_sub_le_of_gdCellIndex_eq`: intervals of the `(γ, δ)`-partition of `[0, ∞)`, cell-lookup
  map, Borel measurability, disjointness, covering, and `[0, 1]` cell-width bound.
* `gdSigmaAlgebra`, `gdDiscretize`, `gdCellMean`, `gdDiscretize_ae_eq_gdCellMean`,
  `isValidRatio_gdDiscretize`, `tvFunctional_gdDiscretize`, `ae_eq_lt_one_gdDiscretize`,
  `ae_eq_gdCellIndex_gdDiscretize`, `ae_gdCellIndex_gdDiscretize_eq`,
  `ae_eq_mem_gdCellSet_gdDiscretize`, `measurableSet_lt_one_gdSigmaAlgebra`:
  conditional-expectation `(γ, δ)`-discretization, explicit cell-mean formula, TV preservation,
  and almost-sure cell preservation.
* `setIntegral_abs_sub_gdDiscretize_lt_one_le`,
  `setIntegral_abs_inv_sub_gdDiscretize_ge_one_le`: `L¹` discretization error bounds on `{R < 1}`
  and `{1 ≤ R}`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 3 (`sec:tv-dist-estim`, lines 588–625) and Section 7
  (`sec:proofs-omitted-from`, lines 1862–1969):
  * `def:partition` (lines 588–605): `gdNumSteps`, `gdEndpoint`, `GdCell`, `gdCellRank`,
    `gdCellOrderEquiv`, `gdCellSet`, `gdPartition`, `gdCellIndex`, `pairwiseDisjoint_gdCellSet`,
    `mem_gdCellSet_iff_gdCellIndex_eq`, `iUnion_gdCellSet_eq_Ici`, `measurable_gdCellIndex`.
  * `def:discret` + Remark (lines 608–625; proof lines 1862–1910): `gdSigmaAlgebra`,
    `gdDiscretize`, `gdCellMean`, `gdDiscretize_ae_eq_gdCellMean`, `isValidRatio_gdDiscretize`,
    `tvFunctional_gdDiscretize`, `ae_eq_lt_one_gdDiscretize`, `ae_eq_gdCellIndex_gdDiscretize`,
    `ae_gdCellIndex_gdDiscretize_eq`, `ae_eq_mem_gdCellSet_gdDiscretize`.
  * `obv-elem-discrete` & `obv:discrete` (lines 1917–1969): `abs_sub_le_of_gdCellIndex_eq`,
    `setIntegral_abs_sub_gdDiscretize_lt_one_le`,
    `setIntegral_abs_inv_sub_gdDiscretize_ge_one_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2503_11099

/-! ### 1. `(γ, δ)`-Partition Endpoints, Cell Ordering, and Intervals -/

section GdPartition

/-- Number of geometric sub-intervals `m = 1 + ⌈log(1 / γ) / log(1 + δ)⌉` in the
`(γ, δ)`-partition. -/
def gdNumSteps (γ δ : ℝ) : ℕ :=
  1 + Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ))

lemma gdNumSteps_def (γ δ : ℝ) :
    gdNumSteps γ δ = 1 + Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ)) := by rfl

/-- For `γ ∈ (0, 1)` and `δ > 0`, `gdNumSteps γ δ ≥ 2`. -/
theorem two_le_gdNumSteps {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    2 ≤ gdNumSteps γ δ := by
  have hlogγ : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ₀ hγ₁)
  have hlogδ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hpos : 0 < Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ)) :=
    Nat.ceil_pos.mpr (div_pos hlogγ hlogδ)
  rw [gdNumSteps_def]; omega

lemma gdNumSteps_pos (γ δ : ℝ) : 0 < gdNumSteps γ δ := by rw [gdNumSteps_def]; omega

private lemma pow_lt_inv_gamma_of_lt_gdNumSteps {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < gdNumSteps γ δ) :
    (1 + δ) ^ (k - 1) * γ < 1 := by
  have hlogγ : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ₀ hγ₁)
  have hlogδ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  set N := Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ))
  have hkN : k - 1 < N := by rw [gdNumSteps_def] at hk₂; omega
  have hkN_real : ((k - 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
  have hceil_lt : (N : ℝ) < Real.log (1 / γ) / Real.log (1 + δ) + 1 :=
    Nat.ceil_lt_add_one (div_pos hlogγ hlogδ).le
  have hlt_div : ((k - 1 : ℕ) : ℝ) < Real.log (1 / γ) / Real.log (1 + δ) := by linarith
  have hlog_lt : Real.log ((1 + δ) ^ (k - 1)) < Real.log (1 / γ) := by
    rw [Real.log_pow]; exact (lt_div_iff₀ hlogδ).mp hlt_div
  have hpow_lt : (1 + δ) ^ (k - 1) < 1 / γ :=
    (Real.log_lt_log_iff (pow_pos (by linarith) _) (one_div_pos.mpr hγ₀)).mp hlog_lt
  exact (lt_div_iff₀ hγ₀).mp (by simpa only [one_div] using hpow_lt)

private lemma one_le_pow_gdNumSteps_sub_one_mul_gamma {γ δ : ℝ} (hγ₀ : 0 < γ) (hδ₀ : 0 < δ) :
    1 ≤ (1 + δ) ^ (gdNumSteps γ δ - 1) * γ := by
  have hlogδ : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  set N := Nat.ceil (Real.log (1 / γ) / Real.log (1 + δ))
  have hsub : gdNumSteps γ δ - 1 = N := by rw [gdNumSteps_def]; omega
  rw [hsub]
  have hle_N : Real.log (1 / γ) / Real.log (1 + δ) ≤ (N : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (1 / γ) ≤ Real.log ((1 + δ) ^ N) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlogδ).mp hle_N
  have hpow_ge : 1 / γ ≤ (1 + δ) ^ N :=
    (Real.log_le_log_iff (one_div_pos.mpr hγ₀) (pow_pos (by linarith) N)).mp hlog_le
  exact (div_le_iff₀ hγ₀).mp (by simpa only [one_div] using hpow_ge)

/-- Endpoint sequence `a_k` of the `(γ, δ)`-partition: `a_0 = 1`,
`a_k = 1 - (1 + δ)^(k - 1) * γ` for `1 ≤ k < m`, and `a_k = 0` for `k ≥ m`. -/
def gdEndpoint (γ δ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if k < gdNumSteps γ δ then 1 - (1 + δ) ^ (k - 1) * γ
  else 0

lemma gdEndpoint_def (γ δ : ℝ) (k : ℕ) :
    gdEndpoint γ δ k =
      if k = 0 then 1
      else if k < gdNumSteps γ δ then 1 - (1 + δ) ^ (k - 1) * γ
      else 0 := by rfl

@[simp]
lemma gdEndpoint_zero (γ δ : ℝ) : gdEndpoint γ δ 0 = 1 := by simp [gdEndpoint_def]

lemma gdEndpoint_of_ne_zero_of_lt {γ δ : ℝ} {k : ℕ} (hk0 : k ≠ 0) (hk : k < gdNumSteps γ δ) :
    gdEndpoint γ δ k = 1 - (1 + δ) ^ (k - 1) * γ := by simp [gdEndpoint_def, hk0, hk]

lemma gdEndpoint_one {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    gdEndpoint γ δ 1 = 1 - γ := by
  have hm : 2 ≤ gdNumSteps γ δ := two_le_gdNumSteps hγ₀ hγ₁ hδ₀
  have h1 : 1 < gdNumSteps γ δ := by omega
  simp [gdEndpoint_def, h1]

@[simp]
lemma gdEndpoint_numSteps (γ δ : ℝ) : gdEndpoint γ δ (gdNumSteps γ δ) = 0 := by
  have hm : gdNumSteps γ δ ≠ 0 := (gdNumSteps_pos γ δ).ne'
  simp [gdEndpoint_def, hm]

/-- Positivity `0 < a_k` of all interior endpoints `k < gdNumSteps γ δ`. -/
theorem gdEndpoint_pos {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {k : ℕ} (hk : k < gdNumSteps γ δ) : 0 < gdEndpoint γ δ k := by
  rw [gdEndpoint_def]
  split_ifs with hk0
  · exact zero_lt_one
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hlt := pow_lt_inv_gamma_of_lt_gdNumSteps hγ₀ hγ₁ hδ₀ hk1 hk
    linarith

lemma gdEndpoint_nonneg {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (k : ℕ) :
    0 ≤ gdEndpoint γ δ k := by
  by_cases hk : k < gdNumSteps γ δ
  · exact (gdEndpoint_pos hγ₀ hγ₁ hδ₀ hk).le
  · have hk0 : k ≠ 0 := by have := gdNumSteps_pos γ δ; omega
    simp [gdEndpoint_def, hk0, hk]

lemma gdEndpoint_le_one {γ δ : ℝ} (hγ₀ : 0 < γ) (hδ₀ : 0 < δ) (k : ℕ) :
    gdEndpoint γ δ k ≤ 1 := by
  rw [gdEndpoint_def]
  split_ifs with hk0 hk
  · exact le_rfl
  · have hpos : 0 ≤ (1 + δ) ^ (k - 1) * γ := mul_nonneg (pow_nonneg (by linarith) _) hγ₀.le
    linarith
  · exact zero_le_one

/-- Strict anti-monotonicity of `gdEndpoint γ δ` on `{0, ..., gdNumSteps γ δ}`. -/
theorem gdEndpoint_strictAnti {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ gdNumSteps γ δ) :
    gdEndpoint γ δ k < gdEndpoint γ δ j := by
  rcases eq_or_lt_of_le hk with rfl | hkm
  · rw [gdEndpoint_numSteps]; exact gdEndpoint_pos hγ₀ hγ₁ hδ₀ hjk
  · by_cases hj0 : j = 0
    · subst hj0
      rw [gdEndpoint_zero, gdEndpoint_of_ne_zero_of_lt hjk.ne' hkm]
      have hpos : 0 < (1 + δ) ^ (k - 1) * γ := mul_pos (pow_pos (by linarith) _) hγ₀
      linarith
    · have hk0 : k ≠ 0 := by omega
      rw [gdEndpoint_of_ne_zero_of_lt hk0 hkm, gdEndpoint_of_ne_zero_of_lt hj0 (hjk.trans hkm)]
      have hpow : (1 + δ) ^ (j - 1) < (1 + δ) ^ (k - 1) :=
        pow_lt_pow_right₀ (by linarith) (by omega)
      nlinarith

private lemma gdEndpoint_sub_le_of_pos {γ δ : ℝ} (hγ₀ : 0 < γ) (hδ₀ : 0 < δ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < gdNumSteps γ δ) :
    gdEndpoint γ δ k - gdEndpoint γ δ (k + 1) ≤ δ * (1 - gdEndpoint γ δ k) := by
  have hk0 : k ≠ 0 := by omega
  have h_ek : gdEndpoint γ δ k = 1 - (1 + δ) ^ (k - 1) * γ := gdEndpoint_of_ne_zero_of_lt hk0 hk₂
  have hpow : (1 + δ) ^ k = (1 + δ) ^ (k - 1) * (1 + δ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk₁, pow_succ]
  by_cases hk_next : k + 1 < gdNumSteps γ δ
  · have h_ek1 : gdEndpoint γ δ (k + 1) = 1 - (1 + δ) ^ k * γ := by
      simpa using gdEndpoint_of_ne_zero_of_lt (k := k + 1) (by omega) hk_next
    rw [h_ek, h_ek1, hpow]; ring_nf; exact le_rfl
  · have hkeq : k + 1 = gdNumSteps γ δ := by omega
    have h_ek1 : gdEndpoint γ δ (k + 1) = 0 := by rw [hkeq, gdEndpoint_numSteps]
    have hceil := one_le_pow_gdNumSteps_sub_one_mul_gamma hγ₀ hδ₀
    have hsub : gdNumSteps γ δ - 1 = k := by omega
    rw [hsub, hpow] at hceil
    rw [h_ek, h_ek1]; linarith

/-- Index of a cell in the `(γ, δ)`-partition of `[0, ∞)` with `m` geometric steps:
`eqOne` for `I_0 = {1}`, `low k` for `I_{k + 1} = [a_{k + 1}, a_k)`, and `high k` for
`J_{k + 1}`. -/
inductive GdCell (m : ℕ) : Type
  | eqOne : GdCell m
  | low (k : Fin m) : GdCell m
  | high (k : Fin m) : GdCell m
  deriving DecidableEq, Repr

/-- Equivalence between `GdCell m` and `Unit ⊕ Fin m ⊕ Fin m`. -/
def gdCellEquivSum (m : ℕ) : GdCell m ≃ Unit ⊕ Fin m ⊕ Fin m where
  toFun
    | .eqOne => Sum.inl ()
    | .low k => Sum.inr (Sum.inl k)
    | .high k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl () => .eqOne
    | Sum.inr (Sum.inl k) => .low k
    | Sum.inr (Sum.inr k) => .high k
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (k | k) <;> rfl

/-- Finite-type structure on `GdCell m` with `2 * m + 1` cells. -/
instance instFintypeGdCell (m : ℕ) : Fintype (GdCell m) :=
  Fintype.ofEquiv (Unit ⊕ Fin m ⊕ Fin m) (gdCellEquivSum m).symm

/-- Cardinality `2 * m + 1` of the cell index type `GdCell m`. -/
@[simp]
theorem card_gdCell (m : ℕ) : Fintype.card (GdCell m) = 2 * m + 1 := by
  rw [Fintype.card_congr (gdCellEquivSum m)]
  simp [two_mul, add_comm]

/-- Discrete measurable space on the finite cell type `GdCell m`. -/
instance instMeasurableSpaceGdCell (m : ℕ) : MeasurableSpace (GdCell m) := ⊤

/-- Discrete measurable space witness on `GdCell m`. -/
instance instDiscreteMeasurableSpaceGdCell (m : ℕ) : DiscreteMeasurableSpace (GdCell m) :=
  ⟨fun _ ↦ trivial⟩

/-- Signed integer rank of a cell in `GdCell m`, strictly increasing with the numerical order of
partition intervals: `low k ↦ -((k : ℤ) + 1)`, `eqOne ↦ 0`, and `high k ↦ (k : ℤ) + 1`. -/
def gdCellRank {m : ℕ} : GdCell m → ℤ
  | .low k => -((k.1 : ℤ) + 1)
  | .eqOne => 0
  | .high k => (k.1 : ℤ) + 1

@[simp]
lemma gdCellRank_low {m : ℕ} (k : Fin m) : gdCellRank (.low k) = -((k.1 : ℤ) + 1) := by rfl

@[simp]
lemma gdCellRank_eqOne {m : ℕ} : gdCellRank (.eqOne : GdCell m) = 0 := by rfl

@[simp]
lemma gdCellRank_high {m : ℕ} (k : Fin m) : gdCellRank (.high k) = (k.1 : ℤ) + 1 := by rfl

/-- Injectivity of `gdCellRank`. -/
theorem gdCellRank_injective {m : ℕ} : Function.Injective (@gdCellRank m) := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [gdCellRank] at h <;> try omega
  · rfl
  · congr 1; ext; omega
  · congr 1; ext; omega

/-- Monotone numerical-order equivalence `GdCell m ≃ Fin (2 * m + 1)` mapping cells from lowest to
highest interval: `low (m - 1) ↦ 0`, ..., `low 0 ↦ m - 1`, `eqOne ↦ m`, `high 0 ↦ m + 1`, ...,
`high (m - 1) ↦ 2 * m`. -/
def gdCellOrderEquiv (m : ℕ) : GdCell m ≃ Fin (2 * m + 1) where
  toFun
    | .low k => ⟨m - 1 - k.1, by omega⟩
    | .eqOne => ⟨m, by omega⟩
    | .high k => ⟨m + 1 + k.1, by omega⟩
  invFun i :=
    if hi : i.1 < m then .low ⟨m - 1 - i.1, by omega⟩
    else if hi_eq : i.1 = m then .eqOne
    else .high ⟨i.1 - (m + 1), by have := i.2; omega⟩
  left_inv c := by
    cases c with
    | low k =>
        have hk : k.1 < m := k.2
        have hlt : m - 1 - k.1 < m := by omega
        simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    | eqOne => simp
    | high k =>
        have hk : k.1 < m := k.2
        have hlt : ¬ (m + 1 + k.1 < m) := by omega
        have hne : m + 1 + k.1 ≠ m := by omega
        simp only [hlt, hne, ↓reduceDIte]; congr 1; ext; dsimp only; omega
  right_inv i := by
    have hi_bd : i.1 < 2 * m + 1 := i.2
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte]; ext; dsimp only; omega
    · by_cases heq : i.1 = m
      · simp only [heq, lt_irrefl, ↓reduceDIte]; ext; exact heq.symm
      · simp only [hi, heq, ↓reduceDIte]; ext; dsimp only; omega

@[simp]
lemma gdCellOrderEquiv_low {m : ℕ} (k : Fin m) :
    gdCellOrderEquiv m (.low k) = ⟨m - 1 - k.1, by omega⟩ := by rfl

@[simp]
lemma gdCellOrderEquiv_eqOne (m : ℕ) :
    gdCellOrderEquiv m .eqOne = ⟨m, by omega⟩ := by rfl

@[simp]
lemma gdCellOrderEquiv_high {m : ℕ} (k : Fin m) :
    gdCellOrderEquiv m (.high k) = ⟨m + 1 + k.1, by omega⟩ := by rfl

/-- Shifts `gdCellRank c` by `m` to recover `(gdCellOrderEquiv m c : ℕ)` in `ℤ`. -/
theorem coe_gdCellOrderEquiv_eq_gdCellRank_add {m : ℕ} (c : GdCell m) :
    ((gdCellOrderEquiv m c : ℕ) : ℤ) = gdCellRank c + (m : ℤ) := by
  cases c with
  | low k =>
      have hk : k.1 < m := k.2
      simp only [gdCellOrderEquiv_low, gdCellRank_low]; omega
  | eqOne => simp
  | high k =>
      simp only [gdCellOrderEquiv_high, gdCellRank_high]; omega

/-- Order equivalence between `gdCellOrderEquiv m` and `gdCellRank`. -/
@[simp]
theorem gdCellOrderEquiv_lt_iff {m : ℕ} {c₁ c₂ : GdCell m} :
    gdCellOrderEquiv m c₁ < gdCellOrderEquiv m c₂ ↔ gdCellRank c₁ < gdCellRank c₂ := by
  rw [Fin.lt_def, ← Int.ofNat_lt, coe_gdCellOrderEquiv_eq_gdCellRank_add,
    coe_gdCellOrderEquiv_eq_gdCellRank_add]
  omega

/-- Interval in `[0, ∞)` corresponding to cell `c : GdCell (gdNumSteps γ δ)` of the
`(γ, δ)`-partition. -/
def gdCellSet (γ δ : ℝ) : GdCell (gdNumSteps γ δ) → Set ℝ
  | .eqOne => {1}
  | .low k => Set.Ico (gdEndpoint γ δ (k.1 + 1)) (gdEndpoint γ δ k.1)
  | .high k =>
      if k.1 + 1 < gdNumSteps γ δ then
        Set.Ioc (1 / gdEndpoint γ δ k.1) (1 / gdEndpoint γ δ (k.1 + 1))
      else
        Set.Ioi (1 / gdEndpoint γ δ k.1)

lemma gdCellSet_eqOne (γ δ : ℝ) : gdCellSet γ δ .eqOne = {1} := by rfl

lemma gdCellSet_low (γ δ : ℝ) (k : Fin (gdNumSteps γ δ)) :
    gdCellSet γ δ (.low k) = Set.Ico (gdEndpoint γ δ (k.1 + 1)) (gdEndpoint γ δ k.1) := by rfl

lemma gdCellSet_high (γ δ : ℝ) (k : Fin (gdNumSteps γ δ)) :
    gdCellSet γ δ (.high k) =
      if k.1 + 1 < gdNumSteps γ δ then
        Set.Ioc (1 / gdEndpoint γ δ k.1) (1 / gdEndpoint γ δ (k.1 + 1))
      else
        Set.Ioi (1 / gdEndpoint γ δ k.1) := by rfl

/-- Finite collection `I_{γ, δ}` of intervals forming the `(γ, δ)`-partition of `[0, ∞)`. -/
def gdPartition (γ δ : ℝ) : Finset (Set ℝ) :=
  Finset.univ.image (gdCellSet γ δ)

lemma gdPartition_def (γ δ : ℝ) : gdPartition γ δ = Finset.univ.image (gdCellSet γ δ) := by rfl

/-- Borel measurability of every interval in `gdCellSet γ δ`. -/
theorem measurableSet_gdCellSet (γ δ : ℝ) (c : GdCell (gdNumSteps γ δ)) :
    MeasurableSet (gdCellSet γ δ c) := by
  cases c with
  | eqOne => exact measurableSet_singleton 1
  | low k => exact measurableSet_Ico
  | high k =>
      rw [gdCellSet_high]; split_ifs
      · exact measurableSet_Ioc
      · exact measurableSet_Ioi

private def gdExtendedCellSet (γ δ : ℝ) : GdCell (gdNumSteps γ δ) → Set ℝ
  | .eqOne => {1}
  | .low k =>
      if k.1 + 1 < gdNumSteps γ δ then
        Set.Ico (gdEndpoint γ δ (k.1 + 1)) (gdEndpoint γ δ k.1)
      else
        Set.Iio (gdEndpoint γ δ k.1)
  | .high k => gdCellSet γ δ (.high k)

private lemma measurableSet_gdExtendedCellSet (γ δ : ℝ) (c : GdCell (gdNumSteps γ δ)) :
    MeasurableSet (gdExtendedCellSet γ δ c) := by
  cases c with
  | eqOne => exact measurableSet_singleton 1
  | low k =>
      dsimp only [gdExtendedCellSet]; split_ifs
      · exact measurableSet_Ico
      · exact measurableSet_Iio
  | high k => exact measurableSet_gdCellSet γ δ (.high k)

private lemma gdExtendedCellSet_lt_of_rank_lt {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {c₁ c₂ : GdCell (gdNumSteps γ δ)} (hrank : gdCellRank c₁ < gdCellRank c₂)
    {x y : ℝ} (hx : x ∈ gdExtendedCellSet γ δ c₁) (hy : y ∈ gdExtendedCellSet γ δ c₂) :
    x < y := by
  have hx_lt_one_of_low : ∀ (k : Fin (gdNumSteps γ δ)) {z : ℝ},
      z ∈ gdExtendedCellSet γ δ (.low k) → z < gdEndpoint γ δ k.1 ∧ z < 1 := by
    intro k z hz
    dsimp only [gdExtendedCellSet] at hz
    split_ifs at hz with hk
    · exact ⟨hz.2, lt_of_lt_of_le hz.2 (gdEndpoint_le_one hγ₀ hδ₀ k.1)⟩
    · exact ⟨hz, lt_of_lt_of_le hz (gdEndpoint_le_one hγ₀ hδ₀ k.1)⟩
  have hy_gt_one_of_high : ∀ (k : Fin (gdNumSteps γ δ)) {z : ℝ},
      z ∈ gdExtendedCellSet γ δ (.high k) → 1 / gdEndpoint γ δ k.1 < z ∧ 1 < z := by
    intro k z hz
    dsimp only [gdExtendedCellSet, gdCellSet] at hz
    have ha_pos : 0 < gdEndpoint γ δ k.1 := gdEndpoint_pos hγ₀ hγ₁ hδ₀ k.2
    have ha_le : gdEndpoint γ δ k.1 ≤ 1 := gdEndpoint_le_one hγ₀ hδ₀ k.1
    have hone_le : 1 ≤ 1 / gdEndpoint γ δ k.1 := (le_div_iff₀ ha_pos).mpr (by linarith)
    split_ifs at hz with hk
    · exact ⟨hz.1, lt_of_le_of_lt hone_le hz.1⟩
    · exact ⟨hz, lt_of_le_of_lt hone_le hz⟩
  cases c₁ with
  | low k₁ =>
      cases c₂ with
      | low k₂ =>
          simp only [gdCellRank] at hrank
          have hk₂₁ : k₂.1 + 1 ≤ k₁.1 := by omega
          have hk₂_lt : k₂.1 + 1 < gdNumSteps γ δ := lt_of_le_of_lt hk₂₁ k₁.2
          have hx_lt := (hx_lt_one_of_low k₁ hx).1
          simp only [gdExtendedCellSet, hk₂_lt, ↓reduceIte] at hy
          have ha_le : gdEndpoint γ δ k₁.1 ≤ gdEndpoint γ δ (k₂.1 + 1) := by
            rcases eq_or_lt_of_le hk₂₁ with heq | hlt
            · rw [heq]
            · exact (gdEndpoint_strictAnti hγ₀ hγ₁ hδ₀ hlt k₁.2.le).le
          exact lt_of_lt_of_le (lt_of_lt_of_le hx_lt ha_le) hy.1
      | eqOne =>
          have hx_lt := (hx_lt_one_of_low k₁ hx).2
          have hy_eq : y = 1 := hy
          linarith
      | high k₂ => exact lt_trans (hx_lt_one_of_low k₁ hx).2 (hy_gt_one_of_high k₂ hy).2
  | eqOne =>
      cases c₂ with
      | low k₂ => simp only [gdCellRank] at hrank; omega
      | eqOne => simp only [gdCellRank, lt_self_iff_false] at hrank
      | high k₂ =>
          have hx_eq : x = 1 := hx
          have hy_gt := (hy_gt_one_of_high k₂ hy).2
          linarith
  | high k₁ =>
      cases c₂ with
      | low k₂ => simp only [gdCellRank] at hrank; omega
      | eqOne => simp only [gdCellRank] at hrank; omega
      | high k₂ =>
          simp only [gdCellRank] at hrank
          have hk₁₂ : k₁.1 + 1 ≤ k₂.1 := by omega
          have hk₁_lt : k₁.1 + 1 < gdNumSteps γ δ := lt_of_le_of_lt hk₁₂ k₂.2
          simp only [gdExtendedCellSet, gdCellSet, hk₁_lt, ↓reduceIte] at hx
          have hy_gt := (hy_gt_one_of_high k₂ hy).1
          have hdiv_le : 1 / gdEndpoint γ δ (k₁.1 + 1) ≤ 1 / gdEndpoint γ δ k₂.1 := by
            rcases eq_or_lt_of_le hk₁₂ with heq | hlt
            · rw [heq]
            · exact one_div_le_one_div_of_le (gdEndpoint_pos hγ₀ hγ₁ hδ₀ k₂.2)
                (gdEndpoint_strictAnti hγ₀ hγ₁ hδ₀ hlt k₂.2.le).le
          exact lt_of_le_of_lt (le_trans hx.2 hdiv_le) hy_gt

private lemma gdExtendedCellSet_disjoint {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {c₁ c₂ : GdCell (gdNumSteps γ δ)} (hne : c₁ ≠ c₂) :
    Disjoint (gdExtendedCellSet γ δ c₁) (gdExtendedCellSet γ δ c₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hr_ne : gdCellRank c₁ ≠ gdCellRank c₂ := fun h ↦ hne (gdCellRank_injective h)
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · exact (lt_irrefl x) (gdExtendedCellSet_lt_of_rank_lt hγ₀ hγ₁ hδ₀ hlt hx₁ hx₂)
  · exact (lt_irrefl x) (gdExtendedCellSet_lt_of_rank_lt hγ₀ hγ₁ hδ₀ hgt hx₂ hx₁)

private lemma gdCellSet_eq_gdExtended_inter_Ici {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (c : GdCell (gdNumSteps γ δ)) :
    gdCellSet γ δ c = gdExtendedCellSet γ δ c ∩ Set.Ici 0 := by
  cases c with
  | eqOne =>
      ext x
      simp only [gdCellSet, gdExtendedCellSet, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_Ici]
      exact ⟨fun hx ↦ ⟨hx, hx ▸ zero_le_one⟩, fun hx ↦ hx.1⟩
  | low k =>
      dsimp only [gdCellSet, gdExtendedCellSet]
      split_ifs with hk
      · ext x
        simp only [Set.mem_Ico, Set.mem_inter_iff, Set.mem_Ici]
        have ha_nn : 0 ≤ gdEndpoint γ δ (k.1 + 1) := gdEndpoint_nonneg hγ₀ hγ₁ hδ₀ (k.1 + 1)
        exact ⟨fun hx ↦ ⟨hx, ha_nn.trans hx.1⟩, fun hx ↦ hx.1⟩
      · have hkeq : k.1 + 1 = gdNumSteps γ δ := by omega
        ext x; simp [hkeq, gdEndpoint_numSteps, and_comm]
  | high k =>
      ext x
      simp only [gdExtendedCellSet, Set.mem_inter_iff, Set.mem_Ici]
      refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
      have hdiv_pos : 0 < 1 / gdEndpoint γ δ k.1 :=
        one_div_pos.mpr (gdEndpoint_pos hγ₀ hγ₁ hδ₀ k.2)
      rw [gdCellSet_high] at hx
      split_ifs at hx
      · exact (hdiv_pos.trans hx.1).le
      · exact (hdiv_pos.trans hx).le

/-- Strict numerical ordering of partition cells: when
`gdCellOrderEquiv _ c₁ < gdCellOrderEquiv _ c₂`, every point in `gdCellSet γ δ c₁` is strictly
less than every point in `gdCellSet γ δ c₂`. -/
theorem gdCellSet_lt_of_gdCellOrderEquiv_lt {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {c₁ c₂ : GdCell (gdNumSteps γ δ)}
    (hord : gdCellOrderEquiv (gdNumSteps γ δ) c₁ < gdCellOrderEquiv (gdNumSteps γ δ) c₂)
    {x y : ℝ} (hx : x ∈ gdCellSet γ δ c₁) (hy : y ∈ gdCellSet γ δ c₂) :
    x < y := by
  rw [gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c₁] at hx
  rw [gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c₂] at hy
  exact gdExtendedCellSet_lt_of_rank_lt hγ₀ hγ₁ hδ₀
    (gdCellOrderEquiv_lt_iff.mp hord) hx.1 hy.1

/-- Pairwise disjointness of the `(γ, δ)`-partition cells `gdCellSet γ δ`. -/
theorem pairwiseDisjoint_gdCellSet {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {c₁ c₂ : GdCell (gdNumSteps γ δ)} (hne : c₁ ≠ c₂) :
    Disjoint (gdCellSet γ δ c₁) (gdCellSet γ δ c₂) := by
  rw [gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c₁,
    gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c₂]
  exact (gdExtendedCellSet_disjoint hγ₀ hγ₁ hδ₀ hne).mono Set.inter_subset_left
    Set.inter_subset_left

/-- Maps each `x : ℝ` to its unique `(γ, δ)`-partition cell index in `GdCell (gdNumSteps γ δ)`
(extending `I_m = [0, a_{m - 1})` to `(-∞, a_{m - 1})` on `x < 0` so all fibers are Borel
intervals). -/
def gdCellIndex (γ δ : ℝ) (x : ℝ) : GdCell (gdNumSteps γ δ) := by
  classical
  exact
    if x < 1 then
      let S := (Finset.univ : Finset (Fin (gdNumSteps γ δ))).filter
        (fun k ↦ x < gdEndpoint γ δ k.1)
      if hS : S.Nonempty then .low (S.max' hS) else .eqOne
    else if x = 1 then
      .eqOne
    else
      let S := (Finset.univ : Finset (Fin (gdNumSteps γ δ))).filter
        (fun k ↦ 1 / gdEndpoint γ δ k.1 < x)
      if hS : S.Nonempty then .high (S.max' hS) else .eqOne

private lemma mem_gdExtendedCellSet_gdCellIndex (γ δ x : ℝ) :
    x ∈ gdExtendedCellSet γ δ (gdCellIndex γ δ x) := by
  classical
  let k₀ : Fin (gdNumSteps γ δ) := ⟨0, gdNumSteps_pos γ δ⟩
  unfold gdCellIndex
  by_cases hx1 : x < 1
  · simp only [hx1, ↓reduceIte]
    set S := (Finset.univ : Finset (Fin (gdNumSteps γ δ))).filter
      (fun k ↦ x < gdEndpoint γ δ k.1)
    have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by simpa [k₀]⟩⟩
    simp only [hS, ↓reduceDIte]
    set km := S.max' hS
    have hx_lt_km : x < gdEndpoint γ δ km.1 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    dsimp only [gdExtendedCellSet]
    split_ifs with hnext
    · refine ⟨?_, hx_lt_km⟩
      by_contra hnot; push Not at hnot
      let k' : Fin (gdNumSteps γ δ) := ⟨km.1 + 1, hnext⟩
      have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hnot⟩
      exact Nat.not_succ_le_self km.1 (Fin.le_def.mp (Finset.le_max' S k' hk'_mem))
    · exact hx_lt_km
  · simp only [hx1, ↓reduceIte]
    by_cases hxeq1 : x = 1
    · simp [hxeq1, gdExtendedCellSet]
    · simp only [hxeq1, ↓reduceIte]
      have hxgt1 : 1 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hxeq1)
      set S := (Finset.univ : Finset (Fin (gdNumSteps γ δ))).filter
        (fun k ↦ 1 / gdEndpoint γ δ k.1 < x)
      have hS : S.Nonempty :=
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by simpa [k₀] using hxgt1⟩⟩
      simp only [hS, ↓reduceDIte]
      set km := S.max' hS
      have hx_gt_km : 1 / gdEndpoint γ δ km.1 < x :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      dsimp only [gdExtendedCellSet, gdCellSet]
      split_ifs with hnext
      · refine ⟨hx_gt_km, ?_⟩
        by_contra hnot; push Not at hnot
        let k' : Fin (gdNumSteps γ δ) := ⟨km.1 + 1, hnext⟩
        have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hnot⟩
        exact Nat.not_succ_le_self km.1 (Fin.le_def.mp (Finset.le_max' S k' hk'_mem))
      · exact hx_gt_km

private lemma gdCellIndex_eq_iff_mem_gdExtendedCellSet {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    (x : ℝ) (c : GdCell (gdNumSteps γ δ)) :
    gdCellIndex γ δ x = c ↔ x ∈ gdExtendedCellSet γ δ c := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro rfl; exact mem_gdExtendedCellSet_gdCellIndex γ δ x
  · by_contra hne
    exact Set.disjoint_left.mp (gdExtendedCellSet_disjoint hγ₀ hγ₁ hδ₀ hne)
      (mem_gdExtendedCellSet_gdCellIndex γ δ x) hx

/-- For every `x ≥ 0`, `x` belongs to cell `c` of the `(γ, δ)`-partition iff
`gdCellIndex γ δ x = c`. -/
theorem mem_gdCellSet_iff_gdCellIndex_eq {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {x : ℝ} (hx : 0 ≤ x) (c : GdCell (gdNumSteps γ δ)) :
    x ∈ gdCellSet γ δ c ↔ gdCellIndex γ δ x = c := by
  rw [gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c,
    gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ x c]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-- The `(γ, δ)`-partition intervals cover `[0, ∞)`. -/
theorem iUnion_gdCellSet_eq_Ici {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    (⋃ c : GdCell (gdNumSteps γ δ), gdCellSet γ δ c) = Set.Ici 0 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici]
  refine ⟨?_, fun hx ↦ ⟨gdCellIndex γ δ x,
    (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx _).mpr rfl⟩⟩
  rintro ⟨c, hxc⟩
  rw [gdCellSet_eq_gdExtended_inter_Ici hγ₀ hγ₁ hδ₀ c] at hxc
  exact hxc.2

/-- Borel measurability of `gdCellIndex γ δ` for `γ ∈ (0, 1)` and `δ > 0`. -/
theorem measurable_gdCellIndex {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) :
    Measurable (gdCellIndex γ δ) := by
  intro s _
  have hs : gdCellIndex γ δ ⁻¹' s = ⋃ c ∈ s, gdCellIndex γ δ ⁻¹' {c} := by ext x; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun c _ ↦ ?_
  have hpre : gdCellIndex γ δ ⁻¹' {c} = gdExtendedCellSet γ δ c := by
    ext x; exact gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ x c
  rw [hpre]; exact measurableSet_gdExtendedCellSet γ δ c

private lemma lt_one_iff_gdCellIndex_mem_range_low {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (x : ℝ) :
    x < 1 ↔ gdCellIndex γ δ x ∈ Set.range GdCell.low := by
  constructor
  · intro hx1
    have hmem := mem_gdExtendedCellSet_gdCellIndex γ δ x
    cases hcell : gdCellIndex γ δ x with
    | low k => exact ⟨k, rfl⟩
    | eqOne =>
        rw [hcell] at hmem
        have hxeq : x = 1 := hmem
        linarith
    | high k =>
        rw [hcell] at hmem
        dsimp only [gdExtendedCellSet, gdCellSet] at hmem
        have ha_pos : 0 < gdEndpoint γ δ k.1 := gdEndpoint_pos hγ₀ hγ₁ hδ₀ k.2
        have ha_le : gdEndpoint γ δ k.1 ≤ 1 := gdEndpoint_le_one hγ₀ hδ₀ k.1
        have hone_le : 1 ≤ 1 / gdEndpoint γ δ k.1 := (le_div_iff₀ ha_pos).mpr (by linarith)
        split_ifs at hmem
        · linarith [hmem.1]
        · simp only [Set.mem_Ioi] at hmem; linarith
  · rintro ⟨k, hk⟩
    have hmem : x ∈ gdExtendedCellSet γ δ (.low k) :=
      (gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ x (.low k)).mp hk.symm
    dsimp only [gdExtendedCellSet] at hmem
    have ha_le : gdEndpoint γ δ k.1 ≤ 1 := gdEndpoint_le_one hγ₀ hδ₀ k.1
    split_ifs at hmem
    · exact lt_of_lt_of_le hmem.2 ha_le
    · exact lt_of_lt_of_le hmem ha_le

/-- Cell diameter bound on `[0, 1]`: if `x, y ∈ [0, 1]` lie in the same `(γ, δ)`-partition cell,
then `|x - y| ≤ γ` when `x` lies in `I_1 = [1 - γ, 1)` (i.e. `gdCellIndex γ δ x = .low 0`), and
`|x - y| ≤ (1 - x) * δ` otherwise. -/
theorem abs_sub_le_of_gdCellIndex_eq {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hcell : gdCellIndex γ δ x = gdCellIndex γ δ y) :
    |x - y| ≤
      if gdCellIndex γ δ x = GdCell.low ⟨0, gdNumSteps_pos γ δ⟩ then γ else (1 - x) * δ := by
  cases hc : gdCellIndex γ δ x with
  | eqOne =>
      have hxc : x = 1 := (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx.1 .eqOne).mpr hc
      have hyc : y = 1 :=
        (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hy.1 .eqOne).mpr (hcell.symm.trans hc)
      simp [hxc, hyc]
  | high k =>
      exfalso
      have hxc : x ∈ gdCellSet γ δ (.high k) :=
        (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx.1 (.high k)).mpr hc
      rw [gdCellSet_high] at hxc
      have ha_pos : 0 < gdEndpoint γ δ k.1 := gdEndpoint_pos hγ₀ hγ₁ hδ₀ k.2
      have ha_le : gdEndpoint γ δ k.1 ≤ 1 := gdEndpoint_le_one hγ₀ hδ₀ k.1
      have hone_le : 1 ≤ 1 / gdEndpoint γ δ k.1 := (le_div_iff₀ ha_pos).mpr (by linarith)
      split_ifs at hxc
      · linarith [hx.2, hxc.1]
      · simp only [Set.mem_Ioi] at hxc; linarith [hx.2, hxc]
  | low k =>
      have hxc : x ∈ gdCellSet γ δ (.low k) :=
        (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx.1 (.low k)).mpr hc
      have hyc : y ∈ gdCellSet γ δ (.low k) :=
        (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hy.1 (.low k)).mpr (hcell.symm.trans hc)
      rw [gdCellSet_low] at hxc hyc
      by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, gdNumSteps_pos γ δ⟩ := Fin.ext hk0
        simp only [hkeq, ↓reduceIte]
        rw [hk0, gdEndpoint_zero, gdEndpoint_one hγ₀ hγ₁ hδ₀] at hxc hyc
        rw [abs_le]; exact ⟨by linarith [hxc.1, hyc.2], by linarith [hxc.2, hyc.1]⟩
      · have hkne : GdCell.low k ≠ GdCell.low ⟨0, gdNumSteps_pos γ δ⟩ := by
          intro h; injection h with hfin; exact hk0 (congrArg Fin.val hfin)
        simp only [hkne, ↓reduceIte]
        have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk0
        have hwidth := gdEndpoint_sub_le_of_pos hγ₀ hδ₀ hk1 k.2
        have habs : |x - y| ≤ gdEndpoint γ δ k.1 - gdEndpoint γ δ (k.1 + 1) := by
          rw [abs_le]; exact ⟨by linarith [hxc.1, hyc.2], by linarith [hxc.2, hyc.1]⟩
        have hmono : δ * (1 - gdEndpoint γ δ k.1) ≤ (1 - x) * δ := by nlinarith [hxc.2]
        exact habs.trans (hwidth.trans hmono)

private lemma inv_bounds_of_mem_gdCellSet_high {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {k : Fin (gdNumSteps γ δ)} {z : ℝ} (hz : z ∈ gdCellSet γ δ (.high k)) :
    0 < z ∧ gdEndpoint γ δ (k.1 + 1) ≤ z⁻¹ ∧ z⁻¹ < gdEndpoint γ δ k.1 := by
  rw [gdCellSet_high] at hz
  have ha_pos : 0 < gdEndpoint γ δ k.1 := gdEndpoint_pos hγ₀ hγ₁ hδ₀ k.2
  have hdiv_pos : 0 < 1 / gdEndpoint γ δ k.1 := one_div_pos.mpr ha_pos
  split_ifs at hz with hk_next
  · have hz_pos : 0 < z := hdiv_pos.trans hz.1
    have ha1_pos : 0 < gdEndpoint γ δ (k.1 + 1) := gdEndpoint_pos hγ₀ hγ₁ hδ₀ hk_next
    have hge : gdEndpoint γ δ (k.1 + 1) ≤ z⁻¹ := by
      simpa only [one_div] using
        (le_one_div ha1_pos hz_pos).mpr (by simpa only [one_div] using hz.2)
    have hlt : z⁻¹ < gdEndpoint γ δ k.1 := by
      simpa only [one_div] using (one_div_lt hz_pos ha_pos).mpr hz.1
    exact ⟨hz_pos, hge, hlt⟩
  · simp only [Set.mem_Ioi] at hz
    have hz_pos : 0 < z := hdiv_pos.trans hz
    have hkeq : k.1 + 1 = gdNumSteps γ δ := by omega
    have hge : gdEndpoint γ δ (k.1 + 1) ≤ z⁻¹ := by
      rw [hkeq, gdEndpoint_numSteps]; exact inv_nonneg.mpr hz_pos.le
    have hlt : z⁻¹ < gdEndpoint γ δ k.1 := by
      simpa only [one_div] using (one_div_lt hz_pos ha_pos).mpr hz
    exact ⟨hz_pos, hge, hlt⟩

end GdPartition

/-! ### 2. `(γ, δ)`-Discretization and Discretization Error Bounds -/

section GdDiscretization

variable {Ω : Type*}

/-- Sub-`σ`-algebra `σ(I_{γ, δ}(R))` generated by the `(γ, δ)`-partition cell index of `R`. -/
@[instance_reducible]
def gdSigmaAlgebra (γ δ : ℝ) (R : Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun x ↦ gdCellIndex γ δ (R x)) inferInstance

/-- Measurability of the event `{x | R x < 1}` with respect to `gdSigmaAlgebra γ δ R`. -/
theorem measurableSet_lt_one_gdSigmaAlgebra {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ) (R : Ω → ℝ) :
    MeasurableSet[gdSigmaAlgebra γ δ R] {x : Ω | R x < 1} := by
  refine ⟨Set.range GdCell.low, trivial, ?_⟩
  ext x
  exact (lt_one_iff_gdCellIndex_mem_range_low hγ₀ hγ₁ hδ₀ (R x)).symm

variable [m₀ : MeasurableSpace Ω]

/-- `(γ, δ)`-discretization `E_Q[R | I_{γ, δ}(R)]` of a random variable `R` under `Q`. -/
def gdDiscretize (γ δ : ℝ) (Q : Measure Ω) (R : Ω → ℝ) : Ω → ℝ :=
  Q[R | gdSigmaAlgebra γ δ R]

lemma gdDiscretize_def (γ δ : ℝ) (Q : Measure Ω) (R : Ω → ℝ) :
    gdDiscretize γ δ Q R = Q[R | gdSigmaAlgebra γ δ R] := by rfl

/-- Cell-wise conditional mean `(∫_{I_{γ, δ}(R) = c} R dQ) / Q(I_{γ, δ}(R) = c)` (with `0` on
zero-probability cells). -/
def gdCellMean (γ δ : ℝ) (Q : Measure Ω) (R : Ω → ℝ) (c : GdCell (gdNumSteps γ δ)) : ℝ :=
  (∫ x in {x | gdCellIndex γ δ (R x) = c}, R x ∂Q) /
    Q.real {x | gdCellIndex γ δ (R x) = c}

lemma gdSigmaAlgebra_le {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {R : Ω → ℝ} (hR : Measurable R) : gdSigmaAlgebra γ δ R ≤ m₀ :=
  ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hR).comap_le

private lemma measure_eq_zero_of_setIntegral_eq_zero_pos {Q : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → ℝ} (hf_int : IntegrableOn f E Q)
    (hf_pos : ∀ x ∈ E, 0 < f x) (hint_zero : ∫ x in E, f x ∂Q = 0) :
    Q E = 0 := by
  have hnn : 0 ≤ᵐ[Q.restrict E] f :=
    (ae_restrict_iff' hE).mpr (ae_of_all Q fun x hx ↦ (hf_pos x hx).le)
  have hae_zero : f =ᵐ[Q.restrict E] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hint_zero
  have hae_zero' : ∀ᵐ x ∂Q, x ∈ E → f x = 0 := (ae_restrict_iff' hE).mp hae_zero
  have hae_not_mem : ∀ᵐ x ∂Q, x ∉ E := by
    filter_upwards [hae_zero'] with x hx hxE using (hf_pos x hxE).ne' (hx hxE)
  rw [ae_iff] at hae_not_mem
  simpa using hae_not_mem

/-- Explicit cell-mean representation: `gdDiscretize γ δ Q R` agrees `Q`-almost everywhere with
`x ↦ gdCellMean γ δ Q R (gdCellIndex γ δ (R x))`. -/
theorem gdDiscretize_ae_eq_gdCellMean {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    gdDiscretize γ δ Q R =ᵐ[Q] fun x ↦ gdCellMean γ δ Q R (gdCellIndex γ δ (R x)) := by
  classical
  have hm : gdSigmaAlgebra γ δ R ≤ m₀ := gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable
  let idx : Ω → GdCell (gdNumSteps γ δ) := fun x ↦ gdCellIndex γ δ (R x)
  let g : Ω → ℝ := fun x ↦ gdCellMean γ δ Q R (idx x)
  have hidx_m : @Measurable Ω (GdCell (gdNumSteps γ δ)) (gdSigmaAlgebra γ δ R) _ idx :=
    @Measurable.of_comap_le _ _ (gdSigmaAlgebra γ δ R) _ idx le_rfl
  have hg_sm : StronglyMeasurable[gdSigmaAlgebra γ δ R] g :=
    ((measurable_of_countable (gdCellMean γ δ Q R)).comp hidx_m).stronglyMeasurable
  have hg_meas : Measurable g := (hg_sm.mono hm).measurable
  have hg_int : Integrable g Q := by
    let B : ℝ := ∑ c : GdCell (gdNumSteps γ δ), |gdCellMean γ δ Q R c|
    refine Integrable.of_bound hg_meas.aestronglyMeasurable B (ae_of_all Q fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun c ↦ |gdCellMean γ δ Q R c|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (idx x))
  symm
  rw [gdDiscretize_def]
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hR.integrable
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable
  intro s hs _
  obtain ⟨T, _, rfl⟩ := hs
  let E : GdCell (gdNumSteps γ δ) → Set Ω := fun c ↦ {x | idx x = c}
  have hE_meas : ∀ c, MeasurableSet (E c) := fun c ↦ hm (E c) ⟨{c}, trivial, rfl⟩
  have hE_disj : (T.toFinset : Set (GdCell (gdNumSteps γ δ))).PairwiseDisjoint E := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hT_eq : idx ⁻¹' T = ⋃ c ∈ T.toFinset, E c := by ext x; simp [E]
  rw [hT_eq,
    integral_biUnion_finset T.toFinset (fun c _ ↦ hE_meas c) hE_disj
      (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset T.toFinset (fun c _ ↦ hE_meas c) hE_disj
      (fun _ _ ↦ hR.integrable.integrableOn)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hconst : ∫ x in E c, g x ∂Q = ∫ x in E c, gdCellMean γ δ Q R c ∂Q :=
    setIntegral_congr_fun (hE_meas c) fun x hx ↦ by
      have hx' : idx x = c := hx; dsimp only [g]; rw [hx']
  rw [hconst, setIntegral_const, smul_eq_mul, gdCellMean]
  change Q.real (E c) * ((∫ x in E c, R x ∂Q) / Q.real (E c)) = ∫ x in E c, R x ∂Q
  by_cases hzero : Q.real (E c) = 0
  · rw [hzero, zero_mul]
    have hQE : Q (E c) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top Q (E c))
    simp [Measure.restrict_eq_zero.mpr hQE]
  · exact mul_div_cancel₀ _ hzero

/-- The `(γ, δ)`-discretization of a valid ratio is a valid ratio. -/
theorem isValidRatio_gdDiscretize {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    IsValidRatio Q (gdDiscretize γ δ Q R) :=
  hR.condExp (gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable)

/-- `(γ, δ)`-discretization preserves the TV functional:
`tvFunctional Q (gdDiscretize γ δ Q R) = tvFunctional Q R`. -/
theorem tvFunctional_gdDiscretize {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    tvFunctional Q (gdDiscretize γ δ Q R) = tvFunctional Q R :=
  tvFunctional_condExp_eq hR (gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable)
    (measurableSet_lt_one_gdSigmaAlgebra hγ₀ hγ₁ hδ₀ R)

/-- Almost-sure equivalence of `{R < 1}` and `{gdDiscretize γ δ Q R < 1}`. -/
theorem ae_eq_lt_one_gdDiscretize {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    ({x | R x < 1} : Set Ω) =ᵐ[Q] {x | gdDiscretize γ δ Q R x < 1} :=
  ae_eq_lt_one_condExp hR (gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable)
    (measurableSet_lt_one_gdSigmaAlgebra hγ₀ hγ₁ hδ₀ R)

private lemma measure_gdCellIndex_ne_eq_zero {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R)
    {c₁ c₂ : GdCell (gdNumSteps γ δ)} (hne : c₁ ≠ c₂) :
    Q {x | gdCellIndex γ δ (R x) = c₁ ∧
        gdCellIndex γ δ (gdDiscretize γ δ Q R x) = c₂} = 0 := by
  have hm : gdSigmaAlgebra γ δ R ≤ m₀ := gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable
  let discR := gdDiscretize γ δ Q R
  have hdiscR_int : Integrable discR Q := integrable_condExp
  have hE₁_m : MeasurableSet[gdSigmaAlgebra γ δ R] {x | gdCellIndex γ δ (R x) = c₁} :=
    ⟨{c₁}, trivial, rfl⟩
  have hdiscR_m : @Measurable Ω ℝ (gdSigmaAlgebra γ δ R) _ discR :=
    stronglyMeasurable_condExp.measurable
  have hE₂_m : MeasurableSet[gdSigmaAlgebra γ δ R] {x | gdCellIndex γ δ (discR x) = c₂} :=
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hdiscR_m) (t := {c₂}) trivial
  let E : Set Ω := {x | gdCellIndex γ δ (R x) = c₁ ∧ gdCellIndex γ δ (discR x) = c₂}
  have hE_m : MeasurableSet[gdSigmaAlgebra γ δ R] E := hE₁_m.inter hE₂_m
  have hE : MeasurableSet E := hm E hE_m
  have hrank_ne : gdCellRank c₁ ≠ gdCellRank c₂ := fun h ↦ hne (gdCellRank_injective h)
  rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
  · refine measure_eq_zero_of_setIntegral_eq_zero_pos hE
      (f := fun x ↦ discR x - R x) (hdiscR_int.sub hR.integrable).integrableOn ?_ ?_
    · intro x hx
      have hx₁ := (gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ (R x) c₁).mp hx.1
      have hx₂ := (gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ (discR x) c₂).mp hx.2
      linarith [gdExtendedCellSet_lt_of_rank_lt hγ₀ hγ₁ hδ₀ hlt hx₁ hx₂]
    · rw [integral_sub hdiscR_int.integrableOn hR.integrable.integrableOn]
      change (∫ x in E, Q[R | gdSigmaAlgebra γ δ R] x ∂Q) - ∫ x in E, R x ∂Q = 0
      rw [setIntegral_condExp hm hR.integrable hE_m, sub_self]
  · refine measure_eq_zero_of_setIntegral_eq_zero_pos hE
      (f := fun x ↦ R x - discR x) (hR.integrable.sub hdiscR_int).integrableOn ?_ ?_
    · intro x hx
      have hx₁ := (gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ (R x) c₁).mp hx.1
      have hx₂ := (gdCellIndex_eq_iff_mem_gdExtendedCellSet hγ₀ hγ₁ hδ₀ (discR x) c₂).mp hx.2
      linarith [gdExtendedCellSet_lt_of_rank_lt hγ₀ hγ₁ hδ₀ hgt hx₂ hx₁]
    · rw [integral_sub hR.integrable.integrableOn hdiscR_int.integrableOn]
      change (∫ x in E, R x ∂Q) - ∫ x in E, Q[R | gdSigmaAlgebra γ δ R] x ∂Q = 0
      rw [setIntegral_condExp hm hR.integrable hE_m, sub_self]

/-- Almost-sure cell preservation under `(γ, δ)`-discretization: for every cell `c`,
`{x | gdCellIndex γ δ (R x) = c} =ᵐ[Q] {x | gdCellIndex γ δ (gdDiscretize γ δ Q R x) = c}`. -/
theorem ae_eq_gdCellIndex_gdDiscretize {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R)
    (c : GdCell (gdNumSteps γ δ)) :
    ({x | gdCellIndex γ δ (R x) = c} : Set Ω) =ᵐ[Q]
      {x | gdCellIndex γ δ (gdDiscretize γ δ Q R x) = c} := by
  let discR := gdDiscretize γ δ Q R
  let A : Set Ω := {x | gdCellIndex γ δ (R x) = c}
  let B : Set Ω := {x | gdCellIndex γ δ (discR x) = c}
  have hAB : Q (A \ B) = 0 := by
    have hsub : A \ B ⊆ ⋃ c' ∈ (Finset.univ.erase c),
        {x | gdCellIndex γ δ (R x) = c ∧ gdCellIndex γ δ (discR x) = c'} := by
      intro x hx
      simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq] at hx
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
      exact ⟨gdCellIndex γ δ (discR x), hx.2, hx.1, rfl⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_)
    exact fun c' hc' ↦
      measure_gdCellIndex_ne_eq_zero hγ₀ hγ₁ hδ₀ hR (Finset.ne_of_mem_erase hc').symm
  have hBA : Q (B \ A) = 0 := by
    have hsub : B \ A ⊆ ⋃ c' ∈ (Finset.univ.erase c),
        {x | gdCellIndex γ δ (R x) = c' ∧ gdCellIndex γ δ (discR x) = c} := by
      intro x hx
      simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq] at hx
      simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
      exact ⟨gdCellIndex γ δ (R x), hx.2, rfl, hx.1⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_)
    exact fun c' hc' ↦
      measure_gdCellIndex_ne_eq_zero hγ₀ hγ₁ hδ₀ hR (Finset.ne_of_mem_erase hc')
  rw [MeasureTheory.ae_eq_set]
  exact ⟨hAB, hBA⟩

/-- Pointwise almost-everywhere equality of cell indices:
`gdCellIndex γ δ (gdDiscretize γ δ Q R x) = gdCellIndex γ δ (R x)` for `Q`-almost every `x`. -/
theorem ae_gdCellIndex_gdDiscretize_eq {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    ∀ᵐ x ∂Q, gdCellIndex γ δ (gdDiscretize γ δ Q R x) = gdCellIndex γ δ (R x) := by
  have hall : ∀ c : GdCell (gdNumSteps γ δ),
      ∀ᵐ x ∂Q, gdCellIndex γ δ (R x) = c ↔
        gdCellIndex γ δ (gdDiscretize γ δ Q R x) = c := by
    intro c
    filter_upwards [ae_eq_gdCellIndex_gdDiscretize hγ₀ hγ₁ hδ₀ hR c] with x hx
    exact hx
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with x hx using (hx (gdCellIndex γ δ (R x))).mp rfl

/-- Almost-sure interval membership preservation: for every cell `c`,
`{x | R x ∈ gdCellSet γ δ c} =ᵐ[Q] {x | gdDiscretize γ δ Q R x ∈ gdCellSet γ δ c}`. -/
theorem ae_eq_mem_gdCellSet_gdDiscretize {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R)
    (c : GdCell (gdNumSteps γ δ)) :
    ({x | R x ∈ gdCellSet γ δ c} : Set Ω) =ᵐ[Q]
      {x | gdDiscretize γ δ Q R x ∈ gdCellSet γ δ c} := by
  have hdiscR : IsValidRatio Q (gdDiscretize γ δ Q R) := isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ hR
  filter_upwards [hR.ae_nonneg, hdiscR.ae_nonneg,
    ae_gdCellIndex_gdDiscretize_eq hγ₀ hγ₁ hδ₀ hR] with x hxR hx_discR hcell
  rw [mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hxR c,
    mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx_discR c, hcell]

/-- Discretization error on `{R < 1}`:
`∫ x in {x | R x < 1}, |R x - gdDiscretize γ δ Q R x| ∂Q ≤ γ + δ * tvFunctional Q R`. -/
theorem setIntegral_abs_sub_gdDiscretize_lt_one_le {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    ∫ x in {x | R x < 1}, |R x - gdDiscretize γ δ Q R x| ∂Q ≤ γ + δ * tvFunctional Q R := by
  let discR := gdDiscretize γ δ Q R
  have hdiscR : IsValidRatio Q discR := isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ hR
  let S : Set Ω := {x | R x < 1}
  have hS : MeasurableSet S := hR.measurable measurableSet_Iio
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hpos_int : Integrable (fun x ↦ max (1 - R x) 0) Q := (h1.sub hR.integrable).pos_part
  have hmaj_int : Integrable (fun x ↦ γ + δ * max (1 - R x) 0) Q :=
    (integrable_const γ).add (hpos_int.const_mul δ)
  have hdiff_int : Integrable (fun x ↦ |R x - discR x|) Q :=
    (hR.integrable.sub hdiscR.integrable).abs
  have hae_le : ∀ᵐ x ∂Q.restrict S, |R x - discR x| ≤ γ + δ * max (1 - R x) 0 := by
    rw [ae_restrict_iff' hS]
    filter_upwards [hR.ae_nonneg, hdiscR.ae_nonneg,
      ae_gdCellIndex_gdDiscretize_eq hγ₀ hγ₁ hδ₀ hR] with x hxR hx_discR hcell hxS
    have hxR_lt : R x < 1 := hxS
    have hx_discR_lt : discR x < 1 := by
      rw [lt_one_iff_gdCellIndex_mem_range_low hγ₀ hγ₁ hδ₀, hcell]
      exact (lt_one_iff_gdCellIndex_mem_range_low hγ₀ hγ₁ hδ₀ (R x)).mp hxR_lt
    have hbd := abs_sub_le_of_gdCellIndex_eq hγ₀ hγ₁ hδ₀ ⟨hxR, hxR_lt.le⟩
      ⟨hx_discR, hx_discR_lt.le⟩ hcell.symm
    rw [max_eq_left (by linarith : 0 ≤ 1 - R x)]
    split_ifs at hbd
    · nlinarith
    · linarith
  calc
    ∫ x in S, |R x - discR x| ∂Q
        ≤ ∫ x in S, (γ + δ * max (1 - R x) 0) ∂Q :=
      integral_mono_ae hdiff_int.integrableOn hmaj_int.integrableOn hae_le
    _ ≤ ∫ x, (γ + δ * max (1 - R x) 0) ∂Q :=
      setIntegral_le_integral hmaj_int (ae_of_all Q fun x ↦ by
        simp only [Pi.zero_apply]
        have hm : 0 ≤ max (1 - R x) 0 := le_max_right _ _
        nlinarith)
    _ = γ + δ * tvFunctional Q R := by
      rw [integral_add (integrable_const γ) (hpos_int.const_mul δ), integral_const,
        probReal_univ (μ := Q), smul_eq_mul, one_mul, integral_const_mul, tvFunctional_def]

/-- Weighted reciprocal discretization error on `{1 ≤ R}`:
`∫ x in {x | 1 ≤ R x}, |(R x)⁻¹ - (gdDiscretize γ δ Q R x)⁻¹| * R x ∂Q ≤ γ + δ * tvFunctional Q R`.
-/
theorem setIntegral_abs_inv_sub_gdDiscretize_ge_one_le {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    ∫ x in {x | 1 ≤ R x}, |(R x)⁻¹ - (gdDiscretize γ δ Q R x)⁻¹| * R x ∂Q ≤
      γ + δ * tvFunctional Q R := by
  let discR := gdDiscretize γ δ Q R
  have hdiscR : IsValidRatio Q discR := isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ hR
  let H : Set Ω := {x | 1 ≤ R x}
  have hH : MeasurableSet H := hR.measurable measurableSet_Ici
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hpos_int : Integrable (fun x ↦ max (R x - 1) 0) Q := (hR.integrable.sub h1).pos_part
  have hmaj_int : Integrable (fun x ↦ γ * R x + δ * max (R x - 1) 0) Q :=
    (hR.integrable.const_mul γ).add (hpos_int.const_mul δ)
  have hfun_meas : Measurable (fun x ↦ |(R x)⁻¹ - (discR x)⁻¹| * R x) :=
    (continuous_abs.measurable.comp (hR.measurable.inv.sub hdiscR.measurable.inv)).mul
      hR.measurable
  have hae_pt : ∀ᵐ x ∂Q, x ∈ H →
      |(R x)⁻¹ - (discR x)⁻¹| * R x ≤ γ * R x + δ * max (R x - 1) 0 := by
    filter_upwards [hR.ae_nonneg, hdiscR.ae_nonneg,
      ae_gdCellIndex_gdDiscretize_eq hγ₀ hγ₁ hδ₀ hR] with x hxR hx_discR hcell hxH
    have hx1 : 1 ≤ R x := hxH
    have hx_pos : 0 < R x := lt_of_lt_of_le zero_lt_one hx1
    have hmax_nn : 0 ≤ max (R x - 1) 0 := le_max_right _ _
    cases hidx : gdCellIndex γ δ (R x) with
    | low k =>
        exfalso
        linarith [(lt_one_iff_gdCellIndex_mem_range_low hγ₀ hγ₁ hδ₀ (R x)).mpr ⟨k, hidx.symm⟩]
    | eqOne =>
        have hRx1 : R x = 1 := (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hxR .eqOne).mpr hidx
        have hdiscRx1 : discR x = 1 :=
          (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx_discR .eqOne).mpr (hcell.trans hidx)
        rw [hRx1, hdiscRx1]
        simp only [inv_one, sub_self, abs_zero, max_self, mul_zero, add_zero, mul_one]
        exact hγ₀.le
    | high k =>
        have hR_bds := inv_bounds_of_mem_gdCellSet_high hγ₀ hγ₁ hδ₀
          ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hxR (.high k)).mpr hidx)
        have hdiscR_bds := inv_bounds_of_mem_gdCellSet_high hγ₀ hγ₁ hδ₀
          ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hx_discR (.high k)).mpr
            (hcell.trans hidx))
        have habs_inv : |(R x)⁻¹ - (discR x)⁻¹| ≤
            gdEndpoint γ δ k.1 - gdEndpoint γ δ (k.1 + 1) := by
          rw [abs_le]
          exact ⟨by linarith [hR_bds.2.1, hdiscR_bds.2.2],
            by linarith [hR_bds.2.2, hdiscR_bds.2.1]⟩
        by_cases hk0 : k.1 = 0
        · rw [hk0, gdEndpoint_zero, gdEndpoint_one hγ₀ hγ₁ hδ₀] at habs_inv
          have hmul : |(R x)⁻¹ - (discR x)⁻¹| * R x ≤ γ * R x :=
            mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
          nlinarith
        · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk0
          have hwidth := gdEndpoint_sub_le_of_pos hγ₀ hδ₀ hk1 k.2
          have hinv_bd : |(R x)⁻¹ - (discR x)⁻¹| ≤ δ * (1 - (R x)⁻¹) :=
            habs_inv.trans (hwidth.trans (by nlinarith [hR_bds.2.2]))
          have hmul : |(R x)⁻¹ - (discR x)⁻¹| * R x ≤ δ * (1 - (R x)⁻¹) * R x :=
            mul_le_mul_of_nonneg_right hinv_bd hx_pos.le
          have hident : δ * (1 - (R x)⁻¹) * R x = δ * max (R x - 1) 0 := by
            rw [max_eq_left (by linarith : 0 ≤ R x - 1)]
            have hne : R x ≠ 0 := hx_pos.ne'
            field_simp [hne]
          rw [hident] at hmul; nlinarith
  have hae_restrict : ∀ᵐ x ∂Q.restrict H,
      |(R x)⁻¹ - (discR x)⁻¹| * R x ≤ γ * R x + δ * max (R x - 1) 0 :=
    (ae_restrict_iff' hH).mpr hae_pt
  have hlhs_int : IntegrableOn (fun x ↦ |(R x)⁻¹ - (discR x)⁻¹| * R x) H Q := by
    refine hmaj_int.integrableOn.mono' hfun_meas.aestronglyMeasurable ?_
    filter_upwards [hae_restrict, ae_restrict_of_ae hR.ae_nonneg] with x hx hxR
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hxR)]
    exact hx
  calc
    ∫ x in H, |(R x)⁻¹ - (discR x)⁻¹| * R x ∂Q
        ≤ ∫ x in H, (γ * R x + δ * max (R x - 1) 0) ∂Q :=
      integral_mono_ae hlhs_int hmaj_int.integrableOn hae_restrict
    _ ≤ ∫ x, (γ * R x + δ * max (R x - 1) 0) ∂Q :=
      setIntegral_le_integral hmaj_int (by
        filter_upwards [hR.ae_nonneg] with x hxR
        simp only [Pi.zero_apply]
        have hm : 0 ≤ max (R x - 1) 0 := le_max_right _ _
        nlinarith)
    _ = γ * (∫ x, R x ∂Q) + δ * (∫ x, max (R x - 1) 0 ∂Q) := by
      rw [integral_add (hR.integrable.const_mul γ) (hpos_int.const_mul δ),
        integral_const_mul, integral_const_mul]
    _ ≤ γ + δ * tvFunctional Q R := by
      nlinarith [hR.integral_le_one, hR.integral_posPart_sub_le_tvFunctional]

end GdDiscretization

end Papers.arxiv_2503_11099
