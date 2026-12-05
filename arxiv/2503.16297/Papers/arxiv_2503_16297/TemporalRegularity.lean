module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie and Elisa Iacomini,
   "Aging and mortality of persons with HIV: a novel Kalman Filtering and DMD framework",
   arXiv:2503.16297v1, https://arxiv.org/abs/2503.16297v1. Original paper copyright (c) 2025
   Alex Viguerie and Elisa Iacomini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2503_16297.NonnegDMD

/-!
# Temporal Regularity, Nonvanishing of Nonnegative DMD, and Perron–Frobenius Duality

Formalization of the strict-positivity and temporal-regularity analysis for nonnegative Dynamic
Mode Decomposition (DMD) and its measure-theoretic Perron–Frobenius / Koopman operator
interpretation:

1. **Strict positivity, temporal regularity, and nonvanishing**: snapshot-pair and trajectory
   predicates `IsStrictlyPositivePair`, `IsTemporallyRegular`, `IsStrictlyPositiveTrajectory`,
   and `IsTemporallyRegularTrajectory`, the scalar and Frobenius norm comparisons, sharp
   one-sided and row-wise nonvanishing for nonnegative DMD, nonvanishing of nonnegative DMD
   under strict positivity and temporal regularity (including reverse-time symmetry, existence,
   and the 11-snapshot 2009–2019 specialization), positivity sharpness when target entries are
   nonpositive, and a non-degenerate decaying witness.
2. **Measure-theoretic Perron–Frobenius and Koopman duality**: the nonnegative age domain
   `AgeDomain` and unit-step shift `ageShift`, the population measure `populationMeasure`,
   finite-lifespan support integrability, the Radon–Nikodym mortality density `mortalityDensity`,
   the dual mortality pairing `mortalityPairing`, pushforward–pullback duality for `ageShift`,
   and discrete Koopman–Perron–Frobenius adjointness with positive-cone invariance for iterated
   forecasts.

## Main declarations

- **Positivity & temporal regularity**: `IsStrictlyPositivePair`, `isStrictlyPositivePair_def`,
  `isStrictlyPositivePair_iff`, `IsStrictlyPositivePair.symm`, `IsTemporallyRegular`,
  `isTemporallyRegular_def`, `isTemporallyRegular_iff`, `IsTemporallyRegular.symm`,
  `IsStrictlyPositiveTrajectory`, `isStrictlyPositiveTrajectory_def`,
  `isStrictlyPositiveTrajectory_iff`, `IsStrictlyPositiveTrajectory.isStrictlyPositivePair`,
  `isStrictlyPositiveTrajectory_iff_isStrictlyPositivePair`, `IsTemporallyRegularTrajectory`,
  `isTemporallyRegularTrajectory_def`, `isTemporallyRegularTrajectory_iff`,
  `isTemporallyRegularTrajectory_iff_isTemporallyRegular`.
- **Frobenius comparison & Theorem 2**: `sub_sq_lt_sq_of_pos_of_lt_two_mul`,
  `frobenius_norm_sub_lt_right`, `frobenius_norm_one_mul_sub_lt_zero_mul_sub`,
  `IsNonnegDMD.ne_zero_of_lt_two_mul`, `IsNonnegDMD.row_ne_zero_of_lt_two_mul`,
  `IsNonnegDMD.ne_zero`, `IsNonnegDMD.ne_zero_symm`, `exists_isNonnegDMD_ne_zero`,
  `nonnegDMD_ne_zero_of_trajectory`, `nonnegDMD_ne_zero_fin_eleven`,
  `isNonnegDMD_zero_of_pos_of_nonpos`, `exists_nondegenerate_temporallyRegular_fin_eleven`.
- **Measure-theoretic Perron–Frobenius & Koopman duality**: `AgeDomain`, `ageShift`,
  `ageShift_def`, `ageShift_coe`, `measurable_ageShift`, `populationMeasure`,
  `populationMeasure_def`, `populationMeasure_apply`,
  `integrable_of_bound_of_measure_support_ne_top`, `isFiniteMeasure_populationMeasure`,
  `populationMeasure_real_apply`, `mortalityDensity`, `mortalityDensity_def`,
  `mortalityDensity_nonneg`, `integrable_mortalityDensity`,
  `mortalityMeasure_real_eq_setIntegral_populationMeasure`,
  `mortalityMeasure_real_eq_setIntegral_mul`, `mortalityPairing`, `mortalityPairing_def`,
  `mortalityPairing_add`, `mortalityPairing_smul`, `mortalityPairing_nonneg`,
  `mortalityPairing_self_eq_total_mortality`, `integral_comp_ageShift_eq_integral_map`,
  `dotProduct_mulVec_eq_transpose_mulVec`, `dotProduct_pow_mulVec_eq_transpose_pow_mulVec`,
  `transpose_mul_mulVec_eq`, `pow_mulVec_cone_invariance_of_isEntrywiseNonneg`,
  `nonnegDMDForecast_adjoint_and_cone_invariance`.

## Source correspondence

All references are to `arXiv:2503.16297v1` (Section 2.3):
- `\eqref{strictPos}`: `IsStrictlyPositivePair`, `IsStrictlyPositiveTrajectory`, and
  `isStrictlyPositiveTrajectory_iff_isStrictlyPositivePair`.
- `\eqref{tempReg}`: `IsTemporallyRegular`, `IsTemporallyRegularTrajectory`, and
  `isTemporallyRegularTrajectory_iff_isTemporallyRegular`.
- `\eqref{mortRateScen}` and `\eqref{diagRateScen}`: `nonnegDMD_ne_zero_of_trajectory`,
  `nonnegDMD_ne_zero_fin_eleven`, and `exists_nondegenerate_temporallyRegular_fin_eleven`.
- Theorem 2, `\eqref{frobNormIneq}`, `\eqref{identityExpression}`, and `\eqref{manipulation}`:
  `sub_sq_lt_sq_of_pos_of_lt_two_mul`, `frobenius_norm_sub_lt_right`,
  `frobenius_norm_one_mul_sub_lt_zero_mul_sub`, `IsNonnegDMD.ne_zero_of_lt_two_mul`,
  `IsNonnegDMD.row_ne_zero_of_lt_two_mul`, `IsNonnegDMD.ne_zero`, `IsNonnegDMD.ne_zero_symm`,
  `exists_isNonnegDMD_ne_zero`, and `isNonnegDMD_zero_of_pos_of_nonpos`.
- Age domain and unit shift map $S(a) = a + 1$: `AgeDomain`, `ageShift`, `ageShift_coe`,
  `measurable_ageShift`.
- Finite-lifespan support criterion: `integrable_of_bound_of_measure_support_ne_top`.
- `\eqref{popMeasDef}`: `populationMeasure`, `isFiniteMeasure_populationMeasure`,
  `populationMeasure_real_apply`.
- `\eqref{mortMeasDef}`: `mortalityDensity`, `integrable_mortalityDensity`,
  `mortalityMeasure_real_eq_setIntegral_populationMeasure`,
  `mortalityMeasure_real_eq_setIntegral_mul`.
- `\eqref{RRT}`: `mortalityPairing`, `mortalityPairing_add`, `mortalityPairing_smul`,
  `mortalityPairing_nonneg`, `mortalityPairing_self_eq_total_mortality`, and
  pushforward–pullback duality `integral_comp_ageShift_eq_integral_map`.
- `\eqref{nonNegDMDTranspose2}`, `\eqref{mortRatesDisc}`, `\eqref{intuitiveExpl1}`, and discrete
  Koopman–Perron–Frobenius adjointness with positive-cone invariance:
  `dotProduct_mulVec_eq_transpose_mulVec`, `dotProduct_pow_mulVec_eq_transpose_pow_mulVec`,
  `transpose_mul_mulVec_eq`, `pow_mulVec_cone_invariance_of_isEntrywiseNonneg`, and
  `nonnegDMDForecast_adjoint_and_cone_invariance`.
-/

@[expose] public section

namespace Papers.arxiv_2503_16297

/-! ## Part 1: Strict Positivity, Temporal Regularity, and Nonvanishing of Nonnegative DMD -/

open scoped Matrix Matrix.Norms.Frobenius

private lemma frobenius_norm_sq {m p : Type*} [Fintype m] [Fintype p] (M : Matrix m p ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : p, (M i j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : p, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

private lemma norm_toLp_sq {p : Type*} [Fintype p] (v : p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : p, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

section PositivityAndRegularity

/-- Entrywise strict positivity condition for a snapshot matrix pair `(X₁, X₂)`:
every entry of both `X₁` and `X₂` is strictly positive. -/
def IsStrictlyPositivePair {m p : Type*} (X₁ X₂ : Matrix m p ℝ) : Prop :=
  (∀ i j, 0 < X₁ i j) ∧ (∀ i j, 0 < X₂ i j)

/-- Definitional characterization of `Matrix.IsStrictlyPositivePair`. -/
theorem isStrictlyPositivePair_def {m p : Type*} (X₁ X₂ : Matrix m p ℝ) :
    IsStrictlyPositivePair X₁ X₂ ↔ (∀ i j, 0 < X₁ i j) ∧ (∀ i j, 0 < X₂ i j) :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyPositivePair_iff {m p : Type*} {X₁ X₂ : Matrix m p ℝ} :
    IsStrictlyPositivePair X₁ X₂ ↔ (∀ i j, 0 < X₁ i j) ∧ (∀ i j, 0 < X₂ i j) :=
  Iff.rfl

/-- Symmetry of `Matrix.IsStrictlyPositivePair`. -/
theorem IsStrictlyPositivePair.symm {m p : Type*} {X₁ X₂ : Matrix m p ℝ}
    (h : IsStrictlyPositivePair X₁ X₂) : IsStrictlyPositivePair X₂ X₁ :=
  ⟨h.2, h.1⟩

/-- Temporal regularity condition for a snapshot matrix pair `(X₁, X₂)`:
for every `(i, j)`, `X₁ i j < 2 * X₂ i j` and `X₂ i j < 2 * X₁ i j`. -/
def IsTemporallyRegular {m p : Type*} (X₁ X₂ : Matrix m p ℝ) : Prop :=
  (∀ i j, X₁ i j < 2 * X₂ i j) ∧ (∀ i j, X₂ i j < 2 * X₁ i j)

/-- Definitional characterization of `Matrix.IsTemporallyRegular`. -/
theorem isTemporallyRegular_def {m p : Type*} (X₁ X₂ : Matrix m p ℝ) :
    IsTemporallyRegular X₁ X₂ ↔ (∀ i j, X₁ i j < 2 * X₂ i j) ∧ (∀ i j, X₂ i j < 2 * X₁ i j) :=
  Iff.rfl

@[simp, grind =]
theorem isTemporallyRegular_iff {m p : Type*} {X₁ X₂ : Matrix m p ℝ} :
    IsTemporallyRegular X₁ X₂ ↔ (∀ i j, X₁ i j < 2 * X₂ i j) ∧ (∀ i j, X₂ i j < 2 * X₁ i j) :=
  Iff.rfl

/-- Symmetry of `Matrix.IsTemporallyRegular`. -/
theorem IsTemporallyRegular.symm {m p : Type*} {X₁ X₂ : Matrix m p ℝ}
    (h : IsTemporallyRegular X₁ X₂) : IsTemporallyRegular X₂ X₁ :=
  ⟨h.2, h.1⟩

/-- Entrywise strict positivity of every snapshot vector in a discrete trajectory
`x : Fin (k + 1) → m → ℝ`. -/
def IsStrictlyPositiveTrajectory {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) : Prop :=
  ∀ t i, 0 < x t i

/-- Definitional characterization of `Matrix.IsStrictlyPositiveTrajectory`. -/
theorem isStrictlyPositiveTrajectory_def {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) :
    IsStrictlyPositiveTrajectory x ↔ ∀ t i, 0 < x t i :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlyPositiveTrajectory_iff {m : Type*} {k : ℕ} {x : Fin (k + 1) → m → ℝ} :
    IsStrictlyPositiveTrajectory x ↔ ∀ t i, 0 < x t i :=
  Iff.rfl

/-- Temporal regularity of a discrete trajectory `x : Fin (k + 1) → m → ℝ`:
at each consecutive step `(j.castSucc, j.succ)` and coordinate `i`, neither state reaches twice
the other (`x j.castSucc i < 2 * x j.succ i` and `x j.succ i < 2 * x j.castSucc i`). -/
def IsTemporallyRegularTrajectory {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) : Prop :=
  ∀ j : Fin k, ∀ i : m, x j.castSucc i < 2 * x j.succ i ∧ x j.succ i < 2 * x j.castSucc i

/-- Definitional characterization of `Matrix.IsTemporallyRegularTrajectory`. -/
theorem isTemporallyRegularTrajectory_def {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) :
    IsTemporallyRegularTrajectory x ↔
      ∀ j : Fin k, ∀ i : m, x j.castSucc i < 2 * x j.succ i ∧ x j.succ i < 2 * x j.castSucc i :=
  Iff.rfl

@[simp, grind =]
theorem isTemporallyRegularTrajectory_iff {m : Type*} {k : ℕ} {x : Fin (k + 1) → m → ℝ} :
    IsTemporallyRegularTrajectory x ↔
      ∀ j : Fin k, ∀ i : m, x j.castSucc i < 2 * x j.succ i ∧ x j.succ i < 2 * x j.castSucc i :=
  Iff.rfl

/-- A strictly positive trajectory yields a strictly positive snapshot matrix pair
`(snapshotLeft x, snapshotRight x)`. -/
theorem IsStrictlyPositiveTrajectory.isStrictlyPositivePair {m : Type*} {k : ℕ}
    {x : Fin (k + 1) → m → ℝ} (hx : IsStrictlyPositiveTrajectory x) :
    IsStrictlyPositivePair (snapshotLeft x) (snapshotRight x) := by
  rw [isStrictlyPositiveTrajectory_iff] at hx
  rw [isStrictlyPositivePair_iff]
  exact ⟨fun i j ↦ by rw [snapshotLeft_apply]; exact hx j.castSucc i,
    fun i j ↦ by rw [snapshotRight_apply]; exact hx j.succ i⟩

/-- For `k ≠ 0`, strict positivity of the trajectory `x : Fin (k + 1) → m → ℝ` is equivalent to
strict positivity of the snapshot matrix pair `(snapshotLeft x, snapshotRight x)`. -/
theorem isStrictlyPositiveTrajectory_iff_isStrictlyPositivePair {m : Type*} {k : ℕ} [NeZero k]
    (x : Fin (k + 1) → m → ℝ) :
    IsStrictlyPositiveTrajectory x ↔ IsStrictlyPositivePair (snapshotLeft x) (snapshotRight x) := by
  refine ⟨IsStrictlyPositiveTrajectory.isStrictlyPositivePair, fun h ↦ ?_⟩
  rw [isStrictlyPositivePair_iff] at h
  rw [isStrictlyPositiveTrajectory_iff]
  intro t i
  refine Fin.cases ?_ (fun j ↦ ?_) t
  · have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have h0 : (⟨0, hk⟩ : Fin k).castSucc = 0 := rfl
    rw [← h0, ← snapshotLeft_apply x i ⟨0, hk⟩]
    exact h.1 i ⟨0, hk⟩
  · rw [← snapshotRight_apply x i j]
    exact h.2 i j

/-- Temporal regularity of a trajectory `x : Fin (k + 1) → m → ℝ` is equivalent to temporal
regularity of the snapshot matrix pair `(snapshotLeft x, snapshotRight x)`. -/
theorem isTemporallyRegularTrajectory_iff_isTemporallyRegular {m : Type*} {k : ℕ}
    (x : Fin (k + 1) → m → ℝ) :
    IsTemporallyRegularTrajectory x ↔ IsTemporallyRegular (snapshotLeft x) (snapshotRight x) := by
  rw [isTemporallyRegularTrajectory_iff, isTemporallyRegular_iff]
  simp only [snapshotLeft_apply, snapshotRight_apply]
  exact ⟨fun h ↦ ⟨fun i j ↦ (h j i).1, fun i j ↦ (h j i).2⟩,
    fun ⟨h₁, h₂⟩ j i ↦ ⟨h₁ i j, h₂ i j⟩⟩

end PositivityAndRegularity

section NonvanishingTheorem

/-- Scalar quadratic comparison: if `0 < a` and `a < 2 * b`, then `(a - b) ^ 2 < b ^ 2`. -/
theorem sub_sq_lt_sq_of_pos_of_lt_two_mul {a b : ℝ} (ha : 0 < a) (hab : a < 2 * b) :
    (a - b) ^ 2 < b ^ 2 := by
  nlinarith

/-- Entrywise strict positivity of `X₁` together with `X₁ i j < 2 * X₂ i j` yields the strict
Frobenius norm inequality `‖X₁ - X₂‖ < ‖X₂‖`. -/
theorem frobenius_norm_sub_lt_right {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    [Nonempty p] {X₁ X₂ : Matrix m p ℝ}
    (hX₁ : ∀ i j, 0 < X₁ i j) (hlt : ∀ i j, X₁ i j < 2 * X₂ i j) :
    ‖X₁ - X₂‖ < ‖X₂‖ := by
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq, frobenius_norm_sq]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty p›
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
  · exact (sub_sq_lt_sq_of_pos_of_lt_two_mul (hX₁ i j) (hlt i j)).le
  · exact (sub_sq_lt_sq_of_pos_of_lt_two_mul (hX₁ i₀ j) (hlt i₀ j)).le
  · exact sub_sq_lt_sq_of_pos_of_lt_two_mul (hX₁ i₀ j₀) (hlt i₀ j₀)

/-- Identity-vs-zero Frobenius residual comparison: if `0 < X₁ i j` and `X₁ i j < 2 * X₂ i j`
entrywise, then `‖(1 : Matrix m m ℝ) * X₁ - X₂‖ < ‖(0 : Matrix m m ℝ) * X₁ - X₂‖`. -/
theorem frobenius_norm_one_mul_sub_lt_zero_mul_sub {m p : Type*} [Fintype m] [Nonempty m]
    [Fintype p] [Nonempty p] [DecidableEq m] {X₁ X₂ : Matrix m p ℝ}
    (hX₁ : ∀ i j, 0 < X₁ i j) (hlt : ∀ i j, X₁ i j < 2 * X₂ i j) :
    ‖(1 : Matrix m m ℝ) * X₁ - X₂‖ < ‖(0 : Matrix m m ℝ) * X₁ - X₂‖ := by
  rw [Matrix.one_mul, Matrix.zero_mul, zero_sub, norm_neg]
  exact frobenius_norm_sub_lt_right hX₁ hlt

/-- Sharp one-sided nonvanishing for nonnegative DMD: if `X₁` is entrywise strictly positive and
`X₁ i j < 2 * X₂ i j` for all `i, j`, then any nonnegative DMD solution `M` for `(X₁, X₂)` is
nonzero. -/
theorem IsNonnegDMD.ne_zero_of_lt_two_mul {m p : Type*} [Fintype m] [Nonempty m] [Fintype p]
    [Nonempty p] {X₁ X₂ : Matrix m p ℝ} {M : Matrix m m ℝ}
    (hX₁ : ∀ i j, 0 < X₁ i j) (hlt : ∀ i j, X₁ i j < 2 * X₂ i j)
    (hM : IsNonnegDMD X₁ X₂ M) : M ≠ 0 := by
  classical
  intro hM0
  subst hM0
  have hle := ((isNonnegDMD_iff).mp hM).2 (1 : Matrix m m ℝ) Matrix.isEntrywiseNonneg_one
  have hlt_norm := frobenius_norm_one_mul_sub_lt_zero_mul_sub hX₁ hlt
  linarith

/-- Row-wise nonvanishing for nonnegative DMD: if `X₁` is entrywise strictly positive and
`X₁ i j < 2 * X₂ i j` for all `i, j`, then every row `M i` of any nonnegative DMD solution `M` is
nonzero. -/
theorem IsNonnegDMD.row_ne_zero_of_lt_two_mul {m p : Type*} [Fintype m] [Fintype p] [Nonempty p]
    {X₁ X₂ : Matrix m p ℝ} {M : Matrix m m ℝ}
    (hX₁ : ∀ i j, 0 < X₁ i j) (hlt : ∀ i j, X₁ i j < 2 * X₂ i j)
    (hM : IsNonnegDMD X₁ X₂ M) (i : m) : M i ≠ 0 := by
  classical
  intro hMi0
  have hopt := (isNonnegDMD_iff_forall_row_isPrimalOptimal X₁ X₂ M).mp hM i
  let eᵢ : EuclideanSpace ℝ m := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have heᵢ_mem : eᵢ ∈ ProperCone.nonnegOrthant m := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro k
    by_cases hki : k = i
    · subst hki; simp [eᵢ]
    · simp [eᵢ, Pi.single_eq_of_ne hki]
  have hle := ((NNLS.isPrimalOptimal_iff).mp hopt).2 eᵢ heᵢ_mem
  rw [NNLS.primalObj_def, NNLS.primalObj_def, WithLp.ofLp_toLp] at hle
  have hle_sq : ‖WithLp.toLp 2 (X₁ᵀ *ᵥ M i) - WithLp.toLp 2 (X₂ i)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (X₁ᵀ *ᵥ eᵢ.ofLp) - WithLp.toLp 2 (X₂ i)‖ ^ 2 := by
    linarith
  have hzero : WithLp.toLp 2 (X₁ᵀ *ᵥ M i) - WithLp.toLp 2 (X₂ i) = -WithLp.toLp 2 (X₂ i) := by
    ext j
    simp [hMi0]
  have hone : WithLp.toLp 2 (X₁ᵀ *ᵥ eᵢ.ofLp) - WithLp.toLp 2 (X₂ i) =
      WithLp.toLp 2 (fun j ↦ X₁ i j - X₂ i j) := by
    ext j
    simp [eᵢ]
  rw [hzero, norm_neg, hone, norm_toLp_sq, norm_toLp_sq] at hle_sq
  obtain ⟨j₀⟩ := ‹Nonempty p›
  have hlt_sq : ∑ j : p, (X₁ i j - X₂ i j) ^ 2 < ∑ j : p, (X₂ i j) ^ 2 :=
    Finset.sum_lt_sum (fun j _ ↦ (sub_sq_lt_sq_of_pos_of_lt_two_mul (hX₁ i j) (hlt i j)).le)
      ⟨j₀, Finset.mem_univ j₀, sub_sq_lt_sq_of_pos_of_lt_two_mul (hX₁ i j₀) (hlt i j₀)⟩
  linarith

/-- Nonvanishing of nonnegative DMD under strict positivity and temporal regularity: if `(X₁, X₂)`
is strictly positive and temporally regular, then every nonnegative DMD solution `M` for `(X₁, X₂)`
is nonzero. -/
theorem IsNonnegDMD.ne_zero {m p : Type*} [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {X₁ X₂ : Matrix m p ℝ} {M : Matrix m m ℝ}
    (hpos : IsStrictlyPositivePair X₁ X₂) (hreg : IsTemporallyRegular X₁ X₂)
    (hM : IsNonnegDMD X₁ X₂ M) : M ≠ 0 :=
  hM.ne_zero_of_lt_two_mul hpos.1 hreg.1

/-- Reverse-time nonvanishing of nonnegative DMD under strict positivity and temporal regularity:
if `(X₁, X₂)` is strictly positive and temporally regular, then every nonnegative DMD solution `N`
for `(X₂, X₁)` is also nonzero. -/
theorem IsNonnegDMD.ne_zero_symm {m p : Type*} [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {X₁ X₂ : Matrix m p ℝ} {N : Matrix m m ℝ}
    (hpos : IsStrictlyPositivePair X₁ X₂) (hreg : IsTemporallyRegular X₁ X₂)
    (hN : IsNonnegDMD X₂ X₁ N) : N ≠ 0 :=
  hN.ne_zero hpos.symm hreg.symm

/-- Combined existence and nonvanishing of a nonnegative DMD operator for any strictly positive,
temporally regular snapshot matrix pair `(X₁, X₂)`. -/
theorem exists_isNonnegDMD_ne_zero {m p : Type*} [Fintype m] [Nonempty m] [Fintype p] [Nonempty p]
    {X₁ X₂ : Matrix m p ℝ}
    (hpos : IsStrictlyPositivePair X₁ X₂) (hreg : IsTemporallyRegular X₁ X₂) :
    ∃ M : Matrix m m ℝ, IsNonnegDMD X₁ X₂ M ∧ M ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_isNonnegDMD X₁ X₂
  exact ⟨M, hM, hM.ne_zero hpos hreg⟩

/-- Nonvanishing of nonnegative DMD for any nonempty (`k ≠ 0`) strictly positive, temporally
regular discrete trajectory `x : Fin (k + 1) → m → ℝ`. -/
theorem nonnegDMD_ne_zero_of_trajectory {m : Type*} [Fintype m] [Nonempty m] {k : ℕ} [NeZero k]
    {x : Fin (k + 1) → m → ℝ} {M : Matrix m m ℝ}
    (hpos : IsStrictlyPositiveTrajectory x) (hreg : IsTemporallyRegularTrajectory x)
    (hM : IsNonnegDMD (snapshotLeft x) (snapshotRight x) M) : M ≠ 0 :=
  hM.ne_zero hpos.isStrictlyPositivePair
    ((isTemporallyRegularTrajectory_iff_isTemporallyRegular x).mp hreg)

/-- Nonvanishing of nonnegative DMD for an 11-snapshot (`Fin 11`) strictly positive, temporally
regular trajectory `μ : Fin 11 → m → ℝ`. -/
theorem nonnegDMD_ne_zero_fin_eleven {m : Type*} [Fintype m] [Nonempty m]
    {μ : Fin 11 → m → ℝ} {M : Matrix m m ℝ}
    (hpos : IsStrictlyPositiveTrajectory μ) (hreg : IsTemporallyRegularTrajectory μ)
    (hM : IsNonnegDMD (snapshotLeft μ) (snapshotRight μ) M) : M ≠ 0 :=
  nonnegDMD_ne_zero_of_trajectory hpos hreg hM

/-- Positivity sharpness witness: if `X₁` is entrywise nonnegative and `X₂` is entrywise
nonpositive, then the zero matrix solves the nonnegative DMD problem for `(X₁, X₂)`. -/
theorem isNonnegDMD_zero_of_pos_of_nonpos {m p : Type*} [Fintype m] [Fintype p]
    {X₁ X₂ : Matrix m p ℝ} (hX₁ : ∀ i j, 0 ≤ X₁ i j) (hX₂ : ∀ i j, X₂ i j ≤ 0) :
    IsNonnegDMD X₁ X₂ 0 := by
  rw [isNonnegDMD_iff]
  refine ⟨Matrix.isEntrywiseNonneg_zero, fun B hB ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq, frobenius_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hBX : 0 ≤ (B * X₁) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB.apply i k) (hX₁ k j)
  have h0 : ((0 : Matrix m m ℝ) * X₁ - X₂) i j = -X₂ i j := by simp
  rw [h0]
  have hsub : -X₂ i j ≤ (B * X₁ - X₂) i j := by
    simp only [Matrix.sub_apply]
    linarith
  exact sq_le_sq' (by linarith [hX₂ i j]) hsub

/-- Non-vacuity witness: there exists a non-constant 11-snapshot trajectory on `Fin 2` satisfying
both `IsStrictlyPositiveTrajectory` and `IsTemporallyRegularTrajectory`, so its nonnegative DMD
operators exist and are strictly nonzero. -/
theorem exists_nondegenerate_temporallyRegular_fin_eleven :
    ∃ μ : Fin 11 → Fin 2 → ℝ,
      IsStrictlyPositiveTrajectory μ ∧ IsTemporallyRegularTrajectory μ ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsNonnegDMD (snapshotLeft μ) (snapshotRight μ) M ∧ M ≠ 0 := by
  let μ : Fin 11 → Fin 2 → ℝ := fun t i ↦ ((i : ℝ) + 1) * (3 / 4 : ℝ) ^ (t : ℕ)
  have hpos : IsStrictlyPositiveTrajectory μ := by
    rw [isStrictlyPositiveTrajectory_iff]
    intro t i
    dsimp [μ]
    positivity
  have hreg : IsTemporallyRegularTrajectory μ := by
    rw [isTemporallyRegularTrajectory_iff]
    intro j i
    have hstep : μ j.succ i = (3 / 4 : ℝ) * μ j.castSucc i := by
      simp only [μ, Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
    rw [hstep]
    constructor <;> nlinarith [show 0 < μ j.castSucc i by exact hpos j.castSucc i]
  obtain ⟨M, hM, hMne⟩ := exists_isNonnegDMD_ne_zero hpos.isStrictlyPositivePair
    ((isTemporallyRegularTrajectory_iff_isTemporallyRegular μ).mp hreg)
  exact ⟨μ, hpos, hreg, M, hM, hMne⟩

end NonvanishingTheorem

/-! ## Part 2: Measure-Theoretic Perron–Frobenius and Koopman Duality -/

section MeasureTheoreticDuality

open MeasureTheory
open scoped ENNReal

section AgeShift

/-- Continuous domain of nonnegative human ages `[0, ∞)`. -/
abbrev AgeDomain : Type := Set.Ici (0 : ℝ)

/-- Unit-step aging shift map `a ↦ a + 1` on `AgeDomain`. -/
def ageShift (a : AgeDomain) : AgeDomain :=
  ⟨a.1 + 1, add_nonneg a.2 zero_le_one⟩

/-- Definitional formula for `MeasureTheory.ageShift`. -/
theorem ageShift_def (a : AgeDomain) :
    ageShift a = ⟨a.1 + 1, add_nonneg a.2 zero_le_one⟩ := rfl

@[simp, grind =]
theorem ageShift_coe (a : AgeDomain) : (ageShift a : ℝ) = a.1 + 1 := rfl

/-- Measurability of the unit-step aging shift `MeasureTheory.ageShift`. -/
@[fun_prop]
theorem measurable_ageShift : Measurable ageShift :=
  (measurable_subtype_coe.add_const 1).subtype_mk

end AgeShift

section PopulationAndMortality

variable {α : Type*} [MeasurableSpace α]

/-- Population measure `uHat(X) = ∫⁻ a in X, ENNReal.ofReal (u a) ∂ν` induced by an age-dependent
population density `u` with respect to reference measure `ν`. -/
noncomputable def populationMeasure (ν : Measure α) (u : α → ℝ) : Measure α :=
  ν.withDensity fun a ↦ ENNReal.ofReal (u a)

/-- Definitional formula for `MeasureTheory.populationMeasure`. -/
theorem populationMeasure_def (ν : Measure α) (u : α → ℝ) :
    populationMeasure ν u = ν.withDensity fun a ↦ ENNReal.ofReal (u a) := rfl

@[simp, grind =]
theorem populationMeasure_apply (ν : Measure α) (u : α → ℝ) {X : Set α} (hX : MeasurableSet X) :
    populationMeasure ν u X = ∫⁻ a in X, ENNReal.ofReal (u a) ∂ν :=
  withDensity_apply _ hX

/-- Finite-lifespan integrability criterion: a bounded `AEStronglyMeasurable` function `u` whose
support `{a | u a ≠ 0}` has finite `ν`-measure is `ν`-integrable. -/
theorem integrable_of_bound_of_measure_support_ne_top {ν : Measure α} {u : α → ℝ} {C : ℝ}
    (hu : AEStronglyMeasurable u ν) (hbound : ∀ a, ‖u a‖ ≤ C)
    (hsupp : ν (Function.support u) ≠ ⊤) : Integrable u ν :=
  (integrableOn_iff_integrable_of_support_subset Set.Subset.rfl).mp
    (IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hsupp) hu.restrict C (ae_of_all _ hbound))

/-- Any `ν`-integrable population density `u` induces a finite population measure. -/
theorem isFiniteMeasure_populationMeasure {ν : Measure α} {u : α → ℝ}
    (hu : Integrable u ν) : IsFiniteMeasure (populationMeasure ν u) := by
  rw [populationMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal hu.hasFiniteIntegral

/-- Real-valued set mass of `populationMeasure ν u` on a measurable set `X`: when `u` is
`ν`-integrable and `ν`-almost everywhere nonnegative,
`(populationMeasure ν u).real X = ∫ a in X, u a ∂ν`. -/
theorem populationMeasure_real_apply {ν : Measure α} {u : α → ℝ} (hu : Integrable u ν)
    (hu_nonneg : 0 ≤ᵐ[ν] u) {X : Set α} (hX : MeasurableSet X) :
    (populationMeasure ν u).real X = ∫ a in X, u a ∂ν := by
  have hofReal : ENNReal.ofReal (∫ a in X, u a ∂ν) = ∫⁻ a in X, ENNReal.ofReal (u a) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hu.integrableOn (ae_restrict_of_ae hu_nonneg)
  have hint_nonneg : 0 ≤ ∫ a in X, u a ∂ν :=
    setIntegral_nonneg_ae hX (hu_nonneg.mono fun _ h _ ↦ h)
  rw [Measure.real, populationMeasure_apply ν u hX, ← hofReal, ENNReal.toReal_ofReal hint_nonneg]

/-- Radon–Nikodym mortality density `(μHat.rnDeriv (populationMeasure ν u) a).toReal` of a
mortality measure `μHat` with respect to the population measure `populationMeasure ν u`. -/
noncomputable def mortalityDensity (ν : Measure α) (u : α → ℝ) (μHat : Measure α) (a : α) : ℝ :=
  (μHat.rnDeriv (populationMeasure ν u) a).toReal

/-- Definitional formula for `MeasureTheory.mortalityDensity`. -/
theorem mortalityDensity_def (ν : Measure α) (u : α → ℝ) (μHat : Measure α) (a : α) :
    mortalityDensity ν u μHat a = (μHat.rnDeriv (populationMeasure ν u) a).toReal := rfl

/-- Nonnegativity of `MeasureTheory.mortalityDensity`. -/
theorem mortalityDensity_nonneg (ν : Measure α) (u : α → ℝ) (μHat : Measure α) (a : α) :
    0 ≤ mortalityDensity ν u μHat a :=
  ENNReal.toReal_nonneg

/-- `MeasureTheory.mortalityDensity` is integrable with respect to `populationMeasure ν u` whenever
`μHat` is a finite measure. -/
theorem integrable_mortalityDensity (ν : Measure α) (u : α → ℝ) (μHat : Measure α)
    [IsFiniteMeasure μHat] :
    Integrable (mortalityDensity ν u μHat) (populationMeasure ν u) :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μHat Set.univ))

/-- Radon–Nikodym representation of a finite mortality measure `μHat ≪ populationMeasure ν u` on
measurable sets `X` via `mortalityDensity` integrated against `populationMeasure ν u`. -/
theorem mortalityMeasure_real_eq_setIntegral_populationMeasure {ν μHat : Measure α}
    [IsFiniteMeasure μHat] {u : α → ℝ} (hu : Integrable u ν)
    (hac : μHat ≪ populationMeasure ν u) {X : Set α} (hX : MeasurableSet X) :
    μHat.real X = ∫ a in X, mortalityDensity ν u μHat a ∂(populationMeasure ν u) := by
  have hfin : IsFiniteMeasure (populationMeasure ν u) := isFiniteMeasure_populationMeasure hu
  have hrn : (populationMeasure ν u).withDensity (μHat.rnDeriv (populationMeasure ν u)) = μHat :=
    Measure.withDensity_rnDeriv_eq μHat (populationMeasure ν u) hac
  have h_ae_lt : ∀ᵐ a ∂(populationMeasure ν u).restrict X,
      μHat.rnDeriv (populationMeasure ν u) a < ∞ :=
    ae_restrict_of_ae (Measure.rnDeriv_lt_top μHat (populationMeasure ν u))
  have h_eq :=
    integral_toReal (Measure.measurable_rnDeriv μHat (populationMeasure ν u)).aemeasurable h_ae_lt
  conv_lhs => rw [← hrn, Measure.real, withDensity_apply _ hX]
  rw [← h_eq]
  exact setIntegral_congr_fun hX fun a _ ↦ (mortalityDensity_def ν u μHat a).symm

/-- Weighted Radon–Nikodym mortality representation against the reference measure `ν`: when `u` is
nonnegative and `ν`-integrable and `μHat ≪ populationMeasure ν u` is finite,
`μHat.real X = ∫ a in X, mortalityDensity ν u μHat a * u a ∂ν`. -/
theorem mortalityMeasure_real_eq_setIntegral_mul {ν μHat : Measure α} [IsFiniteMeasure μHat]
    {u : α → ℝ} (hu : Integrable u ν) (hu_nonneg : ∀ a, 0 ≤ u a)
    (hac : μHat ≪ populationMeasure ν u) {X : Set α} (hX : MeasurableSet X) :
    μHat.real X = ∫ a in X, mortalityDensity ν u μHat a * u a ∂ν := by
  rw [mortalityMeasure_real_eq_setIntegral_populationMeasure hu hac hX, populationMeasure_def]
  have hu_ae : AEMeasurable (fun a ↦ ENNReal.ofReal (u a)) (ν.restrict X) :=
    hu.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict
  have htop : ∀ᵐ a ∂ν.restrict X, ENNReal.ofReal (u a) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hu_ae htop
    (mortalityDensity ν u μHat) hX]
  refine setIntegral_congr_fun hX fun a _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hu_nonneg a), smul_eq_mul, mul_comm]

end PopulationAndMortality

section DualPairingAndKoopman

variable {α : Type*} [MeasurableSpace α]

/-- Dual pairing `∫ a, u a * μ a ∂ν` between a population density `u` and a mortality density
`μ`. -/
noncomputable def mortalityPairing (ν : Measure α) (μ u : α → ℝ) : ℝ :=
  ∫ a, u a * μ a ∂ν

/-- Definitional formula for `MeasureTheory.mortalityPairing`. -/
theorem mortalityPairing_def (ν : Measure α) (μ u : α → ℝ) :
    mortalityPairing ν μ u = ∫ a, u a * μ a ∂ν := rfl

/-- Additivity of `MeasureTheory.mortalityPairing` in the population argument `u` when `u₁, u₂`
are `ν`-integrable and `μ` is `ν`-almost-everywhere bounded and `AEStronglyMeasurable`. -/
theorem mortalityPairing_add {ν : Measure α} {μ u₁ u₂ : α → ℝ} {C : ℝ}
    (hμ : AEStronglyMeasurable μ ν) (hμ_bound : ∀ᵐ a ∂ν, ‖μ a‖ ≤ C)
    (hu₁ : Integrable u₁ ν) (hu₂ : Integrable u₂ ν) :
    mortalityPairing ν μ (u₁ + u₂) = mortalityPairing ν μ u₁ + mortalityPairing ν μ u₂ := by
  simp only [mortalityPairing_def, Pi.add_apply, add_mul]
  exact integral_add (hu₁.mul_bdd hμ hμ_bound) (hu₂.mul_bdd hμ hμ_bound)

/-- Scalar homogeneity of `MeasureTheory.mortalityPairing` in the population argument `u`. -/
theorem mortalityPairing_smul (ν : Measure α) (μ u : α → ℝ) (c : ℝ) :
    mortalityPairing ν μ (c • u) = c * mortalityPairing ν μ u := by
  simp only [mortalityPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Nonnegativity of `MeasureTheory.mortalityPairing` on `ν`-almost-everywhere nonnegative
functions `u` and `μ`. -/
theorem mortalityPairing_nonneg {ν : Measure α} {μ u : α → ℝ}
    (hu : 0 ≤ᵐ[ν] u) (hμ : 0 ≤ᵐ[ν] μ) :
    0 ≤ mortalityPairing ν μ u := by
  rw [mortalityPairing_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu, hμ] with a hua hμa
  exact mul_nonneg hua hμa

/-- Evaluating the dual mortality pairing at the population density `u` itself recovers the total
mortality mass `μHat.real Set.univ`. -/
theorem mortalityPairing_self_eq_total_mortality {ν μHat : Measure α} [IsFiniteMeasure μHat]
    {u : α → ℝ} (hu : Integrable u ν) (hu_nonneg : ∀ a, 0 ≤ u a)
    (hac : μHat ≪ populationMeasure ν u) :
    mortalityPairing ν (mortalityDensity ν u μHat) u = μHat.real Set.univ := by
  rw [mortalityPairing_def]
  have hmul := mortalityMeasure_real_eq_setIntegral_mul hu hu_nonneg hac MeasurableSet.univ
  rw [setIntegral_univ] at hmul
  rw [hmul]
  exact integral_congr_ae (ae_of_all _ fun a ↦ mul_comm _ _)

/-- Continuous Koopman–Perron–Frobenius duality for `ageShift`: integrating the Koopman pullback
`f ∘ ageShift` against `μHat` equals integrating `f` against the Perron–Frobenius pushforward
`μHat.map ageShift`. -/
theorem integral_comp_ageShift_eq_integral_map (μHat : Measure AgeDomain) {f : AgeDomain → ℝ}
    (hf : Integrable f (μHat.map ageShift)) :
    ∫ a, f (ageShift a) ∂μHat = ∫ a, f a ∂(μHat.map ageShift) :=
  (integral_map measurable_ageShift.aemeasurable hf.aestronglyMeasurable).symm

end DualPairingAndKoopman

section DiscreteDuality

open scoped Matrix

/-- Single-step discrete Koopman–Perron–Frobenius adjointness: pairing an observable vector `u`
with `A *ᵥ μ` equals pairing the transpose-evolved observable `Aᵀ *ᵥ u` with `μ`. -/
theorem dotProduct_mulVec_eq_transpose_mulVec {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (u μ : m → ℝ) :
    u ⬝ᵥ (A *ᵥ μ) = (Aᵀ *ᵥ u) ⬝ᵥ μ := by
  rw [dotProduct_comm (Aᵀ *ᵥ u) μ, Matrix.dotProduct_transpose_mulVec]

/-- Iterated discrete Koopman–Perron–Frobenius adjointness: for every step `k : ℕ`,
`u ⬝ᵥ ((A ^ k) *ᵥ μ) = ((Aᵀ ^ k) *ᵥ u) ⬝ᵥ μ`. -/
theorem dotProduct_pow_mulVec_eq_transpose_pow_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (u μ : m → ℝ) (k : ℕ) :
    u ⬝ᵥ ((A ^ k) *ᵥ μ) = ((Aᵀ ^ k) *ᵥ u) ⬝ᵥ μ := by
  rw [← Matrix.transpose_pow A k]
  exact dotProduct_mulVec_eq_transpose_mulVec (A ^ k) u μ

/-- Matrix-level transpose shift identity `(A * X₁)ᵀ *ᵥ u = X₁ᵀ *ᵥ (Aᵀ *ᵥ u)`. -/
theorem transpose_mul_mulVec_eq {m p : Type*} [Fintype m]
    (A : Matrix m m ℝ) (X₁ : Matrix m p ℝ) (u : m → ℝ) :
    (A * X₁)ᵀ *ᵥ u = X₁ᵀ *ᵥ (Aᵀ *ᵥ u) := by
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Positive-cone invariance for discrete Perron–Frobenius / Koopman duality: an entrywise
nonnegative operator `A` preserves nonnegativity of both forward density iterates `(A ^ k) *ᵥ μ`
and adjoint observable iterates `(Aᵀ ^ k) *ᵥ u`, as well as their pairing `u ⬝ᵥ ((A ^ k) *ᵥ μ)`. -/
theorem pow_mulVec_cone_invariance_of_isEntrywiseNonneg {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsEntrywiseNonneg) {u μ : m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hμ : ∀ j, 0 ≤ μ j) (k : ℕ) :
    (∀ i, 0 ≤ ((A ^ k) *ᵥ μ) i) ∧
    (∀ i, 0 ≤ ((Aᵀ ^ k) *ᵥ u) i) ∧
    0 ≤ u ⬝ᵥ ((A ^ k) *ᵥ μ) := by
  have hfwd : ∀ i, 0 ≤ ((A ^ k) *ᵥ μ) i :=
    (isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg A).mp hA k μ hμ
  have hrev : ∀ i, 0 ≤ ((Aᵀ ^ k) *ᵥ u) i :=
    (isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg Aᵀ).mp hA.transpose k u hu
  have hpair : 0 ≤ u ⬝ᵥ ((A ^ k) *ᵥ μ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (hfwd i)
  exact ⟨hfwd, hrev, hpair⟩

/-- Nonnegative DMD forecast duality and positive-cone invariance: any operator `M` solving
`IsNonnegDMD X₁ X₂ M` satisfies Koopman–Perron–Frobenius adjointness for `nonnegDMDForecast` and
preserves nonnegativity of forecasts and pairings. -/
theorem nonnegDMDForecast_adjoint_and_cone_invariance {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] {X₁ X₂ : Matrix m p ℝ} {M : Matrix m m ℝ} (hM : IsNonnegDMD X₁ X₂ M)
    {u μ : m → ℝ} (hu : ∀ i, 0 ≤ u i) (hμ : ∀ j, 0 ≤ μ j) (k : ℕ) :
    u ⬝ᵥ nonnegDMDForecast M μ k = ((Mᵀ ^ k) *ᵥ u) ⬝ᵥ μ ∧
    (∀ i, 0 ≤ nonnegDMDForecast M μ k i) ∧
    0 ≤ u ⬝ᵥ nonnegDMDForecast M μ k := by
  have hM_nn : M.IsEntrywiseNonneg := (isNonnegDMD_iff.mp hM).1
  have hinv := pow_mulVec_cone_invariance_of_isEntrywiseNonneg hM_nn hu hμ k
  rw [nonnegDMDForecast_def]
  exact ⟨dotProduct_pow_mulVec_eq_transpose_pow_mulVec M u μ k, hinv.1, hinv.2.2⟩

end DiscreteDuality

end MeasureTheoreticDuality

end Papers.arxiv_2503_16297
