module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronUtility

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Safe-Denominator Perceptron Statistics and Robust Volume Bounds

This module provides the deterministic ingredients for our zCDP + `AboveThreshold` + Markov
epoch-drift proof of **Theorem 1.1 (`thm:perceptron-guarantee`)** (`main.tex:141-149`) in
`PerceptronMain.lean`:

* **Safe-denominator statistics** (`uAvgSafe`, `rowWeightSafe`, `rescalingDirectionSafe`):
  replacing `m⁽ᵗ⁾` by `max ν m⁽ᵗ⁾` yields unconditional `ℓ₂`-sensitivity `2 / ν` on all neighboring
  LPs `A, A'` (enabling pure zCDP accounting with zero failure probability on Gaussian steps),
  while agreeing identically with `uAvg`, `rowWeight`, `rescalingDirection` whenever `m⁽ᵗ⁾ ≥ ν`.
* **Iterated rescaling maps** (`applyRescalingsLP`, `applyRescalingsVec`): tracking right-multiplied
  rescaling maps `B_k` across epochs, preserving `ListNeighbor`, nonzero rows, injectivity, and
  `violatedCount`/`mCount`.
* **Worst-case volume drop and robust volume ceiling** (`volume_stretchMap_ge_exp_neg_d`,
  `not_few_bad_epochs_volume`): any rescaling by a nonzero vector `c` shrinks `vol(𝒫 ∩ ℬ)` by at
  most `exp(-d)` (`≥ 2^{-(d-1)}`), so over `τ ≥ 120 d log(2 / ρ₀)` non-halting epochs, strictly
  fewer than `τ / (200 d)` bad epochs is impossible.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2507_10946

/-! ### Safe-Denominator Perceptron and Rescaling Statistics -/

/-- Safe-denominator Perceptron update `u_safe(A, ν, x) = (max ν m(A, x))⁻¹ • ∑_{a ∈ S(A, x)} ā`.
Has unconditional `ℓ₂`-sensitivity `2 / ν` for `ν > 0` and equals `uAvg A x` when `ν ≤ m(A, x)`. -/
@[expose] noncomputable def uAvgSafe {d : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (max ν (mCount A x : ℝ))⁻¹ • ((perceptronViolatedRows A x).map normalizeVec).sum

/-- Safe-denominator row weight `λ̄_safe(A, ν, xs, a)`. -/
@[expose] noncomputable def rowWeightSafe {d T : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T,
    if ⟪normalizeVec a, xs t⟫ ≤ 0 then (max ν (mCount A (xs t) : ℝ))⁻¹ else 0

/-- Safe-denominator rescaling direction `c_safe(A, ν, xs, g)`. -/
@[expose] noncomputable def rescalingDirectionSafe {d T : ℕ} (A : HomogeneousLP d) (ν : ℝ)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact ((A.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
    fun a ↦ rowWeightSafe A ν xs a • normalizeVec a).sum

/-- `‖uAvgSafe A ν x‖ ≤ 1` for all `ν > 0`. -/
theorem norm_uAvgSafe_le_one {d : ℕ} (A : HomogeneousLP d) {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) : ‖uAvgSafe A ν x‖ ≤ 1 := by
  have hmax_pos : 0 < max ν (mCount A x : ℝ) := lt_of_lt_of_le hν (le_max_left _ _)
  rw [uAvgSafe, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmax_pos)]
  calc (max ν (mCount A x : ℝ))⁻¹ * ‖((perceptronViolatedRows A x).map normalizeVec).sum‖
      ≤ (max ν (mCount A x : ℝ))⁻¹ * (mCount A x : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_list_sum_normalizeVec_le _) (inv_nonneg.mpr hmax_pos.le)
    _ ≤ (max ν (mCount A x : ℝ))⁻¹ * max ν (mCount A x : ℝ) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hmax_pos.le)
    _ = 1 := inv_mul_cancel₀ hmax_pos.ne'

/-- `⟪x, uAvgSafe A ν x⟫ ≤ 0` for all `ν > 0`. -/
theorem inner_self_uAvgSafe_nonpos {d : ℕ} (A : HomogeneousLP d) {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) : ⟪x, uAvgSafe A ν x⟫ ≤ 0 := by
  have hmax_pos : 0 < max ν (mCount A x : ℝ) := lt_of_lt_of_le hν (le_max_left _ _)
  rw [uAvgSafe, real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmax_pos.le) ?_
  have hsum : ∀ L : HomogeneousLP d,
      (∀ a ∈ L, ⟪normalizeVec a, x⟫ ≤ 0) → ⟪x, (L.map normalizeVec).sum⟫ ≤ 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, inner_add_right]
      have ha : ⟪x, normalizeVec a⟫ ≤ 0 := by
        rw [real_inner_comm]; exact hL a List.mem_cons_self
      linarith [ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)]
  refine hsum (perceptronViolatedRows A x) fun a ha ↦ ?_
  exact (mem_perceptronViolatedRows_iff.mp ha).2

/-- Measurability of `uAvgSafe A ν`. -/
theorem measurable_uAvgSafe {d : ℕ} (A : HomogeneousLP d) (ν : ℝ) :
    Measurable (uAvgSafe A ν) := by
  classical
  have hs_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((perceptronViolatedRows A x).map normalizeVec).sum) := by
    have hL : ∀ L : HomogeneousLP d,
        Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((L.filter (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))).map normalizeVec).sum) := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        have hst : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (((a :: tl).filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).map
              normalizeVec).sum) =
            fun x ↦ (if ⟪normalizeVec a, x⟫ ≤ 0 then normalizeVec a else 0) +
              ((tl.filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).map normalizeVec).sum := by
          ext x; simp only [List.filter_cons]
          by_cases h : ⟪normalizeVec a, x⟫ ≤ 0 <;> simp [h]
        rw [hst]
        exact (Measurable.ite (measurableSet_le (continuous_const.inner continuous_id).measurable
          measurable_const) measurable_const measurable_const).add ih
    exact hL A
  exact (measurable_const.max (measurable_mCount A)).inv.smul hs_meas

/-- Agreement of `uAvgSafe` with `uAvg` when `ν ≤ mCount A x`. -/
theorem uAvgSafe_eq_uAvg {d : ℕ} (A : HomogeneousLP d) {ν : ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hm : ν ≤ (mCount A x : ℝ)) : uAvgSafe A ν x = uAvg A x := by
  simp only [uAvgSafe, uAvg_eq_smul_sum, max_eq_right hm]

/-- Agreement of `rowWeightSafe` with `rowWeight` when `∀ t, ν ≤ mCount A (xs t)`. -/
theorem rowWeightSafe_eq_rowWeight {d T : ℕ} (A : HomogeneousLP d) {ν : ℝ}
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, ν ≤ (mCount A (xs t) : ℝ))
    (a : EuclideanSpace ℝ (Fin d)) : rowWeightSafe A ν xs a = rowWeight A xs a := by
  simp only [rowWeightSafe, rowWeight_eq_avg_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [max_eq_right (hm t)]

/-- Agreement of `rescalingDirectionSafe` with `rescalingDirection` when `∀ t, ν ≤ mCount A (xs t)`.
-/
theorem rescalingDirectionSafe_eq_rescalingDirection {d T : ℕ} (A : HomogeneousLP d) {ν : ℝ}
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t : Fin T, ν ≤ (mCount A (xs t) : ℝ))
    (g : EuclideanSpace ℝ (Fin d)) :
    rescalingDirectionSafe A ν xs g = rescalingDirection A xs g := by
  classical
  simp only [rescalingDirectionSafe, rescalingDirection_eq_sum]
  congr 2
  funext a
  rw [rowWeightSafe_eq_rowWeight A xs hm a]

/-- Helper for safe-denominator insertion sensitivity:
for `ν > 0`, adding one unit vector `r` to a list `L` changes `(max ν L.length)⁻¹ • ∑ ā` by at most
`2 / ν`. -/
private theorem norm_safe_avg_insert_le {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (pre suf : HomogeneousLP d) (r : EuclideanSpace ℝ (Fin d)) :
    ‖(max ν ((pre ++ suf).length : ℝ))⁻¹ • (((pre ++ suf).map normalizeVec).sum) -
      (max ν ((pre ++ r :: suf).length : ℝ))⁻¹ • (((pre ++ r :: suf).map normalizeVec).sum)‖ ≤
      2 / ν := by
  set S := ((pre ++ suf).map normalizeVec).sum
  set m : ℝ := ((pre ++ suf).length : ℝ)
  set D₁ : ℝ := max ν m
  set D₂ : ℝ := max ν (m + 1)
  have hD₁ : 0 < D₁ := lt_of_lt_of_le hν (le_max_left _ _)
  have hD₂ : 0 < D₂ := lt_of_lt_of_le hν (le_max_left _ _)
  have hD₁_ge : ν ≤ D₁ := le_max_left _ _
  have hD₂_ge : ν ≤ D₂ := le_max_left _ _
  have hD₁_m : m ≤ D₁ := le_max_right _ _
  have hD₂_le : D₂ ≤ D₁ + 1 := max_le (by linarith) (by linarith)
  have hD₁_le_D₂ : D₁ ≤ D₂ := max_le_max_left ν (by linarith)
  have hlen : ((pre ++ r :: suf).length : ℝ) = m + 1 := by simp [m]; ring
  have hsum : ((pre ++ r :: suf).map normalizeVec).sum = S + normalizeVec r := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, S]; abel
  rw [hlen, hsum]
  have hdiff : D₁⁻¹ • S - D₂⁻¹ • (S + normalizeVec r) =
      (D₁⁻¹ - D₂⁻¹) • S - D₂⁻¹ • normalizeVec r := by
    rw [smul_add, sub_add_eq_sub_sub, ← sub_smul]
  rw [hdiff]
  have hS : ‖S‖ ≤ m := norm_list_sum_normalizeVec_le (pre ++ suf)
  have hr : ‖normalizeVec r‖ ≤ 1 := norm_normalizeVec_le_one r
  have hinv_diff : 0 ≤ D₁⁻¹ - D₂⁻¹ := by
    rw [sub_nonneg]; exact inv_anti₀ hD₁ hD₁_le_D₂
  have hinv_le : D₁⁻¹ - D₂⁻¹ ≤ (D₁ * D₂)⁻¹ := by
    have heq : D₁⁻¹ - D₂⁻¹ = (D₂ - D₁) / (D₁ * D₂) := by field_simp
    rw [heq, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc ‖(D₁⁻¹ - D₂⁻¹) • S - D₂⁻¹ • normalizeVec r‖
      ≤ ‖(D₁⁻¹ - D₂⁻¹) • S‖ + ‖D₂⁻¹ • normalizeVec r‖ := norm_sub_le _ _
    _ = (D₁⁻¹ - D₂⁻¹) * ‖S‖ + D₂⁻¹ * ‖normalizeVec r‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hinv_diff, abs_of_pos (inv_pos.mpr hD₂)]
    _ ≤ (D₁ * D₂)⁻¹ * D₁ + D₂⁻¹ * 1 := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hD₂.le))
        exact mul_le_mul hinv_le (hS.trans hD₁_m) (norm_nonneg S) (by positivity)
    _ = 2 / D₂ := by field_simp; ring
    _ ≤ 2 / ν := div_le_div_of_nonneg_left zero_le_two hν hD₂_ge

/-- Unconditional global `ℓ₂`-sensitivity `2 / ν` of `uAvgSafe A ν x` on all neighboring LPs
`ListNeighbor A A'` (no condition on `mCount`!). -/
theorem uAvgSafe_sensitivity {d : ℕ} {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    {ν : ℝ} (hν : 0 < ν) (x : EuclideanSpace ℝ (Fin d)) :
    ‖uAvgSafe A ν x - uAvgSafe A' ν x‖ ≤ 2 / ν := by
  classical
  have hfilt := h.filter_eq_or_neighbor (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))
  rcases hfilt with heq | hnb
  · have hu : uAvgSafe A ν x = uAvgSafe A' ν x := by
      simp only [uAvgSafe, mCount_eq_length_violated, perceptronViolatedRows_eq_filter, heq]
    rw [hu, sub_self, norm_zero]
    positivity
  · rcases listNeighbor_iff.mp hnb with ⟨pre, suf, r, h1, h2⟩ | ⟨pre, suf, r, h1, h2⟩
    · simp only [uAvgSafe, mCount_eq_length_violated, perceptronViolatedRows_eq_filter, h1, h2]
      exact norm_safe_avg_insert_le hν pre suf r
    · simp only [uAvgSafe, mCount_eq_length_violated, perceptronViolatedRows_eq_filter, h1, h2]
      rw [norm_sub_rev]
      exact norm_safe_avg_insert_le hν pre suf r

/-- Helper for safe-denominator rescaling direction sensitivity when `A' = pre ++ r :: suf`. -/
private theorem rescalingDirectionSafe_insert_le {d T : ℕ} (hT : 0 < T) {ν : ℝ} (hν : 0 < ν)
    (pre suf : HomogeneousLP d) (r : EuclideanSpace ℝ (Fin d))
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    let A := pre ++ suf
    let A' := pre ++ r :: suf
    ‖rescalingDirectionSafe A ν xs g - rescalingDirectionSafe A' ν xs g‖ ≤ 2 / ν := by
  classical
  intro A A'
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrew : ∀ (B : HomogeneousLP d),
      rescalingDirectionSafe B ν xs g =
        (T : ℝ)⁻¹ • ∑ t : Fin T,
          (max ν (mCount B (xs t) : ℝ))⁻¹ •
            (((B.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
                fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).map normalizeVec).sum := by
    intro B
    have hL : ∀ L : HomogeneousLP d,
        ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
            fun a ↦ rowWeightSafe B ν xs a • normalizeVec a).sum =
          (T : ℝ)⁻¹ • ∑ t : Fin T,
            (max ν (mCount B (xs t) : ℝ))⁻¹ •
              (((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
                  fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).map normalizeVec).sum := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.filter_cons]
        by_cases hg : 0 ≤ ⟪normalizeVec a, g⟫
        · simp only [hg, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih,
            List.filter_cons]
          rw [rowWeightSafe, mul_smul, Finset.sum_smul, ← smul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hx : ⟪normalizeVec a, xs t⟫ ≤ 0
          · simp [hx, smul_add]
          · simp [hx]
        · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact hL B
  rw [hrew A, hrew A', ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hTpos)]
  have hterm : ∀ t : Fin T,
      ‖(max ν (mCount A (xs t) : ℝ))⁻¹ •
          (((A.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
              fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).map normalizeVec).sum -
        (max ν (mCount A' (xs t) : ℝ))⁻¹ •
          (((A'.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
              fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).map normalizeVec).sum‖ ≤ 2 / ν := by
    intro t
    set L₁ := (A.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
      fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)
    set L₂ := (A'.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
      fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)
    set S₁ := (L₁.map normalizeVec).sum
    set m₁ : ℝ := (mCount A (xs t) : ℝ)
    set m₂ : ℝ := (mCount A' (xs t) : ℝ)
    set D₁ : ℝ := max ν m₁
    set D₂ : ℝ := max ν m₂
    have hD₁ : 0 < D₁ := lt_of_lt_of_le hν (le_max_left _ _)
    have hD₂ : 0 < D₂ := lt_of_lt_of_le hν (le_max_left _ _)
    have hm_le : m₁ ≤ m₂ ∧ m₂ ≤ m₁ + 1 := by
      have h1 : mCount A (xs t) ≤ mCount A' (xs t) := by
        simp only [mCount_eq_length_violated, perceptronViolatedRows_eq_filter, A, A',
          List.filter_append, List.filter_cons, List.length_append]
        split_ifs <;> simp
      have h2 : mCount A' (xs t) ≤ mCount A (xs t) + 1 := by
        simp only [mCount_eq_length_violated, perceptronViolatedRows_eq_filter, A, A',
          List.filter_append, List.filter_cons, List.length_append]
        split_ifs <;> simp
        omega
      exact ⟨Nat.cast_le.mpr h1, by dsimp only [m₁, m₂]; exact_mod_cast h2⟩
    have hD₁_le_D₂ : D₁ ≤ D₂ := max_le_max_left ν hm_le.1
    have hD₂_le : D₂ ≤ D₁ + 1 := max_le (by linarith [le_max_left ν m₁])
      (by linarith [le_max_right ν m₁, hm_le.2])
    have hL1_len : (L₁.length : ℝ) ≤ m₁ := by
      have hnat : L₁.length ≤ mCount A (xs t) := by
        have hsub : ∀ L : HomogeneousLP d,
            ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).filter
              fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).length ≤
            (L.filter fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0)).length := by
          intro L; induction L with
          | nil => simp
          | cons a tl ih =>
            simp only [List.filter_cons]
            by_cases h1 : 0 ≤ ⟪normalizeVec a, g⟫ <;>
              by_cases h2 : ⟪normalizeVec a, xs t⟫ ≤ 0
            · simp only [h1, h2, decide_true, ↓reduceIte, List.filter_cons, List.length_cons]
              omega
            · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.filter_cons]
              omega
            · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.length_cons]
              omega
            · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              omega
        exact hsub A
      exact Nat.cast_le.mpr hnat
    have hS₁ : ‖S₁‖ ≤ D₁ := (norm_list_sum_normalizeVec_le L₁).trans
      (hL1_len.trans (le_max_right _ _))
    have hS₂_diff : ‖(L₂.map normalizeVec).sum - S₁‖ ≤ 1 := by
      have heq : (L₂.map normalizeVec).sum - S₁ =
          if 0 ≤ ⟪normalizeVec r, g⟫ ∧ ⟪normalizeVec r, xs t⟫ ≤ 0 then normalizeVec r else 0 := by
        simp only [L₂, S₁, L₁, A, A', List.filter_append, List.filter_cons, List.map_append,
          List.sum_append]
        by_cases hg : 0 ≤ ⟪normalizeVec r, g⟫
        · by_cases hx : ⟪normalizeVec r, xs t⟫ ≤ 0
          · simp only [hg, hx, decide_true, ↓reduceIte, List.filter_cons, List.map_cons,
              List.sum_cons, and_self]
            abel
          · simp only [hg, hx, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_cons, and_false]
            abel
        · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]
          abel
      rw [heq]
      split_ifs
      · exact norm_normalizeVec_le_one r
      · simp
    have hsplit : D₁⁻¹ • S₁ - D₂⁻¹ • (L₂.map normalizeVec).sum =
        (D₁⁻¹ - D₂⁻¹) • S₁ - D₂⁻¹ • ((L₂.map normalizeVec).sum - S₁) := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have hinv_nn : 0 ≤ D₁⁻¹ - D₂⁻¹ := sub_nonneg.mpr (inv_anti₀ hD₁ hD₁_le_D₂)
    have hinv_le : D₁⁻¹ - D₂⁻¹ ≤ (D₁ * D₂)⁻¹ := by
      have heq : D₁⁻¹ - D₂⁻¹ = (D₂ - D₁) / (D₁ * D₂) := by field_simp
      rw [heq, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc ‖(D₁⁻¹ - D₂⁻¹) • S₁ - D₂⁻¹ • ((L₂.map normalizeVec).sum - S₁)‖
        ≤ ‖(D₁⁻¹ - D₂⁻¹) • S₁‖ + ‖D₂⁻¹ • ((L₂.map normalizeVec).sum - S₁)‖ := norm_sub_le _ _
      _ = (D₁⁻¹ - D₂⁻¹) * ‖S₁‖ + D₂⁻¹ * ‖(L₂.map normalizeVec).sum - S₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hinv_nn, abs_of_pos (inv_pos.mpr hD₂)]
      _ ≤ (D₁ * D₂)⁻¹ * D₁ + D₂⁻¹ * 1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hS₂_diff (inv_nonneg.mpr hD₂.le))
          exact mul_le_mul hinv_le hS₁ (norm_nonneg S₁) (by positivity)
      _ = 2 / D₂ := by field_simp; ring
      _ ≤ 2 / ν := div_le_div_of_nonneg_left zero_le_two hν (le_max_left _ _)
  calc (T : ℝ)⁻¹ * ‖∑ t : Fin T, _‖
      ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hTpos.le)
    _ ≤ (T : ℝ)⁻¹ * ∑ _t : Fin T, (2 / ν) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t) (inv_nonneg.mpr hTpos.le)
    _ = 2 / ν := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hTpos.ne', one_mul]

/-- Unconditional global `ℓ₂`-sensitivity `2 / ν` of `rescalingDirectionSafe A ν xs g` on all
neighboring LPs `ListNeighbor A A'` (no condition on `mCount`!). -/
theorem rescalingDirectionSafe_sensitivity {d T : ℕ} (hT : 0 < T)
    {A A' : HomogeneousLP d} (h : ListNeighbor A A') {ν : ℝ} (hν : 0 < ν)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    ‖rescalingDirectionSafe A ν xs g - rescalingDirectionSafe A' ν xs g‖ ≤ 2 / ν := by
  rcases listNeighbor_iff.mp h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · exact rescalingDirectionSafe_insert_le hT hν pre suf r xs g
  · rw [norm_sub_rev]
    exact rescalingDirectionSafe_insert_le hT hν pre suf r xs g

/-! ### Iterated Rescaling Maps Across Epochs -/

/-- Apply an optional rescaling vector `oc : Option ℝᵈ` to an LP `A`: if `oc = some c` with
`c ≠ 0`, return `rescaleLP c A`, otherwise leave `A` unchanged. -/
@[expose] noncomputable def applyOptRescaleLP {d : ℕ}
    (oc : Option (EuclideanSpace ℝ (Fin d))) (A : HomogeneousLP d) : HomogeneousLP d := by
  classical
  exact match oc with
    | some c => if c ≠ 0 then rescaleLP c A else A
    | none => A

/-- Apply an optional rescaling map `M_c` to a vector `x`: if `oc = some c` with `c ≠ 0`,
return `rescaleMap c x`, otherwise `x`. -/
@[expose] noncomputable def applyOptRescaleVec {d : ℕ}
    (oc : Option (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact match oc with
    | some c => if c ≠ 0 then rescaleMap c x else x
    | none => x

/-- Apply a list of optional rescalings (ordered oldest-first) to an LP `A`:
`A_{k+1} = applyOptRescaleLP oc_k A_k`. -/
@[expose] noncomputable def applyRescalingsLP {d : ℕ} :
    List (Option (EuclideanSpace ℝ (Fin d))) → HomogeneousLP d → HomogeneousLP d
  | [], A => A
  | oc :: ocs, A => applyRescalingsLP ocs (applyOptRescaleLP oc A)

/-- Right-multiplied rescaling matrix action `B_k(x)` corresponding to `applyRescalingsLP`:
for `oc :: ocs`, `B_{k+1}(x) = M_{oc_0}(M_{oc_1}(... x))`. -/
@[expose] noncomputable def applyRescalingsVec {d : ℕ} :
    List (Option (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)
  | [], x => x
  | oc :: ocs, x => applyOptRescaleVec oc (applyRescalingsVec ocs x)

theorem applyOptRescaleVec_none {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    applyOptRescaleVec none x = x := by rfl

theorem applyRescalingsLP_nil {d : ℕ} (A : HomogeneousLP d) :
    applyRescalingsLP [] A = A := by rfl

theorem applyRescalingsLP_cons {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    (ocs : List (Option (EuclideanSpace ℝ (Fin d)))) (A : HomogeneousLP d) :
    applyRescalingsLP (oc :: ocs) A = applyRescalingsLP ocs (applyOptRescaleLP oc A) := by rfl

theorem applyRescalingsVec_nil {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    applyRescalingsVec [] x = x := by rfl

theorem applyRescalingsVec_cons {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    (ocs : List (Option (EuclideanSpace ℝ (Fin d)))) (x : EuclideanSpace ℝ (Fin d)) :
    applyRescalingsVec (oc :: ocs) x = applyOptRescaleVec oc (applyRescalingsVec ocs x) := by rfl

/-- `applyOptRescaleLP` preserves `ListNeighbor`. -/
theorem listNeighbor_applyOptRescaleLP {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    {A A' : HomogeneousLP d} (h : ListNeighbor A A') :
    ListNeighbor (applyOptRescaleLP oc A) (applyOptRescaleLP oc A') := by
  classical
  cases oc with
  | none => exact h
  | some c =>
    simp only [applyOptRescaleLP]
    split_ifs
    · rw [rescaleLP_eq_map, rescaleLP_eq_map]; exact h.map (rescaleMap c)
    · exact h

/-- `applyRescalingsLP` preserves `ListNeighbor`. -/
theorem listNeighbor_applyRescalingsLP {d : ℕ}
    (ocs : List (Option (EuclideanSpace ℝ (Fin d)))) {A A' : HomogeneousLP d}
    (h : ListNeighbor A A') :
    ListNeighbor (applyRescalingsLP ocs A) (applyRescalingsLP ocs A') := by
  induction ocs generalizing A A' with
  | nil => exact h
  | cons oc tl ih => exact ih (listNeighbor_applyOptRescaleLP oc h)

/-- `applyOptRescaleLP` preserves nonzero rows. -/
theorem applyOptRescaleLP_nonzero {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    {A : HomogeneousLP d} (hA : ∀ a ∈ A, a ≠ 0) :
    ∀ a ∈ applyOptRescaleLP oc A, a ≠ 0 := by
  classical
  cases oc with
  | none => exact hA
  | some c =>
    simp only [applyOptRescaleLP]
    split_ifs with hc
    · intro b hb
      rw [rescaleLP_eq_map, List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      intro h0
      have h1 := stretchMap_rescaleMap hc a
      rw [h0, map_zero] at h1
      exact hA a ha h1.symm
    · exact hA

/-- `applyRescalingsLP` preserves nonzero rows. -/
theorem applyRescalingsLP_nonzero {d : ℕ} (ocs : List (Option (EuclideanSpace ℝ (Fin d))))
    {A : HomogeneousLP d} (hA : ∀ a ∈ A, a ≠ 0) :
    ∀ a ∈ applyRescalingsLP ocs A, a ≠ 0 := by
  induction ocs generalizing A with
  | nil => exact hA
  | cons oc tl ih => exact ih (applyOptRescaleLP_nonzero oc hA)

/-- `applyOptRescaleVec` preserves nonzeroness. -/
theorem applyOptRescaleVec_ne_zero {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    applyOptRescaleVec oc x ≠ 0 := by
  classical
  cases oc with
  | none => exact hx
  | some c =>
    simp only [applyOptRescaleVec]
    split_ifs with hc
    · intro h0
      have h1 := stretchMap_rescaleMap hc x
      rw [h0, map_zero] at h1
      exact hx h1.symm
    · exact hx

/-- `applyRescalingsVec` preserves nonzeroness. -/
theorem applyRescalingsVec_ne_zero {d : ℕ} (ocs : List (Option (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    applyRescalingsVec ocs x ≠ 0 := by
  induction ocs with
  | nil => exact hx
  | cons oc tl ih => exact applyOptRescaleVec_ne_zero oc ih

/-- `applyOptRescaleLP` preserves `violatedCount` via `applyOptRescaleVec`. -/
theorem violatedCount_applyOptRescaleLP {d : ℕ} (oc : Option (EuclideanSpace ℝ (Fin d)))
    (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount (applyOptRescaleLP oc A) x = violatedCount A (applyOptRescaleVec oc x) := by
  classical
  cases oc with
  | none => rfl
  | some c =>
    simp only [applyOptRescaleLP, applyOptRescaleVec]
    split_ifs
    · have hL : ∀ L : HomogeneousLP d,
          violatedCount (rescaleLP c L) x = violatedCount L (rescaleMap c x) := by
        intro L; induction L with
        | nil =>
          have hnil : ∀ y : EuclideanSpace ℝ (Fin d),
              violatedCount ([] : HomogeneousLP d) y = 0 := fun y ↦ by
            have h0 := violatedCount_append ([] : HomogeneousLP d) [] y
            simp only [List.nil_append] at h0; omega
          simp [rescaleLP_eq_map, hnil]
        | cons a tl ih =>
          have hcons : a :: tl = [a] ++ tl := rfl
          have hmap : rescaleLP c (a :: tl) = [rescaleMap c a] ++ rescaleLP c tl := by
            simp [rescaleLP_eq_map]
          rw [hmap, violatedCount_append, ih]
          conv_rhs => rw [hcons, violatedCount_append]
          congr 1
          rw [violatedCount_singleton, violatedCount_singleton, inner_rescaleMap_left]
      exact hL A
    · rfl

/-- Right-multiplication invariance of `violatedCount` across iterated rescalings:
`violatedCount (applyRescalingsLP ocs A) x = violatedCount A (applyRescalingsVec ocs x)`. -/
theorem violatedCount_applyRescalingsLP {d : ℕ}
    (ocs : List (Option (EuclideanSpace ℝ (Fin d)))) (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount (applyRescalingsLP ocs A) x = violatedCount A (applyRescalingsVec ocs x) := by
  induction ocs generalizing A with
  | nil => rfl
  | cons oc tl ih =>
    simp only [applyRescalingsLP, applyRescalingsVec]
    rw [ih (applyOptRescaleLP oc A), violatedCount_applyOptRescaleLP]

/-- `violatedCount A x ≤ mCount A x` for every LP `A` and vector `x`. -/
theorem violatedCount_le_mCount {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount A x ≤ mCount A x := by
  rw [mCount_eq_nonposCount]
  exact violatedCount_le_nonposCount A x

/-- `applyRescalingsLP` preserves list length. -/
theorem length_applyRescalingsLP {d : ℕ} (ocs : List (Option (EuclideanSpace ℝ (Fin d))))
    (A : HomogeneousLP d) : (applyRescalingsLP ocs A).length = A.length := by
  induction ocs generalizing A with
  | nil => rfl
  | cons oc tl ih =>
    simp only [applyRescalingsLP]
    rw [ih]
    classical
    cases oc with
    | none => rfl
    | some c =>
      simp only [applyOptRescaleLP]
      split_ifs
      · simp [rescaleLP_eq_map]
      · rfl

/-- `mCount A 0 = A.length` since every inner product with `0` is `0 ≤ 0`. -/
theorem mCount_zero {d : ℕ} (A : HomogeneousLP d) : mCount A 0 = A.length := by
  classical
  simp [mCount_eq_length_violated, perceptronViolatedRows_eq_filter]

/-- `violatedCount A x ≤ A.length` for every `x`. -/
theorem violatedCount_le_length {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    violatedCount A x ≤ A.length := by
  induction A with
  | nil =>
    have h0 := violatedCount_append ([] : HomogeneousLP d) [] x
    simp only [List.nil_append] at h0
    omega
  | cons a tl ih =>
    have hcons : a :: tl = [a] ++ tl := rfl
    rw [hcons, violatedCount_append, violatedCount_singleton]
    simp only [List.cons_append, List.nil_append, List.length_cons]
    split_ifs <;> omega

/-- Every LP with positive margin `ρ₀ > 0` has all nonzero rows. -/
theorem nonzero_rows_of_hasMargin {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hM : HasMargin A ρ₀) : ∀ a ∈ A, a ≠ 0 := by
  obtain ⟨x, _, hmargin⟩ := hasMargin_iff.mp hM
  intro a ha h0
  have hle := hmargin a ha
  rw [h0, normalizeVec_zero, inner_zero_left] at hle
  linarith

/-! ### Worst-Case Volume Drop and Markov-Budget Volume Ceiling -/

/-- For any nonzero vector `c`, `‖stretchMap c x‖ ≤ 2 ‖x‖` for all `x ∈ ℝᵈ`. -/
theorem norm_stretchMap_le_two_mul {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : ‖stretchMap c x‖ ≤ 2 * ‖x‖ := by
  have h1 : ‖normalizeVec c‖ = 1 := norm_normalizeVec_of_ne_zero hc
  have hsq : ‖stretchMap c x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [stretchMap_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, h1, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm (normalizeVec c) x]
    have hcs : ⟪normalizeVec c, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := abs_real_inner_le_norm (normalizeVec c) x
      rw [h1, one_mul] at h
      have hsq' : |⟪normalizeVec c, x⟫| ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hsq'
    nlinarith
  nlinarith [norm_nonneg (stretchMap c x), norm_nonneg x]

/-- **Worst-case volume drop bound**: for ANY nonzero `c` and ANY homogeneous LP `A`,
`vol(F_c(𝒫) ∩ ℬ) ≥ exp(-d) * vol(𝒫 ∩ ℬ)` (in fact `≥ 2^{-(d-1)} * vol(𝒫 ∩ ℬ)`). -/
theorem volume_stretchMap_ge_exp_neg_d {d : ℕ} (A : HomogeneousLP d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    ENNReal.ofReal (Real.exp (-(d : ℝ))) * volume (feasibleCone A ∩ unitBall d) ≤
      volume ((stretchMap c '' feasibleCone A) ∩ unitBall d) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((2 : ℝ)⁻¹) • stretchMap c
  have hsub : L '' (feasibleCone A ∩ unitBall d) ⊆
      (stretchMap c '' feasibleCone A) ∩ unitBall d := by
    rintro y ⟨x, ⟨hxP, hxB⟩, rfl⟩
    constructor
    · refine ⟨(2 : ℝ)⁻¹ • x, ?_, by simp [L]⟩
      rw [mem_feasibleCone_iff] at hxP ⊢
      intro a ha
      rw [real_inner_smul_right]
      exact mul_nonneg (by positivity) (hxP a ha)
    · rw [mem_unitBall_iff] at hxB ⊢
      change ‖(2 : ℝ)⁻¹ • stretchMap c x‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h2 := norm_stretchMap_le_two_mul hc x
      linarith
  have hdet : LinearMap.det L = ((2 : ℝ)⁻¹) ^ d * 2 := by
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin, det_stretchMap hc]
  have hfactor : Real.exp (-(d : ℝ)) ≤ |LinearMap.det L| := by
    rw [hdet, abs_of_pos (by positivity)]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ two_pos h2e
    calc Real.exp (-(d : ℝ)) = Real.exp ((d : ℕ) * (-1 : ℝ)) := by ring_nf
      _ = (Real.exp (-1)) ^ d := Real.exp_nat_mul _ _
      _ ≤ ((2 : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hinv d
      _ ≤ ((2 : ℝ)⁻¹) ^ d * 2 := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) d]
  calc ENNReal.ofReal (Real.exp (-(d : ℝ))) * volume (feasibleCone A ∩ unitBall d)
      ≤ ENNReal.ofReal |LinearMap.det L| * volume (feasibleCone A ∩ unitBall d) := by gcongr
    _ = volume (L '' (feasibleCone A ∩ unitBall d)) :=
        (Measure.addHaar_image_linearMap volume L _).symm
    _ ≤ volume ((stretchMap c '' feasibleCone A) ∩ unitBall d) := measure_mono hsub

/-- Worst-case volume drop for `applyOptRescaleLP oc A` (including `none` or `c = 0`, where volume
is unchanged and `1 ≥ exp(-d)`). -/
theorem volume_applyOptRescaleLP_ge_exp_neg_d {d : ℕ}
    (oc : Option (EuclideanSpace ℝ (Fin d))) (A : HomogeneousLP d) :
    ENNReal.ofReal (Real.exp (-(d : ℝ))) * volume (feasibleCone A ∩ unitBall d) ≤
      volume (feasibleCone (applyOptRescaleLP oc A) ∩ unitBall d) := by
  classical
  have hle1 : Real.exp (-(d : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [Nat.cast_nonneg (α := ℝ) d]
  cases oc with
  | none =>
    calc ENNReal.ofReal (Real.exp (-(d : ℝ))) * volume (feasibleCone A ∩ unitBall d)
        ≤ ENNReal.ofReal 1 * volume (feasibleCone A ∩ unitBall d) := by gcongr
      _ = volume (feasibleCone (applyOptRescaleLP none A) ∩ unitBall d) := by
          simp [applyOptRescaleLP]
  | some c =>
    simp only [applyOptRescaleLP]
    split_ifs with hc
    · rw [feasibleCone_rescaleLP hc]
      exact volume_stretchMap_ge_exp_neg_d A hc
    · calc ENNReal.ofReal (Real.exp (-(d : ℝ))) * volume (feasibleCone A ∩ unitBall d)
          ≤ ENNReal.ofReal 1 * volume (feasibleCone A ∩ unitBall d) := by gcongr
        _ = volume (feasibleCone A ∩ unitBall d) := by simp

/-- **Robust Markov-budget volume ceiling**: starting from `A₀` with `HasMargin A₀ ρ₀`
(`d ≥ 1`, `0 < ρ₀ ≤ 1`), over `τ ≥ 120 d log(2 / ρ₀)` epochs with rescalings
`ocs : Fin τ → Option ℝᵈ`, it is impossible for strictly fewer than `τ / (200 d)` epochs to fail
Lemma `lem:increase-volume`. Equivalently, if `A₀` has margin `ρ₀` and `τ` epochs do not halt, at
least `τ / (200 d)` epochs must fail Lemma `lem:increase-volume`. -/
theorem bad_epochs_ge_of_nonhalting {d τ : ℕ} (hd : 0 < d) {ρ₀ : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) {A₀ : HomogeneousLP d} (hM : HasMargin A₀ ρ₀)
    (hτ : 120 * (d : ℝ) * Real.log (2 / ρ₀) ≤ τ)
    (ocs : Fin τ → Option (EuclideanSpace ℝ (Fin d))) :
    let As : ℕ → HomogeneousLP d :=
      fun k ↦ Nat.rec A₀
        (fun j cur ↦ if h : j < τ then applyOptRescaleLP (ocs ⟨j, h⟩) cur else cur) k
    let bad : Fin τ → Prop := fun k ↦
      ¬ (∃ c, ocs k = some c ∧ c ≠ 0 ∧
        ∀ x ∈ feasibleCone (As k.1) ∩ unitBall d,
          ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d))
    (τ : ℝ) / (200 * (d : ℝ)) ≤
      ∑ k : Fin τ, by classical exact if bad k then (1 : ℝ) else 0 := by
  classical
  intro As bad
  by_contra hlt
  push Not at hlt
  set B : ℝ := ∑ k : Fin τ, if bad k then (1 : ℝ) else 0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstep : ∀ k (hk : k ≤ τ),
      ENNReal.ofReal (Real.exp (∑ j : Fin k,
          if bad ⟨j.1, lt_of_lt_of_le j.2 hk⟩ then -(d : ℝ) else (1 / 51 : ℝ))) *
        volume (feasibleCone A₀ ∩ unitBall d) ≤
        volume (feasibleCone (As k) ∩ unitBall d) := by
    intro k
    induction k with
    | zero => intro _; simp [As]
    | succ k ih =>
      intro hk
      have hkτ : k < τ := Nat.lt_of_succ_le hk
      have hAs_succ : As (k + 1) = applyOptRescaleLP (ocs ⟨k, hkτ⟩) (As k) := by
        simp [As, hkτ]
      rw [Fin.sum_univ_castSucc, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          mul_comm (ENNReal.ofReal (Real.exp _)) (ENNReal.ofReal (Real.exp _)), mul_assoc,
          hAs_succ]
      have hih := ih (Nat.le_of_lt hk)
      have hvol_k : ENNReal.ofReal (Real.exp
            (if bad ⟨k, hkτ⟩ then -(d : ℝ) else (1 / 51 : ℝ))) *
          volume (feasibleCone (As k) ∩ unitBall d) ≤
          volume (feasibleCone (applyOptRescaleLP (ocs ⟨k, hkτ⟩) (As k)) ∩ unitBall d) := by
        split_ifs with hb
        · exact volume_applyOptRescaleLP_ge_exp_neg_d (ocs ⟨k, hkτ⟩) (As k)
        · dsimp only [bad] at hb
          push Not at hb
          obtain ⟨c, hoc, hcnz, hcbnd⟩ := hb
          have hEq : applyOptRescaleLP (ocs ⟨k, hkτ⟩) (As k) = rescaleLP c (As k) := by
            simp [hoc, applyOptRescaleLP, hcnz]
          rw [hEq, feasibleCone_rescaleLP hcnz]
          calc ENNReal.ofReal (Real.exp (1 / 51 : ℝ)) * volume (feasibleCone (As k) ∩ unitBall d)
              ≤ ENNReal.ofReal (102 / 100 : ℝ) * volume (feasibleCone (As k) ∩ unitBall d) := by
                gcongr; exact exp_inv_51_le_102_div_100
            _ ≤ volume ((stretchMap c '' feasibleCone (As k)) ∩ unitBall d) :=
                increase_volume hd hcnz hcbnd
      calc ENNReal.ofReal (Real.exp (if bad ⟨k, hkτ⟩ then -(d : ℝ) else (1 / 51 : ℝ))) *
              (ENNReal.ofReal (Real.exp (∑ j : Fin k, _)) *
                volume (feasibleCone A₀ ∩ unitBall d))
          ≤ ENNReal.ofReal (Real.exp (if bad ⟨k, hkτ⟩ then -(d : ℝ) else (1 / 51 : ℝ))) *
              volume (feasibleCone (As k) ∩ unitBall d) := by
            gcongr; simpa [Fin.val_castSucc] using hih
        _ ≤ volume (feasibleCone (applyOptRescaleLP (ocs ⟨k, hkτ⟩) (As k)) ∩ unitBall d) := hvol_k
  have hfinal := hstep τ le_rfl
  have hsum_eq : ∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ)) =
      (τ : ℝ) / 51 - ((d : ℝ) + 1 / 51) * B := by
    have hpt : ∀ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ)) =
        (1 / 51 : ℝ) - ((d : ℝ) + 1 / 51) * (if bad j then (1 : ℝ) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hlog_pos : 0 < Real.log (2 / ρ₀) := Real.log_pos (by rw [one_lt_div hρ0]; linarith)
  have hτ_pos : (0 : ℝ) < τ := lt_of_lt_of_le (by positivity) hτ
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hgt_exp : (d : ℝ) * Real.log (2 / ρ₀) <
      ∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ)) := by
    rw [hsum_eq]
    have hBd : ((d : ℝ) + 1 / 51) * B ≤ (2 * (d : ℝ)) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB_nn
    have h2dB : 2 * (d : ℝ) * B < (τ : ℝ) / 100 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 200 * d)).mp hlt
      linarith
    linarith
  have hinit := initial_volume_half_lower_bound hρ0 hρ1 hM
  have hgt1 : (1 : ℝ) <
      Real.exp (∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ))) * (ρ₀ / 2) ^ d := by
    have h2 : (ρ₀ / 2) ^ d = Real.exp (-(d : ℝ) * Real.log (2 / ρ₀)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]
    rw [h2, ← Real.exp_add]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  have hunit : unitBall d = Metric.closedBall 0 1 := by
    ext x; rw [mem_unitBall_iff, Metric.mem_closedBall, dist_zero_right]
  have hball_pos : (0 : ℝ≥0∞) < volume (unitBall d) := by
    rw [hunit]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)
  have hball_fin : volume (unitBall d) ≠ ⊤ := by rw [hunit]; exact measure_closedBall_lt_top.ne
  have hgt_vol : volume (unitBall d) < volume (feasibleCone (As τ) ∩ unitBall d) := by
    calc volume (unitBall d)
        = ENNReal.ofReal 1 * volume (unitBall d) := by simp
      _ < ENNReal.ofReal (Real.exp (∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ))) *
            (ρ₀ / 2) ^ d) * volume (unitBall d) := by
          rw [mul_comm (ENNReal.ofReal 1), mul_comm _ (volume (unitBall d))]
          refine ENNReal.mul_lt_mul_right hball_pos.ne' hball_fin ?_
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt1
      _ = ENNReal.ofReal (Real.exp (∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ)))) *
            (ENNReal.ofReal ((ρ₀ / 2) ^ d) * volume (unitBall d)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (∑ j : Fin τ, (if bad j then -(d : ℝ) else (1 / 51 : ℝ)))) *
            volume (feasibleCone A₀ ∩ unitBall d) := by gcongr
      _ ≤ volume (feasibleCone (As τ) ∩ unitBall d) := hfinal
  exact not_lt_of_ge (measure_mono Set.inter_subset_right) hgt_vol

end Papers.arxiv_2507_10946
