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

public import Papers.arxiv_2507_10946.AdaptiveComposition

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Privacy Analysis of the Private Perceptron Algorithm (Section 3.2)

This module formalizes the sensitivity claims, per-iteration privacy lemmas, and full adaptive
composition privacy analysis for Algorithms 1 and 2 (`alg:private-perceptron`,
`alg:private-perceptron-epoch`) of Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* **Claim `claim:perceptron-sensitivity`** (`main.tex:494-498, 1004-1024`):
  `mCount_sensitivity` (`ℓ₁`-sensitivity `1`) and `uAvg_sensitivity` (`ℓ₂`-sensitivity `2 / m⁽ᵗ⁾`).
* **Lemma `lem:privacy-perceptron`** (`main.tex:487-490, 500-520`):
  `perceptronStep_dp` (parameterized `(ε_L + ε_G, δ / (2 T))`-DP, yielding `(2 ε, δ / (2 T))`-DP
  for the paper's unhalved constants and `(ε, δ / (2 T))`-DP when splitting `ε / 2` each between
  the Laplace threshold check and the Gaussian update).
* **Claim `claim:rescaling-sensitivity`** (`main.tex:528-531, 1026-1067`):
  `rescalingDirection_sensitivity` (`ℓ₂`-sensitivity `2 / m` where `m = min_t m⁽ᵗ⁾`).
* **Lemma `lem:privacy-rescaling`** (`main.tex:521-524, 533-546`):
  `rescalingStep_dp` and `rescaling_entry_prob_le` for `m < ν`.
* **Proposition `prop:main-privacy-lemma`** (`main.tex:480-484, 548-551`):
  `adaptiveKernelChain_dp` (general heterogeneous `k`-step adaptive advanced composition via
  `AdaptiveComposition`) and `privatePerceptron_advanced_dp` for Algorithm 1.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Perceptron Phase Statistics and Sensitivity (Claim `claim:perceptron-sensitivity`) -/

/-- The list of rows `a ∈ A` with `⟪normalizeVec a, x⟫ ≤ 0` (the set `S⁽ᵗ⁾` in Algorithm 2,
Line 5). -/
@[expose] noncomputable def perceptronViolatedRows {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) : HomogeneousLP d := by
  classical
  exact A.filter (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))

/-- Count `m⁽ᵗ⁾ = |S⁽ᵗ⁾|` of constraints with `⟪normalizeVec a, x⟫ ≤ 0`. -/
@[expose] noncomputable def mCount {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  (perceptronViolatedRows A x).length

/-- Average of normalized violated rows `u⁽ᵗ⁾ = (1 / m⁽ᵗ⁾) ∑_{i ∈ S⁽ᵗ⁾} āᵢ` (equal to `0` when
`m⁽ᵗ⁾ = 0`, Algorithm 2, Line 7). -/
@[expose] noncomputable def uAvg {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (mCount A x : ℝ)⁻¹ • ((perceptronViolatedRows A x).map normalizeVec).sum

theorem perceptronViolatedRows_eq_filter {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    perceptronViolatedRows A x =
      A.filter (fun a ↦ @decide (⟪normalizeVec a, x⟫ ≤ 0) (Classical.propDecidable _)) := by rfl

theorem mem_perceptronViolatedRows_iff {d : ℕ} {A : HomogeneousLP d}
    {x a : EuclideanSpace ℝ (Fin d)} :
    a ∈ perceptronViolatedRows A x ↔ a ∈ A ∧ ⟪normalizeVec a, x⟫ ≤ 0 := by
  classical
  simp [perceptronViolatedRows]

theorem mCount_eq_length_violated {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    mCount A x = (perceptronViolatedRows A x).length := by rfl

theorem uAvg_eq_smul_sum {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    uAvg A x = (mCount A x : ℝ)⁻¹ • ((perceptronViolatedRows A x).map normalizeVec).sum := by rfl

/-- `mCount A x` equals `nonposCount A x`. -/
theorem mCount_eq_nonposCount {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    mCount A x = nonposCount A x := by
  classical
  have hnil : nonposCount ([] : HomogeneousLP d) x = 0 := by
    have := nonposCount_append ([] : HomogeneousLP d) [] x
    simp only [List.nil_append] at this
    omega
  induction A with
  | nil => simp [mCount, perceptronViolatedRows, hnil]
  | cons a tl ih =>
    have hcons : a :: tl = [a] ++ tl := rfl
    rw [hcons, nonposCount_append, nonposCount_singleton, ← ih]
    simp only [mCount, perceptronViolatedRows, List.cons_append, List.nil_append,
      List.filter_cons]
    by_cases h : ⟪normalizeVec a, x⟫ ≤ 0
    · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- The `ℓ₂`-norm of the sum of normalized rows is bounded by the list length. -/
theorem norm_list_sum_normalizeVec_le {d : ℕ} (L : HomogeneousLP d) :
    ‖(L.map normalizeVec).sum‖ ≤ L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc ‖normalizeVec a + (tl.map normalizeVec).sum‖
        ≤ ‖normalizeVec a‖ + ‖(tl.map normalizeVec).sum‖ := norm_add_le _ _
      _ ≤ 1 + (tl.length : ℝ) := add_le_add (norm_normalizeVec_le_one a) ih
      _ = (tl.length : ℝ) + 1 := add_comm _ _

/-- The average `uAvg A x` has Euclidean norm at most `1`. -/
theorem norm_uAvg_le_one {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖uAvg A x‖ ≤ 1 := by
  rw [uAvg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rcases Nat.eq_zero_or_pos (mCount A x) with hm | hm
  · simp [hm]
  · have hm_pos : (0 : ℝ) < mCount A x := Nat.cast_pos.mpr hm
    calc (mCount A x : ℝ)⁻¹ * ‖((perceptronViolatedRows A x).map normalizeVec).sum‖
        ≤ (mCount A x : ℝ)⁻¹ * (mCount A x : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_list_sum_normalizeVec_le _) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'

/-- `⟪x, uAvg A x⟫ ≤ 0` for every `x` and `A` (used in Claim `claim:solution-length-bound`,
`main.tex:713`). -/
theorem inner_self_uAvg_nonpos {d : ℕ} (A : HomogeneousLP d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, uAvg A x⟫ ≤ 0 := by
  rw [uAvg, real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  have hsum : ∀ L : HomogeneousLP d,
      (∀ a ∈ L, ⟪normalizeVec a, x⟫ ≤ 0) → ⟪x, (L.map normalizeVec).sum⟫ ≤ 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, inner_add_right]
      have ha : ⟪x, normalizeVec a⟫ ≤ 0 := by
        rw [real_inner_comm]; exact hL a List.mem_cons_self
      have htl := ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
      linarith
  refine hsum (perceptronViolatedRows A x) fun a ha ↦ ?_
  classical
  simp only [perceptronViolatedRows, List.mem_filter, decide_eq_true_eq] at ha
  exact ha.2

/-- **Claim `claim:perceptron-sensitivity` (Part 1, `main.tex:495-496`)**: `m⁽ᵗ⁾` has `ℓ₁`
sensitivity `1` on neighboring LPs `A, A'`. -/
theorem mCount_sensitivity {d : ℕ} {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    (x : EuclideanSpace ℝ (Fin d)) : |(mCount A x : ℝ) - (mCount A' x : ℝ)| ≤ 1 := by
  rw [mCount_eq_nonposCount, mCount_eq_nonposCount]
  exact nonposCount_sensitivity h x

/-- Helper: inserting one row `r` into `L` changes the normalized average by at most
`2 / L.length` when `1 ≤ L.length`. -/
private theorem norm_avg_insert_le {d : ℕ} (pre suf : HomogeneousLP d)
    (r : EuclideanSpace ℝ (Fin d)) (hpos : 1 ≤ (pre ++ suf).length) :
    ‖((pre ++ suf).length : ℝ)⁻¹ • (((pre ++ suf).map normalizeVec).sum) -
      (((pre ++ r :: suf).length : ℝ)⁻¹ • (((pre ++ r :: suf).map normalizeVec).sum))‖ ≤
      2 / ((pre ++ suf).length : ℝ) := by
  set S := ((pre ++ suf).map normalizeVec).sum
  set m : ℝ := ((pre ++ suf).length : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have hlen : ((pre ++ r :: suf).length : ℝ) = m + 1 := by
    simp [m]; ring
  have hsum : ((pre ++ r :: suf).map normalizeVec).sum = S + normalizeVec r := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, S]
    abel
  rw [hlen, hsum]
  have hdiff : m⁻¹ • S - (m + 1)⁻¹ • (S + normalizeVec r) =
      (m * (m + 1))⁻¹ • S - (m + 1)⁻¹ • normalizeVec r := by
    rw [smul_add, sub_add_eq_sub_sub, ← sub_smul]
    congr 2
    have hm1 : m + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hdiff]
  have hS : ‖S‖ ≤ m := norm_list_sum_normalizeVec_le (pre ++ suf)
  have hr : ‖normalizeVec r‖ ≤ 1 := norm_normalizeVec_le_one r
  calc ‖(m * (m + 1))⁻¹ • S - (m + 1)⁻¹ • normalizeVec r‖
      ≤ ‖(m * (m + 1))⁻¹ • S‖ + ‖(m + 1)⁻¹ • normalizeVec r‖ := norm_sub_le _ _
    _ = (m * (m + 1))⁻¹ * ‖S‖ + (m + 1)⁻¹ * ‖normalizeVec r‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity), abs_of_pos (by positivity)]
    _ ≤ (m * (m + 1))⁻¹ * m + (m + 1)⁻¹ * 1 := by gcongr
    _ = 2 / (m + 1) := by
        have hm1 : m + 1 ≠ 0 := by linarith
        field_simp; ring
    _ ≤ 2 / m := div_le_div_of_nonneg_left zero_le_two hm (by linarith)

/-- **Claim `claim:perceptron-sensitivity` (Part 2, `main.tex:496-497, 1004-1024`)**:
for neighboring LPs `A, A'` and any `x` with `1 ≤ mCount A x`,
`‖uAvg A x - uAvg A' x‖ ≤ 2 / mCount A x`. -/
theorem uAvg_sensitivity {d : ℕ} {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    (x : EuclideanSpace ℝ (Fin d)) (hm : 1 ≤ mCount A x) :
    ‖uAvg A x - uAvg A' x‖ ≤ 2 / (mCount A x : ℝ) := by
  classical
  have hfilt := h.filter_eq_or_neighbor (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))
  rcases hfilt with heq | hnb
  · have hu : uAvg A x = uAvg A' x := by
      simp only [uAvg, mCount, perceptronViolatedRows, heq]
    rw [hu, sub_self, norm_zero]
    positivity
  · rcases listNeighbor_iff.mp hnb with ⟨pre, suf, r, h1, h2⟩ | ⟨pre, suf, r, h1, h2⟩
    · simp only [uAvg, mCount, perceptronViolatedRows] at hm ⊢
      rw [h1] at hm ⊢
      rw [h2]
      exact norm_avg_insert_le pre suf r hm
    · -- `A`'s violated rows equal `pre ++ r :: suf` and `A'`'s equal `pre ++ suf`
      simp only [uAvg, mCount, perceptronViolatedRows] at hm ⊢
      rw [h2] at hm ⊢
      rw [h1]
      rcases Nat.eq_zero_or_pos (pre ++ suf).length with h0 | hpos
      · have hnil : pre ++ suf = [] := List.eq_nil_of_length_eq_zero h0
        have hlen1 : (pre ++ r :: suf).length = 1 := by
          simp only [List.length_append, List.length_cons] at h0 ⊢; omega
        rw [hnil, hlen1]
        simp only [List.length_nil, Nat.cast_zero, inv_zero, List.map_nil, List.sum_nil,
          smul_zero, sub_zero, Nat.cast_one, inv_one, one_smul, div_one]
        have hsum1 : ((pre ++ r :: suf).map normalizeVec).sum = normalizeVec r := by
          have hpre : pre = [] := by
            have := List.append_eq_nil_iff.mp hnil; exact this.1
          have hsuf : suf = [] := by
            have := List.append_eq_nil_iff.mp hnil; exact this.2
          simp [hpre, hsuf]
        rw [hsum1]
        exact (norm_normalizeVec_le_one r).trans one_le_two
      · rw [norm_sub_rev]
        have hins := norm_avg_insert_le pre suf r hpos
        -- Stronger: `norm_avg_insert_le` actually gives `2 / (m' + 1) = 2 / m`!
        set S := ((pre ++ suf).map normalizeVec).sum
        set m' : ℝ := ((pre ++ suf).length : ℝ)
        have hm' : 0 < m' := Nat.cast_pos.mpr hpos
        have hlen : ((pre ++ r :: suf).length : ℝ) = m' + 1 := by
          simp [m']; ring
        have hsum : ((pre ++ r :: suf).map normalizeVec).sum = S + normalizeVec r := by
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, S]; abel
        rw [hlen, hsum]
        have hdiff : m'⁻¹ • S - (m' + 1)⁻¹ • (S + normalizeVec r) =
            (m' * (m' + 1))⁻¹ • S - (m' + 1)⁻¹ • normalizeVec r := by
          rw [smul_add, sub_add_eq_sub_sub, ← sub_smul]
          congr 2
          have hm1 : m' + 1 ≠ 0 := by linarith
          field_simp; ring
        rw [hdiff]
        have hS : ‖S‖ ≤ m' := norm_list_sum_normalizeVec_le (pre ++ suf)
        have hr : ‖normalizeVec r‖ ≤ 1 := norm_normalizeVec_le_one r
        calc ‖(m' * (m' + 1))⁻¹ • S - (m' + 1)⁻¹ • normalizeVec r‖
            ≤ ‖(m' * (m' + 1))⁻¹ • S‖ + ‖(m' + 1)⁻¹ • normalizeVec r‖ := norm_sub_le _ _
          _ = (m' * (m' + 1))⁻¹ * ‖S‖ + (m' + 1)⁻¹ * ‖normalizeVec r‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos (by positivity), abs_of_pos (by positivity)]
          _ ≤ (m' * (m' + 1))⁻¹ * m' + (m' + 1)⁻¹ * 1 := by gcongr
          _ = 2 / (m' + 1) := by
              have hm1 : m' + 1 ≠ 0 := by linarith
              field_simp; ring

/-! ### Rescaling Direction Sensitivity (Claim `claim:rescaling-sensitivity`) -/

/-- Average weight `λ̄ᵢ = (1 / T) ∑_{t} (1 / m⁽ᵗ⁾) · 1_{⟪āᵢ, x⁽ᵗ⁾⟫ ≤ 0}` assigned to a row `a`
after `T` Perceptron steps along iterates `xs : Fin T → ℝᵈ` (Algorithm 2, Lines 9–10). -/
@[expose] noncomputable def rowWeight {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0

theorem rowWeight_eq_avg_sum {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    rowWeight A xs a = (T : ℝ)⁻¹ * ∑ t : Fin T,
      if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0 := by rfl

/-- `rowWeight` is always nonnegative. -/
theorem rowWeight_nonneg {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rowWeight A xs a := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun t _ ↦ ?_)
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Sum of `rowWeight A xs` over all rows of `A` is at most `1` (and equals `1` when
`0 < T` and every `mCount A (xs t) ≥ 1`). -/
theorem list_sum_rowWeight_le_one {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) :
    (A.map (rowWeight A xs)).sum ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hzero : ∀ L : HomogeneousLP d, (L.map (rowWeight A xs)).sum = 0 := fun L ↦ by
      induction L with
      | nil => simp
      | cons a tl ih => simp [rowWeight, ih]
    rw [hzero A]; exact zero_le_one
  have hswap : (A.map (rowWeight A xs)).sum =
      (T : ℝ)⁻¹ * ∑ t : Fin T, (A.map (fun a ↦
        if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0)).sum := by
    have hmul : ∀ L : HomogeneousLP d,
        (L.map (rowWeight A xs)).sum = (T : ℝ)⁻¹ *
          ∑ t : Fin T, (L.map fun a ↦
            if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, rowWeight, ← mul_add, ← Finset.sum_add_distrib]
    exact hmul A
  rw [hswap]
  have hterm : ∀ t : Fin T, (A.map (fun a ↦
      if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0)).sum ≤ 1 := by
    intro t
    have hcount : ∀ L : HomogeneousLP d, (L.map (fun a ↦
          if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0)).sum =
        ((L.filter (fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0))).length : ℝ) *
          (mCount A (xs t) : ℝ)⁻¹ := by
      classical
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        by_cases h : ⟪normalizeVec a, xs t⟫ ≤ 0
        · simp [h]; ring
        · simp [h]
    rw [hcount A]
    change (mCount A (xs t) : ℝ) * (mCount A (xs t) : ℝ)⁻¹ ≤ 1
    rcases Nat.eq_zero_or_pos (mCount A (xs t)) with hm | hm
    · simp [hm]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')]
  calc (T : ℝ)⁻¹ * ∑ t : Fin T, _
      ≤ (T : ℝ)⁻¹ * ∑ _t : Fin T, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne')]

/-- When `0 < T` and every `1 ≤ mCount A (xs t)`, `(A.map (rowWeight A xs)).sum = 1`. -/
theorem list_sum_rowWeight_eq_one {d T : ℕ} (hT : 0 < T) (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (hm : ∀ t, 1 ≤ mCount A (xs t)) :
    (A.map (rowWeight A xs)).sum = 1 := by
  have hmul : ∀ L : HomogeneousLP d,
      (L.map (rowWeight A xs)).sum = (T : ℝ)⁻¹ *
        ∑ t : Fin T, (L.map fun a ↦
          if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, rowWeight, ← mul_add, ← Finset.sum_add_distrib]
  rw [hmul A]
  have hterm : ∀ t : Fin T, (A.map (fun a ↦
      if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0)).sum = 1 := by
    intro t
    have hcount : ∀ L : HomogeneousLP d, (L.map (fun a ↦
          if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount A (xs t) : ℝ)⁻¹ else 0)).sum =
        ((L.filter (fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0))).length : ℝ) *
          (mCount A (xs t) : ℝ)⁻¹ := by
      classical
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        by_cases h : ⟪normalizeVec a, xs t⟫ ≤ 0
        · simp [h]; ring
        · simp [h]
    rw [hcount A]
    change (mCount A (xs t) : ℝ) * (mCount A (xs t) : ℝ)⁻¹ = 1
    have hne : (mCount A (xs t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm t; omega)
    exact mul_inv_cancel₀ hne
  simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne')

/-- Rescaling direction `c⁽ˢ⁾ = ∑_{i ∈ P⁽ˢ⁾} λ̄ᵢ āᵢ` where `P⁽ˢ⁾ = {i | ⟪āᵢ, g⁽ˢ⁾⟫ ≥ 0}`
(Algorithm 2, Lines 12–13). -/
@[expose] noncomputable def rescalingDirection {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact ((A.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
    fun a ↦ rowWeight A xs a • normalizeVec a).sum

theorem rescalingDirection_eq_sum {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    rescalingDirection A xs g =
      ((A.filter fun a ↦ @decide (0 ≤ ⟪normalizeVec a, g⟫) (Classical.propDecidable _)).map
        fun a ↦ rowWeight A xs a • normalizeVec a).sum := by rfl

/-- Norm of `rescalingDirection` is at most `1`. -/
theorem norm_rescalingDirection_le_one {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d)) :
    ‖rescalingDirection A xs g‖ ≤ 1 := by
  classical
  have hle : ∀ L : HomogeneousLP d,
      ‖((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ rowWeight A xs a • normalizeVec a).sum‖ ≤ (L.map (rowWeight A xs)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        calc ‖rowWeight A xs a • normalizeVec a + _‖
            ≤ ‖rowWeight A xs a • normalizeVec a‖ + ‖_‖ := norm_add_le _ _
          _ ≤ rowWeight A xs a + (tl.map (rowWeight A xs)).sum := by
              refine add_le_add ?_ ih
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rowWeight_nonneg A xs a)]
              exact mul_le_of_le_one_right (rowWeight_nonneg A xs a) (norm_normalizeVec_le_one a)
      · exact ih.trans (le_add_of_nonneg_left (rowWeight_nonneg A xs a))
  exact (hle A).trans (list_sum_rowWeight_le_one A xs)

/-- **Claim `claim:rescaling-sensitivity`** (`main.tex:528-531, 1026-1067`):
if `m ≥ 1` satisfies `m ≤ mCount A (xs t)` for all `t : Fin T` and `ListNeighbor A A'`, then
`‖rescalingDirection A xs g - rescalingDirection A' xs g‖ ≤ 2 / m`. -/
theorem rescalingDirection_sensitivity {d T : ℕ} (hT : 0 < T)
    {A A' : HomogeneousLP d} (h : ListNeighbor A A')
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    {m : ℕ} (hm1 : 1 ≤ m) (hm : ∀ t, m ≤ mCount A (xs t)) :
    ‖rescalingDirection A xs g - rescalingDirection A' xs g‖ ≤ 2 / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · calc ‖rescalingDirection A xs g - rescalingDirection A' xs g‖
        ≤ ‖rescalingDirection A xs g‖ + ‖rescalingDirection A' xs g‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_rescalingDirection_le_one A xs g)
          (norm_rescalingDirection_le_one A' xs g)
      _ = 2 / ((1 : ℕ) : ℝ) := by norm_num
  -- Helper: bound `‖∑_{a ∈ L, p a} (w₁ a - w₂ a) • ā‖ ≤ (1 / m) * ∑_{a ∈ L} w a`
  have hsum_diff : ∀ (L : HomogeneousLP d) (w₁ w₂ w : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ a ∈ L, |w₁ a - w₂ a| ≤ w a / (m : ℝ)) →
      ‖((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ w₁ a • normalizeVec a).sum -
       ((L.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ w₂ a • normalizeVec a).sum‖ ≤ (L.map w).sum / (m : ℝ) := by
    intro L w₁ w₂ w hw
    induction L with
    | nil => simp
    | cons a tl ih =>
      have hwa := hw a List.mem_cons_self
      have hwtl := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
      have hwa_nn : 0 ≤ w a / (m : ℝ) := (abs_nonneg _).trans hwa
      simp only [List.filter_cons, List.map_cons, List.sum_cons, add_div]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        set s₁ := ((tl.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ w₁ a • normalizeVec a).sum
        set s₂ := ((tl.filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
          fun a ↦ w₂ a • normalizeVec a).sum
        have hrew : (w₁ a • normalizeVec a + s₁) - (w₂ a • normalizeVec a + s₂) =
            (w₁ a - w₂ a) • normalizeVec a + (s₁ - s₂) := by
          rw [sub_smul]; abel
        rw [hrew]
        calc ‖(w₁ a - w₂ a) • normalizeVec a + (s₁ - s₂)‖
            ≤ ‖(w₁ a - w₂ a) • normalizeVec a‖ + ‖s₁ - s₂‖ := norm_add_le _ _
          _ ≤ w a / (m : ℝ) + (tl.map w).sum / (m : ℝ) := by
              refine add_le_add ?_ hwtl
              rw [norm_smul, Real.norm_eq_abs]
              calc |w₁ a - w₂ a| * ‖normalizeVec a‖
                  ≤ |w₁ a - w₂ a| * 1 := mul_le_mul_of_nonneg_left
                      (norm_normalizeVec_le_one a) (abs_nonneg _)
                _ = |w₁ a - w₂ a| := mul_one _
                _ ≤ w a / (m : ℝ) := hwa
      · exact hwtl.trans (le_add_of_nonneg_left hwa_nn)
  -- Unified insertion sensitivity bound: if `1 ≤ mCount (pre ++ suf)` and
  -- `m ≤ mCount (pre ++ r :: suf)` for all `t`, then the rescaling direction shifts by `≤ 2 / m`.
  have hins : ∀ (pre suf : HomogeneousLP d) (r : EuclideanSpace ℝ (Fin d)),
      (∀ t, 1 ≤ mCount (pre ++ suf) (xs t)) →
      (∀ t, m ≤ mCount (pre ++ r :: suf) (xs t)) →
      ‖rescalingDirection (pre ++ suf) xs g - rescalingDirection (pre ++ r :: suf) xs g‖ ≤
        2 / (m : ℝ) := by
    intro pre suf r hm_lo hm_hi
    have hm_rel : ∀ t, mCount (pre ++ suf) (xs t) ≤ mCount (pre ++ r :: suf) (xs t) ∧
        mCount (pre ++ r :: suf) (xs t) ≤ mCount (pre ++ suf) (xs t) + 1 := by
      intro t
      simp only [mCount, perceptronViolatedRows, List.filter_append, List.filter_cons,
        List.length_append]
      split_ifs
      · simp; omega
      · simp
    have hw_diff : ∀ a,
        |rowWeight (pre ++ suf) xs a - rowWeight (pre ++ r :: suf) xs a| ≤
          rowWeight (pre ++ suf) xs a / (m : ℝ) := by
      intro a
      have hterm : ∀ t : Fin T,
          0 ≤ (if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount (pre ++ suf) (xs t) : ℝ)⁻¹ else 0) -
              (if ⟪normalizeVec a, xs t⟫ ≤ 0
                then (mCount (pre ++ r :: suf) (xs t) : ℝ)⁻¹ else 0) ∧
          (if ⟪normalizeVec a, xs t⟫ ≤ 0 then (mCount (pre ++ suf) (xs t) : ℝ)⁻¹ else 0) -
              (if ⟪normalizeVec a, xs t⟫ ≤ 0
                then (mCount (pre ++ r :: suf) (xs t) : ℝ)⁻¹ else 0) ≤
            (if ⟪normalizeVec a, xs t⟫ ≤ 0
              then (mCount (pre ++ suf) (xs t) : ℝ)⁻¹ else 0) / (m : ℝ) := by
        intro t
        split_ifs
        · obtain ⟨h1, h2⟩ := hm_rel t
          have hmt : (m : ℝ) ≤ mCount (pre ++ r :: suf) (xs t) := Nat.cast_le.mpr (hm_hi t)
          have hmt0_pos : (0 : ℝ) < mCount (pre ++ suf) (xs t) := Nat.cast_pos.mpr (hm_lo t)
          have hmt1_pos : (0 : ℝ) < mCount (pre ++ r :: suf) (xs t) := lt_of_lt_of_le hm_pos hmt
          have hle1 : (mCount (pre ++ suf) (xs t) : ℝ) ≤ mCount (pre ++ r :: suf) (xs t) :=
            Nat.cast_le.mpr h1
          have hle2 : (mCount (pre ++ r :: suf) (xs t) : ℝ) ≤ mCount (pre ++ suf) (xs t) + 1 := by
            exact_mod_cast h2
          constructor
          · exact sub_nonneg.mpr (inv_anti₀ hmt0_pos hle1)
          · have hsub : (mCount (pre ++ suf) (xs t) : ℝ)⁻¹ -
                  (mCount (pre ++ r :: suf) (xs t) : ℝ)⁻¹ =
                ((mCount (pre ++ r :: suf) (xs t) : ℝ) - mCount (pre ++ suf) (xs t)) /
                  ((mCount (pre ++ suf) (xs t) : ℝ) * mCount (pre ++ r :: suf) (xs t)) := by
              field_simp
            rw [hsub]
            calc ((mCount (pre ++ r :: suf) (xs t) : ℝ) - mCount (pre ++ suf) (xs t)) /
                    ((mCount (pre ++ suf) (xs t) : ℝ) * mCount (pre ++ r :: suf) (xs t))
                ≤ 1 / ((mCount (pre ++ suf) (xs t) : ℝ) * (m : ℝ)) := by
                  refine div_le_div₀ zero_le_one (by linarith) (by positivity) ?_
                  exact mul_le_mul_of_nonneg_left hmt hmt0_pos.le
              _ = (mCount (pre ++ suf) (xs t) : ℝ)⁻¹ / (m : ℝ) := by field_simp
        · simp
      rw [rowWeight, rowWeight, ← mul_sub, ← Finset.sum_sub_distrib, abs_of_nonneg
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun t _ ↦ (hterm t).1)),
          mul_div_assoc, Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ (hterm t).2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hwr : rowWeight (pre ++ r :: suf) xs r ≤ 1 / (m : ℝ) := by
      rw [rowWeight]
      have hterm : ∀ t : Fin T,
          (if ⟪normalizeVec r, xs t⟫ ≤ 0 then (mCount (pre ++ r :: suf) (xs t) : ℝ)⁻¹ else 0) ≤
            (m : ℝ)⁻¹ := by
        intro t
        split_ifs
        · exact inv_anti₀ hm_pos (Nat.cast_le.mpr (hm_hi t))
        · exact inv_nonneg.mpr hm_pos.le
      calc (T : ℝ)⁻¹ * ∑ t : Fin T, _
          ≤ (T : ℝ)⁻¹ * ∑ _t : Fin T, (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm t)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = 1 / (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne'), one_mul, one_div]
    have hsplit : rescalingDirection (pre ++ suf) xs g -
        rescalingDirection (pre ++ r :: suf) xs g =
        (((pre ++ suf).filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
            fun a ↦ rowWeight (pre ++ suf) xs a • normalizeVec a).sum -
        (((pre ++ suf).filter fun a ↦ decide (0 ≤ ⟪normalizeVec a, g⟫)).map
            fun a ↦ rowWeight (pre ++ r :: suf) xs a • normalizeVec a).sum -
        (if 0 ≤ ⟪normalizeVec r, g⟫ then rowWeight (pre ++ r :: suf) xs r • normalizeVec r
          else 0) := by
      simp only [rescalingDirection, List.filter_append, List.filter_cons, List.map_append,
        List.sum_append]
      by_cases hr : 0 ≤ ⟪normalizeVec r, g⟫
      · simp only [hr, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; abel
      · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]; abel
    rw [hsplit]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖if 0 ≤ ⟪normalizeVec r, g⟫ then
            rowWeight (pre ++ r :: suf) xs r • normalizeVec r else 0‖ := norm_sub_le _ _
      _ ≤ ((pre ++ suf).map (rowWeight (pre ++ suf) xs)).sum / (m : ℝ) + 1 / (m : ℝ) := by
          refine add_le_add (hsum_diff (pre ++ suf) _ _ _ fun a _ ↦ hw_diff a) ?_
          split_ifs
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rowWeight_nonneg _ _ _)]
            calc rowWeight (pre ++ r :: suf) xs r * ‖normalizeVec r‖
                ≤ rowWeight (pre ++ r :: suf) xs r * 1 :=
                  mul_le_mul_of_nonneg_left (norm_normalizeVec_le_one r) (rowWeight_nonneg _ _ _)
              _ = rowWeight (pre ++ r :: suf) xs r := mul_one _
              _ ≤ 1 / (m : ℝ) := hwr
          · rw [norm_zero]; positivity
      _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := by
          gcongr; exact list_sum_rowWeight_le_one _ _
      _ = 2 / (m : ℝ) := by ring
  rcases listNeighbor_iff.mp h with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩
  · refine hins pre suf r (fun t ↦ by have := hm t; omega) (fun t ↦ ?_)
    have hle : mCount (pre ++ suf) (xs t) ≤ mCount (pre ++ r :: suf) (xs t) := by
      simp only [mCount, perceptronViolatedRows, List.filter_append, List.filter_cons,
        List.length_append]
      split_ifs <;> simp
    exact (hm t).trans hle
  · rw [norm_sub_rev]
    refine hins pre suf r (fun t ↦ ?_) hm
    have hle : mCount (pre ++ r :: suf) (xs t) ≤ mCount (pre ++ suf) (xs t) + 1 := by
      simp only [mCount, perceptronViolatedRows, List.filter_append, List.filter_cons,
        List.length_append]
      split_ifs
      · simp; omega
      · simp
    have := hm t
    omega

/-! ### Per-Iteration Privacy (Lemmas `lem:privacy-perceptron` and `lem:privacy-rescaling`) -/

/-- Outcome of a single Perceptron Phase iteration (Algorithm 2, Lines 5–8):
either `Sum.inl ()` (threshold `m̂⁽ᵗ⁾ ≤ ν` triggers termination with current iterate `x⁽ᵗ⁾`)
or `Sum.inr û⁽ᵗ⁾` (noisy update vector `u⁽ᵗ⁾ + η⁽ᵗ⁾`). -/
noncomputable def perceptronStepOut {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) (ν shift : ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin d)) : Unit ⊕ EuclideanSpace ℝ (Fin d) :=
  if (mCount A x : ℝ) + ω.1 - shift ≤ ν then Sum.inl () else Sum.inr (uAvg A x + ω.2)

/-- Measurability of `perceptronStepOut`. -/
theorem measurable_perceptronStepOut {d : ℕ} (A : HomogeneousLP d)
    (x : EuclideanSpace ℝ (Fin d)) (ν shift : ℝ) :
    Measurable (perceptronStepOut A x ν shift) := by
  have hset : MeasurableSet {ω : ℝ × EuclideanSpace ℝ (Fin d) |
      (mCount A x : ℝ) + ω.1 - shift ≤ ν} :=
    measurableSet_le ((measurable_const.add measurable_fst).sub measurable_const) measurable_const
  exact Measurable.ite hset measurable_const
    (measurable_inr.comp (measurable_const.add measurable_snd))

/-- Single Perceptron Phase iteration mechanism on input `A` at iterate `x`, with Laplace privacy
parameter `ε_L`, Gaussian noise standard deviation `σ`, threshold `ν`, and Laplace shift `shift`. -/
noncomputable def perceptronStepMechanism {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (ε_L σ ν shift : ℝ) (A : HomogeneousLP d) : Measure (Unit ⊕ EuclideanSpace ℝ (Fin d)) :=
  ((laplaceMeasure 0 (1 / ε_L)).prod (gaussianNoise d σ)).map (perceptronStepOut A x ν shift)

/-- **Lemma `lem:privacy-perceptron`** (`main.tex:487-490, 500-520`):
Each iteration of the Perceptron Phase with Laplace parameter `ε_L > 0`, Gaussian privacy parameter
`0 < ε_G ≤ 2 * log 2`, threshold `ν ≥ 1`, shift `shift ≥ (1 / ε_L) * log (2 T / δ)`, and
`σ ≥ (2 / (ν * ε_G)) * √(2 * log (4 T / δ))` is `(ε_L + ε_G, δ / (2 T))`-DP.
In particular:
* with the paper's unhalved `ε_L = ε, ε_G = ε`, the step is `(2 ε, δ / (2 T))`-DP;
* with split budget `ε_L = ε / 2, ε_G = ε / 2`, the step is `(ε, δ / (2 T))`-DP. -/
theorem perceptronStep_dp {d T : ℕ} (hT : 1 ≤ T) (x : EuclideanSpace ℝ (Fin d))
    {ε_L ε_G δ ν σ shift : ℝ}
    (hεL : 0 < ε_L) (hεG0 : 0 < ε_G) (hεG1 : ε_G ≤ 2 * Real.log 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hν : 1 ≤ ν)
    (hshift : (1 / ε_L) * Real.log (2 * (T : ℝ) / δ) ≤ shift)
    (hσ : (2 / (ν * ε_G)) * Real.sqrt (2 * Real.log (4 * (T : ℝ) / δ)) ≤ σ) :
    MeasDifferentiallyPrivate ListNeighbor
      (perceptronStepMechanism x ε_L σ ν shift) (ε_L + ε_G) (δ / (2 * (T : ℝ))) := by
  classical
  have hbL : 0 < 1 / ε_L := by positivity
  have hprobL : IsProbabilityMeasure (laplaceMeasure 0 (1 / ε_L)) :=
    isProbabilityMeasure_laplaceMeasure hbL 0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hδT_pos : 0 < δ / (2 * (T : ℝ)) := by positivity
  have hδT_le1 : δ / (2 * (T : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ) |>.mpr hT]
  rw [measDifferentiallyPrivate_iff]
  intro A A' hAA' S hS
  set E_halt : Set Unit := Sum.inl ⁻¹' S
  set F : Set (EuclideanSpace ℝ (Fin d)) := Sum.inr ⁻¹' S
  have hF : MeasurableSet F := measurable_inr hS
  -- Factor `perceptronStepMechanism` into halt probability + product of continue × Gaussian
  have hdecomp : ∀ B : HomogeneousLP d,
      perceptronStepMechanism x ε_L σ ν shift B S =
        (if () ∈ E_halt then
          laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount B x : ℝ) + ℓ - shift ≤ ν}
        else 0) +
        laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount B x : ℝ) + ℓ - shift} *
          gaussianMechanism (fun B' ↦ uAvg B' x) σ B F := by
    intro B
    rw [perceptronStepMechanism, Measure.map_apply (measurable_perceptronStepOut B x ν shift) hS]
    set L₁ : Set ℝ := {ℓ | (mCount B x : ℝ) + ℓ - shift ≤ ν}
    set L₂ : Set ℝ := {ℓ | ν < (mCount B x : ℝ) + ℓ - shift}
    have hL₁ : MeasurableSet L₁ :=
      measurableSet_le ((measurable_const.add measurable_id).sub measurable_const) measurable_const
    have hL₂ : MeasurableSet L₂ :=
      measurableSet_lt measurable_const ((measurable_const.add measurable_id).sub measurable_const)
    have hpre : perceptronStepOut B x ν shift ⁻¹' S =
        ((if () ∈ E_halt then L₁ else ∅) ×ˢ Set.univ) ∪
        (L₂ ×ˢ ((uAvg B x + ·) ⁻¹' F)) := by
      ext ⟨ℓ, η⟩
      simp only [Set.mem_preimage, perceptronStepOut, Set.mem_union, Set.mem_prod, Set.mem_univ,
        and_true]
      by_cases hle : (mCount B x : ℝ) + ℓ - shift ≤ ν
      · have hnot : ¬ (ν < (mCount B x : ℝ) + ℓ - shift) := not_lt.mpr hle
        by_cases he : () ∈ E_halt
        · simp only [hle, ↓reduceIte, he, L₁, L₂, Set.mem_ofPred_eq, hnot, false_and, or_false,
            iff_true]
          exact he
        · simp only [hle, ↓reduceIte, he, L₂, Set.mem_empty_iff_false, Set.mem_ofPred_eq, hnot,
            false_and, or_false, iff_false]
          exact he
      · have hgt : ν < (mCount B x : ℝ) + ℓ - shift := not_le.mp hle
        simp only [hle, ↓reduceIte, hgt, L₂, F, Set.mem_ofPred_eq, Set.mem_preimage, true_and]
        split_ifs
        · simp only [L₁, Set.mem_ofPred_eq, hle, false_or]
        · simp only [Set.mem_empty_iff_false, false_or]
    have hdisj : Disjoint (((if () ∈ E_halt then L₁ else ∅) ×ˢ (Set.univ : Set _)))
        (L₂ ×ˢ ((uAvg B x + ·) ⁻¹' F)) := by
      refine Set.disjoint_left.mpr fun ⟨ℓ, η⟩ h1 h2 ↦ ?_
      have h2' : ν < (mCount B x : ℝ) + ℓ - shift := h2.1
      split_ifs at h1 with he
      · exact not_lt.mpr h1.1 h2'
      · exact h1.1
    rw [hpre, measure_union hdisj (hL₂.prod ((measurable_const_add (uAvg B x)) hF)),
        Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        gaussianMechanism_eq_map, Measure.map_apply (measurable_const_add (uAvg B x)) hF]
    congr 1
    split_ifs <;> simp
  rw [hdecomp A, hdecomp A']
  -- Laplace DP for any event on `mCount · x + ℓ - shift`
  have hlap_dp : ∀ Tset : Set ℝ, MeasurableSet Tset →
      laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A x : ℝ) + ℓ - shift ∈ Tset} ≤
        ENNReal.ofReal (Real.exp ε_L) *
          laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A' x : ℝ) + ℓ - shift ∈ Tset} := by
    intro Tset hTset
    have hpre_eq : ∀ B : HomogeneousLP d,
        laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount B x : ℝ) + ℓ - shift ∈ Tset} =
          laplaceMeasure ((mCount B x : ℝ) - shift) (1 / ε_L) Tset := by
      intro B
      rw [laplaceMeasure_eq_map_add hbL ((mCount B x : ℝ) - shift),
          Measure.map_apply (measurable_const_add _) hTset]
      congr 1; ext ℓ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [show (mCount B x : ℝ) - shift + ℓ = (mCount B x : ℝ) + ℓ - shift by ring]
    rw [hpre_eq A, hpre_eq A', laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity,
        withDensity_apply _ hTset, withDensity_apply _ hTset,
        ← lintegral_const_mul _ (measurable_laplacePDF _ _)]
    refine setLIntegral_mono' hTset fun z _ ↦ ?_
    refine (laplacePDF_le_exp_mul_laplacePDF hbL
      ((mCount A x : ℝ) - shift) ((mCount A' x : ℝ) - shift) z).trans ?_
    gcongr
    have hdiff : |((mCount A x : ℝ) - shift) - ((mCount A' x : ℝ) - shift)| =
        |(mCount A x : ℝ) - (mCount A' x : ℝ)| := by congr 1; ring
    rw [hdiff]
    calc |(mCount A x : ℝ) - (mCount A' x : ℝ)| / (1 / ε_L)
        ≤ 1 / (1 / ε_L) := div_le_div_of_nonneg_right (mCount_sensitivity hAA' x) hbL.le
      _ = ε_L := by field_simp
  -- Part 1: Halt branch
  have hpart1 : (if () ∈ E_halt then
        laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A x : ℝ) + ℓ - shift ≤ ν} else 0) ≤
      ENNReal.ofReal (Real.exp (ε_L + ε_G)) *
        (if () ∈ E_halt then
          laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A' x : ℝ) + ℓ - shift ≤ ν} else 0) := by
    split_ifs
    · calc laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A x : ℝ) + ℓ - shift ≤ ν}
          ≤ ENNReal.ofReal (Real.exp ε_L) *
              laplaceMeasure 0 (1 / ε_L) {ℓ | (mCount A' x : ℝ) + ℓ - shift ≤ ν} :=
            hlap_dp (Set.Iic ν) measurableSet_Iic
        _ ≤ ENNReal.ofReal (Real.exp (ε_L + ε_G)) * _ := by
            gcongr; linarith
    · simp
  -- Part 2: Continue branch (case split on `mCount A x < ν` vs `ν ≤ mCount A x`)
  have hpart2 : laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
        gaussianMechanism (fun B' ↦ uAvg B' x) σ A F ≤
      ENNReal.ofReal (Real.exp (ε_L + ε_G)) *
        (laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A' x : ℝ) + ℓ - shift} *
          gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F) +
        ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
    by_cases hm_lt : (mCount A x : ℝ) < ν
    · -- When `mCount A x < ν`, continuing requires `ℓ > shift ≥ (1/ε_L) log (2T/δ)`
      have hsub : {ℓ : ℝ | ν < (mCount A x : ℝ) + ℓ - shift} ⊆ Set.Ioi shift := by
        intro ℓ hℓ; simp only [Set.mem_Ioi, Set.mem_ofPred_eq] at hℓ ⊢; linarith
      have hshift_nn : 0 ≤ shift := by
        refine le_trans ?_ hshift
        have h1 : (1 : ℝ) ≤ 2 * (T : ℝ) / δ := by
          rw [one_le_div hδ0]; linarith [Nat.one_le_cast (α := ℝ) |>.mpr hT]
        exact mul_nonneg (by positivity) (Real.log_nonneg h1)
      have htail : laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} ≤
          ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
        have hfin : laplaceMeasure 0 (1 / ε_L) (Set.Ioi shift) ≠ ⊤ := measure_ne_top _ _
        refine (measure_mono hsub).trans ?_
        rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
            laplaceMeasure_zero_Ioi hbL hshift_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (-shift / (1 / ε_L)) ≤ δ / (2 * (T : ℝ)) := by
          have harg : -shift / (1 / ε_L) ≤ -Real.log (2 * (T : ℝ) / δ) := by
            rw [one_div, div_inv_eq_mul, neg_mul]
            have h1 : Real.log (2 * (T : ℝ) / δ) ≤ ε_L * shift := by
              have := mul_le_mul_of_nonneg_left hshift hεL.le
              rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hεL.ne', one_mul] at this
            linarith
          calc Real.exp (-shift / (1 / ε_L))
              ≤ Real.exp (-Real.log (2 * (T : ℝ) / δ)) := Real.exp_le_exp.mpr harg
            _ = δ / (2 * (T : ℝ)) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        linarith
      calc laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
              gaussianMechanism (fun B' ↦ uAvg B' x) σ A F
          ≤ laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} * 1 := by
            gcongr; exact prob_le_one
        _ = laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} := mul_one _
        _ ≤ ENNReal.ofReal (δ / (2 * (T : ℝ))) := htail
        _ ≤ _ := le_add_self
    · -- When `ν ≤ mCount A x`, `uAvg` has sensitivity `≤ 2 / ν`
      push Not at hm_lt
      have hm1 : 1 ≤ mCount A x := by
        have : (1 : ℝ) ≤ mCount A x := hν.trans hm_lt
        exact_mod_cast this
      have hsens_u : ‖uAvg A x - uAvg A' x‖ ≤ 2 / ν := by
        calc ‖uAvg A x - uAvg A' x‖ ≤ 2 / (mCount A x : ℝ) := uAvg_sensitivity hAA' x hm1
          _ ≤ 2 / ν := div_le_div_of_nonneg_left zero_le_two (by linarith) hm_lt
      have hgauss_dp : gaussianMechanism (fun B' ↦ uAvg B' x) σ A F ≤
          ENNReal.ofReal (Real.exp ε_G) * gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F +
            ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
        have hσ' : ((2 / ν) / ε_G) * Real.sqrt (2 * Real.log (2 / (δ / (2 * (T : ℝ))))) ≤ σ := by
          refine le_trans (le_of_eq ?_) hσ
          have harg1 : (2 / ν) / ε_G = 2 / (ν * ε_G) := by field_simp
          have harg2 : 2 / (δ / (2 * (T : ℝ))) = 4 * (T : ℝ) / δ := by field_simp; ring
          rw [harg1, harg2]
        exact (gaussianMechanism_dp (Adj := fun B₁ B₂ ↦ B₁ = A ∧ B₂ = A')
          (f := fun B' ↦ uAvg B' x) (k := 2 / ν) (ε := ε_G) (δ := δ / (2 * (T : ℝ)))
          (by positivity) hεG0 hεG1 hδT_pos hδT_le1 hσ'
          (by rintro B₁ B₂ ⟨rfl, rfl⟩; exact hsens_u)).measure_le ⟨rfl, rfl⟩ hF
      have hlap_cont := hlap_dp (Set.Ioi ν) measurableSet_Ioi
      calc laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
              gaussianMechanism (fun B' ↦ uAvg B' x) σ A F
          ≤ laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
              (ENNReal.ofReal (Real.exp ε_G) * gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F +
                ENNReal.ofReal (δ / (2 * (T : ℝ)))) := by gcongr
        _ = laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
              (ENNReal.ofReal (Real.exp ε_G) * gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F) +
            laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A x : ℝ) + ℓ - shift} *
              ENNReal.ofReal (δ / (2 * (T : ℝ))) := mul_add _ _ _
        _ ≤ (ENNReal.ofReal (Real.exp ε_L) *
              laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A' x : ℝ) + ℓ - shift}) *
              (ENNReal.ofReal (Real.exp ε_G) * gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F) +
            1 * ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
              gcongr
              · exact hlap_cont
              · exact prob_le_one
        _ = ENNReal.ofReal (Real.exp (ε_L + ε_G)) *
              (laplaceMeasure 0 (1 / ε_L) {ℓ | ν < (mCount A' x : ℝ) + ℓ - shift} *
                gaussianMechanism (fun B' ↦ uAvg B' x) σ A' F) +
              ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
              rw [one_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
              ring
  calc _ ≤ (ENNReal.ofReal (Real.exp (ε_L + ε_G)) * _) +
          (ENNReal.ofReal (Real.exp (ε_L + ε_G)) * _ + ENNReal.ofReal (δ / (2 * (T : ℝ)))) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (Real.exp (ε_L + ε_G)) * (_ + _) + ENNReal.ofReal (δ / (2 * (T : ℝ))) := by
        rw [← add_assoc, ← mul_add]

/-- **Lemma `lem:privacy-rescaling`** (`main.tex:521-524, 533-546`):
1. If `m = min_t mCount A (xs t) < ν`, the probability that all `T` Laplace checks pass
   (`∀ t, ν < mCount A (xs t) + ℓ_t - shift`) is at most `δ_R` whenever
   `shift ≥ (1 / ε_L) * log (T / δ_R)`.
2. If `ν ≤ mCount A (xs t)` for all `t`, then for every fixed Gaussian draw `g`,
   `rescalingDirection A xs g + N(0, θ² I_d)` is `(ε_R, δ_R)`-DP whenever `0 < ε_R ≤ 2 * log 2`,
   `0 < δ_R ≤ 1`, and `θ ≥ (2 / (ν * ε_R)) * √(2 * log (2 / δ_R))`. -/
theorem rescaling_entry_prob_le {d T : ℕ} (hT : 1 ≤ T) (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) {ε_L ν shift δ_R : ℝ}
    (hεL : 0 < ε_L) (hδR : 0 < δ_R) (hδR1 : δ_R ≤ 1)
    (hshift : (1 / ε_L) * Real.log ((T : ℝ) / δ_R) ≤ shift)
    (hlt : ∃ t : Fin T, (mCount A (xs t) : ℝ) < ν) :
    (Measure.pi fun _ : Fin T ↦ laplaceMeasure 0 (1 / ε_L)).real
      {ℓ : Fin T → ℝ | ∀ t : Fin T, ν < (mCount A (xs t) : ℝ) + ℓ t - shift} ≤ δ_R := by
  have hbL : 0 < 1 / ε_L := by positivity
  have : IsProbabilityMeasure (laplaceMeasure 0 (1 / ε_L)) :=
    isProbabilityMeasure_laplaceMeasure hbL 0
  obtain ⟨t₀, ht₀⟩ := hlt
  have hsub : {ℓ : Fin T → ℝ | ∀ t : Fin T, ν < (mCount A (xs t) : ℝ) + ℓ t - shift} ⊆
      (fun ℓ : Fin T → ℝ ↦ ℓ t₀) ⁻¹' Set.Ioi shift := by
    intro ℓ hℓ
    have := hℓ t₀
    simp only [Set.mem_preimage, Set.mem_Ioi]
    linarith
  have hmp := measurePreserving_eval (fun _ : Fin T ↦ laplaceMeasure 0 (1 / ε_L)) t₀
  have hshift_nn : 0 ≤ shift := by
    refine le_trans ?_ hshift
    have h1 : (1 : ℝ) ≤ (T : ℝ) / δ_R := by
      rw [one_le_div hδR]; linarith [Nat.one_le_cast (α := ℝ) |>.mpr hT]
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  calc (Measure.pi fun _ : Fin T ↦ laplaceMeasure 0 (1 / ε_L)).real _
      ≤ (Measure.pi fun _ : Fin T ↦ laplaceMeasure 0 (1 / ε_L)).real
          ((fun ℓ : Fin T → ℝ ↦ ℓ t₀) ⁻¹' Set.Ioi shift) := measureReal_mono hsub
    _ = (laplaceMeasure 0 (1 / ε_L)).real (Set.Ioi shift) := by
        rw [measureReal_def, hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet,
            ← measureReal_def]
    _ = Real.exp (-shift / (1 / ε_L)) / 2 := laplaceMeasure_zero_Ioi hbL hshift_nn
    _ ≤ (δ_R / (T : ℝ)) / 2 := by
        have harg : -shift / (1 / ε_L) ≤ -Real.log ((T : ℝ) / δ_R) := by
          rw [one_div, div_inv_eq_mul, neg_mul]
          have h1 : Real.log ((T : ℝ) / δ_R) ≤ ε_L * shift := by
            have := mul_le_mul_of_nonneg_left hshift hεL.le
            rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hεL.ne', one_mul] at this
          linarith
        have hexp : Real.exp (-shift / (1 / ε_L)) ≤ δ_R / (T : ℝ) := by
          calc Real.exp (-shift / (1 / ε_L))
              ≤ Real.exp (-Real.log ((T : ℝ) / δ_R)) := Real.exp_le_exp.mpr harg
            _ = δ_R / (T : ℝ) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        linarith
    _ ≤ δ_R := by
        have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
        have hdiv : δ_R / (T : ℝ) ≤ δ_R := div_le_self hδR.le hT1
        linarith

/-- **Lemma `lem:privacy-rescaling` (high-count case, `main.tex:541-545`)**:
when `ν ≤ mCount A (xs t)` for all `t : Fin T`, adding `N(0, θ² I_d)` noise to
`rescalingDirection A xs g` is `(ε_R, δ_R)`-DP. -/
theorem rescalingStep_dp_of_ge_nu {d T : ℕ} (hT : 0 < T)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    {ν ε_R δ_R θ : ℝ} (hν : 1 ≤ ν) (hεR0 : 0 < ε_R) (hεR1 : ε_R ≤ 2 * Real.log 2)
    (hδR0 : 0 < δ_R) (hδR1 : δ_R ≤ 1)
    (hθ : (2 / (ν * ε_R)) * Real.sqrt (2 * Real.log (2 / δ_R)) ≤ θ)
    {A A' : HomogeneousLP d} (hAA' : ListNeighbor A A')
    (hm : ∀ t : Fin T, ν ≤ (mCount A (xs t) : ℝ))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    gaussianMechanism (fun B ↦ rescalingDirection B xs g) θ A S ≤
      ENNReal.ofReal (Real.exp ε_R) *
        gaussianMechanism (fun B ↦ rescalingDirection B xs g) θ A' S +
        ENNReal.ofReal δ_R := by
  set m : ℕ := Nat.ceil ν
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have : ν ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith)
  have hm_le : ∀ t, m ≤ mCount A (xs t) := fun t ↦ Nat.ceil_le.mpr (hm t)
  have hν_le_m : ν ≤ (m : ℝ) := Nat.le_ceil ν
  have hsens : ‖rescalingDirection A xs g - rescalingDirection A' xs g‖ ≤ 2 / ν := by
    calc ‖rescalingDirection A xs g - rescalingDirection A' xs g‖
        ≤ 2 / (m : ℝ) := rescalingDirection_sensitivity hT hAA' xs g hm1 hm_le
      _ ≤ 2 / ν := div_le_div_of_nonneg_left zero_le_two (by linarith) hν_le_m
  have hθ' : ((2 / ν) / ε_R) * Real.sqrt (2 * Real.log (2 / δ_R)) ≤ θ := by
    refine le_trans (le_of_eq ?_) hθ
    congr 1; field_simp
  exact (gaussianMechanism_dp (Adj := fun B₁ B₂ ↦ B₁ = A ∧ B₂ = A')
    (f := fun B ↦ rescalingDirection B xs g) (k := 2 / ν) (ε := ε_R) (δ := δ_R)
    (by positivity) hεR0 hεR1 hδR0 hδR1 hθ'
    (by rintro B₁ B₂ ⟨rfl, rfl⟩; exact hsens)).measure_le ⟨rfl, rfl⟩ hS

/-! ### Heterogeneous Adaptive Advanced Composition -/

/-- Measurable equivalence `((Fin n → R) × R) ≃ᵐ (Fin (n + 1) → R)` via `Fin.snoc`. -/
@[expose] def finSnocMeasurableEquiv (n : ℕ) (R : Type*) [MeasurableSpace R] :
    ((Fin n → R) × R) ≃ᵐ (Fin (n + 1) → R) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    dsimp only [Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : (fun p : (Fin n → R) × R ↦ Fin.snoc (α := fun _ ↦ R) p.1 p.2 (Fin.last n)) =
          Prod.snd := by funext p; simp
      rw [h]; exact measurable_snd
    · have h : (fun p : (Fin n → R) × R ↦ Fin.snoc (α := fun _ ↦ R) p.1 p.2 j.castSucc) =
          (fun f : Fin n → R ↦ f j) ∘ Prod.fst := by funext p; simp
      rw [h]; exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last n))
    exact Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply j.castSucc

theorem finSnocMeasurableEquiv_apply {n : ℕ} {R : Type*} [MeasurableSpace R]
    (p : (Fin n → R) × R) :
    finSnocMeasurableEquiv n R p = Fin.snoc p.1 p.2 := by rfl

/-- Recursive `k`-step adaptive kernel composition on a fixed output space `R`, returning the
length-`k` transcript `Fin k → R`. -/
noncomputable def adaptiveChain {D R : Type*} [MeasurableSpace R]
    (K : (k : ℕ) → D → Kernel (Fin k → R) R) : (n : ℕ) → D → Measure (Fin n → R)
  | 0, _ => Measure.dirac Fin.elim0
  | n + 1, x =>
    ((adaptiveChain K n x).compProd (K n x)).map (finSnocMeasurableEquiv n R)

/-- Unfolding equation for `adaptiveChain K (n + 1) x`. -/
theorem adaptiveChain_succ {D R : Type*} [MeasurableSpace R]
    (K : (k : ℕ) → D → Kernel (Fin k → R) R) (n : ℕ) (x : D) :
    adaptiveChain K (n + 1) x =
      ((adaptiveChain K n x).compProd (K n x)).map (finSnocMeasurableEquiv n R) := by
  rfl

/-- `adaptiveChain K n x` is a probability measure whenever every step kernel is Markov. -/
theorem isProbabilityMeasure_adaptiveChain {D R : Type*} [MeasurableSpace R]
    (K : (k : ℕ) → D → Kernel (Fin k → R) R)
    (hK : ∀ k x, IsMarkovKernel (K k x)) (n : ℕ) (x : D) :
    IsProbabilityMeasure (adaptiveChain K n x) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    have := hK n x
    exact (Measure.isProbabilityMeasure_map_iff
      (finSnocMeasurableEquiv n R).measurable.aemeasurable).mpr inferInstance

/-- **Heterogeneous Adaptive Rényi Composition**: composing `n` adaptively chosen kernels where
step `k` is symmetrically `(ε_k, δ_k)`-DP yields `ApproxRenyiBound` with additive `∑ δ_k` and
exponential quadratic Rényi moment bound `(∑ tanh(ε_k/2) ε_k)(t - 1) + (∑ ε_k²)(t - 1)² / 2`. -/
theorem adaptiveChain_approxRenyiBound {D R : Type*} [MeasurableSpace R]
    (hCG : ∀ k, MeasurableSpace.CountableOrCountablyGenerated (Fin k → R) R)
    (K : (k : ℕ) → D → Kernel (Fin k → R) R)
    (hK : ∀ k x, IsMarkovKernel (K k x))
    (εs δs : ℕ → ℝ) (hε : ∀ k, 0 ≤ εs k) (hδ : ∀ k, 0 ≤ δs k)
    {x y : D}
    (hxy : ∀ k (h : Fin k → R) ⦃S : Set R⦄, MeasurableSet S →
      K k x h S ≤ ENNReal.ofReal (Real.exp (εs k)) * K k y h S + ENNReal.ofReal (δs k))
    (hyx : ∀ k (h : Fin k → R) ⦃S : Set R⦄, MeasurableSet S →
      K k y h S ≤ ENNReal.ofReal (Real.exp (εs k)) * K k x h S + ENNReal.ofReal (δs k))
    (n : ℕ) :
    ApproxRenyiBound (adaptiveChain K n x) (adaptiveChain K n y)
      (∑ k : Fin n, ENNReal.ofReal (δs k.1))
      (fun t ↦ ENNReal.ofReal (Real.exp
        ((∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1) * (t - 1) +
         (∑ k : Fin n, (εs k.1) ^ 2) * (t - 1) ^ 2 / 2))) := by
  induction n with
  | zero =>
    simpa [adaptiveChain] using ApproxRenyiBound.refl (Measure.dirac (Fin.elim0 : Fin 0 → R))
  | succ n ih =>
    have : IsProbabilityMeasure (adaptiveChain K n x) := isProbabilityMeasure_adaptiveChain K hK n x
    have : IsProbabilityMeasure (adaptiveChain K n y) := isProbabilityMeasure_adaptiveChain K hK n y
    have : IsMarkovKernel (K n x) := hK n x
    have : IsMarkovKernel (K n y) := hK n y
    have : MeasurableSpace.CountableOrCountablyGenerated (Fin n → R) R := hCG n
    have hstep := kernelApproxRenyiBound_of_dp (hε n) (hδ n) (hxy n) (hyx n)
    have hcp := ih.compProd hstep
    have hmap := hcp.map_equiv (finSnocMeasurableEquiv n R)
    have hδ_eq : (∑ k : Fin n, ENNReal.ofReal (δs k.1)) + ENNReal.ofReal (δs n) =
        ∑ k : Fin (n + 1), ENNReal.ofReal (δs k.1) := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hB_eq : (fun t ↦
        ENNReal.ofReal (Real.exp
          ((∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1) * (t - 1) +
           (∑ k : Fin n, (εs k.1) ^ 2) * (t - 1) ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp
          (Real.tanh (εs n / 2) * (εs n * (t - 1)) + (εs n * (t - 1)) ^ 2 / 2))) =
        (fun t ↦ ENNReal.ofReal (Real.exp
          ((∑ k : Fin (n + 1), Real.tanh (εs k.1 / 2) * εs k.1) * (t - 1) +
           (∑ k : Fin (n + 1), (εs k.1) ^ 2) * (t - 1) ^ 2 / 2))) := by
      funext t
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    rw [hδ_eq, hB_eq] at hmap
    exact hmap

/-- **Heterogeneous Adaptive Advanced Composition** (Dwork–Rothblum–Vadhan 2010 / Kairouz–Oh–
Viswanath 2015 / Bun–Steinke 2016): composing `n` adaptively chosen `(ε_k, δ_k)`-DP kernels yields
`(ε', δ' + ∑ δ_k)`-DP with `ε' = (∑ ε_k²) / 2 + √(2 (∑ ε_k²) log(1 / δ'))` for every
`0 < δ' ≤ 1`. -/
theorem adaptiveChain_dp {D R : Type*} [MeasurableSpace R]
    (hCG : ∀ k, MeasurableSpace.CountableOrCountablyGenerated (Fin k → R) R)
    {Adj : D → D → Prop} [Std.Symm Adj]
    (K : (k : ℕ) → D → Kernel (Fin k → R) R)
    (hK : ∀ k x, IsMarkovKernel (K k x))
    (εs δs : ℕ → ℝ) (hε : ∀ k, 0 ≤ εs k) (hδ : ∀ k, 0 ≤ δs k)
    (hdp : ∀ k (h : Fin k → R),
      MeasDifferentiallyPrivate Adj (fun x ↦ K k x h) (εs k) (δs k))
    (n : ℕ) {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    MeasDifferentiallyPrivate Adj (adaptiveChain K n)
      ((∑ k : Fin n, (εs k.1) ^ 2) / 2 +
        Real.sqrt (2 * (∑ k : Fin n, (εs k.1) ^ 2) * Real.log (1 / δ')))
      (δ' + ∑ k : Fin n, δs k.1) := by
  rw [measDifferentiallyPrivate_iff]
  intro x y hxy S hS
  have : IsProbabilityMeasure (adaptiveChain K n x) := isProbabilityMeasure_adaptiveChain K hK n x
  have : IsProbabilityMeasure (adaptiveChain K n y) := isProbabilityMeasure_adaptiveChain K hK n y
  have harb := adaptiveChain_approxRenyiBound hCG K hK εs δs hε hδ
    (fun k h _ hT ↦ (hdp k h).measure_le hxy hT)
    (fun k h _ hT ↦ (hdp k h).measure_le (symm hxy) hT) n
  set C₂ : ℝ := ∑ k : Fin n, (εs k.1) ^ 2
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hδsum : ENNReal.ofReal δ' + ∑ k : Fin n, ENNReal.ofReal (δs k.1) =
      ENNReal.ofReal (δ' + ∑ k : Fin n, δs k.1) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hδ k.1),
        ← ENNReal.ofReal_add hδ'0.le (Finset.sum_nonneg fun k _ ↦ hδ k.1)]
  rcases eq_or_lt_of_le hC₂_nn with hC₂0 | hC₂pos
  · -- Degenerate case `C₂ = 0` (`∀ k < n, εs k = 0`): pass `η → 0⁺` in `to_dp_of_exp_quad`
    have hε0 : ∀ k : Fin n, εs k.1 = 0 := fun k ↦ by
      have hle : (εs k.1) ^ 2 ≤ C₂ :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (εs j.1)) (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp (le_antisymm (hC₂0 ▸ hle) (sq_nonneg _))
    have hsum0 : (∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hε0 k]
    have hC₂0' : C₂ = 0 := hC₂0.symm
    have hsimp : (C₂ / 2 + Real.sqrt (2 * C₂ * Real.log (1 / δ'))) = 0 := by
      simp [hC₂0']
    rw [hsimp, Real.exp_zero, ENNReal.ofReal_one, one_mul, ← hδsum]
    have hη : ∀ η : ℝ, 0 < η →
        adaptiveChain K n x S ≤
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * η * Real.log (1 / δ')))) *
            adaptiveChain K n y S + (ENNReal.ofReal δ' + ∑ k : Fin n, ENNReal.ofReal (δs k.1)) := by
      intro η hηpos
      have hB : ∀ t : ℝ, 1 < t →
          ENNReal.ofReal (Real.exp
            ((∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1) * (t - 1) +
             C₂ * (t - 1) ^ 2 / 2)) ≤
          ENNReal.ofReal (Real.exp (0 * (t - 1) + η * (t - 1) ^ 2 / 2)) := by
        intro t ht
        rw [hsum0, hC₂0']
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have ht0 : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
        nlinarith
      simpa only [zero_add] using harb.to_dp_of_exp_quad hηpos hδ'0 hδ'1 hB hS
    -- Convert to `ℝ` via finiteness and let `η → 0⁺`
    have hfin_x : adaptiveChain K n x S ≠ ⊤ := measure_ne_top _ _
    have hfin_y : adaptiveChain K n y S ≠ ⊤ := measure_ne_top _ _
    have hfin_d : ENNReal.ofReal δ' + ∑ k : Fin n, ENNReal.ofReal (δs k.1) ≠ ⊤ := by
      rw [hδsum]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin_x, ← ENNReal.ofReal_toReal hfin_y,
        ← ENNReal.ofReal_toReal hfin_d,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have hlog_nn : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'0).mpr hδ'1)
    have hcont : ContinuousAt
        (fun η : ℝ ↦ Real.exp (Real.sqrt (2 * η * Real.log (1 / δ'))) *
          (adaptiveChain K n y S).toReal) 0 := by
      fun_prop
    have hval0 : Real.exp (Real.sqrt (2 * 0 * Real.log (1 / δ'))) *
        (adaptiveChain K n y S).toReal = (adaptiveChain K n y S).toReal := by simp
    have htend : Filter.Tendsto
        (fun η : ℝ ↦ Real.exp (Real.sqrt (2 * η * Real.log (1 / δ'))) *
          (adaptiveChain K n y S).toReal)
        (nhds 0) (nhds (adaptiveChain K n y S).toReal) := by
      simpa only [hval0] using hcont.tendsto
    have hev := (Metric.tendsto_nhds.mp htend) r hr
    obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
    have hη_bound := hη (ρ / 2) (half_pos hρpos)
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_y, hfin_d⟩) hη_bound
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_y) hfin_d,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hclose := hρ (y := ρ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρpos)]; linarith)
    rw [Real.dist_eq] at hclose
    have hle_r := (abs_lt.mp hclose).2
    linarith
  · -- Main case `0 < C₂`
    have hB_le : ∀ t : ℝ, 1 < t →
        ENNReal.ofReal (Real.exp
          ((∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1) * (t - 1) +
           C₂ * (t - 1) ^ 2 / 2)) ≤
        ENNReal.ofReal (Real.exp ((C₂ / 2) * (t - 1) + C₂ * (t - 1) ^ 2 / 2)) := by
      intro t ht
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hlin : ∑ k : Fin n, Real.tanh (εs k.1 / 2) * εs k.1 ≤ C₂ / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have htanh : Real.tanh (εs k.1 / 2) ≤ εs k.1 / 2 := Real.tanh_le_self (by linarith [hε k.1])
        calc Real.tanh (εs k.1 / 2) * εs k.1
            ≤ (εs k.1 / 2) * εs k.1 := mul_le_mul_of_nonneg_right htanh (hε k.1)
          _ = (εs k.1) ^ 2 / 2 := by ring
      have ht0 : 0 ≤ t - 1 := by linarith
      nlinarith
    have hres := harb.to_dp_of_exp_quad hC₂pos hδ'0 hδ'1 hB_le hS
    rwa [hδsum] at hres

/-! ### Proposition `prop:main-privacy-lemma` and Counterexample for Unhalved Lemma 3.2 -/

/-- **Proposition `prop:main-privacy-lemma`** (`main.tex:480-484`, repaired):
composing `τ` adaptive epochs, where each epoch runs `T` Perceptron Phase steps each
`(ε, δ / (2 T))`-DP (using split `ε / 2` Laplace + `ε / 2` Gaussian in `perceptronStep_dp`)
followed by `S` Rescaling Phase steps each `(d * ε / √S, δ / (2 S))`-DP, yields
`(ε', (τ + 1) * δ)`-DP with
`ε' = (τ * (T + d²) * ε²) / 2 + √(2 * τ * (T + d²) * ε² * log (1 / δ))`. -/
theorem privatePerceptron_advanced_dp {d τ T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {R : Type*} [MeasurableSpace R]
    (hCG : ∀ k, MeasurableSpace.CountableOrCountablyGenerated (Fin k → R) R)
    (K : (k : ℕ) → HomogeneousLP d → Kernel (Fin k → R) R)
    (hK : ∀ k A, IsMarkovKernel (K k A))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ k (h : Fin k → R), k % (T + S) < T →
      MeasDifferentiallyPrivate ListNeighbor (fun A ↦ K k A h) ε (δ / (2 * (T : ℝ))))
    (hR : ∀ k (h : Fin k → R), T ≤ k % (T + S) →
      MeasDifferentiallyPrivate ListNeighbor (fun A ↦ K k A h)
        ((d : ℝ) * ε / Real.sqrt (S : ℝ)) (δ / (2 * (S : ℝ)))) :
    MeasDifferentiallyPrivate ListNeighbor (adaptiveChain K (τ * (T + S)))
      (((τ : ℝ) * ((T : ℝ) + (d : ℝ) ^ 2) * ε ^ 2) / 2 +
        Real.sqrt (2 * ((τ : ℝ) * ((T : ℝ) + (d : ℝ) ^ 2) * ε ^ 2) * Real.log (1 / δ)))
      (((τ : ℝ) + 1) * δ) := by
  let εs : ℕ → ℝ := fun k ↦ if k % (T + S) < T then ε else (d : ℝ) * ε / Real.sqrt (S : ℝ)
  let δs : ℕ → ℝ := fun k ↦ if k % (T + S) < T then δ / (2 * (T : ℝ)) else δ / (2 * (S : ℝ))
  have hεs : ∀ k, 0 ≤ εs k := fun k ↦ by
    dsimp only [εs]; split_ifs <;> positivity
  have hδs : ∀ k, 0 ≤ δs k := fun k ↦ by
    dsimp only [δs]; split_ifs <;> positivity
  have hdp_all : ∀ k (h : Fin k → R),
      MeasDifferentiallyPrivate ListNeighbor (fun A ↦ K k A h) (εs k) (δs k) := by
    intro k h
    dsimp only [εs, δs]
    split_ifs with hk
    · exact hP k h hk
    · exact hR k h (not_lt.mp hk)
  have : Std.Symm (ListNeighbor (α := EuclideanSpace ℝ (Fin d))) :=
    ⟨fun _ _ h ↦ by
      rcases listNeighbor_iff.mp h with h1 | h2
      · exact listNeighbor_iff.mpr (Or.inr h1)
      · exact listNeighbor_iff.mpr (Or.inl h2)⟩
  have hmain := adaptiveChain_dp hCG K hK εs δs hεs hδs hdp_all (τ * (T + S)) hδ0 hδ1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  -- Helper: sum of a periodic function over `Fin (m * (T + S))` equals `m` times one period
  have hper : ∀ (m : ℕ) (f : ℕ → ℝ), (∀ k, f k = f (k % (T + S))) →
      ∑ k : Fin (m * (T + S)), f k.1 = (m : ℝ) * ∑ j : Fin (T + S), f j.1 := by
    intro m f hf
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Fin.sum_univ_add]
      have hleft_sum : ∑ i : Fin (m * (T + S)), f (Fin.castAdd (T + S) i).1 =
          ∑ k : Fin (m * (T + S)), f k.1 := rfl
      have hshift : ∑ j : Fin (T + S), f (Fin.natAdd (m * (T + S)) j).1 =
          ∑ j : Fin (T + S), f j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_natAdd]
        rw [hf (m * (T + S) + j.1), hf j.1, Nat.mul_add_mod_self_right]
      rw [hleft_sum, ih, hshift]
      push_cast; ring
  have hsum_eps : ∑ k : Fin (τ * (T + S)), (εs k.1) ^ 2 =
      (τ : ℝ) * ((T : ℝ) + (d : ℝ) ^ 2) * ε ^ 2 := by
    have h1 := hper τ (fun k ↦ (εs k) ^ 2) (fun k ↦ by simp [εs])
    rw [h1, Fin.sum_univ_add]
    have hleft : ∑ j : Fin T, (εs j.1) ^ 2 = (T : ℝ) * ε ^ 2 := by
      have : ∀ j : Fin T, (εs j.1) ^ 2 = ε ^ 2 := fun j ↦ by
        simp [εs, Nat.mod_eq_of_lt (by omega : j.1 < T + S), j.2]
      simp [this]
    have hright : ∑ j : Fin S, (εs (T + j.1)) ^ 2 = (d : ℝ) ^ 2 * ε ^ 2 := by
      have : ∀ j : Fin S, (εs (T + j.1)) ^ 2 = (d : ℝ) ^ 2 * ε ^ 2 / (S : ℝ) := fun j ↦ by
        have hlt : T + j.1 < T + S := by omega
        have hge : ¬ (T + j.1) % (T + S) < T := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp only [εs, hge, ↓reduceIte, div_pow, mul_pow, Real.sq_sqrt hS_pos.le]
      simp only [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    simp only [Fin.val_castAdd, Fin.val_natAdd, hleft, hright]
    ring
  have hsum_delta : δ + ∑ k : Fin (τ * (T + S)), δs k.1 = ((τ : ℝ) + 1) * δ := by
    have h1 := hper τ δs (fun k ↦ by simp [δs])
    rw [h1, Fin.sum_univ_add]
    have hleft : ∑ j : Fin T, δs j.1 = δ / 2 := by
      have : ∀ j : Fin T, δs j.1 = δ / (2 * (T : ℝ)) := fun j ↦ by
        simp [δs, Nat.mod_eq_of_lt (by omega : j.1 < T + S), j.2]
      simp only [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    have hright : ∑ j : Fin S, δs (T + j.1) = δ / 2 := by
      have : ∀ j : Fin S, δs (T + j.1) = δ / (2 * (S : ℝ)) := fun j ↦ by
        have hlt : T + j.1 < T + S := by omega
        have hge : ¬ (T + j.1) % (T + S) < T := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp only [δs, hge, ↓reduceIte]
      simp only [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    simp only [Fin.val_castAdd, Fin.val_natAdd, hleft, hright]
    ring
  rwa [hsum_eps, hsum_delta] at hmain

/-- **Counterexample to unhalved Lemma `lem:privacy-perceptron`** (`main.tex:487-490, 518`):
running `perceptronStepMechanism` with unhalved `ε_L = ε_G = ε = 1`, `T = 1`, `δ = 1 / 1000`,
`shift = log (2 T / δ)`, `ν = 100 - shift ≥ 1`, and
`σ = (2 / (ν * ε)) √(2 log (4 T / δ))` violates `(ε, δ / (2 T))`-DP (confirming the need to split
`ε_L = ε_G = ε / 2` or pay `(2 ε, δ / (2 T))`-DP). -/
theorem privacy_perceptron_unhalved_counterexample :
    let ε : ℝ := 1
    let δ : ℝ := 1 / 1000
    let shift : ℝ := (1 / ε) * Real.log (2 * (1 : ℝ) / δ)
    let ν : ℝ := 100 - shift
    let σ : ℝ := (2 / (ν * ε)) * Real.sqrt (2 * Real.log (4 * (1 : ℝ) / δ))
    1 ≤ ν ∧
    ¬ MeasDifferentiallyPrivate ListNeighbor
        (perceptronStepMechanism (0 : EuclideanSpace ℝ (Fin 1)) ε σ ν shift)
        ε (δ / (2 * (1 : ℝ))) := by
  intro ε δ shift ν σ
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hshift_lt8 : shift < 8 := by
    dsimp only [shift, ε, δ]
    rw [one_div_one, one_mul, Real.log_lt_iff_lt_exp (by norm_num)]
    calc (2 * (1 : ℝ) / (1 / 1000)) = 2000 := by norm_num
      _ < (2.7 : ℝ) ^ (8 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (8 : ℕ) := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hshift_pos : 0 < shift := by
    dsimp only [shift, ε, δ]
    rw [one_div_one, one_mul]
    exact Real.log_pos (by norm_num)
  have hν_gt92 : 92 < ν := by dsimp only [ν]; linarith
  have hν_lt100 : ν < 100 := by dsimp only [ν]; linarith
  refine ⟨by linarith, fun hdp ↦ ?_⟩
  have hσ_pos : 0 < σ := by
    dsimp only [σ, ε, δ]
    have hlog : 0 < Real.log (4 * (1 : ℝ) / (1 / 1000)) := Real.log_pos (by norm_num)
    positivity
  have hσ_gt : (1 / 25 : ℝ) < σ := by
    have hlog4 : (2 : ℝ) < Real.log (4 * (1 : ℝ) / δ) := by
      rw [Real.lt_log_iff_exp_lt (by dsimp only [δ]; norm_num)]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ (2 : ℕ) := pow_lt_pow_left₀ he3 (Real.exp_pos _).le (by norm_num)
        _ < 4 * (1 : ℝ) / δ := by dsimp only [δ]; norm_num
    have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.log (4 * (1 : ℝ) / δ)) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    dsimp only [σ, ε]
    rw [mul_one]
    have h1 : (2 / 100 : ℝ) * 2 < (2 / ν) * Real.sqrt (2 * Real.log (4 * (1 : ℝ) / δ)) :=
      mul_lt_mul' (div_le_div_of_nonneg_left zero_le_two (by linarith) hν_lt100.le) hsqrt
        (by norm_num) (by positivity)
    linarith
  have hσ_lt : σ < 1 / 9 := by
    have hlog9 : Real.log (4 * (1 : ℝ) / δ) < 9 := by
      rw [Real.log_lt_iff_lt_exp (by dsimp only [δ]; norm_num)]
      calc 4 * (1 : ℝ) / δ = 4000 := by dsimp only [δ]; norm_num
        _ < (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (9 : ℕ) := pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have hsqrt : Real.sqrt (2 * Real.log (4 * (1 : ℝ) / δ)) < 5 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    dsimp only [σ, ε]
    rw [mul_one]
    have h1 : (2 / ν) * Real.sqrt (2 * Real.log (4 * (1 : ℝ) / δ)) < (2 / 92) * 5 :=
      mul_lt_mul (div_lt_div_of_pos_left zero_lt_two (by linarith) hν_gt92) hsqrt.le
        (Real.sqrt_pos.mpr (by
          have : 0 < Real.log (4 * (1 : ℝ) / δ) := Real.log_pos (by dsimp only [δ]; norm_num)
          positivity)) (by positivity)
    linarith
  -- Construct neighboring 1D LPs `A` (100 rows) and `A'` (99 rows)
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  have hnorm_e1 : normalizeVec e₁ = e₁ := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_normalizeVec, he₁_norm, inv_one, one_mul]
  have hnorm_neg : normalizeVec (-e₁) = -e₁ := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_normalizeVec, norm_neg, he₁_norm, inv_one, one_mul]
  let A' : HomogeneousLP 1 := List.replicate 99 (-e₁)
  let A : HomogeneousLP 1 := e₁ :: A'
  have hnb : ListNeighbor A A' :=
    listNeighbor_iff.mpr (Or.inr ⟨[], A', e₁, rfl, rfl⟩)
  have hmA : mCount A 0 = 100 := by
    classical
    simp [mCount, perceptronViolatedRows, A, A']
  have hmA' : mCount A' 0 = 99 := by
    classical
    simp [mCount, perceptronViolatedRows, A']
  have huA : uAvg A 0 = (-98 / 100 : ℝ) • e₁ := by
    classical
    have hfilt : perceptronViolatedRows A 0 = A := by simp [perceptronViolatedRows, A, A']
    rw [uAvg, hmA, hfilt]
    simp only [A, A', List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
      hnorm_e1, hnorm_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg]
    rw [show e₁ + -(((99 : ℕ) : ℝ) • e₁) = (-98 : ℝ) • e₁ by push_cast; module, smul_smul]
    congr 1; norm_num
  have huA' : uAvg A' 0 = (-1 : ℝ) • e₁ := by
    classical
    have hfilt : perceptronViolatedRows A' 0 = A' := by simp [perceptronViolatedRows, A']
    rw [uAvg, hmA', hfilt]
    simp only [A', List.map_replicate, List.sum_replicate, hnorm_neg, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_neg, smul_smul]
    norm_num
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {v | (-98 / 100 : ℝ) < ⟪e₁, v⟫}
  have hF : MeasurableSet F :=
    measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  let S : Set (Unit ⊕ EuclideanSpace ℝ (Fin 1)) := Sum.inr '' F
  have hS : MeasurableSet S := by
    refine ⟨?_, ?_⟩
    · change MeasurableSet (Sum.inl ⁻¹' S); simp [S]
    · change MeasurableSet (Sum.inr ⁻¹' S)
      rwa [Set.preimage_image_eq F Sum.inr_injective]
  have hstep := hdp.measure_le hnb hS
  have hfac : ∀ B : HomogeneousLP 1,
      perceptronStepMechanism 0 ε σ ν shift B S =
        laplaceMeasure 0 (1 / ε) {ℓ | ν < (mCount B 0 : ℝ) + ℓ - shift} *
          gaussianMechanism (fun B' ↦ uAvg B' 0) σ B F := by
    intro B
    rw [perceptronStepMechanism, Measure.map_apply (measurable_perceptronStepOut B 0 ν shift) hS]
    have hpre : perceptronStepOut B 0 ν shift ⁻¹' S =
        {ℓ | ν < (mCount B 0 : ℝ) + ℓ - shift} ×ˢ ((uAvg B 0 + ·) ⁻¹' F) := by
      ext ⟨ℓ, η⟩
      simp only [Set.mem_preimage, perceptronStepOut, Set.mem_prod, Set.mem_ofPred_eq, S,
        Set.mem_image]
      split_ifs with hle
      · exact ⟨fun ⟨_, _, h⟩ ↦ absurd h (by simp), fun ⟨hgt, _⟩ ↦ absurd hle (not_le.mpr hgt)⟩
      · exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨not_le.mp hle, Sum.inr.inj h ▸ hv⟩,
          fun ⟨_, hv⟩ ↦ ⟨uAvg B 0 + η, hv, rfl⟩⟩
    rw [hpre, Measure.prod_prod, gaussianMechanism_eq_map,
        Measure.map_apply (measurable_const_add _) hF]
  rw [hfac A, hfac A'] at hstep
  have hprobL : IsProbabilityMeasure (laplaceMeasure 0 (1 / ε)) :=
    isProbabilityMeasure_laplaceMeasure (by dsimp only [ε]; norm_num) 0
  have hlapA : laplaceMeasure 0 (1 / ε) {ℓ | ν < (mCount A 0 : ℝ) + ℓ - shift} =
      ENNReal.ofReal (1 / 2) := by
    have hset : {ℓ : ℝ | ν < (mCount A 0 : ℝ) + ℓ - shift} = Set.Ioi 0 := by
      ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hmA, Nat.cast_ofNat, ν]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        laplaceMeasure_zero_Ioi (by dsimp only [ε]; norm_num) le_rfl]; norm_num
  have hlapA' : laplaceMeasure 0 (1 / ε) {ℓ | ν < (mCount A' 0 : ℝ) + ℓ - shift} =
      ENNReal.ofReal (Real.exp (-1) / 2) := by
    have hset : {ℓ : ℝ | ν < (mCount A' 0 : ℝ) + ℓ - shift} = Set.Ioi 1 := by
      ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hmA', Nat.cast_ofNat, ν]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        laplaceMeasure_zero_Ioi (by dsimp only [ε]; norm_num) zero_le_one]; simp [ε]
  have hmeas_in : Measurable (fun η : EuclideanSpace ℝ (Fin 1) ↦ ⟪e₁, η⟫) :=
    (continuous_const.inner continuous_id).measurable
  set v : NNReal := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0; dsimp [v] at this; nlinarith
  have hlaw : (gaussianNoise 1 σ).map (fun η ↦ ⟪e₁, η⟫) = gaussianReal 0 v := by
    simpa [he₁_norm, v] using map_inner_gaussianNoise σ e₁
  have hIoi_half : gaussianReal 0 v (Set.Ioi 0) = ENNReal.ofReal (1 / 2) := by
    have hsym : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    have hneg_eq : gaussianReal 0 v (Set.Ioi 0) = gaussianReal 0 v (Set.Iio 0) := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]; congr 1; ext x; simp
    have hzero : gaussianReal 0 v {0} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ (measurableSet_singleton 0),
          Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
    have hsum : gaussianReal 0 v (Set.Ioi 0) + gaussianReal 0 v (Set.Iio 0) = 1 := by
      have hU : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0) = ({0} : Set ℝ)ᶜ := by
        ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
      rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith) measurableSet_Iio,
          hU, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
          measure_univ, hzero, tsub_zero]
    rw [← hneg_eq, ← two_mul] at hsum
    have hfin : gaussianReal 0 v (Set.Ioi 0) ≠ ⊤ := measure_ne_top _ _
    have hreal : (gaussianReal 0 v (Set.Ioi 0)).toReal = 1 / 2 := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this; linarith
    rw [← ENNReal.ofReal_toReal hfin, hreal]
  have hGA : gaussianMechanism (fun B' ↦ uAvg B' 0) σ A F = ENNReal.ofReal (1 / 2) := by
    rw [gaussianMechanism_eq_map, Measure.map_apply (measurable_const_add _) hF]
    have hpre : (uAvg A 0 + ·) ⁻¹' F = (fun η ↦ ⟪e₁, η⟫) ⁻¹' Set.Ioi 0 := by
      ext η
      simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, Set.mem_Ioi, inner_add_right, huA,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, ← Measure.map_apply hmeas_in measurableSet_Ioi, hlaw, hIoi_half]
  have hGA' : gaussianMechanism (fun B' ↦ uAvg B' 0) σ A' F ≤ ENNReal.ofReal (24 / 50) := by
    rw [gaussianMechanism_eq_map, Measure.map_apply (measurable_const_add _) hF]
    have hpre : (uAvg A' 0 + ·) ⁻¹' F = (fun η ↦ ⟪e₁, η⟫) ⁻¹' Set.Ioi (1 / 50) := by
      ext η
      simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, Set.mem_Ioi, inner_add_right, huA',
        real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, ← Measure.map_apply hmeas_in measurableSet_Ioi, hlaw]
    have hsplit : gaussianReal 0 v (Set.Ioc 0 (1 / 50)) + gaussianReal 0 v (Set.Ioi (1 / 50)) =
        ENNReal.ofReal (1 / 2) := by
      rw [← measure_union
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, Set.mem_Ioi.mp h2])
            measurableSet_Ioi, Set.Ioc_union_Ioi_eq_Ioi (by norm_num), hIoi_half]
    have hmid : ENNReal.ofReal (1 / 50) ≤ gaussianReal 0 v (Set.Ioc 0 (1 / 50)) := by
      rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Ioc]
      calc ENNReal.ofReal (1 / 50) = ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / 50), 1 ∂volume := by
            rw [setLIntegral_one, Real.volume_Ioc]; norm_num
        _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 50), gaussianPDF 0 v x ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
            rw [gaussianPDF, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [gaussianPDFReal_def]; dsimp only; rw [sub_zero, show (v : ℝ) = σ ^ 2 from rfl]
            have hsqrt_lt : Real.sqrt (2 * Real.pi * σ ^ 2) < 1 / 3 := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ_pos.le]
              have h2pi : Real.sqrt (2 * Real.pi) < 3 :=
                (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
              nlinarith
            have hinv_gt : 3 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
              rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
              simpa using hsqrt_lt
            have hexp_gt : 1 / 3 < Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
              have hx_le : x ^ 2 / (2 * σ ^ 2) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by nlinarith [hx.1, hx.2])
              have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              calc (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
                    rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he3
                _ = Real.exp (-1) := (Real.exp_neg 1).symm
                _ ≤ Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
                    rw [neg_div]; exact Real.exp_le_exp.mpr (by linarith)
            nlinarith
    have hfin1 : gaussianReal 0 v (Set.Ioc 0 (1 / 50)) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : gaussianReal 0 v (Set.Ioi (1 / 50)) ≠ ⊤ := measure_ne_top _ _
    have hsum_real := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal (by norm_num)] at hsum_real
    have hmid_real := ENNReal.toReal_mono hfin1 hmid
    rw [ENNReal.toReal_ofReal (by norm_num)] at hmid_real
    rw [← ENNReal.ofReal_toReal hfin2]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [hlapA, hlapA', hGA] at hstep
  have hbound : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (Real.exp ε) *
        (ENNReal.ofReal (Real.exp (-1) / 2) * ENNReal.ofReal (24 / 50)) +
        ENNReal.ofReal (δ / (2 * (1 : ℝ))) := hstep.trans (by gcongr)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by dsimp only [δ]; norm_num)] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ Real.exp ε * (Real.exp (-1) / 2 * (24 / 50)) := by positivity
    dsimp only [δ]; linarith)).mp hbound
  have hprod : Real.exp ε * (Real.exp (-1) / 2 * (24 / 50)) = 12 / 50 := by
    have hexp_cancel : Real.exp ε * Real.exp (-1) = 1 := by
      dsimp only [ε]; rw [← Real.exp_add]; norm_num
    linarith [show Real.exp ε * (Real.exp (-1) / 2 * (24 / 50)) =
      (Real.exp ε * Real.exp (-1)) * (12 / 50) by ring]
  rw [hprod] at hreal; dsimp only [δ] at hreal; norm_num at hreal

end Papers.arxiv_2507_10946
