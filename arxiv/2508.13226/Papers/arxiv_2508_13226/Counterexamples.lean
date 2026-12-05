module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13226.Equalisation

/-!
# Small-Dimension Attainment and Dimension-10 Counterexample

Formalization of mid-tail and mid-quantile attainment in dimensions `n = 1, 2` and the exact
rational counterexample in dimension `n = 10` for David Edelman's *Worst-case Nonparametric Bounds
for the Student T-statistic* (`arXiv:2508.13226v4`):

- **Unconditional Mid-Tail and Mid-Quantile Attainment (`n = 1` and `n = 2`)**: proving
  existential equal-weight attainment for `midTail` (`thm_main_dim1_attainment`,
  `thm_main_dim2_attainment`) and combining `thm_main_dim1` and `thm_main_dim2` with
  `midQuantile_le_max_equalWeight_of_tail_dom` to yield unconditional `k`-sparse equal-weight
  attainment for `\eqref{eq:main_problem}` across all `α ∈ (0, 1/2)` in dimensions `n = 1`
  (`thm_main_dim1_midQuantile`) and `n = 2` (`thm_main_dim2_midQuantile`).
- **Exact Rational Counterexample in Dimension `n = 10` (`\label{thm:main}`,
  `\eqref{eq:main_problem}`, Section 3, Section 6, `\cite{edelman1990}`, `\cite{Pinelis2015}`)**:
  for the unit nonnegative vector `w = (5/13, 4/13, ..., 4/13) ∈ ℝ^{10}` (`5^2 + 9 · 4^2 = 169 =
  13^2`) at threshold `t = 507/200 = 2.535`, `midTail w (507/200) = geTail w (507/200) = 5/512 =
  10/1024`, strictly exceeding the `10`-dimensional equal-weight envelope `maxEqualWeightMidTail 10
  (507/200) = 1/128` (attained at `k = 7`) and every equal-weight vector `v` (up to coordinate
  permutations). At `α = 9/1024`, `midQuantile w (9/1024) = 33/13`, strictly exceeding
  `midQuantile v (9/1024) ≤ 507/200 < 33/13` for every equal-weight vector `v`.

## Main declarations

- `Papers.«arxiv-2508.13226».thm_main_dim1_midQuantile`,
  `Papers.«arxiv-2508.13226».thm_main_dim2_midQuantile`,
  `Papers.«arxiv-2508.13226».thm_main_dim1_attainment`,
  `Papers.«arxiv-2508.13226».thm_main_dim2_attainment`.
- `Papers.«arxiv-2508.13226».pinelisRationalCounterexampleVec`,
  `Papers.«arxiv-2508.13226».isUnitNonnegWeight_pinelisRationalCounterexampleVec`,
  `Papers.«arxiv-2508.13226».cubeSum_pinelisRationalCounterexampleVec`,
  `Papers.«arxiv-2508.13226».cubeSum_pinelisRationalCounterexampleVec_gt_iff`,
  `Papers.«arxiv-2508.13226».cubeSum_pinelisRationalCounterexampleVec_ne`,
  `Papers.«arxiv-2508.13226».midTail_pinelisRationalCounterexampleVec`,
  `Papers.«arxiv-2508.13226».geTail_pinelisRationalCounterexampleVec`,
  `Papers.«arxiv-2508.13226».maxEqualWeightMidTail_ten_507_div_200`.
- `Papers.«arxiv-2508.13226».thm_main_midTail_counterexample`,
  `Papers.«arxiv-2508.13226».thm_main_midQuantile_counterexample`,
  `Papers.«arxiv-2508.13226».edelman1990_geTail_counterexample`,
  `Papers.«arxiv-2508.13226».thm_main_standing_hypotheses_nonvacuous`.

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - `\label{thm:main}`, `\eqref{eq:main_problem}`: `thm_main_dim1_midQuantile`,
    `thm_main_dim2_midQuantile`, `thm_main_dim1_attainment`, `thm_main_dim2_attainment`,
    `thm_main_midTail_counterexample`, `thm_main_midQuantile_counterexample`,
    `thm_main_standing_hypotheses_nonvacuous`.
  - Section 3 (`\cite{edelman1990}`) and Section 6 (`\cite{Pinelis2015}`):
    `pinelisRationalCounterexampleVec`, `edelman1990_geTail_counterexample`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv-2508.13226/README.md.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_13226

/-! ### Unconditional Mid-Tail and Mid-Quantile Attainment in Dimensions `n = 1` and `n = 2` -/

section SmallDimensionsMidQuantile

/-- **Theorem 1 (`\label{thm:main}`) mid-quantile attainment in dimension `n = 1`**: for every
unit nonnegative weight `w : EuclideanSpace ℝ (Fin 1)` and `α ∈ (0, 1/2)`,
`midQuantile w α ≤ midQuantile (equalWeightVec 1 1) α`. -/
theorem thm_main_dim1_midQuantile (w : EuclideanSpace ℝ (Fin 1))
    (hw : IsUnitNonnegWeight w) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    midQuantile w α ≤ midQuantile (equalWeightVec 1 1) α := by
  obtain ⟨k, hk_mem, hle⟩ :=
    midQuantile_le_max_equalWeight_of_tail_dom (n := 1) le_rfl w hα.1 hα.2
      (fun t _ ↦ thm_main_dim1 w hw t)
  have hk1 : k = 1 := by
    have hk_bounds := Finset.mem_Icc.mp hk_mem
    omega
  subst hk1
  exact hle

/-- **Theorem 1 (`\label{thm:main}`) mid-quantile attainment in dimension `n = 2`**: for every
`α ∈ (0, 1/2)`, there exists `k ∈ \{1, 2\}` such that `equalWeightVec 2 k` maximizes
`midQuantile w' α` over all unit nonnegative weight vectors `w' : EuclideanSpace ℝ (Fin 2)`. -/
theorem thm_main_dim2_midQuantile (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ k ∈ Finset.Icc 1 2,
      IsUnitNonnegWeight (equalWeightVec 2 k) ∧
      supportCount (equalWeightVec 2 k) = k ∧
      ∀ w' : EuclideanSpace ℝ (Fin 2), IsUnitNonnegWeight w' →
        midQuantile w' α ≤ midQuantile (equalWeightVec 2 k) α := by
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 2)
    (fun k ↦ midQuantile (equalWeightVec 2 k) α) (Finset.nonempty_Icc.mpr (by decide))
  have hk₀_bounds := Finset.mem_Icc.mp hk₀_mem
  refine ⟨k₀, hk₀_mem, isUnitNonnegWeight_equalWeightVec hk₀_bounds.1 hk₀_bounds.2,
    supportCount_equalWeightVec hk₀_bounds.1 hk₀_bounds.2, fun w' hw' ↦ ?_⟩
  obtain ⟨k, hk_mem, hle⟩ :=
    midQuantile_le_max_equalWeight_of_tail_dom (n := 2) (by decide) w' hα.1 hα.2
      (fun _ ht ↦ thm_main_dim2 w' hw' ht)
  exact hle.trans (hk₀_max k hk_mem)

/-- **Theorem 1 (`\label{thm:main}`) existential equal-weight attainment in dimension `n = 1`**:
for every threshold `t : ℝ`, `equalWeightVec 1 1` maximizes `midTail w t` over all unit
nonnegative weights `w : EuclideanSpace ℝ (Fin 1)`. -/
theorem thm_main_dim1_attainment (t : ℝ) :
    ∃ k ∈ Finset.Icc 1 1,
      IsEqualWeightVec (equalWeightVec 1 k) ∧
      supportCount (equalWeightVec 1 k) = k ∧
      ∀ w : EuclideanSpace ℝ (Fin 1), IsUnitNonnegWeight w →
        midTail w t ≤ midTail (equalWeightVec 1 k) t := by
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
    isEqualWeightVec_equalWeightVec le_rfl le_rfl,
    supportCount_equalWeightVec le_rfl le_rfl, fun w hw ↦ ?_⟩
  have hmax : maxEqualWeightMidTail 1 t = midTail (equalWeightVec 1 1) t := by
    rw [maxEqualWeightMidTail_def]
    split_ifs
    · simp [equalWeightMidTail_def]
    · omega
  exact (thm_main_dim1 w hw t).trans_eq hmax

/-- **Theorem 1 (`\label{thm:main}`) existential equal-weight attainment in dimension `n = 2`**:
for every `t > 0`, there exists `k ∈ \{1, 2\}` such that `equalWeightVec 2 k` maximizes
`midTail w t` over all unit nonnegative weights `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem thm_main_dim2_attainment {t : ℝ} (ht : 0 < t) :
    ∃ k ∈ Finset.Icc 1 2,
      IsEqualWeightVec (equalWeightVec 2 k) ∧
      supportCount (equalWeightVec 2 k) = k ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), IsUnitNonnegWeight w →
        midTail w t ≤ midTail (equalWeightVec 2 k) t := by
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.Icc 1 2)
    (fun j ↦ equalWeightMidTail j t) (Finset.nonempty_Icc.mpr (by decide))
  have hk_bounds := Finset.mem_Icc.mp hk_mem
  refine ⟨k, hk_mem, isEqualWeightVec_equalWeightVec hk_bounds.1 hk_bounds.2,
    supportCount_equalWeightVec hk_bounds.1 hk_bounds.2, fun w hw ↦ ?_⟩
  have hmax_le : maxEqualWeightMidTail 2 t ≤ equalWeightMidTail k t := by
    rw [maxEqualWeightMidTail_def]
    split_ifs
    · exact Finset.sup'_le (Finset.nonempty_Icc.mpr (by decide)) _ fun j hj ↦ hk_max j hj
    · omega
  exact ((thm_main_dim2 w hw ht).trans hmax_le).trans_eq
    (midTail_equalWeightVec hk_bounds.2 t).symm

end SmallDimensionsMidQuantile

/-! ### Exact Rational Counterexample in Dimension `n = 10` -/

section DimensionTenCounterexample

/-- Pinelis-type rational unit weight vector `(5/13, 4/13, ..., 4/13)` in
`EuclideanSpace ℝ (Fin 10)` (`5^2 + 9 · 4^2 = 169 = 13^2`). -/
@[expose] noncomputable def pinelisRationalCounterexampleVec : EuclideanSpace ℝ (Fin 10) :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun i ↦ if i = 0 then (5 / 13 : ℝ) else 4 / 13

/-- Unfolding formula for `pinelisRationalCounterexampleVec`. -/
theorem pinelisRationalCounterexampleVec_def :
    pinelisRationalCounterexampleVec =
      (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun i ↦ if i = 0 then (5 / 13 : ℝ) else 4 / 13 := rfl

/-- Coordinate evaluation for `pinelisRationalCounterexampleVec`. -/
@[simp, grind =]
theorem pinelisRationalCounterexampleVec_apply (i : Fin 10) :
    pinelisRationalCounterexampleVec i = if i = 0 then (5 / 13 : ℝ) else 4 / 13 := rfl

/-- `pinelisRationalCounterexampleVec` is a unit nonnegative weight vector in `Fin 10`
(`5^2 + 9 · 4^2 = 169 = 13^2`). -/
theorem isUnitNonnegWeight_pinelisRationalCounterexampleVec :
    IsUnitNonnegWeight pinelisRationalCounterexampleVec := by
  rw [isUnitNonnegWeight_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [pinelisRationalCounterexampleVec_apply]
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_succ, Fin.isValue, pinelisRationalCounterexampleVec_apply, ↓reduceIte,
      Fin.succ_ne_zero]
    norm_num

private lemma icc_one_nine_eq_erase_zero :
    Finset.Icc (1 : Fin 10) 9 = Finset.univ.erase (0 : Fin 10) := by
  decide

private lemma card_icc_one_nine : (Finset.Icc (1 : Fin 10) 9).card = 9 := by
  decide

private lemma card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.filter (fun i ↦ ¬ p i = true)).card = s.card - (s.filter (fun i ↦ p i = true)).card := by
  classical
  have hdisj : Disjoint (s.filter (fun i ↦ p i = true)) (s.filter (fun i ↦ ¬ p i = true)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : s.filter (fun i ↦ p i = true) ∪ s.filter (fun i ↦ ¬ p i = true) = s := by
    ext i
    cases hp : p i <;> simp [hp]
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hadd
  omega

private def tailTrueCount (b : Fin 10 → Bool) : ℕ :=
  ((Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ b i = true)).card

private lemma tailTrueCount_le_nine (b : Fin 10 → Bool) : tailTrueCount b ≤ 9 := by
  calc tailTrueCount b ≤ (Finset.Icc (1 : Fin 10) 9).card := Finset.card_filter_le _ _
    _ = 9 := card_icc_one_nine

/-- Exact value of `cubeSum pinelisRationalCounterexampleVec b` in terms of `b 0` and the count
`m ∈ \{0, ..., 9\}` of coordinates `i ∈ Finset.Icc 1 9` with `b i = true`. -/
theorem cubeSum_pinelisRationalCounterexampleVec (b : Fin 10 → Bool) :
    cubeSum pinelisRationalCounterexampleVec b =
      ((if b 0 then (5 : ℝ) else -5) +
        (2 * (((Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ b i = true)).card : ℝ) - 9) * 4) /
        13 := by
  rw [cubeSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10)),
    ← icc_one_nine_eq_erase_zero]
  have h0 : pinelisRationalCounterexampleVec 0 * rademacherSign (b 0) =
      (if b 0 then (5 : ℝ) else -5) / 13 := by
    rw [pinelisRationalCounterexampleVec_apply]
    cases hb0 : b 0 <;> simp; ring
  have hrest :
      ∑ i ∈ Finset.Icc (1 : Fin 10) 9,
          pinelisRationalCounterexampleVec i * rademacherSign (b i) =
        ((2 * (tailTrueCount b : ℝ) - 9) * 4) / 13 := by
    have hterm : ∀ i ∈ Finset.Icc (1 : Fin 10) 9,
        pinelisRationalCounterexampleVec i * rademacherSign (b i) =
          ((if b i then (1 : ℝ) else -1) * 4) / 13 := by
      intro i hi
      have hne : i ≠ 0 := by
        rw [icc_one_nine_eq_erase_zero, Finset.mem_erase] at hi
        exact hi.1
      rw [pinelisRationalCounterexampleVec_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
      cases hbi : b i <;> simp; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul]
    congr 2
    let s := Finset.Icc (1 : Fin 10) 9
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ b i = true)]
    have htrue : ∑ i ∈ s.filter (fun i ↦ b i = true), (if b i then (1 : ℝ) else -1) =
        (tailTrueCount b : ℝ) := by
      have h1 : ∑ i ∈ s.filter (fun i ↦ b i = true), (if b i then (1 : ℝ) else -1) =
          ∑ _i ∈ s.filter (fun i ↦ b i = true), (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hfalse : ∑ i ∈ s.filter (fun i ↦ ¬ b i = true), (if b i then (1 : ℝ) else -1) =
        -((9 - tailTrueCount b : ℕ) : ℝ) := by
      have h1 : ∑ i ∈ s.filter (fun i ↦ ¬ b i = true), (if b i then (1 : ℝ) else -1) =
          ∑ _i ∈ s.filter (fun i ↦ ¬ b i = true), (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hb : b i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [hb]
      have hcard_not : (s.filter (fun i ↦ ¬ b i = true)).card = 9 - tailTrueCount b := by
        rw [card_filter_not_eq, card_icc_one_nine]
        rfl
      rw [h1, Finset.sum_const, hcard_not, nsmul_eq_mul, mul_neg, mul_one]
    rw [htrue, hfalse, Nat.cast_sub (tailTrueCount_le_nine b)]
    ring
  rw [h0, hrest]
  change (if b 0 then (5 : ℝ) else -5) / 13 + ((2 * (tailTrueCount b : ℝ) - 9) * 4) / 13 =
    ((if b 0 then (5 : ℝ) else -5) + (2 * (tailTrueCount b : ℝ) - 9) * 4) / 13
  ring

private lemma cubeSum_pinelis_dichotomy (b : Fin 10 → Bool) :
    (b 0 = true ∧ 8 ≤ tailTrueCount b ∧
        (33 / 13 : ℝ) ≤ cubeSum pinelisRationalCounterexampleVec b) ∨
      (¬ (b 0 = true ∧ 8 ≤ tailTrueCount b) ∧
        cubeSum pinelisRationalCounterexampleVec b ≤ 31 / 13) := by
  have hm_le : tailTrueCount b ≤ 9 := tailTrueCount_le_nine b
  have hsum := cubeSum_pinelisRationalCounterexampleVec b
  change cubeSum pinelisRationalCounterexampleVec b =
    ((if b 0 then (5 : ℝ) else -5) + (2 * (tailTrueCount b : ℝ) - 9) * 4) / 13 at hsum
  cases hb0 : b 0
  · right
    refine ⟨by simp, ?_⟩
    rw [hsum, hb0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_real : (tailTrueCount b : ℝ) ≤ 9 := by exact_mod_cast hm_le
    linarith
  · by_cases hm8 : 8 ≤ tailTrueCount b
    · left
      refine ⟨rfl, hm8, ?_⟩
      rw [hsum, hb0]
      simp only [↓reduceIte]
      have hm_real : (8 : ℝ) ≤ (tailTrueCount b : ℝ) := by exact_mod_cast hm8
      linarith
    · right
      refine ⟨by omega, ?_⟩
      rw [hsum, hb0]
      simp only [↓reduceIte]
      have hm_real : (tailTrueCount b : ℝ) ≤ 7 := by
        have : tailTrueCount b ≤ 7 := by omega
        exact_mod_cast this
      linarith

/-- `cubeSum pinelisRationalCounterexampleVec b > 507 / 200` holds if and only if `b 0 = true`
and at least `8` of the coordinates `1, ..., 9` are `true`. -/
theorem cubeSum_pinelisRationalCounterexampleVec_gt_iff (b : Fin 10 → Bool) :
    (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b ↔
      b 0 = true ∧ 8 ≤ ((Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ b i = true)).card := by
  change (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b ↔
    b 0 = true ∧ 8 ≤ tailTrueCount b
  rcases cubeSum_pinelis_dichotomy b with ⟨hb0, hm8, hge⟩ | ⟨hnot, hle⟩
  · constructor
    · intro _; exact ⟨hb0, hm8⟩
    · intro _; linarith
  · constructor
    · intro hgt; linarith
    · intro h; exact False.elim (hnot h)

/-- No Boolean vertex achieves `cubeSum pinelisRationalCounterexampleVec b = 507 / 200`. -/
theorem cubeSum_pinelisRationalCounterexampleVec_ne (b : Fin 10 → Bool) :
    cubeSum pinelisRationalCounterexampleVec b ≠ 507 / 200 := by
  rcases cubeSum_pinelis_dichotomy b with ⟨_, _, hge⟩ | ⟨_, hle⟩ <;> linarith

private def pinelisS9 : Finset (Fin 10 → Bool) :=
  Finset.univ.filter (fun b : Fin 10 → Bool ↦ b 0 = true ∧ tailTrueCount b = 9)

private def pinelisS8 : Finset (Fin 10 → Bool) :=
  Finset.univ.filter (fun b : Fin 10 → Bool ↦ b 0 = true ∧ tailTrueCount b = 8)

private lemma pinelisS9_card : pinelisS9.card = 1 := by
  have hS9_eq : pinelisS9 = {fun _ : Fin 10 ↦ true} := by
    ext b
    simp only [pinelisS9, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hb0, hm9⟩
      have hsub : (Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ b i = true) =
          Finset.Icc (1 : Fin 10) 9 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [card_icc_one_nine]; exact hm9.ge)
      ext i
      by_cases hi0 : i = 0
      · subst hi0; exact hb0
      · have hi_mem : i ∈ Finset.Icc (1 : Fin 10) 9 := by
          rw [icc_one_nine_eq_erase_zero]
          exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        rw [← hsub, Finset.mem_filter] at hi_mem
        exact hi_mem.2
    · rintro rfl
      refine ⟨rfl, ?_⟩
      have hfilt : (Finset.Icc (1 : Fin 10) 9).filter (fun _ : Fin 10 ↦ true = true) =
          Finset.Icc (1 : Fin 10) 9 := by
        ext i; simp
      change ((Finset.Icc (1 : Fin 10) 9).filter (fun _ : Fin 10 ↦ true = true)).card = 9
      rw [hfilt, card_icc_one_nine]
  rw [hS9_eq, Finset.card_singleton]

private lemma pinelisS8_card : pinelisS8.card = 9 := by
  let flipAt : Fin 10 → (Fin 10 → Bool) := fun j i ↦ decide (i ≠ j)
  have hbij : (Finset.Icc (1 : Fin 10) 9).card = pinelisS8.card := by
    refine Finset.card_bij (fun j _ ↦ flipAt j) ?_ ?_ ?_
    · intro j hj
      have hj_ne0 : j ≠ 0 := by
        rw [icc_one_nine_eq_erase_zero, Finset.mem_erase] at hj
        exact hj.1
      simp only [pinelisS8, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [flipAt, hj_ne0.symm], ?_⟩
      have hfilt_eq : (Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ flipAt j i = true) =
          (Finset.Icc (1 : Fin 10) 9).erase j := by
        ext i
        simp [flipAt, Finset.mem_erase, and_comm]
      change ((Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ flipAt j i = true)).card = 8
      rw [hfilt_eq, Finset.card_erase_of_mem hj, card_icc_one_nine]
    · intro j₁ _ j₂ _ heq
      have h1 := congrFun heq j₁
      by_contra hne
      simp [flipAt, hne] at h1
    · intro b hb
      simp only [pinelisS8, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hcard1 : ((Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ ¬ b i = true)).card = 1 := by
        rw [card_filter_not_eq, card_icc_one_nine]
        change 9 - tailTrueCount b = 1
        omega
      obtain ⟨j, hj_sing⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ (Finset.Icc (1 : Fin 10) 9).filter (fun i ↦ ¬ b i = true) := by
        rw [hj_sing]; exact Finset.mem_singleton_self j
      obtain ⟨hj_icc, hj_not⟩ := Finset.mem_filter.mp hj_mem
      refine ⟨j, hj_icc, ?_⟩
      ext i
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : (0 : Fin 10) ≠ j := by
          rw [icc_one_nine_eq_erase_zero, Finset.mem_erase] at hj_icc
          exact hj_icc.1.symm
        simp [flipAt, hj0, hb.1]
      · by_cases hij : i = j
        · subst hij
          simp [flipAt, Bool.eq_false_iff.mpr hj_not]
        · have hi_icc : i ∈ Finset.Icc (1 : Fin 10) 9 := by
            rw [icc_one_nine_eq_erase_zero]
            exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
          have hi_not_neg : i ∉ (Finset.Icc (1 : Fin 10) 9).filter (fun k ↦ ¬ b k = true) := by
            rw [hj_sing, Finset.mem_singleton]
            exact hij
          simp only [Finset.mem_filter, hi_icc, true_and, not_not] at hi_not_neg
          simp [flipAt, hij, hi_not_neg]
  rw [← hbij, card_icc_one_nine]

private lemma card_pinelis_exceedance_vertices :
    (Finset.univ.filter (fun b : Fin 10 → Bool ↦
      b 0 = true ∧ 8 ≤ tailTrueCount b)).card = 10 := by
  have hS_union : Finset.univ.filter (fun b : Fin 10 → Bool ↦ b 0 = true ∧ 8 ≤ tailTrueCount b) =
      pinelisS9 ∪ pinelisS8 := by
    ext b
    simp only [pinelisS9, pinelisS8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change b 0 = true ∧ 8 ≤ tailTrueCount b ↔
      (b 0 = true ∧ tailTrueCount b = 9) ∨ (b 0 = true ∧ tailTrueCount b = 8)
    have hm_le := tailTrueCount_le_nine b
    cases hb0 : b 0 <;> simp
    omega
  have hS_disj : Disjoint pinelisS9 pinelisS8 := by
    simp only [pinelisS9, pinelisS8, Finset.disjoint_filter]
    intro b _ h1 h2
    omega
  rw [hS_union, Finset.card_union_of_disjoint hS_disj, pinelisS9_card, pinelisS8_card]

/-- Exact mid-tail probability `midTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512`. -/
theorem midTail_pinelisRationalCounterexampleVec :
    midTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512 := by
  rw [midTail_eq_sum_cube]
  have hfilt1 : Finset.univ.filter (fun b : Fin 10 → Bool ↦
      (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b) =
      Finset.univ.filter (fun b : Fin 10 → Bool ↦ b 0 = true ∧ 8 ≤ tailTrueCount b) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cubeSum_pinelisRationalCounterexampleVec_gt_iff b
  have hfilt2 : Finset.univ.filter (fun b : Fin 10 → Bool ↦
      cubeSum pinelisRationalCounterexampleVec b = 507 / 200) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact cubeSum_pinelisRationalCounterexampleVec_ne b
  rw [hfilt1, hfilt2, card_pinelis_exceedance_vertices]
  norm_num

/-- Exact non-strict tail probability
`geTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512`. -/
theorem geTail_pinelisRationalCounterexampleVec :
    geTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512 := by
  have heq : {b : Fin 10 → Bool | (507 / 200 : ℝ) ≤ cubeSum pinelisRationalCounterexampleVec b} =
      {b : Fin 10 → Bool | (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b} := by
    ext b
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (cubeSum_pinelisRationalCounterexampleVec_ne b).symm,
      le_of_lt⟩
  have hzero : (uniformBoolCubeMeasure (Fin 10)).real
      {b : Fin 10 → Bool | cubeSum pinelisRationalCounterexampleVec b = 507 / 200} = 0 := by
    have hemp :
        {b : Fin 10 → Bool | cubeSum pinelisRationalCounterexampleVec b = 507 / 200} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact cubeSum_pinelisRationalCounterexampleVec_ne b
    rw [hemp, measureReal_empty]
  have hmid := midTail_pinelisRationalCounterexampleVec
  rw [midTail_def, hzero, mul_zero, add_zero] at hmid
  rw [geTail_def, heq, hmid]

private lemma equalWeightMidTail_single_top {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (hlo : ((k : ℝ) - 2) < t * Real.sqrt k) (hhi : t * Real.sqrt k < (k : ℝ)) :
    equalWeightMidTail k t = (2 : ℝ)⁻¹ ^ k := by
  rw [equalWeightMidTail_eq_binomial hk t]
  have hfilt_gt : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k > t * Real.sqrt k) = {k} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, gt_iff_lt]
    constructor
    · rintro ⟨hm_le, hgt⟩
      by_contra hne
      have hm_lt : m ≤ k - 1 := by omega
      have hm_real : (m : ℝ) ≤ (k : ℝ) - 1 := by
        have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
        linarith
      linarith
    · rintro rfl
      refine ⟨le_rfl, ?_⟩
      linarith
  have hfilt_eq : (Finset.Iic k).filter (fun m : ℕ ↦ 2 * (m : ℝ) - k = t * Real.sqrt k) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]
    rintro ⟨hm_le, heq⟩
    by_cases hmk : m = k
    · subst hmk; linarith
    · have hm_real : (m : ℝ) ≤ (k : ℝ) - 1 := by
        have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
        linarith
      linarith
  rw [hfilt_gt, hfilt_eq, Finset.sum_singleton, Finset.sum_empty, Nat.choose_self]
  simp

private lemma equalWeightMidTail_507_div_200_of_mem {k : ℕ} (hk : k ∈ Finset.Icc 1 10) :
    equalWeightMidTail k (507 / 200) =
      if k ≤ 6 then 0 else (2 : ℝ)⁻¹ ^ k := by
  have hk_bounds := Finset.mem_Icc.mp hk
  have ht_pos : (0 : ℝ) < 507 / 200 := by norm_num
  have htsq : ((507 / 200 : ℝ)) ^ 2 = 257049 / 40000 := by norm_num
  by_cases hk6 : k ≤ 6
  · simp only [hk6, ↓reduceIte]
    refine midTail_eq_zero_of_lt_sq ht_pos ?_
    have hk_real : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
    linarith
  · simp only [hk6, ↓reduceIte]
    have hk_cases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · refine equalWeightMidTail_single_top (by decide) ?_ ?_
      · have hsq : ((5 : ℝ)) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt 7) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 7]
      · have hsq : ((507 / 200 : ℝ) * Real.sqrt 7) ^ 2 < ((7 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 7]
    · refine equalWeightMidTail_single_top (by decide) ?_ ?_
      · have hsq : ((6 : ℝ)) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt 8) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 8]
      · have hsq : ((507 / 200 : ℝ) * Real.sqrt 8) ^ 2 < ((8 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 8]
    · refine equalWeightMidTail_single_top (by decide) ?_ ?_
      · have hsq : ((7 : ℝ)) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt 9) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 9]
      · have hsq : ((507 / 200 : ℝ) * Real.sqrt 9) ^ 2 < ((9 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 9]
    · refine equalWeightMidTail_single_top (by decide) ?_ ?_
      · have hsq : ((8 : ℝ)) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt 10) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 10]
      · have hsq : ((507 / 200 : ℝ) * Real.sqrt 10) ^ 2 < ((10 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), htsq]; norm_num
        nlinarith [Real.sqrt_nonneg 10]

/-- Exact equal-weight mid-tail envelope in dimension `n = 10` at `t = 507 / 200`:
`maxEqualWeightMidTail 10 (507 / 200) = 1 / 128` (attained at `k = 7`). -/
theorem maxEqualWeightMidTail_ten_507_div_200 :
    maxEqualWeightMidTail 10 (507 / 200) = 1 / 128 := by
  rw [maxEqualWeightMidTail_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (Finset.nonempty_Icc.mpr h) _ fun k hk ↦ ?_
      rw [equalWeightMidTail_507_div_200_of_mem hk]
      have hk_bounds := Finset.mem_Icc.mp hk
      split_ifs with hk6
      · norm_num
      · have hk_cases : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl <;> norm_num
    · have h7 : equalWeightMidTail 7 (507 / 200) = 1 / 128 := by
        rw [equalWeightMidTail_507_div_200_of_mem (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
        norm_num
      rw [← h7]
      exact Finset.le_sup' (fun j ↦ equalWeightMidTail j (507 / 200))
        (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  · omega

/-- **Refutation of Theorem 1 (`\label{thm:main}`) for mid-tail probabilities in dimension
`n = 10`**: at `t = 507 / 200 > 0`, `midTail pinelisRationalCounterexampleVec (507 / 200) =
5 / 512 > 1 / 128 = maxEqualWeightMidTail 10 (507 / 200)`, so no equal-weight vector
(up to coordinate permutations) maximizes `midTail · t` over `EuclideanSpace ℝ (Fin 10)`. -/
theorem thm_main_midTail_counterexample :
    (0 : ℝ) < 507 / 200 ∧
      IsUnitNonnegWeight pinelisRationalCounterexampleVec ∧
      maxEqualWeightMidTail 10 (507 / 200) <
        midTail pinelisRationalCounterexampleVec (507 / 200) ∧
      ¬ (∃ k ∈ Finset.Icc 1 10,
          ∀ w : EuclideanSpace ℝ (Fin 10), IsUnitNonnegWeight w →
            midTail w (507 / 200) ≤ midTail (equalWeightVec 10 k) (507 / 200)) ∧
      ¬ (∃ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v ∧
          ∀ w : EuclideanSpace ℝ (Fin 10), IsUnitNonnegWeight w →
            midTail w (507 / 200) ≤ midTail v (507 / 200)) := by
  refine ⟨by norm_num, isUnitNonnegWeight_pinelisRationalCounterexampleVec, ?_, ?_, ?_⟩
  · rw [maxEqualWeightMidTail_ten_507_div_200, midTail_pinelisRationalCounterexampleVec]
    norm_num
  · rintro ⟨k, hk, hmax⟩
    have hk_bounds := Finset.mem_Icc.mp hk
    have hle1 := hmax pinelisRationalCounterexampleVec
      isUnitNonnegWeight_pinelisRationalCounterexampleVec
    rw [midTail_equalWeightVec hk_bounds.2] at hle1
    have hle2 := equalWeightMidTail_le_maxEqualWeightMidTail hk_bounds.1 hk_bounds.2 (507 / 200)
    rw [maxEqualWeightMidTail_ten_507_div_200] at hle2
    have hpin := midTail_pinelisRationalCounterexampleVec
    linarith
  · rintro ⟨v, hv_eq, hv_max⟩
    have hk1 : 1 ≤ supportCount v := supportCount_pos_of_unit hv_eq.1
    have hk10 : supportCount v ≤ 10 := by
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 10)
    have hle1 := hv_max pinelisRationalCounterexampleVec
      isUnitNonnegWeight_pinelisRationalCounterexampleVec
    rw [midTail_eq_equalWeightMidTail_of_isEqualWeight hv_eq (507 / 200)] at hle1
    have hle2 := equalWeightMidTail_le_maxEqualWeightMidTail hk1 hk10 (507 / 200)
    rw [maxEqualWeightMidTail_ten_507_div_200] at hle2
    have hpin := midTail_pinelisRationalCounterexampleVec
    linarith

private lemma midTail_pinelis_of_lt_33_div_13 {y : ℝ} (hy : y < 33 / 13) :
    (5 / 512 : ℝ) ≤ midTail pinelisRationalCounterexampleVec y := by
  by_cases hy_le : y ≤ 507 / 200
  · rw [← midTail_pinelisRationalCounterexampleVec]
    exact antitone_midTail pinelisRationalCounterexampleVec hy_le
  · have hy_gt : (507 / 200 : ℝ) < y := not_le.mp hy_le
    have hsub_gt :
        {b : Fin 10 → Bool | (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b} ⊆
          {b : Fin 10 → Bool | y < cubeSum pinelisRationalCounterexampleVec b} := by
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      have hb_cond := (cubeSum_pinelisRationalCounterexampleVec_gt_iff b).mp hb
      change b 0 = true ∧ 8 ≤ tailTrueCount b at hb_cond
      rcases cubeSum_pinelis_dichotomy b with ⟨_, _, hge⟩ | ⟨hnot, _⟩
      · exact hy.trans_le hge
      · exact False.elim (hnot hb_cond)
    have hle_strict :
        (uniformBoolCubeMeasure (Fin 10)).real
            {b : Fin 10 → Bool | (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b} ≤
          midTail pinelisRationalCounterexampleVec y := by
      calc (uniformBoolCubeMeasure (Fin 10)).real
              {b : Fin 10 → Bool | (507 / 200 : ℝ) < cubeSum pinelisRationalCounterexampleVec b}
          ≤ strictTail pinelisRationalCounterexampleVec y := by
            rw [strictTail_def]
            exact measureReal_mono hsub_gt
        _ ≤ midTail pinelisRationalCounterexampleVec y := strictTail_le_midTail _ _
    have h507 := midTail_pinelisRationalCounterexampleVec
    have hzero : (uniformBoolCubeMeasure (Fin 10)).real
        {b : Fin 10 → Bool | cubeSum pinelisRationalCounterexampleVec b = 507 / 200} = 0 := by
      have hemp :
          {b : Fin 10 → Bool | cubeSum pinelisRationalCounterexampleVec b = 507 / 200} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact cubeSum_pinelisRationalCounterexampleVec_ne b
      rw [hemp, measureReal_empty]
    rw [midTail_def, hzero, mul_zero, add_zero] at h507
    linarith

private lemma midTail_pinelis_at_33_div_13_lt :
    midTail pinelisRationalCounterexampleVec (33 / 13) < 9 / 1024 := by
  have hval : ∀ b : Fin 10 → Bool,
      cubeSum pinelisRationalCounterexampleVec b =
        ((if b 0 then (5 : ℝ) else -5) + (2 * (tailTrueCount b : ℝ) - 9) * 4) / 13 :=
    cubeSum_pinelisRationalCounterexampleVec
  have hgt_eq : Finset.univ.filter (fun b : Fin 10 → Bool ↦
      (33 / 13 : ℝ) < cubeSum pinelisRationalCounterexampleVec b) = pinelisS9 := by
    ext b
    simp only [pinelisS9, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm_le := tailTrueCount_le_nine b
    rw [hval]
    cases hb0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hgt
        have hm_real : (tailTrueCount b : ℝ) ≤ 9 := by exact_mod_cast hm_le
        linarith
      · rintro ⟨hfalse, _⟩
        cases hfalse
    · simp only [↓reduceIte]
      constructor
      · intro hgt
        refine ⟨trivial, ?_⟩
        by_contra hne9
        have hm8 : tailTrueCount b ≤ 8 := by omega
        have hm_real : (tailTrueCount b : ℝ) ≤ 8 := by exact_mod_cast hm8
        linarith
      · rintro ⟨_, hm9⟩
        have hm_real : (tailTrueCount b : ℝ) = 9 := by exact_mod_cast hm9
        linarith
  have heq_eq : Finset.univ.filter (fun b : Fin 10 → Bool ↦
      cubeSum pinelisRationalCounterexampleVec b = 33 / 13) = pinelisS8 := by
    ext b
    simp only [pinelisS8, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm_le := tailTrueCount_le_nine b
    rw [hval]
    cases hb0 : b 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro heq
        have hm_real : (tailTrueCount b : ℝ) ≤ 9 := by exact_mod_cast hm_le
        linarith
      · rintro ⟨hfalse, _⟩
        cases hfalse
    · simp only [↓reduceIte]
      constructor
      · intro heq
        refine ⟨trivial, ?_⟩
        by_contra hne8
        have hlt_or_gt : tailTrueCount b ≤ 7 ∨ tailTrueCount b = 9 := by omega
        rcases hlt_or_gt with hm7 | hm9
        · have hm_real : (tailTrueCount b : ℝ) ≤ 7 := by exact_mod_cast hm7
          linarith
        · have hm_real : (tailTrueCount b : ℝ) = 9 := by exact_mod_cast hm9
          linarith
      · rintro ⟨_, hm8⟩
        have hm_real : (tailTrueCount b : ℝ) = 8 := by exact_mod_cast hm8
        linarith
  rw [midTail_eq_sum_cube, hgt_eq, heq_eq, pinelisS9_card, pinelisS8_card]
  norm_num

/-- **Refutation of Theorem 1 (`\label{thm:main}`, `\eqref{eq:main_problem}`) for mid-quantiles in
dimension `n = 10`**: at `α = 9 / 1024 ∈ (0, 1/2)`, `midQuantile pinelisRationalCounterexampleVec
(9 / 1024) = 33 / 13`, whereas `midQuantile v (9 / 1024) ≤ 507 / 200 < 33 / 13` for every
equal-weight vector `v` (up to coordinate permutations). -/
theorem thm_main_midQuantile_counterexample :
    (0 : ℝ) < 9 / 1024 ∧
      (9 / 1024 : ℝ) < 1 / 2 ∧
      IsUnitNonnegWeight pinelisRationalCounterexampleVec ∧
      midQuantile pinelisRationalCounterexampleVec (9 / 1024) = 33 / 13 ∧
      (∀ k ∈ Finset.Icc 1 10,
        midQuantile (equalWeightVec 10 k) (9 / 1024) < 33 / 13) ∧
      ¬ (∃ k ∈ Finset.Icc 1 10,
          ∀ w : EuclideanSpace ℝ (Fin 10), IsUnitNonnegWeight w →
            midQuantile w (9 / 1024) ≤ midQuantile (equalWeightVec 10 k) (9 / 1024)) ∧
      ¬ (∃ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v ∧
          ∀ w : EuclideanSpace ℝ (Fin 10), IsUnitNonnegWeight w →
            midQuantile w (9 / 1024) ≤ midQuantile v (9 / 1024)) := by
  have hq_pin : midQuantile pinelisRationalCounterexampleVec (9 / 1024) = 33 / 13 := by
    refine midQuantile_eq_of_lt_of_left_ge pinelisRationalCounterexampleVec
      (by norm_num) (by norm_num) midTail_pinelis_at_33_div_13_lt fun y hy ↦ ?_
    exact (show (9 / 1024 : ℝ) ≤ 5 / 512 by norm_num).trans (midTail_pinelis_of_lt_33_div_13 hy)
  have hq_ew : ∀ k ∈ Finset.Icc 1 10,
      midQuantile (equalWeightVec 10 k) (9 / 1024) < 33 / 13 := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have htail_lt : midTail (equalWeightVec 10 k) (507 / 200) < 9 / 1024 := by
      rw [midTail_equalWeightVec hk_bounds.2]
      have hle := equalWeightMidTail_le_maxEqualWeightMidTail hk_bounds.1 hk_bounds.2 (507 / 200)
      rw [maxEqualWeightMidTail_ten_507_div_200] at hle
      linarith
    have hq_le : midQuantile (equalWeightVec 10 k) (9 / 1024) ≤ 507 / 200 :=
      midQuantile_le_of_midTail_lt (equalWeightVec 10 k) (by norm_num) htail_lt
    linarith
  refine ⟨by norm_num, by norm_num, isUnitNonnegWeight_pinelisRationalCounterexampleVec,
    hq_pin, hq_ew, ?_, ?_⟩
  · rintro ⟨k, hk, hmax⟩
    have h1 := hmax pinelisRationalCounterexampleVec
      isUnitNonnegWeight_pinelisRationalCounterexampleVec
    have h2 := hq_ew k hk
    linarith
  · rintro ⟨v, hv_eq, hv_max⟩
    have hk1 : 1 ≤ supportCount v := supportCount_pos_of_unit hv_eq.1
    have hk10 : supportCount v ≤ 10 := by
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 10)
    have h1 := hv_max pinelisRationalCounterexampleVec
      isUnitNonnegWeight_pinelisRationalCounterexampleVec
    rw [midQuantile_eq_equalWeight_of_isEqualWeight hv_eq (9 / 1024)] at h1
    have h2 := hq_ew (supportCount v) (Finset.mem_Icc.mpr ⟨hk1, hk10⟩)
    linarith

/-- **Counterexample to Edelman's 1990 non-strict tail conjecture (`\cite{edelman1990}`,
`\cite{Pinelis2015}`, Section 3 & Section 6)**: at `t = 507 / 200`,
`geTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512`, whereas every equal-weight
unit nonnegative vector `v` in `EuclideanSpace ℝ (Fin 10)` satisfies
`geTail v (507 / 200) ≤ 1 / 128`. -/
theorem edelman1990_geTail_counterexample :
    (0 : ℝ) < 507 / 200 ∧
      IsUnitNonnegWeight pinelisRationalCounterexampleVec ∧
      geTail pinelisRationalCounterexampleVec (507 / 200) = 5 / 512 ∧
      (∀ k ∈ Finset.Icc 1 10,
        geTail (equalWeightVec 10 k) (507 / 200) ≤ 1 / 128) ∧
      (1 / 128 : ℝ) < 5 / 512 ∧
      (∀ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v →
        geTail v (507 / 200) ≤ 1 / 128) ∧
      ¬ (∃ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v ∧
          ∀ w : EuclideanSpace ℝ (Fin 10), IsUnitNonnegWeight w →
            geTail w (507 / 200) ≤ geTail v (507 / 200)) := by
  have hge_ew : ∀ k ∈ Finset.Icc 1 10,
      geTail (equalWeightVec 10 k) (507 / 200) ≤ 1 / 128 := by
    intro k hk
    have hk_bounds := Finset.mem_Icc.mp hk
    have hno_eq : ∀ b : Fin 10 → Bool, cubeSum (equalWeightVec 10 k) b ≠ 507 / 200 := by
      intro b heq
      have hsum_k : cubeSum (equalWeightVec 10 k) b =
          (2 * (((Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℝ)) -
              k) /
            Real.sqrt k := by
        rw [cubeSum_def]
        have hsplit : ∑ i : Fin 10, equalWeightVec 10 k i * rademacherSign (b i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k),
              equalWeightVec 10 k i * rademacherSign (b i) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 10 ↦ (i : ℕ) < k)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ ¬ (i : ℕ) < k),
              equalWeightVec 10 k i * rademacherSign (b i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [equalWeightVec_apply, (Finset.mem_filter.mp hi).2]
          linarith
        rw [hsplit]
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k),
            equalWeightVec 10 k i * rademacherSign (b i) =
              (if b i then (1 : ℝ) else -1) / Real.sqrt k := by
          intro i hi
          rw [equalWeightVec_apply,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2)]
          cases hbi : b i <;> simp; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        congr 1
        let s := Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k)
        have hs_card : s.card = k := by
          have himg : s = Finset.image (fun m : Fin k ↦ Fin.castLE hk_bounds.2 m) Finset.univ := by
            ext i
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
            · rintro ⟨m, rfl⟩; exact m.isLt
          rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
            ext; simpa using congrArg Fin.val h), Finset.card_univ, Fintype.card_fin]
        rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ b i = true)]
        have hfilt_eq : s.filter (fun i ↦ b i = true) =
            Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true) := by
          ext i; simp [s]
        have h1 : ∑ i ∈ s.filter (fun i ↦ b i = true), (if b i then (1 : ℝ) else -1) =
            ((Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℝ) := by
          rw [hfilt_eq]
          have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true),
              (if b i then (1 : ℝ) else -1) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true), (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2.2]
          rw [h1', Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ i ∈ s.filter (fun i ↦ ¬ b i = true), (if b i then (1 : ℝ) else -1) =
            -((k -
                (Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℕ) :
              ℝ) := by
          have h2' : ∑ i ∈ s.filter (fun i ↦ ¬ b i = true), (if b i then (1 : ℝ) else -1) =
              ∑ _i ∈ s.filter (fun i ↦ ¬ b i = true), (-1 : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hb : b i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            simp [hb]
          have hcard_not : (s.filter (fun i ↦ ¬ b i = true)).card =
              k - (Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card := by
            rw [card_filter_not_eq, hs_card, hfilt_eq]
          rw [h2', Finset.sum_const, hcard_not, nsmul_eq_mul, mul_neg, mul_one]
        have hm_le_k : (Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card ≤
            k := by
          rw [← hfilt_eq, ← hs_card]
          exact Finset.card_filter_le _ _
        rw [h1, h2, Nat.cast_sub hm_le_k]
        ring
      rw [hsum_k] at heq
      have hsqk_ne : Real.sqrt k ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hk_bounds.1)
      have hcross :
          (2 * (((Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℝ)) -
              k) *
            200 = 507 * Real.sqrt k := by
        have h1 := (div_eq_div_iff hsqk_ne (by norm_num)).mp heq
        linarith
      have hsq_real : (40000 : ℝ) *
          (2 * (((Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℝ)) -
              k) ^
            2 = 257049 * (k : ℝ) := by
        have h2 := congrArg (· ^ 2) hcross
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at h2
        linarith
      have hsq_int : (40000 : ℤ) *
          (2 * (((Finset.univ.filter (fun i : Fin 10 ↦ (i : ℕ) < k ∧ b i = true)).card : ℤ)) -
              k) ^
            2 = 257049 * (k : ℤ) := by
        exact_mod_cast hsq_real
      have hk1 := hk_bounds.1
      have hk10 := hk_bounds.2
      interval_cases k <;> omega
    have hge_eq_mid : geTail (equalWeightVec 10 k) (507 / 200) =
        midTail (equalWeightVec 10 k) (507 / 200) := by
      have heq_set : {b : Fin 10 → Bool | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b} =
          {b : Fin 10 → Bool | (507 / 200 : ℝ) < cubeSum (equalWeightVec 10 k) b} := by
        ext b
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun hle ↦ lt_of_le_of_ne hle (hno_eq b).symm, le_of_lt⟩
      have hemp : {b : Fin 10 → Bool | cubeSum (equalWeightVec 10 k) b = 507 / 200} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hno_eq b
      rw [geTail_def, heq_set, midTail_def, hemp, measureReal_empty, mul_zero, add_zero]
    rw [hge_eq_mid, midTail_equalWeightVec hk_bounds.2]
    exact (equalWeightMidTail_le_maxEqualWeightMidTail hk_bounds.1 hk_bounds.2 (507 / 200)).trans_eq
      maxEqualWeightMidTail_ten_507_div_200
  have hge_all_ew : ∀ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v →
      geTail v (507 / 200) ≤ 1 / 128 := by
    intro v hv_eq
    have hk1 : 1 ≤ supportCount v := supportCount_pos_of_unit hv_eq.1
    have hk10 : supportCount v ≤ 10 := by
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 10)
    rw [geTail_eq_equalWeight_of_isEqualWeight hv_eq (507 / 200)]
    exact hge_ew (supportCount v) (Finset.mem_Icc.mpr ⟨hk1, hk10⟩)
  refine ⟨by norm_num, isUnitNonnegWeight_pinelisRationalCounterexampleVec,
    geTail_pinelisRationalCounterexampleVec, hge_ew, by norm_num, hge_all_ew, ?_⟩
  rintro ⟨v, hv_eq, hv_max⟩
  have h1 := hv_max pinelisRationalCounterexampleVec
    isUnitNonnegWeight_pinelisRationalCounterexampleVec
  have h2 := hge_all_ew v hv_eq
  have hpin := geTail_pinelisRationalCounterexampleVec
  linarith

/-- Standing-hypothesis non-vacuity witness for Theorem 1 (`\label{thm:main}`): in dimension
`n = 2` at threshold `t = 1 > 0`, `equalWeightVec 2 1` is a `1`-sparse equal-weight maximiser of
`midTail · 1`, while in dimension `n = 10`, `pinelisRationalCounterexampleVec` is a unit
nonnegative weight vector that is not equal-weight. -/
theorem thm_main_standing_hypotheses_nonvacuous :
    1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 1 ∧ IsUnitNonnegWeight (equalWeightVec 2 1) ∧
      IsEqualWeightVec (equalWeightVec 2 1) ∧ supportCount (equalWeightVec 2 1) = 1 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), IsUnitNonnegWeight w →
        midTail w 1 ≤ midTail (equalWeightVec 2 1) 1) ∧
      IsUnitNonnegWeight pinelisRationalCounterexampleVec ∧
      ¬ IsEqualWeightVec pinelisRationalCounterexampleVec := by
  have hew1 : equalWeightMidTail 1 1 = 1 / 4 := by
    rw [equalWeightMidTail_def, midTail_fin1_unit]
    norm_num
  have hew2 : equalWeightMidTail 2 1 = 1 / 4 := by
    rw [equalWeightMidTail_eq_binomial (by decide) 1]
    simp only [Nat.cast_ofNat]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hgt : (Finset.Iic 2).filter (fun m : ℕ ↦ 2 * (m : ℝ) - 2 > 1 * Real.sqrt 2) = {2} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, gt_iff_lt]
      constructor
      · rintro ⟨hm, h⟩
        interval_cases m <;> norm_num at h <;> linarith
      · rintro rfl
        refine ⟨le_rfl, ?_⟩
        norm_num
    have heq : (Finset.Iic 2).filter (fun m : ℕ ↦ 2 * (m : ℝ) - 2 = 1 * Real.sqrt 2) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]
      rintro ⟨hm, h⟩
      interval_cases m <;> norm_num at h <;> linarith
    rw [hgt, heq, Finset.sum_singleton, Finset.sum_empty, Nat.choose_self]
    norm_num
  have hmax21 : maxEqualWeightMidTail 2 1 = 1 / 4 := by
    rw [maxEqualWeightMidTail_def]
    split_ifs
    · refine le_antisymm ?_ ?_
      · refine Finset.sup'_le (Finset.nonempty_Icc.mpr (by decide)) _ fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        interval_cases k
        · exact hew1.le
        · exact hew2.le
      · rw [← hew1]
        exact Finset.le_sup' (fun j ↦ equalWeightMidTail j 1)
          (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    · omega
  have hnot_eq : ¬ IsEqualWeightVec pinelisRationalCounterexampleVec := by
    intro h
    have h0_pos : (0 : ℝ) < pinelisRationalCounterexampleVec 0 := by
      rw [pinelisRationalCounterexampleVec_apply]
      norm_num
    have h1_pos : (0 : ℝ) < pinelisRationalCounterexampleVec 1 := by
      rw [pinelisRationalCounterexampleVec_apply]
      norm_num
    have heq := h.2 0 1 h0_pos h1_pos
    rw [pinelisRationalCounterexampleVec_apply, pinelisRationalCounterexampleVec_apply] at heq
    norm_num at heq
  refine ⟨by decide, by norm_num, isUnitNonnegWeight_equalWeightVec le_rfl (by decide),
    isEqualWeightVec_equalWeightVec le_rfl (by decide),
    supportCount_equalWeightVec le_rfl (by decide), fun w hw ↦ ?_,
    isUnitNonnegWeight_pinelisRationalCounterexampleVec, hnot_eq⟩
  have hdom := thm_main_dim2 w hw (by norm_num : (0 : ℝ) < 1)
  rw [hmax21] at hdom
  rwa [midTail_equalWeightVec (by decide), hew1]

end DimensionTenCounterexample

end Papers.arxiv_2508_13226
