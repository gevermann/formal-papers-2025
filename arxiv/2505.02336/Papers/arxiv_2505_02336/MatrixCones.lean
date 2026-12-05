module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02336.CompanionMatrices

/-!
# Invariant Ratio Cones and Uniform `ℓ¹` Power Bounds for Moving-Hole Matrices

This module defines the normalized ratio cone `simplexCone b m`, the unnormalized two-sided ratio
cone `ratioCone b m`, and the lower-ratio subcone `lowerRatioCone b m` on `Fin m → ℝ`
(`arXiv:2505.02336`), establishes cone-invariance laws under `poMatrix b m`, `tdMatrix b m`, and
`mixMatrix b m`, and proves uniform explicit-constant two-sided exponential `ℓ¹` bounds for matrix
powers via explicit right eigenvectors.

## Main declarations

* `MovingHole.simplexCone`, `MovingHole.ratioCone`, `MovingHole.lowerRatioCone`: normalized and
  unnormalized coordinate-ratio cones on `Fin m → ℝ`.
* `MovingHole.vecMul_poMatrix_mem_lowerRatioCone`,
  `MovingHole.vecMul_tdMatrix_mem_lowerRatioCone`,
  `MovingHole.vecMul_tdMatrix_mem_ratioCone`,
  `MovingHole.vecMul_mixMatrix_mem_ratioCone`: cone-invariance theorems.
* `MovingHole.not_mem_ratioCone_vecMul_poMatrix_three_three`: sharpness counterexample showing
  `poMatrix 3 3` does not preserve the upper ratio bound `v_{i+1} ≤ b v_i`.
* `MovingHole.sum_vecMul_poMatrix_pow_bounds`, `MovingHole.sum_vecMul_tdMatrix_pow_bounds`,
  `MovingHole.sum_vecMul_mixMatrix_pow_bounds`, `MovingHole.exists_bound_simplexCone_pow`,
  `MovingHole.exists_bound_mixMatrix_pow`: uniform two-sided exponential `ℓ¹` growth bounds.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Equation `\label{eq:V}`: `MovingHole.simplexCone`, `MovingHole.pow_sub_one_mem_simplexCone`.
  - Lemma `\label{lem:bound-A-B}`: `MovingHole.exists_bound_simplexCone_pow`,
    `MovingHole.sum_vecMul_poMatrix_pow_bounds`, `MovingHole.sum_vecMul_tdMatrix_pow_bounds`.
  - Equation `\label{eq:mix}` (matrix power bounds): `MovingHole.exists_bound_mixMatrix_pow`,
    `MovingHole.sum_vecMul_mixMatrix_pow_bounds`.

## Implementation notes

- For `b = 3` and `m = 3`, `v = (1/7, 2/7, 4/7) ∈ simplexCone 3 3` maps under `poMatrix 3 3` to
  `(2/7, 4/7, 2)`, violating the upper ratio bound `w 2 ≤ 3 * w 1`
  (`MovingHole.not_mem_ratioCone_vecMul_poMatrix_three_three`). The lower-ratio subcone
  `lowerRatioCone b m` (`(b - 1) v_i ≤ v_{i+1}` with `v_i > 0`) is genuinely invariant under both
  `poMatrix` and `tdMatrix`, and suffices for all two-sided `ℓ¹` growth estimates, so
  `\label{lem:bound-A-B}` holds in full without altering any hypothesis.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MovingHole

section MatrixCones

/-- Normalized ratio cone on `Fin m → ℝ` consisting of nonnegative unit-sum vectors satisfying
`(b - 1) v_i ≤ v_{i+1} ≤ b v_i` for every `i + 1 < m`. -/
def simplexCone (b m : ℕ) : Set (Fin m → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ (∑ i : Fin m, v i = 1) ∧
    ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
      ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i}

theorem simplexCone_def (b m : ℕ) :
    simplexCone b m = {v | (∀ i, 0 ≤ v i) ∧ (∑ i : Fin m, v i = 1) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
        ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i} := rfl

@[simp, grind =]
theorem mem_simplexCone_iff (b m : ℕ) (v : Fin m → ℝ) :
    v ∈ simplexCone b m ↔ (∀ i, 0 ≤ v i) ∧ (∑ i : Fin m, v i = 1) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
        ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i := Iff.rfl

/-- Unnormalized two-sided ratio cone on `Fin m → ℝ`. -/
def ratioCone (b m : ℕ) : Set (Fin m → ℝ) :=
  {v | (∀ i, 0 < v i) ∧
    ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
      ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i}

theorem ratioCone_def (b m : ℕ) :
    ratioCone b m = {v | (∀ i, 0 < v i) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
        ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i} := rfl

@[simp, grind =]
theorem mem_ratioCone_iff (b m : ℕ) (v : Fin m → ℝ) :
    v ∈ ratioCone b m ↔ (∀ i, 0 < v i) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
        ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ ∧ v ⟨(i : ℕ) + 1, hi⟩ ≤ (b : ℝ) * v i := Iff.rfl

/-- Unnormalized lower-ratio subcone `(b - 1) v_i ≤ v_{i+1}` with strictly positive entries. -/
def lowerRatioCone (b m : ℕ) : Set (Fin m → ℝ) :=
  {v | (∀ i, 0 < v i) ∧
    ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩}

theorem lowerRatioCone_def (b m : ℕ) :
    lowerRatioCone b m = {v | (∀ i, 0 < v i) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩} := rfl

@[simp, grind =]
theorem mem_lowerRatioCone_iff (b m : ℕ) (v : Fin m → ℝ) :
    v ∈ lowerRatioCone b m ↔ (∀ i, 0 < v i) ∧
      ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m), ((b : ℝ) - 1) * v i ≤ v ⟨(i : ℕ) + 1, hi⟩ := Iff.rfl

/-- Every vector in `ratioCone b m` belongs to `lowerRatioCone b m`. -/
theorem ratioCone_subset_lowerRatioCone (b m : ℕ) : ratioCone b m ⊆ lowerRatioCone b m :=
  fun _ ⟨hpos, hratio⟩ ↦ ⟨hpos, fun i hi ↦ (hratio i hi).1⟩

/-- Every vector in `simplexCone b m` has strictly positive entries and lies in `ratioCone b m`. -/
theorem simplexCone_subset_ratioCone {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    simplexCone b m ⊆ ratioCone b m := by
  intro v hv
  rw [mem_simplexCone_iff] at hv
  rcases hv with ⟨hnn, hsum, hratio⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hv0_pos : 0 < v ⟨0, hm⟩ := by
    by_contra hle
    have hv0 : v ⟨0, hm⟩ = 0 := le_antisymm (not_lt.mp hle) (hnn _)
    have hall : ∀ (k : ℕ) (hk : k < m), v ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hv0
      | succ k ih =>
        intro hk
        have hup := (hratio ⟨k, by omega⟩ hk).2
        rw [ih (by omega), mul_zero] at hup
        exact le_antisymm hup (hnn _)
    have hsum0 : ∑ i : Fin m, v i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simpa using hall i.1 i.2
    linarith
  have hpos : ∀ (k : ℕ) (hk : k < m), 0 < v ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact hv0_pos
    | succ k ih =>
      intro hk
      exact lt_of_lt_of_le (mul_pos (by linarith) (ih (by omega))) (hratio ⟨k, by omega⟩ hk).1
  exact ⟨fun i ↦ hpos i.1 i.2, hratio⟩

/-- Every vector in `simplexCone b m` belongs to `lowerRatioCone b m`. -/
theorem simplexCone_subset_lowerRatioCone {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    simplexCone b m ⊆ lowerRatioCone b m :=
  (simplexCone_subset_ratioCone hb hm).trans (ratioCone_subset_lowerRatioCone b m)

/-- Non-vacuity witness: the normalized geometric vector proportional to `(b - 1) ^ i` lies in
`simplexCone b m`. -/
theorem pow_sub_one_mem_simplexCone {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m) :
    (fun i : Fin m ↦ ((b : ℝ) - 1) ^ (i : ℕ) / ∑ j : Fin m, ((b : ℝ) - 1) ^ (j : ℕ)) ∈
      simplexCone b m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hS_pos : 0 < ∑ j : Fin m, ((b : ℝ) - 1) ^ (j : ℕ) :=
    Finset.sum_pos (fun j _ ↦ pow_pos (by linarith) _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨fun i ↦ div_nonneg (pow_nonneg (by linarith) _) hS_pos.le, ?_, fun i hi ↦ ?_⟩
  · rw [← Finset.sum_div, div_self hS_pos.ne']
  · refine ⟨by dsimp only; rw [mul_div_assoc', ← pow_succ'], ?_⟩
    dsimp only
    rw [mul_div_assoc', pow_succ']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)) hS_pos.le

/-- Counterexample showing `poMatrix 3 3` does not preserve `ratioCone 3 3`: the vector
`v = ![1 / 7, 2 / 7, 4 / 7]` lies in `simplexCone 3 3`, whereas
`v ᵥ* poMatrix 3 3 ∉ ratioCone 3 3`. -/
theorem not_mem_ratioCone_vecMul_poMatrix_three_three :
    let v : Fin 3 → ℝ := ![1 / 7, 2 / 7, 4 / 7]
    v ∈ simplexCone 3 3 ∧ ¬ (v ᵥ* poMatrix 3 3) ∈ ratioCone 3 3 := by
  intro v
  constructor
  · refine ⟨fun i ↦ by fin_cases i <;> dsimp [v] <;> norm_num,
      by rw [Fin.sum_univ_three]; dsimp [v]; norm_num, fun i hi ↦ ?_⟩
    fin_cases i
    · dsimp [v]; norm_num
    · dsimp [v]; norm_num
    · simp at hi
  · intro hmem
    have hup := (hmem.2 ⟨1, by decide⟩ (by decide : (1 : ℕ) + 1 < 3)).2
    have h1 : (v ᵥ* poMatrix 3 3) ⟨1, by decide⟩ = 4 / 7 := by
      rw [vecMul_poMatrix_lt v ⟨1, by decide⟩ (by decide : (1 : ℕ) + 1 < 3)]; rfl
    have h2 : (v ᵥ* poMatrix 3 3) ⟨2, by decide⟩ = 2 := by
      rw [vecMul_poMatrix_last (by decide : 1 ≤ 3) v, Fin.sum_univ_three]; dsimp [v]; norm_num
    change (v ᵥ* poMatrix 3 3) ⟨2, by decide⟩ ≤ ((3 : ℕ) : ℝ) * (v ᵥ* poMatrix 3 3) ⟨1, by decide⟩
      at hup
    rw [h1, h2] at hup
    norm_num at hup

private lemma lowerRatioCone_le_of_le {b m : ℕ} (hb : 2 ≤ b) {w : Fin m → ℝ}
    (hw : w ∈ lowerRatioCone b m) {j k : ℕ} (hjk : j ≤ k) (hk : k < m) :
    ((b : ℝ) - 1) ^ (k - j) * w ⟨j, by omega⟩ ≤ w ⟨k, hk⟩ := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hw.2 ⟨j + d, by omega⟩ (by omega : (j + d : ℕ) + 1 < m)
    have hih : ((b : ℝ) - 1) ^ d * w ⟨j, by omega⟩ ≤ w ⟨j + d, by omega⟩ := ih (by omega) (by omega)
    calc ((b : ℝ) - 1) ^ (d + 1) * w ⟨j, by omega⟩
        = ((b : ℝ) - 1) * (((b : ℝ) - 1) ^ d * w ⟨j, by omega⟩) := by rw [pow_succ']; ring
      _ ≤ ((b : ℝ) - 1) * w ⟨j + d, by omega⟩ := mul_le_mul_of_nonneg_left hih (by linarith)
      _ ≤ w ⟨j + d + 1, hk⟩ := hstep

private lemma lowerRatioCone_le_last {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : w ∈ lowerRatioCone b m) (j : Fin m) :
    ((b : ℝ) - 1) ^ (m - 1 - (j : ℕ)) * w j ≤ w ⟨m - 1, by omega⟩ :=
  lowerRatioCone_le_of_le hb hw (by omega) (by omega)

private lemma lowerRatioCone_entry_le_last {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : w ∈ lowerRatioCone b m) (j : Fin m) : w j ≤ w ⟨m - 1, by omega⟩ := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  calc w j = 1 * w j := (one_mul _).symm
    _ ≤ ((b : ℝ) - 1) ^ (m - 1 - (j : ℕ)) * w j :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) (hw.1 j).le
    _ ≤ w ⟨m - 1, by omega⟩ := lowerRatioCone_le_last hb hm hw j

private lemma lowerRatioCone_sum_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m) {w : Fin m → ℝ}
    (hw : w ∈ lowerRatioCone b m) :
    w ⟨m - 1, by omega⟩ ≤ ∑ i : Fin m, w i ∧ ∑ i : Fin m, w i ≤ 2 * w ⟨m - 1, by omega⟩ := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  constructor
  · exact Finset.single_le_sum (fun i _ ↦ (hw.1 i).le)
      (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))
  · have hterm : ∀ i : Fin m, w i ≤ (1 / 2 : ℝ) ^ (m - 1 - (i : ℕ)) * w ⟨m - 1, by omega⟩ := by
      intro i
      have hle := lowerRatioCone_le_last (by omega) hm hw i
      have hpow2 : (2 : ℝ) ^ (m - 1 - (i : ℕ)) ≤ ((b : ℝ) - 1) ^ (m - 1 - (i : ℕ)) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      have h2w : (2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i ≤ w ⟨m - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_right hpow2 (hw.1 i).le).trans hle
      rw [one_div, inv_pow]
      calc w i = ((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * ((2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i) := by
            field_simp
        _ ≤ ((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * w ⟨m - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_left h2w (by positivity)
    have hsum_le : ∑ i : Fin m, w i ≤
        (∑ i : Fin m, (1 / 2 : ℝ) ^ (m - 1 - (i : ℕ))) * w ⟨m - 1, by omega⟩ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    have hrev : ∑ i : Fin m, (1 / 2 : ℝ) ^ (m - 1 - (i : ℕ)) =
        ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ k)]
      refine Fintype.sum_equiv Fin.revPerm _ (fun k : Fin m ↦ (1 / 2 : ℝ) ^ (k : ℕ)) fun i ↦ ?_
      dsimp [Fin.revPerm]; congr 1; omega
    have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k < 2 := by
      have hm1 : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = (1 - (1 / 2 : ℝ) ^ m) / (1 - 1 / 2) := by
        rw [geom_sum_eq (by norm_num)]; ring
      rw [hm1, show (1 - (1 / 2 : ℝ) ^ m) / (1 - 1 / 2) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]
    rw [hrev] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hgeom.le (hw.1 _).le)

/-- `lowerRatioCone b m` is invariant under right multiplication by `poMatrix b m`. -/
theorem vecMul_poMatrix_mem_lowerRatioCone {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ lowerRatioCone b m) : v ᵥ* poMatrix b m ∈ lowerRatioCone b m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_poMatrix_lt v j hjm]; exact hv.1 _
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_poMatrix_last (by omega)]
      exact mul_pos (by linarith)
        (Finset.sum_pos (fun i _ ↦ hv.1 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  · rw [vecMul_poMatrix_lt v j hj]
    by_cases hj2 : (j : ℕ) + 2 < m
    · rw [vecMul_poMatrix_lt v ⟨(j : ℕ) + 1, hj⟩ hj2]
      exact hv.2 ⟨(j : ℕ) + 1, hj⟩ hj2
    · rw [show (⟨(j : ℕ) + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_poMatrix_last (by omega)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ (hv.1 i).le) (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)))
        (by linarith)

/-- `lowerRatioCone b m` is invariant under right multiplication by `tdMatrix b m`. -/
theorem vecMul_tdMatrix_mem_lowerRatioCone {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ lowerRatioCone b m) : v ᵥ* tdMatrix b m ∈ lowerRatioCone b m := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hv0_le : v ⟨0, by omega⟩ ≤ v ⟨m - 1, by omega⟩ :=
    lowerRatioCone_entry_le_last (by omega) (by omega) hv ⟨0, by omega⟩
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_tdMatrix_lt v j hjm]; exact hv.1 _
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), vecMul_tdMatrix_last hm]
      exact lt_of_lt_of_le (mul_pos (by linarith : (0 : ℝ) < (b : ℝ) - 1) (hv.1 ⟨m - 1, by omega⟩))
        (by linarith)
  · rw [vecMul_tdMatrix_lt v j hj]
    by_cases hj2 : (j : ℕ) + 2 < m
    · rw [vecMul_tdMatrix_lt v ⟨(j : ℕ) + 1, hj⟩ hj2]
      exact hv.2 ⟨(j : ℕ) + 1, hj⟩ hj2
    · rw [show (⟨(j : ℕ) + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_tdMatrix_last hm]
      linarith

/-- `ratioCone b m` is invariant under right multiplication by `tdMatrix b m`. -/
theorem vecMul_tdMatrix_mem_ratioCone {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ ratioCone b m) : v ᵥ* tdMatrix b m ∈ ratioCone b m := by
  have hlow := vecMul_tdMatrix_mem_lowerRatioCone hb hm (ratioCone_subset_lowerRatioCone b m hv)
  refine ⟨hlow.1, fun j hj ↦ ⟨hlow.2 j hj, ?_⟩⟩
  rw [vecMul_tdMatrix_lt v j hj]
  by_cases hj2 : (j : ℕ) + 2 < m
  · rw [vecMul_tdMatrix_lt v ⟨(j : ℕ) + 1, hj⟩ hj2]
    exact (hv.2 ⟨(j : ℕ) + 1, hj⟩ hj2).2
  · rw [show (⟨(j : ℕ) + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      vecMul_tdMatrix_last hm]
    linarith [hv.1 ⟨0, by omega⟩]

/-- `ratioCone b m` is invariant under right multiplication by `mixMatrix b m`. -/
theorem vecMul_mixMatrix_mem_ratioCone {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ ratioCone b m) : v ᵥ* mixMatrix b m ∈ ratioCone b m := by
  have h01 : (0 : ℕ) + 1 < m := by omega
  have hup01 : v ⟨1, by omega⟩ ≤ (b : ℝ) * v ⟨0, by omega⟩ := (hv.2 ⟨0, by omega⟩ h01).2
  have hlo01 : ((b : ℝ) - 1) * v ⟨0, by omega⟩ ≤ v ⟨1, by omega⟩ := (hv.2 ⟨0, by omega⟩ h01).1
  have hv0_le : v ⟨0, by omega⟩ ≤ v ⟨m - 1, by omega⟩ :=
    lowerRatioCone_entry_le_last (by omega) (by omega) (ratioCone_subset_lowerRatioCone b m hv)
      ⟨0, by omega⟩
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : (j : ℕ) + 1 < m
    · rw [vecMul_mixMatrix_lt v j hjm]; exact hv.1 _
    · have hj_lt := j.isLt
      rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega), vecMul_mixMatrix_last hm]
      exact lt_of_lt_of_le (mul_pos (by linarith : (0 : ℝ) < (b : ℝ) - 1) (hv.1 ⟨m - 1, by omega⟩))
        (by linarith)
  · rw [vecMul_mixMatrix_lt v j hj]
    by_cases hj2 : (j : ℕ) + 2 < m
    · rw [vecMul_mixMatrix_lt v ⟨(j : ℕ) + 1, hj⟩ hj2]
      exact hv.2 ⟨(j : ℕ) + 1, hj⟩ hj2
    · rw [show (⟨(j : ℕ) + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        vecMul_mixMatrix_last hm]
      constructor <;> linarith

private lemma sum_vecMul_pow_bounds_of_cone_eigenvector {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} {S : Set (Fin m → ℝ)}
    (hS : ∀ w ∈ S, M.vecMul w ∈ S) {y : Fin m → ℝ} {r a₁ a₂ : ℝ}
    (hr : 0 ≤ r) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hMy : M *ᵥ y = r • y)
    (hdot : ∀ w ∈ S, a₁ * (∑ i : Fin m, w i) ≤ w ⬝ᵥ y ∧ w ⬝ᵥ y ≤ a₂ * (∑ i : Fin m, w i))
    {v : Fin m → ℝ} (hv : v ∈ S) (n : ℕ) :
    (a₁ / a₂) * (∑ i : Fin m, v i) * r ^ n ≤ ∑ i : Fin m, (v ᵥ* M ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* M ^ n) i ≤ (a₂ / a₁) * (∑ i : Fin m, v i) * r ^ n := by
  have hvn : v ᵥ* M ^ n ∈ S := by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul]; exact hS _ ih
  have hid : (v ᵥ* M ^ n) ⬝ᵥ y = r ^ n * (v ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_mulVec, Matrix.pow_mulVec_eq_pow_smul hMy n,
      dotProduct_smul, smul_eq_mul]
  have h1 := hdot _ hv
  have h2 := hdot _ hvn
  have hrn : 0 ≤ r ^ n := pow_nonneg hr n
  constructor
  · have hlo : a₁ * (∑ i : Fin m, v i) * r ^ n ≤ a₂ * (∑ i : Fin m, (v ᵥ* M ^ n) i) := by
      calc a₁ * (∑ i : Fin m, v i) * r ^ n
          ≤ (v ⬝ᵥ y) * r ^ n := mul_le_mul_of_nonneg_right h1.1 hrn
        _ = (v ᵥ* M ^ n) ⬝ᵥ y := by rw [hid, mul_comm]
        _ ≤ a₂ * (∑ i : Fin m, (v ᵥ* M ^ n) i) := h2.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ ha₂]
    linarith
  · have hhi : a₁ * (∑ i : Fin m, (v ᵥ* M ^ n) i) ≤ a₂ * (∑ i : Fin m, v i) * r ^ n := by
      calc a₁ * (∑ i : Fin m, (v ᵥ* M ^ n) i)
          ≤ (v ᵥ* M ^ n) ⬝ᵥ y := h2.1
        _ = r ^ n * (v ⬝ᵥ y) := hid
        _ ≤ r ^ n * (a₂ * ∑ i : Fin m, v i) := mul_le_mul_of_nonneg_left h1.2 hrn
        _ = a₂ * (∑ i : Fin m, v i) * r ^ n := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha₁]
    linarith

private noncomputable def poEigVec (b m : ℕ) : Fin m → ℝ :=
  fun i ↦ ((b : ℝ) - 1) * (∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k) /
    (poRoot b m) ^ ((i : ℕ) + 1)

private lemma poEigVec_last {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    poEigVec b m ⟨m - 1, by omega⟩ = 1 := by
  have hr_pos : 0 < poRoot b m := poRoot_pos hb hm
  have haev := poRoot_aeval hb hm
  rw [aeval_poPoly] at haev
  dsimp [poEigVec]
  rw [show m - 1 + 1 = m by omega,
    show ((b : ℝ) - 1) * ∑ k ∈ Finset.range m, (poRoot b m) ^ k = (poRoot b m) ^ m by linarith,
    div_self (pow_pos hr_pos m).ne']

private lemma mulVec_poEigVec {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    poMatrix b m *ᵥ poEigVec b m = poRoot b m • poEigVec b m := by
  have hr_pos : 0 < poRoot b m := poRoot_pos hb hm
  have hlast : poEigVec b m ⟨m - 1, by omega⟩ = 1 := poEigVec_last hb hm
  ext ⟨i, him⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [mulVec_poMatrix_zero hm, hlast]
    simp only [Pi.smul_apply, smul_eq_mul, poEigVec, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_one, mul_one]
    field_simp
  · rw [mulVec_poMatrix_succ hm _ hi0 him, hlast]
    simp only [Pi.smul_apply, smul_eq_mul, poEigVec, mul_one]
    rw [show i - 1 + 1 = i by omega, Finset.sum_range_succ, pow_succ']
    have hpow : (poRoot b m) ^ i ≠ 0 := (pow_pos hr_pos i).ne'
    field_simp

private lemma poEigVec_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) (i : Fin m) :
    (2 / 3 : ℝ) ≤ poEigVec b m i ∧ poEigVec b m i ≤ 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hr_pos : 0 < poRoot b m := poRoot_pos hb hm
  have hr_lt : poRoot b m < b := poRoot_lt hb hm
  have haev := poRoot_aeval hb hm
  rw [aeval_poPoly] at haev
  have hsum_eq : ((b : ℝ) - 1) * ∑ j ∈ Finset.range m, (poRoot b m) ^ j = (poRoot b m) ^ m := by
    linarith
  constructor
  · have hge : (poRoot b m) ^ (i : ℕ) ≤ ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _)
    have h23 : (2 / 3 : ℝ) ≤ ((b : ℝ) - 1) / poRoot b m := by
      rw [le_div_iff₀ hr_pos]; nlinarith
    have hdiv : ((b : ℝ) - 1) / poRoot b m ≤ poEigVec b m i := by
      dsimp [poEigVec]
      rw [div_le_div_iff₀ hr_pos (pow_pos hr_pos _), pow_succ']
      have := mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ (b : ℝ) - 1)
      nlinarith [pow_pos hr_pos (i : ℕ)]
    exact h23.trans hdiv
  · dsimp [poEigVec]
    rw [div_le_one (pow_pos hr_pos _)]
    have hsplit : m = (m - 1 - (i : ℕ)) + ((i : ℕ) + 1) := by omega
    have hsum_split : ∑ j ∈ Finset.range m, (poRoot b m) ^ j =
        ∑ j ∈ Finset.range (m - 1 - (i : ℕ)), (poRoot b m) ^ j +
          (poRoot b m) ^ (m - 1 - (i : ℕ)) *
            ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k := by
      conv_lhs => enter [1]; rw [hsplit]
      rw [Finset.sum_range_add]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]
    have hsub : (poRoot b m) ^ (m - 1 - (i : ℕ)) *
        ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k ≤
        ∑ j ∈ Finset.range m, (poRoot b m) ^ j := by
      rw [hsum_split]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _)
    have hm_split : (poRoot b m) ^ m =
        (poRoot b m) ^ (m - 1 - (i : ℕ)) * (poRoot b m) ^ ((i : ℕ) + 1) := by
      rw [← pow_add, ← hsplit]
    have hmul : (poRoot b m) ^ (m - 1 - (i : ℕ)) *
        (((b : ℝ) - 1) * ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k) ≤
        (poRoot b m) ^ (m - 1 - (i : ℕ)) * (poRoot b m) ^ ((i : ℕ) + 1) := by
      calc (poRoot b m) ^ (m - 1 - (i : ℕ)) *
            (((b : ℝ) - 1) * ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k)
          = ((b : ℝ) - 1) * ((poRoot b m) ^ (m - 1 - (i : ℕ)) *
              ∑ k ∈ Finset.range ((i : ℕ) + 1), (poRoot b m) ^ k) := by ring
        _ ≤ ((b : ℝ) - 1) * ∑ j ∈ Finset.range m, (poRoot b m) ^ j :=
            mul_le_mul_of_nonneg_left hsub (by linarith)
        _ = (poRoot b m) ^ (m - 1 - (i : ℕ)) * (poRoot b m) ^ ((i : ℕ) + 1) := by
            rw [← hm_split, hsum_eq]
    exact le_of_mul_le_mul_left hmul (pow_pos hr_pos _)

/-- Uniform explicit-constant `ℓ¹` bounds for `v ᵥ* (poMatrix b m) ^ n` for any nonnegative `v`. -/
theorem sum_vecMul_poMatrix_pow_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    (2 / 3 : ℝ) * (∑ i : Fin m, v i) * (poRoot b m) ^ n ≤
        ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ≤
        (3 / 2 : ℝ) * (∑ i : Fin m, v i) * (poRoot b m) ^ n := by
  have hb1 : 1 ≤ b := by omega
  let S : Set (Fin m → ℝ) := {w | ∀ i, 0 ≤ w i}
  have hS : ∀ w ∈ S, (poMatrix b m).vecMul w ∈ S := fun w hw j ↦ by
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ smul_nonneg (hw i) (poMatrix_nonneg hb1 i j)
  have hdot : ∀ w ∈ S, (2 / 3 : ℝ) * (∑ i : Fin m, w i) ≤ w ⬝ᵥ poEigVec b m ∧
      w ⬝ᵥ poEigVec b m ≤ 1 * (∑ i : Fin m, w i) := by
    intro w hw
    rw [dotProduct, one_mul, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
    · rw [mul_comm (w i) (poEigVec b m i)]
      exact mul_le_mul_of_nonneg_right (poEigVec_bounds hb hm i).1 (hw i)
    · simpa using mul_le_mul_of_nonneg_left (poEigVec_bounds hb hm i).2 (hw i)
  simpa using sum_vecMul_pow_bounds_of_cone_eigenvector hS (poRoot_pos hb hm).le
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1) (mulVec_poEigVec hb hm) hdot hv n

private noncomputable def tdEigVec (b m : ℕ) : Fin m → ℝ :=
  fun i ↦ if (i : ℕ) + 1 = m then 1 else -((tdRoot b m) ^ ((i : ℕ) + 1))⁻¹

private lemma mulVec_tdEigVec {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    tdMatrix b m *ᵥ tdEigVec b m = tdRoot b m • tdEigVec b m := by
  have hr_pos : 0 < tdRoot b m := tdRoot_pos hb hm
  have haev := tdRoot_aeval hb hm
  rw [aeval_tdPoly] at haev
  have hlast : tdEigVec b m ⟨m - 1, by omega⟩ = 1 := by
    simp [tdEigVec, show m - 1 + 1 = m by omega]
  ext ⟨i, him⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [mulVec_tdMatrix_zero hm, hlast]
    simp only [Pi.smul_apply, smul_eq_mul, tdEigVec, zero_add, show ¬ (1 = m) by omega,
      ↓reduceIte, pow_one]
    have hr_ne : tdRoot b m ≠ 0 := hr_pos.ne'
    field_simp
  · rw [mulVec_tdMatrix_succ hm _ hi0 him, hlast]
    by_cases him1 : i + 1 = m
    · have hpow_ne : (tdRoot b m) ^ (m - 1) ≠ 0 := (pow_pos hr_pos _).ne'
      simp only [Pi.smul_apply, smul_eq_mul, tdEigVec, him1, ↓reduceIte,
        show i - 1 + 1 = m - 1 by omega, show m - 1 ≠ m by omega, mul_one]
      have hrm : (tdRoot b m) ^ (m - 1) * tdRoot b m = (b : ℝ) * (tdRoot b m) ^ (m - 1) - 1 := by
        have hpow_m : (tdRoot b m) ^ (m - 1) * tdRoot b m = (tdRoot b m) ^ m := by
          rw [← pow_succ]; congr 1; omega
        linarith
      field_simp; linarith
    · simp only [Pi.smul_apply, smul_eq_mul, tdEigVec, him1, ↓reduceIte,
        show i - 1 + 1 = i by omega, him.ne, zero_mul, add_zero]
      have hpow_ne : (tdRoot b m) ^ (i + 1) ≠ 0 := (pow_pos hr_pos _).ne'
      rw [pow_succ']; field_simp

private lemma tdEigVec_dotProduct_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {w : Fin m → ℝ} (hw : w ∈ lowerRatioCone b m) :
    (1 / 4 : ℝ) * (∑ i : Fin m, w i) ≤ w ⬝ᵥ tdEigVec b m ∧
      w ⬝ᵥ tdEigVec b m ≤ 1 * (∑ i : Fin m, w i) := by
  have hr_pos : 0 < tdRoot b m := tdRoot_pos hb hm
  have hr_gt2 : (2 : ℝ) ≤ tdRoot b m := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith [sub_one_lt_tdRoot hb hm]
  have hsum_w := lowerRatioCone_sum_bounds hb (by omega) hw
  have hlast : w ⟨m - 1, by omega⟩ * tdEigVec b m ⟨m - 1, by omega⟩ = w ⟨m - 1, by omega⟩ := by
    simp [tdEigVec, show m - 1 + 1 = m by omega]
  have hupper : w ⬝ᵥ tdEigVec b m ≤ w ⟨m - 1, by omega⟩ := by
    rw [dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)), hlast]
    have hrest : ∑ i ∈ Finset.univ.erase ⟨m - 1, by omega⟩, w i * tdEigVec b m i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hne : (i : ℕ) + 1 ≠ m := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by dsimp; omega))
      simp only [tdEigVec, hne, ↓reduceIte]
      exact mul_nonpos_of_nonneg_of_nonpos (hw.1 i).le
        (neg_nonpos.mpr (inv_nonneg.mpr (pow_nonneg hr_pos.le _)))
    linarith
  have hlower : (1 / 2 : ℝ) * w ⟨m - 1, by omega⟩ ≤ w ⬝ᵥ tdEigVec b m := by
    rw [dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)), hlast]
    have hterm : ∀ i ∈ Finset.univ.erase ⟨m - 1, by omega⟩,
        -w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m ≤ w i * tdEigVec b m i := by
      intro i hi
      have hne : (i : ℕ) + 1 ≠ m := fun h ↦
        (Finset.mem_erase.mp hi).1 (Fin.ext (by dsimp; omega))
      simp only [tdEigVec, hne, ↓reduceIte, mul_neg]
      rw [neg_div, neg_le_neg_iff]
      have hle_last := lowerRatioCone_le_last (by omega) (by omega) hw i
      have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
      have hw2 : (2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i ≤ w ⟨m - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) (hw.1 i).le).trans hle_last
      have hr2 : (2 : ℝ) ^ ((i : ℕ) + 1) ≤ (tdRoot b m) ^ ((i : ℕ) + 1) :=
        pow_le_pow_left₀ (by norm_num) hr_gt2 _
      rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - (i : ℕ)) * (2 : ℝ) ^ ((i : ℕ) + 1) by
        rw [← pow_add, show m - 1 - (i : ℕ) + ((i : ℕ) + 1) = m by omega]]
      calc w i * ((tdRoot b m) ^ ((i : ℕ) + 1))⁻¹
          ≤ w i * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hr2) (hw.1 i).le
        _ = ((2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i) *
              (((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹) := by field_simp
        _ ≤ w ⟨m - 1, by omega⟩ *
              (((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_right hw2 (by positivity)
        _ = w ⟨m - 1, by omega⟩ / ((2 : ℝ) ^ (m - 1 - (i : ℕ)) * (2 : ℝ) ^ ((i : ℕ) + 1)) := by
            rw [div_eq_mul_inv, mul_inv]
    have hsum_neg : -(1 / 2 : ℝ) * w ⟨m - 1, by omega⟩ ≤
        ∑ i ∈ Finset.univ.erase ⟨m - 1, by omega⟩, w i * tdEigVec b m i := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have hpow_le : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m - 1)).le
      have hdiv_le : ((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 / 2 := by
        rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 by
          conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hcmp : -(1 / 2 : ℝ) * w ⟨m - 1, by omega⟩ ≤
          ((m - 1 : ℕ) : ℝ) * (-w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m) := by
        have hwpos : 0 ≤ w ⟨m - 1, by omega⟩ := (hw.1 _).le
        linarith [mul_le_mul_of_nonneg_right hdiv_le hwpos,
          show (((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) * w ⟨m - 1, by omega⟩ =
            -((m - 1 : ℕ) : ℝ) * (-w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m) by ring]
      exact hcmp.trans h1
    linarith
  exact ⟨by linarith [hsum_w.2], by linarith [hsum_w.1]⟩

/-- Uniform explicit-constant `ℓ¹` bounds for `v ᵥ* (tdMatrix b m) ^ n`
across `lowerRatioCone b m`. -/
theorem sum_vecMul_tdMatrix_pow_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ lowerRatioCone b m) (n : ℕ) :
    (1 / 4 : ℝ) * (∑ i : Fin m, v i) * (tdRoot b m) ^ n ≤
        ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ≤
        4 * (∑ i : Fin m, v i) * (tdRoot b m) ^ n := by
  have hres := sum_vecMul_pow_bounds_of_cone_eigenvector
    (fun w hw ↦ vecMul_tdMatrix_mem_lowerRatioCone hb hm hw)
    (tdRoot_pos hb hm).le (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1)
    (mulVec_tdEigVec hb hm) (fun w hw ↦ tdEigVec_dotProduct_bounds hb hm hw) hv n
  norm_num at hres
  exact hres

/-- For `3 ≤ b` and `2 ≤ m`, there exists `C > 1` giving uniform two-sided exponential `ℓ¹` bounds
across `v ∈ simplexCone b m` and `n : ℕ` for both `(poMatrix b m) ^ n` and `(tdMatrix b m) ^ n`. -/
theorem exists_bound_simplexCone_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ C : ℝ, 1 < C ∧ ∀ v ∈ simplexCone b m, ∀ n : ℕ,
      C⁻¹ * (poRoot b m) ^ n ≤ ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (poMatrix b m) ^ n) i ≤ C * (poRoot b m) ^ n ∧
      C⁻¹ * (tdRoot b m) ^ n ≤ ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (tdMatrix b m) ^ n) i ≤ C * (tdRoot b m) ^ n := by
  refine ⟨4, by norm_num, fun v hv n ↦ ?_⟩
  have hpo := sum_vecMul_poMatrix_pow_bounds hb hm hv.1 n
  have htd := sum_vecMul_tdMatrix_pow_bounds hb hm
    (simplexCone_subset_lowerRatioCone (by omega) (by omega) hv) n
  simp only [hv.2.1, mul_one] at hpo htd
  have hpo_pos : 0 ≤ (poRoot b m) ^ n := pow_nonneg (poRoot_pos hb hm).le n
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ)⁻¹ ≤ 2 / 3) hpo_pos).trans hpo.1,
    hpo.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ≤ 4) hpo_pos),
    by simpa [one_div] using htd.1, htd.2⟩

private noncomputable def mixEigVec (b m : ℕ) : Fin m → ℝ :=
  fun i ↦
    if (i : ℕ) = 0 then ((b : ℝ) - 1) / mixRoot b m
    else if (i : ℕ) + 1 = m then 1
    else ((b : ℝ) - 1 - mixRoot b m) / (mixRoot b m) ^ ((i : ℕ) + 1)

private lemma mulVec_mixEigVec {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    mixMatrix b m *ᵥ mixEigVec b m = mixRoot b m • mixEigVec b m := by
  have hm2 : 2 ≤ m := by omega
  have hr_pos : 0 < mixRoot b m := mixRoot_pos hb hm
  have hr_ne : mixRoot b m ≠ 0 := hr_pos.ne'
  have haev := mixRoot_aeval hb hm
  rw [aeval_mixPoly] at haev
  have hlast : mixEigVec b m ⟨m - 1, by omega⟩ = 1 := by
    simp [mixEigVec, show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega]
  ext ⟨i, him⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [mulVec_mixMatrix_zero hm2, hlast]
    simp only [Pi.smul_apply, smul_eq_mul, mixEigVec, ↓reduceIte, mul_one]
    field_simp
  · rw [mulVec_mixMatrix_succ hm2 _ hi0 him, hlast]
    by_cases hi1 : i = 1
    · subst hi1
      simp only [Pi.smul_apply, smul_eq_mul, mixEigVec, show (1 : ℕ) ≠ 0 by omega,
        show 1 + 1 ≠ m by omega, ↓reduceIte, show (1 : ℕ) - 1 = 0 by omega, mul_one]
      rw [pow_two]; field_simp; ring
    · by_cases him1 : i + 1 = m
      · simp only [Pi.smul_apply, smul_eq_mul, mixEigVec, hi0.ne', hi1, him1, ↓reduceIte,
          show ¬ (i - 1 = 0) by omega, show i - 1 + 1 = m - 1 by omega,
          show m - 1 ≠ m by omega, mul_one]
        have hpow_ne : (mixRoot b m) ^ (m - 1) ≠ 0 := (pow_pos hr_pos _).ne'
        have hrm : (mixRoot b m) ^ (m - 1) * mixRoot b m =
            (b : ℝ) * (mixRoot b m) ^ (m - 1) - mixRoot b m + ((b : ℝ) - 1) := by
          have hpow_m : (mixRoot b m) ^ (m - 1) * mixRoot b m = (mixRoot b m) ^ m := by
            rw [← pow_succ]; congr 1; omega
          linarith
        field_simp; linarith
      · simp only [Pi.smul_apply, smul_eq_mul, mixEigVec, hi0.ne', hi1, him1, ↓reduceIte,
          show ¬ (i - 1 = 0) by omega, show i - 1 + 1 = i by omega, him.ne, zero_mul, add_zero]
        have hpow_ne : (mixRoot b m) ^ (i + 1) ≠ 0 := (pow_pos hr_pos _).ne'
        rw [pow_succ']; field_simp

private lemma mixEigVec_dotProduct_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m)
    {w : Fin m → ℝ} (hw : w ∈ ratioCone b m) :
    (3 / 8 : ℝ) * (∑ i : Fin m, w i) ≤ w ⬝ᵥ mixEigVec b m ∧
      w ⬝ᵥ mixEigVec b m ≤ (3 / 2 : ℝ) * (∑ i : Fin m, w i) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hr_pos : 0 < mixRoot b m := mixRoot_pos hb hm
  have hr_lo : (b : ℝ) - 1 < mixRoot b m := sub_one_lt_mixRoot hb hm
  have hr_hi : mixRoot b m < b := mixRoot_lt hb hm
  have hr_gt2 : (2 : ℝ) ≤ mixRoot b m := by linarith
  have hw_low : w ∈ lowerRatioCone b m := ratioCone_subset_lowerRatioCone b m hw
  have hsum_w := lowerRatioCone_sum_bounds hb (by omega) hw_low
  have h0m : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hlast : w ⟨m - 1, by omega⟩ * mixEigVec b m ⟨m - 1, by omega⟩ = w ⟨m - 1, by omega⟩ := by
    simp [mixEigVec, show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega]
  have hzero : w ⟨0, by omega⟩ * mixEigVec b m ⟨0, by omega⟩ =
      w ⟨0, by omega⟩ * (((b : ℝ) - 1) / mixRoot b m) := by simp [mixEigVec]
  let E : Finset (Fin m) := (Finset.univ.erase ⟨m - 1, by omega⟩).erase ⟨0, by omega⟩
  have hsplit : w ⬝ᵥ mixEigVec b m =
      w ⟨m - 1, by omega⟩ + w ⟨0, by omega⟩ * (((b : ℝ) - 1) / mixRoot b m) +
        ∑ i ∈ E, w i * mixEigVec b m i := by
    rw [dotProduct,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
    have hmem0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨m - 1, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h0m, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem0, hlast, hzero]; ring
  have hupper : w ⬝ᵥ mixEigVec b m ≤ (3 / 2 : ℝ) * w ⟨m - 1, by omega⟩ := by
    rw [hsplit]
    have h0_le : w ⟨0, by omega⟩ * (((b : ℝ) - 1) / mixRoot b m) ≤
        (1 / 4 : ℝ) * w ⟨m - 1, by omega⟩ := by
      have h0_last := lowerRatioCone_le_last (by omega) (by omega) hw_low ⟨0, by omega⟩
      have h4 : (4 : ℝ) ≤ ((b : ℝ) - 1) ^ (m - 1) := by
        have : (2 : ℝ) ^ 2 ≤ ((b : ℝ) - 1) ^ (m - 1) :=
          le_trans (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ m - 1))
            (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        linarith
      have hw0_le : w ⟨0, by omega⟩ ≤ (1 / 4 : ℝ) * w ⟨m - 1, by omega⟩ := by
        have hmul4 : 4 * w ⟨0, by omega⟩ ≤ w ⟨m - 1, by omega⟩ :=
          (mul_le_mul_of_nonneg_right h4 (hw.1 _).le).trans (by simpa using h0_last)
        linarith
      exact (mul_le_mul_of_nonneg_left ((div_le_one hr_pos).mpr hr_lo.le) (hw.1 _).le).trans
        (by simpa using hw0_le)
    have hE_nonpos : ∑ i ∈ E, w i * mixEigVec b m i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have him1 : (i : ℕ) + 1 ≠ m := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext (by dsimp; omega))
      simp only [mixEigVec, hi0, him1, ↓reduceIte]
      exact mul_nonpos_of_nonneg_of_nonpos (hw.1 i).le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hr_pos.le _))
    linarith
  have hlower : (3 / 4 : ℝ) * w ⟨m - 1, by omega⟩ ≤ w ⬝ᵥ mixEigVec b m := by
    rw [hsplit]
    have h0_pos : 0 ≤ w ⟨0, by omega⟩ * (((b : ℝ) - 1) / mixRoot b m) :=
      mul_nonneg (hw.1 _).le (div_nonneg (by linarith) hr_pos.le)
    have hterm : ∀ i ∈ E, -w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m ≤ w i * mixEigVec b m i := by
      intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have him1 : (i : ℕ) + 1 ≠ m := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext (by dsimp; omega))
      simp only [mixEigVec, hi0, him1, ↓reduceIte]
      have hinv_le : -((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ ≤
          ((b : ℝ) - 1 - mixRoot b m) / (mixRoot b m) ^ ((i : ℕ) + 1) := by
        rw [le_div_iff₀ (pow_pos hr_pos _)]
        have hr2 : (2 : ℝ) ^ ((i : ℕ) + 1) ≤ (mixRoot b m) ^ ((i : ℕ) + 1) :=
          pow_le_pow_left₀ (by norm_num) hr_gt2 _
        have := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹)
        have hcan : ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ * (2 : ℝ) ^ ((i : ℕ) + 1) = 1 := by field_simp
        linarith
      have h1 : -w i * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ ≤ w i *
          (((b : ℝ) - 1 - mixRoot b m) / (mixRoot b m) ^ ((i : ℕ) + 1)) := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_left hinv_le (hw.1 i).le
      have hle_last := lowerRatioCone_le_last (by omega) (by omega) hw_low i
      have hw2 : (2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i ≤ w ⟨m - 1, by omega⟩ :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) (hw.1 i).le).trans hle_last
      have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - (i : ℕ)) * (2 : ℝ) ^ ((i : ℕ) + 1) := by
        rw [← pow_add, show m - 1 - (i : ℕ) + ((i : ℕ) + 1) = m by omega]
      have h2 : -w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m ≤ -w i * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹ := by
        rw [neg_div, neg_mul, neg_le_neg_iff, h2m, div_eq_mul_inv, mul_inv]
        calc w i * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹
            = ((2 : ℝ) ^ (m - 1 - (i : ℕ)) * w i) *
                (((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹) := by field_simp
          _ ≤ w ⟨m - 1, by omega⟩ *
                (((2 : ℝ) ^ (m - 1 - (i : ℕ)))⁻¹ * ((2 : ℝ) ^ ((i : ℕ) + 1))⁻¹) :=
              mul_le_mul_of_nonneg_right hw2 (by positivity)
      exact h2.trans h1
    have hcard : E.card = m - 2 := by
      have hmem0 : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨m - 1, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h0m, Finset.mem_univ _⟩
      dsimp [E]
      rw [Finset.card_erase_of_mem hmem0, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_neg : -(1 / 4 : ℝ) * w ⟨m - 1, by omega⟩ ≤ ∑ i ∈ E, w i * mixEigVec b m i := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      have hpow_le : ((m - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 2) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m - 2)).le
      have hdiv_le : ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 / 4 := by
        rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2) * 4 by
          conv_lhs => rw [show m = m - 2 + 2 by omega, pow_add]; norm_num]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hcmp : -(1 / 4 : ℝ) * w ⟨m - 1, by omega⟩ ≤
          ((m - 2 : ℕ) : ℝ) * (-w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m) := by
        have hwpos : 0 ≤ w ⟨m - 1, by omega⟩ := (hw.1 _).le
        linarith [mul_le_mul_of_nonneg_right hdiv_le hwpos,
          show (((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) * w ⟨m - 1, by omega⟩ =
            -((m - 2 : ℕ) : ℝ) * (-w ⟨m - 1, by omega⟩ / (2 : ℝ) ^ m) by ring]
      exact hcmp.trans h1
    linarith
  exact ⟨by linarith [hsum_w.2], by linarith [hsum_w.1]⟩

/-- Uniform explicit-constant `ℓ¹` bounds for `v ᵥ* (mixMatrix b m) ^ n` across `ratioCone b m`. -/
theorem sum_vecMul_mixMatrix_pow_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m)
    {v : Fin m → ℝ} (hv : v ∈ ratioCone b m) (n : ℕ) :
    (1 / 4 : ℝ) * (∑ i : Fin m, v i) * (mixRoot b m) ^ n ≤
        ∑ i : Fin m, (v ᵥ* (mixMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (mixMatrix b m) ^ n) i ≤
        4 * (∑ i : Fin m, v i) * (mixRoot b m) ^ n := by
  have hres := sum_vecMul_pow_bounds_of_cone_eigenvector
    (fun w hw ↦ vecMul_mixMatrix_mem_ratioCone hb hm hw)
    (mixRoot_pos hb hm).le (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (0 : ℝ) < 3 / 2)
    (mulVec_mixEigVec hb hm) (fun w hw ↦ mixEigVec_dotProduct_bounds hb hm hw) hv n
  norm_num at hres
  exact hres

/-- For `3 ≤ b` and `3 ≤ m`, there exists `C > 1` giving uniform two-sided exponential `ℓ¹` bounds
across `v ∈ simplexCone b m` and `n : ℕ` for `(mixMatrix b m) ^ n`. -/
theorem exists_bound_mixMatrix_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    ∃ C : ℝ, 1 < C ∧ ∀ v ∈ simplexCone b m, ∀ n : ℕ,
      C⁻¹ * (mixRoot b m) ^ n ≤ ∑ i : Fin m, (v ᵥ* (mixMatrix b m) ^ n) i ∧
      ∑ i : Fin m, (v ᵥ* (mixMatrix b m) ^ n) i ≤ C * (mixRoot b m) ^ n := by
  refine ⟨4, by norm_num, fun v hv n ↦ ?_⟩
  have hmix := sum_vecMul_mixMatrix_pow_bounds hb hm
    (simplexCone_subset_ratioCone (by omega) (by omega) hv) n
  rw [hv.2.1, mul_one] at hmix
  simpa [one_div] using hmix

end MatrixCones

end MovingHole
