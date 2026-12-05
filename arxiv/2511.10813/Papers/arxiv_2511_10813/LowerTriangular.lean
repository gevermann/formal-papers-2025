module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unimodular Lower-Triangular Reduction for Integer Matrices

Constructs unimodular right-multipliers reducing integer matrices to lower-triangular top minors,
together with two-column Bezout row reduction to `(gcd, 0)`.

## Main declarations

* `exists_unimodular_lowerTriangular`: for $r \le m$, there exists a unimodular matrix $U$ such
  that the top $r \times r$ minor of $M U$ is lower-triangular (`Section 2`, line 243).
* `exists_unimodular_row_gcd`: for any $m \times 2$ integer matrix $M$ ($m \ge 1$), there exists
  a unimodular $2 \times 2$ matrix $U$ making row $0$ of $M U$ equal to $(\gcd(M_{00}, M_{01}), 0)$.

## Source correspondence

* Section 2 (`arXiv:2511.10813`, line 243): `exists_unimodular_lowerTriangular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix

private def liftLastUnimodular {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j ↦
    if hi : i.1 < r then
      if hj : j.1 < r then U ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

private theorem liftLastUnimodular_mul {r : ℕ} (U V : Matrix (Fin r) (Fin r) ℤ) :
    liftLastUnimodular U * liftLastUnimodular V = liftLastUnimodular (U * V) := by
  ext i j
  simp only [liftLastUnimodular, Matrix.mul_apply, Matrix.of_apply]
  by_cases hi : i.1 < r
  · by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last r).1 < r := by simp
      have hne : Fin.last r ≠ j := fun h ↦ by subst h; exact hlast hj
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hlast, hne, ↓reduceIte,
        mul_zero, add_zero]
    · simp only [hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.1 < r <;> simp [hk]
  · have hi_eq : i = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
    subst hi_eq
    have hlast : ¬ (Fin.last r).1 < r := by simp
    simp only [hlast, ↓reduceDIte]
    rw [Finset.sum_eq_single (Fin.last r)]
    · by_cases hj : j.1 < r
      · have hne : Fin.last r ≠ j := fun h ↦ by subst h; exact hlast hj
        simp [hne]
      · have hj_eq : j = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)
        subst hj_eq
        simp
    · intro k _ hk
      have hk_lt : k.1 < r := by
        have hk' : k.1 ≠ r := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
        have := k.isLt
        omega
      simp [hk.symm, hk_lt]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private theorem isUnimodular_liftLastUnimodular {r : ℕ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsUnimodular U) :
    IsUnimodular (liftLastUnimodular U) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  have h1 : liftLastUnimodular (1 : Matrix (Fin r) (Fin r) ℤ) = 1 := by
    ext i j
    simp only [liftLastUnimodular, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
    · simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq, Fin.val_inj]
    · have hij : i ≠ j := fun h ↦ by subst h; contradiction
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun h ↦ by subst h; contradiction
      simp [hi, hij]
    · simp [hi]
  have hdet : (liftLastUnimodular U).det * (liftLastUnimodular V).det = 1 := by
    rw [← Matrix.det_mul, liftLastUnimodular_mul, hUV, h1, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

private def liftFirstUnimodular {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp]
private theorem liftFirstUnimodular_zero_zero {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) :
    liftFirstUnimodular U 0 0 = 1 := rfl

@[simp]
private theorem liftFirstUnimodular_zero_succ {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    liftFirstUnimodular U 0 j.succ = 0 := rfl

@[simp]
private theorem liftFirstUnimodular_succ_zero {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    liftFirstUnimodular U i.succ 0 = 0 := rfl

@[simp]
private theorem liftFirstUnimodular_succ_succ {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ)
    (i j : Fin r) :
    liftFirstUnimodular U i.succ j.succ = U i j := rfl

private theorem liftFirstUnimodular_mul {r : ℕ} (U V : Matrix (Fin r) (Fin r) ℤ) :
    liftFirstUnimodular U * liftFirstUnimodular V = liftFirstUnimodular (U * V) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private theorem isUnimodular_liftFirstUnimodular {r : ℕ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsUnimodular U) :
    IsUnimodular (liftFirstUnimodular U) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  have h1 : liftFirstUnimodular (1 : Matrix (Fin r) (Fin r) ℤ) = 1 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  have hdet : (liftFirstUnimodular U).det * (liftFirstUnimodular V).det = 1 := by
    rw [← Matrix.det_mul, liftFirstUnimodular_mul, hUV, h1, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

private def twoCornerMatrix (r : ℕ) (a b c d : ℤ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a
    else if i = 0 ∧ j = Fin.last (r + 1) then b
    else if i = Fin.last (r + 1) ∧ j = 0 then c
    else if i = Fin.last (r + 1) ∧ j = Fin.last (r + 1) then d
    else if i = j ∧ i ≠ 0 ∧ i ≠ Fin.last (r + 1) then 1
    else 0

private theorem twoCornerMatrix_mul (r : ℕ) (a b c d a' b' c' d' : ℤ) :
    twoCornerMatrix r a b c d * twoCornerMatrix r a' b' c' d' =
      twoCornerMatrix r (a * a' + b * c') (a * b' + b * d')
        (c * a' + d * c') (c * b' + d * d') := by
  have h0last : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := Fin.ne_of_val_ne (by simp)
  ext i j
  simp only [twoCornerMatrix, Matrix.mul_apply, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 2)))]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · by_cases hj0 : j = 0
      · subst hj0; simp [h0last]
      · by_cases hjlast : j = Fin.last (r + 1)
        · subst hjlast; simp
        · simp [hj0, hjlast, h0last]
    · intro k hk hklast
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [hk0, hklast, h0last]
    · intro hmem
      exact False.elim (hmem (Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩))
  · by_cases hilast : i = Fin.last (r + 1)
    · subst hilast
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 2)))]
      rw [Finset.sum_eq_single (Fin.last (r + 1))]
      · by_cases hj0 : j = 0
        · subst hj0; simp [h0last, h0last.symm]
        · by_cases hjlast : j = Fin.last (r + 1)
          · subst hjlast; simp [h0last, h0last.symm]
          · simp [hj0, hjlast, h0last, h0last.symm]
      · intro k hk hklast
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [hk0, hklast, h0last.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩))
    · rw [Finset.sum_eq_single i]
      · by_cases hj0 : j = 0
        · subst hj0; simp [hi0, hilast]
        · by_cases hjlast : j = Fin.last (r + 1)
          · subst hjlast; simp [hi0, hilast]
          · by_cases hij : i = j
            · subst hij; simp [hi0, hilast]
            · simp [hi0, hilast, hj0, hjlast, hij]
      · intro k _ hki
        have hik : i ≠ k := hki.symm
        by_cases hk0 : k = 0 <;> by_cases hklast : k = Fin.last (r + 1) <;>
          simp [hi0, hilast, hik, hk0, hklast]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

private theorem isUnimodular_twoCornerMatrix {r : ℕ} {a b c d : ℤ}
    (hdet : a * d - b * c = 1) :
    IsUnimodular (twoCornerMatrix r a b c d) := by
  have h0last : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := Fin.ne_of_val_ne (by simp)
  have h1 : twoCornerMatrix r 1 0 0 1 = 1 := by
    ext i j
    simp only [twoCornerMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0 <;> by_cases hl : i = Fin.last (r + 1) <;> simp [h0, hl]
    · by_cases hi0 : i = 0
      · subst hi0; by_cases hj0 : j = 0 <;> by_cases hjl : j = Fin.last (r + 1) <;>
          simp [hij, hj0, hjl, h0last]
      · by_cases hil : i = Fin.last (r + 1)
        · subst hil; by_cases hj0 : j = 0 <;> by_cases hjl : j = Fin.last (r + 1) <;>
            simp [hij, hj0, hjl, h0last.symm]
        · simp [hij, hi0, hil]
  have hmul : twoCornerMatrix r a b c d * twoCornerMatrix r d (-b) (-c) a = 1 := by
    rw [twoCornerMatrix_mul]
    have ha : a * d + b * -c = 1 := by linarith
    have hb : a * -b + b * a = 0 := by ring
    have hc : c * d + d * -c = 0 := by ring
    have hd : c * -b + d * a = 1 := by linarith
    rw [ha, hb, hc, hd, h1]
  have hd : (twoCornerMatrix r a b c d).det * (twoCornerMatrix r d (-b) (-c) a).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩

private theorem exists_unimodular_firstRow_zero :
    ∀ {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin (r + 1)) ℤ),
      ∃ U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        IsUnimodular U ∧ ∀ j : Fin (r + 1), 0 < j.1 → (M * U) 0 j = 0
  | _, 0, _ => ⟨1, isUnimodular_one 1, fun j hj ↦ by omega⟩
  | m, r + 1, M => by
    let M' : Matrix (Fin (m + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun i j ↦ M i j.castSucc
    obtain ⟨U₁, hU₁, hzero₁⟩ := exists_unimodular_firstRow_zero M'
    let W₁ := liftLastUnimodular U₁
    have hW₁ : IsUnimodular W₁ := isUnimodular_liftLastUnimodular hU₁
    have hMW₁ : ∀ j : Fin (r + 2), 0 < j.1 → j ≠ Fin.last (r + 1) → (M * W₁) 0 j = 0 := by
      intro j hj0 hjlast
      have hj_lt : j.1 < r + 1 := by
        have := j.isLt
        have : j.1 ≠ r + 1 := fun h ↦ hjlast (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      have hcol : (M * W₁) 0 j = (M' * U₁) 0 ⟨j.1, hj_lt⟩ := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hlast : ¬ (Fin.last (r + 1)).1 < r + 1 := by simp
        have hne_last : Fin.last (r + 1) ≠ j := hjlast.symm
        simp only [W₁, liftLastUnimodular, Matrix.of_apply, hlast, ↓reduceDIte,
          hne_last, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [M', k.isLt, hj_lt]
      rw [hcol]
      exact hzero₁ ⟨j.1, hj_lt⟩ hj0
    set x : ℤ := (M * W₁) 0 0
    set y : ℤ := (M * W₁) 0 (Fin.last (r + 1))
    by_cases hy : y = 0
    · refine ⟨W₁, hW₁, fun j hj0 ↦ ?_⟩
      by_cases hjlast : j = Fin.last (r + 1)
      · subst hjlast; exact hy
      · exact hMW₁ j hj0 hjlast
    · let g : ℤ := (Int.gcd x y : ℤ)
      have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right x hy)
      have hg_ne : g ≠ 0 := ne_of_gt hg_pos
      have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
      have hgx : g ∣ x := Int.gcd_dvd_left x y
      have hgy : g ∣ y := Int.gcd_dvd_right x y
      set x' : ℤ := x / g
      set y' : ℤ := y / g
      have hx_eq : x' * g = x := Int.ediv_mul_cancel hgx
      have hy_eq : y' * g = y := Int.ediv_mul_cancel hgy
      have hdet : Int.gcdA x y * x' - (-y') * Int.gcdB x y = 1 := by
        apply mul_right_cancel₀ hg_ne
        calc
          (Int.gcdA x y * x' - (-y') * Int.gcdB x y) * g
              = (x' * g) * Int.gcdA x y + (y' * g) * Int.gcdB x y := by ring
          _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [hx_eq, hy_eq]
          _ = g := hbez.symm
          _ = 1 * g := (one_mul g).symm
      let W₂ := twoCornerMatrix r (Int.gcdA x y) (-y') (Int.gcdB x y) x'
      have hW₂ : IsUnimodular W₂ := isUnimodular_twoCornerMatrix hdet
      have h0last : (0 : Fin (r + 2)) ≠ Fin.last (r + 1) := Fin.ne_of_val_ne (by simp)
      refine ⟨W₁ * W₂, hW₁.mul hW₂, fun j hj0 ↦ ?_⟩
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      by_cases hjlast : j = Fin.last (r + 1)
      · subst hjlast
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 2)))]
        rw [Finset.sum_eq_single (Fin.last (r + 1))]
        · simp only [W₂, twoCornerMatrix, Matrix.of_apply, h0last.symm, ↓reduceIte,
            and_self, and_false]
          change x * -y' + y * x' = 0
          calc
            x * -y' + y * x' = (x' * g) * -y' + (y' * g) * x' := by rw [hx_eq, hy_eq]
            _ = 0 := by ring
        · intro k hk hklast
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [W₂, twoCornerMatrix, hk0, hklast]
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩))
      · have hj0' : j ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt hj0)
        rw [Finset.sum_eq_single j]
        · rw [hMW₁ j hj0 hjlast, zero_mul]
        · intro k _ hkj
          by_cases hk0 : k = 0
          · subst hk0; simp [W₂, twoCornerMatrix, hj0', hjlast]
          · by_cases hklast : k = Fin.last (r + 1)
            · subst hklast; simp [W₂, twoCornerMatrix, hj0', hjlast]
            · simp [W₂, twoCornerMatrix, hk0, hklast, hkj]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))

/-- For any $m \times r$ integer matrix $M$ with $r \le m$, there exists a unimodular matrix $U$
such that the top $r \times r$ minor of $M U$ is lower-triangular. -/
theorem exists_unimodular_lowerTriangular :
    ∀ {m r : ℕ} (_ : r ≤ m) (M : Matrix (Fin m) (Fin r) ℤ),
      ∃ U : Matrix (Fin r) (Fin r) ℤ,
        IsUnimodular U ∧ ∀ (i : Fin m) (j : Fin r), i.1 < j.1 → (M * U) i j = 0
  | _, 0, _, _ => ⟨1, isUnimodular_one 0, fun _ j _ ↦ Fin.elim0 j⟩
  | 0, r + 1, hrm, _ => by omega
  | m + 1, r + 1, hrm, M => by
    obtain ⟨U₁, hU₁, hrow0⟩ := exists_unimodular_firstRow_zero M
    let M' : Matrix (Fin m) (Fin r) ℤ :=
      Matrix.of fun i j ↦ (M * U₁) i.succ j.succ
    obtain ⟨U₂, hU₂, hlt₂⟩ := exists_unimodular_lowerTriangular (Nat.le_of_succ_le_succ hrm) M'
    let W₂ := liftFirstUnimodular U₂
    have hW₂ : IsUnimodular W₂ := isUnimodular_liftFirstUnimodular hU₂
    refine ⟨U₁ * W₂, hU₁.mul hW₂, fun i j hij ↦ ?_⟩
    rw [← Matrix.mul_assoc]
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero _ hij)
    | succ j' =>
      cases i using Fin.cases with
      | zero =>
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [W₂, liftFirstUnimodular_zero_succ, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hrow0 k.succ (Nat.succ_pos _), zero_mul]
      | succ i' =>
        have hij' : i'.1 < j'.1 := Nat.lt_of_succ_lt_succ hij
        have hentry : ((M * U₁) * W₂) i'.succ j'.succ = (M' * U₂) i' j' := by
          rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
          simp [W₂, M']
        rw [hentry]
        exact hlt₂ i' j' hij'

/-- For any $m \times 2$ integer matrix $M$ ($m \ge 1$), there exists a unimodular $2 \times 2$
matrix $U$ reducing row $0$ of $M U$ to $(\gcd(M_{00}, M_{01}), 0)$. -/
theorem exists_unimodular_row_gcd {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin 2) ℤ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnimodular U ∧ (M * U) 0 0 = (Int.gcd (M 0 0) (M 0 1) : ℤ) ∧ (M * U) 0 1 = 0 := by
  set x : ℤ := M 0 0
  set y : ℤ := M 0 1
  by_cases hxy : x = 0 ∧ y = 0
  · refine ⟨1, isUnimodular_one 2, ?_, ?_⟩ <;> simp [hxy.1, hxy.2, x, y]
  · let g : ℤ := (Int.gcd x y : ℤ)
    have hg_pos : 0 < g := by
      rcases not_and_or.mp hxy with hx | hy
      · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left y hx)
      · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right x hy)
    have hg_ne : g ≠ 0 := ne_of_gt hg_pos
    have hbez : g = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
    have hx_eq : (x / g) * g = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
    have hy_eq : (y / g) * g = y := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
    let U : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![Int.gcdA x y, -(y / g)], ![Int.gcdB x y, x / g]]
    have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
      apply mul_right_cancel₀ hg_ne
      calc
        (U 0 0 * U 1 1 - U 0 1 * U 1 0) * g
            = (x / g * g) * Int.gcdA x y + (y / g * g) * Int.gcdB x y := by
              simp [U]; ring
        _ = x * Int.gcdA x y + y * Int.gcdB x y := by rw [hx_eq, hy_eq]
        _ = g := hbez.symm
        _ = 1 * g := (one_mul g).symm
    have hU : IsUnimodular U := by
      rw [isUnimodular_fin2_iff]
      exact Or.inl hdet
    refine ⟨U, hU, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact hbez.symm
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, U, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        M 0 0 * -(y / g) + M 0 1 * (x / g)
            = (x / g * g) * -(y / g) + (y / g * g) * (x / g) := by
              change x * -(y / g) + y * (x / g) = _; rw [hx_eq, hy_eq]
        _ = 0 := by ring

end Papers.arxiv_2511_10813
