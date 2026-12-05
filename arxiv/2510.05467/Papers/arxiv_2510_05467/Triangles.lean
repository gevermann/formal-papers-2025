module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons I: the structure of dyadic triangles", arXiv:2510.05467v1,
   https://arxiv.org/abs/2510.05467v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05467.Rigidity

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointed Dyadic Triangles, Right Triangles, and Classification

This module formalizes Section 3 (`S:Triangles`) of *Geometry of dyadic polygons I: the structure
of dyadic triangles* (`arXiv:2510.05467v1`) under standard Lean axioms.

## Main declarations

- `genHat`, `T_ijmn`, `IsPointedStdParams`, `rightTriangle`, `IsRightTriangle`, `hatTriangle`:
  canonical integer-coordinate pointed, hat, and right dyadic triangles, clockwise orientation,
  and pointed parameter conditions.
- `rightTriangle_boundaryType`, `rightTriangle_pythagoras`, `isRightTriangle_pythagoras`,
  `rightTriangle_equiv_iff_dihedralBoundaryEq`, `isRightTriangle_equiv_iff_dihedralBoundaryEq`:
  Pythagoras' theorem and boundary-type uniqueness for right dyadic triangles.
- `ex_jjm`, `exists_hat_not_isRightTriangle`: isomorphism $T_{j,j,m,0} \simeq_\circ T_{0,j,m,0}$
  and a concrete hat triangle not isomorphic to any right triangle.
- `trans_affineEquiv`, `reflX_affineEquiv`, `reflY_affineEquiv`, `reflDiag_affineEquiv`,
  `reflAntiDiag_affineEquiv`, `polytope_equiv_of_transrefl`, `triangle_equiv_of_transrefl`:
  translations and reflections preserve polygons and triangles up to $\circ$-isomorphism.
- `scaleMat2`, `lemma_fracint`, `remark_fracint`, `hat_scale_second_two_pow`, `corollary_fracint`:
  2-power scaling transformations clearing dyadic denominators to integral vertices.
- `IsClassifTypeA`, `IsClassifTypeB`, `IsClassifTypeC`, `theorem_classif`:
  classification of every dyadic triangle as a representative triangle of type (a), (b), or (c).

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:Triangles`, `F:1`, `Ex:jjm`,
  `L:transrefl`, `L:fracint`, `R:fracint`, `C:fracint`, `T:classif`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

open scoped Papers.arxiv_2510_05467

/-! ## Pointed, Hat, and Right Dyadic Triangles -/

/-- Generalized hat triangle with vertices $(0, 0)$, $(i, j)$, and $(m, 0)$ for $i \in \mathbb{Z}$
and positive integers $j, m \in \mathbb{N}$. -/
def genHat (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : DyadicTriangle where
  A := mkVec2 0 0
  B := mkVec2 (i : DyadicRat) (j : DyadicRat)
  C := mkVec2 (m : DyadicRat) 0
  noncollinear := by
    rw [det2_def]
    simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, map_zero,
      map_intCast, map_natCast, sub_zero, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hj.ne')
      (Nat.cast_ne_zero.mpr hm.ne'))

/-- Definitional formula for `genHat`. -/
theorem genHat_def (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    genHat i j m hj hm =
      { A := mkVec2 0 0
        B := mkVec2 (i : DyadicRat) (j : DyadicRat)
        C := mkVec2 (m : DyadicRat) 0
        noncollinear := (genHat i j m hj hm).noncollinear } := rfl

@[simp] theorem genHat_A (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).A = mkVec2 0 0 := rfl

@[simp] theorem genHat_B (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).B = mkVec2 (i : DyadicRat) (j : DyadicRat) := rfl

@[simp] theorem genHat_C (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).C = mkVec2 (m : DyadicRat) 0 := rfl

/-- Signed area of `genHat i j m hj hm` equals $-\frac{1}{2} j m$. -/
theorem genHat_signedArea (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).signedArea = -((j : ℝ) * (m : ℝ)) / 2 := by
  rw [DyadicTriangle.signedArea_def, genHat_A, genHat_B, genHat_C, det2_def]
  simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, map_zero,
    map_intCast, map_natCast]
  ring

/-- Unsigned area of `genHat i j m hj hm` equals $\frac{1}{2} j m$. -/
theorem genHat_area (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).area = ((j : ℝ) * (m : ℝ)) / 2 := by
  rw [DyadicTriangle.area_def, genHat_signedArea, neg_div, abs_neg,
    abs_of_nonneg (by positivity)]

/-- Every `genHat i j m hj hm` is clockwise oriented (`signedArea < 0`). -/
theorem genHat_isClockwise (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).IsClockwise := by
  rw [DyadicTriangle.isClockwise_def, genHat_signedArea]
  have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith [mul_pos hjr hmr]

/-- Pointed dyadic triangle $T_{i,j,m,n}$ with vertices $(0, 0)$, $(i, j)$, and $(m, n)$ for
$0 \le i < m$ and $0 \le n < j$. -/
def T_ijmn (i j m n : ℕ) (him : i < m) (hnj : n < j) : DyadicTriangle where
  A := mkVec2 0 0
  B := mkVec2 (i : DyadicRat) (j : DyadicRat)
  C := mkVec2 (m : DyadicRat) (n : DyadicRat)
  noncollinear := by
    rw [det2_def]
    simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, map_zero,
      map_natCast, sub_zero]
    have him_r : (i : ℝ) < (m : ℝ) := by exact_mod_cast him
    have hnj_r : (n : ℝ) < (j : ℝ) := by exact_mod_cast hnj
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith

/-- Definitional formula for `T_ijmn`. -/
theorem T_ijmn_def (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    T_ijmn i j m n him hnj =
      { A := mkVec2 0 0
        B := mkVec2 (i : DyadicRat) (j : DyadicRat)
        C := mkVec2 (m : DyadicRat) (n : DyadicRat)
        noncollinear := (T_ijmn i j m n him hnj).noncollinear } := rfl

@[simp] theorem T_ijmn_A (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).A = mkVec2 0 0 := rfl

@[simp] theorem T_ijmn_B (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).B = mkVec2 (i : DyadicRat) (j : DyadicRat) := rfl

@[simp] theorem T_ijmn_C (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).C = mkVec2 (m : DyadicRat) (n : DyadicRat) := rfl

/-- Signed area of `T_ijmn i j m n him hnj` equals $\frac{1}{2}(i n - j m)$. -/
theorem T_ijmn_signedArea (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).signedArea = ((i : ℝ) * (n : ℝ) - (j : ℝ) * (m : ℝ)) / 2 := by
  rw [DyadicTriangle.signedArea_def, T_ijmn_A, T_ijmn_B, T_ijmn_C, det2_def]
  simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, map_zero, map_natCast]
  ring

/-- Unsigned area of `T_ijmn i j m n him hnj` equals $\frac{1}{2}(j m - i n)$. -/
theorem T_ijmn_area (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).area = ((j : ℝ) * (m : ℝ) - (i : ℝ) * (n : ℝ)) / 2 := by
  rw [DyadicTriangle.area_def, T_ijmn_signedArea]
  have him_r : (i : ℝ) < (m : ℝ) := by exact_mod_cast him
  have hnj_r : (n : ℝ) < (j : ℝ) := by exact_mod_cast hnj
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [abs_of_neg (by nlinarith)]
  ring

/-- Every pointed triangle `T_ijmn i j m n him hnj` is clockwise oriented (`signedArea < 0`). -/
theorem T_ijmn_isClockwise (i j m n : ℕ) (him : i < m) (hnj : n < j) :
    (T_ijmn i j m n him hnj).IsClockwise := by
  rw [DyadicTriangle.isClockwise_def, T_ijmn_signedArea]
  have him_r : (i : ℝ) < (m : ℝ) := by exact_mod_cast him
  have hnj_r : (n : ℝ) < (j : ℝ) := by exact_mod_cast hnj
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  nlinarith

/-- Specialization of `T_ijmn` at $n = 0$ coincides with `genHat`. -/
theorem T_ijmn_zero_eq_genHat (i j m : ℕ) (him : i < m) (hj : 0 < j) :
    T_ijmn i j m 0 him hj =
      genHat (i : ℤ) j m hj (lt_of_le_of_lt (Nat.zero_le i) him) := by
  apply DyadicTriangle.ext
  · rfl
  · simp [T_ijmn_B, genHat_B]
  · simp [T_ijmn_C, genHat_C]

/-- Standard pointed-triangle parameter conditions on $(i, j, m, n) \in \mathbb{N}^4$:
$i < m$, $n < j$, and both $\gcd(i, m)$ and $\gcd(j, n)$ are odd. -/
def IsPointedStdParams (i j m n : ℕ) : Prop :=
  i < m ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n)

/-- Definitional characterization of `IsPointedStdParams`. -/
theorem isPointedStdParams_def (i j m n : ℕ) :
    IsPointedStdParams i j m n ↔
      i < m ∧ n < j ∧ Odd (Nat.gcd i m) ∧ Odd (Nat.gcd j n) :=
  Iff.rfl

/-- Right dyadic triangle $T_{0,j,m,0}$ with vertices $(0, 0)$, $(0, j)$, and $(m, 0)$. -/
def rightTriangle (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : DyadicTriangle :=
  genHat 0 j m hj hm

/-- Definitional formula for `rightTriangle`. -/
theorem rightTriangle_def (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    rightTriangle j m hj hm = genHat 0 j m hj hm := rfl

@[simp] theorem rightTriangle_A (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (rightTriangle j m hj hm).A = mkVec2 0 0 := rfl

@[simp] theorem rightTriangle_B (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (rightTriangle j m hj hm).B = mkVec2 0 (j : DyadicRat) := by
  rw [rightTriangle_def, genHat_B, Int.cast_zero]

@[simp] theorem rightTriangle_C (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (rightTriangle j m hj hm).C = mkVec2 (m : DyadicRat) 0 := rfl

/-- `rightTriangle j m hj hm` coincides with `T_ijmn 0 j m 0 hm hj`. -/
theorem rightTriangle_eq_T_ijmn (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    rightTriangle j m hj hm = T_ijmn 0 j m 0 hm hj :=
  (T_ijmn_zero_eq_genHat 0 j m hm hj).symm

/-- Predicate characterizing dyadic triangles isomorphic to a standard right triangle
$T_{0,j,m,0}$ with $j, m$ odd. -/
def IsRightTriangle (T : DyadicTriangle) : Prop :=
  ∃ (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
    Odd j ∧ Odd m ∧ Nonempty (T.carrier ≃∘ (rightTriangle j m hj hm).carrier)

/-- Definitional characterization of `IsRightTriangle`. -/
theorem isRightTriangle_def (T : DyadicTriangle) :
    IsRightTriangle T ↔
      ∃ (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
        Odd j ∧ Odd m ∧ Nonempty (T.carrier ≃∘ (rightTriangle j m hj hm).carrier) :=
  Iff.rfl

/-- Hat dyadic triangle $T_{i,j,m,0}$ with $i < m$ and $0 < j$. -/
def hatTriangle (i j m : ℕ) (him : i < m) (hj : 0 < j) : DyadicTriangle :=
  T_ijmn i j m 0 him hj

/-- Definitional formula for `hatTriangle`. -/
theorem hatTriangle_def (i j m : ℕ) (him : i < m) (hj : 0 < j) :
    hatTriangle i j m him hj = T_ijmn i j m 0 him hj := rfl

/-- `hatTriangle i j m him hj` coincides with `genHat (i : ℤ) j m hj hm`. -/
theorem hatTriangle_eq_genHat (i j m : ℕ) (him : i < m) (hj : 0 < j) :
    hatTriangle i j m him hj =
      genHat (i : ℤ) j m hj (lt_of_le_of_lt (Nat.zero_le i) him) :=
  T_ijmn_zero_eq_genHat i j m him hj

/-! ## Boundary Types, Pythagoras' Theorem, and Right Triangle Uniqueness -/

private theorem segmentType_int_coords (x₀ y₀ x₁ y₁ : ℤ) :
    segmentType (mkVec2 (x₀ : DyadicRat) (y₀ : DyadicRat))
      (mkVec2 (x₁ : DyadicRat) (y₁ : DyadicRat)) =
      oddPartNat (Int.gcd (x₁ - x₀) (y₁ - y₀)) := by
  have hp : mkVec2 (x₀ : DyadicRat) (y₀ : DyadicRat) = intVec ![x₀, y₀] := by
    ext i; fin_cases i <;> simp [mkVec2_zero, mkVec2_one, intVec_apply]
  have hq : mkVec2 (x₁ : DyadicRat) (y₁ : DyadicRat) = intVec ![x₁, y₁] := by
    ext i; fin_cases i <;> simp [mkVec2_zero, mkVec2_one, intVec_apply]
  rw [hp, hq, segmentType_intVec]
  rfl

/-- Boundary type of `genHat i j m hj hm` in terms of `oddPartNat`. -/
theorem genHat_boundaryType (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (genHat i j m hj hm).boundaryType =
      ![oddPartNat (Int.gcd i (j : ℤ)),
        oddPartNat (Int.gcd ((m : ℤ) - i) (j : ℤ)),
        oddPartNat m] := by
  have h0f : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2f : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  funext k; fin_cases k <;> [rw [h0f]; rw [h1f]; rw [h2f]]
  · rw [DyadicTriangle.boundaryType_zero, genHat_A, genHat_B]
    simpa only [Int.cast_zero, Int.cast_natCast, sub_zero, Matrix.cons_val_zero] using
      segmentType_int_coords 0 0 i (j : ℤ)
  · rw [DyadicTriangle.boundaryType_one, genHat_B, genHat_C]
    simpa only [Int.cast_zero, Int.cast_natCast, zero_sub, Int.gcd_neg, Matrix.cons_val_one,
      Matrix.cons_val_zero] using segmentType_int_coords i (j : ℤ) (m : ℤ) 0
  · rw [DyadicTriangle.boundaryType_two, genHat_C, genHat_A]
    have hca := segmentType_int_coords (m : ℤ) 0 0 0
    simp only [Int.cast_zero, Int.cast_natCast, zero_sub, sub_zero, Int.gcd_zero_right,
      Int.natAbs_neg, Int.natAbs_natCast] at hca
    exact hca

/-- Boundary type of `rightTriangle j m hj hm` is
`(oddPartNat j, oddPartNat (Nat.gcd j m), oddPartNat m)`. -/
theorem rightTriangle_boundaryType (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (rightTriangle j m hj hm).boundaryType =
      ![oddPartNat j, oddPartNat (Nat.gcd j m), oddPartNat m] := by
  rw [rightTriangle_def, genHat_boundaryType]
  have h0f : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2f : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  funext k; fin_cases k <;> [rw [h0f]; rw [h1f]; rw [h2f]]
  · simp [Int.natAbs_natCast]
  · simp [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
  · rfl

/-- When $j$ and $m$ are odd positive integers, the boundary type of `rightTriangle j m hj hm`
is `(j, Nat.gcd j m, m)`. -/
theorem rightTriangle_boundaryType_of_odd {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) :
    (rightTriangle j m hj hm).boundaryType = ![j, Nat.gcd j m, m] := by
  rw [rightTriangle_boundaryType]
  have hgcd_odd : Odd (Nat.gcd j m) := hj_odd.of_dvd_nat (Nat.gcd_dvd_left j m)
  rw [oddPartNat_eq_self_of_odd hj_odd, oddPartNat_eq_self_of_odd hgcd_odd,
    oddPartNat_eq_self_of_odd hm_odd]

/-- **Pythagoras' theorem for dyadic right triangles**: the hypotenuse type of `rightTriangle j m`
equals the gcd of the types of its two shorter sides. -/
theorem rightTriangle_pythagoras (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (rightTriangle j m hj hm).boundaryType 1 =
      Nat.gcd ((rightTriangle j m hj hm).boundaryType 0)
        ((rightTriangle j m hj hm).boundaryType 2) := by
  rw [rightTriangle_boundaryType]
  exact oddPartNat_gcd_eq_gcd_oddPartNat j m

/-- **Pythagoras' theorem for arbitrary `IsRightTriangle`**: any right dyadic triangle has
dihedral boundary type `(r, Nat.gcd r t, t)` for some odd positive integers $r, t$. -/
theorem isRightTriangle_pythagoras {T : DyadicTriangle} (hT : IsRightTriangle T) :
    ∃ (r t : ℕ), 0 < r ∧ 0 < t ∧ Odd r ∧ Odd t ∧
      DihedralBoundaryEq T.boundaryType ![r, Nat.gcd r t, t] := by
  obtain ⟨j, m, hj, hm, hj_odd, hm_odd, heq⟩ := hT
  refine ⟨j, m, hj, hm, hj_odd, hm_odd, ?_⟩
  rw [← rightTriangle_boundaryType_of_odd hj hm hj_odd hm_odd]
  exact dyadicTriangle_dihedralBoundaryEq_of_equiv heq

private theorem multiset_triple_right_eq {j₁ m₁ j₂ m₂ : ℕ} (hj₁ : 0 < j₁) (hm₁ : 0 < m₁)
    (hj₂ : 0 < j₂) (hm₂ : 0 < m₂)
    (h : DihedralBoundaryEq ![j₁, Nat.gcd j₁ m₁, m₁] ![j₂, Nat.gcd j₂ m₂, m₂]) :
    (j₁ = j₂ ∧ m₁ = m₂) ∨ (j₁ = m₂ ∧ m₁ = j₂) := by
  rw [dihedralBoundaryEq_iff_multiset] at h
  have hmem : ∀ a ∈ Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁],
      Nat.gcd j₁ m₁ ≤ a := by
    intro a ha
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha0 | ha1 | ha2
    · rw [ha0]; exact Nat.le_of_dvd hj₁ (Nat.gcd_dvd_left j₁ m₁)
    · rw [ha1]
    · rw [ha2]; exact Nat.le_of_dvd hm₁ (Nat.gcd_dvd_right j₁ m₁)
  have hmem2 : ∀ a ∈ Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂],
      Nat.gcd j₂ m₂ ≤ a := by
    intro a ha
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha0 | ha1 | ha2
    · rw [ha0]; exact Nat.le_of_dvd hj₂ (Nat.gcd_dvd_left j₂ m₂)
    · rw [ha1]
    · rw [ha2]; exact Nat.le_of_dvd hm₂ (Nat.gcd_dvd_right j₂ m₂)
  have hg₁_mem : Nat.gcd j₁ m₁ ∈ Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂] := by
    change Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁] = Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂] at h
    rw [← h]; simp
  have hg₂_mem : Nat.gcd j₂ m₂ ∈ Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁] := by
    change Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁] = Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂] at h
    rw [h]; simp
  have hg_eq : Nat.gcd j₁ m₁ = Nat.gcd j₂ m₂ :=
    le_antisymm (hmem _ hg₂_mem) (hmem2 _ hg₁_mem)
  have hpair : Multiset.ofList [j₁, m₁] = Multiset.ofList [j₂, m₂] := by
    change Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁] = Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂] at h
    have h1 : Multiset.ofList [j₁, Nat.gcd j₁ m₁, m₁] =
        Nat.gcd j₁ m₁ ::ₘ Multiset.ofList [j₁, m₁] := by
      rw [← Multiset.cons_coe]
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap (Nat.gcd j₁ m₁) j₁ [m₁])
    have h2 : Multiset.ofList [j₂, Nat.gcd j₂ m₂, m₂] =
        Nat.gcd j₂ m₂ ::ₘ Multiset.ofList [j₂, m₂] := by
      rw [← Multiset.cons_coe]
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap (Nat.gcd j₂ m₂) j₂ [m₂])
    rw [h1, h2, hg_eq] at h
    exact (Multiset.cons_inj_right (Nat.gcd j₂ m₂)).mp h
  have hperm : List.Perm [j₁, m₁] [j₂, m₂] := Quotient.exact hpair
  have hj_mem : j₁ = j₂ ∨ j₁ = m₂ := by
    have := hperm.mem_iff (a := j₁)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact this.mp (Or.inl trivial)
  rcases hj_mem with rfl | rfl
  · left; exact ⟨rfl, (List.cons.inj (List.perm_singleton.mp ((List.perm_cons _).mp hperm))).1⟩
  · right
    have hp' := hperm.trans (List.Perm.swap j₁ j₂ [])
    exact ⟨rfl, (List.cons.inj (List.perm_singleton.mp ((List.perm_cons _).mp hp'))).1⟩

/-- **Uniqueness of right triangles by boundary type**: two standard right dyadic triangles
with odd side lengths are $\circ$-isomorphic if and only if they have dihedrally equivalent
boundary types. -/
theorem rightTriangle_equiv_iff_dihedralBoundaryEq {j₁ m₁ j₂ m₂ : ℕ}
    (hj₁ : 0 < j₁) (hm₁ : 0 < m₁) (hj₂ : 0 < j₂) (hm₂ : 0 < m₂)
    (hj₁_odd : Odd j₁) (hm₁_odd : Odd m₁) (hj₂_odd : Odd j₂) (hm₂_odd : Odd m₂) :
    Nonempty ((rightTriangle j₁ m₁ hj₁ hm₁).carrier ≃∘ (rightTriangle j₂ m₂ hj₂ hm₂).carrier) ↔
      DihedralBoundaryEq (rightTriangle j₁ m₁ hj₁ hm₁).boundaryType
        (rightTriangle j₂ m₂ hj₂ hm₂).boundaryType := by
  constructor
  · exact dyadicTriangle_dihedralBoundaryEq_of_equiv
  · intro h
    rw [rightTriangle_boundaryType_of_odd hj₁ hm₁ hj₁_odd hm₁_odd,
      rightTriangle_boundaryType_of_odd hj₂ hm₂ hj₂_odd hm₂_odd] at h
    rcases multiset_triple_right_eq hj₁ hm₁ hj₂ hm₂ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨DyadicMidEquiv.equivOfAffineEquiv (AffineEquiv.refl DyadicRat DyadicPlane)
        (Set.image_id _)⟩
    · let M : GL (Fin 2) DyadicRat := mkGL2 0 1 1 0 (by norm_num)
      let φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane := dyadicAffineOfMatrix M 0
      have hverts : (rightTriangle j₁ m₁ hj₁ hm₁).verts.image φ =
          (rightTriangle m₁ j₁ hm₁ hj₁).verts := by
        rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def, Finset.image_insert,
          Finset.image_insert, Finset.image_singleton]
        have hA : φ (rightTriangle j₁ m₁ hj₁ hm₁).A = mkVec2 0 0 := by
          ext k; fin_cases k <;>
            simp [φ, M, dyadicAffineOfMatrix_apply, mkGL2_val, rightTriangle_A,
              mkVec2_zero, mkVec2_one]
        have hB : φ (rightTriangle j₁ m₁ hj₁ hm₁).B = mkVec2 (j₁ : DyadicRat) 0 := by
          ext k; fin_cases k <;>
            simp [φ, M, dyadicAffineOfMatrix_apply, mkGL2_val, rightTriangle_B,
              mkVec2_zero, mkVec2_one]
        have hC : φ (rightTriangle j₁ m₁ hj₁ hm₁).C = mkVec2 0 (m₁ : DyadicRat) := by
          ext k; fin_cases k <;>
            simp [φ, M, dyadicAffineOfMatrix_apply, mkGL2_val, rightTriangle_C,
              mkVec2_zero, mkVec2_one]
        rw [hA, hB, hC, rightTriangle_A, rightTriangle_B, rightTriangle_C]
        ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have himg : φ '' (rightTriangle j₁ m₁ hj₁ hm₁).carrier =
          (rightTriangle m₁ j₁ hm₁ hj₁).carrier := by
        rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def,
          image_dyadicPolytope_of_affineEquiv, hverts]
      exact ⟨DyadicMidEquiv.equivOfAffineEquiv φ himg⟩

/-- Any two right dyadic triangles are $\circ$-isomorphic if and only if they have dihedrally
equivalent boundary types. -/
theorem isRightTriangle_equiv_iff_dihedralBoundaryEq {T₁ T₂ : DyadicTriangle}
    (h₁ : IsRightTriangle T₁) (h₂ : IsRightTriangle T₂) :
    Nonempty (T₁.carrier ≃∘ T₂.carrier) ↔
      DihedralBoundaryEq T₁.boundaryType T₂.boundaryType := by
  constructor
  · exact dyadicTriangle_dihedralBoundaryEq_of_equiv
  · intro h
    obtain ⟨j₁, m₁, hj₁, hm₁, hj₁_odd, hm₁_odd, ⟨e₁⟩⟩ := h₁
    obtain ⟨j₂, m₂, hj₂, hm₂, hj₂_odd, hm₂_odd, ⟨e₂⟩⟩ := h₂
    have hb₁ : DihedralBoundaryEq T₁.boundaryType
        (rightTriangle j₁ m₁ hj₁ hm₁).boundaryType :=
      dyadicTriangle_dihedralBoundaryEq_of_equiv ⟨e₁⟩
    have hb₂ : DihedralBoundaryEq T₂.boundaryType
        (rightTriangle j₂ m₂ hj₂ hm₂).boundaryType :=
      dyadicTriangle_dihedralBoundaryEq_of_equiv ⟨e₂⟩
    have hb : DihedralBoundaryEq (rightTriangle j₁ m₁ hj₁ hm₁).boundaryType
        (rightTriangle j₂ m₂ hj₂ hm₂).boundaryType := by
      rw [dihedralBoundaryEq_iff_multiset] at hb₁ hb₂ h ⊢
      exact hb₁.symm.trans (h.trans hb₂)
    obtain ⟨e₁₂⟩ := (rightTriangle_equiv_iff_dihedralBoundaryEq hj₁ hm₁ hj₂ hm₂
      hj₁_odd hm₁_odd hj₂_odd hm₂_odd).mpr hb
    exact ⟨(e₁.trans e₁₂).trans e₂.symm⟩

/-! ## Example `Ex:jjm` and a Hat Triangle Non-Isomorphic to Right Triangles -/

/-- Invertible dyadic shear matrix $\begin{bmatrix} 1 & 0 \\ -1 & 1 \end{bmatrix}$
used in Example `Ex:jjm`. -/
noncomputable def ex_jjm_matrix : GL (Fin 2) DyadicRat :=
  mkGL2 1 0 (-1) 1 (by norm_num)

/-- Definitional formula for `ex_jjm_matrix`. -/
theorem ex_jjm_matrix_def :
    ex_jjm_matrix = mkGL2 1 0 (-1) 1 (by norm_num) := rfl

/-- Example `Ex:jjm`: `genHat (j : ℤ) j m` is mapped by `ex_jjm_matrix` onto
`rightTriangle j m`, hence they are $\circ$-isomorphic. -/
theorem ex_jjm (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    Nonempty ((genHat (j : ℤ) j m hj hm).carrier ≃∘ (rightTriangle j m hj hm).carrier) := by
  let φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane := dyadicAffineOfMatrix ex_jjm_matrix 0
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hmap : (genHat (j : ℤ) j m hj hm).map φ = rightTriangle j m hj hm := by
    apply DyadicTriangle.ext <;> (funext k; fin_cases k <;> [rw [h0f]; rw [h1f]]) <;>
      simp [φ, ex_jjm_matrix_def, dyadicAffineOfMatrix_apply, mkGL2_val, mkVec2_zero, mkVec2_one]
  exact ⟨hmap ▸ (genHat (j : ℤ) j m hj hm).carrierEquivMap φ⟩

/-- Specialization of `ex_jjm` to $T_{j,j,m,0}$ when $j < m$. -/
theorem T_ijmn_jjm (j m : ℕ) (hjm : j < m) (hj : 0 < j) :
    Nonempty ((T_ijmn j j m 0 hjm hj).carrier ≃∘
      (rightTriangle j m hj (lt_of_le_of_lt (Nat.zero_le j) hjm)).carrier) := by
  rw [T_ijmn_zero_eq_genHat]
  exact ex_jjm j m hj (lt_of_le_of_lt (Nat.zero_le j) hjm)

private theorem three_not_dvd_two_pow (k : ℕ) : ¬ (3 ∣ 2 ^ k) := by
  intro h
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  exact (by decide : ¬ (3 ∣ 2)) h32

/-- The hat triangle $T_{1,3,5,0}$ is not isomorphic to any right dyadic triangle, exhibiting
a hat triangle non-isomorphic to right triangles. -/
theorem exists_hat_not_isRightTriangle :
    ∃ T : DyadicTriangle, (∃ (i j m : ℕ) (him : i < m) (hj : 0 < j),
      T = hatTriangle i j m him hj) ∧ ¬ IsRightTriangle T := by
  let T := hatTriangle 1 3 5 (by decide) (by decide)
  refine ⟨T, ⟨1, 3, 5, by decide, by decide, rfl⟩, fun hR ↦ ?_⟩
  have hT_bt : T.boundaryType = ![1, 1, 5] := by
    have hT_eq : T = genHat 1 3 5 (by decide) (by decide) :=
      hatTriangle_eq_genHat 1 3 5 (by decide) (by decide)
    rw [hT_eq, genHat_boundaryType]
    have h0f : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2f : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    funext k; fin_cases k <;> [rw [h0f]; rw [h1f]; rw [h2f]]
    · have h1 : Int.gcd (1 : ℤ) (3 : ℤ) = 1 := by decide
      change oddPartNat (Int.gcd 1 (3 : ℤ)) = 1
      rw [h1]; exact oddPartNat_eq_self_of_odd (by decide)
    · have h2 : Int.gcd ((5 : ℤ) - 1) (3 : ℤ) = 1 := by decide
      change oddPartNat (Int.gcd ((5 : ℤ) - 1) (3 : ℤ)) = 1
      rw [h2]; exact oddPartNat_eq_self_of_odd (by decide)
    · exact oddPartNat_eq_self_of_odd (by decide)
  have hT_area : T.area = (15 / 2 : ℝ) := by
    have hT_eq : T = genHat 1 3 5 (by decide) (by decide) :=
      hatTriangle_eq_genHat 1 3 5 (by decide) (by decide)
    rw [hT_eq, genHat_area]; norm_num
  obtain ⟨j, m, hj, hm, hj_odd, hm_odd, heq⟩ := hR
  have hdb : DihedralBoundaryEq ![1, 1, 5] ![j, Nat.gcd j m, m] := by
    have h := dyadicTriangle_dihedralBoundaryEq_of_equiv heq
    rwa [hT_bt, rightTriangle_boundaryType_of_odd hj hm hj_odd hm_odd] at h
  have hpair : (1 = j ∧ 5 = m) ∨ (1 = m ∧ 5 = j) := by
    have h15 : (1 : ℕ) = Nat.gcd 1 5 := by decide
    have hdb' : DihedralBoundaryEq ![1, Nat.gcd 1 5, 5] ![j, Nat.gcd j m, m] := by
      simpa only [← h15] using hdb
    exact multiset_triple_right_eq (by decide) (by decide) hj hm hdb'
  have hR_area : (rightTriangle j m hj hm).area = (5 / 2 : ℝ) := by
    rw [rightTriangle_def, genHat_area]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  obtain ⟨k, hk⟩ := dyadicTriangle_area_ratio_of_equiv heq
  rw [hT_area, hR_area] at hk
  have hk_rat : (5 : ℝ) = (2 : ℝ) ^ k * 15 := by linarith
  cases k with
  | ofNat n =>
    have hcast : ((5 : ℕ) : ℝ) = ((2 ^ n * 15 : ℕ) : ℝ) := by
      push_cast; simpa using hk_rat
    have hnat : 5 = 2 ^ n * 15 := Nat.cast_injective hcast
    have : 2 ^ n * 15 ≥ 15 := Nat.le_mul_of_pos_left 15 (pow_pos (by decide) n)
    omega
  | negSucc n =>
    have hmul : (2 : ℝ) ^ (n + 1) * 5 = 15 := by
      have h2ne : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
      rw [hk_rat, zpow_negSucc, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    have hcast : ((2 ^ (n + 1) * 5 : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by
      push_cast; exact hmul
    have hnat : 2 ^ (n + 1) * 5 = 15 := Nat.cast_injective hcast
    exact three_not_dvd_two_pow (n + 1) ⟨1, by omega⟩

/-! ## Translations and Reflections (`L:transrefl`) -/

/-- Translation by $b \in \mathbb{D}^2$ as an affine automorphism in
$\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def trans_affineEquiv (b : DyadicPlane) :
    DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix 1 b

/-- Definitional formula for `trans_affineEquiv`. -/
theorem trans_affineEquiv_def (b : DyadicPlane) :
    trans_affineEquiv b = dyadicAffineOfMatrix 1 b := rfl

@[simp] theorem trans_affineEquiv_apply (b x : DyadicPlane) :
    trans_affineEquiv b x = x + b := by
  rw [trans_affineEquiv_def, dyadicAffineOfMatrix_apply,
    Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]

/-- Reflection in the $x$-axis, $(x, y) \mapsto (x, -y)$, as an affine automorphism in
$\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def reflX_affineEquiv : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix (mkGL2 1 0 0 (-1) (by norm_num)) 0

/-- Definitional formula for `reflX_affineEquiv`. -/
theorem reflX_affineEquiv_def :
    reflX_affineEquiv = dyadicAffineOfMatrix (mkGL2 1 0 0 (-1) (by norm_num)) 0 := rfl

@[simp] theorem reflX_affineEquiv_apply (x : DyadicPlane) :
    reflX_affineEquiv x = mkVec2 (x 0) (-x 1) := by
  ext i; fin_cases i <;>
    simp [reflX_affineEquiv_def, dyadicAffineOfMatrix_apply, mkGL2_val, mkVec2_zero, mkVec2_one]

/-- Reflection in the $y$-axis, $(x, y) \mapsto (-x, y)$, as an affine automorphism in
$\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def reflY_affineEquiv : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix (mkGL2 (-1) 0 0 1 (by norm_num)) 0

/-- Definitional formula for `reflY_affineEquiv`. -/
theorem reflY_affineEquiv_def :
    reflY_affineEquiv = dyadicAffineOfMatrix (mkGL2 (-1) 0 0 1 (by norm_num)) 0 := rfl

@[simp] theorem reflY_affineEquiv_apply (x : DyadicPlane) :
    reflY_affineEquiv x = mkVec2 (-x 0) (x 1) := by
  ext i; fin_cases i <;>
    simp [reflY_affineEquiv_def, dyadicAffineOfMatrix_apply, mkGL2_val, mkVec2_zero, mkVec2_one]

/-- Reflection in the line $y = x$, $(x, y) \mapsto (y, x)$, as an affine automorphism in
$\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def reflDiag_affineEquiv : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix (mkGL2 0 1 1 0 (by norm_num)) 0

/-- Definitional formula for `reflDiag_affineEquiv`. -/
theorem reflDiag_affineEquiv_def :
    reflDiag_affineEquiv = dyadicAffineOfMatrix (mkGL2 0 1 1 0 (by norm_num)) 0 := rfl

@[simp] theorem reflDiag_affineEquiv_apply (x : DyadicPlane) :
    reflDiag_affineEquiv x = mkVec2 (x 1) (x 0) := by
  ext i; fin_cases i <;>
    simp [reflDiag_affineEquiv_def, dyadicAffineOfMatrix_apply, mkGL2_val, mkVec2_zero, mkVec2_one]

/-- Reflection in the line $y = -x$, $(x, y) \mapsto (-y, -x)$, as an affine automorphism in
$\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def reflAntiDiag_affineEquiv : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix (mkGL2 0 (-1) (-1) 0 (by norm_num)) 0

/-- Definitional formula for `reflAntiDiag_affineEquiv`. -/
theorem reflAntiDiag_affineEquiv_def :
    reflAntiDiag_affineEquiv = dyadicAffineOfMatrix (mkGL2 0 (-1) (-1) 0 (by norm_num)) 0 := rfl

@[simp] theorem reflAntiDiag_affineEquiv_apply (x : DyadicPlane) :
    reflAntiDiag_affineEquiv x = mkVec2 (-x 1) (-x 0) := by
  ext i; fin_cases i <;>
    simp [reflAntiDiag_affineEquiv_def, dyadicAffineOfMatrix_apply, mkGL2_val,
      mkVec2_zero, mkVec2_one]

/-- Every affine automorphism $\varphi \in \mathrm{GA}(2, \mathbb{D})$ induces a
$\circ$-isomorphism on any dyadic polytope. -/
noncomputable def polytope_equiv_of_affineEquiv (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane)
    (V : Finset DyadicPlane) : dyadicPolytope V ≃∘ dyadicPolytope (V.image φ) :=
  DyadicMidEquiv.equivOfAffineEquiv φ (image_dyadicPolytope_of_affineEquiv φ V)

/-- Lemma `L:transrefl` for dyadic polytopes: translations and reflections in the coordinate
axes or lines $y = \pm x$ map any dyadic polytope onto an isomorphic one. -/
theorem polytope_equiv_of_transrefl (V : Finset DyadicPlane) (b : DyadicPlane) :
    Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image (trans_affineEquiv b))) ∧
    Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image reflX_affineEquiv)) ∧
    Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image reflY_affineEquiv)) ∧
    Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image reflDiag_affineEquiv)) ∧
    Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image reflAntiDiag_affineEquiv)) :=
  ⟨⟨polytope_equiv_of_affineEquiv (trans_affineEquiv b) V⟩,
   ⟨polytope_equiv_of_affineEquiv reflX_affineEquiv V⟩,
   ⟨polytope_equiv_of_affineEquiv reflY_affineEquiv V⟩,
   ⟨polytope_equiv_of_affineEquiv reflDiag_affineEquiv V⟩,
   ⟨polytope_equiv_of_affineEquiv reflAntiDiag_affineEquiv V⟩⟩

/-- Lemma `L:transrefl` for dyadic triangles: translations and reflections in the coordinate
axes or lines $y = \pm x$ map any `DyadicTriangle` onto an isomorphic one. -/
theorem triangle_equiv_of_transrefl (T : DyadicTriangle) (b : DyadicPlane) :
    Nonempty (T.carrier ≃∘ (T.map (trans_affineEquiv b)).carrier) ∧
    Nonempty (T.carrier ≃∘ (T.map reflX_affineEquiv).carrier) ∧
    Nonempty (T.carrier ≃∘ (T.map reflY_affineEquiv).carrier) ∧
    Nonempty (T.carrier ≃∘ (T.map reflDiag_affineEquiv).carrier) ∧
    Nonempty (T.carrier ≃∘ (T.map reflAntiDiag_affineEquiv).carrier) :=
  ⟨⟨T.carrierEquivMap (trans_affineEquiv b)⟩,
   ⟨T.carrierEquivMap reflX_affineEquiv⟩,
   ⟨T.carrierEquivMap reflY_affineEquiv⟩,
   ⟨T.carrierEquivMap reflDiag_affineEquiv⟩,
   ⟨T.carrierEquivMap reflAntiDiag_affineEquiv⟩⟩

/-! ## Dyadic Scaling (`L:fracint`, `R:fracint`, `C:fracint`) -/

/-- The diagonal 2-power scaling matrix $M_{k,l} = \mathrm{diag}(2^k, 2^l)$ in
$\mathrm{GL}(2, \mathbb{D})$. -/
noncomputable def scaleMat2 (k l : ℤ) : GL (Fin 2) DyadicRat :=
  mkGL2 (twoZpow k) 0 0 (twoZpow l) (by
    rw [mul_zero, sub_zero, ← twoZpow_add]
    exact isUnit_twoZpow (k + l))

/-- Definitional formula for `scaleMat2`. -/
theorem scaleMat2_def (k l : ℤ) :
    scaleMat2 k l = mkGL2 (twoZpow k) 0 0 (twoZpow l) (by
      rw [mul_zero, sub_zero, ← twoZpow_add]
      exact isUnit_twoZpow (k + l)) := rfl

theorem scaleMat2_val (k l : ℤ) :
    ((scaleMat2 k l : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 (twoZpow k) 0 0 (twoZpow l) := by
  rw [scaleMat2_def, mkGL2_val]

theorem scaleMat2_det (k l : ℤ) :
    ((scaleMat2 k l : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det =
      twoZpow (k + l) := by
  rw [scaleMat2_val, det_mkMat2, mul_zero, sub_zero, twoZpow_add]

/-- Every scaling matrix `scaleMat2 k l` has strictly positive determinant $2^{k + l} > 0$. -/
theorem scaleMat2_det_pos (k l : ℤ) :
    (0 : DyadicRat) <
      ((scaleMat2 k l : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
  rw [scaleMat2_det]; exact twoZpow_pos (k + l)

theorem vecMul_scaleMat2 (v : DyadicPlane) (k l : ℤ) :
    Matrix.vecMul v ((scaleMat2 k l : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkVec2 (v 0 * twoZpow k) (v 1 * twoZpow l) := by
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  funext i; fin_cases i <;> [rw [h0f]; rw [h1f]]
  · rw [scaleMat2_val, vecMul_mkMat2_zero, mkVec2_zero, mul_zero, add_zero]
  · rw [scaleMat2_val, vecMul_mkMat2_one, mkVec2_one, mul_zero, zero_add]

/-- Affine scaling automorphism $x \mapsto x M_{k,l}$ in $\mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def scaleAffine2 (k l : ℤ) : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
  dyadicAffineOfMatrix (scaleMat2 k l) 0

/-- Definitional formula for `scaleAffine2`. -/
theorem scaleAffine2_def (k l : ℤ) :
    scaleAffine2 k l = dyadicAffineOfMatrix (scaleMat2 k l) 0 := rfl

@[simp] theorem scaleAffine2_apply (k l : ℤ) (v : DyadicPlane) :
    scaleAffine2 k l v = mkVec2 (v 0 * twoZpow k) (v 1 * twoZpow l) := by
  rw [scaleAffine2_def, dyadicAffineOfMatrix_apply, add_zero, vecMul_scaleMat2]

private theorem twoZpow_nat_mul_twoZpow_neg {a b : ℤ} (hab : a ≤ b) :
    twoZpow (-a) * twoZpow b = ((2 : ℤ) ^ (b - a).toNat : DyadicRat) := by
  rw [← twoZpow_add]
  have hba : (b - a : ℤ) = ((b - a).toNat : ℤ) := (Int.toNat_of_nonneg (sub_nonneg.mpr hab)).symm
  rw [show -a + b = ((b - a).toNat : ℤ) by linarith, twoZpow_natCast]
  push_cast; rfl

/-- Remark `R:fracint`: scaling $P = (p / 2^r, q / 2^s)$ ($p, q$ odd) by $M_{k,k}$ with
$k = \max(r, s)$ gives an integral vector $P' = (p', q')$ with explicit integer coordinates and
at least one odd coordinate. -/
theorem remark_fracint (p q r s : ℤ) (hp : Odd p) (hq : Odd q) :
    let P := mkVec2 ((p : DyadicRat) * twoZpow (-r)) ((q : DyadicRat) * twoZpow (-s))
    let k := max r s
    let P' := Matrix.vecMul P
      ((scaleMat2 k k : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)
    IsIntegralVec P' ∧
      (r ≤ s → P' = intVec ![p * (2 : ℤ) ^ (s - r).toNat, q] ∧ Odd q) ∧
      (s < r → P' = intVec ![p, q * (2 : ℤ) ^ (r - s).toNat] ∧ Odd p) := by
  intro P k P'
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have h_le : r ≤ s → P' = intVec ![p * (2 : ℤ) ^ (s - r).toNat, q] ∧ Odd q := by
    intro hrs
    have hk : k = s := max_eq_right hrs
    refine ⟨?_, hq⟩
    funext i; fin_cases i <;> [rw [h0f]; rw [h1f]]
    · dsimp only [P', P]
      rw [vecMul_scaleMat2, mkVec2_zero, mkVec2_zero, intVec_apply, Matrix.cons_val_zero]
      rw [mul_assoc, hk, twoZpow_nat_mul_twoZpow_neg hrs]; push_cast; rfl
    · dsimp only [P', P]
      rw [vecMul_scaleMat2, mkVec2_one, mkVec2_one, intVec_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [mul_assoc, hk, twoZpow_neg_mul_self, mul_one]
  have h_gt : s < r → P' = intVec ![p, q * (2 : ℤ) ^ (r - s).toNat] ∧ Odd p := by
    intro hsr
    have hk : k = r := max_eq_left hsr.le
    refine ⟨?_, hp⟩
    funext i; fin_cases i <;> [rw [h0f]; rw [h1f]]
    · dsimp only [P', P]
      rw [vecMul_scaleMat2, mkVec2_zero, mkVec2_zero, intVec_apply, Matrix.cons_val_zero]
      rw [mul_assoc, hk, twoZpow_neg_mul_self, mul_one]
    · dsimp only [P', P]
      rw [vecMul_scaleMat2, mkVec2_one, mkVec2_one, intVec_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [mul_assoc, hk, twoZpow_nat_mul_twoZpow_neg hsr.le]; push_cast; rfl
  refine ⟨?_, h_le, h_gt⟩
  rcases le_or_gt r s with hrs | hsr
  · rw [(h_le hrs).1]; exact isIntegralVec_intVec _
  · rw [(h_gt hsr).1]; exact isIntegralVec_intVec _

/-- Lemma `L:fracint`: for $P = (p / 2^r, q / 2^s)$ with $p, q$ odd, there is a $\mathbb{D}$-module
automorphism $M \in \mathrm{GL}(2, \mathbb{D})$ mapping $P$ to an integral vector with at least
one odd coordinate. -/
theorem lemma_fracint (p q r s : ℤ) (hp : Odd p) (hq : Odd q) :
    let P := mkVec2 ((p : DyadicRat) * twoZpow (-r)) ((q : DyadicRat) * twoZpow (-s))
    ∃ M : GL (Fin 2) DyadicRat, IsIntegralVec (glToLinearEquiv M P) := by
  intro P
  exact ⟨scaleMat2 (max r s) (max r s), (remark_fracint p q r s hp hq).1⟩

/-- Hat triangles $T_{i,j,m,0}$ and $T_{i, j \cdot 2^k, m, 0}$ are $\circ$-isomorphic via
$M_{0, k}$. -/
theorem hat_scale_second_two_pow (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) (k : ℕ) :
    Nonempty ((genHat i j m hj hm).carrier ≃∘
      (genHat i (j * 2 ^ k) m (mul_pos hj (pow_pos (by decide) k)) hm).carrier) := by
  let φ := scaleAffine2 0 (k : ℤ)
  have hmap : (genHat i j m hj hm).map φ =
      genHat i (j * 2 ^ k) m (mul_pos hj (pow_pos (by decide) k)) hm := by
    apply DyadicTriangle.ext
    · rw [DyadicTriangle.map_A, genHat_A, genHat_A, scaleAffine2_apply, mkVec2_zero, mkVec2_one,
        zero_mul, zero_mul]
    · rw [DyadicTriangle.map_B, genHat_B, genHat_B, scaleAffine2_apply, mkVec2_zero, mkVec2_one,
        twoZpow_zero, mul_one, twoZpow_natCast]
      congr 1; push_cast; rfl
    · rw [DyadicTriangle.map_C, genHat_C, genHat_C, scaleAffine2_apply, mkVec2_zero, mkVec2_one,
        twoZpow_zero, mul_one, zero_mul]
  exact ⟨hmap ▸ (genHat i j m hj hm).carrierEquivMap φ⟩

/-- Corollary `C:fracint` (including zero coordinates): for any finite set
$V \subseteq \mathbb{D}^2$, there exists $k \in \mathbb{N}$ such that `scaleMat2 (k : ℤ) (k : ℤ)`
maps every $v \in V$ to an integral vector, hence maps `dyadicPolytope V` to an isomorphic
dyadic polytope with integral vertices. -/
theorem corollary_fracint (V : Finset DyadicPlane) :
    ∃ k : ℕ,
      (∀ v ∈ V, IsIntegralVec (Matrix.vecMul v
        ((scaleMat2 (k : ℤ) (k : ℤ) : GL (Fin 2) DyadicRat) :
          Matrix (Fin 2) (Fin 2) DyadicRat))) ∧
      (∀ w ∈ V.image (scaleAffine2 (k : ℤ) (k : ℤ)), IsIntegralVec w) ∧
      Nonempty (dyadicPolytope V ≃∘ dyadicPolytope (V.image (scaleAffine2 (k : ℤ) (k : ℤ)))) := by
  let ex : ∀ v : DyadicPlane, {k : ℕ // ∃ a b : ℤ,
      v 0 * (2 : DyadicRat) ^ k = (a : DyadicRat) ∧
      v 1 * (2 : DyadicRat) ^ k = (b : DyadicRat)} := fun v ↦
    let h := exists_clear_denom_vec2 v
    ⟨h.choose, h.choose_spec⟩
  let k : ℕ := V.sup (fun v ↦ (ex v).1)
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hint_fn : ∀ v ∈ V, IsIntegralVec (Matrix.vecMul v
      ((scaleMat2 (k : ℤ) (k : ℤ) : GL (Fin 2) DyadicRat) :
        Matrix (Fin 2) (Fin 2) DyadicRat)) := by
    intro v hv
    have hk_le : (ex v).1 ≤ k := Finset.le_sup (f := fun w ↦ (ex w).1) hv
    obtain ⟨a, b, ha, hb⟩ := (ex v).2
    rw [vecMul_scaleMat2, isIntegralVec_def]
    intro idx; fin_cases idx <;> [rw [h0f]; rw [h1f]]
    · refine ⟨a * (2 : ℤ) ^ (k - (ex v).1), ?_⟩
      rw [mkVec2_zero, twoZpow_natCast]
      calc v 0 * (2 : DyadicRat) ^ k
          = (v 0 * (2 : DyadicRat) ^ (ex v).1) * (2 : DyadicRat) ^ (k - (ex v).1) := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le]
        _ = (a : DyadicRat) * (2 : DyadicRat) ^ (k - (ex v).1) := by rw [ha]
        _ = ((a * (2 : ℤ) ^ (k - (ex v).1) : ℤ) : DyadicRat) := by push_cast; rfl
    · refine ⟨b * (2 : ℤ) ^ (k - (ex v).1), ?_⟩
      rw [mkVec2_one, twoZpow_natCast]
      calc v 1 * (2 : DyadicRat) ^ k
          = (v 1 * (2 : DyadicRat) ^ (ex v).1) * (2 : DyadicRat) ^ (k - (ex v).1) := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le]
        _ = (b : DyadicRat) * (2 : DyadicRat) ^ (k - (ex v).1) := by rw [hb]
        _ = ((b * (2 : ℤ) ^ (k - (ex v).1) : ℤ) : DyadicRat) := by push_cast; rfl
  refine ⟨k, hint_fn, ?_, ⟨polytope_equiv_of_affineEquiv (scaleAffine2 (k : ℤ) (k : ℤ)) V⟩⟩
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  have h := hint_fn v hv
  rw [vecMul_scaleMat2] at h
  rw [scaleAffine2_apply]
  exact h

/-- Every right triangle `rightTriangle j m hj hm` is $\circ$-isomorphic to
`rightTriangle (oddPartNat j) (oddPartNat m)` with odd side lengths. -/
theorem rightTriangle_equiv_oddPart (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    Nonempty ((rightTriangle j m hj hm).carrier ≃∘
      (rightTriangle (oddPartNat j) (oddPartNat m)
        (oddPartNat_pos hj) (oddPartNat_pos hm)).carrier) := by
  obtain ⟨s, hs⟩ := exists_two_pow_mul_oddPartNat j
  obtain ⟨r, hr⟩ := exists_two_pow_mul_oddPartNat m
  let jo := oddPartNat j
  let mo := oddPartNat m
  have hs' : j = 2 ^ s * jo := hs
  have hr' : m = 2 ^ r * mo := hr
  let φ := scaleAffine2 (-(r : ℤ)) (-(s : ℤ))
  have hmap : (rightTriangle j m hj hm).map φ =
      rightTriangle jo mo (oddPartNat_pos hj) (oddPartNat_pos hm) := by
    apply DyadicTriangle.ext
    · rw [DyadicTriangle.map_A, rightTriangle_A, rightTriangle_A, scaleAffine2_apply,
        mkVec2_zero, mkVec2_one, zero_mul, zero_mul]
    · rw [DyadicTriangle.map_B, rightTriangle_B, rightTriangle_B, scaleAffine2_apply,
        mkVec2_zero, mkVec2_one, zero_mul]
      congr 1
      have hjs : (j : DyadicRat) = ((jo : DyadicRat) * twoZpow (s : ℤ)) := by
        rw [twoZpow_natCast]
        exact_mod_cast (by rw [hs', mul_comm]; push_cast; rfl :
          (j : ℤ) = (jo : ℤ) * (2 : ℤ) ^ s)
      rw [hjs, mul_assoc, twoZpow_self_mul_neg, mul_one]
    · rw [DyadicTriangle.map_C, rightTriangle_C, rightTriangle_C, scaleAffine2_apply,
        mkVec2_zero, mkVec2_one, zero_mul]
      congr 1
      have hmr : (m : DyadicRat) = ((mo : DyadicRat) * twoZpow (r : ℤ)) := by
        rw [twoZpow_natCast]
        exact_mod_cast (by rw [hr', mul_comm]; push_cast; rfl :
          (m : ℤ) = (mo : ℤ) * (2 : ℤ) ^ r)
      rw [hmr, mul_assoc, twoZpow_self_mul_neg, mul_one]
  exact ⟨hmap ▸ (rightTriangle j m hj hm).carrierEquivMap φ⟩

/-- Every `rightTriangle j m hj hm` satisfies `IsRightTriangle`. -/
theorem isRightTriangle_rightTriangle (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    IsRightTriangle (rightTriangle j m hj hm) :=
  ⟨oddPartNat j, oddPartNat m, oddPartNat_pos hj, oddPartNat_pos hm,
    oddPartNat_odd hj, oddPartNat_odd hm, rightTriangle_equiv_oddPart j m hj hm⟩

/-! ## Representative Classification Theorem (`T:classif`) -/

/-- Type (a) representative parameters: right triangles $T_{0,j,m,0}$ with $j, m$ odd and
$j \le m$. -/
def IsClassifTypeA (i j m n : ℕ) : Prop :=
  i = 0 ∧ n = 0 ∧ Odd j ∧ Odd m ∧ j ≤ m

/-- Definitional characterization of `IsClassifTypeA`. -/
theorem isClassifTypeA_def (i j m n : ℕ) :
    IsClassifTypeA i j m n ↔ i = 0 ∧ n = 0 ∧ Odd j ∧ Odd m ∧ j ≤ m :=
  Iff.rfl

/-- Type (b) representative parameters: hat triangles $T_{i,j,m,0}$ with $0 < i \le m/2$,
odd $j > 1$, and $\gcd(i, j) \neq j$. -/
def IsClassifTypeB (i j m n : ℕ) : Prop :=
  n = 0 ∧ 0 < i ∧ 2 * i ≤ m ∧ Odd j ∧ 1 < j ∧ Nat.gcd i j ≠ j

/-- Definitional characterization of `IsClassifTypeB`. -/
theorem isClassifTypeB_def (i j m n : ℕ) :
    IsClassifTypeB i j m n ↔
      n = 0 ∧ 0 < i ∧ 2 * i ≤ m ∧ Odd j ∧ 1 < j ∧ Nat.gcd i j ≠ j :=
  Iff.rfl

/-- Type (c) representative parameters: triangles $T_{i,j,m,n}$ with $i, n > 0$, $j \le m$,
$\gcd(i, j) \notin \{i, j, 1\}$, and $\gcd(m, n) \notin \{m, n, 1\}$. -/
def IsClassifTypeC (i j m n : ℕ) : Prop :=
  0 < i ∧ 0 < n ∧ j ≤ m ∧
    Nat.gcd i j ≠ i ∧ Nat.gcd i j ≠ j ∧ Nat.gcd i j ≠ 1 ∧
    Nat.gcd m n ≠ m ∧ Nat.gcd m n ≠ n ∧ Nat.gcd m n ≠ 1

/-- Definitional characterization of `IsClassifTypeC`. -/
theorem isClassifTypeC_def (i j m n : ℕ) :
    IsClassifTypeC i j m n ↔
      0 < i ∧ 0 < n ∧ j ≤ m ∧
        Nat.gcd i j ≠ i ∧ Nat.gcd i j ≠ j ∧ Nat.gcd i j ≠ 1 ∧
        Nat.gcd m n ≠ m ∧ Nat.gcd m n ≠ n ∧ Nat.gcd m n ≠ 1 :=
  Iff.rfl

private theorem mkVec2_zero_zero : mkVec2 0 0 = (0 : DyadicPlane) := by
  ext i; fin_cases i <;> simp [mkVec2_zero, mkVec2_one]

private theorem vecMul_mkMat2_eq (a b c d : DyadicRat) (v : DyadicPlane) :
    Matrix.vecMul v (mkMat2 a b c d) =
      mkVec2 (v 0 * a + v 1 * c) (v 0 * b + v 1 * d) := by
  ext idx
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  fin_cases idx <;> [rw [h0f]; rw [h1f]]
  · rw [vecMul_mkMat2_zero, mkVec2_zero]
  · rw [vecMul_mkMat2_one, mkVec2_one]

private theorem exists_affine_hat_form (T : DyadicTriangle) :
    ∃ (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (i₀ : ℤ) (j m₀ : ℕ),
      0 < j ∧ Odd j ∧ 0 < m₀ ∧
      φ T.A = mkVec2 0 0 ∧
      φ T.B = mkVec2 (i₀ : DyadicRat) (j : DyadicRat) ∧
      φ T.C = mkVec2 (m₀ : DyadicRat) 0 := by
  let φ₁ := trans_affineEquiv (-T.A)
  let T₁ := T.map φ₁
  have hT₁A : T₁.A = 0 := by simp [T₁, φ₁]
  obtain ⟨k₀, -, hint, -⟩ := corollary_fracint ({T₁.B, T₁.C} : Finset DyadicPlane)
  let φ₂ := scaleAffine2 (k₀ : ℤ) (k₀ : ℤ)
  let T₂ := T₁.map φ₂
  have hT₂A : T₂.A = 0 := by
    ext idx; fin_cases idx <;> simp [T₂, φ₂, hT₁A, mkVec2_zero, mkVec2_one]
  have hB₂_int : IsIntegralVec T₂.B := hint _ (Finset.mem_image_of_mem _ (by simp))
  have hC₂_int : IsIntegralVec T₂.C := hint _ (Finset.mem_image_of_mem _ (by simp))
  rw [isIntegralVec_iff_exists_intVec] at hB₂_int hC₂_int
  obtain ⟨bZ, hbZ⟩ := hB₂_int
  obtain ⟨cZ, hcZ⟩ := hC₂_int
  let x₁ := bZ 0; let y₁ := bZ 1; let x₂ := cZ 0; let y₂ := cZ 1
  have hC₂_ne : T₂.C ≠ 0 := fun h0 ↦ T₂.A_ne_C (hT₂A.trans h0.symm)
  have hxy₂_ne : x₂ ≠ 0 ∨ y₂ ≠ 0 := by
    by_contra h0; push Not at h0
    apply hC₂_ne
    rw [hcZ]
    ext idx; fin_cases idx <;> simp [x₂, y₂, h0.1, h0.2, intVec_apply]
  have hg_pos : 0 < Int.gcd x₂ y₂ := by
    by_contra hle
    have h0 := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hle)
    rcases hxy₂_ne with hx | hy <;> [exact hx h0.1; exact hy h0.2]
  obtain ⟨u, v, hcop, hx₂_eq, hy₂_eq⟩ := Int.exists_gcd_one hg_pos
  let g := Int.gcd x₂ y₂
  let a := Int.gcdA u v; let b := Int.gcdB u v
  have hbez : u * a + v * b = 1 := by
    have h := Int.gcd_eq_gcd_ab u v; rw [hcop] at h; exact h.symm
  have hdet_ax : (a : DyadicRat) * (u : DyadicRat) - (-v : DyadicRat) * (b : DyadicRat) = 1 := by
    have h1 : (a : DyadicRat) * (u : DyadicRat) - (-v : DyadicRat) * (b : DyadicRat) =
        ((u * a + v * b : ℤ) : DyadicRat) := by push_cast; ring
    rw [h1, hbez]; norm_cast
  let hunit_ax : IsUnit ((a : DyadicRat) * (u : DyadicRat) - (-v : DyadicRat) * (b : DyadicRat)) :=
    by rw [hdet_ax]; exact isUnit_one
  let φ₃ := dyadicAffineOfMatrix
    (mkGL2 (a : DyadicRat) (-v : DyadicRat) (b : DyadicRat) (u : DyadicRat) hunit_ax) 0
  let T₃ := T₂.map φ₃
  have hT₃A : T₃.A = mkVec2 0 0 := by
    change φ₃ T₂.A = mkVec2 0 0
    rw [hT₂A]
    dsimp [φ₃]
    rw [add_zero, vecMul_mkMat2_eq]
    simp only [Pi.zero_apply, zero_mul, add_zero]
  have hT₃C : T₃.C = mkVec2 (g : DyadicRat) 0 := by
    change φ₃ T₂.C = mkVec2 (g : DyadicRat) 0
    rw [hcZ]
    dsimp [φ₃]
    rw [add_zero, vecMul_mkMat2_eq, intVec_apply, intVec_apply]
    have hx₂' : x₂ = u * (g : ℤ) := hx₂_eq
    have hy₂' : y₂ = v * (g : ℤ) := hy₂_eq
    congr 1
    · have hid : x₂ * a + y₂ * b = (g : ℤ) := by
        calc x₂ * a + y₂ * b = (u * (g : ℤ)) * a + (v * (g : ℤ)) * b := by rw [hx₂', hy₂']
          _ = (g : ℤ) * (u * a + v * b) := by ring
          _ = (g : ℤ) := by rw [hbez, mul_one]
      calc (x₂ : DyadicRat) * (a : DyadicRat) + (y₂ : DyadicRat) * (b : DyadicRat)
          = ((x₂ * a + y₂ * b : ℤ) : DyadicRat) := by push_cast; rfl
        _ = ((g : ℤ) : DyadicRat) := by rw [hid]
        _ = (g : DyadicRat) := by norm_cast
    · have hid : x₂ * (-v) + y₂ * u = 0 := by
        calc x₂ * (-v) + y₂ * u = (u * (g : ℤ)) * (-v) + (v * (g : ℤ)) * u := by
              rw [hx₂', hy₂']
          _ = 0 := by ring
      calc (x₂ : DyadicRat) * (-v : DyadicRat) + (y₂ : DyadicRat) * (u : DyadicRat)
          = ((x₂ * (-v) + y₂ * u : ℤ) : DyadicRat) := by push_cast; rfl
        _ = 0 := by rw [hid]; norm_cast
  let i₀ : ℤ := x₁ * a + y₁ * b
  let j₀ : ℤ := x₁ * (-v) + y₁ * u
  have hT₃B : T₃.B = mkVec2 (i₀ : DyadicRat) (j₀ : DyadicRat) := by
    change φ₃ T₂.B = mkVec2 (i₀ : DyadicRat) (j₀ : DyadicRat)
    rw [hbZ]
    dsimp [φ₃]
    rw [add_zero, vecMul_mkMat2_eq, intVec_apply, intVec_apply]
    congr 1
    · dsimp [i₀, x₁, y₁]; push_cast; rfl
    · dsimp [j₀, x₁, y₁]; push_cast; rfl
  have hj₀_ne : j₀ ≠ 0 := by
    intro hj0
    apply T₃.noncollinear
    rw [det2_def, hT₃A, hT₃B, hT₃C, hj0]
    simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, Int.cast_zero,
      map_zero, map_natCast, sub_zero, mul_zero, zero_sub]
    ring
  let φ₄ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
    if j₀ < 0 then reflX_affineEquiv else AffineEquiv.refl DyadicRat DyadicPlane
  let j₁ : ℕ := j₀.natAbs
  have hj₁_pos : 0 < j₁ := Int.natAbs_pos.mpr hj₀_ne
  have hφ₄A : φ₄ T₃.A = mkVec2 0 0 := by
    by_cases hneg : j₀ < 0 <;> simp [φ₄, hneg, hT₃A, mkVec2_zero, mkVec2_one]
  have hφ₄C : φ₄ T₃.C = mkVec2 (g : DyadicRat) 0 := by
    by_cases hneg : j₀ < 0 <;> simp [φ₄, hneg, hT₃C, mkVec2_zero, mkVec2_one]
  have hφ₄B : φ₄ T₃.B = mkVec2 (i₀ : DyadicRat) (j₁ : DyadicRat) := by
    by_cases hneg : j₀ < 0
    · simp only [φ₄, hneg, ↓reduceIte, reflX_affineEquiv_apply, hT₃B, mkVec2_zero, mkVec2_one]
      have hj1 : -j₀ = (j₁ : ℤ) := (Int.ofNat_natAbs_of_nonpos hneg.le).symm
      rw [← Int.cast_neg, hj1]; rfl
    · simp only [φ₄, hneg, ↓reduceIte, AffineEquiv.coe_refl, id_eq, hT₃B]
      have hj1 : j₀ = (j₁ : ℤ) := (Int.natAbs_of_nonneg (not_lt.mp hneg)).symm
      rw [← Int.cast_natCast (R := DyadicRat), ← hj1]
  obtain ⟨s, hs⟩ := exists_two_pow_mul_oddPartNat j₁
  let j := oddPartNat j₁
  have hj_pos : 0 < j := oddPartNat_pos hj₁_pos
  have hj_odd : Odd j := oddPartNat_odd hj₁_pos
  let φ₅ := scaleAffine2 0 (-(s : ℤ))
  refine ⟨((φ₁.trans φ₂).trans φ₃).trans (φ₄.trans φ₅), i₀, j, g, hj_pos, hj_odd, hg_pos,
    ?_, ?_, ?_⟩
  · change φ₅ (φ₄ T₃.A) = mkVec2 0 0
    rw [hφ₄A]; simp [φ₅, mkVec2_zero, mkVec2_one]
  · change φ₅ (φ₄ T₃.B) = mkVec2 (i₀ : DyadicRat) (j : DyadicRat)
    rw [hφ₄B, scaleAffine2_apply, mkVec2_zero, mkVec2_one, twoZpow_zero, mul_one]
    congr 1
    have hjs : (j₁ : DyadicRat) = (j : DyadicRat) * (twoZpow (s : ℤ)) := by
      rw [twoZpow_natCast]
      exact_mod_cast (by rw [hs, mul_comm]; push_cast; rfl : (j₁ : ℤ) = (j : ℤ) * (2 : ℤ) ^ s)
    rw [hjs, mul_assoc, twoZpow_self_mul_neg, mul_one]
  · change φ₅ (φ₄ T₃.C) = mkVec2 (g : DyadicRat) 0
    rw [hφ₄C]; simp [φ₅, mkVec2_zero, mkVec2_one, twoZpow_zero]

/-- Theorem `T:classif`: every dyadic triangle $T$ is affinely equivalent (with $T.A \mapsto (0,0)$)
to a pointed triangle $T_{i,j,m,n}$ satisfying `IsPointedStdParams i j m n` and one of the
three classification types `IsClassifTypeA`, `IsClassifTypeB`, or `IsClassifTypeC`. -/
theorem theorem_classif (T : DyadicTriangle) :
    ∃ (i j m n : ℕ) (him : i < m) (hnj : n < j)
      (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane),
      φ T.A = 0 ∧
      φ '' T.carrier = (T_ijmn i j m n him hnj).carrier ∧
      Nonempty (T.carrier ≃∘ (T_ijmn i j m n him hnj).carrier) ∧
      IsPointedStdParams i j m n ∧
      (IsClassifTypeA i j m n ∨ IsClassifTypeB i j m n ∨ IsClassifTypeC i j m n) := by
  obtain ⟨φ, i₀, j, m₀, hj, hj_odd, hm₀, hA, hB, hC⟩ := exists_affine_hat_form T
  by_cases hdvd : (j : ℤ) ∣ i₀
  · let q : ℤ := i₀ / (j : ℤ)
    have hq : (j : ℤ) * q = i₀ := Int.mul_ediv_cancel' hdvd
    let φ_sh := dyadicAffineOfMatrix (mkGL2 1 0 (-q : DyadicRat) 1 (by norm_num)) 0
    obtain ⟨r, hr⟩ := exists_two_pow_mul_oddPartNat m₀
    let m₁ := oddPartNat m₀
    have hm₁_pos : 0 < m₁ := oddPartNat_pos hm₀
    have hm₁_odd : Odd m₁ := oddPartNat_odd hm₀
    let φ_sc := scaleAffine2 (-(r : ℤ)) 0
    let ψ := (φ.trans φ_sh).trans φ_sc
    have hψA : ψ T.A = mkVec2 0 0 := by
      change φ_sc (φ_sh (φ T.A)) = mkVec2 0 0
      rw [hA]
      dsimp [φ_sh]
      rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one, scaleAffine2_apply,
        mkVec2_zero, mkVec2_one]
      simp only [zero_mul, add_zero]
    have hψB : ψ T.B = mkVec2 0 (j : DyadicRat) := by
      change φ_sc (φ_sh (φ T.B)) = mkVec2 0 (j : DyadicRat)
      rw [hB]
      have hshB : φ_sh (mkVec2 (i₀ : DyadicRat) (j : DyadicRat)) =
          mkVec2 0 (j : DyadicRat) := by
        dsimp [φ_sh]
        rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one]
        congr 1
        · have hz : i₀ + (j : ℤ) * (-q) = 0 := by linarith
          calc (i₀ : DyadicRat) * 1 + (j : DyadicRat) * (-q : DyadicRat)
              = ((i₀ + (j : ℤ) * (-q) : ℤ) : DyadicRat) := by push_cast; ring
            _ = 0 := by rw [hz]; norm_cast
        · ring
      rw [hshB, scaleAffine2_apply, mkVec2_zero, mkVec2_one, zero_mul, twoZpow_zero, mul_one]
    have hψC : ψ T.C = mkVec2 (m₁ : DyadicRat) 0 := by
      change φ_sc (φ_sh (φ T.C)) = mkVec2 (m₁ : DyadicRat) 0
      rw [hC]
      have hshC : φ_sh (mkVec2 (m₀ : DyadicRat) 0) = mkVec2 (m₀ : DyadicRat) 0 := by
        dsimp [φ_sh]
        rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one]
        simp only [mul_one, zero_mul, add_zero, mul_zero]
      rw [hshC, scaleAffine2_apply, mkVec2_zero, mkVec2_one, zero_mul]
      congr 1
      have hm_eq : (m₀ : DyadicRat) = (m₁ : DyadicRat) * twoZpow (r : ℤ) := by
        rw [twoZpow_natCast]
        exact_mod_cast (by rw [hr, mul_comm]; push_cast; rfl :
          (m₀ : ℤ) = (m₁ : ℤ) * (2 : ℤ) ^ r)
      rw [hm_eq, mul_assoc, twoZpow_self_mul_neg, mul_one]
    by_cases hjm : j ≤ m₁
    · refine ⟨0, j, m₁, 0, hm₁_pos, hj, ψ, hψA.trans mkVec2_zero_zero, ?_, ?_, ?_, ?_⟩
      · have hmap : (T.map ψ).verts = (T_ijmn 0 j m₁ 0 hm₁_pos hj).verts := by
          rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
            DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
            hψA, hψB, hψC, T_ijmn_A, T_ijmn_B, T_ijmn_C]
          rfl
        rw [← T.carrier_map ψ, DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hmap]
      · exact ⟨(by
          have hmap : (T.map ψ).verts = (T_ijmn 0 j m₁ 0 hm₁_pos hj).verts := by
            rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
              DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
              hψA, hψB, hψC, T_ijmn_A, T_ijmn_B, T_ijmn_C]
            rfl
          have hc : (T.map ψ).carrier = (T_ijmn 0 j m₁ 0 hm₁_pos hj).carrier := by
            rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hmap]
          exact hc ▸ T.carrierEquivMap ψ)⟩
      · refine ⟨hm₁_pos, hj, ?_, ?_⟩
        · simpa [Nat.gcd_zero_left] using hm₁_odd
        · simpa [Nat.gcd_zero_right] using hj_odd
      · exact Or.inl ⟨rfl, rfl, hj_odd, hm₁_odd, hjm⟩
    · have hm₁j : m₁ ≤ j := (not_le.mp hjm).le
      let ψ' := ψ.trans reflDiag_affineEquiv
      have hψ'A : ψ' T.A = mkVec2 0 0 := by
        change reflDiag_affineEquiv (ψ T.A) = mkVec2 0 0
        rw [hψA, reflDiag_affineEquiv_apply, mkVec2_zero, mkVec2_one]
      have hψ'B : ψ' T.B = mkVec2 (j : DyadicRat) 0 := by
        change reflDiag_affineEquiv (ψ T.B) = mkVec2 (j : DyadicRat) 0
        rw [hψB, reflDiag_affineEquiv_apply, mkVec2_zero, mkVec2_one]
      have hψ'C : ψ' T.C = mkVec2 0 (m₁ : DyadicRat) := by
        change reflDiag_affineEquiv (ψ T.C) = mkVec2 0 (m₁ : DyadicRat)
        rw [hψC, reflDiag_affineEquiv_apply, mkVec2_zero, mkVec2_one]
      refine ⟨0, m₁, j, 0, hj, hm₁_pos, ψ', hψ'A.trans mkVec2_zero_zero, ?_, ?_, ?_, ?_⟩
      · have hmap : (T.map ψ').verts = (T_ijmn 0 m₁ j 0 hj hm₁_pos).verts := by
          rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
            DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
            hψ'A, hψ'B, hψ'C, T_ijmn_A, T_ijmn_B, T_ijmn_C]
          ext p; simp only [Nat.cast_zero, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [← T.carrier_map ψ', DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hmap]
      · exact ⟨(by
          have hmap : (T.map ψ').verts = (T_ijmn 0 m₁ j 0 hj hm₁_pos).verts := by
            rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
              DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
              hψ'A, hψ'B, hψ'C, T_ijmn_A, T_ijmn_B, T_ijmn_C]
            ext p; simp only [Nat.cast_zero, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hc : (T.map ψ').carrier = (T_ijmn 0 m₁ j 0 hj hm₁_pos).carrier := by
            rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hmap]
          exact hc ▸ T.carrierEquivMap ψ')⟩
      · refine ⟨hj, hm₁_pos, ?_, ?_⟩
        · simpa [Nat.gcd_zero_left] using hj_odd
        · simpa [Nat.gcd_zero_right] using hm₁_odd
      · exact Or.inl ⟨rfl, rfl, hm₁_odd, hj_odd, hm₁j⟩
  · have hj_gt1 : 1 < j := by
      have hj_ne1 : j ≠ 1 := fun h1 ↦ hdvd (by rw [h1, Nat.cast_one]; exact one_dvd i₀)
      omega
    let k : ℕ := 4 * j
    let m' : ℕ := 2 ^ k * m₀
    have hk_bound : 4 * j ≤ m' := by
      have hpow : 4 * j ≤ 2 ^ k := Nat.lt_two_pow_self.le
      exact le_trans hpow (Nat.le_mul_of_pos_right (2 ^ k) hm₀)
    let r : ℤ := ((2 : ℤ) ^ k * i₀) % (j : ℤ)
    have hj_z_pos : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hj_z_pos.ne'
    have hr_lt : r < (j : ℤ) := Int.emod_lt_of_pos _ hj_z_pos
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      have hdvd_mul : (j : ℤ) ∣ (2 : ℤ) ^ k * i₀ := Int.dvd_of_emod_eq_zero hr0
      have hcop_nat : Nat.Coprime (2 ^ k) j := (Nat.coprime_two_left.mpr hj_odd).pow_left k
      have hcop_int : IsCoprime ((2 : ℤ) ^ k) (j : ℤ) := by
        exact_mod_cast hcop_nat.isCoprime
      exact hdvd (hcop_int.symm.dvd_of_dvd_mul_left hdvd_mul)
    have hr_pos : 0 < r.toNat := by omega
    have hr_lt_nat : r.toNat < j := by omega
    let i' : ℕ := if Odd r.toNat then r.toNat else r.toNat + j
    have hi'_odd : Odd i' := by
      dsimp [i']
      split_ifs with hodd
      · exact hodd
      · exact (Nat.not_odd_iff_even.mp hodd).add_odd hj_odd
    have hi'_pos : 0 < i' := by
      dsimp [i']; split_ifs <;> omega
    have hi'_lt_2j : i' < 2 * j := by
      dsimp [i']; split_ifs <;> omega
    have h2i'_le : 2 * i' ≤ m' := by omega
    have hi'_lt : i' < m' := by omega
    have hgcd_ne : Nat.gcd i' j ≠ j := by
      intro hg
      have hji' : j ∣ i' := hg ▸ Nat.gcd_dvd_left i' j
      have hjr : j ∣ r.toNat := by
        dsimp [i'] at hji'
        split_ifs at hji'
        · exact hji'
        · exact (Nat.dvd_add_self_right.mp hji')
      exact Nat.not_dvd_of_pos_of_lt hr_pos hr_lt_nat hjr
    have hdvd_diff : (j : ℤ) ∣ (i' : ℤ) - (2 : ℤ) ^ k * i₀ := by
      have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hdiv_r : (j : ℤ) ∣ (r.toNat : ℤ) - (2 : ℤ) ^ k * i₀ := by
        rw [hr_cast]
        refine ⟨-(((2 : ℤ) ^ k * i₀) / (j : ℤ)), ?_⟩
        linarith [Int.emod_def ((2 : ℤ) ^ k * i₀) (j : ℤ)]
      dsimp [i']
      split_ifs
      · exact hdiv_r
      · push_cast
        rw [show (r.toNat : ℤ) + (j : ℤ) - (2 : ℤ) ^ k * i₀ =
          ((r.toNat : ℤ) - (2 : ℤ) ^ k * i₀) + (j : ℤ) by ring]
        exact dvd_add hdiv_r dvd_rfl
    let c : ℤ := ((i' : ℤ) - (2 : ℤ) ^ k * i₀) / (j : ℤ)
    have hc_eq : (2 : ℤ) ^ k * i₀ + (j : ℤ) * c = (i' : ℤ) := by
      have h := Int.mul_ediv_cancel' hdvd_diff
      dsimp [c]; linarith
    let hunit_b : IsUnit (twoZpow (k : ℤ) * 1 - 0 * (c : DyadicRat)) := by
      rw [mul_one, zero_mul, sub_zero]; exact isUnit_twoZpow (k : ℤ)
    let φ_b := dyadicAffineOfMatrix (mkGL2 (twoZpow (k : ℤ)) 0 (c : DyadicRat) 1 hunit_b) 0
    let ψ := φ.trans φ_b
    have hψA : ψ T.A = mkVec2 0 0 := by
      change φ_b (φ T.A) = mkVec2 0 0
      rw [hA]
      dsimp [φ_b]
      rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one]
      simp only [zero_mul, add_zero]
    have hψB : ψ T.B = mkVec2 (i' : DyadicRat) (j : DyadicRat) := by
      change φ_b (φ T.B) = mkVec2 (i' : DyadicRat) (j : DyadicRat)
      rw [hB]
      dsimp [φ_b]
      rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one, mul_zero, zero_add, mul_one,
        twoZpow_natCast]
      congr 1
      calc (i₀ : DyadicRat) * (2 : DyadicRat) ^ k + (j : DyadicRat) * (c : DyadicRat)
          = (((2 : ℤ) ^ k * i₀ + (j : ℤ) * c : ℤ) : DyadicRat) := by push_cast; ring
        _ = ((i' : ℤ) : DyadicRat) := by rw [hc_eq]
        _ = (i' : DyadicRat) := by norm_cast
    have hψC : ψ T.C = mkVec2 (m' : DyadicRat) 0 := by
      change φ_b (φ T.C) = mkVec2 (m' : DyadicRat) 0
      rw [hC]
      dsimp [φ_b]
      rw [add_zero, vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one, twoZpow_natCast]
      congr 1
      · dsimp [m']; push_cast; ring
      · ring
    have hmap : (T.map ψ).verts = (T_ijmn i' j m' 0 hi'_lt hj).verts := by
      rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
        DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
        hψA, hψB, hψC, T_ijmn_A, T_ijmn_B, T_ijmn_C]
      rfl
    have hc : (T.map ψ).carrier = (T_ijmn i' j m' 0 hi'_lt hj).carrier := by
      rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hmap]
    refine ⟨i', j, m', 0, hi'_lt, hj, ψ, hψA.trans mkVec2_zero_zero, ?_, ?_, ?_, ?_⟩
    · rw [← T.carrier_map ψ, hc]
    · exact ⟨hc ▸ T.carrierEquivMap ψ⟩
    · refine ⟨hi'_lt, hj, hi'_odd.of_dvd_nat (Nat.gcd_dvd_left i' m'), ?_⟩
      simpa [Nat.gcd_zero_right] using hj_odd
    · exact Or.inr (Or.inl ⟨rfl, hi'_pos, h2i'_le, hj_odd, hj_gt1, hgcd_ne⟩)

/-- Sanity witness confirming `IsClassifTypeC` is jointly inhabited with `IsPointedStdParams`
on a concrete pointed triangle $T_{6,15,25,10}$. -/
theorem exists_classifTypeC_witness :
    ∃ (i j m n : ℕ), IsPointedStdParams i j m n ∧ IsClassifTypeC i j m n := by
  refine ⟨6, 15, 25, 10, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h1 : Nat.gcd 6 25 = 1 := by decide
      rw [h1]; exact by decide
    · have h2 : Nat.gcd 15 10 = 5 := by decide
      rw [h2]; exact by decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    have h1 : Nat.gcd 6 15 = 3 := by decide
    have h2 : Nat.gcd 25 10 = 5 := by decide
    rw [h1, h2]; decide

end Papers.arxiv_2510_05467
