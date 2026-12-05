module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16638.KoLiuModel
import Mathlib.Tactic.FinCases

/-!
# Examples of Linear Commuting Maps on the Heisenberg Algebra

Formalization in Lean with standard axioms of Examples 2.1 and 2.2
from Section 2 of Jordan Bounds and Ellis Edinkrah, *Commuting maps on the Heisenberg algebra*
(`arXiv:2511.16638`), built on canonical carriers from `PaperLib`, together with exact
characterizations of when they admit standard or Ko–Liu form and a counterexample over `ℚ` at
`n = 4`.

## Main declarations

- **Example 2.1**: `example21Map`, `example21Map_def`,
  `example21Map_eq_heisenbergKoLiuNu`, `isCommutingMap_example21Map`,
  `hasLinearHeisenbergKoLiuForm_example21Map`, `example21Map_three_hasLinearStandardForm`,
  `hasLinearStandardForm_example21Map_iff`
- **Example 2.2**: `example22Matrix`, `example22Matrix_def`,
  `isHeisenbergMatrix_example22Matrix`, `example22Map`, `coe_example22Map_apply`,
  `isCommutingMap_example22Map`, `hasLinearStandardForm_example22Map_iff`,
  `hasLinearHeisenbergKoLiuForm_example22Map_iff`, `example22Map_const_hasLinearStandardForm`,
  `exists_example22_four_rat_not_standard_not_koLiu`

## Source correspondence

- `heisenberg3.tex`:
  - Example 2.1 (`\label{hn1}`, lines 113–115) — `example21Map`, `example21Map_def`,
    `example21Map_eq_heisenbergKoLiuNu`, `isCommutingMap_example21Map`,
    `hasLinearHeisenbergKoLiuForm_example21Map`, `example21Map_three_hasLinearStandardForm`,
    `hasLinearStandardForm_example21Map_iff`
  - Example 2.2 (`\label{hn2}`, lines 118–122) — `example22Matrix`, `example22Matrix_def`,
    `isHeisenbergMatrix_example22Matrix`, `example22Map`, `coe_example22Map_apply`,
    `isCommutingMap_example22Map`, `hasLinearStandardForm_example22Map_iff`,
    `hasLinearHeisenbergKoLiuForm_example22Map_iff`, `example22Map_const_hasLinearStandardForm`,
    `exists_example22_four_rat_not_standard_not_koLiu`

## Formalization notes

- **Example 2.1 (`\label{hn1}`, line 114 of `arXiv:2511.16638v1`)**: The source remarks that $r$ is
  of standard form only for $a = 0$. This holds for all $n \ge 4$
  (`hasLinearStandardForm_example21Map_iff`), whereas at $n = 3$ one has $e_{1, n-1} = e_{1, 2}$
  and $e_{2, n} = e_{2, 3}$, so $r(X) = a X - a x_{1, 3} e_{1, 3}$ has linear standard form for
  every $a \in F$ (`example21Map_three_hasLinearStandardForm`).
- **Example 2.2 (`\label{hn2}`, line 121 of `arXiv:2511.16638v1`)**: The source remarks that $g$
  aligns with the standard form or Theorem 1.1 only if $a_1 = a_2 = \cdots = a_{n-1}$. Because
  $e_{1, n}$ is central in $\mathcal{H}_n(F)$, the coefficient $a_{n-1}$ only shifts the central
  map $\mu$, so $g$ has linear standard form (and linear Ko–Liu form) if and only if
  $a_1 = a_2 = \cdots = a_{n-2}$ (`hasLinearStandardForm_example22Map_iff`,
  `hasLinearHeisenbergKoLiuForm_example22Map_iff`).
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

section Example21

/-- Example 2.1: `r(X) = a * X_{1,2} • e_{1, n-1} + a * X_{n-1,n} • e_{2, n}` on
`Matrix.heisenbergSubalgebra n F` (`3 ≤ n`). -/
def example21Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    (a * (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨1, by omega⟩) •
        Matrix.heisenbergRowUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          (by simp; omega : 0 < (⟨n - 2, by omega⟩ : Fin n).1 ∧
            (⟨n - 2, by omega⟩ : Fin n).1 + 1 < n)) +
      (a * (X : Matrix (Fin n) (Fin n) F) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) •
        Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          (by simp; omega : 0 < (⟨1, by omega⟩ : Fin n).1 ∧
            (⟨1, by omega⟩ : Fin n).1 + 1 < n))
  map_add' X Y := by
    simp only [NonUnitalSubalgebra.coe_add, Matrix.add_apply, mul_add, add_smul]
    abel
  map_smul' c X := by
    simp only [NonUnitalSubalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, smul_smul]
    ring_nf

theorem example21Map_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F)
    (X : Matrix.heisenbergSubalgebra n F) :
    example21Map hn a X =
      (a * (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ ⟨1, by omega⟩) •
          Matrix.heisenbergRowUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
            (by simp; omega : 0 < (⟨n - 2, by omega⟩ : Fin n).1 ∧
              (⟨n - 2, by omega⟩ : Fin n).1 + 1 < n)) +
        (a * (X : Matrix (Fin n) (Fin n) F) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) •
          Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr
            (by simp; omega : 0 < (⟨1, by omega⟩ : Fin n).1 ∧
              (⟨1, by omega⟩ : Fin n).1 + 1 < n)) := by
  unfold example21Map; rfl

/-- Identify `example21Map hn a` with the restricted Ko–Liu map `heisenbergKoLiuNu hn a`. -/
theorem example21Map_eq_heisenbergKoLiuNu {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F) :
    example21Map hn a = heisenbergKoLiuNu hn a := by
  ext X
  rw [example21Map_def, heisenbergKoLiuNu_eq_smul_eRow_add_eCol]

/-- Example 2.1: `example21Map hn a` is a commuting `F`-linear map on
`Matrix.heisenbergSubalgebra n F` for every `a : F`. -/
theorem isCommutingMap_example21Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : F) :
    NonAssocRing.IsCommutingMap (example21Map hn a) := by
  rw [example21Map_eq_heisenbergKoLiuNu]
  exact isCommutingMap_heisenbergKoLiuNu hn a

/-- Example 2.1: `example21Map hn a` aligns with the Ko–Liu form (with scalar `0`)
for every `a : F`. -/
theorem hasLinearHeisenbergKoLiuForm_example21Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : F) : HasLinearHeisenbergKoLiuForm hn (example21Map hn a) := by
  rw [example21Map_eq_heisenbergKoLiuNu, hasLinearHeisenbergKoLiuForm_iff]
  refine ⟨0, a, 0, fun X ↦ ?_⟩
  simp

/-- At `n = 3`, `example21Map` has linear standard form for *every* `a : F`, since
`r(X) = a • X - (a * X_{0, 2}) • e_{0, 2}`. -/
theorem example21Map_three_hasLinearStandardForm {F : Type*} [CommRing F] (a : F) :
    HasLinearStandardForm (example21Map (by decide : 3 ≤ 3) a) := by
  have hn3 : 3 ≤ 3 := by decide
  have hn2 : 2 ≤ 3 := by decide
  rw [hasLinearStandardForm_iff]
  refine ⟨a, {
    toFun := fun X ↦ ⟨(-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2,
      (Matrix.mem_center_heisenbergSubalgebra_iff hn2).mpr fun k hk ↦ by
        have hk' := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
        have hk1 : k = 1 := Fin.ext (by simp; omega)
        subst hk1
        simp only [NonUnitalSubalgebra.coe_smul, Matrix.smul_apply,
          Matrix.coe_heisenbergCornerUnit, Matrix.single_apply, Fin.ext_iff, smul_eq_mul]
        norm_num⟩
    map_add' := fun X Y ↦ Subtype.ext <| by
      change (-a * (X.1 + Y.1) 0 2) • Matrix.heisenbergCornerUnit hn2 =
        (-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2 +
          (-a * Y.1 0 2) • Matrix.heisenbergCornerUnit hn2
      simp only [Matrix.add_apply, mul_add, add_smul]
    map_smul' := fun r X ↦ Subtype.ext <| by
      change (-a * (r • X.1) 0 2) • Matrix.heisenbergCornerUnit hn2 =
        r • ((-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2)
      simp only [Matrix.smul_apply, smul_eq_mul, smul_smul]; ring_nf }, fun X ↦ ?_⟩
  rw [heisenbergAlgebra_ext_iff hn2]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hi1 : i = 1 := by
      have := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      fin_cases i <;> simp at this ⊢
    subst hi1
    change (example21Map hn3 a X).1 0 1 =
      (a • X).1 0 1 + ((-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2).1 0 1
    rw [example21Map_def]
    simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit,
      Matrix.coe_heisenbergCornerUnit, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    norm_num
  · have hi1 : i = 1 := by
      have := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      fin_cases i <;> simp at this ⊢
    subst hi1
    change (example21Map hn3 a X).1 1 2 =
      (a • X).1 1 2 + ((-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2).1 1 2
    rw [example21Map_def]
    simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit,
      Matrix.coe_heisenbergCornerUnit, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    norm_num
  · change (example21Map hn3 a X).1 0 2 =
      (a • X).1 0 2 + ((-a * X.1 0 2) • Matrix.heisenbergCornerUnit hn2).1 0 2
    rw [example21Map_def]
    simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit,
      Matrix.coe_heisenbergCornerUnit, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    norm_num

/-- Example 2.1: for `4 ≤ n` and any commutative ring `F`, `example21Map hn a` has
linear standard form if and only if `a = 0`. -/
theorem hasLinearStandardForm_example21Map_iff {n : ℕ} {F : Type*} [CommRing F]
    (hn : 4 ≤ n) (a : F) :
    HasLinearStandardForm (example21Map (by omega : 3 ≤ n) a) ↔ a = 0 := by
  rw [hasLinearStandardForm_iff]
  refine ⟨fun ⟨c, μ, h⟩ ↦ ?_, ?_⟩
  · have hk1 : (⟨1, by omega⟩ : Fin n) ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp; omega)
    have hkn2 : (⟨n - 2, by omega⟩ : Fin n) ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp; omega)
    have h1 := congrFun (congrFun (congrArg Subtype.val
      (h (Matrix.heisenbergRowUnit hk1))) ⟨0, by omega⟩) ⟨n - 2, by omega⟩
    have hμ1 : (μ (Matrix.heisenbergRowUnit hk1) : Matrix.heisenbergSubalgebra n F).1
        ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = 0 :=
      ((Matrix.mem_center_heisenbergSubalgebra_iff (by omega : 2 ≤ n)).mp
        (μ (Matrix.heisenbergRowUnit hk1)).2 ⟨n - 2, by omega⟩ hkn2).1
    rw [example21Map_def] at h1
    simp only [NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit, Matrix.add_apply,
      Matrix.smul_apply, Matrix.single_apply, Fin.ext_iff, smul_eq_mul, hμ1] at h1
    have h0n2 : (0 : ℕ) ≠ n - 2 := by omega
    have h1n2 : (1 : ℕ) ≠ n - 2 := by omega
    simp only [h0n2, h1n2, Nat.one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      mul_one, mul_zero, add_zero] at h1
    exact h1
  · rintro rfl
    refine ⟨0, 0, fun X ↦ ?_⟩
    ext i j
    rw [example21Map_def]
    simp

end Example21

section Example22

/-- Underlying matrix of Example 2.2 scaling row entries `(0, j)` (`0 < j`) by
`a (j - 1)` and column entries `(i, n - 1)` (`0 < i < n - 1`) by `a (i - 1)`. -/
def example22Matrix {n : ℕ} {F : Type*} [CommRing F] (_hn : 3 ≤ n) (a : Fin (n - 1) → F)
    (X : Matrix.heisenbergSubalgebra n F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ 0 < j.1 then
      a ⟨j.1 - 1, by have := j.isLt; omega⟩ * (X : Matrix (Fin n) (Fin n) F) i j
    else if i.1 + 1 < n ∧ j.1 + 1 = n then
      a ⟨i.1 - 1, by have := i.isLt; omega⟩ * (X : Matrix (Fin n) (Fin n) F) i j
    else 0

theorem example22Matrix_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : Fin (n - 1) → F) (X : Matrix.heisenbergSubalgebra n F) :
    example22Matrix hn a X =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ 0 < j.1 then
          a ⟨j.1 - 1, by have := j.isLt; omega⟩ * (X : Matrix (Fin n) (Fin n) F) i j
        else if i.1 + 1 < n ∧ j.1 + 1 = n then
          a ⟨i.1 - 1, by have := i.isLt; omega⟩ * (X : Matrix (Fin n) (Fin n) F) i j
        else 0 := by
  unfold example22Matrix; rfl

/-- `example22Matrix hn a X` is an associative Heisenberg matrix. -/
theorem isHeisenbergMatrix_example22Matrix {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : Fin (n - 1) → F) (X : Matrix.heisenbergSubalgebra n F) :
    (example22Matrix hn a X).IsHeisenbergMatrix := by
  refine ⟨Matrix.isStrictlyUpperTriangular_iff_le.mpr fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have hij' : j.1 ≤ i.1 := Fin.le_def.mp hij
    simp only [example22Matrix_def, Matrix.of_apply]
    split_ifs <;> first | exfalso; omega | rfl
  · simp only [example22Matrix_def, Matrix.of_apply]
    split_ifs <;> first | exfalso; omega | rfl

/-- Example 2.2: the `F`-linear map `g : ℋ_n(F) →ₗ[F] ℋ_n(F)` scaling
`x_{1, k+1}` and `x_{k+1, n}` by `a_k` (`1 ≤ k ≤ n - 2`) and `x_{1, n}` by `a_{n-1}`. -/
def example22Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n) (a : Fin (n - 1) → F) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    ⟨example22Matrix hn a X,
      Matrix.mem_heisenbergSubalgebra_iff.mpr (isHeisenbergMatrix_example22Matrix hn a X)⟩
  map_add' X Y := Subtype.ext <| Matrix.ext fun i j ↦ by
    change example22Matrix hn a (X + Y) i j =
      example22Matrix hn a X i j + example22Matrix hn a Y i j
    simp only [example22Matrix_def, Matrix.of_apply, NonUnitalSubalgebra.coe_add, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c X := Subtype.ext <| Matrix.ext fun i j ↦ by
    change example22Matrix hn a (c • X) i j = c • example22Matrix hn a X i j
    simp only [example22Matrix_def, Matrix.of_apply, NonUnitalSubalgebra.coe_smul,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp, grind =]
theorem coe_example22Map_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : Fin (n - 1) → F) (X : Matrix.heisenbergSubalgebra n F) :
    (example22Map hn a X : Matrix (Fin n) (Fin n) F) = example22Matrix hn a X := by
  unfold example22Map; rfl

/-- Example 2.2: `example22Map hn a` is a commuting `F`-linear map on
`Matrix.heisenbergSubalgebra n F` for every tuple `a : Fin (n - 1) → F`. -/
theorem isCommutingMap_example22Map {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a : Fin (n - 1) → F) : NonAssocRing.IsCommutingMap (example22Map hn a) := by
  rw [NonAssocRing.isCommutingMap_iff]
  intro X
  rw [Matrix.heisenbergSubalgebra_mul_eq_smul_corner (by omega : 2 ≤ n),
    Matrix.heisenbergSubalgebra_mul_eq_smul_corner (by omega : 2 ≤ n)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
  have hp1 : (0 : ℕ) = 0 ∧ 0 < k.1 := ⟨rfl, hk'.1⟩
  have hp2 : ¬(k.1 = 0 ∧ 0 < n - 1) := by omega
  have hp3 : k.1 + 1 < n ∧ n - 1 + 1 = n := ⟨hk'.2, by omega⟩
  simp only [coe_example22Map_apply, example22Matrix_def, Matrix.of_apply, hp1, hp2, hp3,
    and_self, ↓reduceIte]
  ring

/-- Sharp characterization of standard form for Example 2.2: over any commutative
ring `F` (`3 ≤ n`), `example22Map hn a` has linear standard form if and only if
`a_1 = a_2 = ⋯ = a_{n-2}` (regardless of the corner multiplier `a_{n-1}`). -/
theorem hasLinearStandardForm_example22Map_iff {n : ℕ} {F : Type*} [CommRing F]
    (hn : 3 ≤ n) (a : Fin (n - 1) → F) :
    HasLinearStandardForm (example22Map hn a) ↔
      ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → a k = a ⟨0, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  rw [hasLinearStandardForm_iff]
  refine ⟨fun ⟨c, μ, h⟩ k hk ↦ ?_, fun hconst ↦ ?_⟩
  · let idx : Fin n := ⟨k.1 + 1, by omega⟩
    have hidx0 : 0 < idx.1 := by simp [idx]
    have hidxn : idx.1 + 1 < n := by simp [idx]; omega
    have hidx_mem : idx ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨hidx0, hidxn⟩
    have h1_mem : (⟨1, by omega⟩ : Fin n) ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp; omega)
    have hrow := congrFun (congrFun (congrArg Subtype.val
      (h (Matrix.heisenbergRowUnit hidx_mem))) z0) idx
    have h1 := congrFun (congrFun (congrArg Subtype.val
      (h (Matrix.heisenbergRowUnit h1_mem))) z0) ⟨1, by omega⟩
    have hμ_row : (μ (Matrix.heisenbergRowUnit hidx_mem) : Matrix.heisenbergSubalgebra n F).1
        z0 idx = 0 :=
      ((Matrix.mem_center_heisenbergSubalgebra_iff (by omega : 2 ≤ n)).mp
        (μ (Matrix.heisenbergRowUnit hidx_mem)).2 idx hidx_mem).1
    have hμ_1 : (μ (Matrix.heisenbergRowUnit h1_mem) : Matrix.heisenbergSubalgebra n F).1
        z0 ⟨1, by omega⟩ = 0 :=
      ((Matrix.mem_center_heisenbergSubalgebra_iff (by omega : 2 ≤ n)).mp
        (μ (Matrix.heisenbergRowUnit h1_mem)).2 ⟨1, by omega⟩ h1_mem).1
    have hp_k : z0.1 = 0 ∧ 0 < idx.1 := ⟨by simp [z0], hidx0⟩
    have hp_1 : z0.1 = 0 ∧ 0 < (1 : ℕ) := ⟨by simp [z0], by omega⟩
    simp only [coe_example22Map_apply, example22Matrix_def, Matrix.of_apply,
      NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
      Matrix.coe_heisenbergRowUnit, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Fin.ext_iff, smul_eq_mul, hp_k, hp_1,
      ↓reduceIte, hμ_row, hμ_1, z0, and_self, mul_one, add_zero] at hrow h1
    have hidx_eq : (⟨idx.1 - 1, by have := idx.isLt; omega⟩ : Fin (n - 1)) = k :=
      Fin.ext (by simp [idx])
    have h0_eq : (⟨1 - 1, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := rfl
    rw [hidx_eq] at hrow
    rw [h0_eq] at h1
    exact hrow.trans h1.symm
  · let a0 : F := a ⟨0, by omega⟩
    let alast : F := a ⟨n - 2, by omega⟩
    refine ⟨a0, {
      toFun := fun X ↦ ⟨((alast - a0) * X.1 z0 zn) •
        Matrix.heisenbergCornerUnit (by omega : 2 ≤ n),
        (Matrix.mem_center_heisenbergSubalgebra_iff (by omega : 2 ≤ n)).mpr fun k hk ↦ by
          have hk' := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
          have hk0 : (⟨0, by omega⟩ : Fin n) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hkn : (⟨n - 1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [Matrix.coe_heisenbergCornerUnit, hk0, hkn]⟩
      map_add' := fun X Y ↦ Subtype.ext <| by
        change ((alast - a0) * (X.1 + Y.1) z0 zn) •
            Matrix.heisenbergCornerUnit (by omega : 2 ≤ n) =
          ((alast - a0) * X.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n) +
            ((alast - a0) * Y.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n)
        simp only [Matrix.add_apply, mul_add, add_smul]
      map_smul' := fun r X ↦ Subtype.ext <| by
        change ((alast - a0) * (r • X.1) z0 zn) •
            Matrix.heisenbergCornerUnit (by omega : 2 ≤ n) =
          r • (((alast - a0) * X.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n))
        simp only [Matrix.smul_apply, smul_eq_mul, smul_smul]; ring_nf }, fun X ↦ ?_⟩
    rw [heisenbergAlgebra_ext_iff (by omega : 2 ≤ n)]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      have hidx : a ⟨i.1 - 1, by have := i.isLt; omega⟩ = a0 :=
        hconst ⟨i.1 - 1, by have := i.isLt; omega⟩ (by simp; omega)
      change example22Matrix hn a X z0 i =
        (a0 • X).1 z0 i +
          (((alast - a0) * X.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n)).1 z0 i
      have hp : z0.1 = 0 ∧ 0 < i.1 := ⟨by simp [z0], hi'.1⟩
      have hne : n - 1 ≠ i.1 := by omega
      simp only [example22Matrix_def, Matrix.of_apply, NonUnitalSubalgebra.coe_smul,
        Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply, Fin.ext_iff,
        smul_eq_mul, z0, zn, hp, and_self, ↓reduceIte, hne, and_false, mul_zero, add_zero, hidx]
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      have hidx : a ⟨i.1 - 1, by have := i.isLt; omega⟩ = a0 :=
        hconst ⟨i.1 - 1, by have := i.isLt; omega⟩ (by simp; omega)
      change example22Matrix hn a X i zn =
        (a0 • X).1 i zn +
          (((alast - a0) * X.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n)).1 i zn
      have hp1 : ¬(i.1 = 0 ∧ 0 < zn.1) := by simp [zn]; omega
      have hp2 : i.1 + 1 < n ∧ zn.1 + 1 = n := ⟨hi'.2, by simp [zn]; omega⟩
      have hne : (0 : ℕ) ≠ i.1 := by omega
      simp only [example22Matrix_def, Matrix.of_apply, NonUnitalSubalgebra.coe_smul,
        Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply, Fin.ext_iff,
        smul_eq_mul, z0, zn, hp1, hp2, and_self, ↓reduceIte, hne, false_and, mul_zero, add_zero,
        hidx]
    · change example22Matrix hn a X z0 zn =
        (a0 • X).1 z0 zn +
          (((alast - a0) * X.1 z0 zn) • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n)).1 z0 zn
      have hp : z0.1 = 0 ∧ 0 < zn.1 := ⟨by simp [z0], by simp [zn]; omega⟩
      have hidx_last : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [example22Matrix_def, Matrix.of_apply, NonUnitalSubalgebra.coe_smul,
        Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        z0, zn, hp, and_self, ↓reduceIte, mul_one, hidx_last, alast]
      ring

/-- Sharp characterization of Ko–Liu form on `Matrix.heisenbergSubalgebra n F` for Example 2.2:
over any commutative ring `F` (`3 ≤ n`), `example22Map hn a` has
`HasLinearHeisenbergKoLiuForm hn` if and only if `a_1 = a_2 = ⋯ = a_{n-2}`. -/
theorem hasLinearHeisenbergKoLiuForm_example22Map_iff {n : ℕ} {F : Type*} [CommRing F]
    (hn : 3 ≤ n) (a : Fin (n - 1) → F) :
    HasLinearHeisenbergKoLiuForm hn (example22Map hn a) ↔
      ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → a k = a ⟨0, by omega⟩ := by
  refine ⟨fun hf ↦ ?_, fun hconst ↦
    ((hasLinearStandardForm_example22Map_iff hn a).mpr hconst).hasLinearHeisenbergKoLiuForm hn⟩
  rcases hasLinearHeisenbergKoLiuForm_iff.mp hf with ⟨c, α, μ, h⟩
  by_cases hn4 : 4 ≤ n
  · have hk1 : (⟨1, by omega⟩ : Fin n) ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp; omega)
    have hkn2 : (⟨n - 2, by omega⟩ : Fin n) ∈ Matrix.heisenbergInteriorFinset n :=
      Matrix.mem_heisenbergInteriorFinset_iff.mpr (by simp; omega)
    have hα0 : α = 0 := by
      have h1 := congrFun (congrFun (congrArg Subtype.val
        (h (Matrix.heisenbergRowUnit hk1))) ⟨0, by omega⟩) ⟨n - 2, by omega⟩
      have hμ1 : (μ (Matrix.heisenbergRowUnit hk1) : Matrix.heisenbergSubalgebra n F).1
          ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = 0 :=
        ((Matrix.mem_center_heisenbergSubalgebra_iff (by omega : 2 ≤ n)).mp
          (μ (Matrix.heisenbergRowUnit hk1)).2 ⟨n - 2, by omega⟩ hkn2).1
      rw [coe_example22Map_apply, NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_add,
        NonUnitalSubalgebra.coe_smul, heisenbergKoLiuNu_eq_smul_eRow_add_eCol,
        NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul, NonUnitalSubalgebra.coe_smul,
        Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, hμ1, example22Matrix_def, Matrix.of_apply,
        Matrix.coe_heisenbergRowUnit, Matrix.coe_heisenbergColUnit,
        Matrix.single_apply, Matrix.single_apply, Matrix.single_apply] at h1
      have hcond : (0 : ℕ) = 0 ∧ 0 < n - 2 := ⟨rfl, by omega⟩
      have h1n2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have h0n2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hcond, h1n2, h0n2] at h1
      exact h1.symm
    have hstd : HasLinearStandardForm (example22Map hn a) := by
      rw [hasLinearStandardForm_iff]
      refine ⟨c, μ, fun X ↦ ?_⟩
      have hX := h X
      rw [hα0, heisenbergKoLiuNu_eq_smul_eRow_add_eCol] at hX
      simpa using hX
    exact (hasLinearStandardForm_example22Map_iff hn a).mp hstd
  · intro k hk
    have hklt : k.1 < n - 1 := k.isLt
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hk0]

/-- Corollary for Example 2.2: if `a_1 = a_2 = ⋯ = a_{n-1} = a₀`, then
`example22Map hn a` is scalar multiplication `a₀ • id` and therefore has both linear standard
form and linear Ko–Liu form. -/
theorem example22Map_const_hasLinearStandardForm {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (a₀ : F) :
    HasLinearStandardForm (example22Map hn fun _ ↦ a₀) ∧
      HasLinearHeisenbergKoLiuForm hn (example22Map hn fun _ ↦ a₀) := by
  have hstd : HasLinearStandardForm (example22Map hn fun _ ↦ a₀) := by
    rw [hasLinearStandardForm_iff]
    refine ⟨a₀, 0, fun X ↦ ?_⟩
    rw [heisenbergAlgebra_ext_iff (by omega : 2 ≤ n)]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change example22Matrix hn (fun _ ↦ a₀) X ⟨0, by omega⟩ i =
        (a₀ • X + 0).1 ⟨0, by omega⟩ i
      simp [example22Matrix_def, hi'.1]
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change example22Matrix hn (fun _ ↦ a₀) X i ⟨n - 1, by omega⟩ =
        (a₀ • X + 0).1 i ⟨n - 1, by omega⟩
      simp [example22Matrix_def, hi'.2]
      omega
    · change example22Matrix hn (fun _ ↦ a₀) X ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        (a₀ • X + 0).1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      have hcond : (0 : ℕ) = 0 ∧ 0 < n - 1 := ⟨rfl, by omega⟩
      simp [example22Matrix_def, hcond]
  exact ⟨hstd, hstd.hasLinearHeisenbergKoLiuForm hn⟩

/-- Concrete non-standard, non-Ko–Liu witness from Example 2.2 over `ℚ` at `n = 4` with
`a = (1, 0, 0)`. -/
theorem exists_example22_four_rat_not_standard_not_koLiu :
    ∃ g : Matrix.heisenbergSubalgebra 4 ℚ →ₗ[ℚ] Matrix.heisenbergSubalgebra 4 ℚ,
      NonAssocRing.IsCommutingMap g ∧
        ¬HasLinearStandardForm g ∧
        ¬HasLinearHeisenbergKoLiuForm (by decide : 3 ≤ 4) g := by
  let a : Fin 3 → ℚ := ![1, 0, 0]
  refine ⟨example22Map (by decide : 3 ≤ 4) a,
    isCommutingMap_example22Map (by decide : 3 ≤ 4) a, ?_, ?_⟩
  · rw [hasLinearStandardForm_example22Map_iff]
    intro h
    have h1 := h 1 (by decide)
    simp [a] at h1
  · rw [hasLinearHeisenbergKoLiuForm_example22Map_iff]
    intro h
    have h1 := h 1 (by decide)
    simp [a] at h1

end Example22

end Papers.arxiv_2511_16638
end
