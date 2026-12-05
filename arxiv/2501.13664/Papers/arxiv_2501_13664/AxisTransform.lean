module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José G. Marichal-Hernández, Óscar Gómez-Cárdenes, Fernando Rosa, Do Hyung Kim, and José M.
   Rodríguez-Ramos, "Three-dimensional multiscale discrete Radon and John transforms",
   arXiv:2501.13664, https://arxiv.org/abs/2501.13664 (Optical Engineering 59(9), 093104, 2020;
   DOI: 10.1117/1.OE.59.9.093104). Original paper copyright (c) 2022 Society of Photo-Optical
   Instrumentation Engineers (SPIE) / the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed Axis Permutations and 12-Dodecant Hemisphere Geometry

This module formalizes the signed coordinate permutations (`permute` + `flip`) used to apply the
single-dodecant 3D Radon and John transforms across all 12 dodecants covering a quadrilateralized
hemisphere of normal/line directions:

1. **Signed axis permutations `Papers.arxiv_2501_13664.SignedAxisPerm`**: pairs `(perm, neg)`
representing the
   hyperoctahedral group $B_3$ acting on `Fin 3 → Fin N` (`coordEquiv`), 3D volumes (`apply`),
   and integer/real vectors via `toMatrix`.
2. **Dodecant families**:
   - `Papers.arxiv_2501_13664.alg2InOrder`, `Papers.arxiv_2501_13664.alg2OutOrder`, and
     `Papers.arxiv_2501_13664.alg2DodecantCoords`: the verbatim arrays from Algorithm 2
     (`global3DDRT`).
   - `Papers.arxiv_2501_13664.repairedDRTInOrder`: repairing row `5` (`[-3, -1, 2]` $\to$ `[-3, 1,
   -2]`)
     and row `9` (`[-2, -3, 1]` $\to$ `[2, -3, -1]`) so all 12 rows are orientation-preserving
     (`det = 1`) and realize all $3 \times 4 = 12$ distinct projective plane-normal dodecants.
   - `Papers.arxiv_2501_13664.repairedDJTInOrder`: cyclically shifting each repaired DRT row
     `[p₀, p₁, p₂] ↦ [p₂, p₀, p₁]` so the normal axis becomes the first (driving) axis for
     3D DJT, covering all $3 \times 4 = 12$ line-direction dodecants.
3. **Exact coverage and missing-dodecant diagnoses**:
   - Every nonzero vector `v : Fin 3 → ℝ` lies in the projective cone of at least one of the 12
     repaired DRT dodecants (`repairedDRTInOrder_covers_nonzero`) and at least one of the 12
     repaired DJT dodecants (`repairedDJTInOrder_covers_nonzero`).
   - By contrast, `alg2InOrder` repeats the `y`-normal `(-,-)` dodecant at rows `5` and `7` and
     the `x`-normal `(-,-)` dodecant at rows `9` and `11` (`alg2InOrder_cone_five_eq_seven`,
     `alg2InOrder_cone_nine_eq_eleven`), omitting the `(-,+)` dodecants on the `y` and `x` axes
     (`alg2InOrder_misses_y_neg_pos`, `alg2InOrder_misses_x_neg_pos`).
   - Passing `alg2InOrder` or `repairedDRTInOrder` directly as DJT driving orders omits
     line-direction dodecants (`alg2InOrder_djt_misses_x_neg_neg`,
     `repairedDRTInOrder_djt_misses_x_neg_neg`).

## Main declarations

* `Papers.arxiv_2501_13664.SignedAxisPerm`, `Papers.arxiv_2501_13664.SignedAxisPerm.coordEquiv`,
  `Papers.arxiv_2501_13664.SignedAxisPerm.apply`,
  `Papers.arxiv_2501_13664.SignedAxisPerm.toMatrix`,
  `Papers.arxiv_2501_13664.SignedAxisPerm.rotateRight`
* `Papers.arxiv_2501_13664.alg2InOrder`, `Papers.arxiv_2501_13664.alg2OutOrder`,
  `Papers.arxiv_2501_13664.alg2DodecantCoords`,
  `Papers.arxiv_2501_13664.repairedDRTInOrder`, `Papers.arxiv_2501_13664.repairedDJTInOrder`
* `Papers.arxiv_2501_13664.repairedDRTInOrder_det`,
  `Papers.arxiv_2501_13664.repairedDJTInOrder_det`,
  `Papers.arxiv_2501_13664.repairedDRTInOrder_covers_nonzero`,
  `Papers.arxiv_2501_13664.repairedDJTInOrder_covers_nonzero`
* `Papers.arxiv_2501_13664.alg2InOrder_cone_five_eq_seven`,
  `Papers.arxiv_2501_13664.alg2InOrder_cone_nine_eq_eleven`,
  `Papers.arxiv_2501_13664.alg2InOrder_misses_y_neg_pos`,
  `Papers.arxiv_2501_13664.alg2InOrder_misses_x_neg_pos`,
  `Papers.arxiv_2501_13664.alg2InOrder_djt_misses_x_neg_neg`,
  `Papers.arxiv_2501_13664.repairedDRTInOrder_djt_misses_x_neg_neg`

## Source correspondence

* Section 3.2, Algorithm 2 (`\label{alg:3DDRT_cube}`, `main.tex:425–468`) and comparison with
  16 hexadecants (`main.tex:907`): `alg2InOrder`, `alg2OutOrder`, `alg2DodecantCoords`,
  `repairedDRTInOrder`, `repairedDRTInOrder_covers_nonzero`, `alg2InOrder_misses_y_neg_pos`,
  `alg2InOrder_misses_x_neg_pos`.
* Section 4, multi-dodecant 3D DJT (`main.tex:558`): `repairedDJTInOrder`,
  `repairedDJTInOrder_covers_nonzero`, `alg2InOrder_djt_misses_x_neg_neg`,
  `repairedDRTInOrder_djt_misses_x_neg_neg`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Algorithm 2 `InOrder` rows `5` and `9`
and Section 4 direct `InOrder` reuse for 3D DJT.
-/

@[expose] public section

namespace Papers.arxiv_2501_13664

/-! ### Signed Axis Permutations -/

/-- A signed permutation of the three coordinate axes: `perm d` specifies which original axis
appears at output coordinate `d`, and `neg d` specifies whether output coordinate `d` is
reversed (`x ↦ N - 1 - x`). -/
@[ext]
structure SignedAxisPerm where
  /-- Axis permutation: output coordinate `d` reads original coordinate `perm d`. -/
  perm : Equiv.Perm (Fin 3)
  /-- Orientation flip flags per output coordinate. -/
  neg : Fin 3 → Bool
  deriving DecidableEq

namespace SignedAxisPerm

/-- The identity signed axis permutation `[1, 2, 3]`. -/
def id : SignedAxisPerm := ⟨Equiv.refl (Fin 3), fun _ ↦ false⟩

@[simp]
theorem id_perm : id.perm = Equiv.refl (Fin 3) := rfl

@[simp]
theorem id_neg (d : Fin 3) : id.neg d = false := rfl

/-- Cyclically shift `[p₀, p₁, p₂]` to `[p₂, p₀, p₁]`, placing the third (normal) coordinate
into the first (driving) slot. -/
def rotateRight (s : SignedAxisPerm) : SignedAxisPerm where
  perm := Equiv.trans ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩ s.perm
  neg d := s.neg ⟨(d.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩

@[simp]
theorem rotateRight_perm_apply (s : SignedAxisPerm) (d : Fin 3) :
    s.rotateRight.perm d = s.perm (![2, 0, 1] d) :=
  rfl

@[simp]
theorem rotateRight_neg_apply (s : SignedAxisPerm) (d : Fin 3) :
    s.rotateRight.neg d = s.neg ⟨(d.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- Helper creating a `SignedAxisPerm` from 0-indexed coordinates `a b c : Fin 3` (assumed pairwise
distinct) and flip flags `na nb nc : Bool`. -/
def ofTuple (a b c : Fin 3) (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c)
    (na nb nc : Bool) : SignedAxisPerm where
  perm :=
    { toFun := ![a, b, c]
      invFun := fun k ↦ if k = a then 0 else if k = b then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hc.symm, ha.symm, hb.symm]
      right_inv := fun k ↦ by
        fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all }
  neg := ![na, nb, nc]

@[simp]
theorem ofTuple_perm_apply (a b c : Fin 3) (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c)
    (na nb nc : Bool) (d : Fin 3) :
    (ofTuple a b c ha hb hc na nb nc).perm d = ![a, b, c] d :=
  rfl

@[simp]
theorem ofTuple_neg_apply (a b c : Fin 3) (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c)
    (na nb nc : Bool) (d : Fin 3) :
    (ofTuple a b c ha hb hc na nb nc).neg d = ![na, nb, nc] d :=
  rfl

/-- Coordinate bijection on `Fin 3 → Fin N` corresponding to `s : SignedAxisPerm`:
at output index `x' : Fin 3 → Fin N`, original axis `a` gets
`(if neg d then N - 1 - x' d else x' d)` where `d = perm.symm a`. -/
def coordEquiv (N : ℕ) (s : SignedAxisPerm) : (Fin 3 → Fin N) ≃ (Fin 3 → Fin N) where
  toFun x' a :=
    let d := s.perm.symm a
    if s.neg d then ⟨N - 1 - (x' d).1, by have := (x' d).isLt; omega⟩ else x' d
  invFun x d :=
    let a := s.perm d
    if s.neg d then ⟨N - 1 - (x a).1, by have := (x a).isLt; omega⟩ else x a
  left_inv x' := by
    ext d
    simp only [Equiv.symm_apply_apply]
    by_cases h : s.neg d = true
    · simp only [h, ↓reduceIte]
      have := (x' d).isLt
      omega
    · have hf : s.neg d = false := Bool.eq_false_iff.mpr h
      simp [hf]
  right_inv x := by
    ext a
    simp only [Equiv.apply_symm_apply]
    by_cases h : s.neg (s.perm.symm a) = true
    · simp only [h, ↓reduceIte]
      have := (x a).isLt
      omega
    · have hf : s.neg (s.perm.symm a) = false := Bool.eq_false_iff.mpr h
      simp [hf]

/-- Definitional expansion of `coordEquiv`. -/
theorem coordEquiv_apply (N : ℕ) (s : SignedAxisPerm) (x' : Fin 3 → Fin N) (a : Fin 3) :
    coordEquiv N s x' a =
      let d := s.perm.symm a
      if s.neg d then ⟨N - 1 - (x' d).1, by have := (x' d).isLt; omega⟩ else x' d :=
  rfl

@[simp, grind =]
theorem coordEquiv_apply_perm (N : ℕ) (s : SignedAxisPerm) (x' : Fin 3 → Fin N) (d : Fin 3) :
    coordEquiv N s x' (s.perm d) =
      if s.neg d then ⟨N - 1 - (x' d).1, by have := (x' d).isLt; omega⟩ else x' d := by
  simp [coordEquiv_apply]

@[simp, grind =]
theorem coordEquiv_symm_apply (N : ℕ) (s : SignedAxisPerm) (x : Fin 3 → Fin N) (d : Fin 3) :
    (coordEquiv N s).symm x d =
      if s.neg d then ⟨N - 1 - (x (s.perm d)).1, by have := (x (s.perm d)).isLt; omega⟩
      else x (s.perm d) :=
  rfl

/-- Applying `s : SignedAxisPerm` (`permute` followed by `flip`) to an `N × N × N` grid. -/
def apply {G : Type*} {N : ℕ} (s : SignedAxisPerm) (f : Fin N → Fin N → Fin N → G) :
    Fin N → Fin N → Fin N → G :=
  fun x' y' z' ↦
    let p := coordEquiv N s ![x', y', z']
    f (p 0) (p 1) (p 2)

/-- Definitional expansion of `SignedAxisPerm.apply`. -/
theorem apply_def {G : Type*} {N : ℕ} (s : SignedAxisPerm) (f : Fin N → Fin N → Fin N → G) :
    s.apply f = fun x' y' z' ↦
      let p := coordEquiv N s ![x', y', z']
      f (p 0) (p 1) (p 2) :=
  rfl

@[simp, grind =]
theorem apply_eval {G : Type*} {N : ℕ} (s : SignedAxisPerm) (f : Fin N → Fin N → Fin N → G)
    (x' y' z' : Fin N) :
    s.apply f x' y' z' =
      let p := coordEquiv N s ![x', y', z']
      f (p 0) (p 1) (p 2) :=
  rfl

@[simp]
theorem apply_id {G : Type*} {N : ℕ} (f : Fin N → Fin N → Fin N → G) :
    id.apply f = f := by
  ext x' y' z'
  simp [apply_eval, coordEquiv_apply, id]

/-- Sequential composition of `apply`: applying `s₁` then `s₂` mutates the coordinates by
applying `coordEquiv N s₁` to `coordEquiv N s₂`. -/
theorem apply_apply {G : Type*} {N : ℕ} (s₁ s₂ : SignedAxisPerm)
    (f : Fin N → Fin N → Fin N → G) (x' y' z' : Fin N) :
    s₂.apply (s₁.apply f) x' y' z' =
      let p₂ := coordEquiv N s₂ ![x', y', z']
      let p₁ := coordEquiv N s₁ p₂
      f (p₁ 0) (p₁ 1) (p₁ 2) := by
  simp only [apply_eval]
  have hvec : ![coordEquiv N s₂ ![x', y', z'] 0, coordEquiv N s₂ ![x', y', z'] 1,
      coordEquiv N s₂ ![x', y', z'] 2] = coordEquiv N s₂ ![x', y', z'] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]

/-- Orthogonal signed-permutation `3 × 3` integer matrix associated with `s : SignedAxisPerm`:
column `d` is `(if s.neg d then -1 else 1) • e_{s.perm d}`. -/
def toMatrix (s : SignedAxisPerm) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a d ↦ if s.perm d = a then (if s.neg d then -1 else 1) else 0

/-- Definitional expansion of `SignedAxisPerm.toMatrix`. -/
theorem toMatrix_def (s : SignedAxisPerm) :
    s.toMatrix = Matrix.of fun a d ↦ if s.perm d = a then (if s.neg d then -1 else 1) else 0 :=
  rfl

@[simp, grind =]
theorem toMatrix_apply (s : SignedAxisPerm) (a d : Fin 3) :
    s.toMatrix a d = if s.perm d = a then (if s.neg d then -1 else 1) else 0 :=
  rfl

/-- Mapping basis vector `d` under `s.toMatrix` yields the original oriented axis vector. -/
def basisImage (s : SignedAxisPerm) (d : Fin 3) : Fin 3 → ℝ :=
  fun a ↦ (s.toMatrix a d : ℝ)

@[simp, grind =]
theorem basisImage_apply (s : SignedAxisPerm) (d a : Fin 3) :
    s.basisImage d a = if s.perm d = a then (if s.neg d then (-1 : ℝ) else 1) else 0 := by
  simp [basisImage, toMatrix_apply]

/-- Real plane normal vector in original coordinates corresponding to `basicDRT3D` slopes
`(s₁, s₂) ∈ [0, 1]²` applied after `s : SignedAxisPerm`:
`-s₁ • e'₀ - s₂ • e'₁ + e'₂`. -/
def drtPlaneNormal (s : SignedAxisPerm) (s₁ s₂ : ℝ) : Fin 3 → ℝ :=
  fun a ↦ -s₁ * s.basisImage 0 a - s₂ * s.basisImage 1 a + s.basisImage 2 a

@[simp, grind =]
theorem drtPlaneNormal_apply (s : SignedAxisPerm) (s₁ s₂ : ℝ) (a : Fin 3) :
    drtPlaneNormal s s₁ s₂ a =
      -s₁ * s.basisImage 0 a - s₂ * s.basisImage 1 a + s.basisImage 2 a :=
  rfl

/-- Real line direction vector in original coordinates corresponding to `basicDJT3D` slopes
`(s₁, s₂) ∈ [0, 1]²` applied after `s : SignedAxisPerm`:
`e'₀ + s₁ • e'₁ + s₂ • e'₂`. -/
def djtLineDir (s : SignedAxisPerm) (s₁ s₂ : ℝ) : Fin 3 → ℝ :=
  fun a ↦ s.basisImage 0 a + s₁ * s.basisImage 1 a + s₂ * s.basisImage 2 a

@[simp, grind =]
theorem djtLineDir_apply (s : SignedAxisPerm) (s₁ s₂ : ℝ) (a : Fin 3) :
    djtLineDir s s₁ s₂ a = s.basisImage 0 a + s₁ * s.basisImage 1 a + s₂ * s.basisImage 2 a :=
  rfl

/-- Real projective normal cone covered by `s : SignedAxisPerm` under 3D DRT: nonzero vectors
proportional (up to nonzero real scalar `c ≠ 0`) to `drtPlaneNormal s s₁ s₂` with `s₁, s₂ ∈ [0, 1]`.
-/
def inDRTCone (s : SignedAxisPerm) (v : Fin 3 → ℝ) : Prop :=
  ∃ c s₁ s₂ : ℝ, c ≠ 0 ∧ 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
    (∀ a : Fin 3, v a = c * drtPlaneNormal s s₁ s₂ a)

/-- Characterization of membership in `SignedAxisPerm.inDRTCone`. -/
theorem inDRTCone_iff (s : SignedAxisPerm) (v : Fin 3 → ℝ) :
    s.inDRTCone v ↔ ∃ c s₁ s₂ : ℝ, c ≠ 0 ∧ 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
      (∀ a : Fin 3, v a = c * drtPlaneNormal s s₁ s₂ a) :=
  Iff.rfl

/-- Real projective line-direction cone covered by `s : SignedAxisPerm` under 3D DJT: nonzero
vectors proportional (up to nonzero `c ≠ 0`) to `djtLineDir s s₁ s₂` with `s₁, s₂ ∈ [0, 1]`. -/
def inDJTCone (s : SignedAxisPerm) (v : Fin 3 → ℝ) : Prop :=
  ∃ c s₁ s₂ : ℝ, c ≠ 0 ∧ 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
    (∀ a : Fin 3, v a = c * djtLineDir s s₁ s₂ a)

/-- Characterization of membership in `SignedAxisPerm.inDJTCone`. -/
theorem inDJTCone_iff (s : SignedAxisPerm) (v : Fin 3 → ℝ) :
    s.inDJTCone v ↔ ∃ c s₁ s₂ : ℝ, c ≠ 0 ∧ 0 ≤ s₁ ∧ s₁ ≤ 1 ∧ 0 ≤ s₂ ∧ s₂ ≤ 1 ∧
      (∀ a : Fin 3, v a = c * djtLineDir s s₁ s₂ a) :=
  Iff.rfl

end SignedAxisPerm

/-! ### Algorithm 2 Arrays and Repaired 12-Dodecant Tables -/

/-- The 12 `InOrder` rows written verbatim in Algorithm 2 (`global3DDRT`, `main.tex:433–435`).
Rows `5` (`[-3, -1, 2]`) and `9` (`[-2, -3, 1]`) duplicate rows `7` (`[1, 3, -2]`) and `11`
(`[-3, 2, -1]`/`[3, 2, -1]`) in projective plane orientation and omit two dodecants. -/
def alg2InOrder : Fin 12 → SignedAxisPerm
  | 0  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false false false
  | 1  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true false false
  | 2  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true true false
  | 3  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false true false
  | 4  => SignedAxisPerm.ofTuple 0 2 1 (by decide) (by decide) (by decide) true true true
  | 5  => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) true true false
  | 6  => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) false true true
  | 7  => SignedAxisPerm.ofTuple 0 2 1 (by decide) (by decide) (by decide) false false true
  | 8  => SignedAxisPerm.ofTuple 2 1 0 (by decide) (by decide) (by decide) true true true
  | 9  => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) true true false
  | 10 => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) true false true
  | 11 => SignedAxisPerm.ofTuple 2 1 0 (by decide) (by decide) (by decide) false false true

/-- The 12 `OutOrder` rows from Algorithm 2 (`main.tex:436–438`) arranging the `N × N` slope tiles
into the `4N × 4N` global mosaic. -/
def alg2OutOrder : Fin 12 → SignedAxisPerm
  | 0  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false
  | 1  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
  | 2  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
  | 3  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
  | 4  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
  | 5  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
  | 6  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
  | 7  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false
  | 8  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
  | 9  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
  | 10 => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
  | 11 => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false

/-- The 12 `(row, col)` tile coordinates `DodecantCoords` in `{0, 1, 2, 3} × {0, 1, 2, 3}` from
Algorithm 2 (`main.tex:439–441`). -/
def alg2DodecantCoords : Fin 12 → Fin 4 × Fin 4
  | 0  => (1, 1)
  | 1  => (1, 2)
  | 2  => (2, 2)
  | 3  => (2, 1)
  | 4  => (0, 2)
  | 5  => (0, 1)
  | 6  => (3, 2)
  | 7  => (3, 1)
  | 8  => (2, 0)
  | 9  => (1, 0)
  | 10 => (2, 3)
  | 11 => (1, 3)

/-- Repaired 12-dodecant `InOrder` table for 3D DRT: replaces row `5` (`[-3, -1, 2]`) with
`[-3, 1, -2]` and row `9` (`[-2, -3, 1]`) with `[2, -3, -1]`. -/
def repairedDRTInOrder : Fin 12 → SignedAxisPerm
  | 5 => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) true false true
  | 9 => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) false true true
  | k => alg2InOrder k

/-- Repaired 12-dodecant `InOrder` table for 3D DJT: cyclically shifts every row `[p₀, p₁, p₂]`
of `repairedDRTInOrder` to `[p₂, p₀, p₁]`, placing the preferred axis in slot `0`. -/
def repairedDJTInOrder (k : Fin 12) : SignedAxisPerm :=
  (repairedDRTInOrder k).rotateRight

/-- Definitional expansion of `Papers.arxiv_2501_13664.alg2InOrder` at each dodecant index. -/
theorem alg2InOrder_def (k : Fin 12) :
    alg2InOrder k = match k with
      | 0  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false false false
      | 1  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true false false
      | 2  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true true false
      | 3  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false true false
      | 4  => SignedAxisPerm.ofTuple 0 2 1 (by decide) (by decide) (by decide) true true true
      | 5  => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) true true false
      | 6  => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) false true true
      | 7  => SignedAxisPerm.ofTuple 0 2 1 (by decide) (by decide) (by decide) false false true
      | 8  => SignedAxisPerm.ofTuple 2 1 0 (by decide) (by decide) (by decide) true true true
      | 9  => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) true true false
      | 10 => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) true false true
      | 11 => SignedAxisPerm.ofTuple 2 1 0 (by decide) (by decide) (by decide) false false true :=
  by fin_cases k <;> rfl

/-- Definitional expansion of `Papers.arxiv_2501_13664.alg2OutOrder` at each dodecant index. -/
theorem alg2OutOrder_def (k : Fin 12) :
    alg2OutOrder k = match k with
      | 0  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false
      | 1  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
      | 2  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
      | 3  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
      | 4  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
      | 5  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
      | 6  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
      | 7  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false
      | 8  => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) false false false
      | 9  => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) true false false
      | 10 => SignedAxisPerm.ofTuple 0 1 2 (by decide) (by decide) (by decide) false true false
      | 11 => SignedAxisPerm.ofTuple 1 0 2 (by decide) (by decide) (by decide) true true false :=
  by fin_cases k <;> rfl

/-- Definitional expansion of `Papers.arxiv_2501_13664.alg2DodecantCoords`. -/
theorem alg2DodecantCoords_def (k : Fin 12) :
    alg2DodecantCoords k = match k with
      | 0  => (1, 1)
      | 1  => (1, 2)
      | 2  => (2, 2)
      | 3  => (2, 1)
      | 4  => (0, 2)
      | 5  => (0, 1)
      | 6  => (3, 2)
      | 7  => (3, 1)
      | 8  => (2, 0)
      | 9  => (1, 0)
      | 10 => (2, 3)
      | 11 => (1, 3) :=
  by fin_cases k <;> rfl

/-- Definitional expansion of `Papers.arxiv_2501_13664.repairedDRTInOrder`. -/
theorem repairedDRTInOrder_def (k : Fin 12) :
    repairedDRTInOrder k = match k with
      | 5 => SignedAxisPerm.ofTuple 2 0 1 (by decide) (by decide) (by decide) true false true
      | 9 => SignedAxisPerm.ofTuple 1 2 0 (by decide) (by decide) (by decide) false true true
      | k => alg2InOrder k :=
  rfl

/-- Definitional expansion of `Papers.arxiv_2501_13664.repairedDJTInOrder`. -/
theorem repairedDJTInOrder_def (k : Fin 12) :
    repairedDJTInOrder k = (repairedDRTInOrder k).rotateRight :=
  rfl

@[simp, grind =]
theorem repairedDJTInOrder_apply (k : Fin 12) :
    repairedDJTInOrder k = (repairedDRTInOrder k).rotateRight :=
  rfl

/-- Canonical bijection of the 12 tile coordinates `alg2DodecantCoords` onto its 12 distinct cells
in the `4 × 4` block grid. -/
theorem alg2DodecantCoords_injective : Function.Injective alg2DodecantCoords := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [alg2DodecantCoords]

/-- Every row of `alg2OutOrder` leaves the displacement axis (dimension `2`) invariant and
unflipped. -/
theorem alg2OutOrder_perm_two (k : Fin 12) :
    (alg2OutOrder k).perm 2 = 2 ∧ (alg2OutOrder k).neg 2 = false := by
  fin_cases k <;> decide

/-- Coordinate mapping of `alg2OutOrder k` on `(s₁, s₂)` as a bijection `Fin N × Fin N ≃ Fin N ×
Fin N`. -/
def outOrderSlopeEquiv (N : ℕ) (k : Fin 12) : Fin N × Fin N ≃ Fin N × Fin N where
  toFun p :=
    let s := alg2OutOrder k
    let a0 := (SignedAxisPerm.coordEquiv N s ![p.1, p.2, ⟨0, p.1.pos⟩]) 0
    let a1 := (SignedAxisPerm.coordEquiv N s ![p.1, p.2, ⟨0, p.1.pos⟩]) 1
    (a0, a1)
  invFun q :=
    let s := alg2OutOrder k
    let b0 := ((SignedAxisPerm.coordEquiv N s).symm ![q.1, q.2, ⟨0, q.1.pos⟩]) 0
    let b1 := ((SignedAxisPerm.coordEquiv N s).symm ![q.1, q.2, ⟨0, q.1.pos⟩]) 1
    (b0, b1)
  left_inv p := by
    fin_cases k <;> ext <;> simp only [alg2OutOrder, SignedAxisPerm.ofTuple,
      SignedAxisPerm.coordEquiv_apply, Equiv.coe_fn_symm_mk] <;>
      dsimp <;> omega
  right_inv q := by
    fin_cases k <;> ext <;> simp only [alg2OutOrder, SignedAxisPerm.ofTuple,
      SignedAxisPerm.coordEquiv_apply, Equiv.coe_fn_symm_mk] <;>
      dsimp <;> omega

@[simp, grind =]
theorem outOrderSlopeEquiv_apply (N : ℕ) (k : Fin 12) (p : Fin N × Fin N) :
    outOrderSlopeEquiv N k p =
      ((SignedAxisPerm.coordEquiv N (alg2OutOrder k) ![p.1, p.2, ⟨0, p.1.pos⟩]) 0,
       (SignedAxisPerm.coordEquiv N (alg2OutOrder k) ![p.1, p.2, ⟨0, p.1.pos⟩]) 1) :=
  rfl

@[simp, grind =]
theorem outOrderSlopeEquiv_symm_apply (N : ℕ) (k : Fin 12) (q : Fin N × Fin N) :
    (outOrderSlopeEquiv N k).symm q =
      (((SignedAxisPerm.coordEquiv N (alg2OutOrder k)).symm ![q.1, q.2, ⟨0, q.1.pos⟩]) 0,
       ((SignedAxisPerm.coordEquiv N (alg2OutOrder k)).symm ![q.1, q.2, ⟨0, q.1.pos⟩]) 1) :=
  rfl

/-- Every row of `repairedDRTInOrder` defines a right-handed frame with determinant `+1`. -/
theorem repairedDRTInOrder_det (k : Fin 12) :
    (repairedDRTInOrder k).toMatrix.det = 1 := by
  fin_cases k <;> rw [Matrix.det_fin_three] <;>
    simp [repairedDRTInOrder, alg2InOrder]

/-- Every row of `repairedDJTInOrder` defines a right-handed frame with determinant `+1`. -/
theorem repairedDJTInOrder_det (k : Fin 12) :
    (repairedDJTInOrder k).toMatrix.det = 1 := by
  fin_cases k <;> rw [Matrix.det_fin_three] <;>
    simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder]

/-- Every row of `alg2InOrder` also has determinant `+1`. -/
theorem alg2InOrder_det (k : Fin 12) :
    (alg2InOrder k).toMatrix.det = 1 := by
  fin_cases k <;> rw [Matrix.det_fin_three] <;>
    simp [alg2InOrder]

/-! ### Exact 12-Dodecant Coverage and Missing-Dodecant Diagnoses -/

private lemma div_le_one_of_abs_le {a b : ℝ} (hb : 0 < |b|) (hab : |a| ≤ |b|) :
    a / b ≤ 1 :=
  (abs_le.mp (by rw [abs_div]; exact (div_le_one hb).mpr hab)).2

private lemma neg_div_le_one_of_abs_le {a b : ℝ} (hb : 0 < |b|) (hab : |a| ≤ |b|) :
    -(a / b) ≤ 1 := by
  have h : |a / b| ≤ 1 := by rw [abs_div]; exact (div_le_one hb).mpr hab
  have := (abs_le.mp h).1
  linarith

/-- Every nonzero vector `v : Fin 3 → ℝ` lies in the DRT normal cone of at least one of the 12
rows of `repairedDRTInOrder`. -/
theorem repairedDRTInOrder_covers_nonzero (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    ∃ k : Fin 12, (repairedDRTInOrder k).inDRTCone v := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    exact hv (funext fun i ↦ by fin_cases i <;> tauto)
  by_cases h2 : |v 0| ≤ |v 2| ∧ |v 1| ≤ |v 2|
  · have hv2 : v 2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h2
      rcases hne with h | h | h
      · exact h (abs_nonpos_iff.mp h2.1)
      · exact h (abs_nonpos_iff.mp h2.2)
      · exact h h0
    have hpos : 0 < |v 2| := abs_pos.mpr hv2
    by_cases hs0 : 0 ≤ v 0 / v 2 <;> by_cases hs1 : 0 ≤ v 1 / v 2
    · refine ⟨2, v 2, v 0 / v 2, v 1 / v 2, hv2, hs0, div_le_one_of_abs_le hpos h2.1, hs1,
        div_le_one_of_abs_le hpos h2.2, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv2]
    · refine ⟨3, v 2, -(v 1 / v 2), v 0 / v 2, hv2, by linarith,
        neg_div_le_one_of_abs_le hpos h2.2, hs0, div_le_one_of_abs_le hpos h2.1, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv2]
    · refine ⟨1, v 2, v 1 / v 2, -(v 0 / v 2), hv2, hs1, div_le_one_of_abs_le hpos h2.2,
        by linarith, neg_div_le_one_of_abs_le hpos h2.1, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv2]
    · refine ⟨0, v 2, -(v 0 / v 2), -(v 1 / v 2), hv2, by linarith,
        neg_div_le_one_of_abs_le hpos h2.1, by linarith, neg_div_le_one_of_abs_le hpos h2.2,
        fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv2]
  · by_cases h1 : |v 0| ≤ |v 1| ∧ |v 2| ≤ |v 1|
    · have hv1 : v 1 ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at h1
        rcases hne with h | h | h
        · exact h (abs_nonpos_iff.mp h1.1)
        · exact h h0
        · exact h (abs_nonpos_iff.mp h1.2)
      have hpos : 0 < |v 1| := abs_pos.mpr hv1
      by_cases hs0 : 0 ≤ v 0 / v 1 <;> by_cases hs2 : 0 ≤ v 2 / v 1
      · refine ⟨7, -v 1, v 0 / v 1, v 2 / v 1, neg_ne_zero.mpr hv1, hs0,
          div_le_one_of_abs_le hpos h1.1, hs2, div_le_one_of_abs_le hpos h1.2, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv1]
      · refine ⟨5, -v 1, -(v 2 / v 1), v 0 / v 1, neg_ne_zero.mpr hv1, by linarith,
          neg_div_le_one_of_abs_le hpos h1.2, hs0, div_le_one_of_abs_le hpos h1.1, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder] <;> field_simp [hv1]
      · refine ⟨6, -v 1, v 2 / v 1, -(v 0 / v 1), neg_ne_zero.mpr hv1, hs2,
          div_le_one_of_abs_le hpos h1.2, by linarith, neg_div_le_one_of_abs_le hpos h1.1,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv1]
      · refine ⟨4, -v 1, -(v 0 / v 1), -(v 2 / v 1), neg_ne_zero.mpr hv1, by linarith,
          neg_div_le_one_of_abs_le hpos h1.1, by linarith, neg_div_le_one_of_abs_le hpos h1.2,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv1]
    · have h0 : |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0| := by
        rcases not_and_or.mp h2 with ha | ha <;> rcases not_and_or.mp h1 with hb | hb <;>
          constructor <;> linarith
      have hv0 : v 0 ≠ 0 := by
        intro h00
        rw [h00, abs_zero] at h0
        rcases hne with h | h | h
        · exact h h00
        · exact h (abs_nonpos_iff.mp h0.1)
        · exact h (abs_nonpos_iff.mp h0.2)
      have hpos : 0 < |v 0| := abs_pos.mpr hv0
      by_cases hs1 : 0 ≤ v 1 / v 0 <;> by_cases hs2 : 0 ≤ v 2 / v 0
      · refine ⟨11, -v 0, v 2 / v 0, v 1 / v 0, neg_ne_zero.mpr hv0, hs2,
          div_le_one_of_abs_le hpos h0.2, hs1, div_le_one_of_abs_le hpos h0.1, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv0]
      · refine ⟨9, -v 0, v 1 / v 0, -(v 2 / v 0), neg_ne_zero.mpr hv0, hs1,
          div_le_one_of_abs_le hpos h0.1, by linarith, neg_div_le_one_of_abs_le hpos h0.2,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder] <;> field_simp [hv0]
      · refine ⟨10, -v 0, -(v 1 / v 0), v 2 / v 0, neg_ne_zero.mpr hv0, by linarith,
          neg_div_le_one_of_abs_le hpos h0.1, hs2, div_le_one_of_abs_le hpos h0.2, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv0]
      · refine ⟨8, -v 0, -(v 2 / v 0), -(v 1 / v 0), neg_ne_zero.mpr hv0, by linarith,
          neg_div_le_one_of_abs_le hpos h0.2, by linarith, neg_div_le_one_of_abs_le hpos h0.1,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDRTInOrder, alg2InOrder] <;> field_simp [hv0]

/-- Every nonzero vector `v : Fin 3 → ℝ` lies in the DJT line-direction cone of at least one
of the 12 cyclically shifted rows `repairedDJTInOrder`. -/
theorem repairedDJTInOrder_covers_nonzero (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    ∃ k : Fin 12, (repairedDJTInOrder k).inDJTCone v := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    exact hv (funext fun i ↦ by fin_cases i <;> tauto)
  by_cases h2 : |v 0| ≤ |v 2| ∧ |v 1| ≤ |v 2|
  · have hv2 : v 2 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h2
      rcases hne with h | h | h
      · exact h (abs_nonpos_iff.mp h2.1)
      · exact h (abs_nonpos_iff.mp h2.2)
      · exact h h0
    have hpos : 0 < |v 2| := abs_pos.mpr hv2
    by_cases hs0 : 0 ≤ v 0 / v 2 <;> by_cases hs1 : 0 ≤ v 1 / v 2
    · refine ⟨0, v 2, v 0 / v 2, v 1 / v 2, hv2, hs0, div_le_one_of_abs_le hpos h2.1, hs1,
        div_le_one_of_abs_le hpos h2.2, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
        field_simp [hv2]
    · refine ⟨1, v 2, -(v 1 / v 2), v 0 / v 2, hv2, by linarith,
        neg_div_le_one_of_abs_le hpos h2.2, hs0, div_le_one_of_abs_le hpos h2.1, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
        field_simp [hv2]
    · refine ⟨3, v 2, v 1 / v 2, -(v 0 / v 2), hv2, hs1, div_le_one_of_abs_le hpos h2.2,
        by linarith, neg_div_le_one_of_abs_le hpos h2.1, fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
        field_simp [hv2]
    · refine ⟨2, v 2, -(v 0 / v 2), -(v 1 / v 2), hv2, by linarith,
        neg_div_le_one_of_abs_le hpos h2.1, by linarith, neg_div_le_one_of_abs_le hpos h2.2,
        fun a ↦ ?_⟩
      fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
        field_simp [hv2]
  · by_cases h1 : |v 0| ≤ |v 1| ∧ |v 2| ≤ |v 1|
    · have hv1 : v 1 ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at h1
        rcases hne with h | h | h
        · exact h (abs_nonpos_iff.mp h1.1)
        · exact h h0
        · exact h (abs_nonpos_iff.mp h1.2)
      have hpos : 0 < |v 1| := abs_pos.mpr hv1
      by_cases hs0 : 0 ≤ v 0 / v 1 <;> by_cases hs2 : 0 ≤ v 2 / v 1
      · refine ⟨4, -v 1, v 0 / v 1, v 2 / v 1, neg_ne_zero.mpr hv1, hs0,
          div_le_one_of_abs_le hpos h1.1, hs2, div_le_one_of_abs_le hpos h1.2, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv1]
      · refine ⟨6, -v 1, -(v 2 / v 1), v 0 / v 1, neg_ne_zero.mpr hv1, by linarith,
          neg_div_le_one_of_abs_le hpos h1.2, hs0, div_le_one_of_abs_le hpos h1.1, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv1]
      · refine ⟨5, -v 1, v 2 / v 1, -(v 0 / v 1), neg_ne_zero.mpr hv1, hs2,
          div_le_one_of_abs_le hpos h1.2, by linarith, neg_div_le_one_of_abs_le hpos h1.1,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder] <;> field_simp [hv1]
      · refine ⟨7, -v 1, -(v 0 / v 1), -(v 2 / v 1), neg_ne_zero.mpr hv1, by linarith,
          neg_div_le_one_of_abs_le hpos h1.1, by linarith, neg_div_le_one_of_abs_le hpos h1.2,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv1]
    · have h0 : |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0| := by
        rcases not_and_or.mp h2 with ha | ha <;> rcases not_and_or.mp h1 with hb | hb <;>
          constructor <;> linarith
      have hv0 : v 0 ≠ 0 := by
        intro h00
        rw [h00, abs_zero] at h0
        rcases hne with h | h | h
        · exact h h00
        · exact h (abs_nonpos_iff.mp h0.1)
        · exact h (abs_nonpos_iff.mp h0.2)
      have hpos : 0 < |v 0| := abs_pos.mpr hv0
      by_cases hs1 : 0 ≤ v 1 / v 0 <;> by_cases hs2 : 0 ≤ v 2 / v 0
      · refine ⟨8, -v 0, v 2 / v 0, v 1 / v 0, neg_ne_zero.mpr hv0, hs2,
          div_le_one_of_abs_le hpos h0.2, hs1, div_le_one_of_abs_le hpos h0.1, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv0]
      · refine ⟨10, -v 0, v 1 / v 0, -(v 2 / v 0), neg_ne_zero.mpr hv0, hs1,
          div_le_one_of_abs_le hpos h0.1, by linarith, neg_div_le_one_of_abs_le hpos h0.2,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv0]
      · refine ⟨9, -v 0, -(v 1 / v 0), v 2 / v 0, neg_ne_zero.mpr hv0, by linarith,
          neg_div_le_one_of_abs_le hpos h0.1, hs2, div_le_one_of_abs_le hpos h0.2, fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder] <;> field_simp [hv0]
      · refine ⟨11, -v 0, -(v 2 / v 0), -(v 1 / v 0), neg_ne_zero.mpr hv0, by linarith,
          neg_div_le_one_of_abs_le hpos h0.2, by linarith, neg_div_le_one_of_abs_le hpos h0.1,
          fun a ↦ ?_⟩
        fin_cases a <;> simp [repairedDJTInOrder, repairedDRTInOrder, alg2InOrder] <;>
          field_simp [hv0]

/-- In Algorithm 2's verbatim `alg2InOrder`, row `5` (`[-3, -1, 2]`) and row `7` (`[1, 3, -2]`)
cover the exact same projective plane-normal cone. -/
theorem alg2InOrder_cone_five_eq_seven (v : Fin 3 → ℝ) :
    (alg2InOrder 5).inDRTCone v ↔ (alg2InOrder 7).inDRTCone v := by
  constructor
  · rintro ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    refine ⟨-c, s₂, s₁, neg_ne_zero.mpr hc, hs20, hs21, hs10, hs11, fun a ↦ ?_⟩
    have ha := hv a
    fin_cases a <;> simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
      alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply] at ha ⊢ <;>
      simp_all
  · rintro ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    refine ⟨-c, s₂, s₁, neg_ne_zero.mpr hc, hs20, hs21, hs10, hs11, fun a ↦ ?_⟩
    have ha := hv a
    fin_cases a <;> simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
      alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply] at ha ⊢ <;>
      simp_all

/-- In Algorithm 2's verbatim `alg2InOrder`, row `9` (`[-2, -3, 1]`) and row `11` (`[3, 2, -1]`)
cover the exact same projective plane-normal cone. -/
theorem alg2InOrder_cone_nine_eq_eleven (v : Fin 3 → ℝ) :
    (alg2InOrder 9).inDRTCone v ↔ (alg2InOrder 11).inDRTCone v := by
  constructor
  · rintro ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    refine ⟨-c, s₂, s₁, neg_ne_zero.mpr hc, hs20, hs21, hs10, hs11, fun a ↦ ?_⟩
    have ha := hv a
    fin_cases a <;> simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
      alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply] at ha ⊢ <;>
      simp_all
  · rintro ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    refine ⟨-c, s₂, s₁, neg_ne_zero.mpr hc, hs20, hs21, hs10, hs11, fun a ↦ ?_⟩
    have ha := hv a
    fin_cases a <;> simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
      alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply] at ha ⊢ <;>
      simp_all

/-- Algorithm 2's verbatim `alg2InOrder` omits the `(-,+)` $y$-normal dodecant: the vector
`![1, 2, -1]` (normal to $y = -\frac{1}{2}x + \frac{1}{2}z$) lies in `(repairedDRTInOrder 5)`
but in none of the 12 `alg2InOrder` DRT cones. -/
theorem alg2InOrder_misses_y_neg_pos :
    (repairedDRTInOrder 5).inDRTCone ![1, 2, -1] ∧
      ∀ k : Fin 12, ¬ (alg2InOrder k).inDRTCone ![1, 2, -1] := by
  refine ⟨⟨-2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun a ↦ ?_⟩, fun k h ↦ ?_⟩
  · fin_cases a <;> simp [repairedDRTInOrder]
  · rcases h with ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    fin_cases k <;>
      simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
        alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 <;>
      simp at h0 h1 h2 <;>
      nlinarith

/-- Algorithm 2's verbatim `alg2InOrder` omits the `(-,+)` $x$-normal dodecant: the vector
`![2, 1, -1]` (normal to $x = -\frac{1}{2}y + \frac{1}{2}z$) lies in `(repairedDRTInOrder 9)`
but in none of the 12 `alg2InOrder` DRT cones. -/
theorem alg2InOrder_misses_x_neg_pos :
    (repairedDRTInOrder 9).inDRTCone ![2, 1, -1] ∧
      ∀ k : Fin 12, ¬ (alg2InOrder k).inDRTCone ![2, 1, -1] := by
  refine ⟨⟨-2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun a ↦ ?_⟩, fun k h ↦ ?_⟩
  · fin_cases a <;> simp [repairedDRTInOrder]
  · rcases h with ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    fin_cases k <;>
      simp only [SignedAxisPerm.drtPlaneNormal_apply, SignedAxisPerm.basisImage_apply,
        alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 <;>
      simp at h0 h1 h2 <;>
      nlinarith

/-- Passing `alg2InOrder` directly as driving orders to 3D DJT omits the $x$-driven `(-,-)`
direction `![2, -1, -1]`, which is covered by `repairedDJTInOrder`. -/
theorem alg2InOrder_djt_misses_x_neg_neg :
    ∃ k' : Fin 12, (repairedDJTInOrder k').inDJTCone ![2, -1, -1] ∧
      ∀ k : Fin 12, ¬ (alg2InOrder k).inDJTCone ![2, -1, -1] := by
  obtain ⟨k', hk'⟩ := repairedDJTInOrder_covers_nonzero ![2, -1, -1] (by
    intro h
    have := congrFun h 0
    norm_num at this)
  refine ⟨k', hk', fun k h ↦ ?_⟩
  rcases h with ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  fin_cases k <;>
    simp only [SignedAxisPerm.djtLineDir_apply, SignedAxisPerm.basisImage_apply,
      alg2InOrder, SignedAxisPerm.ofTuple_perm_apply, SignedAxisPerm.ofTuple_neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 <;>
    simp at h0 h1 h2 <;>
    nlinarith

/-- Passing even the repaired DRT table `repairedDRTInOrder` directly as driving orders to 3D DJT
still omits the $x$-driven `(-,-)` direction `![2, -1, -1]`. -/
theorem repairedDRTInOrder_djt_misses_x_neg_neg :
    ∃ k' : Fin 12, (repairedDJTInOrder k').inDJTCone ![2, -1, -1] ∧
      ∀ k : Fin 12, ¬ (repairedDRTInOrder k).inDJTCone ![2, -1, -1] := by
  obtain ⟨k', hk'⟩ := repairedDJTInOrder_covers_nonzero ![2, -1, -1] (by
    intro h
    have := congrFun h 0
    norm_num at this)
  refine ⟨k', hk', fun k h ↦ ?_⟩
  rcases h with ⟨c, s₁, s₂, hc, hs10, hs11, hs20, hs21, hv⟩
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  fin_cases k <;>
    simp only [SignedAxisPerm.djtLineDir_apply, SignedAxisPerm.basisImage_apply,
      repairedDRTInOrder, alg2InOrder, SignedAxisPerm.ofTuple_perm_apply,
      SignedAxisPerm.ofTuple_neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 <;>
    simp at h0 h1 h2 <;>
    nlinarith

end Papers.arxiv_2501_13664
