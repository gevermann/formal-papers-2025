module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Merino, Bernardo Subercaseaux, "A Demigod's Number for the Rubik's Cube",
arXiv:2501.00144v1, https://arxiv.org/abs/2501.00144v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_00144.RubiksGroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Index

/-!
# Cubie Wreath Product, Cubology Invariants, and the 1-of-12 Sampling Theorem

Formalization of the cubie wreath-product representation, the forward direction and exact
invariant equivalences of the Fundamental Theorem of Cubology, and the three non-valid
1-of-12 operations from Section 4.1 (`demigod.tex`, lines 35–170) of Arturo Merino and Bernardo
Subercaseaux, *A Demigod's Number for the Rubik's Cube* (`arXiv:2501.00144v1`,
https://arxiv.org/abs/2501.00144v1).

1. **Canonical Cubie Wreath Product Carrier**: `CornerWreath` (`(Multiplicative (ZMod 3)) ≀ Sym 8`),
   `EdgeWreath` (`(Multiplicative (ZMod 2)) ≀ Sym 12`), and
   `CubieGroup := CornerWreath × EdgeWreath`, with `instFaithfulSMulMultiplicativeZMod`.
2. **Faithful Sticker Realization**: `cubieStickerEquiv` partitioning `Fin 54` into `8` corners,
   `12` edges, and `6` centers (`fig:cube-group`), and injective `cubieToPerm54`.
3. **Face Moves and `RubiksGroup`**: `faceMoveCubie`, `genCubie`, `cubieToPerm54_faceMoveCubie`,
   `cubieToPerm54_genCubie`, `RubiksCubieSubgroup`, `map_cubieToPerm54_rubiksCubieSubgroup`, and
   `rubiksCubieEquiv : RubiksCubieSubgroup ≃* RubiksGroup`.
4. **Cubology Invariants and Forward Fundamental Theorem**: `cornerParity`, `edgeParity`,
   `cornerTwistSum`, `edgeFlipSum`, `cornerTwistSum_eq_zero_iff`, `edgeFlipSum_eq_zero_iff`,
   `IsValidCubology`, `cubologyInvariant`, `validCubologySubgroup` (index `12`, card
   `43252003274489856000`), `rubiksCubieSubgroup_le_valid`, and
   `isValidCubology_of_mem_rubiksGroup`.
5. **The Three Non-Valid 1-of-12 Operations**: `opFlipEdgeUF`, `opSwapUflUfr`, `opTwistCornerDFR`,
   non-membership in `RubiksCubieSubgroup`, `existsUnique_validCubology_ops`, and
   `existsUnique_validCubology_ops_right`.

## Main declarations

- `RubiksCube.instFaithfulSMulMultiplicativeZMod`, `RubiksCube.CornerWreath`,
  `RubiksCube.EdgeWreath`, `RubiksCube.CubieGroup`.
- `RubiksCube.cornerTriple`, `RubiksCube.edgePair`, `RubiksCube.centerSticker`,
  `RubiksCube.cubieStickerEquiv`, `RubiksCube.cubieToPerm54`,
  `RubiksCube.cubieToPerm54_injective`.
- `RubiksCube.faceMoveCubie`, `RubiksCube.genCubie`, `RubiksCube.cubieToPerm54_faceMoveCubie`,
  `RubiksCube.cubieToPerm54_genCubie`, `RubiksCube.RubiksCubieSubgroup`,
  `RubiksCube.map_cubieToPerm54_rubiksCubieSubgroup`, `RubiksCube.rubiksCubieEquiv`.
- `RubiksCube.cornerParity`, `RubiksCube.edgeParity`, `RubiksCube.cornerTwistSum`,
  `RubiksCube.edgeFlipSum`, `RubiksCube.cornerTwistSum_eq_zero_iff`,
  `RubiksCube.edgeFlipSum_eq_zero_iff`, `RubiksCube.IsValidCubology`,
  `RubiksCube.cubologyInvariant`, `RubiksCube.cubologyInvariant_surjective`,
  `RubiksCube.validCubologySubgroup`, `RubiksCube.validCubologySubgroup_index`,
  `RubiksCube.rubiksCubieSubgroup_le_valid`, `RubiksCube.isValidCubology_of_mem_rubiksGroup`.
- `RubiksCube.opFlipEdgeUF`, `RubiksCube.opSwapUflUfr`, `RubiksCube.opTwistCornerDFR`,
  `RubiksCube.not_mem_rubiksCubieSubgroup_opFlipEdgeUF`,
  `RubiksCube.not_mem_rubiksCubieSubgroup_opSwapUflUfr`,
  `RubiksCube.not_mem_rubiksCubieSubgroup_opTwistCornerDFR`,
  `RubiksCube.existsUnique_validCubology_ops`, `RubiksCube.existsUnique_validCubology_ops_right`,
  `RubiksCube.card_cubieGroup`, `RubiksCube.card_validCubologySubgroup`.

## Source correspondence

- `sections/prelim.tex` (`\label{fig:cube-group}`,
  `arXiv:2501.00144v1`): `RubiksCube.cornerTriple`, `RubiksCube.edgePair`,
  `RubiksCube.centerSticker`, `RubiksCube.cubieStickerEquiv`,
  `RubiksCube.cubieToPerm54_faceMoveCubie`.
- `sections/demigod.tex` (Section 4.1, lines 35–170, `\label{fig:operation1}`–
  `\label{fig:operation3}`, `arXiv:2501.00144v1`): `RubiksCube.cornerTwistSum_eq_zero_iff`,
  `RubiksCube.edgeFlipSum_eq_zero_iff`, `RubiksCube.IsValidCubology`,
  `RubiksCube.validCubologySubgroup_index`, `RubiksCube.rubiksCubieSubgroup_le_valid`,
  `RubiksCube.opFlipEdgeUF`, `RubiksCube.opSwapUflUfr`, `RubiksCube.opTwistCornerDFR`,
  `RubiksCube.existsUnique_validCubology_ops`. (Formalization notes: `demigod.tex` line 63 names
  faces `D, U, R` for corner `DFR` depicted in `\label{fig:operation3}`, and
  `\label{fig:operation2}` illustrates the `UFL`/`UFR` corner swap with a reflection;
  `opSwapUflUfr` uses the rigid transposition `(3, x) ↔ (0, x)` in the same odd-corner-parity
  coset of `validCubologySubgroup`.)

## Formalization Notes

None.
-/

@[expose] public section

namespace RubiksCube

/-! ### 1. Canonical Cubie Wreath Product Carrier -/

/-- The additive translation action of `Multiplicative (ZMod n)` on `ZMod n` is faithful. -/
scoped instance instFaithfulSMulMultiplicativeZMod (n : ℕ) :
    FaithfulSMul (Multiplicative (ZMod n)) (ZMod n) where
  eq_of_smul_eq_smul {a b} h := by
    have h0 : a • (0 : ZMod n) = b • (0 : ZMod n) := h 0
    change Multiplicative.toAdd a + (0 : ZMod n) = Multiplicative.toAdd b + 0 at h0
    simp only [add_zero] at h0
    exact Multiplicative.toAdd.injective h0

/-- The corner wreath product `(Multiplicative (ZMod 3)) ≀ Sym(Fin 8)`. -/
abbrev CornerWreath : Type := TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 8)

/-- The edge wreath product `(Multiplicative (ZMod 2)) ≀ Sym(Fin 12)`. -/
abbrev EdgeWreath : Type := TauCeti.WreathProduct (Multiplicative (ZMod 2)) (Fin 12)

/-- The cubie wreath-product group `CornerWreath × EdgeWreath`. -/
abbrev CubieGroup : Type := CornerWreath × EdgeWreath

/-- `Fintype` instance on `CornerWreath` induced by `SemidirectProduct.equivProd`. -/
noncomputable scoped instance instFintypeCornerWreath : Fintype CornerWreath :=
  Fintype.ofEquiv ((Fin 8 → Multiplicative (ZMod 3)) × Equiv.Perm (Fin 8))
    SemidirectProduct.equivProd.symm

/-- `Fintype` instance on `EdgeWreath` induced by `SemidirectProduct.equivProd`. -/
noncomputable scoped instance instFintypeEdgeWreath : Fintype EdgeWreath :=
  Fintype.ofEquiv ((Fin 12 → Multiplicative (ZMod 2)) × Equiv.Perm (Fin 12))
    SemidirectProduct.equivProd.symm

/-! ### 2. Faithful Sticker Realization into `Equiv.Perm (Fin 54)` -/

/-- The 0-based sticker triple `(s₀, s₁, s₂)` for each of the 8 corners `0..7` in cyclic
clockwise order (`fig:cube-group`): `UFR`, `URB`, `UBL`, `ULF`, `DFR`, `DLF`, `DBL`, `DRB`. -/
def cornerTriple : Fin 8 → Fin 54 × Fin 54 × Fin 54
  | 0 => (8, 27, 20) | 1 => (2, 36, 29) | 2 => (0, 9, 38) | 3 => (6, 18, 11)
  | 4 => (47, 26, 33) | 5 => (45, 17, 24) | 6 => (51, 44, 15) | 7 => (53, 35, 42)

/-- Definitional unfolding of `RubiksCube.cornerTriple`. -/
theorem cornerTriple_def (i : Fin 8) :
    cornerTriple i =
      match i with
      | 0 => (8, 27, 20) | 1 => (2, 36, 29) | 2 => (0, 9, 38) | 3 => (6, 18, 11)
      | 4 => (47, 26, 33) | 5 => (45, 17, 24) | 6 => (51, 44, 15) | 7 => (53, 35, 42) := by
  fin_cases i <;> rfl

/-- The 0-based sticker pair `(s₀, s₁)` for each of the 12 edges `0..11` (`fig:cube-group`):
`UF`, `UR`, `UB`, `UL`, `FR`, `FL`, `BR`, `BL`, `DF`, `DR`, `DB`, `DL`. -/
def edgePair : Fin 12 → Fin 54 × Fin 54
  | 0 => (7, 19) | 1 => (5, 28) | 2 => (1, 37) | 3 => (3, 10)
  | 4 => (23, 30) | 5 => (21, 14) | 6 => (39, 32) | 7 => (41, 12)
  | 8 => (46, 25) | 9 => (50, 34) | 10 => (52, 43) | 11 => (48, 16)

/-- Definitional unfolding of `RubiksCube.edgePair`. -/
theorem edgePair_def (j : Fin 12) :
    edgePair j =
      match j with
      | 0 => (7, 19) | 1 => (5, 28) | 2 => (1, 37) | 3 => (3, 10)
      | 4 => (23, 30) | 5 => (21, 14) | 6 => (39, 32) | 7 => (41, 12)
      | 8 => (46, 25) | 9 => (50, 34) | 10 => (52, 43) | 11 => (48, 16) := by
  fin_cases j <;> rfl

/-- The 0-based center sticker index for each of the 6 faces `[4, 13, 22, 31, 40, 49]`. -/
def centerSticker : Fin 6 → Fin 54
  | 0 => 4 | 1 => 13 | 2 => 22 | 3 => 31 | 4 => 40 | 5 => 49

/-- Definitional unfolding of `RubiksCube.centerSticker`. -/
theorem centerSticker_def (k : Fin 6) :
    centerSticker k =
      match k with
      | 0 => 4 | 1 => 13 | 2 => 22 | 3 => 31 | 4 => 40 | 5 => 49 := by
  fin_cases k <;> rfl

/-- Maps cubie-sticker coordinates `(Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6` to `Fin 54`. -/
def cubieStickerToFin54 : (Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6 → Fin 54
  | .inl (i, x) =>
    let t := cornerTriple i
    match x.val with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
  | .inr (.inl (j, y)) => let p := edgePair j; if y.val = 0 then p.1 else p.2
  | .inr (.inr k) => centerSticker k

/-- Maps a sticker index `Fin 54` to its cubie-sticker coordinate. -/
def fin54ToCubieSticker (s : Fin 54) : (Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6 :=
  match s.1 with
  | 0 => .inl (2, 0) | 1 => .inr (.inl (2, 0)) | 2 => .inl (1, 0) | 3 => .inr (.inl (3, 0))
  | 4 => .inr (.inr 0) | 5 => .inr (.inl (1, 0)) | 6 => .inl (3, 0) | 7 => .inr (.inl (0, 0))
  | 8 => .inl (0, 0) | 9 => .inl (2, 1) | 10 => .inr (.inl (3, 1)) | 11 => .inl (3, 2)
  | 12 => .inr (.inl (7, 1)) | 13 => .inr (.inr 1) | 14 => .inr (.inl (5, 1)) | 15 => .inl (6, 2)
  | 16 => .inr (.inl (11, 1)) | 17 => .inl (5, 1) | 18 => .inl (3, 1) | 19 => .inr (.inl (0, 1))
  | 20 => .inl (0, 2) | 21 => .inr (.inl (5, 0)) | 22 => .inr (.inr 2) | 23 => .inr (.inl (4, 0))
  | 24 => .inl (5, 2) | 25 => .inr (.inl (8, 1)) | 26 => .inl (4, 1) | 27 => .inl (0, 1)
  | 28 => .inr (.inl (1, 1)) | 29 => .inl (1, 2) | 30 => .inr (.inl (4, 1)) | 31 => .inr (.inr 3)
  | 32 => .inr (.inl (6, 1)) | 33 => .inl (4, 2) | 34 => .inr (.inl (9, 1)) | 35 => .inl (7, 1)
  | 36 => .inl (1, 1) | 37 => .inr (.inl (2, 1)) | 38 => .inl (2, 2) | 39 => .inr (.inl (6, 0))
  | 40 => .inr (.inr 4) | 41 => .inr (.inl (7, 0)) | 42 => .inl (7, 2) | 43 => .inr (.inl (10, 1))
  | 44 => .inl (6, 1) | 45 => .inl (5, 0) | 46 => .inr (.inl (8, 0)) | 47 => .inl (4, 0)
  | 48 => .inr (.inl (11, 0)) | 49 => .inr (.inr 5) | 50 => .inr (.inl (9, 0)) | 51 => .inl (6, 0)
  | 52 => .inr (.inl (10, 0)) | _ => .inl (7, 0)

/-- `fin54ToCubieSticker` is a left inverse to `cubieStickerToFin54`. -/
@[simp]
theorem cubieStickerEquiv_left_inv :
    ∀ x : (Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6,
      fin54ToCubieSticker (cubieStickerToFin54 x) = x := by decide

/-- `cubieStickerToFin54` is a left inverse to `fin54ToCubieSticker`. -/
@[simp]
theorem cubieStickerEquiv_right_inv :
    ∀ s : Fin 54, cubieStickerToFin54 (fin54ToCubieSticker s) = s := by decide

/-- Explicit equivalence partitioning the 54 stickers into 8 corner triples (`Fin 8 × ZMod 3`),
12 edge pairs (`Fin 12 × ZMod 2`), and 6 center stickers (`Fin 6`). -/
def cubieStickerEquiv :
    ((Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6) ≃ Fin 54 where
  toFun := cubieStickerToFin54
  invFun := fin54ToCubieSticker
  left_inv := cubieStickerEquiv_left_inv
  right_inv := cubieStickerEquiv_right_inv

/-- Definitional unfolding of `RubiksCube.cubieStickerEquiv`. -/
theorem cubieStickerEquiv_def :
    cubieStickerEquiv =
      { toFun := cubieStickerToFin54
        invFun := fin54ToCubieSticker
        left_inv := cubieStickerEquiv_left_inv
        right_inv := cubieStickerEquiv_right_inv } := rfl

@[simp, grind =]
theorem cubieStickerEquiv_apply (x : (Fin 8 × ZMod 3) ⊕ (Fin 12 × ZMod 2) ⊕ Fin 6) :
    cubieStickerEquiv x = cubieStickerToFin54 x := rfl

@[simp, grind =]
theorem cubieStickerEquiv_symm_apply (s : Fin 54) :
    cubieStickerEquiv.symm s = fin54ToCubieSticker s := rfl

/-- Faithful homomorphism embedding `CubieGroup` into `Equiv.Perm (Fin 54)` via the imprimitive
wreath-product actions on corners and edges and the trivial action on centers. -/
def cubieToPerm54 : CubieGroup →* Equiv.Perm (Fin 54) where
  toFun c :=
    cubieStickerEquiv.permCongr
      (Equiv.sumCongr
        (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 3)) (Fin 8) (ZMod 3) c.1)
        (Equiv.sumCongr
          (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 2)) (Fin 12) (ZMod 2) c.2)
          (1 : Equiv.Perm (Fin 6))))
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, map_one, Equiv.Perm.sumCongr_one]
    exact cubieStickerEquiv.permCongrHom.map_one
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [← Equiv.permCongr_mul]
    simp

/-- Definitional unfolding of `RubiksCube.cubieToPerm54`. -/
theorem cubieToPerm54_def (c : CubieGroup) :
    cubieToPerm54 c =
      cubieStickerEquiv.permCongr
        (Equiv.sumCongr
          (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 3)) (Fin 8) (ZMod 3) c.1)
          (Equiv.sumCongr
            (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 2)) (Fin 12) (ZMod 2)
              c.2)
            (1 : Equiv.Perm (Fin 6)))) := rfl

@[simp, grind =]
theorem cubieToPerm54_apply (c : CubieGroup) (s : Fin 54) :
    cubieToPerm54 c s =
      cubieStickerEquiv
        (Equiv.sumCongr
          (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 3)) (Fin 8) (ZMod 3) c.1)
          (Equiv.sumCongr
            (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod 2)) (Fin 12) (ZMod 2)
              c.2)
            (1 : Equiv.Perm (Fin 6)))
          (cubieStickerEquiv.symm s)) := rfl

theorem cubieToPerm54_corner (c : CubieGroup) (i : Fin 8) (x : ZMod 3) :
    cubieToPerm54 c (cubieStickerEquiv (.inl (i, x))) =
      cubieStickerEquiv (.inl (c.1.right i, c.1.left (c.1.right i) • x)) := by
  simp

theorem cubieToPerm54_edge (c : CubieGroup) (j : Fin 12) (y : ZMod 2) :
    cubieToPerm54 c (cubieStickerEquiv (.inr (.inl (j, y)))) =
      cubieStickerEquiv (.inr (.inl (c.2.right j, c.2.left (c.2.right j) • y))) := by
  simp

theorem cubieToPerm54_center (c : CubieGroup) (k : Fin 6) :
    cubieToPerm54 c (cubieStickerEquiv (.inr (.inr k))) =
      cubieStickerEquiv (.inr (.inr k)) := by
  simp

/-- The sticker realization `cubieToPerm54 : CubieGroup →* Equiv.Perm (Fin 54)` is injective. -/
theorem cubieToPerm54_injective : Function.Injective cubieToPerm54 := by
  intro a b hab
  have h1 := cubieStickerEquiv.permCongrHom.injective hab
  change Equiv.Perm.sumCongrHom _ _ (_, _) = Equiv.Perm.sumCongrHom _ _ (_, _) at h1
  have h2 := Equiv.Perm.sumCongrHom_injective h1
  have hcorners : a.1 = b.1 :=
    TauCeti.WreathProduct.imprimitiveToPerm_injective (Multiplicative (ZMod 3)) (Fin 8) (ZMod 3)
      (congrArg Prod.fst h2)
  have h2r := congrArg Prod.snd h2
  change Equiv.Perm.sumCongrHom _ _ (_, _) = Equiv.Perm.sumCongrHom _ _ (_, _) at h2r
  have hedges : a.2 = b.2 :=
    TauCeti.WreathProduct.imprimitiveToPerm_injective (Multiplicative (ZMod 2)) (Fin 12) (ZMod 2)
      (congrArg Prod.fst (Equiv.Perm.sumCongrHom_injective h2r))
  exact Prod.ext hcorners hedges

/-! ### 3. Face Moves in `CubieGroup` and Connection to `RubiksGroup` -/

/-- Corner twist table modulo `3` for each clockwise face turn. -/
def cornerTwistOfFace : Face → Fin 8 → ZMod 3
  | .R => fun | 0 => 2 | 1 => 1 | 4 => 1 | 7 => 2 | _ => 0
  | .L => fun | 2 => 2 | 3 => 1 | 5 => 2 | 6 => 1 | _ => 0
  | .F => fun | 0 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 0
  | .B => fun | 1 => 2 | 2 => 1 | 6 => 2 | 7 => 1 | _ => 0
  | _ => fun _ ↦ 0

/-- Four-cycle of corner indices for each clockwise face turn. -/
def cornerCycleOfFace : Face → List (Fin 8)
  | .R => [0, 1, 7, 4] | .L => [2, 3, 5, 6] | .U => [0, 3, 2, 1]
  | .D => [4, 7, 6, 5] | .F => [0, 4, 5, 3] | .B => [1, 2, 6, 7]

/-- Edge flip table modulo `2` for each clockwise face turn. -/
def edgeFlipOfFace : Face → Fin 12 → ZMod 2
  | .F => fun | 0 => 1 | 4 => 1 | 5 => 1 | 8 => 1 | _ => 0
  | .B => fun | 2 => 1 | 6 => 1 | 7 => 1 | 10 => 1 | _ => 0
  | _ => fun _ ↦ 0

/-- Four-cycle of edge indices for each clockwise face turn. -/
def edgeCycleOfFace : Face → List (Fin 12)
  | .R => [1, 6, 9, 4] | .L => [3, 5, 11, 7] | .U => [0, 3, 2, 1]
  | .D => [8, 9, 10, 11] | .F => [0, 4, 8, 5] | .B => [2, 7, 10, 6]

/-- The canonical element of `CubieGroup` corresponding to a clockwise $90^\circ$ turn of face
`f : Face`. -/
def faceMoveCubie (f : Face) : CubieGroup :=
  ( ⟨fun i ↦ Multiplicative.ofAdd (cornerTwistOfFace f i), List.formPerm (cornerCycleOfFace f)⟩,
    ⟨fun j ↦ Multiplicative.ofAdd (edgeFlipOfFace f j), List.formPerm (edgeCycleOfFace f)⟩ )

/-- Definitional unfolding of `RubiksCube.faceMoveCubie`. -/
theorem faceMoveCubie_def (f : Face) :
    faceMoveCubie f =
      ( ⟨fun i ↦ Multiplicative.ofAdd (cornerTwistOfFace f i), List.formPerm (cornerCycleOfFace f)⟩,
        ⟨fun j ↦ Multiplicative.ofAdd (edgeFlipOfFace f j), List.formPerm (edgeCycleOfFace f)⟩ ) :=
  rfl

/-- The `CubieGroup` element associated to a Singmaster generator `m : RubiksGen`. -/
def genCubie : RubiksGen → CubieGroup
  | (f, .cw) => faceMoveCubie f
  | (f, .half) => faceMoveCubie f ^ 2
  | (f, .ccw) => (faceMoveCubie f)⁻¹

/-- Definitional unfolding of `RubiksCube.genCubie`. -/
theorem genCubie_def (m : RubiksGen) :
    genCubie m =
      match m with
      | (f, .cw) => faceMoveCubie f
      | (f, .half) => faceMoveCubie f ^ 2
      | (f, .ccw) => (faceMoveCubie f)⁻¹ := rfl

@[simp, grind =]
theorem genCubie_cw (f : Face) : genCubie (f, .cw) = faceMoveCubie f := rfl

@[simp, grind =]
theorem genCubie_half (f : Face) : genCubie (f, .half) = faceMoveCubie f ^ 2 := rfl

@[simp, grind =]
theorem genCubie_ccw (f : Face) : genCubie (f, .ccw) = (faceMoveCubie f)⁻¹ := rfl

/-- Realizing `faceMoveCubie f` on the 54 stickers yields `faceMove f`. -/
@[simp]
theorem cubieToPerm54_faceMoveCubie (f : Face) :
    cubieToPerm54 (faceMoveCubie f) = faceMove f := by
  apply Equiv.Perm.ext
  intro s
  suffices h : ∀ u,
      cubieToPerm54 (faceMoveCubie f) (cubieStickerEquiv u) = faceMove f (cubieStickerEquiv u) by
    simpa only [Equiv.apply_symm_apply] using h (cubieStickerEquiv.symm s)
  intro u
  rcases u with ⟨i, x⟩ | ⟨⟨j, y⟩ | k⟩
  · rw [cubieToPerm54_corner]
    revert f i x
    decide
  · rw [cubieToPerm54_edge]
    revert f j y
    decide
  · rw [cubieToPerm54_center]
    revert f k
    decide

/-- Realizing `genCubie m` on the 54 stickers yields `genPerm m`. -/
@[simp]
theorem cubieToPerm54_genCubie (m : RubiksGen) :
    cubieToPerm54 (genCubie m) = genPerm m := by
  rcases m with ⟨f, t⟩
  cases t <;> simp

/-- The subgroup of `CubieGroup` generated by the six clockwise face turns `faceMoveCubie`. -/
def RubiksCubieSubgroup : Subgroup CubieGroup :=
  Subgroup.closure (Set.range faceMoveCubie)

/-- Definitional unfolding of `RubiksCube.RubiksCubieSubgroup`. -/
theorem rubiksCubieSubgroup_def :
    RubiksCubieSubgroup = Subgroup.closure (Set.range faceMoveCubie) := rfl

/-- Every clockwise face turn `faceMoveCubie f` belongs to `RubiksCubieSubgroup`. -/
theorem faceMoveCubie_mem_rubiksCubieSubgroup (f : Face) :
    faceMoveCubie f ∈ RubiksCubieSubgroup :=
  Subgroup.subset_closure ⟨f, rfl⟩

/-- Every Singmaster generator `genCubie m` belongs to `RubiksCubieSubgroup`. -/
theorem genCubie_mem_rubiksCubieSubgroup (m : RubiksGen) :
    genCubie m ∈ RubiksCubieSubgroup := by
  rcases m with ⟨f, t⟩
  cases t
  · exact faceMoveCubie_mem_rubiksCubieSubgroup f
  · exact Subgroup.pow_mem _ (faceMoveCubie_mem_rubiksCubieSubgroup f) 2
  · exact Subgroup.inv_mem _ (faceMoveCubie_mem_rubiksCubieSubgroup f)

private lemma range_faceMove_eq :
    Set.range faceMove = {moveR, moveL, moveU, moveD, moveF, moveB} := by
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, moveR_def, moveL_def,
    moveU_def, moveD_def, moveF_def, moveB_def]
  constructor
  · rintro ⟨f, rfl⟩; cases f <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.R, rfl⟩
    · exact ⟨.L, rfl⟩
    · exact ⟨.U, rfl⟩
    · exact ⟨.D, rfl⟩
    · exact ⟨.F, rfl⟩
    · exact ⟨.B, rfl⟩

/-- The image of `RubiksCubieSubgroup` under `cubieToPerm54` is `RubiksGroup`. -/
theorem map_cubieToPerm54_rubiksCubieSubgroup :
    Subgroup.map cubieToPerm54 RubiksCubieSubgroup = RubiksGroup := by
  rw [rubiksCubieSubgroup_def, MonoidHom.map_closure, ← Set.range_comp]
  have himage : cubieToPerm54 ∘ faceMoveCubie = faceMove := by ext f s; simp
  rw [himage, range_faceMove_eq, rubiksGroup_eq_closure_faces]

/-- Canonical group isomorphism between `RubiksCubieSubgroup` and `RubiksGroup`. -/
noncomputable def rubiksCubieEquiv : RubiksCubieSubgroup ≃* RubiksGroup :=
  (RubiksCubieSubgroup.equivMapOfInjective cubieToPerm54 cubieToPerm54_injective).trans
    (MulEquiv.subgroupCongr map_cubieToPerm54_rubiksCubieSubgroup)

@[simp]
theorem rubiksCubieEquiv_apply (c : RubiksCubieSubgroup) :
    (rubiksCubieEquiv c : Equiv.Perm (Fin 54)) = cubieToPerm54 c.1 := rfl

@[simp]
theorem rubiksCubieEquiv_symm_apply_coe (g : RubiksGroup) :
    cubieToPerm54 (rubiksCubieEquiv.symm g).1 = g.1 := by
  simpa only [rubiksCubieEquiv_apply] using
    congrArg Subtype.val (rubiksCubieEquiv.apply_symm_apply g)

/-! ### 4. Cubology Invariants and Forward Fundamental Theorem -/

/-- The parity (`sign : ℤˣ`) of the corner permutation of `c : CubieGroup`. -/
def cornerParity (c : CubieGroup) : ℤˣ := Equiv.Perm.sign c.1.right

/-- Definitional unfolding of `RubiksCube.cornerParity`. -/
theorem cornerParity_def (c : CubieGroup) : cornerParity c = Equiv.Perm.sign c.1.right := rfl

@[simp, grind =]
theorem cornerParity_one : cornerParity 1 = 1 := by simp [cornerParity_def]

@[simp, grind =]
theorem cornerParity_mul (a b : CubieGroup) :
    cornerParity (a * b) = cornerParity a * cornerParity b := by simp [cornerParity_def]

@[simp, grind =]
theorem cornerParity_inv (c : CubieGroup) : cornerParity c⁻¹ = (cornerParity c)⁻¹ := by
  simp [cornerParity_def]

/-- The parity (`sign : ℤˣ`) of the edge permutation of `c : CubieGroup`. -/
def edgeParity (c : CubieGroup) : ℤˣ := Equiv.Perm.sign c.2.right

/-- Definitional unfolding of `RubiksCube.edgeParity`. -/
theorem edgeParity_def (c : CubieGroup) : edgeParity c = Equiv.Perm.sign c.2.right := rfl

@[simp, grind =]
theorem edgeParity_one : edgeParity 1 = 1 := by simp [edgeParity_def]

@[simp, grind =]
theorem edgeParity_mul (a b : CubieGroup) :
    edgeParity (a * b) = edgeParity a * edgeParity b := by simp [edgeParity_def]

@[simp, grind =]
theorem edgeParity_inv (c : CubieGroup) : edgeParity c⁻¹ = (edgeParity c)⁻¹ := by
  simp [edgeParity_def]

/-- Total corner twist modulo `3` of `c : CubieGroup`. -/
def cornerTwistSum (c : CubieGroup) : ZMod 3 := ∑ i : Fin 8, Multiplicative.toAdd (c.1.left i)

/-- Definitional unfolding of `RubiksCube.cornerTwistSum`. -/
theorem cornerTwistSum_def (c : CubieGroup) :
    cornerTwistSum c = ∑ i : Fin 8, Multiplicative.toAdd (c.1.left i) := rfl

@[simp, grind =]
theorem cornerTwistSum_one : cornerTwistSum 1 = 0 := by simp [cornerTwistSum_def]

@[simp, grind =]
theorem cornerTwistSum_mul (a b : CubieGroup) :
    cornerTwistSum (a * b) = cornerTwistSum a + cornerTwistSum b := by
  simp only [cornerTwistSum_def, Prod.fst_mul, TauCeti.PermutationWreathProduct.mul_left,
    toAdd_mul, Finset.sum_add_distrib]
  congr 1
  simpa [Equiv.Perm.smul_def] using
    Fintype.sum_equiv a.1.right⁻¹ _ (fun i ↦ Multiplicative.toAdd (b.1.left i)) fun _ ↦ rfl

@[simp, grind =]
theorem cornerTwistSum_inv (c : CubieGroup) : cornerTwistSum c⁻¹ = -cornerTwistSum c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cornerTwistSum_mul, inv_mul_cancel, cornerTwistSum_one]

/-- Total edge flip modulo `2` of `c : CubieGroup`. -/
def edgeFlipSum (c : CubieGroup) : ZMod 2 := ∑ j : Fin 12, Multiplicative.toAdd (c.2.left j)

/-- Definitional unfolding of `RubiksCube.edgeFlipSum`. -/
theorem edgeFlipSum_def (c : CubieGroup) :
    edgeFlipSum c = ∑ j : Fin 12, Multiplicative.toAdd (c.2.left j) := rfl

@[simp, grind =]
theorem edgeFlipSum_one : edgeFlipSum 1 = 0 := by simp [edgeFlipSum_def]

@[simp, grind =]
theorem edgeFlipSum_mul (a b : CubieGroup) :
    edgeFlipSum (a * b) = edgeFlipSum a + edgeFlipSum b := by
  simp only [edgeFlipSum_def, Prod.snd_mul, TauCeti.PermutationWreathProduct.mul_left,
    toAdd_mul, Finset.sum_add_distrib]
  congr 1
  simpa [Equiv.Perm.smul_def] using
    Fintype.sum_equiv a.2.right⁻¹ _ (fun j ↦ Multiplicative.toAdd (b.2.left j)) fun _ ↦ rfl

@[simp, grind =]
theorem edgeFlipSum_inv (c : CubieGroup) : edgeFlipSum c⁻¹ = -edgeFlipSum c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← edgeFlipSum_mul, inv_mul_cancel, edgeFlipSum_one]

private lemma zmod3_split (x : ZMod 3) :
    x = (if x = 1 then (1 : ZMod 3) else 0) + (if x = 2 then (2 : ZMod 3) else 0) := by
  fin_cases x <;> rfl

private lemma zmod2_split (x : ZMod 2) : x = if x = 1 then (1 : ZMod 2) else 0 := by
  fin_cases x <;> rfl

/-- The total corner twist modulo `3` vanishes if and only if the number of clockwise-twisted
corners equals the number of counterclockwise-twisted corners modulo `3` (`thm:fundamental-thm`). -/
theorem cornerTwistSum_eq_zero_iff (c : CubieGroup) :
    cornerTwistSum c = 0 ↔
      (((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 1).card : ZMod 3) =
        ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 2).card : ZMod 3)) := by
  have hsum :
      cornerTwistSum c =
        ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 1).card : ZMod 3) -
          ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 2).card : ZMod 3) := by
    rw [cornerTwistSum_def]
    calc (∑ i : Fin 8, Multiplicative.toAdd (c.1.left i))
        = ∑ i : Fin 8, ((if Multiplicative.toAdd (c.1.left i) = 1 then (1 : ZMod 3) else 0) +
            (if Multiplicative.toAdd (c.1.left i) = 2 then (2 : ZMod 3) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ zmod3_split _
      _ = (∑ i : Fin 8, if c.1.left i = Multiplicative.ofAdd 1 then (1 : ZMod 3) else 0) +
            (∑ i : Fin 8, if c.1.left i = Multiplicative.ofAdd 2 then (2 : ZMod 3) else 0) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ = ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 1).card : ZMod 3) +
            2 * ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 2).card :
              ZMod 3) := by
          simp only [Finset.sum_boole, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 1).card : ZMod 3) -
            ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 2).card : ZMod 3) := by
          rw [show (2 : ZMod 3) = -1 by decide]
          ring
  rw [hsum, sub_eq_zero]

/-- The total edge flip modulo `2` vanishes if and only if the number of flipped edges is even
(`thm:fundamental-thm`). -/
theorem edgeFlipSum_eq_zero_iff (c : CubieGroup) :
    edgeFlipSum c = 0 ↔
      Even (Finset.univ.filter fun j ↦ c.2.left j = Multiplicative.ofAdd 1).card := by
  have hsum :
      edgeFlipSum c =
        ((Finset.univ.filter fun j ↦ c.2.left j = Multiplicative.ofAdd 1).card : ZMod 2) := by
    rw [edgeFlipSum_def]
    calc (∑ j : Fin 12, Multiplicative.toAdd (c.2.left j))
        = ∑ j : Fin 12, if Multiplicative.toAdd (c.2.left j) = 1 then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ zmod2_split _
      _ = ∑ j : Fin 12, if c.2.left j = Multiplicative.ofAdd 1 then (1 : ZMod 2) else 0 := rfl
      _ = ((Finset.univ.filter fun j ↦ c.2.left j = Multiplicative.ofAdd 1).card : ZMod 2) := by
          simp [Finset.sum_boole]
  rw [hsum, ZMod.natCast_eq_zero_iff_even]

/-- The three Cubology constraints on a cubie rearrangement `c : CubieGroup`: equal corner and
edge permutation parity, zero total corner twist modulo `3`, and zero total edge flip modulo `2`
(`thm:fundamental-thm`). -/
def IsValidCubology (c : CubieGroup) : Prop :=
  cornerParity c = edgeParity c ∧ cornerTwistSum c = 0 ∧ edgeFlipSum c = 0

/-- Definitional unfolding of `RubiksCube.IsValidCubology`. -/
theorem isValidCubology_def (c : CubieGroup) :
    IsValidCubology c =
      (cornerParity c = edgeParity c ∧ cornerTwistSum c = 0 ∧ edgeFlipSum c = 0) := rfl

/-- Characterization of `IsValidCubology` in terms of equal parity, equal counts of clockwise and
counterclockwise corner twists modulo `3`, and an even number of flipped edges. -/
theorem isValidCubology_iff (c : CubieGroup) :
    IsValidCubology c ↔
      cornerParity c = edgeParity c ∧
        (((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 1).card : ZMod 3) =
          ((Finset.univ.filter fun i ↦ c.1.left i = Multiplicative.ofAdd 2).card : ZMod 3)) ∧
        Even (Finset.univ.filter fun j ↦ c.2.left j = Multiplicative.ofAdd 1).card := by
  rw [isValidCubology_def, cornerTwistSum_eq_zero_iff, edgeFlipSum_eq_zero_iff]

/-- The Cubology invariant homomorphism
`CubieGroup →* ℤˣ × Multiplicative (ZMod 3) × Multiplicative (ZMod 2)` measuring parity mismatch,
total corner twist, and total edge flip. -/
def cubologyInvariant :
    CubieGroup →* ℤˣ × Multiplicative (ZMod 3) × Multiplicative (ZMod 2) where
  toFun c :=
    ( cornerParity c * (edgeParity c)⁻¹,
      Multiplicative.ofAdd (cornerTwistSum c), Multiplicative.ofAdd (edgeFlipSum c) )
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [mul_comm, mul_left_comm, mul_assoc, ofAdd_add]

/-- Definitional unfolding of `RubiksCube.cubologyInvariant`. -/
theorem cubologyInvariant_def (c : CubieGroup) :
    cubologyInvariant c =
      ( cornerParity c * (edgeParity c)⁻¹,
        Multiplicative.ofAdd (cornerTwistSum c), Multiplicative.ofAdd (edgeFlipSum c) ) := rfl

@[simp, grind =]
theorem cubologyInvariant_apply (c : CubieGroup) :
    cubologyInvariant c =
      ( cornerParity c * (edgeParity c)⁻¹,
        Multiplicative.ofAdd (cornerTwistSum c), Multiplicative.ofAdd (edgeFlipSum c) ) := rfl

/-- The subgroup of all cubie rearrangements satisfying the three Cubology constraints, defined as
the kernel of `cubologyInvariant`. -/
def validCubologySubgroup : Subgroup CubieGroup := cubologyInvariant.ker

/-- Definitional unfolding of `RubiksCube.validCubologySubgroup`. -/
theorem validCubologySubgroup_def : validCubologySubgroup = cubologyInvariant.ker := rfl

/-- Membership in `validCubologySubgroup` is equivalent to `IsValidCubology`. -/
@[simp, grind =]
theorem mem_validCubologySubgroup_iff {c : CubieGroup} :
    c ∈ validCubologySubgroup ↔ IsValidCubology c := by
  rw [validCubologySubgroup_def, MonoidHom.mem_ker, cubologyInvariant_apply, isValidCubology_def,
    Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_one, Prod.snd_one, mul_inv_eq_one, ofAdd_eq_one]

private lemma sign_formPerm_four {α : Type*} [DecidableEq α] [Fintype α] {a b c d : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    Equiv.Perm.sign (List.formPerm [a, b, c, d]) = -1 := by
  rw [List.formPerm_cons_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
    List.formPerm_singleton, mul_one, map_mul, map_mul,
    Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc, Equiv.Perm.sign_swap hcd]
  decide

private lemma cornerParity_faceMoveCubie (f : Face) : cornerParity (faceMoveCubie f) = -1 := by
  rw [cornerParity_def, faceMoveCubie_def]
  cases f <;> exact (by
    dsimp only [cornerCycleOfFace]
    exact sign_formPerm_four (by decide) (by decide) (by decide))

private lemma edgeParity_faceMoveCubie (f : Face) : edgeParity (faceMoveCubie f) = -1 := by
  rw [edgeParity_def, faceMoveCubie_def]
  cases f <;> exact (by
    dsimp only [edgeCycleOfFace]
    exact sign_formPerm_four (by decide) (by decide) (by decide))

private lemma faceMoveCubie_mem_validCubologySubgroup (f : Face) :
    faceMoveCubie f ∈ validCubologySubgroup := by
  rw [mem_validCubologySubgroup_iff, isValidCubology_def]
  refine ⟨by rw [cornerParity_faceMoveCubie, edgeParity_faceMoveCubie], ?_, ?_⟩ <;>
    cases f <;> decide

/-- Forward direction of the Fundamental Theorem of Cubology (`thm:fundamental-thm`): every
element of `RubiksCubieSubgroup` satisfies all three Cubology invariants. -/
theorem rubiksCubieSubgroup_le_valid : RubiksCubieSubgroup ≤ validCubologySubgroup := by
  rw [rubiksCubieSubgroup_def, Subgroup.closure_le]
  rintro c ⟨f, rfl⟩
  exact faceMoveCubie_mem_validCubologySubgroup f

/-- Forward direction of `thm:fundamental-thm` for `RubiksGroup`: every reachable sticker
permutation `g ∈ RubiksGroup` is realized by a `CubieGroup` element satisfying
`IsValidCubology`. -/
theorem isValidCubology_of_mem_rubiksGroup {g : Equiv.Perm (Fin 54)} (hg : g ∈ RubiksGroup) :
    ∃ c : CubieGroup, cubieToPerm54 c = g ∧ IsValidCubology c := by
  refine ⟨(rubiksCubieEquiv.symm ⟨g, hg⟩).1, rubiksCubieEquiv_symm_apply_coe ⟨g, hg⟩, ?_⟩
  exact mem_validCubologySubgroup_iff.mp
    (rubiksCubieSubgroup_le_valid (rubiksCubieEquiv.symm ⟨g, hg⟩).2)

/-- Any `CubieGroup` element whose sticker realization lies in `RubiksGroup` satisfies
`IsValidCubology`. -/
theorem isValidCubology_of_cubieToPerm54_mem {c : CubieGroup}
    (hc : cubieToPerm54 c ∈ RubiksGroup) : IsValidCubology c := by
  obtain ⟨c', hc', hvalid⟩ := isValidCubology_of_mem_rubiksGroup hc
  rwa [cubieToPerm54_injective hc'] at hvalid

/-! ### 5. The Three Non-Valid Operations and 1-of-12 Coset Theorem -/

/-- Invalid operation 1 (`fig:operation1`, `demigod.tex` line 61): flip the `UF` edge
(edge `0`, stickers `7` and `19`). -/
def opFlipEdgeUF : CubieGroup :=
  (1, SemidirectProduct.inl (Pi.mulSingle (0 : Fin 12) (Multiplicative.ofAdd (1 : ZMod 2))))

/-- Definitional unfolding of `RubiksCube.opFlipEdgeUF`. -/
theorem opFlipEdgeUF_def :
    opFlipEdgeUF =
      (1, SemidirectProduct.inl (Pi.mulSingle (0 : Fin 12) (Multiplicative.ofAdd (1 : ZMod 2)))) :=
  rfl

/-- Invalid operation 2 (`fig:operation2`, `demigod.tex` line 62): swap the `UFL` and `UFR`
corners (corners `3` and `0`). -/
def opSwapUflUfr : CubieGroup :=
  (SemidirectProduct.inr (Equiv.swap 3 0), 1)

/-- Definitional unfolding of `RubiksCube.opSwapUflUfr`. -/
theorem opSwapUflUfr_def :
    opSwapUflUfr = (SemidirectProduct.inr (Equiv.swap 3 0), 1) := rfl

/-- Invalid operation 3 (`fig:operation3`, `demigod.tex` line 63): turn the `DFR` corner
(corner `4`) clockwise by `+1 : ZMod 3`. -/
def opTwistCornerDFR : CubieGroup :=
  (SemidirectProduct.inl (Pi.mulSingle (4 : Fin 8) (Multiplicative.ofAdd (1 : ZMod 3))), 1)

/-- Definitional unfolding of `RubiksCube.opTwistCornerDFR`. -/
theorem opTwistCornerDFR_def :
    opTwistCornerDFR =
      (SemidirectProduct.inl (Pi.mulSingle (4 : Fin 8) (Multiplicative.ofAdd (1 : ZMod 3))), 1) :=
  rfl

theorem cubologyInvariant_opFlipEdgeUF :
    cubologyInvariant opFlipEdgeUF = (1, 1, Multiplicative.ofAdd 1) := by
  rw [cubologyInvariant_apply, opFlipEdgeUF_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [cornerParity_def, edgeParity_def]
  · simp [cornerTwistSum_def]
  · simp [edgeFlipSum_def, Pi.mulSingle_apply]

theorem cubologyInvariant_opSwapUflUfr :
    cubologyInvariant opSwapUflUfr = (-1, 1, 1) := by
  rw [cubologyInvariant_apply, opSwapUflUfr_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [cornerParity_def, edgeParity_def, Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 0)]
  · simp [cornerTwistSum_def]
  · simp [edgeFlipSum_def]

theorem cubologyInvariant_opTwistCornerDFR :
    cubologyInvariant opTwistCornerDFR = (1, Multiplicative.ofAdd 1, 1) := by
  rw [cubologyInvariant_apply, opTwistCornerDFR_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [cornerParity_def, edgeParity_def]
  · simp [cornerTwistSum_def, Pi.mulSingle_apply]
  · simp [edgeFlipSum_def]

private lemma not_mem_rubiksCubieSubgroup_of_invariant_ne_one {c : CubieGroup}
    (hc : cubologyInvariant c ≠ 1) : c ∉ RubiksCubieSubgroup := by
  intro hmem
  have hvalid : c ∈ validCubologySubgroup := rubiksCubieSubgroup_le_valid hmem
  rw [validCubologySubgroup_def, MonoidHom.mem_ker] at hvalid
  exact hc hvalid

/-- Flipping the `UF` edge alone is not a valid Rubik's cube move sequence. -/
theorem not_mem_rubiksCubieSubgroup_opFlipEdgeUF : opFlipEdgeUF ∉ RubiksCubieSubgroup :=
  not_mem_rubiksCubieSubgroup_of_invariant_ne_one (by rw [cubologyInvariant_opFlipEdgeUF]; decide)

/-- Swapping the `UFL` and `UFR` corners alone is not a valid Rubik's cube move sequence. -/
theorem not_mem_rubiksCubieSubgroup_opSwapUflUfr : opSwapUflUfr ∉ RubiksCubieSubgroup :=
  not_mem_rubiksCubieSubgroup_of_invariant_ne_one (by rw [cubologyInvariant_opSwapUflUfr]; decide)

/-- Twisting the `DFR` corner alone is not a valid Rubik's cube move sequence. -/
theorem not_mem_rubiksCubieSubgroup_opTwistCornerDFR : opTwistCornerDFR ∉ RubiksCubieSubgroup :=
  not_mem_rubiksCubieSubgroup_of_invariant_ne_one
    (by rw [cubologyInvariant_opTwistCornerDFR]; decide)

private lemma cubologyInvariant_ops (a : Fin 2) (b : Fin 2) (d : Fin 3) :
    cubologyInvariant (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1) =
      ((-1 : ℤˣ) ^ b.1, Multiplicative.ofAdd (d.1 : ZMod 3),
        Multiplicative.ofAdd (a.1 : ZMod 2)) := by
  simp only [map_mul, map_pow, cubologyInvariant_opFlipEdgeUF, cubologyInvariant_opSwapUflUfr,
    cubologyInvariant_opTwistCornerDFR]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [← ofAdd_nsmul]

private lemma unit_int_eq_neg_one_pow_iff (u : ℤˣ) (b : Fin 2) :
    (-1 : ℤˣ) ^ b.1 = u ↔ b = if u = 1 then 0 else 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> fin_cases b <;> decide

private lemma fin_cast_zmod_eq_iff (n : ℕ) [NeZero n] (x : ZMod n) (a : Fin n) :
    (a.1 : ZMod n) = x ↔ a = ⟨x.val, ZMod.val_lt x⟩ :=
  ⟨fun h ↦ by subst h; exact Fin.ext (ZMod.val_cast_of_lt a.2).symm,
   fun h ↦ by subst h; exact ZMod.natCast_zmod_val x⟩

/-- The Cubology invariant map
`cubologyInvariant : CubieGroup →* ℤˣ × Multiplicative (ZMod 3) × Multiplicative (ZMod 2)` is
surjective. -/
theorem cubologyInvariant_surjective : Function.Surjective cubologyInvariant := by
  rintro ⟨u, y, x⟩
  let b : Fin 2 := if u = 1 then 0 else 1
  let d : Fin 3 := ⟨(Multiplicative.toAdd y).val, ZMod.val_lt _⟩
  let a : Fin 2 := ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
  refine ⟨opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1, ?_⟩
  rw [cubologyInvariant_ops]
  refine Prod.ext ((unit_int_eq_neg_one_pow_iff u b).mpr rfl) (Prod.ext (by simp [d]) (by simp [a]))

/-- The valid Cubology subgroup has index `12` in `CubieGroup`. -/
theorem validCubologySubgroup_index : validCubologySubgroup.index = 12 := by
  rw [validCubologySubgroup_def, ← MonoidHom.comap_bot,
    Subgroup.index_comap_of_surjective _ cubologyInvariant_surjective, Subgroup.index_bot]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod]
  have hcardu : Fintype.card ℤˣ = 2 := by decide
  have hcard3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcard2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [hcardu, hcard3, hcard2]

private lemma ops_left_valid_iff (c : CubieGroup) (a : Fin 2) (b : Fin 2) (d : Fin 3) :
    IsValidCubology (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1 * c) ↔
      a = ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.2).val, ZMod.val_lt _⟩ ∧
        b = (if (cubologyInvariant c).1 = 1 then 0 else 1) ∧
        d = ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.1).val, ZMod.val_lt _⟩ := by
  rw [← mem_validCubologySubgroup_iff, validCubologySubgroup_def, MonoidHom.mem_ker, map_mul,
    cubologyInvariant_ops, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one]
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self, unit_int_eq_neg_one_pow_iff]
  have h3 : Multiplicative.ofAdd (d.1 : ZMod 3) * (cubologyInvariant c).2.1 = 1 ↔
      d = ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.1).val, ZMod.val_lt _⟩ := by
    rw [mul_eq_one_iff_eq_inv, ← ofAdd_toAdd (cubologyInvariant c).2.1, ← ofAdd_neg,
      EmbeddingLike.apply_eq_iff_eq, fin_cast_zmod_eq_iff]; rfl
  have h2 : Multiplicative.ofAdd (a.1 : ZMod 2) * (cubologyInvariant c).2.2 = 1 ↔
      a = ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.2).val, ZMod.val_lt _⟩ := by
    rw [mul_eq_one_iff_eq_inv, ← ofAdd_toAdd (cubologyInvariant c).2.2, ← ofAdd_neg,
      EmbeddingLike.apply_eq_iff_eq, fin_cast_zmod_eq_iff]; rfl
  rw [h3, h2]; tauto

/-- **1-of-12 Cubology Theorem (left action)** (`demigod.tex` lines 167–170): for any cubie
rearrangement `c : CubieGroup`, out of the `12` variants obtained by left-multiplying `c` by
`opFlipEdgeUF ^ a * opSwapUflUfr ^ b * opTwistCornerDFR ^ d` with `a : Fin 2`, `b : Fin 2`,
`d : Fin 3`, there is a unique choice satisfying `IsValidCubology`. -/
theorem existsUnique_validCubology_ops (c : CubieGroup) :
    ∃! a : Fin 2, ∃! b : Fin 2, ∃! d : Fin 3,
      IsValidCubology
        (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1 * c) := by
  let a₀ : Fin 2 := ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.2).val, ZMod.val_lt _⟩
  let b₀ : Fin 2 := if (cubologyInvariant c).1 = 1 then 0 else 1
  let d₀ : Fin 3 := ⟨(-Multiplicative.toAdd (cubologyInvariant c).2.1).val, ZMod.val_lt _⟩
  refine ⟨a₀, ⟨b₀, ⟨d₀, (ops_left_valid_iff c a₀ b₀ d₀).mpr ⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · intro d hd; exact ((ops_left_valid_iff c a₀ b₀ d).mp hd).2.2
  · rintro b ⟨d, hd, _⟩; exact ((ops_left_valid_iff c a₀ b d).mp hd).2.1
  · rintro a ⟨b, ⟨d, hd, _⟩, _⟩; exact ((ops_left_valid_iff c a b d).mp hd).1

/-- **1-of-12 Cubology Theorem (right action)** (`demigod.tex` lines 167–170): for any cubie
rearrangement `c : CubieGroup`, out of the `12` variants obtained by right-multiplying `c` by
`opFlipEdgeUF ^ a * opSwapUflUfr ^ b * opTwistCornerDFR ^ d`, there is a unique choice
satisfying `IsValidCubology`. -/
theorem existsUnique_validCubology_ops_right (c : CubieGroup) :
    ∃! a : Fin 2, ∃! b : Fin 2, ∃! d : Fin 3,
      IsValidCubology
        (c * (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1)) := by
  have hcomm : ∀ (a : Fin 2) (b : Fin 2) (d : Fin 3),
      IsValidCubology (c * (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1)) ↔
        IsValidCubology
          (opFlipEdgeUF ^ a.1 * opSwapUflUfr ^ b.1 * opTwistCornerDFR ^ d.1 * c) := fun a b d ↦ by
    simp only [← mem_validCubologySubgroup_iff, validCubologySubgroup_def, MonoidHom.mem_ker,
      map_mul, mul_comm]
  simp_rw [hcomm]
  exact existsUnique_validCubology_ops c

/-- The ambient cubie group `CubieGroup` has cardinality
`3 ^ 8 * 8! * 2 ^ 12 * 12! = 519024039293878272000`. -/
theorem card_cubieGroup : Fintype.card CubieGroup = 519024039293878272000 := by
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    TauCeti.WreathProduct.card, TauCeti.WreathProduct.card]
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  rw [h3, h2, Nat.card_fin, Nat.card_fin]
  norm_num [Nat.factorial]

/-- `Fintype` instance on `validCubologySubgroup`. -/
noncomputable scoped instance instFintypeValidCubologySubgroup : Fintype validCubologySubgroup :=
  Fintype.ofFinite validCubologySubgroup

/-- The valid Cubology subgroup has cardinality `43252003274489856000`. -/
theorem card_validCubologySubgroup : Fintype.card validCubologySubgroup = 43252003274489856000 := by
  have hmul := Subgroup.card_mul_index validCubologySubgroup
  rw [validCubologySubgroup_index, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_cubieGroup] at hmul
  omega

end RubiksCube
