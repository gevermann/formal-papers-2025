module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.SurfaceLayer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Explicit 3D Extended Layer Code Construction, Defect Branching, and Duality

This module constructs the 3D extended Layer Code (`Williamson2023`, `arXiv:2510.09218` §2 &
Appendix B) associated to any finite binary CSS code `C : InformationTheory.Coding.CSSCode` and
injective layer-coordinate placement `LayerCoords`, represented as a concrete block-triangular
`InformationTheory.Coding.CSSCode` built from `blueLayerCode`, `greyLayerCode`, and `redLayerCode`
glued along blue ($x$-oriented), red ($z$-oriented), and green ($y$-oriented) defect lines.

## Main definitions

* `Papers.arxiv_2510_09218.LayerCoords`: injective 3D coordinate placement of red ($x$),
  grey ($y$), and blue ($z$) surface-code layers inside an `Lx × Ly × Lz` box.
* `Papers.arxiv_2510_09218.LayerQubit`, `Papers.arxiv_2510_09218.LayerXCheck`,
  `Papers.arxiv_2510_09218.LayerZCheck`: 3-sector qubit and check index types.
* `Papers.arxiv_2510_09218.greenDefect`: $y$-oriented green defect indicator between blue
  layer `a` and red layer `b`, constructed from `C.orth` via `greenDefectVec`.
* `Papers.arxiv_2510_09218.layerCode`: the explicit 3D extended Layer Code `CSSCode`.
* `Papers.arxiv_2510_09218.dualQubitEquiv`, `Papers.arxiv_2510_09218.dualXToZEquiv`,
  `Papers.arxiv_2510_09218.dualZToXEquiv`: exact $X \leftrightarrow Z$ duality bijections.

## Main results

* `layerCode`: satisfies exact CSS orthogonality `hX * hZᵀ = 0`.
* `layerHZ_mulVec_blue`, `layerHZ_mulVec_grey`, `layerHZ_mulVec_red`: block lower-triangular
  action of `hZ` on blue, grey, and red layers.
* `layerHZ_G_mulVec_vecMul_ABG`, `sum_layerBRG_mulVec_of_ker_hZ`: exact defect-branching
  identities underpinning Stages 1–4 of Algorithm 1.
* `layerCode_dual_hX_eq`, `layerCode_dual_hZ_eq`: exact $X \leftrightarrow Z$ self-duality
  between `(layerCode C coords).swapXZ` and `layerCode C.swapXZ coords.dual`.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open QuantumCoding.CSSCode (repetitionParityCheck)

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-! ### 1. Layer Coordinates and 3-Sector Index Types -/

section Coords

/-- Injective 3D placement of red ($x$), grey ($y$), and blue ($z$) layers in an
`Lx × Ly × Lz` grid. -/
@[ext]
structure LayerCoords (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) where
  /-- $x$-coordinate of each red ($Z$-check) layer. -/
  xRed : rowZ → Fin (Lx + 1)
  /-- Distinct red layers lie at distinct $x$-coordinates. -/
  xRed_inj : Function.Injective xRed
  /-- $y$-coordinate of each grey (data-qubit) layer. -/
  yGrey : Q → Fin (Ly + 1)
  /-- Distinct grey layers lie at distinct $y$-coordinates. -/
  yGrey_inj : Function.Injective yGrey
  /-- $z$-coordinate of each blue ($X$-check) layer. -/
  zBlue : rowX → Fin (Lz + 1)
  /-- Distinct blue layers lie at distinct $z$-coordinates. -/
  zBlue_inj : Function.Injective zBlue

/-- Canonical `LayerCoords` constructor from cardinality bounds
`card rowZ ≤ Lx + 1`, `card Q ≤ Ly + 1`, `card rowX ≤ Lz + 1`. -/
noncomputable def LayerCoords.ofCardLe {rowX Q rowZ : Type*}
    [Fintype rowX] [Fintype Q] [Fintype rowZ] {Lx Ly Lz : ℕ}
    (hx : Fintype.card rowZ ≤ Lx + 1) (hy : Fintype.card Q ≤ Ly + 1)
    (hz : Fintype.card rowX ≤ Lz + 1) :
    LayerCoords rowX Q rowZ Lx Ly Lz where
  xRed := Fin.castLE hx ∘ Fintype.equivFin rowZ
  xRed_inj := (Fin.castLE_injective hx).comp (Fintype.equivFin rowZ).injective
  yGrey := Fin.castLE hy ∘ Fintype.equivFin Q
  yGrey_inj := (Fin.castLE_injective hy).comp (Fintype.equivFin Q).injective
  zBlue := Fin.castLE hz ∘ Fintype.equivFin rowX
  zBlue_inj := (Fin.castLE_injective hz).comp (Fintype.equivFin rowX).injective

/-- Dual coordinate placement swapping red and blue layers, exchanging `Lx ↔ Lz`, and
reversing the $y$-axis `y ↦ y.rev`. -/
def LayerCoords.dual {rowX Q rowZ : Type*} {Lx Ly Lz : ℕ}
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    LayerCoords rowZ Q rowX Lz Ly Lx where
  xRed := coords.zBlue
  xRed_inj := coords.zBlue_inj
  yGrey := fun q ↦ (coords.yGrey q).rev
  yGrey_inj := Fin.rev_injective.comp coords.yGrey_inj
  zBlue := coords.xRed
  zBlue_inj := coords.xRed_inj

/-- Generic 3-sector tagged sum (blue / grey / red) with shallow `DecidableEq` and `Fintype`. -/
inductive ThreeSector (B G R : Type*) where
  /-- Blue ($X$-check) sector element. -/
  | blue : B → ThreeSector B G R
  /-- Grey (data-qubit) sector element. -/
  | grey : G → ThreeSector B G R
  /-- Red ($Z$-check) sector element. -/
  | red : R → ThreeSector B G R
  deriving DecidableEq

/-- Equivalence between `ThreeSector B G R` and `B ⊕ (G ⊕ R)`. -/
def threeSectorEquivSum (B G R : Type*) : ThreeSector B G R ≃ B ⊕ (G ⊕ R) where
  toFun
    | .blue b => .inl b
    | .grey g => .inr (.inl g)
    | .red r => .inr (.inr r)
  invFun
    | .inl b => .blue b
    | .inr (.inl g) => .grey g
    | .inr (.inr r) => .red r
  left_inv
    | .blue _ => rfl
    | .grey _ => rfl
    | .red _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

instance instFintypeThreeSector {B G R : Type*} [Fintype B] [Fintype G] [Fintype R] :
    Fintype (ThreeSector B G R) :=
  Fintype.ofEquiv (B ⊕ (G ⊕ R)) (threeSectorEquivSum B G R).symm

/-- Cardinality of `ThreeSector B G R`. -/
theorem card_threeSector (B G R : Type*) [Fintype B] [Fintype G] [Fintype R] :
    Fintype.card (ThreeSector B G R) = Fintype.card B + (Fintype.card G + Fintype.card R) := by
  rw [Fintype.card_congr (threeSectorEquivSum B G R), Fintype.card_sum, Fintype.card_sum]

/-- Sum over `ThreeSector B G R`. -/
theorem sum_three {B G R M : Type*} [Fintype B] [Fintype G] [Fintype R] [AddCommMonoid M]
    (f : ThreeSector B G R → M) :
    ∑ x : ThreeSector B G R, f x =
      (∑ b : B, f (.blue b)) + ((∑ g : G, f (.grey g)) + (∑ r : R, f (.red r))) := by
  rw [Fintype.sum_equiv (threeSectorEquivSum B G R) f
    (fun s ↦ f ((threeSectorEquivSum B G R).symm s)) (fun x ↦ by simp)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- Qubit index type of the 3D extended Layer Code: blue, grey, and red layer qubits. -/
abbrev LayerQubit (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :=
  ThreeSector (rowX × BlueQubit Lx Ly) (Q × GreyQubit Lx Lz) (rowZ × RedQubit Ly Lz)

/-- Shallow `DecidableEq` instance for `LayerQubit`. -/
instance instDecidableEqLayerQubit {rowX Q rowZ : Type*}
    [DecidableEq rowX] [DecidableEq Q] [DecidableEq rowZ] {Lx Ly Lz : ℕ} :
    DecidableEq (LayerQubit rowX Q rowZ Lx Ly Lz) := by
  have : DecidableEq (BlueQubit Lx Ly) := inferInstance
  have : DecidableEq (GreyQubit Lx Lz) := inferInstance
  have : DecidableEq (RedQubit Ly Lz) := inferInstance
  exact instDecidableEqThreeSector

/-- $X$-check index type of the 3D extended Layer Code. -/
abbrev LayerXCheck (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :=
  ThreeSector (rowX × BlueXCheck Lx Ly) (Q × GreyXCheck Lx Lz) (rowZ × RedXCheck Ly Lz)

/-- Shallow `DecidableEq` instance for `LayerXCheck`. -/
instance instDecidableEqLayerXCheck {rowX Q rowZ : Type*}
    [DecidableEq rowX] [DecidableEq Q] [DecidableEq rowZ] {Lx Ly Lz : ℕ} :
    DecidableEq (LayerXCheck rowX Q rowZ Lx Ly Lz) := by
  have : DecidableEq (BlueXCheck Lx Ly) := inferInstance
  have : DecidableEq (GreyXCheck Lx Lz) := inferInstance
  have : DecidableEq (RedXCheck Ly Lz) := inferInstance
  exact instDecidableEqThreeSector

/-- $Z$-check index type of the 3D extended Layer Code. -/
abbrev LayerZCheck (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :=
  ThreeSector (rowX × BlueZCheck Lx Ly) (Q × GreyZCheck Lx Lz) (rowZ × RedZCheck Ly Lz)

/-- Shallow `DecidableEq` instance for `LayerZCheck`. -/
instance instDecidableEqLayerZCheck {rowX Q rowZ : Type*}
    [DecidableEq rowX] [DecidableEq Q] [DecidableEq rowZ] {Lx Ly Lz : ℕ} :
    DecidableEq (LayerZCheck rowX Q rowZ Lx Ly Lz) := by
  have : DecidableEq (BlueZCheck Lx Ly) := inferInstance
  have : DecidableEq (GreyZCheck Lx Lz) := inferInstance
  have : DecidableEq (RedZCheck Ly Lz) := inferInstance
  exact instDecidableEqThreeSector

/-- Assemble a vector on `ThreeSector B G R` from its blue, grey, and red components. -/
@[expose] def mkThree {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) :
    ThreeSector B G R → α
  | .blue b => fB b
  | .grey g => fG g
  | .red r => fR r

/-- Blue-sector evaluation of `mkThree`. -/
@[simp] theorem mkThree_blue {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) (b : B) :
    mkThree fB fG fR (.blue b) = fB b := rfl

/-- Grey-sector evaluation of `mkThree`. -/
@[simp] theorem mkThree_grey {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) (g : G) :
    mkThree fB fG fR (.grey g) = fG g := rfl

/-- Red-sector evaluation of `mkThree`. -/
@[simp] theorem mkThree_red {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) (r : R) :
    mkThree fB fG fR (.red r) = fR r := rfl

/-- Extract the blue component of a 3-sector vector. -/
@[expose] def bluePart {B G R α : Type*} (v : ThreeSector B G R → α) : B → α := fun b ↦ v (.blue b)

/-- Extract the grey component of a 3-sector vector. -/
@[expose] def greyPart {B G R α : Type*} (v : ThreeSector B G R → α) : G → α := fun g ↦ v (.grey g)

/-- Extract the red component of a 3-sector vector. -/
@[expose] def redPart {B G R α : Type*} (v : ThreeSector B G R → α) : R → α := fun r ↦ v (.red r)

@[simp] theorem bluePart_mkThree {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) :
    bluePart (mkThree fB fG fR) = fB := by rfl

@[simp] theorem greyPart_mkThree {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) :
    greyPart (mkThree fB fG fR) = fG := by rfl

@[simp] theorem redPart_mkThree {B G R α : Type*} (fB : B → α) (fG : G → α) (fR : R → α) :
    redPart (mkThree fB fG fR) = fR := by rfl

/-- Evaluation of `bluePart v` at `b`. -/
theorem bluePart_apply {B G R α : Type*} (v : ThreeSector B G R → α) (b : B) :
    bluePart v b = v (.blue b) := by rfl

/-- Evaluation of `greyPart v` at `g`. -/
theorem greyPart_apply {B G R α : Type*} (v : ThreeSector B G R → α) (g : G) :
    greyPart v g = v (.grey g) := by rfl

/-- Evaluation of `redPart v` at `r`. -/
theorem redPart_apply {B G R α : Type*} (v : ThreeSector B G R → α) (r : R) :
    redPart v r = v (.red r) := by rfl

theorem mkThree_parts {B G R α : Type*} (v : ThreeSector B G R → α) :
    mkThree (bluePart v) (greyPart v) (redPart v) = v := by
  funext x
  rcases x with b | g | r <;> rfl

end Coords

/-! ### 2. Green Defects and Block Coupling Matrices -/

section Blocks

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- Boundary indicator along the $y$-line at `(xRed b, zBlue a)` recording shared qubits of
input $X$-check `a` and input $Z$-check `b`. -/
def greenBoundary (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (a : rowX) (b : rowZ) (y : Fin (Ly + 1)) : ZMod 2 :=
  ∑ q : Q, if coords.yGrey q = y then C.hX a q * C.hZ b q else 0

/-- By CSS orthogonality `C.hX * C.hZᵀ = 0`, `greenBoundary C coords a b` has even total sum. -/
theorem sum_greenBoundary_eq_zero (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (a : rowX) (b : rowZ) :
    ∑ y : Fin (Ly + 1), greenBoundary C coords a b y = 0 := by
  simp only [greenBoundary]
  rw [Finset.sum_comm]
  have h1 : ∀ q : Q,
      (∑ y : Fin (Ly + 1), if coords.yGrey q = y then C.hX a q * C.hZ b q else 0) =
        C.hX a q * C.hZ b q := fun q ↦ by simp
  simp_rw [h1]
  have horth := congrFun (congrFun C.orth a) b
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using horth

/-- Green defect indicator `Fin Ly → ZMod 2` along the $y$-line between blue layer `a` and
red layer `b`. -/
def greenDefect (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (a : rowX) (b : rowZ) : Fin Ly → ZMod 2 :=
  greenDefectVec Ly (greenBoundary C coords a b)

/-- `(repetitionParityCheck Ly)ᵀ *ᵥ greenDefect C coords a b = greenBoundary C coords a b`. -/
theorem repMat_transpose_mulVec_greenDefect (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (a : rowX) (b : rowZ) :
    (repetitionParityCheck Ly)ᵀ *ᵥ greenDefect C coords a b = greenBoundary C coords a b :=
  repMat_transpose_mulVec_greenDefectVec Ly (sum_greenBoundary_eq_zero C coords a b)

/-- If input checks `a` and `b` share no qubit (`∀ q, C.hX a q * C.hZ b q = 0`), then
`greenDefect C coords a b = 0`. -/
theorem greenDefect_eq_zero_of_disjoint (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) {a : rowX} {b : rowZ}
    (hdisj : ∀ q : Q, C.hX a q * C.hZ b q = 0) :
    greenDefect C coords a b = 0 := by
  have hgb0 : greenBoundary C coords a b = 0 := funext fun y ↦
    Finset.sum_eq_zero fun q _ ↦ by simp [hdisj q]
  exact (repMat_transpose_mulVec_eq_zero_iff Ly (greenDefect C coords a b)).mp
    (by rw [repMat_transpose_mulVec_greenDefect, hgb0])

/-- Block-diagonal lift of a matrix across an index type `α`. -/
def blockDiag {α r c : Type*} [DecidableEq α] (M : Matrix r c (ZMod 2)) :
    Matrix (α × r) (α × c) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 = j.1 then M i.2 j.2 else 0

/-- Evaluation of `blockDiag M` at `(a₁, i)`, `(a₂, j)`. -/
theorem blockDiag_apply {α r c : Type*} [DecidableEq α] (M : Matrix r c (ZMod 2))
    (a₁ a₂ : α) (i : r) (j : c) :
    blockDiag (α := α) M (a₁, i) (a₂, j) = if a₁ = a₂ then M i j else 0 := by rfl

/-- Evaluation of `blockDiag M *ᵥ v`. -/
theorem blockDiag_mulVec_apply {α r c : Type*} [Fintype α] [Fintype c] [DecidableEq α]
    (M : Matrix r c (ZMod 2)) (v : α × c → ZMod 2) (a : α) (i : r) :
    (blockDiag (α := α) M *ᵥ v) (a, i) = (M *ᵥ fun j ↦ v (a, j)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · simp [blockDiag]
  · intro b _ hne
    exact Finset.sum_eq_zero fun j _ ↦ by simp [blockDiag, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `u ᵥ* blockDiag M`. -/
theorem vecMul_blockDiag_apply {α r c : Type*} [Fintype α] [Fintype r] [DecidableEq α]
    (M : Matrix r c (ZMod 2)) (u : α × r → ZMod 2) (a : α) (j : c) :
    (u ᵥ* blockDiag (α := α) M) (a, j) = ((fun i ↦ u (a, i)) ᵥ* M) j := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single a]
  · simp [blockDiag]
  · intro b _ hne
    exact Finset.sum_eq_zero fun i _ ↦ by simp [blockDiag, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `A_{BG}` coupling grey qubits `.inl (x, zBlue a)` into blue $X$-checks `(a, (x, yGrey q))`. -/
def layerABG (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (rowX × BlueXCheck Lx Ly) (Q × GreyQubit Lx Lz) (ZMod 2) :=
  Matrix.of fun
    | (a, (x, y)), (q, .inl (x', z')) =>
        if x = x' ∧ y = coords.yGrey q ∧ z' = coords.zBlue a then C.hX a q else 0
    | _, (_, .inr _) => 0

/-- `B_{GB}` coupling blue qubits `.inr (x, yGrey q)` into grey $Z$-checks `(q, (x, zBlue a))`. -/
def layerBGB (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (Q × GreyZCheck Lx Lz) (rowX × BlueQubit Lx Ly) (ZMod 2) :=
  Matrix.of fun
    | (q, (x', z)), (a, .inr (x'', y)) =>
        if x' = x'' ∧ y = coords.yGrey q ∧ z = coords.zBlue a then C.hX a q else 0
    | _, (_, .inl _) => 0

/-- `A_{GR}` coupling red qubits `.inr (yGrey q, z)` into grey $X$-checks `(q, (xRed b, z))`. -/
def layerAGR (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (Q × GreyXCheck Lx Lz) (rowZ × RedQubit Ly Lz) (ZMod 2) :=
  Matrix.of fun
    | (q, (x, z')), (b, .inr (y, z'')) =>
        if x = coords.xRed b ∧ y = coords.yGrey q ∧ z' = z'' then C.hZ b q else 0
    | _, (_, .inl _) => 0

/-- `B_{RG}` coupling grey qubits `.inl (xRed b, z)` into red $Z$-checks `(b, (yGrey q, z))`. -/
def layerBRG (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (rowZ × RedZCheck Ly Lz) (Q × GreyQubit Lx Lz) (ZMod 2) :=
  Matrix.of fun
    | (b, (y, z)), (q, .inl (x, z')) =>
        if x = coords.xRed b ∧ y = coords.yGrey q ∧ z = z' then C.hZ b q else 0
    | _, (_, .inr _) => 0

/-- `A_{BR}` coupling red qubits `.inl (y', zBlue a)` into blue $X$-checks `(a, (xRed b, y))`
along green defects via `repLower1 Ly`. -/
def layerABR (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (rowX × BlueXCheck Lx Ly) (rowZ × RedQubit Ly Lz) (ZMod 2) :=
  Matrix.of fun
    | (a, (x, y)), (b, .inl (y', z)) =>
        if x = coords.xRed b ∧ z = coords.zBlue a then
          repLower1 Ly y y' * greenDefect C coords a b y'
        else 0
    | _, (_, .inr _) => 0

/-- `B_{RB}` coupling blue qubits `.inl (xRed b, y')` into red $Z$-checks `(b, (y, zBlue a))`
along green defects via `repLower0 Ly`. -/
def layerBRB (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (rowZ × RedZCheck Ly Lz) (rowX × BlueQubit Lx Ly) (ZMod 2) :=
  Matrix.of fun
    | (b, (y, z)), (a, .inl (x, y')) =>
        if x = coords.xRed b ∧ z = coords.zBlue a then
          repLower0 Ly y y' * greenDefect C coords a b y'
        else 0
    | _, (_, .inr _) => 0

/-- Evaluation of `layerABG` on left-sector grey qubits. -/
theorem layerABG_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (a : rowX) (x : Fin (Lx + 1)) (y : Fin (Ly + 1)) (q : Q) (x' : Fin (Lx + 1))
    (z' : Fin (Lz + 1)) :
    layerABG C coords (a, (x, y)) (q, .inl (x', z')) =
      if x = x' ∧ y = coords.yGrey q ∧ z' = coords.zBlue a then C.hX a q else 0 := by rfl

/-- Evaluation of `layerABG` on right-sector grey qubits. -/
theorem layerABG_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : rowX × BlueXCheck Lx Ly) (q : Q) (p : Fin Lx × Fin Lz) :
    layerABG C coords i (q, .inr p) = 0 := by rfl

/-- Evaluation of `layerBGB` on left-sector blue qubits. -/
theorem layerBGB_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : Q × GreyZCheck Lx Lz) (a : rowX) (p : Fin (Lx + 1) × Fin Ly) :
    layerBGB C coords i (a, .inl p) = 0 := by rfl

/-- Evaluation of `layerBGB` on right-sector blue qubits. -/
theorem layerBGB_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (q : Q) (x' : Fin Lx) (z : Fin (Lz + 1)) (a : rowX) (x'' : Fin Lx) (y : Fin (Ly + 1)) :
    layerBGB C coords (q, (x', z)) (a, .inr (x'', y)) =
      if x' = x'' ∧ y = coords.yGrey q ∧ z = coords.zBlue a then C.hX a q else 0 := by rfl

/-- Evaluation of `layerAGR` on left-sector red qubits. -/
theorem layerAGR_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : Q × GreyXCheck Lx Lz) (b : rowZ) (p : Fin Ly × Fin (Lz + 1)) :
    layerAGR C coords i (b, .inl p) = 0 := by rfl

/-- Evaluation of `layerAGR` on right-sector red qubits. -/
theorem layerAGR_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (q : Q) (x : Fin (Lx + 1)) (z' : Fin Lz) (b : rowZ) (y : Fin (Ly + 1)) (z'' : Fin Lz) :
    layerAGR C coords (q, (x, z')) (b, .inr (y, z'')) =
      if x = coords.xRed b ∧ y = coords.yGrey q ∧ z' = z'' then C.hZ b q else 0 := by rfl

/-- Evaluation of `layerBRG` on left-sector grey qubits. -/
theorem layerBRG_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (b : rowZ) (y : Fin (Ly + 1)) (z : Fin (Lz + 1)) (q : Q) (x : Fin (Lx + 1))
    (z' : Fin (Lz + 1)) :
    layerBRG C coords (b, (y, z)) (q, .inl (x, z')) =
      if x = coords.xRed b ∧ y = coords.yGrey q ∧ z = z' then C.hZ b q else 0 := by rfl

/-- Evaluation of `layerBRG` on right-sector grey qubits. -/
theorem layerBRG_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : rowZ × RedZCheck Ly Lz) (q : Q) (p : Fin Lx × Fin Lz) :
    layerBRG C coords i (q, .inr p) = 0 := by rfl

/-- Evaluation of `layerABR` on left-sector red qubits. -/
theorem layerABR_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (a : rowX) (x : Fin (Lx + 1)) (y : Fin (Ly + 1)) (b : rowZ) (y' : Fin Ly)
    (z : Fin (Lz + 1)) :
    layerABR C coords (a, (x, y)) (b, .inl (y', z)) =
      if x = coords.xRed b ∧ z = coords.zBlue a then
        repLower1 Ly y y' * greenDefect C coords a b y'
      else 0 := by rfl

/-- Evaluation of `layerABR` on right-sector red qubits. -/
theorem layerABR_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : rowX × BlueXCheck Lx Ly) (b : rowZ) (p : Fin (Ly + 1) × Fin Lz) :
    layerABR C coords i (b, .inr p) = 0 := by rfl

/-- Evaluation of `layerBRB` on left-sector blue qubits. -/
theorem layerBRB_apply_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (b : rowZ) (y : Fin (Ly + 1)) (z : Fin (Lz + 1)) (a : rowX) (x : Fin (Lx + 1))
    (y' : Fin Ly) :
    layerBRB C coords (b, (y, z)) (a, .inl (x, y')) =
      if x = coords.xRed b ∧ z = coords.zBlue a then
        repLower0 Ly y y' * greenDefect C coords a b y'
      else 0 := by rfl

/-- Evaluation of `layerBRB` on right-sector blue qubits. -/
theorem layerBRB_apply_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : rowZ × RedZCheck Ly Lz) (a : rowX) (p : Fin Lx × Fin (Ly + 1)) :
    layerBRB C coords i (a, .inr p) = 0 := by rfl

/-- Block upper-triangular $X$-check matrix of the 3D extended Layer Code. -/
def layerHX [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (LayerXCheck rowX Q rowZ Lx Ly Lz) (LayerQubit rowX Q rowZ Lx Ly Lz) (ZMod 2) :=
  Matrix.of fun
    | .blue i, .blue j => blockDiag (α := rowX) (blueLayerCode Lx Ly).hX i j
    | .blue i, .grey j => layerABG C coords i j
    | .blue i, .red j => layerABR C coords i j
    | .grey _, .blue _ => 0
    | .grey i, .grey j => blockDiag (α := Q) (greyLayerCode Lx Lz).hX i j
    | .grey i, .red j => layerAGR C coords i j
    | .red _, .blue _ => 0
    | .red _, .grey _ => 0
    | .red i, .red j => blockDiag (α := rowZ) (redLayerCode Ly Lz).hX i j

/-- Block lower-triangular $Z$-check matrix of the 3D extended Layer Code. -/
def layerHZ [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    Matrix (LayerZCheck rowX Q rowZ Lx Ly Lz) (LayerQubit rowX Q rowZ Lx Ly Lz) (ZMod 2) :=
  Matrix.of fun
    | .blue i, .blue j => blockDiag (α := rowX) (blueLayerCode Lx Ly).hZ i j
    | .blue _, .grey _ => 0
    | .blue _, .red _ => 0
    | .grey i, .blue j => layerBGB C coords i j
    | .grey i, .grey j => blockDiag (α := Q) (greyLayerCode Lx Lz).hZ i j
    | .grey _, .red _ => 0
    | .red i, .blue j => layerBRB C coords i j
    | .red i, .grey j => layerBRG C coords i j
    | .red i, .red j => blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ i j

@[simp] theorem layerHX_blue_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.blue i) (.blue j) = blockDiag (α := rowX) (blueLayerCode Lx Ly).hX i j := by
  rfl

@[simp] theorem layerHX_blue_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.blue i) (.grey j) = layerABG C coords i j := by rfl

@[simp] theorem layerHX_blue_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.blue i) (.red j) = layerABR C coords i j := by rfl

@[simp] theorem layerHX_grey_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.grey i) (.blue j) = 0 := by rfl

@[simp] theorem layerHX_grey_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.grey i) (.grey j) = blockDiag (α := Q) (greyLayerCode Lx Lz).hX i j := by
  rfl

@[simp] theorem layerHX_grey_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.grey i) (.red j) = layerAGR C coords i j := by rfl

@[simp] theorem layerHX_red_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.red i) (.blue j) = 0 := by rfl

@[simp] theorem layerHX_red_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.red i) (.grey j) = 0 := by rfl

@[simp] theorem layerHX_red_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHX C coords (.red i) (.red j) = blockDiag (α := rowZ) (redLayerCode Ly Lz).hX i j := by
  rfl

@[simp] theorem layerHZ_blue_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.blue i) (.blue j) = blockDiag (α := rowX) (blueLayerCode Lx Ly).hZ i j := by
  rfl

@[simp] theorem layerHZ_blue_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.blue i) (.grey j) = 0 := by rfl

@[simp] theorem layerHZ_blue_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.blue i) (.red j) = 0 := by rfl

@[simp] theorem layerHZ_grey_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.grey i) (.blue j) = layerBGB C coords i j := by rfl

@[simp] theorem layerHZ_grey_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.grey i) (.grey j) = blockDiag (α := Q) (greyLayerCode Lx Lz).hZ i j := by
  rfl

@[simp] theorem layerHZ_grey_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.grey i) (.red j) = 0 := by rfl

@[simp] theorem layerHZ_red_blue [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.red i) (.blue j) = layerBRB C coords i j := by rfl

@[simp] theorem layerHZ_red_grey [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.red i) (.grey j) = layerBRG C coords i j := by rfl

@[simp] theorem layerHZ_red_red [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (i j) :
    layerHZ C coords (.red i) (.red j) = blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ i j := by
  rfl

/-! ### 3. Block Orthogonality Verification (`layerHX * layerHZᵀ = 0`) -/

private lemma blockDiag_mul_transpose_eq_zero {α r₁ r₂ c : Type*}
    [Fintype α] [Fintype c] [DecidableEq α]
    {M₁ : Matrix r₁ c (ZMod 2)} {M₂ : Matrix r₂ c (ZMod 2)} (h : M₁ * M₂ᵀ = 0) :
    blockDiag (α := α) M₁ * (blockDiag (α := α) M₂)ᵀ = 0 := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · have h0 := congrFun (congrFun h i₁) i₂
      simpa [blockDiag, Matrix.mul_apply, Matrix.transpose_apply] using h0
    · intro b _ hne
      exact Finset.sum_eq_zero fun j _ ↦ by simp [blockDiag, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : a₁ = b
    · subst h1; simp [blockDiag, Ne.symm ha]
    · simp [blockDiag, h1]

/-- Equation (4): `blockDiag H_X^B * B_{GB}ᵀ + A_{BG} * (blockDiag H_Z^G)ᵀ = 0`. -/
theorem layer_orth_BG [DecidableEq rowX] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    blockDiag (α := rowX) (blueLayerCode Lx Ly).hX * (layerBGB C coords)ᵀ +
      layerABG C coords * (blockDiag (α := Q) (greyLayerCode Lx Lz).hZ)ᵀ = 0 := by
  ext ⟨a, x, y⟩ ⟨q, x', z⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL :
      (∑ a₁ : rowX, ∑ p : BlueQubit Lx Ly,
        blockDiag (α := rowX) (blueLayerCode Lx Ly).hX (a, x, y) (a₁, p) *
          (layerBGB C coords)ᵀ (a₁, p) (q, x', z)) =
      if y = coords.yGrey q ∧ z = coords.zBlue a then
        repetitionParityCheck Lx x' x * C.hX a q
      else 0 := by
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin (Lx + 1) × Fin Ly,
          blockDiag (α := rowX) (blueLayerCode Lx Ly).hX (a, x, y) (a, .inl p) *
            (layerBGB C coords)ᵀ (a, .inl p) (q, x', z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.transpose_apply, layerBGB_apply_inl]
      rw [h0, zero_add, Finset.sum_eq_single (x', coords.yGrey q)]
      · simp only [blockDiag_apply, ↓reduceIte, blueLayerCode_hX,
          QuantumCoding.CSSCode.hgpHX_apply_inr, Matrix.transpose_apply, layerBGB_apply_inr,
          true_and]
        by_cases hy : y = coords.yGrey q
        · by_cases hz : z = coords.zBlue a <;> simp [hy, hz]
        · simp [hy]
      · intro ⟨x₁, y₁⟩ _ hne
        simp only [Matrix.transpose_apply, layerBGB_apply_inr]
        by_cases hcond : x' = x₁ ∧ y₁ = coords.yGrey q ∧ z = coords.zBlue a
        · exfalso; exact hne (Prod.ext hcond.1.symm hcond.2.1)
        · simp [hcond]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro a₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by simp [blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hR :
      (∑ q₁ : Q, ∑ p : GreyQubit Lx Lz,
        layerABG C coords (a, x, y) (q₁, p) *
          (blockDiag (α := Q) (greyLayerCode Lx Lz).hZ)ᵀ (q₁, p) (q, x', z)) =
      if y = coords.yGrey q ∧ z = coords.zBlue a then
        repetitionParityCheck Lx x' x * C.hX a q
      else 0 := by
    rw [Finset.sum_eq_single q]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin Lx × Fin Lz,
          layerABG C coords (a, x, y) (q, .inr p) *
            (blockDiag (α := Q) (greyLayerCode Lx Lz).hZ)ᵀ (q, .inr p) (q, x', z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [layerABG_apply_inr]
      rw [h0, add_zero, Finset.sum_eq_single (x, coords.zBlue a)]
      · simp only [Matrix.transpose_apply, blockDiag_apply, ↓reduceIte, greyLayerCode_hZ,
          QuantumCoding.CSSCode.hgpHZ_apply_inl, layerABG_apply_inl, true_and]
        by_cases hy : y = coords.yGrey q
        · by_cases hz : z = coords.zBlue a <;> simp [hy, hz, mul_comm]
        · simp [hy]
      · intro ⟨x₁, z₁⟩ _ hne
        simp only [layerABG_apply_inl]
        by_cases hcond : x = x₁ ∧ y = coords.yGrey q ∧ z₁ = coords.zBlue a
        · exfalso; exact hne (Prod.ext hcond.1.symm hcond.2.2)
        · simp [hcond]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro q₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [Matrix.transpose_apply, blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [hL, hR, zmod2_add_self']

/-- Equation (5): `blockDiag H_X^G * B_{RG}ᵀ + A_{GR} * (blockDiag H_Z^R)ᵀ = 0`. -/
theorem layer_orth_GR [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    blockDiag (α := Q) (greyLayerCode Lx Lz).hX * (layerBRG C coords)ᵀ +
      layerAGR C coords * (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ = 0 := by
  ext ⟨q, x, z'⟩ ⟨b, y, z⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL :
      (∑ q₁ : Q, ∑ p : GreyQubit Lx Lz,
        blockDiag (α := Q) (greyLayerCode Lx Lz).hX (q, x, z') (q₁, p) *
          (layerBRG C coords)ᵀ (q₁, p) (b, y, z)) =
      if x = coords.xRed b ∧ y = coords.yGrey q then
        repetitionParityCheck Lz z' z * C.hZ b q
      else 0 := by
    rw [Finset.sum_eq_single q]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin Lx × Fin Lz,
          blockDiag (α := Q) (greyLayerCode Lx Lz).hX (q, x, z') (q, .inr p) *
            (layerBRG C coords)ᵀ (q, .inr p) (b, y, z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.transpose_apply, layerBRG_apply_inr]
      rw [h0, add_zero, Finset.sum_eq_single (coords.xRed b, z)]
      · simp only [blockDiag_apply, ↓reduceIte, greyLayerCode_hX,
          QuantumCoding.CSSCode.hgpHX_apply_inl, Matrix.transpose_apply, layerBRG_apply_inl,
          true_and]
        by_cases hx : x = coords.xRed b
        · by_cases hy : y = coords.yGrey q <;> simp [hx, hy]
        · simp [hx]
      · intro ⟨x₁, z₁⟩ _ hne
        simp only [Matrix.transpose_apply, layerBRG_apply_inl]
        by_cases hcond : x₁ = coords.xRed b ∧ y = coords.yGrey q ∧ z = z₁
        · exfalso; exact hne (Prod.ext hcond.1 hcond.2.2.symm)
        · simp [hcond]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro q₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by simp [blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hR :
      (∑ b₁ : rowZ, ∑ p : RedQubit Ly Lz,
        layerAGR C coords (q, x, z') (b₁, p) *
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ (b₁, p) (b, y, z)) =
      if x = coords.xRed b ∧ y = coords.yGrey q then
        repetitionParityCheck Lz z' z * C.hZ b q
      else 0 := by
    rw [Finset.sum_eq_single b]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin Ly × Fin (Lz + 1),
          layerAGR C coords (q, x, z') (b, .inl p) *
            (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ (b, .inl p) (b, y, z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [layerAGR_apply_inl]
      rw [h0, zero_add, Finset.sum_eq_single (coords.yGrey q, z')]
      · simp only [Matrix.transpose_apply, blockDiag_apply, ↓reduceIte, redLayerCode_hZ,
          QuantumCoding.CSSCode.hgpHZ_apply_inr, layerAGR_apply_inr, true_and]
        by_cases hx : x = coords.xRed b
        · by_cases hy : y = coords.yGrey q <;> simp [hx, hy, mul_comm]
        · simp [hx]
      · intro ⟨y₁, z₁⟩ _ hne
        simp only [layerAGR_apply_inr]
        by_cases hcond : x = coords.xRed b ∧ y₁ = coords.yGrey q ∧ z' = z₁
        · exfalso; exact hne (Prod.ext hcond.2.1 hcond.2.2.symm)
        · simp [hcond]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro b₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [Matrix.transpose_apply, blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [hL, hR, zmod2_add_self']

/-- Equation (6): green-defect cancellation
`blockDiag H_X^B * B_{RB}ᵀ + A_{BG} * B_{RG}ᵀ + A_{BR} * (blockDiag H_Z^R)ᵀ = 0`. -/
theorem layer_orth_BR [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    blockDiag (α := rowX) (blueLayerCode Lx Ly).hX * (layerBRB C coords)ᵀ +
      layerABG C coords * (layerBRG C coords)ᵀ +
      layerABR C coords * (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ = 0 := by
  ext ⟨a, x, y⟩ ⟨b, y', z⟩
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Matrix.zero_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 :
      (∑ a₁ : rowX, ∑ p : BlueQubit Lx Ly,
        blockDiag (α := rowX) (blueLayerCode Lx Ly).hX (a, x, y) (a₁, p) *
          (layerBRB C coords)ᵀ (a₁, p) (b, y', z)) =
      if x = coords.xRed b ∧ z = coords.zBlue a then
        ((repetitionParityCheck Ly)ᵀ * Matrix.diagonal (greenDefect C coords a b) *
          (repLower0 Ly)ᵀ) y y'
      else 0 := by
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin Lx × Fin (Ly + 1),
          blockDiag (α := rowX) (blueLayerCode Lx Ly).hX (a, x, y) (a, .inr p) *
            (layerBRB C coords)ᵀ (a, .inr p) (b, y', z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Matrix.transpose_apply, layerBRB_apply_inr]
      rw [h0, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · by_cases hxz : x = coords.xRed b ∧ z = coords.zBlue a
        · simp only [hxz, and_self, ↓reduceIte, blockDiag_apply, blueLayerCode_hX,
            QuantumCoding.CSSCode.hgpHX_apply_inl, Matrix.transpose_apply, layerBRB_apply_inl,
            Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        · simp only [hxz, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ by
            simp [Matrix.transpose_apply, layerBRB_apply_inl, hxz]
      · intro x₁ _ hne
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp [blockDiag_apply, blueLayerCode_hX, QuantumCoding.CSSCode.hgpHX_apply_inl,
            Ne.symm hne]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro a₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by simp [blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have h2 :
      (∑ q : Q, ∑ p : GreyQubit Lx Lz,
        layerABG C coords (a, x, y) (q, p) * (layerBRG C coords)ᵀ (q, p) (b, y', z)) =
      if x = coords.xRed b ∧ z = coords.zBlue a then
        if y = y' then greenBoundary C coords a b y else 0
      else 0 := by
    have hsplit : ∀ q : Q,
        (∑ p : GreyQubit Lx Lz,
          layerABG C coords (a, x, y) (q, p) * (layerBRG C coords)ᵀ (q, p) (b, y', z)) =
        ∑ p : Fin (Lx + 1) × Fin (Lz + 1),
          layerABG C coords (a, x, y) (q, .inl p) * layerBRG C coords (b, y', z) (q, .inl p) := by
      intro q
      rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin Lx × Fin Lz,
          layerABG C coords (a, x, y) (q, .inr p) *
            (layerBRG C coords)ᵀ (q, .inr p) (b, y', z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [layerABG_apply_inr]
      rw [h0, add_zero]; rfl
    simp_rw [hsplit]
    by_cases hxz : x = coords.xRed b ∧ z = coords.zBlue a
    · rcases hxz with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hterm : ∀ q : Q,
          (∑ p : Fin (Lx + 1) × Fin (Lz + 1),
            layerABG C coords (a, coords.xRed b, y) (q, .inl p) *
              layerBRG C coords (b, y', coords.zBlue a) (q, .inl p)) =
          if y = y' then (if coords.yGrey q = y then C.hX a q * C.hZ b q else 0) else 0 := by
        intro q
        rw [Finset.sum_eq_single (coords.xRed b, coords.zBlue a)]
        · rw [layerABG_apply_inl, layerBRG_apply_inl]
          simp only [true_and, and_true]
          by_cases hy : y = y'
          · subst hy
            by_cases hq : coords.yGrey q = y
            · simp [hq]
            · have hq' : y ≠ coords.yGrey q := Ne.symm hq
              simp [hq, hq']
          · simp only [hy, ↓reduceIte]
            by_cases h1q : y = coords.yGrey q
            · have h2q : y' ≠ coords.yGrey q := fun h ↦ hy (h1q.trans h.symm)
              simp [h2q]
            · simp [h1q]
        · intro ⟨x₁, z₁⟩ _ hne
          rw [layerABG_apply_inl]
          by_cases hc : coords.xRed b = x₁ ∧ y = coords.yGrey q ∧ z₁ = coords.zBlue a
          · exfalso; exact hne (Prod.ext hc.1.symm hc.2.2)
          · simp [hc]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      simp_rw [hterm]
      by_cases hy : y = y' <;> simp [hy, greenBoundary]
    · simp only [hxz, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun ⟨x₁, z₁⟩ _ ↦ ?_
      rw [layerABG_apply_inl, layerBRG_apply_inl]
      by_cases hc1 : x = x₁ ∧ y = coords.yGrey q ∧ z₁ = coords.zBlue a
      · have hc2 : ¬ (x₁ = coords.xRed b ∧ y' = coords.yGrey q ∧ z = z₁) := fun hc2 ↦
          hxz ⟨hc1.1.trans hc2.1, hc2.2.2.trans hc1.2.2⟩
        simp [hc2]
      · simp [hc1]
  have h3 :
      (∑ b₁ : rowZ, ∑ p : RedQubit Ly Lz,
        layerABR C coords (a, x, y) (b₁, p) *
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ (b₁, p) (b, y', z)) =
      if x = coords.xRed b ∧ z = coords.zBlue a then
        (repLower1 Ly * Matrix.diagonal (greenDefect C coords a b) *
          repetitionParityCheck Ly) y y'
      else 0 := by
    rw [Finset.sum_eq_single b]
    · rw [Fintype.sum_sum_type]
      have h0 : ∑ p : Fin (Ly + 1) × Fin Lz,
          layerABR C coords (a, x, y) (b, .inr p) *
            (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ)ᵀ (b, .inr p) (b, y', z) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [layerABR_apply_inr]
      rw [h0, add_zero, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
      · by_cases hxz : x = coords.xRed b ∧ z = coords.zBlue a
        · simp only [hxz, and_self, ↓reduceIte, Matrix.transpose_apply, blockDiag_apply,
            redLayerCode_hZ, QuantumCoding.CSSCode.hgpHZ_apply_inl, layerABR_apply_inl,
            Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ]
        · simp only [hxz, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ by simp [layerABR_apply_inl, hxz]
      · intro z₁ _ hne
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp [Matrix.transpose_apply, blockDiag_apply, redLayerCode_hZ,
            QuantumCoding.CSSCode.hgpHZ_apply_inl, Ne.symm hne]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · intro b₁ _ hne
      exact Finset.sum_eq_zero fun p _ ↦ by
        simp [Matrix.transpose_apply, blockDiag_apply, Ne.symm hne]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [h1, h2, h3]
  by_cases hxz : x = coords.xRed b ∧ z = coords.zBlue a
  · simp only [hxz, and_self, ↓reduceIte]
    have hsplit := repMat_transpose_split_mul_diag Ly (greenDefect C coords a b) y y'
    rw [Matrix.add_apply, repMat_transpose_mulVec_greenDefect] at hsplit
    calc
      ((repetitionParityCheck Ly)ᵀ * diagonal (greenDefect C coords a b) * (repLower0 Ly)ᵀ) y y' +
          (if y = y' then greenBoundary C coords a b y else 0) +
          (repLower1 Ly * diagonal (greenDefect C coords a b) * repetitionParityCheck Ly) y y'
        = (((repetitionParityCheck Ly)ᵀ * diagonal (greenDefect C coords a b) *
              (repLower0 Ly)ᵀ) y y' +
            (repLower1 Ly * diagonal (greenDefect C coords a b) *
              repetitionParityCheck Ly) y y') +
            (if y = y' then greenBoundary C coords a b y else 0) := by ring
      _ = (if y = y' then greenBoundary C coords a b y else 0) +
            (if y = y' then greenBoundary C coords a b y else 0) := by rw [hsplit]
      _ = 0 := zmod2_add_self' _
  · simp [hxz]

/-- The explicit 3D extended Layer Code `CSSCode` constructed from an input binary CSS code `C`
and 3D layer placement `coords`. -/
def layerCode [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    CSSCode (LayerXCheck rowX Q rowZ Lx Ly Lz) (LayerZCheck rowX Q rowZ Lx Ly Lz)
      (LayerQubit rowX Q rowZ Lx Ly Lz) where
  hX := layerHX C coords
  hZ := layerHZ C coords
  orth := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply, sum_three]
    rcases i with iB | iG | iR <;> rcases j with jB | jG | jR
    · have h := congrFun (congrFun (blockDiag_mul_transpose_eq_zero (α := rowX)
        (blueLayerCode Lx Ly).orth) iB) jB
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply] using h
    · have h := congrFun (congrFun (layer_orth_BG C coords) iB) jG
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply] using h
    · have h := congrFun (congrFun (layer_orth_BR C coords) iB) jR
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply, add_assoc] using h
    · simp [layerHX, layerHZ]
    · have h := congrFun (congrFun (blockDiag_mul_transpose_eq_zero (α := Q)
        (greyLayerCode Lx Lz).orth) iG) jG
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply] using h
    · have h := congrFun (congrFun (layer_orth_GR C coords) iG) jR
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply] using h
    · simp [layerHX, layerHZ]
    · simp [layerHX, layerHZ]
    · have h := congrFun (congrFun (blockDiag_mul_transpose_eq_zero (α := rowZ)
        (redLayerCode Ly Lz).orth) iR) jR
      simpa [layerHX, layerHZ, Matrix.mul_apply, Matrix.transpose_apply] using h

@[simp] theorem layerCode_hX [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    (layerCode C coords).hX = layerHX C coords := by rfl

@[simp] theorem layerCode_hZ [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    (layerCode C coords).hZ = layerHZ C coords := by rfl

end Blocks

/-! ### 4. Block-Triangular Action and Defect-Branching Identities -/

section Action

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- Blue component of `(layerCode C coords).hZ *ᵥ e`. -/
theorem layerHZ_mulVec_blue [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (a : rowX) (p : BlueZCheck Lx Ly) :
    ((layerCode C coords).hZ *ᵥ e) (.blue (a, p)) =
      ((blueLayerCode Lx Ly).hZ *ᵥ fun q ↦ bluePart e (a, q)) p := by
  rw [layerCode_hZ, Matrix.mulVec, dotProduct, sum_three]
  have h1 : (∑ x : Q × GreyQubit Lx Lz,
      layerHZ C coords (.blue (a, p)) (.grey x) * e (.grey x)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHZ]
  have h2 : (∑ x : rowZ × RedQubit Ly Lz,
      layerHZ C coords (.blue (a, p)) (.red x) * e (.red x)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHZ]
  rw [h1, h2, add_zero, add_zero]
  simpa [layerHZ, bluePart, Matrix.mulVec, dotProduct] using
    blockDiag_mulVec_apply (α := rowX) (blueLayerCode Lx Ly).hZ (bluePart e) a p

/-- Grey component of `(layerCode C coords).hZ *ᵥ e`. -/
theorem layerHZ_mulVec_grey [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (q : Q) (p : GreyZCheck Lx Lz) :
    ((layerCode C coords).hZ *ᵥ e) (.grey (q, p)) =
      (layerBGB C coords *ᵥ bluePart e) (q, p) +
        ((greyLayerCode Lx Lz).hZ *ᵥ fun j ↦ greyPart e (q, j)) p := by
  rw [layerCode_hZ, Matrix.mulVec, dotProduct, sum_three]
  have h2 : (∑ x : rowZ × RedQubit Ly Lz,
      layerHZ C coords (.grey (q, p)) (.red x) * e (.red x)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHZ]
  rw [h2, add_zero]
  congr 1
  simpa [layerHZ, greyPart, Matrix.mulVec, dotProduct] using
    blockDiag_mulVec_apply (α := Q) (greyLayerCode Lx Lz).hZ (greyPart e) q p

/-- Red component of `(layerCode C coords).hZ *ᵥ e`. -/
theorem layerHZ_mulVec_red [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2) (b : rowZ) (p : RedZCheck Ly Lz) :
    ((layerCode C coords).hZ *ᵥ e) (.red (b, p)) =
      (layerBRB C coords *ᵥ bluePart e) (b, p) +
        ((layerBRG C coords *ᵥ greyPart e) (b, p) +
          ((redLayerCode Ly Lz).hZ *ᵥ fun j ↦ redPart e (b, j)) p) := by
  rw [layerCode_hZ, Matrix.mulVec, dotProduct, sum_three]
  congr 1
  congr 1
  simpa [layerHZ, redPart, Matrix.mulVec, dotProduct] using
    blockDiag_mulVec_apply (α := rowZ) (redLayerCode Ly Lz).hZ (redPart e) b p

/-- Blue component of `u ᵥ* (layerCode C coords).hX`. -/
theorem layerHX_vecMul_blue [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (u : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (a : rowX) (q : BlueQubit Lx Ly) :
    (u ᵥ* (layerCode C coords).hX) (.blue (a, q)) =
      ((fun i ↦ bluePart u (a, i)) ᵥ* (blueLayerCode Lx Ly).hX) q := by
  rw [layerCode_hX, Matrix.vecMul, dotProduct, sum_three]
  have h1 : (∑ x : Q × GreyXCheck Lx Lz,
      u (.grey x) * layerHX C coords (.grey x) (.blue (a, q))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHX]
  have h2 : (∑ x : rowZ × RedXCheck Ly Lz,
      u (.red x) * layerHX C coords (.red x) (.blue (a, q))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHX]
  rw [h1, h2, add_zero, add_zero]
  simpa [layerHX, bluePart, Matrix.vecMul, dotProduct] using
    vecMul_blockDiag_apply (α := rowX) (blueLayerCode Lx Ly).hX (bluePart u) a q

/-- Grey component of `u ᵥ* (layerCode C coords).hX`. -/
theorem layerHX_vecMul_grey [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (u : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (q : Q) (j : GreyQubit Lx Lz) :
    (u ᵥ* (layerCode C coords).hX) (.grey (q, j)) =
      (bluePart u ᵥ* layerABG C coords) (q, j) +
        ((fun i ↦ greyPart u (q, i)) ᵥ* (greyLayerCode Lx Lz).hX) j := by
  rw [layerCode_hX, Matrix.vecMul, dotProduct, sum_three]
  have h2 : (∑ x : rowZ × RedXCheck Ly Lz,
      u (.red x) * layerHX C coords (.red x) (.grey (q, j))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [layerHX]
  rw [h2, add_zero]
  congr 1
  simpa [layerHX, greyPart, Matrix.vecMul, dotProduct] using
    vecMul_blockDiag_apply (α := Q) (greyLayerCode Lx Lz).hX (greyPart u) q j

/-- Red component of `u ᵥ* (layerCode C coords).hX`. -/
theorem layerHX_vecMul_red [DecidableEq rowX] [DecidableEq rowZ]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (u : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2) (b : rowZ) (j : RedQubit Ly Lz) :
    (u ᵥ* (layerCode C coords).hX) (.red (b, j)) =
      (bluePart u ᵥ* layerABR C coords) (b, j) +
        ((greyPart u ᵥ* layerAGR C coords) (b, j) +
          ((fun i ↦ redPart u (b, i)) ᵥ* (redLayerCode Ly Lz).hX) j) := by
  rw [layerCode_hX, Matrix.vecMul, dotProduct, sum_three]
  congr 1
  congr 1
  simpa [layerHX, redPart, Matrix.vecMul, dotProduct] using
    vecMul_blockDiag_apply (α := rowZ) (redLayerCode Ly Lz).hX (redPart u) b j

/-- Stage-1 cleaning identity: pushing blue $X$-checks `uB` into grey layers via `layerABG`
creates the exact grey $Z$-syndrome branched from `uB ᵥ* blockDiag H_X^B` via `layerBGB`. -/
theorem layerHZ_G_mulVec_vecMul_ABG [DecidableEq rowX] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (uB : rowX × BlueXCheck Lx Ly → ZMod 2) :
    blockDiag (α := Q) (greyLayerCode Lx Lz).hZ *ᵥ (uB ᵥ* layerABG C coords) =
      layerBGB C coords *ᵥ (uB ᵥ* blockDiag (α := rowX) (blueLayerCode Lx Ly).hX) := by
  have htr : layerBGB C coords * (blockDiag (α := rowX) (blueLayerCode Lx Ly).hX)ᵀ +
      blockDiag (α := Q) (greyLayerCode Lx Lz).hZ * (layerABG C coords)ᵀ = 0 := by
    have h := congrArg Matrix.transpose (layer_orth_BG C coords)
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hvec : (layerBGB C coords * (blockDiag (α := rowX) (blueLayerCode Lx Ly).hX)ᵀ +
      blockDiag (α := Q) (greyLayerCode Lx Lz).hZ * (layerABG C coords)ᵀ) *ᵥ uB = 0 := by
    rw [htr, Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have h1 : (blockDiag (α := rowX) (blueLayerCode Lx Ly).hX)ᵀ *ᵥ uB =
      uB ᵥ* blockDiag (α := rowX) (blueLayerCode Lx Ly).hX := Matrix.mulVec_transpose _ _
  have h2 : (layerABG C coords)ᵀ *ᵥ uB = uB ᵥ* layerABG C coords := Matrix.mulVec_transpose _ _
  rw [h1, h2] at hvec
  ext i
  have hi := congrFun hvec i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  have hadd := congrArg
    (· + (layerBGB C coords *ᵥ (uB ᵥ* blockDiag (α := rowX) (blueLayerCode Lx Ly).hX)) i) hi
  rw [add_comm ((layerBGB C coords *ᵥ _) i), add_assoc, zmod2_add_self', add_zero, zero_add] at hadd
  exact hadd

/-- Explicit evaluation of `(uB ᵥ* layerABG C coords)` on grey qubit `(q, .inl (x, z))`. -/
theorem vecMul_layerABG_inl (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (uB : rowX × BlueXCheck Lx Ly → ZMod 2) (q : Q) (x : Fin (Lx + 1)) (z : Fin (Lz + 1)) :
    (uB ᵥ* layerABG C coords) (q, .inl (x, z)) =
      ∑ a : rowX, if z = coords.zBlue a then uB (a, (x, coords.yGrey q)) * C.hX a q else 0 := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (x, coords.yGrey q)]
  · simp only [layerABG_apply_inl, true_and]
    by_cases hz : z = coords.zBlue a <;> simp [hz]
  · intro ⟨x₁, y₁⟩ _ hne
    simp only [layerABG_apply_inl]
    by_cases hc : x₁ = x ∧ y₁ = coords.yGrey q ∧ z = coords.zBlue a
    · exfalso; exact hne (Prod.ext hc.1 hc.2.1)
    · simp [hc]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- `(uB ᵥ* layerABG C coords)` vanishes on right-sector grey qubits `.inr p`. -/
theorem vecMul_layerABG_inr (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (uB : rowX × BlueXCheck Lx Ly → ZMod 2) (q : Q) (p : Fin Lx × Fin Lz) :
    (uB ᵥ* layerABG C coords) (q, .inr p) = 0 := by
  rw [Matrix.vecMul, dotProduct]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp [layerABG_apply_inr]

/-- Total red-layer $m$-syndrome parity branched by `layerBRG` from a grey error `eG` equals
`∑ q, C.hZ b q * (∑ z, eG (q, .inl (xRed b, z)))`. -/
theorem sum_layerBRG_mulVec_eq (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (eG : Q × GreyQubit Lx Lz → ZMod 2) (b : rowZ) :
    ∑ p : RedZCheck Ly Lz, (layerBRG C coords *ᵥ eG) (b, p) =
      ∑ q : Q, C.hZ b q * (∑ z : Fin (Lz + 1), eG (q, .inl (coords.xRed b, z))) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ y : Fin (Ly + 1), ∀ z : Fin (Lz + 1),
      (layerBRG C coords *ᵥ eG) (b, (y, z)) =
        ∑ q : Q, if y = coords.yGrey q then C.hZ b q * eG (q, .inl (coords.xRed b, z)) else 0 := by
    intro y z
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have h0 : (∑ p : Fin Lx × Fin Lz,
        layerBRG C coords (b, (y, z)) (q, .inr p) * eG (q, .inr p)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [layerBRG_apply_inr]
    rw [h0, add_zero, Finset.sum_eq_single (coords.xRed b, z)]
    · simp only [layerBRG_apply_inl, true_and, and_true]
      by_cases hy : y = coords.yGrey q <;> simp [hy]
    · intro ⟨x₁, z₁⟩ _ hne
      simp only [layerBRG_apply_inl]
      by_cases hc : x₁ = coords.xRed b ∧ y = coords.yGrey q ∧ z = z₁
      · exfalso; exact hne (Prod.ext hc.1 hc.2.2.symm)
      · simp [hc]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcomm :
      (∑ z : Fin (Lz + 1), ∑ y : Fin (Ly + 1), ∑ q : Q,
        if y = coords.yGrey q then C.hZ b q * eG (q, .inl (coords.xRed b, z)) else 0) =
      ∑ q : Q, ∑ z : Fin (Lz + 1), ∑ y : Fin (Ly + 1),
        if y = coords.yGrey q then C.hZ b q * eG (q, .inl (coords.xRed b, z)) else 0 := by
    calc
      _ = ∑ z : Fin (Lz + 1), ∑ q : Q, ∑ y : Fin (Ly + 1),
            if y = coords.yGrey q then C.hZ b q * eG (q, .inl (coords.xRed b, z)) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- For a grey error `eG` with zero grey $Z$-syndrome on every layer `q`, the total red-layer
parity branched by `layerBRG` equals `C.hZ *ᵥ (fun q ↦ greyLogicalXParity (eG q))`. -/
theorem sum_layerBRG_mulVec_of_ker_hZ (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) {eG : Q × GreyQubit Lx Lz → ZMod 2}
    (hG : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ eG (q, j)) = 0) (b : rowZ) :
    ∑ p : RedZCheck Ly Lz, (layerBRG C coords *ᵥ eG) (b, p) =
      (C.hZ *ᵥ fun q ↦ greyLogicalXParity (fun j ↦ eG (q, j))) b := by
  rw [sum_layerBRG_mulVec_eq, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [greyLayerCode_slice_parity_eq (hG q) (coords.xRed b)]

/-- Constant blue $X$-check assignments `uB (a, _) = α a` act on grey logical $X$-sectors as
the input $X$-stabilizer `α ᵥ* C.hX`. -/
theorem greyLogicalXParity_vecMul_layerABG_const (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (α : rowX → ZMod 2) (q : Q) :
    greyLogicalXParity (fun j ↦ ((fun p : rowX × BlueXCheck Lx Ly ↦ α p.1) ᵥ*
      layerABG C coords) (q, j)) = (α ᵥ* C.hX) q := by
  rw [greyLogicalXParity_eq]
  simp_rw [vecMul_layerABG_inl]
  rw [Finset.sum_comm, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

end Action

/-! ### 5. Exact $X \leftrightarrow Z$ Self-Duality of `layerCode` -/

section Duality

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- Qubit bijection between `layerCode C.swapXZ coords.dual` and `layerCode C coords`. -/
def dualQubitEquiv (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :
    LayerQubit rowZ Q rowX Lz Ly Lx ≃ LayerQubit rowX Q rowZ Lx Ly Lz where
  toFun
    | .blue (b, .inl (z, y)) => .red (b, .inl (y.rev, z))
    | .blue (b, .inr (z, y)) => .red (b, .inr (y.rev, z))
    | .grey (q, .inl (z, x)) => .grey (q, .inl (x, z))
    | .grey (q, .inr (z, x)) => .grey (q, .inr (x, z))
    | .red (a, .inl (y, x)) => .blue (a, .inl (x, y.rev))
    | .red (a, .inr (y, x)) => .blue (a, .inr (x, y.rev))
  invFun
    | .blue (a, .inl (x, y)) => .red (a, .inl (y.rev, x))
    | .blue (a, .inr (x, y)) => .red (a, .inr (y.rev, x))
    | .grey (q, .inl (x, z)) => .grey (q, .inl (z, x))
    | .grey (q, .inr (x, z)) => .grey (q, .inr (z, x))
    | .red (b, .inl (y, z)) => .blue (b, .inl (z, y.rev))
    | .red (b, .inr (y, z)) => .blue (b, .inr (z, y.rev))
  left_inv
    | .blue (_, .inl _) => by simp
    | .blue (_, .inr _) => by simp
    | .grey (_, .inl _) => by simp
    | .grey (_, .inr _) => by simp
    | .red (_, .inl _) => by simp
    | .red (_, .inr _) => by simp
  right_inv
    | .blue (_, .inl _) => by simp
    | .blue (_, .inr _) => by simp
    | .grey (_, .inl _) => by simp
    | .grey (_, .inr _) => by simp
    | .red (_, .inl _) => by simp
    | .red (_, .inr _) => by simp

/-- Check bijection sending $X$-checks of `layerCode C.swapXZ coords.dual` to $Z$-checks of
`layerCode C coords`. -/
def dualXToZEquiv (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :
    LayerXCheck rowZ Q rowX Lz Ly Lx ≃ LayerZCheck rowX Q rowZ Lx Ly Lz where
  toFun
    | .blue (b, (z, y)) => .red (b, (y.rev, z))
    | .grey (q, (z, x)) => .grey (q, (x, z))
    | .red (a, (y, x)) => .blue (a, (x, y.rev))
  invFun
    | .blue (a, (x, y)) => .red (a, (y.rev, x))
    | .grey (q, (x, z)) => .grey (q, (z, x))
    | .red (b, (y, z)) => .blue (b, (z, y.rev))
  left_inv
    | .blue _ => by simp
    | .grey _ => by simp
    | .red _ => by simp
  right_inv
    | .blue _ => by simp
    | .grey _ => by simp
    | .red _ => by simp

/-- Check bijection sending $Z$-checks of `layerCode C.swapXZ coords.dual` to $X$-checks of
`layerCode C coords`. -/
def dualZToXEquiv (rowX Q rowZ : Type*) (Lx Ly Lz : ℕ) :
    LayerZCheck rowZ Q rowX Lz Ly Lx ≃ LayerXCheck rowX Q rowZ Lx Ly Lz where
  toFun
    | .blue (b, (z, y)) => .red (b, (y.rev, z))
    | .grey (q, (z, x)) => .grey (q, (x, z))
    | .red (a, (y, x)) => .blue (a, (x, y.rev))
  invFun
    | .blue (a, (x, y)) => .red (a, (y.rev, x))
    | .grey (q, (x, z)) => .grey (q, (z, x))
    | .red (b, (y, z)) => .blue (b, (z, y.rev))
  left_inv
    | .blue _ => by simp
    | .grey _ => by simp
    | .red _ => by simp
  right_inv
    | .blue _ => by simp
    | .grey _ => by simp
    | .red _ => by simp

private lemma greenBoundary_dual (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (b : rowZ) (a : rowX) (y : Fin (Ly + 1)) :
    greenBoundary C.swapXZ coords.dual b a y = greenBoundary C coords a b y.rev := by
  simp only [greenBoundary, LayerCoords.dual, CSSCode.hX_swapXZ, CSSCode.hZ_swapXZ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hiff : (coords.yGrey q).rev = y ↔ coords.yGrey q = y.rev := by
    constructor <;> intro h <;> simpa using congrArg Fin.rev h
  simp [hiff, mul_comm]

private lemma greenDefect_dual (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) (b : rowZ) (a : rowX) (y : Fin Ly) :
    greenDefect C.swapXZ coords.dual b a y = greenDefect C coords a b y.rev := by
  simp only [greenDefect]
  have hfun : greenBoundary C.swapXZ coords.dual b a =
      fun k ↦ greenBoundary C coords a b k.rev := funext (greenBoundary_dual C coords b a)
  rw [hfun]
  exact greenDefectVec_comp_rev Ly (sum_greenBoundary_eq_zero C coords a b) y

private lemma rev_eq_iff {n : ℕ} (a b : Fin n) : a.rev = b ↔ a = b.rev := by
  rw [← Fin.rev_inj, Fin.rev_rev]

/-- Exact $X \leftrightarrow Z$ self-duality on $X$-checks:
`layerHX C.swapXZ coords.dual` coincides with `layerHZ C coords` under the duality bijections. -/
theorem layerCode_dual_hX_eq [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : LayerXCheck rowZ Q rowX Lz Ly Lx) (j : LayerQubit rowZ Q rowX Lz Ly Lx) :
    (layerCode C.swapXZ coords.dual).hX i j =
      (layerCode C coords).hZ (dualXToZEquiv rowX Q rowZ Lx Ly Lz i)
        (dualQubitEquiv rowX Q rowZ Lx Ly Lz j) := by
  rw [layerCode_hX, layerCode_hZ]
  rcases i with ⟨b, z, y⟩ | ⟨q, z, x⟩ | ⟨a, y, x⟩ <;>
    rcases j with ⟨b', ⟨z', y'⟩ | ⟨z', y'⟩⟩ | ⟨q', ⟨z', x'⟩ | ⟨z', x'⟩⟩ |
      ⟨a', ⟨y', x'⟩ | ⟨y', x'⟩⟩
  · simp only [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      blockDiag_apply, blueLayerCode_hX, redLayerCode_hZ,
      QuantumCoding.CSSCode.hgpHX_apply_inl, QuantumCoding.CSSCode.hgpHZ_apply_inl,
      Matrix.transpose_apply, repMat_rev]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, blockDiag, blueLayerCode_hX,
      redLayerCode_hZ, QuantumCoding.CSSCode.hgpHX_apply_inr,
      QuantumCoding.CSSCode.hgpHZ_apply_inr, Fin.rev_inj]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, layerABG_apply_inl, layerBRG_apply_inl,
      LayerCoords.dual, CSSCode.hX_swapXZ, rev_eq_iff, and_comm, and_left_comm]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, layerABG_apply_inr, layerBRG_apply_inr]
  · simp only [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      layerABR_apply_inl, layerBRB_apply_inl]
    rw [greenDefect_dual]
    simp only [LayerCoords.dual, repLower0_rev, and_comm]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, layerABR_apply_inr, layerBRB_apply_inr]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, blockDiag, greyLayerCode_hX,
      greyLayerCode_hZ, QuantumCoding.CSSCode.hgpHX_apply_inl,
      QuantumCoding.CSSCode.hgpHZ_apply_inl]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, blockDiag, greyLayerCode_hX,
      greyLayerCode_hZ, QuantumCoding.CSSCode.hgpHX_apply_inr,
      QuantumCoding.CSSCode.hgpHZ_apply_inr]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, layerAGR_apply_inl, layerBGB_apply_inl]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, layerAGR_apply_inr, layerBGB_apply_inr,
      LayerCoords.dual, CSSCode.hZ_swapXZ, rev_eq_iff, and_comm, and_assoc]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, blockDiag, redLayerCode_hX,
      blueLayerCode_hZ, QuantumCoding.CSSCode.hgpHX_apply_inl,
      QuantumCoding.CSSCode.hgpHZ_apply_inl, Fin.rev_inj]
  · simp only [layerHX, layerHZ, dualXToZEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      blockDiag_apply, redLayerCode_hX, blueLayerCode_hZ,
      QuantumCoding.CSSCode.hgpHX_apply_inr, QuantumCoding.CSSCode.hgpHZ_apply_inr,
      Matrix.transpose_apply, repMat_rev]

/-- Exact $X \leftrightarrow Z$ self-duality on $Z$-checks:
`layerHZ C.swapXZ coords.dual` coincides with `layerHX C coords` under the duality bijections. -/
theorem layerCode_dual_hZ_eq [DecidableEq rowX] [DecidableEq rowZ] (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : LayerZCheck rowZ Q rowX Lz Ly Lx) (j : LayerQubit rowZ Q rowX Lz Ly Lx) :
    (layerCode C.swapXZ coords.dual).hZ i j =
      (layerCode C coords).hX (dualZToXEquiv rowX Q rowZ Lx Ly Lz i)
        (dualQubitEquiv rowX Q rowZ Lx Ly Lz j) := by
  rw [layerCode_hZ, layerCode_hX]
  rcases i with ⟨b, z, y⟩ | ⟨q, z, x⟩ | ⟨a, y, x⟩ <;>
    rcases j with ⟨b', ⟨z', y'⟩ | ⟨z', y'⟩⟩ | ⟨q', ⟨z', x'⟩ | ⟨z', x'⟩⟩ |
      ⟨a', ⟨y', x'⟩ | ⟨y', x'⟩⟩
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, blockDiag, blueLayerCode_hZ,
      redLayerCode_hX, QuantumCoding.CSSCode.hgpHZ_apply_inl,
      QuantumCoding.CSSCode.hgpHX_apply_inl, Fin.rev_inj]
  · simp only [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      blockDiag_apply, blueLayerCode_hZ, redLayerCode_hX,
      QuantumCoding.CSSCode.hgpHZ_apply_inr, QuantumCoding.CSSCode.hgpHX_apply_inr,
      Matrix.transpose_apply, repMat_rev]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, layerBGB_apply_inl, layerAGR_apply_inl]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, layerBGB_apply_inr, layerAGR_apply_inr,
      LayerCoords.dual, CSSCode.hX_swapXZ, rev_eq_iff, and_comm, and_left_comm]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, blockDiag, greyLayerCode_hZ,
      greyLayerCode_hX, QuantumCoding.CSSCode.hgpHZ_apply_inl,
      QuantumCoding.CSSCode.hgpHX_apply_inl]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, blockDiag, greyLayerCode_hZ,
      greyLayerCode_hX, QuantumCoding.CSSCode.hgpHZ_apply_inr,
      QuantumCoding.CSSCode.hgpHX_apply_inr]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv]
  · simp only [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      layerBRB_apply_inl, layerABR_apply_inl]
    rw [greenDefect_dual]
    simp only [LayerCoords.dual, repLower1_rev, and_comm]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, layerBRB_apply_inr, layerABR_apply_inr]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, layerBRG_apply_inl, layerABG_apply_inl,
      LayerCoords.dual, CSSCode.hZ_swapXZ, rev_eq_iff, and_comm, and_assoc]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, layerBRG_apply_inr, layerABG_apply_inr]
  · simp only [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, Equiv.coe_fn_mk, Matrix.of_apply,
      blockDiag_apply, redLayerCode_hZ, blueLayerCode_hX,
      QuantumCoding.CSSCode.hgpHZ_apply_inl, QuantumCoding.CSSCode.hgpHX_apply_inl,
      Matrix.transpose_apply, repMat_rev]
  · simp [layerHX, layerHZ, dualZToXEquiv, dualQubitEquiv, blockDiag, redLayerCode_hZ,
      blueLayerCode_hX, QuantumCoding.CSSCode.hgpHZ_apply_inr,
      QuantumCoding.CSSCode.hgpHX_apply_inr, Fin.rev_inj]

end Duality

end Papers.arxiv_2510_09218
