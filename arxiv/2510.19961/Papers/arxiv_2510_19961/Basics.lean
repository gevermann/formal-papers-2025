module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kinyon, J. D. Phillips, "Loops with
   squares in two nuclei", arXiv:2510.19961, https://arxiv.org/abs/2510.19961. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.InnerMapping
public import PaperLib.Algebra.Loop.Variety
import Mathlib.Data.Fintype.Fin

/-!
# Foundations, Varieties, Sections, Autotopisms, and Inverse Properties

Formalization of Sections 1 and 2 of *Loops with squares in two nuclei* (Kinyon–Phillips,
arXiv:2510.19961) built directly on `PaperLib.Algebra.Loop.Basic`,
`PaperLib.Algebra.Loop.InnerMapping`, `PaperLib.Algebra.Loop.Isotope`, and
`PaperLib.Algebra.Loop.Variety`.

## Main declarations

- `Subloop`: bundled subloop carrier with `SetLike`, `Loop` instance, and projection lemmas.
- `MulOpposite` transfer lemmas: nucleus, subloop, normal-subloop, nuclear-squares, and variety
  equivalences on the canonical opposite loop `MulOpposite Q`.
- `HasLeftNuclearSquares`, `HasMidNuclearSquares`, `HasRightNuclearSquares`, `HasNuclearSquares`,
  `HasCommutingSquares`, `HasCentralSquares`, `IsLeftCLoop`, `IsRightCLoop`, `IsCLoop`,
  `IsSimpleLoop`: Bol–Moufang identities for left C loops and nuclear-squares implications
  (reusing `Loop.IsLeftAlternative`, `Loop.IsRightAlternative`, `Loop.IsAlternative`, and
  `Loop.HasAAIP` from `PaperLib.Algebra.Loop.Variety`).
- `leftInvPerm`, `rightInvPerm`, `leftMidNucleus`, `leftRightNucleus`, `rightMidNucleus`,
  `commutant`, `leftSection`, `rightSection`, `leftMulGroup`, `rightMulGroup`,
  `relLeftMulGroup`, `relRightMulGroup`, `relMulGroup`, `leftInnerGroup`, `rightInnerGroup`,
  `Autotopism`, `isAutotopism_iff_isIsotopism`, `autotopism_id_snd`, `autotopism_id_trd`,
  `autotopism_id_fst`.
- `HasAIP`, `hasAAIP_iff_rightInv`, `Ex2AIP5`, `permFin3_hasAAIP`,
  `permFin3_not_rightInv_mul_same_order`, `leftNucleus_eq_midNucleus_of_hasLIP`,
  `rightNucleus_eq_midNucleus_of_hasRIP`, `leftNucleus_eq_rightNucleus_of_hasAAIP`,
  `lem_lmrnuc_aip`.

## Source correspondence

- `two_nuclei.tex`, Section 1 (`\label{Sec:intro}`,
  `\eqref{Eqn:LNS}`, `\eqref{Eqn:MNS}`, `\eqref{Eqn:RNS}`): loop varieties, four equivalent
  left C identities, and nuclear-squares proposition.
- `two_nuclei.tex`, Section 2 (`\label{Sec:basics}`,
  `\label{Prp:id_nuc}`, `\label{Lem:lmrnuc}`): divisions, inverses, sections, multiplication
  groups, nuclei, commutant, center, autotopisms, inverse properties, 5-element AIP witness
  without two-sided inverses, and nucleus-equality lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2510_19961

/-! ### Subloop Carrier and Loop Instance -/

/-- A bundled subloop of a loop `Q`: a subset `carrier : Set Q` closed under multiplication, left
division, and right division, and containing `1`. -/
@[ext]
structure Subloop (Q : Type*) [Loop Q] where
  /-- The underlying subset of `Q`. -/
  carrier : Set Q
  /-- Closure proof witnessing `Loop.IsSubloop carrier`. -/
  isSubloop' : Loop.IsSubloop carrier

section Subloop
variable {Q : Type*} [Loop Q]

instance : SetLike (Subloop Q) Q where
  coe S := S.carrier
  coe_injective _ _ h := Subloop.ext h

@[simp, grind =]
theorem Subloop.mem_carrier {S : Subloop Q} {x : Q} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
/-- Every `Subloop Q` satisfies `Loop.IsSubloop`. -/
theorem Subloop.isSubloop (S : Subloop Q) : Loop.IsSubloop (S : Set Q) := S.isSubloop'
/-- `1` belongs to every subloop. -/
theorem Subloop.one_mem (S : Subloop Q) : (1 : Q) ∈ S := S.isSubloop'.one_mem
/-- Subloops are closed under multiplication. -/
theorem Subloop.mul_mem (S : Subloop Q) {x y : Q} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.isSubloop'.mul_mem hx hy
/-- Subloops are closed under left division. -/
theorem Subloop.ldiv_mem (S : Subloop Q) {x y : Q} (hx : x ∈ S) (hy : y ∈ S) :
    Quasigroup.ldiv x y ∈ S := S.isSubloop'.ldiv_mem hx hy
/-- Subloops are closed under right division. -/
theorem Subloop.rdiv_mem (S : Subloop Q) {x y : Q} (hx : x ∈ S) (hy : y ∈ S) :
    Quasigroup.rdiv x y ∈ S := S.isSubloop'.rdiv_mem hx hy
/-- Subloops are closed under left inverses. -/
theorem Subloop.leftInv_mem (S : Subloop Q) {x : Q} (hx : x ∈ S) : Loop.leftInv x ∈ S :=
  S.rdiv_mem S.one_mem hx
/-- Subloops are closed under right inverses. -/
theorem Subloop.rightInv_mem (S : Subloop Q) {x : Q} (hx : x ∈ S) : Loop.rightInv x ∈ S :=
  S.ldiv_mem hx S.one_mem

/-- Canonical `Loop` structure on the subtype `↥S` of a subloop `S : Subloop Q`. -/
instance Subloop.instLoop (S : Subloop Q) : Loop S where
  one := ⟨1, S.one_mem⟩
  mul x y := ⟨x.1 * y.1, S.mul_mem x.2 y.2⟩
  ldiv x y := ⟨Quasigroup.ldiv x.1 y.1, S.ldiv_mem x.2 y.2⟩
  rdiv x y := ⟨Quasigroup.rdiv x.1 y.1, S.rdiv_mem x.2 y.2⟩
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  mul_ldiv_cancel x y := Subtype.ext (Quasigroup.mul_ldiv_cancel x.1 y.1)
  ldiv_mul_cancel x y := Subtype.ext (Quasigroup.ldiv_mul_cancel x.1 y.1)
  rdiv_mul_cancel x y := Subtype.ext (Quasigroup.rdiv_mul_cancel x.1 y.1)
  mul_rdiv_cancel x y := Subtype.ext (Quasigroup.mul_rdiv_cancel x.1 y.1)

@[simp, norm_cast]
theorem Subloop.coe_one (S : Subloop Q) : ((1 : S) : Q) = 1 := rfl
@[simp, grind =]
theorem Subloop.coe_mul (S : Subloop Q) (x y : S) : ((x * y : S) : Q) = (x : Q) * (y : Q) := rfl
@[simp, grind =]
theorem Subloop.coe_ldiv (S : Subloop Q) (x y : S) :
    ((Quasigroup.ldiv x y : S) : Q) = Quasigroup.ldiv (x : Q) (y : Q) := rfl
@[simp, grind =]
theorem Subloop.coe_rdiv (S : Subloop Q) (x y : S) :
    ((Quasigroup.rdiv x y : S) : Q) = Quasigroup.rdiv (x : Q) (y : Q) := rfl
@[simp, grind =]
theorem Subloop.coe_leftInv (S : Subloop Q) (x : S) :
    ((Loop.leftInv x : S) : Q) = Loop.leftInv (x : Q) := rfl
@[simp, grind =]
theorem Subloop.coe_rightInv (S : Subloop Q) (x : S) :
    ((Loop.rightInv x : S) : Q) = Loop.rightInv (x : Q) := rfl

/-- Natural inclusion homomorphism from a subloop `S` into `Q`. -/
def Subloop.subtype (S : Subloop Q) : S →* Q where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem Subloop.subtype_apply (S : Subloop Q) (x : S) : S.subtype x = x.1 := rfl
theorem Subloop.subtype_injective (S : Subloop Q) : Function.Injective S.subtype :=
  Subtype.val_injective

end Subloop

/-! ### Opposite Loop Transfer Lemmas (`MulOpposite`) -/

section MulOppositeTransfer
variable {Q : Type*} [Loop Q]

theorem op_mem_leftNucleus_iff {a : Q} :
    MulOpposite.op a ∈ Loop.leftNucleus (MulOpposite Q) ↔ a ∈ Loop.rightNucleus Q := by
  simp only [Loop.mem_leftNucleus_iff, Loop.mem_rightNucleus_iff]
  constructor
  · intro h x y
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))).symm
  · intro h x y
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using (h y.unop x.unop).symm

theorem op_mem_rightNucleus_iff {a : Q} :
    MulOpposite.op a ∈ Loop.rightNucleus (MulOpposite Q) ↔ a ∈ Loop.leftNucleus Q := by
  simp only [Loop.mem_rightNucleus_iff, Loop.mem_leftNucleus_iff]
  constructor
  · intro h x y
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))).symm
  · intro h x y
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using (h y.unop x.unop).symm

theorem op_mem_midNucleus_iff {a : Q} :
    MulOpposite.op a ∈ Loop.midNucleus (MulOpposite Q) ↔ a ∈ Loop.midNucleus Q := by
  simp only [Loop.mem_midNucleus_iff]
  constructor
  · intro h x y
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op y) (MulOpposite.op x))).symm
  · intro h x y
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using (h y.unop x.unop).symm

theorem op_mem_nucleus_iff {a : Q} :
    MulOpposite.op a ∈ Loop.nucleus (MulOpposite Q) ↔ a ∈ Loop.nucleus Q := by
  simp only [Loop.mem_nucleus_iff, op_mem_leftNucleus_iff, op_mem_midNucleus_iff,
    op_mem_rightNucleus_iff]
  tauto

theorem op_mem_center_iff {a : Q} :
    MulOpposite.op a ∈ Loop.center (MulOpposite Q) ↔ a ∈ Loop.center Q := by
  simp only [Loop.mem_center_iff, op_mem_nucleus_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ MulOpposite.unop_injective ?_⟩
  · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op x))).symm
  · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using (h x.unop).symm

theorem leftNucleus_mulOpposite :
    Loop.leftNucleus (MulOpposite Q) = MulOpposite.unop ⁻¹' Loop.rightNucleus Q := by
  ext x
  simpa only [Set.mem_preimage, MulOpposite.op_unop] using op_mem_leftNucleus_iff (a := x.unop)

theorem rightNucleus_mulOpposite :
    Loop.rightNucleus (MulOpposite Q) = MulOpposite.unop ⁻¹' Loop.leftNucleus Q := by
  ext x
  simpa only [Set.mem_preimage, MulOpposite.op_unop] using op_mem_rightNucleus_iff (a := x.unop)

theorem midNucleus_mulOpposite :
    Loop.midNucleus (MulOpposite Q) = MulOpposite.unop ⁻¹' Loop.midNucleus Q := by
  ext x
  simpa only [Set.mem_preimage, MulOpposite.op_unop] using op_mem_midNucleus_iff (a := x.unop)

theorem isSubloop_preimage_unop_iff {S : Set Q} :
    Loop.IsSubloop (MulOpposite.unop ⁻¹' S) ↔ Loop.IsSubloop S := by
  simp only [Loop.isSubloop_iff, Set.mem_preimage, MulOpposite.unop_one]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hm, hl, hr⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hm, hl, hr⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro x y hx hy
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      hm (x := MulOpposite.op y) (y := MulOpposite.op x) hy hx
  · intro x y hx hy
    simpa only [MulOpposite.unop_rdiv, MulOpposite.unop_op] using
      hr (x := MulOpposite.op y) (y := MulOpposite.op x) hy hx
  · intro x y hx hy
    simpa only [MulOpposite.unop_ldiv, MulOpposite.unop_op] using
      hl (x := MulOpposite.op y) (y := MulOpposite.op x) hy hx
  · intro x y hx hy; rw [MulOpposite.unop_mul]; exact hm hy hx
  · intro x y hx hy; rw [MulOpposite.unop_ldiv]; exact hr hy hx
  · intro x y hx hy; rw [MulOpposite.unop_rdiv]; exact hl hy hx

theorem isNormalSubloop_preimage_unop_iff {N : Set Q} :
    Loop.IsNormalSubloop (MulOpposite.unop ⁻¹' N) ↔ Loop.IsNormalSubloop N := by
  rw [Loop.isNormalSubloop_iff_coset, Loop.isNormalSubloop_iff_coset, isSubloop_preimage_unop_iff]
  refine and_congr_right fun _ ↦ ?_
  have himg_eq : ∀ f g : Q → Q,
      ((fun n : MulOpposite Q ↦ MulOpposite.op (f n.unop)) '' (MulOpposite.unop ⁻¹' N) =
        (fun n : MulOpposite Q ↦ MulOpposite.op (g n.unop)) '' (MulOpposite.unop ⁻¹' N)) ↔
      (f '' N = g '' N) := fun f g ↦ by
    constructor <;> intro h <;> ext z
    · simp only [Set.mem_image]
      have hz := iff_of_eq (congrArg (MulOpposite.op z ∈ ·) h)
      simp only [Set.mem_image, Set.mem_preimage, MulOpposite.op_inj] at hz
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨u, hu, huf⟩ := hz.mp ⟨MulOpposite.op w, hw, rfl⟩
        exact ⟨u.unop, hu, huf⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨u, hu, huf⟩ := hz.mpr ⟨MulOpposite.op w, hw, rfl⟩
        exact ⟨u.unop, hu, huf⟩
    · simp only [Set.mem_image, Set.mem_preimage]
      constructor <;> rintro ⟨w, hw, rfl⟩
      · obtain ⟨u, hu, huw⟩ : f w.unop ∈ g '' N := h ▸ ⟨w.unop, hw, rfl⟩
        exact ⟨MulOpposite.op u, hu, congrArg MulOpposite.op huw⟩
      · obtain ⟨u, hu, huw⟩ : g w.unop ∈ f '' N := h.symm ▸ ⟨w.unop, hw, rfl⟩
        exact ⟨MulOpposite.op u, hu, congrArg MulOpposite.op huw⟩
  constructor
  · rintro ⟨hc, hl, hr⟩
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : (fun n : MulOpposite Q ↦ MulOpposite.op (n.unop * x)) '' (MulOpposite.unop ⁻¹' N) =
          (fun n : MulOpposite Q ↦ MulOpposite.op (x * n.unop)) '' (MulOpposite.unop ⁻¹' N) := by
        simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using hc (MulOpposite.op x)
      exact ((himg_eq (fun n ↦ n * x) (fun n ↦ x * n)).mp h1).symm
    · have h1 : (fun n : MulOpposite Q ↦ MulOpposite.op (x * (y * n.unop))) ''
            (MulOpposite.unop ⁻¹' N) =
          (fun n : MulOpposite Q ↦ MulOpposite.op ((x * y) * n.unop)) ''
            (MulOpposite.unop ⁻¹' N) := by
        simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using
          hr (MulOpposite.op y) (MulOpposite.op x)
      exact ((himg_eq (fun n ↦ x * (y * n)) (fun n ↦ (x * y) * n)).mp h1).symm
    · have h1 : (fun n : MulOpposite Q ↦ MulOpposite.op (n.unop * (x * y))) ''
            (MulOpposite.unop ⁻¹' N) =
          (fun n : MulOpposite Q ↦ MulOpposite.op ((n.unop * x) * y)) ''
            (MulOpposite.unop ⁻¹' N) := by
        simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using
          hl (MulOpposite.op y) (MulOpposite.op x)
      exact ((himg_eq (fun n ↦ n * (x * y)) (fun n ↦ (n * x) * y)).mp h1).symm
  · rintro ⟨hc, hl, hr⟩
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := (himg_eq (fun n ↦ n * x.unop) (fun n ↦ x.unop * n)).mpr (hc x.unop).symm
      simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using h1
    · have h1 := (himg_eq (fun n ↦ n * (y.unop * x.unop))
        (fun n ↦ (n * y.unop) * x.unop)).mpr (hr y.unop x.unop).symm
      simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using h1
    · have h1 := (himg_eq (fun n ↦ y.unop * (x.unop * n))
        (fun n ↦ (y.unop * x.unop) * n)).mpr (hl y.unop x.unop).symm
      simpa only [MulOpposite.op_mul, MulOpposite.op_unop] using h1

end MulOppositeTransfer

/-! ### Loop Properties and Varieties -/

section Varieties
variable (Q : Type*) [Loop Q]

/-- Left nuclear squares property: `(x * x) * (y * z) = ((x * x) * y) * z`. -/
def HasLeftNuclearSquares : Prop := ∀ x y z : Q, (x * x) * (y * z) = ((x * x) * y) * z
/-- Middle nuclear squares property: `(x * (y * y)) * z = x * ((y * y) * z)`. -/
def HasMidNuclearSquares : Prop := ∀ x y z : Q, (x * (y * y)) * z = x * ((y * y) * z)
/-- Right nuclear squares property: `(x * y) * (z * z) = x * (y * (z * z))`. -/
def HasRightNuclearSquares : Prop := ∀ x y z : Q, (x * y) * (z * z) = x * (y * (z * z))
/-- Nuclear squares property: every square belongs to `Loop.nucleus Q`. -/
def HasNuclearSquares : Prop := ∀ x : Q, x * x ∈ Loop.nucleus Q
/-- Commuting squares property: `(x * x) * y = y * (x * x)` for all `x, y : Q`. -/
def HasCommutingSquares : Prop := ∀ x y : Q, (x * x) * y = y * (x * x)
/-- Central squares property: `Q` has both nuclear squares and commuting squares. -/
def HasCentralSquares : Prop := HasNuclearSquares Q ∧ HasCommutingSquares Q
/-- Left C loop property: `x * (y * (y * z)) = (x * (y * y)) * z` for all `x, y, z : Q`. -/
def IsLeftCLoop : Prop := ∀ x y z : Q, x * (y * (y * z)) = (x * (y * y)) * z
/-- Right C loop property: the opposite loop `MulOpposite Q` is a left C loop. -/
def IsRightCLoop : Prop := IsLeftCLoop (MulOpposite Q)
/-- C loop property: `((x * y) * y) * z = x * (y * (y * z))` for all `x, y, z : Q`. -/
def IsCLoop : Prop := ∀ x y z : Q, ((x * y) * y) * z = x * (y * (y * z))
/-- A loop `Q` is simple if its only normal subloops are `{1}` and `Set.univ`. -/
def IsSimpleLoop : Prop := ∀ N : Set Q, Loop.IsNormalSubloop N → N = {1} ∨ N = Set.univ

end Varieties

section VarietyBasic
variable {Q : Type*} [Loop Q]

@[grind =]
theorem hasLeftNuclearSquares_iff_mem_leftNucleus :
    HasLeftNuclearSquares Q ↔ ∀ x : Q, x * x ∈ Loop.leftNucleus Q :=
  ⟨fun h x y z ↦ (h x y z).symm, fun h x y z ↦ (h x y z).symm⟩
@[grind =]
theorem hasMidNuclearSquares_iff_mem_midNucleus :
    HasMidNuclearSquares Q ↔ ∀ y : Q, y * y ∈ Loop.midNucleus Q :=
  ⟨fun h y x z ↦ h x y z, fun h x y z ↦ h y x z⟩
@[grind =]
theorem hasRightNuclearSquares_iff_mem_rightNucleus :
    HasRightNuclearSquares Q ↔ ∀ z : Q, z * z ∈ Loop.rightNucleus Q :=
  ⟨fun h z x y ↦ h x y z, fun h x y z ↦ h z x y⟩

theorem hasNuclearSquares_iff :
    HasNuclearSquares Q ↔
      HasLeftNuclearSquares Q ∧ HasMidNuclearSquares Q ∧ HasRightNuclearSquares Q := by
  simp only [HasNuclearSquares, Loop.mem_nucleus_iff,
    hasLeftNuclearSquares_iff_mem_leftNucleus, hasMidNuclearSquares_iff_mem_midNucleus,
    hasRightNuclearSquares_iff_mem_rightNucleus]
  exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2.1, fun x ↦ (h x).2.2⟩,
    fun ⟨hl, hm, hr⟩ x ↦ ⟨hl x, hm x, hr x⟩⟩

@[grind =]
theorem hasCentralSquares_iff_mem_center :
    HasCentralSquares Q ↔ ∀ x : Q, x * x ∈ Loop.center Q := by
  simp only [HasCentralSquares, HasNuclearSquares, HasCommutingSquares, Loop.mem_center_iff]
  exact ⟨fun ⟨hn, hc⟩ x ↦ ⟨hn x, hc x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

theorem isLeftAlternative_iff_leftMulPerm_sq :
    Loop.IsLeftAlternative Q ↔
      ∀ x : Q, Quasigroup.leftMulPerm x ^ 2 = Quasigroup.leftMulPerm (x * x) := by
  rw [Loop.isLeftAlternative_iff]
  constructor
  · intro h x; ext y
    simp only [sq, Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, h x y]
  · intro h x y
    simpa only [sq, Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply] using
      DFunLike.congr_fun (h x) y

theorem isRightAlternative_iff_rightMulPerm_sq :
    Loop.IsRightAlternative Q ↔
      ∀ x : Q, Quasigroup.rightMulPerm x ^ 2 = Quasigroup.rightMulPerm (x * x) := by
  rw [Loop.isRightAlternative_iff]
  constructor
  · intro h x; ext y
    simp only [sq, Equiv.Perm.mul_apply, Quasigroup.rightMulPerm_apply, h y x]
  · intro h x y
    simpa only [sq, Equiv.Perm.mul_apply, Quasigroup.rightMulPerm_apply] using
      DFunLike.congr_fun (h y) x

theorem isRightCLoop_iff :
    IsRightCLoop Q ↔ ∀ x y z : Q, ((z * y) * y) * x = z * ((y * y) * x) := by
  simp only [IsRightCLoop, IsLeftCLoop]
  constructor
  · intro h x y z
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z))
  · intro h x y z
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using h x.unop y.unop z.unop

theorem hasLeftNuclearSquares_mulOpposite_iff :
    HasLeftNuclearSquares (MulOpposite Q) ↔ HasRightNuclearSquares Q := by
  simp only [HasLeftNuclearSquares, HasRightNuclearSquares]
  constructor
  · intro h x y z
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (h (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x))
  · intro h x y z
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using h z.unop y.unop x.unop

theorem hasRightNuclearSquares_mulOpposite_iff :
    HasRightNuclearSquares (MulOpposite Q) ↔ HasLeftNuclearSquares Q := by
  simp only [HasRightNuclearSquares, HasLeftNuclearSquares]
  constructor
  · intro h x y z
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (h (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x))
  · intro h x y z
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using h z.unop y.unop x.unop

theorem hasMidNuclearSquares_mulOpposite_iff :
    HasMidNuclearSquares (MulOpposite Q) ↔ HasMidNuclearSquares Q := by
  simp only [HasMidNuclearSquares]
  constructor
  · intro h x y z
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x))).symm
  · intro h x y z
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using (h z.unop y.unop x.unop).symm

theorem hasNuclearSquares_mulOpposite_iff :
    HasNuclearSquares (MulOpposite Q) ↔ HasNuclearSquares Q := by
  simp only [hasNuclearSquares_iff, hasLeftNuclearSquares_mulOpposite_iff,
    hasMidNuclearSquares_mulOpposite_iff, hasRightNuclearSquares_mulOpposite_iff]
  tauto

theorem hasCommutingSquares_mulOpposite_iff :
    HasCommutingSquares (MulOpposite Q) ↔ HasCommutingSquares Q := by
  simp only [HasCommutingSquares]
  constructor
  · intro h x y
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      (congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y))).symm
  · intro h x y
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using (h x.unop y.unop).symm

theorem hasCentralSquares_mulOpposite_iff :
    HasCentralSquares (MulOpposite Q) ↔ HasCentralSquares Q :=
  and_congr hasNuclearSquares_mulOpposite_iff hasCommutingSquares_mulOpposite_iff

theorem isLeftCLoop_mulOpposite_iff : IsLeftCLoop (MulOpposite Q) ↔ IsRightCLoop Q := Iff.rfl

theorem isRightCLoop_mulOpposite_iff : IsRightCLoop (MulOpposite Q) ↔ IsLeftCLoop Q := by
  rw [isRightCLoop_iff]
  simp only [IsLeftCLoop]
  constructor
  · intro h x y z
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using
      congrArg MulOpposite.unop (h (MulOpposite.op x) (MulOpposite.op y) (MulOpposite.op z))
  · intro h x y z
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul] using h x.unop y.unop z.unop

theorem isSimpleLoop_mulOpposite_iff : IsSimpleLoop (MulOpposite Q) ↔ IsSimpleLoop Q := by
  simp only [IsSimpleLoop]
  constructor
  · intro h N hN
    rcases h (MulOpposite.unop ⁻¹' N) (isNormalSubloop_preimage_unop_iff.mpr hN) with h1 | hu
    · left; ext x
      simpa only [Set.mem_preimage, MulOpposite.unop_op, Set.mem_singleton_iff,
        ← MulOpposite.op_one, MulOpposite.op_inj] using Set.ext_iff.mp h1 (MulOpposite.op x)
    · right; ext x
      simpa only [Set.mem_preimage, MulOpposite.unop_op, Set.mem_univ] using
        Set.ext_iff.mp hu (MulOpposite.op x)
  · intro h N hN
    have hpre : N = MulOpposite.unop ⁻¹' (MulOpposite.op ⁻¹' N) := by ext x; simp
    rw [hpre, isNormalSubloop_preimage_unop_iff] at hN
    rcases h (MulOpposite.op ⁻¹' N) hN with h1 | hu
    · left; ext x
      simpa only [Set.mem_preimage, MulOpposite.op_unop, Set.mem_singleton_iff,
        ← MulOpposite.unop_inj, MulOpposite.unop_one] using Set.ext_iff.mp h1 x.unop
    · right; ext x
      simpa only [Set.mem_preimage, MulOpposite.op_unop, Set.mem_univ] using
        Set.ext_iff.mp hu x.unop

/-! ### Left C Loops, Four Identities, and Nuclear-Squares Proposition -/

/-- Every left C loop is left alternative. -/
theorem IsLeftCLoop.isLeftAlternative (h : IsLeftCLoop Q) : Loop.IsLeftAlternative Q :=
  Loop.isLeftAlternative_iff.mpr fun x y ↦ by simpa only [one_mul] using h 1 x y

/-- Every left C loop has middle nuclear squares. -/
theorem IsLeftCLoop.hasMidNuclearSquares (h : IsLeftCLoop Q) : HasMidNuclearSquares Q :=
  fun x y z ↦ by rw [← Loop.isLeftAlternative_iff.mp h.isLeftAlternative y z, h x y z]

/-- Every left C loop has the left inverse property. -/
theorem IsLeftCLoop.hasLeftInverseProperty (h : IsLeftCLoop Q) :
    Loop.HasLeftInverseProperty Q := by
  have hla := Loop.isLeftAlternative_iff.mp h.isLeftAlternative
  have hmns := h.hasMidNuclearSquares
  have hinv_sq : ∀ x : Q, Loop.leftInv x * (x * x) = x := fun x ↦ by
    apply Quasigroup.mul_right_cancel (x := Loop.rightInv x)
    calc (Loop.leftInv x * (x * x)) * Loop.rightInv x
        = Loop.leftInv x * ((x * x) * Loop.rightInv x) := hmns (Loop.leftInv x) x (Loop.rightInv x)
      _ = Loop.leftInv x * (x * (x * Loop.rightInv x)) := by rw [hla]
      _ = Loop.leftInv x * x := by rw [Loop.mul_rightInv, mul_one]
      _ = x * Loop.rightInv x := by rw [Loop.leftInv_mul, Loop.mul_rightInv]
  intro x w
  let y := Quasigroup.ldiv x w
  calc Loop.leftInv x * (x * w)
      = Loop.leftInv x * (x * (x * y)) := by simp only [y, Quasigroup.mul_ldiv_cancel]
    _ = Loop.leftInv x * ((x * x) * y) := by rw [hla]
    _ = (Loop.leftInv x * (x * x)) * y := (hmns _ _ _).symm
    _ = x * y := by rw [hinv_sq]
    _ = w := Quasigroup.mul_ldiv_cancel x w

/-- In any loop with the left inverse property, `leftNucleus Q = midNucleus Q`. -/
theorem leftNucleus_eq_midNucleus_of_hasLIP (h : Loop.HasLeftInverseProperty Q) :
    Loop.leftNucleus Q = Loop.midNucleus Q := by
  ext a; constructor
  · intro ha
    have ha_inv : Loop.leftInv a ∈ Loop.leftNucleus Q :=
      Loop.isSubloop_leftNucleus.rdiv_mem Loop.one_mem_leftNucleus ha
    have hmul_inv : ∀ x : Q, Loop.leftInv (x * a) = Loop.leftInv a * Loop.leftInv x := fun x ↦
      Loop.leftInv_eq_iff.mpr <| by rw [ha_inv, h x a, Loop.leftInv_mul]
    intro x y
    apply Quasigroup.mul_left_cancel (x := Loop.leftInv (x * a))
    rw [h (x * a) y, hmul_inv x, ha_inv, h x (a * y), h a y]
  · intro ha
    have ha_inv : Loop.leftInv a ∈ Loop.midNucleus Q :=
      Loop.isSubloop_midNucleus.rdiv_mem Loop.one_mem_midNucleus ha
    have hmul_inv : ∀ x : Q, Loop.leftInv (a * x) = Loop.leftInv x * Loop.leftInv a := fun x ↦
      Loop.leftInv_eq_iff.mpr <| by rw [ha_inv, h a x, Loop.leftInv_mul]
    intro x y
    apply Quasigroup.mul_left_cancel (x := Loop.leftInv (a * x))
    rw [h (a * x) y, hmul_inv x, ha_inv, h a (x * y), h x y]

/-- Every left C loop has left nuclear squares. -/
theorem IsLeftCLoop.hasLeftNuclearSquares (h : IsLeftCLoop Q) : HasLeftNuclearSquares Q := by
  rw [hasLeftNuclearSquares_iff_mem_leftNucleus,
    leftNucleus_eq_midNucleus_of_hasLIP h.hasLeftInverseProperty]
  exact hasMidNuclearSquares_iff_mem_midNucleus.mp h.hasMidNuclearSquares

/-- In any loop, left nuclear squares and left alternativity imply the left inverse property. -/
theorem hasLeftInverseProperty_of_hasLeftNuclearSquares_of_isLeftAlternative
    (hlns : HasLeftNuclearSquares Q) (hla : Loop.IsLeftAlternative Q) :
    Loop.HasLeftInverseProperty Q := by
  have hla' := Loop.isLeftAlternative_iff.mp hla
  have hsq : ∀ x : Q, (x * x) * Loop.leftInv x = x := fun x ↦ by
    apply Quasigroup.mul_right_cancel (x := x)
    rw [← hlns x (Loop.leftInv x) x, Loop.leftInv_mul, mul_one]
  intro x y
  apply Quasigroup.mul_left_cancel (x := x * x)
  rw [hlns x (Loop.leftInv x) (x * y), hsq x, hla' x y]

/-- Equivalence between `IsLeftCLoop` and `(x * x) * (y * z) = (x * (x * y)) * z`. -/
theorem isLeftCLoop_iff_lc2 :
    IsLeftCLoop Q ↔ ∀ x y z : Q, (x * x) * (y * z) = (x * (x * y)) * z := by
  constructor
  · intro h x y z
    rw [Loop.isLeftAlternative_iff.mp h.isLeftAlternative x y, h.hasLeftNuclearSquares x y z]
  · intro h
    have hla' : ∀ x y : Q, x * (x * y) = (x * x) * y := fun x y ↦ by
      simpa only [mul_one] using (h x y 1).symm
    have hla : Loop.IsLeftAlternative Q := Loop.isLeftAlternative_iff.mpr hla'
    have hlns : HasLeftNuclearSquares Q := fun x y z ↦ by rw [h x y z, hla' x y]
    have hlip := hasLeftInverseProperty_of_hasLeftNuclearSquares_of_isLeftAlternative hlns hla
    have hmns : HasMidNuclearSquares Q := by
      rw [hasMidNuclearSquares_iff_mem_midNucleus, ← leftNucleus_eq_midNucleus_of_hasLIP hlip]
      exact hasLeftNuclearSquares_iff_mem_leftNucleus.mp hlns
    intro x y z; rw [hla' y z, hmns x y z]

/-- Equivalence between `IsLeftCLoop` and `x * (x * (y * z)) = (x * (x * y)) * z`. -/
theorem isLeftCLoop_iff_lc3 :
    IsLeftCLoop Q ↔ ∀ x y z : Q, x * (x * (y * z)) = (x * (x * y)) * z := by
  constructor
  · intro h x y z
    rw [Loop.isLeftAlternative_iff.mp h.isLeftAlternative x (y * z),
      (isLeftCLoop_iff_lc2.mp h) x y z]
  · intro h
    have hla : ∀ x z : Q, x * (x * z) = (x * x) * z := fun x z ↦ by
      simpa only [one_mul, mul_one] using h x 1 z
    refine isLeftCLoop_iff_lc2.mpr fun x y z ↦ ?_
    rw [← hla x (y * z), h x y z]

/-- Equivalence between `IsLeftCLoop` and `x * (x * (y * z)) = ((x * x) * y) * z`. -/
theorem isLeftCLoop_iff_lc4 :
    IsLeftCLoop Q ↔ ∀ x y z : Q, x * (x * (y * z)) = ((x * x) * y) * z := by
  constructor
  · intro h x y z
    rw [Loop.isLeftAlternative_iff.mp h.isLeftAlternative x (y * z), h.hasLeftNuclearSquares x y z]
  · intro h
    have hla : ∀ x z : Q, x * (x * z) = (x * x) * z := fun x z ↦ by
      simpa only [one_mul, mul_one] using h x 1 z
    refine isLeftCLoop_iff_lc2.mpr fun x y z ↦ ?_
    rw [← hla x (y * z), h x y z, ← hla x y]

/-- Every right C loop is right alternative. -/
theorem IsRightCLoop.isRightAlternative (h : IsRightCLoop Q) : Loop.IsRightAlternative Q :=
  Loop.isLeftAlternative_mulOpposite_iff.mp (IsLeftCLoop.isLeftAlternative h)
/-- Every right C loop has the right inverse property. -/
theorem IsRightCLoop.hasRightInverseProperty (h : IsRightCLoop Q) :
    Loop.HasRightInverseProperty Q :=
  Loop.hasLeftInverseProperty_mulOpposite_iff.mp (IsLeftCLoop.hasLeftInverseProperty h)
/-- Every right C loop has middle nuclear squares. -/
theorem IsRightCLoop.hasMidNuclearSquares (h : IsRightCLoop Q) : HasMidNuclearSquares Q :=
  hasMidNuclearSquares_mulOpposite_iff.mp (IsLeftCLoop.hasMidNuclearSquares h)
/-- Every right C loop has right nuclear squares. -/
theorem IsRightCLoop.hasRightNuclearSquares (h : IsRightCLoop Q) : HasRightNuclearSquares Q :=
  hasLeftNuclearSquares_mulOpposite_iff.mp (IsLeftCLoop.hasLeftNuclearSquares h)

/-- A loop is a C loop if and only if it is both a left C loop and a right C loop. -/
theorem isCLoop_iff_isLeftCLoop_and_isRightCLoop :
    IsCLoop Q ↔ IsLeftCLoop Q ∧ IsRightCLoop Q := by
  constructor
  · intro h
    have hla : ∀ y z : Q, y * (y * z) = (y * y) * z := fun y z ↦ by
      simpa only [one_mul] using (h 1 y z).symm
    have hra : ∀ x y : Q, (x * y) * y = x * (y * y) := fun x y ↦ by
      simpa only [mul_one] using h x y 1
    refine ⟨fun x y z ↦ ?_, isRightCLoop_iff.mpr fun z y x ↦ ?_⟩
    · rw [← hra x y, h x y z]
    · rw [← hla y z, h x y z]
  · rintro ⟨hl, hr⟩ x y z
    rw [Loop.isRightAlternative_iff.mp hr.isRightAlternative x y,
      hl.hasMidNuclearSquares x y z, Loop.isLeftAlternative_iff.mp hl.isLeftAlternative y z]

/-- Every C loop has nuclear squares. -/
theorem IsCLoop.hasNuclearSquares (h : IsCLoop Q) : HasNuclearSquares Q := by
  rcases isCLoop_iff_isLeftCLoop_and_isRightCLoop.mp h with ⟨hl, hr⟩
  exact hasNuclearSquares_iff.mpr
    ⟨hl.hasLeftNuclearSquares, hl.hasMidNuclearSquares, hr.hasRightNuclearSquares⟩

/-- Every C loop has the inverse property. -/
theorem IsCLoop.hasInverseProperty (h : IsCLoop Q) : Loop.HasInverseProperty Q := by
  rcases isCLoop_iff_isLeftCLoop_and_isRightCLoop.mp h with ⟨hl, hr⟩
  exact ⟨hl.hasLeftInverseProperty, hr.hasRightInverseProperty⟩

end VarietyBasic

/-! ### Nuclei, Commutant, Sections, and Multiplication Groups -/

section NucleiAndSections
variable (Q : Type*) [Loop Q]

/-- The left inverse permutation `λ : x ↦ leftInv x` on a loop `Q`. -/
def leftInvPerm : Equiv.Perm Q where
  toFun := Loop.leftInv
  invFun := Loop.rightInv
  left_inv := Loop.rightInv_leftInv
  right_inv := Loop.leftInv_rightInv

/-- The right inverse permutation `ρ : x ↦ rightInv x` on a loop `Q`. -/
def rightInvPerm : Equiv.Perm Q where
  toFun := Loop.rightInv
  invFun := Loop.leftInv
  left_inv := Loop.leftInv_rightInv
  right_inv := Loop.rightInv_leftInv

/-- Intersection of the left and middle nuclei. -/
def leftMidNucleus : Set Q := Loop.leftNucleus Q ∩ Loop.midNucleus Q
/-- Intersection of the left and right nuclei. -/
def leftRightNucleus : Set Q := Loop.leftNucleus Q ∩ Loop.rightNucleus Q
/-- Intersection of the right and middle nuclei. -/
def rightMidNucleus : Set Q := Loop.rightNucleus Q ∩ Loop.midNucleus Q
/-- The commutant `C(Q) = {a ∈ Q | ∀ x, a * x = x * a}` of a loop `Q`. -/
def commutant : Set Q := {a : Q | ∀ x : Q, a * x = x * a}
/-- The left section `L_{(S)} = {L_x | x ∈ S}` of a subset `S ⊆ Q`. -/
def leftSection (S : Set Q) : Set (Equiv.Perm Q) := Quasigroup.leftMulPerm '' S
/-- The right section `R_{(S)} = {R_x | x ∈ S}` of a subset `S ⊆ Q`. -/
def rightSection (S : Set Q) : Set (Equiv.Perm Q) := Quasigroup.rightMulPerm '' S
/-- The left multiplication group generated by all left translations. -/
def leftMulGroup : Subgroup (Equiv.Perm Q) := Subgroup.closure (Set.range Quasigroup.leftMulPerm)
/-- The right multiplication group generated by all right translations. -/
def rightMulGroup : Subgroup (Equiv.Perm Q) := Subgroup.closure (Set.range Quasigroup.rightMulPerm)
/-- The relative left multiplication group generated by `leftSection S`. -/
def relLeftMulGroup (S : Set Q) : Subgroup (Equiv.Perm Q) := Subgroup.closure (leftSection Q S)
/-- The relative right multiplication group generated by `rightSection S`. -/
def relRightMulGroup (S : Set Q) : Subgroup (Equiv.Perm Q) := Subgroup.closure (rightSection Q S)
/-- The relative multiplication group generated by `leftSection S` and `rightSection S`. -/
def relMulGroup (S : Set Q) : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (leftSection Q S ∪ rightSection Q S)

/-- The left inner mapping group: stabilizer of `1` in `leftMulGroup Q`. -/
def leftInnerGroup : Subgroup (Equiv.Perm Q) where
  carrier := {φ : Equiv.Perm Q | φ ∈ leftMulGroup Q ∧ φ 1 = 1}
  one_mem' := ⟨one_mem _, rfl⟩
  mul_mem' {φ ψ} hφ hψ := ⟨mul_mem hφ.1 hψ.1, by change φ (ψ 1) = 1; rw [hψ.2, hφ.2]⟩
  inv_mem' {φ} hφ := ⟨inv_mem hφ.1, by
    change φ.symm 1 = 1; exact φ.injective (by rw [Equiv.apply_symm_apply, hφ.2])⟩

/-- The right inner mapping group: stabilizer of `1` in `rightMulGroup Q`. -/
def rightInnerGroup : Subgroup (Equiv.Perm Q) where
  carrier := {φ : Equiv.Perm Q | φ ∈ rightMulGroup Q ∧ φ 1 = 1}
  one_mem' := ⟨one_mem _, rfl⟩
  mul_mem' {φ ψ} hφ hψ := ⟨mul_mem hφ.1 hψ.1, by change φ (ψ 1) = 1; rw [hψ.2, hφ.2]⟩
  inv_mem' {φ} hφ := ⟨inv_mem hφ.1, by
    change φ.symm 1 = 1; exact φ.injective (by rw [Equiv.apply_symm_apply, hφ.2])⟩

end NucleiAndSections

section NucleiAndSectionsLemmas
variable {Q : Type*} [Loop Q]

@[simp, grind =] theorem leftInvPerm_apply (x : Q) : leftInvPerm Q x = Loop.leftInv x := rfl
@[simp, grind =] theorem leftInvPerm_symm_apply (x : Q) :
    (leftInvPerm Q).symm x = Loop.rightInv x := rfl
@[simp, grind =] theorem rightInvPerm_apply (x : Q) : rightInvPerm Q x = Loop.rightInv x := rfl
@[simp, grind =] theorem rightInvPerm_symm_apply (x : Q) :
    (rightInvPerm Q).symm x = Loop.leftInv x := rfl
theorem leftInvPerm_inv : (leftInvPerm Q)⁻¹ = rightInvPerm Q := rfl
theorem rightInvPerm_inv : (rightInvPerm Q)⁻¹ = leftInvPerm Q := rfl
@[grind =] theorem mem_leftMidNucleus_iff {a : Q} :
    a ∈ leftMidNucleus Q ↔ a ∈ Loop.leftNucleus Q ∧ a ∈ Loop.midNucleus Q := Iff.rfl
@[grind =] theorem mem_leftRightNucleus_iff {a : Q} :
    a ∈ leftRightNucleus Q ↔ a ∈ Loop.leftNucleus Q ∧ a ∈ Loop.rightNucleus Q := Iff.rfl
@[grind =] theorem mem_rightMidNucleus_iff {a : Q} :
    a ∈ rightMidNucleus Q ↔ a ∈ Loop.rightNucleus Q ∧ a ∈ Loop.midNucleus Q := Iff.rfl

theorem isSubloop_leftMidNucleus : Loop.IsSubloop (leftMidNucleus Q) :=
  Loop.isSubloop_leftNucleus.inter Loop.isSubloop_midNucleus
theorem isSubloop_leftRightNucleus : Loop.IsSubloop (leftRightNucleus Q) :=
  Loop.isSubloop_leftNucleus.inter Loop.isSubloop_rightNucleus
theorem isSubloop_rightMidNucleus : Loop.IsSubloop (rightMidNucleus Q) :=
  Loop.isSubloop_rightNucleus.inter Loop.isSubloop_midNucleus

@[simp, grind =] theorem mem_commutant_iff {a : Q} :
    a ∈ commutant Q ↔ ∀ x : Q, a * x = x * a := Iff.rfl
theorem one_mem_commutant : (1 : Q) ∈ commutant Q := fun x ↦ by rw [one_mul, mul_one]

theorem commutant_eq_leftMulPerm_eq_rightMulPerm :
    commutant Q = {a : Q | Quasigroup.leftMulPerm a = Quasigroup.rightMulPerm a} := by
  ext a; simp only [mem_commutant_iff, Set.mem_ofPred_eq, Equiv.ext_iff,
    Quasigroup.leftMulPerm_apply, Quasigroup.rightMulPerm_apply]

theorem hasCommutingSquares_iff_mem_commutant :
    HasCommutingSquares Q ↔ ∀ x : Q, x * x ∈ commutant Q := Iff.rfl

theorem center_eq_commutant_inter_leftMidNucleus :
    Loop.center Q = commutant Q ∩ leftMidNucleus Q := by
  ext a
  simp only [Loop.mem_center_iff, Loop.mem_nucleus_iff, Set.mem_inter_iff,
    mem_commutant_iff, mem_leftMidNucleus_iff]
  refine ⟨fun ⟨⟨hl, hm, _⟩, hc⟩ ↦ ⟨hc, hl, hm⟩, fun ⟨hc, hl, hm⟩ ↦ ⟨⟨hl, hm, fun x y ↦ ?_⟩, hc⟩⟩
  calc (x * y) * a = a * (x * y) := (hc (x * y)).symm
    _ = (a * x) * y := (hl x y).symm
    _ = (x * a) * y := by rw [hc x]
    _ = x * (a * y) := hm x y
    _ = x * (y * a) := by rw [hc y]

theorem center_eq_commutant_inter_leftRightNucleus :
    Loop.center Q = commutant Q ∩ leftRightNucleus Q := by
  ext a
  simp only [Loop.mem_center_iff, Loop.mem_nucleus_iff, Set.mem_inter_iff,
    mem_commutant_iff, mem_leftRightNucleus_iff]
  refine ⟨fun ⟨⟨hl, _, hr⟩, hc⟩ ↦ ⟨hc, hl, hr⟩, fun ⟨hc, hl, hr⟩ ↦ ⟨⟨hl, fun x y ↦ ?_, hr⟩, hc⟩⟩
  calc (x * a) * y = (a * x) * y := by rw [hc x]
    _ = a * (x * y) := hl x y
    _ = (x * y) * a := hc (x * y)
    _ = x * (y * a) := hr x y
    _ = x * (a * y) := by rw [hc y]

theorem center_eq_commutant_inter_rightMidNucleus :
    Loop.center Q = commutant Q ∩ rightMidNucleus Q := by
  ext a
  simp only [Loop.mem_center_iff, Loop.mem_nucleus_iff, Set.mem_inter_iff,
    mem_commutant_iff, mem_rightMidNucleus_iff]
  refine ⟨fun ⟨⟨_, hm, hr⟩, hc⟩ ↦ ⟨hc, hr, hm⟩, fun ⟨hc, hr, hm⟩ ↦ ⟨⟨fun x y ↦ ?_, hm, hr⟩, hc⟩⟩
  calc (a * x) * y = (x * a) * y := by rw [hc x]
    _ = x * (a * y) := hm x y
    _ = x * (y * a) := by rw [hc y]
    _ = (x * y) * a := (hr x y).symm
    _ = a * (x * y) := (hc (x * y)).symm

/-- The center `Loop.center Q` is precisely the fixed-point set of `Loop.innerMappingGroup Q`. -/
theorem center_eq_fixedPoints_innerMappingGroup :
    Loop.center Q = {a : Q | ∀ φ ∈ Loop.innerMappingGroup Q, φ a = a} := by
  ext a
  refine ⟨fun ha φ hφ ↦ Loop.apply_eq_self_of_mem_center hφ ha, fun h ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at h
  rw [Loop.mem_center_iff, Loop.mem_nucleus_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (Loop.rightInnerPerm_eq_iff.mp
      (h _ (Loop.rightInnerPerm_mem_innerMappingGroup x y))).symm
  · intro x y
    exact (Loop.midInnerPerm_eq_iff.mp
      (h _ (Loop.midInnerPerm_mem_innerMappingGroup x y))).symm
  · intro x y
    exact Loop.leftInnerPerm_eq_iff.mp
      (h _ (Loop.leftInnerPerm_mem_innerMappingGroup x y))
  · intro x
    exact (Loop.conjInnerPerm_eq_iff.mp
      (h _ (Loop.conjInnerPerm_mem_innerMappingGroup x))).symm

theorem mem_leftNucleus_iff_leftMulPerm {a : Q} :
    a ∈ Loop.leftNucleus Q ↔
      ∀ x : Q, Quasigroup.leftMulPerm a * Quasigroup.leftMulPerm x =
        Quasigroup.leftMulPerm (a * x) := by
  simp only [Loop.mem_leftNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.leftMulPerm_apply]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

theorem mem_leftNucleus_iff_comm_rightMulPerm {a : Q} :
    a ∈ Loop.leftNucleus Q ↔
      ∀ y : Q, Quasigroup.leftMulPerm a * Quasigroup.rightMulPerm y =
        Quasigroup.rightMulPerm y * Quasigroup.leftMulPerm a := by
  simp only [Loop.mem_leftNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.leftMulPerm_apply, Quasigroup.rightMulPerm_apply]
  exact ⟨fun h y x ↦ (h x y).symm, fun h x y ↦ (h y x).symm⟩

theorem mem_midNucleus_iff_leftMulPerm {a : Q} :
    a ∈ Loop.midNucleus Q ↔
      ∀ x : Q, Quasigroup.leftMulPerm x * Quasigroup.leftMulPerm a =
        Quasigroup.leftMulPerm (x * a) := by
  simp only [Loop.mem_midNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.leftMulPerm_apply]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

theorem mem_midNucleus_iff_rightMulPerm {a : Q} :
    a ∈ Loop.midNucleus Q ↔
      ∀ y : Q, Quasigroup.rightMulPerm y * Quasigroup.rightMulPerm a =
        Quasigroup.rightMulPerm (a * y) := by
  simp only [Loop.mem_midNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.rightMulPerm_apply]
  exact ⟨fun h y x ↦ h x y, fun h x y ↦ h y x⟩

theorem mem_rightNucleus_iff_rightMulPerm {a : Q} :
    a ∈ Loop.rightNucleus Q ↔
      ∀ y : Q, Quasigroup.rightMulPerm a * Quasigroup.rightMulPerm y =
        Quasigroup.rightMulPerm (y * a) := by
  simp only [Loop.mem_rightNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.rightMulPerm_apply]
  exact ⟨fun h y x ↦ h x y, fun h x y ↦ h y x⟩

theorem mem_rightNucleus_iff_comm_leftMulPerm {a : Q} :
    a ∈ Loop.rightNucleus Q ↔
      ∀ x : Q, Quasigroup.leftMulPerm x * Quasigroup.rightMulPerm a =
        Quasigroup.rightMulPerm a * Quasigroup.leftMulPerm x := by
  simp only [Loop.mem_rightNucleus_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    Quasigroup.leftMulPerm_apply, Quasigroup.rightMulPerm_apply]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

@[simp] theorem mem_leftSection_iff {S : Set Q} {φ : Equiv.Perm Q} :
    φ ∈ leftSection Q S ↔ ∃ x ∈ S, Quasigroup.leftMulPerm x = φ := Iff.rfl
@[simp] theorem mem_rightSection_iff {S : Set Q} {φ : Equiv.Perm Q} :
    φ ∈ rightSection Q S ↔ ∃ x ∈ S, Quasigroup.rightMulPerm x = φ := Iff.rfl
theorem relLeftMulGroup_univ : relLeftMulGroup Q Set.univ = leftMulGroup Q := by
  simp only [relLeftMulGroup, leftMulGroup, leftSection, Set.image_univ]
theorem relRightMulGroup_univ : relRightMulGroup Q Set.univ = rightMulGroup Q := by
  simp only [relRightMulGroup, rightMulGroup, rightSection, Set.image_univ]
theorem relMulGroup_univ : relMulGroup Q Set.univ = Loop.mulGroup Q := by
  simp only [relMulGroup, Loop.mulGroup_def, leftSection, rightSection, Set.image_univ]
theorem leftMulGroup_le_mulGroup : leftMulGroup Q ≤ Loop.mulGroup Q :=
  Subgroup.closure_mono Set.subset_union_left
theorem rightMulGroup_le_mulGroup : rightMulGroup Q ≤ Loop.mulGroup Q :=
  Subgroup.closure_mono Set.subset_union_right
theorem leftInnerGroup_le_innerMappingGroup : leftInnerGroup Q ≤ Loop.innerMappingGroup Q :=
  fun _ hφ ↦ ⟨leftMulGroup_le_mulGroup hφ.1, hφ.2⟩
theorem rightInnerGroup_le_innerMappingGroup : rightInnerGroup Q ≤ Loop.innerMappingGroup Q :=
  fun _ hφ ↦ ⟨rightMulGroup_le_mulGroup hφ.1, hφ.2⟩

private theorem leftMulPerm_one : Quasigroup.leftMulPerm (1 : Q) = 1 := by
  ext y; simp only [Quasigroup.leftMulPerm_apply, one_mul, Equiv.Perm.one_apply]
private theorem rightMulPerm_one : Quasigroup.rightMulPerm (1 : Q) = 1 := by
  ext y; simp only [Quasigroup.rightMulPerm_apply, mul_one, Equiv.Perm.one_apply]

/-- When a subloop `S` lies in `leftNucleus Q` or `midNucleus Q`, the relative left multiplication
group `relLeftMulGroup Q S` equals `leftSection Q S`. -/
theorem relLeftMulGroup_eq_leftSection {S : Set Q} (hS : Loop.IsSubloop S)
    (hN : S ⊆ Loop.leftNucleus Q ∨ S ⊆ Loop.midNucleus Q) :
    (relLeftMulGroup Q S : Set (Equiv.Perm Q)) = leftSection Q S := by
  apply Set.Subset.antisymm _ Subgroup.subset_closure
  intro φ hφ
  refine Subgroup.closure_induction (fun _ hx ↦ hx) ⟨1, hS.one_mem, leftMulPerm_one⟩ ?_ ?_ hφ
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, hS.mul_mem ha hb, ?_⟩
    rcases hN with hL | hM
    · exact (mem_leftNucleus_iff_leftMulPerm.mp (hL ha) b).symm
    · exact (mem_midNucleus_iff_leftMulPerm.mp (hM hb) a).symm
  · rintro _ _ ⟨a, ha, rfl⟩
    rcases hN with hL | hM
    · refine ⟨Loop.rightInv a, hS.ldiv_mem ha hS.one_mem, ?_⟩
      exact (inv_eq_of_mul_eq_one_right <| by
        rw [mem_leftNucleus_iff_leftMulPerm.mp (hL ha), Loop.mul_rightInv, leftMulPerm_one]).symm
    · refine ⟨Loop.leftInv a, hS.rdiv_mem hS.one_mem ha, ?_⟩
      exact (inv_eq_of_mul_eq_one_left <| by
        rw [mem_midNucleus_iff_leftMulPerm.mp (hM ha), Loop.leftInv_mul, leftMulPerm_one]).symm

/-- When a subloop `S` lies in `midNucleus Q` or `rightNucleus Q`, the relative right multiplication
group `relRightMulGroup Q S` equals `rightSection Q S`. -/
theorem relRightMulGroup_eq_rightSection {S : Set Q} (hS : Loop.IsSubloop S)
    (hN : S ⊆ Loop.midNucleus Q ∨ S ⊆ Loop.rightNucleus Q) :
    (relRightMulGroup Q S : Set (Equiv.Perm Q)) = rightSection Q S := by
  apply Set.Subset.antisymm _ Subgroup.subset_closure
  intro φ hφ
  refine Subgroup.closure_induction (fun _ hx ↦ hx) ⟨1, hS.one_mem, rightMulPerm_one⟩ ?_ ?_ hφ
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨b * a, hS.mul_mem hb ha, ?_⟩
    rcases hN with hM | hR
    · exact (mem_midNucleus_iff_rightMulPerm.mp (hM hb) a).symm
    · exact (mem_rightNucleus_iff_rightMulPerm.mp (hR ha) b).symm
  · rintro _ _ ⟨a, ha, rfl⟩
    rcases hN with hM | hR
    · refine ⟨Loop.rightInv a, hS.ldiv_mem ha hS.one_mem, ?_⟩
      exact (inv_eq_of_mul_eq_one_left <| by
        rw [mem_midNucleus_iff_rightMulPerm.mp (hM ha), Loop.mul_rightInv, rightMulPerm_one]).symm
    · refine ⟨Loop.leftInv a, hS.rdiv_mem hS.one_mem ha, ?_⟩
      exact (inv_eq_of_mul_eq_one_right <| by
        rw [mem_rightNucleus_iff_rightMulPerm.mp (hR ha), Loop.leftInv_mul, rightMulPerm_one]).symm

/-- If `H` is a subgroup of `Equiv.Perm Q` normalized by `Loop.mulGroup Q`, then the orbit of `1`
under `H` is a normal subloop of `Q`. -/
theorem isNormalSubloop_orbit_one {H : Subgroup (Equiv.Perm Q)}
    (hnorm : ∀ φ ∈ Loop.mulGroup Q, ∀ ψ ∈ H, φ * ψ * φ⁻¹ ∈ H) :
    Loop.IsNormalSubloop {x : Q | ∃ ψ ∈ H, ψ 1 = x} := by
  refine ⟨⟨⟨1, one_mem H, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · rintro x y ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
    refine ⟨(Quasigroup.leftMulPerm (ψ₁ 1) * ψ₂ * (Quasigroup.leftMulPerm (ψ₁ 1))⁻¹) * ψ₁,
      H.mul_mem (hnorm _ (Loop.leftMulPerm_mem_mulGroup _) _ hψ₂) hψ₁, ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Quasigroup.leftMulPerm_apply,
      Quasigroup.leftMulPerm_symm_apply, Loop.ldiv_self]
  · rintro x y ⟨ψ₁, hψ₁, hx⟩ ⟨ψ₂, hψ₂, hy⟩
    refine ⟨(Quasigroup.leftMulPerm x)⁻¹ * (ψ₂ * ψ₁⁻¹) * Quasigroup.leftMulPerm x, ?_, ?_⟩
    · simpa only [inv_inv] using hnorm (Quasigroup.leftMulPerm x)⁻¹
        (inv_mem (Loop.leftMulPerm_mem_mulGroup x)) (ψ₂ * ψ₁⁻¹) (H.mul_mem hψ₂ (inv_mem hψ₁))
    · have hψ₁_inv : ψ₁.symm x = 1 := by rw [← hx]; exact ψ₁.symm_apply_apply 1
      simp only [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, mul_one,
        Equiv.Perm.inv_def, hψ₁_inv, hy, Quasigroup.leftMulPerm_symm_apply]
  · rintro x y ⟨ψ₁, hψ₁, hx⟩ ⟨ψ₂, hψ₂, hy⟩
    refine ⟨(Quasigroup.rightMulPerm y)⁻¹ * (ψ₁ * ψ₂⁻¹) * Quasigroup.rightMulPerm y, ?_, ?_⟩
    · simpa only [inv_inv] using hnorm (Quasigroup.rightMulPerm y)⁻¹
        (inv_mem (Loop.rightMulPerm_mem_mulGroup y)) (ψ₁ * ψ₂⁻¹) (H.mul_mem hψ₁ (inv_mem hψ₂))
    · have hψ₂_inv : ψ₂.symm y = 1 := by rw [← hy]; exact ψ₂.symm_apply_apply 1
      simp only [Equiv.Perm.mul_apply, Quasigroup.rightMulPerm_apply, one_mul,
        Equiv.Perm.inv_def, hψ₂_inv, hx, Quasigroup.rightMulPerm_symm_apply]
  · rintro φ hφ x ⟨ψ, hψ, rfl⟩
    refine ⟨φ * ψ * φ⁻¹, hnorm φ (Loop.innerMappingGroup_le_mulGroup hφ) ψ hψ, ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rw [show φ.symm 1 = 1 from φ.injective (by rw [Equiv.apply_symm_apply, hφ.2])]

end NucleiAndSectionsLemmas

/-! ### Autotopisms and Identity-Component Characterizations -/

/-- A triple `(α, β, γ)` of permutations of `Q` is an autotopism if `α x * β y = γ (x * y)` for
all `x, y : Q`. -/
def IsAutotopism {Q : Type*} [Loop Q] (α β γ : Equiv.Perm Q) : Prop :=
  ∀ x y : Q, α x * β y = γ (x * y)

/-- `IsAutotopism α β γ` coincides with `Loop.IsIsotopism α β γ` on `Q`. -/
theorem isAutotopism_iff_isIsotopism {Q : Type*} [Loop Q] {α β γ : Equiv.Perm Q} :
    IsAutotopism α β γ ↔ Loop.IsIsotopism α β γ := by
  rw [Loop.isIsotopism_iff]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

/-- The group `Autotopism Q` of autotopisms `(α, β, γ)` of a loop `Q`. -/
@[ext]
structure Autotopism (Q : Type*) [Loop Q] where
  /-- First component permutation `α`. -/
  fst : Equiv.Perm Q
  /-- Second component permutation `β`. -/
  snd : Equiv.Perm Q
  /-- Third component permutation `γ`. -/
  trd : Equiv.Perm Q
  /-- Autotopism law `α x * β y = γ (x * y)`. -/
  isAutotopism' : IsAutotopism fst snd trd

section Autotopism
variable {Q : Type*} [Loop Q]

theorem Autotopism.isAutotopism (t : Autotopism Q) : IsAutotopism t.fst t.snd t.trd :=
  t.isAutotopism'

instance Autotopism.instGroup : Group (Autotopism Q) where
  one := ⟨1, 1, 1, fun _ _ ↦ rfl⟩
  mul s t := ⟨s.fst * t.fst, s.snd * t.snd, s.trd * t.trd, fun x y ↦ by
    simp only [Equiv.Perm.mul_apply]; rw [s.isAutotopism', t.isAutotopism']⟩
  inv t := ⟨t.fst⁻¹, t.snd⁻¹, t.trd⁻¹, fun x y ↦ t.trd.injective <| by
    have h := t.isAutotopism' (t.fst⁻¹ x) (t.snd⁻¹ y)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm⟩
  mul_assoc a b c := Autotopism.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul a := Autotopism.ext (one_mul _) (one_mul _) (one_mul _)
  mul_one a := Autotopism.ext (mul_one _) (mul_one _) (mul_one _)
  inv_mul_cancel a := Autotopism.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _)

@[simp, grind =] theorem Autotopism.fst_one : (1 : Autotopism Q).fst = 1 := rfl
@[simp, grind =] theorem Autotopism.snd_one : (1 : Autotopism Q).snd = 1 := rfl
@[simp, grind =] theorem Autotopism.trd_one : (1 : Autotopism Q).trd = 1 := rfl
@[simp, grind =] theorem Autotopism.fst_mul (s t : Autotopism Q) :
    (s * t).fst = s.fst * t.fst := rfl
@[simp, grind =] theorem Autotopism.snd_mul (s t : Autotopism Q) :
    (s * t).snd = s.snd * t.snd := rfl
@[simp, grind =] theorem Autotopism.trd_mul (s t : Autotopism Q) :
    (s * t).trd = s.trd * t.trd := rfl
@[simp, grind =] theorem Autotopism.fst_inv (t : Autotopism Q) : t⁻¹.fst = t.fst⁻¹ := rfl
@[simp, grind =] theorem Autotopism.snd_inv (t : Autotopism Q) : t⁻¹.snd = t.snd⁻¹ := rfl
@[simp, grind =] theorem Autotopism.trd_inv (t : Autotopism Q) : t⁻¹.trd = t.trd⁻¹ := rfl

/-- Characterization of autotopisms of the form `(α, 1, γ)`. -/
theorem autotopism_id_snd {α γ : Equiv.Perm Q} (h : IsAutotopism α 1 γ) :
    α = Quasigroup.leftMulPerm (α 1) ∧ γ = Quasigroup.leftMulPerm (α 1) ∧
      α 1 ∈ Loop.leftNucleus Q := by
  have hαγ : α = γ := Equiv.ext fun x ↦ by simpa only [Equiv.Perm.one_apply, mul_one] using h x 1
  have hγL : γ = Quasigroup.leftMulPerm (α 1) := Equiv.ext fun y ↦ by
    simpa only [Equiv.Perm.one_apply, one_mul, Quasigroup.leftMulPerm_apply] using (h 1 y).symm
  have hαL : α = Quasigroup.leftMulPerm (α 1) := hαγ.trans hγL
  have hα_app : ∀ x : Q, α x = α 1 * x := fun x ↦ DFunLike.congr_fun hαL x
  have hγ_app : ∀ x : Q, γ x = α 1 * x := fun x ↦ DFunLike.congr_fun hγL x
  refine ⟨hαL, hγL, fun x y ↦ ?_⟩
  have h' := h x y
  rw [Equiv.Perm.one_apply, hα_app x, hγ_app (x * y)] at h'
  exact h'

/-- Characterization of autotopisms of the form `(α, β, 1)`. -/
theorem autotopism_id_trd {α β : Equiv.Perm Q} (h : IsAutotopism α β 1) :
    α = (Quasigroup.rightMulPerm (β 1))⁻¹ ∧
      β = (Quasigroup.leftMulPerm (Loop.rightInv (β 1)))⁻¹ ∧ β 1 ∈ Loop.midNucleus Q := by
  set a := β 1
  have hα : α = (Quasigroup.rightMulPerm a)⁻¹ := Equiv.ext fun x ↦ by
    apply (Quasigroup.rightMulPerm a).injective
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Quasigroup.rightMulPerm_apply,
      Equiv.Perm.one_apply, mul_one] using h x 1
  have hα1 : α 1 = Loop.leftInv a := by
    apply Quasigroup.mul_right_cancel (x := a); rw [Loop.leftInv_mul]
    simpa only [Equiv.Perm.one_apply, mul_one] using h 1 1
  have hβ_left : β = (Quasigroup.leftMulPerm (Loop.leftInv a))⁻¹ := Equiv.ext fun y ↦ by
    apply (Quasigroup.leftMulPerm (Loop.leftInv a)).injective
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Quasigroup.leftMulPerm_apply,
      ← hα1, Equiv.Perm.one_apply, one_mul] using h 1 y
  have h_mid_step : ∀ u v : Q,
      Quasigroup.rdiv u a * Quasigroup.ldiv (Loop.leftInv a) v = u * v := fun u v ↦ by
    simpa only [hα, hβ_left, Equiv.Perm.inv_def, Quasigroup.rightMulPerm_symm_apply,
      Quasigroup.leftMulPerm_symm_apply, Equiv.Perm.one_apply] using h u v
  have h_inv_eq : Loop.leftInv a = Loop.rightInv a := by
    refine (Loop.rightInv_eq_iff.mpr ?_).symm
    have h1 := h_mid_step (1 * a) (Loop.leftInv a * 1)
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_mul_cancel] at h1
    simp only [one_mul, mul_one] at h1
    exact h1.symm
  have hβ : β = (Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ := h_inv_eq ▸ hβ_left
  refine ⟨hα, hβ, fun u y ↦ ?_⟩
  have hl : Loop.leftInv a * (a * y) = y := by
    apply Quasigroup.mul_left_cancel (x := a)
    have h1 := h_mid_step (1 * a) (Loop.leftInv a * (a * y))
    rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_mul_cancel] at h1
    simp only [one_mul] at h1
    exact h1.symm
  have h2 := h_mid_step (u * a) y
  rw [Quasigroup.mul_rdiv_cancel, Quasigroup.ldiv_eq_iff.mpr hl] at h2
  exact h2.symm

/-- Characterization of autotopisms of the form `(1, β, γ)`. -/
theorem autotopism_id_fst {β γ : Equiv.Perm Q} (h : IsAutotopism 1 β γ) :
    β = Quasigroup.rightMulPerm (γ 1) ∧ γ = Quasigroup.rightMulPerm (γ 1) ∧
      γ 1 ∈ Loop.rightNucleus Q := by
  have hβγ : β = γ := Equiv.ext fun y ↦ by simpa only [Equiv.Perm.one_apply, one_mul] using h 1 y
  have hγR : γ = Quasigroup.rightMulPerm (γ 1) := Equiv.ext fun x ↦ by
    have h1 : γ 1 = β 1 := DFunLike.congr_fun hβγ.symm 1
    simpa only [Equiv.Perm.one_apply, mul_one, Quasigroup.rightMulPerm_apply, h1] using (h x 1).symm
  have hβR : β = Quasigroup.rightMulPerm (γ 1) := hβγ.trans hγR
  have hβ_app : ∀ y : Q, β y = y * γ 1 := fun y ↦ DFunLike.congr_fun hβR y
  have hγ_app : ∀ z : Q, γ z = z * γ 1 := fun z ↦ DFunLike.congr_fun hγR z
  refine ⟨hβR, hγR, fun x y ↦ ?_⟩
  have h' := h x y
  rw [Equiv.Perm.one_apply, hβ_app y, hγ_app (x * y)] at h'
  exact h'.symm

/-- Membership in `leftNucleus Q` via autotopisms `(L_a, 1, L_a)`. -/
theorem mem_leftNucleus_iff_isAutotopism {a : Q} :
    a ∈ Loop.leftNucleus Q ↔
      IsAutotopism (Quasigroup.leftMulPerm a) 1 (Quasigroup.leftMulPerm a) := by
  constructor
  · intro ha x y; simp only [Quasigroup.leftMulPerm_apply, Equiv.Perm.one_apply, (ha x y).symm]
  · intro h
    simpa only [Quasigroup.leftMulPerm_apply, mul_one] using (autotopism_id_snd h).2.2

/-- Membership in `midNucleus Q` via autotopisms `(R_a⁻¹, L_{a^r}⁻¹, 1)`. -/
theorem mem_midNucleus_iff_isAutotopism {a : Q} :
    a ∈ Loop.midNucleus Q ↔
      IsAutotopism (Quasigroup.rightMulPerm a)⁻¹
        (Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ 1 := by
  constructor
  · intro ha x y
    have hinv_eq : Loop.leftInv a = Loop.rightInv a := by
      have h1 := ha (Loop.leftInv a) (Loop.rightInv a)
      rw [Loop.leftInv_mul, Loop.mul_rightInv, one_mul, mul_one] at h1
      exact h1.symm
    have hrinv_mem : Loop.rightInv a ∈ Loop.midNucleus Q :=
      Loop.isSubloop_midNucleus.ldiv_mem ha Loop.one_mem_midNucleus
    have hrdiv : Quasigroup.rdiv x a = x * Loop.rightInv a := by
      have h1 := ha (Quasigroup.rdiv x a) (Loop.rightInv a)
      rw [Quasigroup.rdiv_mul_cancel, Loop.mul_rightInv, mul_one] at h1; exact h1.symm
    have hldiv : Quasigroup.ldiv (Loop.rightInv a) y = a * y := by
      apply Quasigroup.mul_left_cancel (x := Loop.rightInv a)
      rw [Quasigroup.mul_ldiv_cancel, ← hinv_eq]
      have h1 := Loop.isSubloop_midNucleus.rdiv_mem Loop.one_mem_midNucleus ha
      change Loop.leftInv a ∈ Loop.midNucleus Q at h1
      apply Quasigroup.mul_left_cancel (x := a)
      rw [← h1 a (a * y), hinv_eq, Loop.mul_rightInv, one_mul]
    simp only [Equiv.Perm.inv_def, Quasigroup.rightMulPerm_symm_apply,
      Quasigroup.leftMulPerm_symm_apply, Equiv.Perm.one_apply, hrdiv, hldiv]
    rw [← ha (x * Loop.rightInv a) y, hrinv_mem x a, ← hinv_eq, Loop.leftInv_mul, mul_one]
  · intro h
    obtain ⟨hα, _, hmem⟩ := autotopism_id_trd h
    set c := (Quasigroup.leftMulPerm (Loop.rightInv a))⁻¹ 1
    have hR : Quasigroup.rightMulPerm a = Quasigroup.rightMulPerm c := inv_inj.mp hα
    have hac : a = c := by
      simpa only [Quasigroup.rightMulPerm_apply, one_mul] using DFunLike.congr_fun hR 1
    exact hac ▸ hmem

/-- Membership in `rightNucleus Q` via autotopisms `(1, R_a, R_a)`. -/
theorem mem_rightNucleus_iff_isAutotopism {a : Q} :
    a ∈ Loop.rightNucleus Q ↔
      IsAutotopism 1 (Quasigroup.rightMulPerm a) (Quasigroup.rightMulPerm a) := by
  constructor
  · intro ha x y; simp only [Equiv.Perm.one_apply, Quasigroup.rightMulPerm_apply, (ha x y).symm]
  · intro h
    simpa only [Quasigroup.rightMulPerm_apply, one_mul] using (autotopism_id_fst h).2.2

end Autotopism

/-! ### Inverse Properties, 5-Element Witness, and Nucleus Equalities -/

section InverseProps
variable (Q : Type*) [Loop Q]

/-- Automorphic inverse property (AIP): `(x * y)^r = x^r * y^r` for all `x, y : Q`. -/
def HasAIP : Prop := ∀ x y : Q, Loop.rightInv (x * y) = Loop.rightInv x * Loop.rightInv y

end InverseProps

section InversePropLemmas
variable {Q : Type*} [Loop Q]

theorem hasLeftInverseProperty_iff_leftMulPerm_inv :
    Loop.HasLeftInverseProperty Q ↔
      ∀ x : Q, (Quasigroup.leftMulPerm x)⁻¹ = Quasigroup.leftMulPerm (Loop.leftInv x) := by
  constructor
  · intro h x; ext y
    apply Quasigroup.mul_left_cancel (x := x)
    simp only [Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply, Quasigroup.mul_ldiv_cancel,
      Quasigroup.leftMulPerm_apply]
    have h2 := h.hasTwoSidedInverses
    have hinv := h (Loop.leftInv x) y
    rw [h2.leftInv_leftInv] at hinv
    exact hinv.symm
  · intro h x y
    have h1 := DFunLike.congr_fun (h x) (x * y)
    simpa only [Equiv.Perm.inv_def, Quasigroup.leftMulPerm_symm_apply, Quasigroup.ldiv_mul_cancel,
      Quasigroup.leftMulPerm_apply] using h1.symm

theorem hasRightInverseProperty_iff_rightMulPerm_inv :
    Loop.HasRightInverseProperty Q ↔
      ∀ y : Q, (Quasigroup.rightMulPerm y)⁻¹ = Quasigroup.rightMulPerm (Loop.rightInv y) := by
  constructor
  · intro h y; ext x
    apply Quasigroup.mul_right_cancel (x := y)
    simp only [Equiv.Perm.inv_def, Quasigroup.rightMulPerm_symm_apply, Quasigroup.rdiv_mul_cancel,
      Quasigroup.rightMulPerm_apply]
    have h2 := h.hasTwoSidedInverses
    have hinv := h (Loop.rightInv y) x
    have hy : Loop.rightInv (Loop.rightInv y) = y := by rw [← h2 y, Loop.rightInv_leftInv]
    rw [hy] at hinv
    exact hinv.symm
  · intro h y x
    have h1 := DFunLike.congr_fun (h y) (x * y)
    simpa only [Equiv.Perm.inv_def, Quasigroup.rightMulPerm_symm_apply, Quasigroup.mul_rdiv_cancel,
      Quasigroup.rightMulPerm_apply] using h1.symm

theorem hasAAIP_iff_rightInv :
    Loop.HasAAIP Q ↔ ∀ x y : Q, Loop.rightInv (x * y) = Loop.rightInv y * Loop.rightInv x := by
  constructor
  · intro h x y
    have h2 : ∀ z : Q, Loop.leftInv z = Loop.rightInv z := h.hasTwoSidedInverses
    simp only [← h2]; exact Loop.hasAAIP_iff.mp h x y
  · intro h
    have h2 : ∀ z : Q, Loop.leftInv z = Loop.rightInv z := fun x ↦ Loop.leftInv_eq_iff.mpr <| by
      calc Loop.rightInv x * x
          = Loop.rightInv x * Loop.rightInv (Loop.leftInv x) := by rw [Loop.rightInv_leftInv]
        _ = Loop.rightInv (Loop.leftInv x * x) := (h (Loop.leftInv x) x).symm
        _ = 1 := by rw [Loop.leftInv_mul, Loop.rightInv_one]
    exact Loop.hasAAIP_iff.mpr fun x y ↦ by simp only [h2]; exact h x y

theorem hasAIP_iff_leftInv :
    HasAIP Q ↔ ∀ x y : Q, Loop.leftInv (x * y) = Loop.leftInv x * Loop.leftInv y := by
  constructor
  · intro h x y
    have hr : Loop.rightInv (Loop.leftInv x * Loop.leftInv y) = x * y := by
      rw [h, Loop.rightInv_leftInv, Loop.rightInv_leftInv]
    exact (congrArg Loop.leftInv hr).symm.trans (Loop.leftInv_rightInv _)
  · intro h x y
    have hl : Loop.leftInv (Loop.rightInv x * Loop.rightInv y) = x * y := by
      rw [h, Loop.leftInv_rightInv, Loop.leftInv_rightInv]
    exact (congrArg Loop.rightInv hl).symm.trans (Loop.rightInv_leftInv _)

private lemma hasAAIP_of_hasLIP_hasRIP (hlip : Loop.HasLeftInverseProperty Q)
    (hrip : Loop.HasRightInverseProperty Q) : Loop.HasAAIP Q :=
  Loop.hasAAIP_iff.mpr (Loop.HasInverseProperty.leftInv_mul_rev ⟨hlip, hrip⟩)

theorem hasAIP_mulOpposite_iff : HasAIP (MulOpposite Q) ↔ HasAIP Q := by
  simp only [HasAIP]
  constructor
  · intro h x y
    exact (hasAIP_iff_leftInv.mpr fun u v ↦ by
      have h1 := congrArg MulOpposite.unop (h (MulOpposite.op v) (MulOpposite.op u))
      rw [← MulOpposite.op_mul, MulOpposite.rightInv_op, MulOpposite.rightInv_op,
        MulOpposite.rightInv_op, ← MulOpposite.op_mul, MulOpposite.unop_op,
        MulOpposite.unop_op] at h1
      exact h1) x y
  · intro h x y
    have hx : x = MulOpposite.op x.unop := (MulOpposite.op_unop x).symm
    have hy : y = MulOpposite.op y.unop := (MulOpposite.op_unop y).symm
    rw [hx, hy, ← MulOpposite.op_mul, MulOpposite.rightInv_op, MulOpposite.rightInv_op,
      MulOpposite.rightInv_op, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (hasAIP_iff_leftInv.mp h y.unop x.unop)

/-! #### 5-Element AIP Loop Without Two-Sided Inverses -/

/-- A 5-element loop with the automorphic inverse property (AIP) in which `1^ℓ = 2 ≠ 3 = 1^r`,
witnessing that AIP does not imply two-sided inverses. -/
@[ext]
structure Ex2AIP5 where
  /-- Underlying index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

namespace Ex2AIP5

/-- Multiplication table on `Fin 5` for `Ex2AIP5`. -/
def mulVal (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, _ => y | _, 0 => x
  | 1, 1 => 4 | 1, 2 => 3 | 1, 3 => 0 | 1, 4 => 2
  | 2, 1 => 0 | 2, 2 => 4 | 2, 3 => 1 | 2, 4 => 3
  | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 4 | 3, 4 => 1
  | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 0
  | _, _ => 0

/-- Left division table on `Fin 5` for `Ex2AIP5`. -/
def ldivVal (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, _ => y
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 2
  | 3, 0 => 2 | 3, 1 => 4 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 3
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 1 | 4, 4 => 0
  | _, _ => 0

/-- Right division table on `Fin 5` for `Ex2AIP5`. -/
def rdivVal (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | _, 0 => x
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 0, 4 => 4
  | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 3
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 1
  | 3, 1 => 4 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 2
  | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 0
  | _, _ => 0

private theorem zero_mulVal : ∀ x : Fin 5, mulVal 0 x = x := by decide
private theorem mulVal_zero : ∀ x : Fin 5, mulVal x 0 = x := by decide
private theorem mulVal_ldivVal : ∀ x y : Fin 5, mulVal x (ldivVal x y) = y := by decide
private theorem ldivVal_mulVal : ∀ x y : Fin 5, ldivVal x (mulVal x y) = y := by decide
private theorem rdivVal_mulVal : ∀ x y : Fin 5, mulVal (rdivVal x y) y = x := by decide
private theorem mulVal_rdivVal : ∀ x y : Fin 5, rdivVal (mulVal x y) y = x := by decide

/-- Loop structure on `Ex2AIP5`. -/
instance instLoop : Loop Ex2AIP5 where
  one := ⟨0⟩
  mul x y := ⟨mulVal x.val y.val⟩
  ldiv x y := ⟨ldivVal x.val y.val⟩
  rdiv x y := ⟨rdivVal x.val y.val⟩
  one_mul x := Ex2AIP5.ext (by exact zero_mulVal x.val)
  mul_one x := Ex2AIP5.ext (by exact mulVal_zero x.val)
  mul_ldiv_cancel x y := Ex2AIP5.ext (by exact mulVal_ldivVal x.val y.val)
  ldiv_mul_cancel x y := Ex2AIP5.ext (by exact ldivVal_mulVal x.val y.val)
  rdiv_mul_cancel x y := Ex2AIP5.ext (by exact rdivVal_mulVal x.val y.val)
  mul_rdiv_cancel x y := Ex2AIP5.ext (by exact mulVal_rdivVal x.val y.val)

instance instNontrivial : Nontrivial Ex2AIP5 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

private theorem mulVal_rightInv :
    ∀ x y : Fin 5, ldivVal (mulVal x y) 0 = mulVal (ldivVal x 0) (ldivVal y 0) := by decide

/-- `Ex2AIP5` satisfies the automorphic inverse property (AIP). -/
theorem hasAIP : HasAIP Ex2AIP5 := fun x y ↦ Ex2AIP5.ext (mulVal_rightInv x.val y.val)

/-- In `Ex2AIP5`, the left inverse `1^ℓ = 2` differs from the right inverse `1^r = 3`. -/
theorem leftInv_one_ne_rightInv_one :
    Loop.leftInv (⟨1⟩ : Ex2AIP5) ≠ Loop.rightInv (⟨1⟩ : Ex2AIP5) := by
  intro h; have hv := congrArg Ex2AIP5.val h; revert hv; decide

/-- `Ex2AIP5` does not have two-sided inverses. -/
theorem not_hasTwoSidedInverses : ¬ Loop.HasTwoSidedInverses Ex2AIP5 :=
  fun h ↦ leftInv_one_ne_rightInv_one (h ⟨1⟩)

/-- `Ex2AIP5` does not satisfy AAIP. -/
theorem not_hasAAIP : ¬ Loop.HasAAIP Ex2AIP5 :=
  fun h ↦ not_hasTwoSidedInverses h.hasTwoSidedInverses

end Ex2AIP5

/-! #### Separation Counterexamples for the Right-Inverse Order Identity -/

/-- The symmetric group `Equiv.Perm (Fin 3)` (equipped with `Group.toLoop`) satisfies AAIP. -/
theorem permFin3_hasAAIP : Loop.HasAAIP (Equiv.Perm (Fin 3)) :=
  Loop.hasAAIP_iff.mpr fun x y ↦ by simp only [Loop.group_leftInv, mul_inv_rev]

/-- `Equiv.Perm (Fin 3)` does not satisfy `(x * y)^r = x^r * y^r`, separating AAIP from the
order-preserving right-inverse identity `(x * y)^r = x^r * y^r`. -/
theorem permFin3_not_rightInv_mul_same_order :
    ¬ ∀ x y : Equiv.Perm (Fin 3),
      Loop.rightInv (x * y) = Loop.rightInv x * Loop.rightInv y := by
  let f₁ : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2
  let f₂ : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
  let σ₁ : Equiv.Perm (Fin 3) := ⟨f₁, f₁, by decide, by decide⟩
  let σ₂ : Equiv.Perm (Fin 3) := ⟨f₂, f₂, by decide, by decide⟩
  intro h
  have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) (h σ₁ σ₂)
  simp only [Loop.group_rightInv, mul_inv_rev] at h0
  revert h0; decide

/-! #### Nucleus Equalities Under Inverse Properties -/

/-- In any loop with the right inverse property, `rightNucleus Q = midNucleus Q`. -/
theorem rightNucleus_eq_midNucleus_of_hasRIP (h : Loop.HasRightInverseProperty Q) :
    Loop.rightNucleus Q = Loop.midNucleus Q := by
  have h1 := leftNucleus_eq_midNucleus_of_hasLIP (Loop.hasLeftInverseProperty_mulOpposite_iff.mpr h)
  ext a
  rw [← op_mem_leftNucleus_iff, ← op_mem_midNucleus_iff]
  exact Set.ext_iff.mp h1 (MulOpposite.op a)

private theorem mulEquiv_mem_leftNucleus_iff {Q₁ Q₂ : Type*} [Loop Q₁] [Loop Q₂]
    (e : Q₁ ≃* Q₂) {a : Q₁} :
    e a ∈ Loop.leftNucleus Q₂ ↔ a ∈ Loop.leftNucleus Q₁ := by
  simp only [Loop.mem_leftNucleus_iff]
  constructor
  · intro h x y; exact e.injective <| by simpa only [map_mul] using h (e x) (e y)
  · intro h x y
    obtain ⟨x₀, rfl⟩ := e.surjective x
    obtain ⟨y₀, rfl⟩ := e.surjective y
    simp only [← map_mul, h x₀ y₀]

/-- In any loop with the AAIP, `leftNucleus Q = rightNucleus Q`. -/
theorem leftNucleus_eq_rightNucleus_of_hasAAIP (h : Loop.HasAAIP Q) :
    Loop.leftNucleus Q = Loop.rightNucleus Q := by
  have h2 := h.hasTwoSidedInverses
  ext a
  have hl : a ∈ Loop.leftNucleus Q ↔
      MulOpposite.op (Loop.leftInv a) ∈ Loop.leftNucleus (MulOpposite Q) := by
    rw [← h.mulEquivOp_apply]
    exact (mulEquiv_mem_leftNucleus_iff h.mulEquivOp).symm
  rw [hl, op_mem_leftNucleus_iff]
  constructor
  · intro ha
    have hinv := Loop.isSubloop_rightNucleus.rdiv_mem Loop.one_mem_rightNucleus ha
    change Loop.leftInv (Loop.leftInv a) ∈ Loop.rightNucleus Q at hinv
    rwa [h2.leftInv_leftInv] at hinv
  · intro ha
    exact Loop.isSubloop_rightNucleus.rdiv_mem Loop.one_mem_rightNucleus ha

/-- In any loop with the AIP, `midNucleus Q ⊆ commutant Q`. -/
theorem midNucleus_subset_commutant_of_hasAIP (h : HasAIP Q) :
    Loop.midNucleus Q ⊆ commutant Q := by
  intro a ha x
  have hinv_eq : Loop.leftInv a = Loop.rightInv a := by
    have h1 := ha (Loop.leftInv a) (Loop.rightInv a)
    rw [Loop.leftInv_mul, Loop.mul_rightInv, one_mul, mul_one] at h1
    exact h1.symm
  have hrinv_mem : Loop.rightInv a ∈ Loop.midNucleus Q :=
    Loop.isSubloop_midNucleus.ldiv_mem ha Loop.one_mem_midNucleus
  have hprod : (Loop.leftInv x * Loop.rightInv a) * (a * x) = 1 := by
    rw [← ha (Loop.leftInv x * Loop.rightInv a) x, hrinv_mem (Loop.leftInv x) a, ← hinv_eq,
      Loop.leftInv_mul, mul_one, Loop.leftInv_mul]
  have hax : a * x = Loop.rightInv (Loop.leftInv x * Loop.rightInv a) :=
    (Loop.rightInv_eq_iff.mpr hprod).symm
  rw [hax, h, Loop.rightInv_leftInv, ← hinv_eq, Loop.rightInv_leftInv]

/-- In any loop with the AIP, `leftMidNucleus Q = Loop.center Q`. -/
theorem leftMidNucleus_eq_center_of_hasAIP (h : HasAIP Q) :
    leftMidNucleus Q = Loop.center Q := by
  rw [center_eq_commutant_inter_leftMidNucleus, eq_comm, Set.inter_eq_right]
  exact fun _ ha ↦ midNucleus_subset_commutant_of_hasAIP h ha.2

/-- In any loop with the AIP, `rightMidNucleus Q = Loop.center Q`. -/
theorem rightMidNucleus_eq_center_of_hasAIP (h : HasAIP Q) :
    rightMidNucleus Q = Loop.center Q := by
  rw [center_eq_commutant_inter_rightMidNucleus, eq_comm, Set.inter_eq_right]
  exact fun _ ha ↦ midNucleus_subset_commutant_of_hasAIP h ha.2

/-- In any loop with the AIP, `leftRightNucleus Q = Loop.center Q`. -/
theorem leftRightNucleus_eq_center_of_hasAIP (h : HasAIP Q) :
    leftRightNucleus Q = Loop.center Q := by
  rw [center_eq_commutant_inter_leftRightNucleus, eq_comm, Set.inter_eq_right]
  intro a ⟨hal, har⟩ x
  have hinv_eq : Loop.leftInv a = Loop.rightInv a := by
    refine Loop.leftInv_eq_iff.mpr (Quasigroup.mul_left_cancel (x := a) ?_)
    rw [← hal (Loop.rightInv a) a, Loop.mul_rightInv, one_mul, mul_one]
  have hrinv_mem : Loop.rightInv a ∈ Loop.rightNucleus Q :=
    Loop.isSubloop_rightNucleus.ldiv_mem har Loop.one_mem_rightNucleus
  have hxa : ((x * a) * Loop.rightInv x) * Loop.rightInv a = a * Loop.rightInv a := by
    rw [hrinv_mem (x * a) (Loop.rightInv x), ← h x a, Loop.mul_rightInv, Loop.mul_rightInv]
  have hxa' : (x * a) * Loop.rightInv x = a := Quasigroup.mul_right_cancel hxa
  have hax' : (a * x) * Loop.rightInv x = a := by
    rw [hal x (Loop.rightInv x), Loop.mul_rightInv, mul_one]
  exact (Quasigroup.mul_right_cancel (hxa'.trans hax'.symm)).symm

/-- Combined statement of the fourth part of the nucleus-equality lemma under AIP. -/
theorem lem_lmrnuc_aip (h : HasAIP Q) :
    Loop.midNucleus Q ⊆ commutant Q ∧ leftMidNucleus Q = Loop.center Q ∧
      leftRightNucleus Q = Loop.center Q ∧ rightMidNucleus Q = Loop.center Q :=
  ⟨midNucleus_subset_commutant_of_hasAIP h, leftMidNucleus_eq_center_of_hasAIP h,
    leftRightNucleus_eq_center_of_hasAIP h, rightMidNucleus_eq_center_of_hasAIP h⟩

end InversePropLemmas

end Papers.arxiv_2510_19961
