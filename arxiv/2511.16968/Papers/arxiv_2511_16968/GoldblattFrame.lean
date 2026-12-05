module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Cylindric
   quasi-implication algebras", arXiv:2511.16968 (v1), https://arxiv.org/abs/2511.16968.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.Lattice.Orthoposet.Constructions
public import Papers.arxiv_2511_16968.CylindricQuasiImplication
public import Papers.arxiv_2511_16968.Orthoframe

/-!
# Goldblatt Cylindric Orthoframes from Proper Filters and Non-Boolean Witnesses

This module formalizes Section 4.2 ("Goldblatt frames") of Joseph McDonald, *"Cylindric
quasi-implication algebras"* (`arXiv:2511.16968` v1), together with concrete non-Boolean
intended-domain witnesses, under standard Lean axioms.

## Main declarations

- `QIAFilter`, `QIAFilter.IsProper`, `QIAFilter.equivPFilter`,
  `QIAFilter.isProper_iff_pfilter_isProper`, `ProperQIAFilter`, `QIAFilter.principal`,
  `ProperQIAFilter.principal`, `QIAFilter.cylDiaGen`, `ProperQIAFilter.cylDiaGen`,
  `sInter_properFilters_cylDia_eq`: filters and proper filters on bounded quasi-implication
  algebras, canonical order-isomorphism with `Order.PFilter` on the induced orthomodular lattice,
  principal proper filters, and modal image filters.
- `phi`, `goldblattOrthoframe`, `goldblattRel`, `goldblattDiag`, `phi_inter`, `phi_compl`,
  `goldblattDiag_symm`, `goldblattDiag_self`, `goldblattFrame`: the Goldblatt relational frame
  `X^G_A` on `ProperQIAFilter A`, Boolean/orthocomplement representation identities on Stone-like
  clopen sets `phi x`, and proof that `goldblattFrame I A` is an `I`-dimensional cylindric
  orthoframe.
- `mo2QuantumCylindricAlgebra`, `mo2CylindricQuasiImplicationAlgebra`,
  `exists_nonBoolean_cqia_and_frames`, `exists_nonBoolean_cqia_nontrivial_diag_and_frames`:
  non-distributive `2`-dimensional quantum cylindric and cylindric quasi-implication algebra
  structures on `MO_2` (`ModularM (Fin 2 ⊕ Fin 2)`) and on
  `(Fin 2 → Bool) × ModularM (Fin 2 ⊕ Fin 2)`, witnessing joint satisfiability with nonempty
  MacLaren and Goldblatt cylindric orthoframe carriers and nontrivial diagonal sets.

## Source correspondence

Corresponds to Section 4.2 (`main.tex`, lines 434–533):

- `\label{filter}`: `QIAFilter`, `QIAFilter.IsProper`, `QIAFilter.equivPFilter`,
  `QIAFilter.isProper_iff_pfilter_isProper`, `ProperQIAFilter`, `QIAFilter.principal`,
  `ProperQIAFilter.principal`.
- Goldblatt frame definition (`main.tex`, lines 458–467): `phi`, `goldblattOrthoframe`,
  `goldblattRel`, `goldblattDiag`.
- `\label{lemma 5.10}`: `phi_inter`, `phi_compl`, `goldblattDiag_symm`, `goldblattDiag_self`.
- `\label{algebra to goldblatt frame}`: `QIAFilter.cylDiaGen`, `sInter_properFilters_cylDia_eq`,
  `goldblattFrame`.
-/

@[expose] public section

namespace Papers.arxiv_2511_16968

open QuasiImplicationAlgebra BoundedQuasiImplicationAlgebra Ortholattice
open scoped Papers.arxiv_2511_16968

/-! ### Filters and Proper Filters on Bounded Quasi-Implication Algebras -/

/-- A *filter* on a bounded quasi-implication algebra `A` is a nonempty subset `carrier ⊆ A` closed
upward under `x · y = 1` and closed under derived meets `((x · y) · (x · 0)) · 0`. -/
structure QIAFilter (A : Type*) [BoundedQuasiImplicationAlgebra A] where
  /-- Underlying subset of elements belonging to the filter. -/
  carrier : Set A
  /-- Every filter is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Upward closure with respect to `x · y = 1`. -/
  upward_closed' : ∀ ⦃x y : A⦄, x ∈ carrier → qImp x y = 1 → y ∈ carrier
  /-- Closure under Hardegree's derived meet `((x · y) · (x · 0)) · 0`. -/
  inf_closed' : ∀ ⦃x y : A⦄, x ∈ carrier → y ∈ carrier →
    qImp (qImp (qImp x y) (qImp x 0)) 0 ∈ carrier

namespace QIAFilter

section Basic

variable {A : Type*} [BoundedQuasiImplicationAlgebra A]

/-- `SetLike` instance viewing a `QIAFilter A` as a subset of `A`. -/
instance instSetLike : SetLike (QIAFilter A) A where
  coe α := α.carrier
  coe_injective α β h := by cases α; cases β; congr

/-- `PartialOrder` on `QIAFilter A` induced by subset inclusion. -/
instance instPartialOrder : PartialOrder (QIAFilter A) :=
  .ofSetLike (QIAFilter A)

/-- Two filters on a bounded quasi-implication algebra are equal iff they have the same elements. -/
@[ext]
theorem ext {α β : QIAFilter A} (h : ∀ x : A, x ∈ α ↔ x ∈ β) : α = β :=
  SetLike.ext h

/-- Membership in `α.carrier` agrees with `SetLike` membership `x ∈ α`. -/
@[simp]
theorem mem_carrier {α : QIAFilter A} {x : A} : x ∈ α.carrier ↔ x ∈ α :=
  Iff.rfl

/-- Every `QIAFilter` has a nonempty underlying set. -/
theorem nonempty (α : QIAFilter A) : (α : Set A).Nonempty :=
  α.nonempty'

/-- Upward closure of a `QIAFilter` along `qImp x y = 1`. -/
theorem mem_of_qImp_eq_one (α : QIAFilter A) {x y : A} (hx : x ∈ α) (hxy : qImp x y = 1) :
    y ∈ α :=
  α.upward_closed' hx hxy

/-- Closure of a `QIAFilter` under derived meets `((x · y) · (x · 0)) · 0`. -/
theorem inf_mem (α : QIAFilter A) {x y : A} (hx : x ∈ α) (hy : y ∈ α) :
    qImp (qImp (qImp x y) (qImp x 0)) 0 ∈ α :=
  α.inf_closed' hx hy

/-- Every filter on a bounded quasi-implication algebra contains `1`. -/
@[simp]
theorem one_mem (α : QIAFilter A) : (1 : A) ∈ α := by
  obtain ⟨x, hx⟩ := α.nonempty
  exact α.mem_of_qImp_eq_one hx (qImp_one x)

/-- A filter `α : QIAFilter A` is *proper* when `0 ∉ α`. -/
def IsProper (α : QIAFilter A) : Prop :=
  (0 : A) ∉ α

/-- Definitional equality unfolding `QIAFilter.IsProper`. -/
lemma isProper_def (α : QIAFilter A) : α.IsProper = ((0 : A) ∉ α) :=
  rfl

/-- Characterization of `QIAFilter.IsProper` as `(0 : A) ∉ α`. -/
@[simp, grind =]
lemma isProper_iff {α : QIAFilter A} : α.IsProper ↔ (0 : A) ∉ α :=
  Iff.rfl

/-- A filter on a bounded quasi-implication algebra is proper iff its carrier is not `Set.univ`.
-/
theorem isProper_iff_ne_univ {α : QIAFilter A} : α.IsProper ↔ (α : Set A) ≠ Set.univ := by
  refine ⟨fun h0 huniv ↦ h0 ?_, fun hne h0 ↦ hne ?_⟩
  · rw [← SetLike.mem_coe, huniv]
    exact Set.mem_univ 0
  · exact Set.eq_univ_of_forall fun y ↦ α.mem_of_qImp_eq_one h0 (zero_qImp y)

end Basic

/-- Canonical order-isomorphism between `QIAFilter A` and Mathlib's `Order.PFilter A` on the
induced orthomodular lattice `BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A`. -/
def equivPFilter (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    QIAFilter A ≃o
      @Order.PFilter A
        (@PartialOrder.toPreorder A
          (@SemilatticeInf.toPartialOrder A
            (@Lattice.toSemilatticeInf A
              (@Ortholattice.toLattice A
                (@ComplOrthomodularLattice.toOrtholattice A
                  (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A)))))) where
  toFun α :=
    let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
    let instLat := @Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L)
    let instPre := @PartialOrder.toPreorder A
      (@SemilatticeInf.toPartialOrder A instLat.toSemilatticeInf)
    @Order.PFilter.mk A instPre
      { carrier := OrderDual.ofDual ⁻¹' (α : Set A)
        lower' := fun {_ _} hab ha ↦ α.mem_of_qImp_eq_one ha hab
        nonempty' := α.nonempty
        directed' := fun a ha b hb ↦ by
          let z := qImp (qImp (qImp (OrderDual.ofDual a) (OrderDual.ofDual b))
            (qImp (OrderDual.ofDual a) 0)) 0
          have hinf : instLat.inf (OrderDual.ofDual a) (OrderDual.ofDual b) = z :=
            BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero _ _
          refine ⟨OrderDual.toDual z, α.inf_mem ha hb, ?_, ?_⟩
          · change @LE.le A instLat.toLE z (OrderDual.ofDual a)
            rw [← hinf]
            exact @inf_le_left A instLat.toSemilatticeInf _ _
          · change @LE.le A instLat.toLE z (OrderDual.ofDual b)
            rw [← hinf]
            exact @inf_le_right A instLat.toSemilatticeInf _ _ }
  invFun
    (F : @Order.PFilter A
      (@PartialOrder.toPreorder A
        (@SemilatticeInf.toPartialOrder A
          (@Lattice.toSemilatticeInf A
            (@Ortholattice.toLattice A
              (@ComplOrthomodularLattice.toOrtholattice A
                (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A))))))) :=
    { carrier := OrderDual.ofDual ⁻¹'
        (@LowerSet.carrier Aᵒᵈ
          (@OrderDual.instLE A
            (@PartialOrder.toPreorder A
              (@SemilatticeInf.toPartialOrder A
                (@Lattice.toSemilatticeInf A
                  (@Ortholattice.toLattice A
                    (@ComplOrthomodularLattice.toOrtholattice A
                      (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A)))))).toLE)
          (@Order.Ideal.toLowerSet Aᵒᵈ
            (@OrderDual.instLE A
              (@PartialOrder.toPreorder A
                (@SemilatticeInf.toPartialOrder A
                  (@Lattice.toSemilatticeInf A
                    (@Ortholattice.toLattice A
                      (@ComplOrthomodularLattice.toOrtholattice A
                        (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A)))))).toLE)
            (@Order.PFilter.dual A
              (@PartialOrder.toPreorder A
                (@SemilatticeInf.toPartialOrder A
                  (@Lattice.toSemilatticeInf A
                    (@Ortholattice.toLattice A
                      (@ComplOrthomodularLattice.toOrtholattice A
                        (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A))))))
              F)))
      nonempty' := @Order.PFilter.nonempty A
        (@PartialOrder.toPreorder A
          (@SemilatticeInf.toPartialOrder A
            (@Lattice.toSemilatticeInf A
              (@Ortholattice.toLattice A
                (@ComplOrthomodularLattice.toOrtholattice A
                  (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A)))))) F
      upward_closed' := fun {x y} hx hxy ↦ by
        let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
        let instPre := @PartialOrder.toPreorder A (@SemilatticeInf.toPartialOrder A
          (@Lattice.toSemilatticeInf A
            (@Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L))))
        exact @Order.PFilter.mem_of_le A instPre x y F hxy hx
      inf_closed' := fun {x y} hx hy ↦ by
        let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
        let instLat := @Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L)
        have hinf : instLat.inf x y = qImp (qImp (qImp x y) (qImp x 0)) 0 :=
          BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero x y
        rw [← hinf]
        exact @Order.PFilter.inf_mem A instLat.toSemilatticeInf x y F hx hy }
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Membership in `QIAFilter.equivPFilter A α` agrees with membership in `α`. -/
@[simp, grind =]
theorem mem_equivPFilter_apply {A : Type*} [BoundedQuasiImplicationAlgebra A]
    (α : QIAFilter A) (x : A) :
    x ∈ equivPFilter A α ↔ x ∈ α :=
  Iff.rfl

/-- Membership in `(QIAFilter.equivPFilter A).symm F` agrees with membership in `F`. -/
@[simp, grind =]
theorem mem_equivPFilter_symm_apply {A : Type*} [BoundedQuasiImplicationAlgebra A]
    (F : @Order.PFilter A
      (@PartialOrder.toPreorder A
        (@SemilatticeInf.toPartialOrder A
          (@Lattice.toSemilatticeInf A
            (@Ortholattice.toLattice A
              (@ComplOrthomodularLattice.toOrtholattice A
                (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A)))))))
    (x : A) :
    x ∈ (equivPFilter A).symm F ↔ x ∈ F :=
  Iff.rfl

/-- Properness of a `QIAFilter` agrees with `Order.PFilter.IsProper` on the induced orthomodular
lattice. -/
theorem isProper_iff_pfilter_isProper {A : Type*} [BoundedQuasiImplicationAlgebra A]
    (α : QIAFilter A) :
    α.IsProper ↔
      @Order.PFilter.IsProper A
        (@PartialOrder.toPreorder A
          (@SemilatticeInf.toPartialOrder A
            (@Lattice.toSemilatticeInf A
              (@Ortholattice.toLattice A
                (@ComplOrthomodularLattice.toOrtholattice A
                  (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A))))))
        (equivPFilter A α) := by
  let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
  let instPre := @PartialOrder.toPreorder A (@SemilatticeInf.toPartialOrder A
    (@Lattice.toSemilatticeInf A
      (@Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L))))
  let instBot : OrderBot A := @BoundedOrder.toOrderBot A instPre.toLE
    (@Ortholattice.toBoundedOrder A (@ComplOrthomodularLattice.toOrtholattice A L))
  exact (@Order.PFilter.isProper_iff_bot_notMem A instPre instBot (equivPFilter A α)).symm

end QIAFilter

/-- The type `F(A)` of all proper filters on a bounded quasi-implication algebra `A`. -/
abbrev ProperQIAFilter.{u} (A : Type u) [BoundedQuasiImplicationAlgebra A] : Type u :=
  {α : QIAFilter A // α.IsProper}

namespace QIAFilter

section Principal

variable {A : Type*} [BoundedQuasiImplicationAlgebra A]

/-- The principal filter `{y : A | x · y = 1}` generated by `x : A`. -/
def principal (x : A) : QIAFilter A where
  carrier := {y : A | qImp x y = 1}
  nonempty' := ⟨x, qImp_self x⟩
  upward_closed' {y z} hxy hyz :=
    qLe_iff_qImp_eq_one.mp
      (qLe_trans (qLe_iff_qImp_eq_one.mpr hxy) (qLe_iff_qImp_eq_one.mpr hyz))
  inf_closed' {y z} hxy hxz := by
    let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
    let instLat := @Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L)
    have hinf : instLat.inf y z = qImp (qImp (qImp y z) (qImp y 0)) 0 :=
      BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero y z
    change @LE.le A instLat.toLE x (qImp (qImp (qImp y z) (qImp y 0)) 0)
    rw [← hinf]
    exact @le_inf A instLat.toSemilatticeInf x y z hxy hxz

/-- Membership in `QIAFilter.principal x` is characterized by `qImp x y = 1`. -/
@[simp, grind =]
theorem mem_principal {x y : A} : y ∈ principal x ↔ qImp x y = 1 :=
  Iff.rfl

/-- Every element belongs to the principal filter it generates. -/
theorem mem_principal_self (x : A) : x ∈ principal x :=
  qImp_self x

/-- The principal filter `QIAFilter.principal x` is proper if and only if `x ≠ 0`. -/
theorem isProper_principal_iff {x : A} : (principal x).IsProper ↔ x ≠ 0 := by
  refine ⟨fun h hx ↦ h ?_, fun hx h0 ↦ hx ?_⟩
  · subst hx
    exact qImp_self 0
  · change qImp x 0 = 1 at h0
    calc x
      _ = qImp (qImp x 0) 0 := (qImp_zero_qImp_zero x).symm
      _ = qImp 1 0 := by rw [h0]
      _ = 0 := one_qImp 0

end Principal

section CylDiaGen

variable {I A : Type*} [CylindricQuasiImplicationAlgebra I A]

/-- The filter generated by the modal image `{◇_k x | x ∈ α}` in a cylindric quasi-implication
algebra. -/
def cylDiaGen (k : I) (α : QIAFilter A) : QIAFilter A where
  carrier := {y : A | ∃ x ∈ α, qImp (cylDia k x) y = 1}
  nonempty' := by
    obtain ⟨x₀, hx₀⟩ := α.nonempty
    exact ⟨cylDia k x₀, x₀, hx₀, qImp_self _⟩
  upward_closed' {y z} hy hyz := by
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, hx, qLe_iff_qImp_eq_one.mp ?_⟩
    exact qLe_trans (qLe_iff_qImp_eq_one.mpr hxy) (qLe_iff_qImp_eq_one.mpr hyz)
  inf_closed' {y₁ y₂} hy₁ hy₂ := by
    obtain ⟨x₁, hx₁, hx₁y₁⟩ := hy₁
    obtain ⟨x₂, hx₂, hx₂y₂⟩ := hy₂
    let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
    let instLat := @Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L)
    let x := qImp (qImp (qImp x₁ x₂) (qImp x₁ 0)) 0
    have hxinf : instLat.inf x₁ x₂ = x := BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero x₁ x₂
    have hxx₁ : qImp x x₁ = 1 := by
      change @LE.le A instLat.toLE x x₁
      rw [← hxinf]
      exact @inf_le_left A instLat.toSemilatticeInf x₁ x₂
    have hxx₂ : qImp x x₂ = 1 := by
      change @LE.le A instLat.toLE x x₂
      rw [← hxinf]
      exact @inf_le_right A instLat.toSemilatticeInf x₁ x₂
    have hcy₁ : @LE.le A instLat.toLE (cylDia k x) y₁ :=
      qLe_iff_qImp_eq_one.mp
        (qLe_trans (qLe_iff_qImp_eq_one.mpr (cylDia_mono k hxx₁)) (qLe_iff_qImp_eq_one.mpr hx₁y₁))
    have hcy₂ : @LE.le A instLat.toLE (cylDia k x) y₂ :=
      qLe_iff_qImp_eq_one.mp
        (qLe_trans (qLe_iff_qImp_eq_one.mpr (cylDia_mono k hxx₂)) (qLe_iff_qImp_eq_one.mpr hx₂y₂))
    have hyinf : instLat.inf y₁ y₂ = qImp (qImp (qImp y₁ y₂) (qImp y₁ 0)) 0 :=
      BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero y₁ y₂
    refine ⟨x, α.inf_mem hx₁ hx₂, ?_⟩
    change @LE.le A instLat.toLE (cylDia k x) (qImp (qImp (qImp y₁ y₂) (qImp y₁ 0)) 0)
    rw [← hyinf]
    exact @le_inf A instLat.toSemilatticeInf _ _ _ hcy₁ hcy₂

/-- Membership in `QIAFilter.cylDiaGen k α`. -/
@[simp, grind =]
theorem mem_cylDiaGen {k : I} {α : QIAFilter A} {y : A} :
    y ∈ cylDiaGen k α ↔ ∃ x ∈ α, qImp (cylDia k x) y = 1 :=
  Iff.rfl

/-- If `α` is proper, then the modal image filter `QIAFilter.cylDiaGen k α` is also proper. -/
theorem isProper_cylDiaGen {k : I} {α : QIAFilter A} (hα : α.IsProper) :
    (cylDiaGen k α).IsProper := by
  rintro ⟨x, hx, hx0⟩
  have hcx0 : cylDia k x = 0 := by
    calc cylDia k x
      _ = qImp (qImp (cylDia k x) 0) 0 := (qImp_zero_qImp_zero _).symm
      _ = qImp 1 0 := by rw [hx0]
      _ = 0 := one_qImp 0
  have hx0' : qImp x 0 = 1 := by
    rw [← hcx0]
    exact qImp_self_cylDia k x
  exact hα (α.mem_of_qImp_eq_one hx hx0')

end CylDiaGen

end QIAFilter

/-- The principal proper filter `{y : A | x · y = 1}` generated by a nonzero element `x ≠ 0`. -/
def ProperQIAFilter.principal {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {x : A} (hx : x ≠ 0) : ProperQIAFilter A :=
  ⟨QIAFilter.principal x, QIAFilter.isProper_principal_iff.mpr hx⟩

/-- Membership in `ProperQIAFilter.principal hx` is characterized by `qImp x y = 1`. -/
@[simp, grind =]
theorem ProperQIAFilter.mem_principal {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {x y : A} (hx : x ≠ 0) :
    y ∈ (ProperQIAFilter.principal hx).1 ↔ qImp x y = 1 :=
  Iff.rfl

/-- Every nonzero element `x ≠ 0` belongs to `ProperQIAFilter.principal hx`. -/
theorem ProperQIAFilter.self_mem_principal {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {x : A} (hx : x ≠ 0) :
    x ∈ (ProperQIAFilter.principal hx).1 :=
  qImp_self x

/-- The proper filter generated by the modal image `{◇_k x | x ∈ α}` for `α : ProperQIAFilter A`.
-/
def ProperQIAFilter.cylDiaGen {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    (k : I) (α : ProperQIAFilter A) : ProperQIAFilter A :=
  ⟨QIAFilter.cylDiaGen k α.1, QIAFilter.isProper_cylDiaGen α.2⟩

/-- The intersection of all proper filters containing `◇_k[α]` equals the underlying set of
`QIAFilter.cylDiaGen k α.1`. -/
theorem sInter_properFilters_cylDia_eq {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    (k : I) (α : ProperQIAFilter A) :
    (⋂ (η : ProperQIAFilter A)
      (_ : cylDia k '' ((α.1 : QIAFilter A) : Set A) ⊆ ((η.1 : QIAFilter A) : Set A)),
      ((η.1 : QIAFilter A) : Set A)) =
      (QIAFilter.cylDiaGen k α.1 : Set A) := by
  ext y
  simp only [Set.mem_iInter, SetLike.mem_coe, QIAFilter.mem_cylDiaGen]
  refine ⟨fun h ↦ h (ProperQIAFilter.cylDiaGen k α) ?_, ?_⟩
  · rintro _ ⟨(x : A), hx, rfl⟩
    exact ⟨x, SetLike.mem_coe.mp hx, qImp_self _⟩
  · rintro ⟨x, hx, hxy⟩ η hη
    have hcx : cylDia k x ∈ η.1 := hη ⟨x, SetLike.mem_coe.mpr hx, rfl⟩
    exact η.1.mem_of_qImp_eq_one hcx hxy

/-! ### Goldblatt Frame Components -/

/-- The Stone-like valuation map `ϕ(x) = {α ∈ F(A) | x ∈ α}` on proper filters of `A`. -/
def phi {A : Type*} [BoundedQuasiImplicationAlgebra A] (x : A) : Set (ProperQIAFilter A) :=
  {α : ProperQIAFilter A | x ∈ (α.1 : QIAFilter A)}

/-- Membership characterization for `phi x`. -/
@[simp, grind =]
theorem mem_phi_iff {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {x : A} {α : ProperQIAFilter A} :
    α ∈ phi x ↔ x ∈ (α.1 : QIAFilter A) :=
  Iff.rfl

/-- The Goldblatt orthoframe `⟨F(A), ⊥^G_A⟩` on proper filters of `A`, where `α ⊥^G β` iff there
exists `x ∈ α` with `x · 0 ∈ β`. -/
def goldblattOrthoframe (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    Ortholattice.Orthoframe (ProperQIAFilter A) where
  ortho α β := ∃ x : A, x ∈ (α.1 : QIAFilter A) ∧ qImp x 0 ∈ (β.1 : QIAFilter A)
  irrefl α horth := by
    obtain ⟨x, hx, hx0⟩ := horth
    have h0 : qImp (qImp (qImp x (qImp x 0)) (qImp x 0)) 0 = 0 := by
      rw [qImp_self_qImp, qImp_self, one_qImp]
    exact α.2 (h0 ▸ α.1.inf_mem hx hx0)
  symm {α β} horth := by
    obtain ⟨x, hx, hx0⟩ := horth
    exact ⟨qImp x 0, hx0, by rwa [qImp_zero_qImp_zero]⟩

/-- Orthogonality characterization in `goldblattOrthoframe A`. -/
@[simp, grind =]
theorem mem_goldblattOrthoframe_orth {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {α β : ProperQIAFilter A} :
    (goldblattOrthoframe A).ortho α β ↔
      ∃ x : A, x ∈ (α.1 : QIAFilter A) ∧ qImp x 0 ∈ (β.1 : QIAFilter A) :=
  Iff.rfl

/-- The `i`-th Goldblatt accessibility relation `R^G_i` on `ProperQIAFilter A`, defined by
`α R^G_i β ↔ ◇_i[α] ⊆ β`. -/
def goldblattRel {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    ProperQIAFilter A → ProperQIAFilter A → Prop :=
  fun α β ↦ cylDia i '' (α.1 : Set A) ⊆ (β.1 : Set A)

/-- Relational membership characterization for `goldblattRel i`. -/
@[simp, grind =]
theorem mem_goldblattRel_iff {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    {i : I} {α β : ProperQIAFilter A} :
    goldblattRel i α β ↔ cylDia i '' (α.1 : Set A) ⊆ (β.1 : Set A) :=
  Iff.rfl

/-- The Goldblatt diagonal subset `Δ^G_{i,k} = ϕ(d_{i,k})` of `ProperQIAFilter A`. -/
def goldblattDiag {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    Set (ProperQIAFilter A) :=
  phi (diagQ i k)

/-- Membership characterization for `goldblattDiag i k`. -/
@[simp, grind =]
theorem mem_goldblattDiag_iff {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    {i k : I} {α : ProperQIAFilter A} :
    α ∈ goldblattDiag (A := A) i k ↔ diagQ i k ∈ (α.1 : QIAFilter A) :=
  Iff.rfl

/-! ### Representation Identities and Goldblatt Cylindric Orthoframe Theorem -/

/-- `ϕ(x) ∩ ϕ(y) = ϕ(((x · y) · (x · 0)) · 0)` on proper filters. -/
theorem phi_inter {A : Type*} [BoundedQuasiImplicationAlgebra A] (x y : A) :
    phi x ∩ phi y = phi (qImp (qImp (qImp x y) (qImp x 0)) 0) := by
  ext α
  simp only [Set.mem_inter_iff, mem_phi_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ α.1.inf_mem hx hy, fun hinf ↦ ?_⟩
  let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
  let instLat := @Ortholattice.toLattice A (@ComplOrthomodularLattice.toOrtholattice A L)
  have hme : instLat.inf x y = qImp (qImp (qImp x y) (qImp x 0)) 0 :=
    BoundedQuasiImplicationAlgebra.inf_eq_qImp_qImp_zero x y
  have hx : qImp (qImp (qImp (qImp x y) (qImp x 0)) 0) x = 1 := by
    change @LE.le A instLat.toLE (qImp (qImp (qImp x y) (qImp x 0)) 0) x
    rw [← hme]
    exact @inf_le_left A instLat.toSemilatticeInf x y
  have hy : qImp (qImp (qImp (qImp x y) (qImp x 0)) 0) y = 1 := by
    change @LE.le A instLat.toLE (qImp (qImp (qImp x y) (qImp x 0)) 0) y
    rw [← hme]
    exact @inf_le_right A instLat.toSemilatticeInf x y
  exact ⟨α.1.mem_of_qImp_eq_one hinf hx, α.1.mem_of_qImp_eq_one hinf hy⟩

/-- `ϕ(x · 0) = ϕ(x)^⊥` in the Goldblatt orthoframe `goldblattOrthoframe A`. -/
theorem phi_compl {A : Type*} [BoundedQuasiImplicationAlgebra A] (x : A) :
    phi (qImp x 0) = (goldblattOrthoframe A).orthoSet (phi x) := by
  ext α
  simp only [mem_phi_iff, Orthoframe.mem_orthoSet_iff, mem_goldblattOrthoframe_orth]
  refine ⟨fun hx0 β hx ↦ ⟨qImp x 0, hx0, by rwa [qImp_zero_qImp_zero]⟩, fun hpol ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [qImp_self]
    exact α.1.one_mem
  · obtain ⟨y, hyα, hy0⟩ :=
      hpol (ProperQIAFilter.principal hx) (ProperQIAFilter.self_mem_principal hx)
    rw [ProperQIAFilter.mem_principal] at hy0
    have hyx0 : qImp y (qImp x 0) = 1 := by
      have hc := qCompl_anti hy0
      rw [qCompl_def, qCompl_def, qImp_zero_qImp_zero] at hc
      exact hc
    exact α.1.mem_of_qImp_eq_one hyα hyx0

/-- Symmetry `Δ^G_{i,k} = Δ^G_{k,i}` of Goldblatt diagonal sets. -/
theorem goldblattDiag_symm {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    goldblattDiag (A := A) i k = goldblattDiag k i := by
  rw [goldblattDiag, goldblattDiag, diagQ_symm (I := I) (A := A) i k]

/-- Self-diagonal identity `Δ^G_{i,i} = F(A)` for Goldblatt diagonal sets. -/
theorem goldblattDiag_self {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    goldblattDiag (A := A) i i = Set.univ := by
  ext α
  simp [goldblattDiag]

/-- Every `I`-dimensional cylindric quasi-implication algebra `A` induces an `I`-dimensional
cylindric orthoframe `X^G_A` on its proper filters `ProperQIAFilter A`. -/
def goldblattFrame (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    CylindricOrthoframe I (ProperQIAFilter A) where
  toOrthoframe := goldblattOrthoframe A
  rel := goldblattRel
  diagSet := goldblattDiag
  rel_refl i α := by
    rintro _ ⟨(x : A), hx, rfl⟩
    exact α.1.mem_of_qImp_eq_one (SetLike.mem_coe.mp hx) (qImp_self_cylDia i x)
  rel_trans i _ _ _ hαβ hβγ := by
    rintro _ ⟨(x : A), hx, rfl⟩
    rw [← cylDia_idem i x]
    exact hβγ ⟨cylDia i x, SetLike.mem_coe.mpr (hαβ ⟨x, hx, rfl⟩), rfl⟩
  ortho_rel_closed i α β γ hβ hβγ := by
    simp only [Orthoframe.mem_orthoSet_iff, Set.mem_ofPred_eq,
      mem_goldblattOrthoframe_orth] at hβ ⊢
    let ε := ProperQIAFilter.cylDiaGen i α
    have hαε : goldblattRel i α ε := by
      rintro _ ⟨(x : A), hx, rfl⟩
      exact ⟨x, SetLike.mem_coe.mp hx, qImp_self _⟩
    obtain ⟨y, hyβ, hy0ε⟩ := hβ ε hαε
    obtain ⟨z, hzα, hzy⟩ := hy0ε
    have hyz0 : qImp y (qImp (cylDia i z) 0) = 1 := by
      have hc := qCompl_anti hzy
      rw [qCompl_def, qCompl_def, qImp_zero_qImp_zero] at hc
      exact hc
    have hcz0γ : qImp (cylDia i z) 0 ∈ (γ.1 : QIAFilter A) := by
      have hcy : cylDia i y ∈ (γ.1 : QIAFilter A) := hβγ ⟨y, SetLike.mem_coe.mpr hyβ, rfl⟩
      have hmono := cylDia_mono i hyz0
      rw [cylDia_compl_cylDia i z] at hmono
      exact γ.1.mem_of_qImp_eq_one hcy hmono
    intro δ hαδ
    exact ⟨qImp (cylDia i z) 0, hcz0γ, by
      rw [qImp_zero_qImp_zero]
      exact hαδ ⟨z, SetLike.mem_coe.mpr hzα, rfl⟩⟩
  rel_comm i k α γ := by
    simp only [mem_goldblattRel_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨β, hαβ, hβγ⟩
      refine ⟨ProperQIAFilter.cylDiaGen k α, ?_, ?_⟩
      · rintro _ ⟨(x : A), hx, rfl⟩
        exact ⟨x, SetLike.mem_coe.mp hx, qImp_self _⟩
      · rintro _ ⟨y, ⟨x, hx, hxy⟩, rfl⟩
        have hmono : qImp (cylDia k (cylDia i x)) (cylDia i y) = 1 := by
          rw [← cylDia_comm i k x]
          exact cylDia_mono i hxy
        have hfix : cylDia i x ∈ (β.1 : Set A) := hαβ ⟨x, SetLike.mem_coe.mp hx, rfl⟩
        exact γ.1.mem_of_qImp_eq_one (hβγ ⟨cylDia i x, hfix, rfl⟩) hmono
    · rintro ⟨β, hαβ, hβγ⟩
      refine ⟨ProperQIAFilter.cylDiaGen i α, ?_, ?_⟩
      · rintro _ ⟨(x : A), hx, rfl⟩
        exact ⟨x, SetLike.mem_coe.mp hx, qImp_self _⟩
      · rintro _ ⟨y, ⟨x, hx, hxy⟩, rfl⟩
        have hmono : qImp (cylDia i (cylDia k x)) (cylDia k y) = 1 := by
          rw [← cylDia_comm k i x]
          exact cylDia_mono k hxy
        have hfkx : cylDia k x ∈ (β.1 : Set A) := hαβ ⟨x, SetLike.mem_coe.mp hx, rfl⟩
        exact γ.1.mem_of_qImp_eq_one (hβγ ⟨cylDia k x, hfkx, rfl⟩) hmono
  diagSet_symm := goldblattDiag_symm
  orthoSet_orthoSet_diagSet i k := by
    rw [goldblattDiag, ← phi_compl, ← phi_compl, qImp_zero_qImp_zero]
  diagSet_self := goldblattDiag_self
  relImage_diagSet_inter {i k l} hik hlk := by
    let c : A := qImp (qImp (qImp (diagQ i k) (diagQ k l)) (qImp (diagQ i k) 0)) 0
    have hinter : goldblattDiag (A := A) i k ∩ goldblattDiag k l = phi c := phi_inter _ _
    have hcylc : cylDia k c = diagQ i l := cylDia_diagQ_inf hik hlk
    rw [hinter]
    ext β
    simp only [Set.mem_ofPred_eq, mem_phi_iff, mem_goldblattRel_iff, mem_goldblattDiag_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨α, hcα, hαβ⟩
      rw [← hcylc]
      exact hαβ ⟨c, SetLike.mem_coe.mpr hcα, rfl⟩
    · intro hdil
      have hc0 : c ≠ 0 := by
        intro hc
        have hd0 : diagQ i l = (0 : A) := by
          rw [← hcylc, hc, cylDia_zero]
        exact β.2 (hd0 ▸ hdil)
      refine ⟨ProperQIAFilter.principal hc0, ProperQIAFilter.self_mem_principal hc0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, ProperQIAFilter.mem_principal] at hy
      have hdil' : cylDia k c ∈ (β.1 : QIAFilter A) := hcylc.symm ▸ hdil
      exact β.1.mem_of_qImp_eq_one hdil' (cylDia_mono k hy)

/-- The underlying orthoframe of `goldblattFrame I A` is `goldblattOrthoframe A`. -/
@[simp]
theorem goldblattFrame_toOrthoframe (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    (goldblattFrame I A).toOrthoframe = goldblattOrthoframe A := rfl

/-- The `i`-th accessibility relation of `goldblattFrame I A` is `goldblattRel i`. -/
@[simp]
theorem goldblattFrame_rel (I A : Type*) [CylindricQuasiImplicationAlgebra I A] (i : I) :
    (goldblattFrame I A).rel i = goldblattRel i := rfl

/-- The `(i, k)`-th diagonal set of `goldblattFrame I A` is `goldblattDiag i k`. -/
@[simp]
theorem goldblattFrame_diagSet (I A : Type*) [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    (goldblattFrame I A).diagSet i k = goldblattDiag i k := rfl

/-! ### Non-Boolean Intended-Domain Witnesses -/

/-- A non-Boolean `2`-dimensional quantum cylindric algebra on the modular orthomodular lattice
`MO_2` (`ModularM (Fin 2 ⊕ Fin 2)`), equipped with coarse coordinate quantifiers sending `⊥` to `⊥`
and all nonzero elements to `⊤`, and universal diagonals `diag i k = ⊤`. -/
@[instance_reducible]
noncomputable def mo2QuantumCylindricAlgebra :
    QuantumCylindricAlgebra (Fin 2) (ModularM (Fin 2 ⊕ Fin 2)) where
  __ := PaperLib.ModularM.instComplOrthomodularLatticeSum
  cylOp _ x := if x = ⊥ then ⊥ else ⊤
  cylOp_bot _ := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  le_cylOp _ x := by
    by_cases hx : x = ⊥
    · subst hx
      simp only [ite_true, le_refl]
    · simp only [hx, ite_false, le_top]
  cylOp_sup _ x y := by
    by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥
    · simp only [hx, hy, bot_sup_eq, ite_true]
    · simp only [hx, hy, bot_sup_eq, ite_true, ite_false]
    · simp only [hx, hy, sup_bot_eq, ite_true, ite_false]
    · have hxy : x ⊔ y ≠ ⊥ := fun h ↦ hx (le_bot_iff.mp (h ▸ (le_sup_left : x ≤ x ⊔ y)))
      simp only [hx, hy, hxy, ite_false, top_sup_eq]
  cylOp_idem _ x := by
    have htb : (⊤ : ModularM (Fin 2 ⊕ Fin 2)) ≠ ⊥ := top_ne_bot
    by_cases hx : x = ⊥
    · simp only [hx, ite_true]
    · simp only [hx, htb, ite_false]
  cylOp_compl_cylOp _ x := by
    have htb : (⊤ : ModularM (Fin 2 ⊕ Fin 2)) ≠ ⊥ := top_ne_bot
    by_cases hx : x = ⊥
    · simp only [hx, ite_true, Ortholattice.compl_bot, htb, ite_false]
    · simp only [hx, ite_false, Ortholattice.compl_top, ite_true]
  cylOp_comm _ _ x := by
    have htb : (⊤ : ModularM (Fin 2 ⊕ Fin 2)) ≠ ⊥ := top_ne_bot
    by_cases hx : x = ⊥
    · simp only [hx, ite_true]
    · simp only [hx, htb, ite_false]
  diag _ _ := ⊤
  diag_symm _ _ := rfl
  diag_self _ := rfl
  cylOp_diag_inf_diag _ _ := by
    rw [top_inf_eq]
    exact ite_eq_right_iff.mpr fun h ↦ ((top_ne_bot : (⊤ : ModularM (Fin 2 ⊕ Fin 2)) ≠ ⊥) h).elim

/-- The induced non-Boolean `2`-dimensional cylindric quasi-implication algebra on
`ModularM (Fin 2 ⊕ Fin 2)`. -/
@[instance_reducible]
noncomputable def mo2CylindricQuasiImplicationAlgebra :
    CylindricQuasiImplicationAlgebra (Fin 2) (ModularM (Fin 2 ⊕ Fin 2)) :=
  @QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra
    (Fin 2) (ModularM (Fin 2 ⊕ Fin 2)) mo2QuantumCylindricAlgebra

/-- Joint satisfiability and non-distributivity witness: there exists a `2`-dimensional cylindric
quasi-implication algebra `A` whose derived meet fails to distribute over derived join, while both
its MacLaren carrier `{x : A // x ≠ 0}` and its Goldblatt frame `goldblattFrame (Fin 2) A` are
nonempty. -/
theorem exists_nonBoolean_cqia_and_frames :
    ∃ (A : Type) (inst : CylindricQuasiImplicationAlgebra (Fin 2) A),
      (∃ x y z : A,
        @BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x
          (@BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra y z) ≠
        @BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra
          (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x y)
          (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x z)) ∧
      Nonempty {x : A // x ≠ 0} ∧
      Nonempty (@ProperQIAFilter A inst.toBoundedQuasiImplicationAlgebra) ∧
      Nonempty (CylindricOrthoframe (Fin 2)
        (@ProperQIAFilter A inst.toBoundedQuasiImplicationAlgebra)) := by
  let A := ModularM (Fin 2 ⊕ Fin 2)
  let inst := mo2CylindricQuasiImplicationAlgebra
  have hnd : ¬ ∀ x y z : A,
      @BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x
        (@BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra y z) =
      @BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra
        (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x y)
        (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x z) := by
    intro hdist
    apply PaperLib.ModularM.not_distrib_of_nontrivial (κ := Fin 2)
    intro x y z
    have h := hdist x y z
    change @BoundedQuasiImplicationAlgebra.qInf A
        ModularM.instBoundedQuasiImplicationAlgebraSum x
        (@BoundedQuasiImplicationAlgebra.qSup A
          ModularM.instBoundedQuasiImplicationAlgebraSum y z) =
      @BoundedQuasiImplicationAlgebra.qSup A
        ModularM.instBoundedQuasiImplicationAlgebraSum
        (@BoundedQuasiImplicationAlgebra.qInf A
          ModularM.instBoundedQuasiImplicationAlgebraSum x y)
        (@BoundedQuasiImplicationAlgebra.qInf A
          ModularM.instBoundedQuasiImplicationAlgebraSum x z) at h
    rw [← toComplOrthomodularLattice_sup A, ← toComplOrthomodularLattice_inf A,
      ← toComplOrthomodularLattice_inf A, ← toComplOrthomodularLattice_inf A,
      ← toComplOrthomodularLattice_sup A,
      ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra_toComplOrthomodularLattice A] at h
    exact h
  push Not at hnd
  have h10 :
      @OfNat.ofNat A 1 (@One.toOfNat1 A inst.toBoundedQuasiImplicationAlgebra.toOne) ≠
      @OfNat.ofNat A 0 (@Zero.toOfNat0 A inst.toBoundedQuasiImplicationAlgebra.toZero) :=
    (top_ne_bot : (⊤ : ModularM (Fin 2 ⊕ Fin 2)) ≠ ⊥)
  refine ⟨A, inst, hnd, ⟨⟨_, h10⟩⟩,
    ⟨@ProperQIAFilter.principal A inst.toBoundedQuasiImplicationAlgebra _ h10⟩,
    ⟨@goldblattFrame (Fin 2) A inst⟩⟩

@[instance_reducible]
private def fin2BoolCylindricBooleanAlgebra :
    CylindricBooleanAlgebra (Fin 2) (Fin 2 → Bool) where
  cylOp _ f := fun _ ↦ f 0 || f 1
  cylOp_bot _ := rfl
  le_cylOp _ f j := by
    fin_cases j <;> cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1]
  cylOp_inf_cylOp i f g := by
    revert i f g
    decide
  cylOp_comm _ _ _ := rfl
  diag i k j := decide (i = k) || decide (j = 0)
  diag_symm i k := by
    revert i k
    decide
  diag_self i := by
    revert i
    decide
  cylOp_diag_inf_diag {i k l} hik hlk := by
    revert i k l
    decide
  cylOp_diag_inf_inf_cylOp_diag_inf_compl {i k} hik S := by
    revert i k S
    decide

@[instance_reducible]
private noncomputable def quantumCylindricAlgebraProd {I A₁ A₂ : Type*}
    (q₁ : QuantumCylindricAlgebra I A₁) (q₂ : QuantumCylindricAlgebra I A₂) :
    QuantumCylindricAlgebra I (A₁ × A₂) where
  __ := @complOrthomodularLatticeProd A₁ A₂
    q₁.toComplOrthomodularLattice q₂.toComplOrthomodularLattice
  cylOp i x := (@cylOp I A₁ q₁.toDiagFreeCylindricOrtholattice i x.1,
    @cylOp I A₂ q₂.toDiagFreeCylindricOrtholattice i x.2)
  cylOp_bot i := Prod.ext
    (@cylOp_bot I A₁ q₁.toDiagFreeCylindricOrtholattice i)
    (@cylOp_bot I A₂ q₂.toDiagFreeCylindricOrtholattice i)
  le_cylOp i x := ⟨@le_cylOp I A₁ q₁.toDiagFreeCylindricOrtholattice i x.1,
    @le_cylOp I A₂ q₂.toDiagFreeCylindricOrtholattice i x.2⟩
  cylOp_sup i x y := Prod.ext
    (@cylOp_sup I A₁ q₁.toDiagFreeCylindricOrtholattice i x.1 y.1)
    (@cylOp_sup I A₂ q₂.toDiagFreeCylindricOrtholattice i x.2 y.2)
  cylOp_idem i x := Prod.ext
    (@cylOp_idem I A₁ q₁.toDiagFreeCylindricOrtholattice i x.1)
    (@cylOp_idem I A₂ q₂.toDiagFreeCylindricOrtholattice i x.2)
  cylOp_compl_cylOp i x := Prod.ext
    (@cylOp_compl_cylOp I A₁ q₁.toDiagFreeCylindricOrtholattice i x.1)
    (@cylOp_compl_cylOp I A₂ q₂.toDiagFreeCylindricOrtholattice i x.2)
  cylOp_comm i k x := Prod.ext
    (@cylOp_comm I A₁ q₁.toDiagFreeCylindricOrtholattice i k x.1)
    (@cylOp_comm I A₂ q₂.toDiagFreeCylindricOrtholattice i k x.2)
  diag i k := (@diag I A₁ q₁.toCylindricOrtholattice i k,
    @diag I A₂ q₂.toCylindricOrtholattice i k)
  diag_symm i k := Prod.ext
    (@diag_symm I A₁ q₁.toCylindricOrtholattice i k)
    (@diag_symm I A₂ q₂.toCylindricOrtholattice i k)
  diag_self i := Prod.ext
    (@diag_self I A₁ q₁.toCylindricOrtholattice i)
    (@diag_self I A₂ q₂.toCylindricOrtholattice i)
  cylOp_diag_inf_diag hik hlk := Prod.ext
    (@cylOp_diag_inf_diag I A₁ q₁.toCylindricOrtholattice _ _ _ hik hlk)
    (@cylOp_diag_inf_diag I A₂ q₂.toCylindricOrtholattice _ _ _ hik hlk)

/-- Joint satisfiability, non-distributivity, and nontrivial-diagonal witness: combining
`CylindricBooleanAlgebra.toQuantumCylindricAlgebra (Fin 2) (Fin 2 → Bool)` and
`mo2QuantumCylindricAlgebra` via `complOrthomodularLatticeProd` yields a non-Boolean
`2`-dimensional cylindric quasi-implication algebra on
`(Fin 2 → Bool) × ModularM (Fin 2 ⊕ Fin 2)` where `diagQ 0 1 ≠ 1`, `diagQ 0 1 ≠ 0`, and both
MacLaren and Goldblatt cylindric orthoframes are nonempty with nontrivial diagonal sets. -/
theorem exists_nonBoolean_cqia_nontrivial_diag_and_frames :
    ∃ inst : CylindricQuasiImplicationAlgebra (Fin 2)
        ((Fin 2 → Bool) × ModularM (Fin 2 ⊕ Fin 2)),
      let A := (Fin 2 → Bool) × ModularM (Fin 2 ⊕ Fin 2)
      let diagM01 : Set {x : A // x ≠ 0} :=
        {y | @qImp A inst.toQuasiImplicationAlgebra y.1 (@diagQ (Fin 2) A inst 0 1) = (1 : A)}
      let F := @goldblattFrame (Fin 2) A inst
      (∃ x y z : A,
        @BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x
          (@BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra y z) ≠
        @BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra
          (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x y)
          (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x z)) ∧
      @diagQ (Fin 2) A inst 0 1 ≠ (1 : A) ∧
      @diagQ (Fin 2) A inst 0 1 ≠ (0 : A) ∧
      Nonempty {x : A // x ≠ 0} ∧
      diagM01 ≠ Set.univ ∧
      diagM01 ≠ ∅ ∧
      Nonempty (@ProperQIAFilter A inst.toBoundedQuasiImplicationAlgebra) ∧
      F.diagSet 0 1 ≠ Set.univ ∧
      F.diagSet 0 1 ≠ ∅ := by
  let A := (Fin 2 → Bool) × ModularM (Fin 2 ⊕ Fin 2)
  let qca : QuantumCylindricAlgebra (Fin 2) A :=
    quantumCylindricAlgebraProd
      (@CylindricBooleanAlgebra.toQuantumCylindricAlgebra (Fin 2) (Fin 2 → Bool)
        fin2BoolCylindricBooleanAlgebra)
      mo2QuantumCylindricAlgebra
  let inst : CylindricQuasiImplicationAlgebra (Fin 2) A :=
    @QuantumCylindricAlgebra.toCylindricQuasiImplicationAlgebra (Fin 2) A qca
  let diagM01 : Set {x : A // x ≠ 0} :=
    {y | @qImp A inst.toQuasiImplicationAlgebra y.1 (@diagQ (Fin 2) A inst 0 1) = (1 : A)}
  let F := @goldblattFrame (Fin 2) A inst
  have hnd : ¬ ∀ x y z : A,
      @BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x
        (@BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra y z) =
      @BoundedQuasiImplicationAlgebra.qSup A inst.toBoundedQuasiImplicationAlgebra
        (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x y)
        (@BoundedQuasiImplicationAlgebra.qInf A inst.toBoundedQuasiImplicationAlgebra x z) := by
    intro hdist
    apply PaperLib.ModularM.not_distrib_of_nontrivial (κ := Fin 2)
    intro x y z
    have h := hdist (⊥, x) (⊥, y) (⊥, z)
    rw [← toComplOrthomodularLattice_sup A, ← toComplOrthomodularLattice_inf A,
      ← toComplOrthomodularLattice_inf A, ← toComplOrthomodularLattice_inf A,
      ← toComplOrthomodularLattice_sup A,
      ComplOrthomodularLattice.toBoundedQuasiImplicationAlgebra_toComplOrthomodularLattice A] at h
    exact congrArg Prod.snd h
  push Not at hnd
  have hd1 : @diagQ (Fin 2) A inst 0 1 ≠ (1 : A) := by
    intro h
    exact Bool.false_ne_true (congrFun (congrArg Prod.fst h) 1)
  have hd0 : @diagQ (Fin 2) A inst 0 1 ≠ (0 : A) := by
    intro h
    exact Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have h10 : (1 : A) ≠ (0 : A) := by
    intro h
    exact top_ne_bot (congrArg Prod.snd h)
  have h0_eq :
      @OfNat.ofNat A 0 (@Zero.toOfNat0 A inst.toBoundedQuasiImplicationAlgebra.toZero) =
        (0 : A) :=
    Prod.ext (funext fun _ ↦ rfl) rfl
  have h1_eq :
      @OfNat.ofNat A 1 (@One.toOfNat1 A inst.toBoundedQuasiImplicationAlgebra.toOne) =
        (1 : A) :=
    Prod.ext (funext fun _ ↦ rfl) rfl
  have h10' : (1 : A) ≠
      @OfNat.ofNat A 0 (@Zero.toOfNat0 A inst.toBoundedQuasiImplicationAlgebra.toZero) :=
    fun h ↦ h10 (h.trans h0_eq)
  have hd0' : @diagQ (Fin 2) A inst 0 1 ≠
      @OfNat.ofNat A 0 (@Zero.toOfNat0 A inst.toBoundedQuasiImplicationAlgebra.toZero) :=
    fun h ↦ hd0 (h.trans h0_eq)
  refine ⟨inst, hnd, hd1, hd0, ⟨⟨1, h10⟩⟩, ?_, ?_,
    ⟨@ProperQIAFilter.principal A inst.toBoundedQuasiImplicationAlgebra 1 h10'⟩, ?_, ?_⟩
  · intro huniv
    have hmem : (⟨1, h10⟩ : {x : A // x ≠ 0}) ∈ diagM01 := by
      dsimp only [diagM01]
      rw [huniv]
      exact Set.mem_univ _
    change @qImp A inst.toQuasiImplicationAlgebra (1 : A) (@diagQ (Fin 2) A inst 0 1) = (1 : A)
      at hmem
    rw [← h1_eq, @one_qImp A inst.toBoundedQuasiImplicationAlgebra] at hmem
    exact hd1 (hmem.trans h1_eq)
  · intro hemp
    have hmem : (⟨@diagQ (Fin 2) A inst 0 1, hd0⟩ : {x : A // x ≠ 0}) ∈ diagM01 := by
      dsimp only [diagM01]
      exact (@qImp_self A inst.toBoundedQuasiImplicationAlgebra
        (@diagQ (Fin 2) A inst 0 1)).trans h1_eq
    dsimp only [diagM01] at hmem
    rw [hemp] at hmem
    exact Set.notMem_empty _ hmem
  · intro huniv
    have hmem : @ProperQIAFilter.principal A inst.toBoundedQuasiImplicationAlgebra 1 h10' ∈
        F.diagSet 0 1 := by
      rw [huniv]
      exact Set.mem_univ _
    change @qImp A inst.toQuasiImplicationAlgebra (1 : A) (@diagQ (Fin 2) A inst 0 1) =
        @OfNat.ofNat A 1 (@One.toOfNat1 A inst.toBoundedQuasiImplicationAlgebra.toOne)
      at hmem
    rw [← h1_eq, @one_qImp A inst.toBoundedQuasiImplicationAlgebra] at hmem
    exact hd1 (hmem.trans h1_eq)
  · intro hemp
    have hmem : @ProperQIAFilter.principal A inst.toBoundedQuasiImplicationAlgebra
        (@diagQ (Fin 2) A inst 0 1) hd0' ∈ F.diagSet 0 1 :=
      @ProperQIAFilter.self_mem_principal A inst.toBoundedQuasiImplicationAlgebra
        (@diagQ (Fin 2) A inst 0 1) hd0'
    rw [hemp] at hmem
    exact Set.notMem_empty _ hmem

end Papers.arxiv_2511_16968
