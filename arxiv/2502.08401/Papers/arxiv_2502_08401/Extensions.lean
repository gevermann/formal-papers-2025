module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selçuk Kayacan, "Presentations of Racks",
   arXiv:2502.08401 (v1), https://arxiv.org/abs/2502.08401. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.DynamicalCocycle

/-!
# Rack and Quandle Extensions via Dynamical Cocycles

Formalization of the rack extension results from Selçuk Kayacan, *Presentations of Racks*
(`arXiv:2502.08401v1`), built on the canonical dynamical cocycle extension theory in
`PaperLib.Algebra.Quandle.DynamicalCocycle`:

1. **Fiber cardinality invariance** (`lem_fiber_card_act`, `lem_fiber_card_eq_of_isConnected`):
   for a surjective rack homomorphism `f : X →◃ Y`, the fibers `f ⁻¹' {y₂}` and
   `f ⁻¹' {y₁ ◃ y₂}` have equal cardinality, and hence all fibers of `f` are equicardinal
   whenever `Y` is a connected rack.
2. **Dynamical cocycle extensions**: given a rack `Y`, a type `F`, and a family
   `α : Y → Y → F → F → F` whose fiber translations `j ↦ α y₁ y₂ i j` are bijective and which
   satisfies the dynamical cocycle identity, the product `Y ×_α F` (`Rack.DynamicalExt Y F α`)
   carries a `Rack` structure with `(y₁, i) ◃ (y₂, j) = (y₁ ◃ y₂, α y₁ y₂ i j)`. When `Y` is a
   quandle and `α y y i i = i` for all `y, i`, `Y ×_α F` is a `Quandle`.
3. **Recognition of equicardinal extensions**
   (`thm_surjective_same_fiber_card_is_dynamicalExt`,
   `thm_surjective_connected_base_is_dynamicalExt`,
   `thm_surjective_connected_quandle_is_dynamicalExt`): every surjective rack homomorphism
   `f : X →◃ Y` whose fibers all have the same cardinality—and in particular every surjective rack
   homomorphism onto a connected rack `Y`—exhibits `X` as a dynamical cocycle extension
   `Y ×_α F` over `Y`.
4. **Concrete finite witnesses**: explicit instantiations on the connected three-element dihedral
   quandle `Quandle.Dihedral 3` and the non-connected four-element dihedral quandle
   `Quandle.Dihedral 4` with `Quandle.dihedralFourDynamicalCocycle`.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_08401

open scoped Quandles

/-! ### Fiber Cardinality under Surjective Rack Homomorphisms -/

/-- For any surjective rack homomorphism `f : X →◃ Y` and any `y₁ y₂ : Y`, the fibers `f ⁻¹' {y₂}`
and `f ⁻¹' {y₁ ◃ y₂}` have equal cardinality. -/
theorem lem_fiber_card_act {X Y : Type*} [Rack X] [Rack Y]
    (f : X →◃ Y) (hf : Function.Surjective f) (y₁ y₂ : Y) :
    Cardinal.mk (f ⁻¹' {y₂}) = Cardinal.mk (f ⁻¹' {y₁ ◃ y₂}) :=
  Rack.card_fiber_act_eq f hf y₁ y₂

/-- For any surjective rack homomorphism `f : X →◃ Y` onto a connected rack `Y`, all fibers
`f ⁻¹' {y₁}` and `f ⁻¹' {y₂}` have equal cardinality. -/
theorem lem_fiber_card_eq_of_isConnected {X Y : Type*} [Rack X] [Rack Y]
    (hconn : Rack.IsConnected Y) (f : X →◃ Y) (hf : Function.Surjective f) (y₁ y₂ : Y) :
    Cardinal.mk (f ⁻¹' {y₁}) = Cardinal.mk (f ⁻¹' {y₂}) :=
  Rack.card_fiber_eq_of_isConnected hconn f hf y₁ y₂

/-! ### Dynamical Cocycle Extensions `Y ×_α F` -/

/-- Direct construction of the `Rack` structure on `Rack.DynamicalExt Y F α` from fiber-wise
bijectivity and the dynamical cocycle identity. -/
@[expose, instance_reducible] noncomputable def dynamicalExtRack {Y F : Type*} [Rack Y]
    (α : Y → Y → F → F → F)
    (hbij : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k)) :
    Rack (Rack.DynamicalExt Y F α) :=
  let _ : Rack.IsDynamicalCocycle Y F α := { bijective_act := hbij, cocycle := hcocycle }
  Rack.DynamicalExt.instRack

/-- Evaluation of the rack operation of `dynamicalExtRack` on pairs `⟨y₁, i⟩` and `⟨y₂, j⟩`. -/
@[simp] theorem dynamicalExtRack_act {Y F : Type*} [Rack Y] (α : Y → Y → F → F → F)
    (hbij : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k))
    (y₁ y₂ : Y) (i j : F) :
    @Shelf.act _ (dynamicalExtRack α hbij hcocycle).toShelf ⟨y₁, i⟩ ⟨y₂, j⟩ =
      ⟨y₁ ◃ y₂, α y₁ y₂ i j⟩ :=
  rfl

/-- Product-coordinate evaluation of `dynamicalExtRack`. -/
@[simp] theorem dynamicalExtRack_act_equivProd {Y F : Type*} [Rack Y] (α : Y → Y → F → F → F)
    (hbij : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k))
    (y₁ y₂ : Y) (i j : F) :
    Rack.DynamicalExt.equivProd Y F α
      (@Shelf.act _ (dynamicalExtRack α hbij hcocycle).toShelf ⟨y₁, i⟩ ⟨y₂, j⟩) =
      (y₁ ◃ y₂, α y₁ y₂ i j) :=
  rfl

/-- Existence of a `Rack` structure on `Rack.DynamicalExt Y F α` when each `α y₁ y₂ i` is
bijective and `α` satisfies the dynamical cocycle identity. -/
theorem prop_dynamicalExt_rack {Y F : Type*} [Rack Y] (α : Y → Y → F → F → F)
    (hbij : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k)) :
    Nonempty (Rack (Rack.DynamicalExt Y F α)) :=
  ⟨dynamicalExtRack α hbij hcocycle⟩

/-- Direct construction of the `Quandle` structure on `Rack.DynamicalExt Q F α` from fiber-wise
bijectivity, the dynamical cocycle identity, and diagonal idempotency. -/
@[expose, instance_reducible] noncomputable def dynamicalExtQuandle {Q F : Type*} [Quandle Q]
    (α : Q → Q → F → F → F)
    (hbij : ∀ y₁ y₂ : Q, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Q, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k))
    (hidem : ∀ y : Q, ∀ i : F, α y y i i = i) :
    Quandle (Rack.DynamicalExt Q F α) :=
  let _ : Quandle.IsDynamicalCocycle Q F α :=
    { bijective_act := hbij, cocycle := hcocycle, diag_idem := hidem }
  Rack.DynamicalExt.instQuandle

/-- Evaluation of the quandle operation of `dynamicalExtQuandle` on pairs `⟨y₁, i⟩` and
`⟨y₂, j⟩`. -/
@[simp] theorem dynamicalExtQuandle_act {Q F : Type*} [Quandle Q] (α : Q → Q → F → F → F)
    (hbij : ∀ y₁ y₂ : Q, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Q, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k))
    (hidem : ∀ y : Q, ∀ i : F, α y y i i = i)
    (y₁ y₂ : Q) (i j : F) :
    @Shelf.act _ (dynamicalExtQuandle α hbij hcocycle hidem).toShelf ⟨y₁, i⟩ ⟨y₂, j⟩ =
      ⟨y₁ ◃ y₂, α y₁ y₂ i j⟩ :=
  rfl

/-- Existence of a `Quandle` structure on `Rack.DynamicalExt Q F α` when `Q` is a quandle, `α`
satisfies the dynamical rack cocycle conditions, and `α y y i i = i` for all `y` and `i`. -/
theorem prop_dynamicalExt_quandle {Q F : Type*} [Quandle Q] (α : Q → Q → F → F → F)
    (hbij : ∀ y₁ y₂ : Q, ∀ i : F, Function.Bijective (α y₁ y₂ i))
    (hcocycle : ∀ y₁ y₂ y₃ : Q, ∀ i j k : F,
      α y₁ (Rack.innerAut y₂ y₃) i (α y₂ y₃ j k) =
        α (Rack.innerAut y₁ y₂) (Rack.innerAut y₁ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k))
    (hidem : ∀ y : Q, ∀ i : F, α y y i i = i) :
    Nonempty (Quandle (Rack.DynamicalExt Q F α)) :=
  ⟨dynamicalExtQuandle α hbij hcocycle hidem⟩

/-! ### Recognition of Surjective Extensions with Equicardinal Fibers -/

universe u v

/-- Any surjective rack homomorphism `f : X →◃ Y` whose fibers all have the same cardinality
exhibits `X` as a dynamical cocycle extension `Y ×_α F` over `Y`. -/
theorem thm_surjective_same_fiber_card_is_dynamicalExt
    {X : Type u} {Y : Type v} [Rack X] [Rack Y]
    (f : X →◃ Y) (hf : Function.Surjective f)
    (hcard : ∀ y₁ y₂ : Y, Cardinal.mk (f ⁻¹' {y₁}) = Cardinal.mk (f ⁻¹' {y₂})) :
    ∃ (F : Type u) (α : Y → Y → F → F → F) (_ : Rack.IsDynamicalCocycle Y F α)
      (e : X ≃◃ Rack.DynamicalExt Y F α), ∀ x : X, (e x).base = f x :=
  Rack.exists_dynamicalExt_of_surjective_of_same_fiber_card f hf hcard

/-- Any surjective rack homomorphism `f : X →◃ Y` onto a connected rack `Y` exhibits `X` as a
dynamical cocycle extension `Y ×_α F` over `Y`. -/
theorem thm_surjective_connected_base_is_dynamicalExt
    {X : Type u} {Y : Type v} [Rack X] [Rack Y]
    (hconn : Rack.IsConnected Y) (f : X →◃ Y) (hf : Function.Surjective f) :
    ∃ (F : Type u) (α : Y → Y → F → F → F) (_ : Rack.IsDynamicalCocycle Y F α)
      (e : X ≃◃ Rack.DynamicalExt Y F α), ∀ x : X, (e x).base = f x :=
  thm_surjective_same_fiber_card_is_dynamicalExt f hf
    (lem_fiber_card_eq_of_isConnected hconn f hf)

/-- When `X` and `Y` are quandles and `f : X →◃ Y` is a surjective homomorphism onto a connected
quandle `Y`, the resulting dynamical cocycle `α` satisfies diagonal idempotency and therefore
makes `Y ×_α F` a quandle extension of `Y`. -/
theorem thm_surjective_connected_quandle_is_dynamicalExt
    {X : Type u} {Y : Type v} [Quandle X] [Quandle Y]
    (hconn : Rack.IsConnected Y) (f : X →◃ Y) (hf : Function.Surjective f) :
    ∃ (F : Type u) (α : Y → Y → F → F → F) (_ : Quandle.IsDynamicalCocycle Y F α)
      (e : X ≃◃ Rack.DynamicalExt Y F α), ∀ x : X, (e x).base = f x := by
  obtain ⟨F, α, hα, e, he⟩ := thm_surjective_connected_base_is_dynamicalExt hconn f hf
  refine ⟨F, α, ⟨fun y i ↦ ?_⟩, e, he⟩
  have hfix : e (e.symm ⟨y, i⟩ ◃ e.symm ⟨y, i⟩) = e (e.symm ⟨y, i⟩) := by
    rw [Quandle.fix]
  rw [e.map_act, e.apply_symm_apply] at hfix
  exact congrArg Rack.DynamicalExt.fiber hfix

/-! ### Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate witness on the connected three-element dihedral quandle `Quandle.Dihedral 3`:
applying `thm_surjective_connected_quandle_is_dynamicalExt` to the first projection
`Quandle.Dihedral 3 × Shelf.Trivial (ZMod 2) →◃ Quandle.Dihedral 3` yields a dynamical quandle
cocycle extension over `Quandle.Dihedral 3` with nontrivial two-element fiber `F`. -/
theorem witness_connected_dihedralThree_is_dynamicalExt :
    ∃ (F : Type) (_ : Nontrivial F) (α : Quandle.Dihedral 3 → Quandle.Dihedral 3 → F → F → F)
      (_ : Quandle.IsDynamicalCocycle (Quandle.Dihedral 3) F α)
      (e : Quandle.Dihedral 3 × Shelf.Trivial (ZMod 2) ≃◃
        Rack.DynamicalExt (Quandle.Dihedral 3) F α),
      ∀ x, (e x).base = x.1 := by
  have hconn : Rack.IsConnected (Quandle.Dihedral 3) :=
    Quandle.isConnected_dihedral_of_odd ⟨1, rfl⟩
  let f : Quandle.Dihedral 3 × Shelf.Trivial (ZMod 2) →◃ Quandle.Dihedral 3 :=
    ShelfHom.fst (Quandle.Dihedral 3) (Shelf.Trivial (ZMod 2))
  have hf : Function.Surjective f := fun y ↦ ⟨(y, Shelf.Trivial.ofVal 0), rfl⟩
  obtain ⟨F, α, hα, e, he⟩ := thm_surjective_connected_quandle_is_dynamicalExt hconn f hf
  have hnt : Nontrivial F := by
    refine ⟨⟨(e (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 0)).fiber,
      (e (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 1)).fiber, fun hfib ↦ ?_⟩⟩
    have heq : e (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 0) =
        e (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 1) :=
      Rack.DynamicalExt.ext
        ((he (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 0)).trans
          (he (Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ofVal 1)).symm) hfib
    have hinj := Prod.ext_iff.mp (e.injective heq)
    exact zero_ne_one (congrArg Shelf.Trivial.val hinj.2)
  exact ⟨F, hnt, α, hα, e, he⟩

/-- Non-degenerate witness on the non-connected four-element dihedral quandle `Quandle.Dihedral 4`:
even though `Quandle.Dihedral 4` is not connected, the projection `Rack.DynamicalExt.fstHom` of
the non-split extension along `Quandle.dihedralFourDynamicalCocycle` has equicardinal fibers of
size `2`, so `thm_surjective_same_fiber_card_is_dynamicalExt` still recognizes it as a dynamical
cocycle extension. -/
theorem witness_dihedralFour_dynamicalExt :
    ¬ Rack.IsConnected (Quandle.Dihedral 4) ∧
      ∃ (F : Type) (_ : Nontrivial F) (α : Quandle.Dihedral 4 → Quandle.Dihedral 4 → F → F → F)
        (_ : Rack.IsDynamicalCocycle (Quandle.Dihedral 4) F α)
        (e : Rack.DynamicalExt (Quandle.Dihedral 4) (ZMod 2)
          Quandle.dihedralFourDynamicalCocycle ≃◃ Rack.DynamicalExt (Quandle.Dihedral 4) F α),
        ∀ p, (e p).base = p.base := by
  refine ⟨Quandle.not_isConnected_dihedral_four, ?_⟩
  let f := Rack.DynamicalExt.fstHom (Quandle.Dihedral 4) (ZMod 2)
    Quandle.dihedralFourDynamicalCocycle
  have hf : Function.Surjective f :=
    Rack.DynamicalExt.surjective_fstHom (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourDynamicalCocycle
  have hcard : ∀ y₁ y₂ : Quandle.Dihedral 4,
      Cardinal.mk (f ⁻¹' {y₁}) = Cardinal.mk (f ⁻¹' {y₂}) := fun y₁ y₂ ↦
    (Rack.DynamicalExt.card_fiber_fstHom (Quandle.Dihedral 4) (ZMod 2)
      Quandle.dihedralFourDynamicalCocycle y₁).trans
      (Rack.DynamicalExt.card_fiber_fstHom (Quandle.Dihedral 4) (ZMod 2)
        Quandle.dihedralFourDynamicalCocycle y₂).symm
  obtain ⟨F, α, hα, e, he⟩ := thm_surjective_same_fiber_card_is_dynamicalExt f hf hcard
  have hnt : Nontrivial F := by
    refine ⟨⟨(e ⟨Quandle.Dihedral.ofZMod 0, 0⟩).fiber,
      (e ⟨Quandle.Dihedral.ofZMod 0, 1⟩).fiber, fun hfib ↦ ?_⟩⟩
    have heq : e ⟨Quandle.Dihedral.ofZMod 0, 0⟩ = e ⟨Quandle.Dihedral.ofZMod 0, 1⟩ :=
      Rack.DynamicalExt.ext
        ((he ⟨Quandle.Dihedral.ofZMod 0, 0⟩).trans (he ⟨Quandle.Dihedral.ofZMod 0, 1⟩).symm)
        hfib
    exact zero_ne_one (congrArg Rack.DynamicalExt.fiber (e.injective heq))
  exact ⟨F, hnt, α, hα, e, he⟩

end Papers.arxiv_2502_08401

end
