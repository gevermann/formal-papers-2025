module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Menchón, Ricardo O. Rodriguez,
   "Twist-structures isomorphic to modal Nelson lattices", arXiv:2504.08109,
   https://arxiv.org/abs/2504.08109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08109.ModalHeyting
public import Papers.arxiv_2504_08109.Preliminaries
public import PaperLib.Logic.NonClassical.NelsonLattice
public import PaperLib.Logic.NonClassical.NelsonTwist

/-!
# Modal Nelson Lattices and Twist-Structure Representation

Section 4 (`\label{sec4}`, L451–826) and Example 1 / Figure 2 (`\label{fig2*}`, L646–759) of
`arXiv:2504.08109`: `ModalNelsonLattice`, `IsBoxRegularModalNelson`, `IsNormalModalNelson`,
`modalHeytingOfModalNelson`, `modalNelsonOfTwist`, `twistSubalgebraOfModalFilter`, `Fig2Nelson`,
`canonicalModalEquiv`, and `canonicalTwistHeytingEquiv`.
Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

open Order
open ResiduatedLattice (mul_mono)
open Order.FLewAlgebra (sneg sq_le_self pow_mono le_sneg_iff mul_sneg_le_bot bot_mul)
open Order.NelsonLattice (IdempotentHeyting sq_idem sneg_inf sneg_sneg inf_sq_eq_sq_mul_sq
  sup_sq_eq_sq_sup_sq sq_le_sq_of_sq_le sqSetoid sqSetoid_rel canonicalBooleanFilter
  canonicalFilter)

/-! ### Variety of Modal Nelson Residuated Lattices -/

/-- A modal Nelson residuated lattice (MN-lattice) is a Nelson lattice with unary operators
`mbox` ($\blacksquare$) and `mdiamond` ($\blacklozenge$) satisfying `(mN1)`–`(mN3)`. -/
class ModalNelsonLattice (A : Type*) extends NelsonLattice A where
  /-- The unary necessity operator $\blacksquare$. -/ mbox : A → A
  /-- The unary possibility operator $\blacklozenge$. -/ mdiamond : A → A
  /-- Interdefinability `(mN1)`: $\blacklozenge a = \sim \blacksquare \sim a$. -/
  mdiamond_eq : ∀ a : A, mdiamond a = sneg (mbox (sneg a))
  /-- Square congruence `(mN2)`. -/ sq_eq_imp_modal_sq_eq : ∀ a b : A,
    a ^ 2 = b ^ 2 → (mbox a) ^ 2 = (mbox b) ^ 2 ∧ (mdiamond a) ^ 2 = (mdiamond b) ^ 2
  /-- Interaction `(mN3)`: $(\blacksquare a \wedge \blacklozenge(\sim a^2 \wedge b))^2 = \bot$. -/
  mbox_inf_mdiamond_sq_eq_bot : ∀ a b : A, (mbox a ⊓ mdiamond (sneg (a ^ 2) ⊓ b)) ^ 2 = ⊥

private lemma inf_sneg_sq_eq_sq_of_inf_sq_eq_bot {A : Type*} [NelsonLattice A] {a b : A}
    (hab : (a ⊓ b) ^ 2 = ⊥) : (sneg (a ^ 2) ⊓ b) ^ 2 = b ^ 2 := by
  have hle2 : b ^ 2 ≤ (sneg (a ^ 2)) ^ 2 :=
    sq_le_sq_of_sq_le (le_sneg_iff.mpr (by rw [← inf_sq_eq_sq_mul_sq, hab]))
  refine le_antisymm (pow_mono inf_le_right 2) ?_
  rw [inf_sq_eq_sq_mul_sq]
  exact (by rw [← sq, sq_idem] : b ^ 2 = b ^ 2 * b ^ 2).le.trans (mul_mono hle2 le_rfl)

/-- Quasi-equation `(mN3')` implies equation `(mN3)` unconditionally in any Nelson lattice. -/
theorem modalNelson_quasiEq_imp_mN3 {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm3' : ∀ a b : A, (a ⊓ b) ^ 2 = ⊥ → (mbox a ⊓ mdiamond b) ^ 2 = ⊥) :
    ∀ a b : A, (mbox a ⊓ mdiamond (sneg (a ^ 2) ⊓ b)) ^ 2 = ⊥ := fun a b ↦ hm3' _ _ <| by
  rw [inf_sq_eq_sq_mul_sq, inf_sq_eq_sq_mul_sq]
  exact le_bot_iff.mp <| (mul_mono le_rfl <| mul_mono (sq_le_self _) le_rfl).trans
    (by rw [← mul_assoc, mul_sneg_le_bot, bot_mul])

/-- Under square-congruence of `mdiamond` from `(mN2)`, `(mN3)` is equivalent to `(mN3')`. -/
theorem modalNelson_mN3_iff_quasiEq {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm2d : ∀ x y : A, x ^ 2 = y ^ 2 → (mdiamond x) ^ 2 = (mdiamond y) ^ 2) :
    (∀ a b : A, (mbox a ⊓ mdiamond (sneg (a ^ 2) ⊓ b)) ^ 2 = ⊥) ↔
      (∀ a b : A, (a ⊓ b) ^ 2 = ⊥ → (mbox a ⊓ mdiamond b) ^ 2 = ⊥) :=
  ⟨fun hm3 a b hab ↦ by
    have hsq := (hm2d _ _ (inf_sneg_sq_eq_sq_of_inf_sq_eq_bot hab)).symm
    rw [inf_sq_eq_sq_mul_sq, hsq, ← inf_sq_eq_sq_mul_sq]; exact hm3 a b,
    modalNelson_quasiEq_imp_mN3 mbox mdiamond⟩

/-- Equivalence between `(mN2)` and `(mbox a)^2 = (mbox (a^2))^2 ∧ (mdiamond a)^2 =
(mdiamond (a^2))^2`. -/
theorem modalNelson_mN2_iff_sq {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A) :
    (∀ a b : A, a ^ 2 = b ^ 2 → (mbox a) ^ 2 = (mbox b) ^ 2 ∧
      (mdiamond a) ^ 2 = (mdiamond b) ^ 2) ↔ (∀ a : A, (mbox a) ^ 2 = (mbox (a ^ 2)) ^ 2) ∧
        (∀ a : A, (mdiamond a) ^ 2 = (mdiamond (a ^ 2)) ^ 2) :=
  ⟨fun h ↦ ⟨fun a ↦ (h a (a ^ 2) (sq_idem a).symm).1, fun a ↦ (h a (a ^ 2) (sq_idem a).symm).2⟩,
    fun ⟨hs, hd⟩ a b hab ↦ ⟨by rw [hs a, hab, ← hs b], by rw [hd a, hab, ← hd b]⟩⟩

namespace ModalNelsonLattice
section General
variable {A : Type*} [ModalNelsonLattice A]
theorem mbox_sq_eq_mbox_sq_of_sq_eq {a b : A} (h : a ^ 2 = b ^ 2) :
    (mbox a) ^ 2 = (mbox b) ^ 2 := (sq_eq_imp_modal_sq_eq a b h).1
theorem mdiamond_sq_eq {a b : A} (h : a ^ 2 = b ^ 2) :
    (mdiamond a) ^ 2 = (mdiamond b) ^ 2 := (sq_eq_imp_modal_sq_eq a b h).2
@[simp, grind =] theorem mbox_sq_idem (a : A) : (mbox (a ^ 2)) ^ 2 = (mbox a) ^ 2 :=
  mbox_sq_eq_mbox_sq_of_sq_eq (sq_idem a)
@[simp, grind =] theorem mdiamond_sq_idem (a : A) : (mdiamond (a ^ 2)) ^ 2 = (mdiamond a) ^ 2 :=
  mdiamond_sq_eq (sq_idem a)
@[simp, grind =] theorem sneg_mbox_eq_mdiamond_sneg (a : A) :
    sneg (mbox a) = mdiamond (sneg a) := by rw [mdiamond_eq, sneg_sneg]
@[simp, grind =] theorem sneg_mdiamond_eq_mbox_sneg (a : A) :
    sneg (mdiamond a) = mbox (sneg a) := by rw [mdiamond_eq, sneg_sneg]
/-- Quasi-equational modal interaction law `(mN3')` in any MN-lattice. -/
theorem mbox_inf_mdiamond_sq_eq_bot_of_inf_sq_eq_bot {a b : A} (h : (a ⊓ b) ^ 2 = ⊥) :
    (mbox a ⊓ mdiamond b) ^ 2 = ⊥ :=
  (modalNelson_mN3_iff_quasiEq (A := A) mbox mdiamond fun _ _ ↦ mdiamond_sq_eq).mp
    mbox_inf_mdiamond_sq_eq_bot a b h
@[simp, grind =] theorem mbox_inf_mdiamond_sneg_sq_eq_bot (a : A) :
    (mbox a ⊓ mdiamond (sneg a)) ^ 2 = ⊥ :=
  mbox_inf_mdiamond_sq_eq_bot_of_inf_sq_eq_bot <| le_bot_iff.mp <| by
    rw [inf_sq_eq_sq_mul_sq]; exact (mul_mono (sq_le_self a) (sq_le_self _)).trans
      (mul_sneg_le_bot a).le
@[simp, grind =] theorem mbox_sneg_inf_mdiamond_sq_eq_bot (a : A) :
    (mbox (sneg a) ⊓ mdiamond a) ^ 2 = ⊥ := by
  simpa only [sneg_sneg] using mbox_inf_mdiamond_sneg_sq_eq_bot (sneg a)
end General

/-- Construct a `ModalNelsonLattice` from `(mN1)`, `(mN2)`, and `(mN3')`. -/
@[expose, instance_reducible]
def ofQuasiEq {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm1 : ∀ a : A, mdiamond a = sneg (mbox (sneg a)))
    (hm2 : ∀ a b : A, a ^ 2 = b ^ 2 → (mbox a) ^ 2 = (mbox b) ^ 2 ∧
      (mdiamond a) ^ 2 = (mdiamond b) ^ 2)
    (hm3' : ∀ a b : A, (a ⊓ b) ^ 2 = ⊥ → (mbox a ⊓ mdiamond b) ^ 2 = ⊥) :
    ModalNelsonLattice A :=
  { toNelsonLattice := inferInstance, mbox, mdiamond, mdiamond_eq := hm1
    sq_eq_imp_modal_sq_eq := hm2
    mbox_inf_mdiamond_sq_eq_bot := modalNelson_quasiEq_imp_mN3 mbox mdiamond hm3' }
theorem ofQuasiEq_mbox {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A) (hm1 hm2 hm3' a) :
    @ModalNelsonLattice.mbox A (ofQuasiEq mbox mdiamond hm1 hm2 hm3') a = mbox a := by rfl
theorem ofQuasiEq_mdiamond {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm1 hm2 hm3' a) :
    @ModalNelsonLattice.mdiamond A (ofQuasiEq mbox mdiamond hm1 hm2 hm3') a = mdiamond a := by rfl
end ModalNelsonLattice

open ModalNelsonLattice (mbox mdiamond mdiamond_eq mbox_sq_eq_mbox_sq_of_sq_eq mdiamond_sq_eq)

/-! ### Homomorphisms, Isomorphisms, and Subalgebras -/

/-- Bundled homomorphism of modal Nelson lattices preserving `mbox` and `mdiamond`. -/
structure ModalNelsonHom (A B : Type*) [ModalNelsonLattice A] [ModalNelsonLattice B]
    extends NelsonHom A B where
  /-- Preservation of $\blacksquare$. -/ map_mbox' : ∀ a : A, toFun (mbox a) = mbox (toFun a)
  /-- Preservation of $\blacklozenge$. -/
  map_mdiamond' : ∀ a : A, toFun (mdiamond a) = mdiamond (toFun a)

namespace ModalNelsonHom
variable {A B C D : Type*} [ModalNelsonLattice A] [ModalNelsonLattice B]
  [ModalNelsonLattice C] [ModalNelsonLattice D]
instance instFunLike : FunLike (ModalNelsonHom A B) A B where
  coe f := f.toFun; coe_injective f g h := by
    obtain ⟨⟨_, _, _, _, _, _⟩, _, _⟩ := f; obtain ⟨⟨_, _, _, _, _, _⟩, _, _⟩ := g; congr
@[simp, grind =] theorem coe_mk (f : NelsonHom A B) (hb hd) : ⇑(mk f hb hd) = f := by rfl
@[ext] theorem ext {f g : ModalNelsonHom A B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
section Simp
variable (f : ModalNelsonHom A B)
@[simp, grind =] theorem coe_toNelsonHom : ⇑f.toNelsonHom = f := by rfl
@[simp, grind =] theorem toNelsonHom_apply (a) : f.toNelsonHom a = f a := by rfl
@[simp, grind =] theorem map_sup (a b) : f (a ⊔ b) = f a ⊔ f b := f.toNelsonHom.map_sup a b
@[simp, grind =] theorem map_inf (a b) : f (a ⊓ b) = f a ⊓ f b := f.toNelsonHom.map_inf a b
@[simp, grind =] theorem map_mul (a b) : f (a * b) = f a * f b := f.toNelsonHom.map_mul a b
@[simp, grind =] theorem map_himp (a b) : f (a ⇨ b) = f a ⇨ f b := f.toNelsonHom.map_himp a b
@[simp, grind =] theorem map_bot : f ⊥ = ⊥ := f.toNelsonHom.map_bot
@[simp, grind =] theorem map_top : f ⊤ = ⊤ := f.toNelsonHom.map_top
@[simp, grind =] theorem map_one : f 1 = 1 := f.toNelsonHom.map_one
@[simp, grind =] theorem map_sneg (a) : f (sneg a) = sneg (f a) := f.toNelsonHom.map_sneg a
@[simp, grind =] theorem map_pow (a) (n : ℕ) : f (a ^ n) = f a ^ n := f.toNelsonHom.map_pow a n
@[simp, grind =] theorem map_mbox (a) : f (mbox a) = mbox (f a) := f.map_mbox' a
@[simp, grind =] theorem map_mdiamond (a) : f (mdiamond a) = mdiamond (f a) := f.map_mdiamond' a
end Simp
/-- Construct a `ModalNelsonHom` from a `NelsonHom` preserving `mbox`. -/
def ofMbox (f : NelsonHom A B) (hb : ∀ a : A, f (mbox a) = mbox (f a)) : ModalNelsonHom A B :=
  ⟨f, hb, fun a ↦ by change f (mdiamond a) = mdiamond (f a); rw [ModalNelsonLattice.mdiamond_eq,
    ModalNelsonLattice.mdiamond_eq, f.map_sneg, hb, f.map_sneg]⟩
variable (A) in
/-- Identity homomorphism on a modal Nelson lattice. -/
protected def id : ModalNelsonHom A A := by
  refine ⟨⟨fun a ↦ a, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> rfl
instance instInhabited : Inhabited (ModalNelsonHom A A) := ⟨.id A⟩
@[simp, norm_cast, grind =] theorem coe_id : ⇑(ModalNelsonHom.id A) = _root_.id := by rfl
@[simp, grind =] theorem id_apply (a : A) : ModalNelsonHom.id A a = a := by rfl
/-- Composition of modal Nelson lattice homomorphisms. -/
def comp (g : ModalNelsonHom B C) (f : ModalNelsonHom A B) : ModalNelsonHom A C := by
  refine ⟨⟨fun a ↦ g (f a), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> simp
section Comp
variable (h : ModalNelsonHom C D) (g : ModalNelsonHom B C) (f : ModalNelsonHom A B)
@[simp, grind =] theorem coe_comp : ⇑(g.comp f) = g ∘ f := by rfl
@[simp, grind =] theorem comp_apply (a) : g.comp f a = g (f a) := by rfl
@[simp, grind =] theorem comp_assoc : (h.comp g).comp f = h.comp (g.comp f) := by rfl
@[simp, grind =] theorem comp_id : f.comp (ModalNelsonHom.id A) = f := by ext; rfl
@[simp, grind =] theorem id_comp : (ModalNelsonHom.id B).comp f = f := by ext; rfl
end Comp
end ModalNelsonHom

/-- Bundled isomorphism of modal Nelson lattices. -/
structure ModalNelsonEquiv (A B : Type*) [ModalNelsonLattice A] [ModalNelsonLattice B]
    extends NelsonEquiv A B where
  /-- Preservation of $\blacksquare$. -/ map_mbox' : ∀ a : A, toFun (mbox a) = mbox (toFun a)
  /-- Preservation of $\blacklozenge$. -/
  map_mdiamond' : ∀ a : A, toFun (mdiamond a) = mdiamond (toFun a)

namespace ModalNelsonEquiv
variable {A B C : Type*} [ModalNelsonLattice A] [ModalNelsonLattice B] [ModalNelsonLattice C]
theorem toNelsonEquiv_injective :
    Function.Injective (toNelsonEquiv : ModalNelsonEquiv A B → NelsonEquiv A B)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
instance instEquivLike : EquivLike (ModalNelsonEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ :=
    toNelsonEquiv_injective (EquivLike.coe_injective' e₁.toNelsonEquiv e₂.toNelsonEquiv h₁ h₂)
@[simp, grind =] theorem coe_mk (e : NelsonEquiv A B) (hb hd) : ⇑(mk e hb hd) = e := by rfl
@[ext] theorem ext {e₁ e₂ : ModalNelsonEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Reinterpret a modal Nelson isomorphism as a bundled `ModalNelsonHom`. -/
def toModalNelsonHom (e : ModalNelsonEquiv A B) : ModalNelsonHom A B :=
  ⟨e.toNelsonEquiv.toNelsonHom, e.map_mbox', e.map_mdiamond'⟩
/-- Underlying order isomorphism of a `ModalNelsonEquiv`. -/
def toOrderIso (e : ModalNelsonEquiv A B) : A ≃o B :=
  ⟨EquivLike.toEquiv e, e.toNelsonEquiv.map_le_map_iff⟩
section Simp
variable (e : ModalNelsonEquiv A B)
@[simp, grind =] theorem coe_toNelsonEquiv : ⇑e.toNelsonEquiv = e := by rfl
@[simp, grind =] theorem toNelsonEquiv_apply (a) : e.toNelsonEquiv a = e a := by rfl
@[simp, grind =] theorem coe_toModalNelsonHom : ⇑e.toModalNelsonHom = e := by rfl
theorem toModalNelsonHom_apply (a) : e.toModalNelsonHom a = e a := by rfl
@[simp, grind =] theorem map_sup (a b) : e (a ⊔ b) = e a ⊔ e b := e.toNelsonEquiv.map_sup a b
@[simp, grind =] theorem map_inf (a b) : e (a ⊓ b) = e a ⊓ e b := e.toNelsonEquiv.map_inf a b
@[simp, grind =] theorem map_mul (a b) : e (a * b) = e a * e b := e.toNelsonEquiv.map_mul a b
@[simp, grind =] theorem map_himp (a b) : e (a ⇨ b) = e a ⇨ e b := e.toNelsonEquiv.map_himp a b
@[simp, grind =] theorem map_bot : e ⊥ = ⊥ := e.toNelsonEquiv.map_bot
@[simp, grind =] theorem map_top : e ⊤ = ⊤ := e.toNelsonEquiv.map_top
@[simp, grind =] theorem map_sneg (a) : e (sneg a) = sneg (e a) := e.toNelsonEquiv.map_sneg a
@[simp, grind =] theorem map_pow (a) (n : ℕ) : e (a ^ n) = e a ^ n := e.toNelsonHom.map_pow a n
@[simp, grind =] theorem map_le_map_iff {a b} :
    e a ≤ e b ↔ a ≤ b := e.toNelsonEquiv.map_le_map_iff
@[simp, grind =] theorem map_mbox (a) : e (mbox a) = mbox (e a) := e.map_mbox' a
@[simp, grind =] theorem map_mdiamond (a) : e (mdiamond a) = mdiamond (e a) := e.map_mdiamond' a
/-- Inverse of a modal Nelson isomorphism. -/
protected def symm : ModalNelsonEquiv B A := by
  have hr : ∀ z : B, e (e.invFun z) = z := e.right_inv
  refine ⟨⟨⟨e.invFun, ?_, ?_, ?_, ?_, ?_⟩, e.toFun, e.right_inv, e.left_inv⟩, ?_, ?_⟩ <;>
    intros <;> exact EquivLike.injective e (by simp [hr])
@[simp, grind =] theorem symm_apply_apply (a) : e.symm (e a) = a := e.left_inv a
@[simp, grind =] theorem apply_symm_apply (b) : e (e.symm b) = b := e.right_inv b
@[simp, grind =] theorem symm_symm : e.symm.symm = e := by rfl
end Simp
variable (A) in
/-- Identity isomorphism on a modal Nelson lattice. -/
protected def refl : ModalNelsonEquiv A A := by
  refine ⟨⟨⟨fun a ↦ a, ?_, ?_, ?_, ?_, ?_⟩, fun a ↦ a, ?_, ?_⟩, ?_, ?_⟩ <;>
    (try intro _; try intro _) <;> rfl
@[simp, norm_cast, grind =] theorem coe_refl : ⇑(ModalNelsonEquiv.refl A) = _root_.id := by rfl
@[simp, grind =] theorem refl_apply (a : A) : ModalNelsonEquiv.refl A a = a := by rfl
/-- Transitive composition of modal Nelson isomorphisms. -/
protected def trans (e₁ : ModalNelsonEquiv A B) (e₂ : ModalNelsonEquiv B C) :
    ModalNelsonEquiv A C := by
  refine ⟨⟨⟨fun a ↦ e₂ (e₁ a), ?_, ?_, ?_, ?_, ?_⟩, fun c ↦ e₁.symm (e₂.symm c), ?_, ?_⟩,
    ?_, ?_⟩ <;> (try intro _; try intro _) <;> simp
section Trans
variable (e₁ : ModalNelsonEquiv A B) (e₂ : ModalNelsonEquiv B C)
@[simp, grind =] theorem coe_trans : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := by rfl
@[simp, grind =] theorem trans_apply (a) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl
@[simp, grind =] theorem symm_trans_apply (c) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := by rfl
end Trans
/-- Upgrade any bijective modal Nelson homomorphism to a modal Nelson isomorphism. -/
noncomputable def ofBijective (f : ModalNelsonHom A B) (hf : Function.Bijective f) :
    ModalNelsonEquiv A B :=
  let eqv := Equiv.ofBijective f hf
  ⟨⟨f.toNelsonHom, eqv.invFun, eqv.left_inv, eqv.right_inv⟩, f.map_mbox, f.map_mdiamond⟩
@[simp, grind =] theorem coe_ofBijective (f : ModalNelsonHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := by rfl
theorem ofBijective_apply (f : ModalNelsonHom A B) (hf : Function.Bijective f) (a) :
    ofBijective f hf a = f a := by rfl
end ModalNelsonEquiv

/-- Bundled subalgebra of a modal Nelson lattice closed under `mbox` and `mdiamond`. -/
structure ModalNelsonSubalgebra (A : Type*) [ModalNelsonLattice A]
    extends NelsonSubalgebra A where
  /-- Closure under $\blacksquare$. -/ mbox_mem' : ∀ ⦃a : A⦄, a ∈ carrier → mbox a ∈ carrier
  /-- Closure under $\blacklozenge$. -/
  mdiamond_mem' : ∀ ⦃a : A⦄, a ∈ carrier → mdiamond a ∈ carrier

namespace ModalNelsonSubalgebra
variable {A : Type*} [ModalNelsonLattice A]
instance instSetLike : SetLike (ModalNelsonSubalgebra A) A where
  coe S := S.carrier; coe_injective S T h := by
    obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := S; obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := T; congr
instance instPartialOrder : PartialOrder (ModalNelsonSubalgebra A) := .ofSetLike _
@[ext] theorem ext {S T : ModalNelsonSubalgebra A} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T :=
  SetLike.ext h
section Mem
variable (S : ModalNelsonSubalgebra A)
theorem top_mem : (⊤ : A) ∈ S := S.top_mem'
theorem bot_mem : (⊥ : A) ∈ S := S.bot_mem'
theorem sup_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S := S.sup_mem' ha hb
theorem inf_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := S.inf_mem' ha hb
theorem mul_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := S.mul_mem' ha hb
theorem himp_mem {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⇨ b ∈ S := S.himp_mem' ha hb
theorem sneg_mem {a : A} (ha : a ∈ S) : sneg a ∈ S :=
  FLewAlgebra.sneg_eq_himp_bot a ▸ S.himp_mem ha S.bot_mem
theorem mbox_mem {a : A} (ha : a ∈ S) : mbox a ∈ S := S.mbox_mem' ha
theorem mdiamond_mem {a : A} (ha : a ∈ S) : mdiamond a ∈ S := S.mdiamond_mem' ha
instance instFLewAlgebraCoe : FLewAlgebra S where
  toPartialOrder := PartialOrder.lift ((↑) : S → A) Subtype.coe_injective
  sup a b := ⟨a.1 ⊔ b.1, S.sup_mem a.2 b.2⟩; inf a b := ⟨a.1 ⊓ b.1, S.inf_mem a.2 b.2⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  top := ⟨⊤, S.top_mem⟩; le_top _ := le_top; bot := ⟨⊥, S.bot_mem⟩; bot_le _ := bot_le
  one := ⟨1, FLewAlgebra.one_eq_top (A := A) ▸ S.top_mem⟩
  mul a b := ⟨a.1 * b.1, S.mul_mem a.2 b.2⟩; himp a b := ⟨a.1 ⇨ b.1, S.himp_mem a.2 b.2⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _); one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _); mul_comm _ _ := Subtype.ext (mul_comm _ _)
  mul_le_iff_le_himp := CommResiduatedLattice.mul_le_iff_le_himp
  one_eq_top := Subtype.ext FLewAlgebra.one_eq_top
end Mem
section Val
variable {S : ModalNelsonSubalgebra A}
@[simp, norm_cast] theorem val_top : ((⊤ : S) : A) = ⊤ := by rfl
@[simp, norm_cast] theorem val_bot : ((⊥ : S) : A) = ⊥ := by rfl
@[simp, norm_cast] theorem val_one : ((1 : S) : A) = 1 := by rfl
@[simp, norm_cast] theorem val_sup (a b : S) : ((a ⊔ b : S) : A) = (a : A) ⊔ b := by rfl
@[simp, norm_cast] theorem val_inf (a b : S) : ((a ⊓ b : S) : A) = (a : A) ⊓ b := by rfl
@[simp, norm_cast] theorem val_mul (a b : S) : ((a * b : S) : A) = (a : A) * b := by rfl
@[simp, norm_cast] theorem val_himp (a b : S) : ((a ⇨ b : S) : A) = (a : A) ⇨ b := by rfl
@[simp, norm_cast] theorem val_sneg (a : S) : ((sneg a : S) : A) = sneg (a : A) := by
  rw [FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot, val_himp, val_bot]
@[simp, norm_cast] theorem val_pow (a : S) : ∀ n : ℕ, ((a ^ n : S) : A) = (a : A) ^ n
  | 0 => by rw [pow_zero, pow_zero, val_one]
  | n + 1 => by rw [pow_succ, pow_succ, val_mul, val_pow a n]
end Val
instance instNelsonLatticeCoe (S : ModalNelsonSubalgebra A) : NelsonLattice S where
  sneg_sneg _ := Subtype.ext (by simp)
  nelson_ax a b := Subtype.ext (by simp [NelsonLattice.nelson_ax a.1 b.1])
instance instModalNelsonLatticeCoe (S : ModalNelsonSubalgebra A) : ModalNelsonLattice S where
  mbox a := ⟨mbox a.1, S.mbox_mem a.2⟩; mdiamond a := ⟨mdiamond a.1, S.mdiamond_mem a.2⟩
  mdiamond_eq a := Subtype.ext (by simpa only [val_sneg] using ModalNelsonLattice.mdiamond_eq a.1)
  sq_eq_imp_modal_sq_eq a b hab :=
    have h := ModalNelsonLattice.sq_eq_imp_modal_sq_eq a.1 b.1
      (by simpa only [val_pow] using congr_arg Subtype.val hab)
    ⟨Subtype.ext (by simpa only [val_pow] using h.1),
      Subtype.ext (by simpa only [val_pow] using h.2)⟩
  mbox_inf_mdiamond_sq_eq_bot a b := Subtype.ext (by
    simpa only [val_pow, val_inf, val_sneg, val_bot] using
      ModalNelsonLattice.mbox_inf_mdiamond_sq_eq_bot a.1 b.1)
@[simp, norm_cast] theorem val_mbox {S : ModalNelsonSubalgebra A} (a : S) :
    ((mbox a : S) : A) = mbox (a : A) := by rfl
@[simp, norm_cast] theorem val_mdiamond {S : ModalNelsonSubalgebra A} (a : S) :
    ((mdiamond a : S) : A) = mdiamond (a : A) := by rfl
/-- Canonical inclusion homomorphism `S → A` of a `ModalNelsonSubalgebra`. -/
def subtype (S : ModalNelsonSubalgebra A) : ModalNelsonHom S A := by
  refine ⟨⟨Subtype.val, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> rfl
@[simp, grind =] theorem coe_subtype (S : ModalNelsonSubalgebra A) : ⇑S.subtype = Subtype.val :=
  by rfl
end ModalNelsonSubalgebra

/-! ### Regular and Normal Modal Nelson Lattices, Monotonicity, and Remark on `(mN3)` -/

/-- A modal Nelson lattice is $\blacksquare$-regular (RMN-lattice) if $\blacksquare(a \wedge b) =
\blacksquare a \wedge \blacksquare b$ (`(mN4)`). -/
def IsBoxRegularModalNelson (A : Type*) [ModalNelsonLattice A] : Prop :=
  ∀ a b : A, mbox (a ⊓ b) = mbox a ⊓ mbox b
theorem isBoxRegularModalNelson_def (A : Type*) [ModalNelsonLattice A] :
    IsBoxRegularModalNelson A = (∀ a b : A, mbox (a ⊓ b) = mbox a ⊓ mbox b) := by rfl
/-- Normal MN-lattice: $\blacksquare$-regular and $\blacksquare \top = \top$ (`(mN5)`). -/
def IsNormalModalNelson (A : Type*) [ModalNelsonLattice A] : Prop :=
  IsBoxRegularModalNelson A ∧ mbox (⊤ : A) = ⊤
theorem isNormalModalNelson_def (A : Type*) [ModalNelsonLattice A] :
    IsNormalModalNelson A = (IsBoxRegularModalNelson A ∧ mbox (⊤ : A) = ⊤) := by rfl

section Regular
variable {A : Type*} [ModalNelsonLattice A]
@[simp, grind =] theorem isBoxRegularModalNelson_iff :
    IsBoxRegularModalNelson A ↔ ∀ a b : A, mbox (a ⊓ b) = mbox a ⊓ mbox b := by rfl
theorem IsBoxRegularModalNelson.mbox_inf (h : IsBoxRegularModalNelson A) (a b : A) :
    mbox (a ⊓ b) = mbox a ⊓ mbox b := h a b
/-- Derived `(mN4')`: $\blacklozenge(a \vee b) = \blacklozenge a \vee \blacklozenge b$. -/
theorem IsBoxRegularModalNelson.mdiamond_sup (h : IsBoxRegularModalNelson A) (a b : A) :
    mdiamond (a ⊔ b) = mdiamond a ⊔ mdiamond b := by
  simp only [ModalNelsonLattice.mdiamond_eq, FLewAlgebra.sneg_sup, h.mbox_inf, sneg_inf]
@[simp, grind =] theorem isNormalModalNelson_iff :
    IsNormalModalNelson A ↔ IsBoxRegularModalNelson A ∧ mbox (⊤ : A) = ⊤ := by rfl
theorem IsNormalModalNelson.isBoxRegular (h : IsNormalModalNelson A) :
    IsBoxRegularModalNelson A := h.1
theorem IsNormalModalNelson.mbox_top (h : IsNormalModalNelson A) : mbox (⊤ : A) = ⊤ := h.2
theorem IsNormalModalNelson.mdiamond_bot (h : IsNormalModalNelson A) : mdiamond (⊥ : A) = ⊥ := by
  rw [ModalNelsonLattice.mdiamond_eq, FLewAlgebra.sneg_bot, h.mbox_top, FLewAlgebra.sneg_top]
/-- Congruence of `mbox` and `mdiamond` with respect to `sqSetoid A` (`(mN2)`). -/
theorem sqSetoid_modal_congr {a b : A} (h : (sqSetoid A).r a b) :
    (sqSetoid A).r (mbox a) (mbox b) ∧ (sqSetoid A).r (mdiamond a) (mdiamond b) := by
  simpa only [sqSetoid_rel] using ModalNelsonLattice.sq_eq_imp_modal_sq_eq a b (sqSetoid_rel.mp h)
end Regular

/-- Direct proof of `(mN6)` from `(mN2)` and `(mN4)`. -/
theorem regularModalNelson_mono_mN6 {A : Type*} [NelsonLattice A] (mbox : A → A)
    (hm2s : ∀ x y : A, x ^ 2 = y ^ 2 → (mbox x) ^ 2 = (mbox y) ^ 2)
    (hm4 : ∀ x y : A, mbox (x ⊓ y) = mbox x ⊓ mbox y) {a b : A} (h : a ^ 2 ≤ b) :
    (mbox a) ^ 2 ≤ mbox b := by
  have hle : a ^ 2 ≤ (a ⊓ b) ^ 2 := by
    simpa only [sq_idem] using pow_mono (le_inf (sq_le_self a) h) 2
  rw [hm2s a (a ⊓ b) (le_antisymm hle (pow_mono inf_le_left 2)), hm4]
  exact (sq_le_self _).trans inf_le_right

/-- Direct proof of `(mN7)` from `(mN1)`, `(mN2)`, and `(mN4)`. -/
theorem regularModalNelson_mono_mN7 {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm1 : ∀ x : A, mdiamond x = sneg (mbox (sneg x)))
    (hm2d : ∀ x y : A, x ^ 2 = y ^ 2 → (mdiamond x) ^ 2 = (mdiamond y) ^ 2)
    (hm4 : ∀ x y : A, mbox (x ⊓ y) = mbox x ⊓ mbox y) {a b : A}
    (h : (sneg a) ^ 2 ≤ sneg b) : (sneg (mbox a)) ^ 2 ≤ sneg (mbox b) := by
  have hle : (mdiamond (sneg a)) ^ 2 ≤ (mdiamond (sneg b)) ^ 2 := by
    rw [hm2d (sneg b) (sneg a ⊔ sneg b) (by rw [sup_sq_eq_sq_sup_sq,
      sup_eq_right.mpr (sq_le_sq_of_sq_le h)]), hm1 (sneg a ⊔ sneg b), FLewAlgebra.sneg_sup,
      hm4, sneg_inf, ← hm1, ← hm1, sup_sq_eq_sq_sup_sq]
    exact le_sup_left
  simpa only [hm1, sneg_sneg] using hle.trans (sq_le_self _)

/-- Lemma `\label{monotonicity_RMN}` `(mN6)` for $\blacksquare$-regular modal Nelson lattices. -/
theorem IsBoxRegularModalNelson.mono_mN6 {A : Type*} [ModalNelsonLattice A]
    (h : IsBoxRegularModalNelson A) {a b : A} (hab : a ^ 2 ≤ b) : (mbox a) ^ 2 ≤ mbox b :=
  regularModalNelson_mono_mN6 mbox (fun _ _ ↦ mbox_sq_eq_mbox_sq_of_sq_eq) h.mbox_inf hab
/-- Lemma `\label{monotonicity_RMN}` `(mN7)` for $\blacksquare$-regular modal Nelson lattices. -/
theorem IsBoxRegularModalNelson.mono_mN7 {A : Type*} [ModalNelsonLattice A]
    (h : IsBoxRegularModalNelson A) {a b : A} (hab : (sneg a) ^ 2 ≤ sneg b) :
    (sneg (mbox a)) ^ 2 ≤ sneg (mbox b) :=
  regularModalNelson_mono_mN7 mbox mdiamond mdiamond_eq (fun _ _ ↦ mdiamond_sq_eq) h.mbox_inf hab

/-- Remark (Section 4): `(mN1)`, `(mN2)`, and `(mN4)` imply both `(mN3')` and `(mN3)`. -/
theorem regularModalNelson_imp_mN3 {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm1 : ∀ x : A, mdiamond x = sneg (mbox (sneg x)))
    (hm2 : ∀ x y : A, x ^ 2 = y ^ 2 → (mbox x) ^ 2 = (mbox y) ^ 2 ∧
      (mdiamond x) ^ 2 = (mdiamond y) ^ 2)
    (hm4 : ∀ x y : A, mbox (x ⊓ y) = mbox x ⊓ mbox y) :
    (∀ a b : A, (a ⊓ b) ^ 2 = ⊥ → (mbox a ⊓ mdiamond b) ^ 2 = ⊥) ∧
      (∀ a b : A, (mbox a ⊓ mdiamond (sneg (a ^ 2) ⊓ b)) ^ 2 = ⊥) :=
  have hm3' : ∀ a b : A, (a ⊓ b) ^ 2 = ⊥ → (mbox a ⊓ mdiamond b) ^ 2 = ⊥ := fun a b hab ↦ by
    have hb := sq_le_sq_of_sq_le <| regularModalNelson_mono_mN6 mbox
      (fun _ _ h ↦ (hm2 _ _ h).1) hm4 <| le_sneg_iff.mpr
        (by rw [mul_comm, ← inf_sq_eq_sq_mul_sq, hab])
    rw [inf_sq_eq_sq_mul_sq, (hm2 b (b ^ 2) (sq_idem b).symm).2, hm1]
    exact le_bot_iff.mp <|
      (mul_mono (hb.trans (sq_le_self _)) (sq_le_self _)).trans (mul_sneg_le_bot _).le
  ⟨hm3', modalNelson_quasiEq_imp_mN3 mbox mdiamond hm3'⟩

/-- Construct a `ModalNelsonLattice` directly from `(mN1)`, `(mN2)`, and `(mN4)`. -/
@[expose, instance_reducible]
def ModalNelsonLattice.ofBoxRegular {A : Type*} [NelsonLattice A] (mbox mdiamond : A → A)
    (hm1 : ∀ x : A, mdiamond x = sneg (mbox (sneg x)))
    (hm2 : ∀ x y : A, x ^ 2 = y ^ 2 → (mbox x) ^ 2 = (mbox y) ^ 2 ∧
      (mdiamond x) ^ 2 = (mdiamond y) ^ 2)
    (hm4 : ∀ x y : A, mbox (x ⊓ y) = mbox x ⊓ mbox y) : ModalNelsonLattice A :=
  .ofQuasiEq mbox mdiamond hm1 hm2 (regularModalNelson_imp_mN3 mbox mdiamond hm1 hm2 hm4).1

/-! ### Skeleton Modal Heyting Algebra and Modal Twist-Structures -/

section TwistStructures
open ModalHeytingAlgebra (box diamond box_inf_diamond_eq_bot)
open NelsonTwist (ext fst_sneg snd_sneg fst_sq snd_sq fst_inf fst_bot)

/-- Lemma `\label{lemma Heytingfilter}`: `IdempotentHeyting A` carries a modal Heyting algebra
structure via $\Box^* a = (\blacksquare a)^2$ and $\Diamond^* a = (\blacklozenge a)^2$. -/
@[expose, instance_reducible]
def modalHeytingOfModalNelson (A : Type*) [ModalNelsonLattice A] :
    ModalHeytingAlgebra (IdempotentHeyting A) where
  toHeytingAlgebra := inferInstance
  box a := ⟨(mbox a.val) ^ 2, sq_idem _⟩; diamond a := ⟨(mdiamond a.val) ^ 2, sq_idem _⟩
  box_inf_diamond_compl_inf_eq_bot := (modalHeyting_eq_iff_quasiEq (H := IdempotentHeyting A)
    (fun a ↦ ⟨(mbox a.val) ^ 2, sq_idem _⟩) (fun a ↦ ⟨(mdiamond a.val) ^ 2, sq_idem _⟩)).mpr
    fun a b hab ↦ IdempotentHeyting.ext <| by
      rw [IdempotentHeyting.val_inf, IdempotentHeyting.val_bot, ← inf_sq_eq_sq_mul_sq]
      refine ModalNelsonLattice.mbox_inf_mdiamond_sq_eq_bot_of_inf_sq_eq_bot ?_
      rw [inf_sq_eq_sq_mul_sq, a.property, b.property]
      simpa only [IdempotentHeyting.val_inf, IdempotentHeyting.val_bot] using
        congr_arg IdempotentHeyting.val hab

/-- Scoped `ModalHeytingAlgebra` instance on `IdempotentHeyting A` for an MN-lattice `A`. -/
scoped instance instModalHeytingIdempotentHeyting (A : Type*) [ModalNelsonLattice A] :
    ModalHeytingAlgebra (IdempotentHeyting A) := modalHeytingOfModalNelson A
@[simp, grind =] theorem idempotent_box_val {A : Type*} [ModalNelsonLattice A]
    (a : IdempotentHeyting A) : (box a).val = (mbox a.val) ^ 2 := by rfl
@[simp, grind =] theorem idempotent_diamond_val {A : Type*} [ModalNelsonLattice A]
    (a : IdempotentHeyting A) : (diamond a).val = (mdiamond a.val) ^ 2 := by rfl

/-- Compatibility condition `(F)` for a Boolean filter $F$ on a modal Heyting algebra $H$:
if $a \wedge b = \bot$ and $a \vee b \in F$, then $\square a \vee \Diamond b \in F$. -/
def IsModalTwistFilter {H : Type*} [ModalHeytingAlgebra H] (F : BooleanFilter H) : Prop :=
  ∀ a b : H, a ⊓ b = ⊥ → a ⊔ b ∈ F → box a ⊔ diamond b ∈ F
theorem isModalTwistFilter_def {H : Type*} [ModalHeytingAlgebra H] (F : BooleanFilter H) :
    IsModalTwistFilter F = (∀ a b : H, a ⊓ b = ⊥ → a ⊔ b ∈ F → box a ⊔ diamond b ∈ F) := by rfl
@[simp, grind =] theorem isModalTwistFilter_iff {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) :
    IsModalTwistFilter F ↔ ∀ a b : H, a ⊓ b = ⊥ → a ⊔ b ∈ F → box a ⊔ diamond b ∈ F := Iff.rfl
/-- The full Boolean filter $\top$ trivially satisfies compatibility condition `(F)`. -/
theorem isModalTwistFilter_full (H : Type*) [ModalHeytingAlgebra H] :
    IsModalTwistFilter (fullBooleanFilter H) := fun _ _ _ _ ↦ BooleanFilter.mem_top _
scoped instance instFactIsModalTwistFull (H : Type*) [ModalHeytingAlgebra H] :
    Fact (IsModalTwistFilter (fullBooleanFilter H)) := ⟨isModalTwistFilter_full H⟩

/-- Construct a `ModalNelsonLattice` on `NelsonTwist F` whenever `F` satisfies `(F)`. -/
@[expose, instance_reducible]
def modalNelsonOfTwist {H : Type*} [ModalHeytingAlgebra H] (F : BooleanFilter H)
    (hF : IsModalTwistFilter F) : ModalNelsonLattice (NelsonTwist F) :=
  let hf := (isModalTwistFilter_iff F).mp hF
  let mb : NelsonTwist F → NelsonTwist F := fun p ↦ ⟨box p.fst, diamond p.snd,
    box_inf_diamond_eq_bot p.disjoint, hf p.fst p.snd p.disjoint p.sup_mem⟩
  let md : NelsonTwist F → NelsonTwist F := fun p ↦ ⟨diamond p.fst, box p.snd,
    inf_comm (a := box p.snd) _ ▸ box_inf_diamond_eq_bot (inf_comm (a := p.snd) _ ▸ p.disjoint),
    sup_comm (a := box p.snd) _ ▸ hf p.snd p.fst
      (inf_comm (a := p.snd) _ ▸ p.disjoint) (sup_comm (a := p.snd) _ ▸ p.sup_mem)⟩
  { toNelsonLattice := inferInstance, mbox := mb, mdiamond := md
    mdiamond_eq := fun _ ↦ by refine ext ?_ ?_ <;> simp [mb, md, fst_sneg, snd_sneg]
    sq_eq_imp_modal_sq_eq := fun a b hab ↦ by
      have hfst : a.fst = b.fst := by simpa [fst_sq] using congr_arg NelsonTwist.fst hab
      refine ⟨ext ?_ ?_, ext ?_ ?_⟩ <;> simp [fst_sq, snd_sq, mb, md, hfst]
    mbox_inf_mdiamond_sq_eq_bot := modalNelson_quasiEq_imp_mN3 mb md fun a b hab ↦ by
      have hfst : a.fst ⊓ b.fst = ⊥ := by
        simpa [fst_sq, fst_inf, fst_bot] using congr_arg NelsonTwist.fst hab
      refine ext ?_ ?_ <;> simp [fst_sq, snd_sq, mb, md, box_inf_diamond_eq_bot hfst] }

/-- Scoped `ModalNelsonLattice` instance on `NelsonTwist F` from `IsModalTwistFilter F`. -/
scoped instance instModalNelsonLatticeTwist {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) [Fact (IsModalTwistFilter F)] :
    ModalNelsonLattice (NelsonTwist F) := modalNelsonOfTwist F Fact.out
section TwistOps
variable {H : Type*} [ModalHeytingAlgebra H] {F : BooleanFilter H}
  (a : NelsonTwist F) [Fact (IsModalTwistFilter F)]
@[simp, grind =] theorem fst_twist_mbox : (mbox a).fst = box a.fst := by rfl
@[simp, grind =] theorem snd_twist_mbox : (mbox a).snd = diamond a.snd := by rfl
@[simp, grind =] theorem fst_twist_mdiamond : (mdiamond a).fst = diamond a.fst := by rfl
@[simp, grind =] theorem snd_twist_mdiamond : (mdiamond a).snd = box a.snd := by rfl
end TwistOps

/-- `\label{ModalHeyToModalNelson}`: full twist-structure `R(H)` is a modal Nelson lattice. -/
@[expose, instance_reducible]
def fullModalNelsonTwist (H : Type*) [ModalHeytingAlgebra H] :
    ModalNelsonLattice (NelsonTwist (fullBooleanFilter H)) :=
  modalNelsonOfTwist (fullBooleanFilter H) (isModalTwistFilter_full H)

/-- `\label{ModalHeyting-MN3}`: `NelsonTwist F` embeds in `NelsonTwist ⊤` under `(F)`. -/
def twistSubalgebraOfModalFilter {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) (hF : IsModalTwistFilter F) :
    ModalNelsonSubalgebra (NelsonTwist (fullBooleanFilter H)) :=
  let hle : F ≤ fullBooleanFilter H := le_top
  { toNelsonSubalgebra := NelsonTwist.subalgebraOfLe hle
    mbox_mem' a ha := (NelsonTwist.mem_subalgebraOfLe_iff hle).mpr <|
      hF a.fst a.snd a.disjoint ((NelsonTwist.mem_subalgebraOfLe_iff hle).mp ha)
    mdiamond_mem' a ha := (NelsonTwist.mem_subalgebraOfLe_iff hle).mpr <| by
      rw [fst_twist_mdiamond, snd_twist_mdiamond, sup_comm]
      exact hF a.snd a.fst (inf_comm (a := a.snd) _ ▸ a.disjoint)
        (sup_comm (a := a.snd) _ ▸ (NelsonTwist.mem_subalgebraOfLe_iff hle).mp ha) }
theorem mem_twistSubalgebraOfModalFilter_iff {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) (hF : IsModalTwistFilter F) {a : NelsonTwist (fullBooleanFilter H)} :
    a ∈ twistSubalgebraOfModalFilter F hF ↔ a.fst ⊔ a.snd ∈ F :=
  NelsonTwist.mem_subalgebraOfLe_iff (le_top : F ≤ fullBooleanFilter H)

/-- Modal Nelson isomorphism between `NelsonTwist F` and `twistSubalgebraOfModalFilter F hF`. -/
def twistSubalgebraEquiv {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) (hF : IsModalTwistFilter F) :
    let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
    ModalNelsonEquiv (NelsonTwist F) (twistSubalgebraOfModalFilter F hF) := by
  let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
  refine ⟨⟨⟨fun a ↦ ⟨⟨a.fst, a.snd, a.disjoint, BooleanFilter.mem_top _⟩,
        (mem_twistSubalgebraOfModalFilter_iff F hF).mpr a.sup_mem⟩,
      ?_, ?_, ?_, ?_, ?_⟩, fun b ↦ ⟨b.1.fst, b.1.snd, b.1.disjoint,
        (mem_twistSubalgebraOfModalFilter_iff F hF).mp b.2⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    (try intro _; try intro _) <;> first | exact ext rfl rfl | exact Subtype.ext (ext rfl rfl)

/-! ### Example 1, Figure 2: Nine-Element Centered Modal Nelson Twist -/

/-- The 9-element centered modal Nelson twist `R(Fig1Heyting)` from Figure 2. -/
abbrev Fig2Nelson : Type := NelsonTwist (fullBooleanFilter Fig1Heyting)
private lemma fig1_b_le {x : Fig1Heyting} (hx : x ≠ .bot) : Fig1Heyting.b ≤ x := by
  cases x with
  | bot => exact absurd rfl hx | b => exact le_rfl
  | a => exact fig1Diamond_nonmonotone_pairs.1.1 | c => exact fig1Diamond_nonmonotone_pairs.2.1
  | top => rw [← Fig1Heyting.top_eq]; exact le_top
private lemma fig1_inf_eq_bot_iff {x y : Fig1Heyting} : x ⊓ y = ⊥ ↔ x = .bot ∨ y = .bot := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [← Fig1Heyting.bot_eq]⟩
  by_contra hne; push Not at hne
  exact fig1Heyting_not_boolean.2 (by rw [show Fig1Heyting.b = .bot from Fig1Heyting.bot_eq ▸
    le_bot_iff.mp (h ▸ le_inf (fig1_b_le hne.1) (fig1_b_le hne.2)), ← Fig1Heyting.bot_eq,
    bot_sup_eq, compl_bot])
private def mkFig2 (x y : Fig1Heyting) (h : x = .bot ∨ y = .bot) : Fig2Nelson :=
  ⟨x, y, fig1_inf_eq_bot_iff.mpr h, BooleanFilter.mem_top _⟩

/-- Node `n1 = (⊥, ⊤)` in Figure 2. -/ def fig2n1 : Fig2Nelson := mkFig2 .bot .top (Or.inl rfl)
/-- Node `n2 = (⊥, c)` in Figure 2. -/ def fig2n2 : Fig2Nelson := mkFig2 .bot .c (Or.inl rfl)
/-- Node `n3 = (⊥, a)` in Figure 2. -/ def fig2n3 : Fig2Nelson := mkFig2 .bot .a (Or.inl rfl)
/-- Node `n4 = (⊥, b)` in Figure 2. -/ def fig2n4 : Fig2Nelson := mkFig2 .bot .b (Or.inl rfl)
/-- Fixed point `(⊥, ⊥)` in Figure 2. -/ def fig2n5 : Fig2Nelson := mkFig2 .bot .bot (Or.inl rfl)
/-- Node `n6 = (b, ⊥)` in Figure 2. -/ def fig2n6 : Fig2Nelson := mkFig2 .b .bot (Or.inr rfl)
/-- Node `n7 = (c, ⊥)` in Figure 2. -/ def fig2n7 : Fig2Nelson := mkFig2 .c .bot (Or.inr rfl)
/-- Node `n8 = (a, ⊥)` in Figure 2. -/ def fig2n8 : Fig2Nelson := mkFig2 .a .bot (Or.inr rfl)
/-- Node `n9 = (⊤, ⊥)` in Figure 2. -/ def fig2n9 : Fig2Nelson := mkFig2 .top .bot (Or.inr rfl)

/-- Explicit bijection between `Fig2Nelson` and `Fin 9`. -/
def fig2EquivFin9 : Fig2Nelson ≃ Fin 9 where
  toFun p := match p.fst, p.snd with
    | .bot, .top => 0 | .bot, .c => 1 | .bot, .a => 2 | .bot, .b => 3 | .bot, .bot => 4
    | .b, .bot => 5 | .c, .bot => 6 | .a, .bot => 7 | .top, .bot => 8 | _, _ => 4
  invFun
    | 0 => fig2n1 | 1 => fig2n2 | 2 => fig2n3 | 3 => fig2n4 | 4 => fig2n5
    | 5 => fig2n6 | 6 => fig2n7 | 7 => fig2n8 | 8 => fig2n9
  left_inv p := by
    obtain ⟨x, y, h, _⟩ := p; rcases fig1_inf_eq_bot_iff.mp h with rfl | rfl <;>
      [cases y; cases x] <;> exact ext rfl rfl
  right_inv i := by rcases i with ⟨n, hn⟩; match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega

/-- Scoped `Fintype` instance on the 9-element twist `Fig2Nelson`. -/
scoped instance instFintypeFig2Nelson : Fintype Fig2Nelson :=
  Fintype.ofEquiv (Fin 9) fig2EquivFin9.symm
/-- `Fig2Nelson` has exactly 9 elements. -/
theorem fig2Nelson_card : Fintype.card Fig2Nelson = 9 := by
  simpa using Fintype.card_congr fig2EquivFin9
/-- Every element of `Fig2Nelson` is one of the 9 Hasse-diagram nodes `fig2n1`–`fig2n9`. -/
theorem fig2Nelson_exhaustive (p : Fig2Nelson) :
    p = fig2n1 ∨ p = fig2n2 ∨ p = fig2n3 ∨ p = fig2n4 ∨ p = fig2n5 ∨
      p = fig2n6 ∨ p = fig2n7 ∨ p = fig2n8 ∨ p = fig2n9 := by
  obtain ⟨x, y, h, _⟩ := p; rcases fig1_inf_eq_bot_iff.mp h with rfl | rfl <;>
    [cases y; cases x] <;> simp [fig2n1, fig2n2, fig2n3, fig2n4, fig2n5, fig2n6, fig2n7, fig2n8,
      fig2n9, mkFig2]
/-- `fig2n5 = (⊥, ⊥)` is a simultaneous fixed point of `sneg`, `mbox`, and `mdiamond`. -/
theorem fig2n5_fixed_points :
    sneg fig2n5 = fig2n5 ∧ mbox fig2n5 = fig2n5 ∧ mdiamond fig2n5 = fig2n5 := by
  refine ⟨ext ?_ ?_, ext ?_ ?_, ext ?_ ?_⟩ <;> simp [fig2n5, mkFig2]
/-- All 9 necessity transitions $\blacksquare(x, y) = (\square x, \Diamond y)$ in Figure 2. -/
theorem fig2_mbox_table :
    mbox fig2n1 = fig2n1 ∧ mbox fig2n2 = fig2n3 ∧ mbox fig2n3 = fig2n4 ∧
    mbox fig2n4 = fig2n2 ∧ mbox fig2n5 = fig2n5 ∧ mbox fig2n6 = fig2n7 ∧
    mbox fig2n7 = fig2n8 ∧ mbox fig2n8 = fig2n8 ∧ mbox fig2n9 = fig2n7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ext ?_ ?_ <;>
    simp [fig2n1, fig2n2, fig2n3, fig2n4, fig2n5, fig2n6, fig2n7, fig2n8, fig2n9, mkFig2]
/-- All 9 possibility transitions $\blacklozenge(x, y) = (\Diamond x, \square y)$ in Figure 2. -/
theorem fig2_mdiamond_table :
    mdiamond fig2n1 = fig2n2 ∧ mdiamond fig2n2 = fig2n3 ∧ mdiamond fig2n3 = fig2n3 ∧
    mdiamond fig2n4 = fig2n2 ∧ mdiamond fig2n5 = fig2n5 ∧ mdiamond fig2n6 = fig2n7 ∧
    mdiamond fig2n7 = fig2n8 ∧ mdiamond fig2n8 = fig2n6 ∧ mdiamond fig2n9 = fig2n9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ext ?_ ?_ <;>
    simp [fig2n1, fig2n2, fig2n3, fig2n4, fig2n5, fig2n6, fig2n7, fig2n8, fig2n9, mkFig2]

/-! ### Canonical Representation -/

/-- Canonical filter `canonicalBooleanFilter A` satisfies `(F)` for any MN-lattice `A`. -/
theorem isModalTwistFilter_canonicalBooleanFilter (A : Type*) [ModalNelsonLattice A] :
    IsModalTwistFilter (canonicalBooleanFilter A) := by
  intro a b hab hmem
  have hinf_sq : (a.val ⊓ b.val) ^ 2 = ⊥ := by
    rw [inf_sq_eq_sq_mul_sq, a.property, b.property]
    simpa only [IdempotentHeyting.val_inf, IdempotentHeyting.val_bot] using
      congr_arg IdempotentHeyting.val hab
  obtain ⟨c, hc1, hc2⟩ := NelsonLattice.exists_sq_eq_and_sneg_sq_eq le_rfl hinf_sq <| by
    rw [show (⟨a.val ^ 2 ⊔ b.val ^ 2, _⟩ : IdempotentHeyting A) = a ⊔ b from
      IdempotentHeyting.ext (by simp only [IdempotentHeyting.val_sup, a.property, b.property])]
    exact NelsonLattice.mem_canonicalBooleanFilter_iff.mp hmem
  rw [NelsonLattice.mem_canonicalBooleanFilter_iff, NelsonLattice.mem_canonicalFilter_iff]
  exact ⟨mbox c, by rw [IdempotentHeyting.val_sup, idempotent_box_val, idempotent_diamond_val,
    ← mbox_sq_eq_mbox_sq_of_sq_eq hc1, ← mdiamond_sq_eq hc2,
    ModalNelsonLattice.sneg_mbox_eq_mdiamond_sneg, sup_sq_eq_sq_sup_sq]⟩
scoped instance instFactIsModalTwistCanonical (A : Type*) [ModalNelsonLattice A] :
    Fact (IsModalTwistFilter (canonicalBooleanFilter A)) :=
  ⟨isModalTwistFilter_canonicalBooleanFilter A⟩

/-- `\label{isomorfismo}`: `A` is isomorphic to `NelsonTwist (canonicalBooleanFilter A)`. -/
noncomputable def canonicalModalEquiv (A : Type*) [ModalNelsonLattice A] :
    ModalNelsonEquiv A (NelsonTwist (canonicalBooleanFilter A)) where
  toNelsonEquiv := NelsonTwist.canonicalEquiv A
  map_mbox' a := by
    change NelsonTwist.canonicalEquiv A (mbox a) = mbox (NelsonTwist.canonicalEquiv A a)
    exact ext (IdempotentHeyting.ext (by simp)) (IdempotentHeyting.ext (by simp))
  map_mdiamond' a := by
    change NelsonTwist.canonicalEquiv A (mdiamond a) = mdiamond (NelsonTwist.canonicalEquiv A a)
    exact ext (IdempotentHeyting.ext (by simp)) (IdempotentHeyting.ext (by simp))
@[simp, grind =] theorem fst_canonicalModalEquiv {A : Type*} [ModalNelsonLattice A] (a : A) :
    (canonicalModalEquiv A a).fst = ⟨a ^ 2, sq_idem a⟩ := NelsonTwist.fst_canonicalEquiv a
@[simp, grind =] theorem snd_canonicalModalEquiv {A : Type*} [ModalNelsonLattice A] (a : A) :
    (canonicalModalEquiv A a).snd = ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩ :=
  NelsonTwist.snd_canonicalEquiv a
@[simp, grind =] theorem canonicalModalEquiv_symm_fst_sq {A : Type*} [ModalNelsonLattice A]
    (p : NelsonTwist (canonicalBooleanFilter A)) :
    ((canonicalModalEquiv A).symm p) ^ 2 = p.fst.val := by
  have h := congr_arg (fun q ↦ q.fst.val) ((canonicalModalEquiv A).apply_symm_apply p)
  rwa [fst_canonicalModalEquiv] at h
@[simp, grind =] theorem canonicalModalEquiv_symm_sneg_sq {A : Type*} [ModalNelsonLattice A]
    (p : NelsonTwist (canonicalBooleanFilter A)) :
    (sneg ((canonicalModalEquiv A).symm p)) ^ 2 = p.snd.val := by
  have h := congr_arg (fun q ↦ q.snd.val) ((canonicalModalEquiv A).apply_symm_apply p)
  rwa [snd_canonicalModalEquiv] at h

/-- `\label{Canonicalmapping}`: `H` is isomorphic to `IdempotentHeyting (NelsonTwist F)`. -/
def canonicalTwistHeytingEquiv {H : Type*} [ModalHeytingAlgebra H]
    {F : BooleanFilter H} (hF : IsModalTwistFilter F) :
    let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
    ModalHeytingEquiv H (IdempotentHeyting (NelsonTwist F)) :=
  let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
  { toRelIso := NelsonTwist.heytingEquiv F
    map_box' := fun _ ↦ IdempotentHeyting.ext (ext (by simp) (by simp))
    map_diamond' := fun _ ↦ IdempotentHeyting.ext (ext (by simp) (by simp)) }
@[simp, grind =] theorem fst_val_canonicalTwistHeytingEquiv {H : Type*} [ModalHeytingAlgebra H]
    {F : BooleanFilter H} (hF : IsModalTwistFilter F) (a : H) :
    (canonicalTwistHeytingEquiv hF a).val.fst = a := NelsonTwist.fst_val_heytingEquiv F a
@[simp, grind =] theorem snd_val_canonicalTwistHeytingEquiv {H : Type*} [ModalHeytingAlgebra H]
    {F : BooleanFilter H} (hF : IsModalTwistFilter F) (a : H) :
    (canonicalTwistHeytingEquiv hF a).val.snd = aᶜ := NelsonTwist.snd_val_heytingEquiv F a
@[simp] theorem canonicalTwistHeytingEquiv_symm_apply {H : Type*} [ModalHeytingAlgebra H]
    {F : BooleanFilter H} (hF : IsModalTwistFilter F)
    (u : IdempotentHeyting (NelsonTwist F)) :
    let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
    (canonicalTwistHeytingEquiv hF).symm u = u.val.fst := by
  let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
  have h := congr_arg (fun v ↦ v.val.fst) ((canonicalTwistHeytingEquiv hF).apply_symm_apply u)
  rwa [fst_val_canonicalTwistHeytingEquiv] at h
/-- Under `canonicalTwistHeytingEquiv hF`, $a \in F \iff h(a) \in F^*$. -/
theorem canonicalTwistHeytingEquiv_mem_iff {H : Type*} [ModalHeytingAlgebra H]
    {F : BooleanFilter H} (hF : IsModalTwistFilter F) (a : H) :
    a ∈ F ↔ canonicalTwistHeytingEquiv hF a ∈ canonicalBooleanFilter (NelsonTwist F) :=
  (NelsonTwist.heytingEquiv_mem_canonical_iff F a).symm

end TwistStructures

end Papers.arxiv_2504_08109
