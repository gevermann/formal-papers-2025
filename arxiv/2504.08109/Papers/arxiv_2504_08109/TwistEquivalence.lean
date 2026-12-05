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

public import Papers.arxiv_2504_08109.ModalNelson
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Categorical Equivalence Between Modal Nelson Lattices and Twist Pairs

Formalizes Section 4 (`\label{sec4}`, lines 827–872, Figure `\label{fig:comm-diagrams}`) of
Paula Menchón and Ricardo O. Rodriguez, *Twist-structures isomorphic to modal Nelson lattices*
(`arXiv:2504.08109`, `articuloversionfinal__1_.tex`): categories `ModalNelsonCat` ($\mathbb{MN}$)
and `ModalTwistCat` ($\mathbb{TW}$), functors `functorF` ($\mathbf{F}$) and `functorE`
($\mathbf{E}$), natural isomorphisms `alphaIso` ($\alpha_{\mathbf{N}}$) and `betaIso` ($\beta_P$),
commutativity diagrams `fig_comm_left` and `fig_comm_right`, and `nelsonTwistEquivalence`.
Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

open CategoryTheory Order
open Order.FLewAlgebra (sneg)
open Order.NelsonLattice (IdempotentHeyting sq_idem canonicalBooleanFilter)
open ModalHeytingAlgebra (box diamond)
open ModalNelsonLattice (mbox mdiamond)

universe u

/-! ### Category $\mathbb{MN}$ of Modal Nelson Residuated Lattices -/

/-- Bundled category $\mathbb{MN}$ of modal Nelson residuated lattices and homomorphisms. -/
structure ModalNelsonCat where
  /-- Underlying modal Nelson residuated lattice carrier. -/ carrier : Type u
  /-- Modal Nelson residuated lattice instance on `carrier`. -/
  [str : ModalNelsonLattice carrier]
attribute [local instance] ModalNelsonCat.str

namespace ModalNelsonCat
instance instCoeSort : CoeSort ModalNelsonCat.{u} (Type u) := ⟨ModalNelsonCat.carrier⟩
attribute [coe] ModalNelsonCat.carrier
/-- Bundle a modal Nelson residuated lattice as an object of `ModalNelsonCat.{u}`. -/
abbrev of (N : Type u) [ModalNelsonLattice N] : ModalNelsonCat.{u} := ⟨N⟩

/-- Morphisms in `ModalNelsonCat.{u}`. -/
@[ext] structure Hom (N₁ N₂ : ModalNelsonCat.{u}) where
  /-- Underlying modal Nelson homomorphism. -/ hom' : ModalNelsonHom N₁ N₂

instance instCategory : Category ModalNelsonCat.{u} where
  Hom N₁ N₂ := Hom N₁ N₂; id N := ⟨ModalNelsonHom.id N⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp _ := Hom.ext (ModalNelsonHom.comp_id _); comp_id _ := Hom.ext (ModalNelsonHom.id_comp _)
  assoc f g h := Hom.ext (ModalNelsonHom.comp_assoc h.hom' g.hom' f.hom').symm

instance instConcreteCategory : ConcreteCategory ModalNelsonCat.{u} (ModalNelsonHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := ModalNelsonHom.id_apply _; comp_apply _ _ _ := ModalNelsonHom.comp_apply _ _ _

/-- Underlying `ModalNelsonHom` of a morphism in `ModalNelsonCat.{u}`. -/
abbrev Hom.hom {N₁ N₂ : ModalNelsonCat.{u}} (f : Hom N₁ N₂) : ModalNelsonHom N₁ N₂ := f.hom'
/-- Bundle a `ModalNelsonHom` as a morphism in `ModalNelsonCat.{u}`. -/
abbrev ofHom {N₁ N₂ : Type u} [ModalNelsonLattice N₁] [ModalNelsonLattice N₂]
    (f : ModalNelsonHom N₁ N₂) : of N₁ ⟶ of N₂ := Hom.mk f

@[ext] theorem hom_ext {N₁ N₂ : ModalNelsonCat.{u}} {f g : N₁ ⟶ N₂} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf
@[simp] theorem hom_id (N : ModalNelsonCat.{u}) :
    (𝟙 N : N ⟶ N).hom = ModalNelsonHom.id N := by rfl
@[simp] theorem hom_comp {N₁ N₂ N₃ : ModalNelsonCat.{u}} (f : N₁ ⟶ N₂) (g : N₂ ⟶ N₃) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp] theorem hom_ofHom {N₁ N₂ : Type u} [ModalNelsonLattice N₁] [ModalNelsonLattice N₂]
    (f : ModalNelsonHom N₁ N₂) : (ofHom f).hom = f := by rfl

/-- Construct a categorical isomorphism in `ModalNelsonCat.{u}` from a `ModalNelsonEquiv`. -/
def Iso.mk {N₁ N₂ : ModalNelsonCat.{u}} (e : ModalNelsonEquiv N₁ N₂) : N₁ ≅ N₂ where
  hom := ofHom e.toModalNelsonHom; inv := ofHom e.symm.toModalNelsonHom
  hom_inv_id := hom_ext (ModalNelsonHom.ext fun x ↦ by
    change (e.symm.toModalNelsonHom.comp e.toModalNelsonHom) x = ModalNelsonHom.id N₁ x; simp)
  inv_hom_id := hom_ext (ModalNelsonHom.ext fun y ↦ by
    change (e.toModalNelsonHom.comp e.symm.toModalNelsonHom) y = ModalNelsonHom.id N₂ y; simp)

@[simp] theorem Iso.mk_hom {N₁ N₂ : ModalNelsonCat.{u}} (e : ModalNelsonEquiv N₁ N₂) :
    (Iso.mk e).hom.hom = e.toModalNelsonHom := by rfl
@[simp] theorem Iso.mk_inv {N₁ N₂ : ModalNelsonCat.{u}} (e : ModalNelsonEquiv N₁ N₂) :
    (Iso.mk e).inv.hom = e.symm.toModalNelsonHom := by rfl

/-- Extract a `ModalNelsonEquiv` from an isomorphism in `ModalNelsonCat.{u}`. -/
noncomputable def equivOfIso {N₁ N₂ : ModalNelsonCat.{u}} (e : N₁ ≅ N₂) :
    ModalNelsonEquiv N₁ N₂ :=
  ModalNelsonEquiv.ofBijective e.hom.hom
    ⟨fun _ _ hxy ↦ by
      have h := congr_arg (fun z ↦ e.inv.hom z) hxy
      simpa [← ModalNelsonHom.comp_apply, ← hom_comp, e.hom_inv_id] using h,
     fun y ↦ ⟨e.inv.hom y, by
       rw [← ModalNelsonHom.comp_apply, ← hom_comp, e.inv_hom_id, hom_id,
         ModalNelsonHom.id_apply]⟩⟩
end ModalNelsonCat

/-! ### Category $\mathbb{TW}$ of Modal Heyting Algebras with `(F)`-Filters -/

/-- Bundled category $\mathbb{TW}$ of pairs $(\mathbf{M}, F)$ where $\mathbf{M}$ is a modal
Heyting algebra and $F$ is a Boolean filter satisfying condition `(F)`. -/
structure ModalTwistCat where
  /-- Underlying modal Heyting algebra carrier. -/ carrier : Type u
  /-- Modal Heyting algebra instance on `carrier`. -/
  [str : ModalHeytingAlgebra carrier]
  /-- Boolean filter on `carrier`. -/ filter : BooleanFilter carrier
  /-- Compatibility condition `(F)` relating `filter` and the modal operators. -/
  isModalTwist : IsModalTwistFilter filter
attribute [local instance] ModalTwistCat.str

/-- Scoped `Fact` witness exposing `P.isModalTwist` for `NelsonTwist P.filter`. -/
scoped instance instFactIsModalTwist (P : ModalTwistCat.{u}) :
    Fact (IsModalTwistFilter P.filter) := ⟨P.isModalTwist⟩

namespace ModalTwistCat
instance instCoeSort : CoeSort ModalTwistCat.{u} (Type u) := ⟨ModalTwistCat.carrier⟩
attribute [coe] ModalTwistCat.carrier
/-- Bundle a modal Heyting algebra and `(F)`-filter as an object of `ModalTwistCat.{u}`. -/
abbrev of (H : Type u) [ModalHeytingAlgebra H] (F : BooleanFilter H)
    (hF : IsModalTwistFilter F) : ModalTwistCat.{u} := ⟨H, F, hF⟩

/-- Morphisms in `ModalTwistCat.{u}`: modal Heyting homomorphisms satisfying
$h[F_1] \subseteq F_2$. -/
@[ext] structure Hom (P₁ P₂ : ModalTwistCat.{u}) where
  /-- Underlying modal Heyting homomorphism. -/ hom' : ModalHeytingHom P₁ P₂
  /-- Filter preservation condition $F_1 \le h^{-1}(F_2)$. -/
  filter_le' : P₁.filter ≤ P₂.filter.comap hom'.toHeytingHom

instance Hom.instFunLike {P₁ P₂ : ModalTwistCat.{u}} : FunLike (Hom P₁ P₂) P₁ P₂ where
  coe f := f.hom'; coe_injective _ _ h := Hom.ext (ModalHeytingHom.ext (congr_fun h))
/-- Underlying `ModalHeytingHom` of a morphism in `ModalTwistCat.{u}`. -/
abbrev Hom.hom {P₁ P₂ : ModalTwistCat.{u}} (f : Hom P₁ P₂) : ModalHeytingHom P₁ P₂ := f.hom'
/-- Filter preservation $F_1 \le h^{-1}(F_2)$ for a morphism in `ModalTwistCat.{u}`. -/
theorem Hom.filter_le {P₁ P₂ : ModalTwistCat.{u}} (f : Hom P₁ P₂) :
    P₁.filter ≤ P₂.filter.comap f.hom.toHeytingHom := f.filter_le'
/-- Image-filter membership $a \in F_1 \implies h(a) \in F_2$. -/
theorem Hom.map_mem {P₁ P₂ : ModalTwistCat.{u}} (f : Hom P₁ P₂) {a : P₁}
    (ha : a ∈ P₁.filter) : f.hom a ∈ P₂.filter := BooleanFilter.mem_comap.mp (f.filter_le ha)

instance instCategory : Category ModalTwistCat.{u} where
  Hom P₁ P₂ := Hom P₁ P₂
  id P := ⟨ModalHeytingHom.id P, fun _ ha ↦ by
    simpa [BooleanFilter.mem_comap, ModalHeytingHom.toHeytingHom_apply,
      ModalHeytingHom.id_apply] using ha⟩
  comp f g := ⟨g.hom'.comp f.hom', fun _ ha ↦ by
    rw [BooleanFilter.mem_comap, ModalHeytingHom.toHeytingHom_apply, ModalHeytingHom.comp_apply]
    exact g.map_mem (f.map_mem ha)⟩
  id_comp _ := Hom.ext (ModalHeytingHom.comp_id _)
  comp_id _ := Hom.ext (ModalHeytingHom.id_comp _)
  assoc f g h := Hom.ext (ModalHeytingHom.comp_assoc h.hom' g.hom' f.hom').symm

instance instConcreteCategory : ConcreteCategory ModalTwistCat.{u} Hom where
  hom := _root_.id; ofHom := _root_.id; hom_ofHom _ := rfl; ofHom_hom _ := rfl
  id_apply _ := ModalHeytingHom.id_apply _; comp_apply _ _ _ := ModalHeytingHom.comp_apply _ _ _

/-- Bundle a filter-preserving `ModalHeytingHom` as a morphism in `ModalTwistCat.{u}`. -/
abbrev ofHom {P₁ P₂ : ModalTwistCat.{u}} (f : ModalHeytingHom P₁ P₂)
    (hf : P₁.filter ≤ P₂.filter.comap f.toHeytingHom) : P₁ ⟶ P₂ := Hom.mk f hf

@[ext] theorem hom_ext {P₁ P₂ : ModalTwistCat.{u}} {f g : P₁ ⟶ P₂} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf
@[simp] theorem hom_id (P : ModalTwistCat.{u}) :
    (𝟙 P : P ⟶ P).hom = ModalHeytingHom.id P := by rfl
@[simp] theorem hom_comp {P₁ P₂ P₃ : ModalTwistCat.{u}} (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp] theorem hom_ofHom {P₁ P₂ : ModalTwistCat.{u}} (f : ModalHeytingHom P₁ P₂)
    (hf : P₁.filter ≤ P₂.filter.comap f.toHeytingHom) : (ofHom f hf).hom = f := by rfl

/-- Construct a categorical isomorphism in `ModalTwistCat.{u}` from a filter-preserving
`ModalHeytingEquiv`. -/
def Iso.mk {P₁ P₂ : ModalTwistCat.{u}} (e : ModalHeytingEquiv P₁ P₂)
    (he : ∀ a : P₁, a ∈ P₁.filter ↔ e a ∈ P₂.filter) : P₁ ≅ P₂ where
  hom := ofHom e.toModalHeytingHom fun a ha ↦ by
    simpa [BooleanFilter.mem_comap, ModalHeytingHom.toHeytingHom_apply,
      ModalHeytingEquiv.toModalHeytingHom_apply] using (he a).mp ha
  inv := ofHom e.symm.toModalHeytingHom fun b hb ↦ by
    simpa [BooleanFilter.mem_comap, ModalHeytingHom.toHeytingHom_apply,
      ModalHeytingEquiv.toModalHeytingHom_apply] using
      (he (e.symm b)).mpr (by simpa [e.apply_symm_apply] using hb)
  hom_inv_id := hom_ext (ModalHeytingHom.ext fun x ↦ by
    change (e.symm.toModalHeytingHom.comp e.toModalHeytingHom) x = ModalHeytingHom.id P₁ x; simp)
  inv_hom_id := hom_ext (ModalHeytingHom.ext fun y ↦ by
    change (e.toModalHeytingHom.comp e.symm.toModalHeytingHom) y = ModalHeytingHom.id P₂ y; simp)

@[simp] theorem Iso.mk_hom {P₁ P₂ : ModalTwistCat.{u}} (e : ModalHeytingEquiv P₁ P₂)
    (he : ∀ a : P₁, a ∈ P₁.filter ↔ e a ∈ P₂.filter) :
    (Iso.mk e he).hom.hom = e.toModalHeytingHom := by rfl
@[simp] theorem Iso.mk_inv {P₁ P₂ : ModalTwistCat.{u}} (e : ModalHeytingEquiv P₁ P₂)
    (he : ∀ a : P₁, a ∈ P₁.filter ↔ e a ∈ P₂.filter) :
    (Iso.mk e he).inv.hom = e.symm.toModalHeytingHom := by rfl
end ModalTwistCat

/-! ### Functors $\mathbf{F} : \mathbb{MN} \to \mathbb{TW}$ and
$\mathbf{E} : \mathbb{TW} \to \mathbb{MN}$ -/

section HomLifts
variable {A₁ A₂ A₃ : Type*} [ModalNelsonLattice A₁] [ModalNelsonLattice A₂]
  [ModalNelsonLattice A₃]

/-- Restrict a modal Nelson homomorphism $g : A_1 \to A_2$ to a modal Heyting homomorphism
`IdempotentHeyting A₁ → IdempotentHeyting A₂` preserving $\square^*$ and $\Diamond^*$. -/
def ModalNelsonHom.idempotentModalHom (g : ModalNelsonHom A₁ A₂) :
    ModalHeytingHom (IdempotentHeyting A₁) (IdempotentHeyting A₂) where
  toHeytingHom := g.toNelsonHom.idempotentHeytingHom
  map_box' _ := IdempotentHeyting.ext <| by
    simp [NelsonHom.val_idempotentHeytingHom, ModalNelsonHom.toNelsonHom_apply, g.map_mbox]
  map_diamond' _ := IdempotentHeyting.ext <| by
    simp [NelsonHom.val_idempotentHeytingHom, ModalNelsonHom.toNelsonHom_apply, g.map_mdiamond]

@[simp, grind =] theorem ModalNelsonHom.val_idempotentModalHom (g : ModalNelsonHom A₁ A₂)
    (x : IdempotentHeyting A₁) : (g.idempotentModalHom x).val = g x.val :=
  NelsonHom.val_idempotentHeytingHom g.toNelsonHom x
@[simp] theorem ModalNelsonHom.toHeytingHom_idempotentModalHom (g : ModalNelsonHom A₁ A₂) :
    g.idempotentModalHom.toHeytingHom = g.toNelsonHom.idempotentHeytingHom := by rfl
@[simp] theorem ModalNelsonHom.idempotentModalHom_id :
    (ModalNelsonHom.id A₁).idempotentModalHom = ModalHeytingHom.id (IdempotentHeyting A₁) :=
  ModalHeytingHom.ext fun x ↦ IdempotentHeyting.ext (by simp)
@[simp] theorem ModalNelsonHom.idempotentModalHom_comp (g : ModalNelsonHom A₂ A₃)
    (f : ModalNelsonHom A₁ A₂) :
    (g.comp f).idempotentModalHom = g.idempotentModalHom.comp f.idempotentModalHom :=
  ModalHeytingHom.ext fun x ↦ IdempotentHeyting.ext (by simp)

/-- Restriction of a modal Nelson homomorphism preserves canonical Boolean filters:
$g[F_{\mathbf{A}_1}^*] \subseteq F_{\mathbf{A}_2}^*$. -/
theorem ModalNelsonHom.idempotentModalHom_filter_le (g : ModalNelsonHom A₁ A₂) :
    canonicalBooleanFilter A₁ ≤
      (canonicalBooleanFilter A₂).comap g.idempotentModalHom.toHeytingHom :=
  g.toNelsonHom.canonicalBooleanFilter_le_comap

variable {H₁ H₂ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]

/-- Lift a filter-preserving modal Heyting homomorphism $h : H_1 \to H_2$ to a modal Nelson
homomorphism $\mathbf{N}(H_1, F_1) \to \mathbf{N}(H_2, F_2)$ sending
$(x, y) \mapsto (h(x), h(y))$. -/
def ModalHeytingHom.twistNelsonHom (h : ModalHeytingHom H₁ H₂)
    {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hf : F₁ ≤ F₂.comap h.toHeytingHom)
    [Fact (IsModalTwistFilter F₁)] [Fact (IsModalTwistFilter F₂)] :
    ModalNelsonHom (NelsonTwist F₁) (NelsonTwist F₂) :=
  let f := NelsonTwist.map h.toHeytingHom hf
  have hfst : ∀ a, (f a).fst = h a.fst := fun a ↦
    (NelsonTwist.fst_map h.toHeytingHom hf a).trans (ModalHeytingHom.toHeytingHom_apply h a.fst)
  have hsnd : ∀ a, (f a).snd = h a.snd := fun a ↦
    (NelsonTwist.snd_map h.toHeytingHom hf a).trans (ModalHeytingHom.toHeytingHom_apply h a.snd)
  ModalNelsonHom.mk f
    (fun a ↦ NelsonTwist.ext
      (by change (f (mbox a)).fst = box (f a).fst; rw [hfst, fst_twist_mbox, hfst, h.map_box])
      (by change (f (mbox a)).snd = diamond (f a).snd
          rw [hsnd, snd_twist_mbox, hsnd, h.map_diamond]))
    (fun a ↦ NelsonTwist.ext
      (by change (f (mdiamond a)).fst = diamond (f a).fst
          rw [hfst, fst_twist_mdiamond, hfst, h.map_diamond])
      (by change (f (mdiamond a)).snd = box (f a).snd
          rw [hsnd, snd_twist_mdiamond, hsnd, h.map_box]))

@[simp, grind =] theorem ModalHeytingHom.fst_twistNelsonHom (h : ModalHeytingHom H₁ H₂)
    {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hf : F₁ ≤ F₂.comap h.toHeytingHom)
    [Fact (IsModalTwistFilter F₁)] [Fact (IsModalTwistFilter F₂)] (a : NelsonTwist F₁) :
    (h.twistNelsonHom hf a).fst = h a.fst := by
  change ((NelsonTwist.map h.toHeytingHom hf) a).fst = h a.fst
  rw [NelsonTwist.fst_map, ModalHeytingHom.toHeytingHom_apply]
@[simp, grind =] theorem ModalHeytingHom.snd_twistNelsonHom (h : ModalHeytingHom H₁ H₂)
    {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hf : F₁ ≤ F₂.comap h.toHeytingHom)
    [Fact (IsModalTwistFilter F₁)] [Fact (IsModalTwistFilter F₂)] (a : NelsonTwist F₁) :
    (h.twistNelsonHom hf a).snd = h a.snd := by
  change ((NelsonTwist.map h.toHeytingHom hf) a).snd = h a.snd
  rw [NelsonTwist.snd_map, ModalHeytingHom.toHeytingHom_apply]
end HomLifts

/-- Lift a morphism $h : P_1 \to P_2$ in `ModalTwistCat.{u}` to the modal Nelson
homomorphism $\mathbf{E}(h) : \mathbf{N}(\mathbf{M}_1, F_1) \to \mathbf{N}(\mathbf{M}_2, F_2)$. -/
def ModalTwistCat.Hom.twistNelsonHom {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) :
    ModalNelsonHom (NelsonTwist P₁.filter) (NelsonTwist P₂.filter) :=
  h.hom.twistNelsonHom h.filter_le

@[simp, grind =] theorem ModalTwistCat.Hom.fst_twistNelsonHom {P₁ P₂ : ModalTwistCat.{u}}
    (h : P₁ ⟶ P₂) (a : NelsonTwist P₁.filter) : (h.twistNelsonHom a).fst = h.hom a.fst :=
  ModalHeytingHom.fst_twistNelsonHom h.hom h.filter_le a
@[simp, grind =] theorem ModalTwistCat.Hom.snd_twistNelsonHom {P₁ P₂ : ModalTwistCat.{u}}
    (h : P₁ ⟶ P₂) (a : NelsonTwist P₁.filter) : (h.twistNelsonHom a).snd = h.hom a.snd :=
  ModalHeytingHom.snd_twistNelsonHom h.hom h.filter_le a
@[simp] theorem ModalTwistCat.Hom.twistNelsonHom_id (P : ModalTwistCat.{u}) :
    (𝟙 P : P ⟶ P).twistNelsonHom = ModalNelsonHom.id (NelsonTwist P.filter) :=
  ModalNelsonHom.ext fun _ ↦ NelsonTwist.ext (by simp) (by simp)
@[simp] theorem ModalTwistCat.Hom.twistNelsonHom_comp {P₁ P₂ P₃ : ModalTwistCat.{u}}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) :
    (f ≫ g).twistNelsonHom = g.twistNelsonHom.comp f.twistNelsonHom :=
  ModalNelsonHom.ext fun _ ↦ NelsonTwist.ext (by simp) (by simp)

/-- Functor $\mathbf{F} : \mathbb{MN} \to \mathbb{TW}$ sending $\mathbf{N}$ to
$(\mathbf{M}_{\mathbf{N}}^*, F_{\mathbf{N}}^*)$ and $g$ to its restriction
$g \upharpoonright H_{\mathbf{A}_1}^*$. -/
@[expose] def functorF : ModalNelsonCat.{u} ⥤ ModalTwistCat.{u} where
  obj N := ModalTwistCat.of (IdempotentHeyting N) (canonicalBooleanFilter N)
    (isModalTwistFilter_canonicalBooleanFilter N)
  map g := ModalTwistCat.ofHom g.hom.idempotentModalHom g.hom.idempotentModalHom_filter_le
  map_id _ := ModalTwistCat.hom_ext ModalNelsonHom.idempotentModalHom_id
  map_comp f g := ModalTwistCat.hom_ext (ModalNelsonHom.idempotentModalHom_comp g.hom f.hom)

theorem functorF_obj (N : ModalNelsonCat.{u}) :
    functorF.obj N = ModalTwistCat.of (IdempotentHeyting N) (canonicalBooleanFilter N)
      (isModalTwistFilter_canonicalBooleanFilter N) := by rfl
theorem functorF_map {N₁ N₂ : ModalNelsonCat.{u}} (g : N₁ ⟶ N₂) :
    functorF.map g =
      ModalTwistCat.ofHom g.hom.idempotentModalHom g.hom.idempotentModalHom_filter_le := by rfl
@[simp] theorem functorF_map_hom {N₁ N₂ : ModalNelsonCat.{u}} (g : N₁ ⟶ N₂) :
    (functorF.map g).hom = g.hom.idempotentModalHom := by rfl
theorem functorF_map_val {N₁ N₂ : ModalNelsonCat.{u}} (g : N₁ ⟶ N₂) (x : functorF.obj N₁) :
    ((functorF.map g).hom x).val = g.hom x.val := by
  rw [functorF_map_hom]; exact ModalNelsonHom.val_idempotentModalHom g.hom x

/-- Functor $\mathbf{E} : \mathbb{TW} \to \mathbb{MN}$ sending $P = (\mathbf{M}, F)$ to
$\mathbf{N}(\mathbf{M}, F)$ and $h$ to $(x, y) \mapsto (h(x), h(y))$. -/
@[expose] def functorE : ModalTwistCat.{u} ⥤ ModalNelsonCat.{u} where
  obj P := ModalNelsonCat.of (NelsonTwist P.filter)
  map h := ModalNelsonCat.ofHom h.twistNelsonHom
  map_id P := ModalNelsonCat.hom_ext (ModalTwistCat.Hom.twistNelsonHom_id P)
  map_comp f g := ModalNelsonCat.hom_ext (ModalTwistCat.Hom.twistNelsonHom_comp f g)

theorem functorE_obj (P : ModalTwistCat.{u}) :
    functorE.obj P = ModalNelsonCat.of (NelsonTwist P.filter) := by rfl
theorem functorE_map {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) :
    functorE.map h = ModalNelsonCat.ofHom h.twistNelsonHom := by rfl
@[simp] theorem functorE_map_hom {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) :
    (functorE.map h).hom = h.twistNelsonHom := by rfl
theorem fst_functorE_map {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) (a : functorE.obj P₁) :
    ((functorE.map h).hom a).fst = h.hom a.fst := by
  rw [functorE_map_hom]; exact ModalTwistCat.Hom.fst_twistNelsonHom h a
theorem snd_functorE_map {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) (a : functorE.obj P₁) :
    ((functorE.map h).hom a).snd = h.hom a.snd := by
  rw [functorE_map_hom]; exact ModalTwistCat.Hom.snd_twistNelsonHom h a

/-! ### Natural Isomorphisms $\alpha$, $\beta$, Commutative Diagrams, and Equivalence -/

/-- Unit isomorphism $\alpha_{\mathbf{N}} : \mathbf{N} \xrightarrow{\sim}
\mathbf{N}(\mathbf{M}_{\mathbf{N}}^*, F_{\mathbf{N}}^*)$ sending $a \mapsto (a^2, (\sim a)^2)$. -/
noncomputable def alphaIso (N : ModalNelsonCat.{u}) : N ≅ functorE.obj (functorF.obj N) :=
  ModalNelsonCat.Iso.mk (canonicalModalEquiv N)

@[simp] theorem alphaIso_hom_hom (N : ModalNelsonCat.{u}) :
    (alphaIso N).hom.hom = (canonicalModalEquiv N).toModalNelsonHom := by rfl
@[simp] theorem alphaIso_inv_hom (N : ModalNelsonCat.{u}) :
    (alphaIso N).inv.hom = (canonicalModalEquiv N).symm.toModalNelsonHom := by rfl
theorem alphaIso_hom_fst (N : ModalNelsonCat.{u}) (a : N) :
    ((alphaIso N).hom.hom a).fst = ⟨a ^ 2, sq_idem a⟩ :=
  (congr_arg NelsonTwist.fst
    (ModalNelsonEquiv.toModalNelsonHom_apply (canonicalModalEquiv N) a)).trans
      (fst_canonicalModalEquiv a)
theorem alphaIso_hom_snd (N : ModalNelsonCat.{u}) (a : N) :
    ((alphaIso N).hom.hom a).snd = ⟨(sneg a) ^ 2, sq_idem (sneg a)⟩ :=
  (congr_arg NelsonTwist.snd
    (ModalNelsonEquiv.toModalNelsonHom_apply (canonicalModalEquiv N) a)).trans
      (snd_canonicalModalEquiv a)

/-- Counit-inverse isomorphism $\beta_P : P \xrightarrow{\sim}
\mathbf{F}(\mathbf{E}(P))$ sending $a \mapsto (a, -a)$. -/
def betaIso (P : ModalTwistCat.{u}) : P ≅ functorF.obj (functorE.obj P) :=
  ModalTwistCat.Iso.mk (canonicalTwistHeytingEquiv P.isModalTwist)
    (canonicalTwistHeytingEquiv_mem_iff P.isModalTwist)

@[simp] theorem betaIso_hom_hom (P : ModalTwistCat.{u}) :
    (betaIso P).hom.hom = (canonicalTwistHeytingEquiv P.isModalTwist).toModalHeytingHom := by
  rfl
@[simp] theorem betaIso_inv_hom (P : ModalTwistCat.{u}) :
    (betaIso P).inv.hom =
      (canonicalTwistHeytingEquiv P.isModalTwist).symm.toModalHeytingHom := by rfl
theorem betaIso_hom_fst_val (P : ModalTwistCat.{u}) (a : P) :
    ((betaIso P).hom.hom a).val.fst = a :=
  (congr_arg (fun v ↦ v.val.fst) (ModalHeytingEquiv.toModalHeytingHom_apply
    (canonicalTwistHeytingEquiv P.isModalTwist) a)).trans
      (fst_val_canonicalTwistHeytingEquiv P.isModalTwist a)
theorem betaIso_hom_snd_val (P : ModalTwistCat.{u}) (a : P) :
    ((betaIso P).hom.hom a).val.snd = aᶜ :=
  (congr_arg (fun v ↦ v.val.snd) (ModalHeytingEquiv.toModalHeytingHom_apply
    (canonicalTwistHeytingEquiv P.isModalTwist) a)).trans
      (snd_val_canonicalTwistHeytingEquiv P.isModalTwist a)
theorem betaIso_inv_apply (P : ModalTwistCat.{u}) (u : functorF.obj (functorE.obj P)) :
    (betaIso P).inv.hom u = u.val.fst :=
  (ModalHeytingEquiv.toModalHeytingHom_apply
    (canonicalTwistHeytingEquiv P.isModalTwist).symm u).trans
      (canonicalTwistHeytingEquiv_symm_apply P.isModalTwist u)
theorem betaIso_mem_iff (P : ModalTwistCat.{u}) (a : P) :
    a ∈ P.filter ↔ (betaIso P).hom.hom a ∈ (functorF.obj (functorE.obj P)).filter := by
  change a ∈ P.filter ↔ (canonicalTwistHeytingEquiv P.isModalTwist).toModalHeytingHom a ∈
    canonicalBooleanFilter (NelsonTwist P.filter)
  rw [ModalHeytingEquiv.toModalHeytingHom_apply]
  exact canonicalTwistHeytingEquiv_mem_iff P.isModalTwist a

/-- Algebraic form of the left diagram in `\label{fig:comm-diagrams}`:
$\alpha_{\mathbf{N}_2} \circ g = \mathbf{E}(\mathbf{F}(g)) \circ \alpha_{\mathbf{N}_1}$. -/
theorem fig_comm_left_hom {A₁ A₂ : Type*} [ModalNelsonLattice A₁] [ModalNelsonLattice A₂]
    (g : ModalNelsonHom A₁ A₂) :
    (canonicalModalEquiv A₂).toModalNelsonHom.comp g =
      (g.idempotentModalHom.twistNelsonHom g.idempotentModalHom_filter_le).comp
        (canonicalModalEquiv A₁).toModalNelsonHom := by
  refine ModalNelsonHom.ext fun _ ↦ NelsonTwist.ext ?_ ?_
  · exact IdempotentHeyting.ext (by simp [ModalNelsonEquiv.toModalNelsonHom_apply, g.map_pow])
  · exact IdempotentHeyting.ext
      (by simp [ModalNelsonEquiv.toModalNelsonHom_apply, g.map_sneg, g.map_pow])

/-- Categorical commutativity of the left diagram in `\label{fig:comm-diagrams}`:
$g \gg \alpha_{\mathbf{N}_2} = \alpha_{\mathbf{N}_1} \gg \mathbf{E}(\mathbf{F}(g))$. -/
theorem fig_comm_left {N₁ N₂ : ModalNelsonCat.{u}} (g : N₁ ⟶ N₂) :
    g ≫ (alphaIso N₂).hom = (alphaIso N₁).hom ≫ functorE.map (functorF.map g) :=
  ModalNelsonCat.hom_ext (fig_comm_left_hom g.hom)

/-- Algebraic form of the right diagram in `\label{fig:comm-diagrams}`:
$\beta_{P_2} \circ h = \mathbf{F}(\mathbf{E}(h)) \circ \beta_{P_1}$. -/
theorem fig_comm_right_hom {H₁ H₂ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
    {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hF₁ : IsModalTwistFilter F₁) (hF₂ : IsModalTwistFilter F₂)
    (h : ModalHeytingHom H₁ H₂) (hf : F₁ ≤ F₂.comap h.toHeytingHom) :
    let _ : Fact (IsModalTwistFilter F₁) := ⟨hF₁⟩
    let _ : Fact (IsModalTwistFilter F₂) := ⟨hF₂⟩
    (canonicalTwistHeytingEquiv hF₂).toModalHeytingHom.comp h =
      (h.twistNelsonHom hf).idempotentModalHom.comp
        (canonicalTwistHeytingEquiv hF₁).toModalHeytingHom := by
  let _ : Fact (IsModalTwistFilter F₁) := ⟨hF₁⟩
  let _ : Fact (IsModalTwistFilter F₂) := ⟨hF₂⟩
  refine ModalHeytingHom.ext fun _ ↦ IdempotentHeyting.ext (NelsonTwist.ext ?_ ?_)
  · simp [ModalHeytingEquiv.toModalHeytingHom_apply]
  · simp [ModalHeytingEquiv.toModalHeytingHom_apply, h.map_compl]

/-- Categorical commutativity of the right diagram in `\label{fig:comm-diagrams}`:
$h \gg \beta_{P_2} = \beta_{P_1} \gg \mathbf{F}(\mathbf{E}(h))$. -/
theorem fig_comm_right {P₁ P₂ : ModalTwistCat.{u}} (h : P₁ ⟶ P₂) :
    h ≫ (betaIso P₂).hom = (betaIso P₁).hom ≫ functorF.map (functorE.map h) :=
  ModalTwistCat.hom_ext (fig_comm_right_hom P₁.isModalTwist P₂.isModalTwist h.hom h.filter_le)

/-- Triangle identity relating $\alpha_{\mathbf{N}}$ and $\beta_{\mathbf{F}(\mathbf{N})}$:
$\mathbf{F}(\alpha_{\mathbf{N}}) \gg \beta_{\mathbf{F}(\mathbf{N})}^{-1} = \mathrm{id}$. -/
theorem triangle_functorF_alphaIso_betaIso (N : ModalNelsonCat.{u}) :
    functorF.map (alphaIso N).hom ≫ (betaIso (functorF.obj N)).inv = 𝟙 (functorF.obj N) := by
  refine ModalTwistCat.hom_ext (ModalHeytingHom.ext fun x ↦ IdempotentHeyting.ext ?_)
  rw [ModalTwistCat.hom_comp, ModalHeytingHom.comp_apply, betaIso_inv_apply]
  have h1 : (((functorF.map (alphaIso N).hom).hom x).val).fst =
      ((alphaIso N).hom.hom x.val).fst := by rw [functorF_map_val]
  rw [h1, alphaIso_hom_fst, ModalTwistCat.hom_id, ModalHeytingHom.id_apply]; exact x.property

/-- Categorical equivalence $\mathbb{MN} \simeq \mathbb{TW}$ between modal Nelson
residuated lattices and twist pairs $(\mathbf{M}, F)$ satisfying condition `(F)`. -/
@[expose] noncomputable def nelsonTwistEquivalence : ModalNelsonCat.{u} ≌ ModalTwistCat.{u} :=
  CategoryTheory.Equivalence.mk functorF functorE
    (NatIso.ofComponents alphaIso fun g ↦ fig_comm_left g)
    (NatIso.ofComponents (fun P ↦ (betaIso P).symm) fun h ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        Iso.symm_hom]
      rw [Iso.comp_inv_eq, Category.assoc, fig_comm_right h, Iso.inv_hom_id_assoc])

theorem nelsonTwistEquivalence_functor : nelsonTwistEquivalence.{u}.functor = functorF := by rfl
theorem nelsonTwistEquivalence_inverse : nelsonTwistEquivalence.{u}.inverse = functorE := by rfl
@[simp] theorem nelsonTwistEquivalence_unitIso_app (N : ModalNelsonCat.{u}) :
    nelsonTwistEquivalence.unitIso.app N = alphaIso N := by
  apply Iso.ext
  dsimp [nelsonTwistEquivalence, CategoryTheory.Equivalence.mk,
    CategoryTheory.Equivalence.adjointifyη, Trans.trans]
  simp only [Category.comp_id, Category.assoc]
  have htri : (betaIso (functorF.obj N)).hom = functorF.map (alphaIso N).hom := by
    calc (betaIso (functorF.obj N)).hom
        = 𝟙 (functorF.obj N) ≫ (betaIso (functorF.obj N)).hom := (Category.id_comp _).symm
      _ = (functorF.map (alphaIso N).hom ≫ (betaIso (functorF.obj N)).inv) ≫
            (betaIso (functorF.obj N)).hom := by rw [triangle_functorF_alphaIso_betaIso N]
      _ = functorF.map (alphaIso N).hom := by simp
  rw [htri, ← functorE.map_comp, ← functorF.map_comp, Iso.hom_inv_id, functorF.map_id,
    functorE.map_id, Category.comp_id]
@[simp] theorem nelsonTwistEquivalence_counitIso_app (P : ModalTwistCat.{u}) :
    nelsonTwistEquivalence.counitIso.app P = (betaIso P).symm := by rfl

/-! ### Non-Vacuity Witness on the Nine-Element Twist `Fig2Nelson` -/

/-- Concrete non-vacuity check on `Fig2Nelson`: `functorF.obj (ModalNelsonCat.of Fig2Nelson)`
is nontrivial with non-monotone modal operators, `functorE` recovers
`ModalNelsonCat.of Fig2Nelson` from `Fig1Heyting`, and `nelsonTwistEquivalence` yields explicit
roundtrip isomorphisms. -/
theorem fig2Nelson_twistEquivalence_witness :
    let N₀ : ModalNelsonCat.{0} := ModalNelsonCat.of Fig2Nelson
    let P₀ : ModalTwistCat.{0} := ModalTwistCat.of Fig1Heyting (fullBooleanFilter Fig1Heyting)
      (isModalTwistFilter_full Fig1Heyting)
    Nontrivial (functorF.obj N₀) ∧ ¬ Monotone (box : functorF.obj N₀ → functorF.obj N₀) ∧
      functorE.obj P₀ = N₀ ∧
      Nonempty (ModalNelsonEquiv (functorE.obj (functorF.obj N₀)) Fig2Nelson) ∧
      Nonempty (functorF.obj N₀ ≅ P₀) := by
  dsimp only
  let N₀ : ModalNelsonCat.{0} := ModalNelsonCat.of Fig2Nelson
  let P₀ : ModalTwistCat.{0} := ModalTwistCat.of Fig1Heyting (fullBooleanFilter Fig1Heyting)
    (isModalTwistFilter_full Fig1Heyting)
  let e : ModalHeytingEquiv Fig1Heyting (functorF.obj N₀) :=
    canonicalTwistHeytingEquiv (isModalTwistFilter_full Fig1Heyting)
  refine ⟨?_, ?_, rfl, ⟨ModalNelsonCat.equivOfIso (nelsonTwistEquivalence.unitIso.app N₀).symm⟩,
    ⟨nelsonTwistEquivalence.counitIso.app P₀⟩⟩
  · refine ⟨⟨e .bot, e .top, fun h ↦ ?_⟩⟩
    have hfst := congr_arg (fun u ↦ u.val.fst) h
    have hbot : (e .bot).val.fst = .bot :=
      fst_val_canonicalTwistHeytingEquiv (isModalTwistFilter_full Fig1Heyting) Fig1Heyting.bot
    have htop : (e .top).val.fst = .top :=
      fst_val_canonicalTwistHeytingEquiv (isModalTwistFilter_full Fig1Heyting) Fig1Heyting.top
    rw [hbot, htop] at hfst; exact absurd hfst (by decide)
  · intro hm; apply fig1Box_not_monotone; intro x y hxy
    simpa [← Fig1Heyting.box_eq_fig1Box, ← OrderIsoClass.map_le_map_iff e, e.map_box] using
      hm ((OrderIsoClass.map_le_map_iff e).mpr hxy)

end Papers.arxiv_2504_08109
