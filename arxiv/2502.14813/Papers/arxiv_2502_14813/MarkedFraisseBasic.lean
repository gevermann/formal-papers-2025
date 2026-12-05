module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Marked Metric Structures and Marked Fraïssé Classes

Formalizes Definitions 2.1 and 2.2 of Katrin Tent, *On universal-homogeneous hyperbolic graphs
and spaces and their isometry groups* (`arXiv:2502.14813`), introducing marked metric spaces,
distinguished restrictions, marked isomorphisms and embeddings, automorphism-orbit equivalence,
and marked Fraïssé classes together with finite-carrier sufficiency and finite discrete witnesses.

## Main declarations

- `MarkedMetricSpace`, `MarkedMetricSpace.restrict`, `MarkedMetricSpace.univ_mem_restrict`
- `MarkedMetricIso`, `MarkedMetricEmb`, `MarkedMetricEmb.autSetoid`
- `MarkedMetricClass.HasHP`, `MarkedMetricClass.HasJEP`, `MarkedMetricClass.HasAP`,
  `MarkedMetricClass.IsEssentiallyCountable`
- `IsMarkedFraisse`, `IsMarkedFraisse.of_countable_emb`, `IsMarkedFraisse.of_finite`
- `unitDiscreteMarkedSpace`, `unitDiscreteMarkedClass`,
  `isMarkedFraisse_unitDiscreteMarkedClass`, `not_isMarkedFraisse_twoPointDiscreteMarkedClass`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{def:marked structure}`, `\label{def:marked Fraisse class}`.

## Formalization Notes

- For arbitrary infinite marked structures in `\label{def:marked Fraisse class}` /
  `\label{thm:generalized Fraisse}`, existence of a countable-chain limit requires countably many
  `Aut(B)`-orbits of marked embeddings `A -> B` (`IsMarkedFraisse.countable_emb_quot`), which holds
  automatically for finite structures (`IsMarkedFraisse.of_finite`) and is proved indispensable in
  `MarkedFraisseSharpness.lean` (`exists_markedClass_without_countable_emb_no_limit`).
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2502_14813

universe u

/-! ### Marked Metric Spaces and Restrictions -/

/-- A metric space equipped with a countable family of distinguished subsets closed under nonempty
binary intersections. -/
structure MarkedMetricSpace.{v} where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The metric space structure on `carrier`. -/
  [metricSpace : MetricSpace carrier]
  /-- The distinguished family of subsets of `carrier`. -/
  distinguished : Set (Set carrier)
  /-- The distinguished family is countable. -/
  countable_distinguished : distinguished.Countable
  /-- Nonempty binary intersections of distinguished subsets remain distinguished. -/
  inter_mem : ∀ ⦃A B : Set carrier⦄, A ∈ distinguished → B ∈ distinguished →
    (A ∩ B).Nonempty → A ∩ B ∈ distinguished

namespace MarkedMetricSpace

/-- Coercion from a marked metric space to its underlying type. -/
instance : CoeSort MarkedMetricSpace.{u} (Type u) :=
  ⟨MarkedMetricSpace.carrier⟩

/-- The canonical metric space instance on the carrier of a `MarkedMetricSpace`. -/
instance (M : MarkedMetricSpace.{u}) : MetricSpace M :=
  M.metricSpace

/-- Restrict a marked metric space `M` to a distinguished subset `S ∈ M.distinguished`, endowing
`S` with the subtype metric and declaring `T : Set S` distinguished iff its image in `M` is
distinguished. -/
def restrict (M : MarkedMetricSpace.{u}) (S : Set M) (_hS : S ∈ M.distinguished) :
    MarkedMetricSpace.{u} where
  carrier := S
  metricSpace := inferInstance
  distinguished := {T : Set S | ((↑) : S → M) '' T ∈ M.distinguished}
  countable_distinguished :=
    M.countable_distinguished.preimage (Set.image_injective.mpr Subtype.val_injective)
  inter_mem := by
    intro A B hA hB hne
    change ((↑) : S → M) '' (A ∩ B) ∈ M.distinguished
    rw [Set.image_inter Subtype.val_injective]
    exact M.inter_mem hA hB (Set.image_inter Subtype.val_injective ▸ hne.image Subtype.val)

lemma restrict_carrier (M : MarkedMetricSpace.{u}) (S : Set M) (hS : S ∈ M.distinguished) :
    (M.restrict S hS : Type u) = S := rfl

lemma restrict_distinguished_def (M : MarkedMetricSpace.{u}) (S : Set M)
    (hS : S ∈ M.distinguished) :
    (M.restrict S hS).distinguished = {T : Set S | ((↑) : S → M) '' T ∈ M.distinguished} := rfl

@[simp, grind =]
lemma mem_restrict_distinguished_iff (M : MarkedMetricSpace.{u}) {S : Set M}
    (hS : S ∈ M.distinguished) {T : Set S} :
    T ∈ (M.restrict S hS).distinguished ↔ ((↑) : S → M) '' T ∈ M.distinguished := Iff.rfl

/-- The full subset `Set.univ` is always distinguished in `M.restrict S hS`. -/
@[simp]
theorem univ_mem_restrict (M : MarkedMetricSpace.{u}) (S : Set M) (hS : S ∈ M.distinguished) :
    (Set.univ : Set (M.restrict S hS)) ∈ (M.restrict S hS).distinguished := by
  change ((↑) : S → M) '' (Set.univ : Set S) ∈ M.distinguished
  rw [Set.image_univ, Subtype.range_coe]
  exact hS

/-- Any distinguished subset `T ⊆ S` of `M` pulls back to a distinguished subset of
`M.restrict S hS`. -/
theorem preimage_mem_restrict_distinguished (M : MarkedMetricSpace.{u}) {S T : Set M}
    (hS : S ∈ M.distinguished) (hT : T ∈ M.distinguished) (hTS : T ⊆ S) :
    ((↑) : S → M) ⁻¹' T ∈ (M.restrict S hS).distinguished := by
  rw [mem_restrict_distinguished_iff]
  have hImg : ((↑) : S → M) '' (((↑) : S → M) ⁻¹' T) = T := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact hTS
  rw [hImg]
  exact hT

end MarkedMetricSpace

/-! ### Isomorphisms of Marked Metric Spaces -/

/-- An isomorphism of marked metric spaces: an isometric equivalence preserving and reflecting
distinguished subsets. -/
structure MarkedMetricIso (M N : MarkedMetricSpace.{u}) where
  /-- The underlying isometric equivalence. -/
  toIsometryEquiv : M ≃ᵢ N
  /-- Images of distinguished subsets are distinguished, and conversely. -/
  map_distinguished_iff : ∀ S : Set M,
    (toIsometryEquiv '' S ∈ N.distinguished) ↔ S ∈ M.distinguished

namespace MarkedMetricIso

section Basic

variable {M N P : MarkedMetricSpace.{u}}

/-- `EquivLike` (and hence `DFunLike`) instance for `MarkedMetricIso`. -/
instance : EquivLike (MarkedMetricIso M N) M N where
  coe φ := φ.toIsometryEquiv
  inv φ := φ.toIsometryEquiv.symm
  left_inv φ := φ.toIsometryEquiv.left_inv
  right_inv φ := φ.toIsometryEquiv.right_inv
  coe_injective' φ ψ h _ := by
    cases φ; cases ψ
    congr
    exact DFunLike.coe_injective h

/-- `IsometryClass` instance for `MarkedMetricIso`. -/
instance : IsometryClass (MarkedMetricIso M N) M N where
  isometry φ := φ.toIsometryEquiv.isometry

@[simp]
lemma coe_toIsometryEquiv (φ : MarkedMetricIso M N) : ⇑φ.toIsometryEquiv = ⇑φ := rfl

@[simp]
lemma toIsometryEquiv_apply (φ : MarkedMetricIso M N) (x : M) : φ.toIsometryEquiv x = φ x := rfl

@[ext]
theorem ext ⦃φ ψ : MarkedMetricIso M N⦄ (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

theorem toIsometryEquiv_injective :
    Injective (toIsometryEquiv : MarkedMetricIso M N → (M ≃ᵢ N)) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

@[simp]
theorem image_mem_distinguished_iff (φ : MarkedMetricIso M N) (S : Set M) :
    (φ '' S ∈ N.distinguished) ↔ S ∈ M.distinguished :=
  φ.map_distinguished_iff S

theorem isometry (φ : MarkedMetricIso M N) : Isometry φ :=
  φ.toIsometryEquiv.isometry

theorem dist_eq (φ : MarkedMetricIso M N) (x y : M) : dist (φ x) (φ y) = dist x y :=
  φ.toIsometryEquiv.dist_eq x y

theorem injective (φ : MarkedMetricIso M N) : Injective φ :=
  φ.toIsometryEquiv.injective

theorem surjective (φ : MarkedMetricIso M N) : Surjective φ :=
  φ.toIsometryEquiv.surjective

theorem bijective (φ : MarkedMetricIso M N) : Bijective φ :=
  φ.toIsometryEquiv.bijective

/-- The identity isomorphism of a marked metric space. -/
def refl (M : MarkedMetricSpace.{u}) : MarkedMetricIso M M where
  toIsometryEquiv := IsometryEquiv.refl M
  map_distinguished_iff S := by
    have hEq : (IsometryEquiv.refl M) '' S = S := by
      ext x
      change (∃ y ∈ S, y = x) ↔ x ∈ S
      simp
    rw [hEq]

/-- The inverse of a marked metric space isomorphism. -/
def symm (φ : MarkedMetricIso M N) : MarkedMetricIso N M where
  toIsometryEquiv := φ.toIsometryEquiv.symm
  map_distinguished_iff T := by
    have h := φ.map_distinguished_iff (φ.toIsometryEquiv.symm '' T)
    rw [Set.image_image] at h
    have hEq : (fun x ↦ φ.toIsometryEquiv (φ.toIsometryEquiv.symm x)) '' T = T := by
      simp
    rw [hEq] at h
    exact h.symm

/-- The composition `ψ ∘ φ` of marked metric space isomorphisms `φ : M ≃ N` and `ψ : N ≃ P`. -/
def trans (φ : MarkedMetricIso M N) (ψ : MarkedMetricIso N P) : MarkedMetricIso M P where
  toIsometryEquiv := φ.toIsometryEquiv.trans ψ.toIsometryEquiv
  map_distinguished_iff S := by
    have hEq : (φ.toIsometryEquiv.trans ψ.toIsometryEquiv) '' S =
        ψ.toIsometryEquiv '' (φ.toIsometryEquiv '' S) := by
      ext z; simp
    rw [hEq, ψ.map_distinguished_iff, φ.map_distinguished_iff]

@[simp, grind =] lemma refl_apply (x : M) : refl M x = x := rfl
@[simp] lemma toIsometryEquiv_refl : (refl M).toIsometryEquiv = IsometryEquiv.refl M := rfl
@[simp, grind =] lemma trans_apply (φ : MarkedMetricIso M N) (ψ : MarkedMetricIso N P) (x : M) :
    (φ.trans ψ) x = ψ (φ x) := rfl
@[simp] lemma toIsometryEquiv_trans (φ : MarkedMetricIso M N) (ψ : MarkedMetricIso N P) :
    (φ.trans ψ).toIsometryEquiv = φ.toIsometryEquiv.trans ψ.toIsometryEquiv := rfl
@[simp] lemma toIsometryEquiv_symm (φ : MarkedMetricIso M N) :
    φ.symm.toIsometryEquiv = φ.toIsometryEquiv.symm := rfl
@[simp] lemma symm_symm (φ : MarkedMetricIso M N) : φ.symm.symm = φ := rfl
@[simp, grind =] lemma apply_symm_apply (φ : MarkedMetricIso M N) (y : N) : φ (φ.symm y) = y :=
  φ.toIsometryEquiv.apply_symm_apply y
@[simp, grind =] lemma symm_apply_apply (φ : MarkedMetricIso M N) (x : M) : φ.symm (φ x) = x :=
  φ.toIsometryEquiv.symm_apply_apply x
@[simp] lemma refl_trans (φ : MarkedMetricIso M N) : (refl M).trans φ = φ := ext fun _ ↦ rfl
@[simp] lemma trans_refl (φ : MarkedMetricIso M N) : φ.trans (refl N) = φ := ext fun _ ↦ rfl
@[simp] lemma symm_trans_self (φ : MarkedMetricIso M N) : φ.symm.trans φ = refl N :=
  ext φ.apply_symm_apply
@[simp] lemma self_trans_symm (φ : MarkedMetricIso M N) : φ.trans φ.symm = refl M :=
  ext φ.symm_apply_apply

@[simp]
theorem preimage_mem_distinguished_iff (φ : MarkedMetricIso M N) (T : Set N) :
    (φ ⁻¹' T ∈ M.distinguished) ↔ T ∈ N.distinguished := by
  have h : φ.symm '' T = φ ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨φ x, hx, φ.symm_apply_apply x⟩
  rw [← h, φ.symm.image_mem_distinguished_iff]

/-- The automorphism group of a marked metric space `M`, with multiplication given by composition
`(φ * ψ) x = φ (ψ x)` matching `IsometryEquiv`. -/
instance instGroup : Group (MarkedMetricIso M M) where
  one := refl M
  mul φ ψ := ψ.trans φ
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel φ := ext φ.symm_apply_apply

@[simp, grind =] lemma one_apply (x : M) : (1 : MarkedMetricIso M M) x = x := rfl
@[simp, grind =] lemma mul_apply (φ ψ : MarkedMetricIso M M) (x : M) : (φ * ψ) x = φ (ψ x) := rfl
@[simp] lemma inv_eq_symm (φ : MarkedMetricIso M M) : φ⁻¹ = φ.symm := rfl
@[simp] lemma toIsometryEquiv_one :
    (1 : MarkedMetricIso M M).toIsometryEquiv = (1 : M ≃ᵢ M) := rfl
@[simp] lemma toIsometryEquiv_mul (φ ψ : MarkedMetricIso M M) :
    (φ * ψ).toIsometryEquiv = φ.toIsometryEquiv * ψ.toIsometryEquiv := rfl
lemma toIsometryEquiv_inv (φ : MarkedMetricIso M M) :
    φ⁻¹.toIsometryEquiv = φ.toIsometryEquiv⁻¹ := rfl

/-- When the distinguished family of `M` is closed under images by all self-isometries of `M`,
every self-isometry `e : M ≃ᵢ M` upgrades to a `MarkedMetricIso M M`. -/
def ofIsometryEquiv (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished →
    e '' S ∈ M.distinguished) (e : M ≃ᵢ M) : MarkedMetricIso M M where
  toIsometryEquiv := e
  map_distinguished_iff S :=
    ⟨fun heS ↦ by
      have hback := hinv e.symm (e '' S) heS
      simpa [Set.image_image] using hback,
     hinv e S⟩

@[simp, grind =]
lemma ofIsometryEquiv_apply
    (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished → e '' S ∈ M.distinguished)
    (e : M ≃ᵢ M) (x : M) : ofIsometryEquiv hinv e x = e x := rfl

@[simp]
lemma toIsometryEquiv_ofIsometryEquiv
    (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished → e '' S ∈ M.distinguished)
    (e : M ≃ᵢ M) : (ofIsometryEquiv hinv e).toIsometryEquiv = e := rfl

/-- When `M.distinguished` is invariant under all self-isometries of `M`, `M ≃ᵢ M` is canonically
isomorphic as a group to `MarkedMetricIso M M`. -/
def ofIsometryEquivMulEquiv
    (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished → e '' S ∈ M.distinguished) :
    (M ≃ᵢ M) ≃* MarkedMetricIso M M where
  toFun := ofIsometryEquiv hinv
  invFun := toIsometryEquiv
  left_inv _ := rfl
  right_inv _ := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
lemma ofIsometryEquivMulEquiv_apply
    (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished → e '' S ∈ M.distinguished)
    (e : M ≃ᵢ M) : ofIsometryEquivMulEquiv hinv e = ofIsometryEquiv hinv e := rfl

@[simp, grind =]
lemma ofIsometryEquivMulEquiv_symm_apply
    (hinv : ∀ (e : M ≃ᵢ M) (S : Set M), S ∈ M.distinguished → e '' S ∈ M.distinguished)
    (φ : MarkedMetricIso M M) : (ofIsometryEquivMulEquiv hinv).symm φ = φ.toIsometryEquiv := rfl

end Basic

end MarkedMetricIso

/-! ### Embeddings of Marked Metric Spaces -/

/-- An embedding of marked metric spaces: an isometric map whose range is distinguished and which
preserves and reflects distinguished subsets. -/
structure MarkedMetricEmb (M N : MarkedMetricSpace.{u}) where
  /-- The underlying map between carriers. -/
  toFun : M → N
  /-- The underlying map is an isometry. -/
  isometry' : Isometry toFun
  /-- The range of the embedding is distinguished in the codomain. -/
  range_mem : Set.range toFun ∈ N.distinguished
  /-- Images of distinguished subsets are distinguished, and conversely. -/
  image_mem_iff : ∀ S : Set M, (toFun '' S ∈ N.distinguished) ↔ S ∈ M.distinguished

namespace MarkedMetricEmb

section Basic

variable {M N P Q : MarkedMetricSpace.{u}}

/-- `FunLike` (i.e. `DFunLike`) instance for `MarkedMetricEmb`. -/
instance : FunLike (MarkedMetricEmb M N) M N where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    congr

/-- `IsometryClass` instance for `MarkedMetricEmb`. -/
instance : IsometryClass (MarkedMetricEmb M N) M N where
  isometry f := f.isometry'

@[ext]
theorem ext ⦃f g : MarkedMetricEmb M N⦄ (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem isometry (f : MarkedMetricEmb M N) : Isometry f :=
  f.isometry'

theorem injective (f : MarkedMetricEmb M N) : Injective f :=
  f.isometry'.injective

theorem dist_eq (f : MarkedMetricEmb M N) (x y : M) : dist (f x) (f y) = dist x y :=
  f.isometry'.dist_eq x y

theorem edist_eq (f : MarkedMetricEmb M N) (x y : M) : edist (f x) (f y) = edist x y :=
  f.isometry'.edist_eq x y

@[simp]
theorem range_mem_distinguished (f : MarkedMetricEmb M N) : Set.range f ∈ N.distinguished :=
  f.range_mem

@[simp]
theorem image_mem_distinguished_iff (f : MarkedMetricEmb M N) (S : Set M) :
    (f '' S ∈ N.distinguished) ↔ S ∈ M.distinguished :=
  f.image_mem_iff S

/-- The identity embedding on a marked metric space `M` with `Set.univ ∈ M.distinguished`. -/
def id (h : Set.univ ∈ M.distinguished) : MarkedMetricEmb M M where
  toFun := _root_.id
  isometry' := isometry_id
  range_mem := by simpa using h
  image_mem_iff S := by simp

/-- Composition of marked metric embeddings. -/
def comp (g : MarkedMetricEmb N P) (f : MarkedMetricEmb M N) : MarkedMetricEmb M P where
  toFun := g ∘ f
  isometry' := g.isometry'.comp f.isometry'
  range_mem := by
    have hrange : Set.range (g ∘ f) = g '' Set.range f := Set.range_comp g f
    rw [hrange, g.image_mem_distinguished_iff]
    exact f.range_mem_distinguished
  image_mem_iff S := by
    rw [Set.image_comp, g.image_mem_distinguished_iff, f.image_mem_distinguished_iff]

@[simp, grind =] lemma id_apply (h : Set.univ ∈ M.distinguished) (x : M) : id h x = x := rfl
@[simp, grind =] lemma comp_apply (g : MarkedMetricEmb N P) (f : MarkedMetricEmb M N) (x : M) :
    g.comp f x = g (f x) := rfl

theorem comp_assoc (h : MarkedMetricEmb P Q) (g : MarkedMetricEmb N P) (f : MarkedMetricEmb M N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp]
theorem comp_id (f : MarkedMetricEmb M N) (h : Set.univ ∈ M.distinguished) :
    f.comp (id h) = f := ext fun _ ↦ rfl

@[simp]
theorem id_comp (f : MarkedMetricEmb M N) (h : Set.univ ∈ N.distinguished) :
    (id h).comp f = f := ext fun _ ↦ rfl

/-- Corestriction of a marked metric embedding `f : M → N` to its range yields a marked metric
isomorphism `M ≃ N.restrict (Set.range f) f.range_mem`. -/
noncomputable def toIsoRestrict (f : MarkedMetricEmb M N) :
    MarkedMetricIso M (N.restrict (Set.range f) f.range_mem) where
  toIsometryEquiv := f.isometry.isometryEquivOnRange
  map_distinguished_iff S := by
    change ((↑) : Set.range f → N) '' (f.isometry.isometryEquivOnRange '' S) ∈ N.distinguished ↔
      S ∈ M.distinguished
    have hEq : ((↑) : Set.range f → N) '' (f.isometry.isometryEquivOnRange '' S) = f '' S := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨f x, ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, rfl⟩
    rw [hEq, f.image_mem_distinguished_iff]

@[simp, grind =]
lemma coe_toIsoRestrict_apply (f : MarkedMetricEmb M N) (x : M) :
    (f.toIsoRestrict x).1 = f x := rfl

@[simp, grind =]
lemma apply_toIsoRestrict_symm (f : MarkedMetricEmb M N)
    (y : N.restrict (Set.range f) f.range_mem) :
    f (f.toIsoRestrict.symm y) = y.1 := by
  have h := congrArg (fun z : N.restrict (Set.range f) f.range_mem ↦ z.1)
    (f.toIsoRestrict.apply_symm_apply y)
  simpa only [coe_toIsoRestrict_apply] using h

end Basic

end MarkedMetricEmb

/-- Upgrade a marked metric isomorphism `φ : M ≃ N` to a marked metric embedding when
`Set.univ ∈ M.distinguished`. -/
def MarkedMetricIso.toEmb {M N : MarkedMetricSpace.{u}} (φ : MarkedMetricIso M N)
    (h : Set.univ ∈ M.distinguished) : MarkedMetricEmb M N where
  toFun := φ
  isometry' := φ.isometry
  range_mem := by
    rw [φ.surjective.range_eq]
    have h' := (φ.map_distinguished_iff Set.univ).mpr h
    simpa [Set.image_univ, φ.surjective.range_eq] using h'
  image_mem_iff := φ.map_distinguished_iff

@[simp, grind =]
lemma MarkedMetricIso.toEmb_apply {M N : MarkedMetricSpace.{u}} (φ : MarkedMetricIso M N)
    (h : Set.univ ∈ M.distinguished) (x : M) : φ.toEmb h x = φ x := rfl

/-- The canonical inclusion embedding of `M.restrict S hS` into `M`. -/
def MarkedMetricSpace.restrictEmb (M : MarkedMetricSpace.{u}) (S : Set M)
    (hS : S ∈ M.distinguished) : MarkedMetricEmb (M.restrict S hS) M where
  toFun := ((↑) : S → M)
  isometry' := isometry_subtype_coe
  range_mem := by
    change Set.range ((↑) : S → M) ∈ M.distinguished
    rw [Subtype.range_coe]
    exact hS
  image_mem_iff _ := Iff.rfl

@[simp, grind =]
lemma MarkedMetricSpace.restrictEmb_apply (M : MarkedMetricSpace.{u}) (S : Set M)
    (hS : S ∈ M.distinguished) (x : M.restrict S hS) : M.restrictEmb S hS x = x.1 := rfl

/-- Factoring a marked metric embedding through its range restriction recovers the embedding. -/
@[simp]
theorem MarkedMetricEmb.restrictEmb_comp_toIsoRestrict {M N : MarkedMetricSpace.{u}}
    (f : MarkedMetricEmb M N) (hM : Set.univ ∈ M.distinguished) :
    (N.restrictEmb (Set.range f) f.range_mem).comp (f.toIsoRestrict.toEmb hM) = f :=
  MarkedMetricEmb.ext fun _ ↦ rfl

/-! ### Automorphism-Orbit Equivalence of Embeddings -/

namespace MarkedMetricEmb

/-- Two embeddings `f, g : MarkedMetricEmb M N` are equivalent up to `Aut(N)` when there exists
`φ : MarkedMetricIso N N` with `φ ∘ f = g`. -/
def autSetoid (M N : MarkedMetricSpace.{u}) : Setoid (MarkedMetricEmb M N) where
  r f g := ∃ φ : MarkedMetricIso N N, φ.toIsometryEquiv ∘ f = g
  iseqv :=
    ⟨fun _ ↦ ⟨1, funext fun _ ↦ rfl⟩,
     fun {f g} ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, funext fun x ↦ by
       have hx : φ (f x) = g x := congrFun hφ x
       change φ.symm (g x) = f x
       rw [← hx, φ.symm_apply_apply]⟩,
     fun {f g h} ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ * φ, funext fun x ↦ by
       have hx₁ : φ (f x) = g x := congrFun hφ x
       have hx₂ : ψ (g x) = h x := congrFun hψ x
       change ψ (φ (f x)) = h x
       rw [hx₁, hx₂]⟩⟩

lemma autSetoid_iff {M N : MarkedMetricSpace.{u}} {f g : MarkedMetricEmb M N} :
    (autSetoid M N).r f g ↔ ∃ φ : MarkedMetricIso N N, φ.toIsometryEquiv ∘ f = g := Iff.rfl

lemma autSetoid_iff_apply {M N : MarkedMetricSpace.{u}} {f g : MarkedMetricEmb M N} :
    (autSetoid M N).r f g ↔ ∃ φ : MarkedMetricIso N N, ∀ x, φ (f x) = g x := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, fun x ↦ congrFun hφ x⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, funext hφ⟩

end MarkedMetricEmb

/-! ### Marked Fraïssé Classes -/

namespace MarkedMetricClass

/-- Hereditary property (`HP`) for a class `C` of marked metric spaces: every restriction of a
member of `C` to a distinguished subset is isomorphic to a member of `C`. -/
def HasHP (C : Set MarkedMetricSpace.{u}) : Prop :=
  ∀ M ∈ C, ∀ S (hS : S ∈ M.distinguished), ∃ N ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) N)

/-- Joint embedding property (`JEP`) for a class `C` of marked metric spaces. -/
def HasJEP (C : Set MarkedMetricSpace.{u}) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∃ D ∈ C, Nonempty (MarkedMetricEmb A D) ∧ Nonempty (MarkedMetricEmb B D)

/-- Amalgamation property (`AP`) for a class `C` of marked metric spaces. -/
def HasAP (C : Set MarkedMetricSpace.{u}) : Prop :=
  ∀ A ∈ C, ∀ B₁ ∈ C, ∀ B₂ ∈ C,
    ∀ (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂),
      ∃ D ∈ C, ∃ (k₁ : MarkedMetricEmb B₁ D) (k₂ : MarkedMetricEmb B₂ D),
        k₁.comp i₁ = k₂.comp i₂

/-- Essential countability of a class `C` of marked metric spaces: there is a countable subclass
`C₀ ⊆ C` meeting every isomorphism type in `C`. -/
def IsEssentiallyCountable (C : Set MarkedMetricSpace.{u}) : Prop :=
  ∃ C₀ ⊆ C, C₀.Countable ∧ ∀ M ∈ C, ∃ N ∈ C₀, Nonempty (MarkedMetricIso M N)

lemma hasHP_def (C : Set MarkedMetricSpace.{u}) :
    HasHP C ↔ ∀ M ∈ C, ∀ S (hS : S ∈ M.distinguished),
      ∃ N ∈ C, Nonempty (MarkedMetricIso (M.restrict S hS) N) := Iff.rfl

lemma hasJEP_def (C : Set MarkedMetricSpace.{u}) :
    HasJEP C ↔ ∀ A ∈ C, ∀ B ∈ C,
      ∃ D ∈ C, Nonempty (MarkedMetricEmb A D) ∧ Nonempty (MarkedMetricEmb B D) := Iff.rfl

lemma hasAP_def (C : Set MarkedMetricSpace.{u}) :
    HasAP C ↔ ∀ A ∈ C, ∀ B₁ ∈ C, ∀ B₂ ∈ C,
      ∀ (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂),
        ∃ D ∈ C, ∃ (k₁ : MarkedMetricEmb B₁ D) (k₂ : MarkedMetricEmb B₂ D),
          k₁.comp i₁ = k₂.comp i₂ := Iff.rfl

lemma isEssentiallyCountable_def (C : Set MarkedMetricSpace.{u}) :
    IsEssentiallyCountable C ↔
      ∃ C₀ ⊆ C, C₀.Countable ∧ ∀ M ∈ C, ∃ N ∈ C₀, Nonempty (MarkedMetricIso M N) := Iff.rfl

end MarkedMetricClass

/-- A marked Fraïssé class of marked metric spaces: nonempty, containing `Set.univ` as a
distinguished subset in every member, essentially countable, with countably many `Aut(B)`-orbits
of embeddings `A → B` for all `A, B ∈ C`, and satisfying `HP`, `JEP`, and `AP`. -/
structure IsMarkedFraisse (C : Set MarkedMetricSpace.{u}) : Prop where
  /-- The class is nonempty. -/
  nonempty : C.Nonempty
  /-- Every member of `C` has its whole carrier distinguished. -/
  univ_mem : ∀ M ∈ C, Set.univ ∈ M.distinguished
  /-- The class has countably many isomorphism types. -/
  essentiallyCountable : MarkedMetricClass.IsEssentiallyCountable C
  /-- For any `A, B ∈ C`, there are countably many `Aut(B)`-orbits of embeddings `A → B`. -/
  countable_emb_quot : ∀ A ∈ C, ∀ B ∈ C, Countable (Quotient (MarkedMetricEmb.autSetoid A B))
  /-- Hereditary property. -/
  hp : MarkedMetricClass.HasHP C
  /-- Joint embedding property. -/
  jep : MarkedMetricClass.HasJEP C
  /-- Amalgamation property. -/
  ap : MarkedMetricClass.HasAP C

namespace IsMarkedFraisse

/-- Convenience constructor for `IsMarkedFraisse` when the full embedding type
`MarkedMetricEmb A B` is countable for all `A, B ∈ C`. -/
theorem of_countable_emb {C : Set MarkedMetricSpace.{u}}
    (hnonempty : C.Nonempty)
    (huniv : ∀ M ∈ C, Set.univ ∈ M.distinguished)
    (hEC : MarkedMetricClass.IsEssentiallyCountable C)
    (hcnt : ∀ A ∈ C, ∀ B ∈ C, Countable (MarkedMetricEmb A B))
    (hHP : MarkedMetricClass.HasHP C)
    (hJEP : MarkedMetricClass.HasJEP C)
    (hAP : MarkedMetricClass.HasAP C) :
    IsMarkedFraisse C where
  nonempty := hnonempty
  univ_mem := huniv
  essentiallyCountable := hEC
  countable_emb_quot A hA B hB := by
    have : Countable (MarkedMetricEmb A B) := hcnt A hA B hB
    exact Quotient.countable
  hp := hHP
  jep := hJEP
  ap := hAP

/-- Convenience constructor for `IsMarkedFraisse` when every member of `C` has a finite carrier
(so `MarkedMetricEmb A B` injects into the finite function space `A → B`). -/
theorem of_finite {C : Set MarkedMetricSpace.{u}}
    (hnonempty : C.Nonempty)
    (huniv : ∀ M ∈ C, Set.univ ∈ M.distinguished)
    (hEC : MarkedMetricClass.IsEssentiallyCountable C)
    (hfin : ∀ M ∈ C, Finite M)
    (hHP : MarkedMetricClass.HasHP C)
    (hJEP : MarkedMetricClass.HasJEP C)
    (hAP : MarkedMetricClass.HasAP C) :
    IsMarkedFraisse C :=
  of_countable_emb hnonempty huniv hEC
    (fun A hA B hB ↦ by
      have : Finite A := hfin A hA
      have : Finite B := hfin B hB
      have : Finite (MarkedMetricEmb A B) := Finite.of_injective _ DFunLike.coe_injective
      infer_instance)
    hHP hJEP hAP

end IsMarkedFraisse

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The finite unit-discrete marked metric space on `ULift (Fin n)` with `dist x y = 1` for
`x ≠ y`, in which every subset is distinguished. -/
def unitDiscreteMarkedSpace (n : ℕ) : MarkedMetricSpace.{u} where
  carrier := ULift.{u} (Fin n)
  metricSpace :=
    MetricSpace.ofDistTopology
      (fun x y ↦ if x = y then (0 : ℝ) else 1)
      (fun x ↦ by simp)
      (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
      (fun x y z ↦ by
        by_cases hxz : x = z
        · subst hxz
          by_cases hxy : x = y <;> simp [hxy, eq_comm]
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [hxy]
            · simp [hxz, hxy, hyz])
      (fun _ ↦ by
        constructor
        · intro _ x hx
          refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
          by_cases hxy : x = y
          · exact hxy ▸ hx
          · exfalso
            rw [ite_eq_right hxy] at hy
            exact lt_irrefl (1 : ℝ) hy
        · intro _
          exact isOpen_discrete _)
      (fun x y h ↦ by
        by_contra hne
        rw [ite_eq_right hne] at h
        exact one_ne_zero h)
  distinguished := Set.univ
  countable_distinguished := Set.to_countable _
  inter_mem _ _ _ _ _ := trivial

@[simp]
lemma mem_unitDiscreteMarkedSpace_distinguished (n : ℕ)
    (S : Set (unitDiscreteMarkedSpace.{u} n)) :
    S ∈ (unitDiscreteMarkedSpace.{u} n).distinguished := trivial

lemma unitDiscreteMarkedSpace_dist_ne (n : ℕ) ⦃x y : unitDiscreteMarkedSpace.{u} n⦄
    (h : x ≠ y) : dist x y = 1 :=
  ite_eq_right h

/-- `unitDiscreteMarkedSpace n` has a finite carrier. -/
instance instFiniteUnitDiscreteMarkedSpace (n : ℕ) :
    Finite (unitDiscreteMarkedSpace.{u} n) :=
  inferInstanceAs (Finite (ULift.{u} (Fin n)))

/-- `unitDiscreteMarkedSpace 2` is a nontrivial marked metric space. -/
instance instNontrivialUnitDiscreteMarkedSpaceTwo :
    Nontrivial (unitDiscreteMarkedSpace.{u} 2) :=
  ⟨⟨(ULift.up ⟨0, by decide⟩ : ULift.{u} (Fin 2)),
    (ULift.up ⟨1, by decide⟩ : ULift.{u} (Fin 2)),
    fun h ↦ by
      have h01 : (0 : ℕ) = 1 := congrArg (fun z : ULift.{u} (Fin 2) ↦ z.down.val) h
      omega⟩⟩

/-- The isomorphism-closed class of finite unit-discrete marked metric spaces with all subsets
distinguished. -/
def unitDiscreteMarkedClass : Set MarkedMetricSpace.{u} :=
  {M | ∃ n : ℕ, Nonempty (MarkedMetricIso M (unitDiscreteMarkedSpace.{u} n))}

lemma mem_unitDiscreteMarkedClass_iff {M : MarkedMetricSpace.{u}} :
    M ∈ unitDiscreteMarkedClass.{u} ↔
      ∃ n : ℕ, Nonempty (MarkedMetricIso M (unitDiscreteMarkedSpace.{u} n)) := Iff.rfl

private lemma unitDiscrete_dist_ne_of_mem {M : MarkedMetricSpace.{u}}
    (hM : M ∈ unitDiscreteMarkedClass.{u}) ⦃x y : M⦄ (hxy : x ≠ y) :
    dist x y = 1 := by
  rcases hM with ⟨n, ⟨φ⟩⟩
  rw [← φ.dist_eq, unitDiscreteMarkedSpace_dist_ne n (φ.injective.ne hxy)]

private lemma unitDiscrete_all_distinguished {M : MarkedMetricSpace.{u}}
    (hM : M ∈ unitDiscreteMarkedClass.{u}) (S : Set M) : S ∈ M.distinguished := by
  rcases hM with ⟨n, ⟨φ⟩⟩
  exact (φ.image_mem_distinguished_iff S).mp trivial

private def mkIsoUnitDiscrete {M : MarkedMetricSpace.{u}}
    (hdist : ∀ ⦃x y : M⦄, x ≠ y → dist x y = 1)
    (hall : ∀ S : Set M, S ∈ M.distinguished) {n : ℕ}
    (e : M ≃ unitDiscreteMarkedSpace.{u} n) :
    MarkedMetricIso M (unitDiscreteMarkedSpace.{u} n) where
  toIsometryEquiv :=
    { toEquiv := e
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        change dist (e x) (e y) = dist x y
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [unitDiscreteMarkedSpace_dist_ne n (e.injective.ne hxy), hdist hxy] }
  map_distinguished_iff S := ⟨fun _ ↦ hall S, fun _ ↦ trivial⟩

private def mkEmbUnitDiscrete {M N : MarkedMetricSpace.{u}}
    (hM : ∀ ⦃x y : M⦄, x ≠ y → dist x y = 1)
    (hN : ∀ ⦃x y : N⦄, x ≠ y → dist x y = 1)
    (hallM : ∀ S : Set M, S ∈ M.distinguished)
    (hallN : ∀ S : Set N, S ∈ N.distinguished)
    (f : M → N) (hf : Injective f) : MarkedMetricEmb M N where
  toFun := f
  isometry' := Isometry.of_dist_eq fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hN (hf.ne hxy), hM hxy]
  range_mem := hallN _
  image_mem_iff S := ⟨fun _ ↦ hallM S, fun _ ↦ hallN _⟩

/-- Positive nontrivial witness: `unitDiscreteMarkedClass` is a marked Fraïssé class containing
the nontrivial space `unitDiscreteMarkedSpace 2`. -/
theorem isMarkedFraisse_unitDiscreteMarkedClass :
    IsMarkedFraisse unitDiscreteMarkedClass.{u} := by
  classical
  refine IsMarkedFraisse.of_finite
    ⟨unitDiscreteMarkedSpace 2, 2, ⟨MarkedMetricIso.refl _⟩⟩
    (fun M hM ↦ unitDiscrete_all_distinguished hM Set.univ)
    ⟨Set.range unitDiscreteMarkedSpace.{u},
      by rintro _ ⟨n, rfl⟩; exact ⟨n, ⟨MarkedMetricIso.refl _⟩⟩,
      Set.countable_range _,
      fun M ⟨n, hφ⟩ ↦ ⟨unitDiscreteMarkedSpace n, ⟨n, rfl⟩, hφ⟩⟩
    (fun M ⟨n, ⟨φ⟩⟩ ↦ Finite.of_equiv _ φ.toIsometryEquiv.toEquiv.symm)
    ?_ ?_ ?_
  · intro M hM S hS
    have hfinM : Finite M := by
      rcases hM with ⟨n, ⟨φ⟩⟩
      exact Finite.of_equiv _ φ.toIsometryEquiv.toEquiv.symm
    have hfinS : Fintype S := Fintype.ofFinite S
    let e : (M.restrict S hS) ≃ unitDiscreteMarkedSpace.{u} (Fintype.card S) :=
      (Fintype.equivFin S).trans Equiv.ulift.symm
    have hiso : MarkedMetricIso (M.restrict S hS) (unitDiscreteMarkedSpace (Fintype.card S)) :=
      mkIsoUnitDiscrete (M := M.restrict S hS)
        (fun x y hxy ↦ unitDiscrete_dist_ne_of_mem hM (Subtype.val_injective.ne hxy))
        (fun _ ↦ unitDiscrete_all_distinguished hM _) e
    exact ⟨unitDiscreteMarkedSpace (Fintype.card S), ⟨Fintype.card S, ⟨MarkedMetricIso.refl _⟩⟩,
      ⟨hiso⟩⟩
  · intro A hA B hB
    rcases hA with ⟨n, ⟨φA⟩⟩
    rcases hB with ⟨m, ⟨φB⟩⟩
    let D := unitDiscreteMarkedSpace.{u} (n + m)
    have hD : D ∈ unitDiscreteMarkedClass.{u} := ⟨n + m, ⟨MarkedMetricIso.refl _⟩⟩
    let fA : A → D := fun a ↦ (ULift.up (Fin.castAdd m (φA a).down) : ULift.{u} (Fin (n + m)))
    let fB : B → D := fun b ↦ (ULift.up (Fin.natAdd n (φB b).down) : ULift.{u} (Fin (n + m)))
    have hfA : Injective fA := fun x y h ↦
      φA.injective (ULift.down_injective (Fin.castAdd_injective n m (congrArg ULift.down h)))
    have hfB : Injective fB := fun x y h ↦
      φB.injective (ULift.down_injective (Fin.natAdd_injective m n (congrArg ULift.down h)))
    exact ⟨D, hD,
      ⟨mkEmbUnitDiscrete (unitDiscrete_dist_ne_of_mem ⟨n, ⟨φA⟩⟩)
        (unitDiscreteMarkedSpace_dist_ne _)
        (unitDiscrete_all_distinguished ⟨n, ⟨φA⟩⟩) (fun _ ↦ trivial) fA hfA⟩,
      ⟨mkEmbUnitDiscrete (unitDiscrete_dist_ne_of_mem ⟨m, ⟨φB⟩⟩)
        (unitDiscreteMarkedSpace_dist_ne _)
        (unitDiscrete_all_distinguished ⟨m, ⟨φB⟩⟩) (fun _ ↦ trivial) fB hfB⟩⟩
  · intro A hA B₁ hB₁ B₂ hB₂ i₁ i₂
    have hfinB₁ : Finite B₁ := by
      rcases hB₁ with ⟨n, ⟨φ⟩⟩
      exact Finite.of_equiv _ φ.toIsometryEquiv.toEquiv.symm
    have hfinB₂ : Finite B₂ := by
      rcases hB₂ with ⟨m, ⟨φ⟩⟩
      exact Finite.of_equiv _ φ.toIsometryEquiv.toEquiv.symm
    let R := {y : B₂ // y ∉ Set.range i₂}
    have hfinB₁' : Fintype B₁ := Fintype.ofFinite B₁
    have hfinR : Fintype R := Fintype.ofFinite R
    let k := Fintype.card (B₁ ⊕ R)
    let D := unitDiscreteMarkedSpace.{u} k
    let e : (B₁ ⊕ R) ≃ D := (Fintype.equivFin (B₁ ⊕ R)).trans Equiv.ulift.symm
    have hD : D ∈ unitDiscreteMarkedClass.{u} := ⟨k, ⟨MarkedMetricIso.refl _⟩⟩
    let g₁ : B₁ → D := fun b ↦ e (Sum.inl b)
    let g₂ : B₂ → D := fun b ↦
      if h : b ∈ Set.range i₂ then e (Sum.inl (i₁ h.choose)) else e (Sum.inr ⟨b, h⟩)
    have hg₁ : Injective g₁ := fun x y h ↦ Sum.inl_injective (e.injective h)
    have hg₂ : Injective g₂ := by
      intro x y h
      by_cases hx : x ∈ Set.range i₂ <;> by_cases hy : y ∈ Set.range i₂
      · simp only [g₂, dite_eq_left hx, dite_eq_left hy] at h
        have hch : hx.choose = hy.choose := i₁.injective (Sum.inl_injective (e.injective h))
        rw [← hx.choose_spec, ← hy.choose_spec, hch]
      · simp only [g₂, dite_eq_left hx, dite_eq_right hy] at h
        exact absurd (e.injective h) (by simp)
      · simp only [g₂, dite_eq_right hx, dite_eq_left hy] at h
        exact absurd (e.injective h) (by simp)
      · simp only [g₂, dite_eq_right hx, dite_eq_right hy] at h
        exact congrArg Subtype.val (Sum.inr_injective (e.injective h))
    let k₁ : MarkedMetricEmb B₁ D :=
      mkEmbUnitDiscrete (unitDiscrete_dist_ne_of_mem hB₁) (unitDiscreteMarkedSpace_dist_ne _)
        (unitDiscrete_all_distinguished hB₁) (fun _ ↦ trivial) g₁ hg₁
    let k₂ : MarkedMetricEmb B₂ D :=
      mkEmbUnitDiscrete (unitDiscrete_dist_ne_of_mem hB₂) (unitDiscreteMarkedSpace_dist_ne _)
        (unitDiscrete_all_distinguished hB₂) (fun _ ↦ trivial) g₂ hg₂
    refine ⟨D, hD, k₁, k₂, MarkedMetricEmb.ext fun a ↦ ?_⟩
    have ha : i₂ a ∈ Set.range i₂ := ⟨a, rfl⟩
    change g₁ (i₁ a) = g₂ (i₂ a)
    simp only [g₁, g₂, dite_eq_left ha]
    have hch : ha.choose = a := i₂.injective ha.choose_spec
    rw [hch]

/-- Negative witness: the class of marked metric spaces isomorphic to the 2-point unit-discrete
space fails `HasHP` and is therefore not a marked Fraïssé class. -/
theorem not_isMarkedFraisse_twoPointDiscreteMarkedClass :
    ¬ IsMarkedFraisse
      {M : MarkedMetricSpace.{u} |
        Nonempty (MarkedMetricIso M (unitDiscreteMarkedSpace.{u} 2))} := by
  intro hF
  let M := unitDiscreteMarkedSpace.{u} 2
  have hM : M ∈ {N : MarkedMetricSpace.{u} |
      Nonempty (MarkedMetricIso N (unitDiscreteMarkedSpace.{u} 2))} :=
    ⟨MarkedMetricIso.refl M⟩
  let x₀ : M := (ULift.up ⟨0, by decide⟩ : ULift.{u} (Fin 2))
  let x₁ : M := (ULift.up ⟨1, by decide⟩ : ULift.{u} (Fin 2))
  let S : Set M := {x₀}
  obtain ⟨N, ⟨ψ⟩, ⟨φ⟩⟩ := hF.hp M hM S trivial
  let e : S ≃ M := (φ.trans ψ).toIsometryEquiv.toEquiv
  have h01 : e.symm x₀ = e.symm x₁ :=
    Subtype.ext ((e.symm x₀).2.trans (e.symm x₁).2.symm)
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have hval : (0 : ℕ) = 1 := congrArg (fun z : ULift.{u} (Fin 2) ↦ z.down.val) h
    omega
  exact hne (e.symm.injective h01)

end Witnesses

end Papers.arxiv_2502_14813
