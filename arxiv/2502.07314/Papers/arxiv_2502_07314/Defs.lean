module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranshu Gaba, Arnab Sur, "Recognizing
   Numbers", arXiv:2502.07314, https://arxiv.org/abs/2502.07314. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_07314/README.md.
-/

public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Recognizing Numbers: Core Definitions and Closure Properties

Core definitions and foundational API for the Lean 4 formalization of Pranshu Gaba and Arnab Sur,
*"Recognizing Numbers"* (`arXiv:2502.07314`).

## Main definitions

- `Papers.arxiv_2502_07314.IsRecognizedBy`, `IsRecognizable`, `recSet`: recognizability of
  subsets of a multiplicative monoid by morphisms into finite monoids (Section 2).
- `Papers.arxiv_2502_07314.IsAddRecognizedBy`, `IsAddRecognizable`, `addRecSet`: additive
  counterparts for additive monoids.
- `Papers.arxiv_2502_07314.IsArbitrarilyDivisible`, `IsAddArbitrarilyDivisible`: arbitrarily
  divisible monoids (Definition `def:arbitrarily-divisible`, `main.tex:173-176`).
- `Papers.arxiv_2502_07314.IsUltimatelyPeriodic`, `IsPeriodic`: periodicity predicates for
  `ℕ` and `ℤ` (Sections 3.1 and 3.2).
- `Papers.arxiv_2502_07314.IsNonTrivialProp`: non-trivial properties (neither finite nor
  co-finite, Section 4.1).
- `Papers.arxiv_2502_07314.NatSeq`, `IntSeq`, `natSeqLen`, `intSeqLen`: finitely supported
  sequences of natural numbers (`N*`) and integers (`Z*`) and their sequence lengths
  (Sections 4.1 and 4.2).

## Main results

- `isRecognizable_iff_surjective`: equivalence between recognizability by an arbitrary finite
  monoid morphism and by a surjective one (`main.tex:111`).
- `isRecognizable_freeMonoid_iff_isRegular`: equivalence with `Cslib`'s `Language.IsRegular` on
  `FreeMonoid α` via `Language.IsRegular.iff_finite_monoid`.
- `IsRecognizable.union`, `IsRecognizable.inter`, `IsRecognizable.compl` (Proposition
  `prop:closure-properties-rec`, `main.tex:114-119`): Boolean closure of recognizable subsets.
-/

public section

namespace Papers.arxiv_2502_07314

/-! ### Multiplicative and Additive Recognizability -/

/-- A subset `S` of a monoid `M` is *recognized by* a monoid `N` if there exist a monoid
homomorphism `φ : M →* N` and a subset `T ⊆ N` with `φ ⁻¹' T = S` (`main.tex:108`). -/
def IsRecognizedBy {M : Type*} [Monoid M] (N : Type*) [Monoid N] (S : Set M) : Prop :=
  ∃ (φ : M →* N) (T : Set N), φ ⁻¹' T = S

/-- A subset `S` of a monoid `M` is *recognizable* if it is recognized by some finite monoid
(`main.tex:109`). Quantifying over finite monoids in `Type 0` is equivalent to quantifying over
any universe, as shown in `isRecognizable_of_finite_monoid`. -/
def IsRecognizable {M : Type*} [Monoid M] (S : Set M) : Prop :=
  ∃ (N : Type) (_ : Monoid N) (_ : Finite N), IsRecognizedBy N S

/-- The collection `Rec(M)` of all recognizable subsets of a monoid `M` (`main.tex:110`). -/
def recSet (M : Type*) [Monoid M] : Set (Set M) :=
  {S | IsRecognizable S}

/-- A subset `S` of an additive monoid `M` is *additively recognized by* an additive monoid `N`
if there exist `φ : M →+ N` and `T ⊆ N` with `φ ⁻¹' T = S`. -/
def IsAddRecognizedBy {M : Type*} [AddMonoid M] (N : Type*) [AddMonoid N] (S : Set M) : Prop :=
  ∃ (φ : M →+ N) (T : Set N), φ ⁻¹' T = S

/-- A subset `S` of an additive monoid `M` is *additively recognizable* if it is recognized by
some finite additive monoid. -/
def IsAddRecognizable {M : Type*} [AddMonoid M] (S : Set M) : Prop :=
  ∃ (N : Type) (_ : AddMonoid N) (_ : Finite N), IsAddRecognizedBy N S

/-- The collection `Rec(M, +, 0)` of all additively recognizable subsets of an additive
monoid `M`. -/
def addRecSet (M : Type*) [AddMonoid M] : Set (Set M) :=
  {S | IsAddRecognizable S}

@[simp]
theorem mem_recSet_iff {M : Type*} [Monoid M] {S : Set M} :
    S ∈ recSet M ↔ IsRecognizable S :=
  Iff.rfl

@[simp]
theorem mem_addRecSet_iff {M : Type*} [AddMonoid M] {S : Set M} :
    S ∈ addRecSet M ↔ IsAddRecognizable S :=
  Iff.rfl

/-- Helper carrier in `Type 0` avoiding instance diamonds with `Fin.instMul`. -/
private structure FinTag (n : ℕ) where
  val : Fin n

/-- Any preimage under a monoid homomorphism into a finite monoid (in any universe) is
recognizable. -/
theorem isRecognizable_of_finite_monoid {M N : Type*} [Monoid M] [Monoid N] [Finite N]
    (φ : M →* N) (T : Set N) : IsRecognizable (φ ⁻¹' T) := by
  classical
  let eFin : N ≃ Fin (Nat.card N) := Finite.equivFin N
  let eTag : Fin (Nat.card N) ≃ FinTag (Nat.card N) :=
    { toFun := FinTag.mk
      invFun := FinTag.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : N ≃ FinTag (Nat.card N) := eFin.trans eTag
  let instMon : Monoid (FinTag (Nat.card N)) := e.symm.monoid
  have instFin : Finite (FinTag (Nat.card N)) := Finite.of_equiv N e
  let ψ : M →* FinTag (Nat.card N) :=
    { toFun := fun x ↦ e (φ x)
      map_one' := by
        change e (φ 1) = e 1
        rw [map_one]
      map_mul' := fun x y ↦ by
        change e (φ (x * y)) = e (e.symm (e (φ x)) * e.symm (e (φ y)))
        simp [map_mul] }
  refine ⟨FinTag (Nat.card N), instMon, instFin, ψ, e.symm ⁻¹' T, ?_⟩
  ext x
  simp [ψ]

/-- Semantic characterization of `IsRecognizedBy`. -/
theorem isRecognizedBy_iff {M N : Type*} [Monoid M] [Monoid N] {S : Set M} :
    IsRecognizedBy N S ↔ ∃ (φ : M →* N) (T : Set N), φ ⁻¹' T = S :=
  Iff.rfl

/-- Semantic characterization of `IsAddRecognizedBy`. -/
theorem isAddRecognizedBy_iff {M N : Type*} [AddMonoid M] [AddMonoid N] {S : Set M} :
    IsAddRecognizedBy N S ↔ ∃ (φ : M →+ N) (T : Set N), φ ⁻¹' T = S :=
  Iff.rfl

/-- A subset `S` of a monoid `M` is recognizable iff it is recognized by a finite monoid
in `Type 0`. -/
theorem isRecognizable_iff_exists_monoid {M : Type*} [Monoid M] {S : Set M} :
    IsRecognizable S ↔
      ∃ (N : Type) (_ : Monoid N) (_ : Finite N) (φ : M →* N) (T : Set N), φ ⁻¹' T = S := by
  constructor
  · rintro ⟨N, _, _, φ, T, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩
  · rintro ⟨N, _, _, φ, T, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩

/-- A subset `S` of an additive monoid `M` is additively recognizable iff it is recognized by
a finite additive monoid in `Type 0`. -/
theorem isAddRecognizable_iff_exists_addMonoid {M : Type*} [AddMonoid M] {S : Set M} :
    IsAddRecognizable S ↔
      ∃ (N : Type) (_ : AddMonoid N) (_ : Finite N) (φ : M →+ N) (T : Set N), φ ⁻¹' T = S := by
  constructor
  · rintro ⟨N, _, _, φ, T, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩
  · rintro ⟨N, _, _, φ, T, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩

/-- Equivalence between recognizability by a finite monoid morphism and by a *surjective*
finite monoid morphism (`main.tex:111`). -/
theorem isRecognizable_iff_surjective {M : Type*} [Monoid M] {S : Set M} :
    IsRecognizable S ↔
      ∃ (N : Type) (_ : Monoid N) (_ : Finite N) (φ : M →* N) (T : Set N),
        Function.Surjective φ ∧ φ ⁻¹' T = S := by
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    refine ⟨MonoidHom.mrange φ, inferInstance, inferInstance, φ.mrangeRestrict,
      (Subtype.val : MonoidHom.mrange φ → N) ⁻¹' T, φ.mrangeRestrict_surjective, ?_⟩
    ext x
    rfl
  · rintro ⟨N, _, _, φ, T, _, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩

/-- Every subset of a finite monoid is recognizable. -/
theorem isRecognizable_of_finite {M : Type*} [Monoid M] [Finite M] (S : Set M) :
    IsRecognizable S := by
  simpa using isRecognizable_of_finite_monoid (MonoidHom.id M) S

/-- Recognizable subsets are closed under inverse monoid homomorphisms (`main.tex:27`). -/
theorem isRecognizable_preimage {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    {S : Set N} (hS : IsRecognizable S) : IsRecognizable (f ⁻¹' S) := by
  rcases hS with ⟨K, _, _, φ, T, rfl⟩
  exact ⟨K, inferInstance, inferInstance, φ.comp f, T, rfl⟩

/-- Transport of recognizability along a monoid isomorphism (preimage form). -/
theorem isRecognizable_mulEquiv_preimage_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {S : Set N} : IsRecognizable (e ⁻¹' S) ↔ IsRecognizable S := by
  constructor
  · intro h
    have h' := isRecognizable_preimage e.symm.toMonoidHom h
    have heq : (e.symm.toMonoidHom : N → M) ⁻¹' (e ⁻¹' S) = S := by
      ext x
      simp
    rwa [heq] at h'
  · intro h
    exact isRecognizable_preimage e.toMonoidHom h

/-- Transport of recognizability along a monoid isomorphism (image form). -/
theorem isRecognizable_mulEquiv_image_iff {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {S : Set M} : IsRecognizable (e '' S) ↔ IsRecognizable S := by
  rw [← isRecognizable_mulEquiv_preimage_iff e]
  have heq : (e : M → N) ⁻¹' (e '' S) = S := Set.preimage_image_eq S e.injective
  rw [heq]

/-- A subset of `FreeMonoid α` is recognizable by a finite monoid iff the corresponding
language in `Cslib` is regular (`Cslib.Computability.Languages.SyntacticMonoid`). -/
theorem isRecognizable_freeMonoid_iff_isRegular {α : Type} (S : Set (FreeMonoid α)) :
    IsRecognizable S ↔
      Language.IsRegular (((FreeMonoid.ofList : List α → FreeMonoid α) ⁻¹' S) : Language α) := by
  let l : Language α := (FreeMonoid.ofList : List α → FreeMonoid α) ⁻¹' S
  change IsRecognizable S ↔ l.IsRegular
  rw [Language.IsRegular.iff_finite_monoid]
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, rfl⟩
  · rintro ⟨N, _, _, φ, T, h⟩
    refine ⟨N, inferInstance, inferInstance, φ, T, ?_⟩
    ext w
    have hmem : FreeMonoid.toList w ∈ (φ ∘ FreeMonoid.ofList) ⁻¹' T ↔
        FreeMonoid.toList w ∈ l :=
      h ▸ Iff.rfl
    exact hmem

/-! ### Closure Properties (`prop:closure-properties-rec`, `main.tex:114-119`) -/

/-- The empty subset of any monoid is recognizable. -/
theorem isRecognizable_empty {M : Type*} [Monoid M] : IsRecognizable (∅ : Set M) := by
  simpa using isRecognizable_of_finite_monoid (1 : M →* Unit) (∅ : Set Unit)

/-- The universal subset of any monoid is recognizable. -/
theorem isRecognizable_univ {M : Type*} [Monoid M] : IsRecognizable (Set.univ : Set M) := by
  simpa using isRecognizable_of_finite_monoid (1 : M →* Unit) (Set.univ : Set Unit)

/-- Proposition `prop:closure-properties-rec` (complement, `main.tex:117`):
the complement of a recognizable subset is recognizable. -/
theorem IsRecognizable.compl {M : Type*} [Monoid M] {S : Set M} (hS : IsRecognizable S) :
    IsRecognizable Sᶜ := by
  rcases hS with ⟨N, _, _, φ, T, rfl⟩
  exact ⟨N, inferInstance, inferInstance, φ, Tᶜ, rfl⟩

/-- Complement preserves and reflects recognizability. -/
theorem isRecognizable_compl_iff {M : Type*} [Monoid M] {S : Set M} :
    IsRecognizable Sᶜ ↔ IsRecognizable S :=
  ⟨fun h ↦ by simpa using h.compl, IsRecognizable.compl⟩

/-- Proposition `prop:closure-properties-rec` (union, `main.tex:117`):
the union of two recognizable subsets is recognizable. -/
theorem IsRecognizable.union {M : Type*} [Monoid M] {S₁ S₂ : Set M}
    (h₁ : IsRecognizable S₁) (h₂ : IsRecognizable S₂) : IsRecognizable (S₁ ∪ S₂) := by
  rcases h₁ with ⟨N₁, _, _, φ₁, T₁, rfl⟩
  rcases h₂ with ⟨N₂, _, _, φ₂, T₂, rfl⟩
  have h := isRecognizable_of_finite_monoid (φ₁.prod φ₂)
    ({p : N₁ × N₂ | p.1 ∈ T₁ ∨ p.2 ∈ T₂})
  convert h using 1
  ext x
  rfl

/-- Proposition `prop:closure-properties-rec` (intersection, `main.tex:117`):
the intersection of two recognizable subsets is recognizable. -/
theorem IsRecognizable.inter {M : Type*} [Monoid M] {S₁ S₂ : Set M}
    (h₁ : IsRecognizable S₁) (h₂ : IsRecognizable S₂) : IsRecognizable (S₁ ∩ S₂) := by
  rcases h₁ with ⟨N₁, _, _, φ₁, T₁, rfl⟩
  rcases h₂ with ⟨N₂, _, _, φ₂, T₂, rfl⟩
  have h := isRecognizable_of_finite_monoid (φ₁.prod φ₂) (T₁ ×ˢ T₂)
  convert h using 1
  ext x
  rfl

/-- Finite unions of recognizable subsets are recognizable. -/
theorem isRecognizable_biUnion_finset {M ι : Type*} [Monoid M] (s : Finset ι)
    {F : ι → Set M} (hF : ∀ i ∈ s, IsRecognizable (F i)) :
    IsRecognizable (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (isRecognizable_empty (M := M))
  | insert a s ha ih =>
    have h1 : IsRecognizable (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsRecognizable (⋃ i ∈ s, F i) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa [Finset.set_biUnion_insert] using h1.union h2

/-- Finite intersections of recognizable subsets are recognizable. -/
theorem isRecognizable_biInter_finset {M ι : Type*} [Monoid M] (s : Finset ι)
    {F : ι → Set M} (hF : ∀ i ∈ s, IsRecognizable (F i)) :
    IsRecognizable (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (isRecognizable_univ (M := M))
  | insert a s ha ih =>
    have h1 : IsRecognizable (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsRecognizable (⋂ i ∈ s, F i) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa [Finset.set_biInter_insert] using h1.inter h2

/-! ### Additive Recognizability Bridge and Closure Properties -/

/-- Additive recognizability in `M` is equivalent to multiplicative recognizability in
`Multiplicative M`. -/
theorem isAddRecognizable_iff_multiplicative {M : Type*} [AddMonoid M] (S : Set M) :
    IsAddRecognizable S ↔
      IsRecognizable ((Multiplicative.toAdd : Multiplicative M → M) ⁻¹' S) := by
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    have _instFin : Finite (Multiplicative N) := Finite.of_equiv N Multiplicative.ofAdd
    have h := isRecognizable_of_finite_monoid (AddMonoidHom.toMultiplicative φ)
      ((Multiplicative.toAdd : Multiplicative N → N) ⁻¹' T)
    convert h using 1
    ext x
    rfl
  · rintro ⟨N, _, _, φ, T, h⟩
    have _instFin : Finite (Additive N) := Finite.of_equiv N Additive.ofMul
    let ψ : M →+ Additive N :=
      { toFun := fun x ↦ Additive.ofMul (φ (Multiplicative.ofAdd x))
        map_zero' := by simp [ofAdd_zero]
        map_add' := fun x y ↦ by simp [ofAdd_add] }
    refine ⟨Additive N, inferInstance, _instFin, ψ,
      (Additive.toMul : Additive N → N) ⁻¹' T, ?_⟩
    ext x
    have hmem : Multiplicative.ofAdd x ∈ φ ⁻¹' T ↔
        Multiplicative.ofAdd x ∈ (Multiplicative.toAdd : Multiplicative M → M) ⁻¹' S := by
      rw [h]
    simpa [ψ] using hmem

/-- Any preimage under an additive monoid homomorphism into a finite additive monoid (in any
universe) is additively recognizable. -/
theorem isAddRecognizable_of_finite_addMonoid {M N : Type*} [AddMonoid M] [AddMonoid N]
    [Finite N] (φ : M →+ N) (T : Set N) : IsAddRecognizable (φ ⁻¹' T) := by
  rw [isAddRecognizable_iff_multiplicative]
  have _instFin : Finite (Multiplicative N) := Finite.of_equiv N Multiplicative.ofAdd
  have h := isRecognizable_of_finite_monoid (AddMonoidHom.toMultiplicative φ)
    ((Multiplicative.toAdd : Multiplicative N → N) ⁻¹' T)
  convert h using 1
  ext x
  rfl

/-- Equivalence between additive recognizability and recognition by a surjective additive
monoid homomorphism. -/
theorem isAddRecognizable_iff_surjective {M : Type*} [AddMonoid M] {S : Set M} :
    IsAddRecognizable S ↔
      ∃ (N : Type) (_ : AddMonoid N) (_ : Finite N) (φ : M →+ N) (T : Set N),
        Function.Surjective φ ∧ φ ⁻¹' T = S := by
  constructor
  · rintro ⟨N, _, _, φ, T, rfl⟩
    refine ⟨AddMonoidHom.mrange φ, inferInstance, inferInstance, φ.mrangeRestrict,
      (Subtype.val : AddMonoidHom.mrange φ → N) ⁻¹' T, φ.mrangeRestrict_surjective, ?_⟩
    ext x
    rfl
  · rintro ⟨N, _, _, φ, T, _, h⟩
    exact ⟨N, inferInstance, inferInstance, φ, T, h⟩

/-- Every subset of a finite additive monoid is additively recognizable. -/
theorem isAddRecognizable_of_finite {M : Type*} [AddMonoid M] [Finite M] (S : Set M) :
    IsAddRecognizable S := by
  simpa using isAddRecognizable_of_finite_addMonoid (AddMonoidHom.id M) S

/-- Additive recognizable subsets are closed under inverse additive homomorphisms. -/
theorem isAddRecognizable_preimage {M N : Type*} [AddMonoid M] [AddMonoid N] (f : M →+ N)
    {S : Set N} (hS : IsAddRecognizable S) : IsAddRecognizable (f ⁻¹' S) := by
  rcases hS with ⟨K, _, _, φ, T, rfl⟩
  exact ⟨K, inferInstance, inferInstance, φ.comp f, T, rfl⟩

/-- Transport of additive recognizability along an additive isomorphism (preimage form). -/
theorem isAddRecognizable_addEquiv_preimage_iff {M N : Type*} [AddMonoid M] [AddMonoid N]
    (e : M ≃+ N) {S : Set N} : IsAddRecognizable (e ⁻¹' S) ↔ IsAddRecognizable S := by
  constructor
  · intro h
    have h' := isAddRecognizable_preimage e.symm.toAddMonoidHom h
    have heq : (e.symm.toAddMonoidHom : N → M) ⁻¹' (e ⁻¹' S) = S := by
      ext x
      simp
    rwa [heq] at h'
  · intro h
    exact isAddRecognizable_preimage e.toAddMonoidHom h

/-- The empty subset of an additive monoid is additively recognizable. -/
theorem isAddRecognizable_empty {M : Type*} [AddMonoid M] :
    IsAddRecognizable (∅ : Set M) := by
  rw [isAddRecognizable_iff_multiplicative]
  simpa using (isRecognizable_empty (M := Multiplicative M))

/-- The universal subset of an additive monoid is additively recognizable. -/
theorem isAddRecognizable_univ {M : Type*} [AddMonoid M] :
    IsAddRecognizable (Set.univ : Set M) := by
  rw [isAddRecognizable_iff_multiplicative]
  simpa using (isRecognizable_univ (M := Multiplicative M))

/-- Complement of an additively recognizable subset is additively recognizable. -/
theorem IsAddRecognizable.compl {M : Type*} [AddMonoid M] {S : Set M}
    (hS : IsAddRecognizable S) : IsAddRecognizable Sᶜ := by
  rw [isAddRecognizable_iff_multiplicative] at hS ⊢
  simpa [Set.preimage_compl] using hS.compl

/-- Complement preserves and reflects additive recognizability. -/
theorem isAddRecognizable_compl_iff {M : Type*} [AddMonoid M] {S : Set M} :
    IsAddRecognizable Sᶜ ↔ IsAddRecognizable S :=
  ⟨fun h ↦ by simpa using h.compl, IsAddRecognizable.compl⟩

/-- Union of two additively recognizable subsets is additively recognizable. -/
theorem IsAddRecognizable.union {M : Type*} [AddMonoid M] {S₁ S₂ : Set M}
    (h₁ : IsAddRecognizable S₁) (h₂ : IsAddRecognizable S₂) :
    IsAddRecognizable (S₁ ∪ S₂) := by
  rw [isAddRecognizable_iff_multiplicative] at h₁ h₂ ⊢
  simpa [Set.preimage_union] using h₁.union h₂

/-- Intersection of two additively recognizable subsets is additively recognizable. -/
theorem IsAddRecognizable.inter {M : Type*} [AddMonoid M] {S₁ S₂ : Set M}
    (h₁ : IsAddRecognizable S₁) (h₂ : IsAddRecognizable S₂) :
    IsAddRecognizable (S₁ ∩ S₂) := by
  rw [isAddRecognizable_iff_multiplicative] at h₁ h₂ ⊢
  simpa [Set.preimage_inter] using h₁.inter h₂

/-! ### Idempotents, Zeros, and Arbitrarily Divisible Monoids -/

/-- A monoid `M` is *idempotent* if every element `m : M` satisfies `m * m = m`
(`main.tex:91`). -/
def IsIdempotentMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ m : M, IsIdempotentElem m

/-- Semantic characterization of `IsIdempotentMonoid`. -/
theorem isIdempotentMonoid_iff {M : Type*} [Monoid M] :
    IsIdempotentMonoid M ↔ ∀ m : M, IsIdempotentElem m :=
  Iff.rfl

/-- An additive monoid `M` is *idempotent* if every element `m : M` satisfies `m + m = m`. -/
def IsAddIdempotentMonoid (M : Type*) [AddMonoid M] : Prop :=
  ∀ m : M, m + m = m

/-- Semantic characterization of `IsAddIdempotentMonoid`. -/
theorem isAddIdempotentMonoid_iff {M : Type*} [AddMonoid M] :
    IsAddIdempotentMonoid M ↔ ∀ m : M, m + m = m :=
  Iff.rfl

/-- An element `z` of a monoid `M` is a *zero* of `M` if `z * m = z` and `m * z = z` for all
`m : M` (`main.tex:94`). -/
def IsMonoidZero {M : Type*} [Monoid M] (z : M) : Prop :=
  ∀ m : M, z * m = z ∧ m * z = z

/-- Semantic characterization of `IsMonoidZero`. -/
theorem isMonoidZero_iff {M : Type*} [Monoid M] {z : M} :
    IsMonoidZero z ↔ ∀ m : M, z * m = z ∧ m * z = z :=
  Iff.rfl

/-- If a monoid contains a zero element, that zero element is unique (`main.tex:95`). -/
theorem isMonoidZero_unique {M : Type*} [Monoid M] {z₁ z₂ : M}
    (hz₁ : IsMonoidZero z₁) (hz₂ : IsMonoidZero z₂) : z₁ = z₂ := by
  calc
    z₁ = z₁ * z₂ := (hz₁ z₂).1.symm
    _ = z₂ := (hz₂ z₁).2

/-- Definition `def:arbitrarily-divisible` (`main.tex:173-176`):
a monoid `M` is *arbitrarily divisible* if for every `m : M` and every positive integer `k`,
there exists `r : M` with `r ^ k = m`. -/
def IsArbitrarilyDivisible (M : Type*) [Monoid M] : Prop :=
  ∀ (m : M) (k : ℕ), 0 < k → ∃ r : M, r ^ k = m

/-- Semantic characterization of `IsArbitrarilyDivisible`. -/
theorem isArbitrarilyDivisible_iff {M : Type*} [Monoid M] :
    IsArbitrarilyDivisible M ↔ ∀ (m : M) (k : ℕ), 0 < k → ∃ r : M, r ^ k = m :=
  Iff.rfl

/-- Additive form of Definition `def:arbitrarily-divisible`:
for every `m : M` and every positive integer `k`, there exists `r : M` with `k • r = m`. -/
def IsAddArbitrarilyDivisible (M : Type*) [AddMonoid M] : Prop :=
  ∀ (m : M) (k : ℕ), 0 < k → ∃ r : M, k • r = m

/-- Semantic characterization of `IsAddArbitrarilyDivisible`. -/
theorem isAddArbitrarilyDivisible_iff {M : Type*} [AddMonoid M] :
    IsAddArbitrarilyDivisible M ↔ ∀ (m : M) (k : ℕ), 0 < k → ∃ r : M, k • r = m :=
  Iff.rfl

/-- Additive arbitrary divisibility of `M` is equivalent to multiplicative arbitrary
divisibility of `Multiplicative M`. -/
theorem isAddArbitrarilyDivisible_iff_multiplicative (M : Type*) [AddMonoid M] :
    IsAddArbitrarilyDivisible M ↔ IsArbitrarilyDivisible (Multiplicative M) := by
  constructor
  · intro h m k hk
    obtain ⟨r, hr⟩ := h (Multiplicative.toAdd m) k hk
    exact ⟨Multiplicative.ofAdd r, by simpa [← ofAdd_nsmul] using congrArg Multiplicative.ofAdd hr⟩
  · intro h m k hk
    obtain ⟨r, hr⟩ := h (Multiplicative.ofAdd m) k hk
    refine ⟨Multiplicative.toAdd r, ?_⟩
    have := congrArg Multiplicative.toAdd hr
    simpa [toAdd_pow] using this

/-! ### Periodicity and Non-Trivial Properties -/

/-- A subset `X ⊆ ℕ` is *ultimately periodic* if there exist positive integers `p` and `n₀`
such that `n ∈ X ↔ n + p ∈ X` for all `n > n₀` (`main.tex:143`). -/
def IsUltimatelyPeriodic (X : Set ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ < n → (n ∈ X ↔ n + p ∈ X)

/-- Semantic characterization of `IsUltimatelyPeriodic`. -/
theorem isUltimatelyPeriodic_iff {X : Set ℕ} :
    IsUltimatelyPeriodic X ↔
      ∃ p : ℕ, 0 < p ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ < n → (n ∈ X ↔ n + p ∈ X) :=
  Iff.rfl

/-- Equivalent threshold formulation (`∀ n ≥ k`) of ultimate periodicity on `ℕ`. -/
theorem isUltimatelyPeriodic_iff_ge {X : Set ℕ} :
    IsUltimatelyPeriodic X ↔
      ∃ k : ℕ, ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, k ≤ n → (n ∈ X ↔ n + p ∈ X) := by
  constructor
  · rintro ⟨p, hp, n₀, _, h⟩
    exact ⟨n₀ + 1, p, hp, fun n hn ↦ h n hn⟩
  · rintro ⟨k, p, hp, h⟩
    exact ⟨p, hp, max k 1, by positivity, fun n hn ↦ h n (le_trans (le_max_left k 1) hn.le)⟩

/-- A subset `X ⊆ ℤ` is *periodic* if there exists a positive integer `p` such that
`n ∈ X ↔ n + p ∈ X` for all `n : ℤ` (`main.tex:152`). -/
def IsPeriodic (X : Set ℤ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, (n ∈ X ↔ n + (p : ℤ) ∈ X)

/-- Semantic characterization of `IsPeriodic`. -/
theorem isPeriodic_iff {X : Set ℤ} :
    IsPeriodic X ↔ ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, (n ∈ X ↔ n + (p : ℤ) ∈ X) :=
  Iff.rfl

/-- A property `P` on `α` is *non-trivial* if `{x | P x}` is neither finite nor co-finite,
i.e., both `{x | P x}` and `{x | ¬ P x}` are infinite (`main.tex:354`). -/
def IsNonTrivialProp {α : Type*} (P : α → Prop) : Prop :=
  Set.Infinite {x : α | P x} ∧ Set.Infinite {x : α | ¬ P x}

/-- Semantic characterization of `IsNonTrivialProp`. -/
theorem isNonTrivialProp_iff {α : Type*} {P : α → Prop} :
    IsNonTrivialProp P ↔ Set.Infinite {x : α | P x} ∧ Set.Infinite {x : α | ¬ P x} :=
  Iff.rfl

/-- Equivalence between `IsNonTrivialProp P` and the paper's "neither finite nor co-finite"
phrasing (`main.tex:354`). -/
theorem isNonTrivialProp_iff_not_finite_and_not_cofinite {α : Type*} {P : α → Prop} :
    IsNonTrivialProp P ↔ ¬ {x : α | P x}.Finite ∧ ¬ ({x : α | P x}ᶜ).Finite :=
  Iff.rfl

/-- Negation preserves non-triviality of a property. -/
theorem isNonTrivialProp_not_iff {α : Type*} {P : α → Prop} :
    IsNonTrivialProp (fun x ↦ ¬ P x) ↔ IsNonTrivialProp P := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    simpa [not_not] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    simpa [not_not] using h1

/-! ### Finite-Support Sequence Monoids `N*` and `Z*` -/

/-- The additive monoid `N*` of finite sequences of non-negative integers indexed by positive
natural numbers (`main.tex:340`), represented canonically as finitely supported functions
`ℕ+ →₀ ℕ`. -/
public abbrev NatSeq : Type := ℕ+ →₀ ℕ

/-- The additive group `Z*` of finite sequences of integers indexed by positive natural numbers
(`main.tex:384`), represented canonically as finitely supported functions `ℕ+ →₀ ℤ`. -/
public abbrev IntSeq : Type := ℕ+ →₀ ℤ

/-- The `n`-th standard unit generator `σ_n` of `N*` (`main.tex:340`). -/
noncomputable def natSeqUnit (n : ℕ+) : NatSeq :=
  Finsupp.single n 1

/-- The `n`-th standard unit generator `σ_n` (`n > 0`) of `Z*` (`main.tex:384`). -/
noncomputable def intSeqUnit (n : ℕ+) : IntSeq :=
  Finsupp.single n 1

/-- The sequence length `|σ|` of `σ : NatSeq`, defined as the supremum of its support
(`0` for the zero sequence, matching the smallest `n₀` with `∀ n > n₀, σ n = 0` in
`main.tex:354`). -/
noncomputable def natSeqLen (σ : NatSeq) : ℕ :=
  σ.support.sup (fun i ↦ (i : ℕ))

/-- The sequence length `|σ|` of `σ : IntSeq`, defined as the supremum of its support. -/
noncomputable def intSeqLen (σ : IntSeq) : ℕ :=
  σ.support.sup (fun i ↦ (i : ℕ))

/-- `natSeqUnit n` equals `Finsupp.single n 1`. -/
theorem natSeqUnit_eq_single (n : ℕ+) : natSeqUnit n = Finsupp.single n 1 := by
  rfl

/-- `intSeqUnit n` equals `Finsupp.single n 1`. -/
theorem intSeqUnit_eq_single (n : ℕ+) : intSeqUnit n = Finsupp.single n 1 := by
  rfl

@[simp]
theorem natSeqUnit_apply (n i : ℕ+) :
    natSeqUnit n i = if n = i then 1 else 0 := by
  classical
  simp [natSeqUnit, Finsupp.single_apply]

@[simp]
theorem intSeqUnit_apply (n i : ℕ+) :
    intSeqUnit n i = if n = i then 1 else 0 := by
  classical
  simp [intSeqUnit, Finsupp.single_apply]

@[simp]
theorem natSeqLen_zero : natSeqLen 0 = 0 := by
  simp [natSeqLen]

@[simp]
theorem intSeqLen_zero : intSeqLen 0 = 0 := by
  simp [intSeqLen]

/-- `natSeqLen σ ≤ n₀` iff `σ i = 0` for all `i > n₀`, confirming `natSeqLen σ` is the
smallest such `n₀` (`main.tex:354`). -/
theorem natSeqLen_le_iff {σ : NatSeq} {n₀ : ℕ} :
    natSeqLen σ ≤ n₀ ↔ ∀ i : ℕ+, n₀ < (i : ℕ) → σ i = 0 := by
  simp only [natSeqLen, Finset.sup_le_iff, Finsupp.mem_support_iff]
  constructor
  · intro h i hi
    by_contra hne
    exact absurd (h i hne) (not_le_of_gt hi)
  · intro h i hne
    by_contra hlt
    exact hne (h i (lt_of_not_ge hlt))

/-- `intSeqLen σ ≤ n₀` iff `σ i = 0` for all `i > n₀`. -/
theorem intSeqLen_le_iff {σ : IntSeq} {n₀ : ℕ} :
    intSeqLen σ ≤ n₀ ↔ ∀ i : ℕ+, n₀ < (i : ℕ) → σ i = 0 := by
  simp only [intSeqLen, Finset.sup_le_iff, Finsupp.mem_support_iff]
  constructor
  · intro h i hi
    by_contra hne
    exact absurd (h i hne) (not_le_of_gt hi)
  · intro h i hne
    by_contra hlt
    exact hne (h i (lt_of_not_ge hlt))

/-- Any coordinate with a nonzero entry is bounded above by `natSeqLen σ`. -/
theorem le_natSeqLen_of_ne_zero {σ : NatSeq} {i : ℕ+} (h : σ i ≠ 0) :
    (i : ℕ) ≤ natSeqLen σ :=
  Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) (Finsupp.mem_support_iff.mpr h)

/-- Any coordinate with a nonzero entry is bounded above by `intSeqLen σ`. -/
theorem le_intSeqLen_of_ne_zero {σ : IntSeq} {i : ℕ+} (h : σ i ≠ 0) :
    (i : ℕ) ≤ intSeqLen σ :=
  Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) (Finsupp.mem_support_iff.mpr h)

/-- If `σ i = 0` for all `i > n` and `σ n ≠ 0`, then `natSeqLen σ = n`. -/
theorem natSeqLen_eq_of_support_max {σ : NatSeq} {n : ℕ+} (hn : σ n ≠ 0)
    (hmax : ∀ i : ℕ+, (n : ℕ) < (i : ℕ) → σ i = 0) : natSeqLen σ = n :=
  le_antisymm (natSeqLen_le_iff.mpr hmax) (le_natSeqLen_of_ne_zero hn)

/-- If `σ i = 0` for all `i > n` and `σ n ≠ 0`, then `intSeqLen σ = n`. -/
theorem intSeqLen_eq_of_support_max {σ : IntSeq} {n : ℕ+} (hn : σ n ≠ 0)
    (hmax : ∀ i : ℕ+, (n : ℕ) < (i : ℕ) → σ i = 0) : intSeqLen σ = n :=
  le_antisymm (intSeqLen_le_iff.mpr hmax) (le_intSeqLen_of_ne_zero hn)

/-- The length of `natSeqUnit n` is `n`. -/
@[simp]
theorem natSeqLen_unit (n : ℕ+) : natSeqLen (natSeqUnit n) = n := by
  apply natSeqLen_eq_of_support_max
  · simp
  · intro i hi
    have hne : n ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hi
    simp [hne]

/-- The length of `natSeqUnit m + natSeqUnit n` for `m < n` is `n`. -/
theorem natSeqLen_unit_add_unit {m n : ℕ+} (hmn : m < n) :
    natSeqLen (natSeqUnit m + natSeqUnit n) = n := by
  apply natSeqLen_eq_of_support_max
  · simp
  · intro i hi
    have hmi : m ≠ i := fun h ↦ by
      subst h
      exact not_lt_of_gt hi hmn
    have hni : n ≠ i := fun h ↦ by
      subst h
      exact lt_irrefl _ hi
    simp [hmi, hni]

end Papers.arxiv_2502_07314
