module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Canonical completion and
   duality for cylindric ortholattices and cylindric Boolean algebras", arXiv:2507.17715 (v1),
   https://arxiv.org/abs/2507.17715. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Spectral.ProperFilterSpectrum

/-!
# Canonical Completion Foundations, Proper-Filter Spectra, and Goldblatt Subbase Compactness

Bounded-lattice canonical completion foundations, the proper-filter spectrum carrier
`OrthoProperFilter`, and topological subbase-compactness results for Joseph McDonald, *Canonical
completion and duality for cylindric ortholattices and cylindric Boolean algebras*
(`arXiv:2507.17715v1`, Sections 3 and 5), formalized under standard Lean axioms.

## Main declarations

- **Canonical completion of bounded lattices**: `IsJoinOfMeetsDense`, `IsMeetOfJoinsDense`,
  `IsDenseLatticeEmbedding`, `IsCompactLatticeEmbedding`,
  `isCompactLatticeEmbedding_iff_exists_imp`, `IsCanonicalCompletion`,
  `IsCanonicalCompletion.le_iff`, `IsCanonicalCompletion.iInf_le_iSup_iff`,
  `IsCanonicalCompletion.of_orderIso`, `IsCanonicalCompletion.uniqueOrderIso`,
  `IsCanonicalCompletion.uniqueOrderIso_apply_coe`,
  `IsCanonicalCompletion.uniqueOrderIso_eq_of_apply_coe`.
- **Proper-filter spectrum carrier (`OrthoProperFilter`)**: `OrthoProperFilter`,
  `OrthoProperFilter.IsPrimeFilter`, `OrthoProperFilter.IsCompletelyPrime`,
  `OrthoProperFilter.principal`, `OrthoProperFilter.basicSet`,
  `OrthoProperFilter.basicSet_subset_basicSet_iff`, `OrthoProperFilter.basicSet_inj`,
  `OrthoProperFilter.orderIsoBoolProperFilter`, `OrthoProperFilter.goldblattSubbasis`.
- **Prime Ideal Theorem, Alexander's Subbase Theorem, and Goldblatt's Stone space**:
  `exists_isPrime_ideal_ge`, `compactSpace_iff_subbasis_open_cover`,
  `GoldblattStoneSpace`, `GoldblattStoneSpace.charFn`,
  `GoldblattStoneSpace.isClosedEmbedding_charFn`, `GoldblattStoneSpace.instCompactSpace`,
  `GoldblattStoneSpace.instT2Space`, `GoldblattStoneSpace.instTotallyDisconnectedSpace`,
  `BooleanPrimeIdealPrinciple`, `booleanPrimeIdealPrinciple`,
  `booleanPrimeIdealPrinciple_iff_compactSpace_goldblattStoneSpace`.

## Source correspondence

- `arXiv:2507.17715v1`, Section 3 (lines 202–228): `IsJoinOfMeetsDense`, `IsMeetOfJoinsDense`,
  `IsDenseLatticeEmbedding`, `IsCompactLatticeEmbedding`,
  `isCompactLatticeEmbedding_iff_exists_imp`, `IsCanonicalCompletion`,
  `IsCanonicalCompletion.uniqueOrderIso`, `OrthoProperFilter`,
  `OrthoProperFilter.IsPrimeFilter`, `OrthoProperFilter.IsCompletelyPrime`,
  `OrthoProperFilter.basicSet`.
- `arXiv:2507.17715v1`, Section 5 (Prime Ideal Theorem, Alexander's Subbase Theorem, Remark on
  Goldblatt's Stone space, and `\label{requires choice}`, lines 399–431):
  `exists_isPrime_ideal_ge`, `compactSpace_iff_subbasis_open_cover`,
  `OrthoProperFilter.goldblattSubbasis`, `GoldblattStoneSpace`, `BooleanPrimeIdealPrinciple`,
  `booleanPrimeIdealPrinciple_iff_compactSpace_goldblattStoneSpace`.

-/

@[expose] public section

namespace Papers.arxiv_2507_17715

/-! ### Canonical completion of bounded lattices -/

section CanonicalCompletionPredicates

variable {A C : Type*} [CompleteLattice C]

/-- A map `e : A → C` into a complete lattice `C` is join-of-meets dense if every element of `C`
is a supremum of infima of images of subsets of `A`. -/
def IsJoinOfMeetsDense (e : A → C) : Prop := ∀ c : C, ∃ S : Set (Set A), c = ⨆ T ∈ S, ⨅ a ∈ T, e a
lemma isJoinOfMeetsDense_def (e : A → C) :
    IsJoinOfMeetsDense e = ∀ c : C, ∃ S : Set (Set A), c = ⨆ T ∈ S, ⨅ a ∈ T, e a := rfl
@[grind =] lemma isJoinOfMeetsDense_iff {e : A → C} :
    IsJoinOfMeetsDense e ↔ ∀ c : C, ∃ S : Set (Set A), c = ⨆ T ∈ S, ⨅ a ∈ T, e a := Iff.rfl

/-- Under `IsJoinOfMeetsDense e`, every `x : C` equals the supremum of all subset meets
`⨅ a ∈ S, e a` lying below `x`. -/
theorem IsJoinOfMeetsDense.eq_iSup_iInf {e : A → C} (hd : IsJoinOfMeetsDense e) (x : C) :
    x = ⨆ (S : Set A) (_ : ⨅ a ∈ S, e a ≤ x), ⨅ a ∈ S, e a := by
  refine le_antisymm ?_ (iSup₂_le fun S hS ↦ hS)
  obtain ⟨𝒮, rfl⟩ := hd x
  exact iSup₂_le fun T hT ↦ le_iSup₂_of_le T (le_iSup₂_of_le T hT le_rfl) le_rfl

/-- A map `e : A → C` into a complete lattice `C` is meet-of-joins dense if every element of `C`
is an infimum of suprema of images of subsets of `A`. -/
def IsMeetOfJoinsDense (e : A → C) : Prop := ∀ c : C, ∃ S : Set (Set A), c = ⨅ T ∈ S, ⨆ a ∈ T, e a
lemma isMeetOfJoinsDense_def (e : A → C) :
    IsMeetOfJoinsDense e = ∀ c : C, ∃ S : Set (Set A), c = ⨅ T ∈ S, ⨆ a ∈ T, e a := rfl
@[grind =] lemma isMeetOfJoinsDense_iff {e : A → C} :
    IsMeetOfJoinsDense e ↔ ∀ c : C, ∃ S : Set (Set A), c = ⨅ T ∈ S, ⨆ a ∈ T, e a := Iff.rfl

/-- Under `IsMeetOfJoinsDense e`, every `x : C` equals the infimum of all subset joins
`⨆ b ∈ T, e b` lying above `x`. -/
theorem IsMeetOfJoinsDense.eq_iInf_iSup {e : A → C} (hd : IsMeetOfJoinsDense e) (x : C) :
    x = ⨅ (T : Set A) (_ : x ≤ ⨆ b ∈ T, e b), ⨆ b ∈ T, e b := by
  refine le_antisymm (le_iInf₂ fun T hT ↦ hT) ?_
  obtain ⟨𝒮, rfl⟩ := hd x
  exact le_iInf₂ fun T hT ↦ iInf₂_le_of_le T (iInf₂_le T hT) le_rfl

/-- A map `e : A → C` into a complete lattice `C` is dense in the canonical-completion sense if
every element of `C` is both a join of meets and a meet of joins of elements in `Set.range e`. -/
def IsDenseLatticeEmbedding (e : A → C) : Prop := IsJoinOfMeetsDense e ∧ IsMeetOfJoinsDense e
lemma isDenseLatticeEmbedding_def (e : A → C) :
    IsDenseLatticeEmbedding e = (IsJoinOfMeetsDense e ∧ IsMeetOfJoinsDense e) := rfl
@[grind =] lemma isDenseLatticeEmbedding_iff {e : A → C} :
    IsDenseLatticeEmbedding e ↔ IsJoinOfMeetsDense e ∧ IsMeetOfJoinsDense e := Iff.rfl

/-- A map `e : A → C` into a complete lattice `C` is compact if whenever `⨅ a ∈ S, e a` lies below
`⨆ b ∈ T, e b` for subsets `S, T ⊆ A`, the inequality already holds for finite subsets `S' ⊆ S`
and `T' ⊆ T`. -/
def IsCompactLatticeEmbedding (e : A → C) : Prop :=
  ∀ S T : Set A, (⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b) →
    ∃ (S' T' : Finset A), (↑S' : Set A) ⊆ S ∧ (↑T' : Set A) ⊆ T ∧ (⨅ a ∈ S', e a ≤ ⨆ b ∈ T', e b)
lemma isCompactLatticeEmbedding_def (e : A → C) :
    IsCompactLatticeEmbedding e =
      (∀ S T : Set A, (⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b) →
        ∃ (S' T' : Finset A), (↑S' : Set A) ⊆ S ∧ (↑T' : Set A) ⊆ T ∧
          (⨅ a ∈ S', e a ≤ ⨆ b ∈ T', e b)) := rfl
@[grind =] lemma isCompactLatticeEmbedding_iff {e : A → C} :
    IsCompactLatticeEmbedding e ↔
      ∀ S T : Set A, (⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b) →
        ∃ (S' T' : Finset A), (↑S' : Set A) ⊆ S ∧ (↑T' : Set A) ⊆ T ∧
          (⨅ a ∈ S', e a ≤ ⨆ b ∈ T', e b) := Iff.rfl

/-- Classical prenex characterization of `IsCompactLatticeEmbedding`: for every `S, T ⊆ A`, there
exist finite subsets `S' ⊆ S` and `T' ⊆ T` such that `⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b` implies
`⨅ a ∈ S', e a ≤ ⨆ b ∈ T', e b`. -/
theorem isCompactLatticeEmbedding_iff_exists_imp {e : A → C} :
    IsCompactLatticeEmbedding e ↔
      ∀ S T : Set A, ∃ (S' T' : Finset A), (↑S' : Set A) ⊆ S ∧ (↑T' : Set A) ⊆ T ∧
        ((⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b) → (⨅ a ∈ S', e a ≤ ⨆ b ∈ T', e b)) := by
  refine ⟨fun he S T ↦ ?_, fun he S T h ↦ ?_⟩
  · by_cases h : ⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b
    · obtain ⟨S', T', hS', hT', hle⟩ := he S T h
      exact ⟨S', T', hS', hT', imp_intro hle⟩
    · exact ⟨∅, ∅, by simp, by simp, False.elim ∘ h⟩
  · obtain ⟨S', T', hS', hT', himp⟩ := he S T
    exact ⟨S', T', hS', hT', himp h⟩

end CanonicalCompletionPredicates

section CanonicalCompletion

variable {A C C₁ C₂ : Type*} [Lattice A] [BoundedOrder A]
  [CompleteLattice C] [CompleteLattice C₁] [CompleteLattice C₂]

/-- A bounded lattice homomorphism `e : BoundedLatticeHom A C` into a complete lattice `C` is a
canonical completion of `A` if it is injective, dense, and compact. -/
def IsCanonicalCompletion (e : BoundedLatticeHom A C) : Prop :=
  Function.Injective e ∧ IsDenseLatticeEmbedding e ∧ IsCompactLatticeEmbedding e
lemma isCanonicalCompletion_def (e : BoundedLatticeHom A C) :
    IsCanonicalCompletion e =
      (Function.Injective e ∧ IsDenseLatticeEmbedding e ∧ IsCompactLatticeEmbedding e) := rfl
@[grind =] lemma isCanonicalCompletion_iff {e : BoundedLatticeHom A C} :
    IsCanonicalCompletion e ↔
      Function.Injective e ∧ IsDenseLatticeEmbedding e ∧ IsCompactLatticeEmbedding e := Iff.rfl

private lemma map_finset_inf_eq_iInf (e : BoundedLatticeHom A C) (S' : Finset A) :
    e (S'.inf id) = ⨅ a ∈ S', e a := by
  classical
  induction S' using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => rw [Finset.inf_insert, map_inf, ih, Finset.iInf_insert]; rfl

private lemma map_finset_sup_eq_iSup (e : BoundedLatticeHom A C) (T' : Finset A) :
    e (T'.sup id) = ⨆ b ∈ T', e b := by
  classical
  induction T' using Finset.induction_on with
  | empty => simp
  | insert x s _ ih => rw [Finset.sup_insert, map_sup, ih, Finset.iSup_insert]; rfl

namespace IsCanonicalCompletion

/-- Injectivity of a canonical completion embedding. -/
theorem injective {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    Function.Injective e := he.1

/-- Density of a canonical completion embedding. -/
theorem isDense {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    IsDenseLatticeEmbedding e := he.2.1

/-- Join-of-meets density of a canonical completion embedding. -/
theorem isJoinOfMeetsDense {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    IsJoinOfMeetsDense e := he.2.1.1

/-- Meet-of-joins density of a canonical completion embedding. -/
theorem isMeetOfJoinsDense {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    IsMeetOfJoinsDense e := he.2.1.2

/-- Compactness of a canonical completion embedding. -/
theorem isCompact {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) :
    IsCompactLatticeEmbedding e := he.2.2

/-- Every canonical completion embedding reflects and preserves the lattice order. -/
theorem le_iff {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) {a b : A} :
    e a ≤ e b ↔ a ≤ b := by
  rw [← inf_eq_left, ← map_inf, he.1.eq_iff, inf_eq_left]

private lemma iInf_le_iSup_iff_finset {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e)
    {S T : Set A} :
    (⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b) ↔
      ∃ (S' T' : Finset A), (↑S' : Set A) ⊆ S ∧ (↑T' : Set A) ⊆ T ∧ S'.inf id ≤ T'.sup id := by
  refine ⟨fun h ↦ ?_, fun ⟨S', T', hS', hT', hle⟩ ↦ ?_⟩
  · obtain ⟨S', T', hS', hT', hle⟩ := isCompactLatticeEmbedding_iff.mp he.2.2 S T h
    rw [← map_finset_inf_eq_iInf, ← map_finset_sup_eq_iSup, he.le_iff] at hle
    exact ⟨S', T', hS', hT', hle⟩
  · exact (biInf_mono hS').trans <| (map_finset_inf_eq_iInf e S').symm.le.trans <|
      (OrderHomClass.mono e hle).trans <| (map_finset_sup_eq_iSup e T').le.trans (biSup_mono hT')

/-- Two canonical completions of the same bounded lattice satisfy identical subset meet-below-join
inequalities `⨅ a ∈ S, e₁ a ≤ ⨆ b ∈ T, e₁ b ↔ ⨅ a ∈ S, e₂ a ≤ ⨆ b ∈ T, e₂ b`. -/
theorem iInf_le_iSup_iff {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) {S T : Set A} :
    (⨅ a ∈ S, e₁ a ≤ ⨆ b ∈ T, e₁ b) ↔ (⨅ a ∈ S, e₂ a ≤ ⨆ b ∈ T, e₂ b) :=
  he₁.iInf_le_iSup_iff_finset.trans he₂.iInf_le_iSup_iff_finset.symm

/-- Transport of a canonical completion along an order isomorphism `i : C ≃o C₁` of complete
lattices. -/
theorem of_orderIso {e : BoundedLatticeHom A C} (he : IsCanonicalCompletion e) (i : C ≃o C₁) :
    IsCanonicalCompletion ((i : BoundedLatticeHom C C₁).comp e) := by
  refine ⟨i.injective.comp he.1, ⟨isJoinOfMeetsDense_iff.mpr fun c₁ ↦ ?_,
    isMeetOfJoinsDense_iff.mpr fun c₁ ↦ ?_⟩, isCompactLatticeEmbedding_iff.mpr fun S T hST ↦ ?_⟩
  · obtain ⟨S, hS⟩ := isJoinOfMeetsDense_iff.mp he.2.1.1 (i.symm c₁)
    exact ⟨S, (i.apply_symm_apply c₁).symm.trans ((congrArg i hS).trans (by simp))⟩
  · obtain ⟨S, hS⟩ := isMeetOfJoinsDense_iff.mp he.2.1.2 (i.symm c₁)
    exact ⟨S, (i.apply_symm_apply c₁).symm.trans ((congrArg i hS).trans (by simp))⟩
  · have hST' : ⨅ a ∈ S, e a ≤ ⨆ b ∈ T, e b := by rw [← i.le_iff_le]; simpa using hST
    obtain ⟨S', T', hS', hT', hle⟩ := isCompactLatticeEmbedding_iff.mp he.2.2 S T hST'
    exact ⟨S', T', hS', hT', by simpa using i.le_iff_le.mpr hle⟩

/-- Auxiliary involutive law for the canonical completion comparison map
`x ↦ ⨆ (S : Set A) (_ : ⨅ a ∈ S, e₁ a ≤ x), ⨅ a ∈ S, e₂ a`. -/
theorem iSup_iInf_left_inv {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) (x : C₁) :
    (⨆ (S : Set A)
        (_ : ⨅ a ∈ S, e₂ a ≤ ⨆ (U : Set A) (_ : ⨅ b ∈ U, e₁ b ≤ x), ⨅ b ∈ U, e₂ b),
        ⨅ a ∈ S, e₁ a) = x := by
  let fx : C₂ := ⨆ (U : Set A) (_ : ⨅ b ∈ U, e₁ b ≤ x), ⨅ b ∈ U, e₂ b
  have hle_iSup : ∀ T : Set A, (fx ≤ ⨆ b ∈ T, e₂ b) ↔ (x ≤ ⨆ b ∈ T, e₁ b) := fun T ↦ by
    simp only [fx, iSup₂_le_iff, he₂.iInf_le_iSup_iff he₁]
    conv_rhs => rw [he₁.2.1.1.eq_iSup_iInf x]
    rw [iSup₂_le_iff]
  have hiInf_le : ∀ S : Set A, (⨅ a ∈ S, e₂ a ≤ fx) ↔ (⨅ a ∈ S, e₁ a ≤ x) := fun S ↦ by
    conv_lhs => rw [he₂.2.1.2.eq_iInf_iSup fx]
    simp only [le_iInf₂_iff, hle_iSup, he₂.iInf_le_iSup_iff he₁]
    conv_rhs => rw [he₁.2.1.2.eq_iInf_iSup x]
    rw [le_iInf₂_iff]
  change (⨆ (S : Set A) (_ : ⨅ a ∈ S, e₂ a ≤ fx), ⨅ a ∈ S, e₁ a) = x
  simp_rw [hiInf_le]
  exact (he₁.2.1.1.eq_iSup_iInf x).symm

/-- Canonical order isomorphism between any two canonical completions `(C₁, e₁)` and `(C₂, e₂)` of
the same bounded lattice `A`. -/
noncomputable def uniqueOrderIso {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) : C₁ ≃o C₂ where
  toFun x := ⨆ (S : Set A) (_ : ⨅ a ∈ S, e₁ a ≤ x), ⨅ a ∈ S, e₂ a
  invFun y := ⨆ (S : Set A) (_ : ⨅ a ∈ S, e₂ a ≤ y), ⨅ a ∈ S, e₁ a
  left_inv := he₁.iSup_iInf_left_inv he₂
  right_inv := he₂.iSup_iInf_left_inv he₁
  map_rel_iff' {x y} :=
    ⟨fun h ↦ by
      let g (z : C₂) : C₁ := ⨆ (S : Set A) (_ : ⨅ a ∈ S, e₂ a ≤ z), ⨅ a ∈ S, e₁ a
      have hg : Monotone g :=
        fun _ _ hxy ↦ iSup₂_le fun S hS ↦ le_iSup₂_of_le S (hS.trans hxy) le_rfl
      have h' := hg h
      dsimp only [g, Equiv.coe_fn_mk] at h'
      rwa [he₁.iSup_iInf_left_inv he₂ x, he₁.iSup_iInf_left_inv he₂ y] at h',
      fun h ↦ iSup₂_le fun S hS ↦ le_iSup₂_of_le S (hS.trans h) le_rfl⟩

/-- Pointwise formula for `IsCanonicalCompletion.uniqueOrderIso`. -/
lemma uniqueOrderIso_apply {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) (x : C₁) :
    he₁.uniqueOrderIso he₂ x = ⨆ (S : Set A) (_ : ⨅ a ∈ S, e₁ a ≤ x), ⨅ a ∈ S, e₂ a := rfl

/-- The canonical completion isomorphism `uniqueOrderIso he₁ he₂` commutes with the embeddings
`e₁` and `e₂` on every element of `A`. -/
@[simp] theorem uniqueOrderIso_apply_coe {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) (a : A) :
    he₁.uniqueOrderIso he₂ (e₁ a) = e₂ a := by
  change (⨆ (S : Set A) (_ : ⨅ b ∈ S, e₁ b ≤ e₁ a), ⨅ b ∈ S, e₂ b) = e₂ a
  refine le_antisymm (iSup₂_le fun S hS ↦ ?_) (le_iSup₂_of_le {a} (by simp) (by simp))
  have hS' : ⨅ b ∈ S, e₁ b ≤ ⨆ b ∈ ({a} : Set A), e₁ b := by simpa using hS
  simpa using (he₁.iInf_le_iSup_iff he₂).mp hS'

@[simp] lemma uniqueOrderIso_symm {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) :
    (he₁.uniqueOrderIso he₂).symm = he₂.uniqueOrderIso he₁ := by ext x; rfl

/-- Uniqueness of the canonical completion isomorphism: any order isomorphism `φ : C₁ ≃o C₂`
satisfying `φ (e₁ a) = e₂ a` for all `a : A` coincides with `he₁.uniqueOrderIso he₂`. -/
theorem uniqueOrderIso_eq_of_apply_coe {e₁ : BoundedLatticeHom A C₁} {e₂ : BoundedLatticeHom A C₂}
    (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂)
    (φ : C₁ ≃o C₂) (hφ : ∀ a : A, φ (e₁ a) = e₂ a) : φ = he₁.uniqueOrderIso he₂ := by
  ext x; obtain ⟨S, rfl⟩ := isJoinOfMeetsDense_iff.mp he₁.2.1.1 x; simp [hφ]

end IsCanonicalCompletion

end CanonicalCompletion

/-! ### Proper-filter spectrum carrier `OrthoProperFilter` -/

/-- The proper-filter spectrum carrier $\mathfrak{F}(A)$ of a lattice $A$, consisting of all
non-empty proper order filters $F \subseteq A$. -/
def OrthoProperFilter (A : Type*) [Lattice A] : Type _ :=
  {F : Order.PFilter A // F.IsProper}

namespace OrthoProperFilter
section Lattice
variable {A : Type*} [Lattice A]

/-- `SetLike` instance viewing an element of `OrthoProperFilter A` as a subset of `A`. -/
instance instSetLike : SetLike (OrthoProperFilter A) A where
  coe F := (F.1 : Set A)
  coe_injective _ _ h := Subtype.ext (SetLike.ext' h)
/-- Explicit coercion from `OrthoProperFilter A` to `Order.PFilter A`. -/
instance instCoeOut : CoeOut (OrthoProperFilter A) (Order.PFilter A) := ⟨Subtype.val⟩
/-- Construct an element of `OrthoProperFilter A` from `F : Order.PFilter A` and `F.IsProper`. -/
def mk (F : Order.PFilter A) (hF : F.IsProper) : OrthoProperFilter A := ⟨F, hF⟩
lemma mk_def (F : Order.PFilter A) (hF : F.IsProper) : mk F hF = ⟨F, hF⟩ := rfl
/-- Two proper filters on `A` are equal if and only if they contain the same elements. -/
@[ext] theorem ext {F G : OrthoProperFilter A} (h : ∀ a : A, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h
@[simp, grind =] lemma mem_mk (F : Order.PFilter A) (hF : F.IsProper) (a : A) :
    a ∈ mk F hF ↔ a ∈ F := Iff.rfl
@[simp] lemma coe_pfilter_mk (F : Order.PFilter A) (hF : F.IsProper) :
    ((mk F hF : OrthoProperFilter A) : Order.PFilter A) = F := rfl
@[simp] lemma mem_pfilter_iff {F : OrthoProperFilter A} {a : A} :
    a ∈ (F : Order.PFilter A) ↔ a ∈ F := Iff.rfl

/-- Every element of `OrthoProperFilter A` is a proper order filter on `A`. -/
theorem isProper (F : OrthoProperFilter A) : (F : Order.PFilter A).IsProper := F.2
/-- Upward closure of membership in `OrthoProperFilter A`. -/
theorem mem_of_le (F : OrthoProperFilter A) {a b : A} (hab : a ≤ b) (ha : a ∈ F) : b ∈ F :=
  F.1.mem_of_le hab ha
/-- Binary meet closure of membership in `OrthoProperFilter A`. -/
theorem inf_mem (F : OrthoProperFilter A) {a b : A} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F :=
  F.1.inf_mem ha hb
@[simp] lemma inf_mem_iff {F : OrthoProperFilter A} {a b : A} : a ⊓ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  F.1.inf_mem_iff

/-- A proper filter `F` on `A` is prime if `a ⊔ b ∈ F` implies `a ∈ F ∨ b ∈ F`. -/
def IsPrimeFilter (F : OrthoProperFilter A) : Prop :=
  ∀ ⦃a b : A⦄, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F
lemma isPrimeFilter_def (F : OrthoProperFilter A) :
    F.IsPrimeFilter = ∀ ⦃a b : A⦄, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F := rfl
@[simp, grind =] lemma isPrimeFilter_iff {F : OrthoProperFilter A} :
    F.IsPrimeFilter ↔ ∀ ⦃a b : A⦄, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F := Iff.rfl

/-- A proper filter `F` on `A` is completely prime if whenever `u` is a least upper bound of a
subset `S ⊆ A` and `u ∈ F`, there exists `a ∈ S` with `a ∈ F`. -/
def IsCompletelyPrime (F : OrthoProperFilter A) : Prop :=
  ∀ ⦃S : Set A⦄ ⦃u : A⦄, IsLUB S u → u ∈ F → ∃ a ∈ S, a ∈ F
lemma isCompletelyPrime_def (F : OrthoProperFilter A) :
    F.IsCompletelyPrime = ∀ ⦃S : Set A⦄ ⦃u : A⦄, IsLUB S u → u ∈ F → ∃ a ∈ S, a ∈ F := rfl
@[simp, grind =] lemma isCompletelyPrime_iff {F : OrthoProperFilter A} :
    F.IsCompletelyPrime ↔ ∀ ⦃S : Set A⦄ ⦃u : A⦄, IsLUB S u → u ∈ F → ∃ a ∈ S, a ∈ F := Iff.rfl

/-- Every completely prime proper filter on a lattice is a prime filter. -/
theorem IsCompletelyPrime.isPrimeFilter {F : OrthoProperFilter A} (hF : F.IsCompletelyPrime) :
    F.IsPrimeFilter := fun a b hab ↦ by
  obtain ⟨c, hc, hcF⟩ := hF isLUB_pair hab
  rcases hc with rfl | rfl
  · exact Or.inl hcF
  · exact Or.inr hcF

/-- Inclusion partial order on `OrthoProperFilter A`. -/
instance instPartialOrder : PartialOrder (OrthoProperFilter A) :=
  PartialOrder.ofSetLike (OrthoProperFilter A)
@[grind =] lemma le_iff {F G : OrthoProperFilter A} : F ≤ G ↔ ∀ ⦃a : A⦄, a ∈ F → a ∈ G := Iff.rfl

/-- Basic evaluation set $\phi(a) = \{x \in \mathfrak{F}(A) \mid a \in x\}$ on
`OrthoProperFilter A`. -/
def basicSet (a : A) : Set (OrthoProperFilter A) := {x : OrthoProperFilter A | a ∈ x}
lemma basicSet_def (a : A) : basicSet a = {x : OrthoProperFilter A | a ∈ x} := rfl
@[simp, grind =] lemma mem_basicSet_iff {a : A} {x : OrthoProperFilter A} :
    x ∈ basicSet a ↔ a ∈ x := Iff.rfl
@[simp] lemma basicSet_inf (a b : A) : basicSet (a ⊓ b) = basicSet a ∩ basicSet b :=
  Set.ext fun _ ↦ inf_mem_iff

variable (A) in
/-- Goldblatt's clopen subbasis
$\sigma = \{\phi(a) \mid a \in A\} \cup \{\mathfrak{F}(A) \setminus \phi(a) \mid a \in A\}$ on
`OrthoProperFilter A`. -/
def goldblattSubbasis : Set (Set (OrthoProperFilter A)) :=
  Set.range (basicSet (A := A)) ∪ Set.range (fun a : A ↦ (basicSet a)ᶜ)
variable (A) in
lemma goldblattSubbasis_def :
    goldblattSubbasis A = Set.range (basicSet (A := A)) ∪ Set.range (fun a : A ↦ (basicSet a)ᶜ) :=
  rfl
@[simp, grind =] lemma mem_goldblattSubbasis_iff {U : Set (OrthoProperFilter A)} :
    U ∈ goldblattSubbasis A ↔ (∃ a : A, basicSet a = U) ∨ (∃ a : A, (basicSet a)ᶜ = U) := Iff.rfl

end Lattice

section BoundedLattice
variable {A : Type*} [Lattice A] [BoundedOrder A]

/-- Every proper filter on `A` contains `⊤`. -/
@[simp] lemma top_mem (F : OrthoProperFilter A) : (⊤ : A) ∈ F := F.1.top_mem
/-- No proper filter on `A` contains `⊥`. -/
@[simp] lemma bot_notMem (F : OrthoProperFilter A) : (⊥ : A) ∉ F :=
  Order.PFilter.isProper_iff_bot_notMem.mp F.2

/-- Principal proper filter ${\uparrow}a$ generated by a non-bottom element `a ≠ ⊥` of `A`. -/
def principal {a : A} (ha : a ≠ ⊥) : OrthoProperFilter A :=
  mk (Order.PFilter.principal a) (Order.PFilter.isProper_principal_iff.mpr ha)
lemma principal_def {a : A} (ha : a ≠ ⊥) :
    principal ha = mk (Order.PFilter.principal a) (Order.PFilter.isProper_principal_iff.mpr ha) :=
  rfl
@[simp, grind =] lemma mem_principal_iff {a x : A} (ha : a ≠ ⊥) : x ∈ principal ha ↔ a ≤ x :=
  Order.PFilter.mem_principal

@[simp] lemma basicSet_bot : basicSet (⊥ : A) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x ↦ x.bot_notMem
@[simp] lemma basicSet_top : basicSet (⊤ : A) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ x.top_mem

/-- Order-embedding characterization $\phi(a) \subseteq \phi(b) \iff a \le b$ for
`OrthoProperFilter.basicSet`. -/
@[simp] theorem basicSet_subset_basicSet_iff {a b : A} : basicSet a ⊆ basicSet b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab x hx ↦ x.mem_of_le hab hx⟩
  by_cases ha : a = ⊥
  · exact ha ▸ bot_le
  · exact (mem_principal_iff ha).mp
      (mem_basicSet_iff.mp (h (mem_basicSet_iff.mpr ((mem_principal_iff ha).mpr le_rfl))))

/-- `OrthoProperFilter.basicSet` is injective on `A`. -/
theorem basicSet_injective : Function.Injective (basicSet (A := A)) :=
  fun _ _ h ↦ le_antisymm (basicSet_subset_basicSet_iff.mp h.le)
    (basicSet_subset_basicSet_iff.mp h.ge)
/-- Injectivity characterization $\phi(a) = \phi(b) \iff a = b$ for `OrthoProperFilter.basicSet`. -/
@[simp] theorem basicSet_inj {a b : A} : basicSet a = basicSet b ↔ a = b :=
  basicSet_injective.eq_iff

end BoundedLattice

section CompletelyPrimeISup
universe v
/-- On a complete lattice `C : Type v`, a proper filter `F` is completely prime iff `⨆ i, f i ∈ F`
implies `∃ i, f i ∈ F` for every `Type v`-indexed family `f`. -/
theorem isCompletelyPrime_iff_iSup {C : Type v} [CompleteLattice C] {F : OrthoProperFilter C} :
    F.IsCompletelyPrime ↔ ∀ ⦃ι : Type v⦄ (f : ι → C), ⨆ i, f i ∈ F → ∃ i, f i ∈ F := by
  refine ⟨fun hF ι f hf ↦ ?_, fun h S u hu huF ↦ ?_⟩
  · obtain ⟨a, ⟨i, rfl⟩, haF⟩ := hF (isLUB_iSup (f := f)) hf
    exact ⟨i, haF⟩
  · have huEq : u = ⨆ x : S, (x : C) := hu.sSup_eq.symm.trans (sSup_eq_iSup' S)
    rw [huEq] at huF
    obtain ⟨⟨a, haS⟩, haF⟩ := h (fun x : S ↦ (x : C)) huF
    exact ⟨a, haS, haF⟩
end CompletelyPrimeISup


/-- Canonical order isomorphism between `OrthoProperFilter B` and `BoolProperFilter B` for any
Boolean algebra `B`. -/
def orderIsoBoolProperFilter (B : Type*) [BooleanAlgebra B] :
    OrthoProperFilter B ≃o BoolProperFilter B where
  toFun F := ⟨F.1, F.2⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma mem_orderIsoBoolProperFilter_apply {B : Type*} [BooleanAlgebra B]
    (F : OrthoProperFilter B) (b : B) : b ∈ orderIsoBoolProperFilter B F ↔ b ∈ F := Iff.rfl
@[simp, grind =] lemma mem_orderIsoBoolProperFilter_symm_apply {B : Type*} [BooleanAlgebra B]
    (F : BoolProperFilter B) (b : B) : b ∈ (orderIsoBoolProperFilter B).symm F ↔ b ∈ F := Iff.rfl
@[simp] lemma coe_pfilter_orderIsoBoolProperFilter_apply {B : Type*} [BooleanAlgebra B]
    (F : OrthoProperFilter B) :
    ((orderIsoBoolProperFilter B F : BoolProperFilter B) : Order.PFilter B) = F := rfl
@[simp] lemma coe_pfilter_orderIsoBoolProperFilter_symm_apply {B : Type*} [BooleanAlgebra B]
    (F : BoolProperFilter B) :
    (((orderIsoBoolProperFilter B).symm F : OrthoProperFilter B) : Order.PFilter B) = F := rfl

end OrthoProperFilter

/-! ### Prime Ideal Theorem, Alexander's Subbase Theorem, and Goldblatt's Stone space -/

/-- Prime Ideal Theorem for Boolean algebras: every proper ideal `I` in a Boolean algebra `A` is
contained in a prime ideal `P` of `A`. -/
theorem exists_isPrime_ideal_ge {A : Type*} [BooleanAlgebra A]
    {I : Order.Ideal A} (hI : I.IsProper) : ∃ P : Order.Ideal A, P.IsPrime ∧ I ≤ P := by
  obtain ⟨P, hIP, _⟩ := hI.exists_le_maximal
  exact ⟨P, inferInstance, hIP⟩

/-- Alexander's Subbase Theorem: a topological space `X` generated by a subbasis `σ` is compact if
and only if every cover of `X` by elements of `σ` admits a finite subcover. -/
theorem compactSpace_iff_subbasis_open_cover {X : Type*} [t : TopologicalSpace X]
    {σ : Set (Set X)} (hσ : t = TopologicalSpace.generateFrom σ) :
    CompactSpace X ↔
      ∀ c ⊆ σ, (⋃ s ∈ c, s) = Set.univ →
        ∃ f : Finset (Set X), (↑f : Set (Set X)) ⊆ c ∧ (⋃ s ∈ f, s) = Set.univ := by
  refine ⟨fun hcomp c hcσ hcov ↦ ?_,
    fun hsub ↦ _root_.compactSpace_generateFrom hσ fun P hPσ hP ↦ ?_⟩
  · have hopen : ∀ s ∈ c, IsOpen s :=
      fun s hs ↦ hσ ▸ TopologicalSpace.isOpen_generateFrom_of_mem (hcσ hs)
    have hsub : (Set.univ : Set X) ⊆ ⋃ s ∈ c, id s := by simp [hcov]
    obtain ⟨d, hdc, hdfin, hd⟩ := isCompact_univ.elim_finite_subcover_image hopen hsub
    exact ⟨hdfin.toFinset, by simpa using hdc,
      Set.Subset.antisymm (Set.subset_univ _) (by simpa using hd)⟩
  · obtain ⟨f, hfP, hfuniv⟩ := hsub P hPσ (by rwa [← Set.sUnion_eq_biUnion])
    exact ⟨(↑f : Set (Set X)), hfP, f.finite_toSet, by rwa [Set.sUnion_eq_biUnion]⟩

/-- Goldblatt's Stone-space wrapper on the proper-filter carrier `OrthoProperFilter A` of a lattice
`A`, equipped with the topology generated by Goldblatt's clopen subbasis
$\sigma = \{\phi(a) \mid a \in A\} \cup \{\mathfrak{F}(A) \setminus \phi(a) \mid a \in A\}$. -/
@[ext]
structure GoldblattStoneSpace (A : Type*) [Lattice A] where
  /-- Wrap a proper filter on `A` as a point of `GoldblattStoneSpace A`. -/
  ofFilter ::
  /-- Underlying proper filter of a point in `GoldblattStoneSpace A`. -/
  toFilter : OrthoProperFilter A

namespace GoldblattStoneSpace
section Lattice
variable {A : Type*} [Lattice A]
@[simp] lemma ofFilter_toFilter (x : GoldblattStoneSpace A) : ofFilter x.toFilter = x := rfl
@[simp] lemma toFilter_ofFilter (F : OrthoProperFilter A) : (ofFilter F).toFilter = F := rfl

variable (A) in
/-- Canonical bijection between `GoldblattStoneSpace A` and `OrthoProperFilter A`. -/
def equivOrthoProperFilter : GoldblattStoneSpace A ≃ OrthoProperFilter A :=
  ⟨toFilter, ofFilter, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] lemma equivOrthoProperFilter_apply (x : GoldblattStoneSpace A) :
    equivOrthoProperFilter A x = x.toFilter := rfl
@[simp] lemma equivOrthoProperFilter_symm_apply (F : OrthoProperFilter A) :
    (equivOrthoProperFilter A).symm F = ofFilter F := rfl

/-- Basic subbasis clopen $\phi(a) = \{x \mid a \in x.\mathrm{toFilter}\}$ in
`GoldblattStoneSpace A`. -/
def basicClopen (a : A) : Set (GoldblattStoneSpace A) := toFilter ⁻¹' OrthoProperFilter.basicSet a
lemma basicClopen_def (a : A) : basicClopen a = toFilter ⁻¹' OrthoProperFilter.basicSet a := rfl
@[simp, grind =] lemma mem_basicClopen_iff {a : A} {x : GoldblattStoneSpace A} :
    x ∈ basicClopen a ↔ a ∈ x.toFilter := Iff.rfl
@[simp] lemma basicClopen_inf (a b : A) :
    basicClopen (a ⊓ b) = basicClopen a ∩ basicClopen b := by ext x; simp

/-- Topology on `GoldblattStoneSpace A` generated by the preimages of
`OrthoProperFilter.goldblattSubbasis A` along `toFilter`. -/
instance instTopologicalSpace : TopologicalSpace (GoldblattStoneSpace A) :=
  TopologicalSpace.generateFrom ((Set.preimage toFilter) '' OrthoProperFilter.goldblattSubbasis A)
/-- Every basic evaluation set `basicClopen a` is clopen in `GoldblattStoneSpace A`. -/
theorem isClopen_basicClopen (a : A) : IsClopen (basicClopen a) :=
  ⟨isOpen_compl_iff.mp (TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨(OrthoProperFilter.basicSet a)ᶜ,
        OrthoProperFilter.mem_goldblattSubbasis_iff.mpr (Or.inr ⟨a, rfl⟩), rfl⟩),
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨OrthoProperFilter.basicSet a,
        OrthoProperFilter.mem_goldblattSubbasis_iff.mpr (Or.inl ⟨a, rfl⟩), rfl⟩⟩

/-- Characteristic-function map sending a point `x : GoldblattStoneSpace A` to the indicator of
`x.toFilter` in `A → Bool`. -/
noncomputable def charFn (x : GoldblattStoneSpace A) (a : A) : Bool := by
  classical exact decide (a ∈ x.toFilter)
lemma charFn_def (x : GoldblattStoneSpace A) (a : A) :
    charFn x a = @decide (a ∈ x.toFilter) (Classical.propDecidable _) := rfl
@[simp, grind =] lemma charFn_eq_true_iff {x : GoldblattStoneSpace A} {a : A} :
    charFn x a = true ↔ a ∈ x.toFilter := by simp [charFn]
@[simp, grind =] lemma charFn_eq_false_iff {x : GoldblattStoneSpace A} {a : A} :
    charFn x a = false ↔ a ∉ x.toFilter := by simp [charFn]
/-- `GoldblattStoneSpace.charFn` is injective. -/
theorem charFn_injective : Function.Injective (charFn (A := A)) := fun _ _ h ↦ by
  ext a; simpa only [← charFn_eq_true_iff] using eq_iff_eq_cancel_right.mpr (congrFun h a)

/-- `GoldblattStoneSpace.charFn` is continuous into the product space `A → Bool`. -/
theorem continuous_charFn : Continuous (charFn (A := A)) := by
  classical
  refine continuous_pi fun a ↦ continuous_def.mpr fun U _ ↦ ?_
  have hU : U = (if true ∈ U then {true} else ∅) ∪ (if false ∈ U then {false} else ∅) := by
    ext b; cases b <;> simp
  rw [hU, Set.preimage_union]
  refine IsOpen.union ?_ ?_ <;> split_ifs
  · exact (show (fun x ↦ charFn x a) ⁻¹' {true} = basicClopen a by ext; simp) ▸
      (isClopen_basicClopen a).isOpen
  · simp
  · exact (show (fun x ↦ charFn x a) ⁻¹' {false} = (basicClopen a)ᶜ by ext; simp) ▸
      (isClopen_basicClopen a).compl.isOpen
  · simp

/-- `GoldblattStoneSpace.charFn` is a topological inducing map into `A → Bool`. -/
theorem isInducing_charFn : Topology.IsInducing (charFn (A := A)) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp continuous_charFn)
    (_root_.le_generateFrom ?_)⟩
  rintro W ⟨_, hmem, rfl⟩
  rcases OrthoProperFilter.mem_goldblattSubbasis_iff.mp hmem with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨(fun f : A → Bool ↦ f a) ⁻¹' {true},
      (isOpen_discrete {true}).preimage (continuous_apply a), by ext x; simp⟩
  · exact ⟨(fun f : A → Bool ↦ f a) ⁻¹' {false},
      (isOpen_discrete {false}).preimage (continuous_apply a), by ext x; simp⟩

/-- `GoldblattStoneSpace A` is Hausdorff (`T2Space`) for every lattice `A`. -/
instance instT2Space : T2Space (GoldblattStoneSpace A) :=
  (Topology.IsEmbedding.mk isInducing_charFn charFn_injective).t2Space
/-- `GoldblattStoneSpace A` is totally disconnected for every lattice `A`. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (GoldblattStoneSpace A) where
  isTotallyDisconnected_univ _ _ hs _ hx _ hy :=
    charFn_injective ((hs.image charFn continuous_charFn.continuousOn).subsingleton
      ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩)

end Lattice

section BoundedLattice
variable {A : Type*} [Lattice A] [BoundedOrder A]

@[simp] lemma basicClopen_bot : basicClopen (⊥ : A) = ∅ := by ext x; simp
@[simp] lemma basicClopen_top : basicClopen (⊤ : A) = Set.univ := by ext x; simp

private lemma range_charFn_eq :
    Set.range (charFn (A := A)) =
      {f : A → Bool | f ⊤ = true} ∩ {f : A → Bool | f ⊥ = false} ∩
      (⋂ (a : A) (b : A) (_ : a ≤ b), {f : A → Bool | f a = false} ∪ {f : A → Bool | f b = true}) ∩
      (⋂ (a : A) (b : A),
        {f : A → Bool | f a = false} ∪ {f : A → Bool | f b = false} ∪
          {f : A → Bool | f (a ⊓ b) = true}) := by
  ext f
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨⟨⟨charFn_eq_true_iff.mpr x.toFilter.top_mem,
      charFn_eq_false_iff.mpr x.toFilter.bot_notMem⟩, fun a b hab ↦ ?_⟩, fun a b ↦ ?_⟩
    · simp only [charFn_eq_false_iff, charFn_eq_true_iff]
      exact imp_iff_not_or.mp (x.toFilter.mem_of_le hab)
    · simp only [charFn_eq_false_iff, charFn_eq_true_iff]
      by_cases ha : a ∈ x.toFilter
      · by_cases hb : b ∈ x.toFilter
        · exact Or.inr (x.toFilter.inf_mem ha hb)
        · exact Or.inl (Or.inr hb)
      · exact Or.inl (Or.inl ha)
  · rintro ⟨⟨⟨htop, hbot⟩, hup⟩, hinf⟩
    have hup' : ∀ {a b : A}, a ≤ b → f a = true → f b = true := fun {a b} hab ha ↦
      (hup a b hab).resolve_left (by simp [ha])
    have hinf' : ∀ {a b : A}, f a = true → f b = true → f (a ⊓ b) = true := fun {a b} ha hb ↦
      (hinf a b).resolve_left (by simp [ha, hb])
    let P : Order.PFilter A :=
      (Order.IsPFilter.of_def (F := {a : A | f a = true}) ⟨⊤, htop⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, hinf' ha hb, inf_le_left, inf_le_right⟩)
        (fun hab ha ↦ hup' hab ha)).toPFilter
    have hP : P.IsProper := by
      rw [Order.PFilter.isProper_iff_bot_notMem]; change ¬ f ⊥ = true; simp [hbot]
    refine ⟨ofFilter (OrthoProperFilter.mk P hP), funext fun a ↦ ?_⟩
    cases hfa : f a
    · exact charFn_eq_false_iff.mpr (by change ¬ f a = true; simp [hfa])
    · exact charFn_eq_true_iff.mpr hfa

/-- The range of `GoldblattStoneSpace.charFn` is closed in `A → Bool`. -/
theorem isClosed_range_charFn : IsClosed (Set.range (charFn (A := A))) := by
  have heq : ∀ (a : A) (b : Bool), IsClosed {f : A → Bool | f a = b} :=
    fun a b ↦ isClosed_eq (continuous_apply a) continuous_const
  rw [range_charFn_eq]
  refine (((heq ⊤ true).inter (heq ⊥ false)).inter ?_).inter ?_
  · exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun _ ↦ (heq a false).union (heq b true)
  · exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      ((heq a false).union (heq b false)).union (heq (a ⊓ b) true)

/-- `GoldblattStoneSpace.charFn` is a closed embedding of `GoldblattStoneSpace A` into the Cantor
cube `A → Bool`. -/
theorem isClosedEmbedding_charFn : Topology.IsClosedEmbedding (charFn (A := A)) :=
  ⟨⟨isInducing_charFn, charFn_injective⟩, isClosed_range_charFn⟩
/-- `GoldblattStoneSpace A` is compact for every bounded lattice `A` (and hence for every
ortholattice and Boolean algebra). -/
instance instCompactSpace : CompactSpace (GoldblattStoneSpace A) :=
  isClosedEmbedding_charFn.compactSpace

end BoundedLattice
end GoldblattStoneSpace

/-! ### Equivalence of the Boolean Prime Ideal Theorem and compactness of Goldblatt's space -/

section ChoiceEquivalence

universe u

/-- Statement of the Prime Ideal Theorem for `Type u`-small Boolean algebras: every proper ideal in
a Boolean algebra `A : Type u` is contained in some prime ideal of `A`. -/
def BooleanPrimeIdealPrinciple : Prop :=
  ∀ (A : Type u) [BooleanAlgebra A] (I : Order.Ideal A),
    I.IsProper → ∃ P : Order.Ideal A, P.IsPrime ∧ I ≤ P
lemma booleanPrimeIdealPrinciple_def :
    BooleanPrimeIdealPrinciple.{u} =
      ∀ (A : Type u) [BooleanAlgebra A] (I : Order.Ideal A),
        I.IsProper → ∃ P : Order.Ideal A, P.IsPrime ∧ I ≤ P := rfl
@[simp, grind =] lemma booleanPrimeIdealPrinciple_iff :
    BooleanPrimeIdealPrinciple.{u} ↔
      ∀ (A : Type u) [BooleanAlgebra A] (I : Order.Ideal A),
        I.IsProper → ∃ P : Order.Ideal A, P.IsPrime ∧ I ≤ P := Iff.rfl

/-- `BooleanPrimeIdealPrinciple` holds under standard Lean axioms. -/
theorem booleanPrimeIdealPrinciple : BooleanPrimeIdealPrinciple.{u} :=
  fun _ _ _ hI ↦ exists_isPrime_ideal_ge hI

private lemma goldblattOpen_notMem_of_mem {A : Type u} [BooleanAlgebra A]
    {P : Order.Ideal (Set (GoldblattStoneSpace A))} (hP : P.IsPrime) {F₀ : OrthoProperFilter A}
    (hF₀ : ∀ a : A, a ∈ F₀ ↔ GoldblattStoneSpace.basicClopen a ∉ P)
    {U : Set (GoldblattStoneSpace A)} (hU : IsOpen U) (hx₀ : GoldblattStoneSpace.ofFilter F₀ ∈ U) :
    U ∉ P := by
  induction hU with
  | basic s hs =>
    rcases hs with ⟨_, hmem, rfl⟩
    rcases OrthoProperFilter.mem_goldblattSubbasis_iff.mp hmem with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (hF₀ a).mp hx₀
    · have haP : GoldblattStoneSpace.basicClopen a ∈ P :=
        Classical.not_not.mp ((hF₀ a).not.mp hx₀)
      intro hcomplP
      have huniv : GoldblattStoneSpace.basicClopen a ∪
          GoldblattStoneSpace.toFilter ⁻¹' (OrthoProperFilter.basicSet a)ᶜ = ⊤ := by
        ext x; simp [GoldblattStoneSpace.basicClopen_def]
      exact hP.toIsProper.top_notMem (huniv ▸ P.sup_mem haP hcomplP)
  | univ => exact hP.toIsProper.top_notMem
  | inter _ _ _ _ ihs iht => exact fun hst ↦ (hP.mem_or_mem hst).elim (ihs hx₀.1) (iht hx₀.2)
  | sUnion S _ ih =>
    rcases Set.mem_sUnion.mp hx₀ with ⟨s, hsS, hxs⟩
    exact fun hUP ↦ ih s hsS hxs (P.lower (Set.subset_sUnion_of_mem hsS) hUP)

private lemma exists_nonbot_le_or_le_compl {A : Type u} [BooleanAlgebra A]
    {b₀ : A} (hb₀ : b₀ ≠ ⊥) (S₀ : Finset A) :
    ∃ b : A, b ≠ ⊥ ∧ b ≤ b₀ ∧ ∀ a ∈ S₀, b ≤ a ∨ b ≤ aᶜ := by
  induction S₀ using Finset.cons_induction_on with
  | empty => exact ⟨b₀, hb₀, le_rfl, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | cons a _ _ ih =>
    obtain ⟨b, hb, hbb₀, hbs⟩ := ih
    by_cases hba : b ⊓ a = ⊥
    · have hbac : b ⊓ aᶜ ≠ ⊥ := fun hbac ↦ hb <| by
        calc
          b = b ⊓ (a ⊔ aᶜ) := by simp
          _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := inf_sup_left b a aᶜ
          _ = ⊥ := by simp [hba, hbac]
      refine ⟨b ⊓ aᶜ, hbac, inf_le_left.trans hbb₀, fun c hc ↦ ?_⟩
      exact (Finset.mem_cons.mp hc).elim (fun h ↦ h ▸ Or.inr inf_le_right)
        (fun hcs ↦ (hbs c hcs).imp (inf_le_left.trans ·) (inf_le_left.trans ·))
    · refine ⟨b ⊓ a, hba, inf_le_left.trans hbb₀, fun c hc ↦ ?_⟩
      exact (Finset.mem_cons.mp hc).elim (fun h ↦ h ▸ Or.inl inf_le_right)
        (fun hcs ↦ (hbs c hcs).imp (inf_le_left.trans ·) (inf_le_left.trans ·))

private lemma compactSpace_goldblatt_of_bpi (hBPI : BooleanPrimeIdealPrinciple.{u})
    (A : Type u) [BooleanAlgebra A] : CompactSpace (GoldblattStoneSpace A) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUopen hUcov
  by_contra! hnofin
  let J : Order.Ideal (Set (GoldblattStoneSpace A)) :=
    (Order.IsIdeal.mk (I := {S | ∃ s : Finset ι, S ⊆ ⋃ i ∈ s, U i})
      (fun _ _ hsub ⟨s, hs⟩ ↦ ⟨s, hsub.trans hs⟩) ⟨∅, ∅, Set.empty_subset _⟩
      (fun S₁ ⟨s₁, hs₁⟩ S₂ ⟨s₂, hs₂⟩ ↦ by
        classical
        refine ⟨S₁ ∪ S₂, ⟨s₁ ∪ s₂, Set.union_subset ?_ ?_⟩,
          Set.subset_union_left, Set.subset_union_right⟩
        · exact hs₁.trans (Set.biUnion_mono Finset.subset_union_left fun _ _ ↦ Set.Subset.rfl)
        · exact hs₂.trans (Set.biUnion_mono Finset.subset_union_right fun _ _ ↦ Set.Subset.rfl))
    ).toIdeal
  have hJprop : J.IsProper := by
    rw [Order.Ideal.isProper_iff]; intro huniv
    obtain ⟨s, hs⟩ : (Set.univ : Set (GoldblattStoneSpace A)) ∈ (J : Set _) := by simp [huniv]
    exact hnofin s hs
  obtain ⟨P, hPprime, hJP⟩ := booleanPrimeIdealPrinciple_iff.mp hBPI
    (Set (GoldblattStoneSpace A)) J hJprop
  have htop_not : GoldblattStoneSpace.basicClopen (⊤ : A) ∉ P := by
    rw [GoldblattStoneSpace.basicClopen_top]; exact hPprime.toIsProper.top_notMem
  let Fp : Order.PFilter A :=
    (Order.IsPFilter.of_def (F := {a : A | GoldblattStoneSpace.basicClopen a ∉ P}) ⟨⊤, htop_not⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, fun h ↦ by
        rw [GoldblattStoneSpace.basicClopen_inf] at h
        exact (hPprime.mem_or_mem h).elim ha hb, inf_le_left, inf_le_right⟩)
      (fun {a b} hab ha hbP ↦ ha (P.lower (fun x hx ↦
        GoldblattStoneSpace.mem_basicClopen_iff.mpr
          (x.toFilter.mem_of_le hab (GoldblattStoneSpace.mem_basicClopen_iff.mp hx))) hbP))
    ).toPFilter
  have hFp : Fp.IsProper := by
    rw [Order.PFilter.isProper_iff_bot_notMem]
    change ¬ GoldblattStoneSpace.basicClopen (⊥ : A) ∉ P
    rw [Classical.not_not, GoldblattStoneSpace.basicClopen_bot]; exact P.bot_mem
  let F₀ : OrthoProperFilter A := OrthoProperFilter.mk Fp hFp
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ (GoldblattStoneSpace.ofFilter F₀)))
  exact goldblattOpen_notMem_of_mem hPprime (fun _ ↦ Iff.rfl) (hUopen i₀) hi₀
    (hJP ⟨{i₀}, by simp⟩)

private lemma bpi_of_compactSpace_goldblatt
    (hcomp : ∀ (A : Type u) [BooleanAlgebra A], CompactSpace (GoldblattStoneSpace A)) :
    BooleanPrimeIdealPrinciple.{u} := by
  refine booleanPrimeIdealPrinciple_iff.mpr fun A _ I hI ↦ ?_
  have : CompactSpace (GoldblattStoneSpace A) := hcomp A
  let C : (I ⊕ A) → Set (GoldblattStoneSpace A)
    | Sum.inl i => (GoldblattStoneSpace.basicClopen i.1)ᶜ
    | Sum.inr a => GoldblattStoneSpace.basicClopen a ∪ GoldblattStoneSpace.basicClopen aᶜ
  have hCclosed : ∀ k : I ⊕ A, IsClosed (C k) := by
    rintro (i | a)
    · exact (GoldblattStoneSpace.isClopen_basicClopen i.1).compl.isClosed
    · exact (GoldblattStoneSpace.isClopen_basicClopen a).isClosed.union
        (GoldblattStoneSpace.isClopen_basicClopen aᶜ).isClosed
  have hCfip : ∀ s : Finset (I ⊕ A), (⋂ k ∈ s, C k).Nonempty := by
    intro s
    classical
    let g : I ⊕ A → A := fun | Sum.inl i => i.1 | Sum.inr _ => ⊥
    have hg_mem : s.sup g ∈ I := by
      induction s using Finset.cons_induction_on with
      | empty => exact I.bot_mem
      | cons k t _ ih =>
        rw [Finset.sup_cons]
        exact I.sup_mem (by cases k with | inl i => exact i.2 | inr _ => exact I.bot_mem) ih
    have hmc_ne_bot : (s.sup g)ᶜ ≠ ⊥ :=
      compl_eq_bot.not.mpr fun htop ↦ hI.top_notMem (htop ▸ hg_mem)
    let S₀ : Finset A := s.biUnion fun | Sum.inl _ => ∅ | Sum.inr a => {a}
    obtain ⟨b, hb, hbm, hbS₀⟩ := exists_nonbot_le_or_le_compl hmc_ne_bot S₀
    refine ⟨GoldblattStoneSpace.ofFilter (OrthoProperFilter.principal hb),
      Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
    cases k with
    | inl i =>
      simp only [C, Set.mem_compl_iff, GoldblattStoneSpace.mem_basicClopen_iff,
        OrthoProperFilter.mem_principal_iff]
      exact fun hbi ↦ hb (le_bot_iff.mp
        ((le_inf (hbi.trans (Finset.le_sup (f := g) hk)) hbm).trans inf_compl_eq_bot.le))
    | inr a =>
      have haS₀ : a ∈ S₀ := Finset.mem_biUnion.mpr ⟨Sum.inr a, hk, Finset.mem_singleton_self a⟩
      simpa only [C, Set.mem_union, GoldblattStoneSpace.mem_basicClopen_iff,
        OrthoProperFilter.mem_principal_iff] using hbS₀ a haS₀
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hCclosed hCfip
  let F := x.toFilter
  have hFI : ∀ i : I, i.1 ∉ F := fun i ↦ by
    simpa only [C, Set.mem_compl_iff, GoldblattStoneSpace.mem_basicClopen_iff] using
      Set.mem_iInter.mp hx (Sum.inl i)
  have hFult : ∀ a : A, a ∈ F ∨ aᶜ ∈ F := fun a ↦ by
    simpa only [C, Set.mem_union, GoldblattStoneSpace.mem_basicClopen_iff] using
      Set.mem_iInter.mp hx (Sum.inr a)
  let P : Order.Ideal A :=
    (Order.IsIdeal.mk (I := (F : Set A)ᶜ) (fun _ _ hab hb ha ↦ hb (F.mem_of_le hab ha))
      ⟨⊥, F.bot_notMem⟩
      (fun a ha b hb ↦ ⟨a ⊔ b, fun hab ↦ by
        have hc : (a ⊔ b)ᶜ ∈ F := by
          rw [compl_sup]
          exact F.inf_mem ((hFult a).resolve_left ha) ((hFult b).resolve_left hb)
        exact F.bot_notMem (inf_compl_eq_bot (a := a ⊔ b) ▸ F.inf_mem hab hc),
        le_sup_left, le_sup_right⟩)).toIdeal
  have hPprop : P.IsProper := by
    rw [Order.Ideal.isProper_iff_ne_top, ne_eq, ← Order.Ideal.top_mem_iff_eq_top]
    exact fun htop ↦ htop F.top_mem
  have hPprime : P.IsPrime := by
    refine @Order.Ideal.isPrime_of_mem_or_compl_mem _ _ P hPprop fun {a} ↦ ?_
    by_contra! hboth
    exact F.bot_notMem (inf_compl_eq_bot (a := a) ▸
      F.inf_mem (Classical.not_not.mp hboth.1) (Classical.not_not.mp hboth.2))
  exact ⟨P, hPprime, fun a haI ↦ hFI ⟨a, haI⟩⟩

/-- Equivalence between the Prime Ideal Theorem for Boolean algebras and compactness of Goldblatt's
topological space `GoldblattStoneSpace A` for all Boolean algebras `A` (proved by direct mutual
reduction without Zorn's lemma). -/
theorem booleanPrimeIdealPrinciple_iff_compactSpace_goldblattStoneSpace :
    BooleanPrimeIdealPrinciple.{u} ↔
      ∀ (A : Type u) [BooleanAlgebra A], CompactSpace (GoldblattStoneSpace A) :=
  ⟨compactSpace_goldblatt_of_bpi, bpi_of_compactSpace_goldblatt⟩

end ChoiceEquivalence

end Papers.arxiv_2507_17715
