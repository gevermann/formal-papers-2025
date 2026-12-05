module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Basic

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Section 2 Preliminaries for Černý Type Automata and Transformation Monoids

This module formalizes Section 2 of Igor Rystsov, *"Černý type automata and rank conjecture"*
(`arXiv:2501.19166`, `paper.md`).

We represent transformations on a finite state set `S` using Mathlib's canonical
`Function.End S` (with standard left-composition `(f * g) s = f (g s)`, exposed as
`end_mul_apply`) and permutations using `Equiv.Perm S`. Note that the paper writes maps on the
right of their arguments (`(s)(f · g) = ((s) f) g`), which corresponds to reversing factor order;
transformation monoids `M : Submonoid (Function.End S)`, ranks, minimal ideals, and word lengths
are invariant under this reversal.

## Main definitions

- `permToEndHom`: canonical monoid embedding `Equiv.Perm S →* Function.End S`.
- `permGroupToSubmonoid`: image of a permutation group `G : Subgroup (Equiv.Perm S)` in
  `Submonoid (Function.End S)`.
- `mapImage`, `mapCoimage`, `mapRank`, `mapCorank`: image, co-image, rank, and co-rank of a map.
- `IsSingular`, `IsSimpleSingular`, `IsConstantMap`, `IsIdempotent`, `IsSimpleIdempotent`:
  basic classes of transformations.
- `IsRelInvariant`, `relCompl`, `equivRank`, `IsTransversal`, `IsTInvariant`, `IsCongruence`:
  relation invariance, equivalence rank, transversals, t-invariance, and congruences.
- `monoidRank`, `minimalIdeal`, `IsSynchronizing`: rank, minimal-rank ideal, and synchronization
  of a transformation monoid.
- `restrictHom`, `restrictSubmonoid`, `quotientHom`, `quotientSubmonoid`: transformation
  submonoids on invariant subsets and factor monoids by congruences (Eqs. (3)–(5)).

## Main results

- `isTInvariant_iff_compl_invariant` (Lemma 2.1): an equivalence `ε` is t-invariant for `M` iff
  its complement is invariant for `M`.
- `isTInvariant_of_permGroup_congruence` (Corollary 2.2): every congruence of a permutation group
  is t-invariant.
- `equivRank_le_monoidRank` (Lemma 2.3): if `ε` is t-invariant for `M`, then
  `equivRank ε ≤ monoidRank M`.
-/

public section

namespace Papers.arxiv_2501_19166

section PermEmbedding

variable {S : Type*}

/-- Canonical monoid homomorphism embedding the symmetric group `Equiv.Perm S` into the full
transformation monoid `Function.End S`. -/
def permToEndHom : Equiv.Perm S →* Function.End S :=
  (Units.coeHom (Function.End S)).comp Equiv.Perm.equivUnitsEnd.toMonoidHom

@[simp]
theorem permToEndHom_apply (g : Equiv.Perm S) (s : S) : permToEndHom g s = g s := by
  rfl

theorem permToEndHom_injective : Function.Injective (permToEndHom (S := S)) := by
  intro g₁ g₂ h
  ext s
  exact congrFun h s

/-- The transformation monoid on `S` corresponding to a permutation group
`G : Subgroup (Equiv.Perm S)`. -/
def permGroupToSubmonoid (G : Subgroup (Equiv.Perm S)) : Submonoid (Function.End S) :=
  G.toSubmonoid.map permToEndHom

theorem mem_permGroupToSubmonoid_iff {G : Subgroup (Equiv.Perm S)} {f : Function.End S} :
    f ∈ permGroupToSubmonoid G ↔ ∃ g ∈ G, permToEndHom g = f :=
  Iff.rfl

theorem permToEndHom_mem_permGroupToSubmonoid {G : Subgroup (Equiv.Perm S)} {g : Equiv.Perm S}
    (hg : g ∈ G) : permToEndHom g ∈ permGroupToSubmonoid G :=
  ⟨g, hg, rfl⟩

end PermEmbedding

section ImagesAndRanks

variable {S : Type*}

/-- The image `im(f) = {f s : s ∈ S}` of a transformation `f : Function.End S`. -/
def mapImage (f : Function.End S) : Set S :=
  Set.range f

/-- The co-image `cim(f) = S \ im(f)` of a transformation `f : Function.End S`. -/
def mapCoimage (f : Function.End S) : Set S :=
  (Set.range f)ᶜ

/-- The rank `rk(f) = |im(f)|` of a transformation `f : Function.End S`. -/
noncomputable def mapRank (f : Function.End S) : ℕ :=
  (mapImage f).ncard

/-- The co-rank `crk(f) = |cim(f)|` of a transformation `f : Function.End S`. -/
noncomputable def mapCorank (f : Function.End S) : ℕ :=
  (mapCoimage f).ncard

theorem mapRank_eq_ncard_mapImage (f : Function.End S) :
    mapRank f = (mapImage f).ncard := by
  rfl

theorem mapCorank_eq_ncard_mapCoimage (f : Function.End S) :
    mapCorank f = (mapCoimage f).ncard := by
  rfl

@[simp]
theorem mem_mapImage_iff {f : Function.End S} {s : S} : s ∈ mapImage f ↔ ∃ t, f t = s :=
  Iff.rfl

@[simp]
theorem mem_mapCoimage_iff {f : Function.End S} {s : S} : s ∈ mapCoimage f ↔ s ∉ mapImage f :=
  Iff.rfl

theorem mapImage_mul (f g : Function.End S) : mapImage (f * g) = f '' mapImage g := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨g t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

theorem mapImage_one : mapImage (1 : Function.End S) = Set.univ := by
  ext s
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨s, rfl⟩⟩

theorem mapCoimage_one : mapCoimage (1 : Function.End S) = ∅ := by
  ext s
  exact ⟨fun h ↦ h ⟨s, rfl⟩, fun h ↦ False.elim h⟩

theorem mapImage_perm (g : Equiv.Perm S) : mapImage (permToEndHom g) = Set.univ := by
  ext s
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g.symm s, g.apply_symm_apply s⟩⟩

theorem mapCoimage_perm (g : Equiv.Perm S) : mapCoimage (permToEndHom g) = ∅ := by
  ext s
  exact ⟨fun h ↦ h ⟨g.symm s, g.apply_symm_apply s⟩, fun h ↦ False.elim h⟩

theorem mapRank_add_mapCorank [Finite S] (f : Function.End S) :
    mapRank f + mapCorank f = Nat.card S := by
  unfold mapRank mapCorank mapImage mapCoimage
  exact Set.ncard_add_ncard_compl (Set.range f)

theorem mapRank_le_card [Finite S] (f : Function.End S) : mapRank f ≤ Nat.card S := by
  have h := mapRank_add_mapCorank f
  omega

theorem mapCorank_eq_card_sub_mapRank [Finite S] (f : Function.End S) :
    mapCorank f = Nat.card S - mapRank f := by
  have h := mapRank_add_mapCorank f
  omega

theorem mapRank_pos [Finite S] [Nonempty S] (f : Function.End S) : 0 < mapRank f := by
  unfold mapRank mapImage
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨f (Classical.arbitrary S), Set.mem_range_self _⟩

theorem mapRank_mul_le_left [Finite S] (f g : Function.End S) :
    mapRank (f * g) ≤ mapRank f := by
  unfold mapRank
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro s hs
  rcases hs with ⟨t, rfl⟩
  exact ⟨g t, rfl⟩

theorem mapRank_mul_le_right [Finite S] (f g : Function.End S) :
    mapRank (f * g) ≤ mapRank g := by
  unfold mapRank
  rw [mapImage_mul]
  exact Set.ncard_image_le (Set.toFinite _)

theorem mapRank_one : mapRank (1 : Function.End S) = Nat.card S := by
  simp [mapRank, mapImage_one]

theorem mapRank_perm (g : Equiv.Perm S) :
    mapRank (permToEndHom g) = Nat.card S := by
  simp [mapRank, mapImage_perm]

theorem mapCorank_perm (g : Equiv.Perm S) : mapCorank (permToEndHom g) = 0 := by
  simp [mapCorank, mapCoimage_perm]

theorem mapRank_perm_mul (g : Equiv.Perm S) (f : Function.End S) :
    mapRank (permToEndHom g * f) = mapRank f := by
  unfold mapRank
  rw [mapImage_mul]
  exact Set.ncard_image_of_injective (mapImage f) g.injective

theorem mapRank_mul_perm (f : Function.End S) (g : Equiv.Perm S) :
    mapRank (f * permToEndHom g) = mapRank f := by
  unfold mapRank
  have h : mapImage (f * permToEndHom g) = mapImage f := by
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨g t, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨g.symm t, ?_⟩
      change f (g (g.symm t)) = f t
      rw [g.apply_symm_apply]
  rw [h]

theorem bijective_iff_mapCorank_eq_zero [Finite S] (f : Function.End S) :
    Function.Bijective f ↔ mapCorank f = 0 := by
  unfold mapCorank mapCoimage
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.compl_empty_iff]
  let g : S → S := f
  change Function.Bijective g ↔ Set.range g = Set.univ
  rw [Set.range_eq_univ]
  have : Fintype S := Fintype.ofFinite S
  exact (Fintype.bijective_iff_surjective_and_card g).trans (by simp)

theorem exists_perm_iff_mapCorank_eq_zero [Finite S] (f : Function.End S) :
    (∃ g : Equiv.Perm S, permToEndHom g = f) ↔ mapCorank f = 0 := by
  rw [← bijective_iff_mapCorank_eq_zero]
  constructor
  · rintro ⟨g, rfl⟩
    exact g.bijective
  · intro hf
    exact ⟨Equiv.ofBijective f hf, by funext s; rfl⟩

/-- A map is singular if its co-rank is nonzero (equivalently, it is not a permutation). -/
def IsSingular (f : Function.End S) : Prop :=
  0 < mapCorank f

/-- A map is a simple singular if its co-rank equals `1`. -/
def IsSimpleSingular (f : Function.End S) : Prop :=
  mapCorank f = 1

/-- A map is constant if its rank equals `1`. -/
def IsConstantMap (f : Function.End S) : Prop :=
  mapRank f = 1

/-- A map `f` is idempotent if `f * f = f`. -/
def IsIdempotent (f : Function.End S) : Prop :=
  f * f = f

/-- A simple idempotent is an idempotent transformation of co-rank `1`. -/
def IsSimpleIdempotent (f : Function.End S) : Prop :=
  IsIdempotent f ∧ IsSimpleSingular f

theorem isSingular_iff (f : Function.End S) : IsSingular f ↔ 0 < mapCorank f := by rfl

theorem isSimpleSingular_iff (f : Function.End S) : IsSimpleSingular f ↔ mapCorank f = 1 := by rfl

theorem isConstantMap_iff (f : Function.End S) : IsConstantMap f ↔ mapRank f = 1 := by rfl

theorem isIdempotent_iff (f : Function.End S) : IsIdempotent f ↔ f * f = f := by rfl

theorem isSimpleIdempotent_iff (f : Function.End S) :
    IsSimpleIdempotent f ↔ IsIdempotent f ∧ IsSimpleSingular f := by rfl

theorem IsSimpleIdempotent.isIdempotent {f : Function.End S} (hf : IsSimpleIdempotent f) :
    IsIdempotent f := hf.1

theorem IsSimpleIdempotent.isSimpleSingular {f : Function.End S} (hf : IsSimpleIdempotent f) :
    IsSimpleSingular f := hf.2

theorem IsSimpleIdempotent.mul_self {f : Function.End S} (hf : IsSimpleIdempotent f) :
    f * f = f := hf.1

theorem IsSimpleIdempotent.mapCorank_eq_one {f : Function.End S} (hf : IsSimpleIdempotent f) :
    mapCorank f = 1 := hf.2

theorem end_mul_apply (f g : Function.End S) (s : S) : (f * g) s = f (g s) := by rfl

theorem isSingular_iff_not_bijective [Finite S] (f : Function.End S) :
    IsSingular f ↔ ¬ Function.Bijective f := by
  rw [IsSingular, bijective_iff_mapCorank_eq_zero]
  omega

theorem isSingular_iff_not_perm [Finite S] (f : Function.End S) :
    IsSingular f ↔ ¬ ∃ g : Equiv.Perm S, permToEndHom g = f := by
  rw [IsSingular, exists_perm_iff_mapCorank_eq_zero]
  omega

theorem isConstantMap_iff_exists_unique_image (f : Function.End S) :
    IsConstantMap f ↔ ∃ c : S, ∀ s : S, f s = c := by
  unfold IsConstantMap mapRank mapImage
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun s ↦ ?_⟩
    have hs : f s ∈ ({c} : Set S) := hc ▸ Set.mem_range_self s
    exact Set.mem_singleton_iff.1 hs
  · rintro ⟨c, hc⟩
    have : Nonempty S := ⟨c⟩
    refine ⟨c, ?_⟩
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact Set.mem_singleton_iff.2 (hc s)
    · intro hx
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨c, hc c⟩

theorem isIdempotent_apply_of_mem_mapImage {f : Function.End S} (hf : IsIdempotent f)
    {s : S} (hs : s ∈ mapImage f) : f s = s := by
  rcases hs with ⟨t, rfl⟩
  exact congrFun hf t

/-- Every simple idempotent `f` has a unique excluded state `e` and a duplicate state `d ≠ e`
such that `f e = d` and `f s = s` for all `s ≠ e`. -/
theorem isSimpleIdempotent_iff_exists_excluded_duplicate (f : Function.End S) :
    IsSimpleIdempotent f ↔
      ∃ e d : S, e ≠ d ∧ f e = d ∧ ∀ s : S, s ≠ e → f s = s := by
  constructor
  · rintro ⟨hidem, hcrk⟩
    have hco : ∃ e, mapCoimage f = {e} := Set.ncard_eq_one.1 hcrk
    rcases hco with ⟨e, he⟩
    have he_not : e ∉ mapImage f := by
      have : e ∈ mapCoimage f := he ▸ Set.mem_singleton e
      exact this
    have hd_mem : f e ∈ mapImage f := ⟨e, rfl⟩
    have hne : e ≠ f e := fun h ↦ he_not (h ▸ hd_mem)
    refine ⟨e, f e, hne, rfl, fun s hs ↦ ?_⟩
    have hs_im : s ∈ mapImage f := by
      by_contra hnot
      have hco_s : s ∈ mapCoimage f := hnot
      rw [he] at hco_s
      exact hs (Set.mem_singleton_iff.1 hco_s)
    exact isIdempotent_apply_of_mem_mapImage hidem hs_im
  · rintro ⟨e, d, hne, hfe, hfix⟩
    have him : mapImage f = ({e} : Set S)ᶜ := by
      ext s
      constructor
      · rintro ⟨t, rfl⟩ hte
        rw [Set.mem_singleton_iff] at hte
        by_cases ht : t = e
        · subst ht
          exact hne (hte.symm.trans hfe)
        · exact ht ((hfix t ht).symm.trans hte)
      · intro hs
        have hse : s ≠ e := fun h ↦ hs (Set.mem_singleton_iff.2 h)
        exact ⟨s, hfix s hse⟩
    have hco : mapCoimage f = {e} := by
      unfold mapCoimage
      change (mapImage f)ᶜ = {e}
      rw [him, compl_compl]
    constructor
    · funext s
      by_cases hs : s = e
      · rw [hs]
        change f (f e) = f e
        rw [hfe, hfix d hne.symm]
      · change f (f s) = f s
        rw [hfix s hs, hfix s hs]
    · unfold IsSimpleSingular mapCorank
      rw [hco, Set.ncard_singleton]

theorem card_ge_two_of_isSimpleIdempotent [Finite S] {f : Function.End S}
    (hf : IsSimpleIdempotent f) : 2 ≤ Nat.card S := by
  rcases (isSimpleIdempotent_iff_exists_excluded_duplicate f).1 hf with ⟨e, d, hne, _, _⟩
  have hle : ({e, d} : Set S).ncard ≤ (Set.univ : Set S).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_pair hne, Set.ncard_univ] at hle
  exact hle

/-- The unique excluded state `e_f` of a simple idempotent `f`. -/
noncomputable def excludedState {f : Function.End S} (hf : IsSimpleIdempotent f) : S :=
  ((isSimpleIdempotent_iff_exists_excluded_duplicate f).1 hf).choose

/-- The duplicate state `d_f = f e_f` of a simple idempotent `f`. -/
noncomputable def duplicateState {f : Function.End S} (hf : IsSimpleIdempotent f) : S :=
  f (excludedState hf)

theorem excludedState_ne_duplicateState {f : Function.End S}
    (hf : IsSimpleIdempotent f) : excludedState hf ≠ duplicateState hf := by
  have h := ((isSimpleIdempotent_iff_exists_excluded_duplicate f).1 hf).choose_spec
  rcases h with ⟨d, hne, hfe, _⟩
  unfold duplicateState excludedState
  rw [hfe]
  exact hne

theorem apply_excludedState {f : Function.End S} (hf : IsSimpleIdempotent f) :
    f (excludedState hf) = duplicateState hf := by
  rfl

theorem apply_eq_self_of_ne_excludedState {f : Function.End S}
    (hf : IsSimpleIdempotent f) {s : S} (hs : s ≠ excludedState hf) : f s = s := by
  have h := ((isSimpleIdempotent_iff_exists_excluded_duplicate f).1 hf).choose_spec
  rcases h with ⟨_, _, _, hfix⟩
  exact hfix s hs

theorem mapCoimage_simpleIdempotent {f : Function.End S}
    (hf : IsSimpleIdempotent f) : mapCoimage f = {excludedState hf} := by
  ext s
  constructor
  · intro hs
    by_contra hne
    have hse : s ≠ excludedState hf := fun h ↦ hne (Set.mem_singleton_iff.2 h)
    exact hs ⟨s, apply_eq_self_of_ne_excludedState hf hse⟩
  · intro hs
    rw [Set.mem_singleton_iff.1 hs]
    rintro ⟨t, ht⟩
    by_cases hte : t = excludedState hf
    · subst hte
      exact excludedState_ne_duplicateState hf ht.symm
    · exact hte ((apply_eq_self_of_ne_excludedState hf hte).symm.trans ht)

theorem mapImage_simpleIdempotent {f : Function.End S}
    (hf : IsSimpleIdempotent f) : mapImage f = ({excludedState hf} : Set S)ᶜ := by
  have hco := mapCoimage_simpleIdempotent hf
  unfold mapCoimage at hco
  change (mapImage f)ᶜ = {excludedState hf} at hco
  rw [← compl_compl (mapImage f), hco]

end ImagesAndRanks

section RelationsAndInvariance

variable {S : Type*}

/-- A binary relation `ρ : Set (S × S)` is invariant for a transformation monoid `M` if
`(f s, f t) ∈ ρ` whenever `(s, t) ∈ ρ` and `f ∈ M`. -/
def IsRelInvariant (M : Submonoid (Function.End S)) (ρ : Set (S × S)) : Prop :=
  ∀ f ∈ M, ∀ p ∈ ρ, (f p.1, f p.2) ∈ ρ

/-- The complement `(S × S) \ ρ` of a binary relation `ρ`. -/
def relCompl (ρ : Set (S × S)) : Set (S × S) :=
  ρᶜ

/-- The graph of a `Setoid` as a binary relation `Set (S × S)`. -/
def setoidRel (ε : Setoid S) : Set (S × S) :=
  { p | ε.r p.1 p.2 }

/-- The rank `rank(ε) = |S / ε|` of an equivalence relation `ε : Setoid S`. -/
noncomputable def equivRank (ε : Setoid S) : ℕ :=
  Nat.card (Quotient ε)

theorem isRelInvariant_iff {M : Submonoid (Function.End S)} {ρ : Set (S × S)} :
    IsRelInvariant M ρ ↔ ∀ f ∈ M, ∀ p ∈ ρ, (f p.1, f p.2) ∈ ρ :=
  Iff.rfl

theorem mem_relCompl_iff {ρ : Set (S × S)} {p : S × S} :
    p ∈ relCompl ρ ↔ p ∉ ρ :=
  Iff.rfl

theorem mem_setoidRel_iff {ε : Setoid S} {p : S × S} :
    p ∈ setoidRel ε ↔ ε.r p.1 p.2 :=
  Iff.rfl

theorem equivRank_eq_card_quotient (ε : Setoid S) :
    equivRank ε = Nat.card (Quotient ε) := by
  rfl

/-- A subset `T ⊆ S` is a transversal (section) of `S / ε` if it meets every equivalence class
in a unique point. -/
def IsTransversal (ε : Setoid S) (T : Set S) : Prop :=
  ∀ c : Quotient ε, ∃! t : S, t ∈ T ∧ Quotient.mk ε t = c

/-- An equivalence relation `ε` is t-invariant for `M` if every `f ∈ M` maps every transversal
of `S / ε` to a transversal of `S / ε`. -/
def IsTInvariant (M : Submonoid (Function.End S)) (ε : Setoid S) : Prop :=
  ∀ f ∈ M, ∀ T : Set S, IsTransversal ε T → IsTransversal ε (f '' T)

/-- An equivalence relation `ε` is a congruence of `M` if its relation graph is invariant
for `M`. -/
def IsCongruence (M : Submonoid (Function.End S)) (ε : Setoid S) : Prop :=
  IsRelInvariant M (setoidRel ε)

theorem isCongruence_iff {M : Submonoid (Function.End S)} {ε : Setoid S} :
    IsCongruence M ε ↔ ∀ f ∈ M, ∀ s t : S, ε.r s t → ε.r (f s) (f t) := by
  constructor
  · intro h f hf s t hst
    exact h f hf (s, t) hst
  · intro h f hf p hp
    exact h f hf p.1 p.2 hp

theorem isTransversal_ncard_eq {ε : Setoid S} {T : Set S}
    (hT : IsTransversal ε T) : T.ncard = equivRank ε := by
  have hbij : Function.Bijective (fun x : T ↦ Quotient.mk ε x.1) := by
    constructor
    · intro x y hxy
      rcases hT (Quotient.mk ε x.1) with ⟨t, _, huniq⟩
      have hx : x.1 = t := huniq x.1 ⟨x.2, rfl⟩
      have hy : y.1 = t := huniq y.1 ⟨y.2, hxy.symm⟩
      exact Subtype.ext (hx.trans hy.symm)
    · intro c
      rcases hT c with ⟨t, ⟨ht, htc⟩, _⟩
      exact ⟨⟨t, ht⟩, htc⟩
  rw [equivRank, ← Nat.card_coe_set_eq]
  exact Nat.card_eq_of_bijective _ hbij

/-- Any pair of `ε`-inequivalent states extends to a transversal of `S / ε`. -/
theorem exists_transversal_of_not_rel {ε : Setoid S} {s₁ s₂ : S} (hne : ¬ ε.r s₁ s₂) :
    ∃ T : Set S, IsTransversal ε T ∧ s₁ ∈ T ∧ s₂ ∈ T := by
  classical
  let pick : Quotient ε → S := fun c ↦
    if c = Quotient.mk ε s₁ then s₁
    else if c = Quotient.mk ε s₂ then s₂
    else Quotient.out c
  have hq : ∀ c : Quotient ε, Quotient.mk ε (pick c) = c := by
    intro c
    dsimp [pick]
    split_ifs with h₁ h₂
    · exact h₁.symm
    · exact h₂.symm
    · exact Quotient.out_eq c
  have hne_q : Quotient.mk ε s₂ ≠ Quotient.mk ε s₁ := by
    intro h
    exact hne (ε.symm (Quotient.exact h))
  refine ⟨Set.range pick, ?_, ?_, ?_⟩
  · intro c
    refine ⟨pick c, ⟨⟨c, rfl⟩, hq c⟩, ?_⟩
    rintro t ⟨⟨c', rfl⟩, htc⟩
    have hc' : c' = c := (hq c').symm.trans htc
    subst hc'
    rfl
  · exact ⟨Quotient.mk ε s₁, by simp [pick]⟩
  · exact ⟨Quotient.mk ε s₂, by simp [pick, hne_q]⟩

/-- Every equivalence relation admits a transversal. -/
theorem exists_transversal (ε : Setoid S) : ∃ T : Set S, IsTransversal ε T := by
  refine ⟨Set.range (Quotient.out (s := ε)), fun c ↦ ?_⟩
  refine ⟨Quotient.out c, ⟨⟨c, rfl⟩, Quotient.out_eq c⟩, ?_⟩
  rintro t ⟨⟨c', rfl⟩, htc⟩
  have hc' : c' = c := (Quotient.out_eq c').symm.trans htc
  subst hc'
  rfl

/-- **Lemma 2.1** (`paper.md:53`): An equivalence relation `ε` on a finite set `S` is t-invariant
for a transformation monoid `M` if and only if its complement `relCompl (setoidRel ε)` is
invariant for `M`. -/
theorem isTInvariant_iff_compl_invariant [Finite S] (M : Submonoid (Function.End S))
    (ε : Setoid S) :
    IsTInvariant M ε ↔ IsRelInvariant M (relCompl (setoidRel ε)) := by
  constructor
  · intro ht f hf p hp hrel
    rcases exists_transversal_of_not_rel hp with ⟨T, hT, hp1, hp2⟩
    have hfT := ht f hf T hT
    rcases hfT (Quotient.mk ε (f p.1)) with ⟨t, _, huniq⟩
    have h1 : f p.1 = t := huniq (f p.1) ⟨⟨p.1, hp1, rfl⟩, rfl⟩
    have h2 : f p.2 = t :=
      huniq (f p.2) ⟨⟨p.2, hp2, rfl⟩, (Quotient.sound hrel).symm⟩
    have heq : f p.1 = f p.2 := h1.trans h2.symm
    have hcard_T : T.ncard = equivRank ε := isTransversal_ncard_eq hT
    have hcard_fT : (f '' T).ncard = equivRank ε := isTransversal_ncard_eq hfT
    have hinj : Set.InjOn f T :=
      (Set.ncard_image_iff (Set.toFinite T)).1 (hcard_fT.trans hcard_T.symm)
    have hp_eq : p.1 = p.2 := hinj hp1 hp2 heq
    have hmem : p ∈ setoidRel ε := by
      change ε.r p.1 p.2
      rw [hp_eq]
    exact hp hmem
  · intro hinv f hf T hT
    have hq_inj : Function.Injective (fun x : T ↦ Quotient.mk ε (f x.1)) := by
      intro x y hxy
      by_contra hne
      have hne_rel : ¬ ε.r x.1 y.1 := by
        intro hr
        rcases hT (Quotient.mk ε x.1) with ⟨t, _, huniq⟩
        have hx := huniq x.1 ⟨x.2, rfl⟩
        have hy := huniq y.1 ⟨y.2, (Quotient.sound hr).symm⟩
        exact hne (Subtype.ext (hx.trans hy.symm))
      exact hinv f hf (x.1, y.1) hne_rel (Quotient.exact hxy)
    have hcard_eq : Nat.card T = Nat.card (Quotient ε) := by
      rw [Nat.card_coe_set_eq, isTransversal_ncard_eq hT, equivRank]
    have : Finite T := Set.toFinite T
    have : Finite (Quotient ε) := Finite.of_surjective (Quotient.mk ε) Quotient.mk_surjective
    have : Fintype T := Fintype.ofFinite T
    have : Fintype (Quotient ε) := Fintype.ofFinite (Quotient ε)
    have hcard_fintype : Fintype.card T = Fintype.card (Quotient ε) := by
      simpa [Nat.card_eq_fintype_card] using hcard_eq
    have hq_bij : Function.Bijective (fun x : T ↦ Quotient.mk ε (f x.1)) :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hq_inj, hcard_fintype⟩
    intro c
    rcases hq_bij.2 c with ⟨x, hx⟩
    refine ⟨f x.1, ⟨⟨x.1, x.2, rfl⟩, hx⟩, ?_⟩
    rintro t ⟨⟨y, hy, rfl⟩, htc⟩
    have hxy : (⟨y, hy⟩ : T) = x := hq_inj (htc.trans hx.symm)
    exact congrArg (fun z : T ↦ f z.1) hxy

/-- **Corollary 2.2** (`paper.md:59`): Every congruence of a permutation group `G` is
t-invariant. -/
theorem isTInvariant_of_permGroup_congruence [Finite S] (G : Subgroup (Equiv.Perm S))
    (ε : Setoid S) (hcong : IsCongruence (permGroupToSubmonoid G) ε) :
    IsTInvariant (permGroupToSubmonoid G) ε := by
  rw [isTInvariant_iff_compl_invariant]
  intro f hf p hp hrel
  rcases hf with ⟨g, hg, rfl⟩
  have hginv : permToEndHom g⁻¹ ∈ permGroupToSubmonoid G :=
    permToEndHom_mem_permGroupToSubmonoid (G.inv_mem hg)
  have hback := hcong (permToEndHom g⁻¹) hginv (g p.1, g p.2) hrel
  have hp1 : permToEndHom g⁻¹ (g p.1) = p.1 := g.symm_apply_apply p.1
  have hp2 : permToEndHom g⁻¹ (g p.2) = p.2 := g.symm_apply_apply p.2
  rw [hp1, hp2] at hback
  exact hp hback

end RelationsAndInvariance

section MonoidRankAndIdeal

variable {S : Type*}

/-- The rank `rk(M) = min { rk(f) : f ∈ M }` of a transformation monoid `M`. -/
noncomputable def monoidRank (M : Submonoid (Function.End S)) : ℕ :=
  sInf ((fun f : Function.End S ↦ mapRank f) '' (M : Set (Function.End S)))

/-- The minimal-rank ideal `I(M) = { f ∈ M : rk(f) = rk(M) }` of a transformation monoid `M`. -/
def minimalIdeal (M : Submonoid (Function.End S)) : Set (Function.End S) :=
  { f | f ∈ M ∧ mapRank f = monoidRank M }

/-- A transformation monoid `M` is synchronizing if `rk(M) = 1`. -/
def IsSynchronizing (M : Submonoid (Function.End S)) : Prop :=
  monoidRank M = 1

theorem mem_minimalIdeal_iff {M : Submonoid (Function.End S)} {f : Function.End S} :
    f ∈ minimalIdeal M ↔ f ∈ M ∧ mapRank f = monoidRank M :=
  Iff.rfl

theorem isSynchronizing_iff {M : Submonoid (Function.End S)} :
    IsSynchronizing M ↔ monoidRank M = 1 :=
  Iff.rfl

theorem monoidRank_le {M : Submonoid (Function.End S)} {f : Function.End S} (hf : f ∈ M) :
    monoidRank M ≤ mapRank f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem exists_mem_minimalIdeal (M : Submonoid (Function.End S)) :
    ∃ f, f ∈ minimalIdeal M := by
  have hne : ((fun f : Function.End S ↦ mapRank f) '' (M : Set (Function.End S))).Nonempty :=
    ⟨mapRank 1, 1, M.one_mem, rfl⟩
  rcases Nat.sInf_mem hne with ⟨f, hfM, hfrk⟩
  exact ⟨f, hfM, hfrk⟩

theorem monoidRank_pos [Finite S] [Nonempty S] (M : Submonoid (Function.End S)) :
    0 < monoidRank M := by
  rcases exists_mem_minimalIdeal M with ⟨f, _, hfrk⟩
  rw [← hfrk]
  exact mapRank_pos f

theorem monoidRank_le_card (M : Submonoid (Function.End S)) :
    monoidRank M ≤ Nat.card S := by
  have h := monoidRank_le M.one_mem
  rwa [mapRank_one] at h

theorem mul_mem_minimalIdeal_left [Finite S] {M : Submonoid (Function.End S)}
    {f g : Function.End S} (hf : f ∈ M) (hg : g ∈ minimalIdeal M) :
    f * g ∈ minimalIdeal M := by
  refine ⟨M.mul_mem hf hg.1, le_antisymm ?_ (monoidRank_le (M.mul_mem hf hg.1))⟩
  calc
    mapRank (f * g) ≤ mapRank g := mapRank_mul_le_right f g
    _ = monoidRank M := hg.2

theorem mul_mem_minimalIdeal_right [Finite S] {M : Submonoid (Function.End S)}
    {f g : Function.End S} (hf : f ∈ minimalIdeal M) (hg : g ∈ M) :
    f * g ∈ minimalIdeal M := by
  refine ⟨M.mul_mem hf.1 hg, le_antisymm ?_ (monoidRank_le (M.mul_mem hf.1 hg))⟩
  calc
    mapRank (f * g) ≤ mapRank f := mapRank_mul_le_left f g
    _ = monoidRank M := hf.2

theorem isSynchronizing_iff_exists_constant [Finite S] [Nonempty S]
    (M : Submonoid (Function.End S)) :
    IsSynchronizing M ↔ ∃ f ∈ M, IsConstantMap f := by
  constructor
  · intro hsync
    rcases exists_mem_minimalIdeal M with ⟨f, hfM, hfrk⟩
    exact ⟨f, hfM, hfrk.trans hsync⟩
  · rintro ⟨f, hfM, hfc⟩
    have hle : monoidRank M ≤ 1 := hfc ▸ monoidRank_le hfM
    have hpos : 0 < monoidRank M := monoidRank_pos M
    unfold IsSynchronizing
    omega

/-- **Lemma 2.3** (`paper.md:63`): If an equivalence relation `ε` is t-invariant for a
transformation monoid `M`, then `equivRank ε ≤ monoidRank M`. -/
theorem equivRank_le_monoidRank [Finite S] (M : Submonoid (Function.End S)) (ε : Setoid S)
    (ht : IsTInvariant M ε) : equivRank ε ≤ monoidRank M := by
  rcases exists_mem_minimalIdeal M with ⟨f, hfM, hfrk⟩
  rcases exists_transversal ε with ⟨T, hT⟩
  have hfT := ht f hfM T hT
  have hsub : f '' T ⊆ mapImage f := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  calc
    equivRank ε = (f '' T).ncard := (isTransversal_ncard_eq hfT).symm
    _ ≤ (mapImage f).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = mapRank f := rfl
    _ = monoidRank M := hfrk

end MonoidRankAndIdeal

section SubmonoidAndQuotient

variable {S : Type*}

/-- A subset `T ⊆ S` is invariant for `M` if `f '' T ⊆ T` for every `f ∈ M`. -/
def IsSubsetInvariant (M : Submonoid (Function.End S)) (T : Set S) : Prop :=
  ∀ f ∈ M, ∀ t ∈ T, f t ∈ T

/-- Restriction homomorphism `M →* Function.End T` for an `M`-invariant subset `T ⊆ S`
(Eqs. (3)–(4), `paper.md:67-80`). -/
def restrictHom (M : Submonoid (Function.End S)) (T : Set S) (hT : IsSubsetInvariant M T) :
    M →* Function.End T where
  toFun f := fun t ↦ ⟨f.1 t.1, hT f.1 f.2 t.1 t.2⟩
  map_one' := by funext t; rfl
  map_mul' f g := by funext t; rfl

@[simp]
theorem restrictHom_apply {M : Submonoid (Function.End S)} {T : Set S}
    (hT : IsSubsetInvariant M T) (f : M) (t : T) :
    (restrictHom M T hT f t).1 = f.1 t.1 := by
  rfl

/-- The transformation submonoid `M|_T` obtained by restricting `M` to an invariant subset `T`. -/
def restrictSubmonoid (M : Submonoid (Function.End S)) (T : Set S)
    (hT : IsSubsetInvariant M T) : Submonoid (Function.End T) :=
  MonoidHom.mrange (restrictHom M T hT)

/-- Factor homomorphism `M →* Function.End (Quotient ε)` induced by a congruence `ε` of `M`
(Eq. (5), `paper.md:82-92`). -/
def quotientHom (M : Submonoid (Function.End S)) (ε : Setoid S) (hε : IsCongruence M ε) :
    M →* Function.End (Quotient ε) where
  toFun f := Quotient.lift (fun s ↦ Quotient.mk ε (f.1 s))
    (fun _ _ h ↦ Quotient.sound (isCongruence_iff.1 hε f.1 f.2 _ _ h))
  map_one' := by
    funext c
    exact Quotient.inductionOn c (fun _ ↦ rfl)
  map_mul' f g := by
    funext c
    exact Quotient.inductionOn c (fun _ ↦ rfl)

@[simp]
theorem quotientHom_apply {M : Submonoid (Function.End S)} {ε : Setoid S}
    (hε : IsCongruence M ε) (f : M) (s : S) :
    quotientHom M ε hε f (Quotient.mk ε s) = Quotient.mk ε (f.1 s) := by
  rfl

/-- The transformation factor monoid `M|_ε` of `M` by a congruence `ε`. -/
def quotientSubmonoid (M : Submonoid (Function.End S)) (ε : Setoid S)
    (hε : IsCongruence M ε) : Submonoid (Function.End (Quotient ε)) :=
  MonoidHom.mrange (quotientHom M ε hε)

end SubmonoidAndQuotient

end Papers.arxiv_2501_19166
