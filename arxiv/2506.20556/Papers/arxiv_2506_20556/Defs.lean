module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Flags of Finite Sets, Opposition Graphs, and Candidate Weights

Foundational carriers, opposition graphs, and candidate set weights for the Erdős–Ko–Rado problem
on flags of finite sets (Philipp Heering, arXiv:2506.20556v1):

1. **Subset opposition** (`AreOppositeSets`): two finite subsets `X, Y` of a ground type `V`
   are opposite if `Disjoint X Y` or `(X : Set V) ∪ (Y : Set V) = Set.univ`, together with
   cardinality-regime simplifications, intersection-size characterizations of non-opposition,
   equivalence invariance, and complement duality.
2. **General flags of type `T` and their opposition graph** (`SetFlag`,
   `setFlagGraph`): chains of finite subsets whose member cardinalities realize
   `T : Finset ℕ`, functorial equivalences, and singleton-type graph isomorphisms with Kneser
   graphs (`setFlagGraphSingletonIsoKneser`,
   `setFlagGraphSingletonIsoComplKneser`).
3. **2-flags and their opposition graph** (`TwoFlag`, `twoFlagGraph`): nested
   subset pairs `(A, B)` with `A.card = a`, `B.card = b`, and `A ⊆ B`, exact cardinality
   `(Fintype.card V).choose b * b.choose a`, equivalence with `SetFlag V {a, b}` when `a < b`, and
   the complement graph isomorphism `twoFlagGraph V a b ≃g twoFlagGraph V (n - b) (n - a)`.
4. **Opposition and non-opposition criteria for 2-flags**: under `a + b < Fintype.card V` and
   `Fintype.card V < 2 * b`, simplified adjacency (`twoFlagGraph_adj_iff_of_standing`)
   and intersection-cardinality criteria (`SimpleGraph.not_twoFlagGraph_adj_iff_card_inter`) with
   monotonicity consequences.
5. **Upper and lower candidate weights** (`TwoFlag.upperWeight`,
   `TwoFlag.lowerWeight`): fiber cardinalities of a 2-flag family over a fixed `b`-subset or
   `a`-subset, explicit fiber equivalences with `powersetCard`, binomial upper bounds, and fiber
   partition sums.

## Main declarations

- **Subset opposition**: `AreOppositeSets`, `areOppositeSets_comm`,
  `areOppositeSets_iff_disjoint_or_union_eq_univ`,
  `areOppositeSets_iff_disjoint_of_card_add_lt`,
  `areOppositeSets_iff_disjoint_of_card_eq_of_two_mul_le`,
  `areOppositeSets_iff_union_eq_univ_of_lt_card_add`,
  `not_areOppositeSets_iff_lt_card_inter`,
  `not_areOppositeSets_of_card_inter_le`, `areOppositeSets_map_equiv`,
  `areOppositeSets_compl`.
- **General flags & opposition graph**: `SetFlag`, `SetFlag.map`,
  `SetFlag.mapEquiv`, `SetFlag.Opposite`, `setFlagGraph`,
  `setFlagGraphIso`, `setFlagGraphSingletonIsoKneser`,
  `setFlagGraphSingletonIsoComplKneser`.
- **2-flags & opposition graph**: `TwoFlag`, `TwoFlag.card_eq`,
  `TwoFlag.natCard_eq`, `TwoFlag.mapEquiv`, `TwoFlag.complEquiv`,
  `TwoFlag.toSetFlag`, `SetFlag.twoEquiv`, `TwoFlag.Opposite`,
  `twoFlagGraph`, `setFlagGraphTwoIso`,
  `indepNum_setFlagGraph_pair`, `twoFlagGraphIso`,
  `twoFlagGraphComplIso`, `indepNum_twoFlagGraph_compl`.
- **Standing-regime opposition & intersection**: `TwoFlag.opposite_iff_of_standing`,
  `twoFlagGraph_adj_iff_of_standing`, `TwoFlag.not_opposite_iff_card_inter`,
  `SimpleGraph.not_twoFlagGraph_adj_iff_card_inter`,
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_upper_le`,
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_lower_upper_le`,
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_upper_lower_le`.
- **Candidate weights**: `TwoFlag.upperWeight`, `TwoFlag.lowerWeight`,
  `TwoFlag.upperFiberEquiv`, `TwoFlag.lowerFiberEquiv`,
  `TwoFlag.upperWeight_univ`, `TwoFlag.lowerWeight_univ`,
  `TwoFlag.upperWeight_le_choose`, `TwoFlag.lowerWeight_le_choose`,
  `TwoFlag.sum_upperWeight_image_eq_card`, `TwoFlag.sum_lowerWeight_image_eq_card`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 1, lines 126–137: `AreOppositeSets`, `SetFlag`,
  `setFlagGraph`, `setFlagGraphSingletonIsoKneser`,
  `setFlagGraphSingletonIsoComplKneser`, `TwoFlag`,
  `twoFlagGraph`, `setFlagGraphTwoIso`,
  `twoFlagGraphComplIso`.
- Section 2, `\label{L: opposition}` (Lemma 2.1, lines 178–190):
  `TwoFlag.opposite_iff_of_standing` and `twoFlagGraph_adj_iff_of_standing`.
- Section 2, `\label{R: intersection}` (Remark 2.2, lines 195–199):
  `TwoFlag.not_opposite_iff_card_inter`,
  `SimpleGraph.not_twoFlagGraph_adj_iff_card_inter`,
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_upper_le`,
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_lower_upper_le`, and
  `SimpleGraph.not_twoFlagGraph_adj_of_card_inter_upper_lower_le`.
- Section 2.1, Definitions 2.3 and 2.6 (lines 203–208, 249–253):
  `TwoFlag.upperWeight`, `TwoFlag.lowerWeight`,
  `TwoFlag.upperWeight_le_choose`, `TwoFlag.lowerWeight_le_choose`, and fiber
  cardinality identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

open Finset Function

/-! ### 1. Subset Opposition -/

section SubsetOpposition

variable {V W : Type*}

/-- Two finite subsets `X` and `Y` of `V` are opposite if they are disjoint or their union covers
all of `V`. -/
def AreOppositeSets (V : Type*) (X Y : Finset V) : Prop :=
  Disjoint X Y ∨ (X : Set V) ∪ (Y : Set V) = Set.univ

/-- Definitional unfolding of `AreOppositeSets`. -/
theorem areOppositeSets_def (V : Type*) (X Y : Finset V) :
    AreOppositeSets V X Y ↔ Disjoint X Y ∨ (X : Set V) ∪ (Y : Set V) = Set.univ := Iff.rfl

/-- Subset opposition is symmetric. -/
theorem AreOppositeSets.symm {X Y : Finset V} (h : AreOppositeSets V X Y) :
    AreOppositeSets V Y X :=
  h.elim (fun hd ↦ Or.inl hd.symm) (fun hu ↦ Or.inr (by rwa [Set.union_comm]))

/-- Symmetry equivalence for `AreOppositeSets`. -/
@[grind =] theorem areOppositeSets_comm (X Y : Finset V) :
    AreOppositeSets V X Y ↔ AreOppositeSets V Y X :=
  ⟨AreOppositeSets.symm, AreOppositeSets.symm⟩

@[simp, grind =] theorem areOppositeSets_iff_disjoint_or_union_eq_univ [Fintype V] [DecidableEq V]
    (X Y : Finset V) : AreOppositeSets V X Y ↔ Disjoint X Y ∨ X ∪ Y = Finset.univ := by
  rw [areOppositeSets_def, ← Finset.coe_union, ← Finset.coe_univ, Finset.coe_inj]

/-- Subset opposition on a finite type with decidable equality is decidable. -/
instance instDecidableAreOppositeSets [Fintype V] [DecidableEq V] (X Y : Finset V) :
    Decidable (AreOppositeSets V X Y) :=
  decidable_of_iff' (Disjoint X Y ∨ X ∪ Y = Finset.univ)
    (areOppositeSets_iff_disjoint_or_union_eq_univ X Y)

/-- When `X.card + Y.card ≤ Fintype.card V`, subset opposition reduces to disjointness. -/
theorem areOppositeSets_iff_disjoint_of_card_add_le [Fintype V] {X Y : Finset V}
    (h : X.card + Y.card ≤ Fintype.card V) : AreOppositeSets V X Y ↔ Disjoint X Y := by
  classical
  rw [areOppositeSets_iff_disjoint_or_union_eq_univ]
  refine ⟨fun hor ↦ hor.elim id fun huniv ↦ ?_, Or.inl⟩
  have hcard := Finset.card_union_add_card_inter X Y
  rw [huniv, Finset.card_univ] at hcard
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

/-- When `X.card + Y.card < Fintype.card V`, subset opposition is equivalent to disjointness. -/
theorem areOppositeSets_iff_disjoint_of_card_add_lt [Fintype V] {X Y : Finset V}
    (h : X.card + Y.card < Fintype.card V) : AreOppositeSets V X Y ↔ Disjoint X Y :=
  areOppositeSets_iff_disjoint_of_card_add_le h.le

/-- For equicardinal subsets satisfying `2 * X.card ≤ Fintype.card V`, subset opposition is
equivalent to disjointness. -/
theorem areOppositeSets_iff_disjoint_of_card_eq_of_two_mul_le [Fintype V] {X Y : Finset V}
    (hcard : X.card = Y.card) (h : 2 * X.card ≤ Fintype.card V) :
    AreOppositeSets V X Y ↔ Disjoint X Y :=
  areOppositeSets_iff_disjoint_of_card_add_le (by omega)

/-- When `Fintype.card V ≤ X.card + Y.card`, subset opposition reduces to `X ∪ Y = Finset.univ`. -/
theorem areOppositeSets_iff_union_eq_univ_of_le_card_add [Fintype V] [DecidableEq V]
    {X Y : Finset V} (h : Fintype.card V ≤ X.card + Y.card) :
    AreOppositeSets V X Y ↔ X ∪ Y = Finset.univ := by
  rw [areOppositeSets_iff_disjoint_or_union_eq_univ]
  refine ⟨fun hor ↦ hor.elim (fun hdisj ↦ ?_) id, Or.inr⟩
  have hu : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
  have hle : (X ∪ Y).card ≤ Fintype.card V := (X ∪ Y).card_le_univ
  exact Finset.eq_univ_of_card (X ∪ Y) (by omega)

/-- When `Fintype.card V < X.card + Y.card`, subset opposition is equivalent to
`X ∪ Y = Finset.univ`. -/
theorem areOppositeSets_iff_union_eq_univ_of_lt_card_add [Fintype V] [DecidableEq V]
    {X Y : Finset V} (h : Fintype.card V < X.card + Y.card) :
    AreOppositeSets V X Y ↔ X ∪ Y = Finset.univ :=
  areOppositeSets_iff_union_eq_univ_of_le_card_add h.le

/-- When `Fintype.card V < X.card + Y.card`, `X` and `Y` are non-opposite if and only if
`X.card + Y.card - Fintype.card V < (X ∩ Y).card`. -/
theorem not_areOppositeSets_iff_lt_card_inter [Fintype V] [DecidableEq V] {X Y : Finset V}
    (h : Fintype.card V < X.card + Y.card) :
    ¬ AreOppositeSets V X Y ↔ X.card + Y.card - Fintype.card V < (X ∩ Y).card := by
  rw [areOppositeSets_iff_union_eq_univ_of_lt_card_add h, ← Finset.card_eq_iff_eq_univ]
  have hcard := Finset.card_union_add_card_inter X Y
  have hle : (X ∪ Y).card ≤ Fintype.card V := (X ∪ Y).card_le_univ
  omega

/-- Non-opposition of subsets on a finite type is preserved whenever cardinalities stay fixed and
the intersection size does not decrease. -/
theorem not_areOppositeSets_of_card_inter_le [Finite V] [DecidableEq V] {X Y X' Y' : Finset V}
    (hX : X'.card = X.card) (hY : Y'.card = Y.card) (hnopp : ¬ AreOppositeSets V X Y)
    (hle : (X ∩ Y).card ≤ (X' ∩ Y').card) : ¬ AreOppositeSets V X' Y' := by
  have := Fintype.ofFinite V
  rcases le_or_gt (X.card + Y.card) (Fintype.card V) with hsum | hsum
  · rw [areOppositeSets_iff_disjoint_of_card_add_le hsum, Finset.disjoint_iff_inter_eq_empty,
      ← Finset.card_eq_zero] at hnopp
    rw [areOppositeSets_iff_disjoint_of_card_add_le (by omega), Finset.disjoint_iff_inter_eq_empty,
      ← Finset.card_eq_zero]
    omega
  · rw [not_areOppositeSets_iff_lt_card_inter hsum] at hnopp
    rw [not_areOppositeSets_iff_lt_card_inter (by omega)]
    omega

/-- An opposite pair of subsets on a finite type has strictly smaller intersection than any
non-opposite pair of the same respective cardinalities. -/
theorem card_inter_lt_of_areOppositeSets_of_not_areOppositeSets [Finite V] [DecidableEq V]
    {X Y X' Y' : Finset V} (hX : X'.card = X.card) (hY : Y'.card = Y.card)
    (hopp : AreOppositeSets V X' Y') (hnopp : ¬ AreOppositeSets V X Y) :
    (X' ∩ Y').card < (X ∩ Y).card :=
  lt_of_not_ge fun hge ↦ not_areOppositeSets_of_card_inter_le hX hY hnopp hge hopp

/-- Subset opposition is invariant under an equivalence of the ground type. -/
theorem areOppositeSets_map_equiv (e : V ≃ W) (X Y : Finset V) :
    AreOppositeSets W (X.map e.toEmbedding) (Y.map e.toEmbedding) ↔ AreOppositeSets V X Y := by
  rw [areOppositeSets_def, areOppositeSets_def, Finset.disjoint_map]
  refine or_congr Iff.rfl ?_
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, ← Set.image_union]
  exact ⟨fun h ↦ Set.eq_univ_of_forall fun v ↦ by
      have hv : e v ∈ e '' ((X : Set V) ∪ (Y : Set V)) := h ▸ Set.mem_univ (e v)
      simpa using Set.mem_image_equiv.mp hv,
    fun h ↦ by rw [h]; exact Set.image_univ_of_surjective e.surjective⟩

/-- Complement symmetry of subset opposition on a finite type: `Xᶜ` and `Yᶜ` are opposite if and
only if `X` and `Y` are opposite. -/
theorem areOppositeSets_compl [Fintype V] [DecidableEq V] (X Y : Finset V) :
    AreOppositeSets V Xᶜ Yᶜ ↔ AreOppositeSets V X Y := by
  rw [areOppositeSets_iff_disjoint_or_union_eq_univ, areOppositeSets_iff_disjoint_or_union_eq_univ]
  have h1 : Disjoint Xᶜ Yᶜ ↔ X ∪ Y = Finset.univ := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.compl_union, Finset.compl_eq_empty_iff]
  have h2 : Xᶜ ∪ Yᶜ = Finset.univ ↔ Disjoint X Y := by
    rw [← Finset.compl_inter, Finset.compl_eq_univ_iff, ← Finset.disjoint_iff_inter_eq_empty]
  rw [h1, h2, Or.comm]

end SubsetOpposition

/-! ### 2. General Flags of Type `T` -/

/-- A flag of finite subsets of `V` of type `T : Finset ℕ`: a finite chain of subsets under
inclusion whose member cardinalities are precisely the elements of `T`. -/
@[ext]
structure SetFlag (V : Type*) (T : Finset ℕ) where
  /-- The finite collection of subsets forming the flag. -/
  members : Finset (Finset V)
  /-- Any two distinct members of the flag are comparable under subset inclusion. -/
  isChain : IsChain (· ⊆ ·) (members : Set (Finset V))
  /-- A natural number `k` occurs as the cardinality of a member if and only if `k ∈ T`. -/
  card_mem_iff : ∀ k, (∃ X ∈ members, X.card = k) ↔ k ∈ T

namespace SetFlag

section GeneralFlags

variable {V W : Type*} {T : Finset ℕ}

/-- Any two members of a flag are comparable under subset inclusion. -/
theorem subset_or_subset_of_mem {f : SetFlag V T} {X Y : Finset V}
    (hX : X ∈ f.members) (hY : Y ∈ f.members) : X ⊆ Y ∨ Y ⊆ X := by
  by_cases hXY : X = Y
  · exact Or.inl hXY.subset
  · exact f.isChain hX hY hXY
/-- At most one member of a flag has a given cardinality. -/
theorem eq_of_mem_of_card_eq {f : SetFlag V T} {X Y : Finset V}
    (hX : X ∈ f.members) (hY : Y ∈ f.members) (hcard : X.card = Y.card) : X = Y := by
  classical
  exact (f.subset_or_subset_of_mem hX hY).elim
    (fun h ↦ Finset.eq_of_subset_of_card_le h hcard.symm.le)
    (fun h ↦ (Finset.eq_of_subset_of_card_le h hcard.le).symm)
/-- Every member of a flag of type `T` has cardinality in `T`. -/
theorem card_mem_of_mem {f : SetFlag V T} {X : Finset V} (hX : X ∈ f.members) : X.card ∈ T :=
  (f.card_mem_iff X.card).mp ⟨X, hX, rfl⟩
/-- Ordering of flag members matches ordering of their cardinalities. -/
theorem subset_of_mem_of_card_le {f : SetFlag V T} {X Y : Finset V}
    (hX : X ∈ f.members) (hY : Y ∈ f.members) (hle : X.card ≤ Y.card) : X ⊆ Y := by
  classical
  exact (f.subset_or_subset_of_mem hX hY).elim id
    fun h ↦ (Finset.eq_of_subset_of_card_le h hle).symm.subset

/-- The image of `Finset.card` on the members of `f : SetFlag V T` equals `T`. -/
@[simp, grind =] theorem image_card_members (f : SetFlag V T) :
    f.members.image Finset.card = T := by ext k; simp [f.card_mem_iff]
/-- A flag of type `T` has exactly `T.card` member subsets. -/
@[simp, grind =] theorem card_members (f : SetFlag V T) : f.members.card = T.card :=
  calc f.members.card
    _ = (f.members.image Finset.card).card :=
      (Finset.card_image_of_injOn fun _ hX _ hY h ↦ f.eq_of_mem_of_card_eq hX hY h).symm
    _ = T.card := congrArg Finset.card f.image_card_members

/-- Decidable equality for `SetFlag V T` when `V` has decidable equality. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (SetFlag V T) :=
  fun f₁ f₂ ↦ decidable_of_iff (f₁.members = f₂.members) SetFlag.ext_iff.symm
/-- On a finite ground type `V`, the type `SetFlag V T` of flags of type `T` is finite. -/
instance instFinite [Finite V] : Finite (SetFlag V T) := by
  classical have := Fintype.ofFinite V
  exact Finite.of_injective SetFlag.members fun _ _ ↦ SetFlag.ext
/-- Computable `Fintype` structure on `SetFlag V T` when `V` is a finite type with decidable
equality. -/
instance instFintype [Fintype V] [DecidableEq V] : Fintype (SetFlag V T) :=
  Fintype.ofEquiv
    {m : Finset (Finset V) // (∀ X ∈ m, ∀ Y ∈ m, X ⊆ Y ∨ Y ⊆ X) ∧ m.image Finset.card = T}
    { toFun := fun m ↦
        { members := m.1
          isChain := fun _ hX _ hY _ ↦ m.2.1 _ hX _ hY
          card_mem_iff := fun k ↦ by
            rw [← Finset.mem_image]; exact Eq.to_iff (congrArg (k ∈ ·) m.2.2) }
      invFun := fun f ↦
        ⟨f.members, ⟨fun _ hX _ hY ↦ f.subset_or_subset_of_mem hX hY, f.image_card_members⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Functorial pushforward of a flag of type `T` along an embedding `e : V ↪ W`. -/
def map (e : V ↪ W) (T : Finset ℕ) (f : SetFlag V T) : SetFlag W T where
  members := f.members.map ⟨Finset.map e, Finset.map_injective e⟩
  isChain := by
    intro X' hX' Y' hY' _
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      at hX' hY'
    obtain ⟨X, hX, rfl⟩ := hX'; obtain ⟨Y, hY, rfl⟩ := hY'
    exact (f.subset_or_subset_of_mem hX hY).imp
      (fun h ↦ Finset.map_subset_map.mpr h) (fun h ↦ Finset.map_subset_map.mpr h)
  card_mem_iff k := by
    rw [← f.card_mem_iff k]
    exact ⟨fun ⟨X', hX', hcard⟩ ↦ by
        obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hX'
        exact ⟨X, hX, by simpa using hcard⟩,
      fun ⟨X, hX, hcard⟩ ↦ ⟨X.map e, Finset.mem_map_of_mem _ hX, by simpa using hcard⟩⟩
@[simp, grind =] theorem map_members (e : V ↪ W) (T : Finset ℕ) (f : SetFlag V T) :
    (f.map e T).members = f.members.map ⟨Finset.map e, Finset.map_injective e⟩ := rfl

/-- Canonical equivalence `SetFlag V T ≃ SetFlag W T` induced by an equivalence `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (T : Finset ℕ) : SetFlag V T ≃ SetFlag W T where
  toFun := map e.toEmbedding T
  invFun := map e.symm.toEmbedding T
  left_inv f := SetFlag.ext <| Finset.ext fun X ↦ by
    simp only [map_members, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hX ↦ ⟨X.map e.toEmbedding, ⟨X, hX, rfl⟩, by ext a; simp⟩⟩
    rintro ⟨_, ⟨Y, hY, rfl⟩, hYX⟩
    have heq : Y = X := by ext a; simpa using Finset.ext_iff.mp hYX a
    exact heq ▸ hY
  right_inv f := SetFlag.ext <| Finset.ext fun Y ↦ by
    simp only [map_members, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hY ↦ ⟨Y.map e.symm.toEmbedding, ⟨Y, hY, rfl⟩, by ext b; simp⟩⟩
    rintro ⟨_, ⟨X, hX, rfl⟩, hXY⟩
    have heq : X = Y := by ext b; simpa using Finset.ext_iff.mp hXY b
    exact heq ▸ hX
/-- Definitional characterization of `SetFlag.mapEquiv` via `SetFlag.map`. -/
theorem mapEquiv_def (e : V ≃ W) (T : Finset ℕ) (f : SetFlag V T) :
    mapEquiv e T f = f.map e.toEmbedding T := rfl
@[simp, grind =] theorem mapEquiv_apply_members (e : V ≃ W) (T : Finset ℕ) (f : SetFlag V T) :
    (mapEquiv e T f).members =
      f.members.map ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩ := rfl
@[simp, grind =] theorem mapEquiv_symm_apply (e : V ≃ W) (T : Finset ℕ) (f : SetFlag W T) :
    (mapEquiv e T).symm f = mapEquiv e.symm T f := rfl

/-- Two flags of type `T` on `V` are opposite if every member of the first flag is opposite to
every member of the second flag. -/
def Opposite (f₁ f₂ : SetFlag V T) : Prop :=
  ∀ ⦃X₁⦄, X₁ ∈ f₁.members → ∀ ⦃X₂⦄, X₂ ∈ f₂.members → AreOppositeSets V X₁ X₂
/-- Definitional unfolding of `SetFlag.Opposite`. -/
theorem opposite_def (f₁ f₂ : SetFlag V T) :
    f₁.Opposite f₂ ↔
      ∀ ⦃X₁⦄, X₁ ∈ f₁.members → ∀ ⦃X₂⦄, X₂ ∈ f₂.members → AreOppositeSets V X₁ X₂ := Iff.rfl
/-- Flag opposition is symmetric. -/
theorem Opposite.symm {f₁ f₂ : SetFlag V T} (h : f₁.Opposite f₂) : f₂.Opposite f₁ :=
  fun _ hX₂ _ hX₁ ↦ (h hX₁ hX₂).symm
/-- Symmetry equivalence for `SetFlag.Opposite`. -/
@[grind =] theorem opposite_comm (f₁ f₂ : SetFlag V T) : f₁.Opposite f₂ ↔ f₂.Opposite f₁ :=
  ⟨Opposite.symm, Opposite.symm⟩
/-- Decidable relation instance for `SetFlag.Opposite` on finite types with decidable equality. -/
instance instDecidableRelOpposite [Fintype V] [DecidableEq V] :
    DecidableRel (Opposite (V := V) (T := T)) :=
  fun f₁ f₂ ↦ decidable_of_iff'
    (∀ X₁ ∈ f₁.members, ∀ X₂ ∈ f₂.members, AreOppositeSets V X₁ X₂) Iff.rfl

@[simp, grind =] theorem mapEquiv_opposite_iff (e : V ≃ W) (f₁ f₂ : SetFlag V T) :
    (mapEquiv e T f₁).Opposite (mapEquiv e T f₂) ↔ f₁.Opposite f₂ := by
  simp only [opposite_def, mapEquiv_apply_members, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h X₁ hX₁ X₂ hX₂
    exact (areOppositeSets_map_equiv e X₁ X₂).mp (@h _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩)
  · rintro h _ ⟨X₁, hX₁, rfl⟩ _ ⟨X₂, hX₂, rfl⟩
    exact (areOppositeSets_map_equiv e X₁ X₂).mpr (h hX₁ hX₂)

/-- No flag of type `T` is opposite to itself when `T` contains a nontrivial proper cardinality
`0 < k < Nat.card V`. -/
theorem not_opposite_self (hT : ∃ k ∈ T, 0 < k ∧ k < Nat.card V) (f : SetFlag V T) :
    ¬ f.Opposite f := by
  intro hopp
  obtain ⟨k, hkT, hk0, hkV⟩ := hT
  obtain ⟨X, hX, hcard⟩ := (f.card_mem_iff k).mpr hkT
  rcases hopp hX hX with hdisj | huniv
  · rw [Disjoint.eq_bot_of_self hdisj] at hcard; simp at hcard; omega
  · rw [Set.union_self] at huniv
    have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have hncard : Nat.card (X : Set V) = Nat.card V := by rw [huniv, Nat.card_univ]
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard] at hncard
    omega

/-- Canonical equivalence between singleton-type flags `SetFlag V {r}` and `r`-element subsets
`{s : Finset V // s.card = r}` (requiring no `[DecidableEq V]`). -/
noncomputable def singletonEquiv (V : Type*) (r : ℕ) :
    SetFlag V {r} ≃ {s : Finset V // s.card = r} where
  toFun f :=
    let h1 : f.members.card = 1 := by rw [f.card_members, Finset.card_singleton]
    let s := (Finset.card_eq_one.mp h1).choose
    have hs : f.members = {s} := (Finset.card_eq_one.mp h1).choose_spec
    ⟨s, Finset.mem_singleton.mp (f.card_mem_of_mem (hs ▸ Finset.mem_singleton_self s))⟩
  invFun s :=
    { members := {s.1}
      isChain := Set.Subsingleton.isChain (by simp [Set.subsingleton_singleton])
      card_mem_iff := fun k ↦ by simp [s.2, eq_comm] }
  left_inv f :=
    SetFlag.ext (Finset.card_eq_one.mp
      (by rw [f.card_members, Finset.card_singleton])).choose_spec.symm
  right_inv s :=
    Subtype.ext (Finset.singleton_injective
      (Finset.card_eq_one.mp (Finset.card_singleton s.1)).choose_spec.symm)
@[simp, grind =] theorem singletonEquiv_symm_apply_members (r : ℕ)
    (s : {s : Finset V // s.card = r}) : ((singletonEquiv V r).symm s).members = {s.1} := rfl
@[simp, grind =] theorem singletonEquiv_apply_singleton (r : ℕ) (f : SetFlag V {r}) :
    f.members = {(singletonEquiv V r f).1} :=
  (Finset.card_eq_one.mp (by rw [f.card_members, Finset.card_singleton])).choose_spec
@[simp, grind =] theorem singletonEquiv_opposite_iff (r : ℕ) (f₁ f₂ : SetFlag V {r}) :
    AreOppositeSets V (singletonEquiv V r f₁).1 (singletonEquiv V r f₂).1 ↔ f₁.Opposite f₂ := by
  rw [opposite_def, singletonEquiv_apply_singleton r f₁, singletonEquiv_apply_singleton r f₂]; simp

end GeneralFlags

end SetFlag

/-! ### 3. General Flag Opposition Graph and Kneser Isomorphisms -/

section SetFlagGraph

variable {V W : Type*}

/-- The opposition graph `Γ(V, T)` on flags of type `T`: two distinct flags are adjacent if and
only if they are opposite. -/
def setFlagGraph (V : Type*) (T : Finset ℕ) : SimpleGraph (SetFlag V T) where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ f₁.Opposite f₂
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `setFlagGraph` adjacency. -/
theorem setFlagGraph_def (V : Type*) (T : Finset ℕ) :
    (setFlagGraph V T).Adj = fun f₁ f₂ ↦ f₁ ≠ f₂ ∧ f₁.Opposite f₂ := rfl
@[simp, grind =] theorem setFlagGraph_adj {T : Finset ℕ} (f₁ f₂ : SetFlag V T) :
    (setFlagGraph V T).Adj f₁ f₂ ↔ f₁ ≠ f₂ ∧ f₁.Opposite f₂ := Iff.rfl
/-- Decidable adjacency for `setFlagGraph` when `[Fintype V] [DecidableEq V]`. -/
instance instDecidableRelSetFlagGraphAdj [Fintype V] [DecidableEq V] (T : Finset ℕ) :
    DecidableRel (setFlagGraph V T).Adj :=
  fun f₁ f₂ ↦ inferInstanceAs (Decidable (f₁ ≠ f₂ ∧ f₁.Opposite f₂))

/-- When `T` contains a nontrivial proper cardinality `0 < k < Nat.card V`, adjacency in
`setFlagGraph V T` is equivalent to flag opposition. -/
theorem setFlagGraph_adj_iff_opposite {T : Finset ℕ}
    (hT : ∃ k ∈ T, 0 < k ∧ k < Nat.card V) (f₁ f₂ : SetFlag V T) :
    (setFlagGraph V T).Adj f₁ f₂ ↔ f₁.Opposite f₂ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ SetFlag.not_opposite_self hT f₁ (heq ▸ h), h⟩⟩

/-- Graph isomorphism `setFlagGraph V T ≃g setFlagGraph W T` induced by `e : V ≃ W`. -/
def setFlagGraphIso (e : V ≃ W) (T : Finset ℕ) : setFlagGraph V T ≃g setFlagGraph W T where
  toEquiv := SetFlag.mapEquiv e T
  map_rel_iff' {f₁ f₂} := by
    change SetFlag.mapEquiv e T f₁ ≠ SetFlag.mapEquiv e T f₂ ∧
        (SetFlag.mapEquiv e T f₁).Opposite (SetFlag.mapEquiv e T f₂) ↔
      f₁ ≠ f₂ ∧ f₁.Opposite f₂
    rw [(SetFlag.mapEquiv e T).injective.ne_iff, SetFlag.mapEquiv_opposite_iff]
/-- Definitional characterization of `setFlagGraphIso` on vertices. -/
theorem setFlagGraphIso_def (e : V ≃ W) (T : Finset ℕ) (f : SetFlag V T) :
    setFlagGraphIso e T f = SetFlag.mapEquiv e T f := rfl
@[simp, grind =] theorem setFlagGraphIso_apply (e : V ≃ W) (T : Finset ℕ) (f : SetFlag V T) :
    setFlagGraphIso e T f = SetFlag.mapEquiv e T f := rfl
@[simp, grind =] theorem setFlagGraphIso_symm_apply (e : V ≃ W) (T : Finset ℕ) (f : SetFlag W T) :
    (setFlagGraphIso e T).symm f = SetFlag.mapEquiv e.symm T f := rfl

/-- Singleton-type flags with `1 ≤ r` and `2 * r ≤ Fintype.card V` have opposition graph isomorphic
to the Kneser graph `kneserGraph V r`. -/
noncomputable def setFlagGraphSingletonIsoKneser [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ Fintype.card V) : setFlagGraph V {r} ≃g kneserGraph V r where
  toEquiv := SetFlag.singletonEquiv V r
  map_rel_iff' {f₁ f₂} := by
    let s₁ := SetFlag.singletonEquiv V r f₁; let s₂ := SetFlag.singletonEquiv V r f₂
    change (kneserGraph V r).Adj s₁ s₂ ↔ (setFlagGraph V {r}).Adj f₁ f₂
    have hT : ∃ k ∈ ({r} : Finset ℕ), 0 < k ∧ k < Nat.card V :=
      ⟨r, Finset.mem_singleton_self r, by omega, by rw [Nat.card_eq_fintype_card]; omega⟩
    rw [kneserGraph_adj_iff_disjoint hr, setFlagGraph_adj_iff_opposite hT,
      ← SetFlag.singletonEquiv_opposite_iff r f₁ f₂]
    exact (areOppositeSets_iff_disjoint_of_card_eq_of_two_mul_le
      (s₁.2.trans s₂.2.symm) (by rw [s₁.2]; exact h2r)).symm
@[simp, grind =] theorem setFlagGraphSingletonIsoKneser_apply [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ Fintype.card V) (f : SetFlag V {r}) :
    setFlagGraphSingletonIsoKneser hr h2r f = SetFlag.singletonEquiv V r f := rfl
@[simp, grind =] theorem setFlagGraphSingletonIsoKneser_symm_apply [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ Fintype.card V) (s : {s : Finset V // s.card = r}) :
    (setFlagGraphSingletonIsoKneser hr h2r).symm s = (SetFlag.singletonEquiv V r).symm s := rfl

/-- Singleton-type flags in the complementary regime `Fintype.card V < 2 * r` and
`r < Fintype.card V` have opposition graph isomorphic to `kneserGraph V (Fintype.card V - r)` via
subset complementation. -/
noncomputable def setFlagGraphSingletonIsoComplKneser [Fintype V] [DecidableEq V] {r : ℕ}
    (h2r : Fintype.card V < 2 * r) (hr : r < Fintype.card V) :
    setFlagGraph V {r} ≃g kneserGraph V (Fintype.card V - r) where
  toEquiv := (SetFlag.singletonEquiv V r).trans
    { toFun := fun s ↦ ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]⟩
      invFun := fun t ↦ ⟨t.1ᶜ, by rw [Finset.card_compl, t.2]; omega⟩
      left_inv := fun s ↦ Subtype.ext (compl_compl s.1)
      right_inv := fun t ↦ Subtype.ext (compl_compl t.1) }
  map_rel_iff' {f₁ f₂} := by
    let s₁ := SetFlag.singletonEquiv V r f₁; let s₂ := SetFlag.singletonEquiv V r f₂
    change (kneserGraph V (Fintype.card V - r)).Adj ⟨s₁.1ᶜ, _⟩ ⟨s₂.1ᶜ, _⟩ ↔
      (setFlagGraph V {r}).Adj f₁ f₂
    have hT : ∃ k ∈ ({r} : Finset ℕ), 0 < k ∧ k < Nat.card V :=
      ⟨r, Finset.mem_singleton_self r, by omega, by rw [Nat.card_eq_fintype_card]; omega⟩
    rw [kneserGraph_adj_iff_disjoint (by omega), setFlagGraph_adj_iff_opposite hT,
      ← SetFlag.singletonEquiv_opposite_iff r f₁ f₂]
    dsimp only
    rw [← areOppositeSets_compl s₁.1 s₂.1]
    exact (areOppositeSets_iff_disjoint_of_card_eq_of_two_mul_le
      (by simp [Finset.card_compl, s₁.2, s₂.2])
      (by simp only [Finset.card_compl, s₁.2]; omega)).symm
@[simp, grind =] theorem setFlagGraphSingletonIsoComplKneser_apply_val [Fintype V] [DecidableEq V]
    {r : ℕ} (h2r : Fintype.card V < 2 * r) (hr : r < Fintype.card V) (f : SetFlag V {r}) :
    (setFlagGraphSingletonIsoComplKneser h2r hr f).1 = (SetFlag.singletonEquiv V r f).1ᶜ := rfl

end SetFlagGraph

/-! ### 4. 2-Flags and the 2-Flag Opposition Graph -/

/-- A 2-flag `(A, B)` of finite subsets of `V` with `A.card = a`, `B.card = b`, and `A ⊆ B`. -/
@[ext]
structure TwoFlag (V : Type*) (a b : ℕ) where
  /-- The smaller subset `A` of cardinality `a`. -/
  lower : Finset V
  /-- The larger subset `B` of cardinality `b`. -/
  upper : Finset V
  /-- The lower subset has cardinality `a`. -/
  card_lower : lower.card = a
  /-- The upper subset has cardinality `b`. -/
  card_upper : upper.card = b
  /-- The lower subset is contained in the upper subset. -/
  lower_subset_upper : lower ⊆ upper

namespace TwoFlag

section TwoFlagBasics

variable {V W : Type*} {a b : ℕ}

/-- Any inhabitant of `TwoFlag V a b` witnesses `a ≤ b`. -/
theorem card_lower_le_card_upper (f : TwoFlag V a b) : a ≤ b := by
  have hle := Finset.card_le_card f.lower_subset_upper
  have ha := f.card_lower; have hb := f.card_upper; omega

/-- Decidable equality for `TwoFlag V a b` when `V` has decidable equality. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (TwoFlag V a b) :=
  fun f₁ f₂ ↦ decidable_of_iff (f₁.lower = f₂.lower ∧ f₁.upper = f₂.upper) TwoFlag.ext_iff.symm
/-- On a finite ground type `V`, `TwoFlag V a b` is finite. -/
instance instFinite [Finite V] : Finite (TwoFlag V a b) := by
  classical have := Fintype.ofFinite V
  exact Finite.of_injective (fun f : TwoFlag V a b ↦ (f.lower, f.upper))
    fun _ _ h ↦ TwoFlag.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Equivalence between `TwoFlag V a b` and the dependent pair of a `b`-subset `B` of `V` together
with an `a`-subset of `B`. -/
def sigmaPowersetCardEquiv [Fintype V] (a b : ℕ) :
    TwoFlag V a b ≃ Σ B : (Finset.univ : Finset V).powersetCard b, B.1.powersetCard a where
  toFun f :=
    ⟨⟨f.upper, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_upper⟩⟩,
      ⟨f.lower, Finset.mem_powersetCard.mpr ⟨f.lower_subset_upper, f.card_lower⟩⟩⟩
  invFun p :=
    { lower := p.2.1
      upper := p.1.1
      card_lower := (Finset.mem_powersetCard.mp p.2.2).2
      card_upper := (Finset.mem_powersetCard.mp p.1.2).2
      lower_subset_upper := (Finset.mem_powersetCard.mp p.2.2).1 }
  left_inv _ := rfl
  right_inv _ := rfl
/-- Computable `Fintype` instance on `TwoFlag V a b` when `V` is a `Fintype`. -/
instance instFintype [Fintype V] : Fintype (TwoFlag V a b) :=
  Fintype.ofEquiv _ (sigmaPowersetCardEquiv (V := V) a b).symm

/-- The number of 2-flags `(A, B)` on a finite type `V` with `A.card = a` and `B.card = b` equals
`(Fintype.card V).choose b * b.choose a`. -/
theorem card_eq [Fintype V] (a b : ℕ) :
    Fintype.card (TwoFlag V a b) = (Fintype.card V).choose b * b.choose a := by
  rw [Fintype.card_congr (sigmaPowersetCardEquiv (V := V) a b), Fintype.card_sigma]
  have hfib : ∀ B : (Finset.univ : Finset V).powersetCard b,
      Fintype.card (B.1.powersetCard a) = b.choose a := fun B ↦ by
    rw [Fintype.card_coe, Finset.card_powersetCard, (Finset.mem_powersetCard.mp B.2).2]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    smul_eq_mul]
/-- `Nat.card` form of the cardinality of `TwoFlag V a b`. -/
theorem natCard_eq [Fintype V] (a b : ℕ) :
    Nat.card (TwoFlag V a b) = (Fintype.card V).choose b * b.choose a := by
  rw [Nat.card_eq_fintype_card, card_eq]

/-- Canonical equivalence `TwoFlag V a b ≃ TwoFlag W a b` induced by `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (a b : ℕ) : TwoFlag V a b ≃ TwoFlag W a b where
  toFun f :=
    { lower := f.lower.map e.toEmbedding
      upper := f.upper.map e.toEmbedding
      card_lower := by simp [f.card_lower]
      card_upper := by simp [f.card_upper]
      lower_subset_upper := Finset.map_subset_map.mpr f.lower_subset_upper }
  invFun g :=
    { lower := g.lower.map e.symm.toEmbedding
      upper := g.upper.map e.symm.toEmbedding
      card_lower := by simp [g.card_lower]
      card_upper := by simp [g.card_upper]
      lower_subset_upper := Finset.map_subset_map.mpr g.lower_subset_upper }
  left_inv f := by ext x <;> simp
  right_inv g := by ext y <;> simp
/-- Definitional unfolding of `TwoFlag.mapEquiv`. -/
theorem mapEquiv_def (e : V ≃ W) (a b : ℕ) (f : TwoFlag V a b) :
    mapEquiv e a b f =
      ⟨f.lower.map e.toEmbedding, f.upper.map e.toEmbedding,
        by simp [f.card_lower], by simp [f.card_upper],
        Finset.map_subset_map.mpr f.lower_subset_upper⟩ := rfl
@[simp, grind =] theorem mapEquiv_apply_lower (e : V ≃ W) (a b : ℕ) (f : TwoFlag V a b) :
    (mapEquiv e a b f).lower = f.lower.map e.toEmbedding := rfl
@[simp, grind =] theorem mapEquiv_apply_upper (e : V ≃ W) (a b : ℕ) (f : TwoFlag V a b) :
    (mapEquiv e a b f).upper = f.upper.map e.toEmbedding := rfl
@[simp, grind =] theorem mapEquiv_symm_apply (e : V ≃ W) (a b : ℕ) (g : TwoFlag W a b) :
    (mapEquiv e a b).symm g = mapEquiv e.symm a b g := rfl

/-- Complement equivalence `(A, B) ↦ (Bᶜ, Aᶜ)` between `TwoFlag V a b` and
`TwoFlag V (Fintype.card V - b) (Fintype.card V - a)` when `a ≤ b ≤ Fintype.card V`. -/
def complEquiv [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Fintype.card V) :
    TwoFlag V a b ≃ TwoFlag V (Fintype.card V - b) (Fintype.card V - a) where
  toFun f :=
    { lower := f.upperᶜ
      upper := f.lowerᶜ
      card_lower := by rw [Finset.card_compl, f.card_upper]
      card_upper := by rw [Finset.card_compl, f.card_lower]
      lower_subset_upper := Finset.compl_subset_compl.mpr f.lower_subset_upper }
  invFun g :=
    { lower := g.upperᶜ
      upper := g.lowerᶜ
      card_lower := by rw [Finset.card_compl, g.card_upper]; omega
      card_upper := by rw [Finset.card_compl, g.card_lower]; omega
      lower_subset_upper := Finset.compl_subset_compl.mpr g.lower_subset_upper }
  left_inv f := by ext x <;> simp
  right_inv g := by ext x <;> simp
/-- Definitional characterization of `TwoFlag.complEquiv`. -/
theorem complEquiv_def [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) (f : TwoFlag V a b) :
    (complEquiv hab hb f).lower = f.upperᶜ ∧ (complEquiv hab hb f).upper = f.lowerᶜ := ⟨rfl, rfl⟩
@[simp, grind =] theorem complEquiv_apply_lower [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) (f : TwoFlag V a b) : (complEquiv hab hb f).lower = f.upperᶜ := rfl
@[simp, grind =] theorem complEquiv_apply_upper [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) (f : TwoFlag V a b) : (complEquiv hab hb f).upper = f.lowerᶜ := rfl
@[simp, grind =] theorem complEquiv_symm_apply_lower [Fintype V] [DecidableEq V] {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V)
    (g : TwoFlag V (Fintype.card V - b) (Fintype.card V - a)) :
    ((complEquiv hab hb).symm g).lower = g.upperᶜ := rfl
@[simp, grind =] theorem complEquiv_symm_apply_upper [Fintype V] [DecidableEq V] {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V)
    (g : TwoFlag V (Fintype.card V - b) (Fintype.card V - a)) :
    ((complEquiv hab hb).symm g).upper = g.lowerᶜ := rfl

/-- Embeds a 2-flag `(A, B)` with `a < b` as a general flag `SetFlag V {a, b}` (requiring no
`[DecidableEq V]`). -/
def toSetFlag (hab : a < b) (g : TwoFlag V a b) : SetFlag V {a, b} :=
  have hne : g.lower ≠ g.upper := fun heq ↦ hab.ne (by rw [← g.card_lower, heq, g.card_upper])
  { members := Finset.cons g.lower {g.upper} (Finset.notMem_singleton.mpr hne)
    isChain := by
      intro X hX Y hY _
      simp only [Finset.mem_coe, Finset.mem_cons, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      exacts [Or.inl Subset.rfl, Or.inl g.lower_subset_upper, Or.inr g.lower_subset_upper,
        Or.inl Subset.rfl]
    card_mem_iff := fun k ↦ by
      simp only [Finset.mem_cons, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨by rintro ⟨X, rfl | rfl, rfl⟩; exacts [Or.inl g.card_lower, Or.inr g.card_upper],
        by rintro (rfl | rfl); exacts [⟨g.lower, Or.inl rfl, g.card_lower⟩,
          ⟨g.upper, Or.inr rfl, g.card_upper⟩]⟩ }
@[simp, grind =] theorem mem_toSetFlag_members (hab : a < b) (g : TwoFlag V a b) (X : Finset V) :
    X ∈ (g.toSetFlag hab).members ↔ X = g.lower ∨ X = g.upper := by simp [toSetFlag]

end TwoFlagBasics

end TwoFlag

namespace SetFlag

section PairEquiv

variable {V : Type*}

/-- Canonical equivalence `SetFlag V {a, b} ≃ TwoFlag V a b` when `a < b` (requiring no
`[DecidableEq V]`). -/
noncomputable def twoEquiv {a b : ℕ} (hab : a < b) : SetFlag V {a, b} ≃ TwoFlag V a b where
  toFun f :=
    let ha := (f.card_mem_iff a).mpr (by simp)
    let hb := (f.card_mem_iff b).mpr (by simp)
    { lower := ha.choose
      upper := hb.choose
      card_lower := ha.choose_spec.2
      card_upper := hb.choose_spec.2
      lower_subset_upper := f.subset_of_mem_of_card_le ha.choose_spec.1 hb.choose_spec.1
        (by rw [ha.choose_spec.2, hb.choose_spec.2]; exact hab.le) }
  invFun := TwoFlag.toSetFlag hab
  left_inv f := by
    let ha := (f.card_mem_iff a).mpr (by simp); let hb := (f.card_mem_iff b).mpr (by simp)
    ext X; rw [TwoFlag.mem_toSetFlag_members]
    refine ⟨?_, fun hX ↦ ?_⟩
    · rintro (rfl | rfl); exacts [ha.choose_spec.1, hb.choose_spec.1]
    · have hcard := f.card_mem_of_mem hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcard
      exact hcard.imp
        (fun hca ↦ f.eq_of_mem_of_card_eq hX ha.choose_spec.1 (hca.trans ha.choose_spec.2.symm))
        (fun hcb ↦ f.eq_of_mem_of_card_eq hX hb.choose_spec.1 (hcb.trans hb.choose_spec.2.symm))
  right_inv g := by
    let f' : SetFlag V {a, b} := g.toSetFlag hab
    let ha' := (f'.card_mem_iff a).mpr (by simp); let hb' := (f'.card_mem_iff b).mpr (by simp)
    have hlow : g.lower ∈ f'.members := (TwoFlag.mem_toSetFlag_members hab g _).mpr (Or.inl rfl)
    have hupp : g.upper ∈ f'.members := (TwoFlag.mem_toSetFlag_members hab g _).mpr (Or.inr rfl)
    exact TwoFlag.ext
      (f'.eq_of_mem_of_card_eq ha'.choose_spec.1 hlow (ha'.choose_spec.2.trans g.card_lower.symm))
      (f'.eq_of_mem_of_card_eq hb'.choose_spec.1 hupp (hb'.choose_spec.2.trans g.card_upper.symm))
@[simp, grind =] theorem twoEquiv_symm_apply {a b : ℕ} (hab : a < b) (g : TwoFlag V a b) :
    (twoEquiv hab).symm g = g.toSetFlag hab := rfl
@[grind =] theorem mem_twoEquiv_symm_members {a b : ℕ} (hab : a < b) (g : TwoFlag V a b)
    (X : Finset V) : X ∈ ((twoEquiv hab).symm g).members ↔ X = g.lower ∨ X = g.upper :=
  TwoFlag.mem_toSetFlag_members hab g X
/-- Membership in `f.members` for `f : SetFlag V {a, b}` (`a < b`) reduces to equality with
`(f.twoEquiv hab).lower` or `(f.twoEquiv hab).upper`. -/
theorem mem_members_iff_twoEquiv {a b : ℕ} (hab : a < b) (f : SetFlag V {a, b}) (X : Finset V) :
    X ∈ f.members ↔ X = (f.twoEquiv hab).lower ∨ X = (f.twoEquiv hab).upper := by
  conv_lhs => rw [← (twoEquiv (V := V) hab).symm_apply_apply f]
  exact TwoFlag.mem_toSetFlag_members hab (f.twoEquiv hab) X

end PairEquiv

end SetFlag

namespace TwoFlag

section TwoFlagOpposition

variable {V W : Type*} {a b : ℕ}

/-- Two 2-flags `(A₁, B₁)` and `(A₂, B₂)` on `V` are opposite if each member of `(A₁, B₁)` is
opposite to each member of `(A₂, B₂)`. -/
def Opposite (f₁ f₂ : TwoFlag V a b) : Prop :=
  AreOppositeSets V f₁.lower f₂.lower ∧ AreOppositeSets V f₁.lower f₂.upper ∧
    AreOppositeSets V f₁.upper f₂.lower ∧ AreOppositeSets V f₁.upper f₂.upper
/-- Definitional unfolding of `TwoFlag.Opposite`. -/
theorem opposite_def (f₁ f₂ : TwoFlag V a b) :
    f₁.Opposite f₂ ↔
      AreOppositeSets V f₁.lower f₂.lower ∧ AreOppositeSets V f₁.lower f₂.upper ∧
        AreOppositeSets V f₁.upper f₂.lower ∧ AreOppositeSets V f₁.upper f₂.upper := Iff.rfl
/-- Symmetry of 2-flag opposition. -/
theorem Opposite.symm {f₁ f₂ : TwoFlag V a b} (h : f₁.Opposite f₂) : f₂.Opposite f₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
/-- Symmetry equivalence for `TwoFlag.Opposite`. -/
@[grind =] theorem opposite_comm (f₁ f₂ : TwoFlag V a b) : f₁.Opposite f₂ ↔ f₂.Opposite f₁ :=
  ⟨Opposite.symm, Opposite.symm⟩
/-- Decidable relation instance for `TwoFlag.Opposite` when `[Fintype V] [DecidableEq V]`. -/
instance instDecidableRelOpposite [Fintype V] [DecidableEq V] :
    DecidableRel (Opposite (V := V) (a := a) (b := b)) :=
  fun f₁ f₂ ↦ inferInstanceAs (Decidable
    (AreOppositeSets V f₁.lower f₂.lower ∧ AreOppositeSets V f₁.lower f₂.upper ∧
      AreOppositeSets V f₁.upper f₂.lower ∧ AreOppositeSets V f₁.upper f₂.upper))

@[simp, grind =] theorem twoEquiv_opposite_iff (hab : a < b) (f₁ f₂ : SetFlag V {a, b}) :
    (f₁.twoEquiv hab).Opposite (f₂.twoEquiv hab) ↔ f₁.Opposite f₂ := by
  rw [opposite_def, SetFlag.opposite_def]
  constructor
  · intro ⟨hll, hlu, hul, huu⟩ X₁ hX₁ X₂ hX₂
    rcases (SetFlag.mem_members_iff_twoEquiv hab f₁ X₁).mp hX₁ with rfl | rfl <;>
      rcases (SetFlag.mem_members_iff_twoEquiv hab f₂ X₂).mp hX₂ with rfl | rfl
    exacts [hll, hlu, hul, huu]
  · intro h
    have hl₁ := (SetFlag.mem_members_iff_twoEquiv hab f₁ _).mpr (Or.inl rfl)
    have hu₁ := (SetFlag.mem_members_iff_twoEquiv hab f₁ _).mpr (Or.inr rfl)
    have hl₂ := (SetFlag.mem_members_iff_twoEquiv hab f₂ _).mpr (Or.inl rfl)
    have hu₂ := (SetFlag.mem_members_iff_twoEquiv hab f₂ _).mpr (Or.inr rfl)
    exact ⟨h hl₁ hl₂, h hl₁ hu₂, h hu₁ hl₂, h hu₁ hu₂⟩
@[simp, grind =] theorem mapEquiv_opposite_iff (e : V ≃ W) (f₁ f₂ : TwoFlag V a b) :
    (mapEquiv e a b f₁).Opposite (mapEquiv e a b f₂) ↔ f₁.Opposite f₂ := by
  simp only [opposite_def, mapEquiv_apply_lower, mapEquiv_apply_upper, areOppositeSets_map_equiv]
@[simp, grind =] theorem complEquiv_opposite_iff [Fintype V] [DecidableEq V] (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) (f₁ f₂ : TwoFlag V a b) :
    (complEquiv hab hb f₁).Opposite (complEquiv hab hb f₂) ↔ f₁.Opposite f₂ := by
  simp only [opposite_def, complEquiv_apply_lower, complEquiv_apply_upper, areOppositeSets_compl]
  tauto

end TwoFlagOpposition

end TwoFlag

section TwoFlagGraph

variable {V W : Type*}

/-- The opposition graph `Γ(V, a, b)` on 2-flags `(A, B)`: two distinct 2-flags are adjacent if
and only if they are opposite. -/
def twoFlagGraph (V : Type*) (a b : ℕ) : SimpleGraph (TwoFlag V a b) where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ f₁.Opposite f₂
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `twoFlagGraph` adjacency. -/
theorem twoFlagGraph_def (V : Type*) (a b : ℕ) :
    (twoFlagGraph V a b).Adj = fun f₁ f₂ ↦ f₁ ≠ f₂ ∧ f₁.Opposite f₂ := rfl
@[simp, grind =] theorem twoFlagGraph_adj {a b : ℕ} (f₁ f₂ : TwoFlag V a b) :
    (twoFlagGraph V a b).Adj f₁ f₂ ↔ f₁ ≠ f₂ ∧ f₁.Opposite f₂ := Iff.rfl
/-- Decidable adjacency for `twoFlagGraph` when `[Fintype V] [DecidableEq V]`. -/
instance instDecidableRelTwoFlagGraphAdj [Fintype V] [DecidableEq V] (a b : ℕ) :
    DecidableRel (twoFlagGraph V a b).Adj :=
  fun f₁ f₂ ↦ inferInstanceAs (Decidable (f₁ ≠ f₂ ∧ f₁.Opposite f₂))

/-- Canonical graph isomorphism `setFlagGraph V {a, b} ≃g twoFlagGraph V a b` when `a < b`. -/
noncomputable def setFlagGraphTwoIso {a b : ℕ} (hab : a < b) :
    setFlagGraph V {a, b} ≃g twoFlagGraph V a b where
  toEquiv := SetFlag.twoEquiv hab
  map_rel_iff' {f₁ f₂} := by
    change SetFlag.twoEquiv hab f₁ ≠ SetFlag.twoEquiv hab f₂ ∧
        (SetFlag.twoEquiv hab f₁).Opposite (SetFlag.twoEquiv hab f₂) ↔
      f₁ ≠ f₂ ∧ f₁.Opposite f₂
    rw [(SetFlag.twoEquiv hab).injective.ne_iff, TwoFlag.twoEquiv_opposite_iff]
@[simp, grind =] theorem setFlagGraphTwoIso_apply {a b : ℕ} (hab : a < b) (f : SetFlag V {a, b}) :
    setFlagGraphTwoIso hab f = f.twoEquiv hab := rfl
@[simp, grind =] theorem setFlagGraphTwoIso_symm_apply {a b : ℕ} (hab : a < b)
    (g : TwoFlag V a b) : (setFlagGraphTwoIso hab).symm g = g.toSetFlag hab := rfl

/-- When `a < b`, the independence number of `setFlagGraph V {a, b}` coincides with the
independence number of `twoFlagGraph V a b`. -/
theorem indepNum_setFlagGraph_pair {a b : ℕ} (hab : a < b) :
    (setFlagGraph V {a, b}).indepNum = (twoFlagGraph V a b).indepNum :=
  indepNum_eq_of_iso (setFlagGraphTwoIso hab)

/-- Functorial graph isomorphism `twoFlagGraph V a b ≃g twoFlagGraph W a b` from `e : V ≃ W`. -/
def twoFlagGraphIso (e : V ≃ W) (a b : ℕ) : twoFlagGraph V a b ≃g twoFlagGraph W a b where
  toEquiv := TwoFlag.mapEquiv e a b
  map_rel_iff' {f₁ f₂} := by
    change TwoFlag.mapEquiv e a b f₁ ≠ TwoFlag.mapEquiv e a b f₂ ∧
        (TwoFlag.mapEquiv e a b f₁).Opposite (TwoFlag.mapEquiv e a b f₂) ↔
      f₁ ≠ f₂ ∧ f₁.Opposite f₂
    rw [(TwoFlag.mapEquiv e a b).injective.ne_iff, TwoFlag.mapEquiv_opposite_iff]
/-- Definitional unfolding of `twoFlagGraphIso` on vertices. -/
theorem twoFlagGraphIso_def (e : V ≃ W) (a b : ℕ) (f : TwoFlag V a b) :
    twoFlagGraphIso e a b f = TwoFlag.mapEquiv e a b f := rfl
@[simp, grind =] theorem twoFlagGraphIso_apply (e : V ≃ W) (a b : ℕ) (f : TwoFlag V a b) :
    twoFlagGraphIso e a b f = TwoFlag.mapEquiv e a b f := rfl
@[simp, grind =] theorem twoFlagGraphIso_symm_apply (e : V ≃ W) (a b : ℕ) (g : TwoFlag W a b) :
    (twoFlagGraphIso e a b).symm g = TwoFlag.mapEquiv e.symm a b g := rfl

/-- Complement graph isomorphism `twoFlagGraph V a b ≃g twoFlagGraph V (n - b) (n - a)` sending
`(A, B) ↦ (Bᶜ, Aᶜ)` when `a ≤ b ≤ Fintype.card V`. -/
def twoFlagGraphComplIso [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) :
    twoFlagGraph V a b ≃g twoFlagGraph V (Fintype.card V - b) (Fintype.card V - a) where
  toEquiv := TwoFlag.complEquiv hab hb
  map_rel_iff' {f₁ f₂} := by
    change TwoFlag.complEquiv hab hb f₁ ≠ TwoFlag.complEquiv hab hb f₂ ∧
        (TwoFlag.complEquiv hab hb f₁).Opposite (TwoFlag.complEquiv hab hb f₂) ↔
      f₁ ≠ f₂ ∧ f₁.Opposite f₂
    rw [(TwoFlag.complEquiv hab hb).injective.ne_iff, TwoFlag.complEquiv_opposite_iff]
/-- Definitional unfolding of `twoFlagGraphComplIso` on vertices. -/
theorem twoFlagGraphComplIso_def [Fintype V] [DecidableEq V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) (f : TwoFlag V a b) :
    twoFlagGraphComplIso hab hb f = TwoFlag.complEquiv hab hb f := rfl
@[simp, grind =] theorem twoFlagGraphComplIso_apply [Fintype V] [DecidableEq V] {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V) (f : TwoFlag V a b) :
    twoFlagGraphComplIso hab hb f = TwoFlag.complEquiv hab hb f := rfl
@[simp, grind =] theorem twoFlagGraphComplIso_symm_apply [Fintype V] [DecidableEq V] {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ Fintype.card V)
    (g : TwoFlag V (Fintype.card V - b) (Fintype.card V - a)) :
    (twoFlagGraphComplIso hab hb).symm g = (TwoFlag.complEquiv hab hb).symm g := rfl
/-- Complement duality of independence numbers for 2-flag opposition graphs when `a ≤ b ≤ n`. -/
theorem indepNum_twoFlagGraph_compl [Fintype V] {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ Fintype.card V) :
    (twoFlagGraph V a b).indepNum =
      (twoFlagGraph V (Fintype.card V - b) (Fintype.card V - a)).indepNum := by
  classical exact indepNum_eq_of_iso (twoFlagGraphComplIso hab hb)

end TwoFlagGraph

/-! ### 5. Standing-Regime Opposition and Intersection Criteria for 2-Flags -/

namespace TwoFlag

section StandingOpposition

variable {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}

/-- Under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, two 2-flags `(A₁, B₁)` and
`(A₂, B₂)` are opposite if and only if `B₁ ∪ B₂ = Finset.univ`, `Disjoint A₁ B₂`, and
`Disjoint A₂ B₁`. -/
theorem opposite_iff_of_standing (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b)
    (f₁ f₂ : TwoFlag V a b) :
    f₁.Opposite f₂ ↔
      f₁.upper ∪ f₂.upper = Finset.univ ∧
        Disjoint f₁.lower f₂.upper ∧ Disjoint f₂.lower f₁.upper := by
  rw [opposite_def]
  have hll : AreOppositeSets V f₁.lower f₂.lower ↔ Disjoint f₁.lower f₂.lower :=
    areOppositeSets_iff_disjoint_of_card_add_lt (by rw [f₁.card_lower, f₂.card_lower]; omega)
  have hlu : AreOppositeSets V f₁.lower f₂.upper ↔ Disjoint f₁.lower f₂.upper :=
    areOppositeSets_iff_disjoint_of_card_add_lt (by rw [f₁.card_lower, f₂.card_upper]; omega)
  have hul : AreOppositeSets V f₁.upper f₂.lower ↔ Disjoint f₂.lower f₁.upper := by
    rw [areOppositeSets_comm]
    exact areOppositeSets_iff_disjoint_of_card_add_lt (by rw [f₂.card_lower, f₁.card_upper]; omega)
  have huu : AreOppositeSets V f₁.upper f₂.upper ↔ f₁.upper ∪ f₂.upper = Finset.univ :=
    areOppositeSets_iff_union_eq_univ_of_lt_card_add (by rw [f₁.card_upper, f₂.card_upper]; omega)
  rw [hll, hlu, hul, huu]
  exact ⟨fun ⟨_, h2, h3, h4⟩ ↦ ⟨h4, h2, h3⟩,
    fun ⟨h4, h2, h3⟩ ↦ ⟨h2.mono_right f₂.lower_subset_upper, h2, h3, h4⟩⟩

/-- Under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, two 2-flags `(A₁, B₁)` and
`(A₂, B₂)` fail to be opposite if and only if `2 * b - Fintype.card V < (B₁ ∩ B₂).card`,
`0 < (A₁ ∩ B₂).card`, or `0 < (A₂ ∩ B₁).card`. -/
theorem not_opposite_iff_card_inter (habn : a + b < Fintype.card V) (hb : Fintype.card V < 2 * b)
    (f₁ f₂ : TwoFlag V a b) :
    ¬ f₁.Opposite f₂ ↔
      2 * b - Fintype.card V < (f₁.upper ∩ f₂.upper).card ∨
        0 < (f₁.lower ∩ f₂.upper).card ∨ 0 < (f₂.lower ∩ f₁.upper).card := by
  rw [opposite_iff_of_standing habn hb]
  have huu : ¬ f₁.upper ∪ f₂.upper = Finset.univ ↔
      2 * b - Fintype.card V < (f₁.upper ∩ f₂.upper).card := by
    have hlt : Fintype.card V < f₁.upper.card + f₂.upper.card := by
      rw [f₁.card_upper, f₂.card_upper]; omega
    have hiff := not_areOppositeSets_iff_lt_card_inter hlt
    rw [areOppositeSets_iff_union_eq_univ_of_lt_card_add hlt, f₁.card_upper, f₂.card_upper,
      ← two_mul] at hiff
    exact hiff
  have hlu : ¬ Disjoint f₁.lower f₂.upper ↔ 0 < (f₁.lower ∩ f₂.upper).card := by
    rw [Finset.not_disjoint_iff_nonempty_inter, Finset.card_pos]
  have hul : ¬ Disjoint f₂.lower f₁.upper ↔ 0 < (f₂.lower ∩ f₁.upper).card := by
    rw [Finset.not_disjoint_iff_nonempty_inter, Finset.card_pos]
  rw [not_and_or, not_and_or, huu, hlu, hul]

end StandingOpposition

end TwoFlag

section StandingTwoFlagGraphNoDecidable

variable {V : Type*} [Fintype V] {a b : ℕ}

/-- Under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, adjacency in `twoFlagGraph V a b`
is equivalent to `TwoFlag.Opposite` (no self-opposition occurs). -/
theorem twoFlagGraph_adj_iff_opposite_of_standing (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) (f₁ f₂ : TwoFlag V a b) :
    (twoFlagGraph V a b).Adj f₁ f₂ ↔ f₁.Opposite f₂ := by
  classical
  rw [twoFlagGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  have hu := ((TwoFlag.opposite_iff_of_standing habn hb f₁ f₁).mp h).1
  rw [Finset.union_idempotent] at hu
  have hcard : f₁.upper.card = Fintype.card V := by rw [hu, Finset.card_univ]
  rw [f₁.card_upper] at hcard; omega

end StandingTwoFlagGraphNoDecidable

section StandingTwoFlagGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}

/-- Under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, two 2-flags `(A₁, B₁)` and
`(A₂, B₂)` are adjacent in `twoFlagGraph V a b` if and only if `B₁ ∪ B₂ = Finset.univ`,
`Disjoint A₁ B₂`, and `Disjoint A₂ B₁`. -/
theorem twoFlagGraph_adj_iff_of_standing (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) (f₁ f₂ : TwoFlag V a b) :
    (twoFlagGraph V a b).Adj f₁ f₂ ↔
      f₁.upper ∪ f₂.upper = Finset.univ ∧
        Disjoint f₁.lower f₂.upper ∧ Disjoint f₂.lower f₁.upper := by
  rw [twoFlagGraph_adj_iff_opposite_of_standing habn hb, TwoFlag.opposite_iff_of_standing habn hb]

/-- Under `a + b < Fintype.card V` and `Fintype.card V < 2 * b`, two 2-flags `(A₁, B₁)` and
`(A₂, B₂)` are non-adjacent in `twoFlagGraph V a b` if and only if
`2 * b - Fintype.card V < (B₁ ∩ B₂).card`, `0 < (A₁ ∩ B₂).card`, or `0 < (A₂ ∩ B₁).card`. -/
theorem not_twoFlagGraph_adj_iff_card_inter (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) (f₁ f₂ : TwoFlag V a b) :
    ¬ (twoFlagGraph V a b).Adj f₁ f₂ ↔
      2 * b - Fintype.card V < (f₁.upper ∩ f₂.upper).card ∨
        0 < (f₁.lower ∩ f₂.upper).card ∨ 0 < (f₂.lower ∩ f₁.upper).card := by
  rw [twoFlagGraph_adj_iff_opposite_of_standing habn hb,
    TwoFlag.not_opposite_iff_card_inter habn hb]

/-- Monotonicity of non-adjacency in the upper-upper intersection: if
`2 * b - Fintype.card V < (B₁ ∩ B₂).card` and `(B₁ ∩ B₂).card ≤ (B₁ ∩ B₃).card`, then `f₁` and
`f₃` are non-adjacent in `twoFlagGraph V a b`. -/
theorem not_twoFlagGraph_adj_of_card_inter_upper_le (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) {f₁ f₂ f₃ : TwoFlag V a b}
    (h : 2 * b - Fintype.card V < (f₁.upper ∩ f₂.upper).card)
    (hle : (f₁.upper ∩ f₂.upper).card ≤ (f₁.upper ∩ f₃.upper).card) :
    ¬ (twoFlagGraph V a b).Adj f₁ f₃ :=
  (not_twoFlagGraph_adj_iff_card_inter habn hb f₁ f₃).mpr (Or.inl (h.trans_le hle))
/-- Monotonicity of non-adjacency in the lower-upper intersection: if
`0 < (A₁ ∩ B₂).card` and `(A₁ ∩ B₂).card ≤ (A₁ ∩ B₃).card`, then `f₁` and `f₃` are non-adjacent
in `twoFlagGraph V a b`. -/
theorem not_twoFlagGraph_adj_of_card_inter_lower_upper_le (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) {f₁ f₂ f₃ : TwoFlag V a b}
    (h : 0 < (f₁.lower ∩ f₂.upper).card)
    (hle : (f₁.lower ∩ f₂.upper).card ≤ (f₁.lower ∩ f₃.upper).card) :
    ¬ (twoFlagGraph V a b).Adj f₁ f₃ :=
  (not_twoFlagGraph_adj_iff_card_inter habn hb f₁ f₃).mpr (Or.inr (Or.inl (h.trans_le hle)))
/-- Monotonicity of non-adjacency in the upper-lower intersection: if
`0 < (A₂ ∩ B₁).card` and `(A₂ ∩ B₁).card ≤ (A₃ ∩ B₁).card`, then `f₁` and `f₃` are non-adjacent
in `twoFlagGraph V a b`. -/
theorem not_twoFlagGraph_adj_of_card_inter_upper_lower_le (habn : a + b < Fintype.card V)
    (hb : Fintype.card V < 2 * b) {f₁ f₂ f₃ : TwoFlag V a b}
    (h : 0 < (f₂.lower ∩ f₁.upper).card)
    (hle : (f₂.lower ∩ f₁.upper).card ≤ (f₃.lower ∩ f₁.upper).card) :
    ¬ (twoFlagGraph V a b).Adj f₁ f₃ :=
  (not_twoFlagGraph_adj_iff_card_inter habn hb f₁ f₃).mpr (Or.inr (Or.inr (h.trans_le hle)))

end StandingTwoFlagGraph

/-! ### 6. Upper and Lower Candidate Weights of 2-Flag Families -/

namespace TwoFlag

section Weights

variable {V : Type*} {a b : ℕ}

/-- The `ℱ`-weight of an upper candidate set `B` in a family `ℱ` of 2-flags: the number of
2-flags in `ℱ` whose upper set equals `B`. -/
def upperWeight [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (B : Finset V) : ℕ :=
  #(ℱ.filter fun f ↦ f.upper = B)
/-- The `ℱ`-weight of a lower candidate set `A` in a family `ℱ` of 2-flags: the number of
2-flags in `ℱ` whose lower set equals `A`. -/
def lowerWeight [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (A : Finset V) : ℕ :=
  #(ℱ.filter fun f ↦ f.lower = A)
/-- Definitional unfolding of `TwoFlag.upperWeight`. -/
theorem upperWeight_def [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (B : Finset V) :
    upperWeight ℱ B = #(ℱ.filter fun f ↦ f.upper = B) := rfl
/-- Definitional unfolding of `TwoFlag.lowerWeight`. -/
theorem lowerWeight_def [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (A : Finset V) :
    lowerWeight ℱ A = #(ℱ.filter fun f ↦ f.lower = A) := rfl
@[simp, grind =] theorem upperWeight_empty [DecidableEq V] (B : Finset V) :
    upperWeight (∅ : Finset (TwoFlag V a b)) B = 0 := by simp [upperWeight_def]
@[simp, grind =] theorem lowerWeight_empty [DecidableEq V] (A : Finset V) :
    lowerWeight (∅ : Finset (TwoFlag V a b)) A = 0 := by simp [lowerWeight_def]

/-- Monotonicity of `upperWeight` in the 2-flag family `ℱ`. -/
theorem upperWeight_mono [DecidableEq V] {ℱ₁ ℱ₂ : Finset (TwoFlag V a b)} (h : ℱ₁ ⊆ ℱ₂)
    (B : Finset V) : upperWeight ℱ₁ B ≤ upperWeight ℱ₂ B :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
/-- Monotonicity of `lowerWeight` in the 2-flag family `ℱ`. -/
theorem lowerWeight_mono [DecidableEq V] {ℱ₁ ℱ₂ : Finset (TwoFlag V a b)} (h : ℱ₁ ⊆ ℱ₂)
    (A : Finset V) : lowerWeight ℱ₁ A ≤ lowerWeight ℱ₂ A :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Any subset `B` with `B.card ≠ b` has `upperWeight ℱ B = 0`. -/
theorem upperWeight_eq_zero_of_card_ne [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {B : Finset V} (hB : B.card ≠ b) : upperWeight ℱ B = 0 := by
  rw [upperWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro f _ rfl; exact hB f.card_upper
/-- Any subset `A` with `A.card ≠ a` has `lowerWeight ℱ A = 0`. -/
theorem lowerWeight_eq_zero_of_card_ne [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {A : Finset V} (hA : A.card ≠ a) : lowerWeight ℱ A = 0 := by
  rw [lowerWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro f _ rfl; exact hA f.card_lower
/-- `upperWeight ℱ B` is positive if and only if some 2-flag in `ℱ` has upper set `B`. -/
theorem upperWeight_pos_iff [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (B : Finset V) :
    0 < upperWeight ℱ B ↔ ∃ f ∈ ℱ, f.upper = B := by
  rw [upperWeight_def, Finset.card_pos, Finset.filter_nonempty_iff]
/-- `lowerWeight ℱ A` is positive if and only if some 2-flag in `ℱ` has lower set `A`. -/
theorem lowerWeight_pos_iff [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (A : Finset V) :
    0 < lowerWeight ℱ A ↔ ∃ f ∈ ℱ, f.lower = A := by
  rw [lowerWeight_def, Finset.card_pos, Finset.filter_nonempty_iff]

/-- Explicit equivalence between the fiber `{f : TwoFlag V a b // f.upper = B}` over a `b`-subset
`B` and the `a`-element subsets `B.powersetCard a`. -/
def upperFiberEquiv {B : Finset V} (hB : B.card = b) :
    {f : TwoFlag V a b // f.upper = B} ≃ B.powersetCard a where
  toFun f :=
    ⟨f.1.lower, Finset.mem_powersetCard.mpr
      ⟨f.1.lower_subset_upper.trans f.2.subset, f.1.card_lower⟩⟩
  invFun A :=
    ⟨{ lower := A.1
       upper := B
       card_lower := (Finset.mem_powersetCard.mp A.2).2
       card_upper := hB
       lower_subset_upper := (Finset.mem_powersetCard.mp A.2).1 }, rfl⟩
  left_inv f := Subtype.ext (TwoFlag.ext rfl f.2.symm)
  right_inv _ := rfl
@[simp, grind =] theorem upperFiberEquiv_apply_val {B : Finset V} (hB : B.card = b)
    (f : {f : TwoFlag V a b // f.upper = B}) : (upperFiberEquiv hB f).1 = f.1.lower := rfl
@[simp, grind =] theorem upperFiberEquiv_symm_apply_lower {B : Finset V} (hB : B.card = b)
    (A : B.powersetCard a) : ((upperFiberEquiv hB).symm A).1.lower = A.1 := rfl

/-- Explicit equivalence between the fiber `{f : TwoFlag V a b // f.lower = A}` over an `a`-subset
`A` and `(Finset.univ \ A).powersetCard (b - a)` via `f ↦ f.upper \ A` when `a ≤ b`. -/
def lowerFiberEquiv [Fintype V] [DecidableEq V] {A : Finset V} (hA : A.card = a) (hab : a ≤ b) :
    {f : TwoFlag V a b // f.lower = A} ≃ (Finset.univ \ A).powersetCard (b - a) where
  toFun f :=
    ⟨f.1.upper \ A, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, by
        have hsub : A ⊆ f.1.upper := f.2.symm.subset.trans f.1.lower_subset_upper
        rw [Finset.card_sdiff_of_subset hsub, f.1.card_upper, hA]⟩⟩
  invFun C :=
    have hCsub : C.1 ⊆ Finset.univ \ A := (Finset.mem_powersetCard.mp C.2).1
    have hdisj : Disjoint A C.1 := (Finset.subset_sdiff.mp hCsub).2.symm
    ⟨{ lower := A
       upper := A ∪ C.1
       card_lower := hA
       card_upper := by
         rw [Finset.card_union_of_disjoint hdisj, hA, (Finset.mem_powersetCard.mp C.2).2]; omega
       lower_subset_upper := Finset.subset_union_left }, rfl⟩
  left_inv f :=
    Subtype.ext (TwoFlag.ext f.2.symm
      (Finset.union_sdiff_of_subset (f.2.symm.subset.trans f.1.lower_subset_upper)))
  right_inv C := by
    have hCsub : C.1 ⊆ Finset.univ \ A := (Finset.mem_powersetCard.mp C.2).1
    exact Subtype.ext (Finset.union_sdiff_cancel_left (Finset.subset_sdiff.mp hCsub).2.symm)
@[simp, grind =] theorem lowerFiberEquiv_apply_val [Fintype V] [DecidableEq V] {A : Finset V}
    (hA : A.card = a) (hab : a ≤ b) (f : {f : TwoFlag V a b // f.lower = A}) :
    (lowerFiberEquiv hA hab f).1 = f.1.upper \ A := rfl
@[simp, grind =] theorem lowerFiberEquiv_symm_apply_upper [Fintype V] [DecidableEq V]
    {A : Finset V} (hA : A.card = a) (hab : a ≤ b)
    (C : (Finset.univ \ A).powersetCard (b - a)) :
    ((lowerFiberEquiv hA hab).symm C).1.upper = A ∪ C.1 := rfl

/-- In the full 2-flag family `Finset.univ`, every `b`-subset `B` has `upperWeight` equal to
`b.choose a`. -/
theorem upperWeight_univ [Fintype V] [DecidableEq V] {B : Finset V} (hB : B.card = b) :
    upperWeight (Finset.univ : Finset (TwoFlag V a b)) B = b.choose a := by
  rw [upperWeight_def, ← Fintype.card_subtype, Fintype.card_congr (upperFiberEquiv hB),
    Fintype.card_coe, Finset.card_powersetCard, hB]
/-- In the full 2-flag family `Finset.univ`, every `a`-subset `A` has `lowerWeight` equal to
`(Fintype.card V - a).choose (b - a)` when `a ≤ b`. -/
theorem lowerWeight_univ [Fintype V] [DecidableEq V] {A : Finset V} (hA : A.card = a)
    (hab : a ≤ b) :
    lowerWeight (Finset.univ : Finset (TwoFlag V a b)) A =
      (Fintype.card V - a).choose (b - a) := by
  rw [lowerWeight_def, ← Fintype.card_subtype, Fintype.card_congr (lowerFiberEquiv hA hab),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, hA]

/-- The `upperWeight` of any subset `B` in any family `ℱ : Finset (TwoFlag V a b)` is at most
`b.choose a`. -/
theorem upperWeight_le_choose [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) (B : Finset V) :
    upperWeight ℱ B ≤ b.choose a := by
  by_cases hB : B.card = b
  · calc upperWeight ℱ B
      _ ≤ #(B.powersetCard a) := by
        rw [upperWeight_def]
        refine Finset.card_le_card_of_injOn TwoFlag.lower
          (fun f hf ↦ Finset.mem_powersetCard.mpr
            ⟨by rw [← (Finset.mem_filter.mp hf).2]; exact f.lower_subset_upper, f.card_lower⟩) ?_
        intro f₁ hf₁ f₂ hf₂ hlow
        exact TwoFlag.ext hlow
          ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
      _ = b.choose a := by rw [Finset.card_powersetCard, hB]
  · rw [upperWeight_eq_zero_of_card_ne ℱ hB]; exact Nat.zero_le _
/-- When `a ≤ b`, the `lowerWeight` of any subset `A` in any family `ℱ : Finset (TwoFlag V a b)` is
at most `(Fintype.card V - a).choose (b - a)`. -/
theorem lowerWeight_le_choose [Fintype V] [DecidableEq V] (hab : a ≤ b)
    (ℱ : Finset (TwoFlag V a b)) (A : Finset V) :
    lowerWeight ℱ A ≤ (Fintype.card V - a).choose (b - a) := by
  by_cases hA : A.card = a
  · exact (lowerWeight_mono (Finset.subset_univ ℱ) A).trans (lowerWeight_univ hA hab).le
  · rw [lowerWeight_eq_zero_of_card_ne ℱ hA]; exact Nat.zero_le _

/-- Complement-count decomposition for `upperWeight`: for `B.card = b`, `upperWeight ℱ B` plus the
number of 2-flags outside `ℱ` with upper set `B` equals `b.choose a`. -/
theorem upperWeight_add_card_notMem [Fintype V] [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {B : Finset V} (hB : B.card = b) :
    upperWeight ℱ B + #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B ∧ f ∉ ℱ) =
      b.choose a := by
  rw [← upperWeight_univ (a := a) hB, upperWeight_def, upperWeight_def]
  have heq : (ℱ.filter fun f ↦ f.upper = B) =
      (Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B).filter (· ∈ ℱ) := by
    ext f; simp [and_comm]
  have hcompl : (Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B ∧ f ∉ ℱ) =
      (Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B).filter (· ∉ ℱ) := by
    ext f; simp
  rw [heq, hcompl, Finset.card_filter_add_card_filter_not]
/-- Complement-count decomposition for `lowerWeight`: for `A.card = a` and `a ≤ b`,
`lowerWeight ℱ A` plus the number of 2-flags outside `ℱ` with lower set `A` equals
`(Fintype.card V - a).choose (b - a)`. -/
theorem lowerWeight_add_card_notMem [Fintype V] [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {A : Finset V} (hA : A.card = a) (hab : a ≤ b) :
    lowerWeight ℱ A + #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.lower = A ∧ f ∉ ℱ) =
      (Fintype.card V - a).choose (b - a) := by
  rw [← lowerWeight_univ hA hab, lowerWeight_def, lowerWeight_def]
  have heq : (ℱ.filter fun f ↦ f.lower = A) =
      (Finset.univ.filter fun f : TwoFlag V a b ↦ f.lower = A).filter (· ∈ ℱ) := by
    ext f; simp [and_comm]
  have hcompl : (Finset.univ.filter fun f : TwoFlag V a b ↦ f.lower = A ∧ f ∉ ℱ) =
      (Finset.univ.filter fun f : TwoFlag V a b ↦ f.lower = A).filter (· ∉ ℱ) := by
    ext f; simp
  rw [heq, hcompl, Finset.card_filter_add_card_filter_not]

/-- On a finite ground type, a `b`-subset `B` attains the maximum `upperWeight` `b.choose a` in
`ℱ` if and only if every 2-flag with upper set `B` belongs to `ℱ`. -/
theorem upperWeight_eq_choose_iff [Finite V] [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {B : Finset V} (hB : B.card = b) :
    upperWeight ℱ B = b.choose a ↔ ∀ f : TwoFlag V a b, f.upper = B → f ∈ ℱ := by
  have := Fintype.ofFinite V
  have hadd := upperWeight_add_card_notMem ℱ hB
  have hzero : upperWeight ℱ B = b.choose a ↔
      #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.upper = B ∧ f ∉ ℱ) = 0 := by omega
  rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp
/-- When `a ≤ b`, an `a`-subset `A` attains the maximum `lowerWeight`
`(Fintype.card V - a).choose (b - a)` in `ℱ` if and only if every 2-flag with lower set `A` belongs
to `ℱ`. -/
theorem lowerWeight_eq_choose_iff [Fintype V] [DecidableEq V] (ℱ : Finset (TwoFlag V a b))
    {A : Finset V} (hA : A.card = a) (hab : a ≤ b) :
    lowerWeight ℱ A = (Fintype.card V - a).choose (b - a) ↔
      ∀ f : TwoFlag V a b, f.lower = A → f ∈ ℱ := by
  have hadd := lowerWeight_add_card_notMem ℱ hA hab
  have hzero : lowerWeight ℱ A = (Fintype.card V - a).choose (b - a) ↔
      #(Finset.univ.filter fun f : TwoFlag V a b ↦ f.lower = A ∧ f ∉ ℱ) = 0 := by omega
  rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Fiber partition sum of `upperWeight` over the image of `TwoFlag.upper` on `ℱ`. -/
theorem sum_upperWeight_image_eq_card [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) :
    ∑ B ∈ ℱ.image TwoFlag.upper, upperWeight ℱ B = #ℱ :=
  (Finset.card_eq_sum_card_image TwoFlag.upper ℱ).symm
/-- Fiber partition sum of `lowerWeight` over the image of `TwoFlag.lower` on `ℱ`. -/
theorem sum_lowerWeight_image_eq_card [DecidableEq V] (ℱ : Finset (TwoFlag V a b)) :
    ∑ A ∈ ℱ.image TwoFlag.lower, lowerWeight ℱ A = #ℱ :=
  (Finset.card_eq_sum_card_image TwoFlag.lower ℱ).symm

end Weights

end TwoFlag

end Papers.arxiv_2506_20556
