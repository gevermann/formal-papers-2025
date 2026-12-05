module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Siyue Liu, R. Ravi,
   "A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs", arXiv:2501.10918,
   https://arxiv.org/abs/2501.10918, DOI: https://doi.org/10.1002/jgt.70076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import Papers.arxiv_2501_10918.MappingBack

/-!
# Recursive Compact Packing Algorithm (`Algorithm 1`) and Support Bound (`Lemma 6`)

This module formalizes **Algorithm 1** (`alg`, `packingDijoins`) and **Lemma 6** (`lemma:support`)
from Section 3 of Cornuéjols, Liu, and Ravi, *"Packing Dijoins in Weighted Chordal Digraphs"*
(`arXiv:2501.10918`):

- `packingDijoins`: recursive simplicial-elimination compact dijoin packing algorithm
  (`Algorithm 1`), operating on any finite acyclic chordal digraph `(D, w)` and target weight `τ`.
- `packingDijoins_isCompactDijoinPacking`: proves that when `(τ : ℕ∞) ≤ D.minDicutWeight w`,
  `packingDijoins` outputs a valid compact dijoin packing `(𝒥, λ)` of total weight `τ`.
- `packingDijoins_support_card_le_of_connected` (**Lemma 6**, `lemma:support`): proves that when
  `D.toSimpleGraphInclusive.Connected`, the support cardinality satisfies
  `𝒥.card + Fintype.card V ≤ (arcFinset D).card + 2` (i.e. `|𝒥| ≤ m - n + 2`).
- `packingDijoins_support_card_le`: proves the unconditional bound
  `𝒥.card ≤ (arcFinset D).card + 1` for arbitrary (possibly disconnected) chordal digraphs.

## Source correspondence

- `main.tex`:
  - Algorithm 1 (`alg`): `packingDijoins`, `packingDijoins_isCompactDijoinPacking`.
  - Lemma 6 (`lemma:support`): `packingDijoins_support_card_le_of_connected`,
    `packingDijoins_support_card_le`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

section ConnectednessAndReverseHelpers

variable {V : Type*}

/-- Deleting a simplicial vertex `v` from a connected graph on at least two vertices leaves a
connected induced subgraph. -/
theorem IsSimplicial.connected_deleteVertex {G : SimpleGraph V} (hconn : G.Connected) {v : V}
    (hv : G.IsSimplicial v) (hne_v : Nonempty {x : V // x ≠ v}) :
    (G.induce {x : V | x ≠ v}).Connected := by
  have : Nonempty {x : V // x ≠ v} := hne_v
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨p⟩ := hconn x.1 y.1
  have hwalk : ∀ (n : ℕ) {u w : V} (hu : u ≠ v) (hw : w ≠ v) (q : G.Walk u w),
      q.length ≤ n → (G.induce {z : V | z ≠ v}).Walk ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro n
    induction n with
    | zero =>
      intro u w hu hw q hlen
      cases q with
      | nil => exact .nil
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u w hu hw q hlen
      cases q with
      | nil => exact .nil
      | cons hab q' =>
        rename_i b
        by_cases hb : b = v
        · cases q' with
          | nil => exact (hw hb).elim
          | cons hbd q'' =>
            rename_i d
            by_cases hd : d = v
            · rw [hb, hd] at hbd
              exact (G.loopless.irrefl v hbd).elim
            · by_cases hud : u = d
              · subst hud
                exact ih hu hw q'' (by simp at hlen; omega)
              · have huc : G.Adj u d := hv (hb ▸ hab.symm) (hb ▸ hbd) hud
                exact SimpleGraph.Walk.cons
                  (show (G.induce {z : V | z ≠ v}).Adj ⟨u, hu⟩ ⟨d, hd⟩ from huc)
                  (ih hd hw q'' (by simp at hlen; omega))
        · exact SimpleGraph.Walk.cons
            (show (G.induce {z : V | z ≠ v}).Adj ⟨u, hu⟩ ⟨b, hb⟩ from hab)
            (ih hb hw q' (by simp at hlen; omega))
  exact ⟨hwalk p.length x.2 y.2 p le_rfl⟩

/-- In a connected digraph with at least two vertices, every vertex has at least one neighbor in
`D.toSimpleGraphInclusive`. -/
theorem one_le_nbhdCard_of_connected [Fintype V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ nbhdCard D v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v x
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ u _ hvu _ =>
    change 1 ≤ Fintype.card (NbhdVertex D v)
    exact Fintype.card_pos_iff.mpr ⟨⟨u, hvu⟩⟩

theorem inWeightSum_eq_sum_adj [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    inWeightSum D w hacyc hv =
      ∑ x : V, Set.indicator {x : V | D.Adj x v} (fun x ↦ w (x, v)) x := by
  classical
  rw [inWeightSum_def]
  have hrhs : (∑ x : V, Set.indicator {x : V | D.Adj x v} (fun x ↦ w (x, v)) x) =
      ∑ x ∈ Finset.univ with D.Adj x v, w (x, v) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxv : D.Adj x v
    · rw [Set.indicator_of_mem hxv, ite_eq_left_iff.mpr fun h ↦ (h hxv).elim]
    · rw [Set.indicator_of_notMem hxv, ite_eq_right_iff.mpr fun h ↦ (hxv h).elim]
  rw [hrhs]
  refine Finset.sum_bij (fun i _ ↦ (nbhdOrder D hacyc hv i).1) ?_ ?_ ?_ ?_
  · intro i hi
    have his : i.1 < splitIndex D hacyc hv := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_splitIndex_iff hacyc hv i).mp his⟩
  · intro _ _ _ _ h
    exact (nbhdOrder D hacyc hv).injective (Subtype.ext h)
  · intro x hx
    have hxv : D.Adj x v := (Finset.mem_filter.mp hx).2
    have hnb : D.toSimpleGraphInclusive.Adj v x := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨fun hvx ↦ hacyc v (.single (hvx ▸ hxv)), .inr hxv⟩
    obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
    have his : i.1 < splitIndex D hacyc hv := (lt_splitIndex_iff hacyc hv i).mpr (hi ▸ hxv)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩, hi⟩
  · intro i hi
    have his : i.1 < splitIndex D hacyc hv := (Finset.mem_filter.mp hi).2
    rw [incWeight_def]
    exact ite_eq_left_iff.mpr fun h ↦ (h his).elim

theorem outWeightSum_eq_sum_adj [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) :
    outWeightSum D w hacyc hv =
      ∑ x : V, Set.indicator {x : V | D.Adj v x} (fun x ↦ w (v, x)) x := by
  classical
  rw [outWeightSum_def]
  have hrhs : (∑ x : V, Set.indicator {x : V | D.Adj v x} (fun x ↦ w (v, x)) x) =
      ∑ x ∈ Finset.univ with D.Adj v x, w (v, x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hvx : D.Adj v x
    · rw [Set.indicator_of_mem hvx, ite_eq_left_iff.mpr fun h ↦ (h hvx).elim]
    · rw [Set.indicator_of_notMem hvx, ite_eq_right_iff.mpr fun h ↦ (hvx h).elim]
  rw [hrhs]
  refine Finset.sum_bij (fun i _ ↦ (nbhdOrder D hacyc hv i).1) ?_ ?_ ?_ ?_
  · intro i hi
    have hsj : splitIndex D hacyc hv ≤ i.1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (splitIndex_le_iff hacyc hv i).mp hsj⟩
  · intro _ _ _ _ h
    exact (nbhdOrder D hacyc hv).injective (Subtype.ext h)
  · intro x hx
    have hvx : D.Adj v x := (Finset.mem_filter.mp hx).2
    have hnb : D.toSimpleGraphInclusive.Adj v x := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨fun hvx_eq ↦ hacyc v (.single (hvx_eq ▸ hvx)), .inl hvx⟩
    obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
    have hsj : splitIndex D hacyc hv ≤ i.1 := (splitIndex_le_iff hacyc hv i).mpr (hi ▸ hvx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩, hi⟩
  · intro i hi
    have hsj : splitIndex D hacyc hv ≤ i.1 := (Finset.mem_filter.mp hi).2
    rw [incWeight_def]
    exact ite_eq_right_iff.mpr fun h ↦ ((by omega : ¬ i.1 < splitIndex D hacyc hv) h).elim

theorem inWeightSum_reverse [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (hv_rev : D.reverse.toSimpleGraphInclusive.IsSimplicial v) :
    inWeightSum D.reverse (reverseWeight w) hacyc.reverse hv_rev =
      outWeightSum D w hacyc hv := by
  rw [inWeightSum_eq_sum_adj, outWeightSum_eq_sum_adj]
  rfl

theorem outWeightSum_reverse [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (hv_rev : D.reverse.toSimpleGraphInclusive.IsSimplicial v) :
    outWeightSum D.reverse (reverseWeight w) hacyc.reverse hv_rev =
      inWeightSum D w hacyc hv := by
  rw [outWeightSum_eq_sum_adj, inWeightSum_eq_sum_adj]
  rfl

theorem arcFinset_reverse_card [Fintype V] (D : Digraph V) :
    (arcFinset D.reverse).card = (arcFinset D).card := by
  classical
  refine Finset.card_bij (fun e _ ↦ Prod.swap e) ?_ ?_ ?_
  · intro e he
    rw [mem_arcFinset] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro e he
    rw [mem_arcFinset] at he
    refine ⟨Prod.swap e, ?_, Prod.swap_swap e⟩
    rw [mem_arcFinset]
    exact he

/-- Reverse every dijoin in a compact dijoin packing of `D.reverse` under `reverseWeight w` to
obtain a compact dijoin packing of `D` under `w` with at most as many distinct dijoins. -/
noncomputable def reverseCompactPacking (𝒥_rev : Finset (Set (V × V)))
    (lam_rev : Set (V × V) → ℕ) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) := by
  classical
  let f : Set (V × V) → Set (V × V) := fun J ↦ Prod.swap '' J
  exact (𝒥_rev.image f, fun S ↦ ∑ T ∈ 𝒥_rev with f T = S, lam_rev T)

theorem reverseCompactPacking_spec {D : Digraph V} {w : V × V → ℕ} {τ : ℕ}
    {𝒥_rev : Finset (Set (V × V))} {lam_rev : Set (V × V) → ℕ}
    (hpack : D.reverse.IsCompactDijoinPacking (reverseWeight w) τ 𝒥_rev lam_rev) :
    let res := reverseCompactPacking 𝒥_rev lam_rev
    D.IsCompactDijoinPacking w τ res.1 res.2 ∧ res.1.card ≤ 𝒥_rev.card := by
  classical
  dsimp only [reverseCompactPacking]
  let f : Set (V × V) → Set (V × V) := fun J ↦ Prod.swap '' J
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_image_le⟩
  · intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hpre' : Prod.swap '' T = Prod.swap ⁻¹' T := by
      ext ⟨x, y⟩
      simp
    rw [hpre', ← isDijoin_reverse_iff]
    exact hpack.1 T hT
  · have hsum_eq : (∑ J ∈ 𝒥_rev.image f, ∑ T ∈ 𝒥_rev with f T = J, lam_rev T) =
        ∑ J ∈ 𝒥_rev, lam_rev J :=
      Finset.sum_fiberwise_of_maps_to (s := 𝒥_rev) (t := 𝒥_rev.image f) (g := f)
        (fun T hT ↦ Finset.mem_image.mpr ⟨T, hT, rfl⟩) (f := lam_rev)
    exact hsum_eq.trans hpack.2.1
  · intro e he
    have hsum_f : (∑ S ∈ 𝒥_rev.image f,
          Set.indicator S (fun _ ↦ ∑ T ∈ 𝒥_rev with f T = S, lam_rev T) e) =
        ∑ T ∈ 𝒥_rev, Set.indicator (f T) (fun _ ↦ lam_rev T) e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒥_rev) (t := 𝒥_rev.image f) (g := f)
        (fun T hT ↦ Finset.mem_image.mpr ⟨T, hT, rfl⟩)
        (f := fun T ↦ Set.indicator (f T) (fun _ ↦ lam_rev T) e)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases heS : e ∈ S
      · rw [Set.indicator_of_mem heS, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs with hT_eq
        · rw [Set.indicator_of_mem (hT_eq ▸ heS)]
        · rfl
      · rw [Set.indicator_of_notMem heS]
        refine (Finset.sum_eq_zero fun T hT ↦ ?_).symm
        have heq := (Finset.mem_filter.mp hT).2
        rw [Set.indicator_of_notMem (heq ▸ heS)]
    rw [hsum_f]
    have hswap_ind : (∑ T ∈ 𝒥_rev, Set.indicator (f T) (fun _ ↦ lam_rev T) e) =
        ∑ T ∈ 𝒥_rev, Set.indicator T (fun _ ↦ lam_rev T) (Prod.swap e) := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hiff : e ∈ f T ↔ Prod.swap e ∈ T := by
        rcases e with ⟨x, y⟩
        simp [f]
      simp [Set.indicator_apply, hiff]
    rw [hswap_ind]
    exact hpack.2.2 (Prod.swap e) he

end ConnectednessAndReverseHelpers

/-! ### Recursive Compact Packing Algorithm (`Algorithm 1`) -/

section PackingAlgorithm

/-- Auxiliary recursion for **Algorithm 1** (`packingDijoins`), parametrized by
`n = Fintype.card V`. -/
noncomputable def packingDijoinsAux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (D : Digraph V), (V × V → ℕ) →
        D.IsAcyclic → D.toSimpleGraphInclusive.IsChordal → ℕ →
        Finset (Set (V × V)) × (Set (V × V) → ℕ)
  | 0, _, _, _, _, _, _, _, _, τ =>
    ({∅}, fun S ↦ if S = ∅ then τ else 0)
  | 1, _, _, _, _, _, _, _, _, τ =>
    ({∅}, fun S ↦ if S = ∅ then τ else 0)
  | n + 2, V, _, _, hcard, D, w, hacyc, hchord, τ => by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v : V := Classical.choose hchord.exists_isSimplicial
    have hv : D.toSimpleGraphInclusive.IsSimplicial v :=
      Classical.choose_spec hchord.exists_isSimplicial
    have hcard' : Fintype.card (DeletedVertex V v) = n + 1 := by
      rw [Fintype.card_subtype_compl, hcard]
      simp
    by_cases hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv
    · let D' := deleteVertex D v
      let w' := transferWeight D w hacyc hv
      have hacyc' : D'.IsAcyclic := IsAcyclic.deleteVertex hacyc v
      have hchord' : D'.toSimpleGraphInclusive.IsChordal := by
        rw [toSimpleGraphInclusive_deleteVertex]
        exact hchord.induce {x | x ≠ v}
      let res' := packingDijoinsAux (n + 1) hcard' D' w' hacyc' hchord' τ
      exact mappingBack D w hacyc hv res'.1 res'.2
    · have hv_rev : D.reverse.toSimpleGraphInclusive.IsSimplicial v := by
        simpa [Digraph.toSimpleGraphInclusive_reverse] using hv
      let D'_rev := deleteVertex D.reverse v
      let w'_rev := transferWeight D.reverse (reverseWeight w) hacyc.reverse hv_rev
      have hacyc'_rev : D'_rev.IsAcyclic := IsAcyclic.deleteVertex hacyc.reverse v
      have hchord'_rev : D'_rev.toSimpleGraphInclusive.IsChordal := by
        rw [toSimpleGraphInclusive_deleteVertex, Digraph.toSimpleGraphInclusive_reverse]
        exact hchord.induce {x | x ≠ v}
      let res'_rev := packingDijoinsAux (n + 1) hcard' D'_rev w'_rev hacyc'_rev hchord'_rev τ
      let res_rev := mappingBack D.reverse (reverseWeight w) hacyc.reverse hv_rev
        res'_rev.1 res'_rev.2
      exact reverseCompactPacking res_rev.1 res_rev.2

/-- **Algorithm 1 (`arXiv:2501.10918`, `alg`, `PackingDijoins`)**: constructs a compact dijoin
packing `(𝒥, λ)` of total weight `τ` in an acyclic chordal digraph `(D, w)` by recursively
eliminating simplicial vertices, transferring incident capacities to `N(v)`, and applying
`mappingBack` (`Algorithm 2`). -/
noncomputable def packingDijoins {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    (hchord : D.toSimpleGraphInclusive.IsChordal) (τ : ℕ) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) :=
  packingDijoinsAux (Fintype.card V) rfl D w hacyc hchord τ

private theorem packingDijoinsAux_spec :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (hcard : Fintype.card V = n)
      (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
      (hchord : D.toSimpleGraphInclusive.IsChordal) (τ : ℕ),
      (τ : ℕ∞) ≤ D.minDicutWeight w →
      let res := packingDijoinsAux n hcard D w hacyc hchord τ
      D.IsCompactDijoinPacking w τ res.1 res.2 ∧
      res.1.card ≤ (arcFinset D).card + 1 ∧
      (D.toSimpleGraphInclusive.Connected →
        res.1.card + Fintype.card V ≤ (arcFinset D).card + 2)
  | 0, V, _, _, hcard, D, _w, _, _, τ, _ => by
    dsimp only [packingDijoinsAux]
    refine ⟨⟨?_, ?_, ?_⟩, by simp, fun hconn ↦ ?_⟩
    · intro J hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      let : Subsingleton V := ⟨fun x ↦ (hemp.false x).elim⟩
      refine ⟨Set.empty_subset _, fun U hU ↦ (D.not_isDicutOf_of_subsingleton U hU).elim⟩
    · simp
    · intro e _
      simp
    · obtain ⟨x⟩ := hconn.nonempty
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      omega
  | 1, V, _, _, hcard, D, _w, _, _, τ, _ => by
    dsimp only [packingDijoinsAux]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ ↦ ?_⟩
    · intro J hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨Set.empty_subset _, fun U hU ↦ (D.not_isDicutOf_of_subsingleton U hU).elim⟩
    · simp
    · intro e _
      simp
    · have : ({∅} : Finset (Set (V × V))).card = 1 := Finset.card_singleton ∅
      omega
    · have : ({∅} : Finset (Set (V × V))).card = 1 := Finset.card_singleton ∅
      omega
  | n + 2, V, _, _, hcard, D, w, hacyc, hchord, τ, hτ => by
    dsimp only [packingDijoinsAux]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v : V := Classical.choose hchord.exists_isSimplicial
    have hv : D.toSimpleGraphInclusive.IsSimplicial v :=
      Classical.choose_spec hchord.exists_isSimplicial
    have hcard' : Fintype.card (DeletedVertex V v) = n + 1 := by
      rw [Fintype.card_subtype_compl, hcard]
      simp
    have hne_v : Nonempty {x : V // x ≠ v} := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega)
    by_cases hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv
    · simp only [hsum, ↓reduceDIte]
      let D' := deleteVertex D v
      let w' := transferWeight D w hacyc hv
      have hacyc' : D'.IsAcyclic := IsAcyclic.deleteVertex hacyc v
      have hchord' : D'.toSimpleGraphInclusive.IsChordal := by
        rw [toSimpleGraphInclusive_deleteVertex]
        exact hchord.induce {x | x ≠ v}
      have hτ' : (τ : ℕ∞) ≤ D'.minDicutWeight w' :=
        hτ.trans (le_minDicutWeight_transferWeight hsum)
      obtain ⟨ih_pack, ih_uncond, ih_conn⟩ :=
        packingDijoinsAux_spec (n + 1) hcard' D' w' hacyc' hchord' τ hτ'
      obtain ⟨hmb_pack, hmb_card⟩ := mappingBack_spec hsum hτ ih_pack
      have harc_le : (arcFinset D').card + nbhdCard D v ≤ (arcFinset D).card := by
        convert arcFinset_card_deleteVertex_add_nbhdCard_le D v
      dsimp only [v, D', w'] at hcard' hmb_card harc_le ih_uncond ⊢
      refine ⟨hmb_pack, by omega, fun hconn ↦ ?_⟩
      have hconn' :
          (deleteVertex D
            (Classical.choose hchord.exists_isSimplicial)).toSimpleGraphInclusive.Connected := by
        rw [toSimpleGraphInclusive_deleteVertex]
        exact IsSimplicial.connected_deleteVertex hconn hv hne_v
      have hk_pos : 1 ≤ nbhdCard D (Classical.choose hchord.exists_isSimplicial) :=
        one_le_nbhdCard_of_connected hconn (by omega) _
      have hconn_ih := ih_conn hconn'
      dsimp only [v, D', w'] at hconn_ih
      omega
    · simp only [hsum, ↓reduceDIte]
      have hv_rev : D.reverse.toSimpleGraphInclusive.IsSimplicial v := by
        simpa [Digraph.toSimpleGraphInclusive_reverse] using hv
      have hsum_rev : inWeightSum D.reverse (reverseWeight w) hacyc.reverse hv_rev ≤
          outWeightSum D.reverse (reverseWeight w) hacyc.reverse hv_rev := by
        rw [inWeightSum_reverse D w hacyc hv hv_rev, outWeightSum_reverse D w hacyc hv hv_rev]
        omega
      have hτ_rev : (τ : ℕ∞) ≤ D.reverse.minDicutWeight (reverseWeight w) := by
        rwa [reverse_minDicutWeight_eq]
      let D'_rev := deleteVertex D.reverse v
      let w'_rev := transferWeight D.reverse (reverseWeight w) hacyc.reverse hv_rev
      have hacyc'_rev : D'_rev.IsAcyclic := IsAcyclic.deleteVertex hacyc.reverse v
      have hchord'_rev : D'_rev.toSimpleGraphInclusive.IsChordal := by
        rw [toSimpleGraphInclusive_deleteVertex, Digraph.toSimpleGraphInclusive_reverse]
        exact hchord.induce {x | x ≠ v}
      have hτ'_rev : (τ : ℕ∞) ≤ D'_rev.minDicutWeight w'_rev :=
        hτ_rev.trans (le_minDicutWeight_transferWeight hsum_rev)
      obtain ⟨ih_pack, ih_uncond, ih_conn⟩ :=
        packingDijoinsAux_spec (n + 1) hcard' D'_rev w'_rev hacyc'_rev hchord'_rev τ hτ'_rev
      obtain ⟨hmb_pack, hmb_card⟩ := mappingBack_spec hsum_rev hτ_rev ih_pack
      obtain ⟨hrev_pack, hrev_card⟩ := reverseCompactPacking_spec hmb_pack
      have harc_le_rev : (arcFinset D'_rev).card + nbhdCard D.reverse v ≤
          (arcFinset D.reverse).card := by
        convert arcFinset_card_deleteVertex_add_nbhdCard_le D.reverse v
      rw [arcFinset_reverse_card] at harc_le_rev
      dsimp only [v, D'_rev, w'_rev] at hcard' hrev_card hmb_card harc_le_rev ih_uncond ⊢
      refine ⟨hrev_pack, by omega, fun hconn ↦ ?_⟩
      have hconn_rev : D.reverse.toSimpleGraphInclusive.Connected := by
        rwa [Digraph.toSimpleGraphInclusive_reverse]
      have hconn'_rev :
          (deleteVertex D.reverse
            (Classical.choose hchord.exists_isSimplicial)).toSimpleGraphInclusive.Connected := by
        rw [toSimpleGraphInclusive_deleteVertex]
        exact IsSimplicial.connected_deleteVertex hconn_rev hv_rev hne_v
      have hk_pos : 1 ≤ nbhdCard D.reverse (Classical.choose hchord.exists_isSimplicial) :=
        one_le_nbhdCard_of_connected hconn_rev (by omega) _
      have hconn_ih := ih_conn hconn'_rev
      dsimp only [v, D'_rev, w'_rev] at hconn_ih
      omega

/-- **Algorithm 1 correctness (`arXiv:2501.10918`, `alg`)**: for any finite acyclic chordal
digraph `(D, w)` and `τ ≤ D.minDicutWeight w`, `packingDijoins` produces a valid compact dijoin
packing `(𝒥, λ)` of total multiplicity `τ`. -/
theorem packingDijoins_isCompactDijoinPacking {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    (hchord : D.toSimpleGraphInclusive.IsChordal) {τ : ℕ}
    (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w) :
    let res := packingDijoins D w hacyc hchord τ
    D.IsCompactDijoinPacking w τ res.1 res.2 :=
  (packingDijoinsAux_spec (Fintype.card V) rfl D w hacyc hchord τ hτ).1

/-- **Lemma 6 (`arXiv:2501.10918`, `lemma:support`)**: when the underlying undirected graph of `D`
is connected, the support cardinality `|𝒥|` of the packing produced by `packingDijoins` satisfies
`|𝒥| + n ≤ m + 2` (equivalently, `|𝒥| ≤ m - n + 2`). -/
theorem packingDijoins_support_card_le_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    (hchord : D.toSimpleGraphInclusive.IsChordal) (hconn : D.toSimpleGraphInclusive.Connected)
    {τ : ℕ} (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w) :
    let res := packingDijoins D w hacyc hchord τ
    res.1.card + Fintype.card V ≤ (arcFinset D).card + 2 ∧
    res.1.card ≤ (arcFinset D).card - Fintype.card V + 2 := by
  dsimp only [packingDijoins]
  have h := (packingDijoinsAux_spec (Fintype.card V) rfl D w hacyc hchord τ hτ).2.2 hconn
  exact ⟨h, by omega⟩

/-- Unconditional support cardinality bound for `packingDijoins` on arbitrary (possibly
disconnected) chordal digraphs: `|𝒥| ≤ m + 1`. -/
theorem packingDijoins_support_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V × V → ℕ) (hacyc : D.IsAcyclic)
    (hchord : D.toSimpleGraphInclusive.IsChordal) {τ : ℕ}
    (hτ : (τ : ℕ∞) ≤ D.minDicutWeight w) :
    (packingDijoins D w hacyc hchord τ).1.card ≤ (arcFinset D).card + 1 :=
  (packingDijoinsAux_spec (Fintype.card V) rfl D w hacyc hchord τ hτ).2.1

end PackingAlgorithm

end Papers.arxiv_2501_10918
