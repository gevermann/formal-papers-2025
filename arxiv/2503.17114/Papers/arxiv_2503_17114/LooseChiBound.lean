module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Papers.arxiv_2503_17114.CrownBound3

/-!
# Extremal Bound for Loose `χ`-Cycles (`Theorem \ref{thm-loose-chi-bound}`)

This module proves `thm_loose_chi_bound`: every `3`-uniform linear hypergraph `H` on a finite vertex
type `V` with `#H.edges > Fintype.card V` contains a `LooseChiCycle H`.

The proof takes a minimum-size nonempty edge subset `E₀ ⊆ H.edges` with `#E₀ = #(E₀.biUnion id)`,
establishes minimum degree `≥ 2` and single-edge-deletion connectivity, picks a vertex `w` of
degree `≥ 3` with three incident hyperedges `e₁, e₂, e₃`, shows by a 3-pair component analysis that
at least one pair `{f, f'} ⊂ {e₁, e₂, e₃}` pairs its remaining endpoints inside the connected
components of `primal(H₀ \ {f, f'})`, and converts each walk to an even-length Berge walk by
prepending a 3-step triangle inside its initial hyperedge when its length is odd.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti TauCeti.UniformHypergraph

/-- The subhypergraph of `H` keeping only edges in `E ⊆ H.edges`. -/
private def subHypergraph {k : ℕ} {V : Type*} (H : UniformHypergraph k V)
    (E : Finset (Finset V)) (hE : E ⊆ H.edges) : UniformHypergraph k V where
  edges := E
  edge_card e he := H.edge_card e (hE he)

/-- Convert any walk between two distinct vertices `x ≠ y` in `(subHypergraph H E hE).primalGraph`
(where `f, f' ∉ E`) into an even-length Berge walk of length `2 * ℓ` (`ℓ ≥ 1`) in `H \ {f, f'}`. -/
private theorem exists_even_berge_walk_of_reachable {V : Type*}
    {H : UniformHypergraph 3 V} {E : Finset (Finset V)} {hE : E ⊆ H.edges}
    {f f' : Finset V} (hf : f ∉ E) (hf' : f' ∉ E) {x y : V} (hxy : x ≠ y)
    (hreach : (subHypergraph H E hE).primalGraph.Reachable x y) :
    ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (u : Fin (2 * ℓ + 1) → V) (p : Fin (2 * ℓ) → Finset V),
      u ⟨0, by omega⟩ = x ∧ u ⟨2 * ℓ, by omega⟩ = y ∧
      (∀ r, p r ∈ H.edges) ∧ (∀ r, p r ≠ f) ∧ (∀ r, p r ≠ f') ∧
      (∀ r : Fin (2 * ℓ),
        u ⟨r.val, by omega⟩ ∈ p r ∧ u ⟨r.val + 1, by omega⟩ ∈ p r ∧
          u ⟨r.val, by omega⟩ ≠ u ⟨r.val + 1, by omega⟩) := by
  classical
  obtain ⟨W⟩ := hreach
  have hwalk : ∀ {a b : V} (P : (subHypergraph H E hE).primalGraph.Walk a b),
      ∃ (u : Fin (P.length + 1) → V) (p : Fin P.length → Finset V),
        u ⟨0, by omega⟩ = a ∧ u ⟨P.length, by omega⟩ = b ∧
        (∀ r, p r ∈ E) ∧
        (∀ r : Fin P.length,
          u ⟨r.val, by omega⟩ ∈ p r ∧ u ⟨r.val + 1, by omega⟩ ∈ p r ∧
            u ⟨r.val, by omega⟩ ≠ u ⟨r.val + 1, by omega⟩) := by
    intro a b P
    induction P with
    | @nil a =>
      exact ⟨fun _ => a, Fin.elim0, rfl, rfl, fun r => r.elim0, fun r => r.elim0⟩
    | @cons a b c hadj Q ih =>
      obtain ⟨u, p, hu0, huL, hpE, hinc⟩ := ih
      obtain ⟨hab, e₀, he₀, hae₀, hbe₀⟩ := primalGraph_adj.mp hadj
      let u' : Fin ((SimpleGraph.Walk.cons hadj Q).length + 1) → V := fun i =>
        if h : i.val = 0 then a
        else u ⟨i.val - 1, by
          have := i.isLt; simp only [SimpleGraph.Walk.length_cons] at this; omega⟩
      let p' : Fin (SimpleGraph.Walk.cons hadj Q).length → Finset V := fun r =>
        if h : r.val = 0 then e₀
        else p ⟨r.val - 1, by
          have := r.isLt; simp only [SimpleGraph.Walk.length_cons] at this; omega⟩
      refine ⟨u', p', by simp [u'], ?_, fun r => ?_, fun r => ?_⟩
      · dsimp only [u']
        rw [dite_eq_right fun h => by simp only [SimpleGraph.Walk.length_cons] at h; omega]
        convert huL using 2
        exact Fin.ext (by simp only [SimpleGraph.Walk.length_cons]; omega)
      · dsimp only [p']; split_ifs with h
        · exact he₀
        · exact hpE _
      · dsimp only [u', p']
        rcases r with ⟨r, hr⟩
        simp only [SimpleGraph.Walk.length_cons] at hr
        cases r with
        | zero =>
          simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel, hu0]
          exact ⟨hae₀, hbe₀, hab⟩
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact hinc ⟨r, by omega⟩
  obtain ⟨u, p, hu0, huL, hpE, hinc⟩ := hwalk W
  have hL_pos : 1 ≤ W.length := by
    cases h : W.length with
    | zero =>
      exfalso
      have h0 : (⟨0, by omega⟩ : Fin (W.length + 1)) = ⟨W.length, by omega⟩ := Fin.ext h.symm
      exact hxy (hu0.symm.trans ((congrArg u h0).trans huL))
    | succ _ => omega
  rcases Nat.even_or_odd W.length with ⟨ℓ, hℓ_eq⟩ | ⟨ℓ, hℓ_eq⟩
  · have hℓ1 : 1 ≤ ℓ := by omega
    have h2 : W.length = 2 * ℓ := by omega
    refine ⟨ℓ, hℓ1, fun i => u ⟨i.val, by omega⟩, fun r => p ⟨r.val, by omega⟩,
      hu0, ?_, fun r => hE (hpE _), fun r h => hf (h ▸ hpE _), fun r h => hf' (h ▸ hpE _),
      fun r => hinc ⟨r.val, by omega⟩⟩
    dsimp only
    have : (⟨2 * ℓ, by omega⟩ : Fin (W.length + 1)) = ⟨W.length, by omega⟩ := Fin.ext h2.symm
    rw [this]; exact huL
  · let e₀ := p ⟨0, by omega⟩
    have he₀E : e₀ ∈ E := hpE ⟨0, by omega⟩
    have h0inc := hinc ⟨0, by omega⟩
    rw [hu0] at h0inc
    let u₁ := u ⟨1, by omega⟩
    obtain ⟨a, b, hab, hax, hbx, he₀_eq⟩ :=
      exists_pair_of_card_three_mem (H.edge_card e₀ (hE he₀E)) h0inc.1
    obtain ⟨z, hz_mem, hzx, hzu1⟩ : ∃ z ∈ e₀, z ≠ x ∧ z ≠ u₁ := by
      have hu1_in : u₁ ∈ e₀ := h0inc.2.1
      rw [he₀_eq, mem_insert, mem_insert, mem_singleton] at hu1_in
      rcases hu1_in with h | h | h
      · exact (h0inc.2.2 h.symm).elim
      · exact ⟨b, by rw [he₀_eq]; simp, hbx, by rw [h]; exact hab.symm⟩
      · exact ⟨a, by rw [he₀_eq]; simp, hax, by rw [h]; exact hab⟩
    let ℓ' := ℓ + 2
    have hlen : 2 * ℓ' = W.length + 3 := by omega
    let u' : Fin (2 * ℓ' + 1) → V := fun i =>
      if h0 : i.val = 0 then x
      else if h1 : i.val = 1 then u₁
      else if h2 : i.val = 2 then z
      else u ⟨i.val - 3, by omega⟩
    let p' : Fin (2 * ℓ') → Finset V := fun r =>
      if h : r.val < 3 then e₀ else p ⟨r.val - 3, by omega⟩
    refine ⟨ℓ', by omega, u', p', by simp [u'], ?_, fun r => ?_, fun r => ?_, fun r => ?_,
      fun r => ?_⟩
    · dsimp only [u']
      have h0 : 2 * ℓ' ≠ 0 := by omega
      have h1 : 2 * ℓ' ≠ 1 := by omega
      have h2 : 2 * ℓ' ≠ 2 := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      convert huL using 2
      exact Fin.ext (by dsimp only; omega)
    · dsimp only [p']; split_ifs
      · exact hE he₀E
      · exact hE (hpE _)
    · dsimp only [p']; split_ifs
      · exact fun h => hf (h ▸ he₀E)
      · exact fun h => hf (h ▸ hpE _)
    · dsimp only [p']; split_ifs
      · exact fun h => hf' (h ▸ he₀E)
      · exact fun h => hf' (h ▸ hpE _)
    · rcases r with ⟨r, hr⟩
      dsimp only [u', p']
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.ofNat_pos, ↓reduceDIte, zero_add, one_ne_zero, ne_eq]
        exact ⟨h0inc.1, h0inc.2.1, h0inc.2.2⟩
      · by_cases hr1 : r = 1
        · subst hr1
          simp only [Nat.one_lt_ofNat, ↓reduceDIte, one_ne_zero, Nat.reduceAdd,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ne_eq]
          exact ⟨h0inc.2.1, hz_mem, hzu1.symm⟩
        · by_cases hr2 : r = 2
          · subst hr2
            simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
              show (2 : ℕ) < 3 by decide, show (2 + 1 : ℕ) ≠ 0 by decide,
              show (2 + 1 : ℕ) ≠ 1 by decide, show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceDIte]
            have h0eq : (⟨2 + 1 - 3, by omega⟩ : Fin (W.length + 1)) = ⟨0, by omega⟩ :=
              Fin.ext rfl
            rw [h0eq, hu0]
            exact ⟨hz_mem, h0inc.1, hzx⟩
          · have hr3 : ¬(r < 3) := by omega
            have hr1' : r + 1 ≠ 0 := by omega
            have hr2' : r + 1 ≠ 1 := by omega
            have hr3' : r + 1 ≠ 2 := by omega
            simp only [hr0, hr1, hr2, hr3, hr1', hr2', hr3', ↓reduceDIte]
            have hsub : (⟨r + 1 - 3, by omega⟩ : Fin (W.length + 1)) =
                ⟨(r - 3) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hsub]
            exact hinc ⟨r - 3, by omega⟩

/-- Count connected components of `(subHypergraph H E hE).primalGraph` on `V₀` when every vertex of
`V₀` is covered by `E` and every proper nonempty subset `E' ⊂ E₀` has `#E' < #(E'.biUnion id)`. -/
private theorem card_components_le_of_minimal {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {E₀ : Finset (Finset V)} (hE₀ : E₀ ⊆ H.edges)
    (hmin : ∀ E' : Finset (Finset V), E' ⊂ E₀ → E'.Nonempty → #E' < #(E'.biUnion id))
    (hEq : #E₀ = #(E₀.biUnion id))
    {E : Finset (Finset V)} (hE_sub : E ⊂ E₀) (hcov : E₀.biUnion id ⊆ E.biUnion id)
    [DecidableRel (subHypergraph H E (hE_sub.subset.trans hE₀)).primalGraph.Reachable] :
    let G := (subHypergraph H E (hE_sub.subset.trans hE₀)).primalGraph;
    let comps := (E₀.biUnion id).image fun v => (E₀.biUnion id).filter fun w => G.Reachable v w;
    #comps ≤ #E₀ - #E := by
  classical
  intro G comps
  let V₀ := E₀.biUnion id
  have hV₀_eq : V₀ = E.biUnion id :=
    subset_antisymm hcov (biUnion_subset_biUnion_of_subset_left _ hE_sub.subset)
  let edgesIn (C : Finset V) : Finset (Finset V) := E.filter fun e => e ⊆ C
  have hpw_C : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC1 C₂ hC2 hne
    obtain ⟨v₁, hv1, rfl⟩ := mem_image.mp hC1
    obtain ⟨v₂, hv2, rfl⟩ := mem_image.mp hC2
    change Disjoint _ _
    rw [disjoint_left]; intro w hw1 hw2
    apply hne
    ext z
    dsimp only [id_eq] at hw1 hw2
    simp only [mem_filter] at hw1 hw2 ⊢
    exact ⟨fun ⟨hz, hr⟩ => ⟨hz, hw2.2.trans (hw1.2.symm.trans hr)⟩,
      fun ⟨hz, hr⟩ => ⟨hz, hw1.2.trans (hw2.2.symm.trans hr)⟩⟩
  have hcov_V : comps.biUnion id = V₀ := by
    ext v
    simp only [comps, mem_biUnion, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hv⟩; exact (mem_filter.mp hv).1
    · intro hv
      exact ⟨V₀.filter (fun w => G.Reachable v w), ⟨v, mem_biUnion.mp hv, rfl⟩,
        mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩⟩
  have hsum_V : ∑ C ∈ comps, #C = #V₀ := by
    change ∑ C ∈ comps, #(id C) = #V₀
    rw [← card_biUnion hpw_C, hcov_V]
  have hC_prop : ∀ C ∈ comps, (edgesIn C).Nonempty ∧ (edgesIn C).biUnion id = C := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hC
    have hsub_C : (edgesIn (V₀.filter fun w => G.Reachable v w)).biUnion id =
        V₀.filter fun w => G.Reachable v w := by
      ext w
      simp only [edgesIn, mem_biUnion, mem_filter, id_eq]
      constructor
      · rintro ⟨e, ⟨_, heC⟩, hwe⟩
        exact mem_filter.mp (heC hwe)
      · rintro ⟨hwV, hvw⟩
        have hwE : w ∈ E.biUnion id := hcov hwV
        obtain ⟨e, heE, hwe⟩ := mem_biUnion.mp hwE
        refine ⟨e, ⟨heE, fun z hze => ?_⟩, hwe⟩
        have hzV : z ∈ V₀ := hV₀_eq ▸ mem_biUnion.mpr ⟨e, heE, hze⟩
        refine mem_filter.mpr ⟨hzV, ?_⟩
        by_cases hzw : w = z
        · exact hzw ▸ hvw
        · exact hvw.trans
            (SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hzw, e, heE, hwe, hze⟩))
    have hne_E : (edgesIn (V₀.filter fun w => G.Reachable v w)).Nonempty := by
      have hv_in : v ∈ (edgesIn (V₀.filter fun w => G.Reachable v w)).biUnion id := by
        rw [hsub_C]; exact mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
      obtain ⟨e, he, _⟩ := mem_biUnion.mp hv_in
      exact ⟨e, he⟩
    exact ⟨hne_E, hsub_C⟩
  have hpw_E : (comps : Set (Finset V)).PairwiseDisjoint edgesIn := by
    intro C₁ hC1 C₂ hC2 hne
    change Disjoint (edgesIn C₁) (edgesIn C₂)
    rw [disjoint_left]; intro e he1 he2
    have h1 := (mem_filter.mp he1).2
    have h2 := (mem_filter.mp he2).2
    obtain ⟨u, hu⟩ := card_pos.mp (by
      rw [H.edge_card e (hE_sub.subset.trans hE₀ (mem_filter.mp he1).1)]; omega : 0 < #e)
    exact disjoint_left.mp (hpw_C hC1 hC2 hne) (h1 hu) (h2 hu)
  have hcov_E : comps.biUnion edgesIn = E := by
    ext e
    simp only [mem_biUnion, edgesIn, mem_filter]
    constructor
    · rintro ⟨_, _, heE, _⟩; exact heE
    · intro heE
      obtain ⟨v, hv⟩ := card_pos.mp (by
        rw [H.edge_card e (hE_sub.subset.trans hE₀ heE)]; omega : 0 < #e)
      have hvV : v ∈ V₀ := hV₀_eq ▸ mem_biUnion.mpr ⟨e, heE, hv⟩
      refine ⟨V₀.filter (fun w => G.Reachable v w), mem_image_of_mem _ hvV, heE, fun z hze => ?_⟩
      have hzV : z ∈ V₀ := hV₀_eq ▸ mem_biUnion.mpr ⟨e, heE, hze⟩
      refine mem_filter.mpr ⟨hzV, ?_⟩
      by_cases hvz : v = z
      · exact hvz ▸ SimpleGraph.Reachable.refl v
      · exact SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hvz, e, heE, hv, hze⟩)
  have hsum_E : ∑ C ∈ comps, #(edgesIn C) = #E := by
    rw [← card_biUnion hpw_E, hcov_E]
  have hlt : ∀ C ∈ comps, #(edgesIn C) + 1 ≤ #C := by
    intro C hC
    obtain ⟨hne, hbi⟩ := hC_prop C hC
    have hssub : edgesIn C ⊂ E₀ := (filter_subset _ _).trans_ssubset hE_sub
    have := hmin (edgesIn C) hssub hne
    rw [hbi] at this
    omega
  have htot : ∑ C ∈ comps, (#(edgesIn C) + 1) ≤ ∑ C ∈ comps, #C := sum_le_sum hlt
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hsum_E, hsum_V, ← hEq] at htot
  omega

/-- **Theorem (`thm-loose-chi-bound`)**: Every `3`-uniform linear hypergraph `H` on a finite vertex
type `V` with `#H.edges > Fintype.card V` contains a `LooseChiCycle H`. -/
theorem thm_loose_chi_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (hlin : H.IsLinear) (hm : Fintype.card V < #H.edges) :
    Nonempty (LooseChiCycle H) := by
  classical
  have hex_good : ∃ n : ℕ, ∃ E₀ ⊆ H.edges, E₀.Nonempty ∧ #(E₀.biUnion id) ≤ #E₀ ∧ #E₀ = n := by
    refine ⟨#H.edges, H.edges, Subset.rfl, card_pos.mp (by omega), ?_, rfl⟩
    exact (card_le_univ _).trans (by omega)
  let m₀ := Nat.find hex_good
  obtain ⟨E₀, hE₀, hE₀_ne, hE₀_le, hE₀_card⟩ := Nat.find_spec hex_good
  have hmin : ∀ E' : Finset (Finset V), E' ⊂ E₀ → E'.Nonempty → #E' < #(E'.biUnion id) := by
    intro E' hss hne
    by_contra h
    push Not at h
    have hlt : #E' < m₀ := by dsimp only [m₀]; rw [← hE₀_card]; exact card_lt_card hss
    exact Nat.find_min hex_good hlt ⟨E', hss.subset.trans hE₀, hne, h, rfl⟩
  let V₀ := E₀.biUnion id
  have hE₀_ge2 : 2 ≤ #E₀ := by
    by_contra hlt
    have h1 : #E₀ = 1 := by have := hE₀_ne.card_pos; omega
    obtain ⟨e, rfl⟩ := card_eq_one.mp h1
    have hc : #(Finset.biUnion ({e} : Finset (Finset V)) id) = 3 := by
      simp [H.edge_card e (hE₀ (mem_singleton_self e))]
    omega
  have hEq : #E₀ = #V₀ := by
    refine le_antisymm ?_ hE₀_le
    by_contra hgt
    obtain ⟨e, he⟩ := hE₀_ne
    have hne' : (E₀.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he]; omega)
    have hlt := hmin (E₀.erase e) (erase_ssubset he) hne'
    have hsub : ((E₀.erase e).biUnion id) ⊆ V₀ :=
      biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
    have hcard_er : #(E₀.erase e) = #E₀ - 1 := card_erase_of_mem he
    have := card_le_card hsub
    omega
  let H₀ := subHypergraph H E₀ hE₀
  have hH₀_lin : H₀.IsLinear := hlin.of_edges_subset hE₀
  have hdeg_ge2 : ∀ v ∈ V₀, 2 ≤ H₀.degree v := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
    by_contra hlt
    have hdeg1 : H₀.degree v = 1 := by
      have hpos : 1 ≤ H₀.degree v := by
        rw [degree_def]; exact card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩⟩
      omega
    have hv_not : v ∉ (E₀.erase e).biUnion id := by
      intro hmem
      obtain ⟨e', he', hve'⟩ := mem_biUnion.mp hmem
      obtain ⟨hne', he'0⟩ := mem_erase.mp he'
      have hsub2 : ({e, e'} : Finset (Finset V)) ⊆ H₀.incEdges v := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_incEdges_iff.mpr ⟨by assumption, by assumption⟩
      have h2 := card_le_card hsub2
      rw [card_pair hne'.symm, ← degree_def] at h2
      omega
    have hsub_er : (E₀.erase e).biUnion id ⊆ V₀.erase v := fun u hu =>
      mem_erase.mpr ⟨fun h => hv_not (h ▸ hu),
        biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _) hu⟩
    have hne' : (E₀.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he]; omega)
    have hmin' := hmin (E₀.erase e) (erase_ssubset he) hne'
    have hle := card_le_card hsub_er
    rw [card_erase_of_mem he] at hmin'
    rw [card_erase_of_mem hv] at hle
    omega
  have hconn1 : ∀ e ∈ E₀, ∀ u ∈ V₀, ∀ v ∈ V₀,
      (subHypergraph H (E₀.erase e) ((erase_subset e E₀).trans hE₀)).primalGraph.Reachable u v := by
    intro e he u hu v hv
    have hcov : V₀ ⊆ (E₀.erase e).biUnion id := by
      intro x hx
      have h2 := hdeg_ge2 x hx
      rw [degree_def] at h2
      have hpos : 0 < #((H₀.incEdges x).erase e) := by
        by_cases hxe : e ∈ H₀.incEdges x
        · rw [card_erase_of_mem hxe]; omega
        · rw [erase_eq_of_notMem hxe]; omega
      obtain ⟨e', he'⟩ := card_pos.mp hpos
      obtain ⟨hne', he'inc⟩ := mem_erase.mp he'
      obtain ⟨he'0, hxe'⟩ := mem_incEdges_iff.mp he'inc
      exact mem_biUnion.mpr ⟨e', mem_erase.mpr ⟨hne', he'0⟩, hxe'⟩
    have hc := card_components_le_of_minimal hE₀ hmin hEq (erase_ssubset he) hcov
    rw [card_erase_of_mem he] at hc
    let G1 := (subHypergraph H (E₀.erase e) ((erase_subset e E₀).trans hE₀)).primalGraph
    have hcard1 : #(V₀.image fun a => V₀.filter fun b => G1.Reachable a b) ≤ 1 := by
      dsimp only [V₀, G1] at hc ⊢; omega
    have hu_mem : V₀.filter (fun b => G1.Reachable u b) ∈
        V₀.image (fun a => V₀.filter fun b => G1.Reachable a b) := mem_image_of_mem _ hu
    have hv_mem : V₀.filter (fun b => G1.Reachable v b) ∈
        V₀.image (fun a => V₀.filter fun b => G1.Reachable a b) := mem_image_of_mem _ hv
    have heqC : V₀.filter (fun b => G1.Reachable u b) = V₀.filter (fun b => G1.Reachable v b) :=
      card_le_one.mp hcard1 _ hu_mem _ hv_mem
    have hv_in : v ∈ V₀.filter (fun b => G1.Reachable u b) := by
      rw [heqC]; exact mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
    exact (mem_filter.mp hv_in).2
  have hex_w : ∃ w ∈ V₀, 3 ≤ H₀.degree w := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ v ∈ V₀, H₀.degree v ≤ 2 * #V₀ := by
      calc ∑ v ∈ V₀, H₀.degree v
          ≤ ∑ _v ∈ V₀, 2 := sum_le_sum fun v hv => by have := hall v hv; omega
        _ = 2 * #V₀ := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum_eq : ∑ v ∈ V₀, H₀.degree v = 3 * #E₀ := by
      have h1 : ∑ v ∈ V₀, H₀.degree v = ∑ e ∈ E₀, #e := by
        have hL : ∑ v ∈ V₀, H₀.degree v = ∑ v ∈ V₀, ∑ e ∈ E₀, if v ∈ e then 1 else 0 :=
          sum_congr rfl fun v _ => by
            rw [degree_def, ← sum_filter, sum_const, smul_eq_mul, mul_one]
            congr 1; ext e; simp [H₀, subHypergraph, mem_incEdges_iff]
        rw [hL, sum_comm]
        refine sum_congr rfl fun e he => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨e, he, h⟩, h⟩⟩
      rw [h1, sum_congr rfl fun e he => H.edge_card e (hE₀ he), sum_const, smul_eq_mul, mul_comm]
    have hV0_pos : 0 < #V₀ := by omega
    omega
  obtain ⟨w, hwV, hdw3⟩ := hex_w
  rw [degree_def] at hdw3
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ :
      ∃ e₁ ∈ H₀.incEdges w, ∃ e₂ ∈ H₀.incEdges w, ∃ e₃ ∈ H₀.incEdges w,
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    obtain ⟨e₁, he₁⟩ := card_pos.mp (by omega : 0 < #(H₀.incEdges w))
    obtain ⟨e₂, he₂'⟩ := card_pos.mp (by rw [card_erase_of_mem he₁]; omega :
      0 < #((H₀.incEdges w).erase e₁))
    obtain ⟨h21, he₂⟩ := mem_erase.mp he₂'
    obtain ⟨e₃, he₃'⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h21, he₂⟩), card_erase_of_mem he₁]; omega :
      0 < #(((H₀.incEdges w).erase e₁).erase e₂))
    obtain ⟨h32, he₃''⟩ := mem_erase.mp he₃'
    obtain ⟨h31, he₃⟩ := mem_erase.mp he₃''
    exact ⟨e₁, he₁, e₂, he₂, e₃, he₃, h21.symm, h31.symm, h32.symm⟩
  obtain ⟨he1_0, hwe1⟩ := mem_incEdges_iff.mp he₁
  obtain ⟨he2_0, hwe2⟩ := mem_incEdges_iff.mp he₂
  obtain ⟨he3_0, hwe3⟩ := mem_incEdges_iff.mp he₃
  obtain ⟨a₁, a₂, ha12, ha1w, ha2w, he1_eq⟩ :=
    exists_pair_of_card_three_mem (H.edge_card e₁ (hE₀ he1_0)) hwe1
  obtain ⟨b₁, b₂, hb12, hb1w, hb2w, he2_eq⟩ :=
    exists_pair_of_card_three_mem (H.edge_card e₂ (hE₀ he2_0)) hwe2
  obtain ⟨c₁, c₂, hc12, hc1w, hc2w, he3_eq⟩ :=
    exists_pair_of_card_three_mem (H.edge_card e₃ (hE₀ he3_0)) hwe3
  have hmkChi : ∀ {f f' : Finset V} {x₁ x₂ y₁ y₂ : V},
      f ∈ E₀ → f' ∈ E₀ → f ≠ f' →
      f = {w, x₁, x₂} → f' = {w, y₁, y₂} →
      x₁ ≠ x₂ → y₁ ≠ y₂ → w ≠ x₁ → w ≠ x₂ → w ≠ y₁ → w ≠ y₂ →
      let Erem := (E₀.erase f).erase f'
      let G := (subHypergraph H Erem
        ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
      G.Reachable x₁ y₁ → G.Reachable x₂ y₂ → Nonempty (LooseChiCycle H) := by
    intro f f' x₁ x₂ y₁ y₂ hf hf' hff' hfeq hf'eq hx12 hy12 hwx1 hwx2 hwy1 hwy2 Erem G hr1 hr2
    have hxy1 : x₁ ≠ y₁ := fun heq => hff' (hH₀_lin.eq_of_mem_of_ne hwx1.symm hf hf'
      (by rw [hfeq]; simp) (by rw [hfeq]; simp) (by rw [hf'eq, heq]; simp) (by rw [hf'eq]; simp))
    have hxy2 : x₂ ≠ y₂ := fun heq => hff' (hH₀_lin.eq_of_mem_of_ne hwx2.symm hf hf'
      (by rw [hfeq]; simp) (by rw [hfeq]; simp) (by rw [hf'eq, heq]; simp) (by rw [hf'eq]; simp))
    have hf_not : f ∉ Erem := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
    have hf'_not : f' ∉ Erem := fun h => (mem_erase.mp h).1 rfl
    obtain ⟨ℓ₁, hℓ₁, u, p, hu0, huL, hpM, hpf, hpf', hpI⟩ :=
      exists_even_berge_walk_of_reachable hf_not hf'_not hxy1 hr1
    obtain ⟨ℓ₂, hℓ₂, v, q, hv0, hvL, hqM, hqf, hqf', hqI⟩ :=
      exists_even_berge_walk_of_reachable hf_not hf'_not hxy2 hr2
    exact ⟨⟨f, f', hE₀ hf, hE₀ hf', hff', w, x₁, x₂, y₁, y₂, hfeq, hf'eq, hx12, hy12,
      hwx1, hwx2, hwy1, hwy2, ℓ₁, hℓ₁, u, p, hu0, huL, hpM, hpf, hpf', hpI,
      ℓ₂, hℓ₂, v, q, hv0, hvL, hqM, hqf, hqf', hqI⟩⟩
  have htwo_comp : ∀ {f f' e_rem : Finset V},
      f ∈ E₀ → f' ∈ E₀ → e_rem ∈ E₀ → w ∈ f → w ∈ f' → w ∈ e_rem →
      f ≠ f' → f ≠ e_rem → f' ≠ e_rem →
      let Erem := (E₀.erase f).erase f'
      let G := (subHypergraph H Erem
        ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
      (∀ u ∈ V₀, ∀ v ∈ V₀, ¬G.Reachable w u → ¬G.Reachable w v → G.Reachable u v) ∧
      (∀ z ∈ V₀, ¬G.Reachable w z →
        (∃ x ∈ f, G.Reachable z x) ∧ (∃ y ∈ f', G.Reachable z y)) := by
    intro f f' e_rem hf hf' her hwf hwf' hwer hff' hfe hf'e Erem G
    have hErem_ss : Erem ⊂ E₀ := (erase_subset _ _).trans_ssubset (erase_ssubset hf)
    have hcov : V₀ ⊆ Erem.biUnion id := by
      intro x hx
      by_cases hxw : x = w
      · subst hxw
        exact mem_biUnion.mpr
          ⟨e_rem, mem_erase.mpr ⟨hf'e.symm, mem_erase.mpr ⟨hfe.symm, her⟩⟩, hwer⟩
      · have h2 := hdeg_ge2 x hx
        rw [degree_def] at h2
        have hnotboth : ¬(x ∈ f ∧ x ∈ f') := fun ⟨hxf, hxf'⟩ =>
          hff' (hH₀_lin.eq_of_mem_of_ne hxw hf hf' hxf hwf hxf' hwf')
        have hpos : 0 < #(((H₀.incEdges x).erase f).erase f') := by
          by_cases hxf : f ∈ H₀.incEdges x
          · have hxf' : f' ∉ H₀.incEdges x := fun h =>
              hnotboth ⟨(mem_incEdges_iff.mp hxf).2, (mem_incEdges_iff.mp h).2⟩
            rw [erase_eq_of_notMem (fun h => hxf' (mem_of_mem_erase h)), card_erase_of_mem hxf]
            omega
          · rw [erase_eq_of_notMem hxf]
            by_cases hxf' : f' ∈ H₀.incEdges x
            · rw [card_erase_of_mem hxf']; omega
            · rw [erase_eq_of_notMem hxf']; omega
        obtain ⟨e', he'⟩ := card_pos.mp hpos
        obtain ⟨hne', he''⟩ := mem_erase.mp he'
        obtain ⟨hne, he'inc⟩ := mem_erase.mp he''
        obtain ⟨he'0, hxe'⟩ := mem_incEdges_iff.mp he'inc
        exact mem_biUnion.mpr ⟨e', mem_erase.mpr ⟨hne', mem_erase.mpr ⟨hne, he'0⟩⟩, hxe'⟩
    have hc := card_components_le_of_minimal hE₀ hmin hEq hErem_ss hcov
    have hcard_Erem : #Erem = #E₀ - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hff'.symm, hf'⟩), card_erase_of_mem hf]; omega
    have hle2 : #(V₀.image fun a => V₀.filter fun b => G.Reachable a b) ≤ 2 := by
      dsimp only [V₀, G] at hc ⊢
      rw [hcard_Erem] at hc
      have hE0_ge3 : 3 ≤ #E₀ := by
        have hsub3 : ({f, f', e_rem} : Finset (Finset V)) ⊆ E₀ := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hff', hfe]), card_pair hf'e] at h3
        exact h3
      omega
    have h2comp : ∀ u ∈ V₀, ∀ v ∈ V₀, ¬G.Reachable w u → ¬G.Reachable w v → G.Reachable u v := by
      intro u hu v hv hwu hwv
      let Cw := V₀.filter fun b => G.Reachable w b
      let Cu := V₀.filter fun b => G.Reachable u b
      let Cv := V₀.filter fun b => G.Reachable v b
      have hCw_ne_Cu : Cw ≠ Cu := fun heq => hwu (by
        have : u ∈ Cw := by rw [heq]; exact mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
        exact (mem_filter.mp this).2)
      have hCw_ne_Cv : Cw ≠ Cv := fun heq => hwv (by
        have : v ∈ Cw := by rw [heq]; exact mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
        exact (mem_filter.mp this).2)
      have hCu_eq_Cv : Cu = Cv := by
        by_contra hne
        have hsub3 : ({Cw, Cu, Cv} : Finset (Finset V)) ⊆
            V₀.image fun a => V₀.filter fun b => G.Reachable a b := by
          intro C hC; simp only [mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl <;> exact mem_image_of_mem _ (by assumption)
        have h3 := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hCw_ne_Cu, hCw_ne_Cv]), card_pair hne] at h3
        omega
      have hv_in : v ∈ Cu := by
        rw [hCu_eq_Cv]; exact mem_filter.mpr ⟨hv, SimpleGraph.Reachable.refl v⟩
      exact (mem_filter.mp hv_in).2
    refine ⟨h2comp, fun z hz hwz => ⟨?_, ?_⟩⟩
    · by_contra hnone
      push Not at hnone
      have hreach' := hconn1 f' hf' w hwV z hz
      obtain ⟨W⟩ := hreach'
      have hstay : ∀ {a b : V}
          (P : (subHypergraph H (E₀.erase f') ((erase_subset _ _).trans hE₀)).primalGraph.Walk a b),
          G.Reachable w a → G.Reachable w b := by
        intro a b P
        induction P with
        | nil => exact id
        | @cons a b c hadj _ ih =>
          intro hwa
          apply ih
          obtain ⟨hab, e, he_er, hae, hbe⟩ := primalGraph_adj.mp hadj
          by_cases hef : e = f
          · rw [hef] at hbe
            have hbV : b ∈ V₀ := mem_biUnion.mpr ⟨f, hf, hbe⟩
            by_contra hnwb
            exact hnone b hbe (h2comp z hz b hbV hwz hnwb)
          · have heErem : e ∈ Erem := by
              obtain ⟨hne', he0⟩ := mem_erase.mp he_er
              exact mem_erase.mpr ⟨hne', mem_erase.mpr ⟨hef, he0⟩⟩
            exact hwa.trans
              (SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hab, e, heErem, hae, hbe⟩))
      exact hwz (hstay W (SimpleGraph.Reachable.refl w))
    · by_contra hnone
      push Not at hnone
      have hreach' := hconn1 f hf w hwV z hz
      obtain ⟨W⟩ := hreach'
      have hstay : ∀ {a b : V}
          (P : (subHypergraph H (E₀.erase f) ((erase_subset _ _).trans hE₀)).primalGraph.Walk a b),
          G.Reachable w a → G.Reachable w b := by
        intro a b P
        induction P with
        | nil => exact id
        | @cons a b c hadj _ ih =>
          intro hwa
          apply ih
          obtain ⟨hab, e, he_er, hae, hbe⟩ := primalGraph_adj.mp hadj
          by_cases hef' : e = f'
          · rw [hef'] at hbe
            have hbV : b ∈ V₀ := mem_biUnion.mpr ⟨f', hf', hbe⟩
            by_contra hnwb
            exact hnone b hbe (h2comp z hz b hbV hwz hnwb)
          · have heErem : e ∈ Erem := mem_erase.mpr ⟨hef', he_er⟩
            exact hwa.trans
              (SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hab, e, heErem, hae, hbe⟩))
      exact hwz (hstay W (SimpleGraph.Reachable.refl w))
  let E12 := (E₀.erase e₁).erase e₂
  let G12 := (subHypergraph H E12
    ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
  have ⟨h12_2c, h12_hit⟩ := htwo_comp he1_0 he2_0 he3_0 hwe1 hwe2 hwe3 h12 h13 h23
  have ha1V : a₁ ∈ V₀ := mem_biUnion.mpr ⟨e₁, he1_0, by rw [he1_eq]; simp⟩
  have ha2V : a₂ ∈ V₀ := mem_biUnion.mpr ⟨e₁, he1_0, by rw [he1_eq]; simp⟩
  have hb1V : b₁ ∈ V₀ := mem_biUnion.mpr ⟨e₂, he2_0, by rw [he2_eq]; simp⟩
  have hb2V : b₂ ∈ V₀ := mem_biUnion.mpr ⟨e₂, he2_0, by rw [he2_eq]; simp⟩
  have hunbal : ∀ {f f' e_rem : Finset V} {x₁ x₂ y₁ y₂ z₁ z₂ : V},
      f ∈ E₀ → f' ∈ E₀ → e_rem ∈ E₀ →
      f ≠ f' → f ≠ e_rem → f' ≠ e_rem →
      f = {w, x₁, x₂} → f' = {w, y₁, y₂} → e_rem = {w, z₁, z₂} →
      x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ →
      w ≠ x₁ → w ≠ x₂ → w ≠ y₁ → w ≠ y₂ → w ≠ z₁ → w ≠ z₂ →
      let Gff' := (subHypergraph H ((E₀.erase f).erase f')
        ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
      ¬Gff'.Reachable w x₁ → Gff'.Reachable w x₂ →
      ¬Gff'.Reachable w y₁ → ¬Gff'.Reachable w y₂ →
      Nonempty (LooseChiCycle H) := by
    intro f f' e_rem x₁ x₂ y₁ y₂ z₁ z₂ hf hf' her hff' hfe hf'e hfeq hf'eq hereq
      hx12 hy12 hz12 hwx1 hwx2 hwy1 hwy2 hwz1 hwz2 Gff' hnx1 _ hny1 hny2
    have hwf : w ∈ f := by rw [hfeq]; simp
    have hwf' : w ∈ f' := by rw [hf'eq]; simp
    have hwer : w ∈ e_rem := by rw [hereq]; simp
    have hx1V : x₁ ∈ V₀ := mem_biUnion.mpr ⟨f, hf, by rw [hfeq]; simp⟩
    have hx2V : x₂ ∈ V₀ := mem_biUnion.mpr ⟨f, hf, by rw [hfeq]; simp⟩
    have hy1V : y₁ ∈ V₀ := mem_biUnion.mpr ⟨f', hf', by rw [hf'eq]; simp⟩
    have hy2V : y₂ ∈ V₀ := mem_biUnion.mpr ⟨f', hf', by rw [hf'eq]; simp⟩
    have hz1V : z₁ ∈ V₀ := mem_biUnion.mpr ⟨e_rem, her, by rw [hereq]; simp⟩
    have hz2V : z₂ ∈ V₀ := mem_biUnion.mpr ⟨e_rem, her, by rw [hereq]; simp⟩
    have ⟨hff'_2c, _⟩ := htwo_comp hf hf' her hwf hwf' hwer hff' hfe hf'e
    let Gfe := (subHypergraph H ((E₀.erase f).erase e_rem)
      ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
    let Gf'e := (subHypergraph H ((E₀.erase f').erase e_rem)
      ((erase_subset _ _).trans ((erase_subset _ _).trans hE₀))).primalGraph
    have hC2_in_Gfe :
        ∀ {u v : V}, ¬Gff'.Reachable w u → Gff'.Reachable u v → Gfe.Reachable u v := by
      intro u v hnu hP
      obtain ⟨W⟩ := hP
      have hwalk : ∀ {a b : V} (P : Gff'.Walk a b), ¬Gff'.Reachable w a → Gfe.Reachable a b := by
        intro a b P
        induction P with
        | @nil a => intro _; exact SimpleGraph.Reachable.refl a
        | @cons a b c hadj _ ih =>
          intro hna
          obtain ⟨hab, e, he, hae, hbe⟩ := primalGraph_adj.mp hadj
          have hne_er : e ≠ e_rem := fun h => by
            rw [h] at he hae
            by_cases haw : a = w
            · rw [haw] at hna; exact hna (SimpleGraph.Reachable.refl w)
            · exact hna (SimpleGraph.Adj.reachable (primalGraph_adj.mpr
                ⟨Ne.symm haw, e_rem, he, hwer, hae⟩))
          have he_in : e ∈ (E₀.erase f).erase e_rem :=
            mem_erase.mpr ⟨hne_er, mem_of_mem_erase he⟩
          have hab_fe : Gfe.Reachable a b :=
            SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hab, e, he_in, hae, hbe⟩)
          have hnb : ¬Gff'.Reachable w b := fun hwb =>
            hna (hwb.trans (SimpleGraph.Adj.reachable hadj).symm)
          exact hab_fe.trans (ih hnb)
      exact hwalk W hnu
    have hC2_in_Gf'e :
        ∀ {u v : V}, ¬Gff'.Reachable w u → Gff'.Reachable u v → Gf'e.Reachable u v := by
      intro u v hnu hP
      obtain ⟨W⟩ := hP
      have hwalk : ∀ {a b : V} (P : Gff'.Walk a b), ¬Gff'.Reachable w a → Gf'e.Reachable a b := by
        intro a b P
        induction P with
        | @nil a => intro _; exact SimpleGraph.Reachable.refl a
        | @cons a b c hadj _ ih =>
          intro hna
          obtain ⟨hab, e, he, hae, hbe⟩ := primalGraph_adj.mp hadj
          have hne_er : e ≠ e_rem := fun h => by
            rw [h] at he hae
            by_cases haw : a = w
            · rw [haw] at hna; exact hna (SimpleGraph.Reachable.refl w)
            · exact hna (SimpleGraph.Adj.reachable (primalGraph_adj.mpr
                ⟨Ne.symm haw, e_rem, he, hwer, hae⟩))
          have he_in : e ∈ (E₀.erase f').erase e_rem :=
            mem_erase.mpr ⟨hne_er, mem_erase.mpr ⟨(mem_erase.mp he).1,
              mem_of_mem_erase (mem_of_mem_erase he)⟩⟩
          have hab_f'e : Gf'e.Reachable a b :=
            SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hab, e, he_in, hae, hbe⟩)
          have hnb : ¬Gff'.Reachable w b := fun hwb =>
            hna (hwb.trans (SimpleGraph.Adj.reachable hadj).symm)
          exact hab_f'e.trans (ih hnb)
      exact hwalk W hnu
    have hwx1_fe : Gfe.Reachable w x₁ := by
      have hf'_in : f' ∈ (E₀.erase f).erase e_rem :=
        mem_erase.mpr ⟨hf'e, mem_erase.mpr ⟨hff'.symm, hf'⟩⟩
      have hwy1_fe : Gfe.Reachable w y₁ :=
        SimpleGraph.Adj.reachable
          (primalGraph_adj.mpr ⟨hwy1, f', hf'_in, hwf', by rw [hf'eq]; simp⟩)
      exact hwy1_fe.trans (hC2_in_Gfe hny1 (hff'_2c y₁ hy1V x₁ hx1V hny1 hnx1))
    have ⟨hfe_2c, hfe_hit⟩ := htwo_comp hf her hf' hwf hwer hwf' hfe hff' hf'e.symm
    by_cases hwx2_fe : Gfe.Reachable w x₂
    · have hwz1_fe : Gfe.Reachable w z₁ := by
        by_contra hnz1
        obtain ⟨x, hxf, hzx⟩ := (hfe_hit z₁ hz1V hnz1).1
        rw [hfeq, mem_insert, mem_insert, mem_singleton] at hxf
        rcases hxf with rfl | rfl | rfl
        · exact hnz1 hzx.symm
        · exact hnz1 (hwx1_fe.trans hzx.symm)
        · exact hnz1 (hwx2_fe.trans hzx.symm)
      have hwz2_fe : Gfe.Reachable w z₂ := by
        by_contra hnz2
        obtain ⟨x, hxf, hzx⟩ := (hfe_hit z₂ hz2V hnz2).1
        rw [hfeq, mem_insert, mem_insert, mem_singleton] at hxf
        rcases hxf with rfl | rfl | rfl
        · exact hnz2 hzx.symm
        · exact hnz2 (hwx1_fe.trans hzx.symm)
        · exact hnz2 (hwx2_fe.trans hzx.symm)
      exact hmkChi hf her hfe hfeq hereq hx12 hz12 hwx1 hwx2 hwz1 hwz2
        (hwx1_fe.symm.trans hwz1_fe) (hwx2_fe.symm.trans hwz2_fe)
    · by_cases hwz1_fe : Gfe.Reachable w z₁
      · by_cases hwz2_fe : Gfe.Reachable w z₂
        · exfalso
          obtain ⟨y, hyer, hx2y⟩ := (hfe_hit x₂ hx2V hwx2_fe).2
          rw [hereq, mem_insert, mem_insert, mem_singleton] at hyer
          rcases hyer with rfl | rfl | rfl
          · exact hwx2_fe hx2y.symm
          · exact hwx2_fe (hwz1_fe.trans hx2y.symm)
          · exact hwx2_fe (hwz2_fe.trans hx2y.symm)
        · exact hmkChi hf her hfe hfeq hereq hx12 hz12 hwx1 hwx2 hwz1 hwz2
            (hwx1_fe.symm.trans hwz1_fe) (hfe_2c x₂ hx2V z₂ hz2V hwx2_fe hwz2_fe)
      · by_cases hwz2_fe : Gfe.Reachable w z₂
        · exact hmkChi hf her hfe hfeq (by rw [hereq]; ext u; simp; tauto)
            hx12 hz12.symm hwx1 hwx2 hwz2 hwz1
            (hwx1_fe.symm.trans hwz2_fe) (hfe_2c x₂ hx2V z₁ hz1V hwx2_fe hwz1_fe)
        · have hD2_in_Gf'e :
              ∀ {u v : V}, ¬Gfe.Reachable w u → Gfe.Reachable u v → Gf'e.Reachable u v := by
            intro u v hnu hP
            obtain ⟨W⟩ := hP
            have hwalk : ∀ {a b : V} (P : Gfe.Walk a b),
                ¬Gfe.Reachable w a → Gf'e.Reachable a b := by
              intro a b P
              induction P with
              | @nil a => intro _; exact SimpleGraph.Reachable.refl a
              | @cons a b c hadj _ ih =>
                intro hna
                obtain ⟨hab, e, he, hae, hbe⟩ := primalGraph_adj.mp hadj
                have hne_f' : e ≠ f' := fun h => by
                  rw [h] at he hae
                  by_cases haw : a = w
                  · rw [haw] at hna; exact hna (SimpleGraph.Reachable.refl w)
                  · exact hna (SimpleGraph.Adj.reachable (primalGraph_adj.mpr
                      ⟨Ne.symm haw, f', he, hwf', hae⟩))
                have he_in : e ∈ (E₀.erase f').erase e_rem :=
                  mem_erase.mpr ⟨(mem_erase.mp he).1, mem_erase.mpr ⟨hne_f',
                    mem_of_mem_erase (mem_of_mem_erase he)⟩⟩
                have hab_f'e : Gf'e.Reachable a b :=
                  SimpleGraph.Adj.reachable (primalGraph_adj.mpr ⟨hab, e, he_in, hae, hbe⟩)
                have hnb : ¬Gfe.Reachable w b := fun hwb =>
                  hna (hwb.trans (SimpleGraph.Adj.reachable hadj).symm)
                exact hab_f'e.trans (ih hnb)
            exact hwalk W hnu
          have hf_in : f ∈ (E₀.erase f').erase e_rem :=
            mem_erase.mpr ⟨hfe, mem_erase.mpr ⟨hff', hf⟩⟩
          have hx1_x2 : Gf'e.Reachable x₁ x₂ :=
            SimpleGraph.Adj.reachable (primalGraph_adj.mpr
              ⟨hx12, f, hf_in, by rw [hfeq]; simp, by rw [hfeq]; simp⟩)
          have hy1_x1 : Gf'e.Reachable y₁ x₁ :=
            hC2_in_Gf'e hny1 (hff'_2c y₁ hy1V x₁ hx1V hny1 hnx1)
          have hy2_x1 : Gf'e.Reachable y₂ x₁ :=
            hC2_in_Gf'e hny2 (hff'_2c y₂ hy2V x₁ hx1V hny2 hnx1)
          have hx2_z1 : Gf'e.Reachable x₂ z₁ :=
            hD2_in_Gf'e hwx2_fe (hfe_2c x₂ hx2V z₁ hz1V hwx2_fe hwz1_fe)
          have hx2_z2 : Gf'e.Reachable x₂ z₂ :=
            hD2_in_Gf'e hwx2_fe (hfe_2c x₂ hx2V z₂ hz2V hwx2_fe hwz2_fe)
          exact hmkChi hf' her hf'e hf'eq hereq hy12 hz12 hwy1 hwy2 hwz1 hwz2
            (hy1_x1.trans (hx1_x2.trans hx2_z1)) (hy2_x1.trans (hx1_x2.trans hx2_z2))
  by_cases ha1 : G12.Reachable w a₁ <;> by_cases ha2 : G12.Reachable w a₂ <;>
    by_cases hb1 : G12.Reachable w b₁ <;> by_cases hb2 : G12.Reachable w b₂
  · exact hmkChi he1_0 he2_0 h12 he1_eq he2_eq ha12 hb12 ha1w.symm ha2w.symm hb1w.symm hb2w.symm
      (ha1.symm.trans hb1) (ha2.symm.trans hb2)
  · exfalso
    obtain ⟨x, hx, hbx⟩ := (h12_hit b₂ hb2V hb2).1
    rw [he1_eq, mem_insert, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb2 hbx.symm
    · exact hb2 (ha1.trans hbx.symm)
    · exact hb2 (ha2.trans hbx.symm)
  · exfalso
    obtain ⟨x, hx, hbx⟩ := (h12_hit b₁ hb1V hb1).1
    rw [he1_eq, mem_insert, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb1 hbx.symm
    · exact hb1 (ha1.trans hbx.symm)
    · exact hb1 (ha2.trans hbx.symm)
  · exfalso
    obtain ⟨x, hx, hbx⟩ := (h12_hit b₁ hb1V hb1).1
    rw [he1_eq, mem_insert, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb1 hbx.symm
    · exact hb1 (ha1.trans hbx.symm)
    · exact hb1 (ha2.trans hbx.symm)
  · exfalso
    obtain ⟨y, hy, hay⟩ := (h12_hit a₂ ha2V ha2).2
    rw [he2_eq, mem_insert, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha2 hay.symm
    · exact ha2 (hb1.trans hay.symm)
    · exact ha2 (hb2.trans hay.symm)
  · exact hmkChi he1_0 he2_0 h12 he1_eq he2_eq ha12 hb12 ha1w.symm ha2w.symm hb1w.symm hb2w.symm
      (ha1.symm.trans hb1) (h12_2c a₂ ha2V b₂ hb2V ha2 hb2)
  · exact hmkChi he1_0 he2_0 h12 he1_eq (by rw [he2_eq]; ext u; simp; tauto)
      ha12 hb12.symm ha1w.symm ha2w.symm hb2w.symm hb1w.symm
      (ha1.symm.trans hb2) (h12_2c a₂ ha2V b₁ hb1V ha2 hb1)
  · exact hunbal he1_0 he2_0 he3_0 h12 h13 h23 (by rw [he1_eq]; ext u; simp; tauto) he2_eq he3_eq
      ha12.symm hb12 hc12 ha2w.symm ha1w.symm hb1w.symm hb2w.symm hc1w.symm hc2w.symm
      ha2 ha1 hb1 hb2
  · exfalso
    obtain ⟨y, hy, hay⟩ := (h12_hit a₁ ha1V ha1).2
    rw [he2_eq, mem_insert, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha1 hay.symm
    · exact ha1 (hb1.trans hay.symm)
    · exact ha1 (hb2.trans hay.symm)
  · exact hmkChi he1_0 he2_0 h12 he1_eq (by rw [he2_eq]; ext u; simp; tauto)
      ha12 hb12.symm ha1w.symm ha2w.symm hb2w.symm hb1w.symm
      (h12_2c a₁ ha1V b₂ hb2V ha1 hb2) (ha2.symm.trans hb1)
  · exact hmkChi he1_0 he2_0 h12 he1_eq he2_eq ha12 hb12 ha1w.symm ha2w.symm hb1w.symm hb2w.symm
      (h12_2c a₁ ha1V b₁ hb1V ha1 hb1) (ha2.symm.trans hb2)
  · exact hunbal he1_0 he2_0 he3_0 h12 h13 h23 he1_eq he2_eq he3_eq
      ha12 hb12 hc12 ha1w.symm ha2w.symm hb1w.symm hb2w.symm hc1w.symm hc2w.symm
      ha1 ha2 hb1 hb2
  · exfalso
    obtain ⟨y, hy, hay⟩ := (h12_hit a₁ ha1V ha1).2
    rw [he2_eq, mem_insert, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha1 hay.symm
    · exact ha1 (hb1.trans hay.symm)
    · exact ha1 (hb2.trans hay.symm)
  · have hE21 : (E₀.erase e₂).erase e₁ = E12 := by ext e; simp [E12, mem_erase]; tauto
    exact hunbal he2_0 he1_0 he3_0 h12.symm h23 h13 (by rw [he2_eq]; ext u; simp; tauto)
      he1_eq he3_eq hb12.symm ha12 hc12 hb2w.symm hb1w.symm ha1w.symm ha2w.symm hc1w.symm hc2w.symm
      (by simpa [hE21] using hb2) (by simpa [hE21] using hb1)
      (by simpa [hE21] using ha1) (by simpa [hE21] using ha2)
  · have hE21 : (E₀.erase e₂).erase e₁ = E12 := by ext e; simp [E12, mem_erase]; tauto
    exact hunbal he2_0 he1_0 he3_0 h12.symm h23 h13 he2_eq he1_eq he3_eq
      hb12 ha12 hc12 hb1w.symm hb2w.symm ha1w.symm ha2w.symm hc1w.symm hc2w.symm
      (by simpa [hE21] using hb1) (by simpa [hE21] using hb2)
      (by simpa [hE21] using ha1) (by simpa [hE21] using ha2)
  · exact hmkChi he1_0 he2_0 h12 he1_eq he2_eq ha12 hb12 ha1w.symm ha2w.symm hb1w.symm hb2w.symm
      (h12_2c a₁ ha1V b₁ hb1V ha1 hb1) (h12_2c a₂ ha2V b₂ hb2V ha2 hb2)

end Papers.arxiv_2503_17114
