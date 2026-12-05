module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Simona Boyadzhiyska, Matías
   Pavez-Signé, "Ramsey numbers for 1-degenerate 3-graphs", arXiv:2507.23623,
   https://arxiv.org/abs/2507.23623. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23623.Basic
public import Papers.arxiv_2507_23623.RandomGraph

/-!
# Ramsey Lower Bound for Generalised Hedgehogs

This module formalizes Theorem 1 (`thm:genheg-lb`) and the asymmetric remark from Section 2 of
Allen, Boyadzhiyska, and Pavez-Signé (`arXiv:2507.23623`) under standard Lean axioms:

1. **Lower-bound hedgehog construction**: for all sufficiently large `n`, we construct an
   `n`-vertex `3`-uniform generalised hedgehog `H^*` with body `B` of size `⌈√n / 50⌉₊` in which
   every pair in `B` is joined to at least one spike and every pair among the first `10` vertices
   of `B` is joined to at least `⌈n / 100⌉₊` distinct spikes.
2. **Ramsey lower bound (`exists_generalisedHedgehog_ramsey_lower_bound`, Theorem 1 /
   `thm:genheg-lb`)**: colouring the `3`-subsets of `V(Γ)` red whenever they span at least one
   edge of the sparse graph `Γ` from `exists_sparse_ramsey_graph` and blue otherwise yields
   `R(H^*) ≥ c * (n^{3/2} / log n)` with `c = 1 / (2 * 10^6) > 0`, as well as the asymmetric
   lower bound `R(S_n, H^*) ≥ c * (n^{3/2} / log n)` for every `n`-vertex standard hedgehog `S_n`
   (`asymmetric_standard_generalisedHedgehog_ramsey_lower_bound`).

## Main declarations

- `Papers.arxiv_2507_23623.exists_generalisedHedgehog_ramsey_lower_bound`: existence of an
  `n`-vertex `3`-uniform generalised hedgehog `H^*` with `R(H^*) ≥ c * (n^{3/2} / log n)` for all
  sufficiently large `n` (Theorem 1 / `thm:genheg-lb`).
- `Papers.arxiv_2507_23623.asymmetric_standard_generalisedHedgehog_ramsey_lower_bound`:
  asymmetric lower bound `R(S_n, H^*) ≥ c * (n^{3/2} / log n)` for every `n`-vertex standard
  hedgehog `S_n` (Section 2 remark).

## Source correspondence

- `main.tex`:
  - Lines 286–289: `exists_generalisedHedgehog_ramsey_lower_bound`.
  - Lines 320–375 (Proof of `thm:genheg-lb`): `hedgehogFromSpikes`, `lowerBoundHedgehog`,
    `graphTripleColoring`, `not_embeds_blue_of_spanning_body`, `not_embeds_red_lowerBoundHedgehog`,
    `exists_generalisedHedgehog_ramsey_lower_bound`.
  - Line 377 (Section 2 remark): `asymmetric_standard_generalisedHedgehog_ramsey_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_23623

open Finset SimpleGraph TauCeti

section Construction

private def hedgehogFromSpikes {b s : ℕ} (f : Fin s → Finset (Fin b))
    (hf : ∀ j : Fin s, (f j).card = 2) :
    UniformHypergraph 3 (Fin b ⊕ Fin s) where
  edges := Finset.univ.image fun j : Fin s ↦
    insert (Sum.inr j) ((f j).map Function.Embedding.inl)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    have hnot : (Sum.inr j : Fin b ⊕ Fin s) ∉ (f j).map Function.Embedding.inl := by
      simp
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hf j]

private lemma isGeneralisedHedgehogWith_hedgehogFromSpikes {b s : ℕ}
    (f : Fin s → Finset (Fin b)) (hf : ∀ j : Fin s, (f j).card = 2) :
    IsGeneralisedHedgehogWith (hedgehogFromSpikes f hf)
      (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxS
    rcases Finset.mem_image.mp hxB with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxS with ⟨_, _, h⟩
    cases h
  · ext x
    cases x <;> simp
  · intro s' hs'
    rcases Finset.mem_image.mp hs' with ⟨j, _, rfl⟩
    refine ⟨(f j).map Function.Embedding.inl, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by simp [hf j]⟩
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    · rintro p ⟨hpB, hpEdge⟩
      rcases Finset.mem_image.mp hpEdge with ⟨j', _, hj'eq⟩
      have hinr : (Sum.inr j' : Fin b ⊕ Fin s) ∈ insert (Sum.inr j) p :=
        hj'eq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hinr with hjj' | hinp
      · rcases (Sum.inr.inj hjj').symm with rfl
        have hnot1 : (Sum.inr j : Fin b ⊕ Fin s) ∉ (f j).map Function.Embedding.inl := by
          simp
        have hnot2 : (Sum.inr j : Fin b ⊕ Fin s) ∉ p := by
          intro hmem
          rcases Finset.mem_image.mp ((Finset.mem_powersetCard.mp hpB).1 hmem) with ⟨x, _, hx⟩
          cases hx
        calc p = (insert (Sum.inr j) p).erase (Sum.inr j) := (Finset.erase_insert hnot2).symm
          _ = (insert (Sum.inr j) ((f j).map Function.Embedding.inl)).erase (Sum.inr j) := by
              rw [hj'eq]
          _ = (f j).map Function.Embedding.inl := Finset.erase_insert hnot1
      · exfalso
        rcases Finset.mem_image.mp ((Finset.mem_powersetCard.mp hpB).1 hinp) with ⟨x, _, hx⟩
        cases hx
  · intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    refine ⟨Sum.inr j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      (f j).map Function.Embedding.inl, ?_, rfl⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by simp [hf j]⟩
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

private def equiv_isGeneralisedHedgehog {U V : Type*} (e : U ≃ V) (H : UniformHypergraph 3 U) :
    UniformHypergraph 3 V where
  edges := H.edges.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  edge_card f hf := by
    rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
    simpa using H.edge_card g hg

private lemma mem_equiv_isGeneralisedHedgehog_edges_iff {U V : Type*}
    (e : U ≃ V) (H : UniformHypergraph 3 U) (g : Finset U) :
    g.map e.toEmbedding ∈ (equiv_isGeneralisedHedgehog e H).edges ↔ g ∈ H.edges := by
  simp [equiv_isGeneralisedHedgehog]

private lemma isGeneralisedHedgehog_equiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) {H : UniformHypergraph 3 U}
    (hH : IsGeneralisedHedgehog H) :
    IsGeneralisedHedgehog (equiv_isGeneralisedHedgehog e H) := by
  rcases hH with ⟨B, S, hdisj, hunion, hspike, hedges⟩
  let emb : U ↪ V := e.toEmbedding
  let embSymm : V ↪ U := e.symm.toEmbedding
  refine ⟨B.map emb, S.map emb, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxS
    rcases Finset.mem_map.mp hxB with ⟨b, hbB, rfl⟩
    rcases Finset.mem_map.mp hxS with ⟨s, hsS, hsEq⟩
    exact Finset.disjoint_left.mp hdisj hbB ((emb.injective hsEq) ▸ hsS)
  · ext v
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
    rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ (e.symm v)) with hb | hs
    · exact Or.inl ⟨e.symm v, hb, e.apply_symm_apply v⟩
    · exact Or.inr ⟨e.symm v, hs, e.apply_symm_apply v⟩
  · intro s' hs'
    rcases Finset.mem_map.mp hs' with ⟨s, hsS, rfl⟩
    obtain ⟨p, ⟨hpB, hpE⟩, hpUniq⟩ := hspike s hsS
    refine ⟨p.map emb, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard] at hpB ⊢
      exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
    · have himg : insert (emb s) (p.map emb) = (insert s p).map emb := by
        ext y; simp
      rw [himg]
      exact (mem_equiv_isGeneralisedHedgehog_edges_iff e H _).mpr hpE
    · intro p' ⟨hp'B, hp'E⟩
      rw [Finset.mem_powersetCard] at hp'B
      let q : Finset U := p'.map embSymm
      have hq_map : q.map emb = p' := by
        ext y; simp [q, emb, embSymm]
      have hqB : q ∈ B.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by simp [q, hp'B.2]⟩
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
        rcases Finset.mem_map.mp (hp'B.1 hy) with ⟨b, hb, hbEq⟩
        have hbu : b = e.symm y := e.injective (by simpa [emb] using hbEq)
        change e.symm y ∈ B
        rwa [← hbu]
      have hqE : insert s q ∈ H.edges := by
        have himg : (insert s q).map emb = insert (emb s) p' := by
          rw [← hq_map]; ext y; simp
        rw [← mem_equiv_isGeneralisedHedgehog_edges_iff e H, himg]
        exact hp'E
      rw [← hq_map, hpUniq q ⟨hqB, hqE⟩]
  · intro f hf
    rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
    obtain ⟨s, hsS, p, hpB, rfl⟩ := hedges g hg
    refine ⟨emb s, Finset.mem_map_of_mem emb hsS, p.map emb, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hpB ⊢
      exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
    · exact Finset.map_insert emb s p

private noncomputable def allBodyPairsList (b : ℕ) : List (Finset (Fin b)) :=
  ((Finset.univ : Finset (Fin b)).powersetCard 2).toList

private lemma allBodyPairsList_length (b : ℕ) :
    (allBodyPairsList b).length = b.choose 2 := by
  simp [allBodyPairsList]

private lemma allBodyPairsList_card_two {b : ℕ} {p : Finset (Fin b)}
    (hp : p ∈ allBodyPairsList b) : p.card = 2 := by
  rw [allBodyPairsList, Finset.mem_toList, Finset.mem_powersetCard] at hp
  exact hp.2

private def topTenFinset (b : ℕ) : Finset (Fin b) :=
  Finset.univ.filter fun x : Fin b ↦ x.1 < 10

private lemma topTenFinset_card {b : ℕ} (hb : 10 ≤ b) :
    (topTenFinset b).card = 10 := by
  have hbij : (topTenFinset b).card = (Finset.univ : Finset (Fin 10)).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i _
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hb⟩, ?_, Fin.ext rfl⟩
      simp [topTenFinset, i.2]
  simpa using hbij

private noncomputable def topTenPairsList (b : ℕ) : List (Finset (Fin b)) :=
  ((topTenFinset b).powersetCard 2).toList

private lemma topTenPairsList_length {b : ℕ} (hb : 10 ≤ b) :
    (topTenPairsList b).length = 45 := by
  rw [topTenPairsList, Finset.length_toList, Finset.card_powersetCard, topTenFinset_card hb]
  decide

private lemma topTenPairsList_card_two {b : ℕ} {p : Finset (Fin b)}
    (hp : p ∈ topTenPairsList b) : p.card = 2 := by
  rw [topTenPairsList, Finset.mem_toList, Finset.mem_powersetCard] at hp
  exact hp.2

private noncomputable def lowerBoundSpikePairsList (b m s : ℕ) (hb : 10 ≤ b) :
    List (Finset (Fin b)) :=
  let pad : Finset (Fin b) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  allBodyPairsList b ++
    List.flatten (List.replicate m (topTenPairsList b)) ++
    List.replicate (s - (b.choose 2 + 45 * m)) pad

private lemma lowerBoundSpikePairsList_length {b m s : ℕ} (hb : 10 ≤ b)
    (hs : b.choose 2 + 45 * m ≤ s) :
    (lowerBoundSpikePairsList b m s hb).length = s := by
  simp only [lowerBoundSpikePairsList, List.length_append, allBodyPairsList_length,
    List.length_flatten, List.map_replicate, List.sum_replicate, topTenPairsList_length hb,
    smul_eq_mul, List.length_replicate]
  omega

private lemma lowerBoundSpikePairsList_card_two {b m s : ℕ} (hb : 10 ≤ b)
    {p : Finset (Fin b)} (hp : p ∈ lowerBoundSpikePairsList b m s hb) :
    p.card = 2 := by
  simp only [lowerBoundSpikePairsList, List.mem_append, List.mem_flatten, List.mem_replicate] at hp
  rcases hp with (hp | ⟨L, ⟨_, rfl⟩, hp⟩) | ⟨_, rfl⟩
  · exact allBodyPairsList_card_two hp
  · exact topTenPairsList_card_two hp
  · exact Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)

private lemma mem_lowerBoundSpikePairsList_of_pair {b m s : ℕ} (hb : 10 ≤ b)
    {x y : Fin b} (hxy : x ≠ y) :
    ({x, y} : Finset (Fin b)) ∈ lowerBoundSpikePairsList b m s hb := by
  simp only [lowerBoundSpikePairsList, List.mem_append]
  left; left
  rw [allBodyPairsList, Finset.mem_toList, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ _, Finset.card_pair hxy⟩

private lemma getElem_flatten_replicate {α : Type*} (L : List α) (m k r : ℕ)
    (hr : r < L.length)
    (hlt : k * L.length + r < (List.flatten (List.replicate m L)).length) :
    (List.flatten (List.replicate m L))[k * L.length + r]'hlt = L[r]'hr := by
  induction m generalizing k with
  | zero => simp at hlt
  | succ m' ih =>
    have hrep : (List.replicate (m' + 1) L).flatten = L ++ (List.replicate m' L).flatten := rfl
    simp only [hrep]
    cases k with
    | zero =>
      simp only [zero_mul, zero_add]
      exact List.getElem_append_left hr
    | succ k' =>
      have hge : L.length ≤ (k' + 1) * L.length + r := by simp only [Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (k' + 1) * L.length + r - L.length = k' * L.length + r := by
        simp only [Nat.succ_mul]; omega
      have hlt' : k' * L.length + r < (List.flatten (List.replicate m' L)).length := by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
          smul_eq_mul, Nat.succ_mul] at hlt ⊢
        omega
      simpa [hsub] using ih k' hlt'

private lemma exists_many_indices_topTen {b m s : ℕ} (hb : 10 ≤ b)
    (hs : b.choose 2 + 45 * m ≤ s) {x y : Fin b} (hxy : x ≠ y)
    (hx : x.1 < 10) (hy : y.1 < 10) :
    ∃ idx : Fin m → Fin s,
      Function.Injective idx ∧
      ∀ k : Fin m,
        (lowerBoundSpikePairsList b m s hb)[(idx k).1]'(by
          rw [lowerBoundSpikePairsList_length hb hs]; exact (idx k).2) = {x, y} := by
  have hmem : ({x, y} : Finset (Fin b)) ∈ topTenPairsList b := by
    rw [topTenPairsList, Finset.mem_toList, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hxy⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [topTenFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl <;> assumption
  obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem hmem
  have hr45 : r < 45 := by rwa [topTenPairsList_length hb] at hr_lt
  let idx : Fin m → Fin s := fun k ↦
    ⟨b.choose 2 + k.1 * 45 + r, by
      have hk := k.2
      have hmul : k.1 * 45 + 45 ≤ m * 45 := by
        have h1 : (k.1 + 1) * 45 ≤ m * 45 := Nat.mul_le_mul_right 45 hk
        linarith
      omega⟩
  refine ⟨idx, ?_, ?_⟩
  · intro k₁ k₂ heq
    have hv : b.choose 2 + k₁.1 * 45 + r = b.choose 2 + k₂.1 * 45 + r :=
      congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro k
    simp only [lowerBoundSpikePairsList, idx]
    have hlen1 : (allBodyPairsList b).length = b.choose 2 := allBodyPairsList_length b
    have hlen2 : (List.flatten (List.replicate m (topTenPairsList b))).length = m * 45 := by
      simp [topTenPairsList_length hb]
    have hk := k.2
    have hmul : k.1 * 45 + 45 ≤ m * 45 := by
      have h1 : (k.1 + 1) * 45 ≤ m * 45 := Nat.mul_le_mul_right 45 hk
      linarith
    have hge1 : (allBodyPairsList b).length ≤ b.choose 2 + k.1 * 45 + r := by omega
    have hlt2 : k.1 * 45 + r < (List.flatten (List.replicate m (topTenPairsList b))).length := by
      omega
    have hlt12 : b.choose 2 + k.1 * 45 + r <
        (allBodyPairsList b ++ (List.replicate m (topTenPairsList b)).flatten).length := by
      rw [List.length_append, hlen1, hlen2]; omega
    rw [List.getElem_append_left hlt12]
    rw [List.getElem_append_right hge1]
    have hsub : b.choose 2 + k.1 * 45 + r - (allBodyPairsList b).length = k.1 * 45 + r := by
      omega
    simp only [hsub]
    have hlenT : (topTenPairsList b).length = 45 := topTenPairsList_length hb
    have hflat :
        (List.flatten (List.replicate m (topTenPairsList b)))[k.1 * 45 + r]'hlt2 =
          (topTenPairsList b)[r]'hr_lt := by
      have hidx : k.1 * (topTenPairsList b).length + r = k.1 * 45 + r := by rw [hlenT]
      have hlt2' : k.1 * (topTenPairsList b).length + r <
          (List.flatten (List.replicate m (topTenPairsList b))).length := by
        rwa [hidx]
      have hres := getElem_flatten_replicate (topTenPairsList b) m k.1 r hr_lt hlt2'
      simpa [hidx] using hres
    rw [hflat, hr_eq]

private noncomputable def lowerBoundHedgehog (n : ℕ) (hb10 : 10 ≤ ⌈Real.sqrt n / 50⌉₊)
    (hsum : ⌈Real.sqrt n / 50⌉₊ + (⌈Real.sqrt n / 50⌉₊).choose 2 + 45 * ⌈(n : ℝ) / 100⌉₊ ≤ n) :
    UniformHypergraph 3 (Fin n) :=
  let b := ⌈Real.sqrt n / 50⌉₊
  let m := ⌈(n : ℝ) / 100⌉₊
  let s := n - b
  have hsum' : b + b.choose 2 + 45 * m ≤ n := hsum
  have hs : b.choose 2 + 45 * m ≤ s := by omega
  have hbs : b + s = n := by omega
  let L := lowerBoundSpikePairsList b m s hb10
  let f : Fin s → Finset (Fin b) := fun j ↦
    L[j.1]'(by rw [lowerBoundSpikePairsList_length hb10 hs]; exact j.2)
  have hf : ∀ j : Fin s, (f j).card = 2 := fun j ↦
    lowerBoundSpikePairsList_card_two hb10 (List.getElem_mem _)
  equiv_isGeneralisedHedgehog (finSumFinEquiv.trans (finCongr hbs)) (hedgehogFromSpikes f hf)

private lemma isGeneralisedHedgehog_lowerBoundHedgehog {n : ℕ}
    (hb10 : 10 ≤ ⌈Real.sqrt n / 50⌉₊)
    (hsum : ⌈Real.sqrt n / 50⌉₊ + (⌈Real.sqrt n / 50⌉₊).choose 2 + 45 * ⌈(n : ℝ) / 100⌉₊ ≤ n) :
    IsGeneralisedHedgehog (lowerBoundHedgehog n hb10 hsum) := by
  unfold lowerBoundHedgehog
  dsimp only
  exact isGeneralisedHedgehog_equiv _ ⟨_, _, isGeneralisedHedgehogWith_hedgehogFromSpikes _ _⟩

private lemma lowerBoundHedgehog_params_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      10 ≤ ⌈Real.sqrt n / 50⌉₊ ∧
      ⌈Real.sqrt n / 50⌉₊ + (⌈Real.sqrt n / 50⌉₊).choose 2 + 45 * ⌈(n : ℝ) / 100⌉₊ ≤ n := by
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 6)] with n hn
  have hn_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1000 : (1000 : ℝ) ^ 2 ≤ (n : ℝ) := by norm_num at hn_ge ⊢; exact hn_ge
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h1000
  have hb10 : 10 ≤ ⌈Real.sqrt n / 50⌉₊ := by
    have h1 : (10 : ℝ) ≤ (⌈Real.sqrt n / 50⌉₊ : ℝ) :=
      (by linarith : (10 : ℝ) ≤ Real.sqrt n / 50).trans (Nat.le_ceil _)
    exact_mod_cast h1
  set b := ⌈Real.sqrt n / 50⌉₊
  set m := ⌈(n : ℝ) / 100⌉₊
  have hb_lt : (b : ℝ) < Real.sqrt n / 50 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_lt : (m : ℝ) < (n : ℝ) / 100 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hchoose_le : (b.choose 2 : ℝ) ≤ (b : ℝ) ^ 2 / 2 := by
    have hnat : b.choose 2 * 2 ≤ b * b := by
      have hdiv : b.choose 2 * 2 ≤ b * (b - 1) := by
        rw [Nat.choose_two_right]; omega
      exact hdiv.trans (Nat.mul_le_mul_left b (Nat.sub_le b 1))
    have hcast : (b.choose 2 : ℝ) * 2 ≤ (b : ℝ) ^ 2 := by
      have : ((b.choose 2 * 2 : ℕ) : ℝ) ≤ ((b * b : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at this
      nlinarith
    linarith
  have hb_sq_le : (b : ℝ) ^ 2 ≤ (n : ℝ) / 2500 + Real.sqrt n / 25 + 1 := by
    have : (b : ℝ) ^ 2 ≤ (Real.sqrt n / 50 + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) hb_lt.le 2
    nlinarith
  have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
    nlinarith
  have hsum_real :
      ((b + b.choose 2 + 45 * m : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    nlinarith
  exact ⟨hb10, Nat.cast_le.mp hsum_real⟩

end Construction

section Coloring

private noncomputable def graphTripleColoring {N : ℕ} (Γ : SimpleGraph (Fin N))
    (e : Finset (Fin N)) : Fin 2 := by
  classical
  exact if ∃ u ∈ e, ∃ v ∈ e, Γ.Adj u v then 1 else 0

private lemma graphTripleColoring_eq_zero_iff {N : ℕ} (Γ : SimpleGraph (Fin N))
    (e : Finset (Fin N)) :
    graphTripleColoring Γ e = 0 ↔ ∀ u ∈ e, ∀ v ∈ e, ¬ Γ.Adj u v := by
  classical
  simp only [graphTripleColoring]
  split_ifs with h
  · simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, false_iff, not_forall, not_not]
    simpa using h
  · simpa using h

private lemma graphTripleColoring_eq_one_iff {N : ℕ} (Γ : SimpleGraph (Fin N))
    (e : Finset (Fin N)) :
    graphTripleColoring Γ e = 1 ↔ ∃ u ∈ e, ∃ v ∈ e, Γ.Adj u v := by
  classical
  simp only [graphTripleColoring]
  split_ifs with h
  · simpa using h
  · simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, false_iff]
    exact h

private lemma not_embeds_blue_of_spanning_body {n N : ℕ} (Γ : SimpleGraph (Fin N))
    (hind : ∀ s : Finset (Fin N), Γ.IsIndepSet (s : Set _) → (s.card : ℝ) < Real.sqrt n / 50)
    {H : UniformHypergraph 3 (Fin n)} {B S : Finset (Fin n)}
    (hb_size : Real.sqrt n / 50 ≤ (B.card : ℝ))
    (hspan : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ s ∈ S, ({x, y, s} : Finset (Fin n)) ∈ H.edges) :
    ¬ H.Embeds (edgeColorSubhypergraph 3 N (graphTripleColoring Γ) 0) := by
  intro hemb
  rw [UniformHypergraph.embeds_iff] at hemb
  obtain ⟨f, hf⟩ := hemb
  rw [UniformHypergraph.isEmbed_iff, UniformHypergraph.isHom_iff] at hf
  rcases hf with ⟨hfinj, hfhom⟩
  let B' : Finset (Fin N) := B.image f
  have hB'ind : Γ.IsIndepSet (B' : Set (Fin N)) := by
    intro u' hu' v' hv' huv' hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu') with ⟨x, hxB, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv') with ⟨y, hyB, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv' (congrArg f h)
    obtain ⟨s, _, heH⟩ := hspan x hxB y hyB hxy
    have hecol := (mem_edgeColorSubhypergraph_edges_iff.mp (hfhom _ heH)).2
    have hno := (graphTripleColoring_eq_zero_iff Γ _).mp hecol
    exact hno (f x) (Finset.mem_image_of_mem f (by simp))
      (f y) (Finset.mem_image_of_mem f (by simp)) hadj
  have hlt := hind B' hB'ind
  have hcard : B'.card = B.card := Finset.card_image_of_injective B hfinj
  rw [hcard] at hlt
  linarith

private lemma not_embeds_red_lowerBoundHedgehog {n N : ℕ}
    (Γ : SimpleGraph (Fin N))
    (hdeg : ∀ [DecidableRel Γ.Adj] (v : Fin N), (Γ.degree v : ℝ) ≤ 3 * (n : ℝ) / (2 * 10 ^ 3))
    (hclq : ∀ s : Finset (Fin N), ¬ Γ.IsNClique 10 s)
    (hb10 : 10 ≤ ⌈Real.sqrt n / 50⌉₊)
    (hsum : ⌈Real.sqrt n / 50⌉₊ + (⌈Real.sqrt n / 50⌉₊).choose 2 + 45 * ⌈(n : ℝ) / 100⌉₊ ≤ n) :
    ¬ (lowerBoundHedgehog n hb10 hsum).Embeds
        (edgeColorSubhypergraph 3 N (graphTripleColoring Γ) 1) := by
  classical
  intro hemb
  rw [UniformHypergraph.embeds_iff] at hemb
  obtain ⟨f, hf⟩ := hemb
  rw [UniformHypergraph.isEmbed_iff, UniformHypergraph.isHom_iff] at hf
  rcases hf with ⟨hfinj, hfhom⟩
  let b := ⌈Real.sqrt n / 50⌉₊
  let m := ⌈(n : ℝ) / 100⌉₊
  let s := n - b
  have hsum' : b + b.choose 2 + 45 * m ≤ n := hsum
  have hs : b.choose 2 + 45 * m ≤ s := by omega
  have hbs : b + s = n := by omega
  let e : Fin b ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hbs)
  let K : Finset (Fin N) :=
    (Finset.univ : Finset (Fin 10)).image fun i : Fin 10 ↦
      f (e (Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hb10⟩))
  have hKcard : K.card = 10 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      have h1 := Sum.inl.inj (e.injective (hfinj heq))
      exact Fin.ext (Fin.mk.inj h1)
  have hnotclq : ¬ Γ.IsClique (K : Set (Fin N)) := fun hcl ↦ hclq K ⟨hcl, hKcard⟩
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, not_forall] at hnotclq
  obtain ⟨u', hu'K, v', hv'K, huv', hnonadj⟩ := hnotclq
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu'K) with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hv'K) with ⟨i₂, _, rfl⟩
  let x : Fin b := ⟨i₁.1, lt_of_lt_of_le i₁.2 hb10⟩
  let y : Fin b := ⟨i₂.1, lt_of_lt_of_le i₂.2 hb10⟩
  have hxy : x ≠ y := fun h ↦ huv' (congrArg (fun z : Fin b ↦ f (e (Sum.inl z))) h)
  obtain ⟨idx, hidx_inj, hidx_eq⟩ := exists_many_indices_topTen hb10 hs hxy i₁.2 i₂.2
  let W : Finset (Fin N) := (Finset.univ : Finset (Fin m)).image fun k : Fin m ↦
    f (e (Sum.inr (idx k)))
  have hWcard : W.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ heq
      exact hidx_inj (Sum.inr.inj (e.injective (hfinj heq)))
  have hWsub : W ⊆ Γ.neighborFinset (f (e (Sum.inl x))) ∪ Γ.neighborFinset (f (e (Sum.inl y))) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    have hedge :
        ({e.toEmbedding (Sum.inl x), e.toEmbedding (Sum.inl y), e (Sum.inr (idx k))} :
          Finset (Fin n)) ∈ (lowerBoundHedgehog n hb10 hsum).edges := by
      have hset :
          ({e.toEmbedding (Sum.inl x), e.toEmbedding (Sum.inl y), e (Sum.inr (idx k))} :
            Finset (Fin n)) =
            (insert (Sum.inr (idx k))
              (({x, y} : Finset (Fin b)).map Function.Embedding.inl)).map e.toEmbedding := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Sum.inl x, Or.inr ⟨x, Or.inl rfl, rfl⟩, rfl⟩
          · exact ⟨Sum.inl y, Or.inr ⟨y, Or.inr rfl, rfl⟩, rfl⟩
          · exact ⟨Sum.inr (idx k), Or.inl rfl, rfl⟩
        · rintro ⟨a, ha | ⟨u, hu, rfl⟩, rfl⟩
          · rw [ha]; exact Or.inr (Or.inr rfl)
          · rcases hu with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
      rw [hset]
      unfold lowerBoundHedgehog
      dsimp only
      rw [mem_equiv_isGeneralisedHedgehog_edges_iff]
      refine Finset.mem_image.mpr ⟨idx k, Finset.mem_univ _, ?_⟩
      dsimp only [hedgehogFromSpikes]
      rw [hidx_eq k]
    have hred := (mem_edgeColorSubhypergraph_edges_iff.mp (hfhom _ hedge)).2
    obtain ⟨a, ha, b', hb', hadj⟩ := (graphTripleColoring_eq_one_iff Γ _).mp hred
    have himg_eq :
        ({e.toEmbedding (Sum.inl x), e.toEmbedding (Sum.inl y), e (Sum.inr (idx k))} :
          Finset (Fin n)).image f =
          {f (e (Sum.inl x)), f (e (Sum.inl y)), f (e (Sum.inr (idx k)))} := by
      ext z; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [himg_eq] at ha hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
    rcases ha with ha | ha | ha <;> rcases hb' with hb' | hb' | hb' <;> rw [ha, hb'] at hadj
    · exact absurd hadj (Γ.loopless.irrefl _)
    · exact absurd hadj hnonadj
    · exact Or.inl hadj
    · exact absurd hadj.symm hnonadj
    · exact absurd hadj (Γ.loopless.irrefl _)
    · exact Or.inr hadj
    · exact Or.inl hadj.symm
    · exact Or.inr hadj.symm
    · exact absurd hadj (Γ.loopless.irrefl _)
  have hle_nat :
      m ≤ Γ.degree (f (e (Sum.inl x))) + Γ.degree (f (e (Sum.inl y))) := by
    calc m = W.card := hWcard.symm
      _ ≤ (Γ.neighborFinset (f (e (Sum.inl x))) ∪ Γ.neighborFinset (f (e (Sum.inl y)))).card :=
          Finset.card_le_card hWsub
      _ ≤ #(Γ.neighborFinset (f (e (Sum.inl x)))) + #(Γ.neighborFinset (f (e (Sum.inl y)))) :=
          Finset.card_union_le _ _
      _ = Γ.degree (f (e (Sum.inl x))) + Γ.degree (f (e (Sum.inl y))) := by
          simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hm_ge : (n : ℝ) / 100 ≤ (m : ℝ) := Nat.le_ceil _
  have hdeg1 := hdeg (f (e (Sum.inl x)))
  have hdeg2 := hdeg (f (e (Sum.inl y)))
  have hle_real :
      (m : ℝ) ≤ (Γ.degree (f (e (Sum.inl x))) : ℝ) + (Γ.degree (f (e (Sum.inl y))) : ℝ) := by
    exact_mod_cast hle_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 10 ≤ b := hb10
    have : 0 < n := by omega
    exact_mod_cast this
  linarith

private lemma lowerBoundHedgehog_spanning_body {n : ℕ}
    (hb10 : 10 ≤ ⌈Real.sqrt n / 50⌉₊)
    (hsum : ⌈Real.sqrt n / 50⌉₊ + (⌈Real.sqrt n / 50⌉₊).choose 2 + 45 * ⌈(n : ℝ) / 100⌉₊ ≤ n) :
    ∃ (B S : Finset (Fin n)),
      IsGeneralisedHedgehogWith (lowerBoundHedgehog n hb10 hsum) B S ∧
      Real.sqrt n / 50 ≤ (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ s ∈ S, ({x, y, s} : Finset (Fin n)) ∈
        (lowerBoundHedgehog n hb10 hsum).edges := by
  let b := ⌈Real.sqrt n / 50⌉₊
  let m := ⌈(n : ℝ) / 100⌉₊
  let s := n - b
  have hsum' : b + b.choose 2 + 45 * m ≤ n := hsum
  have hs : b.choose 2 + 45 * m ≤ s := by omega
  have hbs : b + s = n := by omega
  let e : Fin b ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hbs)
  let L := lowerBoundSpikePairsList b m s hb10
  let f : Fin s → Finset (Fin b) := fun j ↦
    L[j.1]'(by rw [lowerBoundSpikePairsList_length hb10 hs]; exact j.2)
  have hf : ∀ j : Fin s, (f j).card = 2 := fun j ↦
    lowerBoundSpikePairsList_card_two hb10 (List.getElem_mem _)
  let H₀ := hedgehogFromSpikes f hf
  have hBS₀ := isGeneralisedHedgehogWith_hedgehogFromSpikes f hf
  refine ⟨(Finset.univ.image Sum.inl).map e.toEmbedding,
    (Finset.univ.image Sum.inr).map e.toEmbedding, ?_, ?_, ?_⟩
  · -- Transport `IsGeneralisedHedgehogWith` along `e`
    rcases hBS₀ with ⟨hdisj, hunion, hspike, hedges⟩
    let emb : Fin b ⊕ Fin s ↪ Fin n := e.toEmbedding
    let embSymm : Fin n ↪ Fin b ⊕ Fin s := e.symm.toEmbedding
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxB hxS
      rcases Finset.mem_map.mp hxB with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hxS with ⟨v, hv, heq⟩
      exact Finset.disjoint_left.mp hdisj hu ((emb.injective heq) ▸ hv)
    · ext v
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ (e.symm v)) with hb | hsp
      · exact Or.inl ⟨e.symm v, hb, e.apply_symm_apply v⟩
      · exact Or.inr ⟨e.symm v, hsp, e.apply_symm_apply v⟩
    · intro s' hs'
      rcases Finset.mem_map.mp hs' with ⟨sp, hsp, rfl⟩
      obtain ⟨p, ⟨hpB, hpE⟩, hpUniq⟩ := hspike sp hsp
      refine ⟨p.map emb, ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_powersetCard] at hpB ⊢
        exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
      · have himg : insert (emb sp) (p.map emb) = (insert sp p).map emb := by
          ext y; simp
        rw [himg]
        exact (mem_equiv_isGeneralisedHedgehog_edges_iff e H₀ _).mpr hpE
      · intro p' ⟨hp'B, hp'E⟩
        rw [Finset.mem_powersetCard] at hp'B
        let q : Finset (Fin b ⊕ Fin s) := p'.map embSymm
        have hq_map : q.map emb = p' := by
          ext y; simp [q, emb, embSymm]
        have hqB : q ∈ (Finset.univ.image Sum.inl).powersetCard 2 := by
          rw [Finset.mem_powersetCard]
          refine ⟨?_, by simp [q, hp'B.2]⟩
          intro u hu
          rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
          rcases Finset.mem_map.mp (hp'B.1 hy) with ⟨w, hw, hwEq⟩
          have hwu : w = e.symm y := e.injective (by simpa [emb] using hwEq)
          change e.symm y ∈ Finset.univ.image Sum.inl
          rwa [← hwu]
        have hqE : insert sp q ∈ H₀.edges := by
          have himg : (insert sp q).map emb = insert (emb sp) p' := by
            rw [← hq_map]; ext y; simp
          rw [← mem_equiv_isGeneralisedHedgehog_edges_iff e H₀, himg]
          exact hp'E
        rw [← hq_map, hpUniq q ⟨hqB, hqE⟩]
    · intro g hg
      unfold lowerBoundHedgehog at hg
      dsimp only at hg
      rcases Finset.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
      obtain ⟨sp, hsp, p, hpB, rfl⟩ := hedges g₀ hg₀
      refine ⟨emb sp, Finset.mem_map_of_mem emb hsp, p.map emb, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hpB ⊢
        exact ⟨Finset.map_subset_map.mpr hpB.1, by simp [hpB.2]⟩
      · exact Finset.map_insert emb sp p
  · rw [Finset.card_map, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
    exact Nat.le_ceil _
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨ux, hux, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨uy, huy, rfl⟩
    rcases Finset.mem_image.mp hux with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp huy with ⟨c, _, rfl⟩
    have hac : a ≠ c := fun h ↦ hxy (congrArg (fun z : Fin b ↦ e (Sum.inl z)) h)
    have hmem : ({a, c} : Finset (Fin b)) ∈ L :=
      mem_lowerBoundSpikePairsList_of_pair hb10 hac
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    rw [lowerBoundSpikePairsList_length hb10 hs] at hidx_lt
    let j : Fin s := ⟨idx, hidx_lt⟩
    refine ⟨e (Sum.inr j),
      Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
    have hset :
        ({e.toEmbedding (Sum.inl a), e.toEmbedding (Sum.inl c), e (Sum.inr j)} : Finset (Fin n)) =
          (insert (Sum.inr j) (({a, c} : Finset (Fin b)).map Function.Embedding.inl)).map
            e.toEmbedding := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Sum.inl a, Or.inr ⟨a, Or.inl rfl, rfl⟩, rfl⟩
        · exact ⟨Sum.inl c, Or.inr ⟨c, Or.inr rfl, rfl⟩, rfl⟩
        · exact ⟨Sum.inr j, Or.inl rfl, rfl⟩
      · rintro ⟨w, hw | ⟨u, hu, rfl⟩, rfl⟩
        · rw [hw]; exact Or.inr (Or.inr rfl)
        · rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    rw [hset]
    unfold lowerBoundHedgehog
    dsimp only
    rw [mem_equiv_isGeneralisedHedgehog_edges_iff]
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    dsimp only [hedgehogFromSpikes]
    rw [hidx_eq]

end Coloring

section MainTheorems

private lemma log_le_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

private lemma floor_numVerts_ge_half_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) ≤
        (⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊ : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 8)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_le : Real.exp 1 ≤ 4 := by
    have h1 : (1 : ℝ) - 1 / 2 ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) ^ 2 := by nlinarith
    have h2 : Real.exp 1 * Real.exp (-1 / 2 : ℝ) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log n := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
          linarith)
  have hlog_pos : 0 < Real.log n := by linarith
  have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := log_le_rpow_quarter hn_pos
  have h54_ge : (4 * 10 ^ 7 : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
    have hn_ge : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : (4 * 10 ^ 7 : ℝ) ≤ (10 ^ 8 : ℝ) ^ (5 / 4 : ℝ) := by
      have : (10 ^ 8 : ℝ) ^ (5 / 4 : ℝ) = ((10 ^ 2 : ℝ) ^ (4 : ℝ)) ^ (5 / 4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hnum.trans (Real.rpow_le_rpow (by positivity) hn_ge (by norm_num))
  have hx_ge10 : (10 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc 10 * (10 ^ 6 * Real.log n)
        ≤ 10 * (10 ^ 6 * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = (4 * 10 ^ 7) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := h32.symm
  have hN_gt :
      (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n) - 1 <
        (⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊ : ℝ) :=
    Nat.sub_one_lt_floor _
  set x : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)
  have heq : (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) = x / 2 := by
    simp only [x]; ring
  linarith

/-- **Ramsey lower bound for `1`-degenerate `3`-graphs** (Theorem 1 / `thm:genheg-lb`):
there exists `c > 0` (`c = 1 / (2 * 10^6)`) such that for all sufficiently large `n`, there exists
an `n`-vertex `3`-uniform generalised hedgehog `H^*` with `R(H^*) ≥ c * (n^{3/2} / log n)`. -/
theorem exists_generalisedHedgehog_ramsey_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ H_star : UniformHypergraph 3 (Fin n),
        IsGeneralisedHedgehog H_star ∧
        c * ((n : ℝ) ^ (3 / 2 : ℝ) / Real.log n) ≤ (diagRamseyNumber H_star : ℝ) := by
  refine ⟨1 / (2 * 10 ^ 6), by norm_num, ?_⟩
  filter_upwards [exists_sparse_ramsey_graph, lowerBoundHedgehog_params_eventually,
    floor_numVerts_ge_half_eventually] with n hΓ ⟨hb10, hsum⟩ hN_lo
  obtain ⟨Γ, hdeg, hclq, hind⟩ := hΓ
  let H_star := lowerBoundHedgehog n hb10 hsum
  refine ⟨H_star, isGeneralisedHedgehog_lowerBoundHedgehog hb10 hsum, ?_⟩
  let N : ℕ := ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊
  obtain ⟨B, S, _, hb_size, hspan⟩ := lowerBoundHedgehog_spanning_body hb10 hsum
  have hnot_ramsey : ¬ IsTwoColorRamsey H_star H_star N := by
    intro hramsey
    rcases hramsey (graphTripleColoring Γ) with hblue | hred
    · exact not_embeds_blue_of_spanning_body Γ hind hb_size hspan hblue
    · exact not_embeds_red_lowerBoundHedgehog Γ hdeg hclq hb10 hsum hred
  have hN_lt : N < diagRamseyNumber H_star :=
    lt_ramseyNumber_of_not_isTwoColorRamsey hnot_ramsey
  have hN_le : (N : ℝ) ≤ (diagRamseyNumber H_star : ℝ) :=
    Nat.cast_le.mpr hN_lt.le
  calc 1 / (2 * 10 ^ 6 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ) / Real.log n)
      = (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) := by ring
    _ ≤ (N : ℝ) := hN_lo
    _ ≤ (diagRamseyNumber H_star : ℝ) := hN_le

/-- **Asymmetric Ramsey lower bound against standard hedgehogs** (Section 2 remark):
with the same constant `c = 1 / (2 * 10^6) > 0` and `n`-vertex generalised hedgehog `H^*`, for
every `n`-vertex standard hedgehog `S_n` we have `R(S_n, H^*) ≥ c * (n^{3/2} / log n)`. -/
theorem asymmetric_standard_generalisedHedgehog_ramsey_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ H_star : UniformHypergraph 3 (Fin n),
        IsGeneralisedHedgehog H_star ∧
        ∀ S_n : UniformHypergraph 3 (Fin n),
          IsStandardHedgehog S_n →
            c * ((n : ℝ) ^ (3 / 2 : ℝ) / Real.log n) ≤ (ramseyNumber S_n H_star : ℝ) := by
  refine ⟨1 / (2 * 10 ^ 6), by norm_num, ?_⟩
  filter_upwards [exists_sparse_ramsey_graph, lowerBoundHedgehog_params_eventually,
    floor_numVerts_ge_half_eventually, Filter.eventually_ge_atTop 4] with
    n hΓ ⟨hb10, hsum⟩ hN_lo hn4
  obtain ⟨Γ, hdeg, hclq, hind⟩ := hΓ
  let H_star := lowerBoundHedgehog n hb10 hsum
  refine ⟨H_star, isGeneralisedHedgehog_lowerBoundHedgehog hb10 hsum, fun S_n hStd ↦ ?_⟩
  let N : ℕ := ⌊(n : ℝ) ^ (3 / 2 : ℝ) / (10 ^ 6 * Real.log n)⌋₊
  obtain ⟨B_S, S_S, hStdWith⟩ := hStd
  have huniv_card : n = B_S.card + B_S.card.choose 2 := by
    simpa [Fintype.card_fin] using hStdWith.card_univ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_le_body : Real.sqrt n / 50 ≤ (B_S.card : ℝ) := by
    have hquad : n ≤ (B_S.card + 1) * (B_S.card + 1) := by
      have h2 : B_S.card.choose 2 * 2 ≤ B_S.card * B_S.card := by
        have hdiv : B_S.card.choose 2 * 2 ≤ B_S.card * (B_S.card - 1) := by
          rw [Nat.choose_two_right]; omega
        exact hdiv.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      have hexp : (B_S.card + 1) * (B_S.card + 1) = B_S.card * B_S.card + 2 * B_S.card + 1 := by
        ring
      omega
    have hreal : Real.sqrt n ≤ (B_S.card : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (n : ℝ) ≤ ((B_S.card + 1 : ℕ) : ℝ) * ((B_S.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast hquad
      push_cast at this
      linarith
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt n := by
      exact Real.le_sqrt_of_sq_le (by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith)
    linarith
  have hspan_S : ∀ x ∈ B_S, ∀ y ∈ B_S, x ≠ y →
      ∃ s ∈ S_S, ({x, y, s} : Finset (Fin n)) ∈ S_n.edges := by
    intro x hx y hy hxy
    have hp : ({x, y} : Finset (Fin n)) ∈ B_S.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), Finset.card_pair hxy⟩
    obtain ⟨s, ⟨hsS, hsEdge⟩, _⟩ := hStdWith.2 {x, y} hp
    refine ⟨s, hsS, ?_⟩
    have hset : ({x, y, s} : Finset (Fin n)) = insert s {x, y} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [hset]
  have hnot_ramsey : ¬ IsTwoColorRamsey S_n H_star N := by
    intro hramsey
    rcases hramsey (graphTripleColoring Γ) with hblue | hred
    · exact not_embeds_blue_of_spanning_body Γ hind hsqrt_le_body hspan_S hblue
    · exact not_embeds_red_lowerBoundHedgehog Γ hdeg hclq hb10 hsum hred
  have hN_lt : N < ramseyNumber S_n H_star :=
    lt_ramseyNumber_of_not_isTwoColorRamsey hnot_ramsey
  have hN_le : (N : ℝ) ≤ (ramseyNumber S_n H_star : ℝ) :=
    Nat.cast_le.mpr hN_lt.le
  calc 1 / (2 * 10 ^ 6 : ℝ) * ((n : ℝ) ^ (3 / 2 : ℝ) / Real.log n)
      = (n : ℝ) ^ (3 / 2 : ℝ) / (2 * 10 ^ 6 * Real.log n) := by ring
    _ ≤ (N : ℝ) := hN_lo
    _ ≤ (ramseyNumber S_n H_star : ℝ) := hN_le

end MainTheorems

end Papers.arxiv_2507_23623
