module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.ChainSwap
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of 1/2-Vertex Separator on 3-Regular Graphs

This module provides an unconditional polynomial-time reduction from `SimpleMaxCut`
(`Cslib.Complexity.SimpleMaxCut_npHard`) to the `1/2`-Vertex Separator problem on 3-regular
graphs (Müller and Wagner 1991), used by `ThreeRegularHardness.lean` to prove Theorem 4
(`thm:3reg-hard`, `aspects-graphs.tex:197`) without external assumptions:

1. **Step A (`SimpleMaxCut` → `MinBisection`)**: Given a graph `G` on `n` vertices and bound `K`,
   form `minBisGraph G := (G ⊔ I_n)ᶜ` on `2n` vertices. Every bisection `(A, Aᶜ)` satisfies
   `cut(minBisGraph G, A) + cut(G, A ∩ [n]) = n²`.
2. **Step B (`MinBisection` → `HalfVertexSeparator` on 3-regular graphs)**: Given a graph `H` on
   `N = 2n` vertices and bisection bound `b`, replace each vertex `v` by a 3-regular clique-ring
   cluster `C_v` of size `L²` (`L = 2N + 4b + 6`), connecting each edge `{v, w}` of `H` via two
   disjoint bridges `(v, 2w+r, 2w+r) — (w, 2v+r, 2v+r)` (`r ∈ {0, 1}`) and pairing unused ports
   internally. Every vertex has degree exactly `3`, and `H` has a bisection of cut `≤ b` iff the
   3-regular graph `cub3Graph H b` has a `1/2`-vertex separator of size `≤ 2b`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## 1/2-Vertex Separator Predicate -/

/-- A graph `G` on `Fin n` admits a `1/2`-vertex separator of size at most `k`
(`aspects-graphs.tex:201`) iff its vertex set partitions into `(S, S₁, S₂)` with `|S| ≤ k`,
`|S₁| = |S₂|`, and no edges between `S₁` and `S₂`. -/
@[expose] def HasHalfVertexSeparator {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ S S₁ S₂ : Finset (Fin n),
    Disjoint S S₁ ∧ Disjoint S S₂ ∧ Disjoint S₁ S₂ ∧
    S ∪ S₁ ∪ S₂ = Finset.univ ∧
    S.card ≤ k ∧ S₁.card = S₂.card ∧
    ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v

/-! ## Bridging `SimpleMaxCut` to `graphOnFin` -/

/-- Membership in `SimpleMaxCut` expressed on `graphOnFin x.graph`. -/
theorem mem_SimpleMaxCut_iff_graphOnFin (x : SimpleMaxCutInstance) :
    x ∈ SimpleMaxCut ↔
      ∃ S : Finset (Fin x.graph.distinctVertices.length),
        x.bound ≤ ((graphOnFin x.graph).interedges S Sᶜ).card := by
  let e : Fin x.graph.distinctVertices.length ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
  have hadj : ∀ u v : Fin x.graph.distinctVertices.length,
      (graphOnFin x.graph).Adj u v ↔ x.graph.induced.Adj (e u) (e v) := by
    intro u v
    simp only [graphOnFin_adj_iff, e, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.adjBool_eq_true_iff, Cslib.Complexity.Graph.vertexEquiv_apply,
      List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ v.isLt]
  have hcard : ∀ S : Finset (Fin x.graph.distinctVertices.length),
      ((graphOnFin x.graph).interedges S Sᶜ).card =
        (x.graph.induced.interedges (S.map e.toEmbedding) (S.map e.toEmbedding)ᶜ).card := by
    intro S
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_interedges_iff] at hp ⊢
      refine ⟨Finset.mem_map_of_mem _ hp.1, ?_, (hadj p.1 p.2).mp hp.2.2⟩
      rw [Finset.mem_compl, Finset.mem_map]
      rintro ⟨u, hu, heq⟩
      have hpu : u = p.2 := e.injective heq
      exact (Finset.mem_compl.mp hp.2.1) (hpu ▸ hu)
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (e.injective (Prod.mk.inj heq).1) (e.injective (Prod.mk.inj heq).2)
    · intro q hq
      rw [SimpleGraph.mem_interedges_iff] at hq
      obtain ⟨u, hu, hqu⟩ := Finset.mem_map.mp hq.1
      dsimp only [Equiv.toEmbedding_apply] at hqu
      refine ⟨(u, e.symm q.2), ?_, Prod.ext hqu (e.apply_symm_apply q.2)⟩
      rw [SimpleGraph.mem_interedges_iff]
      refine ⟨hu, ?_, (hadj u (e.symm q.2)).mpr (by rw [hqu, e.apply_symm_apply]; exact hq.2.2)⟩
      rw [Finset.mem_compl]
      intro hmem
      have : q.2 ∈ S.map e.toEmbedding :=
        Finset.mem_map.mpr ⟨e.symm q.2, hmem, e.apply_symm_apply _⟩
      exact (Finset.mem_compl.mp hq.2.1) this
  constructor
  · rintro ⟨T, hT⟩
    let S : Finset (Fin x.graph.distinctVertices.length) := T.map e.symm.toEmbedding
    have hmap : S.map e.toEmbedding = T := by
      ext v; simp [S]
    refine ⟨S, ?_⟩
    rw [hcard S, hmap]
    exact hT
  · rintro ⟨S, hS⟩
    refine ⟨S.map e.toEmbedding, ?_⟩
    rwa [← hcard S]

/-! ## Step A: `SimpleMaxCut` → `MinBisection` -/

/-- Complement of `G ⊔ I_n` on `Fin (2 * n)`: vertices `< n` induce `Gᶜ`, vertices `≥ n` form
a clique completely joined to `< n`. -/
@[expose] def minBisGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (2 * n)) where
  Adj u v :=
    u ≠ v ∧ ¬ (∃ hu : u.val < n, ∃ hv : v.val < n, G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩)
  symm := ⟨fun _ _ ⟨hne, hna⟩ => ⟨hne.symm, fun ⟨hv, hu, hadj⟩ =>
    hna ⟨hu, hv, (G.adj_comm _ _).mp hadj⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelMinBisGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (minBisGraph G).Adj :=
  fun u v => by
    unfold minBisGraph
    dsimp only
    by_cases huv : u = v
    · exact isFalse (fun h => h.1 huv)
    · by_cases hu : u.val < n
      · by_cases hv : v.val < n
        · by_cases hadj : G.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
          · exact isFalse (fun h => h.2 ⟨hu, hv, hadj⟩)
          · exact isTrue ⟨huv, fun ⟨_, _, h⟩ => hadj h⟩
        · exact isTrue ⟨huv, fun ⟨_, hv', _⟩ => hv hv'⟩
      · exact isTrue ⟨huv, fun ⟨hu', _, _⟩ => hu hu'⟩

/-- For any bisection `(A, Aᶜ)` of `Fin (2 * n)`, `cut(minBisGraph G, A) + cut(G, A ∩ [n]) = n²`. -/
theorem minBisGraph_cut_add_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    let S : Finset (Fin n) := Finset.univ.filter fun u => ⟨u.val, by omega⟩ ∈ A
    ((minBisGraph G).interedges A Aᶜ).card + (G.interedges S Sᶜ).card = n * n := by
  intro S
  have hAc_card : Aᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  let P_all : Finset (Fin (2 * n) × Fin (2 * n)) := A ×ˢ Aᶜ
  let P_bis := (minBisGraph G).interedges A Aᶜ
  let P_orig := P_all \ P_bis
  have hsub : P_bis ⊆ P_all := by
    intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
  have hsum : P_bis.card + P_orig.card = n * n := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hall : P_all.card = n * n := by rw [Finset.card_product, hA, hAc_card]
    have hle : P_bis.card ≤ P_all.card := Finset.card_le_card hsub
    omega
  have horig_eq : P_orig.card = (G.interedges S Sᶜ).card := by
    refine Finset.card_bij
      (fun p hp =>
        have hp' := Finset.mem_sdiff.mp hp
        have hmem := Finset.mem_product.mp hp'.1
        have hne : p.1 ≠ p.2 := fun h => (Finset.mem_compl.mp hmem.2) (h ▸ hmem.1)
        have hex : ∃ hu : p.1.val < n, ∃ hv : p.2.val < n,
            G.Adj ⟨p.1.val, hu⟩ ⟨p.2.val, hv⟩ := by
          by_contra hno
          exact hp'.2 ((SimpleGraph.mem_interedges_iff _).mpr ⟨hmem.1, hmem.2, ⟨hne, hno⟩⟩)
        (⟨p.1.val, hex.1⟩, ⟨p.2.val, hex.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      have hmem := Finset.mem_product.mp hp'.1
      have hne : p.1 ≠ p.2 := fun h => (Finset.mem_compl.mp hmem.2) (h ▸ hmem.1)
      have hex : ∃ hu : p.1.val < n, ∃ hv : p.2.val < n,
          G.Adj ⟨p.1.val, hu⟩ ⟨p.2.val, hv⟩ := by
        by_contra hno
        exact hp'.2 ((SimpleGraph.mem_interedges_iff _).mpr ⟨hmem.1, hmem.2, ⟨hne, hno⟩⟩)
      rw [SimpleGraph.mem_interedges_iff]
      refine ⟨?_, ?_, hex.2.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1⟩
      · rw [Finset.mem_compl, Finset.mem_filter]
        rintro ⟨_, h2⟩
        exact (Finset.mem_compl.mp hmem.2) h2
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.val = p₂.1.val := Fin.mk.inj (Prod.mk.inj heq).1
      have h2 : p₁.2.val = p₂.2.val := Fin.mk.inj (Prod.mk.inj heq).2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro q hq
      rw [SimpleGraph.mem_interedges_iff] at hq
      have hq1 : (⟨q.1.val, by omega⟩ : Fin (2 * n)) ∈ A := (Finset.mem_filter.mp hq.1).2
      have hq2 : (⟨q.2.val, by omega⟩ : Fin (2 * n)) ∈ Aᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        exact (Finset.mem_compl.mp hq.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      refine ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩, ?_⟩
      rw [SimpleGraph.mem_interedges_iff]
      rintro ⟨_, _, _, hno⟩
      exact hno ⟨q.1.isLt, q.2.isLt, hq.2.2⟩
  rw [← horig_eq]
  exact hsum

/-- Step A equivalence: for `K ≤ n * n`, `G` has a cut of size `≥ K` iff `minBisGraph G` has a
bisection of cut `≤ n * n - K`. -/
theorem exists_maxCut_iff_minBisection {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : ℕ) (hK : K ≤ n * n) :
    (∃ S : Finset (Fin n), K ≤ (G.interedges S Sᶜ).card) ↔
      ∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ((minBisGraph G).interedges A Aᶜ).card ≤ n * n - K := by
  constructor
  · rintro ⟨S, hS⟩
    have hS_le : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    let hi : Finset (Fin (2 * n)) := Finset.univ.filter fun u => n ≤ u.val
    have hhi_card : hi.card = n := by
      trans (Finset.univ : Finset (Fin n)).card
      · refine Finset.card_bij (fun (u : Fin (2 * n)) hu =>
          (⟨u.val - n, by have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hv := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨n + i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change n ≤ n + i.val; omega⟩,
            Fin.ext (by simp)⟩
      · simp
    obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (by omega : n - S.card ≤ hi.card)
    let S_emb : Finset (Fin (2 * n)) :=
      S.image fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n))
    have hS_emb_card : S_emb.card = S.card :=
      Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Fin.mk.inj h)
    have hdisj : Disjoint S_emb P := by
      rw [Finset.disjoint_left]
      intro u hu hp
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      have hge := (Finset.mem_filter.mp (hP_sub hp)).2
      change n ≤ v.val at hge; omega
    let A := S_emb ∪ P
    have hA_card : A.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, hS_emb_card, hP_card]; omega
    have hsum := minBisGraph_cut_add_eq G A hA_card
    have hS_eq :
        (Finset.univ.filter fun u : Fin n => (⟨u.val, by omega⟩ : Fin (2 * n)) ∈ A) = S := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_union, S_emb,
        Finset.mem_image]
      constructor
      · rintro (⟨v, hv, heq⟩ | hp)
        · exact (Fin.ext (Fin.mk.inj heq)) ▸ hv
        · have hge := (Finset.mem_filter.mp (hP_sub hp)).2
          change n ≤ u.val at hge; omega
      · intro hu; left; exact ⟨u, hu, rfl⟩
    dsimp only at hsum
    rw [hS_eq] at hsum
    exact ⟨A, hA_card, by omega⟩
  · rintro ⟨A, hA_card, hcut⟩
    let S : Finset (Fin n) := Finset.univ.filter fun u => ⟨u.val, by omega⟩ ∈ A
    have hsum : ((minBisGraph G).interedges A Aᶜ).card + (G.interedges S Sᶜ).card = n * n :=
      minBisGraph_cut_add_eq G A hA_card
    exact ⟨S, by omega⟩

/-! ## Step B: `MinBisection` → `HalfVertexSeparator` on 3-Regular Graphs -/

/-- Ring size `L = 2N + 4b + 6` for the 3-regular cluster blowup of an `N`-vertex graph with
bisection bound `b`. Always even and at least `max (2N) (4b + 6)`. -/
@[expose] def cub3RingLen (N b : ℕ) : ℕ := 2 * N + 4 * b + 6

/-- Total number of vertices `N · L²` of the 3-regular cluster blowup. -/
@[expose] def cub3NumVerts (N b : ℕ) : ℕ := N * cub3RingLen N b * cub3RingLen N b

theorem cub3RingLen_eq (N b : ℕ) : cub3RingLen N b = 2 * N + 4 * b + 6 :=
  rfl

theorem cub3NumVerts_eq (N b : ℕ) : cub3NumVerts N b = N * cub3RingLen N b * cub3RingLen N b :=
  rfl

/-- Partner of port index `i` under internal pairing (`2p ↔ 2p + 1`). -/
@[expose] def portPartner (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem portPartner_invol (i : ℕ) : portPartner (portPartner i) = i := by
  unfold portPartner; split_ifs <;> omega

theorem portPartner_ne (i : ℕ) : portPartner i ≠ i := by
  unfold portPartner; split_ifs <;> omega

theorem portPartner_lt {i L : ℕ} (hi : i < L) (hLeven : L % 2 = 0) : portPartner i < L := by
  unfold portPartner; split_ifs <;> omega

theorem portPartner_div_two (i : ℕ) : portPartner i / 2 = i / 2 := by
  unfold portPartner; split_ifs <;> omega

/-- Arithmetic adjacency function for the 3-regular cluster blowup `cub3Graph`. -/
@[expose] def cub3AdjNat (N : ℕ) (adjH : ℕ → ℕ → Bool) (b u v : ℕ) : Bool :=
  let L := cub3RingLen N b
  let L2 := L * L
  if decide (u < N * L2) && decide (v < N * L2) then
    let vu := u / L2; let iu := (u % L2) / L; let ju := u % L
    let vv := v / L2; let iv := (v % L2) / L; let jv := v % L
    -- Cycle edge within ring `(vu, iu)`
    (decide (vu = vv) && decide (iu = iv) &&
      (decide ((ju + 1) % L = jv) || decide ((jv + 1) % L = ju))) ||
    -- Cross edge `(vu, iu, ju) — (vu, ju, iu)` for `iu ≠ ju`
    (decide (vu = vv) && decide (iu ≠ ju) && decide (iu = jv) && decide (ju = iv)) ||
    -- External bridge `(vu, 2w+r, 2w+r) — (w, 2vu+r, 2vu+r)` when `adjH vu w = true`
    (decide (iu = ju) && decide (iv = jv) && decide (iu / 2 < N) && adjH vu (iu / 2) &&
      decide (vv = iu / 2) && decide (iv = 2 * vu + iu % 2)) ||
    -- Internal port pairing `(vu, iu, iu) — (vu, portPartner iu, portPartner iu)`
    (decide (vu = vv) && decide (iu = ju) && decide (iv = jv) &&
      !(decide (iu / 2 < N) && adjH vu (iu / 2)) && decide (iv = portPartner iu))
  else false

/-- Encode a triple `(v, i, j) ∈ Fin N × Fin L × Fin L` as an index in `Fin (cub3NumVerts N b)`. -/
@[expose] def cub3Idx {N b : ℕ} (v : Fin N) (i j : Fin (cub3RingLen N b)) :
    Fin (cub3NumVerts N b) :=
  ⟨v.val * (cub3RingLen N b * cub3RingLen N b) + i.val * cub3RingLen N b + j.val, by
    change _ < N * cub3RingLen N b * cub3RingLen N b
    have hL : 0 < cub3RingLen N b := by unfold cub3RingLen; omega
    have h1 : (v.val + 1) * (cub3RingLen N b * cub3RingLen N b) ≤
        N * (cub3RingLen N b * cub3RingLen N b) :=
      Nat.mul_le_mul_right _ v.isLt
    have h2 : (i.val + 1) * cub3RingLen N b ≤ cub3RingLen N b * cub3RingLen N b :=
      Nat.mul_le_mul_right _ i.isLt
    nlinarith [j.isLt]⟩

/-- Decode an index `u : Fin (cub3NumVerts N b)` into `(v, i, j)`. -/
@[expose] def cub3V {N b : ℕ} (u : Fin (cub3NumVerts N b)) : Fin N :=
  ⟨u.val / (cub3RingLen N b * cub3RingLen N b), by
    have hL : 0 < cub3RingLen N b := by unfold cub3RingLen; omega
    have hL2 : 0 < cub3RingLen N b * cub3RingLen N b := Nat.mul_pos hL hL
    rw [Nat.div_lt_iff_lt_mul hL2]
    have hu : u.val < N * cub3RingLen N b * cub3RingLen N b := u.isLt
    nlinarith⟩

/-- Ring index `i` of `u : Fin (cub3NumVerts N b)`. -/
@[expose] def cub3I {N b : ℕ} (u : Fin (cub3NumVerts N b)) : Fin (cub3RingLen N b) :=
  ⟨(u.val % (cub3RingLen N b * cub3RingLen N b)) / cub3RingLen N b, by
    have hL : 0 < cub3RingLen N b := by unfold cub3RingLen; omega
    rw [Nat.div_lt_iff_lt_mul hL]
    exact Nat.mod_lt _ (Nat.mul_pos hL hL)⟩

/-- Position `j` within its ring of `u : Fin (cub3NumVerts N b)`. -/
@[expose] def cub3J {N b : ℕ} (u : Fin (cub3NumVerts N b)) : Fin (cub3RingLen N b) :=
  ⟨u.val % cub3RingLen N b, Nat.mod_lt _ (by unfold cub3RingLen; omega)⟩

theorem cub3Idx_decode {N b : ℕ} (u : Fin (cub3NumVerts N b)) :
    cub3Idx (cub3V u) (cub3I u) (cub3J u) = u := by
  apply Fin.ext
  let L := cub3RingLen N b
  have hL : 0 < L := by unfold L cub3RingLen; omega
  change u.val / (L * L) * (L * L) + (u.val % (L * L)) / L * L + u.val % L = u.val
  have hmod : u.val % (L * L) % L = u.val % L := Nat.mod_mul_right_mod u.val L L
  have h1 := Nat.div_add_mod u.val (L * L)
  have h2 := Nat.div_add_mod (u.val % (L * L)) L
  rw [hmod] at h2
  nlinarith

theorem cub3V_cub3Idx {N b : ℕ} (v : Fin N) (i j : Fin (cub3RingLen N b)) :
    cub3V (cub3Idx v i j) = v := by
  apply Fin.ext
  let L := cub3RingLen N b
  have hL : 0 < L := by unfold L cub3RingLen; omega
  have hL2 : 0 < L * L := Nat.mul_pos hL hL
  have hrem : i.val * L + j.val < L * L := by
    have : (i.val + 1) * L ≤ L * L := Nat.mul_le_mul_right _ i.isLt
    nlinarith [j.isLt]
  change (v.val * (L * L) + i.val * L + j.val) / (L * L) = v.val
  rw [Nat.add_assoc, Nat.mul_comm v.val (L * L), Nat.mul_add_div hL2, Nat.div_eq_of_lt hrem,
    Nat.add_zero]

theorem cub3I_cub3Idx {N b : ℕ} (v : Fin N) (i j : Fin (cub3RingLen N b)) :
    cub3I (cub3Idx v i j) = i := by
  apply Fin.ext
  let L := cub3RingLen N b
  have hL : 0 < L := by unfold L cub3RingLen; omega
  have hrem : i.val * L + j.val < L * L := by
    have : (i.val + 1) * L ≤ L * L := Nat.mul_le_mul_right _ i.isLt
    nlinarith [j.isLt]
  change (v.val * (L * L) + i.val * L + j.val) % (L * L) / L = i.val
  rw [Nat.add_assoc, Nat.mul_comm v.val (L * L), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem,
    Nat.mul_comm i.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem cub3J_cub3Idx {N b : ℕ} (v : Fin N) (i j : Fin (cub3RingLen N b)) :
    cub3J (cub3Idx v i j) = j := by
  apply Fin.ext
  let L := cub3RingLen N b
  change (v.val * (L * L) + i.val * L + j.val) % L = j.val
  have hfac : v.val * (L * L) + i.val * L = L * (v.val * L + i.val) := by ring
  rw [hfac, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem cub3Idx_injective {N b : ℕ} {v₁ v₂ : Fin N} {i₁ i₂ j₁ j₂ : Fin (cub3RingLen N b)}
    (h : cub3Idx v₁ i₁ j₁ = cub3Idx v₂ i₂ j₂) : v₁ = v₂ ∧ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨by rw [← cub3V_cub3Idx v₁ i₁ j₁, h, cub3V_cub3Idx],
   by rw [← cub3I_cub3Idx v₁ i₁ j₁, h, cub3I_cub3Idx],
   by rw [← cub3J_cub3Idx v₁ i₁ j₁, h, cub3J_cub3Idx]⟩

/-- Symmetry of `cub3AdjNat` whenever `adjH` is symmetric and irreflexive on `< N`. -/
theorem cub3AdjNat_symm {N : ℕ} {adjH : ℕ → ℕ → Bool}
    (hsymm : ∀ a b, a < N → b < N → adjH a b = adjH b a)
    (b u v : ℕ) : cub3AdjNat N adjH b u v = cub3AdjNat N adjH b v u := by
  unfold cub3AdjNat
  dsimp only
  set L := cub3RingLen N b
  set L2 := L * L
  have hLeven : L % 2 = 0 := by unfold L cub3RingLen; omega
  by_cases huv : u < N * L2 ∧ v < N * L2
  · obtain ⟨hu, hv⟩ := huv
    have hL : 0 < L := by unfold L cub3RingLen; omega
    have hL2 : 0 < L2 := Nat.mul_pos hL hL
    have hvu : u / L2 < N := (Nat.div_lt_iff_lt_mul hL2).mpr hu
    have hvv : v / L2 < N := (Nat.div_lt_iff_lt_mul hL2).mpr hv
    have hiu : (u % L2) / L < L := (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt _ hL2)
    have hiv : (v % L2) / L < L := (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt _ hL2)
    simp only [hu, hv, decide_true, Bool.and_self, ↓reduceIte]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) |
        ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
      · left; left; left; exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩
      · left; left; right; exact ⟨⟨⟨h1.symm, by omega⟩, h4.symm⟩, h3.symm⟩
      · left; right
        have hdiv : (2 * (u / L2) + (u % L2) / L % 2) / 2 = u / L2 := by omega
        have hmod : (2 * (u / L2) + (u % L2) / L % 2) % 2 = (u % L2) / L % 2 := by omega
        refine ⟨⟨⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [h6, hdiv]; exact hvu
        · rw [h6, hdiv, h5, hsymm _ _ h3 hvu]; exact h4
        · rw [h6, hdiv]
        · rw [h6, hmod, h5]; omega
      · right
        refine ⟨⟨⟨⟨h1.symm, h3⟩, h2⟩, ?_⟩, ?_⟩
        · rw [h5, portPartner_div_two, ← h1]; exact h4
        · rw [h5, portPartner_invol]
    · rintro (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) |
        ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
      · left; left; left; exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩
      · left; left; right; exact ⟨⟨⟨h1.symm, by omega⟩, h4.symm⟩, h3.symm⟩
      · left; right
        have hdiv : (2 * (v / L2) + (v % L2) / L % 2) / 2 = v / L2 := by omega
        have hmod : (2 * (v / L2) + (v % L2) / L % 2) % 2 = (v % L2) / L % 2 := by omega
        refine ⟨⟨⟨⟨⟨h2, h1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [h6, hdiv]; exact hvv
        · rw [h6, hdiv, h5, hsymm _ _ h3 hvv]; exact h4
        · rw [h6, hdiv]
        · rw [h6, hmod, h5]; omega
      · right
        refine ⟨⟨⟨⟨h1.symm, h3⟩, h2⟩, ?_⟩, ?_⟩
        · rw [h5, portPartner_div_two, ← h1]; exact h4
        · rw [h5, portPartner_invol]
  · have h1 : ¬ (u < N * L2 ∧ v < N * L2) := huv
    have h2 : ¬ (v < N * L2 ∧ u < N * L2) := fun h => huv ⟨h.2, h.1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2, ↓reduceIte]

/-- Irreflexivity of `cub3AdjNat` whenever `adjH` is irreflexive on `< N`. -/
theorem cub3AdjNat_loopless {N : ℕ} {adjH : ℕ → ℕ → Bool}
    (hloop : ∀ a, a < N → adjH a a = false) (b u : ℕ) :
    cub3AdjNat N adjH b u u = false := by
  unfold cub3AdjNat
  dsimp only
  set L := cub3RingLen N b
  set L2 := L * L
  have hL : 6 ≤ L := by unfold L cub3RingLen; omega
  split_ifs with hlt
  · rw [Bool.eq_false_iff]; intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((⟨⟨_, _⟩, h3⟩ | ⟨⟨⟨_, h2⟩, h3⟩, _⟩) | ⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, _⟩) | ⟨_, h5⟩
    · rcases h3 with h3 | h3
      · have hmod : u % L < L := Nat.mod_lt _ (by omega)
        by_cases hlast : u % L + 1 < L
        · rw [Nat.mod_eq_of_lt hlast] at h3; omega
        · have heq : u % L + 1 = L := by omega
          rw [heq, Nat.mod_self] at h3; omega
      · have hmod : u % L < L := Nat.mod_lt _ (by omega)
        by_cases hlast : u % L + 1 < L
        · rw [Nat.mod_eq_of_lt hlast] at h3; omega
        · have heq : u % L + 1 = L := by omega
          rw [heq, Nat.mod_self] at h3; omega
    · exact h2 h3
    · rw [← h5, hloop _ (by omega)] at h4; exact Bool.false_ne_true h4
    · exact portPartner_ne _ h5.symm
  · rfl

/-- `cub3AdjNat` depends on `adjH` only on pairs `(a, c)` with `a < N` and `c < N`. -/
theorem cub3AdjNat_congr {N : ℕ} {adjH₁ adjH₂ : ℕ → ℕ → Bool}
    (hcongr : ∀ a c, a < N → c < N → adjH₁ a c = adjH₂ a c) (b u v : ℕ) :
    cub3AdjNat N adjH₁ b u v = cub3AdjNat N adjH₂ b u v := by
  unfold cub3AdjNat
  dsimp only
  set L := cub3RingLen N b
  set L2 := L * L
  by_cases huv : (decide (u < N * L2) && decide (v < N * L2)) = true
  · simp only [huv, ↓reduceIte]
    have hu : u < N * L2 := (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp huv).1)
    have hL : 0 < L := by unfold L cub3RingLen; omega
    have hL2 : 0 < L2 := Nat.mul_pos hL hL
    have hvu : u / L2 < N := (Nat.div_lt_iff_lt_mul hL2).mpr hu
    by_cases hw : (u % L2) / L / 2 < N
    · rw [hcongr _ _ hvu hw]
    · simp only [decide_eq_false hw, Bool.false_and, Bool.and_false]
  · simp only [huv, Bool.false_eq_true, ↓reduceIte]

/-- The 3-regular cluster-blowup graph `cub3Graph H b` on `Fin (cub3NumVerts N b)`. -/
@[expose] def cub3Graph {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (b : ℕ) :
    SimpleGraph (Fin (cub3NumVerts N b)) where
  Adj u v :=
    cub3AdjNat N (fun a c =>
      if ha : a < N then if hc : c < N then decide (H.Adj ⟨a, ha⟩ ⟨c, hc⟩) else false
      else false) b u.val v.val = true
  symm := ⟨fun u v h => by
    rw [cub3AdjNat_symm (fun a c ha hc => by
      simp only [ha, hc, ↓reduceDIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact H.adj_comm _ _)]
    exact h⟩
  loopless := ⟨fun u h => by
    rw [cub3AdjNat_loopless (fun a ha => by
      simp only [ha, ↓reduceDIte, decide_eq_false_iff_not]
      exact H.loopless.irrefl _)] at h
    exact Bool.false_ne_true h⟩

instance instDecidableRelCub3Graph {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (b : ℕ) : DecidableRel (cub3Graph H b).Adj :=
  fun _ _ => inferInstanceAs (Decidable (cub3AdjNat .. = true))

/-- Explicit characterization of adjacency in `cub3Graph H b` in terms of decoded triples. -/
theorem cub3Graph_adj_iff {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (b : ℕ)
    (u v : Fin (cub3NumVerts N b)) :
    (cub3Graph H b).Adj u v ↔
      let L := cub3RingLen N b
      (cub3V u = cub3V v ∧ cub3I u = cub3I v ∧
        (((cub3J u).val + 1) % L = (cub3J v).val ∨ ((cub3J v).val + 1) % L = (cub3J u).val)) ∨
      (cub3V u = cub3V v ∧ cub3I u ≠ cub3J u ∧ cub3I u = cub3J v ∧ cub3J u = cub3I v) ∨
      (cub3I u = cub3J u ∧ cub3I v = cub3J v ∧
        ∃ hw : (cub3I u).val / 2 < N, H.Adj (cub3V u) ⟨(cub3I u).val / 2, hw⟩ ∧
          (cub3V v).val = (cub3I u).val / 2 ∧
          (cub3I v).val = 2 * (cub3V u).val + (cub3I u).val % 2) ∨
      (cub3V u = cub3V v ∧ cub3I u = cub3J u ∧ cub3I v = cub3J v ∧
        (¬ ∃ hw : (cub3I u).val / 2 < N, H.Adj (cub3V u) ⟨(cub3I u).val / 2, hw⟩) ∧
        (cub3I v).val = portPartner (cub3I u).val) := by
  change cub3AdjNat N _ b u.val v.val = true ↔ _
  unfold cub3AdjNat
  dsimp only
  have hu : u.val < N * (cub3RingLen N b * cub3RingLen N b) := by
    have := u.isLt; change _ < N * cub3RingLen N b * cub3RingLen N b at this; nlinarith
  have hv : v.val < N * (cub3RingLen N b * cub3RingLen N b) := by
    have := v.isLt; change _ < N * cub3RingLen N b * cub3RingLen N b at this; nlinarith
  simp only [hu, hv, decide_true, Bool.and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  have hvu : u.val / (cub3RingLen N b * cub3RingLen N b) < N := (cub3V u).isLt
  simp only [hvu, ↓reduceDIte]
  have hVeq : u.val / (cub3RingLen N b * cub3RingLen N b) =
      v.val / (cub3RingLen N b * cub3RingLen N b) ↔ cub3V u = cub3V v :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hIeq : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b =
      v.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b ↔ cub3I u = cub3I v :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hIJ_u : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b =
      u.val % cub3RingLen N b ↔ cub3I u = cub3J u :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hIJ_v : v.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b =
      v.val % cub3RingLen N b ↔ cub3I v = cub3J v :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hIuJv : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b =
      v.val % cub3RingLen N b ↔ cub3I u = cub3J v :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hJuIv : u.val % cub3RingLen N b =
      v.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b ↔ cub3J u = cub3I v :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  constructor
  · rintro (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) |
      ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
    · left; exact ⟨hVeq.mp h1, hIeq.mp h2, h3⟩
    · right; left; exact ⟨hVeq.mp h1, fun h => h2 (hIJ_u.mpr h), hIuJv.mp h3, hJuIv.mp h4⟩
    · right; right; left
      simp only [h3, ↓reduceDIte, decide_eq_true_eq] at h4
      exact ⟨hIJ_u.mp h1, hIJ_v.mp h2, h3, h4, h5, h6⟩
    · right; right; right
      refine ⟨hVeq.mp h1, hIJ_u.mp h2, hIJ_v.mp h3, ?_, h5⟩
      rintro ⟨hw, hadj⟩
      have hw' : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b / 2 < N := hw
      rcases h4 with hno | hno
      · exact hno hw'
      · simp only [hw', ↓reduceDIte, decide_eq_false_iff_not] at hno
        exact hno hadj
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, hw, hadj, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5⟩)
    · left; left; left; exact ⟨⟨hVeq.mpr h1, hIeq.mpr h2⟩, h3⟩
    · left; left; right
      exact ⟨⟨⟨hVeq.mpr h1, fun h => h2 (hIJ_u.mp h)⟩, hIuJv.mpr h3⟩, hJuIv.mpr h4⟩
    · left; right
      have hw' : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b / 2 < N := hw
      refine ⟨⟨⟨⟨⟨hIJ_u.mpr h1, hIJ_v.mpr h2⟩, hw'⟩, ?_⟩, h5⟩, h6⟩
      simp only [hw', ↓reduceDIte, decide_eq_true_eq]; exact hadj
    · right
      refine ⟨⟨⟨⟨hVeq.mpr h1, hIJ_u.mpr h2⟩, hIJ_v.mpr h3⟩, ?_⟩, h5⟩
      by_cases hw' : u.val % (cub3RingLen N b * cub3RingLen N b) / cub3RingLen N b / 2 < N
      · right; simp only [hw', ↓reduceDIte, decide_eq_false_iff_not]
        exact fun hadj => h4 ⟨hw', hadj⟩
      · left; exact hw'

/-- Every vertex in `cub3Graph H b` has degree exactly `3`. -/
theorem cub3Graph_degree {N : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (b : ℕ)
    (u : Fin (cub3NumVerts N b)) : (cub3Graph H b).degree u = 3 := by
  let L := cub3RingLen N b
  have hL6 : 6 ≤ L := by unfold L cub3RingLen; omega
  have hLeven : L % 2 = 0 := by unfold L cub3RingLen; omega
  let vu := cub3V u
  let iu := cub3I u
  let ju := cub3J u
  let n1 : Fin (cub3NumVerts N b) :=
    cub3Idx vu iu ⟨(ju.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let n2 : Fin (cub3NumVerts N b) :=
    cub3Idx vu iu ⟨(ju.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  let n3 : Fin (cub3NumVerts N b) :=
    if iu ≠ ju then cub3Idx vu ju iu
    else if hw : iu.val / 2 < N ∧ ∃ h : iu.val / 2 < N, H.Adj vu ⟨iu.val / 2, h⟩ then
      let w : Fin N := ⟨iu.val / 2, hw.1⟩
      let p : Fin L := ⟨2 * vu.val + iu.val % 2, by
        change 2 * vu.val + iu.val % 2 < 2 * N + 4 * b + 6; omega⟩
      cub3Idx w p p
    else
      let p : Fin L := ⟨portPartner iu.val, portPartner_lt iu.isLt hLeven⟩
      cub3Idx vu p p
  have hn12 : n1 ≠ n2 := by
    intro h
    have hj := congrArg Fin.val (cub3Idx_injective h).2.2
    change (ju.val + 1) % L = (ju.val + L - 1) % L at hj
    have hju : ju.val < L := ju.isLt
    by_cases h0 : ju.val = 0
    · rw [h0, Nat.zero_add, Nat.zero_add] at hj
      have h1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · have h2 : (ju.val + L - 1) % L = ju.val - 1 := by
        have : ju.val + L - 1 = L + (ju.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : ju.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlast, h2] at hj; omega
      · have : ju.val + 1 = L := by omega
        rw [this, Nat.mod_self, h2] at hj; omega
  have hn3_ne_vi : cub3V n3 ≠ vu ∨ cub3I n3 ≠ iu := by
    dsimp only [n3]
    split_ifs with h1 h2
    · right; rw [cub3I_cub3Idx]; exact h1.symm
    · left; rw [cub3V_cub3Idx]
      intro heq
      have hadj := h2.2.2
      have hv_eq : (⟨iu.val / 2, h2.1⟩ : Fin N) = vu := heq
      rw [hv_eq] at hadj
      exact H.loopless.irrefl _ hadj
    · right; rw [cub3I_cub3Idx]
      exact fun heq => portPartner_ne iu.val (congrArg Fin.val heq)
  have hn13 : n1 ≠ n3 := by
    intro h
    rcases hn3_ne_vi with hv | hi
    · exact hv (by rw [← h, cub3V_cub3Idx])
    · exact hi (by rw [← h, cub3I_cub3Idx])
  have hn23 : n2 ≠ n3 := by
    intro h
    rcases hn3_ne_vi with hv | hi
    · exact hv (by rw [← h, cub3V_cub3Idx])
    · exact hi (by rw [← h, cub3I_cub3Idx])
  have hnb : (cub3Graph H b).neighborFinset u = {n1, n2, n3} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, cub3Graph_adj_iff]
    constructor
    · rintro (⟨hV, hI, hJ | hJ⟩ | ⟨hV, hne, h1, h2⟩ | ⟨h1, h2, hw, hadj, h5, h6⟩ |
        ⟨hV, h1, h2, hno, h5⟩)
      · left
        rw [← cub3Idx_decode v]
        congr 1
        · exact hV.symm
        · exact hI.symm
        · exact Fin.ext hJ.symm
      · right; left
        rw [← cub3Idx_decode v]
        congr 1
        · exact hV.symm
        · exact hI.symm
        · apply Fin.ext
          change (cub3J v).val = (ju.val + L - 1) % L
          have hlt := (cub3J v).isLt
          have hju : ju.val < L := ju.isLt
          by_cases hlast : (cub3J v).val + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hJ
            have : ju.val + L - 1 = L + (cub3J v).val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          · have heq : (cub3J v).val + 1 = L := by omega
            rw [heq, Nat.mod_self] at hJ
            rw [← hJ]; change (cub3J v).val = (0 + L - 1) % L
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · right; right
        dsimp only [n3]
        split_ifs with hs1
        · rw [← cub3Idx_decode v]
          congr 1
          · exact hV.symm
          · exact h2.symm
          · exact h1.symm
        · exact absurd hne hs1
      · right; right
        dsimp only [n3]
        split_ifs with hs1 hs2
        · exact absurd h1 hs1
        · rw [← cub3Idx_decode v]
          congr 1
          · exact Fin.ext h5
          · exact Fin.ext h6
          · rw [← h2]; exact Fin.ext h6
        · exact absurd ⟨hw, hw, hadj⟩ hs2
      · right; right
        dsimp only [n3]
        split_ifs with hs1 hs2
        · exact absurd h1 hs1
        · exact absurd ⟨hs2.1, hs2.2.2⟩ hno
        · rw [← cub3Idx_decode v]
          congr 1
          · exact hV.symm
          · exact Fin.ext h5
          · rw [← h2]; exact Fin.ext h5
    · rintro (rfl | rfl | rfl)
      · left
        refine ⟨(cub3V_cub3Idx ..).symm, (cub3I_cub3Idx ..).symm, Or.inl ?_⟩
        rw [cub3J_cub3Idx]
      · left
        refine ⟨(cub3V_cub3Idx ..).symm, (cub3I_cub3Idx ..).symm, Or.inr ?_⟩
        rw [cub3J_cub3Idx]
        change ((ju.val + L - 1) % L + 1) % L = ju.val
        have hju : ju.val < L := ju.isLt
        by_cases h0 : ju.val = 0
        · have hmod : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, Nat.zero_add, hmod]
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self]
        · have : ju.val + L - 1 = L + (ju.val - 1) := by omega
          have hmod : (ju.val - 1) % L = ju.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [this, Nat.add_mod_left, hmod]
          have h2 : ju.val - 1 + 1 = ju.val := by omega
          rw [h2, Nat.mod_eq_of_lt hju]
      · dsimp only [n3]
        split_ifs with h1 h2
        · right; left
          exact ⟨(cub3V_cub3Idx ..).symm, h1, (cub3J_cub3Idx ..).symm, (cub3I_cub3Idx ..).symm⟩
        · right; right; left
          have hiu_eq : iu = ju := not_not.mp h1
          refine ⟨hiu_eq, ?_, h2.1, h2.2.2, ?_, ?_⟩
          · rw [cub3I_cub3Idx, cub3J_cub3Idx]
          · rw [cub3V_cub3Idx]
          · rw [cub3I_cub3Idx]
        · right; right; right
          have hiu_eq : iu = ju := not_not.mp h1
          refine ⟨(cub3V_cub3Idx ..).symm, hiu_eq, ?_, ?_, ?_⟩
          · rw [cub3I_cub3Idx, cub3J_cub3Idx]
          · rintro ⟨hw, hadj⟩; exact h2 ⟨hw, hw, hadj⟩
          · rw [cub3I_cub3Idx]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hn23]
  · simp [hn12, hn13]

private theorem cub3Graph_halfVS_to_bisection {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin (2 * n)))
    [DecidableRel H.Adj] (b : ℕ) (h : HasHalfVertexSeparator (cub3Graph H b) (2 * b)) :
    ∃ A : Finset (Fin (2 * n)), A.card = n ∧ (H.interedges A Aᶜ).card ≤ b := by
  let N := 2 * n
  let L := cub3RingLen N b
  have hL6 : 6 ≤ L := by unfold L cub3RingLen; omega
  have hL_ge_2N : 2 * N ≤ L := by unfold L cub3RingLen; omega
  have hL_gt_b : 4 * b + 2 < L := by unfold L cub3RingLen; omega
  rcases h with ⟨S, S₁, S₂, hSS₁, hSS₂, hS₁S₂, huniv, hS_card, hS₁S₂_card, hno_edge⟩
  have hpart_mem : ∀ u : Fin (cub3NumVerts N b), u ∈ S ∨ u ∈ S₁ ∨ u ∈ S₂ := by
    intro u
    have hu : u ∈ S ∪ S₁ ∪ S₂ := huniv ▸ Finset.mem_univ u
    simp only [Finset.mem_union] at hu; tauto
  let ring (v : Fin N) (i : Fin L) : Finset (Fin (cub3NumVerts N b)) :=
    Finset.univ.image fun j : Fin L => cub3Idx v i j
  have hring_mono : ∀ (v : Fin N) (i : Fin L), Disjoint (ring v i) S →
      (∀ j : Fin L, cub3Idx v i j ∈ S₁) ∨ (∀ j : Fin L, cub3Idx v i j ∈ S₂) := by
    intro v i hdisj
    have hmem_S12 : ∀ j : Fin L, cub3Idx v i j ∈ S₁ ∨ cub3Idx v i j ∈ S₂ := by
      intro j
      rcases hpart_mem (cub3Idx v i j) with hS | h1 | h2
      · exfalso
        exact (Finset.disjoint_left.mp hdisj) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hS
      · exact Or.inl h1
      · exact Or.inr h2
    have hstep : ∀ (j : ℕ) (hj : j < L),
        (cub3Idx v i ⟨0, by omega⟩ ∈ S₁ → cub3Idx v i ⟨j, hj⟩ ∈ S₁) ∧
        (cub3Idx v i ⟨0, by omega⟩ ∈ S₂ → cub3Idx v i ⟨j, hj⟩ ∈ S₂) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨id, id⟩
      | succ k ih =>
        intro hk
        have hk' : k < L := by omega
        have hadj : (cub3Graph H b).Adj (cub3Idx v i ⟨k, hk'⟩) (cub3Idx v i ⟨k + 1, hk⟩) := by
          rw [cub3Graph_adj_iff]
          left
          refine ⟨by rw [cub3V_cub3Idx, cub3V_cub3Idx], by rw [cub3I_cub3Idx, cub3I_cub3Idx],
            Or.inl ?_⟩
          rw [cub3J_cub3Idx, cub3J_cub3Idx]
          exact Nat.mod_eq_of_lt hk
        obtain ⟨ih1, ih2⟩ := ih hk'
        constructor
        · intro h0
          rcases hmem_S12 ⟨k + 1, hk⟩ with h1 | h2
          · exact h1
          · exact absurd hadj (hno_edge _ (ih1 h0) _ h2)
        · intro h0
          rcases hmem_S12 ⟨k + 1, hk⟩ with h1 | h2
          · exact absurd ((cub3Graph H b).adj_comm _ _ |>.mp hadj) (hno_edge _ h1 _ (ih2 h0))
          · exact h2
    rcases hmem_S12 ⟨0, by omega⟩ with h0 | h0
    · left; intro j; exact (hstep j.val j.isLt).1 h0
    · right; intro j; exact (hstep j.val j.isLt).2 h0
  have hcluster_same : ∀ (v : Fin N) (i₁ i₂ : Fin L),
      Disjoint (ring v i₁) S → Disjoint (ring v i₂) S →
      (∀ j, cub3Idx v i₁ j ∈ S₁) → (∀ j, cub3Idx v i₂ j ∈ S₂) → False := by
    intro v i₁ i₂ _ _ h1 h2
    by_cases heq : i₁ = i₂
    · subst heq
      exact (Finset.disjoint_left.mp hS₁S₂) (h1 ⟨0, by omega⟩) (h2 ⟨0, by omega⟩)
    · have hadj : (cub3Graph H b).Adj (cub3Idx v i₁ i₂) (cub3Idx v i₂ i₁) := by
        rw [cub3Graph_adj_iff]; right; left
        refine ⟨by rw [cub3V_cub3Idx, cub3V_cub3Idx], ?_, ?_, ?_⟩
        · rw [cub3I_cub3Idx, cub3J_cub3Idx]; exact heq
        · rw [cub3I_cub3Idx, cub3J_cub3Idx]
        · rw [cub3J_cub3Idx, cub3I_cub3Idx]
      exact hno_edge _ (h1 i₂) _ (h2 i₁) hadj
  have hex_untouched : ∀ v : Fin N, ∃ i : Fin L, Disjoint (ring v i) S := by
    intro v
    by_contra hno
    push Not at hno
    have hge : L ≤ S.card := by
      trans (Finset.univ : Finset (Fin L)).card
      · simp
      · refine Finset.card_le_card_of_injOn
          (fun i : Fin L =>
            have hex : ∃ u, u ∈ ring v i ∧ u ∈ S := Finset.not_disjoint_iff.mp (hno i)
            Classical.choose hex)
          (fun i _ => (Classical.choose_spec (Finset.not_disjoint_iff.mp (hno i))).2) ?_
        intro i₁ _ i₂ _ heq
        dsimp only at heq
        have h1 := (Classical.choose_spec (Finset.not_disjoint_iff.mp (hno i₁))).1
        have h2 := (Classical.choose_spec (Finset.not_disjoint_iff.mp (hno i₂))).1
        rw [heq] at h1
        obtain ⟨j₁, _, hj1⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, hj2⟩ := Finset.mem_image.mp h2
        exact (cub3Idx_injective (hj1.trans hj2.symm)).2.1
    omega
  let A : Finset (Fin N) := Finset.univ.filter fun v =>
    ∃ i : Fin L, Disjoint (ring v i) S ∧ ∀ j : Fin L, cub3Idx v i j ∈ S₁
  have hA_untouched : ∀ (v : Fin N) (i : Fin L), Disjoint (ring v i) S →
      (v ∈ A → ∀ j, cub3Idx v i j ∈ S₁) ∧ (v ∉ A → ∀ j, cub3Idx v i j ∈ S₂) := by
    intro v i hdisj
    constructor
    · intro hv
      obtain ⟨i₀, hi₀_d, hi₀_1⟩ := (Finset.mem_filter.mp hv).2
      rcases hring_mono v i hdisj with h1 | h2
      · exact h1
      · exact absurd h2 fun h2 => hcluster_same v i₀ i hi₀_d hdisj hi₀_1 h2
    · intro hv
      rcases hring_mono v i hdisj with h1 | h2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hdisj, h1⟩) hv
      · exact h2
  let wrong1 := S₁.filter fun u => cub3V u ∉ A
  let wrong2 := S₂.filter fun u => cub3V u ∈ A
  let touchedPairs : Finset (Fin N × Fin L) := S.image fun s => (cub3V s, cub3I s)
  have hwrong_le : ∀ (W : Finset (Fin (cub3NumVerts N b))),
      (∀ u ∈ W, (cub3V u, cub3I u) ∈ touchedPairs) → W.card ≤ S.card * L := by
    intro W hW
    have hsub : W ⊆ touchedPairs.biUnion fun p => ring p.1 p.2 := by
      intro u hu
      refine Finset.mem_biUnion.mpr ⟨(cub3V u, cub3I u), hW u hu, ?_⟩
      exact Finset.mem_image.mpr ⟨cub3J u, Finset.mem_univ _, cub3Idx_decode u⟩
    calc W.card ≤ (touchedPairs.biUnion fun p => ring p.1 p.2).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ touchedPairs, (ring p.1 p.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ touchedPairs, L := Finset.sum_le_sum fun p _ => by
          calc (ring p.1 p.2).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
            _ = L := by simp
      _ = touchedPairs.card * L := by simp
      _ ≤ S.card * L := Nat.mul_le_mul_right L Finset.card_image_le
  have hwrong1_le : wrong1.card ≤ S.card * L := by
    refine hwrong_le wrong1 fun u hu => ?_
    obtain ⟨hu1, huA⟩ := Finset.mem_filter.mp hu
    have hnotd : ¬ Disjoint (ring (cub3V u) (cub3I u)) S := fun hd =>
      (Finset.disjoint_left.mp hS₁S₂) hu1
        (cub3Idx_decode u ▸ (hA_untouched (cub3V u) (cub3I u) hd).2 huA (cub3J u))
    obtain ⟨s, hs_r, hs_S⟩ := Finset.not_disjoint_iff.mp hnotd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs_r
    refine Finset.mem_image.mpr ⟨cub3Idx (cub3V u) (cub3I u) j, hs_S, ?_⟩
    exact Prod.ext (cub3V_cub3Idx ..) (cub3I_cub3Idx ..)
  have hwrong2_le : wrong2.card ≤ S.card * L := by
    refine hwrong_le wrong2 fun u hu => ?_
    obtain ⟨hu2, huA⟩ := Finset.mem_filter.mp hu
    have hnotd : ¬ Disjoint (ring (cub3V u) (cub3I u)) S := fun hd =>
      (Finset.disjoint_left.mp hS₁S₂)
        (cub3Idx_decode u ▸ (hA_untouched (cub3V u) (cub3I u) hd).1 huA (cub3J u)) hu2
    obtain ⟨s, hs_r, hs_S⟩ := Finset.not_disjoint_iff.mp hnotd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs_r
    refine Finset.mem_image.mpr ⟨cub3Idx (cub3V u) (cub3I u) j, hs_S, ?_⟩
    exact Prod.ext (cub3V_cub3Idx ..) (cub3I_cub3Idx ..)
  let clA : Finset (Fin (cub3NumVerts N b)) := Finset.univ.filter fun u => cub3V u ∈ A
  have hclA_card : clA.card = A.card * (L * L) := by
    trans (A ×ˢ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)))).card
    · refine Finset.card_bij (fun u _ => (cub3V u, (cub3I u, cub3J u))) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · intro u₁ _ u₂ _ heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        rw [← cub3Idx_decode u₁, ← cub3Idx_decode u₂, h1, h2, h3]
      · intro p hp
        have hpA := (Finset.mem_product.mp hp).1
        refine ⟨cub3Idx p.1 p.2.1 p.2.2, ?_, ?_⟩
        · simp [clA, cub3V_cub3Idx, hpA]
        · exact Prod.ext (cub3V_cub3Idx ..)
            (Prod.ext (cub3I_cub3Idx ..) (cub3J_cub3Idx ..))
    · simp
  have hS1_le : S₁.card ≤ clA.card + wrong1.card := by
    have hsub : S₁ ⊆ clA ∪ wrong1 := by
      intro u hu
      by_cases hA : cub3V u ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hA⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hclA_le : clA.card ≤ S₁.card + wrong2.card + S.card := by
    have hsub : clA ⊆ S₁ ∪ wrong2 ∪ S := by
      intro u hu
      have huA : cub3V u ∈ A := (Finset.mem_filter.mp hu).2
      rcases hpart_mem u with hS | h1 | h2
      · exact Finset.mem_union_right _ hS
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h2, huA⟩))
    calc clA.card ≤ (S₁ ∪ wrong2 ∪ S).card := Finset.card_le_card hsub
      _ ≤ (S₁ ∪ wrong2).card + S.card := Finset.card_union_le _ _
      _ ≤ S₁.card + wrong2.card + S.card := by linarith [Finset.card_union_le S₁ wrong2]
  have htot : S.card + S₁.card + S₂.card = N * (L * L) := by
    have h1 := Finset.card_union_of_disjoint hSS₁
    have hdisj12 : Disjoint (S ∪ S₁) S₂ := Finset.disjoint_union_left.mpr ⟨hSS₂, hS₁S₂⟩
    have h2 := Finset.card_union_of_disjoint hdisj12
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h2
    change N * L * L = _ at h2
    nlinarith
  have hA_card : A.card = n := by
    have hSL : S.card * L ≤ 2 * b * L := Nat.mul_le_mul_right L hS_card
    have h1 : 2 * A.card * (L * L) ≤ N * (L * L) + 4 * b * L + 2 * b := by
      nlinarith [hclA_card, hS1_le, hclA_le, hwrong1_le, hwrong2_le, hS₁S₂_card, htot, hS_card, hSL]
    have h2 : N * (L * L) ≤ 2 * A.card * (L * L) + 4 * b * L + 2 * b := by
      nlinarith [hclA_card, hS1_le, hclA_le, hwrong1_le, hwrong2_le, hS₁S₂_card, htot, hS_card, hSL]
    have hsmall : 4 * b * L + 2 * b < 2 * (L * L) := by nlinarith [hL_gt_b, hL6]
    have h2A : 2 * A.card = 2 * n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * A.card + 2 ≤ N := by omega
        nlinarith
      · have : N + 2 ≤ 2 * A.card := by omega
        nlinarith
    omega
  have hcut_le : (H.interedges A Aᶜ).card ≤ b := by
    let bridges : Finset ((Fin N × Fin N) × Fin 2) := (H.interedges A Aᶜ) ×ˢ Finset.univ
    have hbr_card : bridges.card = 2 * (H.interedges A Aᶜ).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    have hex_s : ∀ q ∈ bridges,
        ∃ s ∈ S,
          (cub3V s = q.1.1 ∧ (cub3I s).val = 2 * q.1.2.val + q.2.val) ∨
          (cub3V s = q.1.2 ∧ (cub3I s).val = 2 * q.1.1.val + q.2.val) := by
      intro q hq
      obtain ⟨he, _⟩ := Finset.mem_product.mp hq
      obtain ⟨hvA, hwAc, hadj⟩ := (SimpleGraph.mem_interedges_iff _).mp he
      have hwA : q.1.2 ∉ A := Finset.mem_compl.mp hwAc
      let i_v : Fin L := ⟨2 * q.1.2.val + q.2.val, by omega⟩
      let i_w : Fin L := ⟨2 * q.1.1.val + q.2.val, by omega⟩
      let u_v := cub3Idx q.1.1 i_v i_v
      let u_w := cub3Idx q.1.2 i_w i_w
      have hbr_adj : (cub3Graph H b).Adj u_v u_w := by
        rw [cub3Graph_adj_iff]; right; right; left
        have hdiv : i_v.val / 2 = q.1.2.val := by change (2 * q.1.2.val + q.2.val) / 2 = _; omega
        have hmod : i_v.val % 2 = q.2.val := by change (2 * q.1.2.val + q.2.val) % 2 = _; omega
        refine ⟨by rw [cub3I_cub3Idx, cub3J_cub3Idx], by rw [cub3I_cub3Idx, cub3J_cub3Idx],
          by rw [cub3I_cub3Idx, hdiv]; exact q.1.2.isLt, ?_, ?_, ?_⟩
        · rw [cub3V_cub3Idx]
          have hfin : (⟨(cub3I u_v).val / 2, by rw [cub3I_cub3Idx, hdiv]; exact q.1.2.isLt⟩ :
              Fin N) = q.1.2 := Fin.ext (by dsimp only; rw [cub3I_cub3Idx, hdiv])
          rwa [hfin]
        · rw [cub3V_cub3Idx, cub3I_cub3Idx, hdiv]
        · rw [cub3I_cub3Idx, cub3V_cub3Idx, cub3I_cub3Idx, hmod]
      by_cases hd1 : Disjoint (ring q.1.1 i_v) S
      · by_cases hd2 : Disjoint (ring q.1.2 i_w) S
        · exfalso
          have hu1 : u_v ∈ S₁ := (hA_untouched q.1.1 i_v hd1).1 hvA i_v
          have hu2 : u_w ∈ S₂ := (hA_untouched q.1.2 i_w hd2).2 hwA i_w
          exact hno_edge u_v hu1 u_w hu2 hbr_adj
        · obtain ⟨s, hs_r, hs_S⟩ := Finset.not_disjoint_iff.mp hd2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs_r
          exact ⟨cub3Idx q.1.2 i_w j, hs_S, Or.inr ⟨cub3V_cub3Idx .., by rw [cub3I_cub3Idx]⟩⟩
      · obtain ⟨s, hs_r, hs_S⟩ := Finset.not_disjoint_iff.mp hd1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs_r
        exact ⟨cub3Idx q.1.1 i_v j, hs_S, Or.inl ⟨cub3V_cub3Idx .., by rw [cub3I_cub3Idx]⟩⟩
    have hbr_le_S : bridges.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun q => if hq : q ∈ bridges then Classical.choose (hex_s q hq) else ⟨0, by
          change 0 < N * L * L; nlinarith⟩)
        (fun q hq => by
          simp only [Finset.mem_coe] at hq ⊢
          simp only [hq, ↓reduceDIte]
          exact (Classical.choose_spec (hex_s q hq)).1) ?_
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe] at hq₁ hq₂
      simp only [hq₁, hq₂, ↓reduceDIte] at heq
      have hs1 := (Classical.choose_spec (hex_s q₁ hq₁)).2
      have hs2 := (Classical.choose_spec (hex_s q₂ hq₂)).2
      rw [heq] at hs1
      have h1A := ((SimpleGraph.mem_interedges_iff _).mp (Finset.mem_product.mp hq₁).1).1
      have h1B := Finset.mem_compl.mp
        ((SimpleGraph.mem_interedges_iff _).mp (Finset.mem_product.mp hq₁).1).2.1
      have h2A := ((SimpleGraph.mem_interedges_iff _).mp (Finset.mem_product.mp hq₂).1).1
      have h2B := Finset.mem_compl.mp
        ((SimpleGraph.mem_interedges_iff _).mp (Finset.mem_product.mp hq₂).1).2.1
      rcases hs1 with ⟨hv1, hi1⟩ | ⟨hv1, hi1⟩ <;> rcases hs2 with ⟨hv2, hi2⟩ | ⟨hv2, hi2⟩
      · have hv : q₁.1.1 = q₂.1.1 := hv1.symm.trans hv2
        have hi : 2 * q₁.1.2.val + q₁.2.val = 2 * q₂.1.2.val + q₂.2.val := hi1.symm.trans hi2
        exact Prod.ext (Prod.ext hv (Fin.ext (by omega))) (Fin.ext (by omega))
      · exfalso; exact h2B ((hv1.symm.trans hv2) ▸ h1A)
      · exfalso; exact h1B ((hv2.symm.trans hv1) ▸ h2A)
      · have hw : q₁.1.2 = q₂.1.2 := hv1.symm.trans hv2
        have hi : 2 * q₁.1.1.val + q₁.2.val = 2 * q₂.1.1.val + q₂.2.val := hi1.symm.trans hi2
        exact Prod.ext (Prod.ext (Fin.ext (by omega)) hw) (Fin.ext (by omega))
    omega
  exact ⟨A, hA_card, hcut_le⟩

private theorem cub3Graph_bisection_to_halfVS {n : ℕ} (H : SimpleGraph (Fin (2 * n)))
    [DecidableRel H.Adj] (b : ℕ)
    (h : ∃ A : Finset (Fin (2 * n)), A.card = n ∧ (H.interedges A Aᶜ).card ≤ b) :
    HasHalfVertexSeparator (cub3Graph H b) (2 * b) := by
  let N := 2 * n
  let L := cub3RingLen N b
  have hL_ge_2N : 2 * N ≤ L := by unfold L cub3RingLen; omega
  rcases h with ⟨A, hA_card, hcut_le⟩
  have hAc_card : Aᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hA_card]; omega
  let SA : Finset (Fin (cub3NumVerts N b)) :=
    (H.interedges A Aᶜ).image fun e =>
      let p : Fin L := ⟨2 * e.2.val, by omega⟩
      cub3Idx e.1 p p
  let SB : Finset (Fin (cub3NumVerts N b)) :=
    (H.interedges A Aᶜ).image fun e =>
      let p : Fin L := ⟨2 * e.1.val + 1, by omega⟩
      cub3Idx e.2 p p
  let clA : Finset (Fin (cub3NumVerts N b)) := Finset.univ.filter fun u => cub3V u ∈ A
  let clB : Finset (Fin (cub3NumVerts N b)) := Finset.univ.filter fun u => cub3V u ∉ A
  have hSA_sub : SA ⊆ clA := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cub3V_cub3Idx]; exact ((SimpleGraph.mem_interedges_iff _).mp he).1⟩
  have hSB_sub : SB ⊆ clB := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [cub3V_cub3Idx]; exact Finset.mem_compl.mp ((SimpleGraph.mem_interedges_iff _).mp he).2.1⟩
  have hSA_card : SA.card = (H.interedges A Aᶜ).card := by
    refine Finset.card_image_of_injective _ fun e₁ e₂ heq => ?_
    have h1 := (cub3Idx_injective heq).1
    have h2 := congrArg Fin.val (cub3Idx_injective heq).2.1
    change 2 * e₁.2.val = 2 * e₂.2.val at h2
    exact Prod.ext h1 (Fin.ext (by omega))
  have hSB_card : SB.card = (H.interedges A Aᶜ).card := by
    refine Finset.card_image_of_injective _ fun e₁ e₂ heq => ?_
    have h2 := (cub3Idx_injective heq).1
    have h1 := congrArg Fin.val (cub3Idx_injective heq).2.1
    change 2 * e₁.1.val + 1 = 2 * e₂.1.val + 1 at h1
    exact Prod.ext (Fin.ext (by omega)) h2
  have hdisj_AB : Disjoint clA clB := by
    rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2 h1
  have hdisj_SASB : Disjoint SA SB := hdisj_AB.mono hSA_sub hSB_sub
  let S := SA ∪ SB
  let S₁ := clA \ SA
  let S₂ := clB \ SB
  have hcl_card : ∀ (T : Finset (Fin N)),
      (Finset.univ.filter fun u : Fin (cub3NumVerts N b) => cub3V u ∈ T).card =
        T.card * (L * L) := by
    intro T
    trans (T ×ˢ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)))).card
    · refine Finset.card_bij (fun u _ => (cub3V u, (cub3I u, cub3J u))) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · intro u₁ _ u₂ _ heq
        rw [← cub3Idx_decode u₁, ← cub3Idx_decode u₂,
          (Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).1,
          (Prod.mk.inj (Prod.mk.inj heq).2).2]
      · intro p hp
        refine ⟨cub3Idx p.1 p.2.1 p.2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [cub3V_cub3Idx]; exact (Finset.mem_product.mp hp).1⟩,
          Prod.ext (cub3V_cub3Idx ..) (Prod.ext (cub3I_cub3Idx ..) (cub3J_cub3Idx ..))⟩
    · simp
  have hclA_card : clA.card = n * (L * L) := by rw [hcl_card A, hA_card]
  have hclB_card : clB.card = n * (L * L) := by
    have : clB = Finset.univ.filter fun u : Fin (cub3NumVerts N b) => cub3V u ∈ Aᶜ := by
      ext u; simp [clB]
    rw [this, hcl_card Aᶜ, hAc_card]
  refine ⟨S, S₁, S₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u hu hu1
    obtain ⟨huA, huSA⟩ := Finset.mem_sdiff.mp hu1
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact huSA h1
    · exact (Finset.disjoint_left.mp hdisj_AB) huA (hSB_sub h2)
  · rw [Finset.disjoint_left]; intro u hu hu2
    obtain ⟨huB, huSB⟩ := Finset.mem_sdiff.mp hu2
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.disjoint_left.mp hdisj_AB) (hSA_sub h1) huB
    · exact huSB h2
  · exact hdisj_AB.mono Finset.sdiff_subset Finset.sdiff_subset
  · ext u
    refine ⟨fun _ => Finset.mem_univ u, fun _ => ?_⟩
    by_cases hA : cub3V u ∈ A
    · have huA : u ∈ clA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
      by_cases h1 : u ∈ SA
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huA, h1⟩))
    · have huB : u ∈ clB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
      by_cases h2 : u ∈ SB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huB, h2⟩)
  · rw [Finset.card_union_of_disjoint hdisj_SASB, hSA_card, hSB_card]; omega
  · rw [Finset.card_sdiff_of_subset hSA_sub, Finset.card_sdiff_of_subset hSB_sub,
      hclA_card, hclB_card, hSA_card, hSB_card]
  · intro u hu v hv hadj
    obtain ⟨huA, huSA⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvB, hvSB⟩ := Finset.mem_sdiff.mp hv
    have huA' : cub3V u ∈ A := (Finset.mem_filter.mp huA).2
    have hvB' : cub3V v ∉ A := (Finset.mem_filter.mp hvB).2
    have hVne : cub3V u ≠ cub3V v := fun h => hvB' (h ▸ huA')
    rw [cub3Graph_adj_iff] at hadj
    rcases hadj with ⟨hV, _⟩ | ⟨hV, _⟩ | ⟨h1, h2, hw, hadjH, h5, h6⟩ | ⟨hV, _⟩
    · exact hVne hV
    · exact hVne hV
    · have hw_eq : (⟨(cub3I u).val / 2, hw⟩ : Fin N) = cub3V v := Fin.ext h5.symm
      rw [hw_eq] at hadjH
      have he_mem : (cub3V u, cub3V v) ∈ H.interedges A Aᶜ :=
        (SimpleGraph.mem_interedges_iff _).mpr ⟨huA', Finset.mem_compl.mpr hvB', hadjH⟩
      by_cases hmod : (cub3I u).val % 2 = 0
      · apply huSA
        refine Finset.mem_image.mpr ⟨(cub3V u, cub3V v), he_mem, ?_⟩
        dsimp only
        have hval : 2 * (cub3V v).val = (cub3I u).val := by omega
        have hi_eq : (⟨2 * (cub3V v).val, by have := (cub3V v).isLt; omega⟩ : Fin L) = cub3I u :=
          Fin.ext hval
        calc cub3Idx (cub3V u) ⟨2 * (cub3V v).val, by have := (cub3V v).isLt; omega⟩
              ⟨2 * (cub3V v).val, by have := (cub3V v).isLt; omega⟩
            = cub3Idx (cub3V u) (cub3I u) (cub3J u) := by rw [hi_eq, h1]
          _ = u := cub3Idx_decode u
      · have hmod1 : (cub3I u).val % 2 = 1 := by omega
        apply hvSB
        refine Finset.mem_image.mpr ⟨(cub3V u, cub3V v), he_mem, ?_⟩
        dsimp only
        have hval : 2 * (cub3V u).val + 1 = (cub3I v).val := by omega
        have hi_eq :
            (⟨2 * (cub3V u).val + 1, by have := (cub3V u).isLt; omega⟩ : Fin L) = cub3I v :=
          Fin.ext hval
        calc cub3Idx (cub3V v) ⟨2 * (cub3V u).val + 1, by have := (cub3V u).isLt; omega⟩
              ⟨2 * (cub3V u).val + 1, by have := (cub3V u).isLt; omega⟩
            = cub3Idx (cub3V v) (cub3I v) (cub3J v) := by rw [hi_eq, h2]
          _ = v := cub3Idx_decode v
    · exact hVne hV

/-- Correctness of Step B (`MinBisection` ↔ `HalfVertexSeparator` on `cub3Graph H b`). -/
theorem cub3Graph_halfVS_iff {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin (2 * n)))
    [DecidableRel H.Adj] (b : ℕ) :
    HasHalfVertexSeparator (cub3Graph H b) (2 * b) ↔
      ∃ A : Finset (Fin (2 * n)), A.card = n ∧ (H.interedges A Aᶜ).card ≤ b :=
  ⟨cub3Graph_halfVS_to_bisection hn H b, cub3Graph_bisection_to_halfVS H b⟩

/-! ## Polynomial-Time Computability of `cub3AdjNat` from `SimpleMaxCutInstance` -/

/-- For a `SimpleMaxCutInstance`, `b = n² - min x.bound n²` is poly-time computable in unary. -/
theorem computableInPolyTime_maxCutBisBound :
    ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        n * n - min x.bound (n * n))
      encSimpleMaxCut encUnary := by
  have hn : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by fun_prop
  have hn2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := ComputableInPolyTime.unary_mul.comp (hn.prod hn)
  have hK : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hmin : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length))
      encSimpleMaxCut encUnary := by
    have h := ComputableInPolyTime.binary_min_unary.comp (hn2.prod hK)
    convert h using 1; funext x; exact Nat.min_comm _ _
  exact ComputableInPolyTime.unary_sub.comp (hn2.prod hmin)

/-- The adjacency function `cub3AdjNat` applied to `minBisGraph (graphOnFin x.graph)` is
computable in polynomial time on `SimpleMaxCutInstance × (ℕ × ℕ)` (unary vertex indices). -/
theorem computableInPolyTime_cub3AdjNat_maxCut :
    ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) =>
        let vs := q.1.graph.distinctVertices
        let n := vs.length
        let b := n * n - min q.1.bound (n * n)
        let adjH : ℕ → ℕ → Bool := fun a c =>
          decide (a ≠ c) &&
            !(decide (a < n) && decide (c < n) &&
              q.1.graph.adjBool (vs.getD a 0) (vs.getD c 0))
        cub3AdjNat (2 * n) adjH b q.2.1 q.2.2)
      (encPair encSimpleMaxCut (encPair encUnary encUnary)) encBool := by
  let encQ := encPair encSimpleMaxCut (encPair encUnary encUnary)
  have hq_x : ComputableInPolyTime (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.1)
      encQ encSimpleMaxCut := ComputableInPolyTime.fst encSimpleMaxCut (encPair encUnary encUnary)
  have hq_u : ComputableInPolyTime (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.2.1)
      encQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encSimpleMaxCut (encPair encUnary encUnary))
  have hq_v : ComputableInPolyTime (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.2.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encSimpleMaxCut (encPair encUnary encUnary))
  have hq_g : ComputableInPolyTime (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.1.graph)
      encQ encGraph := by fun_prop
  have hq_vs : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.1.graph.distinctVertices)
      encQ (encList encNat) := by fun_prop
  have hq_n : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => q.1.graph.distinctVertices.length)
      encQ encUnary := (ComputableInPolyTime.length_list encNat).comp hq_vs
  have hq_N : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) => 2 * q.1.graph.distinctVertices.length)
      encQ encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq_n)
  have hq_b := computableInPolyTime_maxCutBisBound.comp hq_x
  have hq_L : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) =>
        cub3RingLen (2 * q.1.graph.distinctVertices.length)
          (q.1.graph.distinctVertices.length * q.1.graph.distinctVertices.length -
            min q.1.bound (q.1.graph.distinctVertices.length * q.1.graph.distinctVertices.length)))
      encQ encUnary := by
    unfold cub3RingLen
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hq_N)).prod
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hq_b)))).prod
        (ComputableInPolyTime.const 6))
  have hq_L2 := ComputableInPolyTime.unary_mul.comp (hq_L.prod hq_L)
  have hq_NL2 := ComputableInPolyTime.unary_mul.comp (hq_N.prod hq_L2)
  have hdiv {a c : SimpleMaxCutInstance × (ℕ × ℕ) → ℕ}
      (ha : ComputableInPolyTime a encQ encUnary) (hc : ComputableInPolyTime c encQ encUnary) :
      ComputableInPolyTime (fun q => a q / c q) encQ encUnary :=
    computableInPolyTime_unary_div.comp (ha.prod hc)
  have hmod {a c : SimpleMaxCutInstance × (ℕ × ℕ) → ℕ}
      (ha : ComputableInPolyTime a encQ encUnary) (hc : ComputableInPolyTime c encQ encUnary) :
      ComputableInPolyTime (fun q => a q % c q) encQ encUnary :=
    computableInPolyTime_unary_mod.comp (ha.prod hc)
  have heq_u {a c : SimpleMaxCutInstance × (ℕ × ℕ) → ℕ}
      (ha : ComputableInPolyTime a encQ encUnary) (hc : ComputableInPolyTime c encQ encUnary) :
      ComputableInPolyTime (fun q => decide (a q = c q)) encQ encBool :=
    ComputableInPolyTime.unary_beq ha hc
  have hne_u {a c : SimpleMaxCutInstance × (ℕ × ℕ) → ℕ}
      (ha : ComputableInPolyTime a encQ encUnary) (hc : ComputableInPolyTime c encQ encUnary) :
      ComputableInPolyTime (fun q => decide (a q ≠ c q)) encQ encBool := by
    have h := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq ha hc)
    convert h using 1; funext q; rw [Bool.eq_iff_iff]; simp
  have hvu := hdiv hq_u hq_L2
  have hvv := hdiv hq_v hq_L2
  have hiu := hdiv (hmod hq_u hq_L2) hq_L
  have hiv := hdiv (hmod hq_v hq_L2) hq_L
  have hju := hmod hq_u hq_L
  have hjv := hmod hq_v hq_L
  have hiu_d2 := hdiv hiu (ComputableInPolyTime.const 2)
  have hiu_m2 := hmod hiu (ComputableInPolyTime.const 2)
  have hadjH_comp : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) =>
        let vs := q.1.graph.distinctVertices
        let n := vs.length
        let b := n * n - min q.1.bound (n * n)
        let L := cub3RingLen (2 * n) b
        let L2 := L * L
        let a := q.2.1 / L2
        let c := (q.2.1 % L2) / L / 2
        decide (a ≠ c) &&
          !(decide (a < n) && decide (c < n) &&
            q.1.graph.adjBool (vs.getD a 0) (vs.getD c 0)))
      encQ encBool := by
    have hga := ComputableInPolyTime.listGetDWithInput hq_vs hvu 0
    have hgc := ComputableInPolyTime.listGetDWithInput hq_vs hiu_d2 0
    have hadjG := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hq_g hga hgc
    exact ComputableInPolyTime.bool_and' (hne_u hvu hiu_d2)
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.unary_lt.comp (hvu.prod hq_n))
            (ComputableInPolyTime.unary_lt.comp (hiu_d2.prod hq_n)))
          hadjG))
  have hpartner : ComputableInPolyTime
      (fun q : SimpleMaxCutInstance × (ℕ × ℕ) =>
        let n := q.1.graph.distinctVertices.length
        let b := n * n - min q.1.bound (n * n)
        let L := cub3RingLen (2 * n) b
        portPartner ((q.2.1 % (L * L)) / L))
      encQ encUnary := by
    have h := (heq_u hiu_m2 (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.unary_add.comp (hiu.prod (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.unary_sub.comp (hiu.prod (ComputableInPolyTime.const 1)))
    convert h using 1
    funext q
    simp only [portPartner, Function.comp_apply, decide_eq_true_eq]
  have h1 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (heq_u hvu hvv) (heq_u hiu hiv))
    (ComputableInPolyTime.bool_or'
      (heq_u (hmod (ComputableInPolyTime.unary_add.comp
        (hju.prod (ComputableInPolyTime.const 1))) hq_L) hjv)
      (heq_u (hmod (ComputableInPolyTime.unary_add.comp
        (hjv.prod (ComputableInPolyTime.const 1))) hq_L) hju))
  have h2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (heq_u hvu hvv) (hne_u hiu hju))
      (heq_u hiu hjv))
    (heq_u hju hiv)
  have h3 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (heq_u hiu hju) (heq_u hiv hjv))
          (ComputableInPolyTime.unary_lt.comp (hiu_d2.prod hq_N)))
        hadjH_comp)
      (heq_u hvv hiu_d2))
    (heq_u hiv (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hvu)).prod
        hiu_m2)))
  have h4 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (heq_u hvu hvv) (heq_u hiu hju))
        (heq_u hiv hjv))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt.comp (hiu_d2.prod hq_N))
          hadjH_comp)))
    (heq_u hiv hpartner)
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt.comp (hq_u.prod hq_NL2))
    (ComputableInPolyTime.unary_lt.comp (hq_v.prod hq_NL2))
  unfold cub3AdjNat
  exact hcond.ite
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3) h4)
    (ComputableInPolyTime.const false)

end Papers.arxiv_2505_00296
