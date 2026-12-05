module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCAsymptotics
public import Papers.arxiv_2509_21729.MPCCoinCoupling
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main MPC Results: Theorem 4.3 and Result 1

Combines the concrete sublinear MPC binary-search protocol (`mpcBinarySearch`), its
data-independent coin coupling (`bsAllCoinsPMF`, `bsAllStepsGood_fail_prob_le`), asymptotic
threshold analysis (`exists_mpc_threshold`), and a `1`-round exact collection protocol for bounded
graph sizes (`mpcSmallCollect`) to prove:

* `Papers.arxiv_2509_21729.theorem_mpc`: **Theorem 4.3 (`theorem:mpc`)** — sublinear MPC
  algorithm running in `O(√(log n) · (log log n)²) = Õ(√(log n))` rounds with `O(n^δ)` memory per
  machine and `O(n^(1+δ) + m)` total memory attaining a `2(1+ε)^6`-approximate directed densest
  subgraph with probability at least `1 - 1 / n`.
* `Papers.arxiv_2509_21729.result_mpc`: **Result 1 (`result1`)** — `(2 + ε)`-approximate
  directed densest subgraph for arbitrary `ε > 0` and `δ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset Cslib.Probability.PMF
open scoped ENNReal

section SmallNProtocol

/-- `1`-round exact MPC collection protocol for bounded graph sizes `n < N₀`: every machine with
nonempty input forwards its raw edge buffer to machine `0`, which reconstructs `G` and outputs an
exact densest subgraph (`exists_isDensestSubgraph`). -/
noncomputable def mpcSmallCollect {V : Type*} [Fintype V] [Nonempty V]
    {N S n : ℕ} (eV : V ≃ Fin n) (hN_pos : 0 < N) :
    MPCProtocol N S 1 (Finset V × Finset V) where
  init _ raw := raw
  send _ _ raw := if raw = [] then ([], []) else ([], [(⟨0, hN_pos⟩, raw)])
  recv _ q _ inbox := if q.val = 0 then encWordLists (inbox.map Prod.snd) else []
  output finalRaw :=
    let es := (decWordLists (finalRaw ⟨0, hN_pos⟩)).flatMap (decodeEdgeList eV)
    let G_rec : Digraph V := ⟨fun u v ↦ (u, v) ∈ es⟩
    let hex := exists_isDensestSubgraph G_rec
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

/-- Exact validity and optimality of `mpcSmallCollect` on any `MPCEdgePartition` whose total edge
count `m` satisfies `3 * m ≤ S` and `S_in ≤ S`. -/
theorem mpcSmallCollect_spec {V : Type*} [Fintype V] [Nonempty V]
    {N_in N S_in S n : ℕ} (eV : V ≃ Fin n) (hN_pos : 0 < N) (hN_in : N_in ≤ N)
    (G : Digraph V) (part : MPCEdgePartition N_in S_in G)
    (hSin_S : S_in ≤ S)
    (hmem_S : 3 * (edgesBetween G Finset.univ Finset.univ).card ≤ S) :
    let input := encodeEdgePartition eV hN_in part
    let P := mpcSmallCollect (N := N) (S := S) eV hN_pos
    P.ValidOn input ∧ IsDensestSubgraph G (P.run input).1 (P.run input).2 := by
  classical
  intro input P
  have henc_nil : encodeEdgeList eV [] = [] :=
    List.eq_nil_of_length_eq_zero (by rw [encodeEdgeList_length]; rfl)
  have hflat_nd : ((List.finRange N_in).flatMap part.edges).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q _ ↦ part.nodup q, ?_⟩
    exact (List.nodup_finRange N_in).imp_of_mem fun {q₁ q₂} _ _ hne e h1 h2 ↦
      hne (part.disjoint q₁ q₂ e h1 h2)
  have hflat_len : ((List.finRange N_in).flatMap part.edges).length =
      (edgesBetween G Finset.univ Finset.univ).card := by
    rw [← List.toFinset_card_of_nodup hflat_nd]
    congr 1; ext e
    rw [List.mem_toFinset, List.mem_flatMap, mem_edgesBetween]
    simp only [List.mem_finRange, true_and, Finset.mem_univ, part.mem_iff]
  have hsum_edges : ((List.finRange N_in).map fun q ↦ (part.edges q).length).sum =
      (edgesBetween G Finset.univ Finset.univ).card := by
    rw [← hflat_len, List.length_flatMap]
  set outboxes : Fin N → List (Fin N × List ℕ) :=
    fun p ↦ if input p = [] then [] else [(⟨0, hN_pos⟩, input p)]
  have hinbox_words : ∀ q : Fin N, msgListWords (inboxOf outboxes q) ≤ S := by
    intro q
    by_cases hq0 : q.val = 0
    · have hq_eq : q = ⟨0, hN_pos⟩ := Fin.ext hq0
      have hcost_p : ∀ p : Fin N,
          msgListWords ((outboxes p).filterMap fun msg ↦
            if msg.1 = q then some (p, msg.2) else none) ≤
            if h : p.val < N_in then 3 * (part.edges ⟨p.val, h⟩).length else 0 := by
        intro p
        dsimp only [outboxes]
        by_cases hne : input p = []
        · rw [ite_eq_left hne]; simp [msgListWords_nil]
        · rw [ite_eq_right hne]
          simp only [List.filterMap_cons, List.filterMap_nil, hq_eq, ite_true,
            msgListWords_singleton]
          dsimp only [input] at hne ⊢
          rw [encodeEdgePartition_apply] at hne ⊢
          by_cases hp : p.val < N_in
          · rw [dite_eq_left hp] at hne ⊢
            rw [encodeEdgeList_length, dite_eq_left hp]
            have hpos : 1 ≤ (part.edges ⟨p.val, hp⟩).length := by
              by_contra h0
              have hnil : part.edges ⟨p.val, hp⟩ = [] := List.eq_nil_of_length_eq_zero (by omega)
              exact hne (hnil ▸ henc_nil)
            omega
          · rw [dite_eq_right hp] at hne; exact absurd rfl hne
      rw [inboxOf_eq, msgListWords_flatMap]
      have hle_sum :
          ((List.finRange N).map fun p ↦
              msgListWords ((outboxes p).filterMap fun msg ↦
                if msg.1 = q then some (p, msg.2) else none)).sum ≤
          ((List.finRange N).map fun p ↦
              if h : p.val < N_in then 3 * (part.edges ⟨p.val, h⟩).length else 0).sum := by
        have hgen : ∀ (l : List (Fin N)) (f g : Fin N → ℕ),
            (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
          intro l f g; induction l with
          | nil => intro _; simp
          | cons a as ih =>
            intro h; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            exact Nat.add_le_add (h a (List.mem_cons_self ..))
              (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))
        exact hgen _ _ _ fun p _ ↦ hcost_p p
      have hsum_eq :
          ((List.finRange N).map fun p ↦
              if h : p.val < N_in then 3 * (part.edges ⟨p.val, h⟩).length else 0).sum =
          3 * ((List.finRange N_in).map fun q ↦ (part.edges q).length).sum := by
        let f : ℕ → ℕ := fun j ↦ if h : j < N_in then 3 * (part.edges ⟨j, h⟩).length else 0
        have hfin_range : ∀ (m : ℕ) (g : ℕ → ℕ),
            ((List.finRange m).map fun p ↦ g p.val).sum = ((List.range m).map g).sum := by
          intro m g; induction m with
          | zero => simp
          | succ m ih =>
            rw [List.finRange_succ_last, List.range_succ, List.map_append, List.sum_append,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              List.map_singleton, List.sum_singleton, List.map_map]
            simpa [Function.comp_def, Fin.val_last] using congrArg (· + g m) ih
        have h1 : ((List.finRange N).map fun p ↦ f p.val).sum = ((List.range N).map f).sum :=
          hfin_range N f
        have h2 : ((List.range N).map f).sum = ((List.range N_in).map f).sum := by
          have hN_split : N = N_in + (N - N_in) := by omega
          conv_lhs => rw [hN_split, List.range_add]
          rw [List.map_append, List.sum_append, List.map_map]
          have hzero : ((List.range (N - N_in)).map (f ∘ (N_in + ·))).sum = 0 := by
            refine List.sum_eq_zero fun x hx ↦ ?_
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
            dsimp only [Function.comp_apply, f]
            exact dite_eq_right (by omega)
          rw [hzero, add_zero]
        have h3 : ((List.range N_in).map f).sum =
            ((List.finRange N_in).map fun q ↦ 3 * (part.edges q).length).sum := by
          rw [← hfin_range N_in f]
          congr 1
          refine List.map_congr_left fun q _ ↦ ?_
          dsimp only [f]
          exact dite_eq_left q.isLt
        change ((List.finRange N).map fun p ↦ f p.val).sum = _
        rw [h1, h2, h3, ← List.sum_map_mul_left]
      rw [hsum_eq, hsum_edges] at hle_sum
      exact hle_sum.trans hmem_S
    · have hnil : inboxOf outboxes q = [] := by
        rw [inboxOf_eq]
        dsimp only [outboxes]
        rw [List.flatMap_eq_nil_iff]
        intro p _
        split_ifs
        · rfl
        · simp [Fin.ext_iff, Ne.symm hq0]
      rw [hnil, msgListWords_nil]; exact Nat.zero_le S
  have hvalid : P.ValidOn input := by
    refine ⟨fun p ↦ (encodeEdgePartition_length_le eV hN_in part p).trans hSin_S, ?_, ?_, ?_⟩
    · intro k hk p
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact (encodeEdgePartition_length_le eV hN_in part p).trans hSin_S
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [MPCProtocol.execAt_succ, MPCProtocol.execAt_zero]
        dsimp only [P, mpcSmallCollect]
        by_cases hp0 : p.val = 0
        · rw [ite_eq_left hp0, encWordLists_length]
          have hsend_eq : (fun p : Fin N ↦
              (if input p = [] then (([] : List ℕ), [])
               else (([] : List ℕ), [(⟨0, hN_pos⟩, input p)])).2) = outboxes :=
            funext fun p ↦ by dsimp only [outboxes]; split_ifs <;> rfl
          rw [hsend_eq, ← msgListWords_eq_sum_snd]
          exact hinbox_words p
        · rw [ite_eq_right hp0]; simp
    · intro r p
      have hst : P.execAt input r.val r.isLt.le p = input p := by
        cases r with | mk rv hrv =>
          have : rv = 0 := by omega
          subst this; rfl
      rw [hst]; dsimp only [P, mpcSmallCollect]
      split_ifs with hnil
      · simp [msgListWords_nil]
      · rw [msgListWords_singleton]
        dsimp only [input] at hnil ⊢
        rw [encodeEdgePartition_apply] at hnil ⊢
        by_cases hp : p.val < N_in
        · rw [dite_eq_left hp] at hnil ⊢
          rw [encodeEdgeList_length]
          have hpos : 1 ≤ (part.edges ⟨p.val, hp⟩).length := by
            by_contra h0
            have hnil' : part.edges ⟨p.val, hp⟩ = [] := List.eq_nil_of_length_eq_zero (by omega)
            exact hnil (hnil' ▸ henc_nil)
          have hle_m : (part.edges ⟨p.val, hp⟩).length ≤
              (edgesBetween G Finset.univ Finset.univ).card := by
            rw [← hsum_edges]
            exact List.le_sum_of_mem (List.mem_map.mpr ⟨⟨p.val, hp⟩, List.mem_finRange _, rfl⟩)
          omega
        · rw [dite_eq_right hp] at hnil; exact absurd rfl hnil
    · intro r q
      have hst : (fun p ↦ (P.send r p (P.execAt input r.val r.isLt.le p)).2) = outboxes := by
        funext p; cases r with | mk rv hrv =>
          have : rv = 0 := by omega
          subst this
          rw [MPCProtocol.execAt_zero]
          dsimp only [P, mpcSmallCollect, outboxes]
          split_ifs <;> rfl
      rw [hst]; exact hinbox_words q
  have hG_rec :
      (⟨fun u v ↦ (u, v) ∈ (decWordLists (P.finalState input ⟨0, hN_pos⟩)).flatMap
        (decodeEdgeList eV)⟩ : Digraph V) = G := by
    have hfin0 : P.finalState input ⟨0, hN_pos⟩ =
        encWordLists ((inboxOf outboxes ⟨0, hN_pos⟩).map Prod.snd) := by
      rw [MPCProtocol.finalState_eq, MPCProtocol.execAt_succ, MPCProtocol.execAt_zero]
      dsimp only [P, mpcSmallCollect]
      rw [ite_eq_left rfl]
      congr 2
      have hsend_eq : (fun p : Fin N ↦
          (if input p = [] then (([] : List ℕ), [])
           else (([] : List ℕ), [(⟨0, hN_pos⟩, input p)])).2) = outboxes :=
        funext fun p ↦ by dsimp only [outboxes]; split_ifs <;> rfl
      rw [hsend_eq]
    rw [hfin0, decWordLists_encWordLists]
    ext u v
    change (u, v) ∈ (((inboxOf outboxes ⟨0, hN_pos⟩).map Prod.snd).flatMap
      (decodeEdgeList eV)) ↔ G.Adj u v
    rw [List.mem_flatMap, ← part.mem_iff (u, v)]
    constructor
    · rintro ⟨w, hw, huv⟩
      obtain ⟨⟨p, w'⟩, hmem, rfl⟩ := List.mem_map.mp hw
      rw [inboxOf_eq] at hmem; dsimp only [outboxes] at hmem
      obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hmem
      by_cases hnil : input p' = []
      · rw [ite_eq_left hnil] at hp'; simp at hp'
      · rw [ite_eq_right hnil] at hp'
        simp only [List.filterMap_cons, List.filterMap_nil, ite_true, List.mem_singleton,
          Prod.mk.injEq] at hp'
        dsimp only at huv
        rw [hp'.2] at huv
        dsimp only [input] at hnil huv
        rw [encodeEdgePartition_apply] at hnil huv
        by_cases hlt : p'.val < N_in
        · rw [dite_eq_left hlt, decodeEdgeList_encodeEdgeList] at huv
          exact ⟨⟨p'.val, hlt⟩, huv⟩
        · rw [dite_eq_right hlt] at hnil; exact absurd rfl hnil
    · rintro ⟨q, hq⟩
      have hne : input ⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩ ≠ [] := by
        dsimp only [input]
        rw [encodeEdgePartition_apply, dite_eq_left q.isLt]
        intro hnil
        have hlen := congrArg List.length hnil
        rw [encodeEdgeList_length, List.length_nil] at hlen
        have := List.length_pos_of_mem hq
        simp only [Fin.eta] at hlen
        omega
      refine ⟨input ⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩, ?_, ?_⟩
      · rw [List.mem_map]
        refine ⟨(⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩,
          input ⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩), ?_, rfl⟩
        rw [inboxOf_eq]; dsimp only [outboxes]
        rw [List.mem_flatMap]
        refine ⟨⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩, List.mem_finRange _, ?_⟩
        rw [ite_eq_right hne]; simp
      · dsimp only [input]
        rw [encodeEdgePartition_apply, dite_eq_left q.isLt, decodeEdgeList_encodeEdgeList]
        exact hq
  refine ⟨hvalid, ?_⟩
  rw [MPCProtocol.run_eq]
  dsimp only [P, mpcSmallCollect]
  rw [← hG_rec]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_isDensestSubgraph (⟨fun u v ↦ (u, v) ∈
      (decWordLists (P.finalState input ⟨0, hN_pos⟩)).flatMap (decodeEdgeList eV)⟩ : Digraph V)))

end SmallNProtocol

section MainTheorems

/-- Geometric grid of ratio guesses `z_g = (1 + ε)^g / √n_V`. -/
noncomputable def mpcZGrid (n_V : ℕ) (ε : ℝ) (K_z : ℕ) : Fin K_z → ℝ :=
  fun g ↦ (1 + ε) ^ g.val / Real.sqrt (n_V : ℝ)

private theorem isApproxDensestSubgraph_of_isDensestSubgraph {V : Type*} {G : Digraph V}
    {S T : Finset V} {c : ℝ} (hstar : IsDensestSubgraph G S T) (hc : 1 ≤ c) :
    IsApproxDensestSubgraph G c S T := by
  refine ⟨hstar.left_nonempty, hstar.right_nonempty, fun A B ↦ ?_⟩
  exact (hstar.le_density A B).trans (le_mul_of_one_le_left (density_nonneg G S T) hc)

private theorem isApproxDensestSubgraph_mono {V : Type*} {G : Digraph V}
    {S T : Finset V} {c₁ c₂ : ℝ} (h : IsApproxDensestSubgraph G c₁ S T)
    (_hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    IsApproxDensestSubgraph G c₂ S T := by
  refine ⟨h.left_nonempty, h.right_nonempty, fun A B ↦ ?_⟩
  exact (h.le_mul_density A B).trans (mul_le_mul_of_nonneg_right hle (density_nonneg G S T))

/-- **Theorem 4.3 (`theorem:mpc`, `main.tex:750-753`)**: For every `ε ∈ (0, 1)` and `δ ∈ (0, 1)`,
there exists a sublinear randomized MPC algorithm (uniform and data-independent across all
`n`-vertex `m`-edge directed graphs and arbitrary adversarial edge partitions) that:
1. uses `S ≤ C_S · n^δ` words of memory per machine,
2. uses `N · S ≤ C_M · (n^(1 + δ) + m)` total words of memory,
3. runs in `R ≤ C_R · √(log n + 1) · (log(log n + 2) + 1)² = Õ(√(log n))` synchronous MPC rounds,
4. respects strict per-round memory and communication capacity `S` on every realization, and
5. outputs a `2(1 + ε)^6`-approximate directed densest subgraph with probability at least
   `1 - 1 / n`. -/
theorem theorem_mpc {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_S C_M C_R : ℝ), 0 < C_S ∧ 0 < C_M ∧ 0 < C_R ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {n : ℕ} (eV : V ≃ Fin n) (m : ℕ),
        let S_in := max 2 ⌊(n : ℝ) ^ δ⌋₊
        let N_in := m / (S_in / 2) + 1
        ∃ (N S R : ℕ) (hN_in : N_in ≤ N)
          (alg : RandomizedMPCProtocol N S R (Finset V × Finset V)),
          (S : ℝ) ≤ C_S * (n : ℝ) ^ δ ∧
          (N : ℝ) * (S : ℝ) ≤ C_M * ((n : ℝ) ^ (1 + δ) + (m : ℝ)) ∧
          (R : ℝ) ≤ C_R * Real.sqrt (Real.log (n : ℝ) + 1) *
            (Real.log (Real.log (n : ℝ) + 2) + 1) ^ 2 ∧
          ∀ (G : Digraph V) (part : MPCEdgePartition N_in S_in G),
            (edgesBetween G Finset.univ Finset.univ).card = m →
            (∀ P ∈ alg.support, P.ValidOn (encodeEdgePartition eV hN_in part)) ∧
            1 - 1 / (n : ℝ) ≤
              (alg.toOuterMeasure {P |
                let out := P.run (encodeEdgePartition eV hN_in part)
                IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) out.1 out.2}).toReal := by
  set δ' := δ / 128
  set H := ⌈16 / δ⌉₊ + 2
  set D_key := ⌈24 / δ⌉₊ + 2
  set C_mask := ⌈2 * Real.log 2 / Real.log (1 + ε)⌉₊ + 3
  set C_S_large := 40 * (C_mask + 4)
  obtain ⟨N₀, C_R, hN₀_ge4, hCR_ge1, hthresh⟩ := exists_mpc_threshold hε0 hε1 hδ0 hδ1
  set C_S : ℝ := max (C_S_large : ℝ) (3 * (N₀ : ℝ) ^ 2 + 2)
  set C_M : ℝ := max (4 * (C_S_large : ℝ)) (((N₀ : ℝ) ^ 2 + 1) * C_S + 4)
  have hCS_pos : 0 < C_S := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hCR_pos : 0 < C_R := by linarith
  refine ⟨C_S, C_M, C_R, hCS_pos, hCM_pos, hCR_pos, ?_⟩
  intro V _ _ _ n eV m S_in N_in
  have hn_card : Fintype.card V = n := by simpa using Fintype.card_congr eV
  have hn_pos : 0 < n := hn_card ▸ Fintype.card_pos
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1_r hδ0.le
  have hrpow1_eq : (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add hn_pos_r, Real.rpow_one]
  have hSin_le_2 : (S_in : ℝ) ≤ 2 * (n : ℝ) ^ δ := by
    dsimp only [S_in]
    rcases le_or_gt 2 ⌊(n : ℝ) ^ δ⌋₊ with h2 | h2
    · rw [Nat.max_eq_right h2]
      exact (Nat.floor_le (by positivity)).trans (by linarith)
    · rw [Nat.max_eq_left h2.le]; push_cast; linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_r
  have hsqL1_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hLL_ge1 : 1 ≤ Real.log (Real.log (n : ℝ) + 2) + 1 := by
    have : 0 ≤ Real.log (Real.log (n : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  have hrnd_ge1 : 1 ≤ C_R * Real.sqrt (Real.log (n : ℝ) + 1) *
      (Real.log (Real.log (n : ℝ) + 2) + 1) ^ 2 := by
    have hsq : 1 ≤ (Real.log (Real.log (n : ℝ) + 2) + 1) ^ 2 := by nlinarith
    have h1 : 1 ≤ Real.sqrt (Real.log (n : ℝ) + 1) *
        (Real.log (Real.log (n : ℝ) + 2) + 1) ^ 2 := by nlinarith
    nlinarith
  -- Case 1: impossible edge count `m > n^2`
  by_cases hm_le : m ≤ n ^ 2
  swap
  · refine ⟨N_in, S_in, 0, le_rfl,
      PMF.pure ((MPCProtocol.localStep (N := N_in) (S := S_in) fun _ _ ↦ []).mapOutput
        fun _ ↦ (∅, ∅)), ?_, ?_, ?_, ?_⟩
    · have h2 : (2 : ℝ) ≤ C_S := by
        have hnn : (0 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 := by positivity
        exact (show (2 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 + 2 by linarith).trans (le_max_right _ _)
      exact hSin_le_2.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · have hNin_S : N_in * S_in ≤ 4 * m + S_in := by
        dsimp only [N_in]
        have hSin2 : 2 ≤ S_in := le_max_left 2 _
        have h1 : m / (S_in / 2) * (S_in / 2) ≤ m := Nat.div_mul_le_self m (S_in / 2)
        have h2 : S_in ≤ 3 * (S_in / 2) := by omega
        calc (m / (S_in / 2) + 1) * S_in
            = m / (S_in / 2) * S_in + S_in := by ring
          _ ≤ m / (S_in / 2) * (3 * (S_in / 2)) + S_in :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) S_in
          _ = 3 * (m / (S_in / 2) * (S_in / 2)) + S_in := by ring
          _ ≤ 3 * m + S_in := Nat.add_le_add_right (Nat.mul_le_mul_left 3 h1) S_in
          _ ≤ 4 * m + S_in := by omega
      have hNS_r : (N_in : ℝ) * (S_in : ℝ) ≤ 4 * (m : ℝ) + (S_in : ℝ) := by exact_mod_cast hNin_S
      have hSin_1d : (S_in : ℝ) ≤ 4 * (n : ℝ) ^ (1 + δ) := by
        calc (S_in : ℝ) ≤ 2 * (n : ℝ) ^ δ := hSin_le_2
          _ ≤ 4 * ((n : ℝ) * (n : ℝ) ^ δ) := by nlinarith
          _ = 4 * (n : ℝ) ^ (1 + δ) := by rw [hrpow1_eq]
      have h4_CM : (4 : ℝ) ≤ C_M := by
        have hnn : (0 : ℝ) ≤ ((N₀ : ℝ) ^ 2 + 1) * C_S := by positivity
        exact (show (4 : ℝ) ≤ ((N₀ : ℝ) ^ 2 + 1) * C_S + 4 by linarith).trans (le_max_right _ _)
      have : (N_in : ℝ) * (S_in : ℝ) ≤ 4 * ((n : ℝ) ^ (1 + δ) + (m : ℝ)) := by linarith
      exact this.trans (mul_le_mul_of_nonneg_right h4_CM (by positivity))
    · simp only [Nat.cast_zero]; linarith
    · intro G _ hm_eq
      exfalso; apply hm_le
      rw [← hm_eq]
      have hsub : edgesBetween G Finset.univ Finset.univ ⊆
          (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) :=
        fun e _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, hn_card, ← sq] at hcard
      exact hcard
  -- Case 2: small `n < N₀` (1-round exact collection on machine 0)
  by_cases hn_ge : N₀ ≤ n
  swap
  · have hn_lt : n < N₀ := Nat.lt_of_not_ge hn_ge
    set S_sm := max S_in (3 * N₀ ^ 2)
    have hN_pos : 0 < N_in := Nat.succ_pos _
    refine ⟨N_in, S_sm, 1, le_rfl,
      PMF.pure (mpcSmallCollect (N := N_in) (S := S_sm) eV hN_pos), ?_, ?_, ?_, ?_⟩
    · have hS_le : (S_sm : ℝ) ≤ C_S * (n : ℝ) ^ δ := by
        have h2_CS : (2 : ℝ) ≤ C_S := by
          have hnn : (0 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 := by positivity
          exact (show (2 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 + 2 by linarith).trans (le_max_right _ _)
        have h1 : (S_in : ℝ) ≤ C_S * (n : ℝ) ^ δ :=
          hSin_le_2.trans (mul_le_mul_of_nonneg_right h2_CS (by positivity))
        have h2 : ((3 * N₀ ^ 2 : ℕ) : ℝ) ≤ C_S * (n : ℝ) ^ δ := by
          have hCS_ge : 3 * (N₀ : ℝ) ^ 2 ≤ C_S :=
            le_trans (by linarith) (le_max_right _ _)
          push_cast
          calc 3 * (N₀ : ℝ) ^ 2 ≤ C_S * 1 := by linarith
            _ ≤ C_S * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hrpow_ge1 hCS_pos.le
        dsimp only [S_sm]
        rcases le_or_gt S_in (3 * N₀ ^ 2) with hle | hgt
        · rw [Nat.max_eq_right hle]; exact h2
        · rw [Nat.max_eq_left hgt.le]; exact h1
      exact hS_le
    · have hNin_le : (N_in : ℝ) ≤ (N₀ : ℝ) ^ 2 + 1 := by
        have hSin2 : 2 ≤ S_in := le_max_left 2 _
        have h1 : m / (S_in / 2) ≤ m := Nat.div_le_self _ _
        have h2 : N_in ≤ N₀ ^ 2 + 1 := by
          dsimp only [N_in]; have : n ^ 2 ≤ N₀ ^ 2 := Nat.pow_le_pow_left hn_lt.le 2; omega
        exact_mod_cast h2
      have hS_le : (S_sm : ℝ) ≤ C_S * (n : ℝ) ^ (1 + δ) := by
        have h1 : (S_sm : ℝ) ≤ C_S * (n : ℝ) ^ δ := by
          dsimp only [S_sm]
          rcases le_or_gt S_in (3 * N₀ ^ 2) with hle | hgt
          · rw [Nat.max_eq_right hle]; push_cast
            have hCS_ge : 3 * (N₀ : ℝ) ^ 2 ≤ C_S := le_trans (by linarith) (le_max_right _ _)
            nlinarith
          · rw [Nat.max_eq_left hgt.le]
            have h2_CS : (2 : ℝ) ≤ C_S := by
              have hnn : (0 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 := by positivity
              exact (show (2 : ℝ) ≤ 3 * (N₀ : ℝ) ^ 2 + 2 by linarith).trans (le_max_right _ _)
            exact hSin_le_2.trans (mul_le_mul_of_nonneg_right h2_CS (by positivity))
        calc (S_sm : ℝ) ≤ C_S * (n : ℝ) ^ δ := h1
          _ ≤ C_S * ((n : ℝ) * (n : ℝ) ^ δ) := by nlinarith [hrpow_ge1]
          _ = C_S * (n : ℝ) ^ (1 + δ) := by rw [hrpow1_eq]
      have hCM_ge : ((N₀ : ℝ) ^ 2 + 1) * C_S ≤ C_M :=
        le_trans (by linarith) (le_max_right _ _)
      calc (N_in : ℝ) * (S_sm : ℝ)
          ≤ ((N₀ : ℝ) ^ 2 + 1) * (C_S * (n : ℝ) ^ (1 + δ)) :=
            mul_le_mul hNin_le hS_le (Nat.cast_nonneg _) (by positivity)
        _ = (((N₀ : ℝ) ^ 2 + 1) * C_S) * (n : ℝ) ^ (1 + δ) := by ring
        _ ≤ C_M * (n : ℝ) ^ (1 + δ) :=
            mul_le_mul_of_nonneg_right hCM_ge (by positivity)
        _ ≤ C_M * ((n : ℝ) ^ (1 + δ) + (m : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · simpa using hrnd_ge1
    · intro G part hm_eq
      have h3m : 3 * (edgesBetween G Finset.univ Finset.univ).card ≤ S_sm := by
        rw [hm_eq]; dsimp only [S_sm]
        have : n ^ 2 ≤ N₀ ^ 2 := Nat.pow_le_pow_left hn_lt.le 2
        omega
      obtain ⟨hval, hdens⟩ := mpcSmallCollect_spec (N := N_in) (S := S_sm) eV hN_pos le_rfl G part
        (le_max_left S_in _) h3m
      have hc_ge1 : 1 ≤ 2 * (1 + ε) ^ 6 := by
        have : 1 ≤ (1 + ε) ^ 6 := one_le_pow₀ (by linarith)
        linarith
      have happrox := isApproxDensestSubgraph_of_isDensestSubgraph hdens hc_ge1
      refine ⟨fun P hP ↦ ?_, ?_⟩
      · rw [PMF.mem_support_pure_iff] at hP; exact hP ▸ hval
      · rw [PMF.toOuterMeasure_pure_apply]
        have hmem : mpcSmallCollect (N := N_in) (S := S_sm) eV hN_pos ∈
            {P : MPCProtocol N_in S_sm 1 (Finset V × Finset V) |
              let out := P.run (encodeEdgePartition eV le_rfl part)
              IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) out.1 out.2} := happrox
        rw [ite_eq_left hmem, ENNReal.toReal_one]
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
  -- Case 3: large `n ≥ N₀` (full sublinear MPC adaptive binary search!)
  obtain ⟨hB_ge2, hN_le_BH, hM_ge1, hkey_D, ht_rad, hball_cap, hKbs_gt, hgam, hα_ge1, hmem_ok,
      hS_bd, hNS_bd, hR_bd, hfail_bd⟩ := hthresh n m hn_ge hm_le
  set n_param := 2 * n
  set t := mpcSteps n_param ε δ'
  set α := mpcAlphaRepaired n_param ε δ'
  set R_ph := mpcNumPhases n_param ε δ'
  set L_D := ⌊Real.logb (1 + ε) ((n : ℝ) * (1 + ε))⌋₊ + 1
  set K_z := ⌊Real.logb (1 + ε) (n : ℝ)⌋₊ + 1
  set K_bs := Nat.clog 2 L_D + 1
  set b := max 1 (Nat.log 2 n)
  set E_cap := S_in / 2
  set B := ⌊(n : ℝ) ^ (δ / 4)⌋₊
  set k := Nat.clog 2 (t + 1)
  set d_cap := max 1 (t * ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊)
  set M_cap := ⌊(n : ℝ) ^ (δ / 16)⌋₊
  set N := max (2 * n) N_in
  set S := C_S_large * S_in
  have hN_in : N_in ≤ N := le_max_right _ _
  have hn_V : 2 * n ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by omega
  have hH_ge1 : 1 ≤ H := by dsimp only [H]; omega
  have hKz_ge1 : 1 ≤ K_z := by dsimp only [K_z]; omega
  have hb_ge1 : 1 ≤ b := le_max_left 1 _
  have hd_cap_ge1 : 1 ≤ d_cap := le_max_left 1 _
  have hSin_S : S_in ≤ S := by
    dsimp only [S, C_S_large]
    exact Nat.le_mul_of_pos_left S_in (by omega)
  set v₀ : V := eV.symm ⟨0, hn_pos⟩
  let wrapOut : Finset V × Finset V → Finset V × Finset V :=
    fun p ↦ if p.1.Nonempty ∧ p.2.Nonempty then p else ({v₀}, {v₀})
  let zOf : Fin K_z → ℝ := mpcZGrid n ε K_z
  let DOf : ℕ → ℝ := mpcDGrid ε
  let buildP : (Fin K_bs → Fin R_ph → ℕ → PhaseCoins n K_z t) →
      MPCProtocol N S (binarySearchRounds H D_key k R_ph K_bs) (Finset V × Finset V) :=
    fun coinsAll ↦
      (mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap M_cap
        k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll).mapOutput wrapOut
  let alg : RandomizedMPCProtocol N S (binarySearchRounds H D_key k R_ph K_bs)
      (Finset V × Finset V) :=
    (bsAllCoinsPMF n K_z t n_param L_D R_ph K_bs ε DOf zOf).map buildP
  refine ⟨N, S, binarySearchRounds H D_key k R_ph K_bs, hN_in, alg, ?_, ?_, hR_bd, ?_⟩
  · exact hS_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hNS_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro G part _
    set input := encodeEdgePartition eV hN_in part
    have hD_mono : ∀ x y, x ≤ y → DOf x ≤ DOf y := fun _ _ hxy ↦ mpcDGrid_mono hε0 hxy
    have hspec : ∀ coinsAll,
        let P0 := mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap
          M_cap k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll
        P0.ValidOn input ∧
        ∀ (jStar : ℕ) (gStar : Fin K_z), jStar < L_D →
          BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
            hd_cap_ge1 G ε α DOf zOf jStar gStar input K_bs coinsAll →
          let out := P0.run input
          out.1.Nonempty ∧ out.2.Nonempty ∧
            DOf jStar / (2 * (1 + ε) ^ 2) ≤ density G out.1 out.2 := fun coinsAll ↦
      mpcBinarySearch_spec (N_in := N_in) (N := N) (S_in := S_in) (S := S) hN_pos hN_in hH_ge1
        hB_ge2 hN_le_BH hn_V hKz_ge1 hb_ge1 hd_cap_ge1 hM_ge1 hkey_D ht_rad hball_cap hKbs_gt
        le_rfl hSin_S eV G part ε α DOf zOf hD_mono coinsAll hmem_ok
    constructor
    · intro P hP
      obtain ⟨coinsAll, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hP
      exact MPCProtocol.mapOutput_validOn (hspec coinsAll).1 wrapOut
    · by_cases hedge : ∃ u v : V, G.Adj u v
      · obtain ⟨Sstar, Tstar, hstar⟩ := exists_isDensestSubgraph G
        obtain ⟨jD, jz, hjD_le, hjz_le, _, hD_low, hD_high, hz_low, hz_high⟩ :=
          exists_mpc_grid_guess G hstar hedge hε0
        rw [hn_card] at hjD_le hjz_le hz_low hz_high
        have hjD_lt : jD < L_D := by dsimp only [L_D]; omega
        have hjz_lt : jz < K_z := by dsimp only [K_z]; omega
        set gStar : Fin K_z := ⟨jz, hjz_lt⟩
        set goodCoins : Set (Fin K_bs → Fin R_ph → ℕ → PhaseCoins n K_z t) :=
          {coinsAll | BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
            n_param L_D hd_cap_ge1 G ε α DOf zOf jD gStar input K_bs coinsAll}
        set okProts : Set (MPCProtocol N S (binarySearchRounds H D_key k R_ph K_bs)
            (Finset V × Finset V)) :=
          {P | let out := P.run input
               IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) out.1 out.2}
        have hgood_sub : goodCoins ⊆ buildP ⁻¹' okProts := by
          intro coinsAll hgood
          obtain ⟨hLne, hRne, hden⟩ := (hspec coinsAll).2 jD gStar hjD_lt hgood
          change IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6)
            ((buildP coinsAll).run input).1 ((buildP coinsAll).run input).2
          have hrun_eq : (buildP coinsAll).run input =
              (mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap
                M_cap k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll).run input := by
            dsimp only [buildP]
            rw [MPCProtocol.mapOutput_run]
            dsimp only [wrapOut]
            exact ite_eq_left ⟨hLne, hRne⟩
          rw [hrun_eq]
          rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
          refine ⟨hLne, hRne, ?_⟩
          have hpow : (1 + ε) ^ 5 ≤ (1 + ε) ^ 6 :=
            pow_le_pow_right₀ (by linarith) (by decide)
          have hlow' : density G Sstar Tstar / (1 + ε) ^ 3 ≤ DOf jD := by
            simpa [DOf, mpcDGrid_eq] using hD_low
          have h5 : density G Sstar Tstar / (2 * (1 + ε) ^ 5) ≤
              density G
                ((mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap
                  M_cap k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll).run input).1
                ((mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap
                  M_cap k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll).run input).2 := by
            calc density G Sstar Tstar / (2 * (1 + ε) ^ 5)
                = (density G Sstar Tstar / (1 + ε) ^ 3) / (2 * (1 + ε) ^ 2) := by
                  field_simp
              _ ≤ DOf jD / (2 * (1 + ε) ^ 2) :=
                  div_le_div_of_nonneg_right hlow' (by positivity)
              _ ≤ _ := hden
          have h5' := (div_le_iff₀ (show (0 : ℝ) < 2 * (1 + ε) ^ 5 by positivity)).mp h5
          have h6' : 2 * (1 + ε) ^ 5 ≤ 2 * (1 + ε) ^ 6 := by linarith
          calc density G Sstar Tstar
              ≤ _ * (2 * (1 + ε) ^ 5) := h5'
            _ = (2 * (1 + ε) ^ 5) * _ := mul_comm _ _
            _ ≤ (2 * (1 + ε) ^ 6) * _ :=
                mul_le_mul_of_nonneg_right h6' (density_nonneg G _ _)
        have hfail_prob :
            ((bsAllCoinsPMF n K_z t n_param L_D R_ph K_bs ε DOf zOf).toOuterMeasure
              goodCoinsᶜ).toReal ≤ 1 / (n : ℝ) := by
          have hcompl_eq : goodCoinsᶜ =
              {coinsAll | ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap
                M_cap k n_param L_D hd_cap_ge1 G ε α DOf zOf jD gStar input K_bs coinsAll} := rfl
          rw [hcompl_eq]
          have hb := bsAllStepsGood_fail_prob_le (N := N) (S := S) (H := H) (B := B)
            (D_key := D_key) (E_cap := E_cap) (b := b) (M_cap := M_cap) (k := k) (K_bs := K_bs)
            eV hN_pos hd_cap_ge1 G hstar (by omega : 2 ≤ n_param)
            (by omega : n_param = 2 * Fintype.card V) hε0 hε1
            (by dsimp only [δ']; positivity : 0 < δ') le_rfl hα_ge1 hgam DOf zOf
            (fun j ↦ mpcDGrid_pos hε0 j) hD_mono jD gStar hjD_lt
            (by simpa [DOf, mpcDGrid_eq] using hD_high)
            (by simpa [zOf, mpcZGrid, gStar] using hz_low)
            (by simpa [zOf, mpcZGrid, gStar] using hz_high)
            (le_max_right 1 _) input
          exact hb.trans hfail_bd
        have hadd := toOuterMeasure_toReal_add_compl
          (bsAllCoinsPMF n K_z t n_param L_D R_ph K_bs ε DOf zOf) goodCoins
        have hmono := toOuterMeasure_toReal_mono_set
          (bsAllCoinsPMF n K_z t n_param L_D R_ph K_bs ε DOf zOf) hgood_sub
        dsimp only [alg]
        rw [PMF.toOuterMeasure_map_apply]
        linarith
      · -- Zero-edge graph: every wrapped output is nonempty and has density `0 = opt`, prob = `1`
        have hall_ok : buildP ⁻¹' {P |
            let out := P.run input
            IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) out.1 out.2} = Set.univ := by
          ext coinsAll
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          dsimp only [buildP]
          rw [MPCProtocol.mapOutput_run]
          set p := (mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t
            d_cap M_cap k n_param R_ph L_D K_bs hd_cap_ge1 ε α DOf zOf coinsAll).run input
          have hne : (wrapOut p).1.Nonempty ∧ (wrapOut p).2.Nonempty := by
            dsimp only [wrapOut]
            split_ifs with h
            · exact h
            · exact ⟨Finset.singleton_nonempty v₀, Finset.singleton_nonempty v₀⟩
          refine ⟨hne.1, hne.2, fun A B ↦ ?_⟩
          have hzero : ∀ X Y : Finset V, density G X Y = 0 := fun X Y ↦ by
            have hempty : edgesBetween G X Y = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              exact hedge ⟨e.1, e.2, (mem_edgesBetween.mp he).2.2⟩
            rw [density_eq, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
          rw [hzero A B, hzero (wrapOut p).1 (wrapOut p).2, mul_zero]
        dsimp only [alg]
        have huniv : ((bsAllCoinsPMF n K_z t n_param L_D R_ph K_bs ε DOf zOf).toOuterMeasure
            Set.univ).toReal = 1 := by
          simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
        rw [PMF.toOuterMeasure_map_apply, hall_ok, huniv]
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith

/-- **Result 1 (`result1`, `main.tex:334-336`)**: Rephrased version of Theorem 4.3 for arbitrary
`ε > 0` and `δ ∈ (0, 1)`, attaining a `(2 + ε)`-approximate directed densest subgraph in
`Õ(√(log n))` sublinear MPC rounds with `O(n^δ)` memory per machine and `O(n^(1 + δ) + m)` total
memory with probability at least `1 - 1 / n`. -/
theorem result_mpc {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C_S C_M C_R : ℝ), 0 < C_S ∧ 0 < C_M ∧ 0 < C_R ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
        {n : ℕ} (eV : V ≃ Fin n) (m : ℕ),
        let S_in := max 2 ⌊(n : ℝ) ^ δ⌋₊
        let N_in := m / (S_in / 2) + 1
        ∃ (N S R : ℕ) (hN_in : N_in ≤ N)
          (alg : RandomizedMPCProtocol N S R (Finset V × Finset V)),
          (S : ℝ) ≤ C_S * (n : ℝ) ^ δ ∧
          (N : ℝ) * (S : ℝ) ≤ C_M * ((n : ℝ) ^ (1 + δ) + (m : ℝ)) ∧
          (R : ℝ) ≤ C_R * Real.sqrt (Real.log (n : ℝ) + 1) *
            (Real.log (Real.log (n : ℝ) + 2) + 1) ^ 2 ∧
          ∀ (G : Digraph V) (part : MPCEdgePartition N_in S_in G),
            (edgesBetween G Finset.univ Finset.univ).card = m →
            (∀ P ∈ alg.support, P.ValidOn (encodeEdgePartition eV hN_in part)) ∧
            1 - 1 / (n : ℝ) ≤
              (alg.toOuterMeasure {P |
                let out := P.run (encodeEdgePartition eV hN_in part)
                IsApproxDensestSubgraph G (2 + ε) out.1 out.2}).toReal := by
  set ε' : ℝ := min (1 / 2) (ε / 200)
  have hε'0 : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε'_le : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'_200 : ε' ≤ ε / 200 := min_le_right _ _
  have hfactor : 2 * (1 + ε') ^ 6 ≤ 2 + ε := by
    have hpow : (1 + ε') ^ 6 ≤ 1 + 63 * ε' := by
      have h1 : (1 + ε') ^ 6 = 1 + 6 * ε' + 15 * ε' ^ 2 + 20 * ε' ^ 3 +
          15 * ε' ^ 4 + 6 * ε' ^ 5 + ε' ^ 6 := by ring
      have hsq : ε' ^ 2 ≤ ε' := by nlinarith
      have h3 : ε' ^ 3 ≤ ε' := by nlinarith
      have h4 : ε' ^ 4 ≤ ε' := by nlinarith
      have h5 : ε' ^ 5 ≤ ε' := by nlinarith
      have h6 : ε' ^ 6 ≤ ε' := by nlinarith
      linarith
    linarith
  obtain ⟨C_S, C_M, C_R, hCS, hCM, hCR, hall⟩ := theorem_mpc hε'0 hε'1 hδ0 hδ1
  refine ⟨C_S, C_M, C_R, hCS, hCM, hCR, ?_⟩
  intro V _ _ _ n eV m S_in N_in
  obtain ⟨N, S, R, hN_in, alg, hS, hNS, hR, hrun⟩ := hall eV m
  refine ⟨N, S, R, hN_in, alg, hS, hNS, hR, fun G part hm ↦ ?_⟩
  obtain ⟨hval, hprob⟩ := hrun G part hm
  refine ⟨hval, hprob.trans (toOuterMeasure_toReal_mono_set alg fun P hP ↦ ?_)⟩
  exact isApproxDensestSubgraph_mono hP (by positivity) hfactor

end MainTheorems

end Papers.arxiv_2509_21729

end
