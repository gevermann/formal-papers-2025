module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "Compressing Hypergraphs using Suffix Sorting", arXiv:2506.05023,
   https://arxiv.org/abs/2506.05023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05023.PsiCycles
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `exists` Query, Theorem 3, and Query Complexity (`arXiv:2506.05023`)

This module formalizes **Theorem 3 (`theorem:exists_correct`)** and the binary-search query
complexity bounds from Enno Adler, Stefan Böttcher, and Rita Hartel,
*"Compressing Hypergraphs using Suffix Sorting"* (`arXiv:2506.05023`), Sections "Queries",
"Runtime Analysis of Queries", and Appendix A.

## Main definitions

- `Papers.arxiv_2506_05023.backwardStep`, `Papers.arxiv_2506_05023.existsQuery`:
  exact `exists(Q)` multiplicity query via `2|Q|` binary searches on `Ψ` (reusing
  `Cslib.Algorithms.Lean.lowerBound`).
- `Papers.arxiv_2506_05023.PsiQuery`, `Papers.arxiv_2506_05023.backwardStepM`,
  `Papers.arxiv_2506_05023.existsQueryM`: query-monad implementation in `Cslib.FreeM PsiQuery ℕ`
  reusing `Cslib.Query.lowerBoundBy`.
- `Papers.arxiv_2506_05023.forwardBoxStep`, `Papers.arxiv_2506_05023.forwardExistsQuery`,
  `Papers.arxiv_2506_05023.forwardExistsQueryCard`: literal forward bounding-box `exists`
  procedure from Section "Queries" (p. 6), used in `Witnesses.lean` for the overcounting
  counterexample.

## Main results

- `Papers.arxiv_2506_05023.backwardStep_spec`: exact preimage characterization of a single
  backward binary-search step on `S(v)`.
- `Papers.arxiv_2506_05023.theorem_exists_correct`: **Theorem 3 (`theorem:exists_correct`)** —
  `existsQuery G Q = (G.edges.filter fun e => G.inc e = Q).card`.
- `Papers.arxiv_2506_05023.eval_existsQueryM`,
  `Papers.arxiv_2506_05023.countQueries_existsQueryM_le`: `existsQueryM` agrees with
  `existsQuery` and performs at most `2 * ∑ v ∈ Q, (Nat.log 2 (G.degree v) + 1)` probes to `Ψ`.
- `Papers.arxiv_2506_05023.avg_logb_degree_le`: Jensen's inequality showing that the average
  of `log₂(degree(v))` over `v ∈ V_G` is at most `log₂(M_G / |V_G|)`.
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

section ExistsQueryAndTheoremThree

variable {E : Type*}

/-- One backward-search step on `S(v)` via two binary searches (`Cslib.Algorithms.Lean.lowerBound`)
for the preimage `{i ∈ S(v) : I.1 ≤ Ψ[i] < I.2}` (`arXiv:2506.05023`, Theorem 3). -/
@[expose] def backwardStep {n : ℕ} (T : List ℕ) (ψ : Equiv.Perm (Fin n)) (v : ℕ) (I : ℕ × ℕ) :
    ℕ × ℕ :=
  let S := nodeInterval T v
  let lo' := lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < I.1) else false)
    S.1 S.2
  let hi' := lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < I.2) else false)
    S.1 S.2
  (lo', hi')

/-- **`exists(Q)` query** (`arXiv:2506.05023`, Section "Queries" & Theorem 3):
computes the multiplicity `|{e ∈ E_G : e = Q}|` via `2|Q|` binary searches on `Ψ`, walking
backward along `(sortedEdge Q).reverse` from `S(v_0)`. -/
@[expose] def existsQuery (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : ℕ :=
  if Q = ∅ ∨ ¬ Q ⊆ G.verts then
    0
  else
    let T := constructT G
    let ψ := psi G
    let q := sortedEdge Q
    let init := nodeInterval T (q.getD 0 0)
    let res := q.reverse.foldl (fun I v => backwardStep T ψ v I) init
    res.2 - res.1

/-- Exact preimage specification of `backwardStep`: when `I.1 ≤ I.2` and `v < |V_G|`,
`backwardStep` returns a subinterval `[lo', hi') ⊆ S(v)` satisfying
`i ∈ [lo', hi') ↔ T[SA[i]] = v ∧ Ψ[i] ∈ [I.1, I.2)`. -/
theorem backwardStep_spec {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v < G.verts.card) {I : ℕ × ℕ} (hI : I.1 ≤ I.2) :
    let res := backwardStep (constructT G) (psi G) v I
    res.1 ≤ res.2 ∧ res.2 ≤ (constructT G).length ∧
      ∀ i : Fin (constructT G).length,
        (res.1 ≤ i.val ∧ i.val < res.2) ↔
          ((constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = v ∧
            I.1 ≤ (psi G i).val ∧ (psi G i).val < I.2) := by
  obtain ⟨hSlt, hSle⟩ := nodeInterval_bounds hG hv
  have hmono : ∀ (c : ℕ) (m m' : ℕ),
      (nodeInterval (constructT G) v).1 ≤ m → m ≤ m' → m' < (nodeInterval (constructT G) v).2 →
      (if h : m' < (constructT G).length then
        decide ((psi G ⟨m', h⟩).val < c) else false) = true →
      (if h : m < (constructT G).length then
        decide ((psi G ⟨m, h⟩).val < c) else false) = true := by
    intro c m m' hm hmm' hm' ht'
    have hm_lt : m < (constructT G).length := by omega
    have hm'_lt : m' < (constructT G).length := by omega
    simp only [hm'_lt, ↓reduceDIte, decide_eq_true_eq] at ht'
    simp only [hm_lt, ↓reduceDIte, decide_eq_true_eq]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht'
    · have hpsi := psi_strictMonoOn_nodeInterval hG hv (i₁ := ⟨m, hm_lt⟩) (i₂ := ⟨m', hm'_lt⟩)
        hlt ⟨hm, by change m < _; omega⟩ ⟨by change _ ≤ m'; omega, hm'⟩
      have hval : (psi G ⟨m, hm_lt⟩).val < (psi G ⟨m', hm'_lt⟩).val := hpsi
      omega
  have hspec1 := lowerBound_spec
    (fun m => if h : m < (constructT G).length then decide ((psi G ⟨m, h⟩).val < I.1) else false)
    (lo := (nodeInterval (constructT G) v).1) (hi := (nodeInterval (constructT G) v).2) (hmono I.1)
  have hspec2 := lowerBound_spec
    (fun m => if h : m < (constructT G).length then decide ((psi G ⟨m, h⟩).val < I.2) else false)
    (lo := (nodeInterval (constructT G) v).1) (hi := (nodeInterval (constructT G) v).2) (hmono I.2)
  have hmax : max (nodeInterval (constructT G) v).1 (nodeInterval (constructT G) v).2 =
      (nodeInterval (constructT G) v).2 := Nat.max_eq_right hSlt.le
  rw [hmax] at hspec1 hspec2
  have hle_lh :
      lowerBound
        (fun m => if h : m < (constructT G).length then
          decide ((psi G ⟨m, h⟩).val < I.1) else false)
        (nodeInterval (constructT G) v).1 (nodeInterval (constructT G) v).2 ≤
      lowerBound
        (fun m => if h : m < (constructT G).length then
          decide ((psi G ⟨m, h⟩).val < I.2) else false)
        (nodeInterval (constructT G) v).1 (nodeInterval (constructT G) v).2 := by
    by_contra hgt
    push Not at hgt
    set hi' := lowerBound
      (fun m => if h : m < (constructT G).length then decide ((psi G ⟨m, h⟩).val < I.2) else false)
      (nodeInterval (constructT G) v).1 (nodeInterval (constructT G) v).2
    have hlt1 := hspec1.2.2.1 hi' hspec2.1 hgt
    have hlt2 := hspec2.2.2.2 hi' le_rfl (by omega)
    have hi_lt : hi' < (constructT G).length := by omega
    simp only [hi_lt, ↓reduceDIte, decide_eq_true_eq] at hlt1
    simp only [hi_lt, ↓reduceDIte, decide_eq_false_iff_not] at hlt2
    omega
  refine ⟨hle_lh, le_trans hspec2.2.1 hSle, fun i => ?_⟩
  have hfin : (⟨i.val, i.isLt⟩ : Fin (constructT G).length) = i := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hmemS : (nodeInterval (constructT G) v).1 ≤ i.val ∧
        i.val < (nodeInterval (constructT G) v).2 :=
      ⟨le_trans hspec1.1 h1, lt_of_lt_of_le h2 hspec2.2.1⟩
    have hge1 := hspec1.2.2.2 i.val h1 hmemS.2
    have hlt2 := hspec2.2.2.1 i.val hmemS.1 h2
    simp only [i.isLt, ↓reduceDIte, decide_eq_false_iff_not, hfin] at hge1
    simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq, hfin] at hlt2
    exact ⟨(mem_nodeInterval_iff hG hv i).mp hmemS, by omega, hlt2⟩
  · rintro ⟨hsym, hge1, hlt2⟩
    have hmemS : (nodeInterval (constructT G) v).1 ≤ i.val ∧
        i.val < (nodeInterval (constructT G) v).2 := (mem_nodeInterval_iff hG hv i).mpr hsym
    have h1 : (backwardStep (constructT G) (psi G) v I).1 ≤ i.val := by
      by_contra hlt
      push Not at hlt
      have hbad := hspec1.2.2.1 i.val hmemS.1 hlt
      simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq, hfin] at hbad
      omega
    have h2 : i.val < (backwardStep (constructT G) (psi G) v I).2 := by
      by_contra hge
      push Not at hge
      have hbad := hspec2.2.2.2 i.val hge hmemS.2
      simp only [i.isLt, ↓reduceDIte, decide_eq_false_iff_not, hfin] at hbad
      omega
    exact ⟨h1, h2⟩

private theorem foldl_backwardStep_spec {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    ∀ (vs : List ℕ) (I : ℕ × ℕ),
      (∀ v ∈ vs, v < G.verts.card) → I.1 ≤ I.2 → I.2 ≤ (constructT G).length →
      let res := vs.foldl (fun J v => backwardStep (constructT G) (psi G) v J) I
      res.1 ≤ res.2 ∧ res.2 ≤ (constructT G).length ∧
        ∀ i : Fin (constructT G).length,
          (res.1 ≤ i.val ∧ i.val < res.2) ↔
            ((∀ r (hr : r < vs.length),
              (constructT G)[(saPerm (constructT G) ((psi G ^ r) i)).val]'(saPerm _ _).isLt =
                vs.reverse[r]'(by simp [hr])) ∧
              I.1 ≤ ((psi G ^ vs.length) i).val ∧ ((psi G ^ vs.length) i).val < I.2) := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil =>
    intro I _ hI hI2
    refine ⟨hI, hI2, fun i => ?_⟩
    simp
  | append_singleton xs v ih =>
    intro I hvs hI hI2
    have hxs : ∀ u ∈ xs, u < G.verts.card := fun u hu => hvs u (List.mem_append_left _ hu)
    have hv : v < G.verts.card := hvs v (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨h1, h2, hiff_xs⟩ := ih I hxs hI hI2
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hb1, hb2, hiff_b⟩ := backwardStep_spec hG hv h1
    refine ⟨hb1, hb2, fun i => ?_⟩
    rw [hiff_b i, hiff_xs (psi G i)]
    have hpow : ∀ r, (psi G ^ r) (psi G i) = (psi G ^ (r + 1)) i := by
      intro r
      rw [pow_succ, Equiv.Perm.mul_apply]
    simp only [List.length_append, List.length_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append]
    constructor
    · rintro ⟨hv_eq, hrest, hlo, hhi⟩
      refine ⟨fun r hr => ?_, ?_, ?_⟩
      · cases r with
        | zero => simpa using hv_eq
        | succ r =>
          have h := hrest r (by omega)
          rw [hpow r] at h
          simpa using h
      · rw [← hpow xs.length]; exact hlo
      · rw [← hpow xs.length]; exact hhi
    · rintro ⟨hall, hlo, hhi⟩
      refine ⟨?_, fun r hr => ?_, ?_, ?_⟩
      · have h0 := hall 0 (by omega)
        simpa using h0
      · have h := hall (r + 1) (by omega)
        rw [hpow r]
        simpa using h
      · rw [hpow xs.length]; exact hlo
      · rw [hpow xs.length]; exact hhi

/-- **Theorem 3 (`theorem:exists_correct`, `arXiv:2506.05023`, Appendix A)**:
for any valid hypergraph `G` and any query `Q : Finset ℕ`, `existsQuery G Q` (computed via `2|Q|`
binary searches on `Ψ`) returns the exact multiplicity `|{e ∈ E_G : G.inc e = Q}|`. -/
theorem theorem_exists_correct {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (Q : Finset ℕ) :
    existsQuery G Q = (G.edges.filter fun e => G.inc e = Q).card := by
  classical
  by_cases hcond : Q = ∅ ∨ ¬ Q ⊆ G.verts
  · simp only [existsQuery, hcond, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    rcases hcond with rfl | hsub
    · exact (Finset.nonempty_iff_ne_empty.mp (hG.nonempty_inc e he)) hinc
    · exact hsub (hinc ▸ G.inc_subset_verts he)
  · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by tauto)
    have hQsub : Q ⊆ G.verts := by tauto
    simp only [existsQuery, hcond, ↓reduceIte]
    let q := sortedEdge Q
    have hq_pos : 0 < q.length := by
      rw [length_sortedEdge]
      exact Finset.card_pos.mpr hQne
    have hq_sorted : q.Pairwise (· < ·) := sortedEdge_pairwise_lt Q
    have hv0_lt : q.getD 0 0 < G.verts.card := by
      rw [getD_eq_getElem q 0 hq_pos]
      have hmemL : q[0]'hq_pos ∈ sortedEdge Q := List.getElem_mem hq_pos
      have hmem : q[0]'hq_pos ∈ Q := (Finset.mem_sort (· ≤ ·)).mp hmemL
      exact hG.mem_verts_iff.mp (hQsub hmem)
    have hq_lt : ∀ v ∈ q.reverse, v < G.verts.card := by
      intro v hv
      have hmem : v ∈ Q := (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hv)
      exact hG.mem_verts_iff.mp (hQsub hmem)
    obtain ⟨hSlt, hSle⟩ := nodeInterval_bounds hG hv0_lt
    obtain ⟨hr1, hr2, hiff⟩ := foldl_backwardStep_spec hG q.reverse
      (nodeInterval (constructT G) (q.getD 0 0)) hq_lt hSlt.le hSle
    let res := q.reverse.foldl (fun I v => backwardStep (constructT G) (psi G) v I)
      (nodeInterval (constructT G) (q.getD 0 0))
    have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
    have hchar : ∀ i : Fin (constructT G).length,
        (res.1 ≤ i.val ∧ i.val < res.2) ↔
          ∃ (b : ℕ) (hb : b < (sortedEdges G).length),
            (sortedEdges G)[b] = q ∧
              (saPerm (constructT G) i).val = edgeStart (sortedEdges G) b := by
      intro i
      rw [hiff i]
      simp only [List.length_reverse, List.reverse_reverse]
      rw [mem_nodeInterval_iff hG hv0_lt ((psi G ^ q.length) i)]
      obtain ⟨b, hb, hge, hlt, _⟩ := exists_edge_block (sortedEdges G)
        (saPerm (constructT G) i).isLt
      let e := (sortedEdges G)[b]
      let L := e.length
      let off := (saPerm (constructT G) i).val - edgeStart (sortedEdges G) b
      have hLpos : 0 < L := List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb)).1
      have he_sorted : e.Pairwise (· < ·) := (hE.1 _ (List.getElem_mem hb)).2
      have hoff : off < L := by dsimp only [off, L, e]; omega
      have hsym_pow : ∀ r,
          (constructT G)[(saPerm (constructT G) ((psi G ^ r) i)).val]'(saPerm _ _).isLt =
            e[(off + r) % L]'(Nat.mod_lt _ hLpos) := by
        intro r
        have hpos : (saPerm (constructT G) ((psi G ^ r) i)).val =
            edgeStart (sortedEdges G) b + (off + r) % L := by
          have hpow := psiOfEdges_pow_apply (sortedEdges G) r i
          have h1 : (saPerm (sortedEdges G).flatten ((psiOfEdges (sortedEdges G) ^ r) i)).val =
              ((edgeNextPerm (sortedEdges G) ^ r) (saPerm (sortedEdges G).flatten i)).val := by
            rw [hpow, Equiv.apply_symm_apply]
          exact h1.trans (edgeNextPerm_pow_of_block (sortedEdges G) hb _ hge hlt r)
        have hmod : (off + r) % L < L := Nat.mod_lt _ hLpos
        obtain ⟨b', hb', ha, hb_lt, hv⟩ := exists_edge_block (sortedEdges G)
          (saPerm (constructT G) ((psi G ^ r) i)).isLt
        have hbb := edge_block_unique hb hb' (by dsimp only [L, e] at hpos hmod; omega)
          (by dsimp only [L, e] at hpos hmod; omega) ha hb_lt
        subst hbb
        change (sortedEdges G).flatten[(saPerm (constructT G) ((psi G ^ r) i)).val]'_ = _
        rw [hv]
        congr 1
        dsimp only [L, e] at hpos ⊢
        omega
      constructor
      · rintro ⟨hall, hwrap⟩
        have hnowrap : ∀ r < q.length, off + r < L := by
          intro r
          induction r with
          | zero => intro _; exact hoff
          | succ r ih =>
            intro hr1_lt
            have hlt_r : off + r < L := ih (by omega)
            by_contra hgeL
            have heqL : off + r + 1 = L := by omega
            have h1 := hall r (by omega)
            have h2 := hall (r + 1) hr1_lt
            rw [hsym_pow r] at h1
            simp only [Nat.mod_eq_of_lt hlt_r] at h1
            rw [hsym_pow (r + 1)] at h2
            simp only [show off + (r + 1) = L by omega, Nat.mod_self] at h2
            have hlt_q : q[r]'(by omega) < q[r + 1]'hr1_lt :=
              List.pairwise_iff_getElem.mp hq_sorted r (r + 1) (by omega) hr1_lt (by omega)
            have hle_e : e[0]'hLpos ≤ e[off + r]'hlt_r := by
              rcases Nat.eq_zero_or_pos (off + r) with hz | hpos
              · simp [hz]
              · exact (List.pairwise_iff_getElem.mp he_sorted 0 (off + r) hLpos hlt_r hpos).le
            omega
        have hlast_le : off + q.length ≤ L := by
          have := hnowrap (q.length - 1) (by omega)
          omega
        have hlast_eq : off + q.length = L := by
          by_contra hne
          have hltL : off + q.length < L := by omega
          have h0 := hall 0 hq_pos
          rw [hsym_pow 0] at h0
          simp only [add_zero, Nat.mod_eq_of_lt hoff] at h0
          rw [hsym_pow q.length, getD_eq_getElem q 0 hq_pos] at hwrap
          simp only [Nat.mod_eq_of_lt hltL] at hwrap
          have hlt_e : e[off]'hoff < e[off + q.length]'hltL :=
            List.pairwise_iff_getElem.mp he_sorted off (off + q.length) hoff hltL (by omega)
          omega
        have hoff0 : off = 0 := by
          have h0 := hall 0 hq_pos
          rw [hsym_pow 0] at h0
          simp only [add_zero, Nat.mod_eq_of_lt hoff] at h0
          rw [hsym_pow q.length, getD_eq_getElem q 0 hq_pos] at hwrap
          simp only [hlast_eq, Nat.mod_self] at hwrap
          by_contra hne0
          have hlt_e : e[0]'hLpos < e[off]'hoff :=
            List.pairwise_iff_getElem.mp he_sorted 0 off hLpos hoff (by omega)
          omega
        have he_eq : e = q := by
          apply List.ext_getElem
          · dsimp only [L] at hlast_eq; omega
          · intro r hr1 hr2
            have h := hall r hr2
            have hrL : r < L := hr1
            rw [hsym_pow r] at h
            simp only [hoff0, zero_add, Nat.mod_eq_of_lt hrL] at h
            exact h
        exact ⟨b, hb, he_eq, by dsimp only [off] at hoff0; omega⟩
      · rintro ⟨b', hb', heq_b', hstart_b'⟩
        have hpos_b' : 0 < (sortedEdges G)[b'].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb')).1
        have hbb := edge_block_unique hb hb' hge hlt (by omega) (by omega)
        subst hbb
        have hoff0 : off = 0 := by dsimp only [off]; omega
        have hLeq : L = q.length := congrArg List.length heq_b'
        refine ⟨fun r hr => ?_, ?_⟩
        · rw [hsym_pow r]
          have hrL : r < L := by omega
          simp only [hoff0, zero_add, Nat.mod_eq_of_lt hrL, e, heq_b']
        · rw [hsym_pow q.length, getD_eq_getElem q 0 hq_pos]
          simp only [hoff0, zero_add, ← hLeq, Nat.mod_self, e, heq_b']
    have hr2' : res.2 ≤ (constructT G).length := hr2
    have hcard_I : res.2 - res.1 =
        (Finset.univ.filter fun b : Fin (sortedEdges G).length =>
          (sortedEdges G)[b.val] = q).card := by
      have hcard_ico : res.2 - res.1 = (Finset.Ico res.1 res.2).card :=
        (Nat.card_Ico res.1 res.2).symm
      rw [hcard_ico]
      refine Finset.card_bij (fun m hm =>
        ⟨(exists_edge_block (sortedEdges G) (saPerm (constructT G) ⟨m, by
            have := (Finset.mem_Ico.mp hm).2; omega⟩).isLt).choose,
          (exists_edge_block (sortedEdges G) (saPerm (constructT G) ⟨m, by
            have := (Finset.mem_Ico.mp hm).2; omega⟩).isLt).choose_spec.choose⟩) ?_ ?_ ?_
      · intro m hm
        have hm_ico := Finset.mem_Ico.mp hm
        have hm_lt : m < (constructT G).length := by omega
        obtain ⟨b, hb, heq, hst⟩ := (hchar ⟨m, hm_lt⟩).mp hm_ico
        have hspec := (exists_edge_block (sortedEdges G)
          (saPerm (constructT G) ⟨m, hm_lt⟩).isLt).choose_spec.choose_spec
        have hpos_b : 0 < (sortedEdges G)[b].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb)).1
        have hbb := edge_block_unique
          (exists_edge_block (sortedEdges G)
            (saPerm (constructT G) ⟨m, hm_lt⟩).isLt).choose_spec.choose
          hb hspec.1 hspec.2.1 (by omega) (by omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbb, heq]
      · intro m₁ hm₁ m₂ hm₂ heq
        have hm₁_ico := Finset.mem_Ico.mp hm₁
        have hm₂_ico := Finset.mem_Ico.mp hm₂
        have hm₁_lt : m₁ < (constructT G).length := by omega
        have hm₂_lt : m₂ < (constructT G).length := by omega
        obtain ⟨b₁, hb₁, _, hst₁⟩ := (hchar ⟨m₁, hm₁_lt⟩).mp hm₁_ico
        obtain ⟨b₂, hb₂, _, hst₂⟩ := (hchar ⟨m₂, hm₂_lt⟩).mp hm₂_ico
        have hspec₁ := (exists_edge_block (sortedEdges G)
          (saPerm (constructT G) ⟨m₁, hm₁_lt⟩).isLt).choose_spec.choose_spec
        have hspec₂ := (exists_edge_block (sortedEdges G)
          (saPerm (constructT G) ⟨m₂, hm₂_lt⟩).isLt).choose_spec.choose_spec
        have hpos₁ : 0 < (sortedEdges G)[b₁].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb₁)).1
        have hpos₂ : 0 < (sortedEdges G)[b₂].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb₂)).1
        have hbb₁ := edge_block_unique
          (exists_edge_block (sortedEdges G)
            (saPerm (constructT G) ⟨m₁, hm₁_lt⟩).isLt).choose_spec.choose
          hb₁ hspec₁.1 hspec₁.2.1 (by omega) (by omega)
        have hbb₂ := edge_block_unique
          (exists_edge_block (sortedEdges G)
            (saPerm (constructT G) ⟨m₂, hm₂_lt⟩).isLt).choose_spec.choose
          hb₂ hspec₂.1 hspec₂.2.1 (by omega) (by omega)
        have hb_eq : b₁ = b₂ := by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        subst hb_eq
        have hsa_eq : saPerm (constructT G) ⟨m₁, hm₁_lt⟩ = saPerm (constructT G) ⟨m₂, hm₂_lt⟩ :=
          Fin.ext (hst₁.trans hst₂.symm)
        exact congrArg Fin.val ((saPerm (constructT G)).injective hsa_eq)
      · intro b hb
        have heq_b : (sortedEdges G)[b.val] = q := (Finset.mem_filter.mp hb).2
        have hst_lt : edgeStart (sortedEdges G) b.val < (constructT G).length :=
          edgeStart_lt_flatten (fun e he => (hE.1 e he).1) b.isLt
        let i : Fin (constructT G).length :=
          (saPerm (constructT G)).symm ⟨edgeStart (sortedEdges G) b.val, hst_lt⟩
        have hi_st : (saPerm (constructT G) i).val = edgeStart (sortedEdges G) b.val := by
          simp [i]
        have hi_in : res.1 ≤ i.val ∧ i.val < res.2 :=
          (hchar i).mpr ⟨b.val, b.isLt, heq_b, hi_st⟩
        refine ⟨i.val, Finset.mem_Ico.mpr hi_in, ?_⟩
        apply Fin.ext
        have hspec := (exists_edge_block (sortedEdges G)
          (saPerm (constructT G) ⟨i.val, i.isLt⟩).isLt).choose_spec.choose_spec
        have hpos_b : 0 < (sortedEdges G)[b.val].length :=
          List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem b.isLt)).1
        exact edge_block_unique
          (exists_edge_block (sortedEdges G)
            (saPerm (constructT G) ⟨i.val, i.isLt⟩).isLt).choose_spec.choose
          b.isLt hspec.1 hspec.2.1 (by simpa [Fin.eta] using hi_st.symm.le)
          (by have : (saPerm (constructT G) ⟨i.val, i.isLt⟩).val =
                edgeStart (sortedEdges G) b.val := by simpa [Fin.eta] using hi_st
              omega)
    rw [hcard_I]
    have hcount_list :
        (Finset.univ.filter fun b : Fin (sortedEdges G).length =>
          (sortedEdges G)[b.val] = q).card =
        (sortedEdges G).count q := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have hnodup : (List.finRange (sortedEdges G).length).Nodup := List.nodup_finRange _
      have hlen : ((sortedEdges G).filter (· == q)).length =
          ((List.finRange (sortedEdges G).length).filter fun b =>
            (sortedEdges G)[b.val] == q).length := by
        have hmap : (List.finRange (sortedEdges G).length).map (fun b => (sortedEdges G)[b.val]) =
            sortedEdges G := by
          apply List.ext_getElem <;> simp
        conv_lhs => rw [← hmap, List.filter_map, List.length_map]
        rfl
      rw [hlen, ← List.toFinset_card_of_nodup (List.Nodup.filter _ hnodup)]
      congr 1
      ext b
      simp
    rw [hcount_list]
    have hcount_ms : (sortedEdges G).count q = (edgeListMultiset G).count q := by
      have hcoe := sortedEdges_coe G
      rw [← hcoe]
      convert (Multiset.coe_count q (sortedEdges G)).symm
    rw [hcount_ms, count_edgeListMultiset]
    have hinj : ∀ e : E, sortedEdge (G.inc e) = q ↔ G.inc e = Q := by
      intro e
      constructor
      · intro h
        ext v
        have hmem : v ∈ sortedEdge (G.inc e) ↔ v ∈ q := by rw [h]
        exact (mem_sortedEdge.symm.trans hmem).trans mem_sortedEdge
      · intro h; rw [h]
    change (G.edges.val.filter (fun e => q = sortedEdge (G.inc e))).card =
      (G.edges.filter (fun e => G.inc e = Q)).card
    rw [Finset.card_def]
    congr 1
    apply Multiset.filter_congr
    intro e _
    exact eq_comm.trans (hinj e)

/-- Oracle query signature for single evaluations of `Ψ[m]` in `Cslib.FreeM`. -/
inductive PsiQuery : Type → Type where
  /-- Evaluate `Ψ` at SA-position `m`. -/
  | evalPsi (m : ℕ) : PsiQuery ℕ

/-- Build a `PsiQuery` oracle from a permutation `ψ : Equiv.Perm (Fin n)`. -/
@[expose] def PsiQuery.oracleOf {n : ℕ} (ψ : Equiv.Perm (Fin n)) :
    {ι : Type} → PsiQuery ι → ι
  | _, .evalPsi m => if h : m < n then (ψ ⟨m, h⟩).val else 0

/-- Query-monad backward-search step via two calls to `Cslib.Query.lowerBoundBy`. -/
@[expose] def backwardStepM (T : List ℕ) (v : ℕ) (I : ℕ × ℕ) :
    Cslib.FreeM PsiQuery (ℕ × ℕ) := do
  let S := nodeInterval T v
  let lo' ← Cslib.Query.lowerBoundBy
    (fun m => do let val ← Cslib.FreeM.lift (PsiQuery.evalPsi m); pure (decide (val < I.1)))
    S.1 S.2
  let hi' ← Cslib.Query.lowerBoundBy
    (fun m => do let val ← Cslib.FreeM.lift (PsiQuery.evalPsi m); pure (decide (val < I.2)))
    S.1 S.2
  pure (lo', hi')

/-- Query-monad `exists(Q)` program in `Cslib.FreeM PsiQuery ℕ`, executing `2|Q|` binary searches
against the `Ψ`-evaluation oracle. -/
@[expose] def existsQueryM (G : MultiHypergraph ℕ E) (Q : Finset ℕ) :
    Cslib.FreeM PsiQuery ℕ :=
  if Q = ∅ ∨ ¬ Q ⊆ G.verts then
    pure 0
  else do
    let T := constructT G
    let q := sortedEdge Q
    let init := nodeInterval T (q.getD 0 0)
    let res ← q.reverse.foldlM (fun I v => backwardStepM T v I) init
    pure (res.2 - res.1)

private theorem lowerBound_congr (t₁ t₂ : ℕ → Bool) (lo hi : ℕ)
    (heq : ∀ m, lo ≤ m → m < hi → t₁ m = t₂ m) :
    lowerBound t₁ lo hi = lowerBound t₂ lo hi := by
  fun_induction lowerBound t₁ lo hi with
  | case1 lo hi hlt htm ihR =>
    have hmid : t₂ ((lo + hi) / 2) = true := by
      rw [← heq ((lo + hi) / 2) (by omega) (by omega), htm]
    conv_rhs => rw [lowerBound, dite_eq_left hlt]
    simp only [hmid, ↓reduceIte]
    exact ihR fun m hm1 hm2 => heq m (by omega) hm2
  | case2 lo hi hlt htm ihL =>
    have hmid : t₂ ((lo + hi) / 2) = false := by
      rw [← heq ((lo + hi) / 2) (by omega) (by omega)]
      exact Bool.eq_false_iff.mpr htm
    conv_rhs => rw [lowerBound, dite_eq_left hlt]
    simp only [hmid, Bool.false_eq_true, ↓reduceIte]
    exact ihL fun m hm1 hm2 => heq m hm1 (by omega)
  | case3 lo hi hle =>
    conv_rhs => rw [lowerBound, dite_eq_right hle]

private theorem eval_backwardStepM {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {v : ℕ} (hv : v < G.verts.card) (I : ℕ × ℕ) :
    (backwardStepM (constructT G) v I).eval (PsiQuery.oracleOf (psi G)) =
      backwardStep (constructT G) (psi G) v I := by
  obtain ⟨_, hSle⟩ := nodeInterval_bounds hG hv
  simp only [backwardStepM, backwardStep, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure,
    Cslib.Query.eval_lowerBoundBy, Cslib.FreeM.eval_lift]
  apply Prod.ext
  · exact lowerBound_congr _ _ _ _ fun m _ hm2 => by
      have hm : m < (constructT G).length := lt_of_lt_of_le hm2 hSle
      simp [PsiQuery.oracleOf, hm]
  · exact lowerBound_congr _ _ _ _ fun m _ hm2 => by
      have hm : m < (constructT G).length := lt_of_lt_of_le hm2 hSle
      simp [PsiQuery.oracleOf, hm]

private theorem countQueries_backwardStepM_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {v : ℕ} (hv : v < G.verts.card) (I : ℕ × ℕ) :
    (backwardStepM (constructT G) v I).countQueries (PsiQuery.oracleOf (psi G)) ≤
      2 * (Nat.log 2 (G.degree v) + 1) := by
  have h1 := Cslib.Query.countQueries_lowerBoundBy_le (PsiQuery.oracleOf (psi G))
    (fun m => do let val ← Cslib.FreeM.lift (PsiQuery.evalPsi m); pure (decide (val < I.1)))
    (c := 1) (lo := (nodeInterval (constructT G) v).1) (hi := (nodeInterval (constructT G) v).2)
    (fun m _ _ => by simp [Cslib.FreeM.countQueries_lift])
  have h2 := Cslib.Query.countQueries_lowerBoundBy_le (PsiQuery.oracleOf (psi G))
    (fun m => do let val ← Cslib.FreeM.lift (PsiQuery.evalPsi m); pure (decide (val < I.2)))
    (c := 1) (lo := (nodeInterval (constructT G) v).1) (hi := (nodeInterval (constructT G) v).2)
    (fun m _ _ => by simp [Cslib.FreeM.countQueries_lift])
  simp only [backwardStepM, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure,
    add_zero]
  have hdeg := degree_eq_nodeInterval_len hG hv
  rw [one_mul, ← hdeg] at h1 h2
  omega

/-- Evaluating `existsQueryM G Q` against `PsiQuery.oracleOf (psi G)` agrees with `existsQuery G Q`
(and hence equals `|{e ∈ E_G : G.inc e = Q}|`). -/
theorem eval_existsQueryM {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) (Q : Finset ℕ) :
    (existsQueryM G Q).eval (PsiQuery.oracleOf (psi G)) = existsQuery G Q := by
  by_cases hcond : Q = ∅ ∨ ¬ Q ⊆ G.verts
  · simp only [existsQueryM, existsQuery, hcond, ↓reduceIte, Cslib.FreeM.eval_pure]
  · have hQsub : Q ⊆ G.verts := by tauto
    simp only [existsQueryM, existsQuery, hcond, ↓reduceIte, Cslib.FreeM.eval_bind,
      Cslib.FreeM.eval_pure]
    have hfold : ∀ (vs : List ℕ) (I : ℕ × ℕ), (∀ v ∈ vs, v < G.verts.card) →
        (vs.foldlM (fun J v => backwardStepM (constructT G) v J) I).eval
          (PsiQuery.oracleOf (psi G)) =
        vs.foldl (fun J v => backwardStep (constructT G) (psi G) v J) I := by
      intro vs
      induction vs with
      | nil => intro I _; simp [Cslib.FreeM.eval_pure]
      | cons v vs ih =>
        intro I hvs
        simp only [List.foldlM_cons, List.foldl_cons, Cslib.FreeM.eval_bind]
        rw [eval_backwardStepM hG (hvs v List.mem_cons_self) I]
        exact ih _ (fun u hu => hvs u (List.mem_cons_of_mem v hu))
    have hres := hfold (sortedEdge Q).reverse
      (nodeInterval (constructT G) ((sortedEdge Q).getD 0 0)) fun v hv =>
        hG.mem_verts_iff.mp (hQsub ((Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hv)))
    rw [hres]

/-- **`Ψ`-probe complexity bound for `exists(Q)`** (`arXiv:2506.05023`, Section "Runtime Analysis of
Queries"): `existsQueryM G Q` performs `2|Q|` binary searches and makes at most
`2 * ∑ v ∈ Q, (Nat.log 2 (G.degree v) + 1)` probes to `Ψ`. -/
theorem countQueries_existsQueryM_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (Q : Finset ℕ) :
    (existsQueryM G Q).countQueries (PsiQuery.oracleOf (psi G)) ≤
      2 * ∑ v ∈ Q, (Nat.log 2 (G.degree v) + 1) := by
  by_cases hcond : Q = ∅ ∨ ¬ Q ⊆ G.verts
  · simp only [existsQueryM, hcond, ↓reduceIte, Cslib.FreeM.countQueries_pure, Nat.zero_le]
  · have hQsub : Q ⊆ G.verts := by tauto
    simp only [existsQueryM, hcond, ↓reduceIte, Cslib.FreeM.countQueries_bind,
      Cslib.FreeM.countQueries_pure, add_zero]
    have hfold : ∀ (vs : List ℕ) (I : ℕ × ℕ), (∀ v ∈ vs, v < G.verts.card) →
        (vs.foldlM (fun J v => backwardStepM (constructT G) v J) I).countQueries
          (PsiQuery.oracleOf (psi G)) ≤
        (vs.map fun v => 2 * (Nat.log 2 (G.degree v) + 1)).sum := by
      intro vs
      induction vs with
      | nil => intro I _; simp [Cslib.FreeM.countQueries_pure]
      | cons v vs ih =>
        intro I hvs
        simp only [List.foldlM_cons, Cslib.FreeM.countQueries_bind, List.map_cons, List.sum_cons]
        have hstep := countQueries_backwardStepM_le hG (hvs v List.mem_cons_self) I
        have hrest := ih ((backwardStepM (constructT G) v I).eval (PsiQuery.oracleOf (psi G)))
          (fun u hu => hvs u (List.mem_cons_of_mem v hu))
        omega
    have hle := hfold (sortedEdge Q).reverse (nodeInterval (constructT G) ((sortedEdge Q).getD 0 0))
      (fun v hv => hG.mem_verts_iff.mp
        (hQsub ((Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hv))))
    have hsum_eq :
        ((sortedEdge Q).reverse.map fun v => 2 * (Nat.log 2 (G.degree v) + 1)).sum =
        2 * ∑ v ∈ Q, (Nat.log 2 (G.degree v) + 1) := by
      rw [List.map_reverse, List.sum_reverse, sum_map_sortedEdge, Finset.mul_sum]
    omega

/-- **Jensen average-degree logarithmic bound** (`arXiv:2506.05023`, Section "Runtime Analysis of
Queries"): for any valid hypergraph `G`, the average of `log₂(degree(v))` over `v ∈ V_G` is at most
`log₂(M_G / |V_G|) = log₂(avg(degree, V_G))`. -/
theorem avg_logb_degree_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    (∑ v ∈ G.verts, Real.logb 2 (G.degree v)) / (G.verts.card : ℝ) ≤
      Real.logb 2 ((totalRank G : ℝ) / (G.verts.card : ℝ)) := by
  have hVpos : (0 : ℝ) < G.verts.card := by exact_mod_cast hG.verts_card_pos
  have hVne : (G.verts.card : ℝ) ≠ 0 := hVpos.ne'
  have hj := ConcaveOn.le_map_sum strictConcaveOn_log_Ioi.concaveOn (t := G.verts)
    (w := fun _ => (G.verts.card : ℝ)⁻¹) (p := fun v => (G.degree v : ℝ))
    (fun _ _ => by positivity) (by simp [hVne])
    (fun v hv => Set.mem_Ioi.mpr (by exact_mod_cast hG.pos_degree v hv))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hsum_deg : ∑ v ∈ G.verts, (G.degree v : ℝ) = (totalRank G : ℝ) := by
    rw [totalRank_eq_sum_degree]; simp
  rw [hsum_deg, inv_mul_eq_div, inv_mul_eq_div] at hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hj hlog2.le
  simp only [Real.logb]
  rw [← Finset.sum_div, div_right_comm]
  exact hdiv

/-- Single forward bounding-box step from the literal description of `exists` in
`arXiv:2506.05023`, Section "Queries" (p. 6): searches `I` for `S = {i ∈ I : Ψ[i] ∈ S(v)}` and
replaces `Ψ[S]` by its bounding interval `[Ψ[min S], Ψ[max S]]` (half-open `[lo, hi)`). -/
@[expose] def forwardBoxStep {n : ℕ} (T : List ℕ) (ψ : Equiv.Perm (Fin n)) (I : ℕ × ℕ) (v : ℕ) :
    ℕ × ℕ :=
  let Sv := nodeInterval T v
  let sLo := lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < Sv.1) else false)
    I.1 I.2
  let sHi := lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < Sv.2) else false)
    I.1 I.2
  if h : sLo < sHi ∧ sLo < n ∧ sHi - 1 < n then
    ((ψ ⟨sLo, h.2.1⟩).val, (ψ ⟨sHi - 1, h.2.2⟩).val + 1)
  else
    (0, 0)

/-- Literal forward bounding-box `exists` algorithm from `arXiv:2506.05023`, Section "Queries"
(p. 6), used in `Witnesses.lean` to prove that the bounding-box step can overcount. -/
@[expose] def forwardExistsQuery (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : ℕ :=
  if Q = ∅ ∨ ¬ Q ⊆ G.verts then
    0
  else
    let T := constructT G
    let ψ := psi G
    match sortedEdge Q with
    | [] => 0
    | v₀ :: rest =>
      let res := (rest ++ [v₀]).foldl (forwardBoxStep T ψ) (nodeInterval T v₀)
      res.2 - res.1

/-- Variant of `forwardExistsQuery` returning `|S|` instead of the final bounding-box length at
the closing step (`v_n → v_0`), showing that even intermediate bounding boxes overcount. -/
@[expose] def forwardExistsQueryCard (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : ℕ :=
  if Q = ∅ ∨ ¬ Q ⊆ G.verts then
    0
  else
    let T := constructT G
    let ψ := psi G
    match sortedEdge Q with
    | [] => 0
    | v₀ :: rest =>
      let Ilast := rest.foldl (forwardBoxStep T ψ) (nodeInterval T v₀)
      let Sv0 := nodeInterval T v₀
      let sLo := lowerBound
        (fun m => if h : m < T.length then decide ((ψ ⟨m, h⟩).val < Sv0.1) else false)
        Ilast.1 Ilast.2
      let sHi := lowerBound
        (fun m => if h : m < T.length then decide ((ψ ⟨m, h⟩).val < Sv0.2) else false)
        Ilast.1 Ilast.2
      sHi - sLo

/-- Evaluate `forwardBoxStep` from explicit lower-bound indices and a known `nodeInterval`. -/
theorem forwardBoxStep_eq_of_bounds {n : ℕ} (T : List ℕ) (ψ : Equiv.Perm (Fin n)) (I : ℕ × ℕ)
    (v : ℕ) {sv1 sv2 sLo sHi : ℕ}
    (hSv : nodeInterval T v = (sv1, sv2))
    (hlo : lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < sv1) else false)
      I.1 I.2 = sLo)
    (hhi : lowerBound (fun m => if h : m < n then decide ((ψ ⟨m, h⟩).val < sv2) else false)
      I.1 I.2 = sHi)
    (hlt : sLo < sHi) (hlo_n : sLo < n) (hhi_n : sHi - 1 < n) :
    forwardBoxStep T ψ I v = ((ψ ⟨sLo, hlo_n⟩).val, (ψ ⟨sHi - 1, hhi_n⟩).val + 1) := by
  have hcond : sLo < sHi ∧ sLo < n ∧ sHi - 1 < n := ⟨hlt, hlo_n, hhi_n⟩
  simp only [forwardBoxStep, hSv, hlo, hhi, hcond, and_self, ↓reduceDIte]

/-- Evaluate `forwardExistsQuery G Q` when `Q` is nonempty, `Q ⊆ G.verts`, and
`sortedEdge Q = v₀ :: rest`. -/
theorem forwardExistsQuery_eq_of_sortedEdge {G : MultiHypergraph ℕ E} {Q : Finset ℕ}
    (hQne : Q ≠ ∅) (hQsub : Q ⊆ G.verts) {v₀ : ℕ} {rest : List ℕ}
    (hq : sortedEdge Q = v₀ :: rest) :
    forwardExistsQuery G Q =
      let res := (rest ++ [v₀]).foldl (forwardBoxStep (constructT G) (psi G))
        (nodeInterval (constructT G) v₀)
      res.2 - res.1 := by
  have hcond : ¬ (Q = ∅ ∨ ¬ Q ⊆ G.verts) := not_or.mpr ⟨hQne, not_not.mpr hQsub⟩
  simp only [forwardExistsQuery, hcond, ↓reduceIte, hq]

/-- Evaluate `forwardExistsQueryCard G Q` when `Q` is nonempty, `Q ⊆ G.verts`, and
`sortedEdge Q = v₀ :: rest`. -/
theorem forwardExistsQueryCard_eq_of_sortedEdge {G : MultiHypergraph ℕ E} {Q : Finset ℕ}
    (hQne : Q ≠ ∅) (hQsub : Q ⊆ G.verts) {v₀ : ℕ} {rest : List ℕ}
    (hq : sortedEdge Q = v₀ :: rest) {Ilast Sv0 : ℕ × ℕ}
    (hI : rest.foldl (forwardBoxStep (constructT G) (psi G))
      (nodeInterval (constructT G) v₀) = Ilast)
    (hSv : nodeInterval (constructT G) v₀ = Sv0) :
    forwardExistsQueryCard G Q =
      lowerBound (fun m => if h : m < (constructT G).length then
        decide ((psi G ⟨m, h⟩).val < Sv0.2) else false) Ilast.1 Ilast.2 -
      lowerBound (fun m => if h : m < (constructT G).length then
        decide ((psi G ⟨m, h⟩).val < Sv0.1) else false) Ilast.1 Ilast.2 := by
  have hcond : ¬ (Q = ∅ ∨ ¬ Q ⊆ G.verts) := not_or.mpr ⟨hQne, not_not.mpr hQsub⟩
  simp only [forwardExistsQueryCard, hcond, ↓reduceIte, hq]
  rw [hI, hSv]

end ExistsQueryAndTheoremThree

end Papers.arxiv_2506_05023
