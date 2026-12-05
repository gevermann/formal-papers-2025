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
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# `degree` and `contains` Queries on HyperCSA (`arXiv:2506.05023`)

This module formalizes the `degree(v)` and `contains(Q)` queries and their runtime bounds from
Enno Adler, Stefan Böttcher, and Rita Hartel, *"Compressing Hypergraphs using Suffix Sorting"*
(`arXiv:2506.05023`), Sections "Queries" and "Runtime Analysis of Queries".

## Main definitions

- `Papers.arxiv_2506_05023.degreeQuery`: `degree(v) = select_D(v + 2, 1) - select_D(v + 1, 1)`.
- `Papers.arxiv_2506_05023.minDegVertex`: chooses a vertex `v_m ∈ Q` minimizing `degreeQuery`.
- `Papers.arxiv_2506_05023.containsCheckLoop`, `Papers.arxiv_2506_05023.containsCheckEdge`:
  cyclic `Ψ`-orbit containment test implementing all four early-discard conditions (using
  `Ψ[j] ≤ j` for rank-1 loops in conditions 3 and 4).
- `Papers.arxiv_2506_05023.containsQuery`, `Papers.arxiv_2506_05023.containsQuerySteps`:
  `contains(Q)` query scanning `S(v_m)` and its total `Ψ`-step counter.

## Main results

- `Papers.arxiv_2506_05023.degreeQuery_eq_degree`: `degreeQuery G v = G.degree v` for `v ∈ V_G`.
- `Papers.arxiv_2506_05023.containsCheckEdge_spec`: exact soundness, completeness, and
  per-edge `≤ |e|` step bound for `containsCheckEdge`.
- `Papers.arxiv_2506_05023.containsQuery_eq_filter`: `containsQuery G Q` equals the exact
  multiset of hyperedges of `G` containing `Q`.
- `Papers.arxiv_2506_05023.containsQuerySteps_le`,
  `Papers.arxiv_2506_05023.avg_degree_mul_maxRank`: worst-case `min_{v ∈ Q} degree(v) * R`
  step bound and average `(M_G / |V_G|) * R` work identity.
-/

public section

namespace Papers.arxiv_2506_05023

open Cslib.Algorithms.Lean.SuffixArray

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

section DegreeQuery

variable {E : Type*}

/-- **`degree(v)` query** (`arXiv:2506.05023`, Section "Queries"):
computes `select_D(v + 2, 1) - select_D(v + 1, 1)` using `D` alone. -/
@[expose] def degreeQuery (G : MultiHypergraph ℕ E) (v : ℕ) : ℕ :=
  let S := nodeInterval (constructT G) v
  S.2 - S.1

/-- **Correctness of `degree(v)`** (`arXiv:2506.05023`, Section "Queries"):
for any valid hypergraph `G` and vertex `v ∈ V_G`, `degreeQuery G v = G.degree v`. -/
theorem degreeQuery_eq_degree {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) {v : ℕ}
    (hv : v ∈ G.verts) :
    degreeQuery G v = G.degree v :=
  (degree_eq_nodeInterval_len hG (hG.mem_verts_iff.mp hv)).symm

end DegreeQuery

section ContainsQuery

variable {E : Type*}

/-- Choose a vertex `v_m ∈ Q` minimizing `degreeQuery G v` (`|S(v)|`), returning `0` if `Q = ∅`. -/
@[expose] def minDegVertex (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : ℕ :=
  match sortedEdge Q with
  | [] => 0
  | v₀ :: vs =>
    vs.foldl (fun best v => if degreeQuery G v < degreeQuery G best then v else best) v₀

private theorem foldl_minDeg_spec (G : MultiHypergraph ℕ E) :
    ∀ (vs : List ℕ) (acc : ℕ),
      let res := vs.foldl
        (fun best v => if degreeQuery G v < degreeQuery G best then v else best) acc
      (res = acc ∨ res ∈ vs) ∧
        degreeQuery G res ≤ degreeQuery G acc ∧
        ∀ v ∈ vs, degreeQuery G res ≤ degreeQuery G v := by
  intro vs
  induction vs with
  | nil =>
    intro acc
    exact ⟨Or.inl rfl, le_rfl, fun _ h => nomatch h⟩
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    set next := if degreeQuery G x < degreeQuery G acc then x else acc
    obtain ⟨hmem, hle_next, hle_xs⟩ := ih next
    have hnext_le_acc : degreeQuery G next ≤ degreeQuery G acc := by
      dsimp only [next]; split_ifs <;> omega
    have hnext_le_x : degreeQuery G next ≤ degreeQuery G x := by
      dsimp only [next]; split_ifs <;> omega
    refine ⟨?_, le_trans hle_next hnext_le_acc, ?_⟩
    · rcases hmem with heq | hxs
      · rw [heq]
        dsimp only [next]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x hxs)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hxs
      · exact le_trans hle_next hnext_le_x
      · exact hle_xs v hxs

/-- For any nonempty query `Q`, `minDegVertex G Q ∈ Q`. -/
theorem minDegVertex_mem {G : MultiHypergraph ℕ E} {Q : Finset ℕ} (hQ : Q.Nonempty) :
    minDegVertex G Q ∈ Q := by
  have hne : sortedEdge Q ≠ [] := by
    intro hnil
    obtain ⟨v, hv⟩ := hQ
    have hmem : v ∈ sortedEdge Q := mem_sortedEdge.mpr hv
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  cases h : sortedEdge Q with
  | nil => exact (hne h).elim
  | cons v₀ vs =>
    simp only [minDegVertex, h]
    obtain ⟨hmem, _, _⟩ := foldl_minDeg_spec G vs v₀
    have hv_in : (vs.foldl (fun best v =>
        if degreeQuery G v < degreeQuery G best then v else best) v₀) ∈ sortedEdge Q := by
      rw [h]
      rcases hmem with heq | hvs
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem v₀ hvs
    exact mem_sortedEdge.mp hv_in

/-- `minDegVertex G Q` minimizes `degreeQuery G v` over all `v ∈ Q`. -/
theorem minDegVertex_le {G : MultiHypergraph ℕ E} {Q : Finset ℕ} {v : ℕ} (hv : v ∈ Q) :
    degreeQuery G (minDegVertex G Q) ≤ degreeQuery G v := by
  have hv_in : v ∈ sortedEdge Q := mem_sortedEdge.mpr hv
  cases h : sortedEdge Q with
  | nil =>
    rw [h] at hv_in
    exact (List.not_mem_nil hv_in).elim
  | cons v₀ vs =>
    simp only [minDegVertex, h]
    obtain ⟨_, hle0, hlevs⟩ := foldl_minDeg_spec G vs v₀
    rw [h] at hv_in
    rcases List.mem_cons.mp hv_in with rfl | hvs
    · exact hle0
    · exact hlevs v hvs

/-- Inner `Ψ`-orbit walk for `contains` (`arXiv:2506.05023`, Section "Queries", conditions 1–4
with conditions 3–4 using `Ψ[j] ≤ j` for rank-1 loops), returning `(matched, psiSteps)`. -/
@[expose] def containsCheckLoop {n : ℕ} (D : List Bool) (ψ : Equiv.Perm (Fin n))
    (qList : List ℕ) (mIdx : ℕ) (start : Fin n) :
    ℕ → Fin n → ℕ → ℕ → Bool × ℕ
  | 0, _, _, steps => (false, steps)
  | fuel + 1, cur, found, steps =>
    let k := qList.length
    let targetIdx := (mIdx + found) % k
    let target := qList.getD targetIdx 0
    if ψ cur ≤ cur ∧ targetIdx ≠ 0 then
      (false, steps + 1)
    else
      let nxt := ψ cur
      if nxt = start then
        (false, steps + 1)
      else
        let vNext := rankT D nxt.val true - 1
        if ψ cur ≤ cur ∧ targetIdx = 0 ∧ target < vNext then
          (false, steps + 1)
        else if vNext = target then
          if found + 1 = k then
            (true, steps + 1)
          else
            containsCheckLoop D ψ qList mIdx start fuel nxt (found + 1) (steps + 1)
        else if targetIdx ≠ 0 ∧ target < vNext then
          (false, steps + 1)
        else
          containsCheckLoop D ψ qList mIdx start fuel nxt found (steps + 1)

/-- Test whether the hyperedge at SA-position `i ∈ S(qList[mIdx])` contains all vertices in
`qList`, returning `(matched, psiSteps)`. -/
@[expose] def containsCheckEdge {n : ℕ} (D : List Bool) (ψ : Equiv.Perm (Fin n))
    (qList : List ℕ) (mIdx : ℕ) (i : Fin n) : Bool × ℕ :=
  if qList.length ≤ 1 then
    (true, 0)
  else
    containsCheckLoop D ψ qList mIdx i n i 1 0

/-- **`contains(Q)` query** (`arXiv:2506.05023`, Section "Queries"):
returns the multiset of all hyperedges in `G` containing every vertex of `Q`, by scanning only
`i ∈ S(v_m)` for `v_m = minDegVertex G Q` and testing each candidate edge with
`containsCheckEdge`. -/
@[expose] def containsQuery (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : Multiset (Finset ℕ) :=
  let T := constructT G
  let D := bitvectorD T
  let ψ := psi G
  if Q = ∅ then
    decompressEdges G
  else if ¬ Q ⊆ G.verts then
    0
  else
    let qList := sortedEdge Q
    let vm := minDegVertex G Q
    let mIdx := qList.idxOf vm
    let S := nodeInterval T vm
    let cand : Finset (Fin T.length) := Finset.univ.filter fun i : Fin T.length =>
      (S.1 ≤ i.val ∧ i.val < S.2) ∧ (containsCheckEdge D ψ qList mIdx i).1 = true
    cand.val.map (extractEdge D ψ)

/-- Total number of `Ψ`-evaluations performed during the scan phase of `containsQuery G Q`. -/
@[expose] def containsQuerySteps (G : MultiHypergraph ℕ E) (Q : Finset ℕ) : ℕ :=
  let T := constructT G
  let D := bitvectorD T
  let ψ := psi G
  if Q = ∅ ∨ ¬ Q ⊆ G.verts then
    0
  else
    let qList := sortedEdge Q
    let vm := minDegVertex G Q
    let mIdx := qList.idxOf vm
    let S := nodeInterval T vm
    ∑ i ∈ (Finset.univ.filter fun i : Fin T.length => S.1 ≤ i.val ∧ i.val < S.2),
      (containsCheckEdge D ψ qList mIdx i).2

private def cycLt (vm x y : ℕ) : Prop :=
  (vm ≤ x ∧ y < vm) ∨ (vm ≤ x ∧ vm ≤ y ∧ x < y) ∨ (x < vm ∧ y < vm ∧ x < y)

private theorem cycLt_asymm {vm x y : ℕ} (h1 : cycLt vm x y) (h2 : cycLt vm y x) : False := by
  simp only [cycLt] at h1 h2
  omega

private theorem cycLt_irrefl {vm x : ℕ} (h : cycLt vm x x) : False := by
  simp only [cycLt] at h
  omega

private theorem mod_eq_sub_of_lt_two_mul {a m : ℕ} (hge : m ≤ a) (hlt : a < m + m) :
    a % m = a - m := by
  conv_lhs => rw [show a = (a - m) + m by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem containsCheckLoop_spec {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {qList : List ℕ} (hq_sorted : qList.Pairwise (· < ·)) (hq_len : 2 ≤ qList.length)
    {mIdx : ℕ} (hmIdx : mIdx < qList.length)
    {b : ℕ} (hb : b < (sortedEdges G).length) (i : Fin (constructT G).length)
    (hge : edgeStart (sortedEdges G) b ≤ (saPerm (constructT G) i).val)
    (hlt : (saPerm (constructT G) i).val <
      edgeStart (sortedEdges G) b + (sortedEdges G)[b].length)
    (hstart : (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = qList[mIdx])
    (fuel r found : ℕ)
    (hr : r < (sortedEdges G)[b].length)
    (hfuel : (sortedEdges G)[b].length - r ≤ fuel)
    (hfound1 : 1 ≤ found) (hfound_lt : found < qList.length)
    (hI1 : ∀ t < found, ∃ r' ≤ r,
      rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 =
        qList.getD ((mIdx + t) % qList.length) 0)
    (hI2 : ∀ r' ≤ r,
      rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 ≠
        qList.getD ((mIdx + found) % qList.length) 0)
    (hI3 : (mIdx + found) % qList.length ≠ 0 →
      qList.getD ((mIdx + found) % qList.length) 0 < qList[mIdx] →
      (sortedEdges G)[b].length - 1 -
        ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) b) < r) :
    let res := containsCheckLoop (bitvectorD (constructT G)) (psi G) qList mIdx i
      fuel ((psi G ^ r) i) found r
    (res.1 = true ↔ ∀ x ∈ qList, x ∈ (sortedEdges G)[b]) ∧ res.2 ≤ (sortedEdges G)[b].length := by
  have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
  have he_sorted : (sortedEdges G)[b].Pairwise (· < ·) := (hE.1 _ (List.getElem_mem hb)).2
  have hLpos : 0 < (sortedEdges G)[b].length :=
    List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb)).1
  let e := (sortedEdges G)[b]
  let L := e.length
  let off0 := (saPerm (constructT G) i).val - edgeStart (sortedEdges G) b
  have hoff0 : off0 < L := by dsimp only [off0, L, e]; omega
  let vm := qList[mIdx]
  let rWrap := L - 1 - off0
  have hv_pos : ∀ step, (saPerm (constructT G) ((psi G ^ step) i)).val =
      edgeStart (sortedEdges G) b + (off0 + step) % L := by
    intro step
    have hpow := psiOfEdges_pow_apply (sortedEdges G) step i
    have h1 : (saPerm (sortedEdges G).flatten ((psiOfEdges (sortedEdges G) ^ step) i)).val =
        ((edgeNextPerm (sortedEdges G) ^ step) (saPerm (sortedEdges G).flatten i)).val := by
      rw [hpow, Equiv.apply_symm_apply]
    exact h1.trans (edgeNextPerm_pow_of_block (sortedEdges G) hb _ hge hlt step)
  have hv_eq : ∀ step, rankT (bitvectorD (constructT G)) (((psi G ^ step) i).val) true - 1 =
      e[(off0 + step) % L]'(Nat.mod_lt _ hLpos) := by
    intro step
    rw [rankD_sub_one_eq_text_sa hG]
    have hpos := hv_pos step
    have hmod : (off0 + step) % L < L := Nat.mod_lt _ hLpos
    obtain ⟨b', hb', ha, hb_lt, hv_blk⟩ := exists_edge_block (sortedEdges G)
      (saPerm (constructT G) ((psi G ^ step) i)).isLt
    have hbb := edge_block_unique hb hb' (by dsimp only [L, e] at hpos hmod; omega)
      (by dsimp only [L, e] at hpos hmod; omega) ha hb_lt
    subst hbb
    change (sortedEdges G).flatten[(saPerm (constructT G) ((psi G ^ step) i)).val]'_ = _
    rw [hv_blk]
    congr 1
    dsimp only [L, e] at hpos ⊢
    omega
  have hv0 : e[off0]'hoff0 = vm := by
    have h := hv_eq 0
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt hoff0] at h
    rw [rankD_sub_one_eq_text_sa hG, hstart] at h
    exact h.symm
  have hv_cyc : ∀ r₁ r₂, r₁ < r₂ → r₂ < L →
      cycLt vm (e[(off0 + r₁) % L]'(Nat.mod_lt _ hLpos))
        (e[(off0 + r₂) % L]'(Nat.mod_lt _ hLpos)) := by
    intro r₁ r₂ hr12 hr2
    dsimp only [cycLt]
    by_cases h1 : r₁ ≤ rWrap <;> by_cases h2 : r₂ ≤ rWrap
    · have hr1_lt : off0 + r₁ < e.length := by dsimp only [rWrap, L] at h1; omega
      have hr2_lt : off0 + r₂ < e.length := by dsimp only [rWrap, L] at h2; omega
      have hm1 : (off0 + r₁) % L = off0 + r₁ := Nat.mod_eq_of_lt hr1_lt
      have hm2 : (off0 + r₂) % L = off0 + r₂ := Nat.mod_eq_of_lt hr2_lt
      right; left
      have hle1 : vm ≤ e[(off0 + r₁) % L]'(Nat.mod_lt _ hLpos) := by
        rw [← hv0]; simp only [hm1]
        rcases Nat.eq_zero_or_pos r₁ with rfl | hpos
        · simp
        · exact (List.pairwise_iff_getElem.mp he_sorted off0 (off0 + r₁) hoff0 hr1_lt
            (by omega)).le
      have hle2 : vm ≤ e[(off0 + r₂) % L]'(Nat.mod_lt _ hLpos) := by
        rw [← hv0]; simp only [hm2]
        exact (List.pairwise_iff_getElem.mp he_sorted off0 (off0 + r₂) hoff0 hr2_lt
          (by omega)).le
      refine ⟨hle1, hle2, ?_⟩
      simp only [hm1, hm2]
      exact List.pairwise_iff_getElem.mp he_sorted (off0 + r₁) (off0 + r₂) hr1_lt hr2_lt (by omega)
    · have hr1_lt : off0 + r₁ < e.length := by dsimp only [rWrap, L] at h1; omega
      have hm1 : (off0 + r₁) % L = off0 + r₁ := Nat.mod_eq_of_lt hr1_lt
      have hm2 : (off0 + r₂) % L = off0 + r₂ - L :=
        mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at h2; omega) (by omega)
      left
      refine ⟨?_, ?_⟩
      · rw [← hv0]; simp only [hm1]
        rcases Nat.eq_zero_or_pos r₁ with rfl | hpos
        · simp
        · exact (List.pairwise_iff_getElem.mp he_sorted off0 (off0 + r₁) hoff0 hr1_lt
            (by omega)).le
      · rw [← hv0]; simp only [hm2]
        exact List.pairwise_iff_getElem.mp he_sorted (off0 + r₂ - L) off0 (by omega) hoff0
          (by omega)
    · omega
    · have hm1 : (off0 + r₁) % L = off0 + r₁ - L :=
        mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at h1; omega) (by omega)
      have hm2 : (off0 + r₂) % L = off0 + r₂ - L :=
        mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at h2; omega) (by omega)
      right; right
      refine ⟨?_, ?_, ?_⟩
      · rw [← hv0]; simp only [hm1]
        exact List.pairwise_iff_getElem.mp he_sorted (off0 + r₁ - L) off0 (by omega) hoff0
          (by omega)
      · rw [← hv0]; simp only [hm2]
        exact List.pairwise_iff_getElem.mp he_sorted (off0 + r₂ - L) off0 (by omega) hoff0
          (by omega)
      · simp only [hm1, hm2]
        exact List.pairwise_iff_getElem.mp he_sorted (off0 + r₁ - L) (off0 + r₂ - L)
          (by omega) (by omega) (by dsimp only [rWrap] at h1 h2; omega)
  have hwrap_iff : ∀ step < L, (psi G ((psi G ^ step) i) ≤ (psi G ^ step) i) ↔ step = rWrap := by
    intro step hstep
    have hpos : (saPerm (sortedEdges G).flatten ((psi G ^ step) i)).val =
        edgeStart (sortedEdges G) b + (off0 + step) % L := hv_pos step
    have hmod : (off0 + step) % L < L := Nat.mod_lt _ hLpos
    have hiff := psiOfEdges_le_self_iff_last_in_block hE hb ((psi G ^ step) i)
      (by dsimp only [L, e] at hpos hmod; omega) (by dsimp only [L, e] at hpos hmod; omega)
    change psiOfEdges (sortedEdges G) ((psi G ^ step) i) ≤ (psi G ^ step) i ↔ step = rWrap
    rw [hiff, hpos]
    constructor
    · intro h
      have hm : (off0 + step) % L = L - 1 := by dsimp only [L, e] at h ⊢; omega
      by_cases hle : off0 + step < L
      · rw [Nat.mod_eq_of_lt hle] at hm; dsimp only [rWrap]; omega
      · have hsub := mod_eq_sub_of_lt_two_mul (a := off0 + step) (m := L) (by omega) (by omega)
        dsimp only [rWrap]; omega
    · rintro rfl
      have hm : (off0 + rWrap) % L = L - 1 := by
        rw [show off0 + rWrap = L - 1 by dsimp only [rWrap]; omega, Nat.mod_eq_of_lt (by omega)]
      dsimp only [L, e] at hm ⊢
      omega
  have hc_cyc : ∀ t₁ t₂, t₁ < t₂ → t₂ < qList.length →
      cycLt vm (qList.getD ((mIdx + t₁) % qList.length) 0)
        (qList.getD ((mIdx + t₂) % qList.length) 0) := by
    intro t₁ t₂ ht12 ht2
    have hlt1 : (mIdx + t₁) % qList.length < qList.length := Nat.mod_lt _ (by omega)
    have hlt2 : (mIdx + t₂) % qList.length < qList.length := Nat.mod_lt _ (by omega)
    rw [getD_eq_getElem _ _ hlt1, getD_eq_getElem _ _ hlt2]
    dsimp only [cycLt]
    by_cases h1 : mIdx + t₁ < qList.length <;> by_cases h2 : mIdx + t₂ < qList.length
    · have hm1 : (mIdx + t₁) % qList.length = mIdx + t₁ := Nat.mod_eq_of_lt h1
      have hm2 : (mIdx + t₂) % qList.length = mIdx + t₂ := Nat.mod_eq_of_lt h2
      right; left
      refine ⟨?_, ?_, ?_⟩
      · simp only [hm1, vm]
        rcases Nat.eq_zero_or_pos t₁ with rfl | hpos
        · simp
        · exact (List.pairwise_iff_getElem.mp hq_sorted mIdx (mIdx + t₁) hmIdx h1 (by omega)).le
      · simp only [hm2, vm]
        exact (List.pairwise_iff_getElem.mp hq_sorted mIdx (mIdx + t₂) hmIdx h2 (by omega)).le
      · simp only [hm1, hm2]
        exact List.pairwise_iff_getElem.mp hq_sorted (mIdx + t₁) (mIdx + t₂) h1 h2 (by omega)
    · have hm1 : (mIdx + t₁) % qList.length = mIdx + t₁ := Nat.mod_eq_of_lt h1
      have hm2 : (mIdx + t₂) % qList.length = mIdx + t₂ - qList.length :=
        mod_eq_sub_of_lt_two_mul (by omega) (by omega)
      left
      refine ⟨?_, ?_⟩
      · simp only [hm1, vm]
        rcases Nat.eq_zero_or_pos t₁ with rfl | hpos
        · simp
        · exact (List.pairwise_iff_getElem.mp hq_sorted mIdx (mIdx + t₁) hmIdx h1 (by omega)).le
      · simp only [hm2, vm]
        exact List.pairwise_iff_getElem.mp hq_sorted (mIdx + t₂ - qList.length) mIdx
          (by omega) hmIdx (by omega)
    · omega
    · have hm1 : (mIdx + t₁) % qList.length = mIdx + t₁ - qList.length :=
        mod_eq_sub_of_lt_two_mul (by omega) (by omega)
      have hm2 : (mIdx + t₂) % qList.length = mIdx + t₂ - qList.length :=
        mod_eq_sub_of_lt_two_mul (by omega) (by omega)
      right; right
      refine ⟨?_, ?_, ?_⟩
      · simp only [hm1, vm]
        exact List.pairwise_iff_getElem.mp hq_sorted (mIdx + t₁ - qList.length) mIdx
          (by omega) hmIdx (by omega)
      · simp only [hm2, vm]
        exact List.pairwise_iff_getElem.mp hq_sorted (mIdx + t₂ - qList.length) mIdx
          (by omega) hmIdx (by omega)
      · simp only [hm1, hm2]
        exact List.pairwise_iff_getElem.mp hq_sorted (mIdx + t₁ - qList.length)
          (mIdx + t₂ - qList.length) (by omega) (by omega) (by omega)
  have hper := psiOfEdges_pow_eq_self_iff (sortedEdges G) hb i hge hlt
  have hall_iff : (∀ x ∈ qList, x ∈ e) ↔
      ∀ t < qList.length, ∃ r' < L, e[(off0 + r') % L]'(Nat.mod_lt _ hLpos) =
        qList.getD ((mIdx + t) % qList.length) 0 := by
    constructor
    · intro hall t ht
      have hlt_t : (mIdx + t) % qList.length < qList.length := Nat.mod_lt _ (by omega)
      rw [getD_eq_getElem _ _ hlt_t]
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hall _ (List.getElem_mem hlt_t))
      refine ⟨(idx + L - off0) % L, Nat.mod_lt _ hLpos, ?_⟩
      have hmod : (off0 + (idx + L - off0) % L) % L = idx := by
        rw [Nat.add_mod_mod, show off0 + (idx + L - off0) = idx + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
      simpa [hmod] using hget
    · intro hex x hx
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      let t := (idx + qList.length - mIdx) % qList.length
      have ht : t < qList.length := Nat.mod_lt _ (by omega)
      obtain ⟨r', _, hr'⟩ := hex t ht
      have hmod : (mIdx + t) % qList.length = idx := by
        dsimp only [t]
        rw [Nat.add_mod_mod, show mIdx + (idx + qList.length - mIdx) = idx + qList.length
          by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
      rw [hmod, getD_eq_getElem _ _ hidx] at hr'
      rw [← hr']
      exact List.getElem_mem _
  induction fuel generalizing r found with
  | zero => omega
  | succ fuel ih =>
    simp only [containsCheckLoop]
    set cur := (psi G ^ r) i
    set targetIdx := (mIdx + found) % qList.length
    set target := qList.getD targetIdx 0
    have htargetIdx_lt : targetIdx < qList.length := Nat.mod_lt _ (by omega)
    have htarget_eq : target = qList[targetIdx]'htargetIdx_lt :=
      getD_eq_getElem qList 0 htargetIdx_lt
    have hstep_eq : psi G cur = (psi G ^ (r + 1)) i := by
      dsimp only [cur]
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hex_rStar : (∀ x ∈ qList, x ∈ e) →
        ∃ rStar < L, r < rStar ∧ e[(off0 + rStar) % L]'(Nat.mod_lt _ hLpos) = target := by
      intro hall
      obtain ⟨rStar, hrStar, hval⟩ := (hall_iff.mp hall) found hfound_lt
      refine ⟨rStar, hrStar, ?_, hval⟩
      by_contra hle
      push Not at hle
      have hne := hI2 rStar hle
      rw [hv_eq rStar] at hne
      exact hne hval
    by_cases hC3 : psi G cur ≤ cur ∧ targetIdx ≠ 0
    · simp only [eq_true hC3, ↓reduceIte]
      refine ⟨⟨fun h => Bool.noConfusion h, fun hall => ?_⟩, by omega⟩
      exfalso
      obtain ⟨rStar, hrStar, hr_lt, hval⟩ := hex_rStar hall
      have hr_eq : r = rWrap := (hwrap_iff r hr).mp hC3.1
      have hmod_star : (off0 + rStar) % L = off0 + rStar - L :=
        mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at hr_eq; omega) (by omega)
      have hlt_vm : target < vm := by
        rw [← hval, ← hv0]
        simp only [hmod_star]
        exact List.pairwise_iff_getElem.mp he_sorted (off0 + rStar - L) off0
          (by dsimp only [rWrap] at hr_eq; omega) hoff0 (by omega)
      have hgt_wrap := hI3 hC3.2 hlt_vm
      dsimp only [rWrap, off0, L, e] at hr_eq
      omega
    · simp only [hC3, ↓reduceIte]
      by_cases hC1 : psi G cur = i
      · simp only [hC1, ↓reduceIte]
        refine ⟨⟨fun h => Bool.noConfusion h, fun hall => ?_⟩, by omega⟩
        exfalso
        obtain ⟨rStar, hrStar, hr_lt, _⟩ := hex_rStar hall
        rw [hstep_eq] at hC1
        have hdvd := (hper (r + 1)).mp hC1
        have hgeL := Nat.le_of_dvd (by omega) hdvd
        dsimp only [L, e] at hrStar
        omega
      · simp only [hC1, ↓reduceIte]
        have hr1_lt : r + 1 < L := by
          by_contra hgeL
          have heqL : r + 1 = L := by dsimp only [L, e] at hgeL ⊢; omega
          apply hC1
          rw [hstep_eq, heqL]
          exact (hper L).mpr dvd_rfl
        have hvNext_eq : rankT (bitvectorD (constructT G)) (psi G cur).val true - 1 =
            e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) := by
          rw [hstep_eq]
          exact hv_eq (r + 1)
        by_cases hC4 : psi G cur ≤ cur ∧ targetIdx = 0 ∧
            target < rankT (bitvectorD (constructT G)) (psi G cur).val true - 1
        · simp only [hC4.1, hC4.2.1, hC4.2.2, and_self, ↓reduceIte]
          refine ⟨⟨fun h => Bool.noConfusion h, fun hall => ?_⟩, by omega⟩
          exfalso
          obtain ⟨rStar, hrStar, hr_lt, hval⟩ := hex_rStar hall
          have hr_eq : r = rWrap := (hwrap_iff r hr).mp hC4.1
          rw [hvNext_eq] at hC4
          have hle_star : e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) ≤
              e[(off0 + rStar) % L]'(Nat.mod_lt _ hLpos) := by
            rcases eq_or_lt_of_le (show r + 1 ≤ rStar by omega) with rfl | hlt_s
            · exact le_rfl
            · have hm1 : (off0 + (r + 1)) % L = off0 + (r + 1) - L :=
                mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at hr_eq; omega) (by omega)
              have hm2 : (off0 + rStar) % L = off0 + rStar - L :=
                mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at hr_eq; omega) (by omega)
              simp only [hm1, hm2]
              exact (List.pairwise_iff_getElem.mp he_sorted (off0 + (r + 1) - L)
                (off0 + rStar - L) (by omega) (by omega)
                (by dsimp only [rWrap] at hr_eq; omega)).le
          omega
        · simp only [hC4, ↓reduceIte]
          by_cases hMatch : rankT (bitvectorD (constructT G)) (psi G cur).val true - 1 = target
          · simp only [hMatch, ↓reduceIte]
            by_cases hDone : found + 1 = qList.length
            · simp only [hDone, ↓reduceIte]
              refine ⟨⟨fun _ => ?_, fun _ => trivial⟩, by omega⟩
              rw [hall_iff]
              intro t ht
              rcases Nat.lt_or_eq_of_le (show t ≤ found by omega) with ht_lt | rfl
              · obtain ⟨r', hr', hv'⟩ := hI1 t ht_lt
                rw [hv_eq r'] at hv'
                exact ⟨r', by omega, hv'⟩
              · exact ⟨r + 1, hr1_lt, by rw [← hvNext_eq, hMatch]⟩
            · simp only [hDone, ↓reduceIte]
              have hI1' : ∀ t < found + 1, ∃ r' ≤ r + 1,
                  rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 =
                    qList.getD ((mIdx + t) % qList.length) 0 := by
                intro t ht
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht_lt | rfl
                · obtain ⟨r', hr', hv'⟩ := hI1 t ht_lt
                  exact ⟨r', by omega, hv'⟩
                · exact ⟨r + 1, le_rfl, by rw [← hstep_eq]; exact hMatch⟩
              have hI2' : ∀ r' ≤ r + 1,
                  rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 ≠
                    qList.getD ((mIdx + (found + 1)) % qList.length) 0 := by
                intro r' hr' heq
                rw [hv_eq r'] at heq
                have hcyc_q := hc_cyc found (found + 1) (Nat.lt_succ_self found) (by omega)
                rw [← heq] at hcyc_q
                rcases Nat.lt_or_eq_of_le hr' with hlt_r | rfl
                · have hcyc_v := hv_cyc r' (r + 1) hlt_r hr1_lt
                  rw [← hvNext_eq, hMatch] at hcyc_v
                  exact cycLt_asymm hcyc_v hcyc_q
                · rw [← hvNext_eq, hMatch] at hcyc_q
                  exact cycLt_irrefl hcyc_q
              have hI3' : (mIdx + (found + 1)) % qList.length ≠ 0 →
                  qList.getD ((mIdx + (found + 1)) % qList.length) 0 < qList[mIdx] →
                  (sortedEdges G)[b].length - 1 -
                    ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) b) < r + 1 := by
                intro hne0 hlt_vm
                have hlt_n : (mIdx + (found + 1)) % qList.length < qList.length :=
                  Nat.mod_lt _ (by omega)
                rw [getD_eq_getElem _ _ hlt_n] at hlt_vm
                have hidx_lt : (mIdx + (found + 1)) % qList.length < mIdx := by
                  by_contra hge_m
                  push Not at hge_m
                  rcases eq_or_lt_of_le hge_m with heq_m | hgt_m
                  · simp only [← heq_m] at hlt_vm
                    exact lt_irrefl _ hlt_vm
                  · have := List.pairwise_iff_getElem.mp hq_sorted mIdx
                      ((mIdx + (found + 1)) % qList.length) hmIdx hlt_n hgt_m
                    omega
                have hprev_idx : targetIdx < mIdx := by
                  have hdiv := Nat.div_add_mod (mIdx + (found + 1)) qList.length
                  have h2 : (mIdx + found) % qList.length =
                      (mIdx + (found + 1)) % qList.length - 1 := by
                    have hsum : mIdx + found =
                        ((mIdx + (found + 1)) % qList.length - 1) +
                        qList.length * ((mIdx + (found + 1)) / qList.length) := by omega
                    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
                  dsimp only [targetIdx]; omega
                have hcur_lt_vm : target < vm := by
                  rw [htarget_eq]
                  exact List.pairwise_iff_getElem.mp hq_sorted targetIdx mIdx
                    htargetIdx_lt hmIdx hprev_idx
                by_contra hle_wrap
                push Not at hle_wrap
                have hm1 : (off0 + (r + 1)) % L = off0 + (r + 1) :=
                  Nat.mod_eq_of_lt (by dsimp only [off0, L, e]; omega)
                have hge_vm : vm ≤ e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) := by
                  rw [← hv0]; simp only [hm1]
                  exact (List.pairwise_iff_getElem.mp he_sorted off0 (off0 + (r + 1)) hoff0
                    (by dsimp only [off0, L, e]; omega) (by omega)).le
                rw [← hvNext_eq, hMatch] at hge_vm
                omega
              rw [hstep_eq]
              exact ih (r + 1) (found + 1) hr1_lt (by omega) (by omega) (by omega)
                hI1' hI2' hI3'
          · simp only [hMatch, ↓reduceIte]
            by_cases hC2 : targetIdx ≠ 0 ∧
                target < rankT (bitvectorD (constructT G)) (psi G cur).val true - 1
            · simp only [eq_true hC2, ↓reduceIte]
              refine ⟨⟨fun h => Bool.noConfusion h, fun hall => ?_⟩, by omega⟩
              exfalso
              obtain ⟨rStar, hrStar, hr_lt, hval⟩ := hex_rStar hall
              have hr_ne_wrap : r ≠ rWrap := by
                intro heq
                exact hC3 ⟨(hwrap_iff r hr).mpr heq, hC2.1⟩
              rw [hvNext_eq] at hC2
              have hle_cyc : e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) = target ∨
                  cycLt vm (e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos)) target := by
                rw [← hval]
                rcases eq_or_lt_of_le (show r + 1 ≤ rStar by omega) with rfl | hlt_s
                · exact Or.inl rfl
                · exact Or.inr (hv_cyc (r + 1) rStar hlt_s hrStar)
              by_cases hr_lt_wrap : r < rWrap
              · have hge_vm_next : vm ≤ e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) := by
                  have hnext_lt : off0 + (r + 1) < e.length := by
                    dsimp only [rWrap, L] at hr_lt_wrap; omega
                  have hm1 : (off0 + (r + 1)) % L = off0 + (r + 1) := Nat.mod_eq_of_lt hnext_lt
                  rw [← hv0]; simp only [hm1]
                  exact (List.pairwise_iff_getElem.mp he_sorted off0 (off0 + (r + 1)) hoff0
                    hnext_lt (by omega)).le
                have hge_vm_tgt : vm ≤ target := by
                  by_contra hlt_v
                  push Not at hlt_v
                  have := hI3 hC2.1 hlt_v
                  dsimp only [rWrap, off0, L, e] at hr_lt_wrap
                  omega
                rcases hle_cyc with heq | hlt'
                · omega
                · simp only [cycLt] at hlt'; omega
              · have hr_gt_wrap : rWrap < r := by omega
                have hlt_vm_next : e[(off0 + (r + 1)) % L]'(Nat.mod_lt _ hLpos) < vm := by
                  have hm1 : (off0 + (r + 1)) % L = off0 + (r + 1) - L :=
                    mod_eq_sub_of_lt_two_mul (by dsimp only [rWrap] at hr_gt_wrap; omega) (by omega)
                  rw [← hv0]; simp only [hm1]
                  exact List.pairwise_iff_getElem.mp he_sorted (off0 + (r + 1) - L) off0
                    (by omega) hoff0 (by omega)
                rcases hle_cyc with heq | hlt'
                · omega
                · simp only [cycLt] at hlt'; omega
            · simp only [hC2, ↓reduceIte]
              have hI1' : ∀ t < found, ∃ r' ≤ r + 1,
                  rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 =
                    qList.getD ((mIdx + t) % qList.length) 0 := by
                intro t ht
                obtain ⟨r', hr', hv'⟩ := hI1 t ht
                exact ⟨r', by omega, hv'⟩
              have hI2' : ∀ r' ≤ r + 1,
                  rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 ≠ target := by
                intro r' hr'
                rcases Nat.lt_or_eq_of_le hr' with hlt_r | rfl
                · exact hI2 r' (Nat.lt_succ_iff.mp hlt_r)
                · rw [← hstep_eq]; exact hMatch
              have hI3' : targetIdx ≠ 0 → target < qList[mIdx] →
                  (sortedEdges G)[b].length - 1 -
                    ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) b) < r + 1 := by
                intro hne0 hlt_v
                have := hI3 hne0 hlt_v
                omega
              rw [hstep_eq]
              exact ih (r + 1) found hr1_lt (by omega) hfound1 hfound_lt hI1' hI2' hI3'

/-- **Exact specification and step bound of `containsCheckEdge`** (`arXiv:2506.05023`, Section
"Queries"): for any SA-position `i ∈ S(qList[mIdx])` belonging to edge block `b`,
`containsCheckEdge` returns `true` iff `Q ⊆ extractEdge D Ψ i`, and makes at most
`|(sortedEdges G)[b]| ≤ maxRank G` evaluations of `Ψ`. -/
theorem containsCheckEdge_spec {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {Q : Finset ℕ} (_hQ : Q.Nonempty) {mIdx : ℕ} (hmIdx : mIdx < (sortedEdge Q).length)
    {b : ℕ} (hb : b < (sortedEdges G).length) (i : Fin (constructT G).length)
    (hge : edgeStart (sortedEdges G) b ≤ (saPerm (constructT G) i).val)
    (hlt : (saPerm (constructT G) i).val <
      edgeStart (sortedEdges G) b + (sortedEdges G)[b].length)
    (hstart : (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt =
      (sortedEdge Q)[mIdx]) :
    let res := containsCheckEdge (bitvectorD (constructT G)) (psi G) (sortedEdge Q) mIdx i
    (res.1 = true ↔ Q ⊆ extractEdge (bitvectorD (constructT G)) (psi G) i) ∧
      res.2 ≤ (sortedEdges G)[b].length := by
  have hextr := extractEdge_eq_block hG hb i hge hlt
  have hsub_iff : (Q ⊆ extractEdge (bitvectorD (constructT G)) (psi G) i) ↔
      ∀ x ∈ sortedEdge Q, x ∈ (sortedEdges G)[b] := by
    rw [hextr]
    constructor
    · intro hsub x hx
      exact List.mem_toFinset.mp (hsub (mem_sortedEdge.mp hx))
    · intro hall x hx
      exact List.mem_toFinset.mpr (hall x (mem_sortedEdge.mpr hx))
  rw [hsub_iff]
  have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
  have hLpos : 0 < (sortedEdges G)[b].length :=
    List.length_pos_iff.mpr (hE.1 _ (List.getElem_mem hb)).1
  by_cases hlen1 : (sortedEdge Q).length ≤ 1
  · simp only [containsCheckEdge, hlen1, ↓reduceIte]
    refine ⟨⟨fun _ x hx => ?_, fun _ => trivial⟩, Nat.zero_le _⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hidx_eq : idx = mIdx := by omega
    subst hidx_eq
    rw [← hstart]
    obtain ⟨b', hb', ha, hb_lt, hv⟩ := exists_edge_block (sortedEdges G)
      (saPerm (constructT G) i).isLt
    have hbb := edge_block_unique hb hb' hge hlt ha hb_lt
    subst hbb
    change (sortedEdges G).flatten[(saPerm (constructT G) i).val]'_ ∈ _
    rw [hv]
    exact List.getElem_mem _
  · simp only [containsCheckEdge, hlen1, ↓reduceIte]
    have hq_len : 2 ≤ (sortedEdge Q).length := by omega
    have hq_sorted : (sortedEdge Q).Pairwise (· < ·) := sortedEdge_pairwise_lt Q
    have hLle : (sortedEdges G)[b].length ≤ (constructT G).length := by
      have h1 := edgeStart_mono (sortedEdges G) (k₁ := b + 1) (k₂ := (sortedEdges G).length)
        (by omega) le_rfl
      rw [edgeStart_succ (sortedEdges G) hb, edgeStart_length (sortedEdges G)] at h1
      change (sortedEdges G)[b].length ≤ (sortedEdges G).flatten.length
      omega
    have hI1 : ∀ t < 1, ∃ r' ≤ 0,
        rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 =
          (sortedEdge Q).getD ((mIdx + t) % (sortedEdge Q).length) 0 := by
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      refine ⟨0, le_rfl, ?_⟩
      simp only [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt hmIdx]
      rw [rankD_sub_one_eq_text_sa hG, hstart, getD_eq_getElem _ _ hmIdx]
    have hI2 : ∀ r' ≤ 0,
        rankT (bitvectorD (constructT G)) (((psi G ^ r') i).val) true - 1 ≠
          (sortedEdge Q).getD ((mIdx + 1) % (sortedEdge Q).length) 0 := by
      intro r' hr'
      have hr0 : r' = 0 := by omega
      subst hr0
      simp only [pow_zero, Equiv.Perm.one_apply]
      rw [rankD_sub_one_eq_text_sa hG, hstart]
      have hlt1 : (mIdx + 1) % (sortedEdge Q).length < (sortedEdge Q).length :=
        Nat.mod_lt _ (by omega)
      rw [getD_eq_getElem _ _ hlt1]
      intro heq
      have hne : mIdx ≠ (mIdx + 1) % (sortedEdge Q).length := by
        by_cases hlt' : mIdx + 1 < (sortedEdge Q).length
        · rw [Nat.mod_eq_of_lt hlt']; omega
        · have heq' : mIdx + 1 = (sortedEdge Q).length := by omega
          rw [heq', Nat.mod_self]; omega
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := List.pairwise_iff_getElem.mp hq_sorted mIdx
          ((mIdx + 1) % (sortedEdge Q).length) hmIdx hlt1 h1
        omega
      · have := List.pairwise_iff_getElem.mp hq_sorted ((mIdx + 1) % (sortedEdge Q).length)
          mIdx hlt1 hmIdx h2
        omega
    have hI3 : (mIdx + 1) % (sortedEdge Q).length ≠ 0 →
        (sortedEdge Q).getD ((mIdx + 1) % (sortedEdge Q).length) 0 < (sortedEdge Q)[mIdx] →
        (sortedEdges G)[b].length - 1 -
          ((saPerm (constructT G) i).val - edgeStart (sortedEdges G) b) < 0 := by
      intro hne0 hlt_v
      by_cases hlt' : mIdx + 1 < (sortedEdge Q).length
      · rw [Nat.mod_eq_of_lt hlt', getD_eq_getElem _ _ hlt'] at hlt_v
        have := List.pairwise_iff_getElem.mp hq_sorted mIdx (mIdx + 1) hmIdx hlt' (by omega)
        omega
      · have heq' : mIdx + 1 = (sortedEdge Q).length := by omega
        rw [heq', Nat.mod_self] at hne0
        exact (hne0 rfl).elim
    simpa [pow_zero, Equiv.Perm.one_apply] using
      containsCheckLoop_spec hG hq_sorted hq_len hmIdx hb i hge hlt hstart
        (constructT G).length 0 1 hLpos (by omega) le_rfl (by omega) hI1 hI2 hI3

/-- **Exact correctness of `contains(Q)`** (`arXiv:2506.05023`, Section "Queries"):
for any valid hypergraph `G` and query `Q : Finset ℕ`, `containsQuery G Q` equals the exact
multiset of hyperedges of `G` containing `Q`. -/
theorem containsQuery_eq_filter {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (Q : Finset ℕ) :
    containsQuery G Q = (G.edges.val.map G.inc).filter (Q ⊆ ·) := by
  by_cases hQ0 : Q = ∅
  · subst hQ0
    simp only [containsQuery, ↓reduceIte, Finset.empty_subset, Multiset.filter_true]
    exact decompressEdges_eq_edges hG
  · by_cases hQsub : Q ⊆ G.verts
    · simp only [containsQuery, hQ0, ↓reduceIte, hQsub, not_true_eq_false]
      have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ0
      set qList := sortedEdge Q
      set vm := minDegVertex G Q
      set mIdx := qList.idxOf vm
      have hvm_memQ : vm ∈ Q := minDegVertex_mem hQne
      have hvm_memV : vm ∈ G.verts := hQsub hvm_memQ
      have hvm_lt : vm < G.verts.card := hG.mem_verts_iff.mp hvm_memV
      have hvm_memL : vm ∈ qList := mem_sortedEdge.mpr hvm_memQ
      have hmIdx : mIdx < qList.length := List.idxOf_lt_length_iff.mpr hvm_memL
      have hq_mIdx : qList[mIdx]'hmIdx = vm := List.getElem_idxOf hmIdx
      have hE := sortedEdges_isOrderedEdgeList hG.nonempty_inc
      let cand : Finset (Fin (constructT G).length) :=
        Finset.univ.filter fun i : Fin (constructT G).length =>
          ((nodeInterval (constructT G) vm).1 ≤ i.val ∧
            i.val < (nodeInterval (constructT G) vm).2) ∧
          (containsCheckEdge (bitvectorD (constructT G)) (psi G) qList mIdx i).1 = true
      let goodBlocks : Finset (Fin (sortedEdges G).length) :=
        Finset.univ.filter fun b : Fin (sortedEdges G).length =>
          Q ⊆ (sortedEdges G)[b.val].toFinset
      let blockToSA : Fin (sortedEdges G).length → Fin (constructT G).length := fun b =>
        let idx := (sortedEdges G)[b.val].idxOf vm
        if h : idx < (sortedEdges G)[b.val].length then
          (saPerm (constructT G)).symm ⟨edgeStart (sortedEdges G) b.val + idx, by
            have h1 := edgeStart_mono (sortedEdges G) (k₁ := b.val + 1)
              (k₂ := (sortedEdges G).length) (by omega) le_rfl
            rw [edgeStart_succ (sortedEdges G) b.isLt, edgeStart_length (sortedEdges G)] at h1
            change edgeStart (sortedEdges G) b.val + idx < (sortedEdges G).flatten.length
            omega⟩
        else
          ⟨0, by rw [constructT_length]; exact hG.totalRank_pos⟩
      have hblockToSA_good : ∀ b ∈ goodBlocks,
          let i := blockToSA b
          edgeStart (sortedEdges G) b.val ≤ (saPerm (constructT G) i).val ∧
          (saPerm (constructT G) i).val <
            edgeStart (sortedEdges G) b.val + (sortedEdges G)[b.val].length ∧
          (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = vm := by
        intro b hb
        have hsub : Q ⊆ (sortedEdges G)[b.val].toFinset := (Finset.mem_filter.mp hb).2
        have hmem : vm ∈ (sortedEdges G)[b.val] := List.mem_toFinset.mp (hsub hvm_memQ)
        have hidx : (sortedEdges G)[b.val].idxOf vm < (sortedEdges G)[b.val].length :=
          List.idxOf_lt_length_iff.mpr hmem
        have hi_val : (saPerm (constructT G) (blockToSA b)).val =
            edgeStart (sortedEdges G) b.val + (sortedEdges G)[b.val].idxOf vm := by
          simp [blockToSA, hidx]
        refine ⟨by omega, by omega, ?_⟩
        obtain ⟨b', hb', ha, hb_lt, hv⟩ := exists_edge_block (sortedEdges G)
          (saPerm (constructT G) (blockToSA b)).isLt
        have hbb := edge_block_unique b.isLt hb' (by omega) (by omega) ha hb_lt
        subst hbb
        change (sortedEdges G).flatten[(saPerm (constructT G) (blockToSA b)).val]'_ = vm
        rw [hv]
        have hsub_idx : (saPerm (constructT G) (blockToSA b)).val -
            edgeStart (sortedEdges G) b.val = (sortedEdges G)[b.val].idxOf vm := by omega
        simp only [hsub_idx]
        exact List.getElem_idxOf hidx
      have hcand_eq : cand = goodBlocks.image blockToSA := by
        ext i
        simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          goodBlocks]
        constructor
        · rintro ⟨hmemS, hchk⟩
          have hsym : (constructT G)[(saPerm (constructT G) i).val]'(saPerm _ i).isLt = vm :=
            (mem_nodeInterval_iff hG hvm_lt i).mp hmemS
          obtain ⟨b, hb, hge, hlt, hv⟩ := exists_edge_block (sortedEdges G)
            (saPerm (constructT G) i).isLt
          have hspec := (containsCheckEdge_spec hG hQne hmIdx hb i hge hlt
            (hsym.trans hq_mIdx.symm)).1.mp hchk
          rw [extractEdge_eq_block hG hb i hge hlt] at hspec
          refine ⟨⟨b, hb⟩, hspec, ?_⟩
          have hmem_vm : vm ∈ (sortedEdges G)[b] := List.mem_toFinset.mp (hspec hvm_memQ)
          have hidx : (sortedEdges G)[b].idxOf vm < (sortedEdges G)[b].length :=
            List.idxOf_lt_length_iff.mpr hmem_vm
          have hget_i : (sortedEdges G)[b][(saPerm (constructT G) i).val -
              edgeStart (sortedEdges G) b]'(by omega) = vm := by
            have : (sortedEdges G).flatten[(saPerm (constructT G) i).val]'_ = vm := hsym
            rw [hv] at this; exact this
          have hidx_eq : (sortedEdges G)[b].idxOf vm =
              (saPerm (constructT G) i).val - edgeStart (sortedEdges G) b := by
            have hnodup : (sortedEdges G)[b].Nodup :=
              (hE.1 _ (List.getElem_mem hb)).2.imp (fun h => ne_of_lt h)
            have hget_idx : (sortedEdges G)[b][(sortedEdges G)[b].idxOf vm]'hidx = vm :=
              List.getElem_idxOf hidx
            exact (List.Nodup.getElem_inj_iff hnodup).mp (hget_idx.trans hget_i.symm)
          apply (saPerm (constructT G)).injective
          apply Fin.ext
          simp only [blockToSA, hidx, ↓reduceDIte, Equiv.apply_symm_apply]
          omega
        · rintro ⟨b, hsub, rfl⟩
          have hb_mem : b ∈ goodBlocks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
          obtain ⟨hge, hlt, hsym⟩ := hblockToSA_good b hb_mem
          refine ⟨(mem_nodeInterval_iff hG hvm_lt _).mpr hsym, ?_⟩
          have hspec := (containsCheckEdge_spec hG hQne hmIdx b.isLt (blockToSA b) hge hlt
            (hsym.trans hq_mIdx.symm)).1
          rw [hspec, extractEdge_eq_block hG b.isLt (blockToSA b) hge hlt]
          exact hsub
      have hinj : Set.InjOn blockToSA goodBlocks := by
        intro b₁ hb₁ b₂ hb₂ heq
        obtain ⟨hge₁, hlt₁, _⟩ := hblockToSA_good b₁ hb₁
        obtain ⟨hge₂, hlt₂, _⟩ := hblockToSA_good b₂ hb₂
        rw [← heq] at hge₂ hlt₂
        exact Fin.ext (edge_block_unique b₁.isLt b₂.isLt hge₁ hlt₁ hge₂ hlt₂)
      change cand.val.map (extractEdge (bitvectorD (constructT G)) (psi G)) =
        (G.edges.val.map G.inc).filter (Q ⊆ ·)
      rw [hcand_eq, Finset.image_val_of_injOn hinj, Multiset.map_map]
      have hmap_good :
          goodBlocks.val.map (extractEdge (bitvectorD (constructT G)) (psi G) ∘ blockToSA) =
          goodBlocks.val.map (fun b : Fin (sortedEdges G).length =>
            (sortedEdges G)[b.val].toFinset) := by
        apply Multiset.map_congr rfl
        intro b hb
        have hb_mem : b ∈ goodBlocks := hb
        obtain ⟨hge, hlt, _⟩ := hblockToSA_good b hb_mem
        exact extractEdge_eq_block hG b.isLt (blockToSA b) hge hlt
      rw [hmap_good]
      have hfilt_sorted :
          goodBlocks.val.map (fun b : Fin (sortedEdges G).length =>
            (sortedEdges G)[b.val].toFinset) =
          (((sortedEdges G) : Multiset (List ℕ)).map List.toFinset).filter (Q ⊆ ·) := by
        let f : Fin (sortedEdges G).length → Finset ℕ := fun b => (sortedEdges G)[b.val].toFinset
        change ((Finset.univ : Finset (Fin (sortedEdges G).length)).val.filter
          ((Q ⊆ ·) ∘ f)).map f = _
        rw [← Multiset.filter_map (p := (Q ⊆ ·)) (f := f)]
        congr 1
        have hfin : (Finset.univ : Finset (Fin (sortedEdges G).length)).val =
            (List.finRange (sortedEdges G).length : Multiset _) := rfl
        rw [hfin, Multiset.map_coe]
        have hlist : (List.finRange (sortedEdges G).length).map f =
            (sortedEdges G).map List.toFinset := by
          apply List.ext_getElem <;> simp [f]
        rw [hlist, ← Multiset.map_coe]
      rw [hfilt_sorted, sortedEdges_coe, map_edgeListMultiset_toFinset]
    · simp only [containsQuery, hQ0, ↓reduceIte, hQsub, not_false_eq_true]
      symm
      rw [Multiset.filter_eq_nil]
      intro e he hsub
      obtain ⟨id, hid, rfl⟩ := Multiset.mem_map.mp he
      exact hQsub (Finset.Subset.trans hsub (G.inc_subset_verts hid))

/-- **Per-query step bound for `contains(Q)`** (`arXiv:2506.05023`, Section "Runtime Analysis of
Queries"): for any valid hypergraph `G` and nonempty `Q ⊆ V_G`, the total number of `Ψ`-steps is
at most `G.degree (minDegVertex G Q) * maxRank G` (hence `≤ G.degree v * maxRank G` for every
`v ∈ Q`). -/
theorem containsQuerySteps_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    {Q : Finset ℕ} (hQ : Q.Nonempty) (hQsub : Q ⊆ G.verts) :
    containsQuerySteps G Q ≤ G.degree (minDegVertex G Q) * maxRank G := by
  have hQ0 : Q ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hQ
  simp only [containsQuerySteps, hQ0, hQsub, not_true_eq_false, or_self, ↓reduceIte]
  set qList := sortedEdge Q
  set vm := minDegVertex G Q
  set mIdx := qList.idxOf vm
  have hvm_memQ : vm ∈ Q := minDegVertex_mem hQ
  have hvm_lt : vm < G.verts.card := hG.mem_verts_iff.mp (hQsub hvm_memQ)
  have hmIdx : mIdx < qList.length :=
    List.idxOf_lt_length_iff.mpr (mem_sortedEdge.mpr hvm_memQ)
  have hq_mIdx : qList[mIdx]'hmIdx = vm := List.getElem_idxOf hmIdx
  set Sset : Finset (Fin (constructT G).length) :=
    Finset.univ.filter fun i : Fin (constructT G).length =>
      (nodeInterval (constructT G) vm).1 ≤ i.val ∧ i.val < (nodeInterval (constructT G) vm).2
  have hcard : Sset.card = G.degree vm := by
    obtain ⟨hlt, hle⟩ := nodeInterval_bounds hG hvm_lt
    have hdeg := degree_eq_nodeInterval_len hG hvm_lt
    have hbij : Sset.card =
        (Finset.Ico (nodeInterval (constructT G) vm).1
          (nodeInterval (constructT G) vm).2).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr hi
      · intro _ _ _ _ h; exact Fin.ext h
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico, hdeg]
  have hterm : ∀ i ∈ Sset,
      (containsCheckEdge (bitvectorD (constructT G)) (psi G) qList mIdx i).2 ≤ maxRank G := by
    intro i hi
    have hmemS := (Finset.mem_filter.mp hi).2
    have hsym := (mem_nodeInterval_iff hG hvm_lt i).mp hmemS
    obtain ⟨b, hb, hge, hlt, _⟩ := exists_edge_block (sortedEdges G)
      (saPerm (constructT G) i).isLt
    have hle_b := (containsCheckEdge_spec hG hQ hmIdx hb i hge hlt
      (hsym.trans hq_mIdx.symm)).2
    have hb_mem : (sortedEdges G)[b] ∈ edgeListMultiset G := by
      rw [← sortedEdges_coe]; exact List.getElem_mem hb
    obtain ⟨e, he, heq⟩ := Multiset.mem_map.mp hb_mem
    have hlen_e : (sortedEdges G)[b].length = (G.inc e).card := by
      rw [← heq, length_sortedEdge]
    exact le_trans hle_b (hlen_e ▸ card_inc_le_maxRank he)
  calc ∑ i ∈ Sset, (containsCheckEdge (bitvectorD (constructT G)) (psi G) qList mIdx i).2
      ≤ ∑ _i ∈ Sset, maxRank G := Finset.sum_le_sum hterm
    _ = Sset.card * maxRank G := by simp
    _ = G.degree vm * maxRank G := by rw [hcard]

/-- **Average `contains` work bound** (`arXiv:2506.05023`, Section "Runtime Analysis of Queries" &
Table 2): averaging `degree(v) * R` over `v ∈ V_G` equals `(M_G / |V_G|) * R`. -/
theorem avg_degree_mul_maxRank {G : MultiHypergraph ℕ E} :
    (∑ v ∈ G.verts, (G.degree v : ℝ) * (maxRank G : ℝ)) / (G.verts.card : ℝ) =
      ((totalRank G : ℝ) / (G.verts.card : ℝ)) * (maxRank G : ℝ) := by
  rw [← Finset.sum_mul, mul_div_right_comm, totalRank_eq_sum_degree]
  simp

end ContainsQuery

end Papers.arxiv_2506_05023
