module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04774.IncreasingTreeDefs
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Increasing Weighted Trees: Structural Lemmas

This module proves the structural lemmas on increasing edge-weighted trees from Section 1 of
Jiaxin Li, Tran Nam Trung, and Guangjun Zhu, *Associated primes of powers of edge ideals of
edge-weighted trees* (`arXiv:2509.04774v1`).

## Main declarations

- `Papers.arxiv_2509_04774.isIncreasingWalk_of_isPath_to_root`,
  `Papers.arxiv_2509_04774.not_exists_valley_path`:
  every simple path to the root is increasing, and no simple path of length at least $3$ can drop
  on its first step and rise on its last step.
- `Papers.arxiv_2509_04774.isIncreasingWeightedTree_subgraph`,
  `Papers.arxiv_2509_04774.isIncreasingWeightedTree_subgraph'`,
  `Papers.arxiv_2509_04774.isRootedIncreasingWeightedTree_induce_compl_singleton`:
  connected subgraphs of increasing weighted trees are increasing weighted trees, and deleting a
  non-root leaf preserves rooted increasing weighted trees.
- `Papers.arxiv_2509_04774.IsStarAt`, `Papers.arxiv_2509_04774.isStarAt_iff_eq_star`,
  `Papers.arxiv_2509_04774.isStarAt_iff_eq_starGraph`,
  `Papers.arxiv_2509_04774.exists_longest_path_from_root`,
  `Papers.arxiv_2509_04774.nonLeaf_neighborSet_penultimate_eq_singleton`,
  `Papers.arxiv_2509_04774.counterexample_path_part3_leaf_predecessor`:
  star-graph predicate, repaired longest-path structural lemma for non-star rooted increasing
  weighted trees, and the $3$-vertex path counterexample when the root itself is a leaf, in Lean
  with standard axioms.

## Source correspondence

- `\label{inc}` (`main.tex`, lines 188–205):
  `isIncreasingWalk_of_isPath_to_root`, `not_exists_valley_path`.
- `\label{sub-tree}` (`main.tex`, lines 209–212):
  `isIncreasingWeightedTree_subgraph`, `isIncreasingWeightedTree_subgraph'`,
  `isRootedIncreasingWeightedTree_induce_compl_singleton`.
- `\label{path}` (`main.tex`, lines 216–241):
  `IsStarAt`, `exists_longest_path_from_root`, `nonLeaf_neighborSet_penultimate_eq_singleton`,
  `counterexample_path_part3_leaf_predecessor`.

(Section 1 definitions are in `Papers.arxiv_2509_04774.IncreasingTreeDefs`; `\label{components}`
and `\label{strong-vc}` are in `Papers.arxiv_2509_04774.StrongVertexCovers`.)

## Formalization Notes

- In `\label{path}` part (3) (`main.tex`, line 220), the statement
  "$N_G(v_{k-1})$ has only one non-leaf $v_{k-2}$" requires $v_{k-2}$ itself not to be a leaf
  (which holds whenever $k \ge 3$ or the root $v$ is not a leaf). When $G$ is the $3$-vertex path
  $0 - 1 - 2$ rooted at leaf $v = 0$ with $\omega(0, 1) = 2$ and $\omega(1, 2) = 1$, $G$ is an
  increasing weighted tree and not a star graph centered at $0$, yet for the unique longest path
  $0 \to 1 \to 2$ ($k = 2$), $v_{k-2} = 0$ is a leaf, so $N_G(v_{k-1}) = \{0, 2\}$ contains zero
  non-leaves; see `counterexample_path_part3_leaf_predecessor`. Part (3) is formalized sharply as
  `∀ w ∈ G.neighborSet (p.getVert (p.length - 1)), w ≠ p.getVert (p.length - 2) → G.IsLeaf w`
  (together with `w ≠ v`), which suffices for all downstream uses in Section 2, and the exact
  singleton equality is proved under `3 ≤ p.length ∨ ¬ G.IsLeaf v` in
  `nonLeaf_neighborSet_penultimate_eq_singleton`.
-/

public section

namespace Papers.arxiv_2509_04774

section TreeHelpers

variable {V : Type*}

/-- Every edge of an increasing walk satisfies the reversed inequality in the reversed walk when
checking consecutive vertices via `getVert`. -/
private lemma isIncreasingWalk_append_iff {G : SimpleGraph V} {ω : Sym2 V → ℕ} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    IsIncreasingWalk ω (p.append q) ↔
      IsIncreasingWalk ω p ∧ IsIncreasingWalk ω q ∧
        (¬ p.Nil → ¬ q.Nil → ω s(p.penultimate, v) ≤ ω s(v, q.snd)) := by
  rw [isIncreasingWalk_iff_isChain, SimpleGraph.Walk.edges_append, List.isChain_append,
    ← isIncreasingWalk_iff_isChain, ← isIncreasingWalk_iff_isChain]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rcases p with _ | p
  · simp
  · rcases q with _ | q
    · simp
    · simp only [SimpleGraph.Walk.not_nil_cons, SimpleGraph.Walk.edges_cons, List.head?_cons,
        Option.mem_some_iff, forall_eq', SimpleGraph.Walk.snd_cons]
      have hne : ¬ (SimpleGraph.Walk.cons ‹_› ‹_› : G.Walk u v).Nil := SimpleGraph.Walk.not_nil_cons
      have hne_e : (SimpleGraph.Walk.cons ‹_› ‹_› : G.Walk u v).edges ≠ [] :=
        SimpleGraph.Walk.edges_eq_nil.not.mpr hne
      have hlast : (SimpleGraph.Walk.cons ‹_› ‹_› : G.Walk u v).edges.getLast? =
          some s((SimpleGraph.Walk.cons ‹_› ‹_› : G.Walk u v).penultimate, v) := by
        rw [List.getLast?_eq_some_getLast hne_e,
          SimpleGraph.Walk.getLast_edges_eq_mk_penultimate_end]
      simp only [SimpleGraph.Walk.edges_cons] at hlast
      rw [hlast]
      simp

/-- A vertex `u` in an acyclic finite graph has an outgoing simple path to some leaf, avoiding
any vertex already on a given simple path ending at `u`. -/
private lemma exists_leaf_extension_of_isPath [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {v u : V} {q : G.Walk v u} (hq : q.IsPath) (hq_ne : ¬ q.Nil) :
    ∃ (l : V) (r : G.Walk u l), G.IsLeaf l ∧ (q.append r).IsPath := by
  have := Fintype.ofFinite V
  classical
  have hbound : ∀ n, (∃ (w : V) (p : G.Walk u w), (q.append p).IsPath ∧ p.length = n) →
      n ≤ Fintype.card V := by
    rintro n ⟨w, p, hqp, rfl⟩
    have hlt := hqp.length_lt
    rw [SimpleGraph.Walk.length_append] at hlt
    omega
  let N := {n : ℕ | ∃ (w : V) (p : G.Walk u w), (q.append p).IsPath ∧ p.length = n}
  have hNne : N.Nonempty := ⟨0, u, SimpleGraph.Walk.nil, by simpa, rfl⟩
  have hNbdd : BddAbove N := ⟨Fintype.card V, fun n hn ↦ hbound n hn⟩
  have hm_mem : sSup N ∈ N := Nat.sSup_mem hNne hNbdd
  obtain ⟨w, p, hqp, hm⟩ := hm_mem
  refine ⟨w, p, ?_, hqp⟩
  have hne : v ≠ w := by
    intro hvw
    subst hvw
    have hnil := (SimpleGraph.Walk.isPath_iff_nil.mp hqp)
    rw [SimpleGraph.Walk.nil_append_iff] at hnil
    exact hq_ne hnil.1
  have hqp_ne : ¬ (q.append p).Nil := SimpleGraph.Walk.not_nil_of_ne hne
  refine ⟨(q.append p).penultimate, (q.append p).adj_penultimate hqp_ne |>.symm, ?_⟩
  intro z hz
  by_cases hz_mem : z ∈ (q.append p).support
  · exact hacyc.eq_penultimate_of_adj_end hqp hz hz_mem
  · exfalso
    have hcat : (q.append (p.concat hz)).IsPath := by
      rw [SimpleGraph.Walk.append_concat]
      exact hqp.concat hz_mem hz
    have hmem : p.length + 1 ∈ N := ⟨z, p.concat hz, hcat, by simp⟩
    have hle : p.length + 1 ≤ sSup N := le_csSup hNbdd hmem
    omega

/-- In a finite tree, given any non-nil path `p : G.Walk u v`, extending `p.reverse` past `u` gives
a leaf `l` and a simple path from `l` to `v` containing `p` as a suffix. -/
private lemma exists_isLeaf_path_suffix [Finite V] {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hp_ne : ¬ p.Nil) :
    ∃ (l : V) (r : G.Walk l u), G.IsLeaf l ∧ (r.append p).IsPath := by
  obtain ⟨l, r', hl, hr'⟩ :=
    exists_leaf_extension_of_isPath hacyc hp.reverse (by simpa using hp_ne)
  refine ⟨l, r'.reverse, hl, ?_⟩
  rw [← SimpleGraph.Walk.reverse_reverse p, ← SimpleGraph.Walk.reverse_append]
  exact hr'.reverse

end TreeHelpers

section Section1Lemmas

variable {V : Type*}

/-- Every simple path to the root `v` in a rooted increasing weighted tree `(G, ω, v)` is
increasing. -/
theorem isIncreasingWalk_of_isPath_to_root [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v u : V} (hG : IsRootedIncreasingWeightedTree G ω v) (p : G.Walk u v) (hp : p.IsPath) :
    IsIncreasingWalk ω p := by
  by_cases hp_ne : p.Nil
  · cases hp_ne
    exact isIncreasingWalk_nil ω v
  · obtain ⟨l, r, hl, hrp⟩ := exists_isLeaf_path_suffix hG.isTree.isAcyclic p hp hp_ne
    have hinc := hG.isIncreasingWalk_of_isLeaf hl (r.append p) hrp
    exact hinc.of_append_right

/-- In a rooted increasing weighted tree, there is no simple path of length `≥ 3` (`k ≥ 4`
vertices) whose first edge has strictly larger weight than its second edge and whose last edge
has strictly larger weight than its penultimate edge. -/
theorem not_exists_valley_path [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (hG : IsRootedIncreasingWeightedTree G ω v) {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hlen : 3 ≤ p.length)
    (hstart : ω s(p.getVert 1, p.getVert 2) < ω s(p.getVert 0, p.getVert 1))
    (hend : ω s(p.getVert (p.length - 2), p.getVert (p.length - 1)) <
      ω s(p.getVert (p.length - 1), p.getVert p.length)) : False := by
  classical
  let m := p.getVert 2
  have hm_supp : m ∈ p.support := p.getVert_mem_support 2
  let p₁ : G.Walk u m := p.takeUntil m hm_supp
  let p₂ : G.Walk m w := p.dropUntil m hm_supp
  have hp₁ : p₁.IsPath := hp.takeUntil hm_supp
  have hp₂ : p₂.IsPath := hp.dropUntil hm_supp
  have hp_split : p₁.append p₂ = p := p.take_spec hm_supp
  have hidx_m : p.support.idxOf m = 2 := by
    have hlt : 2 < p.support.length := by rw [p.length_support]; omega
    have hget : p.support[2] = m := p.support_getElem_eq_getVert hlt
    rw [← hget]
    exact hp.support_nodup.idxOf_getElem 2 hlt
  have hp₁_len : p₁.length = 2 := by
    change (p.takeUntil m hm_supp).length = 2
    rw [SimpleGraph.Walk.length_takeUntil, hidx_m]
  have hp₂_len : p₂.length = p.length - 2 := by
    change (p.dropUntil m hm_supp).length = p.length - 2
    rw [SimpleGraph.Walk.length_dropUntil, hidx_m]
  have hp₂_ge : 1 ≤ p₂.length := by omega
  have hp₁_get : ∀ i ≤ 2, p₁.getVert i = p.getVert i := fun i hi ↦
    p.getVert_takeUntil hm_supp (by rw [← hp₁_len] at hi; exact hi)
  have hp₂_get : ∀ i ≤ p₂.length, p₂.getVert i = p.getVert (i + 2) := by
    intro i _
    have heq := SimpleGraph.Walk.dropUntil_eq_drop p hm_supp
    have hi_get := congr_arg (fun walk ↦ walk.getVert i) heq
    simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert, hidx_m] at hi_get
    rw [hi_get, add_comm]
  obtain ⟨q, hq⟩ := hG.isTree.connected.exists_isPath m v
  have hp₂_ne : ¬ p₂.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hq_ne : ¬ q.Nil := by
    intro hqnil
    have hmv : m = v := hqnil.eq
    have hinc := isIncreasingWalk_of_isPath_to_root hG (p₁.copy rfl hmv)
      ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hp₁)
    rw [isIncreasingWalk_iff_getVert] at hinc
    have hstep := hinc 0 (by simp [hp₁_len])
    simp only [SimpleGraph.Walk.getVert_copy, Nat.zero_add, hp₁_get 0 (by omega),
      hp₁_get 1 (by omega), hp₁_get 2 (by omega)] at hstep
    omega
  let v₁ := p.getVert 1
  have hv₁_supp : v₁ ∈ p₁.support := by
    have : p₁.getVert 1 = v₁ := hp₁_get 1 (by omega)
    rw [← this]
    exact p₁.getVert_mem_support 1
  have hadj_v₁_m : G.Adj v₁ m := by
    simpa [v₁, m] using p.adj_getVert_succ (i := 1) (by omega)
  have hadj_0_1 : G.Adj u v₁ := by
    simpa [v₁] using p.adj_getVert_succ (i := 0) (by omega)
  have hp₁_form : p₁ = SimpleGraph.Walk.cons hadj_0_1 (SimpleGraph.Walk.cons hadj_v₁_m .nil) := by
    apply SimpleGraph.Walk.ext_getVert_le_length
    · simp [hp₁_len]
    · intro k hk
      rw [hp₁_len] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp
      · simp [v₁, hp₁_get 1 (by omega)]
      · simp [m, hp₁_get 2 (by omega)]
  by_cases hv₁_q : v₁ ∈ q.support
  · have hq_snd : v₁ = q.snd := hG.isTree.isAcyclic.eq_snd_of_adj_start hq hadj_v₁_m.symm hv₁_q
    have hv₁_not_p₂ : v₁ ∉ p₂.support := by
      intro hv₁p₂
      have hp_app : (p₁.append p₂).IsPath := hp_split ▸ hp
      have := hp_app.ne_of_mem_support_of_append ?_ hv₁_supp hv₁p₂
      · exact this rfl
      · intro hvm
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) hvm
        omega
    have hp₂_rev_append_isPath : (p₂.reverse.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_append]
      refine ⟨hp₂.reverse, hq.tail, ?_⟩
      rw [List.disjoint_left]
      intro z hz_p₂ hz_q
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_p₂
      have hz_ne_m : z ≠ m := by
        intro hzm
        subst hzm
        have hnodup := hq.support_nodup
        rw [← q.cons_tail_support] at hnodup
        exact (List.nodup_cons.mp hnodup).1 hz_q
      have hq_mem : z ∈ q.support := List.mem_of_mem_tail hz_q
      let q_z : G.Walk m z := q.takeUntil z hq_mem
      have hq_z : q_z.IsPath := hq.takeUntil hq_mem
      have hq_z_ne : ¬ q_z.Nil := (q.nil_takeUntil hq_mem).not.mpr hz_ne_m.symm
      have hv₁_qz : v₁ ∈ q_z.support := by
        have hqz_len : 1 ≤ q_z.length :=
          SimpleGraph.Walk.not_nil_iff_lt_length.mp hq_z_ne
        have hqz_snd : q_z.snd = v₁ := by
          change (q.takeUntil z hq_mem).getVert 1 = v₁
          rw [q.getVert_takeUntil hq_mem hqz_len]
          exact hq_snd.symm
        rw [← hqz_snd]
        exact List.mem_of_mem_tail (q_z.snd_mem_tail_support hq_z_ne)
      let p₂_z : G.Walk m z := p₂.takeUntil z hz_p₂
      have hp₂_z : p₂_z.IsPath := hp₂.takeUntil hz_p₂
      have heq_z : p₂_z = q_z := Subtype.mk.inj <|
        hG.isTree.isAcyclic.subsingleton_path m z |>.elim ⟨p₂_z, hp₂_z⟩ ⟨q_z, hq_z⟩
      have hv₁_p₂z : v₁ ∈ p₂_z.support := heq_z ▸ hv₁_qz
      exact hv₁_not_p₂ (p₂.support_takeUntil_subset_support hz_p₂ hv₁_p₂z)
    have hinc := isIncreasingWalk_of_isPath_to_root hG (p₂.reverse.append q) hp₂_rev_append_isPath
    rw [isIncreasingWalk_append_iff] at hinc
    rcases hinc with ⟨hinc_p₂r, _, hjoin⟩
    by_cases hp₂_two : 2 ≤ p₂.length
    · rw [isIncreasingWalk_iff_getVert] at hinc_p₂r
      have hstep := hinc_p₂r 0 (by simpa [SimpleGraph.Walk.length_reverse] using hp₂_two)
      simp only [SimpleGraph.Walk.getVert_reverse, Nat.zero_add, Nat.sub_zero] at hstep
      rw [p₂.getVert_length, hp₂_get (p₂.length - 1) (Nat.sub_le _ _),
        hp₂_get (p₂.length - 2) (Nat.sub_le _ _),
        show p₂.length - 1 + 2 = p.length - 1 by omega,
        show p₂.length - 2 + 2 = p.length - 2 by omega] at hstep
      have hswap₁ : s(w, p.getVert (p.length - 1)) =
          s(p.getVert (p.length - 1), p.getVert p.length) := by
        rw [Sym2.eq_swap, p.getVert_length]
      have hswap₂ : s(p.getVert (p.length - 1), p.getVert (p.length - 2)) =
          s(p.getVert (p.length - 2), p.getVert (p.length - 1)) := Sym2.eq_swap
      rw [hswap₁, hswap₂] at hstep
      omega
    · have hp₂_one : p₂.length = 1 := by omega
      have hlen3 : p.length = 3 := by omega
      have hpen : p₂.reverse.penultimate = w := by
        rw [SimpleGraph.Walk.penultimate_reverse,
          show p₂.snd = p₂.getVert p₂.length by rw [hp₂_one]]
        exact p₂.getVert_length
      have hinc_step := hjoin (SimpleGraph.Walk.nil_reverse.not.mpr hp₂_ne) hq_ne
      rw [hpen, ← hq_snd] at hinc_step
      have hm_eq : m = p.getVert 2 := rfl
      have hv₁_eq : v₁ = p.getVert 1 := rfl
      have hw_eq : w = p.getVert p.length := p.getVert_length.symm
      rw [hw_eq, hlen3, hm_eq, hv₁_eq] at hinc_step
      rw [hlen3, show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega] at hend
      have hsym1 : s(p.getVert 2, p.getVert 1) = s(p.getVert 1, p.getVert 2) := Sym2.eq_swap
      have hsym2 : s(p.getVert 3, p.getVert 2) = s(p.getVert 2, p.getVert 3) := Sym2.eq_swap
      rw [hsym1, hsym2] at hinc_step
      omega
  · have hv₁_not_q : v₁ ∉ q.support := hv₁_q
    have hp₁_q_isPath : (p₁.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_append]
      refine ⟨hp₁, hq.tail, ?_⟩
      rw [List.disjoint_left]
      intro z hz_p₁ hz_q
      have hzm : z ≠ m := by
        intro hzm
        subst hzm
        have hnodup := hq.support_nodup
        rw [← q.cons_tail_support] at hnodup
        exact (List.nodup_cons.mp hnodup).1 hz_q
      have hz_mem_q : z ∈ q.support := List.mem_of_mem_tail hz_q
      rw [hp₁_form] at hz_p₁
      have hz_eq0 : z = u := by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons] at hz_p₁
        rcases hz_p₁ with rfl | rfl | hz_nil
        · rfl
        · exact (hv₁_not_q hz_mem_q).elim
        · rcases hz_nil with rfl | hz_empty
          · exact (hzm rfl).elim
          · simp at hz_empty
      have hu_mem_q : u ∈ q.support := hz_eq0 ▸ hz_mem_q
      let q_z : G.Walk m u := q.takeUntil u hu_mem_q
      have hq_z : q_z.IsPath := hq.takeUntil hu_mem_q
      let r_z : G.Walk m u := p₁.reverse
      have hr_z : r_z.IsPath := hp₁.reverse
      have heq : q_z = r_z := Subtype.mk.inj <|
        hG.isTree.isAcyclic.subsingleton_path m u |>.elim ⟨q_z, hq_z⟩ ⟨r_z, hr_z⟩
      have hv₁_rz : v₁ ∈ r_z.support := by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hv₁_supp
      have hv₁_qz : v₁ ∈ q_z.support := heq ▸ hv₁_rz
      exact hv₁_not_q (q.support_takeUntil_subset_support hu_mem_q hv₁_qz)
    have hinc := isIncreasingWalk_of_isPath_to_root hG (p₁.append q) hp₁_q_isPath
    have hinc_p₁ := hinc.of_append_left
    rw [isIncreasingWalk_iff_getVert] at hinc_p₁
    have hstep := hinc_p₁ 0 (by omega)
    rw [Nat.zero_add, hp₁_get 0 (by omega), hp₁_get 1 (by omega), hp₁_get 2 (by omega)] at hstep
    omega

/-- In a tree `G` with a connected subgraph `H : G.Subgraph` and a vertex `v : V`, there is a
simple path from some vertex `u ∈ H.verts` to `v` whose only vertex in `H.verts` is `u` itself. -/
private lemma exists_bridge_path_to_root (G : SimpleGraph V) (H : G.Subgraph)
    (hH : H.Connected) (v : V) (hconn : G.Connected) :
    ∃ u ∈ H.verts, ∃ q : G.Walk u v,
      q.IsPath ∧ ∀ z ∈ q.support, z ∈ H.verts → z = u := by
  classical
  obtain ⟨u₀, hu₀⟩ := hH.nonempty
  obtain ⟨p, hp⟩ := hconn.exists_isPath u₀ v
  let N := {i : ℕ | i ≤ p.length ∧ p.getVert i ∈ H.verts}
  have h0 : 0 ∈ N := ⟨Nat.zero_le _, by simpa using hu₀⟩
  have hNbdd : BddAbove N := ⟨p.length, fun _ hi ↦ hi.1⟩
  have hm_mem : sSup N ∈ N := Nat.sSup_mem ⟨0, h0⟩ hNbdd
  let m := sSup N
  let u := p.getVert m
  have hu : u ∈ H.verts := hm_mem.2
  have hu_supp : u ∈ p.support := p.getVert_mem_support m
  refine ⟨u, hu, p.dropUntil u hu_supp, hp.dropUntil hu_supp, fun z hz_drop hzH ↦ ?_⟩
  have hidx_u : p.support.idxOf u = m := by
    have hlt : m < p.support.length := by
      rw [p.length_support]
      exact Nat.lt_add_one_of_le hm_mem.1
    have hget : p.support[m] = u := p.support_getElem_eq_getVert hlt
    rw [← hget]
    exact hp.support_nodup.idxOf_getElem m hlt
  obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_drop
  have heq := SimpleGraph.Walk.dropUntil_eq_drop p hu_supp
  have hi_get := congr_arg (fun walk ↦ walk.getVert i) heq
  simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert, hidx_u] at hi_get
  have h_drop_len : (p.dropUntil u hu_supp).length = p.length - m := by
    rw [SimpleGraph.Walk.length_dropUntil, hidx_u]
  have hm_le : m ≤ p.length := hm_mem.1
  have hmi_le : m + i ≤ p.length := by omega
  have hget_z : p.getVert (m + i) = z := by rw [← hi_get, hi_eq]
  have hmi_mem : m + i ∈ N := ⟨hmi_le, hget_z.symm ▸ hzH⟩
  have hmi_le_m : m + i ≤ m := le_csSup hNbdd hmi_mem
  have hi0 : i = 0 := by omega
  subst hi0
  rw [← hi_eq]
  simp

/-- Every connected subgraph of an increasing weighted tree is itself an increasing weighted tree
with the restricted edge weight. -/
theorem isIncreasingWeightedTree_subgraph [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (hG : IsRootedIncreasingWeightedTree G ω v) (H : G.Subgraph) (hH : H.Connected) :
    IsIncreasingWeightedTree H.coe (restrictWeight Subtype.val ω) := by
  have hH_tree : H.coe.IsTree := ⟨hH.coe, hG.isTree.isAcyclic.subgraph H⟩
  have hH_pos : IsPosEdgeWeight H.coe (restrictWeight Subtype.val ω) :=
    isPosEdgeWeight_iff.mpr fun ⟨_, _⟩ ⟨_, _⟩ hxy ↦ by
      simpa only [restrictWeight_mk] using hG.isPosEdgeWeight.pos (H.adj_sub hxy)
  by_cases hv : v ∈ H.verts
  · refine isIncreasingWeightedTree_iff.mpr ⟨⟨v, hv⟩,
        isRootedIncreasingWeightedTree_iff.mpr ⟨hH_tree, hH_pos, fun u _ p hp ↦ ?_⟩⟩
    have hmap_isPath : (p.map H.hom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hp.support_nodup.map H.hom_injective
    have hinc := isIncreasingWalk_of_isPath_to_root hG (p.map H.hom) hmap_isPath
    exact (isIncreasingWalk_map_iff H.hom ω p).mp hinc
  · obtain ⟨r, hr, q, hq_path, hq_only⟩ :=
      exists_bridge_path_to_root G H hH v hG.isTree.connected
    refine isIncreasingWeightedTree_iff.mpr ⟨⟨r, hr⟩,
        isRootedIncreasingWeightedTree_iff.mpr ⟨hH_tree, hH_pos, fun u _ p hp ↦ ?_⟩⟩
    let p' : G.Walk u.1 r := p.map H.hom
    have hp'_isPath : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change (p.map H.hom).support.Nodup
      rw [SimpleGraph.Walk.support_map]
      exact hp.support_nodup.map H.hom_injective
    have hdisj : p'.support.Disjoint q.support.tail := by
      rw [List.disjoint_left]
      intro z hz_p' hz_q
      change z ∈ (p.map H.hom).support at hz_p'
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz_p'
      obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz_p'
      have hz_eq := hq_only z' (List.mem_of_mem_tail hz_q) hz'
      subst hz_eq
      have hnodup := hq_path.support_nodup
      rw [← q.cons_tail_support] at hnodup
      exact (List.nodup_cons.mp hnodup).1 hz_q
    have hp'q_isPath : (p'.append q).IsPath := by
      rw [SimpleGraph.Walk.isPath_append]
      exact ⟨hp'_isPath, hq_path.tail, hdisj⟩
    have hinc := isIncreasingWalk_of_isPath_to_root hG (p'.append q) hp'q_isPath
    have hinc_p' := hinc.of_append_left
    exact (isIncreasingWalk_map_iff H.hom ω p).mp hinc_p'

/-- Corollary: any connected subgraph of an unrooted increasing weighted tree is an increasing
weighted tree. -/
theorem isIncreasingWeightedTree_subgraph' [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) (H : G.Subgraph) (hH : H.Connected) :
    IsIncreasingWeightedTree H.coe (restrictWeight Subtype.val ω) :=
  let ⟨_, hv⟩ := isIncreasingWeightedTree_iff.mp hG
  isIncreasingWeightedTree_subgraph hv H hH

/-- Deleting a leaf `y ≠ v` from a rooted increasing weighted tree `(G, ω, v)` yields a rooted
increasing weighted tree on `G.induce ({y}ᶜ)` with the same root `⟨v, _⟩`. -/
theorem isRootedIncreasingWeightedTree_induce_compl_singleton [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} {v y : V} (hG : IsRootedIncreasingWeightedTree G ω v)
    (hy : G.IsLeaf y) (hyv : y ≠ v) :
    IsRootedIncreasingWeightedTree (G.induce ({y}ᶜ)) (restrictWeight Subtype.val ω)
      ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ := by
  have := Fintype.ofFinite V
  classical
  have hdeg : G.degree y = 1 := SimpleGraph.isLeaf_iff_degree_eq_one.mp hy
  have hconn : (G.induce ({y}ᶜ)).Connected :=
    hG.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg
  have htree : (G.induce ({y}ᶜ)).IsTree := ⟨hconn, hG.isTree.isAcyclic.induce _⟩
  have hpos : IsPosEdgeWeight (G.induce ({y}ᶜ)) (restrictWeight Subtype.val ω) :=
    isPosEdgeWeight_iff.mpr fun _ _ h ↦ by
      rw [restrictWeight_mk]
      exact hG.isPosEdgeWeight.pos h
  refine isRootedIncreasingWeightedTree_iff.mpr ⟨htree, hpos, fun u _ p hp ↦ ?_⟩
  let φ : G.induce ({y}ᶜ) →g G := (SimpleGraph.Embedding.induce {y}ᶜ).toHom
  have hp_map : (p.map φ).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map Subtype.val_injective
  have hinc := isIncreasingWalk_of_isPath_to_root hG (p.map φ) hp_map
  exact (isIncreasingWalk_map_iff φ ω p).mp hinc

/-- A graph `G` is a star centered at `v` if every edge of `G` is incident to `v`. (On a tree,
this is equivalent to `G = SimpleGraph.starGraph v`.) -/
def IsStarAt (G : SimpleGraph V) (v : V) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → x = v ∨ y = v

/-- Definitional expansion of `IsStarAt`. -/
lemma isStarAt_def (G : SimpleGraph V) (v : V) :
    IsStarAt G v = ∀ ⦃x y : V⦄, G.Adj x y → x = v ∨ y = v := by rfl

/-- Unfolding equivalence for `IsStarAt`. -/
@[simp, grind =]
lemma isStarAt_iff {G : SimpleGraph V} {v : V} :
    IsStarAt G v ↔ ∀ ⦃x y : V⦄, G.Adj x y → x = v ∨ y = v := Iff.rfl

/-- In a connected graph `G`, `IsStarAt G v` holds iff every vertex `u ≠ v` has `G.Adj v u` and
every vertex `u ≠ v` is adjacent only to `v`. -/
lemma isStarAt_iff_eq_star {G : SimpleGraph V} (hconn : G.Connected) {v : V} :
    IsStarAt G v ↔ ∀ x y : V, G.Adj x y ↔ (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v) := by
  refine ⟨fun hstar x y ↦ ⟨fun hxy ↦ ?_, ?_⟩, fun h x y hxy ↦ ?_⟩
  · rcases hstar hxy with rfl | rfl
    · exact Or.inl ⟨rfl, hxy.ne.symm⟩
    · exact Or.inr ⟨rfl, hxy.ne⟩
  · rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩)
    · obtain ⟨p, hp⟩ := hconn.exists_isPath x y
      have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
      by_cases hp1 : p.length = 1
      · have h01 := p.adj_getVert_succ (i := 0) (by omega)
        have hp_end : p.getVert 1 = y := by rw [← hp1]; exact p.getVert_length
        simpa [hp_end] using h01
      · exfalso
        have hp2 : 2 ≤ p.length := by
          have := SimpleGraph.Walk.not_nil_iff_lt_length.mp hp_ne
          omega
        have hadj12 := p.adj_getVert_succ (i := 1) (by omega)
        rcases hstar hadj12 with hv1 | hv2
        · have h01 : p.getVert 0 = p.getVert 1 := by simp [hv1]
          have h0_lt := hp.getVert_injOn (by simp) (by simp; omega) h01
          omega
        · have h02 : p.getVert 0 = p.getVert 2 := by simp [hv2]
          have h0_lt := hp.getVert_injOn (by simp) (by simp; omega) h02
          omega
    · obtain ⟨p, hp⟩ := hconn.exists_isPath y x
      have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne.symm
      by_cases hp1 : p.length = 1
      · have h01 := p.adj_getVert_succ (i := 0) (by omega)
        have hp_end : p.getVert 1 = x := by rw [← hp1]; exact p.getVert_length
        simpa [hp_end] using h01.symm
      · exfalso
        have hp2 : 2 ≤ p.length := by
          have := SimpleGraph.Walk.not_nil_iff_lt_length.mp hp_ne
          omega
        have hadj12 := p.adj_getVert_succ (i := 1) (by omega)
        rcases hstar hadj12 with hv1 | hv2
        · have h01 : p.getVert 0 = p.getVert 1 := by simp [hv1]
          have h0_lt := hp.getVert_injOn (by simp) (by simp; omega) h01
          omega
        · have h02 : p.getVert 0 = p.getVert 2 := by simp [hv2]
          have h0_lt := hp.getVert_injOn (by simp) (by simp; omega) h02
          omega
  · rcases (h x y).mp hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-- In a connected graph `G`, `IsStarAt G v` holds iff `G = SimpleGraph.starGraph v`. -/
lemma isStarAt_iff_eq_starGraph {G : SimpleGraph V} (hconn : G.Connected) {v : V} :
    IsStarAt G v ↔ G = SimpleGraph.starGraph v := by
  rw [isStarAt_iff_eq_star hconn, SimpleGraph.ext_iff]
  simp only [funext_iff, SimpleGraph.starGraph_adj, eq_iff_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  grind

/-- If `G` is connected and not a star at `v`, there exists a simple path starting at `v` of
length at least `2`. -/
private lemma exists_isPath_length_ge_two_of_not_isStarAt {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (hnot : ¬ IsStarAt G v) :
    ∃ (u : V) (p : G.Walk v u), p.IsPath ∧ 2 ≤ p.length := by
  simp only [isStarAt_iff, not_forall, not_or] at hnot
  obtain ⟨x, y, hxy, hxv, hyv⟩ := hnot
  obtain ⟨px, hpx⟩ := hconn.exists_isPath v x
  by_cases hy_mem : y ∈ px.support
  · by_cases hpx2 : 2 ≤ px.length
    · exact ⟨x, px, hpx, hpx2⟩
    · exfalso
      have hpx_ne : ¬ px.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hxv)
      have hpx1 : px.length = 1 := by
        have := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpx_ne
        omega
      obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy_mem
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hyv (by simpa using hi_eq.symm)
      · have hxi : px.getVert 1 = x := by rw [← hpx1]; exact px.getVert_length
        exact hxy.ne (hi_eq.symm.trans hxi).symm
  · refine ⟨y, px.concat hxy, hpx.concat hy_mem hxy, ?_⟩
    have hpx_pos : 1 ≤ px.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
      (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hxv))
    simp only [SimpleGraph.Walk.length_concat]
    omega

/-- In a tree, for a simple path `p` from `v` to `u` of length `≥ 2` that achieves maximum length
among simple paths from `v`, any neighbor `w` of `p.penultimate` other than
`p.getVert (p.length - 2)` is a leaf and `w ≠ v`. -/
private lemma isLeaf_and_ne_of_mem_neighborSet_penultimate {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {v u : V} (p : G.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hmax : ∀ (z : V) (q : G.Walk v z), q.IsPath → q.length ≤ p.length)
    {w : V} (hw : w ∈ G.neighborSet (p.getVert (p.length - 1)))
    (hne_pred : w ≠ p.getVert (p.length - 2)) : G.IsLeaf w ∧ w ≠ v := by
  have hp_ne : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hw_adj : G.Adj p.penultimate w := by
    simpa [SimpleGraph.Walk.penultimate] using hw
  have hdrop_path : p.dropLast.IsPath := hp.take (p.length - 1)
  have hw_not_drop : w ∉ p.dropLast.support := by
    intro hw_mem
    have hw_eq := hacyc.eq_penultimate_of_adj_end hdrop_path hw_adj hw_mem
    have hpen_drop : p.dropLast.penultimate = p.getVert (p.length - 2) := by
      have hlen_drop : p.dropLast.length = p.length - 1 := p.length_dropLast
      change p.dropLast.getVert (p.dropLast.length - 1) = p.getVert (p.length - 2)
      rw [hlen_drop, SimpleGraph.Walk.getVert_dropLast (by omega), Nat.sub_sub]
    exact hne_pred (hw_eq.trans hpen_drop)
  let q : G.Walk v w := p.dropLast.concat hw_adj
  have hq_path : q.IsPath := hdrop_path.concat hw_not_drop hw_adj
  have hq_len : q.length = p.length := by
    simp [q, SimpleGraph.Walk.length_dropLast]
    omega
  have hw_ne_v : w ≠ v := by
    intro hwv
    subst hwv
    have hlen0 : q.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr
      (SimpleGraph.Walk.isPath_iff_nil.mp hq_path)
    omega
  have hq_ne : ¬ q.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨⟨q.penultimate, (q.adj_penultimate hq_ne).symm, fun z hz ↦ ?_⟩, hw_ne_v⟩
  by_cases hz_mem : z ∈ q.support
  · exact hacyc.eq_penultimate_of_adj_end hq_path hz hz_mem
  · exfalso
    have hcat := hmax z (q.concat hz) (hq_path.concat hz_mem hz)
    simp only [SimpleGraph.Walk.length_concat, hq_len] at hcat
    omega

/-- In a non-star rooted increasing weighted tree `(G, ω, v)`, there exists a longest simple path
`p` starting at `v` of length `k ≥ 2` ending at a leaf `v_k` such that:
1. `v_k` is a leaf;
2. every non-leaf neighbor `z` of `v_{k-2}` satisfies `ω s(v_{k-2}, v_{k-1}) ≤ ω s(v_{k-2}, z)`;
3. every neighbor of `v_{k-1}` other than `v_{k-2}` is a leaf (and distinct from `v`);
4. every neighbor `z` of `v_{k-1}` satisfies `ω s(v_{k-1}, z) ≤ ω s(v_{k-1}, v_{k-2})`;
5. every neighbor `z` of `v_{k-1}` satisfies `ω s(v_{k-1}, v_k) ≤ ω s(v_{k-1}, z)`. -/
theorem exists_longest_path_from_root [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V}
    (hG : IsRootedIncreasingWeightedTree G ω v) (hnot : ¬ IsStarAt G v) :
    ∃ (u : V) (p : G.Walk v u),
      p.IsPath ∧ 2 ≤ p.length ∧ G.IsLeaf u ∧
        (∀ (z : V) (q : G.Walk v z), q.IsPath → q.length ≤ p.length) ∧
        (∀ w ∈ G.neighborSet (p.getVert (p.length - 1)),
          w ≠ p.getVert (p.length - 2) → G.IsLeaf w ∧ w ≠ v) ∧
        (∀ z ∈ G.neighborSet (p.getVert (p.length - 2)), ¬ G.IsLeaf z →
          ω s(p.getVert (p.length - 2), p.getVert (p.length - 1)) ≤
            ω s(p.getVert (p.length - 2), z)) ∧
        (∀ z ∈ G.neighborSet (p.getVert (p.length - 1)),
          ω s(p.getVert (p.length - 1), z) ≤
            ω s(p.getVert (p.length - 1), p.getVert (p.length - 2))) ∧
        (∀ z ∈ G.neighborSet (p.getVert (p.length - 1)),
          ω s(p.getVert (p.length - 1), u) ≤ ω s(p.getVert (p.length - 1), z)) := by
  have := Fintype.ofFinite V
  classical
  let N := {n : ℕ | ∃ (u : V) (p : G.Walk v u), p.IsPath ∧ p.length = n}
  have hbound : ∀ n ∈ N, n ≤ Fintype.card V := by
    rintro n ⟨u, p, hp, rfl⟩
    exact Nat.le_of_lt hp.length_lt
  have hNne : N.Nonempty := ⟨0, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hNbdd : BddAbove N := ⟨Fintype.card V, hbound⟩
  let L := sSup N
  obtain ⟨u₁, p₁, hp₁, hp₁_len⟩ : L ∈ N := Nat.sSup_mem hNne hNbdd
  have hmaxL : ∀ (z : V) (q : G.Walk v z), q.IsPath → q.length ≤ L :=
    fun z q hq ↦ le_csSup hNbdd ⟨z, q, hq, rfl⟩
  have hL2 : 2 ≤ L := by
    obtain ⟨u_s, p_s, hp_s, hp_s_len⟩ :=
      exists_isPath_length_ge_two_of_not_isStarAt hG.isTree.connected hnot
    exact le_trans hp_s_len (hmaxL u_s p_s hp_s)
  let Wset : Set ℕ := {k : ℕ | ∃ (u : V) (q : G.Walk v u),
    q.IsPath ∧ q.length = L ∧ ω s(q.getVert (L - 2), q.getVert (L - 1)) = k}
  have hWne : Wset.Nonempty := ⟨_, u₁, p₁, hp₁, hp₁_len, rfl⟩
  obtain ⟨u₀, p₀, hp₀, hp₀_len, hw_min_eq⟩ := Nat.sInf_mem hWne
  have hw_min : ∀ (z : V) (q : G.Walk v z), q.IsPath → q.length = L →
      ω s(p₀.getVert (L - 2), p₀.getVert (L - 1)) ≤
        ω s(q.getVert (L - 2), q.getVert (L - 1)) :=
    fun z q hq hqL ↦ hw_min_eq ▸ Nat.sInf_le ⟨z, q, hq, hqL, rfl⟩
  let x := p₀.getVert (L - 1)
  let w := p₀.getVert (L - 2)
  have hx_pen : p₀.penultimate = x := by
    change p₀.getVert (p₀.length - 1) = p₀.getVert (L - 1)
    rw [hp₀_len]
  let d : G.Walk v x := p₀.dropLast.copy rfl hx_pen
  have hd_path : d.IsPath :=
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp₀.take (p₀.length - 1))
  have hd_len : d.length = L - 1 := by
    simp only [d, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_dropLast, hp₀_len]
  have hd_get : ∀ i ≤ L - 1, d.getVert i = p₀.getVert i := fun i hi ↦ by
    simp only [d, SimpleGraph.Walk.getVert_copy]
    exact SimpleGraph.Walk.getVert_dropLast (by omega)
  have hd_ne : ¬ d.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hd_pen : d.penultimate = w := by
    change d.getVert (d.length - 1) = w
    rw [hd_len, show L - 1 - 1 = L - 2 by omega, hd_get (L - 2) (by omega)]
  have hnot_d : ∀ z : V, G.Adj x z → z ≠ w → z ∉ d.support := fun z hxz hzw hz_mem ↦
    hzw ((hG.isTree.isAcyclic.eq_penultimate_of_adj_end hd_path hxz hz_mem).trans hd_pen)
  have hpart4 : ∀ z ∈ G.neighborSet x, ω s(x, z) ≤ ω s(x, w) := by
    intro z hxz_mem
    have hxz : G.Adj x z := hxz_mem
    by_cases hzw : z = w
    · subst hzw; exact le_rfl
    · let qz : G.Walk v z := d.concat hxz
      have hqz_path : qz.IsPath := hd_path.concat (hnot_d z hxz hzw) hxz
      have hqz_len : qz.length = L := by
        change (d.concat hxz).length = L
        rw [SimpleGraph.Walk.length_concat, hd_len]; omega
      have hqz_get : ∀ i ≤ L - 1, qz.getVert i = p₀.getVert i := fun i hi ↦ by
        change (d.concat hxz).getVert i = p₀.getVert i
        rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
        have hi' : i ≤ d.length := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi' h)]
        exact hd_get i hi
      have hinc := isIncreasingWalk_iff_getVert.mp
        (isIncreasingWalk_of_isPath_to_root hG qz.reverse hqz_path.reverse) 0
        (by simpa [hqz_len] using hL2)
      have hrev0 : qz.reverse.getVert 0 = z := by
        rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_zero, qz.getVert_length]
      have hrev1 : qz.reverse.getVert 1 = x := by
        rw [SimpleGraph.Walk.getVert_reverse, hqz_len, hqz_get (L - 1) le_rfl]
      have hrev2 : qz.reverse.getVert 2 = w := by
        rw [SimpleGraph.Walk.getVert_reverse, hqz_len, hqz_get (L - 2) (by omega)]
      rw [Nat.zero_add, hrev0, hrev1, hrev2, Sym2.eq_swap (a := z)] at hinc
      exact hinc
  have hpart2 : ∀ z ∈ G.neighborSet w, ¬ G.IsLeaf z → ω s(w, x) ≤ ω s(w, z) := by
    intro z hwz_mem hz_nleaf
    have hwz : G.Adj w z := hwz_mem
    by_contra! hlt
    have hr₀_end : p₀.getVert (L - 2) = w := rfl
    let r₀ : G.Walk v w := (p₀.take (L - 2)).copy rfl hr₀_end
    have hr₀_path : r₀.IsPath :=
      (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp₀.take (L - 2))
    have hr₀_len : r₀.length = L - 2 := by
      simp only [r₀, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, hp₀_len]
      exact inf_of_le_left (by omega)
    have hr₀_get : ∀ i ≤ L - 2, r₀.getVert i = p₀.getVert i := fun i hi ↦ by
      simp only [r₀, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        inf_of_le_right hi]
    have hz_not_r₀ : z ∉ r₀.support := by
      intro hz_mem
      by_cases hL3 : 3 ≤ L
      · have hz_eq := hG.isTree.isAcyclic.eq_penultimate_of_adj_end hr₀_path hwz hz_mem
        have hr₀_pen : r₀.penultimate = p₀.getVert (L - 3) := by
          change r₀.getVert (r₀.length - 1) = p₀.getVert (L - 3)
          rw [hr₀_len, show L - 2 - 1 = L - 3 by omega, hr₀_get (L - 3) (by omega)]
        rw [hr₀_pen] at hz_eq
        have hinc := isIncreasingWalk_iff_getVert.mp
          (isIncreasingWalk_of_isPath_to_root hG p₀.reverse hp₀.reverse) 1
          (by simp [hp₀_len]; omega)
        have hrev1 : p₀.reverse.getVert 1 = x := by
          rw [SimpleGraph.Walk.getVert_reverse, hp₀_len]
        have hrev2 : p₀.reverse.getVert 2 = w := by
          rw [SimpleGraph.Walk.getVert_reverse, hp₀_len]
        have hrev3 : p₀.reverse.getVert 3 = z := by
          rw [SimpleGraph.Walk.getVert_reverse, hp₀_len, hz_eq]
        rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, hrev1, hrev2, hrev3,
          Sym2.eq_swap (a := x)] at hinc
        omega
      · obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_mem
        have hi0 : i = 0 := by omega
        subst hi0
        have hL_eq : L = 2 := by omega
        have hw_eq : w = r₀.getVert 0 := by
          simp only [w, hL_eq, Nat.sub_self, hr₀_get 0 (by omega)]
        exact hwz.ne (hw_eq.trans hi_eq)
    have hex_u' : ∃ u' : V, G.Adj z u' ∧ u' ≠ w := by
      by_contra! hall
      exact hz_nleaf ⟨w, hwz.symm, hall⟩
    obtain ⟨u', hzu', hu'_ne_w⟩ := hex_u'
    let r₁ : G.Walk v z := r₀.concat hwz
    have hr₁_path : r₁.IsPath := hr₀_path.concat hz_not_r₀ hwz
    have hr₁_len : r₁.length = L - 1 := by
      change (r₀.concat hwz).length = L - 1
      rw [SimpleGraph.Walk.length_concat, hr₀_len]; omega
    have hr₁_get : ∀ i ≤ L - 2, r₁.getVert i = p₀.getVert i := fun i hi ↦ by
      change (r₀.concat hwz).getVert i = p₀.getVert i
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      have hi' : i ≤ r₀.length := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi' h)]
      exact hr₀_get i hi
    have hr₁_pen : r₁.penultimate = w := by
      change r₁.getVert (r₁.length - 1) = w
      rw [hr₁_len, show L - 1 - 1 = L - 2 by omega, hr₁_get (L - 2) le_rfl]
    have hu'_not_r₁ : u' ∉ r₁.support := fun hu'_mem ↦
      hu'_ne_w ((hG.isTree.isAcyclic.eq_penultimate_of_adj_end hr₁_path hzu' hu'_mem).trans hr₁_pen)
    let r₂ : G.Walk v u' := r₁.concat hzu'
    have hr₂_path : r₂.IsPath := hr₁_path.concat hu'_not_r₁ hzu'
    have hr₂_len : r₂.length = L := by
      change (r₁.concat hzu').length = L
      rw [SimpleGraph.Walk.length_concat, hr₁_len]; omega
    have hr₂_w : r₂.getVert (L - 2) = w := by
      change (r₁.concat hzu').getVert (L - 2) = w
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      have hle : L - 2 ≤ r₁.length := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      exact hr₁_get (L - 2) le_rfl
    have hr₂_z : r₂.getVert (L - 1) = z := by
      change (r₁.concat hzu').getVert (L - 1) = z
      rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      have hle : L - 1 ≤ r₁.length := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← hr₁_len]
      exact r₁.getVert_length
    have hmin_step := hw_min u' r₂ hr₂_path hr₂_len
    rw [hr₂_w, hr₂_z] at hmin_step
    exact Nat.not_le_of_gt hlt hmin_step
  have hxu₀ : G.Adj x u₀ := by
    have hstep := p₀.adj_getVert_succ (i := L - 1) (by omega)
    rw [show L - 1 + 1 = p₀.length by omega, p₀.getVert_length] at hstep
    exact hstep
  have hu₀_ne_w : u₀ ≠ w := by
    intro heq
    have hinj := hp₀.getVert_injOn (by simp) (by simp; omega)
      (p₀.getVert_length.trans heq : p₀.getVert p₀.length = p₀.getVert (L - 2))
    omega
  let Uset : Set ℕ := {k : ℕ | ∃ y ∈ G.neighborSet x, y ≠ w ∧ ω s(x, y) = k}
  obtain ⟨u, hu_adj_mem, hu_ne_w, hu_min_eq⟩ :=
    Nat.sInf_mem (s := Uset) ⟨_, u₀, hxu₀, hu₀_ne_w, rfl⟩
  have hu_adj : G.Adj x u := hu_adj_mem
  let p : G.Walk v u := d.concat hu_adj
  have hp_path : p.IsPath := hd_path.concat (hnot_d u hu_adj hu_ne_w) hu_adj
  have hp_len : p.length = L := by
    change (d.concat hu_adj).length = L
    rw [SimpleGraph.Walk.length_concat, hd_len]; omega
  have hp_get : ∀ i ≤ L - 1, p.getVert i = p₀.getVert i := fun i hi ↦ by
    change (d.concat hu_adj).getVert i = p₀.getVert i
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
    have hi' : i ≤ d.length := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi' h)]
    exact hd_get i hi
  have hp_x : p.getVert (p.length - 1) = x := by
    rw [hp_len, hp_get (L - 1) le_rfl]
  have hp_w : p.getVert (p.length - 2) = w := by
    rw [hp_len, hp_get (L - 2) (by omega)]
  have hmax : ∀ (z : V) (q : G.Walk v z), q.IsPath → q.length ≤ p.length := by
    rw [hp_len]; exact hmaxL
  have hu_leaf : G.IsLeaf u :=
    (isLeaf_and_ne_of_mem_neighborSet_penultimate hG.isTree.isAcyclic p hp_path
      (by omega) hmax (by rw [hp_x]; exact hu_adj) (by rw [hp_w]; exact hu_ne_w)).1
  refine ⟨u, p, hp_path, by omega, hu_leaf, hmax,
    fun y hy hne_pred ↦ isLeaf_and_ne_of_mem_neighborSet_penultimate hG.isTree.isAcyclic p hp_path
      (by omega) hmax hy hne_pred,
    ?_, ?_, ?_⟩
  · rw [hp_x, hp_w]; exact hpart2
  · rw [hp_x, hp_w]; exact hpart4
  · rw [hp_x]
    intro z hxz
    by_cases hzw : z = w
    · subst hzw; exact hpart4 u hu_adj
    · exact hu_min_eq ▸ Nat.sInf_le ⟨z, hxz, hzw, rfl⟩

/-- When `3 ≤ p.length` or the root `v` is not a leaf, the non-leaf neighbors of the penultimate
vertex `v_{k-1}` of a longest path from `v` form the singleton `{v_{k-2}}`. -/
theorem nonLeaf_neighborSet_penultimate_eq_singleton {G : SimpleGraph V}
    {v u : V} (hacyc : G.IsAcyclic) (p : G.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hmax : ∀ (z : V) (q : G.Walk v z), q.IsPath → q.length ≤ p.length)
    (hroot_or_len : 3 ≤ p.length ∨ ¬ G.IsLeaf v) :
    {w ∈ G.neighborSet (p.getVert (p.length - 1)) | ¬ G.IsLeaf w} =
      {p.getVert (p.length - 2)} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet]
  refine ⟨fun ⟨hw_adj, hw_nleaf⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact hw_nleaf (isLeaf_and_ne_of_mem_neighborSet_penultimate hacyc p hp hlen hmax hw_adj hne).1
  · rintro rfl
    have hadj : G.Adj (p.getVert (p.length - 1)) (p.getVert (p.length - 2)) := by
      have hstep := p.adj_getVert_succ (i := p.length - 2) (by omega)
      rw [show p.length - 2 + 1 = p.length - 1 by omega] at hstep
      exact hstep.symm
    refine ⟨hadj, fun hleaf ↦ ?_⟩
    rcases hroot_or_len with hlen3 | hnleaf
    · have hstep0 := p.adj_getVert_succ (i := p.length - 3) (by omega)
      have hstep1 := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rw [show p.length - 3 + 1 = p.length - 2 by omega] at hstep0
      rw [show p.length - 1 + 1 = p.length by omega] at hstep1
      have h_eq : p.getVert (p.length - 3) = p.getVert (p.length - 1) :=
        hleaf.eq_of_adj hstep0.symm hadj.symm
      have hinj := hp.getVert_injOn (by simp) (by simp) h_eq
      omega
    · have hp2 : p.length = 2 := by
        by_contra hne2
        have hlen3 : 3 ≤ p.length := by omega
        have hstep0 := p.adj_getVert_succ (i := p.length - 3) (by omega)
        rw [show p.length - 3 + 1 = p.length - 2 by omega] at hstep0
        have h_eq := hleaf.eq_of_adj hstep0.symm hadj.symm
        have hinj := hp.getVert_injOn (by simp) (by simp) h_eq
        omega
      rw [hp2, Nat.sub_self, p.getVert_zero] at hleaf
      exact hnleaf hleaf

/-- Counterexample showing that in `arXiv:2509.04774v1` Lemma `\label{path}` part (3), when the
root `v = 0` of a non-star increasing weighted tree is itself a leaf and the longest path from `v`
has length `2` (3 vertices `0 - 1 - 2`), the predecessor `v_{k-2} = v = 0` is a leaf, so
`N_G(v_{k-1})` has **zero** non-leaf neighbors rather than `{v_{k-2}}`. -/
theorem counterexample_path_part3_leaf_predecessor :
    let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let ω : Sym2 (Fin 3) → ℕ := fun e ↦ if e = s(0, 1) then 2 else 1
    let p : G.Walk 0 2 :=
      SimpleGraph.Walk.cons (by decide : G.Adj 0 1)
        (SimpleGraph.Walk.cons (by decide : G.Adj 1 2) SimpleGraph.Walk.nil)
    IsRootedIncreasingWeightedTree G ω 0 ∧ ¬ IsStarAt G 0 ∧
      p.IsPath ∧ 2 ≤ p.length ∧
      (∀ (z : Fin 3) (q : G.Walk 0 z), q.IsPath → q.length ≤ p.length) ∧
      {w ∈ G.neighborSet (p.getVert (p.length - 1)) | ¬ G.IsLeaf w} = ∅ ∧
      {w ∈ G.neighborSet (p.getVert (p.length - 1)) | ¬ G.IsLeaf w} ≠
        {p.getVert (p.length - 2)} := by
  classical
  dsimp only
  let G : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let ω : Sym2 (Fin 3) → ℕ := fun e ↦ if e = s(0, 1) then 2 else 1
  let p : G.Walk 0 2 :=
    SimpleGraph.Walk.cons (by decide : G.Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : G.Adj 1 2) SimpleGraph.Walk.nil)
  have hG_conn : G.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hG_acyc : G.IsAcyclic := by
    intro v c hc
    have hge3 : 3 ≤ c.length := hc.three_le_length
    have hle3 : c.length ≤ 3 := by
      have hlen_tail : c.support.tail.length ≤ Fintype.card (Fin 3) :=
        hc.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, List.length_tail, Fintype.card_fin] at hlen_tail
      omega
    have hlen3 : c.length = 3 := by omega
    let a := c.getVert 0
    let b := c.getVert 1
    let d := c.getVert 2
    have ha_eq : a = v := c.getVert_zero
    have hadj_ab : G.Adj a b := c.adj_getVert_succ (i := 0) (by omega)
    have hadj_bd : G.Adj b d := c.adj_getVert_succ (i := 1) (by omega)
    have hadj_da : G.Adj d a := by
      have h23 := c.adj_getVert_succ (i := 2) (by omega)
      have h3v : c.getVert 3 = v := by
        have hlen' : (3 : ℕ) = c.length := hlen3.symm
        calc
          c.getVert 3 = c.getVert c.length := congr_arg c.getVert hlen'
          _ = v := c.getVert_length
      have hda_v : G.Adj d v := h3v ▸ h23
      exact ha_eq ▸ hda_v
    have hadj_abc : ¬ (G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) := by
      have h0 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have h1 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      have h2 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        rcases h2 with h2 | h2 | h2 <;> simp [G, SimpleGraph.pathGraph_adj, h0, h1, h2]
    exact hadj_abc ⟨hadj_ab, hadj_bd, hadj_da⟩
  have hG_tree : G.IsTree := ⟨hG_conn, hG_acyc⟩
  have hG_pos : IsPosEdgeWeight G ω := by
    rw [isPosEdgeWeight_iff]
    intro x y _
    dsimp [ω]
    split_ifs <;> omega
  have h0_leaf : G.IsLeaf 0 := by
    refine ⟨1, by decide, fun z hz ↦ ?_⟩
    fin_cases z <;> simp_all [G, SimpleGraph.pathGraph_adj]
  have h2_leaf : G.IsLeaf 2 := by
    refine ⟨1, by decide, fun z hz ↦ ?_⟩
    fin_cases z <;> simp_all [G, SimpleGraph.pathGraph_adj]
  have h1_nleaf : ¬ G.IsLeaf 1 := by
    rintro ⟨z, _, hz⟩
    have h01 := hz 0 (by decide)
    have h21 := hz 2 (by decide)
    have h02 : (0 : Fin 3) = 2 := h01.trans h21.symm
    exact absurd h02 (by decide)
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p]
  have hG_inc : IsRootedIncreasingWeightedTree G ω 0 := by
    refine isRootedIncreasingWeightedTree_iff.mpr ⟨hG_tree, hG_pos, fun u hu q hq ↦ ?_⟩
    fin_cases u
    · have hnil : q.Nil := SimpleGraph.Walk.isPath_iff_nil.mp hq
      cases hnil
      exact isIncreasingWalk_nil ω 0
    · exact absurd hu h1_nleaf
    · have hq_eq : q = p.reverse := Subtype.mk.inj <|
        hG_tree.isAcyclic.subsingleton_path 2 0 |>.elim ⟨q, hq⟩ ⟨p.reverse, hp_path.reverse⟩
      rw [hq_eq, isIncreasingWalk_iff_getVert]
      intro i hi
      have hi0 : i = 0 := by simp [p] at hi; omega
      subst hi0
      simp [p, ω]
  have hnot_star : ¬ IsStarAt G 0 := by
    intro hstar
    have h12 := hstar (by decide : G.Adj 1 2)
    rcases h12 with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  have hmax : ∀ (z : Fin 3) (q : G.Walk 0 z), q.IsPath → q.length ≤ p.length := by
    intro z q hq
    have hlt : q.length < Fintype.card (Fin 3) := hq.length_lt
    simp only [Fintype.card_fin] at hlt
    simp only [p, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    omega
  have hemp : {w ∈ G.neighborSet (p.getVert (p.length - 1)) | ¬ G.IsLeaf w} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    have hpen1 : p.getVert (p.length - 1) = 1 := rfl
    rw [hpen1]
    intro hw
    fin_cases w
    · exact h0_leaf
    · exact (hw.ne rfl).elim
    · exact h2_leaf
  refine ⟨hG_inc, hnot_star, hp_path, by simp, hmax, hemp, ?_⟩
  rw [hemp]
  exact Set.empty_ne_singleton _

end Section1Lemmas

end Papers.arxiv_2509_04774

end
