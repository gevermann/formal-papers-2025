module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic

import Mathlib.Tactic.Linarith

/-!
# Walk and Pendant-Neighbor Structure in Cycle-Saturated Graphs

Formalizes under standard Lean axioms the walk and low-degree forcing helpers on cycle-free and
`C_k`-saturated simple graphs together with degree lower bounds in closed neighborhoods of
pendant neighbors (`5 ≤ k`).

## Main declarations

* `Papers.arxiv_2506_09767.three_le_degree_of_adj_degree_eq_one`,
  `Papers.arxiv_2506_09767.degree_ge_of_degree_eq_one_pair`: degree lower bounds in closed
  neighborhoods of pendant neighbors in `C_k`-saturated graphs (`5 ≤ k`).

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.1: `three_le_degree_of_adj_degree_eq_one`,
  `degree_ge_of_degree_eq_one_pair`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

/-! ### 1. Walk and Degree Helpers on Cycle-Free and Cycle-Saturated Graphs -/

lemma mem_support_of_mem_tail_support {V : Type*} {G : SimpleGraph V} {u v z : V}
    {q : G.Walk u v} (hqnil : ¬q.Nil) (hz : z ∈ q.tail.support) : z ∈ q.support := by
  rw [q.support_tail_of_not_nil hqnil] at hz
  exact List.mem_of_mem_tail hz

lemma not_adj_of_isPath_length_eq_sub_one {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hfree : (cycleGraph k).Free G) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hlen : p.length = k - 1) : ¬G.Adj u v := by
  intro hadj
  have hnot : s(v, u) ∉ p.edges := by
    intro hmem
    have hsym : s(u, v) ∈ p.edges := by simpa [Sym2.eq_swap] using hmem
    obtain ⟨heq, _⟩ := hp.mk_start_mem_edges_iff.mp hsym
    have h1 : p.getVert 1 = v := heq.symm
    have h2 : 1 = p.length := (hp.getVert_eq_end_iff (by omega)).mp h1
    omega
  have hcyc : (Walk.cons hadj.symm p).IsCycle := (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp, hnot⟩
  exact hfree ((cycleGraph_isContained_iff (by omega : 2 < k)).mpr
    ⟨v, Walk.cons hadj.symm p, hcyc, by rw [Walk.length_cons, hlen]; omega⟩)

lemma adj_iff_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hx : G.degree x = 1) (hxy : G.Adj x y) :
    ∀ z : V, G.Adj x z ↔ z = y := by
  classical
  have hcard : (G.neighborFinset x).card = 1 := by rw [card_neighborFinset_eq_degree, hx]
  obtain ⟨u, hu⟩ := card_eq_one.mp hcard
  have hyu : y = u := mem_singleton.mp (hu ▸ (mem_neighborFinset G x y).mpr hxy)
  subst u
  intro z
  rw [← mem_neighborFinset, hu, mem_singleton]

lemma adj_iff_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z a b : V} (hz : G.degree z = 2)
    (ha : G.Adj z a) (hb : G.Adj z b) (hab : a ≠ b) :
    ∀ w : V, G.Adj z w ↔ w = a ∨ w = b := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset z := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact (mem_neighborFinset G z w).mpr ha
    · rw [mem_singleton.mp hw']
      exact (mem_neighborFinset G z b).mpr hb
  have heq : ({a, b} : Finset V) = G.neighborFinset z :=
    eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hz, card_pair hab])
  intro w
  rw [← mem_neighborFinset, ← heq, mem_insert, mem_singleton]

lemma exists_other_neighbor_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z a : V} (hz : G.degree z = 2) (ha : G.Adj z a) :
    ∃ b : V, b ≠ a ∧ G.Adj z b ∧ ∀ w : V, G.Adj z w ↔ w = a ∨ w = b := by
  classical
  have ha_mem : a ∈ G.neighborFinset z := (mem_neighborFinset G z a).mpr ha
  have hcard : (G.neighborFinset z \ {a}).card = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha_mem), card_neighborFinset_eq_degree, hz,
      card_singleton]
  obtain ⟨b, hb⟩ := card_eq_one.mp hcard
  have hb_mem : b ∈ G.neighborFinset z \ {a} := hb ▸ mem_singleton_self b
  rw [mem_sdiff, mem_neighborFinset, mem_singleton] at hb_mem
  exact ⟨b, hb_mem.2, hb_mem.1, adj_iff_of_degree_eq_two hz ha hb_mem.1 (Ne.symm hb_mem.2)⟩

private lemma internal_neighbors_of_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b z : V} {P : G.Walk a b} (hP : P.IsPath) (hz : z ∈ P.support) (hza : z ≠ a)
    (hzb : z ≠ b) :
    ∃ u v : V, u ≠ v ∧ u ∈ P.support ∧ v ∈ P.support ∧ u ≠ b ∧ v ≠ a ∧
      G.Adj z u ∧ G.Adj z v ∧
      (u = a → (P.takeUntil z hz).length = 1) ∧
      (v = b → (P.dropUntil z hz).length = 1) := by
  let A : G.Walk a z := P.takeUntil z hz
  let B : G.Walk z b := P.dropUntil z hz
  have hAB : A.append B = P := P.take_spec hz
  have hAP : A.IsPath := (hAB ▸ hP).of_append_left
  have hBP : B.IsPath := (hAB ▸ hP).of_append_right
  have hdisj : A.support.Disjoint B.support.tail :=
    ((Walk.isPath_append A B).mp (hAB ▸ hP)).2.2
  have hAnil : ¬A.Nil := fun h ↦ hza h.eq.symm
  have hBnil : ¬B.Nil := fun h ↦ hzb h.eq
  let u := A.penultimate
  let v := B.snd
  have huA : u ∈ A.support := A.getVert_mem_support (A.length - 1)
  have hvB_tail : v ∈ B.support.tail := B.getVert_mem_tail_support hBnil one_ne_zero
  have hbB_tail : b ∈ B.support.tail := B.end_mem_tail_support hBnil
  have haA : a ∈ A.support := A.start_mem_support
  have huv : u ≠ v := by intro heq; rw [heq] at huA; exact hdisj huA hvB_tail
  have hub : u ≠ b := by intro heq; rw [heq] at huA; exact hdisj huA hbB_tail
  have hva : v ≠ a := by intro heq; rw [heq] at hvB_tail; exact hdisj haA hvB_tail
  have huP : u ∈ P.support := P.support_takeUntil_subset_support hz huA
  have hvP : v ∈ P.support := P.support_dropUntil_subset_support hz (List.mem_of_mem_tail hvB_tail)
  refine ⟨u, v, huv, huP, hvP, hub, hva, (A.adj_penultimate hAnil).symm, B.adj_snd hBnil,
    fun hua ↦ ?_, fun hvb ↦ ?_⟩
  · have hdl : (A.dropLast.copy rfl hua).IsPath := (Walk.isPath_copy _ _ _).mpr hAP.dropLast
    have h0 : A.dropLast.length = 0 := by
      have hnil := Walk.isPath_iff_nil.mp hdl
      rw [Walk.nil_copy] at hnil
      exact hnil.length_eq_zero
    have := A.length_dropLast_add_one hAnil
    change A.length = 1
    omega
  · have htl : (B.tail.copy hvb rfl).IsPath := (Walk.isPath_copy _ _ _).mpr hBP.tail
    have h0 : B.tail.length = 0 := by
      have hnil := Walk.isPath_iff_nil.mp htl
      rw [Walk.nil_copy] at hnil
      exact hnil.length_eq_zero
    have := B.length_tail_add_one hBnil
    change B.length = 1
    omega

lemma length_eq_two_of_mem_support_subset_pair {V : Type*}
    {G : SimpleGraph V} {a b z : V} {P : G.Walk a b} (hP : P.IsPath) (hz : z ∈ P.support)
    (hza : z ≠ a) (hzb : z ≠ b)
    (hsub : ∀ w ∈ P.support, G.Adj z w → w = a ∨ w = b) : P.length = 2 := by
  classical
  obtain ⟨u, v, _, huP, hvP, hub, hva, hzu, hzv, hAlen, hBlen⟩ :=
    internal_neighbors_of_isPath hP hz hza hzb
  have hua : u = a := (hsub u huP hzu).resolve_right hub
  have hvb : v = b := (hsub v hvP hzv).resolve_left hva
  have hAB : (P.takeUntil z hz).append (P.dropUntil z hz) = P := P.take_spec hz
  have hlen := congrArg Walk.length hAB
  rw [Walk.length_append, hAlen hua, hBlen hvb] at hlen
  exact hlen.symm

private lemma eq_endpoints_of_degree_eq_one_mem_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b x : V} {P : G.Walk a b} (hP : P.IsPath)
    (hx : x ∈ P.support) (hdeg : G.degree x = 1) : x = a ∨ x = b := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨u, v, huv, _, _, _, _, hxu, hxv, _, _⟩ :=
    internal_neighbors_of_isPath hP hx hne.1 hne.2
  have h1 := (adj_iff_of_degree_eq_one hdeg hxu v).mp hxv
  exact huv h1.symm

lemma internal_deg_two_mem_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b z : V} {P : G.Walk a b} (hP : P.IsPath)
    (hz : z ∈ P.support) (hza : z ≠ a) (hzb : z ≠ b) (hdeg : G.degree z = 2) :
    (∀ w : V, G.Adj z w → w ∈ P.support) ∧ (G.Adj a z → z = P.snd) := by
  classical
  obtain ⟨u, v, huv, huP, hvP, _, hva, hzu, hzv, hAlen, _⟩ :=
    internal_neighbors_of_isPath hP hz hza hzb
  have hiff := adj_iff_of_degree_eq_two hdeg hzu hzv huv
  refine ⟨fun w hw ↦ ?_, fun haz ↦ ?_⟩
  · rcases (hiff w).mp hw with rfl | rfl
    · exact huP
    · exact hvP
  · rcases (hiff a).mp haz.symm with hau | hav
    · have hl1 : (P.takeUntil z hz).length = 1 := hAlen hau.symm
      have hg := P.getVert_length_takeUntil hz
      rw [hl1] at hg
      exact hg.symm
    · exact False.elim (hva hav.symm)

lemma deg_two_chain_forced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ uᵣ x t : V} (q : G.Walk u₀ uᵣ) (hq : q.IsPath)
    (hxq : x ∉ q.support) (hxu₀ : G.Adj x u₀)
    (hdeg : ∀ z ∈ q.support, z ≠ uᵣ → G.degree z = 2)
    (P₁ : G.Walk u₀ t) (hP₁ : P₁.IsPath) (hxP₁ : x ∉ P₁.support)
    (ht : ∀ z ∈ q.support, z ≠ uᵣ → t ≠ z) :
    ∃ R : G.Walk uᵣ t, P₁ = q.append R := by
  classical
  induction q generalizing x with
  | nil => exact ⟨P₁, rfl⟩
  | @cons a b c h01 q' ih =>
    have hq_pair := (Walk.cons_isPath_iff h01 q').mp hq
    have hac : a ≠ c := fun heq ↦ hq_pair.2 (heq ▸ q'.end_mem_support)
    have hdega : G.degree a = 2 := hdeg a (Walk.start_mem_support _) hac
    have hta : t ≠ a := ht a (Walk.start_mem_support _) hac
    cases P₁ with
    | nil => exact False.elim (hta rfl)
    | @cons _ y _ hadj P₂ =>
      have hP₁_pair := (Walk.cons_isPath_iff hadj P₂).mp hP₁
      have hxb : x ≠ b := fun heq ↦ hxq (List.mem_cons_of_mem a (heq ▸ q'.start_mem_support))
      have hy_cases :=
        (adj_iff_of_degree_eq_two hdega hxu₀.symm h01 hxb y).mp hadj
      have hyx : y ≠ x := fun heq ↦ hxP₁ (List.mem_cons_of_mem a (heq ▸ P₂.start_mem_support))
      have hyb : y = b := hy_cases.resolve_left hyx
      subst y
      obtain ⟨R, hR⟩ := ih hq_pair.1 hq_pair.2 h01
        (fun z hz hzc ↦ hdeg z (List.mem_cons_of_mem a hz) hzc)
        P₂ hP₁_pair.1 hP₁_pair.2
        (fun z hz hzc ↦ ht z (List.mem_cons_of_mem a hz) hzc)
      exact ⟨R, by simp [hR]⟩

lemma deg_two_path_first_step_forced {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b t : V} (q : G.Walk a b) (hq : q.IsPath)
    (hqnil : ¬q.Nil) (hdeg : ∀ z ∈ q.support, z ≠ b → G.degree z = 2)
    (Q : G.Walk a t) (hQ : Q.IsPath) (hQnil : ¬Q.Nil) (hsnd : Q.snd = q.snd)
    (ht : ∀ z ∈ q.support, z ≠ b → t ≠ z) :
    ∃ R : G.Walk b t, Q = q.append R := by
  classical
  have hq_eq := (q.cons_tail_eq hqnil).symm
  have hQ_eq := (Q.cons_tail_eq hQnil).symm
  have hq_pair := (Walk.cons_isPath_iff (q.adj_snd hqnil) q.tail).mp (hq_eq ▸ hq)
  have hQ_pair := (Walk.cons_isPath_iff (Q.adj_snd hQnil) Q.tail).mp (hQ_eq ▸ hQ)
  let Q₁ : G.Walk q.snd t := Q.tail.copy hsnd rfl
  have hQ₁ : Q₁.IsPath := (Walk.isPath_copy _ _ _).mpr hQ_pair.1
  have haQ₁ : a ∉ Q₁.support := by simpa [Q₁] using hQ_pair.2
  obtain ⟨R, hR⟩ := deg_two_chain_forced q.tail hq_pair.1 hq_pair.2 (q.adj_snd hqnil)
    (fun z hz hzb ↦ hdeg z (mem_support_of_mem_tail_support hqnil hz) hzb)
    Q₁ hQ₁ haQ₁
    (fun z hz hzb ↦ ht z (mem_support_of_mem_tail_support hqnil hz) hzb)
  refine ⟨R, ?_⟩
  apply Walk.ext_support
  have hsuppQ : Q.support = a :: Q₁.support := by
    conv_lhs => rw [hQ_eq, Walk.support_cons]
    simp [Q₁]
  have hsuppq : (q.append R).support = a :: (q.tail.append R).support := by
    conv_lhs => rw [hq_eq, Walk.cons_append, Walk.support_cons]
  rw [hsuppQ, hsuppq, hR]

/-! ### 2. Pendant Neighbors in Cycle-Saturated Graphs -/

/-- In a finite `C_k`-saturated graph (`5 ≤ k`) on at least `3` vertices, if `x` has degree `1`
and neighbor `y`, then every vertex `v ≠ x` in the closed neighborhood `N_G[y]` has degree at
least `3`. -/
theorem three_le_degree_of_adj_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hV : 3 ≤ Fintype.card V) (hG : IsSaturated (cycleGraph k) G)
    {x y v : V} (hx : G.degree x = 1) (hxy : G.Adj x y)
    (hv : v = y ∨ G.Adj y v) (hvx : v ≠ x) :
    3 ≤ G.degree v := by
  classical
  have : Nonempty V := ⟨x⟩
  have hconn : G.Connected := hG.connected_of_cycleGraph (by omega)
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ k)).mp hG
  have hx_iff := adj_iff_of_degree_eq_one hx hxy
  have hdeg_pos : ∀ z : V, 1 ≤ G.degree z := fun z ↦ by
    obtain ⟨z', hz'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) z
    obtain ⟨p, _, _⟩ := (hconn z z').exists_path_of_dist
    have hpnil : ¬p.Nil := fun h ↦ hz' h.eq.symm
    have hadj : G.Adj z p.snd := p.adj_snd hpnil
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨p.snd, (mem_neighborFinset G z p.snd).mpr hadj⟩
  by_contra hlt
  have hdeg_le : G.degree v = 1 ∨ G.degree v = 2 := by
    have := hdeg_pos v
    omega
  rcases hv with rfl | hy_adj
  · rcases hdeg_le with hy1 | hy2
    · have hy_iff := adj_iff_of_degree_eq_one hy1 hxy.symm
      have hcard_sdiff : (Finset.univ \ ({x, v} : Finset V)).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
        have hle2 : ({x, v} : Finset V).card ≤ 2 := card_le_two
        omega
      obtain ⟨z, hz⟩ := hcard_sdiff
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hz
      obtain ⟨P, hP, _⟩ := (hconn x z).exists_path_of_dist
      cases P with
      | nil => exact hz.2.1 rfl
      | @cons _ u _ hadj₁ P₁ =>
        have huv : u = v := (hx_iff u).mp hadj₁
        subst u
        have hP₁_pair := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
        cases P₁ with
        | nil => exact hz.2.2 rfl
        | @cons _ w _ hadj₂ P₂ =>
          have hwx : w = x := (hy_iff w).mp hadj₂
          exact hP₁_pair.2 (hwx ▸ List.mem_cons_of_mem _ P₂.start_mem_support)
    · obtain ⟨w, hwx, hvw, hv_iff⟩ := exists_other_neighbor_of_degree_eq_two hy2 hxy.symm
      have hxw : x ≠ w := hwx.symm
      have hnadj_xw : ¬G.Adj x w := fun h ↦ hvw.ne ((hx_iff w).mp h).symm
      obtain ⟨P, hP, hPlen⟩ := hsat.2 hxw hnadj_xw
      cases P with
      | nil => exact hxw rfl
      | @cons _ u _ hadj₁ P₁ =>
        have huv : u = v := (hx_iff u).mp hadj₁
        subst u
        have hP₁_pair := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
        cases P₁ with
        | nil => simp at hPlen; omega
        | @cons _ w' _ hadj₂ P₂ =>
          have hw'x : w' ≠ x := fun heq ↦
            hP₁_pair.2 (List.mem_cons_of_mem _ (heq ▸ P₂.start_mem_support))
          have hw'w : w' = w := ((hv_iff w').mp hadj₂).resolve_left hw'x
          subst w'
          have hP₂ : P₂.IsPath := hP₁_pair.1.of_cons
          have hnil₂ : P₂.Nil := Walk.isPath_iff_nil.mp hP₂
          rw [Walk.length_cons, Walk.length_cons, hnil₂.length_eq_zero] at hPlen
          omega
  · have hvy_ne : v ≠ y := hy_adj.ne.symm
    have hnadj_xv : ¬G.Adj x v := fun h ↦ hvy_ne ((hx_iff v).mp h)
    rcases hdeg_le with hv1 | hv2
    · have hv_iff := adj_iff_of_degree_eq_one hv1 hy_adj.symm
      obtain ⟨P, hP, hPlen⟩ := hsat.2 hvx.symm hnadj_xv
      cases P with
      | nil => exact hvx rfl
      | @cons _ u _ hadj₁ P₁ =>
        have huy : u = y := (hx_iff u).mp hadj₁
        subst u
        have hP₁ : P₁.IsPath := hP.of_cons
        have hP₁rev : P₁.reverse.IsPath := hP₁.reverse
        have hP₁len : P₁.reverse.length = k - 2 := by
          rw [Walk.length_reverse]
          rw [Walk.length_cons] at hPlen
          omega
        cases hrev : P₁.reverse with
        | nil => rw [hrev] at hP₁len; simp at hP₁len; omega
        | @cons _ z _ hadj₂ P₂ =>
          rw [hrev] at hP₁rev hP₁len
          have hzy : z = y := (hv_iff z).mp hadj₂
          subst z
          have hnil₂ : P₂.Nil := Walk.isPath_iff_nil.mp hP₁rev.of_cons
          rw [Walk.length_cons, hnil₂.length_eq_zero] at hP₁len
          omega
    · obtain ⟨w, hwy, hvw, hv_iff⟩ := exists_other_neighbor_of_degree_eq_two hv2 hy_adj.symm
      have hwx : w ≠ x := fun heq ↦ hvy_ne ((hx_iff v).mp (heq ▸ hvw).symm)
      have hnadj_xw : ¬G.Adj x w := fun h ↦ hwy ((hx_iff w).mp h)
      obtain ⟨P, hP, hPlen⟩ := hsat.2 hwx.symm hnadj_xw
      cases P with
      | nil => exact hwx rfl
      | @cons _ u _ hadj₁ P₁ =>
        have huy : u = y := (hx_iff u).mp hadj₁
        subst u
        have hP₁_pair := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
        have hP₁len : P₁.length = k - 2 := by rw [Walk.length_cons] at hPlen; omega
        have hv_not_P₁ : v ∉ P₁.support := by
          intro hv_mem
          have hlen2 := length_eq_two_of_mem_support_subset_pair hP₁_pair.1 hv_mem
            hvy_ne hvw.ne (fun z _ hzv ↦ (hv_iff z).mp hzv)
          omega
        have hP' : (Walk.cons hy_adj.symm P₁).IsPath := hP₁_pair.1.cons hv_not_P₁
        exact not_adj_of_isPath_length_eq_sub_one (by omega : 3 ≤ k) hsat.1
          (Walk.cons hy_adj.symm P₁) hP' (by rw [Walk.length_cons, hP₁len]; omega) hvw

/-- In a finite `C_k`-saturated graph (`5 ≤ k`) on at least `3` vertices, if `x` and `x'` are
distinct vertices of degree `1` with unique neighbors `y` and `y'`, then:
1. Every vertex `v ≠ x` in `N_G[y]` has degree at least `3`, and `y ≠ y'`;
2. If `y` and `y'` are adjacent, then `4 ≤ G.degree y`. -/
theorem degree_ge_of_degree_eq_one_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hV : 3 ≤ Fintype.card V) (hG : IsSaturated (cycleGraph k) G)
    {x x' y y' : V} (hxx' : x ≠ x') (hx : G.degree x = 1) (hx' : G.degree x' = 1)
    (hy : G.neighborFinset x = {y}) (hy' : G.neighborFinset x' = {y'}) :
    ((∀ v, (v = y ∨ G.Adj y v) → v ≠ x → 3 ≤ G.degree v) ∧ y ≠ y') ∧
      (G.Adj y y' → 4 ≤ G.degree y) := by
  classical
  have hxy : G.Adj x y := (mem_neighborFinset G x y).mp (hy ▸ mem_singleton_self y)
  have hx'y' : G.Adj x' y' := (mem_neighborFinset G x' y').mp (hy' ▸ mem_singleton_self y')
  have hpart1 : ∀ v, (v = y ∨ G.Adj y v) → v ≠ x → 3 ≤ G.degree v :=
    fun v hv hvx ↦ three_le_degree_of_adj_degree_eq_one hk hV hG hx hxy hv hvx
  have hyy'_ne : y ≠ y' := by
    rintro rfl
    have hge3 := hpart1 x' (Or.inr hx'y'.symm) hxx'.symm
    omega
  refine ⟨⟨hpart1, hyy'_ne⟩, fun hyy' ↦ ?_⟩
  have hy_ge3 : 3 ≤ G.degree y := hpart1 y (Or.inl rfl) hxy.ne.symm
  have hy'_ge3 : 3 ≤ G.degree y' :=
    three_le_degree_of_adj_degree_eq_one hk hV hG hx' hx'y' (Or.inl rfl) hx'y'.ne.symm
  by_contra hlt4
  have hy3 : G.degree y = 3 := by omega
  have hxy'_ne : x ≠ y' := fun heq ↦ by subst x; omega
  have hsub2 : ({x, y'} : Finset V) ⊆ G.neighborFinset y := by
    intro z hz
    rcases mem_insert.mp hz with hzx | hz'
    · subst z; exact (mem_neighborFinset G y x).mpr hxy.symm
    · rw [mem_singleton.mp hz']
      exact (mem_neighborFinset G y y').mpr hyy'
  have hcard1 : (G.neighborFinset y \ ({x, y'} : Finset V)).card = 1 := by
    rw [card_sdiff_of_subset hsub2, card_neighborFinset_eq_degree, hy3, card_pair hxy'_ne]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard1
  have hw_mem : w ∈ G.neighborFinset y \ ({x, y'} : Finset V) := hw_eq ▸ mem_singleton_self w
  rw [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or] at hw_mem
  obtain ⟨hyw, hwx, hwy'⟩ := hw_mem
  have hy_iff : ∀ z : V, G.Adj y z ↔ z = x ∨ z = y' ∨ z = w := by
    intro z
    rw [← mem_neighborFinset]
    constructor
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy' : z = y'
        · exact Or.inr (Or.inl hzy')
        · have hz_sd : z ∈ G.neighborFinset y \ ({x, y'} : Finset V) := by
            rw [mem_sdiff, mem_insert, mem_singleton, not_or]
            exact ⟨hz, hzx, hzy'⟩
          rw [hw_eq, mem_singleton] at hz_sd
          exact Or.inr (Or.inr hz_sd)
    · rintro (hz | hz | hz) <;> subst z
      · exact (mem_neighborFinset G y x).mpr hxy.symm
      · exact (mem_neighborFinset G y y').mpr hyy'
      · exact (mem_neighborFinset G y w).mpr hyw
  have hx'w_ne : x' ≠ w := fun heq ↦ hyy'_ne (by
    have : y ∈ G.neighborFinset x' := (mem_neighborFinset G x' y).mpr (heq ▸ hyw).symm
    simpa [hy'] using this)
  have hx'_iff := adj_iff_of_degree_eq_one hx' hx'y'
  have hnadj_x'w : ¬G.Adj x' w := fun h ↦ hwy' ((hx'_iff w).mp h)
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ k)).mp hG
  obtain ⟨P, hP, hPlen⟩ := hsat.2 hx'w_ne hnadj_x'w
  cases P with
  | nil => exact hx'w_ne rfl
  | @cons _ u _ hadj₁ P₁ =>
    have huy' : u = y' := (hx'_iff u).mp hadj₁
    subst u
    have hP₁_pair := (Walk.cons_isPath_iff hadj₁ P₁).mp hP
    have hP₁len : P₁.length = k - 2 := by rw [Walk.length_cons] at hPlen; omega
    have hx_not_P₁ : x ∉ P₁.support := by
      intro hx_mem
      rcases eq_endpoints_of_degree_eq_one_mem_support hP₁_pair.1 hx_mem hx with h | h
      · exact hxy'_ne h
      · exact hwx h.symm
    have hy_not_P₁ : y ∉ P₁.support := by
      intro hy_mem
      have hlen2 := length_eq_two_of_mem_support_subset_pair hP₁_pair.1 hy_mem
        hyy'_ne hyw.ne (fun z hzP₁ hzy ↦ by
          rcases (hy_iff z).mp hzy with rfl | hrest
          · exact False.elim (hx_not_P₁ hzP₁)
          · exact hrest)
      omega
    have hP' : (Walk.cons hyy' P₁).IsPath := hP₁_pair.1.cons hy_not_P₁
    exact not_adj_of_isPath_length_eq_sub_one (by omega : 3 ≤ k) hsat.1
      (Walk.cons hyy' P₁) hP' (by rw [Walk.length_cons, hP₁len]; omega) hyw

end Papers.arxiv_2506_09767
