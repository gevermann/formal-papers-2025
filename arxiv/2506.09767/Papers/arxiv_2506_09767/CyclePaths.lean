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
import Papers.arxiv_2506_09767.CycleNeighbors

/-!
# Degree-Two Paths in Cycle-Saturated Graphs

Formalizes under standard Lean axioms the structural exclusions on degree-two paths in
`C_k`-saturated simple graphs: absence of common endpoint neighbors outside a degree-two path,
strict length upper bound `< k - 1`, existence of short connecting paths from common endpoint
neighbors of two vertex-disjoint degree-two paths, and disjoint endpoint neighborhoods for pairs
of degree-two `(k - 4)`-paths.

## Main declarations

* `Papers.arxiv_2506_09767.not_common_neighbor_outside_of_deg_two_path`: endpoints of a
  degree-two path of length at least `2` have no common neighbor outside the path (`5 ≤ k`).
* `Papers.arxiv_2506_09767.length_lt_of_deg_two_path`,
  `Papers.arxiv_2506_09767.exists_path_of_disjoint_deg_two_paths`: length bound `< k - 1` on
  degree-two paths and existence of a short connecting path from a common neighbor of two
  vertex-disjoint degree-two paths (`5 ≤ k`).
* `Papers.arxiv_2506_09767.not_common_neighbor_of_disjoint_deg_two_paths`: two vertex-disjoint
  degree-two paths of length `k - 4` have no common endpoint neighbor (`7 ≤ k`).

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.1: `not_common_neighbor_outside_of_deg_two_path`.
* Section 4.1: `length_lt_of_deg_two_path`,
  `exists_path_of_disjoint_deg_two_paths`.
* Section 4.1: `not_common_neighbor_of_disjoint_deg_two_paths`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

private lemma simple_paths_dichotomy_of_common_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₀ uₗ w : V} (p : G.Walk u₀ uₗ) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) (hdeg : ∀ z ∈ p.support, G.degree z = 2)
    (hw : w ∉ p.support) (hu₀w : G.Adj u₀ w) (huₗw : G.Adj uₗ w) :
    ¬G.Adj u₀ uₗ ∧ ∀ Q : G.Walk u₀ uₗ, Q.IsPath →
      (Q.snd = p.snd ∧ Q.length = p.length) ∨ (Q.snd = w ∧ Q.length = 2) := by
  classical
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hu₀_ne_uₗ : u₀ ≠ uₗ := fun heq ↦ hpnil (hp.nil_iff_eq.mpr heq)
  have hsnd_mem : p.snd ∈ p.support := p.getVert_mem_support 1
  have hsnd_ne_w : p.snd ≠ w := fun heq ↦ hw (heq ▸ hsnd_mem)
  have hu₀_iff := adj_iff_of_degree_eq_two (hdeg u₀ p.start_mem_support)
    (p.adj_snd hpnil) hu₀w hsnd_ne_w
  have hnadj : ¬G.Adj u₀ uₗ := by
    intro hadj
    rcases (hu₀_iff uₗ).mp hadj with heq | heq
    · have h1 : p.getVert 1 = uₗ := heq.symm
      have h2 := (hp.getVert_eq_end_iff (by omega)).mp h1
      omega
    · exact hw (heq ▸ p.end_mem_support)
  have hpen_mem : p.penultimate ∈ p.support := p.getVert_mem_support (p.length - 1)
  have hpen_ne_w : p.penultimate ≠ w := fun heq ↦ hw (heq ▸ hpen_mem)
  have huₗ_iff := adj_iff_of_degree_eq_two (hdeg uₗ p.end_mem_support)
    (p.adj_penultimate hpnil).symm huₗw hpen_ne_w
  refine ⟨hnadj, fun Q hQ ↦ ?_⟩
  have hQnil : ¬Q.Nil := fun h ↦ hu₀_ne_uₗ h.eq
  rcases (hu₀_iff Q.snd).mp (Q.adj_snd hQnil) with hsnd_p | hsnd_w
  · obtain ⟨R, hR⟩ := deg_two_path_first_step_forced p hp hpnil
      (fun z hz _ ↦ hdeg z hz) Q hQ hQnil hsnd_p (fun _ _ hne ↦ hne.symm)
    have hRnil : R.Nil := Walk.isPath_iff_nil.mp ((hR ▸ hQ).of_append_right)
    exact Or.inl ⟨hsnd_p, by rw [hR, Walk.length_append, hRnil.length_eq_zero, add_zero]⟩
  · refine Or.inr ⟨hsnd_w, ?_⟩
    have hQrev_nil : ¬Q.reverse.Nil := by simpa using hQnil
    have hprev_nil : ¬p.reverse.Nil := by simpa using hpnil
    have hQpen_adj : G.Adj uₗ Q.penultimate := (Q.adj_penultimate hQnil).symm
    rcases (huₗ_iff Q.penultimate).mp hQpen_adj with hpen_p | hpen_w
    · exfalso
      have hsnd_rev : Q.reverse.snd = p.reverse.snd := by simpa using hpen_p
      obtain ⟨R, hR⟩ := deg_two_path_first_step_forced p.reverse hp.reverse hprev_nil
        (fun z hz _ ↦ hdeg z (by simpa using hz)) Q.reverse hQ.reverse hQrev_nil hsnd_rev
        (fun _ _ hne ↦ hne.symm)
      have hRnil : R.Nil := Walk.isPath_iff_nil.mp ((hR ▸ hQ.reverse).of_append_right)
      rw [hRnil.eq_copy_nil, Walk.copy_rfl_rfl, Walk.append_nil] at hR
      have hQp : Q = p := Walk.reverse_injective hR
      exact hsnd_ne_w (hQp ▸ hsnd_w)
    · have hQlen1 : Q.length ≠ 1 := fun hl1 ↦ hnadj (Q.adj_of_length_eq_one hl1)
      have hdl_snd : Q.dropLast.snd = w := by rw [Q.snd_dropLast_eq_snd hQlen1, hsnd_w]
      have hdl_path : (Q.dropLast.copy rfl hpen_w).IsPath :=
        (Walk.isPath_copy _ _ _).mpr hQ.dropLast
      have hdl_nil : ¬(Q.dropLast.copy rfl hpen_w).Nil := by
        rw [Walk.nil_copy, ← Walk.length_eq_zero_iff, Walk.length_dropLast]
        have : 1 ≤ Q.length := Nat.pos_of_ne_zero (Walk.length_eq_zero_iff.not.mpr hQnil)
        omega
      have htl_path :
          ((Q.dropLast.copy rfl hpen_w).tail.copy (by simpa using hdl_snd) rfl).IsPath :=
        (Walk.isPath_copy _ _ _).mpr hdl_path.tail
      have htl_nil := Walk.isPath_iff_nil.mp htl_path
      rw [Walk.nil_copy] at htl_nil
      have hlen_dl : (Q.dropLast.copy rfl hpen_w).length = 1 := by
        have := (Q.dropLast.copy rfl hpen_w).length_tail_add_one hdl_nil
        rw [htl_nil.length_eq_zero] at this
        omega
      rw [Walk.length_copy] at hlen_dl
      have := Q.length_dropLast_add_one hQnil
      omega

/-- In a finite `C_k`-saturated graph (`5 ≤ k`), the endpoints of a simple path of length at
least `2` whose vertices all have degree `2` have no common neighbor outside the path. -/
theorem not_common_neighbor_outside_of_deg_two_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hG : IsSaturated (cycleGraph k) G) {u₀ uₗ : V} (p : G.Walk u₀ uₗ)
    (hp : p.IsPath) (hlen : 2 ≤ p.length) (hdeg : ∀ z ∈ p.support, G.degree z = 2)
    {w : V} (hw : w ∉ p.support) :
    ¬(G.Adj u₀ w ∧ G.Adj uₗ w) := by
  classical
  rintro ⟨hu₀w, huₗw⟩
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ k)).mp hG
  obtain ⟨hnadj_0l, hdich⟩ :=
    simple_paths_dichotomy_of_common_neighbor p hp hlen hdeg hw hu₀w huₗw
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hu₀_ne_uₗ : u₀ ≠ uₗ := fun heq ↦ hpnil (hp.nil_iff_eq.mpr heq)
  obtain ⟨Q₀, hQ₀, hQ₀len⟩ := hsat.2 hu₀_ne_uₗ hnadj_0l
  have hplen_eq : p.length = k - 1 := by
    rcases hdich Q₀ hQ₀ with ⟨_, hl⟩ | ⟨_, hl⟩ <;> omega
  let u₁ := p.snd
  let p₁ : G.Walk u₁ uₗ := p.tail
  have hp₁ : p₁.IsPath := hp.tail
  have hp₁len : p₁.length = k - 2 := by rw [Walk.length_tail, hplen_eq]; omega
  have hp₁nil : ¬p₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hu₁_ne_uₗ : u₁ ≠ uₗ := fun heq ↦ hp₁nil (hp₁.nil_iff_eq.mpr heq)
  have hu₀_not_p₁ : u₀ ∉ p₁.support := by
    have := (Walk.cons_isPath_iff (p.adj_snd hpnil) p.tail).mp ((p.cons_tail_eq hpnil).symm ▸ hp)
    exact this.2
  have hu₁_iff := adj_iff_of_degree_eq_two (hdeg u₁ (p.getVert_mem_support 1))
    (p.adj_snd hpnil).symm (p₁.adj_snd hp₁nil)
    (fun heq ↦ hu₀_not_p₁ (heq ▸ p₁.getVert_mem_support 1))
  have hnadj_1l : ¬G.Adj u₁ uₗ := by
    intro hadj
    rcases (hu₁_iff uₗ).mp hadj with rfl | heq
    · exact hu₀_ne_uₗ rfl
    · have h1 : p₁.getVert 1 = uₗ := heq.symm
      have h2 := (hp₁.getVert_eq_end_iff (by omega)).mp h1
      omega
  obtain ⟨Q₁, hQ₁, hQ₁len⟩ := hsat.2 hu₁_ne_uₗ hnadj_1l
  have hQ₁nil : ¬Q₁.Nil := fun h ↦ hu₁_ne_uₗ h.eq
  rcases (hu₁_iff Q₁.snd).mp (Q₁.adj_snd hQ₁nil) with hsnd_u₀ | hsnd_p₁
  · have hQ₁_eq := (Q₁.cons_tail_eq hQ₁nil).symm
    let Q₂ : G.Walk u₀ uₗ := Q₁.tail.copy hsnd_u₀ rfl
    have hQ₂ : Q₂.IsPath := (Walk.isPath_copy _ _ _).mpr (hQ₁_eq ▸ hQ₁).of_cons
    have hu₁_not_Q₂ : u₁ ∉ Q₂.support := by
      have := (Walk.cons_isPath_iff (Q₁.adj_snd hQ₁nil) Q₁.tail).mp (hQ₁_eq ▸ hQ₁)
      simpa [Q₂] using this.2
    have hQ₂len : Q₂.length = k - 2 := by
      have := Q₁.length_tail_add_one hQ₁nil
      simp only [Q₂, Walk.length_copy]
      omega
    rcases hdich Q₂ hQ₂ with ⟨hsnd_eq, _⟩ | ⟨_, hl2⟩
    · have hm : Q₂.snd ∈ Q₂.support := Q₂.getVert_mem_support 1
      rw [hsnd_eq] at hm
      exact hu₁_not_Q₂ hm
    · omega
  · obtain ⟨R, hR⟩ := deg_two_path_first_step_forced p₁ hp₁ hp₁nil
      (fun z hz _ ↦ hdeg z (mem_support_of_mem_tail_support hpnil hz))
      Q₁ hQ₁ hQ₁nil hsnd_p₁ (fun _ _ hne ↦ hne.symm)
    have hRnil : R.Nil := Walk.isPath_iff_nil.mp ((hR ▸ hQ₁).of_append_right)
    rw [hR, Walk.length_append, hRnil.length_eq_zero, add_zero, hp₁len] at hQ₁len
    omega

/-- In any finite `C_k`-saturated graph (`5 ≤ k`), every simple path whose vertices all have
degree `2` has length strictly less than `k - 1`. -/
theorem length_lt_of_deg_two_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hG : IsSaturated (cycleGraph k) G) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hdeg : ∀ z ∈ p.support, G.degree z = 2) :
    p.length < k - 1 := by
  classical
  by_contra hge
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ k)).mp hG
  let uₗ := p.getVert (k - 1)
  let q : G.Walk u uₗ := p.take (k - 1)
  have hq : q.IsPath := hp.take (k - 1)
  have hqlen : q.length = k - 1 := by rw [Walk.take_length]; omega
  have hq_sub : ∀ z ∈ q.support, z ∈ p.support := fun z hz ↦
    (p.isSubwalk_take (k - 1)).support_subset hz
  have hqdeg : ∀ z ∈ q.support, G.degree z = 2 := fun z hz ↦ hdeg z (hq_sub z hz)
  have hnadj_ul : ¬G.Adj u uₗ :=
    not_adj_of_isPath_length_eq_sub_one (by omega : 3 ≤ k) hsat.1 q hq hqlen
  have hqnil : ¬q.Nil := fun h ↦ by have := h.length_eq_zero; omega
  let u₁ := q.snd
  obtain ⟨a, ha_ne_u₁, hua, hu_iff⟩ :=
    exists_other_neighbor_of_degree_eq_two (hqdeg u q.start_mem_support) (q.adj_snd hqnil)
  have ha_not_q : a ∉ q.support := by
    intro ha_mem
    have ha_ne_u : a ≠ u := hua.ne.symm
    have ha_ne_ul : a ≠ uₗ := fun heq ↦ hnadj_ul (heq ▸ hua)
    have heq := (internal_deg_two_mem_support hq ha_mem ha_ne_u ha_ne_ul (hqdeg a ha_mem)).2 hua
    exact ha_ne_u₁ heq
  obtain ⟨b, hb_ne_pen, hul_b, _⟩ :=
    exists_other_neighbor_of_degree_eq_two (hqdeg uₗ q.end_mem_support)
      (q.adj_penultimate hqnil).symm
  have hb_not_q : b ∉ q.support := by
    intro hb_mem
    have hb_ne_ul : b ≠ uₗ := hul_b.ne.symm
    have hb_ne_u : b ≠ u := fun heq ↦ hnadj_ul (heq ▸ hul_b).symm
    have hb_rev : b ∈ q.reverse.support := by simpa using hb_mem
    have heq := (internal_deg_two_mem_support hq.reverse hb_rev hb_ne_ul hb_ne_u
      (hqdeg b hb_mem)).2 hul_b
    simp only [Walk.snd_reverse] at heq
    exact hb_ne_pen heq
  have hab_ne : a ≠ b := fun heq ↦
    not_common_neighbor_outside_of_deg_two_path hk hG q hq (by omega) hqdeg ha_not_q
      ⟨hua, heq ▸ hul_b⟩
  have hu₁_mem : u₁ ∈ q.support := q.getVert_mem_support 1
  have hu₁_ne_u : u₁ ≠ u := (q.adj_snd hqnil).ne.symm
  have hu₁_ne_ul : u₁ ≠ uₗ := by
    intro heq
    have := (hq.getVert_eq_end_iff (by omega : 1 ≤ q.length)).mp heq
    omega
  have hu₁_ne_a : u₁ ≠ a := fun heq ↦ ha_not_q (heq ▸ hu₁_mem)
  have hnadj_u₁a : ¬G.Adj u₁ a := fun hadj ↦
    ha_not_q ((internal_deg_two_mem_support hq hu₁_mem hu₁_ne_u hu₁_ne_ul
      (hqdeg u₁ hu₁_mem)).1 a hadj)
  obtain ⟨Q, hQ, hQlen⟩ := hsat.2 hu₁_ne_a hnadj_u₁a
  have hQnil : ¬Q.Nil := fun h ↦ hu₁_ne_a h.eq
  let q₁ : G.Walk u₁ uₗ := q.tail
  have hq₁ : q₁.IsPath := hq.tail
  have hq₁len : q₁.length = k - 2 := by rw [Walk.length_tail, hqlen]; omega
  have hq₁nil : ¬q₁.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hu_not_q₁ : u ∉ q₁.support :=
    ((Walk.cons_isPath_iff (q.adj_snd hqnil) q.tail).mp ((q.cons_tail_eq hqnil).symm ▸ hq)).2
  have hu₁_iff := adj_iff_of_degree_eq_two (hqdeg u₁ hu₁_mem)
    (q.adj_snd hqnil).symm (q₁.adj_snd hq₁nil)
    (fun heq ↦ hu_not_q₁ (heq ▸ q₁.getVert_mem_support 1))
  rcases (hu₁_iff Q.snd).mp (Q.adj_snd hQnil) with hsnd_u | hsnd_q₁
  · have hQ_eq := (Q.cons_tail_eq hQnil).symm
    have hQ_pair := (Walk.cons_isPath_iff (Q.adj_snd hQnil) Q.tail).mp (hQ_eq ▸ hQ)
    let Q' : G.Walk u a := Q.tail.copy hsnd_u rfl
    have hQ' : Q'.IsPath := (Walk.isPath_copy _ _ _).mpr hQ_pair.1
    have hu₁_not_Q' : u₁ ∉ Q'.support := by simpa [Q'] using hQ_pair.2
    have hQ'len : Q'.length = k - 2 := by
      have := Q.length_tail_add_one hQnil
      simp only [Q', Walk.length_copy]
      omega
    cases hQ'_cases : Q' with
    | nil => rw [hQ'_cases] at hQ'len; simp at hQ'len; omega
    | @cons _ z _ hadj_uz Q'' =>
      rw [hQ'_cases] at hQ' hu₁_not_Q' hQ'len
      have hza : z = a := ((hu_iff z).mp hadj_uz).resolve_left fun hzu₁ ↦
        hu₁_not_Q' (List.mem_cons_of_mem u (hzu₁ ▸ Q''.start_mem_support))
      subst z
      have hnil'' : Q''.Nil := Walk.isPath_iff_nil.mp hQ'.of_cons
      rw [Walk.length_cons, hnil''.length_eq_zero] at hQ'len
      omega
  · have hb_not_q₁ : b ∉ q₁.support := fun hb ↦
      hb_not_q (mem_support_of_mem_tail_support hqnil hb)
    let q_ext : G.Walk u₁ b := q₁.concat hul_b
    have hq_ext : q_ext.IsPath := hq₁.concat hb_not_q₁ hul_b
    have hq_ext_len : q_ext.length = k - 1 := by rw [Walk.length_concat, hq₁len]; omega
    have hq_ext_nil : ¬q_ext.Nil := fun h ↦ by have := h.length_eq_zero; omega
    have hq_ext_snd : q_ext.snd = q₁.snd := by
      dsimp only [q_ext]
      rw [Walk.snd, Walk.concat_eq_append, Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · omega
    obtain ⟨R, hR⟩ := deg_two_path_first_step_forced q_ext hq_ext hq_ext_nil
      (fun z hz hzb ↦ by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact hqdeg z (mem_support_of_mem_tail_support hqnil (hz.resolve_right hzb)))
      Q hQ hQnil (hsnd_q₁.trans hq_ext_snd.symm)
      (fun z hz hzb heq ↦ by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        exact ha_not_q (heq ▸ mem_support_of_mem_tail_support hqnil (hz.resolve_right hzb)))
    have hRlen : R.length = 0 := by
      have := congrArg Walk.length hR
      rw [Walk.length_append, hQlen, hq_ext_len] at this
      omega
    have hba : b = a := (Walk.length_eq_zero_iff.mp hRlen).eq
    exact hab_ne hba.symm

private lemma notMem_support_of_common_neighbor_disjoint_deg_two_paths
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k) (hG : IsSaturated (cycleGraph k) G)
    {u₀ uᵣ v₀ vₛ w : V} (p : G.Walk u₀ uᵣ) (hp : p.IsPath)
    (hpdeg : ∀ z ∈ p.support, G.degree z = 2)
    (q : G.Walk v₀ vₛ) (hq : q.IsPath) (hqdeg : ∀ z ∈ q.support, G.degree z = 2)
    (hdisj : List.Disjoint p.support q.support) (hrs : k - 1 ≤ p.length + q.length)
    (hu₀w : G.Adj u₀ w) (hv₀w : G.Adj v₀ w) :
    w ∉ p.support := by
  classical
  intro hwp
  have hwu₀ : w ≠ u₀ := hu₀w.ne.symm
  by_cases hwur : w = uᵣ
  · subst w
    let W : G.Walk vₛ u₀ := q.reverse.append (Walk.cons hv₀w p.reverse)
    have hW : W.IsPath := by
      refine (Walk.isPath_append _ _).mpr ⟨hq.reverse, ?_, ?_⟩
      · simpa using hp.reverse
      · intro z hzq hzp
        rw [Walk.support_cons, List.tail_cons] at hzp
        exact hdisj (by simpa using hzp) (by simpa using hzq)
    have hWdeg : ∀ z ∈ W.support, G.degree z = 2 := by
      intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
        Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hzq | rfl | hzp
      · exact hqdeg z hzq
      · exact hqdeg z q.start_mem_support
      · exact hpdeg z hzp
    have hlt := length_lt_of_deg_two_path hk hG W hW hWdeg
    simp only [W, Walk.length_append, Walk.length_cons, Walk.length_reverse] at hlt
    omega
  · have hv₀_mem_p : v₀ ∈ p.support :=
      (internal_deg_two_mem_support hp hwp hwu₀ hwur (hpdeg w hwp)).1 v₀ hv₀w.symm
    exact hdisj hv₀_mem_p q.start_mem_support

/-- In a finite `C_k`-saturated graph (`5 ≤ k`), if `p : G.Walk u₀ uᵣ` (length `r`) and
`q : G.Walk v₀ vₛ` (length `s`) are vertex-disjoint simple paths on degree-`2` vertices with
`k - 1 ≤ r + s` and `w` is a common neighbor of `u₀` and `v₀`, then `r + 3 ≤ k` and there exists
a simple path between `w` and `uᵣ` of length `k - r - 3` avoiding `u₀`. -/
theorem exists_path_of_disjoint_deg_two_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r s : ℕ} (hk : 5 ≤ k)
    (hG : IsSaturated (cycleGraph k) G)
    {u₀ uᵣ v₀ vₛ w : V} (p : G.Walk u₀ uᵣ) (hp : p.IsPath) (hplen : p.length = r)
    (hpdeg : ∀ z ∈ p.support, G.degree z = 2)
    (q : G.Walk v₀ vₛ) (hq : q.IsPath) (hqlen : q.length = s)
    (hqdeg : ∀ z ∈ q.support, G.degree z = 2)
    (hdisj : List.Disjoint p.support q.support)
    (hrs : k - 1 ≤ r + s) (hu₀w : G.Adj u₀ w) (hv₀w : G.Adj v₀ w) :
    r + 3 ≤ k ∧ ∃ R : G.Walk w uᵣ, R.IsPath ∧ R.length = k - r - 3 ∧ u₀ ∉ R.support := by
  classical
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ k)).mp hG
  have hr_lt : r < k - 1 := hplen ▸ length_lt_of_deg_two_path hk hG p hp hpdeg
  have hs_lt : s < k - 1 := hqlen ▸ length_lt_of_deg_two_path hk hG q hq hqdeg
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have hwp : w ∉ p.support :=
    notMem_support_of_common_neighbor_disjoint_deg_two_paths hk hG p hp hpdeg q hq hqdeg
      hdisj (by omega) hu₀w hv₀w
  have hwq : w ∉ q.support :=
    notMem_support_of_common_neighbor_disjoint_deg_two_paths hk hG q hq hqdeg p hp hpdeg
      hdisj.symm (by omega) hv₀w hu₀w
  have hnadj_rs : ¬G.Adj uᵣ vₛ := by
    intro hadj_rs
    let W : G.Walk u₀ v₀ := p.append (Walk.cons hadj_rs q.reverse)
    have hW : W.IsPath := by
      refine (Walk.isPath_append _ _).mpr ⟨hp, ?_, ?_⟩
      · simpa using hq.reverse
      · intro z hzp hzq
        rw [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at hzq
        exact hdisj hzp hzq
    have hWdeg : ∀ z ∈ W.support, G.degree z = 2 := by
      intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hzp | rfl | hzq
      · exact hpdeg z hzp
      · exact hpdeg z p.end_mem_support
      · exact hqdeg z hzq
    have hwW : w ∉ W.support := by
      intro hw_mem
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse] at hw_mem
      rcases hw_mem with h1 | rfl | h2
      · exact hwp h1
      · exact hwp p.end_mem_support
      · exact hwq h2
    exact not_common_neighbor_outside_of_deg_two_path hk hG W hW
      (by simp [W, hplen, hqlen]; omega) hWdeg hwW ⟨hu₀w, hv₀w⟩
  have hpnil : ¬p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hqnil : ¬q.Nil := fun h ↦ by have := h.length_eq_zero; omega
  let u₁ := p.snd
  let v₁ := q.snd
  have hu₁_mem : u₁ ∈ p.support := p.getVert_mem_support 1
  have hv₁_mem : v₁ ∈ q.support := q.getVert_mem_support 1
  have hu₀_iff := adj_iff_of_degree_eq_two (hpdeg u₀ p.start_mem_support)
    (p.adj_snd hpnil) hu₀w (fun heq ↦ hwp (heq ▸ hu₁_mem))
  have hv₀_iff := adj_iff_of_degree_eq_two (hqdeg v₀ q.start_mem_support)
    (q.adj_snd hqnil) hv₀w (fun heq ↦ hwq (heq ▸ hv₁_mem))
  have hu₀_ne_v₁ : u₀ ≠ v₁ := fun heq ↦ hdisj p.start_mem_support (heq ▸ hv₁_mem)
  have hnadj_u₀v₁ : ¬G.Adj u₀ v₁ := by
    intro hadj
    rcases (hu₀_iff v₁).mp hadj with heq | heq
    · exact hdisj (heq ▸ hu₁_mem) hv₁_mem
    · exact hwq (heq ▸ hv₁_mem)
  obtain ⟨P, hP, hPlen⟩ := hsat.2 hu₀_ne_v₁ hnadj_u₀v₁
  have hPnil : ¬P.Nil := fun h ↦ hu₀_ne_v₁ h.eq
  have hPpen : P.penultimate = v₀ := by
    by_contra hpen_ne
    have hPrev_eq : ∃ Q' : G.Walk vₛ u₀, P.reverse = q.tail.append Q' := by
      by_cases hs_eq1 : s = 1
      · have hqtl_len : q.tail.length = 0 := by rw [Walk.length_tail, hqlen, hs_eq1]
        have hqtl_nil : q.tail.Nil := Walk.length_eq_zero_iff.mp hqtl_len
        have hv₁_eq_vs : v₁ = vₛ := hqtl_nil.eq
        exact ⟨P.reverse.copy hv₁_eq_vs rfl, by
          have hcons : ∀ {a b : V} (w : G.Walk a b), w.support = a :: w.support.tail :=
            fun w ↦ by cases w <;> rfl
          apply Walk.ext_support
          rw [Walk.support_append, hqtl_nil.eq_copy_nil, Walk.support_copy, Walk.support_nil,
            Walk.support_copy, List.singleton_append]
          exact hcons P.reverse⟩
      · have hqtl_nil : ¬q.tail.Nil := by
          rw [← Walk.length_eq_zero_iff, Walk.length_tail, hqlen]; omega
        have hv₀_not_qtl : v₀ ∉ q.tail.support :=
          ((Walk.cons_isPath_iff (q.adj_snd hqnil) q.tail).mp ((q.cons_tail_eq hqnil).symm ▸ hq)).2
        have hv₁_iff := adj_iff_of_degree_eq_two (hqdeg v₁ hv₁_mem)
          (q.adj_snd hqnil).symm (q.tail.adj_snd hqtl_nil)
          (fun heq ↦ by
            have hm : q.tail.snd ∈ q.tail.support := q.tail.getVert_mem_support 1
            rw [← heq] at hm
            exact hv₀_not_qtl hm)
        have hPrev_nil : ¬P.reverse.Nil := by simpa using hPnil
        have hPrev_snd : P.reverse.snd = q.tail.snd := by
          have hadj_pen : G.Adj v₁ P.reverse.snd := P.reverse.adj_snd hPrev_nil
          exact ((hv₁_iff P.reverse.snd).mp hadj_pen).resolve_left (by simpa using hpen_ne)
        exact deg_two_path_first_step_forced q.tail hq.tail hqtl_nil
          (fun z hz _ ↦ hqdeg z (mem_support_of_mem_tail_support hqnil hz))
          P.reverse hP.reverse hPrev_nil hPrev_snd
          (fun z hz _ heq ↦ hdisj p.start_mem_support
            (heq ▸ mem_support_of_mem_tail_support hqnil hz))
    obtain ⟨Q', hQ'⟩ := hPrev_eq
    let Q₀ : G.Walk u₀ vₛ := Q'.reverse
    have hP_decomp : P = Q₀.append q.tail.reverse := by
      have := congrArg Walk.reverse hQ'
      simpa [Q₀] using this
    have hQ₀ : Q₀.IsPath := (hP_decomp ▸ hP).of_append_left
    have hQ₀len : Q₀.length = k - s := by
      have := congrArg Walk.length hP_decomp
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_tail, hPlen, hqlen] at this
      omega
    have hQ₀nil : ¬Q₀.Nil := fun h ↦ by have := h.length_eq_zero; omega
    rcases (hu₀_iff Q₀.snd).mp (Q₀.adj_snd hQ₀nil) with hsnd_u₁ | hsnd_w
    · obtain ⟨T, hT⟩ := deg_two_path_first_step_forced p hp hpnil
        (fun z hz _ ↦ hpdeg z hz) Q₀ hQ₀ hQ₀nil hsnd_u₁
        (fun z hz _ heq ↦ hdisj hz (heq ▸ q.end_mem_support))
      have hTlen : T.length ≤ 1 := by
        have := congrArg Walk.length hT
        rw [Walk.length_append, hQ₀len, hplen] at this
        omega
      rcases (by omega : T.length = 0 ∨ T.length = 1) with hT0 | hT1
      · have hur_vs : uᵣ = vₛ := (Walk.length_eq_zero_iff.mp hT0).eq
        exact hdisj p.end_mem_support (hur_vs ▸ q.end_mem_support)
      · exact hnadj_rs (T.adj_of_length_eq_one hT1)
    · have hQ₀_eq := (Q₀.cons_tail_eq hQ₀nil).symm
      let Q₁ : G.Walk w vₛ := Q₀.tail.copy hsnd_w rfl
      let M : G.Walk w v₁ := Q₁.append q.tail.reverse
      have hP_cons : P = Walk.cons hu₀w M := by
        apply Walk.ext_support
        rw [hP_decomp, Walk.support_cons]
        dsimp only [M, Q₁]
        rw [Walk.support_append, Walk.support_append, Walk.support_copy]
        conv_lhs => rw [hQ₀_eq, Walk.support_cons, List.cons_append]
      have hM : M.IsPath := (hP_cons ▸ hP).of_cons
      have hMlen : M.length = k - 2 := by
        have := congrArg Walk.length hP_cons
        rw [hPlen, Walk.length_cons] at this
        omega
      have hv₀_not_M : v₀ ∉ M.support := by
        intro hv₀_mem
        have hlen2 := length_eq_two_of_mem_support_subset_pair hM hv₀_mem
          hv₀w.ne (q.adj_snd hqnil).ne
          (fun z _ hzv₀ ↦ ((hv₀_iff z).mp hzv₀).symm)
        omega
      have hM' : (Walk.cons hv₀w M).IsPath := hM.cons hv₀_not_M
      exact not_adj_of_isPath_length_eq_sub_one (by omega : 3 ≤ k) hsat.1
        (Walk.cons hv₀w M) hM' (by rw [Walk.length_cons, hMlen]; omega) (q.adj_snd hqnil)
  let P' : G.Walk u₀ v₀ := P.dropLast.copy rfl hPpen
  have hP_concat : P = P'.concat (q.adj_snd hqnil) := by
    apply Walk.ext_support
    rw [Walk.support_concat]
    conv_lhs => rw [← P.concat_dropLast (P.adj_penultimate hPnil), Walk.support_concat]
    simp only [P', Walk.support_copy]
  have hP'_pair := (Walk.isPath_concat (q.adj_snd hqnil)).mp (hP_concat ▸ hP)
  have hP' : P'.IsPath := hP'_pair.1
  have hv₁_not_P' : v₁ ∉ P'.support := hP'_pair.2
  have hP'len : P'.length = k - 2 := by
    have := congrArg Walk.length hP_concat
    rw [hPlen, Walk.length_concat] at this
    omega
  have hP'nil : ¬P'.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hP'snd : P'.snd = u₁ := by
    rcases (hu₀_iff P'.snd).mp (P'.adj_snd hP'nil) with hsnd_u₁ | hsnd_w
    · exact hsnd_u₁
    · exfalso
      have hP'_eq := (P'.cons_tail_eq hP'nil).symm
      let P'' : G.Walk w v₀ := P'.tail.copy hsnd_w rfl
      have hP'' : P''.IsPath := (Walk.isPath_copy _ _ _).mpr (hP'_eq ▸ hP').of_cons
      have hP''len : P''.length = k - 3 := by
        have := P'.length_tail_add_one hP'nil
        simp only [P'', Walk.length_copy]
        omega
      have hP''nil : ¬P''.Nil := fun h ↦ by have := h.length_eq_zero; omega
      have hv₁_not_P'' : v₁ ∉ P''.support := fun hm ↦
        hv₁_not_P' (by
          rw [hP'_eq, Walk.support_cons]
          exact List.mem_cons_of_mem u₀ (by simpa [P''] using hm))
      have hpen_adj : G.Adj v₀ P''.penultimate := (P''.adj_penultimate hP''nil).symm
      have hpen_w : P''.penultimate = w :=
        ((hv₀_iff P''.penultimate).mp hpen_adj).resolve_left fun heq ↦ by
          have hm : P''.penultimate ∈ P''.support := P''.getVert_mem_support (P''.length - 1)
          rw [heq] at hm
          exact hv₁_not_P'' hm
      have hdl_nil : (P''.dropLast.copy rfl hpen_w).Nil :=
        Walk.isPath_iff_nil.mp ((Walk.isPath_copy _ _ _).mpr hP''.dropLast)
      rw [Walk.nil_copy] at hdl_nil
      have := P''.length_dropLast_add_one hP''nil
      rw [hdl_nil.length_eq_zero] at this
      omega
  obtain ⟨T, hT⟩ := deg_two_path_first_step_forced p hp hpnil
    (fun z hz _ ↦ hpdeg z hz) P' hP' hP'nil hP'snd
    (fun z hz _ heq ↦ hdisj hz (heq ▸ q.start_mem_support))
  have hTP : T.IsPath := (hT ▸ hP').of_append_right
  have hTlen_eq : r + T.length = k - 2 := by
    have := congrArg Walk.length hT
    rw [Walk.length_append, hP'len, hplen] at this
    exact this.symm
  have hur_ne_v₀ : uᵣ ≠ v₀ := fun heq ↦ hdisj p.end_mem_support (heq ▸ q.start_mem_support)
  have hTnil : ¬T.Nil := fun h ↦ hur_ne_v₀ h.eq
  have hv₁_not_T : v₁ ∉ T.support := fun hm ↦
    hv₁_not_P' (hT ▸ Walk.support_subset_support_append_right p T hm)
  have hu₀_not_T : u₀ ∉ T.support := by
    intro hm
    have hu₀_ne_ur : u₀ ≠ uᵣ := fun heq ↦ hpnil (hp.nil_iff_eq.mpr heq)
    exact (hT ▸ hP').ne_of_mem_support_of_append hu₀_ne_ur p.start_mem_support hm rfl
  have hTpen_w : T.penultimate = w :=
    ((hv₀_iff T.penultimate).mp (T.adj_penultimate hTnil).symm).resolve_left fun heq ↦ by
      have hm : T.penultimate ∈ T.support := T.getVert_mem_support (T.length - 1)
      rw [heq] at hm
      exact hv₁_not_T hm
  let R : G.Walk w uᵣ := (T.dropLast.copy rfl hTpen_w).reverse
  have hR_path : R.IsPath := ((Walk.isPath_copy _ _ _).mpr hTP.dropLast).reverse
  have hTdl_len := T.length_dropLast_add_one hTnil
  have hR_len : R.length + 1 = T.length := by
    simpa [R] using hTdl_len
  refine ⟨by omega, R, hR_path, by omega, fun hm ↦ hu₀_not_T ?_⟩
  simp only [R, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hm
  rw [T.support_dropLast hTnil] at hm
  exact List.dropLast_subset _ hm

/-- In a finite `C_k`-saturated graph (`7 ≤ k`), the starting vertices of any two vertex-disjoint
simple paths of length `k - 4` on degree-`2` vertices have no common neighbor. -/
theorem not_common_neighbor_of_disjoint_deg_two_paths {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 7 ≤ k)
    (hG : IsSaturated (cycleGraph k) G)
    {u₀ u v₀ v : V} (p : G.Walk u₀ u) (hp : p.IsPath) (hplen : p.length = k - 4)
    (hpdeg : ∀ z ∈ p.support, G.degree z = 2)
    (q : G.Walk v₀ v) (hq : q.IsPath) (hqlen : q.length = k - 4)
    (hqdeg : ∀ z ∈ q.support, G.degree z = 2)
    (hdisj : List.Disjoint p.support q.support) (w : V) :
    ¬(G.Adj u₀ w ∧ G.Adj v₀ w) := by
  classical
  rintro ⟨hu₀w, hv₀w⟩
  have hwp : w ∉ p.support :=
    notMem_support_of_common_neighbor_disjoint_deg_two_paths (by omega) hG p hp hpdeg
      q hq hqdeg hdisj (by omega) hu₀w hv₀w
  obtain ⟨_, R, _, hRlen, _⟩ :=
    exists_path_of_disjoint_deg_two_paths (by omega) hG p hp hplen hpdeg
      q hq hqlen hqdeg hdisj (by omega) hu₀w hv₀w
  have hR1 : R.length = 1 := by omega
  have huw : G.Adj u w := (R.adj_of_length_eq_one hR1).symm
  exact not_common_neighbor_outside_of_deg_two_path (by omega) hG p hp (by omega) hpdeg hwp
    ⟨hu₀w, huw⟩

end Papers.arxiv_2506_09767
