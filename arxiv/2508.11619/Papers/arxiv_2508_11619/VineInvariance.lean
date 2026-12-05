module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.Defs
public import PaperLib.Statistics.Dependence.Copula.Reflection

/-!
# Vine Structural Properties and Concrete M-Vine and D-Vine Constructions

This module formalizes `Definition 1` regular/S-vine tree-count and conditioning-set
combinatorics (including refutation of the literal `Kp - 1` typo) together with concrete stationary
D-vine and M-vine constructions matching `Table 1`, `Table 2`, `Fig:2`, and `fig:vs3` for Jialing
Han and Yu-Ning Li, *Approximate Factor Model with S-vine Copula Structure* (`arXiv:2508.11619v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_11619

/-! ### 1. Definition 1 Tree Counts, Conditioning Sizes, and Typo Refutation -/

/-- No `SVine 0 p` exists because `IsRVine` requires `verts0.card = m + 1 ≥ 1`. -/
theorem svine_zero_isEmpty (p : ℕ) : IsEmpty (SVine 0 p) := by
  refine ⟨fun S ↦ ?_⟩
  have h1 := S.isRVine.verts0_card
  rw [S.verts0_eq, card_windowVerts] at h1
  omega

/-- Every regular vine `P : PreVine V m` has `m = P.verts0.card - 1`. -/
theorem rVine_tree_count_eq {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) : m = P.verts0.card - 1 := by
  have := hP.verts0_card; omega

/-- Every `S : SVine K p` has `(p + 1) * K` base vertices, `0 < K`, and `(p + 1) * K - 1` trees.
-/
theorem svine_tree_count {K p : ℕ} (S : SVine K p) :
    S.vine.verts0.card = (p + 1) * K ∧ (p + 1) * K - 1 = S.vine.verts0.card - 1 ∧ 0 < K := by
  have hcard : S.vine.verts0.card = (p + 1) * K := by rw [S.verts0_eq, card_windowVerts]
  rcases Nat.eq_zero_or_pos K with rfl | hpos
  · exact False.elim ((svine_zero_isEmpty p).false S)
  · exact ⟨hcard, by omega, hpos⟩

/-- Refutation of the literal `Def 1` (`MainScript-July.tex` L263, L267) tree count `Kp - 1`
and `k = 2, ..., Kp` at `K = 2, p = 1`: `K * p - 1 = 1 ≠ 3 = (p + 1) * K - 1` and
`K * p = 2 ≠ 3`, while any `SVine 2 1` has `4` base vertices and `3` trees. -/
theorem refute_literal_def1_tree_count :
    (2 * 1 - 1 : ℕ) ≠ (1 + 1) * 2 - 1 ∧ (2 * 1 : ℕ) ≠ (1 + 1) * 2 - 1 ∧
      ∀ S : SVine 2 1, S.vine.verts0.card = 4 :=
  ⟨by omega, by omega, fun S ↦ by rw [S.verts0_eq, card_windowVerts]⟩

private def descNodes {V : Type*} [DecidableEq V] (j : ℕ) :
    (k : ℕ) → VNode V k → Finset (VNode V j)
  | 0, v => if h : 0 = j then {h ▸ v} else ∅
  | k + 1, e =>
      if h : k + 1 = j then {h ▸ e}
      else Sym2.lift ⟨fun a b ↦ descNodes j k a ∪ descNodes j k b,
        fun _ _ ↦ Finset.union_comm _ _⟩ e

private lemma descNodes_self {V : Type*} [DecidableEq V] (j : ℕ) (e : VNode V j) :
    descNodes j j e = {e} := by cases j <;> simp [descNodes]

private lemma descNodes_succ_of_le {V : Type*} [DecidableEq V] {j k : ℕ} (hjk : j ≤ k)
    (a b : VNode V k) : descNodes j (k + 1) s(a, b) = descNodes j k a ∪ descNodes j k b := by
  simp [descNodes, show k + 1 ≠ j by omega]

private lemma descNodes_zero_eq_completeUnion {V : Type*} [DecidableEq V] :
    (k : ℕ) → (e : VNode V k) → descNodes 0 k e = completeUnion k e
  | 0, _ => by simp [descNodes]
  | k + 1, e => e.ind fun a b ↦ by
      rw [descNodes_succ_of_le (Nat.zero_le k), completeUnion_succ,
        descNodes_zero_eq_completeUnion k a, descNodes_zero_eq_completeUnion k b]

private lemma descNodes_subset_verts {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (j : ℕ) : ∀ {k : ℕ}, j ≤ k → k ≤ m → ∀ {e : VNode V k},
      e ∈ P.verts k → descNodes j k e ⊆ P.verts j
  | 0, hjk, _, _, he => by
      obtain rfl : j = 0 := by omega
      rw [descNodes_self]; exact Finset.singleton_subset_iff.mpr he
  | k + 1, hjk, hkm, e, he => by
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · rw [descNodes_self]; exact Finset.singleton_subset_iff.mpr he
      · have hk : k < m := by omega
        rw [PreVine.verts_succ_of_lt _ hk] at he
        refine e.ind (fun a b he ↦ ?_) he
        rw [descNodes_succ_of_le (by omega)]
        exact Finset.union_subset
          (descNodes_subset_verts hP j (by omega) hk.le
            (hP.edge_verts ⟨k, hk⟩ s(a, b) he a (Sym2.mem_mk_left _ _)))
          (descNodes_subset_verts hP j (by omega) hk.le
            (hP.edge_verts ⟨k, hk⟩ s(a, b) he b (Sym2.mem_mk_right _ _)))

private lemma mem_descNodes_iff_exists_mem {V : Type*} [DecidableEq V] {j : ℕ} :
    ∀ {k : ℕ}, j < k → ∀ (e : VNode V k) (x : VNode V j),
      x ∈ descNodes j k e ↔ ∃ y ∈ descNodes (j + 1) k e, x ∈ y
  | 0, h, _, _ => by omega
  | k + 1, hlt, e, x => e.ind fun a b ↦ by
      rw [descNodes_succ_of_le (by omega)]
      by_cases hjk : j + 1 = k + 1
      · obtain rfl : k = j := by omega
        simp [descNodes_self, Sym2.mem_iff]
      · rw [descNodes_succ_of_le (by omega : j + 1 ≤ k), Finset.mem_union,
          mem_descNodes_iff_exists_mem (by omega) a, mem_descNodes_iff_exists_mem (by omega) b]
        aesop

private lemma descNodes_nonempty {V : Type*} [DecidableEq V] :
    ∀ {k j : ℕ}, j ≤ k → ∀ (e : VNode V k), (descNodes j k e).Nonempty
  | 0, j, hjk, e => by
      obtain rfl : j = 0 := by omega
      rw [descNodes_self]; exact ⟨e, Finset.mem_singleton_self e⟩
  | k + 1, j, hjk, e => by
      rcases Nat.eq_or_lt_of_le hjk with rfl | _
      · rw [descNodes_self]; exact ⟨e, Finset.mem_singleton_self e⟩
      · exact e.ind fun a _ ↦ by
          rw [descNodes_succ_of_le (by omega)]
          exact (descNodes_nonempty (by omega) a).mono Finset.subset_union_left

private def descSubGraph {V : Type*} [DecidableEq V] (k : ℕ) (e : VNode V k) (j : ℕ) :
    SimpleGraph ↥(descNodes j k e) where
  Adj u v := u.1 ≠ v.1 ∧ s(u.1, v.1) ∈ descNodes (j + 1) k e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma descSubGraph_isAcyclic {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) {k : ℕ} (hk : k ≤ m) {e : VNode V k} (he : e ∈ P.verts k)
    {j : ℕ} (hj : j < k) : (descSubGraph k e j).IsAcyclic := by
  have hjm : j < m := by omega
  let f : descSubGraph k e j →g P.levelGraph ⟨j, hjm⟩ :=
    { toFun := fun u ↦ ⟨u.1, descNodes_subset_verts hP j hj.le hk he u.2⟩
      map_rel' := fun huv ↦ (PreVine.levelGraph_adj P ⟨j, hjm⟩ _ _).mpr ⟨huv.1, by
        simpa [PreVine.verts_succ_of_lt _ hjm] using
          descNodes_subset_verts hP (j + 1) hj hk he huv.2⟩ }
  intro v c hc
  refine (hP.isTree ⟨j, hjm⟩).isAcyclic (c.map f) ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
    exact hc.isTrail.edges_nodup.map
      (Sym2.map.injective fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(P.verts j) ↦ z.1) h))
  · cases c with | nil => exact absurd rfl hc.ne_nil | cons _ _ => simp
  · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
    exact hc.support_nodup.map fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(P.verts j) ↦ z.1) h)

private lemma descSubGraph_edge_reachable {V : Type*} [DecidableEq V] {k : ℕ} {e : VNode V k}
    {j : ℕ} {y : VNode V (j + 1)} (hy : y ∈ descNodes (j + 1) k e)
    {u v : ↥(descNodes j k e)} (hu : u.1 ∈ y) (hv : v.1 ∈ y) :
    (descSubGraph k e j).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hy_eq : y = s(u.1, v.1) := y.ind (fun a b hu hv ↦ by
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with h | h
      · exact absurd h.symm hne
      · rw [h]
      · rw [h, Sym2.eq_swap]
      · exact absurd h.symm hne) hu hv
    exact SimpleGraph.Adj.reachable ⟨hne, hy_eq ▸ hy⟩

private lemma descSubGraph_connected {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) {k : ℕ} (hk : k ≤ m) {e : VNode V k} (he : e ∈ P.verts k) :
    ∀ {j : ℕ}, j < k → (descSubGraph k e j).Connected := by
  intro j hj
  suffices h : ∀ d : ℕ, d ≤ k - 1 → ∀ j' : ℕ, j' = k - 1 - d →
      (descSubGraph k e j').Connected from h (k - 1 - j) (Nat.sub_le _ _) j (by omega)
  intro d; induction d with
  | zero =>
      intro _ j' hjk; obtain rfl : k = j' + 1 := by omega
      have : Nonempty ↥(descNodes j' (j' + 1) e) :=
        ⟨⟨_, (descNodes_nonempty (by omega : j' ≤ j' + 1) e).choose_spec⟩⟩
      have hmem : ∀ w : ↥(descNodes j' (j' + 1) e), w.1 ∈ e := fun w ↦ by
        obtain ⟨y, hy, hwy⟩ := (mem_descNodes_iff_exists_mem (by omega) e w.1).mp w.2
        rw [descNodes_self, Finset.mem_singleton] at hy; exact hy ▸ hwy
      exact ⟨fun u v ↦ descSubGraph_edge_reachable (y := e)
        (by rw [descNodes_self]; exact Finset.mem_singleton_self e) (hmem u) (hmem v)⟩
  | succ d ih =>
      intro hd j' hjk
      have hj'k : j' < k := by omega
      have hconn_next := ih (by omega) (j' + 1) (by omega)
      have : Nonempty ↥(descNodes j' k e) := ⟨⟨_, (descNodes_nonempty hj'k.le e).choose_spec⟩⟩
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨x, hx, hux⟩ := (mem_descNodes_iff_exists_mem hj'k e u.1).mp u.2
      obtain ⟨y, hy, hvy⟩ := (mem_descNodes_iff_exists_mem hj'k e v.1).mp v.2
      obtain ⟨w⟩ := hconn_next ⟨x, hx⟩ ⟨y, hy⟩
      have hwalk : ∀ {a b : ↥(descNodes (j' + 1) k e)},
          (descSubGraph k e (j' + 1)).Walk a b →
          ∀ {u' v' : ↥(descNodes j' k e)}, u'.1 ∈ a.1 → v'.1 ∈ b.1 →
          (descSubGraph k e j').Reachable u' v' := by
        intro a b wab
        induction wab with
        | @nil z => intro u' v' hu' hv'; exact descSubGraph_edge_reachable z.2 hu' hv'
        | @cons a c b hac wcb ihw =>
            intro u' v' hu' hv'
            have hj1m : j' + 1 < m := by omega
            have h_edge : s(a.1, c.1) ∈ P.edges ⟨j' + 1, hj1m⟩ := by
              simpa [PreVine.verts_succ_of_lt _ hj1m] using
                descNodes_subset_verts hP (j' + 2) (by omega) hk he hac.2
            obtain ⟨mid, hmid_a, hmid_c⟩ := hP.proximity ⟨j' + 1, hj1m⟩
              (Nat.succ_le_succ (Nat.zero_le _)) s(a.1, c.1) h_edge a.1 c.1 rfl
            let wmid : ↥(descNodes j' k e) :=
              ⟨mid, (mem_descNodes_iff_exists_mem hj'k e mid).mpr ⟨a.1, a.2, hmid_a⟩⟩
            exact (descSubGraph_edge_reachable a.2 hu' hmid_a).trans
              (ihw (u' := wmid) hmid_c hv')
      exact hwalk w hux hvy

private lemma descNodes_card_eq {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) {k : ℕ} (hk : k ≤ m) {e : VNode V k} (he : e ∈ P.verts k) :
    ∀ {j : ℕ}, j ≤ k → (descNodes j k e).card = k - j + 1 := by
  classical
  intro j hj
  suffices h : ∀ d : ℕ, d ≤ k → ∀ j' : ℕ, j' = k - d →
      (descNodes j' k e).card = k - j' + 1 from h (k - j) (Nat.sub_le _ _) j (by omega)
  intro d; induction d with
  | zero =>
      intro _ j' hjk; obtain rfl : j' = k := by omega
      rw [descNodes_self, Finset.card_singleton, Nat.sub_self, zero_add]
  | succ d ih =>
      intro hd j' hjk
      have hj_lt : j' < k := by omega
      have ih' := ih (by omega) (j' + 1) (by omega)
      have htree : (descSubGraph k e j').IsTree :=
        ⟨descSubGraph_connected hP hk he hj_lt, descSubGraph_isAcyclic hP hk he hj_lt⟩
      have hcard_graph := htree.card_edgeFinset
      rw [Fintype.card_coe] at hcard_graph
      have hedge_card : (descSubGraph k e j').edgeFinset.card = (descNodes (j' + 1) k e).card := by
        refine Finset.card_bij (fun eg _ ↦ eg.map Subtype.val)
          (fun eg heg ↦ eg.ind (fun a b heg ↦ by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heg
            simpa [Sym2.map_mk] using heg.2) heg)
          (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq) (fun y hy ↦ ?_)
        have hjm : j' < m := by omega
        have hy_nd := hP.edge_nondiag ⟨j', hjm⟩ y (by
          simpa [PreVine.verts_succ_of_lt _ hjm] using
            descNodes_subset_verts hP (j' + 1) hj_lt hk he hy)
        refine y.ind (fun a b hy hy_nd ↦ ?_) hy hy_nd
        have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hy_nd
        refine ⟨s(⟨a, (mem_descNodes_iff_exists_mem hj_lt e a).mpr
            ⟨s(a, b), hy, Sym2.mem_mk_left _ _⟩⟩,
          ⟨b, (mem_descNodes_iff_exists_mem hj_lt e b).mpr
            ⟨s(a, b), hy, Sym2.mem_mk_right _ _⟩⟩), ?_, by simp [Sym2.map_mk]⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact ⟨hab, hy⟩
      omega

/-- Bedford–Cooke subtree cardinality theorem for any regular vine: every level-`k` node
`e ∈ P.verts k` has `(completeUnion k e).card = k + 1`. -/
theorem rVine_completeUnion_card {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) {k : ℕ} (hk : k ≤ m) {e : VNode V k} (he : e ∈ P.verts k) :
    (completeUnion k e).card = k + 1 := by
  rw [← descNodes_zero_eq_completeUnion k e, descNodes_card_eq hP hk he (Nat.zero_le k),
    Nat.sub_zero]

/-- For every level-`k` edge `e ∈ P.edges k` in a regular vine, the conditioning set
`conditioningSet k.1 e` has cardinality `k.1`. -/
theorem rVine_conditioningSet_card {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (k : Fin m) {e : VNode V (k.1 + 1)} (he : e ∈ P.edges k) :
    (conditioningSet k.1 e).card = k.1 := by
  have hU_e := rVine_completeUnion_card hP k.2 (by simpa [PreVine.verts_succ_of_lt P k.2] using he)
  induction e using Sym2.ind with
  | _ a b =>
    have hU_a := rVine_completeUnion_card hP k.2.le
      (hP.edge_verts k s(a, b) he a (Sym2.mem_mk_left _ _))
    have hU_b := rVine_completeUnion_card hP k.2.le
      (hP.edge_verts k s(a, b) he b (Sym2.mem_mk_right _ _))
    have hcard := Finset.card_union_add_card_inter (completeUnion k.1 a) (completeUnion k.1 b)
    rw [completeUnion_succ] at hU_e; rw [conditioningSet_mk]; omega

/-- For every level-`k` edge `e ∈ P.edges k` in a regular vine, the conditioned pair
`conditionedVerts k.1 e` has cardinality `2`. -/
theorem rVine_conditionedVerts_card {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (k : Fin m) {e : VNode V (k.1 + 1)} (he : e ∈ P.edges k) :
    (conditionedVerts k.1 e).card = 2 := by
  have hU_e := rVine_completeUnion_card hP k.2 (by simpa [PreVine.verts_succ_of_lt P k.2] using he)
  have hD_e := rVine_conditioningSet_card hP k he
  have hsub : conditioningSet k.1 e ⊆ completeUnion (k.1 + 1) e := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [conditioningSet_mk, completeUnion_succ]
      exact Finset.inter_subset_left.trans Finset.subset_union_left
  rw [conditionedVerts_def, Finset.card_sdiff_of_subset hsub, hU_e, hD_e]; omega

/-- Every regular vine edge `e ∈ P.edges k` has two distinct conditioned endpoints `u ≠ v` with
`conditionedVerts k.1 e = {u, v}`. -/
theorem rVine_conditionedVerts_pair {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (k : Fin m) {e : VNode V (k.1 + 1)} (he : e ∈ P.edges k) :
    ∃ u v : V, u ≠ v ∧ u ∈ P.verts0 ∧ v ∈ P.verts0 ∧ conditionedVerts k.1 e = {u, v} := by
  have hcard := rVine_conditionedVerts_card hP k he
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨u, v, huv, hset⟩
  have hsub : conditionedVerts k.1 e ⊆ P.verts0 := fun x hx ↦ by
    rw [conditionedVerts_def] at hx
    have hev : e ∈ P.verts (k.1 + 1) := by simpa [PreVine.verts_succ_of_lt P k.2] using he
    have hdesc : completeUnion (k.1 + 1) e ⊆ P.verts0 := by
      rw [← descNodes_zero_eq_completeUnion, ← PreVine.verts_zero]
      exact descNodes_subset_verts hP 0 (Nat.zero_le _) k.2 hev
    exact hdesc (Finset.mem_sdiff.mp hx).1
  exact ⟨u, v, huv, hsub (hset ▸ Finset.mem_insert_self u {v}),
    hsub (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), hset⟩

/-- Tree `0` (`E_1^F`) cardinalities in any regular vine: complete union `2`, conditioning set
`0`, and conditioned set `2`. -/
theorem rVine_tree0_card_eq {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (h0 : 0 < m) {e : VNode V 1} (he : e ∈ P.edges ⟨0, h0⟩) :
    (completeUnion 1 e).card = 2 ∧ (conditioningSet 0 e).card = 0 ∧
      (conditionedVerts 0 e).card = 2 :=
  ⟨rVine_completeUnion_card hP h0 (by simpa [PreVine.verts_succ_of_lt P h0] using he),
    rVine_conditioningSet_card hP ⟨0, h0⟩ he, rVine_conditionedVerts_card hP ⟨0, h0⟩ he⟩

/-- Tree `1` (`E_2^F`) cardinalities in any regular vine: complete union `3`, conditioning set
`1`, and conditioned set `2`. -/
theorem rVine_tree1_card_eq {V : Type*} [DecidableEq V] {m : ℕ} {P : PreVine V m}
    (hP : IsRVine P) (h1 : 1 < m) {e : VNode V 2} (he : e ∈ P.edges ⟨1, h1⟩) :
    (completeUnion 2 e).card = 3 ∧ (conditioningSet 1 e).card = 1 ∧
      (conditionedVerts 1 e).card = 2 :=
  ⟨rVine_completeUnion_card hP h1 (by simpa [PreVine.verts_succ_of_lt P h1] using he),
    rVine_conditioningSet_card hP ⟨1, h1⟩ he, rVine_conditionedVerts_card hP ⟨1, h1⟩ he⟩

/-! ### 2. Concrete D-Vine and M-Vine Constructions (`Table 1`–`2`, `Fig:2`, `fig:vs3`) -/

private lemma shiftVertex_mem_completeUnion_timeShiftNode {K : ℕ} (τ : ℤ) :
    ∀ {k : ℕ} (e : VNode (ℤ × Fin K) k) {v : ℤ × Fin K},
      v ∈ completeUnion k e → shiftVertex τ v ∈ completeUnion k (timeShiftNode τ e)
  | 0, _, _, hv => by
      simp only [completeUnion_zero, Finset.mem_singleton] at hv ⊢
      rw [timeShiftNode_zero, hv]
  | _ + 1, e, _, hv => e.ind (fun a b hv ↦ by
      rw [completeUnion_succ, Finset.mem_union] at hv
      rw [timeShiftNode_succ, completeUnion_succ, Finset.mem_union]
      exact hv.imp (shiftVertex_mem_completeUnion_timeShiftNode τ a)
        (shiftVertex_mem_completeUnion_timeShiftNode τ b)) hv

private lemma isTree_of_parent {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m)
    (k : Fin m) (S E : Finset ℕ) (root : ℕ) (node : ℕ → VNode V k.1) (par : ℕ → ℕ)
    (hverts : P.verts k.1 = S.image node) (hinj : Set.InjOn node S)
    (hroot : root ∈ S) (hcard : S.card = E.card + 1)
    (hedges : P.edges k = E.image (fun r ↦ s(node r, node (par r))))
    (heinj : Set.InjOn (fun r ↦ s(node r, node (par r))) E)
    (hstep : ∀ r ∈ S, r ≠ root → r ∈ E ∧ par r ∈ S ∧ par r < r)
    (hed : ∀ r ∈ E, r ∈ S ∧ par r ∈ S ∧ node r ≠ node (par r)) :
    (P.levelGraph k).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hm : ∀ r ∈ S, node r ∈ P.verts k.1 := fun r hr ↦ hverts ▸ Finset.mem_image_of_mem _ hr
  have hreach : ∀ r, ∀ hr : r ∈ S,
      (P.levelGraph k).Reachable ⟨node r, hm r hr⟩ ⟨node root, hm root hroot⟩ := by
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      by_cases hrr : r = root
      · subst hrr; exact SimpleGraph.Reachable.refl _
      · obtain ⟨hrE, hparS, hpar_lt⟩ := hstep r hr hrr
        exact (SimpleGraph.Adj.reachable ((PreVine.levelGraph_adj P k _ _).mpr
          ⟨(hed r hrE).2.2, hedges ▸ Finset.mem_image_of_mem _ hrE⟩)).trans
            (ih (par r) hpar_lt hparS)
  have hconn : (P.levelGraph k).Connected := by
    have : Nonempty ↥(P.verts k.1) := ⟨⟨node root, hm root hroot⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hu_img : u.1 ∈ S.image node := by rw [← hverts]; exact u.2
    have hv_img : v.1 ∈ S.image node := by rw [← hverts]; exact v.2
    obtain ⟨ru, hru, hu⟩ := Finset.mem_image.mp hu_img
    obtain ⟨rv, hrv, hv⟩ := Finset.mem_image.mp hv_img
    have hu' : u = ⟨node ru, hm ru hru⟩ := Subtype.ext hu.symm
    have hv' : v = ⟨node rv, hm rv hrv⟩ := Subtype.ext hv.symm
    rw [hu', hv']
    exact (hreach ru hru).trans (hreach rv hrv).symm
  refine ⟨hconn, ?_⟩
  have hvc : (P.verts k.1).card = S.card := by rw [hverts, Finset.card_image_of_injOn hinj]
  have hce : (P.levelGraph k).edgeFinset.card = (P.edges k).card := by
    refine Finset.card_bij (fun eg _ ↦ eg.map Subtype.val) (fun eg heg ↦ eg.ind (fun a b heg ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, PreVine.levelGraph_adj] at heg
      simpa [Sym2.map_mk] using heg.2) heg)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
    obtain ⟨r, hrE, rfl⟩ := Finset.mem_image.mp (hedges ▸ he)
    obtain ⟨hrS, hparS, hne⟩ := hed r hrE
    refine ⟨s(⟨node r, hm r hrS⟩, ⟨node (par r), hm (par r) hparS⟩), ?_, by simp [Sym2.map_mk]⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, PreVine.levelGraph_adj]
    exact ⟨hne, hedges ▸ Finset.mem_image_of_mem _ hrE⟩
  have hnc : Nat.card ↥(P.levelGraph k).edgeSet = (P.levelGraph k).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (P.levelGraph k).edgeFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦
      (SimpleGraph.mem_edgeFinset (G := P.levelGraph k) (e := e)).symm)
  rw [hnc, Nat.card_eq_fintype_card, Fintype.card_coe, hce, hedges,
    Finset.card_image_of_injOn heinj, hvc, hcard]

private def lexVert (K i : ℕ) (hK : 0 < K) : ℤ × Fin K := ((i / K : ℕ), ⟨i % K, Nat.mod_lt i hK⟩)

private lemma lexVert_inj {K : ℕ} (hK : 0 < K) : Function.Injective (fun i ↦ lexVert K i hK) := by
  intro i j hij
  dsimp only [lexVert] at hij
  have h1 : i / K = j / K := Int.ofNat.inj (congrArg Prod.fst hij)
  have h2 : i % K = j % K := congrArg (fun x : ℤ × Fin K ↦ x.2.1) hij
  rw [← Nat.div_add_mod i K, ← Nat.div_add_mod j K, h1, h2]

private def dNode (K : ℕ) (hK : 0 < K) : (k : ℕ) → ℕ → VNode (ℤ × Fin K) k
  | 0, i => lexVert K i hK
  | k + 1, i => s(dNode K hK k i, dNode K hK k (i + 1))

private lemma completeUnion_dNode (K : ℕ) (hK : 0 < K) :
    ∀ k i : ℕ, completeUnion k (dNode K hK k i) =
      (Finset.Icc i (i + k)).image (fun r ↦ lexVert K r hK)
  | 0, i => by simp [dNode]
  | k + 1, i => by
      rw [dNode, completeUnion_succ, completeUnion_dNode K hK k i,
        completeUnion_dNode K hK k (i + 1), ← Finset.image_union]
      congr 1; ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma dNode_inj (K : ℕ) (hK : 0 < K) (k : ℕ) : Function.Injective (dNode K hK k) := by
  intro i j hij
  have hU := congrArg (completeUnion k) hij
  rw [completeUnion_dNode, completeUnion_dNode] at hU
  have hi := Finset.mem_image_of_mem (fun r ↦ lexVert K r hK)
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right i k⟩)
  have hj := Finset.mem_image_of_mem (fun r ↦ lexVert K r hK)
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right j k⟩)
  rw [hU] at hi; rw [← hU] at hj
  rcases Finset.mem_image.mp hi with ⟨r₁, hr₁, h₁⟩
  rcases Finset.mem_image.mp hj with ⟨r₂, hr₂, h₂⟩
  have := lexVert_inj hK h₁; have := lexVert_inj hK h₂
  rw [Finset.mem_Icc] at hr₁ hr₂; omega

private def dVinePre (K p : ℕ) (hK : 0 < K) : PreVine (ℤ × Fin K) ((p + 1) * K - 1) where
  verts0 := windowVerts K p
  edges k := (Finset.range ((p + 1) * K - (k.1 + 1))).image (dNode K hK (k.1 + 1))

private lemma mem_dVinePre_verts (K p : ℕ) (hK : 0 < K) {k : ℕ} (hk : k ≤ (p + 1) * K - 1) :
    (dVinePre K p hK).verts k = (Finset.range ((p + 1) * K - k)).image (dNode K hK k) := by
  cases k with
  | zero =>
      ext ⟨t, j⟩
      simp only [dVinePre, PreVine.verts_zero, windowVerts_def, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range, dNode,
        lexVert, Nat.sub_zero]
      refine ⟨fun ⟨ht0, htp⟩ ↦ ⟨j.1 + t.toNat * K,
          by nlinarith [j.isLt, show t.toNat ≤ p by omega], Prod.ext ?_ (Fin.ext ?_)⟩,
        fun ⟨r, hr, hr_eq⟩ ↦ ?_⟩
      · rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt j.isLt, zero_add,
          Int.toNat_of_nonneg ht0]
      · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      · have h1 : t = (r / K : ℕ) := (congrArg Prod.fst hr_eq).symm; subst h1
        exact ⟨Int.natCast_nonneg _,
          Int.ofNat_le.mpr (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hK).mpr hr))⟩
  | succ k => rw [PreVine.verts_succ_of_lt _ (by omega)]; rfl

/-- General stationary D-vine `SVine K p` along lexicographic order on `windowVerts K p`
(`0 < K`). -/
def dVineSVine (K p : ℕ) (hK : 0 < K) : SVine K p where
  vine := dVinePre K p hK
  verts0_eq := rfl
  isRVine := by
    classical
    have hKpos : 0 < (p + 1) * K := Nat.mul_pos (Nat.succ_pos p) hK
    refine ⟨by rw [dVinePre, card_windowVerts]; omega, ?_, ?_, ?_, ?_⟩
    · intro k e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [dNode, Sym2.mk_isDiag_iff]; exact fun h ↦ by have := dNode_inj K hK k.1 h; omega
    · intro k e he u hu
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi; rw [dNode, Sym2.mem_iff] at hu
      rw [mem_dVinePre_verts K p hK k.2.le]
      rcases hu with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    · intro k
      have hk_lt := k.2
      refine isTree_of_parent (dVinePre K p hK) k
        (Finset.range ((p + 1) * K - k.1)) (Finset.Ico 1 ((p + 1) * K - k.1)) 0
        (dNode K hK k.1) (fun r ↦ r - 1) (mem_dVinePre_verts K p hK hk_lt.le)
        (fun _ _ _ _ h ↦ dNode_inj K hK k.1 h) (Finset.mem_range.mpr (by omega)) (by simp; omega)
        ?_ ?_ (fun r hr hne ↦ by
          rw [Finset.mem_range] at hr
          exact ⟨Finset.mem_Ico.mpr ⟨by omega, hr⟩, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          exact ⟨Finset.mem_range.mpr hr.2, Finset.mem_range.mpr (by omega),
            fun h ↦ by have := dNode_inj K hK k.1 h; omega⟩)
      · ext e; simp only [dVinePre, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨i + 1, ⟨by omega, by omega⟩, by
            simpa [dNode, Sym2.eq_swap] using heq⟩,
          fun ⟨r, hr, heq⟩ ↦ ⟨r - 1, by omega, by
            simpa [dNode, Sym2.eq_swap, show r - 1 + 1 = r by omega] using heq⟩⟩
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
        have h1 : dNode K hK (k.1 + 1) (r₁ - 1) = dNode K hK (k.1 + 1) (r₂ - 1) := by
          simpa [dNode, Sym2.eq_swap, show r₁ - 1 + 1 = r₁ by omega,
            show r₂ - 1 + 1 = r₂ by omega] using heq
        have := dNode_inj K hK (k.1 + 1) h1; omega
    · intro k hk e he
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero => change 1 ≤ 0 at hk; omega
      | succ j' =>
          intro _ hj a b hab
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          have hed : s(dNode K hK (j' + 1) i, dNode K hK (j' + 1) (i + 1)) = s(a, b) := by
            simpa [dNode, eqRec_eq_cast] using hab
          rw [Sym2.eq_iff] at hed
          refine ⟨dNode K hK j' (i + 1), ?_⟩
          rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dNode]
  transInv := by
    rw [isWindowTranslationInvariant_def]
    intro k e he τ hτ
    rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi
    have hshift_mem : ∀ r ∈ Finset.Icc i (i + (k.1 + 1)),
        shiftVertex τ (lexVert K r hK) ∈ windowVerts K p := fun r hr ↦ hτ _
      (shiftVertex_mem_completeUnion_timeShiftNode τ _
        (by rw [completeUnion_dNode]; exact Finset.mem_image_of_mem _ hr))
    have hlow := hshift_mem i (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right i _⟩)
    have hhigh := hshift_mem (i + (k.1 + 1)) (Finset.mem_Icc.mpr ⟨Nat.le_add_right i _, le_rfl⟩)
    simp only [windowVerts_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true,
      shiftVertex_apply, lexVert] at hlow hhigh
    have hbase_nn : (0 : ℤ) ≤ (i : ℤ) + τ * (K : ℤ) := by
      have hdiv : (i : ℤ) = (K : ℤ) * (i / K : ℕ) + (i % K : ℕ) := by
        exact_mod_cast (Nat.div_add_mod i K).symm
      nlinarith [hlow.1, show (0 : ℤ) ≤ (i % K : ℕ) by positivity]
    have htop_lt : ((i + (k.1 + 1) : ℕ) : ℤ) + τ * (K : ℤ) < ((p + 1) * K : ℕ) := by
      have hdiv : ((i + (k.1 + 1) : ℕ) : ℤ) =
          (K : ℤ) * ((i + (k.1 + 1)) / K : ℕ) + ((i + (k.1 + 1)) % K : ℕ) := by
        exact_mod_cast (Nat.div_add_mod (i + (k.1 + 1)) K).symm
      have hmod : (((i + (k.1 + 1)) % K : ℕ) : ℤ) < K := Int.ofNat_lt.mpr (Nat.mod_lt _ hK)
      have h1 : (K : ℤ) * (((i + (k.1 + 1)) / K : ℕ) + τ) ≤ (K : ℤ) * p := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left hhigh.2 (Int.natCast_nonneg K)
      have hKmul : (((p + 1) * K : ℕ) : ℤ) = ((p : ℤ) + 1) * K := by push_cast; ring
      linarith
    have htime_eq : ∀ n r : ℕ, (0 : ℤ) ≤ (r : ℤ) + τ * (K : ℤ) →
        timeShiftNode τ (dNode K hK n r) = dNode K hK n ((r : ℤ) + τ * (K : ℤ)).toNat := by
      intro n; induction n with
      | zero =>
          intro r hr; have hr' := Int.toNat_of_nonneg hr
          have hK0 : (K : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK.ne'
          simp only [dNode, timeShiftNode_zero, shiftVertex_apply, lexVert]
          refine Prod.ext ?_ (Fin.ext (Int.natCast_inj.mp ?_))
          · conv_rhs =>
              rw [Int.natCast_ediv, hr', Int.add_mul_ediv_right _ _ hK0, ← Int.natCast_ediv]
          · rw [Int.natCast_emod, Int.natCast_emod, hr', Int.add_emod, Int.mul_emod_left,
              add_zero, Int.emod_emod]
      | succ n ihn =>
          intro r hr; rw [dNode, timeShiftNode_succ, ihn r hr, ihn (r + 1) (by omega), dNode]
          congr 2; omega
    rw [htime_eq (k.1 + 1) i hbase_nn]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by
      have := Int.toNat_of_nonneg hbase_nn; omega))

/-! #### General M-Vine Construction (`mVineSVine`) -/

private def mRank (K p s j : ℕ) : ℕ := j + (p - s) * K
private def mRightS (s j : ℕ) : ℕ := if j = 0 then s + 1 else s
private def mRightJ (K k j : ℕ) : ℕ := if j = 0 then min k (K - 1) else j - 1

private def mNode {K : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    (k : ℕ) → ℕ → ℕ → VNode (ℤ × Fin K) k
  | 0, s, j => ((s : ℤ), σ ⟨j % K, Nat.mod_lt j hK⟩)
  | k + 1, s, j => s(mNode hK σ k s j, mNode hK σ k (mRightS s j) (mRightJ K k j))

private lemma mRight_lt {K p k s j : ℕ} (hK : 0 < K) (hsp : s ≤ p) (hjK : j < K)
    (hk : k + 1 ≤ mRank K p s j) :
    mRightS s j ≤ p ∧ mRightJ K k j < K ∧
      k ≤ mRank K p (mRightS s j) (mRightJ K k j) ∧
      mRank K p (mRightS s j) (mRightJ K k j) < mRank K p s j := by
  by_cases hj0 : j = 0
  · subst hj0; simp only [mRightS, mRightJ, ↓reduceIte, mRank] at hk ⊢
    have hsp_lt : s < p := by
      by_contra h
      have h1 : p - s = 0 := by omega
      rw [h1, zero_mul, add_zero] at hk
      omega
    rw [show p - s = (p - (s + 1)) + 1 by omega, add_mul, one_mul] at hk ⊢
    have hmin : min k (K - 1) ≤ K - 1 := min_le_right _ _
    refine ⟨by omega, lt_of_le_of_lt hmin (by omega), ?_, by omega⟩
    by_cases hkK : k < K
    · rw [min_eq_left (by omega)]; nlinarith
    · rw [min_eq_right (by omega)]; omega
  · simp only [mRightS, mRightJ, hj0, ↓reduceIte, mRank] at hk ⊢
    exact ⟨hsp, by omega, by omega, by omega⟩

private lemma mNode_base_mem_completeUnion {K : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    ∀ k s j : ℕ, mNode hK σ 0 s j ∈ completeUnion k (mNode hK σ k s j)
  | 0, _, _ => by simp [mNode]
  | k + 1, s, j => by
      simp only [mNode, completeUnion_succ, Finset.mem_union]
      exact Or.inl (mNode_base_mem_completeUnion hK σ k s j)

private lemma mNode_completeUnion_bounds {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    ∀ (k s j : ℕ), s ≤ p → j < K → k ≤ mRank K p s j →
      ∀ v ∈ completeUnion k (mNode hK σ k s j),
        ∃ (t l : ℕ) (hlK : l < K), s ≤ t ∧ t ≤ p ∧
          v = ((t : ℤ), σ ⟨l, hlK⟩) ∧ mRank K p t l ≤ mRank K p s j
  | 0, s, j, hsp, hjK, _, v, hv => by
      simp only [mNode, completeUnion_zero, Finset.mem_singleton] at hv; subst hv
      exact ⟨s, j, hjK, le_rfl, hsp, by simp [Nat.mod_eq_of_lt hjK], le_rfl⟩
  | k + 1, s, j, hsp, hjK, hk, v, hv => by
      simp only [mNode, completeUnion_succ, Finset.mem_union] at hv
      rcases hv with hL | hR
      · exact mNode_completeUnion_bounds hK σ k s j hsp hjK (by omega) v hL
      · obtain ⟨hs', hj', hk', hlt'⟩ := mRight_lt hK hsp hjK hk
        obtain ⟨t, l, hlK, hst, htp, hveq, hle⟩ :=
          mNode_completeUnion_bounds hK σ k (mRightS s j) (mRightJ K k j) hs' hj' hk' v hR
        exact ⟨t, l, hlK, by simp only [mRightS] at hst; split_ifs at hst <;> omega,
          htp, hveq, hle.trans hlt'.le⟩

private lemma mRank_inj {K p s₁ j₁ s₂ j₂ : ℕ} (hs₁ : s₁ ≤ p) (hj₁ : j₁ < K)
    (hs₂ : s₂ ≤ p) (hj₂ : j₂ < K) (h : mRank K p s₁ j₁ = mRank K p s₂ j₂) :
    s₁ = s₂ ∧ j₁ = j₂ := by
  simp only [mRank] at h
  have h1 : p - s₁ = p - s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : p - s₁ + 1 ≤ p - s₂ := hlt; nlinarith
    · have : p - s₂ + 1 ≤ p - s₁ := hgt; nlinarith
  rw [h1] at h; exact ⟨by omega, by omega⟩

private lemma mNode_inj {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) (k : ℕ)
    {s₁ j₁ s₂ j₂ : ℕ} (hs₁ : s₁ ≤ p) (hj₁ : j₁ < K) (hk₁ : k ≤ mRank K p s₁ j₁)
    (hs₂ : s₂ ≤ p) (hj₂ : j₂ < K) (hk₂ : k ≤ mRank K p s₂ j₂)
    (heq : mNode hK σ k s₁ j₁ = mNode hK σ k s₂ j₂) : s₁ = s₂ ∧ j₁ = j₂ := by
  have hU := congrArg (completeUnion k) heq
  obtain ⟨t₁, l₁, _, _, _, h1_eq, h1_le⟩ := mNode_completeUnion_bounds hK σ k s₂ j₂ hs₂ hj₂ hk₂ _
    (hU ▸ mNode_base_mem_completeUnion hK σ k s₁ j₁)
  obtain ⟨t₂, l₂, _, _, _, h2_eq, h2_le⟩ := mNode_completeUnion_bounds hK σ k s₁ j₁ hs₁ hj₁ hk₁ _
    (hU.symm ▸ mNode_base_mem_completeUnion hK σ k s₂ j₂)
  have hs1 : s₁ = t₁ := Int.ofNat.inj (by simpa [mNode] using congrArg Prod.fst h1_eq)
  have hj1 : j₁ = l₁ := by
    simpa [mNode, Nat.mod_eq_of_lt hj₁] using congrArg (fun x : ℤ × Fin K ↦ (σ.symm x.2).1) h1_eq
  have hs2 : s₂ = t₂ := Int.ofNat.inj (by simpa [mNode] using congrArg Prod.fst h2_eq)
  have hj2 : j₂ = l₂ := by
    simpa [mNode, Nat.mod_eq_of_lt hj₂] using congrArg (fun x : ℤ × Fin K ↦ (σ.symm x.2).1) h2_eq
  subst hs1 hj1 hs2 hj2; exact mRank_inj hs₁ hj₁ hs₂ hj₂ (le_antisymm h1_le h2_le)

private def mNodeRank {K : ℕ} (p : ℕ) (hK : 0 < K) (σ : Equiv.Perm (Fin K)) (k r : ℕ) :
    VNode (ℤ × Fin K) k := mNode hK σ k (p - r / K) (r % K)

private lemma mRank_decode {K p r : ℕ} (hK : 0 < K) (hr : r < (p + 1) * K) :
    p - r / K ≤ p ∧ r % K < K ∧ mRank K p (p - r / K) (r % K) = r := by
  have hdiv : r / K ≤ p := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hK).mpr hr)
  refine ⟨Nat.sub_le _ _, Nat.mod_lt r hK, ?_⟩
  rw [mRank, Nat.sub_sub_self hdiv]; nlinarith [Nat.div_add_mod r K]

private lemma mNodeRank_inj {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) (k : ℕ)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < (p + 1) * K) (hk₁ : k ≤ r₁)
    (hr₂ : r₂ < (p + 1) * K) (hk₂ : k ≤ r₂)
    (heq : mNodeRank p hK σ k r₁ = mNodeRank p hK σ k r₂) : r₁ = r₂ := by
  obtain ⟨hs₁, hj₁, hm₁⟩ := mRank_decode hK hr₁
  obtain ⟨hs₂, hj₂, hm₂⟩ := mRank_decode hK hr₂
  obtain ⟨hs, hj⟩ := mNode_inj hK σ k hs₁ hj₁ (hm₁.symm ▸ hk₁) hs₂ hj₂ (hm₂.symm ▸ hk₂) heq
  rw [← hm₁, ← hm₂, mRank, mRank, hs, hj]

private def mParentRank (K k r : ℕ) : ℕ :=
  if r % K = 0 then r - (K - min k (K - 1)) else r - 1

private lemma mParentRank_spec {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K))
    (k r : ℕ) (hr : r < (p + 1) * K) (hk : k + 1 ≤ r) :
    k ≤ mParentRank K k r ∧ mParentRank K k r < r ∧
      mNode hK σ k (mRightS (p - r / K) (r % K)) (mRightJ K k (r % K)) =
        mNodeRank p hK σ k (mParentRank K k r) := by
  obtain ⟨hs, hj, hm⟩ := mRank_decode hK hr
  obtain ⟨hs', hj', hk', hlt'⟩ := mRight_lt hK hs hj (hm.symm ▸ hk)
  have hpr_eq :
      mParentRank K k r = mRank K p (mRightS (p - r / K) (r % K)) (mRightJ K k (r % K)) := by
    simp only [mParentRank, mRightS, mRightJ, mRank]
    have hdiv_le : r / K ≤ p := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hK).mpr hr)
    by_cases hmod : r % K = 0
    · have hdiv_pos : 0 < r / K := by nlinarith [Nat.div_add_mod r K]
      have hr_eq : r = ((r / K - 1) + 1) * K := by
        calc r = K * (r / K) + r % K := (Nat.div_add_mod r K).symm
          _ = K * (r / K) := by rw [hmod, add_zero]
          _ = ((r / K - 1) + 1) * K := by rw [Nat.sub_add_cancel hdiv_pos, mul_comm]
      have hmin : min k (K - 1) ≤ K - 1 := min_le_right _ _
      have hleK : min k (K - 1) ≤ K := hmin.trans (Nat.sub_le _ _)
      have hlhs : r - (K - min k (K - 1)) = min k (K - 1) + (r / K - 1) * K := by
        conv_lhs =>
          rw [hr_eq, Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc (Nat.sub_le _ _),
            Nat.sub_sub_self hleK, Nat.add_comm]
      simp only [hmod, ↓reduceIte, show p - (p - r / K + 1) = r / K - 1 by omega, hlhs]
    · have hdiv_add : (r / K) * K + r % K = r := by rw [mul_comm]; exact Nat.div_add_mod r K
      have hmod1 : 1 ≤ r % K := Nat.pos_of_ne_zero hmod
      simp only [hmod, ↓reduceIte, Nat.sub_sub_self hdiv_le]; omega
  rw [hpr_eq]; refine ⟨hk', hlt'.trans_eq hm, ?_⟩
  rw [mNodeRank, mRank, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj', zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj', Nat.sub_sub_self hs']

private lemma mNodeRank_succ_eq {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K))
    (k r : ℕ) (hr : r < (p + 1) * K) (hk : k + 1 ≤ r) :
    mNodeRank p hK σ (k + 1) r =
      s(mNodeRank p hK σ k r, mNodeRank p hK σ k (mParentRank K k r)) := by
  rw [mNodeRank, mNode, (mParentRank_spec hK σ k r hr hk).2.2]; rfl

private def mVinePre (K p : ℕ) (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    PreVine (ℤ × Fin K) ((p + 1) * K - 1) where
  verts0 := windowVerts K p
  edges k := (Finset.Icc (k.1 + 1) ((p + 1) * K - 1)).image (mNodeRank p hK σ (k.1 + 1))

private lemma mem_mVinePre_verts {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K))
    {k : ℕ} (hk : k ≤ (p + 1) * K - 1) :
    (mVinePre K p hK σ).verts k =
      (Finset.Icc k ((p + 1) * K - 1)).image (mNodeRank p hK σ k) := by
  cases k with
  | zero =>
      ext ⟨t, j⟩
      simp only [mVinePre, PreVine.verts_zero, windowVerts_def, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_univ, and_true, Finset.mem_image, mNodeRank, mNode]
      refine ⟨fun ⟨ht0, htp⟩ ↦ ?_, fun ⟨r, _, hr_eq⟩ ↦ ?_⟩
      · have hj := (σ.symm j).isLt
        have htop : (p + 1) * K - 1 = p * K + (K - 1) := by
          have : 1 ≤ K := hK; rw [Nat.add_mul, Nat.one_mul]; omega
        have hmul : (p - t.toNat) * K ≤ p * K := Nat.mul_le_mul_right K (Nat.sub_le _ _)
        refine ⟨(σ.symm j).1 + (p - t.toNat) * K, ⟨Nat.zero_le _, by omega⟩, ?_⟩
        rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        have : t.toNat ≤ p := by omega
        ext <;> simp [Nat.sub_sub_self this, Int.toNat_of_nonneg ht0, Nat.mod_eq_of_lt hj]
      · have ht : t = ((p - r / K : ℕ) : ℤ) := (congrArg Prod.fst hr_eq).symm
        subst ht; exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.sub_le _ _)⟩
  | succ k => rw [PreVine.verts_succ_of_lt _ (by omega)]; rfl

private lemma mVinePre_isRVine {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    IsRVine (mVinePre K p hK σ) := by
  classical
  have hKpos : 0 < (p + 1) * K := Nat.mul_pos (Nat.succ_pos p) hK
  refine ⟨by rw [mVinePre, card_windowVerts]; omega, ?_, ?_, ?_, ?_⟩
  · intro k e he; rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
    have hr_lt : r < (p + 1) * K := by have := k.2; omega
    obtain ⟨hk_le, hlt, _⟩ := mParentRank_spec (p := p) hK σ k.1 r hr_lt hr.1
    rw [mNodeRank_succ_eq hK σ k.1 r hr_lt hr.1, Sym2.mk_isDiag_iff]
    exact fun h ↦ by
      have := mNodeRank_inj hK σ k.1 hr_lt (by omega) (lt_trans hlt hr_lt) hk_le h; omega
  · intro k e he u hu; rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
    have hr_lt : r < (p + 1) * K := by have := k.2; omega
    obtain ⟨hk_le, _, _⟩ := mParentRank_spec (p := p) hK σ k.1 r hr_lt hr.1
    rw [mNodeRank_succ_eq hK σ k.1 r hr_lt hr.1, Sym2.mem_iff] at hu
    rw [mem_mVinePre_verts hK σ k.2.le]
    rcases hu with rfl | rfl <;>
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro k
    have hk_lt := k.2
    refine isTree_of_parent (mVinePre K p hK σ) k
      (Finset.Icc k.1 ((p + 1) * K - 1)) (Finset.Icc (k.1 + 1) ((p + 1) * K - 1)) k.1
      (mNodeRank p hK σ k.1) (mParentRank K k.1) (mem_mVinePre_verts hK σ hk_lt.le)
      (fun _ h1 _ h2 h ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at h1 h2
        exact mNodeRank_inj hK σ k.1 (by omega) h1.1 (by omega) h2.1 h)
      (Finset.mem_Icc.mpr ⟨le_rfl, hk_lt.le⟩) (by simp; omega) ?_ ?_ ?_ ?_
    · ext e; simp only [mVinePre, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨r, hr, he⟩ ↦
          ⟨r, hr, (mNodeRank_succ_eq hK σ k.1 r (by omega) hr.1).symm.trans he⟩,
        fun ⟨r, hr, he⟩ ↦
          ⟨r, hr, (mNodeRank_succ_eq hK σ k.1 r (by omega) hr.1).trans he⟩⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp only at heq
      rw [← mNodeRank_succ_eq (p := p) hK σ k.1 r₁ (by omega) hr₁.1,
        ← mNodeRank_succ_eq (p := p) hK σ k.1 r₂ (by omega) hr₂.1] at heq
      exact mNodeRank_inj hK σ (k.1 + 1) (by omega) hr₁.1 (by omega) hr₂.1 heq
    · intro r hr hne; rw [Finset.mem_Icc] at hr
      obtain ⟨hk_par, hpar_lt, _⟩ := mParentRank_spec (p := p) hK σ k.1 r (by omega) (by omega)
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hr.2⟩, Finset.mem_Icc.mpr ⟨hk_par, by omega⟩, hpar_lt⟩
    · intro r hr; rw [Finset.mem_Icc] at hr
      obtain ⟨hk_par, _, _⟩ := mParentRank_spec (p := p) hK σ k.1 r (by omega) hr.1
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, hr.2⟩, Finset.mem_Icc.mpr ⟨hk_par, by omega⟩,
        fun h ↦ by have := mNodeRank_inj hK σ k.1 (by omega) (by omega) (by omega) hk_par h; omega⟩
  · intro k hk e he
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => change 1 ≤ 0 at hk; omega
    | succ j =>
        intro _ hj a b hab
        rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
        have hr_lt : r < (p + 1) * K := by omega
        obtain ⟨hk_par, hpar_lt, _⟩ := mParentRank_spec (p := p) hK σ (j + 1) r hr_lt hr.1
        have hab' : mNodeRank p hK σ (j + 1 + 1) r = s(a, b) := by simpa using hab
        rw [mNodeRank_succ_eq hK σ (j + 1) r hr_lt hr.1, Sym2.eq_iff] at hab'
        have hs_eq := mNodeRank_succ_eq hK σ j r hr_lt (by omega)
        have hps_eq := mNodeRank_succ_eq hK σ j (mParentRank K (j + 1) r)
          (lt_trans hpar_lt hr_lt) hk_par
        by_cases hstep : r % K = 0 ∧ j + 1 < K
        · have hpar_val : mParentRank K (j + 1) r = r - (K - (j + 1)) := by
            simp [mParentRank, hstep.1, min_eq_left (by omega : j + 1 ≤ K - 1)]
          have hpar1_val : mParentRank K j r = r - (K - j) := by
            simp [mParentRank, hstep.1, min_eq_left (by omega : j ≤ K - 1)]
          have hpar_mod : (r - (K - (j + 1))) % K = j + 1 := by
            have hdiv_pos : 0 < r / K := by nlinarith [Nat.div_add_mod r K]
            have hr_eq : r = (r / K - 1) * K + K := by
              calc r = K * (r / K) + r % K := (Nat.div_add_mod r K).symm
                _ = K * (r / K - 1 + 1) := by rw [hstep.1, add_zero, Nat.sub_add_cancel hdiv_pos]
                _ = (r / K - 1) * K + K := by ring
            rw [hr_eq,
              show (r / K - 1) * K + K - (K - (j + 1)) = (j + 1) + (r / K - 1) * K by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hstep.2]
          have hpar2_val : mParentRank K j (mParentRank K (j + 1) r) = r - (K - j) := by
            rw [hpar_val]; simp [mParentRank, show (r - (K - (j + 1))) % K ≠ 0 by omega]; omega
          refine ⟨mNodeRank p hK σ j (r - (K - j)), ?_⟩
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨by rw [hs_eq, hpar1_val]; exact Sym2.mem_mk_right _ _,
              by rw [hps_eq, hpar2_val]; exact Sym2.mem_mk_right _ _⟩
          · exact ⟨by rw [hps_eq, hpar2_val]; exact Sym2.mem_mk_right _ _,
              by rw [hs_eq, hpar1_val]; exact Sym2.mem_mk_right _ _⟩
        · have hpar_val : mParentRank K (j + 1) r = r - 1 := by
            simp only [mParentRank]; split_ifs
            · rw [min_eq_right (by omega : K - 1 ≤ j + 1)]; omega
            · rfl
          have hpar1_val : mParentRank K j r = r - 1 := by
            simp only [mParentRank]; split_ifs
            · rw [min_eq_right (by omega : K - 1 ≤ j)]; omega
            · rfl
          refine ⟨mNodeRank p hK σ j (r - 1), ?_⟩
          rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨by rw [hs_eq, hpar1_val]; exact Sym2.mem_mk_right _ _,
              by rw [hps_eq, hpar_val]; exact Sym2.mem_mk_left _ _⟩
          · exact ⟨by rw [hps_eq, hpar_val]; exact Sym2.mem_mk_left _ _,
              by rw [hs_eq, hpar1_val]; exact Sym2.mem_mk_right _ _⟩

private lemma mRank_le_max {K p s j : ℕ} (hjK : j < K) : mRank K p s j ≤ (p + 1) * K - 1 := by
  simp only [mRank]
  have h1 : (p - s) * K ≤ p * K := Nat.mul_le_mul_right K (Nat.sub_le p s)
  have h2 : (p + 1) * K - 1 = p * K + (K - 1) := by
    have : 1 ≤ K := Nat.zero_lt_of_lt hjK; rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private lemma timeShiftNode_mNode {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K)) :
    ∀ (k s j : ℕ) (τ : ℤ), s ≤ p → j < K → k ≤ mRank K p s j →
      (∀ v ∈ completeUnion k (timeShiftNode τ (mNode hK σ k s j)), v ∈ windowVerts K p) →
      (0 : ℤ) ≤ (s : ℤ) + τ ∧ ((s : ℤ) + τ).toNat ≤ p ∧
        k ≤ mRank K p ((s : ℤ) + τ).toNat j ∧
        timeShiftNode τ (mNode hK σ k s j) = mNode hK σ k ((s : ℤ) + τ).toNat j
  | 0, s, j, τ, _, hjK, _, hτ => by
      have hmem : shiftVertex τ (mNode hK σ 0 s j) ∈ windowVerts K p := hτ _ (by simp [mNode])
      simp only [mNode, shiftVertex_apply, windowVerts_def, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_univ, and_true] at hmem
      refine ⟨hmem.1, by omega, Nat.zero_le _, ?_⟩
      simp only [timeShiftNode_zero, mNode, shiftVertex_apply]
      ext <;> simp [Int.toNat_of_nonneg hmem.1]
  | k + 1, s, j, τ, hsp, hjK, hk, hτ => by
      have hτ_L : ∀ v ∈ completeUnion k (timeShiftNode τ (mNode hK σ k s j)),
          v ∈ windowVerts K p := fun v hv ↦ hτ v (by
        rw [mNode, timeShiftNode_succ, completeUnion_succ, Finset.mem_union]; exact Or.inl hv)
      have hτ_R : ∀ v ∈ completeUnion k (timeShiftNode τ
          (mNode hK σ k (mRightS s j) (mRightJ K k j))), v ∈ windowVerts K p := fun v hv ↦ hτ v (by
        rw [mNode, timeShiftNode_succ, completeUnion_succ, Finset.mem_union]; exact Or.inr hv)
      obtain ⟨hs', hj', hk', _⟩ := mRight_lt hK hsp hjK hk
      obtain ⟨hs0, hsp', _, heqL⟩ := timeShiftNode_mNode hK σ k s j τ hsp hjK (by omega) hτ_L
      obtain ⟨_, _, _, heqR⟩ :=
        timeShiftNode_mNode hK σ k (mRightS s j) (mRightJ K k j) τ hs' hj' hk' hτ_R
      let s' : ℕ := ((s : ℤ) + τ).toNat
      have hs'_eq : (s' : ℤ) = (s : ℤ) + τ := Int.toNat_of_nonneg hs0
      have hR_s : ((mRightS s j : ℤ) + τ).toNat = mRightS s' j := by
        simp only [mRightS]; split_ifs <;> omega
      have hnode_eq : timeShiftNode τ (mNode hK σ (k + 1) s j) = mNode hK σ (k + 1) s' j := by
        rw [mNode, timeShiftNode_succ, heqL, heqR, hR_s, mNode]
      have hr_le : mRank K p s j ≤ (p + 1) * K - 1 := mRank_le_max hjK
      have hm_vert : mNode hK σ (k + 1) s j ∈ (mVinePre K p hK σ).verts (k + 1) := by
        rw [mem_mVinePre_verts hK σ (hk.trans hr_le)]
        refine Finset.mem_image.mpr ⟨mRank K p s j, Finset.mem_Icc.mpr ⟨hk, hr_le⟩, ?_⟩
        rw [mNodeRank, mRank, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hjK, zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjK, Nat.sub_sub_self hsp]
      have hU_card := rVine_completeUnion_card (mVinePre_isRVine hK σ) (hk.trans hr_le) hm_vert
      let f : ℤ × Fin K → ℕ := fun v ↦ mRank K p (v.1 + τ).toNat (σ.symm v.2).1
      have hcard_le : (completeUnion (k + 1) (mNode hK σ (k + 1) s j)).card ≤
          (Finset.range (mRank K p s' j + 1)).card := by
        refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hfeq ↦ ?_)
        · obtain ⟨t, l, hlK, hst, _, hveq, hle⟩ :=
            mNode_completeUnion_bounds hK σ (k + 1) s j hsp hjK hk v hv
          have hsv := hτ _ (shiftVertex_mem_completeUnion_timeShiftNode τ _ hv)
          simp only [hveq, shiftVertex_apply, windowVerts_def, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_univ, and_true] at hsv
          let t' : ℕ := ((t : ℤ) + τ).toNat
          have ht'_eq : (t' : ℤ) = (t : ℤ) + τ := Int.toNat_of_nonneg hsv.1
          have hps : p - s = (p - t) + (t - s) := by omega
          have hps' : p - s' = (p - t') + (t - s) := by omega
          have hrank_le : mRank K p t' l ≤ mRank K p s' j := by
            simp only [mRank] at hle ⊢; rw [hps] at hle; rw [hps']; nlinarith
          rw [Finset.coe_range, Set.mem_Iio, show f v = mRank K p t' l by simp [f, hveq, t']]
          exact Nat.lt_succ_of_le hrank_le
        · obtain ⟨t₁, l₁, hl₁, _, _, hv1, _⟩ :=
            mNode_completeUnion_bounds hK σ (k + 1) s j hsp hjK hk v₁ hv₁
          obtain ⟨t₂, l₂, hl₂, _, _, hv2, _⟩ :=
            mNode_completeUnion_bounds hK σ (k + 1) s j hsp hjK hk v₂ hv₂
          have hsv1 := hτ _ (shiftVertex_mem_completeUnion_timeShiftNode τ _ hv₁)
          have hsv2 := hτ _ (shiftVertex_mem_completeUnion_timeShiftNode τ _ hv₂)
          simp only [hv1, shiftVertex_apply, windowVerts_def, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_univ, and_true] at hsv1
          simp only [hv2, shiftVertex_apply, windowVerts_def, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_univ, and_true] at hsv2
          rw [show f v₁ = mRank K p ((t₁ : ℤ) + τ).toNat l₁ by simp [f, hv1],
            show f v₂ = mRank K p ((t₂ : ℤ) + τ).toNat l₂ by simp [f, hv2]] at hfeq
          obtain ⟨ht', hl'⟩ := mRank_inj (by omega) hl₁ (by omega) hl₂ hfeq
          have ht12 : t₁ = t₂ := by omega
          subst ht12 hl'; exact hv1.trans hv2.symm
      rw [hU_card, Finset.card_range] at hcard_le
      exact ⟨hs0, hsp', Nat.succ_le_succ_iff.mp hcard_le, hnode_eq⟩

/-- General stationary M-vine `SVine K p` of dimension `K > 0`, Markov order `p`, and
cross-sectional D-vine ordering `σ : Equiv.Perm (Fin K)`. -/
def mVineSVine (K p : ℕ) (hK : 0 < K) (σ : Equiv.Perm (Fin K)) : SVine K p where
  vine := mVinePre K p hK σ
  verts0_eq := rfl
  isRVine := mVinePre_isRVine hK σ
  transInv := by
    rw [isWindowTranslationInvariant_def]
    rintro k e he τ hτ
    rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
    obtain ⟨hs, hj, hm⟩ := mRank_decode hK (by have := k.2; omega : r < (p + 1) * K)
    obtain ⟨_, hsp', hk', heq⟩ :=
      timeShiftNode_mNode hK σ (k.1 + 1) (p - r / K) (r % K) τ hs hj (hm.symm ▸ hr.1) hτ
    rw [mNodeRank, heq]
    let r' : ℕ := mRank K p (((p - r / K : ℕ) : ℤ) + τ).toNat (r % K)
    refine Finset.mem_image.mpr ⟨r', Finset.mem_Icc.mpr ⟨hk', mRank_le_max hj⟩, ?_⟩
    have hdiv : r' / K = p - (((p - r / K : ℕ) : ℤ) + τ).toNat := by
      dsimp only [r']; rw [mRank, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add]
    have hmod : r' % K = r % K := by
      dsimp only [r']; rw [mRank, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [mNodeRank, hdiv, hmod, Nat.sub_sub_self hsp']

/-! #### Concrete Instances Matching `Table 1`, `Table 2`, `Fig:2`, and `fig:vs3` -/

private lemma mem_mVinePre_edges {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K))
    (k : Fin ((p + 1) * K - 1)) (r : ℕ) (e : VNode (ℤ × Fin K) (k.1 + 1))
    (hr : r ∈ Finset.Icc (k.1 + 1) ((p + 1) * K - 1)) (he : mNodeRank p hK σ (k.1 + 1) r = e) :
    e ∈ (mVinePre K p hK σ).edges k := he ▸ Finset.mem_image_of_mem _ hr

private lemma mVinePre_tree0_edges {K p : ℕ} (hK : 0 < K) (σ : Equiv.Perm (Fin K))
    (hpK : 0 < (p + 1) * K - 1) :
    (∀ s : Fin p, s(((s.1 : ℤ), σ ⟨0, hK⟩), (((s.1 + 1 : ℕ) : ℤ), σ ⟨0, hK⟩)) ∈
      (mVinePre K p hK σ).edges ⟨0, hpK⟩) ∧
    (∀ (s : Fin (p + 1)) (j : Fin (K - 1)),
      s(((s.1 : ℤ), σ ⟨j.1, by omega⟩), ((s.1 : ℤ), σ ⟨j.1 + 1, by omega⟩)) ∈
        (mVinePre K p hK σ).edges ⟨0, hpK⟩) := by
  refine ⟨fun s ↦ ?_, fun s j ↦ ?_⟩
  · have hs := s.isLt
    have h1 : 1 ≤ (p - s.1) * K := Nat.mul_pos (by omega) hK
    have h2 : (p - s.1) * K ≤ (p + 1) * K - 1 := by
      have : (p - s.1) * K ≤ p * K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine mem_mVinePre_edges hK σ ⟨0, hpK⟩ ((p - s.1) * K) _ (Finset.mem_Icc.mpr ⟨h1, h2⟩) ?_
    simp only [mNodeRank, Nat.mul_div_left _ hK, Nat.mul_mod_left,
      Nat.sub_sub_self (show s.1 ≤ p by omega), mNode, mRightS, mRightJ, ↓reduceIte]
    rw [show ((s.1 + 1 : ℕ) : ℤ) = (s.1 : ℤ) + 1 by omega]; rfl
  · have hs := s.isLt; have hj := j.isLt
    have h1 : 1 ≤ (j.1 + 1) + (p - s.1) * K := by omega
    have h2 : (j.1 + 1) + (p - s.1) * K ≤ (p + 1) * K - 1 := by
      have : (p - s.1) * K ≤ p * K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine mem_mVinePre_edges hK σ ⟨0, hpK⟩ ((j.1 + 1) + (p - s.1) * K) _
      (Finset.mem_Icc.mpr ⟨h1, h2⟩) ?_
    have hdiv : ((j.1 + 1) + (p - s.1) * K) / K = p - s.1 := by
      rw [Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod : ((j.1 + 1) + (p - s.1) * K) % K = j.1 + 1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [mNodeRank, hdiv, hmod, Nat.sub_sub_self (show s.1 ≤ p by omega), mNode, mRightS,
      mRightJ, show j.1 + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [Sym2.eq_swap]
    congr 2 <;> exact congrArg σ (Fin.ext (Nat.mod_eq_of_lt (by omega)))

/-- Exact 1st-order 2D M-vine of `Table 1` (`tab:DGP_new`) and `fig:vs1`. -/
def svineTable1 : SVine 2 1 := mVineSVine 2 1 (by decide) (Equiv.refl (Fin 2))

/-- Tree 1 (`edges 0`) of `svineTable1`: edges `(4,3)`, `(3,1)`, and `(2,1)`. -/
theorem svineTable1_edges0 :
    svineTable1.vine.edges ⟨0, by decide⟩ =
      {s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
        s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
        s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2)))} := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  dsimp only [svineTable1, mVineSVine, mVinePre]; rw [hIcc]
  simp only [Finset.image_insert, Finset.image_singleton, mNodeRank, mNode, mRightS, mRightJ]
  ext e; simp [Sym2.eq_swap]

/-- Tree 2 (`edges 1`) of `svineTable1`: edges `(4,1|3)` and `(3,2|1)`. -/
theorem svineTable1_edges1 :
    svineTable1.vine.edges ⟨1, by decide⟩ =
      {s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
          s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))),
        s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
          s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))} := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  dsimp only [svineTable1, mVineSVine, mVinePre]; rw [hIcc]
  simp only [Finset.image_insert, Finset.image_singleton, mNodeRank, mNode, mRightS, mRightJ]
  ext e; simp [Sym2.eq_swap]

/-- Tree 3 (`edges 2`) of `svineTable1`: edge `(4,2|1,3)`. -/
theorem svineTable1_edges2 :
    svineTable1.vine.edges ⟨2, by decide⟩ =
      {s(s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
            s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))),
          s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
            s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))))} := by
  have hIcc : Finset.Icc 3 3 = {3} := by decide
  dsimp only [svineTable1, mVineSVine, mVinePre]; rw [hIcc]
  simp only [Finset.image_singleton, mNodeRank, mNode, mRightS, mRightJ]
  ext e; simp [Sym2.eq_swap]

/-- Conditioned and conditioning sets of `svineTable1` match `Table 1` (`tab:DGP_new`). -/
theorem svineTable1_cond :
    conditionedVerts 1 (s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
      s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))) = {((1 : ℤ), 1), ((0 : ℤ), 0)} ∧
    conditioningSet 1 (s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
      s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))) = {((1 : ℤ), 0)} ∧
    conditionedVerts 1 (s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
      s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))) = {((1 : ℤ), 0), ((0 : ℤ), 1)} ∧
    conditioningSet 1 (s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
      s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))))) = {((0 : ℤ), 0)} ∧
    conditionedVerts 2 (s(s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
        s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))),
      s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
        s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))))) = {((1 : ℤ), 1), ((0 : ℤ), 1)} ∧
    conditioningSet 2 (s(s(s(((0 : ℤ), (1 : Fin 2)), ((0 : ℤ), (0 : Fin 2))),
        s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))),
      s(s(((0 : ℤ), (0 : Fin 2)), ((1 : ℤ), (0 : Fin 2))),
        s(((1 : ℤ), (1 : Fin 2)), ((1 : ℤ), (0 : Fin 2)))))) = {((0 : ℤ), 0), ((1 : ℤ), 0)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · repeat first | rw [conditionedVerts_def] | rw [conditioningSet_mk] |
        rw [completeUnion_succ] | rw [completeUnion_zero]
      decide

/-- Exact 2nd-order 2D M-vine of `Table 2` (`tab:DGP_summary`) and `fig:vs2`. -/
def svineTable2 : SVine 2 2 := mVineSVine 2 2 (by decide) (Equiv.refl (Fin 2))

/-- All 9 translation equivalence classes of `Table 2` across the 5 trees of `svineTable2`. -/
theorem svineTable2_table2_classes :
    let v1 : ℤ × Fin 2 := (0, 0); let v2 : ℤ × Fin 2 := (0, 1)
    let v3 : ℤ × Fin 2 := (1, 0); let v4 : ℤ × Fin 2 := (1, 1)
    let v5 : ℤ × Fin 2 := (2, 0); let v6 : ℤ × Fin 2 := (2, 1)
    let eT1_1 : VNode (ℤ × Fin 2) 1 := s(v1, v3); let eT1_2 : VNode (ℤ × Fin 2) 1 := s(v2, v1)
    let eT1_3 : VNode (ℤ × Fin 2) 1 := s(v3, v5); let eT1_4 : VNode (ℤ × Fin 2) 1 := s(v4, v3)
    let eT1_5 : VNode (ℤ × Fin 2) 1 := s(v6, v5)
    let eT2_1 : VNode (ℤ × Fin 2) 2 := s(eT1_1, eT1_4)
    let eT2_2 : VNode (ℤ × Fin 2) 2 := s(eT1_2, eT1_1)
    let eT2_3 : VNode (ℤ × Fin 2) 2 := s(eT1_4, eT1_3)
    let eT2_4 : VNode (ℤ × Fin 2) 2 := s(eT1_3, eT1_5)
    let eT3_1 : VNode (ℤ × Fin 2) 3 := s(eT2_1, eT2_3)
    let eT3_2 : VNode (ℤ × Fin 2) 3 := s(eT2_2, eT2_1)
    let eT3_3 : VNode (ℤ × Fin 2) 3 := s(eT2_3, eT2_4)
    let eT4_1 : VNode (ℤ × Fin 2) 4 := s(eT3_1, eT3_3)
    let eT4_2 : VNode (ℤ × Fin 2) 4 := s(eT3_2, eT3_1)
    let eT5_1 : VNode (ℤ × Fin 2) 5 := s(eT4_2, eT4_1)
    (eT1_1 ∈ svineTable2.vine.edges ⟨0, by decide⟩ ∧
      conditionedVerts 0 eT1_1 = {v1, v3} ∧ conditioningSet 0 eT1_1 = ∅) ∧
    (eT1_2 ∈ svineTable2.vine.edges ⟨0, by decide⟩ ∧
      conditionedVerts 0 eT1_2 = {v2, v1} ∧ conditioningSet 0 eT1_2 = ∅) ∧
    (eT2_1 ∈ svineTable2.vine.edges ⟨1, by decide⟩ ∧
      conditionedVerts 1 eT2_1 = {v4, v1} ∧ conditioningSet 1 eT2_1 = {v3}) ∧
    (eT2_2 ∈ svineTable2.vine.edges ⟨1, by decide⟩ ∧
      conditionedVerts 1 eT2_2 = {v3, v2} ∧ conditioningSet 1 eT2_2 = {v1}) ∧
    (eT3_1 ∈ svineTable2.vine.edges ⟨2, by decide⟩ ∧
      conditionedVerts 2 eT3_1 = {v5, v1} ∧ conditioningSet 2 eT3_1 = {v4, v3}) ∧
    (eT3_2 ∈ svineTable2.vine.edges ⟨2, by decide⟩ ∧
      conditionedVerts 2 eT3_2 = {v4, v2} ∧ conditioningSet 2 eT3_2 = {v1, v3}) ∧
    (eT4_1 ∈ svineTable2.vine.edges ⟨3, by decide⟩ ∧
      conditionedVerts 3 eT4_1 = {v6, v1} ∧ conditioningSet 3 eT4_1 = {v4, v3, v5}) ∧
    (eT4_2 ∈ svineTable2.vine.edges ⟨3, by decide⟩ ∧
      conditionedVerts 3 eT4_2 = {v5, v2} ∧ conditioningSet 3 eT4_2 = {v1, v4, v3}) ∧
    (eT5_1 ∈ svineTable2.vine.edges ⟨4, by decide⟩ ∧
      conditionedVerts 4 eT5_1 = {v6, v2} ∧ conditioningSet 4 eT5_1 = {v1, v4, v3, v5}) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | exact mem_mVinePre_edges (by decide) _ _ 4 _ (by decide) rfl
    | exact mem_mVinePre_edges (by decide) _ _ 5 _ (by decide) rfl
    | ((repeat first | rw [conditionedVerts_def] | rw [conditioningSet_mk] |
        rw [completeUnion_succ] | rw [completeUnion_zero]); decide)

/-- Exact 9-node, 8-tree M-vine of `Fig:2` (`M-vine.png`). -/
def mvineFig2 : SVine 3 2 := mVineSVine 3 2 (by decide) (Equiv.refl (Fin 3))

/-- Tree 1 (`edges 0`) of `mvineFig2`: top row `((s,0),(s+1,0))` and vertical D-vines `0-1-2`. -/
theorem mvineFig2_tree0 :
    mvineFig2.vine.verts0.card = 9 ∧
      (∀ s : Fin 2, s(((s.1 : ℤ), (0 : Fin 3)), (((s.1 + 1 : ℕ) : ℤ), 0)) ∈
        mvineFig2.vine.edges ⟨0, by decide⟩) ∧
      (∀ (s : Fin 3) (j : Fin 2),
        s(((s.1 : ℤ), Fin.castSucc j), ((s.1 : ℤ), j.succ)) ∈
          mvineFig2.vine.edges ⟨0, by decide⟩) := by
  have h := mVinePre_tree0_edges (K := 3) (p := 2) (by decide) (Equiv.refl (Fin 3)) (by decide)
  exact ⟨by dsimp only [mvineFig2, mVineSVine, mVinePre]; rw [card_windowVerts],
    h.1, fun s j ↦ h.2 s j⟩

/-- Cross-sectional D-vine permutation `4-2-1-6-3-5` (`0`-indexed `![3, 1, 0, 5, 2, 4]`) of
`fig:vs3` (`Vine_structure_for_application.png`). -/
def fig3Perm : Equiv.Perm (Fin 6) where
  toFun := ![3, 1, 0, 5, 2, 4]
  invFun := ![2, 1, 4, 0, 5, 3]
  left_inv := by decide
  right_inv := by decide

/-- Full 36-node, 35-tree stationary M-vine of `fig:vs3` (`Vine_structure_for_application.png`). -/
def mvineFig3 : SVine 6 5 := mVineSVine 6 5 (by decide) fig3Perm

/-- Underlying 35-tree `PreVine` of `fig:vs3`. -/
def mvineFig3_tree1 : PreVine (ℤ × Fin 6) 35 := mvineFig3.vine

/-- The first tree (`levelGraph 0`) of `mvineFig3` is a tree on all 36 vertices. -/
theorem mvineFig3_tree0_isTree : (mvineFig3_tree1.levelGraph ⟨0, by decide⟩).IsTree :=
  mvineFig3.isRVine.isTree ⟨0, by decide⟩

/-- Tree 1 of `mvineFig3` has 36 vertices, top border `U_4` across periods `0..5`, and vertical
D-vines `4-2-1-6-3-5` at every period `0..5`. -/
theorem mvineFig3_tree1_edges :
    mvineFig3_tree1.verts0.card = 36 ∧
      (∀ s : Fin 5, s(((s.1 : ℤ), (3 : Fin 6)), (((s.1 + 1 : ℕ) : ℤ), 3)) ∈
        mvineFig3_tree1.edges ⟨0, by decide⟩) ∧
      (∀ (s : Fin 6) (j : Fin 5),
        s(((s.1 : ℤ), fig3Perm (Fin.castSucc j)), ((s.1 : ℤ), fig3Perm j.succ)) ∈
          mvineFig3_tree1.edges ⟨0, by decide⟩) := by
  have h := mVinePre_tree0_edges (K := 6) (p := 5) (by decide) fig3Perm (by decide)
  exact ⟨by dsimp only [mvineFig3_tree1, mvineFig3, mVineSVine, mVinePre]; rw [card_windowVerts],
    h.1, fun s j ↦ h.2 s j⟩

end Papers.arxiv_2508_11619
