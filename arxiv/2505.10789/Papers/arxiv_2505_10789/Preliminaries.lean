module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2505_10789.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Order.Interval.Finset.Fin

/-!
# Section 2: Preliminary Facts About Bandwidth and BFS Width

This module formalizes the preliminary claims, caterpillar bound, forward inequalities, and
treewidth-1 separation of Section 2 of `arXiv:2505.10789` (`main.tex:281-399`, with the
$\Theta(\sqrt{n})$ vs $\Theta(n)$ tree separation in `SqrtSeparation.lean`):

* `localDensity_le_bandwidth`: Local density lower bound $\mathbf{bw}(G) \ge D(G)$
  (Claim 2, `main.tex:288-290`).
* `degree_le_two_mul_bandwidth`, `ceil_maxDegree_div_two_le_bandwidth`: Degree lower bound
  $\mathbf{bw}(G) \ge \lceil \Delta / 2 \rceil$ (Claim 1, `main.tex:284-287`).
* `bfsWidth_le_of_isCaterpillarTree`: Every caterpillar tree with maximum degree $\Delta \ge 2$
  satisfies $\mathbf{bfsw}(G) \le 2(\Delta - 1)$ (`main.tex:302-312`).
* `layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one`, `bandwidth_le_two_mul_minBfsWidth_sub_one`,
  `bandwidth_le_two_mul_bfsWidth_sub_one`: Theorem `thm:forward`
  ($\mathbf{bw}(G) \le 2\mathbf{bfsw}_{\min}(G) - 1$, `main.tex:321-340`) and Corollary
  `cor:forward` ($\mathbf{bw}(G) \le 2\mathbf{bfsw}(G) - 1$, `main.tex:344-347`).
* `exists_graph_treewidth_one_bfsWidth_linear`: Star graph separation $\mathbf{tw}(G) = 1$,
  $\mathbf{bfsw}(G) = n - 1$, $\mathbf{bfsw}_{\min}(G) = n - 2$ for $n \ge 3$ (`main.tex:387-398`).
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

section BandwidthLowerBounds

variable {V : Type*}

/-- Every excluded distance-`d` neighborhood has size at most `2 * d * bandwidth G`. -/
theorem ncard_closedBallExcl_le_two_mul_mul_bandwidth [Finite V] (G : SimpleGraph V)
    (v : V) (d : ℕ) : (closedBallExcl G v d).ncard ≤ 2 * d * bandwidth G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨π, hπ⟩ := exists_layoutBandwidth_eq_bandwidth G
  let b := bandwidth G
  let n := Fintype.card V
  let S : Finset V := (closedBallExcl G v d).toFinset
  have hS : (closedBallExcl G v d).ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    simp [S]
  rw [hS]
  let L : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    j.val < (π v).val ∧ (π v).val - j.val ≤ d * b
  let R : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    (π v).val < j.val ∧ j.val - (π v).val ≤ d * b
  have hS_sub : S.image π ⊆ L ∪ R := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
    have hmem : u ≠ v ∧ G.edist v u ≤ (d : ℕ∞) := by simpa [S] using hu
    have hdist : Int.natAbs (((π v).val : ℤ) - ((π u).val : ℤ)) ≤ d * b := by
      simpa [b, hπ] using natAbs_sub_le_mul_layoutBandwidth_of_edist_le π hmem.2
    have hne : (π u).val ≠ (π v).val := fun heq ↦ hmem.1 (π.injective (Fin.ext heq))
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by omega⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by omega⟩)
  have hL_card : L.card ≤ d * b := by
    have hinj : Set.InjOn (fun j : Fin n ↦ (π v).val - j.val) (L : Set (Fin n)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Fin.ext (by omega)
    have hmaps : Set.MapsTo (fun j : Fin n ↦ (π v).val - j.val) (L : Set (Fin n))
        (Finset.Icc 1 (d * b) : Set ℕ) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      dsimp only
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, hx'.2⟩
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp)
  have hR_card : R.card ≤ d * b := by
    have hinj : Set.InjOn (fun j : Fin n ↦ j.val - (π v).val) (R : Set (Fin n)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Fin.ext (by omega)
    have hmaps : Set.MapsTo (fun j : Fin n ↦ j.val - (π v).val) (R : Set (Fin n))
        (Finset.Icc 1 (d * b) : Set ℕ) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      dsimp only
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, hx'.2⟩
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by simp)
  have hcard_img : S.card = (S.image π).card :=
    (Finset.card_image_of_injective S π.injective).symm
  have hle : (S.image π).card ≤ L.card + R.card :=
    (Finset.card_le_card hS_sub).trans (Finset.card_union_le L R)
  have h2db : 2 * d * b = d * b + d * b := by ring
  change S.card ≤ 2 * d * b
  omega

/-- **Claim 2 (Local density lower bound, `main.tex:288-290`)**: For every finite graph `G`,
$\mathbf{bw}(G) \ge D(G) = \max_{v \in V, d \ge 1} \lceil |N(v, d)| / (2d) \rceil$. -/
theorem localDensity_le_bandwidth [Fintype V] (G : SimpleGraph V) :
    localDensity G ≤ bandwidth G := by
  rw [localDensity_le_iff]
  intro v d hd
  have h := ncard_closedBallExcl_le_two_mul_mul_bandwidth G v d
  rw [Nat.ceil_le]
  have hdq : (0 : ℚ) < 2 * (d : ℚ) := by positivity
  rw [div_le_iff₀ hdq]
  have hq : ((closedBallExcl G v d).ncard : ℚ) ≤ (2 * d * bandwidth G : ℕ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

/-- Every vertex degree is at most `2 * bandwidth G`. -/
theorem degree_le_two_mul_bandwidth [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v ≤ 2 * bandwidth G := by
  have h := ncard_closedBallExcl_le_two_mul_mul_bandwidth G v 1
  rw [closedBallExcl_one, ncard_neighborSet] at h
  omega

/-- **Claim 1 (Degree lower bound, `main.tex:284-287`)**: For every finite graph `G`,
$\mathbf{bw}(G) \ge \lceil \Delta / 2 \rceil$, deduced from `localDensity_le_bandwidth` at
`d = 1`. -/
theorem ceil_maxDegree_div_two_le_bandwidth [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ⌈(G.maxDegree : ℚ) / 2⌉₊ ≤ bandwidth G := by
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have h1 := (localDensity_le_iff.mp (localDensity_le_bandwidth G)) v 1 le_rfl
    rw [closedBallExcl_one, ncard_neighborSet] at h1
    rw [hv]
    simpa using h1
  · have hsub : Subsingleton V := ⟨fun a _ ↦ (hV ⟨a⟩).elim⟩
    rw [G.maxDegree_of_subsingleton]
    simp

/-- Integer-arithmetic form of Claim 1: `G.maxDegree ≤ 2 * bandwidth G`. -/
theorem maxDegree_le_two_mul_bandwidth [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.maxDegree ≤ 2 * bandwidth G :=
  G.maxDegree_le_of_forall_degree_le _ (degree_le_two_mul_bandwidth G)

end BandwidthLowerBounds

section CaterpillarTheorem

variable {V : Type*}

private lemma exists_subpath_getVert {G : SimpleGraph V} {u w : V} (p : G.Walk u w)
    (hp : p.IsPath) : ∀ {a b : ℕ} {va vb : V}, a ≤ b → b ≤ p.length →
      p.getVert a = va → p.getVert b = vb →
      ∃ q : G.Walk va vb,
        q.IsPath ∧ q.length = b - a ∧ ∀ z ∈ q.support, z ∈ p.support := by
  induction p with
  | nil =>
    intro a b va vb hab hb hva hvb
    simp only [Walk.length_nil] at hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [Walk.getVert_zero] at hva hvb
    subst hva; subst hvb
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun z hz ↦ hz⟩
  | @cons x y z hadj p' ih =>
    intro a b va vb hab hb hva hvb
    have hp' : p'.IsPath := hp.of_cons
    have hx_not : x ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    cases a with
    | zero =>
      rw [Walk.getVert_zero] at hva
      subst hva
      cases b with
      | zero =>
        rw [Walk.getVert_zero] at hvb
        subst hvb
        exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun v hv ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hv
          subst hv; exact Walk.start_mem_support _⟩
      | succ b' =>
        rw [Walk.getVert_cons_succ] at hvb
        obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
          ih hp' (a := 0) (b := b') (va := y) (vb := vb) (Nat.zero_le b')
            (by simp only [Walk.length_cons] at hb; omega) (Walk.getVert_zero p') hvb
        have hx_not_q : x ∉ q.support := fun hmem ↦ hx_not (hq_sub x hmem)
        refine ⟨Walk.cons hadj q, hq_path.cons hx_not_q,
          by simp only [Walk.length_cons, hq_len]; omega, fun v hv ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hv ⊢
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · exact Or.inr (hq_sub v hv')
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [Walk.getVert_cons_succ] at hva hvb
        obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
          ih hp' (a := a') (b := b') (by omega)
            (by simp only [Walk.length_cons] at hb; omega) hva hvb
        refine ⟨q, hq_path, by rw [hq_len]; omega, fun v hv ↦ ?_⟩
        rw [Walk.support_cons, List.mem_cons]
        exact Or.inr (hq_sub v hv)

private lemma edist_getVert_eq_sub_of_isTree {G : SimpleGraph V} (hT : G.IsTree)
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) {a b : ℕ}
    (ha : a ≤ p.length) (hb : b ≤ p.length) :
    G.edist (p.getVert a) (p.getVert b) = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℕ∞) := by
  rcases le_total a b with hab | hba
  · obtain ⟨q, hq_path, hq_len, _⟩ := exists_subpath_getVert p hp hab hb rfl rfl
    rw [edist_eq_length_of_isPath_of_isTree hT hq_path, hq_len]
    congr 1; omega
  · obtain ⟨q, hq_path, hq_len, _⟩ := exists_subpath_getVert p hp hba ha rfl rfl
    rw [G.edist_comm, edist_eq_length_of_isPath_of_isTree hT hq_path, hq_len]
    congr 1; omega

private lemma ncard_bfsLayer_le_of_mem_central_path [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {u w : V} {p : G.Walk u w} (hp : p.IsPath)
    (hcov : ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y)
    (hΔ : 2 ≤ G.maxDegree) {r : V} (hr : r ∈ p.support) (i : ℕ) :
    (bfsLayer G r i).ncard ≤ 2 * (G.maxDegree - 1) := by
  classical
  cases i with
  | zero =>
    rw [bfsLayer_zero, Set.ncard_singleton]
    omega
  | succ m =>
    cases m with
    | zero =>
      have hsub : bfsLayer G r 1 ⊆ G.neighborSet r := by
        intro x hx
        rw [mem_bfsLayer_iff, Nat.cast_one] at hx
        exact edist_eq_one_iff_adj.mp hx
      have hle : (bfsLayer G r 1).ncard ≤ G.degree r := by
        rw [← ncard_neighborSet]
        exact Set.ncard_le_ncard hsub
      have hdeg := G.degree_le_maxDegree r
      change (bfsLayer G r 1).ncard ≤ 2 * (G.maxDegree - 1)
      omega
    | succ k =>
      let S : Set V := {y : V | y ∈ p.support ∧ G.edist r y = ((k + 1 : ℕ) : ℕ∞)}
      obtain ⟨idx0, hidx0_le, hidx0_eq⟩ : ∃ idx0 ≤ p.length, p.getVert idx0 = r := by
        obtain ⟨idx0, hlt, heq⟩ := List.getElem_of_mem hr
        have hlen : p.support.length = p.length + 1 := Walk.length_support p
        refine ⟨idx0, by omega, ?_⟩
        rw [← Walk.getVert_eq_support_getElem p (by omega)] at heq
        exact heq
      have hS_card : S.ncard ≤ 2 := by
        let Tset : Finset ℕ := {idx0 + (k + 1), idx0 - (k + 1)}
        have hS_sub : S.toFinset ⊆ Tset.image p.getVert := by
          intro y hy
          have hy' : y ∈ p.support ∧ G.edist r y = ((k + 1 : ℕ) : ℕ∞) := by simpa [S] using hy
          obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hy'.1
          have hlen : p.support.length = p.length + 1 := Walk.length_support p
          have hgv : p.getVert idx = y := by
            rw [← Walk.getVert_eq_support_getElem p (by omega)] at heq
            exact heq
          have hed := edist_getVert_eq_sub_of_isTree hT hp hidx0_le (by omega : idx ≤ p.length)
          rw [hidx0_eq, hgv, hy'.2, Nat.cast_inj] at hed
          refine Finset.mem_image.mpr ⟨idx, ?_, hgv⟩
          simp only [Tset, Finset.mem_insert, Finset.mem_singleton]
          omega
        have h1 : S.ncard = S.toFinset.card := by
          rw [← Set.ncard_coe_finset]; simp
        rw [h1]
        exact (Finset.card_le_card hS_sub).trans
          ((Finset.card_image_le).trans (Finset.card_le_two))
      have hcover : bfsLayer G r (k + 2) ⊆
          ⋃ y ∈ S, (G.neighborSet y ∩ bfsLayer G r (k + 2)) := by
        intro x hx
        have hx' : G.edist r x = ((k + 2 : ℕ) : ℕ∞) := mem_bfsLayer_iff.mp hx
        obtain ⟨y, hyx, hry⟩ := G.exists_adj_edist_eq_of_edist_eq_add_one hx'
        obtain ⟨z, hzy, hrz⟩ := G.exists_adj_edist_eq_of_edist_eq_add_one hry
        have hzx : z ≠ x := by
          intro heq
          subst heq
          rw [hrz] at hx'
          have : k = k + 2 := Nat.cast_injective hx'
          omega
        have hdeg_y : 2 ≤ G.degree y := by
          have hsub2 : ({z, x} : Finset V) ⊆ G.neighborFinset y := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rw [mem_neighborFinset]
            rcases ha with rfl | rfl
            · exact hzy.symm
            · exact hyx
          have hcard2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hzx, card_neighborFinset_eq_degree] at hcard2
          exact hcard2
        have hy_supp : y ∈ p.support :=
          mem_central_path_of_two_le_degree hT hcov hdeg_y
        exact Set.mem_iUnion₂.mpr ⟨y, ⟨hy_supp, hry⟩, hyx, hx⟩
      have hchild : ∀ y ∈ S, (G.neighborSet y ∩ bfsLayer G r (k + 2)).ncard ≤ G.maxDegree - 1 := by
        intro y hy
        obtain ⟨z, hzy, hrz⟩ := G.exists_adj_edist_eq_of_edist_eq_add_one hy.2
        have hz_mem : z ∈ G.neighborSet y := hzy.symm
        have hz_not : z ∉ bfsLayer G r (k + 2) := by
          intro hzx
          rw [mem_bfsLayer_iff, hrz, Nat.cast_inj] at hzx
          omega
        have hsub : G.neighborSet y ∩ bfsLayer G r (k + 2) ⊆ (G.neighborSet y) \ {z} := by
          intro a ⟨ha1, ha2⟩
          exact ⟨ha1, fun h ↦ hz_not ((Set.mem_singleton_iff.mp h) ▸ ha2)⟩
        have hle1 : (G.neighborSet y ∩ bfsLayer G r (k + 2)).ncard ≤
            ((G.neighborSet y) \ {z}).ncard := Set.ncard_le_ncard hsub
        have hdiff : ((G.neighborSet y) \ {z}).ncard = (G.neighborSet y).ncard - 1 := by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hz_mem) (Set.toFinite _),
            Set.ncard_singleton]
        rw [hdiff, ncard_neighborSet] at hle1
        have hdeg := G.degree_le_maxDegree y
        omega
      have hfin : (bfsLayer G r (k + 2)).ncard ≤
          ∑ y ∈ S.toFinset, (G.neighborSet y ∩ bfsLayer G r (k + 2)).ncard := by
        have hsub_fin : (bfsLayer G r (k + 2)).toFinset ⊆
            S.toFinset.biUnion fun y ↦ (G.neighborSet y ∩ bfsLayer G r (k + 2)).toFinset := by
          intro x hx
          have hx' : x ∈ bfsLayer G r (k + 2) := (Set.mem_toFinset).mp hx
          obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hx')
          exact Finset.mem_biUnion.mpr ⟨y, (Set.mem_toFinset).mpr hy, (Set.mem_toFinset).mpr hxy⟩
        have h1 : (bfsLayer G r (k + 2)).ncard = (bfsLayer G r (k + 2)).toFinset.card := by
          rw [← Set.ncard_coe_finset]; simp
        rw [h1]
        refine (Finset.card_le_card hsub_fin).trans ((Finset.card_biUnion_le).trans ?_)
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [← Set.ncard_coe_finset]; simp
      have hsum : ∑ y ∈ S.toFinset, (G.neighborSet y ∩ bfsLayer G r (k + 2)).ncard ≤
          S.toFinset.card * (G.maxDegree - 1) := by
        calc ∑ y ∈ S.toFinset, (G.neighborSet y ∩ bfsLayer G r (k + 2)).ncard
            ≤ ∑ _y ∈ S.toFinset, (G.maxDegree - 1) :=
              Finset.sum_le_sum fun y hy ↦ hchild y ((Set.mem_toFinset).mp hy)
          _ = S.toFinset.card * (G.maxDegree - 1) := by simp
      have hSc : S.toFinset.card ≤ 2 := by
        have : S.ncard = S.toFinset.card := by rw [← Set.ncard_coe_finset]; simp
        omega
      exact hfin.trans (hsum.trans (Nat.mul_le_mul_right _ hSc))

/-- **Theorem (Caterpillar BFS width, `main.tex:302-312`)**: If `G` is a caterpillar tree with
maximum degree $\Delta \ge 2$, then $\mathbf{bfsw}(G) \le 2(\Delta - 1)$. -/
theorem bfsWidth_le_of_isCaterpillarTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcat : IsCaterpillarTree G) (hΔ : 2 ≤ G.maxDegree) :
    bfsWidth G ≤ 2 * (G.maxDegree - 1) := by
  classical
  rcases isCaterpillarTree_iff.mp hcat with ⟨hT, u, w, p, hp, hcov⟩
  rw [bfsWidth_le_iff]
  intro v i
  by_cases hv : v ∈ p.support
  · exact ncard_bfsLayer_le_of_mem_central_path hT hp hcov hΔ hv i
  · obtain ⟨r, hr, hvr⟩ := (hcov v).resolve_left hv
    have hdeg_v_lt : G.degree v < 2 := by
      by_contra hge
      exact hv (mem_central_path_of_two_le_degree hT hcov (Nat.le_of_not_lt hge))
    have huniq_nbr : ∀ x : V, G.Adj v x → x = r := by
      intro x hvx
      by_contra hxr
      have hsub : ({x, r} : Finset V) ⊆ G.neighborFinset v := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [mem_neighborFinset]
        rcases ha with rfl | rfl
        · exact hvx
        · exact hvr
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hxr, card_neighborFinset_eq_degree] at hcard
      omega
    cases i with
    | zero =>
      rw [bfsLayer_zero, Set.ncard_singleton]; omega
    | succ m =>
      have hsub : bfsLayer G v (m + 1) ⊆ bfsLayer G r m := by
        intro x hx
        rw [mem_bfsLayer_iff] at hx ⊢
        obtain ⟨q, hq⟩ := G.exists_walk_of_edist_eq_coe hx
        cases q with
        | nil => simp at hq
        | @cons _ b _ hvb q' =>
          have hbr : b = r := huniq_nbr b hvb
          subst b
          have hle : G.edist r x ≤ (m : ℕ∞) := by
            have : q'.length = m := by simp at hq; omega
            exact (G.edist_le q').trans_eq (by rw [this])
          have hge : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist r x + 1 := by
            rw [← hx]
            exact hvr.edist_le_edist_add_one x
          cases hed : G.edist r x with
          | top => rw [hed] at hle; exact absurd hle (by simp)
          | coe d =>
            rw [hed] at hle hge
            have hd1 : d ≤ m := Nat.cast_le.mp hle
            have hd2 : m + 1 ≤ d + 1 := by exact_mod_cast hge
            have : d = m := by omega
            subst this; rfl
      exact (Set.ncard_le_ncard hsub).trans
        (ncard_bfsLayer_le_of_mem_central_path hT hp hcov hΔ hr m)

end CaterpillarTheorem

section ForwardInequality

variable {V : Type*}

/-- Any forward BFS-layering layout from `v` on a connected graph `G` has layout bandwidth at
most `2 * bfsWidthFrom G v - 1` (key step of `thm:forward` and `thm:cm-bfsw`,
`main.tex:325-340`, `main.tex:840`). -/
theorem layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsBfsLayeringLayout G v π) :
    layoutBandwidth G π ≤ 2 * bfsWidthFrom G v - 1 := by
  classical
  rw [layoutBandwidth_le_iff]
  intro u w hadj
  have hbound : ∀ ⦃a b : V⦄, G.Adj a b → (π a).val ≤ (π b).val →
      (π b).val - (π a).val ≤ 2 * bfsWidthFrom G v - 1 := by
    intro a b hab hle
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr (hG v a))
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr (hG v b))
    have hij_le : i ≤ j := by
      have hed := hπ.edist_le_of_le (Fin.le_iff_val_le_val.mpr hle)
      rw [← hi, ← hj] at hed
      exact Nat.cast_le.mp hed
    have hdiff := natAbs_sub_le_one_of_adj_bfsLayer hab
      (mem_bfsLayer_iff.mpr hi.symm) (mem_bfsLayer_iff.mpr hj.symm)
    have hsub : (Finset.Icc (π a) (π b)).image π.symm ⊆
        (bfsLayer G v i).toFinset ∪ (bfsLayer G v j).toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
      rw [Finset.mem_Icc] at hidx
      have h1 : G.edist v a ≤ G.edist v (π.symm idx) := by
        simpa using hπ.edist_le_of_le (u := a) (w := π.symm idx) (by simpa using hidx.1)
      have h2 : G.edist v (π.symm idx) ≤ G.edist v b := by
        simpa using hπ.edist_le_of_le (u := π.symm idx) (w := b) (by simpa using hidx.2)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
        (edist_ne_top_iff_reachable.mpr (hG v (π.symm idx)))
      rw [← hi, ← hm, Nat.cast_le] at h1
      rw [← hj, ← hm, Nat.cast_le] at h2
      rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset, mem_bfsLayer_iff, mem_bfsLayer_iff]
      have : m = i ∨ m = j := by omega
      rcases this with rfl | rfl
      · exact Or.inl hm.symm
      · exact Or.inr hm.symm
    have hcard_Icc : ((Finset.Icc (π a) (π b)).image π.symm).card =
        (π b).val - (π a).val + 1 := by
      rw [Finset.card_image_of_injective _ π.symm.injective, Fin.card_Icc]
      omega
    have hcard_union : ((bfsLayer G v i).toFinset ∪ (bfsLayer G v j).toFinset).card ≤
        2 * bfsWidthFrom G v := by
      refine (Finset.card_union_le _ _).trans ?_
      have hi_le : (bfsLayer G v i).toFinset.card ≤ bfsWidthFrom G v := by
        have := ncard_bfsLayer_le_bfsWidthFrom G v i
        rwa [Set.ncard_eq_toFinset_card'] at this
      have hj_le : (bfsLayer G v j).toFinset.card ≤ bfsWidthFrom G v := by
        have := ncard_bfsLayer_le_bfsWidthFrom G v j
        rwa [Set.ncard_eq_toFinset_card'] at this
      omega
    have hle_card := Finset.card_le_card hsub
    rw [hcard_Icc] at hle_card
    omega
  rcases le_total (π u).val (π w).val with hle | hle
  · have h := hbound hadj hle
    omega
  · have h := hbound hadj.symm hle
    omega

/-- Any reverse BFS-layering layout from `v` on a connected graph `G` also has layout bandwidth
at most `2 * bfsWidthFrom G v - 1`. -/
theorem layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one_of_rev [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) {n : ℕ} {π : V ≃ Fin n}
    (hπ : IsReverseBfsLayeringLayout G v π) :
    layoutBandwidth G π ≤ 2 * bfsWidthFrom G v - 1 := by
  rw [← layoutBandwidth_rev]
  exact layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one hG v hπ.rev

/-- **Theorem `thm:forward` (`main.tex:321-340`)**: For any connected finite graph `G`,
$\mathbf{bw}(G) \le 2\mathbf{bfsw}_{\min}(G) - 1$. -/
theorem bandwidth_le_two_mul_minBfsWidth_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : bandwidth G ≤ 2 * minBfsWidth G - 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := exists_bfsWidthFrom_eq_minBfsWidth G
  obtain ⟨π, hπ⟩ := exists_isBfsLayeringLayout G v
  calc bandwidth G ≤ layoutBandwidth G π := bandwidth_le_layoutBandwidth G π
    _ ≤ 2 * bfsWidthFrom G v - 1 := layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one hG v hπ
    _ = 2 * minBfsWidth G - 1 := by rw [hv]

/-- **Corollary `cor:forward` (`main.tex:344-347`)**: For any finite graph `G` (connected or
disconnected), $\mathbf{bw}(G) \le 2\mathbf{bfsw}(G) - 1$. -/
theorem bandwidth_le_two_mul_bfsWidth_sub_one [Fintype V] (G : SimpleGraph V) :
    bandwidth G ≤ 2 * bfsWidth G - 1 := by
  classical
  have hsurj : Function.Surjective G.connectedComponentMk := fun C ↦
    ⟨C.nonempty_supp.some, (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mp
      C.nonempty_supp.some_mem⟩
  have hfinC : Finite G.ConnectedComponent := Finite.of_surjective _ hsurj
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let rep : G.ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
  have hrep : ∀ C : G.ConnectedComponent, rep C ∈ C.supp := fun C ↦ C.nonempty_supp.some_mem
  have hrep_comp : ∀ C : G.ConnectedComponent, G.connectedComponentMk (rep C) = C := fun C ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff C (rep C)).mp (hrep C)
  let eC : G.ConnectedComponent ≃ Fin (Fintype.card G.ConnectedComponent) := Fintype.equivFin _
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → Fin (Fintype.card G.ConnectedComponent) ×ₗ (ℕ∞ ×ₗ Fin (Fintype.card V)) :=
    fun u ↦ toLex (eC (G.connectedComponentMk u),
      toLex (G.edist (rep (G.connectedComponentMk u)) u, eV u))
  have hkey_inj : Function.Injective key := fun a b hab ↦
    eV.injective (congrArg (fun p ↦ (ofLex (ofLex p).2).2) hab)
  let S := Finset.univ.image key
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let e1 : V ≃ S :=
    { toFun := fun u ↦ ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ u : V, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property
          exact ⟨u, hu⟩
        hy.choose
      left_inv := fun u ↦ by
        have hy : ∃ u' : V, key u' = key u := ⟨u, rfl⟩
        exact hkey_inj hy.choose_spec
      right_inv := fun y ↦ by
        have hy : ∃ u : V, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property
          exact ⟨u, hu⟩
        exact Subtype.ext hy.choose_spec }
  let π : V ≃ Fin (Fintype.card V) := e1.trans (S.orderIsoOfFin hScard).symm.toEquiv
  have hπ_mono : ∀ ⦃x y : V⦄, π x ≤ π y → key x ≤ key y := by
    intro x y hle
    exact (S.orderIsoOfFin hScard).symm.le_iff_le.mp hle
  refine (bandwidth_le_layoutBandwidth G π).trans ?_
  rw [layoutBandwidth_le_iff]
  intro u w hadj
  have hbound : ∀ ⦃a b : V⦄, G.Adj a b → (π a).val ≤ (π b).val →
      (π b).val - (π a).val ≤ 2 * bfsWidth G - 1 := by
    intro a b hab hle
    let C := G.connectedComponentMk a
    have hCb : G.connectedComponentMk b = C :=
      (SimpleGraph.ConnectedComponent.eq.mpr hab.reachable).symm
    let r := rep C
    have hreach_a : G.Reachable r a :=
      SimpleGraph.ConnectedComponent.eq.mp (hrep_comp C)
    have hreach_b : G.Reachable r b := hreach_a.trans hab.reachable
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr hreach_a)
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr hreach_b)
    have hka_le_kb : key a ≤ key b := hπ_mono (Fin.le_iff_val_le_val.mpr hle)
    have hij_le : i ≤ j := by
      have hfirst : (ofLex (key a)).1 = (ofLex (key b)).1 := by simp [key, C, hCb]
      have h2 := Prod.Lex.le_iff.mp hka_le_kb
      rcases h2 with hlt | ⟨_, h2'⟩
      · exact absurd hfirst hlt.ne
      · have h3 := Prod.Lex.le_iff.mp h2'
        rcases h3 with hlt2 | ⟨heq2, _⟩
        · have : G.edist r a < G.edist r b := by simpa [key, r, C, hCb] using hlt2
          rw [← hi, ← hj] at this
          exact (Nat.cast_lt.mp this).le
        · have : G.edist r a = G.edist r b := by simpa [key, r, C, hCb] using heq2
          rw [← hi, ← hj] at this
          exact (Nat.cast_inj.mp this).le
    have hdiff := natAbs_sub_le_one_of_adj_bfsLayer hab
      (mem_bfsLayer_iff.mpr hi.symm) (mem_bfsLayer_iff.mpr hj.symm)
    have hsub : (Finset.Icc (π a) (π b)).image π.symm ⊆
        (bfsLayer G r i).toFinset ∪ (bfsLayer G r j).toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
      rw [Finset.mem_Icc] at hidx
      let z := π.symm idx
      have hk1 : key a ≤ key z := hπ_mono (by simpa [z] using hidx.1)
      have hk2 : key z ≤ key b := hπ_mono (by simpa [z] using hidx.2)
      have hCz_le1 : eC C ≤ eC (G.connectedComponentMk z) := by
        rcases Prod.Lex.le_iff.mp hk1 with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hCz_le2 : eC (G.connectedComponentMk z) ≤ eC C := by
        rcases Prod.Lex.le_iff.mp hk2 with h | ⟨h, _⟩
        · simpa [key, C, hCb] using h.le
        · simpa [key, C, hCb] using h.le
      have hCz : G.connectedComponentMk z = C := eC.injective (le_antisymm hCz_le2 hCz_le1)
      have hed1 : G.edist r a ≤ G.edist r z := by
        rcases Prod.Lex.le_iff.mp hk1 with h | ⟨_, h⟩
        · exact absurd (by simp [key, C, hCz] : (ofLex (key a)).1 = (ofLex (key z)).1) h.ne
        · rcases Prod.Lex.le_iff.mp h with h' | ⟨h', _⟩
          · simpa [key, r, C, hCz] using h'.le
          · simpa [key, r, C, hCz] using h'.le
      have hed2 : G.edist r z ≤ G.edist r b := by
        rcases Prod.Lex.le_iff.mp hk2 with h | ⟨_, h⟩
        · exact absurd (by simp [key, C, hCz, hCb] : (ofLex (key z)).1 = (ofLex (key b)).1) h.ne
        · rcases Prod.Lex.le_iff.mp h with h' | ⟨h', _⟩
          · simpa [key, r, C, hCz, hCb] using h'.le
          · simpa [key, r, C, hCz, hCb] using h'.le
      have hreach_z : G.Reachable r z :=
        SimpleGraph.ConnectedComponent.eq.mp ((hrep_comp C).trans hCz.symm)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr hreach_z)
      rw [← hi, ← hm, Nat.cast_le] at hed1
      rw [← hj, ← hm, Nat.cast_le] at hed2
      rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset, mem_bfsLayer_iff, mem_bfsLayer_iff]
      have : m = i ∨ m = j := by omega
      rcases this with rfl | rfl
      · exact Or.inl hm.symm
      · exact Or.inr hm.symm
    have hcard_Icc : ((Finset.Icc (π a) (π b)).image π.symm).card =
        (π b).val - (π a).val + 1 := by
      rw [Finset.card_image_of_injective _ π.symm.injective, Fin.card_Icc]
      omega
    have hcard_union : ((bfsLayer G r i).toFinset ∪ (bfsLayer G r j).toFinset).card ≤
        2 * bfsWidth G := by
      refine (Finset.card_union_le _ _).trans ?_
      have hi_le : (bfsLayer G r i).toFinset.card ≤ bfsWidth G := by
        have := ncard_bfsLayer_le_bfsWidth G r i
        rwa [Set.ncard_eq_toFinset_card'] at this
      have hj_le : (bfsLayer G r j).toFinset.card ≤ bfsWidth G := by
        have := ncard_bfsLayer_le_bfsWidth G r j
        rwa [Set.ncard_eq_toFinset_card'] at this
      omega
    have hle_card := Finset.card_le_card hsub
    rw [hcard_Icc] at hle_card
    omega
  rcases le_total (π u).val (π w).val with hle | hle
  · have h := hbound hadj hle; omega
  · have h := hbound hadj.symm hle; omega

end ForwardInequality

section TreewidthStarSeparation

/-- **Theorem (Treewidth `1` vs linear BFS width, `main.tex:387-398`)**: For every `n ≥ 3`,
the `n`-vertex star graph `starGraph (0 : Fin n)` has treewidth `1`, BFS width `n - 1`, and
minimum BFS width `n - 2`. -/
theorem exists_graph_treewidth_one_bfsWidth_linear (n : ℕ) (hn : 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      G.treewidth = 1 ∧ bfsWidth G = n - 1 ∧ minBfsWidth G = n - 2 := by
  let r : Fin n := ⟨0, by omega⟩
  let G : SimpleGraph (Fin n) := SimpleGraph.starGraph r
  have htw_le : G.treewidth ≤ 1 :=
    SimpleGraph.treewidth_le_one_iff.mpr (SimpleGraph.isAcyclic_starGraph r)
  have hne_bot : G ≠ ⊥ := by
    intro hbot
    have hadj : G.Adj r ⟨1, by omega⟩ := SimpleGraph.starGraph_center_adj (by
      intro h; have := congrArg Fin.val h; dsimp [r] at this; omega)
    rw [hbot] at hadj
    exact hadj
  have htw_ne0 : G.treewidth ≠ 0 := by
    intro h0
    exact hne_bot (SimpleGraph.treewidth_eq_zero_iff.mp h0)
  have htw : G.treewidth = 1 := by omega
  have hL1_r : bfsLayer G r 1 = {u : Fin n | u ≠ r} := by
    ext u
    simp only [mem_bfsLayer_iff, Nat.cast_one, Set.mem_ofPred_eq]
    rw [edist_eq_one_iff_adj, SimpleGraph.starGraph_adj_center_iff]
    exact ne_comm
  have hLge2_r : ∀ i, 2 ≤ i → bfsLayer G r i = ∅ := by
    intro i hi
    ext u
    simp only [mem_bfsLayer_iff, Set.mem_empty_iff_false, iff_false]
    intro hed
    by_cases hur : u = r
    · subst hur
      rw [G.edist_self] at hed
      have : (0 : ℕ) = i := Nat.cast_injective hed
      omega
    · have hadj : G.Adj r u := SimpleGraph.starGraph_center_adj (Ne.symm hur)
      have hle : G.edist r u ≤ 1 := by simpa using G.edist_le (Walk.cons hadj Walk.nil)
      rw [hed] at hle
      have : i ≤ 1 := Nat.cast_le.mp hle
      omega
  have hcard_L1_r : (bfsLayer G r 1).ncard = n - 1 := by
    rw [hL1_r]
    have hcompl : {u : Fin n | u ≠ r} = Set.univ \ {r} := by ext u; simp
    rw [hcompl, Set.ncard_sdiff (Set.subset_univ {r}) (Set.toFinite _), Set.ncard_univ,
      Nat.card_fin, Set.ncard_singleton]
  have hbfsw_r : bfsWidthFrom G r = n - 1 := by
    apply le_antisymm
    · rw [bfsWidthFrom_le_iff]
      intro i
      rcases i with _ | _ | k
      · rw [bfsLayer_zero, Set.ncard_singleton]; omega
      · rw [hcard_L1_r]
      · rw [hLge2_r (k + 2) (by omega), Set.ncard_empty]; exact Nat.zero_le _
    · rw [← hcard_L1_r]
      exact ncard_bfsLayer_le_bfsWidthFrom G r 1
  have hbfsw_leaf : ∀ w : Fin n, w ≠ r → bfsWidthFrom G w = n - 2 := by
    intro w hwr
    have hL1_w : bfsLayer G w 1 = {r} := by
      ext u
      simp only [mem_bfsLayer_iff, Nat.cast_one, Set.mem_singleton_iff]
      rw [edist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
      constructor
      · rintro ⟨_, hw | hu⟩
        · exact absurd hw hwr
        · exact hu
      · rintro rfl
        exact ⟨hwr, Or.inr rfl⟩
    have hL2_w : bfsLayer G w 2 = {u : Fin n | u ≠ w ∧ u ≠ r} := by
      ext u
      simp only [mem_bfsLayer_iff, Set.mem_ofPred_eq]
      constructor
      · intro hed
        refine ⟨fun huw ↦ ?_, fun hur ↦ ?_⟩
        · subst huw; rw [G.edist_self] at hed
          have : (0 : ℕ) = 2 := Nat.cast_injective hed; omega
        · subst hur
          have hadj : G.Adj w r := SimpleGraph.starGraph_center_adj' (Ne.symm hwr)
          have hle : G.edist w r ≤ 1 := by simpa using G.edist_le (Walk.cons hadj Walk.nil)
          rw [hed] at hle
          have : 2 ≤ 1 := Nat.cast_le.mp hle; omega
      · rintro ⟨huw, hur⟩
        have hw_r : G.Adj w r := SimpleGraph.starGraph_center_adj' (Ne.symm hwr)
        have hr_u : G.Adj r u := SimpleGraph.starGraph_center_adj (Ne.symm hur)
        have hle : G.edist w u ≤ 2 := by
          simpa using G.edist_le (Walk.cons hw_r (Walk.cons hr_u Walk.nil))
        have hne0 : G.edist w u ≠ 0 := fun h0 ↦ huw (edist_eq_zero_iff.mp h0).symm
        have hne1 : G.edist w u ≠ 1 := fun h1 ↦ by
          have hadj := edist_eq_one_iff_adj.mp h1
          rw [SimpleGraph.starGraph_adj] at hadj
          exact hadj.2.elim hwr hur
        cases hed : G.edist w u with
        | top => rw [hed] at hle; exact absurd hle (by decide)
        | coe m =>
          rw [hed] at hle hne0 hne1
          have hm2 : m ≤ 2 := Nat.cast_le.mp hle
          have hm0 : m ≠ 0 := fun h ↦ by subst h; exact hne0 rfl
          have hm1 : m ≠ 1 := fun h ↦ by subst h; exact hne1 rfl
          have hm : m = 2 := by omega
          subst hm; rfl
    have hLge3_w : ∀ i, 3 ≤ i → bfsLayer G w i = ∅ := by
      intro i hi
      ext u
      simp only [mem_bfsLayer_iff, Set.mem_empty_iff_false, iff_false]
      intro hed
      by_cases huw : u = w
      · subst huw; rw [G.edist_self] at hed
        have : (0 : ℕ) = i := Nat.cast_injective hed; omega
      · by_cases hur : u = r
        · subst hur
          have hadj : G.Adj w r := SimpleGraph.starGraph_center_adj' (Ne.symm hwr)
          have hle : G.edist w r ≤ 1 := by simpa using G.edist_le (Walk.cons hadj Walk.nil)
          rw [hed] at hle; have : i ≤ 1 := Nat.cast_le.mp hle; omega
        · have hw_r : G.Adj w r := SimpleGraph.starGraph_center_adj' (Ne.symm hwr)
          have hr_u : G.Adj r u := SimpleGraph.starGraph_center_adj (Ne.symm hur)
          have hle : G.edist w u ≤ 2 := by
            simpa using G.edist_le (Walk.cons hw_r (Walk.cons hr_u Walk.nil))
          rw [hed] at hle; have : i ≤ 2 := Nat.cast_le.mp hle; omega
    have hcard_L2_w : (bfsLayer G w 2).ncard = n - 2 := by
      rw [hL2_w]
      have hcompl : {u : Fin n | u ≠ w ∧ u ≠ r} = Set.univ \ ({w, r} : Set (Fin n)) := by
        ext u; simp [not_or]
      rw [hcompl, Set.ncard_sdiff (Set.subset_univ ({w, r} : Set (Fin n))) (Set.toFinite _),
        Set.ncard_univ, Nat.card_fin, Set.ncard_pair hwr]
    apply le_antisymm
    · rw [bfsWidthFrom_le_iff]
      intro i
      rcases i with _ | _ | _ | k
      · rw [bfsLayer_zero, Set.ncard_singleton]; omega
      · rw [hL1_w, Set.ncard_singleton]; omega
      · rw [hcard_L2_w]
      · rw [hLge3_w (k + 3) (by omega), Set.ncard_empty]; exact Nat.zero_le _
    · rw [← hcard_L2_w]
      exact ncard_bfsLayer_le_bfsWidthFrom G w 2
  have hbfsw : bfsWidth G = n - 1 := by
    apply le_antisymm
    · rw [bfsWidth_le_iff]
      intro v i
      have hv : (bfsLayer G v i).ncard ≤ bfsWidthFrom G v := ncard_bfsLayer_le_bfsWidthFrom G v i
      by_cases hvr : v = r
      · subst hvr; rw [hbfsw_r] at hv; exact hv
      · rw [hbfsw_leaf v hvr] at hv; omega
    · rw [← hbfsw_r]
      exact bfsWidthFrom_le_bfsWidth G r
  have hmin : minBfsWidth G = n - 2 := by
    have : Nonempty (Fin n) := ⟨r⟩
    apply le_antisymm
    · let w : Fin n := ⟨1, by omega⟩
      have hwr : w ≠ r := by intro h; have := congrArg Fin.val h; dsimp [w, r] at this; omega
      rw [← hbfsw_leaf w hwr]
      exact minBfsWidth_le_bfsWidthFrom G w
    · rw [le_minBfsWidth_iff]
      intro v
      by_cases hvr : v = r
      · rw [hvr, hbfsw_r]; omega
      · rw [hbfsw_leaf v hvr]
  exact ⟨G, htw, hbfsw, hmin⟩

end TreewidthStarSeparation

end Papers.arxiv_2505_10789
