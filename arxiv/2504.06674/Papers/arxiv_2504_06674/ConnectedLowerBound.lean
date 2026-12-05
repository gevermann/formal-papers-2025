module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Shen, "The row left rank of a
   quaternion unit gain graph in terms of maximum degree", arXiv:2504.06674,
   https://arxiv.org/abs/2504.06674. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_06674/README.md.
-/

public import Papers.arxiv_2504_06674.LowerBound

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Connected Lower Bound on Row Left Rank and Extremal Characterization

Formalization of Section 4 of Yong Lu and Qi Shen, *"The row left rank of a quaternion unit gain
graph in terms of maximum degree"* (`arXiv:2504.06674`), proved under standard Lean axioms:

- `Papers.arxiv_2504_06674.lemma_4_2`: every finite tree `T` has real adjacency rank equal to
  twice its matching number (`r(T) = 2 m(T)`) (`le:4.2`).
- `Papers.arxiv_2504_06674.lemma_4_3`: every finite quaternion unit gain tree `T^φ` has the same
  row left rank as its underlying tree (`r(T^φ) = r(T)`) (`le:4.3`).
- `Papers.arxiv_2504_06674.lemma_4_1`: if `T^φ` is a quaternion unit gain PM-tree and
  `p = x_0 x_1 ... x_k` (`k ≥ 2`) is a longest path of `T^φ`, then `deg(x_0) = deg(x_k) = 1` and
  `deg(x_1) = deg(x_{k-1}) = 2` (`le:4.1`).
- `Papers.arxiv_2504_06674.connected_maxDegree_one`: every connected quaternion unit gain graph
  `Φ` with `Δ = 1` has `Φ.graph ≃g P_2` and `r(Φ) = 2` (Section 4, `Δ = 1` remark).
- `Papers.arxiv_2504_06674.theorem_4_2_mul`, `theorem_4_2`: for every connected quaternion unit
  gain graph `Φ` on `n` vertices with maximum degree `Δ ≥ 2`, `r(Φ) ≥ (n - 2) / (Δ - 1)`
  (`th:4.2`).
- `Papers.arxiv_2504_06674.IsDualPendant`, `exists_isDualPendant`, `theorem_4_3_mul`,
  `theorem_4_3`: dual pendant existence for pendant vertices of PM-trees and equality
  `r(Φ) = (n - 2) / (Δ - 1)` for a connected `Φ` with `Δ ≥ 2` iff either `Φ` is a Type 1
  quaternion unit gain cycle `C_n^φ` (`n ≥ 3`), or `n` is even (`n ≥ 4`), `Φ.graph ≃g K_{n/2,n/2}`,
  and every `4`-cycle of `Φ` is of Type 1 (`th:4.3`).
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

section ConnectedLowerBound

private lemma rowLeftRank_eq_of_induce_equiv' {V W : Type*} [Fintype V] [Fintype W]
    (Φ₁ : QuatUnitGainGraph V) (Φ₂ : QuatUnitGainGraph W) (e : V ≃ W)
    (hadj : ∀ u v : V, Φ₂.graph.Adj (e u) (e v) ↔ Φ₁.graph.Adj u v)
    (hgain : ∀ u v : V, Φ₂.gain (e u) (e v) = Φ₁.gain u v) :
    Φ₁.rowLeftRank = Φ₂.rowLeftRank :=
  QuatUnitGainGraph.Iso.rowLeftRank_eq
    { toEquiv := e, map_adj_iff' := hadj _ _, map_gain' := hgain }

/-- **Lemma 4.2 (`le:4.2`)**: For every finite tree `T` with matching number `m`, the real
adjacency rank of `T` equals `2 * m`. -/
theorem lemma_4_2 {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) :
    (T.adjMatrix ℝ).rank = 2 * T.maxMatchingSize :=
  hT.rank_adjMatrix_eq_two_mul_maxMatchingSize

/-- **Lemma 4.3 (`le:4.3`)**: For every finite quaternion unit gain tree `Φ` (i.e.
`Φ.graph.IsTree`), the row left rank of `Φ` equals the real adjacency rank of `Φ.graph`. -/
theorem lemma_4_3 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V) [DecidableRel Φ.graph.Adj]
    (hT : Φ.graph.IsTree) :
    Φ.rowLeftRank = (Φ.graph.adjMatrix ℝ).rank := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  let r₀ : V := Classical.arbitrary V
  let d : V → ℍ := fun v ↦ Φ.walkGain (hT.uniquePath r₀ v)
  have hd : ∀ v : V, ‖d v‖ = 1 := fun v ↦ Φ.norm_walkGain (hT.uniquePath r₀ v)
  have hsw : Φ.switch d hd = QuatUnitGainGraph.trivial Φ.graph := by
    refine QuatUnitGainGraph.ext rfl (funext fun u ↦ funext fun v ↦ ?_)
    rw [QuatUnitGainGraph.switch_gain, QuatUnitGainGraph.trivial_gain]
    by_cases huv : Φ.graph.Adj u v
    · simp only [huv, ↓reduceIte]
      rcases hT.adj_iff_isChild_or_isChild (o := r₀) (u := u) (v := v) |>.mp huv with
          hchild | hchild
      · have hpath : hT.uniquePath r₀ v = (hT.uniquePath r₀ u).concat huv :=
          hT.isAcyclic.path_concat (hT.uniquePath_isPath r₀ u) (hT.uniquePath_isPath r₀ v)
            huv hchild.isAncestor
        have hstep : d v = d u * Φ.gain u v := by
          dsimp only [d]
          rw [hpath, SimpleGraph.Walk.concat_eq_append, Φ.walkGain_append]
          simp
        rw [← hstep, mul_star_eq_one_of_norm_eq_one (hd v)]
      · have hpath : hT.uniquePath r₀ u = (hT.uniquePath r₀ v).concat huv.symm :=
          hT.isAcyclic.path_concat (hT.uniquePath_isPath r₀ v) (hT.uniquePath_isPath r₀ u)
            huv.symm hchild.isAncestor
        have hstep : d u = d v * Φ.gain v u := by
          dsimp only [d]
          rw [hpath, SimpleGraph.Walk.concat_eq_append, Φ.walkGain_append]
          simp
        calc
          d u * Φ.gain u v * star (d v)
              = (d v * Φ.gain v u) * Φ.gain u v * star (d v) := by rw [hstep]
          _ = d v * (Φ.gain v u * Φ.gain u v) * star (d v) := by simp only [mul_assoc]
          _ = d v * 1 * star (d v) := by rw [Φ.gain_symm_mul_gain huv]
          _ = 1 := by rw [mul_one, mul_star_eq_one_of_norm_eq_one (hd v)]
    · simp only [huv, ↓reduceIte, Φ.gain_nonadj huv, mul_zero, zero_mul]
  rw [← QuatUnitGainGraph.rowLeftRank_switch Φ d hd, hsw,
    QuatUnitGainGraph.rowLeftRank_trivial_eq_rank]

/-- A finite quaternion unit gain tree `Φ` is a **PM-tree** (its underlying tree has a perfect
matching) if and only if `r(Φ) = |V|`. -/
theorem isPMTree_iff_rowLeftRank_eq_card {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    (hT : Φ.graph.IsTree) :
    (∃ M : Φ.graph.Subgraph, M.IsPerfectMatching) ↔ Φ.rowLeftRank = Fintype.card V := by
  classical
  rw [hT.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card (K := ℝ), lemma_4_3 Φ hT]

/-- **Lemma 4.1 (`le:4.1`)**: Let `Φ` be a quaternion unit gain PM-tree and let `p` be a longest
simple path of `Φ` of length at least `2` (`≥ 3` vertices). Then both endpoints of `p` have
degree `1` and both penultimate vertices have degree `2`. -/
theorem lemma_4_1 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V) [DecidableRel Φ.graph.Adj]
    (hT : Φ.graph.IsTree) {M : Φ.graph.Subgraph} (hM : M.IsPerfectMatching)
    {u v : V} {p : Φ.graph.Walk u v} (hp : p.IsPath)
    (hmax : ∀ a b (q : Φ.graph.Walk a b), q.IsPath → q.length ≤ p.length)
    (hlen : 2 ≤ p.length) :
    Φ.graph.degree (p.getVert 0) = 1 ∧ Φ.graph.degree (p.getVert p.length) = 1 ∧
      Φ.graph.degree (p.getVert 1) = 2 ∧ Φ.graph.degree (p.getVert (p.length - 1)) = 2 :=
  hT.degree_longest_path_of_isPerfectMatching hM hp hmax hlen

/-- **Section 4 (`Δ = 1` remark preceding `th:4.2`)**: Every connected finite quaternion unit gain
graph `Φ` with maximum degree `Δ = 1` has underlying graph isomorphic to `P_2` and row left rank
`r(Φ) = 2`. -/
theorem connected_maxDegree_one {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hconn : Φ.graph.Connected) (hΔ : Φ.graph.maxDegree = 1) :
    Nonempty (Φ.graph ≃g SimpleGraph.pathGraph 2) ∧ Φ.rowLeftRank = 2 := by
  have hne : Nonempty V := hconn.nonempty
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Φ.graph.maxDegree = 0 := @SimpleGraph.maxDegree_of_subsingleton V Φ.graph _ _ hsub
    omega
  let u : V := Classical.arbitrary V
  obtain ⟨v, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
  have hdeg1 : ∀ x : V, Φ.graph.Adj x u ∨ Φ.graph.Adj x v → Φ.graph.degree x = 1 := by
    intro x hx
    have h1 : 0 < Φ.graph.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      rcases hx with hxu | hxv
      · exact ⟨u, (SimpleGraph.mem_neighborFinset Φ.graph x u).mpr hxu⟩
      · exact ⟨v, (SimpleGraph.mem_neighborFinset Φ.graph x v).mpr hxv⟩
    have hle : Φ.graph.degree x ≤ 1 := hΔ ▸ Φ.graph.degree_le_maxDegree x
    omega
  have hpu : Φ.graph.IsPendant u := hdeg1 u (Or.inr huv)
  have hpv : Φ.graph.IsPendant v := hdeg1 v (Or.inl huv.symm)
  have hall : ∀ z : V, z = u ∨ z = v := by
    intro z
    obtain ⟨w⟩ := hconn u z
    suffices ∀ {a b : V} (q : Φ.graph.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) from
      this w (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b' _ hab' _ ih =>
      intro ha; apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hpu.existsUnique_adj.unique hab' huv)
      · exact Or.inl (hpv.existsUnique_adj.unique hab' huv.symm)
  have hne_uv : u ≠ v := huv.ne
  let e : Φ.graph ≃g SimpleGraph.pathGraph 2 := by
    classical
    let f : V → Fin 2 := fun z ↦ if z = u then 0 else 1
    have hfu : f u = 0 := by simp [f]
    have hfv : f v = 1 := by simp [f, hne_uv.symm]
    exact
      { toFun := f
        invFun := fun i ↦ if i = 0 then u else v
        left_inv := fun z ↦ by
          rcases hall z with rfl | rfl
          · simp [hfu]
          · simp [hfv]
        right_inv := fun i ↦ by
          fin_cases i
          · simpa using hfu
          · simpa using hfv
        map_rel_iff' := by
          intro a b
          rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
          · simp [hfu]
          · simp [hfu, hfv, huv, SimpleGraph.pathGraph_adj]
          · simp [hfu, hfv, huv.symm, SimpleGraph.pathGraph_adj]
          · simp [hfv] }
  have hr : Φ.rowLeftRank = 2 := by
    simpa using lemma_2_9 Φ ⟨e⟩
  exact ⟨⟨e⟩, hr⟩

private lemma card_crossEdges_of_connected_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V}
    (hconn_s : (G.induce (s : Set V)).Connected) (hΔ : 2 ≤ G.maxDegree) :
    (Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2).card ≤
      s.card * (G.maxDegree - 2) + 2 := by
  classical
  let E₁ : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ G.Adj p.1 p.2
  have hcross : E₁.card =
      ∑ u : (s : Set V), (G.degree u.1 - (G.induce (s : Set V)).degree u) := by
    let outNbr : s → Finset V := fun u ↦ (G.neighborFinset u.1).filter (· ∉ s)
    let inNbr : s → Finset V := fun u ↦ (G.neighborFinset u.1).filter (· ∈ s)
    have hE₁_eq : E₁.card = ∑ u : (s : Set V), (outNbr u).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, p.2⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G p.1 p.2).mpr hadj, hp2⟩⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg (fun q : Σ _u : (s : Set V), V ↦ q.1.1) h)
          (congrArg (fun q : Σ _u : (s : Set V), V ↦ q.2) h)
      · rintro ⟨⟨u, hu⟩, v⟩ hmem
        rw [Finset.mem_sigma] at hmem
        obtain ⟨hv_nbr, hv_not⟩ := Finset.mem_filter.mp hmem.2
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv_not,
          (SimpleGraph.mem_neighborFinset G u v).mp hv_nbr⟩, rfl⟩
    rw [hE₁_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hin_eq : (inNbr u).card = (G.induce (s : Set V)).degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
      · intro v hv
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset G u.1 v).mp (Finset.mem_filter.mp hv).1)
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro w hw
        exact ⟨w.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 w.1).mpr
          ((SimpleGraph.mem_neighborFinset (G.induce (s : Set V)) u w).mp hw), w.2⟩, rfl⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u.1) (p := (· ∈ s))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
    have hout : outNbr u = (G.neighborFinset u.1).filter fun a ↦ ¬ a ∈ s := rfl
    have hin : inNbr u = (G.neighborFinset u.1).filter (· ∈ s) := rfl
    rw [← hin, ← hout, hin_eq] at hsum
    omega
  have hle_deg : ∀ u : (s : Set V), (G.induce (s : Set V)).degree u ≤ G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce (s : Set V)) u w).mp hw)
  have hsum_split :
      ∑ u : (s : Set V), (G.degree u.1 - (G.induce (s : Set V)).degree u) =
        (∑ u : (s : Set V), G.degree u.1) -
          (∑ u : (s : Set V), (G.induce (s : Set V)).degree u) := by
    have h1 :
        ∑ u : (s : Set V), ((G.degree u.1 - (G.induce (s : Set V)).degree u) +
          (G.induce (s : Set V)).degree u) =
        ∑ u : (s : Set V), G.degree u.1 :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hle_deg u)
    rw [Finset.sum_add_distrib] at h1
    omega
  have hsum_G : ∑ u : (s : Set V), G.degree u.1 ≤ s.card * G.maxDegree := by
    calc
      ∑ u : (s : Set V), G.degree u.1
          ≤ ∑ _u : (s : Set V), G.maxDegree :=
            Finset.sum_le_sum fun u _ ↦ G.degree_le_maxDegree u.1
      _ = s.card * G.maxDegree := by simp [Finset.sum_const, smul_eq_mul]
  have hsum_Hs : 2 * (s.card - 1) ≤ ∑ u : (s : Set V), (G.induce (s : Set V)).degree u := by
    have hhand := (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges
    have htree_edge : Fintype.card (s : Set V) - 1 ≤ (G.induce (s : Set V)).edgeFinset.card := by
      have hcard := hconn_s.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        at hcard
      omega
    have hcoe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
    omega
  have hle_deg_sum : ∑ u : (s : Set V), (G.induce (s : Set V)).degree u ≤
      ∑ u : (s : Set V), G.degree u.1 :=
    Finset.sum_le_sum fun u _ ↦ hle_deg u
  have hE₁_bound : E₁.card ≤ s.card * G.maxDegree - 2 * (s.card - 1) := by
    rw [hcross, hsum_split]
    omega
  have h1 : s.card * G.maxDegree - 2 * (s.card - 1) ≤ s.card * (G.maxDegree - 2) + 2 := by
    have hsc : 1 ≤ s.card := by
      rw [← Fintype.card_coe s]; exact @Fintype.card_pos _ _ hconn_s.nonempty
    have hmul_sub : 2 * (s.card - 1) ≤ s.card * G.maxDegree := by
      have : s.card * 2 ≤ s.card * G.maxDegree :=
        Nat.mul_le_mul_left s.card hΔ
      omega
    zify [hmul_sub, hsc, hΔ]
    ring_nf
    exact le_rfl
  exact hE₁_bound.trans h1

/-- **Theorem 4.2 (`th:4.2`, natural-number form)**: Let `Φ` be a connected quaternion unit gain
graph on `n` vertices with maximum degree `Δ ≥ 2`. Then `n ≤ r(Φ) * (Δ - 1) + 2`. -/
theorem theorem_4_2_mul {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hconn : Φ.graph.Connected) (hΔ : 2 ≤ Φ.graph.maxDegree) :
    Fintype.card V ≤ Φ.rowLeftRank * (Φ.graph.maxDegree - 1) + 2 := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hne_bot : Φ.graph ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv⟩ := Φ.graph.exists_maximal_degree_vertex
    have h0 : Φ.graph.degree v = 0 := by simp [hbot]
    omega
  have h2V : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hm0 : Φ.graph.maxDegree = 0 := @SimpleGraph.maxDegree_of_subsingleton V Φ.graph _ _ hsub
    omega
  have hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v := fun v hv ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact hv _ (hconn.preconnected.exists_adj_of_nontrivial v).choose_spec
  obtain ⟨s, hs_card, hs_rank, hconn_s⟩ := lemma_2_8_connected Φ hconn hne_bot
  let E₁ : Finset (V × V) :=
    Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ Φ.graph.Adj p.1 p.2
  have hlow : Fintype.card V - s.card ≤ E₁.card := by
    have hsub : Finset.univ.filter (· ∉ s) ⊆ E₁.image Prod.snd := by
      intro x hx
      have hxs : x ∉ s := (Finset.mem_filter.mp hx).2
      obtain ⟨u, hus, hxu⟩ := exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank x hxs
      exact Finset.mem_image.mpr
        ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus, hxs, hxu.symm⟩, rfl⟩
    have hcard_compl : (Finset.univ.filter (· ∉ s)).card = Fintype.card V - s.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := (· ∈ s))
      have hin : (Finset.univ.filter (· ∈ s)).card = s.card := by congr 1; ext x; simp
      rw [Finset.card_univ, hin] at h
      omega
    rw [← hcard_compl]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hupp := card_crossEdges_of_connected_le Φ.graph hconn_s hΔ
  have hupp' : E₁.card ≤ s.card * (Φ.graph.maxDegree - 2) + 2 := by convert hupp
  have hr_le_card : Φ.rowLeftRank ≤ Fintype.card V := hs_card ▸ s.card_le_univ
  rw [hs_card] at hlow hupp'
  have hr_mul : Φ.rowLeftRank * (Φ.graph.maxDegree - 2) + Φ.rowLeftRank =
      Φ.rowLeftRank * (Φ.graph.maxDegree - 1) := by
    calc
      Φ.rowLeftRank * (Φ.graph.maxDegree - 2) + Φ.rowLeftRank
          = Φ.rowLeftRank * ((Φ.graph.maxDegree - 2) + 1) := by rw [mul_add, mul_one]
      _ = Φ.rowLeftRank * (Φ.graph.maxDegree - 1) := by
            rw [show Φ.graph.maxDegree - 2 + 1 = Φ.graph.maxDegree - 1 by omega]
  omega

/-- **Theorem 4.2 (`th:4.2`)**: Let `Φ` be a connected quaternion unit gain graph on `n` vertices
with maximum degree `Δ ≥ 2`. Then `r(Φ) ≥ (n - 2) / (Δ - 1)`. -/
theorem theorem_4_2 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hconn : Φ.graph.Connected) (hΔ : 2 ≤ Φ.graph.maxDegree) :
    ((Fintype.card V : ℚ) - 2) / ((Φ.graph.maxDegree : ℚ) - 1) ≤ Φ.rowLeftRank := by
  have hpos : (0 : ℚ) < (Φ.graph.maxDegree : ℚ) - 1 := by
    have : (2 : ℚ) ≤ Φ.graph.maxDegree := Nat.cast_le.mpr hΔ
    linarith
  rw [div_le_iff₀ hpos]
  have hmul := theorem_4_2_mul Φ hconn hΔ
  have hcast : (Fintype.card V : ℚ) ≤ Φ.rowLeftRank * ((Φ.graph.maxDegree : ℚ) - 1) + 2 := by
    have hq : (Fintype.card V : ℚ) ≤ ((Φ.rowLeftRank * (Φ.graph.maxDegree - 1) + 2 : ℕ) : ℚ) :=
      Nat.cast_le.mpr hmul
    push_cast [Nat.cast_sub (by omega : 1 ≤ Φ.graph.maxDegree)] at hq
    exact hq
  linarith

/-- A pendant vertex `vStar` of a PM-tree `T` with perfect matching `M` is a **dual pendant
vertex** of a pendant vertex `v` if `vStar ≠ v` and the unique path between `v` and `vStar` in `T`
is `M`-alternating. -/
def IsDualPendant {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (M : T.Subgraph) (v vStar : V) : Prop :=
  T.IsPendant vStar ∧ vStar ≠ v ∧
    (hT.uniquePath v vStar).toSubgraph.spanningCoe.IsAlternating M.spanningCoe

theorem isDualPendant_def {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (M : T.Subgraph) (v vStar : V) :
    IsDualPendant T hT M v vStar ↔
      T.IsPendant vStar ∧ vStar ≠ v ∧
        (hT.uniquePath v vStar).toSubgraph.spanningCoe.IsAlternating M.spanningCoe := Iff.rfl

/-- Every pendant vertex `v` of a PM-tree `T` with perfect matching `M` admits at least one
dual pendant vertex `vStar` (Section 4 remark preceding `th:4.3`). -/
theorem exists_isDualPendant {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching)
    {v : V} (hv : T.IsPendant v) :
    ∃ vStar : V, IsDualPendant T hT M v vStar := by
  obtain ⟨vStar, hvStar_deg, hne, halt, _⟩ := hT.exists_dual_pendant_of_isPerfectMatching hM hv
  exact ⟨vStar, hvStar_deg, hne, halt⟩

private def cycleGraphCongr {a b : ℕ} (h : a = b) :
    SimpleGraph.cycleGraph a ≃g SimpleGraph.cycleGraph b where
  toEquiv := finCongr h
  map_rel_iff' := by
    subst h
    intro x y
    rfl

private lemma cycle_spanning_of_degree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2)
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) :
    Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  classical
  have hc_ge3 : 3 ≤ c.length := hc.three_le_length
  have hc_adj_pair : ∀ x ∈ c.support,
      ∃ a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ a ∈ c.support ∧ b ∈ c.support := by
    intro x hx
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    refine ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate, c'.adj_snd hc'.not_nil,
      (c'.adj_penultimate hc'.not_nil).symm, ?_, ?_⟩
    · exact (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support 1)
    · exact (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support (c'.length - 1))
  have hc_nbr : ∀ x ∈ c.support, ∀ y : V, G.Adj x y → y ∈ c.support := by
    intro x hx y hxy
    obtain ⟨a, b, hab, hxa, hxb, ha, hb⟩ := hc_adj_pair x hx
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxa
      · rw [Finset.mem_singleton.mp hz']; exact hxb
    have hcard_le : (G.neighborFinset x).card ≤ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree x).trans hΔ
    have heq : ({a, b} : Finset V) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hcard_le)
    have hy_mem : y ∈ ({a, b} : Finset V) := by
      rw [heq, SimpleGraph.mem_neighborFinset]; exact hxy
    rcases Finset.mem_insert.mp hy_mem with rfl | hy'
    · exact ha
    · rw [Finset.mem_singleton.mp hy']; exact hb
  have hall_mem : ∀ z : V, z ∈ c.support := by
    intro z
    obtain ⟨w⟩ := hconn v₀ z
    suffices ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support from
      this w c.start_mem_support
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b' _ hab' _ ih =>
      intro ha; exact ih (hc_nbr a ha b' hab')
  have hmem_tail : ∀ z : V, z ∈ c.support.tail := by
    intro z
    have hzm := hall_mem z
    revert hc hzm
    generalize c = w
    intro hw hmw
    cases w with
    | nil => exact (hw.not_nil .nil).elim
    | @cons _ b _ hab q =>
      rw [SimpleGraph.Walk.support_cons] at hmw ⊢
      rcases List.mem_cons.mp hmw with rfl | hzq
      · exact q.end_mem_support
      · exact hzq
  have hc_len : c.length = Fintype.card V := by
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hsub : Finset.univ ⊆ c.support.tail.toFinset := fun z _ ↦
      List.mem_toFinset.mpr (hmem_tail z)
    have hcard1 : Fintype.card V ≤ c.support.tail.length := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_univ, List.toFinset_card_of_nodup hnodup] at this
    have hcard2 : c.support.tail.length ≤ Fintype.card V := hnodup.length_le_card
    have hlen_tail : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    omega
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := by omega
  let _ : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  let f : Fin n → V := fun i ↦ c.getVert i.val
  have hsupp_tail_get : ∀ i : ℕ, (hi : i < c.length) →
      c.support.tail[i]'(by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
        c.getVert (i + 1) := by
    intro i hi
    have h1 : i + 1 < c.support.length := by rw [SimpleGraph.Walk.length_support]; omega
    rw [List.getElem_tail, ← c.getVert_eq_support_getElem (by omega)]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val < c.length := hc_len ▸ i.isLt
    have hj : j.val < c.length := hc_len ▸ j.isLt
    have heq' : c.getVert i.val = c.getVert j.val := hij
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos <;>
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso
      have hv₀_j : v₀ = c.getVert j.val := by
        have h0 : c.getVert i.val = v₀ := by rw [hi0, SimpleGraph.Walk.getVert_zero]
        exact h0.symm.trans heq'
      have h0j : c.getVert c.length = c.getVert j.val := by
        rw [SimpleGraph.Walk.getVert_length]; exact hv₀_j
      have hj_tail : c.support.tail[j.val - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert j.val := by
        have := hsupp_tail_get (j.val - 1) (by omega)
        rwa [Nat.sub_add_cancel hjpos] at this
      have hc_tail : c.support.tail[c.length - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert c.length := by
        have := hsupp_tail_get (c.length - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ c.length)] at this
      have hidx := hc.support_nodup.getElem_inj_iff.mp (hc_tail.trans (h0j.trans hj_tail.symm))
      omega
    · exfalso
      have hi_v₀ : c.getVert i.val = v₀ := by
        have h0 : c.getVert j.val = v₀ := by rw [hj0, SimpleGraph.Walk.getVert_zero]
        exact heq'.trans h0
      have hi0 : c.getVert i.val = c.getVert c.length := by
        rw [SimpleGraph.Walk.getVert_length]; exact hi_v₀
      have hi_tail : c.support.tail[i.val - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert i.val := by
        have := hsupp_tail_get (i.val - 1) (by omega)
        rwa [Nat.sub_add_cancel hipos] at this
      have hc_tail : c.support.tail[c.length - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert c.length := by
        have := hsupp_tail_get (c.length - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ c.length)] at this
      have hidx := hc.support_nodup.getElem_inj_iff.mp (hi_tail.trans (hi0.trans hc_tail.symm))
      omega
    · have hi_tail : c.support.tail[i.val - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert i.val := by
        have := hsupp_tail_get (i.val - 1) (by omega)
        rwa [Nat.sub_add_cancel hipos] at this
      have hj_tail : c.support.tail[j.val - 1]'
          (by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          c.getVert j.val := by
        have := hsupp_tail_get (j.val - 1) (by omega)
        rwa [Nat.sub_add_cancel hjpos] at this
      have hidx := hc.support_nodup.getElem_inj_iff.mp (hi_tail.trans (heq'.trans hj_tail.symm))
      exact Fin.ext (by omega)
  let e : Fin n ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin]⟩)
  have hf_adj_succ : ∀ i : Fin n, G.Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 = n
    · have hi1 : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hi, Nat.mod_self]
      have hi_eq : i.val = c.length - 1 := by omega
      have hlast := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
      have hlen1 : (c.length - 1) + 1 = c.length := by omega
      have hlast' : G.Adj (c.getVert (c.length - 1)) v₀ := by
        simpa [hlen1, SimpleGraph.Walk.getVert_length] using hlast
      have h0 : f (i + 1) = v₀ := by simp [f, hi1]
      rw [h0]; simpa [f, hi_eq] using hlast'
    · have hi1 : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      simpa [f, hi1] using c.adj_getVert_succ (by omega : i.val < c.length)
  have hcyc_deg : ∀ i : Fin n, (SimpleGraph.cycleGraph n).degree i = 2 := by
    intro i
    have hm : n = (n - 3) + 3 := by omega
    let _ : NeZero ((n - 3) + 3) := ⟨by omega⟩
    let e_cast := cycleGraphCongr hm
    have hdeg3 : (SimpleGraph.cycleGraph ((n - 3) + 3)).degree (e_cast i) = 2 :=
      SimpleGraph.cycleGraph_degree_three_le
    rw [← e_cast.degree_eq i, hdeg3]
  have hG_deg2 : ∀ i : Fin n, G.degree (e i) = 2 := by
    intro i
    have him1_ne_ip1 : f (i - 1) ≠ f (i + 1) := by
      intro heq
      have hfin : i - 1 = i + 1 := hf_inj heq
      have h2val : (2 : Fin n).val = 2 := by
        change (2 : ℕ) % n = 2
        exact Nat.mod_eq_of_lt (by omega)
      have h11 : (1 : Fin n) + 1 = (2 : Fin n) := by
        apply Fin.ext
        rw [Fin.val_add, h1val, h2val]
        exact Nat.mod_eq_of_lt (by omega)
      have h'' : i = i + (2 : Fin n) := by
        calc
          i = i - 1 + 1 := (sub_add_cancel i 1).symm
          _ = (i + 1) + 1 := congrArg (· + 1) hfin
          _ = i + ((1 : Fin n) + 1) := add_assoc i 1 1
          _ = i + (2 : Fin n) := by rw [h11]
      have h2 : (2 : Fin n) = 0 := by
        have h''' := congrArg (-i + ·) h''
        simpa [← add_assoc] using h'''.symm
      have hval := congrArg Fin.val h2
      rw [h2val, Fin.val_zero] at hval
      omega
    have hadj_prev : G.Adj (f i) (f (i - 1)) := by
      have := hf_adj_succ (i - 1)
      simpa [sub_add_cancel] using this.symm
    have hsub : ({f (i - 1), f (i + 1)} : Finset V) ⊆ G.neighborFinset (f i) := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hadj_prev
      · rw [Finset.mem_singleton.mp hz']; exact hf_adj_succ i
    have hle := (Finset.card_pair him1_ne_ip1).symm.trans_le (Finset.card_le_card hsub)
    change 2 ≤ (G.neighborFinset (e i)).card at hle
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hup := (G.degree_le_maxDegree (e i)).trans hΔ
    omega
  refine ⟨({
    toEquiv := e.symm
    map_rel_iff' := by
      intro a b
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply]
      constructor
      · intro hij
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
        · exact hf_adj_succ i
        · exact (hf_adj_succ j).symm
      · intro hij
        let Spre : Finset (Fin n) := (G.neighborFinset (e i)).image e.symm
        have hsub : (SimpleGraph.cycleGraph n).neighborFinset i ⊆ Spre := by
          intro k hk
          rw [Finset.mem_image]
          have hk' : (SimpleGraph.cycleGraph n).Adj i k :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hk
          refine ⟨e k, (SimpleGraph.mem_neighborFinset G (e i) (e k)).mpr ?_, e.symm_apply_apply k⟩
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hk' with rfl | rfl
          · exact hf_adj_succ i
          · exact (hf_adj_succ k).symm
        have hcard_eq : Spre.card = ((SimpleGraph.cycleGraph n).neighborFinset i).card := by
          rw [Finset.card_image_of_injective _ e.symm.injective,
            SimpleGraph.card_neighborFinset_eq_degree, hG_deg2 i,
            SimpleGraph.card_neighborFinset_eq_degree, hcyc_deg i]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.le
        have hj_mem : j ∈ Spre := Finset.mem_image.mpr
          ⟨e j, (SimpleGraph.mem_neighborFinset G (e i) (e j)).mpr hij, e.symm_apply_apply j⟩
        rw [← heq, SimpleGraph.mem_neighborFinset] at hj_mem
        exact hj_mem } : G ≃g SimpleGraph.cycleGraph n)⟩

/-- **Theorem 4.3 (`th:4.3`, natural-number form)**: Let `Φ` be a connected quaternion unit gain
graph on `n` vertices with maximum degree `Δ ≥ 2`. Then `r(Φ) * (Δ - 1) = n - 2` if and only if
either `Φ` is a Type 1 quaternion unit gain cycle (`n ≥ 3` and every cycle of `Φ` has `cycleType =
.type1`), or `n` is even, `Φ.graph ≃g K_{n/2,n/2}`, and every `4`-cycle of `Φ` is of Type 1. -/
theorem theorem_4_3_mul {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hconn : Φ.graph.Connected) (hΔ : 2 ≤ Φ.graph.maxDegree) :
    Φ.rowLeftRank * (Φ.graph.maxDegree - 1) = Fintype.card V - 2 ↔
      (3 ≤ Fintype.card V ∧ Nonempty (Φ.graph ≃g SimpleGraph.cycleGraph (Fintype.card V)) ∧
        ∀ (v₀ : V) (c : Φ.graph.Walk v₀ v₀), c.IsCycle → Φ.cycleType c = .type1) ∨
      (Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
        Nonempty (Φ.graph ≃g
          completeBipartiteGraph (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2))) ∧
        Φ.AllFourCyclesType1) := by
  classical
  have hne : Nonempty V := hconn.nonempty
  let n : ℕ := Fintype.card V
  let Δ : ℕ := Φ.graph.maxDegree
  have h2V : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hm0 : Φ.graph.maxDegree = 0 := @SimpleGraph.maxDegree_of_subsingleton V Φ.graph _ _ hsub
    omega
  have hno_iso : ∀ v : V, ¬ Φ.graph.IsIsolated v := fun v hv ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact hv _ (hconn.preconnected.exists_adj_of_nontrivial v).choose_spec
  have hne_bot : Φ.graph ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv⟩ := Φ.graph.exists_maximal_degree_vertex
    have h0 : Φ.graph.degree v = 0 := by simp [hbot]
    omega
  constructor
  · intro heq
    by_cases hΔ2 : Δ = 2
    · -- Case 1 (`Δ = 2`): either `Φ` is a tree (hence path graph, rank ≥ `n - 1`) or has a cycle.
      have hr_eq : Φ.rowLeftRank = n - 2 := by
        have h : Φ.rowLeftRank * (Δ - 1) = n - 2 := heq
        rw [hΔ2] at h
        simpa using h
      by_cases hAcyc : Φ.graph.IsAcyclic
      · exfalso
        have hT : Φ.graph.IsTree := ⟨hconn, hAcyc⟩
        obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦
          (Φ.graph.degree_le_maxDegree v).trans (by omega)
        have hr_path := lemma_2_9 Φ ⟨e⟩
        split_ifs at hr_path with hn_ev
        · omega
        · omega
      · rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hAcyc
        push Not at hAcyc
        obtain ⟨v₀, c, hc⟩ := hAcyc
        have hiso := cycle_spanning_of_degree_le_two Φ.graph hconn (by omega) c hc
        have h3n : 3 ≤ n := by
          have hsub : c.support.tail.toFinset.card ≤ n := Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
            SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at hsub
          exact hc.three_le_length.trans hsub
        left
        refine ⟨h3n, hiso, fun v₁ c₁ hc₁ ↦ ?_⟩
        have h22 := lemma_2_2 Φ h3n hiso v₁ c₁ hc₁
        have h3n' : 3 ≤ Fintype.card V := h3n
        have hr_eq' : Φ.rowLeftRank = Fintype.card V - 2 := hr_eq
        rcases ht : Φ.cycleType c₁ with _ | _ | _ | _
        · rfl
        · rw [ht, hr_eq'] at h22; dsimp only at h22
          have h22' : Fintype.card V - 2 = Fintype.card V := by convert h22
          omega
        · rw [ht, hr_eq'] at h22; dsimp only at h22
          have h22' : Fintype.card V - 2 = Fintype.card V := by convert h22
          omega
        · rw [ht, hr_eq'] at h22; dsimp only at h22
          have h22' : Fintype.card V - 2 = Fintype.card V - 1 := by convert h22
          omega
    · -- Case 2 (`Δ ≥ 3`): `r = 2` yields `K_{n/2,n/2}` with all `C_4` of Type 1; `r ≥ 3` absurd.
      have hΔ3 : 3 ≤ Δ := by omega
      obtain ⟨s, hs_card, hs_rank, hconn_s⟩ := lemma_2_8_connected Φ hconn hne_bot
      have hpos_r : 1 ≤ Φ.rowLeftRank := Nat.pos_of_ne_zero fun h0 ↦ hne_bot ((lemma_2_6_b Φ).mp h0)
      have hr_ge2 : 2 ≤ Φ.rowLeftRank := by
        by_contra hlt
        have hr1 : Φ.rowLeftRank = 1 := by omega
        have h1 : s.card = 1 := hs_card.trans hr1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hsing : (Φ.induce (s : Set V)).graph = ⊥ := by
          ext a b
          have ha : a.1 = x := by simpa [hx] using a.2
          have hb : b.1 = x := by simpa [hx] using b.2
          simp [QuatUnitGainGraph.induce_graph, ha, hb]
        have hr0 : (Φ.induce (s : Set V)).rowLeftRank = 0 := (lemma_2_6_b _).mpr hsing
        omega
      let E₁ : Finset (V × V) :=
        Finset.univ.filter fun p : V × V ↦ p.1 ∈ s ∧ p.2 ∉ s ∧ Φ.graph.Adj p.1 p.2
      have hlow : n - s.card ≤ E₁.card := by
        have hsub : Finset.univ.filter (· ∉ s) ⊆ E₁.image Prod.snd := by
          intro x hx
          have hxs : x ∉ s := (Finset.mem_filter.mp hx).2
          obtain ⟨u, hus, hxu⟩ := exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank x hxs
          exact Finset.mem_image.mpr
            ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus, hxs, hxu.symm⟩, rfl⟩
        have hcard_compl : (Finset.univ.filter (· ∉ s)).card = n - s.card := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := (· ∈ s))
          have hin : (Finset.univ.filter (· ∈ s)).card = s.card := by congr 1; ext x; simp
          rw [Finset.card_univ, hin] at h
          omega
        rw [← hcard_compl]
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hcross : E₁.card =
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) := by
        let outNbr : s → Finset V := fun u ↦ (Φ.graph.neighborFinset u.1).filter (· ∉ s)
        let inNbr : s → Finset V := fun u ↦ (Φ.graph.neighborFinset u.1).filter (· ∈ s)
        have hE₁_eq : E₁.card = ∑ u : (s : Set V), (outNbr u).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, p.2⟩) ?_ ?_ ?_
          · intro p hp
            obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset Φ.graph p.1 p.2).mpr hadj,
                hp2⟩⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg (fun q : Σ _u : (s : Set V), V ↦ q.1.1) h)
              (congrArg (fun q : Σ _u : (s : Set V), V ↦ q.2) h)
          · rintro ⟨⟨u, hu⟩, v⟩ hmem
            rw [Finset.mem_sigma] at hmem
            obtain ⟨hv_nbr, hv_not⟩ := Finset.mem_filter.mp hmem.2
            exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv_not,
              (SimpleGraph.mem_neighborFinset Φ.graph u v).mp hv_nbr⟩, rfl⟩
        rw [hE₁_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hin_eq : (inNbr u).card = (Φ.graph.induce (s : Set V)).degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
          · intro v hv
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.mem_neighborFinset Φ.graph u.1 v).mp (Finset.mem_filter.mp hv).1)
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w hw
            exact ⟨w.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset Φ.graph u.1 w.1).mpr
              ((SimpleGraph.mem_neighborFinset (Φ.graph.induce (s : Set V)) u w).mp hw),
              w.2⟩, rfl⟩
        have hsum := Finset.card_filter_add_card_filter_not (s := Φ.graph.neighborFinset u.1)
          (p := (· ∈ s))
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
        have hout : outNbr u = (Φ.graph.neighborFinset u.1).filter fun a ↦ ¬ a ∈ s := rfl
        have hin : inNbr u = (Φ.graph.neighborFinset u.1).filter (· ∈ s) := rfl
        rw [← hin, ← hout, hin_eq] at hsum
        omega
      have hle_deg : ∀ u : (s : Set V),
          (Φ.graph.induce (s : Set V)).degree u ≤ Φ.graph.degree u.1 := by
        intro u
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h)
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset (Φ.graph.induce (s : Set V)) u w).mp hw)
      have hsum_split :
          ∑ u : (s : Set V), (Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) =
            (∑ u : (s : Set V), Φ.graph.degree u.1) -
              (∑ u : (s : Set V), (Φ.graph.induce (s : Set V)).degree u) := by
        have h1 :
            ∑ u : (s : Set V), ((Φ.graph.degree u.1 - (Φ.graph.induce (s : Set V)).degree u) +
              (Φ.graph.induce (s : Set V)).degree u) =
            ∑ u : (s : Set V), Φ.graph.degree u.1 :=
          Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hle_deg u)
        rw [Finset.sum_add_distrib] at h1
        omega
      have hsum_G : ∑ u : (s : Set V), Φ.graph.degree u.1 ≤ s.card * Δ := by
        calc
          ∑ u : (s : Set V), Φ.graph.degree u.1
              ≤ ∑ _u : (s : Set V), Δ :=
                Finset.sum_le_sum fun u _ ↦ Φ.graph.degree_le_maxDegree u.1
          _ = s.card * Δ := by simp [Finset.sum_const, smul_eq_mul]
      have hsum_Hs : 2 * (s.card - 1) ≤
          ∑ u : (s : Set V), (Φ.graph.induce (s : Set V)).degree u := by
        have hhand := (Φ.graph.induce (s : Set V)).sum_degrees_eq_twice_card_edges
        have htree_edge : Fintype.card (s : Set V) - 1 ≤
            (Φ.graph.induce (s : Set V)).edgeFinset.card := by
          have hcard := hconn_s.card_vert_le_card_edgeSet_add_one
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
            at hcard
          omega
        have hcoe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        omega
      have hr_le_n : Φ.rowLeftRank ≤ n := hs_card ▸ s.card_le_univ
      have hmul_sub_eq : Φ.rowLeftRank * Δ - 2 * (Φ.rowLeftRank - 1) =
          Φ.rowLeftRank * (Δ - 1) - (Φ.rowLeftRank - 2) := by
        have hle1 : 2 * (Φ.rowLeftRank - 1) ≤ Φ.rowLeftRank * Δ := by
          have : Φ.rowLeftRank * 2 ≤ Φ.rowLeftRank * Δ :=
            Nat.mul_le_mul_left Φ.rowLeftRank (by omega : 2 ≤ Δ)
          omega
        have hle2 : Φ.rowLeftRank - 2 ≤ Φ.rowLeftRank * (Δ - 1) := by
          have : Φ.rowLeftRank ≤ Φ.rowLeftRank * (Δ - 1) :=
            Nat.le_mul_of_pos_right Φ.rowLeftRank (by omega : 0 < Δ - 1)
          omega
        zify [hle1, hle2, show 1 ≤ Δ by omega, hr_ge2, show 1 ≤ Φ.rowLeftRank by omega]
        ring
      have hle_deg_sum : ∑ u : (s : Set V), (Φ.graph.induce (s : Set V)).degree u ≤
          ∑ u : (s : Set V), Φ.graph.degree u.1 :=
        Finset.sum_le_sum fun u _ ↦ hle_deg u
      have hE₁_ub : E₁.card ≤ Φ.rowLeftRank * Δ - 2 * (Φ.rowLeftRank - 1) := by
        rw [hcross, hsum_split, ← hs_card]
        omega
      have hr2_le : Φ.rowLeftRank - 2 ≤ Φ.rowLeftRank * (Δ - 1) := by
        have : Φ.rowLeftRank ≤ Φ.rowLeftRank * (Δ - 1) :=
          Nat.le_mul_of_pos_right Φ.rowLeftRank (by omega : 0 < Δ - 1)
        omega
      have hn_eq_rhs : n - Φ.rowLeftRank = Φ.rowLeftRank * (Δ - 1) - (Φ.rowLeftRank - 2) := by
        have hheq : Φ.rowLeftRank * (Δ - 1) = n - 2 := heq
        have hn_eq2 : n = Φ.rowLeftRank * (Δ - 1) + 2 := by omega
        rw [hn_eq2]
        omega
      have hE₁_eq : E₁.card = n - s.card := by
        rw [hs_card]
        omega
      have hsum_G_eq : ∑ u : (s : Set V), Φ.graph.degree u.1 = s.card * Δ := by
        rw [hs_card] at hsum_G hsum_Hs hE₁_eq ⊢
        omega
      have hsum_Hs_eq : ∑ u : (s : Set V), (Φ.graph.induce (s : Set V)).degree u =
          2 * (s.card - 1) := by
        rw [hs_card] at hsum_Hs hsum_G_eq hE₁_eq ⊢
        omega
      have hdeg_G_eq : ∀ u : (s : Set V), Φ.graph.degree u.1 = Δ := by
        intro u
        have hsum_const : ∑ u : (s : Set V), Φ.graph.degree u.1 = ∑ _u : (s : Set V), Δ := by
          rw [hsum_G_eq, Finset.sum_const, smul_eq_mul]
          congr 1; simp
        have hsub : ∑ v ∈ Finset.univ.erase u, Φ.graph.degree v.1 ≤
            ∑ _v ∈ Finset.univ.erase u, Δ :=
          Finset.sum_le_sum fun v _ ↦ Φ.graph.degree_le_maxDegree v.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hsum_const
        have hle := Φ.graph.degree_le_maxDegree u.1
        omega
      have htree_edge_eq : (Φ.graph.induce (s : Set V)).edgeFinset.card =
          Fintype.card (s : Set V) - 1 := by
        have hhand := (Φ.graph.induce (s : Set V)).sum_degrees_eq_twice_card_edges
        have hle : Fintype.card (s : Set V) - 1 ≤
            (Φ.graph.induce (s : Set V)).edgeFinset.card := by
          have hcard := hconn_s.card_vert_le_card_edgeSet_add_one
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
            at hcard
          omega
        have hcoe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        omega
      have hT_s : (Φ.graph.induce (s : Set V)).IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn_s, ?_⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
          htree_edge_eq]
        have hcoe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        omega
      have huniq_out : ∀ x ∉ s, ∃! u ∈ s, Φ.graph.Adj x u := by
        let degIn : V → ℕ := fun x ↦ (s.filter (Φ.graph.Adj x ·)).card
        have hE₁_sum : E₁.card = ∑ x ∈ Finset.univ.filter (· ∉ s), degIn x := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
          · intro p hp
            obtain ⟨_, hp1, hp2, hadj⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩,
              Finset.mem_filter.mpr ⟨hp1, hadj.symm⟩⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
          · rintro ⟨x, u⟩ hmem
            rw [Finset.mem_sigma] at hmem
            exact ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hmem.2).1, (Finset.mem_filter.mp hmem.1).2,
              (Finset.mem_filter.mp hmem.2).2.symm⟩, rfl⟩
        have hcompl_card : (Finset.univ.filter (· ∉ s)).card = n - s.card := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := (· ∈ s))
          have hin : (Finset.univ.filter (· ∈ s)).card = s.card := by congr 1; ext x; simp
          rw [Finset.card_univ, hin] at h
          omega
        have hall_pos : ∀ x ∈ Finset.univ.filter (· ∉ s), 1 ≤ degIn x := by
          intro x hx
          obtain ⟨u, hus, hxu⟩ :=
            exists_mem_adj_of_fullRank_induce Φ hno_iso hs_rank x (Finset.mem_filter.mp hx).2
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hxu⟩⟩
        have hsum_eq : ∑ x ∈ Finset.univ.filter (· ∉ s), degIn x =
            ∑ _x ∈ Finset.univ.filter (· ∉ s), 1 := by
          rw [← hE₁_sum, hE₁_eq, ← hcompl_card, Finset.sum_const, smul_eq_mul, mul_one]
        have hall_one : ∀ x ∈ Finset.univ.filter (· ∉ s), degIn x = 1 := by
          intro x hx
          have hsub : ∑ y ∈ (Finset.univ.filter (· ∉ s)).erase x, 1 ≤
              ∑ y ∈ (Finset.univ.filter (· ∉ s)).erase x, degIn y :=
            Finset.sum_le_sum fun y hy ↦ hall_pos y (Finset.mem_erase.mp hy).2
          rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx] at hsum_eq
          have hx1 := hall_pos x hx
          omega
        intro x hxs
        have hcard1 : (s.filter (Φ.graph.Adj x ·)).card = 1 :=
          hall_one x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩)
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
        have hu_mem : u ∈ s.filter (Φ.graph.Adj x ·) := by simp [hu]
        obtain ⟨hus, hxu⟩ := Finset.mem_filter.mp hu_mem
        refine ⟨u, ⟨hus, hxu⟩, fun w ⟨hws, hxw⟩ ↦ ?_⟩
        have hw_mem : w ∈ s.filter (Φ.graph.Adj x ·) := Finset.mem_filter.mpr ⟨hws, hxw⟩
        simpa [hu] using hw_mem
      have hPM_s : ∃ M : (Φ.graph.induce (s : Set V)).Subgraph, M.IsPerfectMatching := by
        have hT_s' : (Φ.induce (s : Set V)).graph.IsTree := hT_s
        have hcard_coe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        obtain ⟨M, hM⟩ := (isPMTree_iff_rowLeftRank_eq_card (Φ.induce (s : Set V)) hT_s').mpr
          (by rw [hcard_coe, hs_card, hs_rank])
        exact ⟨M, hM⟩
      obtain ⟨M, hM⟩ := hPM_s
      have hr_even : Even Φ.rowLeftRank := by
        have hcard_coe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        rw [← hs_card, ← hcard_coe,
          ← (hT_s.exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card).mp ⟨M, hM⟩]
        exact ⟨_, two_mul _⟩
      by_cases hr2 : Φ.rowLeftRank = 2
      · -- Subcase 2.1 (`r = 2`): `n = 2Δ`, `Φ = K_{Δ,Δ}`, and every `4`-cycle is Type 1.
        have hn_eq : n = 2 * Δ := by
          have : 2 * (Δ - 1) = n - 2 := by simpa [hr2] using heq
          omega
        have hadd_eq : Φ.rowLeftRank * Δ = n := by rw [hr2, hn_eq]
        let C : Φ.graph.ConnectedComponent := Φ.graph.connectedComponentMk (Classical.arbitrary V)
        have huniq_C : ∀ C' : Φ.graph.ConnectedComponent, C' = C := fun C' ↦ by
          obtain ⟨v, rfl⟩ := C'.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v (Classical.arbitrary V))
        have hiso_all := (theorem_3_3_mul Φ hno_iso).mp hadd_eq C
        have hC_univ : ∀ v : V, v ∈ C.supp := fun v ↦ by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact huniq_C (Φ.graph.connectedComponentMk v)
        let eC : V ≃ C.supp :=
          { toFun := fun v ↦ ⟨v, hC_univ v⟩
            invFun := fun v ↦ v.1
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        have heC_iso : Φ.graph ≃g Φ.graph.induce C.supp :=
          { toEquiv := eC, map_rel_iff' := Iff.rfl }
        obtain ⟨eK⟩ := hiso_all.1
        have hhalf : Δ = n / 2 := by rw [hn_eq]; omega
        let eFin : completeBipartiteGraph (Fin Δ) (Fin Δ) ≃g
            completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2)) :=
          { toEquiv := Equiv.sumCongr (Fin.castOrderIso hhalf).toEquiv
              (Fin.castOrderIso hhalf).toEquiv
            map_rel_iff' := by
              intro a b
              rcases a with a | a <;> rcases b with b | b <;> simp }
        right
        refine ⟨⟨Δ, by omega⟩, by omega, ⟨heC_iso.trans (eK.trans eFin)⟩, ?_⟩
        intro u₁ v₁ u₂ v₂ hu hv h₁ h₂ h₃ h₄
        have h' := hiso_all.2 ⟨u₁, hC_univ u₁⟩ ⟨v₁, hC_univ v₁⟩ ⟨u₂, hC_univ u₂⟩ ⟨v₂, hC_univ v₂⟩
          (fun h ↦ hu (congrArg Subtype.val h)) (fun h ↦ hv (congrArg Subtype.val h))
          h₁ h₂ h₃ h₄
        simpa [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def] using h'
      · -- Subcase 2.2 (`r ≥ 3`, and since `Even r`, `r ≥ 4`): longest path + dual pendant.
        exfalso
        have hr_ge4 : 4 ≤ Φ.rowLeftRank := by
          obtain ⟨t, ht⟩ := hr_even
          omega
        have hne_s : Nonempty (s : Set V) := hconn_s.nonempty
        obtain ⟨a₀, b₀, p, hp, hmax⟩ :=
          SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length
            (Φ.graph.induce (s : Set V))
        have h2p : 2 ≤ p.length := by
          by_contra hlt
          have hp_le1 : p.length ≤ 1 := by omega
          have hcard_coe : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
          have hcard_lt : 3 ≤ Fintype.card (s : Set V) := by rw [hcard_coe, hs_card]; omega
          have hbot_or : ∃ x y z : (s : Set V), x ≠ z ∧
              (Φ.graph.induce (s : Set V)).Adj x y ∧ (Φ.graph.induce (s : Set V)).Adj y z := by
            let r₀ : (s : Set V) := a₀
            have hnt_s : Nontrivial (s : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨w₀, hw₀⟩ := hT_s.connected.preconnected.exists_adj_of_nontrivial r₀
            have hdeg_r0_or_w : 2 ≤ (Φ.graph.induce (s : Set V)).degree r₀ ∨
                2 ≤ (Φ.graph.induce (s : Set V)).degree w₀ := by
              by_contra hlt2
              push Not at hlt2
              have hsub : ∀ z : (s : Set V), z = r₀ ∨ z = w₀ := by
                intro z
                obtain ⟨wz⟩ := hT_s.connected r₀ z
                suffices ∀ {a b : (s : Set V)} (q' : (Φ.graph.induce (s : Set V)).Walk a b),
                    (a = r₀ ∨ a = w₀) → (b = r₀ ∨ b = w₀) from this wz (Or.inl rfl)
                intro a b q'
                induction q' with
                | nil => exact id
                | @cons a b' _ hab' _ ih =>
                  intro ha; apply ih
                  rcases ha with ha0 | haw
                  · right
                    have hab'' : (Φ.graph.induce (s : Set V)).Adj r₀ b' := ha0 ▸ hab'
                    have hpend_r : (Φ.graph.induce (s : Set V)).IsPendant r₀ := by
                      rw [SimpleGraph.isPendant_iff]
                      have hpos : 1 ≤ (Φ.graph.induce (s : Set V)).degree r₀ := by
                        rw [← SimpleGraph.card_neighborFinset_eq_degree,
                          Nat.succ_le_iff, Finset.card_pos]
                        exact ⟨w₀, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw₀⟩
                      omega
                    exact hpend_r.existsUnique_adj.unique hab'' hw₀
                  · left
                    have hab'' : (Φ.graph.induce (s : Set V)).Adj w₀ b' := haw ▸ hab'
                    have hpend_w : (Φ.graph.induce (s : Set V)).IsPendant w₀ := by
                      rw [SimpleGraph.isPendant_iff]
                      have hpos : 1 ≤ (Φ.graph.induce (s : Set V)).degree w₀ := by
                        rw [← SimpleGraph.card_neighborFinset_eq_degree,
                          Nat.succ_le_iff, Finset.card_pos]
                        exact ⟨r₀, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw₀.symm⟩
                      omega
                    exact hpend_w.existsUnique_adj.unique hab'' hw₀.symm
              have hcard_le2 : Fintype.card (s : Set V) ≤ 2 := by
                have hs2 : (Finset.univ : Finset (s : Set V)) ⊆ {r₀, w₀} := fun z _ ↦ by
                  simp [hsub z]
                exact (Finset.card_le_card hs2).trans Finset.card_le_two
              omega
            rcases hdeg_r0_or_w with hd | hd
            · rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
              obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hd
              exact ⟨x, r₀, z, hxz, ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm,
                (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩
            · rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
              obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hd
              exact ⟨x, w₀, z, hxz, ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).symm,
                (SimpleGraph.mem_neighborFinset _ _ _).mp hz⟩
          obtain ⟨x, y, z, hxz, hxy, hyz⟩ := hbot_or
          let q2 : (Φ.graph.induce (s : Set V)).Walk x z :=
            SimpleGraph.Walk.cons hxy (SimpleGraph.Walk.cons hyz .nil)
          have hq2_path : q2.IsPath := by
            simp only [q2, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons,
              SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨⟨SimpleGraph.Walk.IsPath.nil, hyz.ne⟩, hxy.ne, hxz⟩
          have hle2 := hmax x z q2 hq2_path
          simp [q2] at hle2
          omega
        have hdeg_p := hT_s.degree_longest_path_of_isPerfectMatching hM hp hmax h2p
        let x₁ : (s : Set V) := p.getVert 0
        let x₂ : (s : Set V) := p.getVert 1
        have hx₁_deg : (Φ.graph.induce (s : Set V)).degree x₁ = 1 := hdeg_p.1
        have hx₂_deg : (Φ.graph.induce (s : Set V)).degree x₂ = 2 := hdeg_p.2.2.1
        have hx₁₂ : (Φ.graph.induce (s : Set V)).Adj x₁ x₂ :=
          p.adj_getVert_succ (by omega : 0 < p.length)
        have hdp := hT_s.exists_dual_pendant_of_isPerfectMatching hM hx₁_deg
        obtain ⟨xStar, hxStar_deg, hxStar_ne, _, _, _, _, _, _, ⟨M_del, hM_del⟩⟩ := hdp
        let N₁ : Finset V := Finset.univ.filter fun u : V ↦ u ∉ s ∧ Φ.graph.Adj x₁.1 u
        let N₂ : Finset V := Finset.univ.filter fun v : V ↦ v ∉ s ∧ Φ.graph.Adj x₂.1 v
        let N_star : Finset V := Finset.univ.filter fun w : V ↦ w ∉ s ∧ Φ.graph.Adj xStar.1 w
        have hN_card : ∀ (x : (s : Set V)),
            (Finset.univ.filter fun u : V ↦ u ∉ s ∧ Φ.graph.Adj x.1 u).card =
              Δ - (Φ.graph.induce (s : Set V)).degree x := by
          intro x
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := Φ.graph.neighborFinset x.1) (p := (· ∈ s))
          have hin_eq : ((Φ.graph.neighborFinset x.1).filter (· ∈ s)).card =
              (Φ.graph.induce (s : Set V)).degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
            · intro z hz
              exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ((SimpleGraph.mem_neighborFinset Φ.graph x.1 z).mp (Finset.mem_filter.mp hz).1)
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro w hw
              exact ⟨w.1, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset Φ.graph x.1 w.1).mpr
                  ((SimpleGraph.mem_neighborFinset (Φ.graph.induce (s : Set V)) x w).mp hw),
                  w.2⟩, rfl⟩
          have hout_eq : (Φ.graph.neighborFinset x.1).filter (fun a ↦ ¬ a ∈ s) =
              Finset.univ.filter fun u : V ↦ u ∉ s ∧ Φ.graph.Adj x.1 u := by
            ext z; simp [SimpleGraph.mem_neighborFinset, and_comm]
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_G_eq x, hin_eq, hout_eq] at hsplit
          omega
        have hN₁_card : N₁.card = Δ - 1 := by simpa [hx₁_deg] using hN_card x₁
        have hN₂_card : N₂.card = Δ - 2 := by simpa [hx₂_deg] using hN_card x₂
        have hN_star_card : N_star.card = Δ - 1 := by simpa [hxStar_deg] using hN_card xStar
        have hN₁_ne : N₁.Nonempty := Finset.card_pos.mp (by rw [hN₁_card]; omega)
        obtain ⟨u₁, hu₁⟩ := hN₁_ne
        have hu₁_not : u₁ ∉ s := (Finset.mem_filter.mp hu₁).2.1
        have hu₁_x₁ : Φ.graph.Adj x₁.1 u₁ := (Finset.mem_filter.mp hu₁).2.2
        have hdisj₁₂ : Disjoint N₁ N₂ := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hx_eq : x₁.1 = x₂.1 :=
            (huniq_out z (Finset.mem_filter.mp hz1).2.1).unique
              ⟨x₁.2, (Finset.mem_filter.mp hz1).2.2.symm⟩
              ⟨x₂.2, (Finset.mem_filter.mp hz2).2.2.symm⟩
          exact hx₁₂.ne (Subtype.ext hx_eq)
        have hdisj₁s : Disjoint N₁ N_star := by
          rw [Finset.disjoint_left]
          intro z hz1 hzs
          have hx_eq : x₁.1 = xStar.1 :=
            (huniq_out z (Finset.mem_filter.mp hz1).2.1).unique
              ⟨x₁.2, (Finset.mem_filter.mp hz1).2.2.symm⟩
              ⟨xStar.2, (Finset.mem_filter.mp hzs).2.2.symm⟩
          exact hxStar_ne (Subtype.ext hx_eq.symm)
        have hdisj₂s : Disjoint N₂ N_star := by
          rw [Finset.disjoint_left]
          intro z hz2 hzs
          have hx_eq : x₂.1 = xStar.1 :=
            (huniq_out z (Finset.mem_filter.mp hz2).2.1).unique
              ⟨x₂.2, (Finset.mem_filter.mp hz2).2.2.symm⟩
              ⟨xStar.2, (Finset.mem_filter.mp hzs).2.2.symm⟩
          have : (Φ.graph.induce (s : Set V)).degree xStar = 2 := by
            convert hx₂_deg using 2; exact Subtype.ext hx_eq.symm
          omega
        -- Step A: `u₁` is adjacent to every `v ∈ N₂`.
        have hu₁_adj_N₂ : ∀ v ∈ N₂, Φ.graph.Adj u₁ v := by
          intro v hv
          by_contra hnadj
          have hv_not : v ∉ s := (Finset.mem_filter.mp hv).2.1
          have hv_x₂ : Φ.graph.Adj x₂.1 v := (Finset.mem_filter.mp hv).2.2
          have hu₁v : u₁ ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj₁₂ hu₁ (h ▸ hv)
          let s' : Finset V := insert u₁ (insert v s)
          let Φ' := Φ.induce (s' : Set V)
          let u₁' : (s' : Set V) := ⟨u₁, Finset.mem_insert_self u₁ _⟩
          let x₁' : (s' : Set V) :=
            ⟨x₁.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x₁.2)⟩
          have hu₁_pend : Φ'.graph.IsPendant u₁' := by
            rw [SimpleGraph.isPendant_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
            refine ⟨x₁', hu₁_x₁.symm, fun z hz ↦ ?_⟩
            have hz_mem : z.1 = u₁ ∨ z.1 = v ∨ z.1 ∈ s := by simpa [s'] using z.2
            rcases hz_mem with hzu | hzv | hzs
            · exact (hz.ne (Subtype.ext hzu.symm)).elim
            · exact (hnadj (hzv ▸ hz)).elim
            · exact Subtype.ext ((huniq_out u₁ hu₁_not).unique ⟨hzs, hz⟩ ⟨x₁.2, hu₁_x₁.symm⟩)
          have hdel₁ := lemma_2_5 Φ' hu₁_pend (show Φ'.graph.Adj u₁' x₁' from hu₁_x₁.symm)
          let s_rep : Set V := insert v ((s : Set V) \ {x₁.1})
          have hadj_v : ∀ w ∈ (s : Set V), Φ.graph.Adj v w ↔ w = x₂.1 := fun w hw ↦
            ⟨fun hvw ↦ (huniq_out v hv_not).unique ⟨hw, hvw⟩ ⟨x₂.2, hv_x₂.symm⟩,
              fun hw_eq ↦ hw_eq ▸ hv_x₂.symm⟩
          have hrep_tree : (Φ.graph.induce s_rep).IsTree :=
            hT_s.isTree_insert_sdiff_of_iso_induce SimpleGraph.Iso.refl hx₁₂.ne hx₁_deg
              hv_not fun w hw ↦ hadj_v w hw
          have hrep_pm : ∃ M_rep : (Φ.graph.induce s_rep).Subgraph, M_rep.IsPerfectMatching := by
            have hT_compl :
                ∃ M₁ : ((Φ.graph.induce (s : Set V)).induce
                  ({x₂, x₁}ᶜ : Set (s : Set V))).Subgraph,
                  M₁.IsPerfectMatching := by
              obtain ⟨yM, hyM, _⟩ := hM.1 (hM.2 x₁)
              have hx₁_pend : (Φ.graph.induce (s : Set V)).IsPendant x₁ := hx₁_deg
              have hyM_eq : yM = x₂ :=
                hx₁_pend.existsUnique_adj.unique (M.adj_sub hyM) hx₁₂
              subst hyM_eq
              let S₀ : Set (s : Set V) := ({x₂, x₁}ᶜ : Set (s : Set V))
              refine ⟨{
                verts := Set.univ
                Adj := fun a b ↦ M.Adj a.1 b.1
                adj_sub := fun hab ↦ M.adj_sub hab
                edge_vert := fun _ ↦ Set.mem_univ _
                symm := ⟨fun _ _ h ↦ h.symm⟩ },
                SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
              obtain ⟨b, hab, hb_uniq⟩ := hM.1 (hM.2 a.1)
              have hbS₀ : b ∈ S₀ := by
                rintro (rfl | rfl)
                · exact a.2 (Or.inr (hM.1.eq_of_adj_left hab.symm hyM.symm))
                · exact a.2 (Or.inl (hM.1.eq_of_adj_left hab.symm hyM))
              exact ⟨⟨b, hbS₀⟩, hab, fun c hc ↦ Subtype.ext (hb_uniq c.1 hc)⟩
            obtain ⟨M₁, hM₁⟩ := hT_compl
            exact SimpleGraph.exists_isPerfectMatching_insert_sdiff_of_iso_induce
              SimpleGraph.Iso.refl hx₁₂.ne hM₁ hv_not fun w hw ↦ hadj_v w hw
          have hs_rep_rank : (Φ.induce s_rep).rowLeftRank = Φ.rowLeftRank := by
            have h1 := (isPMTree_iff_rowLeftRank_eq_card (Φ.induce s_rep) hrep_tree).mp hrep_pm
            have hcard_rep : Fintype.card s_rep = s.card := by
              classical
              let s_diff : Finset V := s.erase x₁.1
              have heq_set : s_rep = ((insert v s_diff : Finset V) : Set V) := by
                ext z; simp [s_rep, s_diff]
              let eqv : s_rep ≃ ((insert v s_diff : Finset V) : Set V) :=
                { toFun := fun z ↦ ⟨z.1, heq_set ▸ z.2⟩
                  invFun := fun z ↦ ⟨z.1, heq_set.symm ▸ z.2⟩
                  left_inv := fun _ ↦ Subtype.ext rfl
                  right_inv := fun _ ↦ Subtype.ext rfl }
              have hcard_congr : Fintype.card s_rep =
                  Fintype.card ((insert v s_diff : Finset V) : Set V) :=
                Fintype.card_congr eqv
              have hcoe : Fintype.card ((insert v s_diff : Finset V) : Set V) =
                  (insert v s_diff).card := Fintype.card_coe _
              rw [hcard_congr, hcoe, Finset.card_insert_of_notMem (fun h ↦
                hv_not (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem x₁.2]
              omega
            rw [hcard_rep, hs_card] at h1
            exact h1
          have hiso_del : (Φ'.deleteVerts {u₁', x₁'}).rowLeftRank =
              (Φ.induce s_rep).rowLeftRank := by
            have hs_rep_iff : ∀ z : V, z ∈ s_rep ↔ z = v ∨ (z ∈ s ∧ z ≠ x₁.1) := fun z ↦ by
              simp [s_rep, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine rowLeftRank_eq_of_induce_equiv' _ _
              { toFun := fun z ↦ ⟨z.1.1, by
                  have hz_mem : z.1.1 = u₁ ∨ z.1.1 = v ∨ z.1.1 ∈ s := by simpa [s'] using z.1.2
                  rw [hs_rep_iff]
                  rcases hz_mem with hzu | hzv | hzs
                  · exact (z.2 (Or.inl (Subtype.ext hzu))).elim
                  · exact Or.inl hzv
                  · exact Or.inr ⟨hzs, fun hzx₁ ↦ z.2 (Or.inr (Subtype.ext hzx₁))⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, by
                  rcases (hs_rep_iff z.1).mp z.2 with hzv | ⟨hzs, _⟩
                  · rw [hzv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzs)⟩, by
                  rcases (hs_rep_iff z.1).mp z.2 with hzv | ⟨hzs, hne⟩
                  · rintro (h1 | h2)
                    · exact hu₁v.symm (hzv ▸ congrArg Subtype.val h1)
                    · exact hv_not (hzv ▸ (congrArg Subtype.val h2).symm ▸ x₁.2)
                  · rintro (h1 | h2)
                    · have hzu : z.1 = u₁ := congrArg Subtype.val h1
                      exact hu₁_not (hzu ▸ hzs)
                    · exact hne (congrArg Subtype.val h2)⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
              (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
          have hle' := lemma_2_3_induce Φ (s' : Set V)
          rw [hiso_del, hs_rep_rank] at hdel₁
          have hrank_Φ' : Φ'.rowLeftRank ≤ Φ.rowLeftRank := hle'
          omega
        -- Step B: `u₁` is adjacent to every `w ∈ N_star`.
        have hu₁_adj_N_star : ∀ w ∈ N_star, Φ.graph.Adj u₁ w := by
          intro w hw
          by_contra hnadj
          have hw_not : w ∉ s := (Finset.mem_filter.mp hw).2.1
          have hw_star : Φ.graph.Adj xStar.1 w := (Finset.mem_filter.mp hw).2.2
          have hu₁w : u₁ ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj₁s hu₁ (h ▸ hw)
          let s' : Finset V := insert w (insert u₁ s)
          let Φ' := Φ.induce (s' : Set V)
          let w' : (s' : Set V) := ⟨w, Finset.mem_insert_self w _⟩
          let xStar' : (s' : Set V) :=
            ⟨xStar.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem xStar.2)⟩
          have hw_pend : Φ'.graph.IsPendant w' := by
            rw [SimpleGraph.isPendant_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
            refine ⟨xStar', hw_star.symm, fun z hz ↦ ?_⟩
            have hz_mem : z.1 = w ∨ z.1 = u₁ ∨ z.1 ∈ s := by simpa [s'] using z.2
            rcases hz_mem with hzw | hzu | hzs
            · exact (hz.ne (Subtype.ext hzw.symm)).elim
            · exact (hnadj (hzu ▸ hz.symm)).elim
            · exact Subtype.ext ((huniq_out w hw_not).unique ⟨hzs, hz⟩ ⟨xStar.2, hw_star.symm⟩)
          have hdel₁ := lemma_2_5 Φ' hw_pend (show Φ'.graph.Adj w' xStar' from hw_star.symm)
          let s_rep : Set V := insert u₁ ((s : Set V) \ {xStar.1})
          have hadj_u₁ : ∀ z ∈ (s : Set V), Φ.graph.Adj u₁ z ↔ z = x₁.1 := fun z hz ↦
            ⟨fun huz ↦ (huniq_out u₁ hu₁_not).unique ⟨hz, huz⟩ ⟨x₁.2, hu₁_x₁.symm⟩,
              fun hz_eq ↦ hz_eq ▸ hu₁_x₁.symm⟩
          have hrep_tree : (Φ.graph.induce s_rep).IsTree :=
            hT_s.isTree_insert_sdiff_of_iso_induce SimpleGraph.Iso.refl hxStar_ne hxStar_deg
              hu₁_not fun z hz ↦ hadj_u₁ z hz
          have hrep_pm : ∃ M_rep : (Φ.graph.induce s_rep).Subgraph, M_rep.IsPerfectMatching :=
            SimpleGraph.exists_isPerfectMatching_insert_sdiff_of_iso_induce
              SimpleGraph.Iso.refl hxStar_ne hM_del hu₁_not fun z hz ↦ hadj_u₁ z hz
          have hs_rep_rank : (Φ.induce s_rep).rowLeftRank = Φ.rowLeftRank := by
            have h1 := (isPMTree_iff_rowLeftRank_eq_card (Φ.induce s_rep) hrep_tree).mp hrep_pm
            have hcard_rep : Fintype.card s_rep = s.card := by
              classical
              let s_diff : Finset V := s.erase xStar.1
              have heq_set : s_rep = ((insert u₁ s_diff : Finset V) : Set V) := by
                ext z; simp [s_rep, s_diff]
              let eqv : s_rep ≃ ((insert u₁ s_diff : Finset V) : Set V) :=
                { toFun := fun z ↦ ⟨z.1, heq_set ▸ z.2⟩
                  invFun := fun z ↦ ⟨z.1, heq_set.symm ▸ z.2⟩
                  left_inv := fun _ ↦ Subtype.ext rfl
                  right_inv := fun _ ↦ Subtype.ext rfl }
              have hcard_congr : Fintype.card s_rep =
                  Fintype.card ((insert u₁ s_diff : Finset V) : Set V) :=
                Fintype.card_congr eqv
              have hcoe : Fintype.card ((insert u₁ s_diff : Finset V) : Set V) =
                  (insert u₁ s_diff).card := Fintype.card_coe _
              rw [hcard_congr, hcoe, Finset.card_insert_of_notMem (fun h ↦
                hu₁_not (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem xStar.2]
              omega
            rw [hcard_rep, hs_card] at h1
            exact h1
          have hiso_del : (Φ'.deleteVerts {w', xStar'}).rowLeftRank =
              (Φ.induce s_rep).rowLeftRank := by
            have hs_rep_iff : ∀ z : V, z ∈ s_rep ↔ z = u₁ ∨ (z ∈ s ∧ z ≠ xStar.1) := fun z ↦ by
              simp [s_rep, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine rowLeftRank_eq_of_induce_equiv' _ _
              { toFun := fun z ↦ ⟨z.1.1, by
                  have hz_mem : z.1.1 = w ∨ z.1.1 = u₁ ∨ z.1.1 ∈ s := by simpa [s'] using z.1.2
                  rw [hs_rep_iff]
                  rcases hz_mem with hzw | hzu | hzs
                  · exact (z.2 (Or.inl (Subtype.ext hzw))).elim
                  · exact Or.inl hzu
                  · exact Or.inr ⟨hzs, fun hzx ↦ z.2 (Or.inr (Subtype.ext hzx))⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, by
                  rcases (hs_rep_iff z.1).mp z.2 with hzu | ⟨hzs, _⟩
                  · rw [hzu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzs)⟩, by
                  rcases (hs_rep_iff z.1).mp z.2 with hzu | ⟨hzs, hne⟩
                  · rintro (h1 | h2)
                    · exact hu₁w (hzu ▸ congrArg Subtype.val h1)
                    · exact hu₁_not (hzu ▸ (congrArg Subtype.val h2).symm ▸ xStar.2)
                  · rintro (h1 | h2)
                    · have hzw : z.1 = w := congrArg Subtype.val h1
                      exact hw_not (hzw ▸ hzs)
                    · exact hne (congrArg Subtype.val h2)⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext rfl }
              (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
          have hle' := lemma_2_3_induce Φ (s' : Set V)
          rw [hiso_del, hs_rep_rank] at hdel₁
          have hrank_Φ' : Φ'.rowLeftRank ≤ Φ.rowLeftRank := hle'
          omega
        -- Combine `{x₁.1} ∪ N₂ ∪ N_star ⊆ N_G(u₁)` to get `2Δ - 2 ≤ deg_G(u₁) ≤ Δ`.
        have hnbr_sub : insert x₁.1 (N₂ ∪ N_star) ⊆ Φ.graph.neighborFinset u₁ := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu₁_x₁.symm
          · rcases Finset.mem_union.mp hz' with hz2 | hzs
            · exact hu₁_adj_N₂ z hz2
            · exact hu₁_adj_N_star z hzs
        have hx₁_not_U : x₁.1 ∉ N₂ ∪ N_star := by
          rw [Finset.mem_union]
          rintro (h | h) <;> exact (Finset.mem_filter.mp h).2.1 x₁.2
        have hcard_sub : (N₂.card + N_star.card) + 1 ≤ Φ.graph.degree u₁ := by
          rw [← Finset.card_union_of_disjoint hdisj₂s,
            ← Finset.card_insert_of_notMem hx₁_not_U, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card hnbr_sub
        have hdeg_le := Φ.graph.degree_le_maxDegree u₁
        omega
  · rintro (⟨h3n, hiso, hall_cyc⟩ | ⟨hn_ev, h4n, hiso, hall4⟩)
    · obtain ⟨e⟩ := hiso
      let m := n - 3
      have hm : n = m + 3 := by omega
      have hdeg_C : Φ.graph.maxDegree = 2 := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        rw [e.maxDegree_eq]
        have hregC : (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 := fun i ↦ by
          let e_cast := cycleGraphCongr hm
          let _ : NeZero (m + 3) := ⟨by omega⟩
          rw [← e_cast.degree_eq i]
          exact SimpleGraph.cycleGraph_degree_three_le
        exact hregC.maxDegree_eq
      let e_cast := cycleGraphCongr hm.symm
      let v_cyc : Fin (m + 3) := 0
      let c_cyc : (SimpleGraph.cycleGraph (m + 3)).Walk v_cyc v_cyc :=
        SimpleGraph.cycleGraph.cycle m
      let c' : (SimpleGraph.cycleGraph n).Walk (e_cast v_cyc) (e_cast v_cyc) :=
        c_cyc.map e_cast.toHom
      have hc' : c'.IsCycle := SimpleGraph.cycleGraph.isCycle_cycle.map e_cast.injective
      let v₀ : V := e.symm (e_cast v_cyc)
      let c : Φ.graph.Walk v₀ v₀ := c'.map e.symm.toHom
      have hc : c.IsCycle := hc'.map e.symm.injective
      have h22 := lemma_2_2 Φ h3n ⟨e⟩ v₀ c hc
      rw [hall_cyc v₀ c hc] at h22
      rw [h22, hdeg_C]
      simp
    · obtain ⟨e⟩ := hiso
      let k := n / 2
      have hk2 : 2 ≤ k := by omega
      have hdeg_K : Φ.graph.maxDegree = k := by
        have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, by omega⟩⟩
        rw [e.maxDegree_eq]
        have hregK : (completeBipartiteGraph (Fin k) (Fin k)).IsRegularOfDegree k := fun x ↦ by
          rcases x with a | b
          · have hnf : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inl a) =
                Finset.univ.image Sum.inr := by
              ext y; rcases y with c | c <;> simp [SimpleGraph.mem_neighborFinset]
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
              Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
              Fintype.card_fin]
          · have hnf : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inr b) =
                Finset.univ.image Sum.inl := by
              ext y; rcases y with c | c <;> simp [SimpleGraph.mem_neighborFinset]
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
              Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
              Fintype.card_fin]
        exact hregK.maxDegree_eq
      let Φ' : QuatUnitGainGraph (Fin k ⊕ Fin k) := Φ.comap e.symm.toEquiv
      let eIso := Φ.comapIso e.symm.toEquiv
      have hgraph' : Φ'.graph = completeBipartiteGraph (Fin k) (Fin k) := by
        ext x y; exact e.symm.map_adj_iff (v := x) (w := y)
      have hall4' : Φ'.AllFourCyclesType1 := by
        intro u₁ v₁ u₂ v₂ hu hv h₁ h₂ h₃ h₄
        have h' := hall4 (e.symm u₁) (e.symm v₁) (e.symm u₂) (e.symm v₂)
          (fun h ↦ hu (e.symm.injective h)) (fun h ↦ hv (e.symm.injective h))
          ((eIso.map_adj_iff').mp h₁) ((eIso.map_adj_iff').mp h₂)
          ((eIso.map_adj_iff').mp h₃) ((eIso.map_adj_iff').mp h₄)
        have hgain_eq : ∀ a b : Fin k ⊕ Fin k, Φ'.gain a b = Φ.gain (e.symm a) (e.symm b) :=
          fun a b ↦ (eIso.map_gain' a b).symm
        simpa only [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def,
          hgain_eq] using h'
      have hr' := (lemma_3_1 hk2 hk2 Φ' hgraph').mpr hall4'
      have hr : Φ.rowLeftRank = 2 := eIso.rowLeftRank_eq.symm.trans hr'
      rw [hr, hdeg_K]
      obtain ⟨m, hm⟩ := hn_ev
      omega

/-- **Theorem 4.3 (`th:4.3`)**: Let `Φ` be a connected quaternion unit gain graph on `n` vertices
with maximum degree `Δ ≥ 2`. Then `r(Φ) = (n - 2) / (Δ - 1)` if and only if either `Φ` is a Type 1
quaternion unit gain cycle `C_n^φ` (`n ≥ 3`), or `n` is even (`n ≥ 4`), `Φ.graph ≃g K_{n/2,n/2}`,
and every `4`-cycle of `Φ` is of Type 1. -/
theorem theorem_4_3 {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    [DecidableRel Φ.graph.Adj] (hconn : Φ.graph.Connected) (hΔ : 2 ≤ Φ.graph.maxDegree) :
    (Φ.rowLeftRank : ℚ) = ((Fintype.card V : ℚ) - 2) / ((Φ.graph.maxDegree : ℚ) - 1) ↔
      (3 ≤ Fintype.card V ∧ Nonempty (Φ.graph ≃g SimpleGraph.cycleGraph (Fintype.card V)) ∧
        ∀ (v₀ : V) (c : Φ.graph.Walk v₀ v₀), c.IsCycle → Φ.cycleType c = .type1) ∨
      (Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
        Nonempty (Φ.graph ≃g
          completeBipartiteGraph (Fin (Fintype.card V / 2)) (Fin (Fintype.card V / 2))) ∧
        Φ.AllFourCyclesType1) := by
  have hpos : (0 : ℚ) < (Φ.graph.maxDegree : ℚ) - 1 := by
    have : (2 : ℚ) ≤ Φ.graph.maxDegree := Nat.cast_le.mpr hΔ
    linarith
  rw [eq_div_iff hpos.ne']
  have h2n : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hm0 : Φ.graph.maxDegree = 0 := @SimpleGraph.maxDegree_of_subsingleton V Φ.graph _ _ hsub
    omega
  have hcast : ((Φ.rowLeftRank : ℚ) * ((Φ.graph.maxDegree : ℚ) - 1) = (Fintype.card V : ℚ) - 2) ↔
      Φ.rowLeftRank * (Φ.graph.maxDegree - 1) = Fintype.card V - 2 := by
    have h1 : (Φ.rowLeftRank * (Φ.graph.maxDegree - 1) : ℕ) = Fintype.card V - 2 ↔
        ((Φ.rowLeftRank * (Φ.graph.maxDegree - 1) : ℕ) : ℚ) = ((Fintype.card V - 2 : ℕ) : ℚ) :=
      Nat.cast_inj.symm
    push_cast [Nat.cast_sub (by omega : 1 ≤ Φ.graph.maxDegree), Nat.cast_sub h2n] at h1
    exact h1.symm
  exact hcast.trans (theorem_4_3_mul Φ hconn hΔ)

end ConnectedLowerBound

end Papers.arxiv_2504_06674
