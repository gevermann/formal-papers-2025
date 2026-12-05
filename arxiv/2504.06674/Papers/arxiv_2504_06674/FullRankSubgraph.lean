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

public import Papers.arxiv_2504_06674.Preliminaries

/-!
# Full-Rank Induced Subgraphs for Simple and Quaternion Unit Gain Graphs

Formalization of Lemmas 2.7, 2.8, and 2.9 of Yong Lu and Qi Shen, *"The row left rank of a
quaternion unit gain graph in terms of maximum degree"* (`arXiv:2504.06674v1`):

- `Papers.arxiv_2504_06674.lemma_2_7`: Lemma 2.7 — every finite simple graph `G` of rank `r`
  contains an induced subgraph `H` on `r` vertices with `r(H) = r`.
- `Papers.arxiv_2504_06674.lemma_2_10`: Lemma 2.8 — every connected finite simple graph `G` with
  `G ≠ ⊥` contains a connected induced subgraph `H` on `r(G)` vertices with `r(H) = r(G)`.
- `Papers.arxiv_2504_06674.lemma_2_8_general`: Lemma 2.9 (general case) — every finite quaternion
  unit gain graph `Φ` contains an induced subgraph `Φ[s]` on `r(Φ)` vertices with
  `r(Φ[s]) = r(Φ)`.
- `Papers.arxiv_2504_06674.lemma_2_8_connected`: Lemma 2.9 (connected case) — every connected
  finite quaternion unit gain graph `Φ` with `Φ.graph ≠ ⊥` contains a connected induced subgraph
  `Φ[s]` on `r(Φ)` vertices with `r(Φ[s]) = r(Φ)`.

See `README.md#formalization-notes` and `Witnesses.lean` for details on the `G ≠ ⊥` / `Φ.graph ≠ ⊥`
hypothesis in the connected statements (`K_1` boundary case).
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

section FullRankSubgraph

private def walkInduceOfSub {V : Type*} {G : SimpleGraph V} {S T : Set V} :
    ∀ {u v : S} (p : (G.induce S).Walk u v) (hp : ∀ z ∈ p.support, z.1 ∈ T),
      (G.induce T).Walk ⟨u.1, hp u p.start_mem_support⟩ ⟨v.1, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := w) hadj q, hp =>
    have hq : ∀ z ∈ q.support, z.1 ∈ T := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
    SimpleGraph.Walk.cons (show (G.induce T).Adj ⟨u.1, hp u (List.mem_cons_self ..)⟩
      ⟨w.1, hq w q.start_mem_support⟩ from hadj) (walkInduceOfSub q hq)

private lemma divRingRank_fintype_congr {r c D : Type*} [DivisionRing D]
    (A : Matrix r c D) (inst₁ inst₂ : Fintype c) :
    @Matrix.divRingRank r c D _ inst₁ A = @Matrix.divRingRank r c D _ inst₂ A := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- **Lemma 2.7**: Every finite simple graph `G` of rank `r` contains an induced
subgraph `H` on `r` vertices with `r(H) = r`. -/
theorem lemma_2_7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, s.card = (G.adjMatrix ℝ).rank ∧
      ((G.induce (s : Set V)).adjMatrix ℝ).rank = (G.adjMatrix ℝ).rank := by
  classical
  have hH : ((G.adjMatrix ℝ).map (algebraMap ℝ ℍ)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  obtain ⟨s, hs_card, hs_unit⟩ := hH.exists_principal_submatrix_isUnit
  have hrank_eq : ((G.adjMatrix ℝ).map (algebraMap ℝ ℍ)).divRingRank = (G.adjMatrix ℝ).rank :=
    Matrix.divRingRank_map_of_field (algebraMap ℝ ℍ) (G.adjMatrix ℝ)
  refine ⟨s, hs_card.trans hrank_eq, ?_⟩
  have hsub : ((G.induce (s : Set V)).adjMatrix ℝ).map (algebraMap ℝ ℍ) =
      ((G.adjMatrix ℝ).map (algebraMap ℝ ℍ)).submatrix ((↑) : s → V) ((↑) : s → V) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [SimpleGraph.adjMatrix_apply]
  rw [← Matrix.divRingRank_map_of_field (algebraMap ℝ ℍ), hsub]
  have heq_unit := (Matrix.isUnit_iff_divRingRank_eq _).mp hs_unit
  rw [Fintype.card_coe, hs_card, hrank_eq] at heq_unit
  exact (divRingRank_fintype_congr _ _ _).trans heq_unit

/-- **Lemma 2.9 (general case)**: Every finite quaternion unit gain graph `Φ` contains
an induced subgraph `Φ[s]` on `r(Φ)` vertices with `r(Φ[s]) = r(Φ)`. -/
theorem lemma_2_8_general {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V) :
    ∃ s : Finset V, s.card = Φ.rowLeftRank ∧
      (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank := by
  classical
  obtain ⟨s, hs_card, hs_unit⟩ := Φ.isHermitian_adjMatrix.exists_principal_submatrix_isUnit
  refine ⟨s, hs_card, ?_⟩
  have hunit := (Matrix.isUnit_iff_divRingRank_eq
    (Φ.adjMatrix.submatrix ((↑) : s → V) ((↑) : s → V))).mp hs_unit
  rw [Fintype.card_coe, hs_card] at hunit
  rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
    QuatUnitGainGraph.adjMatrix_induce]
  exact (divRingRank_fintype_congr _ _ _).trans hunit

private lemma exists_connected_fullRank_induce_aux {V : Type*} [Fintype V]
    (Φ : QuatUnitGainGraph V) (hconn : Φ.graph.Connected) (hpos : 0 < Φ.rowLeftRank) :
    ∃ s : Finset V, s.card = Φ.rowLeftRank ∧ (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank ∧
      (Φ.graph.induce (s : Set V)).Connected := by
  classical
  let valid : Finset V → Prop := fun s ↦
    s.card = Φ.rowLeftRank ∧
      IsUnit (Φ.adjMatrix.submatrix ((↑) : s → V) ((↑) : s → V))
  have hex : ∃ s : Finset V, valid s :=
    Φ.isHermitian_adjMatrix.exists_principal_submatrix_isUnit
  let compCount : Finset V → ℕ :=
    fun s ↦ Fintype.card (Φ.graph.induce (s : Set V)).ConnectedComponent
  obtain ⟨s, hs_valid, hs_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter valid) compCount
      (let ⟨s₀, hs₀⟩ := hex; ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩)
  rw [Finset.mem_filter] at hs_valid
  obtain ⟨hs_card, hs_unit⟩ := hs_valid.2
  have hs_ne : (s : Set V).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hs_card]
    exact hpos
  by_cases hconn_s : (Φ.graph.induce (s : Set V)).Connected
  · refine ⟨s, hs_card, ?_, hconn_s⟩
    have hunit := (Matrix.isUnit_iff_divRingRank_eq
      (Φ.adjMatrix.submatrix ((↑) : s → V) ((↑) : s → V))).mp hs_unit
    rw [Fintype.card_coe, hs_card] at hunit
    rw [QuatUnitGainGraph.rowLeftRank_def, QuatUnitGainGraph.rowLeftRank_def,
      QuatUnitGainGraph.adjMatrix_induce]
    exact (divRingRank_fintype_congr _ _ _).trans hunit
  · exfalso
    have hnon_empty_s : Nonempty (s : Set V) := hs_ne.to_subtype
    have hnot_pre : ¬ (Φ.graph.induce (s : Set V)).Preconnected := fun hp ↦
      hconn_s { preconnected := hp, nonempty := hnon_empty_s }
    rw [SimpleGraph.Preconnected] at hnot_pre
    push Not at hnot_pre
    obtain ⟨u_init, w_init, huw_not_reach⟩ := hnot_pre
    let C₁ : (Φ.graph.induce (s : Set V)).ConnectedComponent :=
      (Φ.graph.induce (s : Set V)).connectedComponentMk u_init
    let H₁ : Finset V := Finset.univ.filter fun y ↦
      ∃ hy : y ∈ s, (Φ.graph.induce (s : Set V)).connectedComponentMk ⟨y, hy⟩ = C₁
    let H_rest : Finset V := s \ H₁
    have hu_H₁ : u_init.1 ∈ H₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u_init.2, rfl⟩
    have hw_Hrest : w_init.1 ∈ H_rest := by
      rw [Finset.mem_sdiff]
      refine ⟨w_init.2, fun hw1 ↦ ?_⟩
      obtain ⟨hy, hC⟩ := (Finset.mem_filter.mp hw1).2
      have heq : (Φ.graph.induce (s : Set V)).connectedComponentMk w_init = C₁ := by
        simpa using hC
      exact huw_not_reach (SimpleGraph.ConnectedComponent.exact heq.symm)
    have hH₁_sub_s : H₁ ⊆ s := fun y hy ↦ (Finset.mem_filter.mp hy).2.1
    have hno_edge_H₁_rest : ∀ a ∈ H₁, ∀ b ∈ H_rest, ¬ Φ.graph.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨ha_s, hCa⟩ := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_sdiff] at hb
      have hb_s : b ∈ s := hb.1
      have hadj_s : (Φ.graph.induce (s : Set V)).Adj ⟨a, ha_s⟩ ⟨b, hb_s⟩ := hadj
      have hCb : (Φ.graph.induce (s : Set V)).connectedComponentMk ⟨b, hb_s⟩ = C₁ := by
        rw [← hCa]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_s.reachable).symm
      exact hb.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_s, hCb⟩)
    -- Pick a minimum-length walk in `Φ.graph` connecting `H₁` to `H_rest`.
    let bridgeLens : Set ℕ := {k : ℕ | ∃ (a : V) (b : V) (p : Φ.graph.Walk a b),
      a ∈ H₁ ∧ b ∈ H_rest ∧ p.length = k}
    have hbridge_ne : bridgeLens.Nonempty := by
      obtain ⟨p⟩ := hconn u_init.1 w_init.1
      exact ⟨p.length, u_init.1, w_init.1, p, hu_H₁, hw_Hrest, rfl⟩
    let k_min := sInf bridgeLens
    have hk_mem : k_min ∈ bridgeLens := Nat.sInf_mem hbridge_ne
    obtain ⟨a₀, b₀, p, ha₀, hb₀, hp_len⟩ := hk_mem
    have hp_min : ∀ a ∈ H₁, ∀ b ∈ H_rest, ∀ (q : Φ.graph.Walk a b), p.length ≤ q.length :=
      fun a ha b hb q ↦ hp_len ▸ Nat.sInf_le ⟨a, b, q, ha, hb, rfl⟩
    have h2_le_p : 2 ≤ p.length := by
      by_contra hlt
      rcases (by omega : p.length = 0 ∨ p.length = 1) with h0 | h1
      · have hab : a₀ = b₀ := SimpleGraph.Walk.eq_of_length_eq_zero h0
        subst hab
        exact (Finset.mem_sdiff.mp hb₀).2 ha₀
      · have hadj : Φ.graph.Adj a₀ b₀ := SimpleGraph.Walk.adj_of_length_eq_one h1
        exact hno_edge_H₁_rest a₀ ha₀ b₀ hb₀ hadj
    let v₁ : V := p.getVert 1
    have hv₁_adj : Φ.graph.Adj a₀ v₁ := by
      simpa [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
    have hv₁_not_s : v₁ ∉ s := by
      intro hv₁_s
      by_cases hv₁_H₁ : v₁ ∈ H₁
      · let q := p.drop 1
        have hq_len : q.length = p.length - 1 := p.drop_length 1
        have hmin := hp_min v₁ hv₁_H₁ b₀ hb₀ q
        omega
      · have hv₁_rest : v₁ ∈ H_rest := Finset.mem_sdiff.mpr ⟨hv₁_s, hv₁_H₁⟩
        exact hno_edge_H₁_rest a₀ ha₀ v₁ hv₁_rest hv₁_adj
    by_cases hp_len2 : p.length = 2
    · -- Case 1 (`t = 2`): `v₁` is adjacent to both `a₀ ∈ H₁` and `b₀ ∈ H_rest`.
      have hv₁_b₀ : Φ.graph.Adj v₁ b₀ := by
        have h := p.adj_getVert_succ (by omega : 1 < p.length)
        have h2 : p.getVert 2 = b₀ := by rw [← hp_len2, SimpleGraph.Walk.getVert_length]
        simpa [v₁, h2] using h
      obtain ⟨c, hc_row, hc_rep⟩ :=
        Φ.isHermitian_adjMatrix.exists_row_eq_sum_and_isUnit_replace hs_card hs_unit hv₁_not_s
      let S₀ : Finset V := H₁.filter fun x ↦ ∃ hx : x ∈ s, c ⟨x, hx⟩ ≠ 0
      have hS₀_ne : S₀.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hzero : ∀ x ∈ H₁, ∀ hx : x ∈ s, c ⟨x, hx⟩ = 0 := by
          intro x hx hxs
          by_contra hc0
          have : x ∈ S₀ := Finset.mem_filter.mpr ⟨hx, hxs, hc0⟩
          rw [h_empty] at this
          exact Finset.notMem_empty x this
        have heq := hc_row a₀
        have hrhs : ∑ i : s, c i * Φ.adjMatrix i.1 a₀ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i.1 ∈ H₁
          · rw [hzero i.1 hi i.2, zero_mul]
          · have hi_rest : i.1 ∈ H_rest := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
            have hnadj : ¬ Φ.graph.Adj i.1 a₀ := fun h ↦ hno_edge_H₁_rest a₀ ha₀ i.1 hi_rest h.symm
            rw [QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj hnadj, mul_zero]
        rw [hrhs, QuatUnitGainGraph.adjMatrix_apply] at heq
        exact Φ.gain_ne_zero hv₁_adj.symm heq
      -- Define `R x` = vertices of `H₁ \ {x}` reachable in `Φ[H₁ \ {x}]` from `N(v₁) ∩ (H₁ \ {x})`.
      let R : V → Finset V := fun x ↦ H₁.filter fun y ↦
        y ≠ x ∧ ∃ w ∈ H₁, w ≠ x ∧ Φ.graph.Adj v₁ w ∧
          ∃ (hy : y ∈ (H₁ : Set V) \ {x}) (hw : w ∈ (H₁ : Set V) \ {x}),
            (Φ.graph.induce ((H₁ : Set V) \ {x})).Reachable ⟨w, hw⟩ ⟨y, hy⟩
      obtain ⟨x, hx_mem, hx_max⟩ := Finset.exists_max_image S₀ (fun x ↦ (R x).card) hS₀_ne
      obtain ⟨hx_H₁, hx_s, hcx⟩ := Finset.mem_filter.mp hx_mem
      have hR_all : ∀ y ∈ H₁, y ≠ x → y ∈ R x := by
        intro y₀ hy₀_H₁ hy₀_ne
        by_contra hy₀_not
        let H₁_sub := (H₁ : Set V) \ {x}
        have hy₀_sub : y₀ ∈ H₁_sub := ⟨hy₀_H₁, hy₀_ne⟩
        let K_comp := (Φ.graph.induce H₁_sub).connectedComponentMk ⟨y₀, hy₀_sub⟩
        let K : Finset V := Finset.univ.filter fun y ↦
          ∃ hy : y ∈ H₁_sub, (Φ.graph.induce H₁_sub).connectedComponentMk ⟨y, hy⟩ = K_comp
        have hy₀_K : y₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_sub, rfl⟩
        have hK_sub_H₁ : K ⊆ H₁ := fun y hy ↦ (Finset.mem_filter.mp hy).2.1.1
        have hx_not_K : x ∉ K := fun hxK ↦ (Finset.mem_filter.mp hxK).2.1.2 rfl
        have hK_no_v₁ : ∀ w ∈ K, ¬ Φ.graph.Adj v₁ w := by
          intro w hw hadj
          obtain ⟨hw_sub, hCw⟩ := (Finset.mem_filter.mp hw).2
          have hreach : (Φ.graph.induce H₁_sub).Reachable ⟨w, hw_sub⟩ ⟨y₀, hy₀_sub⟩ :=
            SimpleGraph.ConnectedComponent.exact hCw
          exact hy₀_not (Finset.mem_filter.mpr ⟨hy₀_H₁, hy₀_ne, w, hw_sub.1, hw_sub.2, hadj,
            hy₀_sub, hw_sub, hreach⟩)
        have hno_K_H₁K : ∀ u ∈ K, ∀ w ∈ H₁ \ K, w ≠ x → ¬ Φ.graph.Adj u w := by
          intro u hu w hw hwx hadj
          obtain ⟨hu_sub, hCu⟩ := (Finset.mem_filter.mp hu).2
          have hw_sub : w ∈ H₁_sub := ⟨(Finset.mem_sdiff.mp hw).1, hwx⟩
          have hCw : (Φ.graph.induce H₁_sub).connectedComponentMk ⟨w, hw_sub⟩ = K_comp := by
            rw [← hCu]
            have hadj' : (Φ.graph.induce H₁_sub).Adj ⟨u, hu_sub⟩ ⟨w, hw_sub⟩ := hadj
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable).symm
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sub, hCw⟩)
        -- Pick a walk in `Φ[s]` from `y₀ ∈ K` to `x ∈ H₁ \ K` (`x` and `y₀` lie in `C₁`).
        have hreach_yx :
            (Φ.graph.induce (s : Set V)).Reachable ⟨y₀, hH₁_sub_s hy₀_H₁⟩ ⟨x, hx_s⟩ := by
          refine SimpleGraph.ConnectedComponent.exact ?_
          have h1 := (Finset.mem_filter.mp hy₀_H₁).2.2
          have h2 := (Finset.mem_filter.mp hx_H₁).2.2
          exact h1.trans h2.symm
        obtain ⟨q_yx⟩ := hreach_yx
        let K_s : Set (s : Set V) := {u : (s : Set V) | u.1 ∈ K}
        obtain ⟨d_bd, -, hd₁, hd₂⟩ := q_yx.exists_boundary_dart K_s hy₀_K hx_not_K
        have hz₀_K : d_bd.fst.1 ∈ K := hd₁
        have hdst_eq : d_bd.snd.1 = x := by
          by_contra hne_x
          have hdst_H₁ : d_bd.snd.1 ∈ H₁ := by
            obtain ⟨h1_s, hC1⟩ := (Finset.mem_filter.mp (hK_sub_H₁ hz₀_K)).2
            have hadj_s : (Φ.graph.induce (s : Set V)).Adj d_bd.fst d_bd.snd := d_bd.adj
            have hC2 : (Φ.graph.induce (s : Set V)).connectedComponentMk d_bd.snd = C₁ := by
              rw [← hC1]
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_s.reachable).symm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d_bd.snd.2, hC2⟩
          have hdst_sdiff : d_bd.snd.1 ∈ H₁ \ K := Finset.mem_sdiff.mpr ⟨hdst_H₁, hd₂⟩
          exact hno_K_H₁K d_bd.fst.1 hz₀_K d_bd.snd.1 hdst_sdiff hne_x d_bd.adj
        let z₀ : V := d_bd.fst.1
        have hz₀_adj_x : Φ.graph.Adj x z₀ := hdst_eq ▸ d_bd.adj.symm
        have hex_x' : ∃ x' ∈ K, ∃ hx' : x' ∈ s, c ⟨x', hx'⟩ ≠ 0 := by
          by_contra h_none
          push Not at h_none
          have heq := hc_row z₀
          have hrhs : ∑ i : s, c i * Φ.adjMatrix i.1 z₀ = c ⟨x, hx_s⟩ * Φ.adjMatrix x z₀ := by
            rw [← Finset.add_sum_erase Finset.univ (fun i : s ↦ c i * Φ.adjMatrix i.1 z₀)
              (Finset.mem_univ ⟨x, hx_s⟩)]
            refine add_eq_left.mpr (Finset.sum_eq_zero fun i hi ↦ ?_)
            have hix : i.1 ≠ x := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
            by_cases hiK : i.1 ∈ K
            · rw [h_none i.1 hiK i.2, zero_mul]
            · by_cases hiH₁ : i.1 ∈ H₁
              · have hi_sdiff : i.1 ∈ H₁ \ K := Finset.mem_sdiff.mpr ⟨hiH₁, hiK⟩
                have hnadj : ¬ Φ.graph.Adj i.1 z₀ := fun h ↦
                  hno_K_H₁K z₀ hz₀_K i.1 hi_sdiff hix h.symm
                rw [QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj hnadj, mul_zero]
              · have hi_rest : i.1 ∈ H_rest := Finset.mem_sdiff.mpr ⟨i.2, hiH₁⟩
                have hnadj : ¬ Φ.graph.Adj i.1 z₀ := fun h ↦
                  hno_edge_H₁_rest z₀ (hK_sub_H₁ hz₀_K) i.1 hi_rest h.symm
                rw [QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj hnadj, mul_zero]
          have hzv : ¬ Φ.graph.Adj v₁ z₀ := hK_no_v₁ z₀ hz₀_K
          rw [QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj hzv, hrhs,
            QuatUnitGainGraph.adjMatrix_apply, eq_comm, mul_eq_zero] at heq
          rcases heq with hc0 | hA0
          · exact hcx hc0
          · exact Φ.gain_ne_zero hz₀_adj_x hA0
        obtain ⟨x', hx'_K, hx'_s, hcx'⟩ := hex_x'
        have hx'_S₀ : x' ∈ S₀ := Finset.mem_filter.mpr ⟨hK_sub_H₁ hx'_K, hx'_s, hcx'⟩
        have hx'_ne_x : x' ≠ x := fun h ↦ hx_not_K (h ▸ hx'_K)
        -- Show `R x ⊂ R x'`, contradicting maximality of `(R x).card`.
        have hR_sub : R x ⊆ R x' := by
          intro y hy
          obtain ⟨hy_H₁, hy_ne_x, w, hw_H₁, hw_ne_x, hvw, hy_sub, hw_sub, hreach_wy⟩ :=
            Finset.mem_filter.mp hy
          have hw_not_K : w ∉ K := fun hwK ↦ hK_no_v₁ w hwK hvw
          obtain ⟨q_wy⟩ := hreach_wy
          have hwalk_not_K : ∀ z ∈ q_wy.support, z.1 ∉ K := by
            intro z hz hzK
            have hrz : (Φ.graph.induce H₁_sub).Reachable ⟨w, hw_sub⟩ z :=
              ⟨q_wy.takeUntil z hz⟩
            have hz_sub : z.1 ∈ H₁_sub := z.2
            have hC_w : (Φ.graph.induce H₁_sub).connectedComponentMk ⟨w, hw_sub⟩ =
                (Φ.graph.induce H₁_sub).connectedComponentMk ⟨z.1, hz_sub⟩ :=
              SimpleGraph.ConnectedComponent.eq.mpr hrz
            have hC_z : (Φ.graph.induce H₁_sub).connectedComponentMk ⟨z.1, hz_sub⟩ = K_comp :=
              (Finset.mem_filter.mp hzK).2.2
            exact hw_not_K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sub, hC_w.trans hC_z⟩)
          have hne_x' : ∀ z ∈ q_wy.support, z.1 ≠ x' := fun z hz hzx' ↦
            hwalk_not_K z hz (hzx'.symm ▸ hx'_K)
          have hy_ne_x' : y ≠ x' := hne_x' ⟨y, hy_sub⟩ q_wy.end_mem_support
          have hw_ne_x' : w ≠ x' := hne_x' ⟨w, hw_sub⟩ q_wy.start_mem_support
          let H₁_sub' := (H₁ : Set V) \ {x'}
          have hq_wy_sub' : ∀ z ∈ q_wy.support, z.1 ∈ H₁_sub' := fun z hz ↦
            ⟨z.2.1, hne_x' z hz⟩
          let q_wy' : (Φ.graph.induce H₁_sub').Walk ⟨w, hw_H₁, hw_ne_x'⟩ ⟨y, hy_H₁, hy_ne_x'⟩ :=
            walkInduceOfSub q_wy hq_wy_sub'
          exact Finset.mem_filter.mpr ⟨hy_H₁, hy_ne_x', w, hw_H₁, hw_ne_x', hvw,
            ⟨hy_H₁, hy_ne_x'⟩, ⟨hw_H₁, hw_ne_x'⟩, ⟨q_wy'⟩⟩
        have hx_mem_R' : x ∈ R x' := by
          let H₁_sub' := (H₁ : Set V) \ {x'}
          by_cases ha₀_x : a₀ = x
          · have hxv₁ : Φ.graph.Adj v₁ x := ha₀_x ▸ hv₁_adj.symm
            exact Finset.mem_filter.mpr ⟨hx_H₁, hx'_ne_x.symm, x, hx_H₁, hx'_ne_x.symm, hxv₁,
              ⟨hx_H₁, hx'_ne_x.symm⟩, ⟨hx_H₁, hx'_ne_x.symm⟩, .refl _⟩
          · have ha₀_s : a₀ ∈ s := hH₁_sub_s ha₀
            have hreach_ax :
                (Φ.graph.induce (s : Set V)).Reachable ⟨a₀, ha₀_s⟩ ⟨x, hx_s⟩ := by
              refine SimpleGraph.ConnectedComponent.exact ?_
              have h1 := (Finset.mem_filter.mp ha₀).2.2
              have h2 := (Finset.mem_filter.mp hx_H₁).2.2
              exact h1.trans h2.symm
            obtain ⟨q_ax_pre, hq_ax_path⟩ := hreach_ax.exists_isPath
            have hq_ax_not_K : ∀ z ∈ q_ax_pre.support, z.1 ∉ K := by
              intro z hz hzK
              by_cases hzx : z.1 = x
              · exact hx_not_K (hzx ▸ hzK)
              · have hno_x_pre : ∀ w ∈ (q_ax_pre.takeUntil z hz).support, w ≠ ⟨x, hx_s⟩ := by
                  intro w hw hwx
                  obtain ⟨j, hj_eq, _⟩ :=
                    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
                  have hj_lt : j < (q_ax_pre.takeUntil z hz).length := by
                    by_contra hge
                    have hjeq : j = (q_ax_pre.takeUntil z hz).length := by omega
                    have hwz : w = z := by
                      rw [← hj_eq, hjeq]
                      exact SimpleGraph.Walk.getVert_length (q_ax_pre.takeUntil z hz)
                    exact hzx (congrArg Subtype.val (hwz.symm.trans hwx))
                  have hlt_len : j < q_ax_pre.length :=
                    lt_of_lt_of_le hj_lt (q_ax_pre.length_takeUntil_le_length hz)
                  have hw_get : q_ax_pre.getVert j = ⟨x, hx_s⟩ := by
                    have := q_ax_pre.getVert_takeUntil hz (le_of_lt hj_lt)
                    rw [← this, hj_eq]; exact hwx
                  have h1_mem : j ∈ Set.Iic q_ax_pre.length := Set.mem_Iic.mpr (le_of_lt hlt_len)
                  have h2_mem : q_ax_pre.length ∈ Set.Iic q_ax_pre.length := Set.mem_Iic.mpr le_rfl
                  have heq_idx := hq_ax_path.getVert_injOn h1_mem h2_mem
                    (hw_get.trans (SimpleGraph.Walk.getVert_length q_ax_pre).symm)
                  omega
                have hwalk_sub : ∀ w ∈ (q_ax_pre.takeUntil z hz).support, w.1 ∈ H₁_sub := by
                  intro w hw
                  refine ⟨?_, fun hwx ↦ hno_x_pre w hw (Subtype.ext hwx)⟩
                  have hw_q : w ∈ q_ax_pre.support :=
                    q_ax_pre.support_takeUntil_subset_support hz hw
                  have hw_conn : (Φ.graph.induce (s : Set V)).connectedComponentMk w = C₁ := by
                    have hreach_aw : (Φ.graph.induce (s : Set V)).Reachable ⟨a₀, ha₀_s⟩ w :=
                      ⟨q_ax_pre.takeUntil w hw_q⟩
                    rw [← (SimpleGraph.ConnectedComponent.eq.mpr hreach_aw)]
                    exact (Finset.mem_filter.mp ha₀).2.2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw_conn⟩
                let q_az : (Φ.graph.induce H₁_sub).Walk ⟨a₀, ha₀, ha₀_x⟩
                    ⟨z.1, (hwalk_sub z (SimpleGraph.Walk.end_mem_support _)).1, hzx⟩ :=
                  walkInduceOfSub (q_ax_pre.takeUntil z hz) hwalk_sub
                have hCa : (Φ.graph.induce H₁_sub).connectedComponentMk ⟨a₀, ha₀, ha₀_x⟩ =
                    K_comp := by
                  rw [SimpleGraph.ConnectedComponent.eq.mpr ⟨q_az⟩]
                  exact (Finset.mem_filter.mp hzK).2.2
                have ha₀_K : a₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ha₀, ha₀_x⟩, hCa⟩
                exact hK_no_v₁ a₀ ha₀_K hv₁_adj.symm
            have hwalk_H₁' : ∀ z ∈ q_ax_pre.support, z.1 ∈ H₁_sub' := by
              intro z hz
              have hz_H₁ : z.1 ∈ H₁ := by
                have hreach_az : (Φ.graph.induce (s : Set V)).Reachable ⟨a₀, ha₀_s⟩ z :=
                  ⟨q_ax_pre.takeUntil z hz⟩
                have hCz : (Φ.graph.induce (s : Set V)).connectedComponentMk z = C₁ := by
                  rw [← SimpleGraph.ConnectedComponent.eq.mpr hreach_az]
                  exact (Finset.mem_filter.mp ha₀).2.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hCz⟩
              exact ⟨hz_H₁, fun hzx' ↦ hq_ax_not_K z hz (hzx'.symm ▸ hx'_K)⟩
            have ha₀_ne_x' : a₀ ≠ x' := fun h ↦ hK_no_v₁ x' hx'_K (h ▸ hv₁_adj.symm)
            let q_ax' : (Φ.graph.induce H₁_sub').Walk ⟨a₀, ha₀, ha₀_ne_x'⟩
                ⟨x, hx_H₁, hx'_ne_x.symm⟩ := walkInduceOfSub q_ax_pre hwalk_H₁'
            exact Finset.mem_filter.mpr ⟨hx_H₁, hx'_ne_x.symm, a₀, ha₀, ha₀_ne_x', hv₁_adj.symm,
              ⟨hx_H₁, hx'_ne_x.symm⟩, ⟨ha₀, ha₀_ne_x'⟩, ⟨q_ax'⟩⟩
        have hx_not_R : x ∉ R x := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
        have hlt_card : (R x).card < (R x').card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun h ↦
            hx_not_R (h ▸ hx_mem_R')⟩)
        have hle_max := hx_max x' hx'_S₀
        omega
      -- Now swap `x` for `v₁` (`s' := insert v₁ (s.erase x)`), reducing `compCount`.
      obtain ⟨hs'_card, hs'_unit⟩ := hc_rep ⟨x, hx_s⟩ hcx
      let s' := insert v₁ (s.erase x)
      have hvalid_s' : valid s' := ⟨hs'_card, hs'_unit⟩
      let C₁' : (Φ.graph.induce (s' : Set V)).ConnectedComponent :=
        (Φ.graph.induce (s' : Set V)).connectedComponentMk ⟨v₁, Finset.mem_insert_self v₁ _⟩
      have hmem_s' : ∀ {z : V}, z ∈ s → z ≠ x → z ∈ s' := fun hz hzx ↦
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz⟩)
      have hcomp_sdiff : ∀ C : (Φ.graph.induce (s : Set V)).ConnectedComponent,
          C ≠ C₁ → ∀ z : (s : Set V),
            (Φ.graph.induce (s : Set V)).connectedComponentMk z = C → z.1 ≠ x := by
        intro C hne z hCz hzx
        apply hne
        rw [← hCz]
        have hzx' : z = ⟨x, hx_s⟩ := Subtype.ext hzx
        rw [hzx']
        exact (Finset.mem_filter.mp hx_H₁).2.2
      let f : (Φ.graph.induce (s : Set V)).ConnectedComponent →
          (Φ.graph.induce (s' : Set V)).ConnectedComponent := fun C ↦
        if hC : C = C₁ then C₁'
        else
          let z := Quot.out C
          (Φ.graph.induce (s' : Set V)).connectedComponentMk
            ⟨z.1, hmem_s' z.2 (hcomp_sdiff C hC z (Quot.out_eq C))⟩
      have hf_eq_of_mem : ∀ (C : (Φ.graph.induce (s : Set V)).ConnectedComponent)
          (hC : C ≠ C₁) (u : (s : Set V))
          (hCu : (Φ.graph.induce (s : Set V)).connectedComponentMk u = C),
          (Φ.graph.induce (s' : Set V)).connectedComponentMk
            ⟨u.1, hmem_s' u.2 (hcomp_sdiff C hC u hCu)⟩ = f C := by
        intro C hC u hCu
        dsimp only [f]
        simp only [hC, ↓reduceDIte, SimpleGraph.ConnectedComponent.eq]
        have hreach : (Φ.graph.induce (s : Set V)).Reachable u (Quot.out C) :=
          SimpleGraph.ConnectedComponent.exact (hCu.trans (Quot.out_eq C).symm)
        obtain ⟨q_u⟩ := hreach
        have hq_sub : ∀ t ∈ q_u.support, t.1 ∈ (s' : Set V) := by
          intro t ht
          have htC : (Φ.graph.induce (s : Set V)).connectedComponentMk t = C := by
            have : (Φ.graph.induce (s : Set V)).Reachable u t := ⟨q_u.takeUntil t ht⟩
            rw [← SimpleGraph.ConnectedComponent.eq.mpr this]; exact hCu
          exact hmem_s' t.2 (hcomp_sdiff C hC t htC)
        exact ⟨walkInduceOfSub q_u hq_sub⟩
      have hH₁_to_C₁' : ∀ (y : V) (hy : y ∈ H₁) (hyx : y ≠ x),
          (Φ.graph.induce (s' : Set V)).connectedComponentMk
            ⟨y, hmem_s' (hH₁_sub_s hy) hyx⟩ = C₁' := by
        intro y hy hyx
        obtain ⟨_, _, w, hw_H₁, hwx, hvw, hy_sub, hw_sub, hreach_wy⟩ :=
          Finset.mem_filter.mp (hR_all y hy hyx)
        obtain ⟨q_wy⟩ := hreach_wy
        have hq_sub : ∀ z ∈ q_wy.support, z.1 ∈ (s' : Set V) := fun z _ ↦
          hmem_s' (hH₁_sub_s z.2.1) z.2.2
        have hreach_wy' : (Φ.graph.induce (s' : Set V)).Reachable
            ⟨w, hmem_s' (hH₁_sub_s hw_H₁) hwx⟩ ⟨y, hmem_s' (hH₁_sub_s hy) hyx⟩ :=
          ⟨walkInduceOfSub q_wy hq_sub⟩
        have hadj_vw' : (Φ.graph.induce (s' : Set V)).Adj
            ⟨v₁, Finset.mem_insert_self v₁ _⟩ ⟨w, hmem_s' (hH₁_sub_s hw_H₁) hwx⟩ := hvw
        exact SimpleGraph.ConnectedComponent.eq.mpr (hreach_wy'.symm.trans hadj_vw'.reachable.symm)
      have hf_surj : Function.Surjective f := by
        intro C'
        rcases C'.exists_rep with ⟨⟨z, hz'⟩, rfl⟩
        by_cases hzv : z = v₁
        · refine ⟨C₁, ?_⟩
          subst hzv
          simp only [f, ↓reduceDIte, C₁']
          rfl
        · have hzs : z ∈ s :=
            Finset.mem_of_mem_erase ((Finset.mem_insert.mp hz').resolve_left hzv)
          have hzx : z ≠ x :=
            (Finset.mem_erase.mp ((Finset.mem_insert.mp hz').resolve_left hzv)).1
          by_cases hzH₁ : z ∈ H₁
          · refine ⟨C₁, ?_⟩
            simp only [f, ↓reduceDIte]
            exact (hH₁_to_C₁' z hzH₁ hzx).symm
          · let C := (Φ.graph.induce (s : Set V)).connectedComponentMk ⟨z, hzs⟩
            have hCC₁ : C ≠ C₁ :=
              fun h ↦ hzH₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzs, h⟩)
            exact ⟨C, (hf_eq_of_mem C hCC₁ ⟨z, hzs⟩ rfl).symm⟩
      have hf_not_inj : ¬ Function.Injective f := by
        have hb₀_s : b₀ ∈ s := (Finset.mem_sdiff.mp hb₀).1
        let C₂ := (Φ.graph.induce (s : Set V)).connectedComponentMk ⟨b₀, hb₀_s⟩
        have hC₂C₁ : C₂ ≠ C₁ := fun h ↦
          (Finset.mem_sdiff.mp hb₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀_s, h⟩)
        intro hinj
        apply hC₂C₁.symm
        apply hinj
        have hb₀_x : b₀ ≠ x := fun h ↦
          (Finset.mem_sdiff.mp hb₀).2 (h ▸ hx_H₁)
        have h1 : f C₁ = C₁' := by simp [f]
        have h2 : f C₂ = (Φ.graph.induce (s' : Set V)).connectedComponentMk
            ⟨b₀, hmem_s' hb₀_s hb₀_x⟩ := (hf_eq_of_mem C₂ hC₂C₁ ⟨b₀, hb₀_s⟩ rfl).symm
        have hvb : (Φ.graph.induce (s' : Set V)).connectedComponentMk
            ⟨b₀, hmem_s' hb₀_s hb₀_x⟩ = C₁' :=
          SimpleGraph.ConnectedComponent.eq.mpr (show (Φ.graph.induce (s' : Set V)).Adj
            ⟨v₁, Finset.mem_insert_self v₁ _⟩ ⟨b₀, hmem_s' hb₀_s hb₀_x⟩ from hv₁_b₀).reachable.symm
        rw [h1, h2, hvb]
      have hcard_lt : compCount s' < compCount s :=
        Fintype.card_lt_of_surjective_not_injective f hf_surj hf_not_inj
      have hle_min := hs_min s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid_s'⟩)
      omega
    · -- Case 2 (`3 ≤ p.length`): `v₁ = p.getVert 1`, `v₂ = p.getVert 2` yield `Φ.gain v₁ v₂ = 0`.
      have h3_le_p : 3 ≤ p.length := by omega
      let v₂ : V := p.getVert 2
      have hv₁₂ : Φ.graph.Adj v₁ v₂ := by
        simpa [v₁, v₂] using p.adj_getVert_succ (by omega : 1 < p.length)
      have hv₂_not_H₁ : v₂ ∉ H₁ := by
        intro hv₂_H₁
        let q := p.drop 2
        have hq_len : q.length = p.length - 2 := p.drop_length 2
        have hmin := hp_min v₂ hv₂_H₁ b₀ hb₀ q
        omega
      have hv₂_not_rest : v₂ ∉ H_rest := by
        intro hv₂_rest
        let q := p.take 2
        have hq_len : q.length = 2 := by rw [p.take_length]; exact Nat.min_eq_left (by omega)
        have hmin := hp_min a₀ ha₀ v₂ hv₂_rest q
        omega
      have hv₁_not_rest : ∀ w ∈ H_rest, ¬ Φ.graph.Adj v₁ w := by
        intro w hw hadj
        let q : Φ.graph.Walk a₀ w := SimpleGraph.Walk.cons hv₁_adj (SimpleGraph.Walk.cons hadj .nil)
        have hmin := hp_min a₀ ha₀ w hw q
        simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hmin
        omega
      have hv₂_not_adj_H₁ : ∀ w ∈ H₁, ¬ Φ.graph.Adj w v₂ := by
        intro w hw hadj
        let q : Φ.graph.Walk w b₀ := SimpleGraph.Walk.cons hadj (p.drop 2)
        have hq_len : q.length = 1 + (p.length - 2) := by
          simp [q, p.drop_length 2]; omega
        have hmin := hp_min w hw b₀ hb₀ q
        omega
      obtain ⟨c₁, hc₁, -⟩ :=
        Φ.isHermitian_adjMatrix.exists_row_eq_sum_and_isUnit_replace hs_card hs_unit hv₁_not_s
      let B := Φ.adjMatrix.submatrix ((↑) : s → V) ((↑) : s → V)
      let xVec : s → ℍ := fun i ↦ if i.1 ∈ H₁ then 0 else star (c₁ i)
      have hBx : B.rightMulVecLin xVec = 0 := by
        refine funext fun j ↦ ?_
        rw [Matrix.rightMulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        by_cases hj : j.1 ∈ H₁
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i.1 ∈ H₁
          · simp [xVec, hi]
          · have hi_rest : i.1 ∈ H_rest := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
            have hnadj : ¬ Φ.graph.Adj j.1 i.1 := hno_edge_H₁_rest j.1 hj i.1 hi_rest
            have hBji : B j i = 0 := Φ.gain_nonadj hnadj
            rw [hBji, zero_mul]
        · have hj_rest : j.1 ∈ H_rest := Finset.mem_sdiff.mpr ⟨j.2, hj⟩
          have hsum_eq : ∑ i : s, B j i * xVec i =
              star (∑ i : s, c₁ i * Φ.adjMatrix i.1 j.1) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 ∈ H₁
            · have hnadj : ¬ Φ.graph.Adj i.1 j.1 := hno_edge_H₁_rest i.1 hi j.1 hj_rest
              simp [xVec, hi, QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj hnadj]
            · have hHerm : B j i = star (Φ.adjMatrix i.1 j.1) := by
                simpa [B] using (Φ.isHermitian_adjMatrix.apply j.1 i.1).symm
              simp [xVec, hi, hHerm, star_mul]
          rw [hsum_eq, ← hc₁ j.1, QuatUnitGainGraph.adjMatrix_apply,
            Φ.gain_nonadj (hv₁_not_rest j.1 hj_rest), star_zero]
      have hinj := (Matrix.isUnit_iff_injective_rightMulVecLin B).mp hs_unit
      have hx_zero : xVec = 0 := hinj (by simpa using hBx)
      have hc₁_zero : ∀ i : s, i.1 ∉ H₁ → c₁ i = 0 := fun i hi ↦ by
        have h0 : xVec i = 0 := congrFun hx_zero i
        have h0' : star (c₁ i) = 0 := by simpa [xVec, hi] using h0
        exact star_eq_zero.mp h0'
      have hv₂_eq := hc₁ v₂
      have hrhs : ∑ i : s, c₁ i * Φ.adjMatrix i.1 v₂ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i.1 ∈ H₁
        · rw [QuatUnitGainGraph.adjMatrix_apply, Φ.gain_nonadj (hv₂_not_adj_H₁ i.1 hi), mul_zero]
        · rw [hc₁_zero i hi, zero_mul]
      rw [hrhs, QuatUnitGainGraph.adjMatrix_apply] at hv₂_eq
      exact Φ.gain_ne_zero hv₁₂ hv₂_eq

/-- **Lemma 2.9 (connected case)**: Every connected finite quaternion unit gain graph `Φ`
with `0 < r(Φ)` (equivalently `Φ.graph ≠ ⊥`) admits a connected induced subgraph `Φ[s]` on `r(Φ)`
vertices with `r(Φ[s]) = r(Φ)`. -/
theorem lemma_2_8_connected {V : Type*} [Fintype V] (Φ : QuatUnitGainGraph V)
    (hconn : Φ.graph.Connected) (hne : Φ.graph ≠ ⊥) :
    ∃ s : Finset V, s.card = Φ.rowLeftRank ∧ (Φ.induce (s : Set V)).rowLeftRank = Φ.rowLeftRank ∧
      (Φ.graph.induce (s : Set V)).Connected := by
  have hpos : 0 < Φ.rowLeftRank := Nat.pos_of_ne_zero fun h0 ↦ hne ((lemma_2_6_b Φ).mp h0)
  exact exists_connected_fullRank_induce_aux Φ hconn hpos

/-- **Lemma 2.8**: Every connected finite simple graph `G` with `G ≠ ⊥` (equivalently
`0 < (G.adjMatrix ℝ).rank`) admits a connected induced subgraph `H` on `r(G)` vertices with
`r(H) = r(G)`. -/
theorem lemma_2_10 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊥) :
    ∃ s : Finset V, s.card = (G.adjMatrix ℝ).rank ∧
      ((G.induce (s : Set V)).adjMatrix ℝ).rank = (G.adjMatrix ℝ).rank ∧
      (G.induce (s : Set V)).Connected := by
  have hne' : (QuatUnitGainGraph.trivial G).graph ≠ ⊥ := hne
  obtain ⟨s, h1, h2, h3⟩ := lemma_2_8_connected (QuatUnitGainGraph.trivial G) hconn hne'
  rw [QuatUnitGainGraph.rowLeftRank_trivial_eq_rank] at h1
  have hind : (QuatUnitGainGraph.trivial G).induce (s : Set V) =
      QuatUnitGainGraph.trivial (G.induce (s : Set V)) :=
    QuatUnitGainGraph.ext rfl (funext fun u ↦ funext fun v ↦ by
      simp [QuatUnitGainGraph.induce_gain, QuatUnitGainGraph.trivial_gain])
  rw [hind, QuatUnitGainGraph.rowLeftRank_trivial_eq_rank,
    QuatUnitGainGraph.rowLeftRank_trivial_eq_rank] at h2
  exact ⟨s, h1, h2, h3⟩

end FullRankSubgraph

end Papers.arxiv_2504_06674
