module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.FastComponents
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.List.Chain

/-!
# Linear-in-Edges Exploration Time for Random Spanning Trees of a Graph

Formalization of the auxiliary meta-edge tree schedule and Theorem `thm:orderm` (Section 1.2 and
Section 4) of Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of
Random Spanning Tree Models* (`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `exploration_time_linear_in_edges`: every RST model supported on spanning trees of a connected
  graph $G$ on $n$ vertices with $m$ edges satisfies $\mathrm{Texp}(\mathcal{G}) \le 54m$ with
  probability at least $1 - \exp(-c\, m^{1/6})$ (`thm:orderm`).

## Source correspondence

- Section 1.2 (`arXiv:2508.03361v1`, `main.tex` L145–151): `thm:orderm`.
- Section 4 (`arXiv:2508.03361v1`, `main.tex` L1208–1240): auxiliary meta-tree $H$, Euler tour
  backbone/meta-edge waiting bounds, and proof of `thm:orderm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Papers.arxiv_2508_03361 ENNReal NNReal

/-! ### Auxiliary tree construction and main theorem (`thm:orderm`) -/

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top ν _)).trans probReal_univ.le

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    ν.real sᶜ = 1 - ν.real s := by
  rw [measureReal_compl hs, probReal_univ]

private lemma rpow_twelfth_powers {m : ℕ} (hm : 1 ≤ m) :
    let r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
    0 < r ∧
      (m : ℝ) = r ^ 12 ∧
      (m : ℝ) ^ ((1 : ℝ) / 6) = r ^ 2 ∧
      (m : ℝ) ^ ((1 : ℝ) / 4) = r ^ 3 := by
  intro r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hm_pos _
  refine ⟨hr_pos, ?_, ?_, ?_⟩
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  · dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num

private lemma reachable_sup_fromEdgeSet_singleton {V : Type*} {G₀ : SimpleGraph V} {q q' : V} :
    ∀ {a b : V}, (G₀ ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).Walk a b →
      G₀.Reachable a b ∨ (G₀.Reachable a q ∧ G₀.Reachable q' b) ∨
        (G₀.Reachable a q' ∧ G₀.Reachable q b)
  | _, _, .nil => Or.inl (Reachable.refl _)
  | a, b, @Walk.cons _ _ _ c _ hadj p => by
    rcases reachable_sup_fromEdgeSet_singleton p with hcb | ⟨hcq, hq'b⟩ | ⟨hcq', hqb⟩
    · rcases hadj with hadj0 | ⟨hedge, _⟩
      · exact Or.inl (hadj0.reachable.trans hcb)
      · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hedge) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hcb⟩)
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hcb⟩)
    · rcases hadj with hadj0 | ⟨hedge, _⟩
      · exact Or.inr (Or.inl ⟨hadj0.reachable.trans hcq, hq'b⟩)
      · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hedge) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hq'b⟩)
        · exact Or.inl hq'b
    · rcases hadj with hadj0 | ⟨hedge, _⟩
      · exact Or.inr (Or.inr ⟨hadj0.reachable.trans hcq', hqb⟩)
      · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hedge) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hqb
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hqb⟩)

private lemma isAcyclic_sup_fromEdgeSet_singleton {V : Type*} {H : SimpleGraph V}
    (hH : H.IsAcyclic) {q q' : V} (hnot : ¬ H.Reachable q q') :
    (H ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).IsAcyclic ∧
      (H ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).edgeSet = insert s(q, q') H.edgeSet ∧
      s(q, q') ∉ H.edgeSet := by
  have hqq' : q ≠ q' := fun h ↦ hnot (h ▸ Reachable.refl _)
  have hnot_mem : s(q, q') ∉ H.edgeSet := fun h ↦ hnot (Adj.reachable h)
  have hedges : (H ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).edgeSet = insert s(q, q') H.edgeSet := by
    ext e
    simp only [edgeSet_sup, Set.mem_union, edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simpa [Sym2.mk_isDiag_iff] using hqq'⟩
      · exact Or.inl h
  refine ⟨SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v hadj ↦ ?_, hedges, hnot_mem⟩
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  by_cases he : s(u, v) = s(q, q')
  · have hdel : (H ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).deleteEdges {s(u, v)} = H := by
      apply SimpleGraph.edgeSet_inj.mp
      rw [edgeSet_deleteEdges, hedges, he]
      ext e
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
        fun hH' ↦ ⟨Or.inr hH', fun heq ↦ hnot_mem (heq ▸ hH')⟩⟩
    rw [hdel] at p
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot p.reachable
    · exact hnot p.reachable.symm
  · have hadjH : H.Adj u v := by
      rcases hadj with h1 | ⟨hedge, _⟩
      · exact h1
      · exact absurd (Set.mem_singleton_iff.mp hedge) he
    let G₀ := H.deleteEdges {s(u, v)}
    have hG₀_le : G₀ ≤ H := H.deleteEdges_le _
    have hbr : ¬ G₀.Reachable u v :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hH hadjH)
    have hsub_del : (H ⊔ SimpleGraph.fromEdgeSet {s(q, q')}).deleteEdges {s(u, v)} ≤
        G₀ ⊔ SimpleGraph.fromEdgeSet {s(q, q')} := by
      intro a b hab
      rw [deleteEdges_adj] at hab
      rcases hab.1 with hH' | hF'
      · exact Or.inl (deleteEdges_adj.mpr ⟨hH', hab.2⟩)
      · exact Or.inr hF'
    rcases reachable_sup_fromEdgeSet_singleton (p.mapLe hsub_del) with
      huv | ⟨huq, hq'v⟩ | ⟨huq', hqv⟩
    · exact hbr huv
    · exact hnot ((hq'v.mono hG₀_le).trans (hadjH.symm.reachable.trans (huq.mono hG₀_le))).symm
    · exact hnot ((hqv.mono hG₀_le).trans (hadjH.symm.reachable.trans (huq'.mono hG₀_le)))

private lemma exists_auxTree_connecting_backbone {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    {G F F_fast : SimpleGraph V} (hG_conn : G.Connected)
    (hF_acyclic : F.IsAcyclic) (hF_fast_le : F_fast ≤ F) (hF_fast_acyclic : F_fast.IsAcyclic)
    (hμ : μ {T | T ≤ G ∧ T.IsTree}ᶜ = 0)
    {m : ℕ} (hm : 100 ^ 12 ≤ m) (hm_eq : G.edgeSet.ncard = m)
    (hF_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e)
    (hF_weight : ∀ e ∈ F_fast.edgeSet,
      edgeWeight μ e ≤ 4 * (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2)
    (hF_diam : ∀ u v : V, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / ((m : ℝ) ^ ((1 : ℝ) / 4)))
    (hF_comps : (Nat.card F_fast.ConnectedComponent : ℝ) ≤
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 + 1 + 12 * ((m : ℝ) ^ ((1 : ℝ) / 4))) :
    let α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
    let W_cross : ℕ := ⌊11 * (m : ℝ) / α⌋₊
    ∃ (H : SimpleGraph V) (metaEdges : List (V × V)),
      F ≤ H ∧ H.IsTree ∧
      metaEdges.length + 1 = Nat.card F.ConnectedComponent ∧
      (∀ e ∈ H.edgeSet, e ∈ F.edgeSet ∨ ∃ p ∈ metaEdges, e = s(p.1, p.2)) ∧
      ∀ p ∈ metaEdges,
        1 - 6 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤
          (rstMeasure μ).real {𝒢 | ∀ i < m ^ 2,
            (∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
              ∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
                reachTimeFrom 𝒢 i q q' ≤ (W_cross : ℕ∞)) ∧
            (∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
              ∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
                reachTimeFrom 𝒢 i q' q ≤ (W_cross : ℕ∞))} := by
  intro α W_cross
  have : Nonempty V := hG_conn.nonempty
  suffices ∀ k : ℕ, ∀ H_cur : SimpleGraph V,
      Nat.card H_cur.ConnectedComponent = k + 1 →
      F ≤ H_cur → H_cur.IsAcyclic →
      ∃ (H : SimpleGraph V) (metaEdges : List (V × V)),
        H_cur ≤ H ∧ H.IsTree ∧
        metaEdges.length = k ∧
        (∀ e ∈ H.edgeSet, e ∈ H_cur.edgeSet ∨ ∃ p ∈ metaEdges, e = s(p.1, p.2)) ∧
        ∀ p ∈ metaEdges,
          1 - 6 * (Nat.card V : ℝ) ^ 6 * Real.exp (-α) ≤
            (rstMeasure μ).real {𝒢 | ∀ i < m ^ 2,
              (∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
                ∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
                  reachTimeFrom 𝒢 i q q' ≤ (W_cross : ℕ∞)) ∧
              (∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
                ∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
                  reachTimeFrom 𝒢 i q' q ≤ (W_cross : ℕ∞))} by
    have hc_pos : 0 < Nat.card F.ConnectedComponent := Nat.card_pos
    rcases this (Nat.card F.ConnectedComponent - 1) F (Nat.sub_add_cancel hc_pos).symm
      le_rfl hF_acyclic with ⟨H, metaEdges, hFH, hH_tree, hlen, hedges, hgood⟩
    exact ⟨H, metaEdges, hFH, hH_tree, by omega, hedges, hgood⟩
  intro k
  induction k with
  | zero =>
    intro H_cur hc hFH hacyc
    have hconn : H_cur.Connected := SimpleGraph.card_connectedComponent_eq_one_iff.mp hc
    exact ⟨H_cur, [], le_rfl, ⟨hconn, hacyc⟩, rfl, fun _ he ↦ Or.inl he, fun _ hp ↦ nomatch hp⟩
  | succ k ih =>
    intro H_cur hc hFH hacyc
    obtain ⟨x₀⟩ := hG_conn.nonempty
    let C₀ := H_cur.connectedComponentMk x₀
    have hnot_conn : ¬ H_cur.Connected := fun hconn ↦ by
      have h1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
      omega
    have hex_ne : ∃ C₁ : H_cur.ConnectedComponent, C₁ ≠ C₀ := by
      by_contra hall
      push Not at hall
      apply hnot_conn
      refine ⟨fun a b ↦ ConnectedComponent.exact ?_⟩
      rw [hall (H_cur.connectedComponentMk a), hall (H_cur.connectedComponentMk b)]
    rcases hex_ne with ⟨C₁, hC₁_ne⟩
    let φ : F_fast.ConnectedComponent → H_cur.ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE (hF_fast_le.trans hFH))
    let A : Set F_fast.ConnectedComponent := {Q | φ Q = C₀}
    let B : Set F_fast.ConnectedComponent := {Q | φ Q ≠ C₀}
    have hA : A.Nonempty := ⟨F_fast.connectedComponentMk x₀, rfl⟩
    have hB : B.Nonempty := by
      rcases C₁.exists_rep with ⟨x₁, hx₁⟩
      refine ⟨F_fast.connectedComponentMk x₁, fun heq ↦ hC₁_ne ?_⟩
      change φ (F_fast.connectedComponentMk x₁) = C₀ at heq
      rw [← hx₁]
      exact heq
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    have hAB_univ : A ∪ B = Set.univ := by
      ext Q; simp [A, B, em (φ Q = C₀)]
    rcases exists_fast_crossing_pair_symm μ hG_conn hF_fast_acyclic hμ hm hm_eq
      hF_prob hF_weight hF_diam hF_comps hA hB hAB_disj hAB_univ with
      ⟨Q, hQ, Q', hQ', hprob⟩
    let q := Q.exists_rep.choose
    let q' := Q'.exists_rep.choose
    have hq_comp : F_fast.connectedComponentMk q = Q := Q.exists_rep.choose_spec
    have hq'_comp : F_fast.connectedComponentMk q' = Q' := Q'.exists_rep.choose_spec
    have hnot_reach : ¬ H_cur.Reachable q q' := by
      intro hr
      have heq : φ Q = φ Q' := by
        rw [← hq_comp, ← hq'_comp]
        exact ConnectedComponent.sound hr
      exact hQ' (heq.symm.trans hQ)
    obtain ⟨hnext_acyc, hnext_edges, hnot_mem⟩ :=
      isAcyclic_sup_fromEdgeSet_singleton hacyc hnot_reach
    let H_next := H_cur ⊔ SimpleGraph.fromEdgeSet {s(q, q')}
    have hc_next : Nat.card H_next.ConnectedComponent = k + 1 := by
      have h1 := hnext_acyc.ncard_edgeSet_add_card_connectedComponent
      have h2 := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hfin : H_cur.edgeSet.Finite := Set.toFinite _
      have h3 : H_next.edgeSet.ncard = H_cur.edgeSet.ncard + 1 := by
        rw [hnext_edges, Set.ncard_insert_of_notMem hnot_mem hfin]
      change H_next.edgeSet.ncard + Nat.card H_next.ConnectedComponent = Nat.card V at h1
      change H_cur.edgeSet.ncard + Nat.card H_cur.ConnectedComponent = Nat.card V at h2
      omega
    rcases ih H_next hc_next (hFH.trans le_sup_left) hnext_acyc with
      ⟨H, metaEdges, hnext_H, hH_tree, hlen, hedges, hgood⟩
    refine ⟨H, (q, q') :: metaEdges, le_sup_left.trans hnext_H, hH_tree, by simp [hlen],
      fun e he ↦ ?_, fun p hp ↦ ?_⟩
    · rcases hedges e he with he_next | ⟨p, hp, rfl⟩
      · rw [hnext_edges, Set.mem_insert_iff] at he_next
        rcases he_next with rfl | he_cur
        · exact Or.inr ⟨(q, q'), List.mem_cons_self, rfl⟩
        · exact Or.inl he_cur
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simpa only [hq_comp, hq'_comp] using hprob
      · exact hgood p hp'

private inductive TourStep (V : Type*)
  | backbone (u v : V)
  | cross (u v : V)

private def TourStep.startV {V : Type*} : TourStep V → V
  | .backbone u _ => u
  | .cross u _ => u

private def TourStep.endV {V : Type*} : TourStep V → V
  | .backbone _ v => v
  | .cross _ v => v

private def crossCount {V : Type*} : List (TourStep V) → ℕ
  | [] => 0
  | .backbone _ _ :: rest => crossCount rest
  | .cross _ _ :: rest => crossCount rest + 1

private def backboneEdges {V : Type*} : List (TourStep V) → List (V × V)
  | [] => []
  | .backbone u v :: rest => (u, v) :: backboneEdges rest
  | .cross _ _ :: rest => backboneEdges rest

private def CanFollowBackboneWithGaps {V : Type*} (G : TemporalGraph V) (D : ℕ) :
    List (TourStep V) → ℕ → Prop
  | [], _ => True
  | .cross _ _ :: rest, b => CanFollowBackboneWithGaps (shift G D) D rest b
  | .backbone _ _ :: _, 0 => False
  | .backbone u v :: rest, b + 1 =>
      (ReachableIn G 1 u v ∧ CanFollowBackboneWithGaps (shift G 1) D rest b) ∨
        CanFollowBackboneWithGaps (shift G 1) D (.backbone u v :: rest) b

private lemma canFollowBackboneWithGaps_shift_one {V : Type*} :
    ∀ (r : List (TourStep V)) {G : TemporalGraph V} {D b : ℕ},
      CanFollowBackboneWithGaps (shift G 1) D r b → CanFollowBackboneWithGaps G D r (b + 1)
  | [], _, _, _, _ => by simp [CanFollowBackboneWithGaps]
  | .cross _ _ :: r', G, D, b, h => by
    simp only [CanFollowBackboneWithGaps] at h ⊢
    rw [shift_shift, Nat.add_comm 1 D, ← shift_shift] at h
    exact canFollowBackboneWithGaps_shift_one r' h
  | .backbone _ _ :: _, _, _, _, h => by
    simp only [CanFollowBackboneWithGaps]
    exact Or.inr h

private lemma canFollowBackboneWithGaps_tail {V : Type*} {G : TemporalGraph V} {D b : ℕ}
    {u v : V} {rest : List (TourStep V)}
    (h : CanFollowBackboneWithGaps G D (.backbone u v :: rest) b) :
    CanFollowBackboneWithGaps G D rest b := by
  induction b generalizing G with
  | zero => simp [CanFollowBackboneWithGaps] at h
  | succ b ih =>
    simp only [CanFollowBackboneWithGaps] at h
    rcases h with ⟨_, hrest⟩ | hskip
    · exact canFollowBackboneWithGaps_shift_one rest hrest
    · exact canFollowBackboneWithGaps_shift_one rest (ih hskip)

private lemma canFollowBackboneWithGaps_congr_prefix {V : Type*} {D : ℕ} :
    ∀ (steps : List (TourStep V)) (b : ℕ) {G₁ G₂ : TemporalGraph V},
      (∀ s < b + D * crossCount steps, G₁ s = G₂ s) →
      (CanFollowBackboneWithGaps G₁ D steps b ↔ CanFollowBackboneWithGaps G₂ D steps b)
  | [], _, _, _, _ => by simp [CanFollowBackboneWithGaps]
  | .cross _ _ :: rest, b, G₁, G₂, h => by
    simp only [CanFollowBackboneWithGaps]
    refine canFollowBackboneWithGaps_congr_prefix rest b fun s hs ↦ ?_
    simp only [shift_apply]
    apply h (D + s)
    simp only [crossCount, Nat.mul_add, Nat.mul_one]
    omega
  | .backbone _ _ :: _, 0, _, _, _ => by simp [CanFollowBackboneWithGaps]
  | .backbone u v :: rest, b + 1, G₁, G₂, h => by
    have h1 : ∀ s < 1, G₁ s = G₂ s := fun s hs ↦ by
      apply h s; simp only [crossCount]; omega
    have hshift : ∀ s < b + D * crossCount rest, shift G₁ 1 s = shift G₂ 1 s := fun s hs ↦ by
      simp only [shift_apply]; apply h (1 + s); simp only [crossCount]; omega
    have hshift_same : ∀ s < b + D * crossCount (.backbone u v :: rest),
        shift G₁ 1 s = shift G₂ 1 s := fun s hs ↦ by
      simp only [shift_apply]; apply h (1 + s); simp only [crossCount] at hs ⊢; omega
    simp only [CanFollowBackboneWithGaps]
    rw [reachableIn_congr_prefix h1 u v,
      canFollowBackboneWithGaps_congr_prefix rest b hshift,
      canFollowBackboneWithGaps_congr_prefix (.backbone u v :: rest) b hshift_same]

private lemma prob_not_canFollowBackboneWithGaps_le {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (D : ℕ)
    (steps : List (TourStep V)) (b : ℕ) :
    (rstMeasure μ).real {G | ¬ CanFollowBackboneWithGaps G D steps b} ≤
      geomWaitTail ((backboneEdges steps).map (fun e ↦ edgeProb μ s(e.1, e.2))) b := by
  induction steps generalizing b with
  | nil => simp [CanFollowBackboneWithGaps, backboneEdges]
  | cons st rest ih =>
    cases st with
    | cross u v =>
      have hpre : {G : TemporalGraph V |
          ¬ CanFollowBackboneWithGaps G D (.cross u v :: rest) b} =
          (fun G : TemporalGraph V ↦ shift G D) ⁻¹'
            {G' : TemporalGraph V | ¬ CanFollowBackboneWithGaps G' D rest b} := by
        ext G; simp [CanFollowBackboneWithGaps]
      have hmeas : MeasurableSet
          {G' : TemporalGraph V | ¬ CanFollowBackboneWithGaps G' D rest b} :=
        measurableSet_of_prefix' (b + D * crossCount rest) fun _ _ h ↦
          not_congr (canFollowBackboneWithGaps_congr_prefix rest b h)
      rw [hpre, rstMeasure_real_shift_preimage μ D hmeas]
      simpa [backboneEdges] using ih b
    | backbone u v =>
      simp only [backboneEdges, List.map_cons]
      induction b with
      | zero => rw [geomWaitTail_cons_zero]; exact probReal_le_one' _ _
      | succ b ihb =>
        let p : ℝ := (rstMeasure μ).real {G : TemporalGraph V | ReachableIn G 1 u v}
        have hqp : edgeProb μ s(u, v) ≤ p := edgeProb_le_prob_reachableIn_one μ (u, v)
        have hsub : {G : TemporalGraph V |
            ¬ CanFollowBackboneWithGaps G D (.backbone u v :: rest) (b + 1)} ⊆
            ({G | ReachableIn G 1 u v} ∩
              (fun G ↦ shift G 1) ⁻¹' {G' | ¬ CanFollowBackboneWithGaps G' D rest b}) ∪
            ({G | ReachableIn G 1 u v}ᶜ ∩
              (fun G ↦ shift G 1) ⁻¹'
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b}) := by
          intro G hG
          simp only [Set.mem_ofPred_eq, CanFollowBackboneWithGaps, not_or, not_and] at hG
          by_cases hr : ReachableIn G 1 u v
          · exact Or.inl ⟨hr, hG.1 hr⟩
          · exact Or.inr ⟨hr, hG.2⟩
        have hmeas1 : MeasurableSet
            {G' : TemporalGraph V | ¬ CanFollowBackboneWithGaps G' D rest b} :=
          measurableSet_of_prefix' (b + D * crossCount rest) fun _ _ h ↦
            not_congr (canFollowBackboneWithGaps_congr_prefix rest b h)
        have hmeas2 : MeasurableSet
            {G' : TemporalGraph V |
              ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} :=
          measurableSet_of_prefix' (b + D * crossCount (.backbone u v :: rest)) fun _ _ h ↦
            not_congr (canFollowBackboneWithGaps_congr_prefix (.backbone u v :: rest) b h)
        have hpref : ∀ G₁ G₂ : TemporalGraph V, (∀ s < 1, G₁ s = G₂ s) →
            (G₁ ∈ {G | ReachableIn G 1 u v} ↔ G₂ ∈ {G | ReachableIn G 1 u v}) :=
          fun _ _ h ↦ reachableIn_congr_prefix h u v
        have hpref_compl : ∀ G₁ G₂ : TemporalGraph V, (∀ s < 1, G₁ s = G₂ s) →
            (G₁ ∈ ({G | ReachableIn G 1 u v} : Set (TemporalGraph V))ᶜ ↔
              G₂ ∈ ({G | ReachableIn G 1 u v} : Set (TemporalGraph V))ᶜ) :=
          fun G₁ G₂ h ↦ not_congr (hpref G₁ G₂ h)
        have hstep1 :
            (rstMeasure μ).real
              {G | ¬ CanFollowBackboneWithGaps G D (.backbone u v :: rest) (b + 1)} ≤
              p * (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} +
              (1 - p) * (rstMeasure μ).real
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} := by
          calc (rstMeasure μ).real
                {G | ¬ CanFollowBackboneWithGaps G D (.backbone u v :: rest) (b + 1)}
              ≤ (rstMeasure μ).real
                  (({G | ReachableIn G 1 u v} ∩
                    (fun G ↦ shift G 1) ⁻¹' {G' | ¬ CanFollowBackboneWithGaps G' D rest b}) ∪
                  ({G | ReachableIn G 1 u v}ᶜ ∩
                    (fun G ↦ shift G 1) ⁻¹'
                      {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b})) :=
                measureReal_mono hsub (measure_ne_top (rstMeasure μ) _)
            _ ≤ (rstMeasure μ).real ({G | ReachableIn G 1 u v} ∩
                    (fun G ↦ shift G 1) ⁻¹' {G' | ¬ CanFollowBackboneWithGaps G' D rest b}) +
                  (rstMeasure μ).real ({G | ReachableIn G 1 u v}ᶜ ∩
                    (fun G ↦ shift G 1) ⁻¹'
                      {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b}) :=
                measureReal_union_le _ _
            _ = p * (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} +
                  (1 - p) * (rstMeasure μ).real
                    {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} := by
                rw [rstMeasure_real_inter_shift_eq_mul μ 1 hpref hmeas1,
                  rstMeasure_real_inter_shift_eq_mul μ 1 hpref_compl hmeas2,
                  probReal_compl_eq _ (measurableSet_reachableIn 1 u v)]
        have hmono_u :
            (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} ≤
              (rstMeasure μ).real
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} :=
          measureReal_mono (fun G hnot hcan ↦ hnot (canFollowBackboneWithGaps_tail hcan))
            (measure_ne_top (rstMeasure μ) _)
        have hstep2 :
            p * (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} +
              (1 - p) * (rstMeasure μ).real
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} ≤
            edgeProb μ s(u, v) *
              (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} +
              (1 - edgeProb μ s(u, v)) * (rstMeasure μ).real
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} := by
          have hdiff := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hqp) (sub_nonneg.mpr hmono_u)
          linarith
        have hstep3 :
            edgeProb μ s(u, v) *
              (rstMeasure μ).real {G' | ¬ CanFollowBackboneWithGaps G' D rest b} +
              (1 - edgeProb μ s(u, v)) * (rstMeasure μ).real
                {G' | ¬ CanFollowBackboneWithGaps G' D (.backbone u v :: rest) b} ≤
            edgeProb μ s(u, v) *
              geomWaitTail ((backboneEdges rest).map (fun e ↦ edgeProb μ s(e.1, e.2))) b +
              (1 - edgeProb μ s(u, v)) *
                geomWaitTail (edgeProb μ s(u, v) ::
                  (backboneEdges rest).map (fun e ↦ edgeProb μ s(e.1, e.2))) b :=
          add_le_add
            (mul_le_mul_of_nonneg_left (ih b) (edgeProb_nonneg μ _))
            (mul_le_mul_of_nonneg_left ihb (sub_nonneg.mpr (edgeProb_le_one μ _)))
        rw [geomWaitTail_cons_succ]
        exact hstep1.trans (hstep2.trans hstep3)

private def TourStep.ValidMeta {V : Type*} (metaPairs : List (V × V)) : TourStep V → Prop
  | .backbone _ _ => True
  | .cross u v => (u, v) ∈ metaPairs

private def temporalWalkCast {V : Type*} {G₁ G₂ : TemporalGraph V} (hG : G₁ = G₂)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : TemporalWalk G₁ T₁ u₁ v₁) : TemporalWalk G₂ T₂ u₂ v₂ where
  length := w.length
  verts := w.verts
  times := w.times
  start_eq := w.start_eq.trans hu
  end_eq := w.end_eq.trans hv
  times_lt i := lt_of_lt_of_le (w.times_lt i) hT
  times_strictMono := w.times_strictMono
  adj i := hG ▸ w.adj i

private lemma canFollowBackboneWithGaps_exists_walk {V : Type*} {G₀ : TemporalGraph V}
    {D M_bound : ℕ} (hD_pos : 1 ≤ D) {metaPairs : List (V × V)}
    (hmeta : ∀ s < M_bound, ∀ u v, (u, v) ∈ metaPairs → ReachableIn (shift G₀ s) D u v) :
    ∀ (st₁ : TourStep V) (rest : List (TourStep V)) (b t₀ : ℕ),
      t₀ + b + D * crossCount (st₁ :: rest) ≤ M_bound →
      (st₁ :: rest).IsChain (fun a c ↦ a.endV = c.startV) →
      (∀ st ∈ st₁ :: rest, st.ValidMeta metaPairs) →
      CanFollowBackboneWithGaps (shift G₀ t₀) D (st₁ :: rest) b →
      ∃ (z : V) (w : TemporalWalk (shift G₀ t₀) (b + D * crossCount (st₁ :: rest))
          st₁.startV z),
        ∀ st ∈ st₁ :: rest, st.endV ∈ w.visited
  | .cross u v, [], b, t₀, hbound, _, hmem, _ => by
    dsimp only [TourStep.startV]
    have hbd : t₀ < M_bound := by
      simp only [crossCount, Nat.zero_add, Nat.mul_one] at hbound; omega
    rcases hmeta t₀ hbd u v (hmem _ List.mem_cons_self) with ⟨w₁⟩
    have hT : D ≤ b + D * crossCount [.cross u v] := by simp [crossCount]
    let w : TemporalWalk (shift G₀ t₀) (b + D * crossCount [.cross u v]) u v :=
      temporalWalkCast rfl hT rfl rfl w₁
    have hvis : w.visited = w₁.visited := rfl
    refine ⟨v, w, fun st' hst' ↦ ?_⟩
    rw [hvis]
    rcases List.mem_singleton.mp hst' with rfl
    exact w₁.end_mem_visited
  | .backbone u v, [], b, t₀, hbound, _, _, hcan => by
    dsimp only [TourStep.startV]
    induction b generalizing t₀ with
    | zero => simp [CanFollowBackboneWithGaps] at hcan
    | succ b ih =>
      simp only [CanFollowBackboneWithGaps] at hcan
      rcases hcan with ⟨⟨w₁⟩, _⟩ | hskip
      · have hT : 1 ≤ (b + 1) + D * crossCount [.backbone u v] := by simp [crossCount]
        let w : TemporalWalk (shift G₀ t₀) ((b + 1) + D * crossCount [.backbone u v]) u v :=
          temporalWalkCast rfl hT rfl rfl w₁
        have hvis : w.visited = w₁.visited := rfl
        refine ⟨v, w, fun st' hst' ↦ ?_⟩
        rw [hvis]
        rcases List.mem_singleton.mp hst' with rfl
        exact w₁.end_mem_visited
      · rw [shift_shift] at hskip
        rcases ih (t₀ + 1) (by simp only [crossCount] at hbound ⊢; omega) hskip with ⟨z, w₂, hw₂⟩
        let w₂' : TemporalWalk (shift (shift G₀ t₀) 1)
            (b + D * crossCount [.backbone u v]) u z :=
          temporalWalkCast (shift_shift G₀ t₀ 1).symm le_rfl rfl rfl w₂
        have hT : 1 + (b + D * crossCount [.backbone u v]) ≤
            (b + 1) + D * crossCount [.backbone u v] := by simp [crossCount]; omega
        let w₀ := TemporalWalk.nil (shift G₀ t₀) 1 u
        let w : TemporalWalk (shift G₀ t₀) ((b + 1) + D * crossCount [.backbone u v]) u z :=
          temporalWalkCast rfl hT rfl rfl (w₀.appendShift w₂')
        have hvis : w.visited = w₀.visited ∪ w₂.visited :=
          TemporalWalk.visited_appendShift w₀ w₂'
        refine ⟨z, w, fun st' hst' ↦ ?_⟩
        rw [hvis]
        exact Or.inr (hw₂ st' hst')
  | .cross u v, st₂ :: rest, b, t₀, hbound, hchain, hmem, hcan => by
    dsimp only [TourStep.startV]
    rw [List.isChain_cons_cons] at hchain
    rcases hchain with ⟨hend_eq, hchain'⟩
    simp only [TourStep.endV] at hend_eq
    simp only [CanFollowBackboneWithGaps] at hcan
    rw [shift_shift] at hcan
    have hbound' : (t₀ + D) + b + D * crossCount (st₂ :: rest) ≤ M_bound := by
      simp only [crossCount, Nat.mul_add, Nat.mul_one] at hbound; omega
    rcases canFollowBackboneWithGaps_exists_walk hD_pos hmeta st₂ rest b (t₀ + D) hbound' hchain'
      (fun st hst ↦ hmem st (List.mem_cons_of_mem _ hst)) hcan with ⟨z, w₂, hw₂⟩
    rcases hmeta t₀ (by simp only [crossCount, Nat.mul_add, Nat.mul_one] at hbound; omega) u v
      (hmem _ List.mem_cons_self) with ⟨w₁⟩
    let w₂' : TemporalWalk (shift (shift G₀ t₀) D) (b + D * crossCount (st₂ :: rest)) v z :=
      temporalWalkCast (shift_shift G₀ t₀ D).symm le_rfl hend_eq.symm rfl w₂
    have hcat : D + (b + D * crossCount (st₂ :: rest)) ≤
        b + D * crossCount (.cross u v :: st₂ :: rest) := by
      simp only [crossCount]; linarith
    let w : TemporalWalk (shift G₀ t₀) (b + D * crossCount (.cross u v :: st₂ :: rest)) u z :=
      temporalWalkCast rfl hcat rfl rfl (w₁.appendShift w₂')
    have hvis : w.visited = w₁.visited ∪ w₂.visited :=
      TemporalWalk.visited_appendShift w₁ w₂'
    refine ⟨z, w, fun st hst ↦ ?_⟩
    rw [hvis]
    rcases List.mem_cons.mp hst with rfl | hst'
    · exact Or.inl w₁.end_mem_visited
    · exact Or.inr (hw₂ st hst')
  | .backbone u v, st₂ :: rest, b, t₀, hbound, hchain, hmem, hcan => by
    dsimp only [TourStep.startV]
    rw [List.isChain_cons_cons] at hchain
    rcases hchain with ⟨hend_eq, hchain'⟩
    simp only [TourStep.endV] at hend_eq
    induction b generalizing t₀ with
    | zero => simp [CanFollowBackboneWithGaps] at hcan
    | succ b ih =>
      simp only [CanFollowBackboneWithGaps] at hcan
      rcases hcan with ⟨⟨w₁⟩, hrest⟩ | hskip
      · rw [shift_shift] at hrest
        have hbound' : (t₀ + 1) + b + D * crossCount (st₂ :: rest) ≤ M_bound := by
          simp only [crossCount] at hbound; omega
        rcases canFollowBackboneWithGaps_exists_walk hD_pos hmeta st₂ rest b (t₀ + 1) hbound'
          hchain' (fun st hst ↦ hmem st (List.mem_cons_of_mem _ hst)) hrest with ⟨z, w₂, hw₂⟩
        let w₂' : TemporalWalk (shift (shift G₀ t₀) 1) (b + D * crossCount (st₂ :: rest)) v z :=
          temporalWalkCast (shift_shift G₀ t₀ 1).symm le_rfl hend_eq.symm rfl w₂
        have hcat : 1 + (b + D * crossCount (st₂ :: rest)) ≤
            (b + 1) + D * crossCount (.backbone u v :: st₂ :: rest) := by
          simp only [crossCount]; omega
        let w : TemporalWalk (shift G₀ t₀)
            ((b + 1) + D * crossCount (.backbone u v :: st₂ :: rest)) u z :=
          temporalWalkCast rfl hcat rfl rfl (w₁.appendShift w₂')
        have hvis : w.visited = w₁.visited ∪ w₂.visited :=
          TemporalWalk.visited_appendShift w₁ w₂'
        refine ⟨z, w, fun st hst ↦ ?_⟩
        rw [hvis]
        rcases List.mem_cons.mp hst with rfl | hst'
        · exact Or.inl w₁.end_mem_visited
        · exact Or.inr (hw₂ st hst')
      · rw [shift_shift] at hskip
        have hbound' :
            (t₀ + 1) + b + D * crossCount (.backbone u v :: st₂ :: rest) ≤ M_bound := by
          simp only [crossCount] at hbound ⊢; omega
        rcases ih (t₀ + 1) hbound' hskip with ⟨z, w₂, hw₂⟩
        let w₂' : TemporalWalk (shift (shift G₀ t₀) 1)
            (b + D * crossCount (.backbone u v :: st₂ :: rest)) u z :=
          temporalWalkCast (shift_shift G₀ t₀ 1).symm le_rfl rfl rfl w₂
        have hcat : 1 + (b + D * crossCount (.backbone u v :: st₂ :: rest)) ≤
            (b + 1) + D * crossCount (.backbone u v :: st₂ :: rest) := by omega
        let w₀ := TemporalWalk.nil (shift G₀ t₀) 1 u
        let w : TemporalWalk (shift G₀ t₀)
            ((b + 1) + D * crossCount (.backbone u v :: st₂ :: rest)) u z :=
          temporalWalkCast rfl hcat rfl rfl (w₀.appendShift w₂')
        have hvis : w.visited = w₀.visited ∪ w₂.visited :=
          TemporalWalk.visited_appendShift w₀ w₂'
        refine ⟨z, w, fun st hst ↦ ?_⟩
        rw [hvis]
        exact Or.inr (hw₂ st hst)

private lemma log_le_three_add_div_sixteen {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 3 + x / 16 := by
  have hx16 : 0 < x / 16 := by linarith
  have h1 : Real.log (x / 16) ≤ x / 16 - 1 := Real.log_le_sub_one_of_pos hx16
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith

/-- **Theorem `thm:orderm`** (`arXiv:2508.03361v1`, Section 1.2 & Section 4): there exist constants
$c > 0$ and $N_0, M_0 \in \mathbb{N}$ such that for every connected graph $G$ on $n \ge N_0$
vertices with $m \ge M_0$ edges and every probability distribution $\mu$ supported on spanning
trees of $G$, a random temporal graph $\mathcal{G} \sim (\mathcal{T}, \mu)$ satisfies
$\mathrm{Texp}(\mathcal{G}) \le 54 m$ with probability at least $1 - \exp(-c\, m^{1/6})$. -/
theorem exploration_time_linear_in_edges :
    ∃ (c : ℝ) (N₀ M₀ : ℕ), 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)), G.Connected → M₀ ≤ G.edgeSet.ncard →
          ∀ (μ : Measure (SimpleGraph (Fin n))) [IsProbabilityMeasure μ],
            μ {F | F ≤ G ∧ F.IsTree}ᶜ = 0 →
              1 - Real.exp (-c * (G.edgeSet.ncard : ℝ) ^ ((1 : ℝ) / 6)) ≤
                (rstMeasure μ).real {𝒢 | texp 𝒢 ≤ ((54 * G.edgeSet.ncard : ℕ) : ℕ∞)} := by
  classical
  refine ⟨1 / 2, 2, (10 ^ 36) ^ 12, by norm_num, ?_⟩
  intro n hn G hG_conn hm_ge μ _ hμ
  set m : ℕ := G.edgeSet.ncard
  have hm_100 : 100 ^ 12 ≤ m := le_trans (by norm_num) hm_ge
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm_100
  obtain ⟨hr_pos, hm_r12, hα_r2, hβ_r3⟩ := rpow_twelfth_powers hm1
  set r : ℝ := (m : ℝ) ^ ((1 : ℝ) / 12)
  set α : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6)
  set β : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4)
  have hα_eq : α = r ^ 2 := hα_r2
  have hβ_eq : β = r ^ 3 := hβ_r3
  have hr_large : (10 : ℝ) ^ 36 ≤ r := by
    have h10 : ((10 : ℝ) ^ 36) = (((10 : ℝ) ^ 36) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 36), ← Real.rpow_mul (by positivity)]; norm_num
    rw [h10]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm_ge) (by norm_num)
  have hr100 : 100 ≤ r := le_trans (by norm_num) hr_large
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_card : G.edgeFinset.card = m := by
    rw [show m = G.edgeSet.ncard from rfl, Set.ncard_eq_toFinset_card' G.edgeSet]; rfl
  rcases exists_spanningTree_weight_le_of_support (fun _ hF ↦ hF) μ hμ with
    ⟨T_min, hT_le_G, hT_tree, hT_prob, hT_sum_raw⟩
  have hT_sum : ∑ e ∈ T_min.edgeFinset, edgeWeight μ e ≤ (m : ℝ) := by
    simpa [hm_card] using hT_sum_raw
  have hw_nonneg : ∀ e ∈ T_min.edgeSet, 0 ≤ edgeWeight μ e := fun _ _ ↦ edgeWeight_nonneg μ _
  let M : ℝ := (m : ℝ) / 4
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hW_4M : ∑ e ∈ T_min.edgeFinset, edgeWeight μ e ≤ 4 * M := by dsimp only [M]; linarith
  have hαβ : 4 * M / α ^ 2 ≤ M / (6 * β) := by
    dsimp only [M]; rw [hm_r12, hα_eq, hβ_eq]
    have h1 : 4 * (r ^ 12 / 4) / (r ^ 2) ^ 2 = r ^ 8 := by field_simp
    have h2 : r ^ 12 / 4 / (6 * r ^ 3) = r ^ 9 / 24 := by field_simp; ring
    rw [h1, h2]; nlinarith [pow_pos hr_pos 8]
  have hback := backbone_removed_card_le hT_tree hw_nonneg hM_pos hα_pos hW_4M
  let L : Set (Sym2 (Fin n)) := {e ∈ T_min.edgeSet | edgeWeight μ e ≤ 4 * M / α}
  let F : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet L
  have hF_le_T : F ≤ T_min := by
    rw [SimpleGraph.fromEdgeSet_le]; exact fun _ he ↦ he.1.1
  have hF_acyc : F.IsAcyclic := hT_tree.isAcyclic.anti hF_le_T
  have hF_comps : (Nat.card F.ConnectedComponent : ℝ) ≤ α + 1 := hback.2
  rcases exists_fast_forest_partition hT_tree hw_nonneg hM_pos hα_pos hβ_pos hW_4M hαβ with
    ⟨F_fast, hF_fast_le, hF_fast_acyc, hF_fast_w, hF_fast_diam, hF_fast_comps⟩
  have hF_fast_le_T : F_fast ≤ T_min := hF_fast_le.trans hF_le_T
  have hF_fast_prob : ∀ e ∈ F_fast.edgeSet, 0 < edgeProb μ e := fun e he ↦
    hT_prob e (edgeSet_mono hF_fast_le_T he)
  have hF_fast_w' : ∀ e ∈ F_fast.edgeSet, edgeWeight μ e ≤ 4 * (m : ℝ) / α ^ 2 := fun e he ↦ by
    have h1 := hF_fast_w e he
    have h4M : 4 * M = (m : ℝ) := by dsimp only [M]; ring
    linarith [show 4 * M / α ^ 2 = (m : ℝ) / α ^ 2 by rw [h4M],
      show (m : ℝ) / α ^ 2 ≤ 4 * (m : ℝ) / α ^ 2 by gcongr; linarith]
  have hF_fast_diam' : ∀ u v : Fin n, F_fast.Reachable u v →
      treePathWeight F_fast (edgeWeight μ) u v ≤ (m : ℝ) / β := fun u v hr ↦ by
    have h1 := hF_fast_diam u v hr
    have hM_le : M / β ≤ (m : ℝ) / β := by dsimp only [M]; gcongr; linarith
    exact h1.trans hM_le
  let W_cross : ℕ := ⌊11 * (m : ℝ) / α⌋₊
  rcases exists_auxTree_connecting_backbone μ hG_conn hF_acyc hF_fast_le hF_fast_acyc hμ
    hm_100 rfl hF_fast_prob hF_fast_w' hF_fast_diam' hF_fast_comps with
    ⟨H, metaEdges, hF_le_H, hH_tree, hmeta_len, hH_edges, hmeta_good⟩
  have hmeta_len_le : (metaEdges.length : ℝ) ≤ α := by
    have h1 : (metaEdges.length : ℝ) + 1 = (Nat.card F.ConnectedComponent : ℝ) := by
      exact_mod_cast hmeta_len
    linarith
  have hW_cross_pos : 1 ≤ W_cross := by
    dsimp only [W_cross]
    rw [Nat.one_le_floor_iff, hm_r12, hα_eq]
    have : 11 * r ^ 12 / r ^ 2 = 11 * r ^ 10 := by field_simp
    rw [this]; nlinarith [pow_pos hr_pos 10, show (100 : ℝ) ^ 10 ≤ r ^ 10 by gcongr]
  let goodMeta (p : Fin n × Fin n) : Set (TemporalGraph (Fin n)) :=
    {𝒢 | ∀ i < m ^ 2,
      (∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
        ∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
          reachTimeFrom 𝒢 i q q' ≤ (W_cross : ℕ∞)) ∧
      (∀ q' ∈ (F_fast.connectedComponentMk p.2).supp,
        ∀ q ∈ (F_fast.connectedComponentMk p.1).supp,
          reachTimeFrom 𝒢 i q' q ≤ (W_cross : ℕ∞))}
  let E_meta : Set (TemporalGraph (Fin n)) := ⋂ p ∈ metaEdges, goodMeta p
  have hE_meta_compl : (rstMeasure μ).real E_metaᶜ ≤
      (metaEdges.length : ℝ) * (6 * (n : ℝ) ^ 6 * Real.exp (-α)) := by
    have hsub : E_metaᶜ ⊆ ⋃ p ∈ metaEdges.toFinset, (goodMeta p)ᶜ := by
      intro 𝒢 h𝒢
      simp only [E_meta, Set.mem_compl_iff, Set.mem_iInter] at h𝒢
      push Not at h𝒢
      rcases h𝒢 with ⟨p, hp, hnot⟩
      exact Set.mem_iUnion₂.mpr ⟨p, List.mem_toFinset.mpr hp, hnot⟩
    calc (rstMeasure μ).real E_metaᶜ
        ≤ (rstMeasure μ).real (⋃ p ∈ metaEdges.toFinset, (goodMeta p)ᶜ) :=
          measureReal_mono hsub (measure_ne_top (rstMeasure μ) _)
      _ ≤ ∑ p ∈ metaEdges.toFinset, (rstMeasure μ).real (goodMeta p)ᶜ :=
          measureReal_biUnion_finset_le metaEdges.toFinset fun p ↦ (goodMeta p)ᶜ
      _ ≤ ∑ _p ∈ metaEdges.toFinset, (6 * (n : ℝ) ^ 6 * Real.exp (-α)) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hmeas : MeasurableSet (goodMeta p) := by
              refine measurableSet_of_prefix' (m ^ 2 + W_cross) fun G₁ G₂ h ↦ ?_
              refine forall₂_congr fun i hi ↦ and_congr ?_ ?_
              · refine forall₂_congr fun q _ ↦ forall₂_congr fun q' _ ↦ ?_
                simp only [reachTimeFrom_le_natCast_iff]
                exact reachableIn_congr_prefix (fun s hs ↦ by
                  simp only [shift_apply]; exact h (i + s) (by omega)) q q'
              · refine forall₂_congr fun q' _ ↦ forall₂_congr fun q _ ↦ ?_
                simp only [reachTimeFrom_le_natCast_iff]
                exact reachableIn_congr_prefix (fun s hs ↦ by
                  simp only [shift_apply]; exact h (i + s) (by omega)) q' q
            rw [probReal_compl_eq _ hmeas]
            have hg := hmeta_good p (List.mem_toFinset.mp hp)
            rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hg
            change 1 - 6 * (n : ℝ) ^ 6 * Real.exp (-α) ≤ (rstMeasure μ).real (goodMeta p) at hg
            linarith
      _ = (metaEdges.toFinset.card : ℝ) * (6 * (n : ℝ) ^ 6 * Real.exp (-α)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (metaEdges.length : ℝ) * (6 * (n : ℝ) ^ 6 * Real.exp (-α)) := by
          have hc : (metaEdges.toFinset.card : ℝ) ≤ (metaEdges.length : ℝ) := by
            exact_mod_cast List.toFinset_card_le metaEdges
          gcongr
  let metaPairs : List (Fin n × Fin n) := metaEdges ++ metaEdges.map Prod.swap
  let toStep (e : Fin n × Fin n) : TourStep (Fin n) :=
    if s(e.1, e.2) ∈ F.edgeSet then .backbone e.1 e.2 else .cross e.1 e.2
  have hE_back_v₀ : ∀ v₀ : Fin n,
      ∃ (steps : List (TourStep (Fin n))),
        (rstMeasure μ).real {𝒢 | ¬ CanFollowBackboneWithGaps 𝒢 W_cross steps (32 * m)} ≤
          Real.exp (-α) ∧
        ∀ 𝒢 ∈ E_meta, CanFollowBackboneWithGaps 𝒢 W_cross steps (32 * m) →
          ExploresIn 𝒢 Set.univ v₀ (54 * m) := by
    intro v₀
    rcases exists_directedTour_of_isTree hH_tree v₀ with ⟨tour⟩
    let steps := tour.steps.map toStep
    have hmeta_cnt : crossCount steps ≤ 2 * metaEdges.length := by
      have hcnt_eq : crossCount steps =
          (tour.steps.filter (fun e ↦ decide (s(e.1, e.2) ∉ F.edgeSet))).length := by
        dsimp only [steps]
        induction tour.steps with
        | nil => rfl
        | cons e es ih =>
          by_cases heF : s(e.1, e.2) ∈ F.edgeSet <;>
            simp only [List.map_cons, List.filter_cons, toStep, heF, ↓reduceIte,
              not_true_eq_false, not_false_eq_true, decide_true, decide_false,
              Bool.false_eq_true, crossCount, List.length_cons, ih]
      have hsub_filter : ∀ e ∈ tour.steps.filter (fun e ↦ decide (s(e.1, e.2) ∉ F.edgeSet)),
          ∃ p ∈ metaEdges, decide (s(e.1, e.2) = s(p.1, p.2)) = true := by
        intro e he
        rw [List.mem_filter] at he
        rcases hH_edges _ (H.mem_edgeSet.mpr (tour.valid e he.1)) with heF | ⟨p, hp, heq⟩
        · exact absurd heF (of_decide_eq_true he.2)
        · exact ⟨p, hp, decide_eq_true heq⟩
      have hlen_le : ∀ (ms : List (Fin n × Fin n)) (l : List (Fin n × Fin n)),
          (∀ e ∈ l, ∃ p ∈ ms, decide (s(e.1, e.2) = s(p.1, p.2)) = true) →
          l.length ≤ (ms.map (fun p ↦
            (l.filter (fun e ↦ decide (s(e.1, e.2) = s(p.1, p.2)))).length)).sum := by
        intro ms
        induction ms with
        | nil =>
          intro l hl
          cases l with
          | nil => simp
          | cons e _ => rcases hl e List.mem_cons_self with ⟨_, hp, _⟩; nomatch hp
        | cons p ms ih =>
          intro l hl
          have hpart := List.length_eq_length_filter_add
            (f := fun e ↦ decide (s(e.1, e.2) = s(p.1, p.2))) (l := l)
          have hrest : ∀ e ∈ l.filter (fun e ↦ !decide (s(e.1, e.2) = s(p.1, p.2))),
              ∃ q ∈ ms, decide (s(e.1, e.2) = s(q.1, q.2)) = true := by
            intro e he
            rcases List.mem_filter.mp he with ⟨he_mem, he_not⟩
            rcases hl e he_mem with ⟨q, hq, heq⟩
            rcases List.mem_cons.mp hq with hqp | hq'
            · subst hqp; rw [heq] at he_not; cases he_not
            · exact ⟨q, hq', heq⟩
          have ih' := ih _ hrest
          have hsum_le : ∀ (ms' : List (Fin n × Fin n)),
              (ms'.map fun q ↦ ((l.filter fun e ↦ !decide (s(e.1, e.2) = s(p.1, p.2))).filter
                fun e ↦ decide (s(e.1, e.2) = s(q.1, q.2))).length).sum ≤
              (ms'.map fun q ↦
                (l.filter fun e ↦ decide (s(e.1, e.2) = s(q.1, q.2))).length).sum := by
            intro ms'
            induction ms' with
            | nil => simp
            | cons q qs ihqs =>
              simp only [List.map_cons, List.sum_cons]
              have hsub1 : List.Sublist
                  ((l.filter fun e ↦ !decide (s(e.1, e.2) = s(p.1, p.2))).filter
                    (fun e ↦ decide (s(e.1, e.2) = s(q.1, q.2))))
                  (l.filter (fun e ↦ decide (s(e.1, e.2) = s(q.1, q.2)))) :=
                List.Sublist.filter _ List.filter_sublist
              exact Nat.add_le_add hsub1.length_le ihqs
          have hsum_ms := hsum_le ms
          simp only [List.map_cons, List.sum_cons]
          omega
      have hsum_two : ∀ (ms : List (Fin n × Fin n)),
          (ms.map (fun p ↦ ((tour.steps.filter (fun e ↦ decide (s(e.1, e.2) ∉ F.edgeSet))).filter
            (fun e ↦ decide (s(e.1, e.2) = s(p.1, p.2)))).length)).sum ≤ 2 * ms.length := by
        intro ms
        induction ms with
        | nil => simp
        | cons p ms ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hsub1 : List.Sublist
              ((tour.steps.filter (fun e ↦ decide (s(e.1, e.2) ∉ F.edgeSet))).filter
                (fun e ↦ decide (s(e.1, e.2) = s(p.1, p.2))))
              (tour.steps.filter (fun e ↦ decide (s(e.1, e.2) = s(p.1, p.2)))) :=
            List.Sublist.filter _ List.filter_sublist
          have h2 := tour.count_undir_le_two s(p.1, p.2)
          have hlen1 := hsub1.length_le
          omega
      rw [hcnt_eq]
      exact (hlen_le metaEdges _ hsub_filter).trans (hsum_two metaEdges)
    have htotal_time : 32 * m + W_cross * crossCount steps ≤ 54 * m := by
      have hreal : ((W_cross * crossCount steps : ℕ) : ℝ) ≤ 22 * (m : ℝ) := by
        push_cast
        have hW_le : (W_cross : ℝ) ≤ 11 * (m : ℝ) / α := Nat.floor_le (by positivity)
        have hmc : (crossCount steps : ℝ) ≤ 2 * α := by
          have h1 : (crossCount steps : ℝ) ≤ 2 * (metaEdges.length : ℝ) := by
            exact_mod_cast hmeta_cnt
          linarith
        calc (W_cross : ℝ) * (crossCount steps : ℝ)
            ≤ (11 * (m : ℝ) / α) * (2 * α) := by gcongr
          _ = 22 * (m : ℝ) := by field_simp; norm_num
      have hnat : W_cross * crossCount steps ≤ 22 * m := by exact_mod_cast hreal
      omega
    have h54_lt_sq : 54 * m < m ^ 2 := by
      have hm55 : 55 ≤ m := le_trans (by norm_num) hm_100
      nlinarith
    refine ⟨steps, ?_, ?_⟩
    · let qs := (backboneEdges steps).map (fun e ↦ edgeProb μ s(e.1, e.2))
      have hback_mem : ∀ e ∈ backboneEdges steps, s(e.1, e.2) ∈ F.edgeSet := by
        have haux : ∀ l : List (Fin n × Fin n),
            ∀ e ∈ backboneEdges (l.map toStep), s(e.1, e.2) ∈ F.edgeSet := by
          intro l
          induction l with
          | nil => intro _ h; nomatch h
          | cons x xs ih =>
            intro e he
            by_cases hxF : s(x.1, x.2) ∈ F.edgeSet
            · simp only [List.map_cons, toStep, hxF, ↓reduceIte, backboneEdges,
                List.mem_cons] at he
              rcases he with rfl | he'
              · exact hxF
              · exact ih e he'
            · simp only [List.map_cons, toStep, hxF, ↓reduceIte, backboneEdges] at he
              exact ih e he
        exact haux tour.steps
      have hback_sublist : List.Sublist (backboneEdges steps) tour.steps := by
        have haux : ∀ l : List (Fin n × Fin n), List.Sublist (backboneEdges (l.map toStep)) l := by
          intro l
          induction l with
          | nil => exact .slnil
          | cons x xs ih =>
            by_cases hxF : s(x.1, x.2) ∈ F.edgeSet <;>
              simp only [List.map_cons, toStep, hxF, ↓reduceIte, backboneEdges]
            · exact .cons_cons x ih
            · exact .cons x ih
        exact haux tour.steps
      have hp₀_pos : 0 < α / (m : ℝ) := div_pos hα_pos hm_pos
      have hq_bounds : ∀ q ∈ qs, α / (m : ℝ) ≤ q ∧ q ≤ 1 := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
        have heF : s(e.1, e.2) ∈ F.edgeSet := hback_mem e he
        have heL : edgeWeight μ s(e.1, e.2) ≤ 4 * M / α := by
          rw [edgeSet_fromEdgeSet] at heF; exact heF.1.2
        have heT : s(e.1, e.2) ∈ T_min.edgeSet := edgeSet_mono hF_le_T heF
        refine ⟨?_, edgeProb_le_one μ _⟩
        have hmul_le : α ≤ edgeProb μ s(e.1, e.2) * (m : ℝ) := by
          have hpos_p : 0 < edgeProb μ s(e.1, e.2) := hT_prob _ heT
          have h4M : 4 * M = (m : ℝ) := by dsimp only [M]; ring
          have hw_le : (edgeProb μ s(e.1, e.2))⁻¹ ≤ (m : ℝ) / α := by
            rw [← edgeWeight_def, ← h4M]; exact heL
          have h1 := mul_le_mul_of_nonneg_left hw_le hpos_p.le
          rw [mul_inv_cancel₀ hpos_p.ne', mul_div_assoc'] at h1
          simpa only [one_mul] using (le_div_iff₀ hα_pos).mp h1
        exact (div_le_iff₀ hm_pos).mpr hmul_le
      cases hqs : qs with
      | nil =>
        have h0 : geomWaitTail qs (32 * m) = 0 := by rw [hqs, geomWaitTail_nil]
        exact (prob_not_canFollowBackboneWithGaps_le μ W_cross steps (32 * m)).trans
          (h0.le.trans (Real.exp_nonneg _))
      | cons q₀ qs' =>
        set μ_F : ℝ := (qs.map (·⁻¹)).sum
        have hμ_ge_one : 1 ≤ μ_F := by
          have hmem0 : q₀ ∈ qs := by rw [hqs]; exact List.mem_cons_self
          have h1 : 1 ≤ q₀⁻¹ :=
            one_le_inv₀ (lt_of_lt_of_le hp₀_pos (hq_bounds q₀ hmem0).1) |>.mpr
              (hq_bounds q₀ hmem0).2
          have hnn : 0 ≤ (qs'.map (·⁻¹)).sum :=
            List.sum_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨q, hq', rfl⟩
              have hq_mem : q ∈ qs := by rw [hqs]; exact List.mem_cons_of_mem _ hq'
              exact inv_nonneg.mpr (le_trans hp₀_pos.le (hq_bounds q hq_mem).1)
          dsimp only [μ_F]
          rw [hqs, List.map_cons, List.sum_cons]
          linarith
        have hμ_le : μ_F ≤ 2 * (m : ℝ) := by
          have hmap : qs.map (·⁻¹) =
              (backboneEdges steps).map (fun e ↦ edgeWeight μ s(e.1, e.2)) := by
            simp [qs, List.map_map, Function.comp_def, edgeWeight_def]
          let wF : Sym2 (Fin n) → ℝ := fun e ↦ if e ∈ F.edgeSet then edgeWeight μ e else 0
          have hback_eq : ((backboneEdges steps).map (fun e ↦ edgeWeight μ s(e.1, e.2))).sum =
              ((backboneEdges steps).map (fun e ↦ wF s(e.1, e.2))).sum := by
            congr 1; refine List.map_congr_left fun e he ↦ ?_
            simp [wF, hback_mem e he]
          have hsub_sum : ((backboneEdges steps).map (fun e ↦ wF s(e.1, e.2))).sum ≤
              (tour.steps.map (fun e ↦ wF s(e.1, e.2))).sum :=
            (hback_sublist.map _).sum_le_sum fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
              dsimp only [wF]; split_ifs
              · exact edgeWeight_nonneg μ _
              · exact le_rfl
          have htour_sum := tour.sum_weight_le (w := wF) fun _ _ ↦ by
            dsimp only [wF]; split_ifs; exacts [edgeWeight_nonneg μ _, le_rfl]
          have hH_le_T : ∑ e ∈ H.edgeFinset, wF e ≤ ∑ e ∈ T_min.edgeFinset, edgeWeight μ e := by
            calc ∑ e ∈ H.edgeFinset, wF e
                = ∑ e ∈ H.edgeFinset.filter (fun e ↦ e ∈ F.edgeSet), edgeWeight μ e := by
                    rw [Finset.sum_filter]
              _ ≤ ∑ e ∈ T_min.edgeFinset, edgeWeight μ e := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
                      (fun e _ _ ↦ edgeWeight_nonneg μ e)
                    rw [Finset.mem_filter, mem_edgeFinset] at he
                    rw [mem_edgeFinset]
                    exact edgeSet_mono hF_le_T he.2
          dsimp only [μ_F]
          rw [hmap, hback_eq]
          linarith
        have hμ_pos : 0 < μ_F := lt_of_lt_of_le zero_lt_one hμ_ge_one
        set lam : ℝ := (32 * (m : ℝ)) / μ_F
        have hlam_ge : 16 ≤ lam := by
          rw [le_div_iff₀ hμ_pos]; linarith
        have hjanson := (prob_not_canFollowBackboneWithGaps_le μ W_cross steps (32 * m)).trans
          (geomWaitTail_le_exp hp₀_pos (fun q hq ↦ (hq_bounds q hq).1)
            (fun q hq ↦ (hq_bounds q hq).2) (by linarith) (by
              have : lam * μ_F = ((32 * m : ℕ) : ℝ) := by
                dsimp only [lam]; push_cast; rw [div_mul_cancel₀ _ hμ_pos.ne']
              exact le_of_eq this))
        have hexp_le : -(α / (m : ℝ)) * μ_F * (lam - 1 - Real.log lam) ≤ -α := by
          have hlog := log_le_three_add_div_sixteen (by linarith : 0 < lam)
          have hterm : (m : ℝ) ≤ μ_F * (lam - 1 - Real.log lam) := by
            have h1 : (11 / 16 : ℝ) * lam ≤ lam - 1 - Real.log lam := by linarith
            have h2 : 22 * (m : ℝ) ≤ μ_F * (lam - 1 - Real.log lam) := by
              calc 22 * (m : ℝ) = μ_F * ((11 / 16 : ℝ) * lam) := by
                    dsimp only [lam]; field_simp [hμ_pos.ne']; ring
                _ ≤ μ_F * (lam - 1 - Real.log lam) := mul_le_mul_of_nonneg_left h1 hμ_pos.le
            linarith
          have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ α / (m : ℝ))
          have hsimpl : (α / (m : ℝ)) * (m : ℝ) = α := div_mul_cancel₀ _ hm_pos.ne'
          linarith
        exact hjanson.trans (Real.exp_le_exp.mpr hexp_le)
    · intro 𝒢 h𝒢_meta hcan
      have hmeta_reach : ∀ s < 54 * m, ∀ u v, (u, v) ∈ metaPairs →
          ReachableIn (shift 𝒢 s) W_cross u v := by
        intro s hs u v huv
        rw [← reachTimeFrom_le_natCast_iff]
        have hs_sq : s < m ^ 2 := lt_trans hs h54_lt_sq
        simp only [E_meta, Set.mem_iInter] at h𝒢_meta
        simp only [metaPairs, List.mem_append, List.mem_map] at huv
        rcases huv with hp | ⟨p, hp, hswap⟩
        · exact (h𝒢_meta (u, v) hp s hs_sq).1 u ConnectedComponent.connectedComponentMk_mem
            v ConnectedComponent.connectedComponentMk_mem
        · have heq1 : p.2 = u := congrArg Prod.fst hswap
          have heq2 : p.1 = v := congrArg Prod.snd hswap
          subst heq1; subst heq2
          exact (h𝒢_meta p hp s hs_sq).2 p.2 ConnectedComponent.connectedComponentMk_mem
            p.1 ConnectedComponent.connectedComponentMk_mem
      have hchain_steps : steps.IsChain (fun a c ↦ a.endV = c.startV) := by
        have hstart_eq : ∀ e : Fin n × Fin n, (toStep e).startV = e.1 := fun e ↦ by
          dsimp only [toStep]; split_ifs <;> rfl
        have hend_eq : ∀ e : Fin n × Fin n, (toStep e).endV = e.2 := fun e ↦ by
          dsimp only [toStep]; split_ifs <;> rfl
        exact List.isChain_map_of_isChain toStep (fun a b hab ↦ by
          rw [hend_eq, hstart_eq]; exact hab) tour.chain
      have hmem_steps : ∀ st ∈ steps, st.ValidMeta metaPairs := by
        intro st hst
        rcases List.mem_map.mp hst with ⟨e, he, rfl⟩
        by_cases heF : s(e.1, e.2) ∈ F.edgeSet
        · simp only [toStep, heF, ↓reduceIte]; exact trivial
        · simp only [toStep, heF, ↓reduceIte]
          change (e.1, e.2) ∈ metaPairs
          rcases hH_edges _ (H.mem_edgeSet.mpr (tour.valid e he)) with heF' | ⟨p, hp, heq⟩
          · exact absurd heF' heF
          · simp only [metaPairs, List.mem_append, List.mem_map]
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact Prod.ext h1 h2 ▸ hp
            · right; exact ⟨p, hp, Prod.ext h1.symm h2.symm⟩
      cases hsteps_nil : tour.steps with
      | nil =>
        refine ⟨v₀, TemporalWalk.nil 𝒢 (54 * m) v₀, fun v _ ↦ ?_⟩
        rcases tour.visits_all v with rfl | ⟨p, hp, _⟩
        · exact TemporalWalk.start_mem_visited _
        · rw [hsteps_nil] at hp; nomatch hp
      | cons e₀ es =>
        have hsteps_eq : steps = toStep e₀ :: es.map toStep := by
          simp [steps, hsteps_nil]
        have hcan0 :
            CanFollowBackboneWithGaps (shift 𝒢 0) W_cross (toStep e₀ :: es.map toStep)
              (32 * m) := by
          rwa [shift_zero, ← hsteps_eq]
        have hchain0 : (toStep e₀ :: es.map toStep).IsChain (fun a c ↦ a.endV = c.startV) := by
          rwa [← hsteps_eq]
        have hmem0 : ∀ st ∈ toStep e₀ :: es.map toStep, st.ValidMeta metaPairs := by
          rwa [← hsteps_eq]
        have htot0 : 32 * m + W_cross * crossCount (toStep e₀ :: es.map toStep) ≤ 54 * m := by
          rwa [← hsteps_eq]
        rcases canFollowBackboneWithGaps_exists_walk hW_cross_pos hmeta_reach (toStep e₀)
          (es.map toStep) (32 * m) 0 (by omega) hchain0 hmem0 hcan0 with ⟨z, w, hw⟩
        have hhd : (toStep e₀).startV = v₀ := by
          have hst : (toStep e₀).startV = e₀.1 := by dsimp only [toStep]; split_ifs <;> rfl
          rw [hst]
          exact tour.start_eq e₀ (by simp [hsteps_nil])
        let w_final : TemporalWalk 𝒢 (54 * m) v₀ z :=
          temporalWalkCast (shift_zero 𝒢) htot0 hhd rfl w
        have hvis_final : w_final.visited = w.visited := rfl
        refine ⟨z, w_final, fun v _ ↦ ?_⟩
        rcases tour.visits_all v with rfl | ⟨p, hp, rfl⟩
        · exact w_final.start_mem_visited
        · rw [hvis_final]
          have hmem_st : toStep p ∈ toStep e₀ :: es.map toStep := by
            rw [← hsteps_eq]; exact List.mem_map_of_mem hp
          have hen_p : (toStep p).endV = p.2 := by dsimp only [toStep]; split_ifs <;> rfl
          rw [← hen_p]
          exact hw (toStep p) hmem_st
  choose stepsOf hback_prob hback_expl using hE_back_v₀
  let E_back (v₀ : Fin n) : Set (TemporalGraph (Fin n)) :=
    {𝒢 | CanFollowBackboneWithGaps 𝒢 W_cross (stepsOf v₀) (32 * m)}
  have hgood_sub : E_meta ∩ (⋂ v₀ : Fin n, E_back v₀) ⊆
      {𝒢 : TemporalGraph (Fin n) | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)} := by
    intro 𝒢 ⟨hmeta_ok, hback_ok⟩
    rw [Set.mem_ofPred_eq, texp_le_natCast_iff]
    intro v₀
    exact hback_expl v₀ 𝒢 hmeta_ok (Set.mem_iInter.mp hback_ok v₀)
  have hcompl_sub : {𝒢 : TemporalGraph (Fin n) | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)}ᶜ ⊆
      E_metaᶜ ∪ ⋃ v₀ ∈ (Finset.univ : Finset (Fin n)), (E_back v₀)ᶜ := by
    intro 𝒢 hnot
    by_cases hm_ok : 𝒢 ∈ E_meta
    · right
      have hnot_all : ¬ ∀ v₀ : Fin n, 𝒢 ∈ E_back v₀ := fun hall ↦
        hnot (hgood_sub ⟨hm_ok, Set.mem_iInter.mpr hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨v₀, hv₀⟩
      exact Set.mem_iUnion₂.mpr ⟨v₀, Finset.mem_univ v₀, hv₀⟩
    · exact Or.inl hm_ok
  have hmeas_texp : MeasurableSet {𝒢 : TemporalGraph (Fin n) | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)} := by
    refine measurableSet_of_prefix' (54 * m) fun G₁ G₂ h ↦ ?_
    simp only [Set.mem_ofPred_eq, texp_le_natCast_iff]
    refine forall_congr' fun v₀ ↦ ⟨fun ⟨u, w, hw⟩ ↦ ?_, fun ⟨u, w, hw⟩ ↦ ?_⟩
    · let w' : TemporalWalk G₂ (54 * m) v₀ u :=
        { length := w.length
          verts := w.verts
          times := w.times
          start_eq := w.start_eq
          end_eq := w.end_eq
          times_lt := w.times_lt
          times_strictMono := w.times_strictMono
          adj := fun i ↦ h (w.times i) (w.times_lt i) ▸ w.adj i }
      exact ⟨u, w', hw⟩
    · let w' : TemporalWalk G₁ (54 * m) v₀ u :=
        { length := w.length
          verts := w.verts
          times := w.times
          start_eq := w.start_eq
          end_eq := w.end_eq
          times_lt := w.times_lt
          times_strictMono := w.times_strictMono
          adj := fun i ↦ (h (w.times i) (w.times_lt i)).symm ▸ w.adj i }
      exact ⟨u, w', hw⟩
  have hn_le_m : (n : ℝ) ≤ (m : ℝ) + 1 := by
    rcases exists_spanningTree_weight_le_of_support (fun _ hF ↦ hF) μ hμ with
      ⟨T₀, hT₀_G, hT₀_tree, _, _⟩
    have h1 := hT₀_tree.ncard_edgeSet_add_one
    have h2 : T₀.edgeSet.ncard ≤ m := Set.ncard_le_ncard (edgeSet_mono hT₀_G) (Set.toFinite _)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    exact_mod_cast (show n ≤ m + 1 by omega)
  have hfail_le :
      (rstMeasure μ).real {𝒢 : TemporalGraph (Fin n) | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)}ᶜ ≤
        (6 * (n : ℝ) ^ 7 + (n : ℝ)) * Real.exp (-α) := by
    have hunion_back :
        (rstMeasure μ).real (⋃ v₀ ∈ (Finset.univ : Finset (Fin n)), (E_back v₀)ᶜ) ≤
          (n : ℝ) * Real.exp (-α) := by
      calc (rstMeasure μ).real (⋃ v₀ ∈ (Finset.univ : Finset (Fin n)), (E_back v₀)ᶜ)
          ≤ ∑ v₀ ∈ (Finset.univ : Finset (Fin n)), (rstMeasure μ).real (E_back v₀)ᶜ :=
            measureReal_biUnion_finset_le Finset.univ fun v₀ ↦ (E_back v₀)ᶜ
        _ ≤ ∑ _v₀ ∈ (Finset.univ : Finset (Fin n)), Real.exp (-α) :=
            Finset.sum_le_sum fun v₀ _ ↦ hback_prob v₀
        _ = (n : ℝ) * Real.exp (-α) := by simp
    have hα_le_n : α ≤ (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hα6 : α ^ 6 = (m : ℝ) := by rw [hα_eq, hm_r12]; ring
      have hm_le_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hcard_e : G.edgeFinset.card ≤ n ^ 2 := by
          have h1 := Finset.card_le_card (Finset.subset_univ G.edgeFinset)
          rw [Finset.card_univ, Sym2.card, Fintype.card_fin, Nat.choose_two_right] at h1
          have h2 : (n + 1) * n / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith)
          exact h1.trans h2
        rw [← hm_card]; exact_mod_cast hcard_e
      have hα6_le_n6 : α ^ 6 ≤ (n : ℝ) ^ 6 := by
        rw [hα6]
        exact hm_le_n2.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n) (by norm_num))
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hα6_le_n6
    calc (rstMeasure μ).real {𝒢 | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)}ᶜ
        ≤ (rstMeasure μ).real (E_metaᶜ ∪ ⋃ v₀ ∈ (Finset.univ : Finset (Fin n)), (E_back v₀)ᶜ) :=
          measureReal_mono hcompl_sub (measure_ne_top (rstMeasure μ) _)
      _ ≤ (rstMeasure μ).real E_metaᶜ +
            (rstMeasure μ).real (⋃ v₀ ∈ (Finset.univ : Finset (Fin n)), (E_back v₀)ᶜ) :=
          measureReal_union_le _ _
      _ ≤ (metaEdges.length : ℝ) * (6 * (n : ℝ) ^ 6 * Real.exp (-α)) +
            (n : ℝ) * Real.exp (-α) := by
          linarith
      _ ≤ (n : ℝ) * (6 * (n : ℝ) ^ 6 * Real.exp (-α)) + (n : ℝ) * Real.exp (-α) := by
          have h1 : (metaEdges.length : ℝ) ≤ (n : ℝ) := hmeta_len_le.trans hα_le_n
          have h2 : 0 ≤ 6 * (n : ℝ) ^ 6 * Real.exp (-α) := by positivity
          nlinarith
      _ = (6 * (n : ℝ) ^ 7 + (n : ℝ)) * Real.exp (-α) := by ring
  have hpoly_le_exp : 6 * (n : ℝ) ^ 7 + (n : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * α) := by
    have hn_le_2r12 : (n : ℝ) ≤ 2 * r ^ 12 := by
      rw [← hm_r12]; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]
    have hpow_le : 6 * (n : ℝ) ^ 7 + (n : ℝ) ≤ 896 * r ^ 84 := by
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) ^ 7 ≤ (2 * r ^ 12) ^ 7 := by gcongr
      have h2 : (2 * r ^ 12) ^ 7 = 128 * r ^ 84 := by ring
      have h3 : (n : ℝ) ≤ 128 * r ^ 84 := by
        calc (n : ℝ) ≤ 2 * r ^ 12 := hn_le_2r12
          _ ≤ 128 * r ^ 84 := by
              have : r ^ 12 ≤ r ^ 84 := pow_le_pow_right₀ (by linarith) (by norm_num)
              nlinarith [pow_pos hr_pos 12]
      linarith
    have hexp_tay : ((1 / 2 : ℝ) * α) ^ 43 / (Nat.factorial 43 : ℝ) ≤
        Real.exp ((1 / 2 : ℝ) * α) :=
      Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * α) (by positivity) 43
    have hcoeff : 896 * (2 : ℝ) ^ 43 * (Nat.factorial 43 : ℝ) ≤ r ^ 2 := by
      have hr2 : ((10 : ℝ) ^ 36) ^ 2 ≤ r ^ 2 := by gcongr
      have hnum : 896 * (2 : ℝ) ^ 43 * (Nat.factorial 43 : ℝ) ≤ ((10 : ℝ) ^ 36) ^ 2 := by norm_num
      linarith
    have htail_ge : 896 * r ^ 84 ≤ ((1 / 2 : ℝ) * α) ^ 43 / (Nat.factorial 43 : ℝ) := by
      rw [le_div_iff₀ (by positivity), hα_eq]
      have hrew : ((1 / 2 : ℝ) * r ^ 2) ^ 43 = (r ^ 2 * r ^ 84) / (2 : ℝ) ^ 43 := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr_pos.le 84)
      have hdiv_le :
          (896 * r ^ 84) * (Nat.factorial 43 : ℝ) ≤ (r ^ 2 * r ^ 84) / (2 : ℝ) ^ 43 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hdiv_le
    exact hpow_le.trans (htail_ge.trans hexp_tay)
  have hfinal_fail :
      (rstMeasure μ).real {𝒢 : TemporalGraph (Fin n) | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)}ᶜ ≤
        Real.exp (-(1 / 2 : ℝ) * α) := by
    calc (rstMeasure μ).real {𝒢 | texp 𝒢 ≤ ((54 * m : ℕ) : ℕ∞)}ᶜ
        ≤ (6 * (n : ℝ) ^ 7 + (n : ℝ)) * Real.exp (-α) := hfail_le
      _ ≤ Real.exp ((1 / 2 : ℝ) * α) * Real.exp (-α) := by gcongr
      _ = Real.exp (-(1 / 2 : ℝ) * α) := by
          rw [← Real.exp_add]; congr 1; ring
  have hcompl_eq := probReal_compl_eq (rstMeasure μ) hmeas_texp
  linarith

end Papers.arxiv_2508_03361

end
