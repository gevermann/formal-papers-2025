module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.FrechetReachability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy $\mu$-Simplification Properties (Lemma 1)

This module proves the structural and geometric properties of the greedy $\mu$-simplification
`greedySimplification P μ` (Definition 3.1 and Lemma 1, `lem:simplificationIsClose`,
Driemel et al. Lemma 4.3, `main.tex` lines 265–285):

- Subsequence size bounds (`greedySimplification_numVertices_le`,
  `greedySimplification_numEdges_le`).
- Strict monotonicity of selected indices, minimum edge length `≥ μ`, and `< μ` proximity of
  skipped vertices.
- Fréchet distance bound `frechetDist P (greedySimplification P μ) ≤ μ`.
- Packedness preservation `IsPacked P c → IsPacked (greedySimplification P μ) (6 * c)`.
- Direct ball-intersection counting bound `card_greedySimplification_edges_intersect_ball_le`
  used in Section 3.2 to recover the exact constants of Lemmas 5–6 and Theorem 2.
-/

public section

namespace Papers.arxiv_2508_10537

open scoped BigOperators

/-! ### Structural Properties of `greedyScan` and `greedySimplIndices` -/

/-- `greedyScan` never returns more elements than the input list. -/
theorem greedyScan_length_le {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (last : Fin P.numVertices) :
    ∀ rest : List (Fin P.numVertices), (greedyScan P μ last rest).length ≤ rest.length
  | [] => by simp
  | cur :: rest => by
      classical
      rw [greedyScan_cons]
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (greedyScan_length_le P μ cur rest)
      · simp only [List.length_cons]
        exact Nat.le_succ_of_le (greedyScan_length_le P μ last rest)

/-- The greedy `μ`-simplification has at most as many vertices as `P`. -/
theorem greedySimplification_numVertices_le {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    (greedySimplification P μ).numVertices ≤ P.numVertices := by
  rw [greedySimplification_numVertices, greedySimplIndices_eq, List.length_cons]
  have hle := greedyScan_length_le P μ ⟨0, P.numVertices_pos⟩ (List.finRange P.numVertices).tail
  have htail : (List.finRange P.numVertices).tail.length = P.numVertices - 1 := by
    simp
  have hpos := P.numVertices_pos
  omega

/-- The greedy `μ`-simplification has at most as many edges as `P`. -/
theorem greedySimplification_numEdges_le {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    (greedySimplification P μ).numEdges ≤ P.numEdges := by
  rw [PolygonalCurve.numEdges_eq, PolygonalCurve.numEdges_eq]
  exact Nat.sub_le_sub_right (greedySimplification_numVertices_le P μ) 1

private structure GreedyScanInv {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (L : List (Fin P.numVertices)) : Prop where
  nonempty : L ≠ []
  pairwise_lt : L.Pairwise (fun a b => a.1 < b.1)
  edge_ge : ∀ (i : ℕ) (hi : i + 1 < L.length),
    μ ≤ dist (P.vertex L[i]) (P.vertex L[i + 1])
  skip_lt : ∀ (i : ℕ) (hi : i + 1 < L.length) (k : Fin P.numVertices),
    L[i].1 ≤ k.1 → k.1 < L[i + 1].1 → dist (P.vertex L[i]) (P.vertex k) < μ
  tail_lt : ∀ (k : Fin P.numVertices),
    (L.getLast nonempty).1 ≤ k.1 → dist (P.vertex (L.getLast nonempty)) (P.vertex k) < μ

private theorem drop_finRange_eq_cons {n s : ℕ} (hs : s < n) :
    (List.finRange n).drop s = ⟨s, hs⟩ :: (List.finRange n).drop (s + 1) := by
  have hlen : s < (List.finRange n).length := by simp [hs]
  rw [List.drop_eq_getElem_cons hlen]
  simp

private theorem greedyScan_inv_aux {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ) :
    ∀ (m s : ℕ), m = P.numVertices - s → s ≤ P.numVertices →
      ∀ (last : Fin P.numVertices), last.1 < s →
        (∀ k : Fin P.numVertices,
          last.1 ≤ k.1 → k.1 < s → dist (P.vertex last) (P.vertex k) < μ) →
      GreedyScanInv P μ (last :: greedyScan P μ last ((List.finRange P.numVertices).drop s))
  | 0, s, hm, hs, last, _, hprev => by
      have hsEq : s = P.numVertices := by omega
      subst hsEq
      have hdrop : (List.finRange P.numVertices).drop P.numVertices = [] := by
        simp
      rw [hdrop, greedyScan_nil]
      refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro k hk
        simp only [List.getLast_singleton] at hk ⊢
        exact hprev k hk k.2
  | m + 1, s, hm, hs, last, hlast, hprev => by
      have hlt : s < P.numVertices := by omega
      set cur : Fin P.numVertices := ⟨s, hlt⟩
      rw [drop_finRange_eq_cons hlt, greedyScan_cons]
      classical
      by_cases hge : μ ≤ dist (P.vertex last) (P.vertex cur)
      · rw [ite_eq_left hge]
        have hih := greedyScan_inv_aux P hμ m (s + 1) (by omega) (by omega) cur
          (by dsimp [cur]; omega) (fun k hk1 hk2 => by
            have hkEq : k = cur := by ext; dsimp [cur] at hk1 ⊢; omega
            rw [hkEq, dist_self]
            exact hμ)
        set L' := cur :: greedyScan P μ cur ((List.finRange P.numVertices).drop (s + 1))
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hih.pairwise_lt⟩
          rcases List.mem_cons.mp hx with rfl | htail
          · exact hlast
          · exact lt_trans hlast (List.rel_of_pairwise_cons hih.pairwise_lt htail)
        · intro i hi
          cases i with
          | zero => exact hge
          | succ i =>
            exact hih.edge_ge i (by simp only [L', List.length_cons] at hi ⊢; omega)
        · intro i hi k hk1 hk2
          cases i with
          | zero => exact hprev k hk1 hk2
          | succ i =>
            exact hih.skip_lt i (by simp only [L', List.length_cons] at hi ⊢; omega) k hk1 hk2
        · intro k hk
          have hlastEq : (last :: L').getLast (List.cons_ne_nil _ _) = L'.getLast hih.nonempty :=
            List.getLast_cons hih.nonempty
          rw [hlastEq] at hk ⊢
          exact hih.tail_lt k hk
      · rw [ite_eq_right hge]
        push Not at hge
        exact greedyScan_inv_aux P hμ m (s + 1) (by omega) (by omega) last (by omega)
          (fun k hk1 hk2 => by
            by_cases hks : k.1 < s
            · exact hprev k hk1 hks
            · have hkEq : k = cur := by ext; dsimp [cur]; omega
              rw [hkEq]
              exact hge)

private theorem greedySimplIndices_inv {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ) :
    GreedyScanInv P μ (greedySimplIndices P μ) := by
  have htail : (List.finRange P.numVertices).tail = (List.finRange P.numVertices).drop 1 := by
    simp [List.drop_one]
  rw [greedySimplIndices_eq, htail]
  exact greedyScan_inv_aux P hμ (P.numVertices - 1) 1 rfl P.numVertices_pos
    ⟨0, P.numVertices_pos⟩ Nat.zero_lt_one (fun k _ hk1 => by
      have hk0 : k = ⟨0, P.numVertices_pos⟩ := by ext; omega
      rw [hk0, dist_self]
      exact hμ)

/-- Selected vertex index `i` of `greedySimplification P μ` in `P`. -/
noncomputable def greedySimplIndex {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (i : Fin (greedySimplification P μ).numVertices) : Fin P.numVertices :=
  (greedySimplIndices P μ).get (Fin.cast (greedySimplification_numVertices P μ) i)

/-- Formula for `greedySimplIndex` via `getElem`. -/
private theorem greedySimplIndex_eq_getElem {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (i : Fin (greedySimplification P μ).numVertices) :
    greedySimplIndex P μ i =
      (greedySimplIndices P μ)[i.1]'(greedySimplification_numVertices P μ ▸ i.2) := by
  unfold greedySimplIndex
  rw [List.get_eq_getElem]
  rfl

/-- The `i`-th vertex of `greedySimplification P μ` equals `P.vertex (greedySimplIndex P μ i)`. -/
theorem greedySimplification_vertex_eq {d : ℕ} (P : PolygonalCurve d) (μ : ℝ)
    (i : Fin (greedySimplification P μ).numVertices) :
    (greedySimplification P μ).vertex i = P.vertex (greedySimplIndex P μ i) :=
  greedySimplification_vertex P μ i

/-- The first selected vertex index of `greedySimplification P μ` is `0`. -/
theorem greedySimplIndex_zero {d : ℕ} (P : PolygonalCurve d) (μ : ℝ) :
    greedySimplIndex P μ ⟨0, (greedySimplification P μ).numVertices_pos⟩ =
      ⟨0, P.numVertices_pos⟩ := by
  simp [greedySimplIndex, greedySimplIndices_eq]

/-- Selected indices of `greedySimplification P μ` are strictly increasing for `μ > 0`. -/
theorem greedySimplIndex_strictMono {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ) :
    StrictMono (fun i => (greedySimplIndex P μ i).1) := by
  intro i j hij
  dsimp only
  have hinv := greedySimplIndices_inv P hμ
  have hpw := List.pairwise_iff_getElem.mp hinv.pairwise_lt
  rw [greedySimplIndex_eq_getElem, greedySimplIndex_eq_getElem]
  exact hpw i.1 j.1 (greedySimplification_numVertices P μ ▸ i.2)
    (greedySimplification_numVertices P μ ▸ j.2) hij

/-- Every edge of `greedySimplification P μ` (`μ > 0`) has Euclidean length at least `μ`. -/
theorem greedySimplification_edge_length_ge {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ)
    (j : Fin (greedySimplification P μ).numEdges) :
    μ ≤ ((greedySimplification P μ).edge j).length := by
  have hinv := greedySimplIndices_inv P hμ
  have hjv : j.1 + 1 < (greedySimplification P μ).numVertices :=
    (greedySimplification P μ).edge_succ_lt_numVertices j
  have hj : j.1 + 1 < (greedySimplIndices P μ).length :=
    greedySimplification_numVertices P μ ▸ hjv
  have h := hinv.edge_ge j.1 hj
  rw [Segment.length_eq_dist, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
    greedySimplification_vertex_eq, greedySimplification_vertex_eq,
    greedySimplIndex_eq_getElem, greedySimplIndex_eq_getElem]
  exact h

/-- Every vertex of `P` between consecutive selected indices `a_j` and `a_{j+1}` lies strictly
within distance `μ` of `P.vertex a_j`. -/
theorem greedySimplification_intermediate_dist_lt {d : ℕ} (P : PolygonalCurve d) {μ : ℝ}
    (hμ : 0 < μ) (j : Fin (greedySimplification P μ).numEdges) (k : Fin P.numVertices)
    (hk1 : (greedySimplIndex P μ
        ⟨j.1, (greedySimplification P μ).edge_lt_numVertices j⟩).1 ≤ k.1)
    (hk2 : k.1 < (greedySimplIndex P μ
        ⟨j.1 + 1, (greedySimplification P μ).edge_succ_lt_numVertices j⟩).1) :
    dist (P.vertex (greedySimplIndex P μ
        ⟨j.1, (greedySimplification P μ).edge_lt_numVertices j⟩)) (P.vertex k) < μ := by
  have hinv := greedySimplIndices_inv P hμ
  have hjv : j.1 + 1 < (greedySimplification P μ).numVertices :=
    (greedySimplification P μ).edge_succ_lt_numVertices j
  have hj : j.1 + 1 < (greedySimplIndices P μ).length :=
    greedySimplification_numVertices P μ ▸ hjv
  rw [greedySimplIndex_eq_getElem] at hk1 ⊢
  rw [greedySimplIndex_eq_getElem] at hk2
  exact hinv.skip_lt j.1 hj k hk1 hk2

/-- Every trailing vertex of `P` at or after the last selected index lies strictly within
distance `μ` of the final vertex of `greedySimplification P μ`. -/
theorem greedySimplification_tail_dist_lt {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin P.numVertices)
    (hk : (greedySimplIndex P μ ⟨(greedySimplification P μ).numEdges,
        Nat.sub_lt (greedySimplification P μ).numVertices_pos Nat.zero_lt_one⟩).1 ≤ k.1) :
    dist (P.vertex (greedySimplIndex P μ ⟨(greedySimplification P μ).numEdges,
        Nat.sub_lt (greedySimplification P μ).numVertices_pos Nat.zero_lt_one⟩))
      (P.vertex k) < μ := by
  have hinv := greedySimplIndices_inv P hμ
  have hlast : greedySimplIndex P μ ⟨(greedySimplification P μ).numEdges,
        Nat.sub_lt (greedySimplification P μ).numVertices_pos Nat.zero_lt_one⟩ =
      (greedySimplIndices P μ).getLast hinv.nonempty := by
    rw [greedySimplIndex_eq_getElem, List.getLast_eq_getElem]
    congr 1
    dsimp only
    rw [PolygonalCurve.numEdges_eq, greedySimplification_numVertices]
  rw [hlast] at hk ⊢
  exact hinv.tail_lt k hk

/-! ### Lemma 1 (Driemel et al. Lemma 4.3): Fréchet Proximity and $6c$-Packedness -/

/-- Horizontal reachability step along `P` while staying at a fixed vertex of `S`. -/
private theorem reachable_horizontal_step {d : ℕ} (P S : PolygonalCurve d) {μ : ℝ}
    (j : Fin S.numVertices) {a b : ℕ} (hab : a ≤ b) (hb : b < P.numVertices)
    (hstart : IsReachable P S μ (a : ℝ) (j.1 : ℝ))
    (hdist : ∀ k : Fin P.numVertices, a ≤ k.1 → k.1 ≤ b →
      dist (P.vertex k) (S.vertex j) ≤ μ) :
    IsReachable P S μ (b : ℝ) (j.1 : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact hstart
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact hstart
    · have hab' : a ≤ b := by omega
      have hprev := ih hab' (by omega) (fun k hk1 hk2 => hdist k hk1 (by omega))
      have hbEdge : b < P.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; omega
      have hjbLe : (j.1 : ℝ) ≤ S.paramLen := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
        exact_mod_cast Nat.le_sub_one_of_lt j.2
      have hb1Le : ((b + 1 : ℕ) : ℝ) ≤ P.paramLen := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
        exact_mod_cast Nat.le_sub_one_of_lt hb
      refine hprev.extend_cell (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_succ b) le_rfl hb1Le hjbLe
        (Or.inr ⟨⟨b, hbEdge⟩, ⟨le_rfl, by linarith⟩, ⟨by push_cast; linarith, by push_cast; rfl⟩⟩)
        (Or.inl rfl) ?_
      rw [P.eval_natCast ⟨b + 1, hb⟩, S.eval_natCast j]
      exact hdist ⟨b + 1, hb⟩ hab le_rfl

/-- **Lemma 1 (Fréchet distance bound, `lem:simplificationIsClose`)**: For any `μ > 0`, the greedy
`μ`-simplification `S` of `P` satisfies `d_F(P, S) ≤ μ`. -/
theorem greedySimplification_frechetDist_le {d : ℕ} (P : PolygonalCurve d) {μ : ℝ} (hμ : 0 < μ) :
    frechetDist P (greedySimplification P μ) ≤ μ := by
  set S := greedySimplification P μ
  rw [frechetDist_le_iff_reachable]
  have hreach_idx : ∀ (j : ℕ) (hj : j < S.numVertices),
      IsReachable P S μ ((greedySimplIndex P μ ⟨j, hj⟩).1 : ℝ) (j : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [greedySimplIndex_zero P μ]
      rw [Nat.cast_zero, isReachable_iff]
      refine ⟨Reparam.linear (le_refl (0 : ℝ)), Reparam.linear (le_refl (0 : ℝ)), fun t ht => ?_⟩
      have h0 : (Reparam.linear (le_refl (0 : ℝ))).toFun t = 0 := by
        have := (Reparam.linear (le_refl (0 : ℝ))).maps_to ht
        linarith [this.1, this.2]
      rw [mem_freeSpace_iff, isFreePoint_iff, h0]
      refine ⟨⟨le_rfl, P.paramLen_nonneg⟩, ⟨le_rfl, S.paramLen_nonneg⟩, ?_⟩
      rw [PolygonalCurve.eval_zero, PolygonalCurve.eval_zero,
        greedySimplification_vertex_eq, greedySimplIndex_zero, dist_self]
      exact hμ.le
    | succ j ih =>
      intro hj
      have hjprev : j < S.numVertices := by omega
      have hprev := ih hjprev
      have hjEdge : j < S.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; omega
      set a := greedySimplIndex P μ ⟨j, hjprev⟩
      set b := greedySimplIndex P μ ⟨j + 1, hj⟩
      have hab : a.1 < b.1 :=
        greedySimplIndex_strictMono P hμ
          (show (⟨j, hjprev⟩ : Fin S.numVertices) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
      have hbm1_lt : b.1 - 1 < P.numVertices := by have := b.2; omega
      have hhor : IsReachable P S μ ((b.1 - 1 : ℕ) : ℝ) (j : ℝ) := by
        refine reachable_horizontal_step P S ⟨j, hjprev⟩ (by omega) hbm1_lt hprev ?_
        intro k hk1 hk2
        rw [greedySimplification_vertex_eq, dist_comm]
        exact (greedySimplification_intermediate_dist_lt P hμ ⟨j, hjEdge⟩ k hk1
          (by dsimp [b] at hk2 ⊢; omega)).le
      have hbm1_edge : b.1 - 1 < P.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; have := b.2; omega
      have hbLe : (b.1 : ℝ) ≤ P.paramLen := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
        exact_mod_cast Nat.le_sub_one_of_lt b.2
      have hj1Le : ((j + 1 : ℕ) : ℝ) ≤ S.paramLen := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
        exact_mod_cast Nat.le_sub_one_of_lt hj
      have hcast_b : ((b.1 - 1 : ℕ) : ℝ) + 1 = (b.1 : ℝ) := by
        have : b.1 - 1 + 1 = b.1 := by omega
        exact_mod_cast this
      refine hhor.extend_cell (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le b.1 1) (by exact_mod_cast Nat.le_succ j) hbLe hj1Le
        (Or.inr ⟨⟨b.1 - 1, hbm1_edge⟩, ⟨le_rfl, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩)
        (Or.inr ⟨⟨j, hjEdge⟩, ⟨le_rfl, by linarith⟩,
          ⟨by push_cast; linarith, by push_cast; rfl⟩⟩) ?_
      rw [P.eval_natCast b, S.eval_natCast ⟨j + 1, hj⟩, greedySimplification_vertex_eq, dist_self]
      exact hμ.le
  have hlast_lt : S.numEdges < S.numVertices :=
    Nat.sub_lt S.numVertices_pos Nat.zero_lt_one
  have hlast := hreach_idx S.numEdges hlast_lt
  have hPend : P.numEdges < P.numVertices :=
    Nat.sub_lt P.numVertices_pos Nat.zero_lt_one
  have hidx_le : (greedySimplIndex P μ ⟨S.numEdges, hlast_lt⟩).1 ≤ P.numEdges := by
    have hlt := (greedySimplIndex P μ ⟨S.numEdges, hlast_lt⟩).2
    have hPe := P.numEdges_eq
    omega
  rw [PolygonalCurve.paramLen_eq, PolygonalCurve.paramLen_eq]
  refine reachable_horizontal_step P S ⟨S.numEdges, hlast_lt⟩ hidx_le hPend hlast ?_
  intro k hk1 _
  rw [greedySimplification_vertex_eq, dist_comm]
  exact (greedySimplification_tail_dist_lt P hμ k hk1).le

/-- Subcurve length lower bound: if edge `j` of `S = greedySimplification P μ` has length `≥ ℓ`
and intersects `B(p, r)`, then the corresponding subcurve `P[a_j, a_{j+1}]` has length at least `ℓ`
inside `B(p, r + ℓ + μ)`. -/
theorem greedySimplification_edge_subcurve_length_ge {d : ℕ} (P : PolygonalCurve d)
    {μ ℓ r : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hℓ : 0 ≤ ℓ)
    (j : Fin (greedySimplification P μ).numEdges)
    (hlen : ℓ ≤ ((greedySimplification P μ).edge j).length)
    (hint : ((greedySimplification P μ).edge j).IntersectsBall p r) :
    ℓ ≤ P.subcurveLengthInBall
      ((greedySimplIndex P μ ⟨j.1, (greedySimplification P μ).edge_lt_numVertices j⟩).1 : ℝ)
      ((greedySimplIndex P μ ⟨j.1 + 1, (greedySimplification P μ).edge_succ_lt_numVertices j⟩).1 :
        ℝ)
      p (r + ℓ + μ) := by
  let S := greedySimplification P μ
  set a := greedySimplIndex P μ ⟨j.1, S.edge_lt_numVertices j⟩
  set b := greedySimplIndex P μ ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩
  have hab : a.1 < b.1 :=
    greedySimplIndex_strictMono P hμ
      (show (⟨j.1, S.edge_lt_numVertices j⟩ : Fin S.numVertices) <
        ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩ from Nat.lt_succ_self j.1)
  have hbm1_lt : b.1 - 1 < P.numVertices := by have := b.2; omega
  have hbm1_edge : b.1 - 1 < P.numEdges := by
    rw [PolygonalCurve.numEdges_eq]; have := b.2; omega
  set vIdx : Fin P.numVertices := ⟨b.1 - 1, hbm1_lt⟩
  have hv_dist : dist (P.vertex a) (P.vertex vIdx) < μ :=
    greedySimplification_intermediate_dist_lt P hμ j vIdx (by dsimp [vIdx]; omega)
      (by dsimp [vIdx]; omega)
  obtain ⟨t, ht01, htp⟩ := (Segment.intersectsBall_iff _ _ _).mp hint
  set s₁ : ℝ := ((b.1 - 1 : ℕ) : ℝ) + t
  have hcast_b : ((b.1 - 1 : ℕ) : ℝ) + 1 = (b.1 : ℝ) := by
    have : b.1 - 1 + 1 = b.1 := by omega
    exact_mod_cast this
  have hs₁_in : s₁ ∈ Set.Icc (a.1 : ℝ) (b.1 : ℝ) := by
    refine ⟨?_, ?_⟩
    · have : (a.1 : ℝ) ≤ ((b.1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a.1 ≤ b.1 - 1 by omega)
      dsimp [s₁]; linarith [ht01.1]
    · dsimp [s₁]; linarith [ht01.2]
  have hs₁_edge : s₁ ∈ Set.Icc ((b.1 - 1 : ℕ) : ℝ) (((b.1 - 1 : ℕ) : ℝ) + 1) :=
    ⟨by dsimp [s₁]; linarith [ht01.1], by dsimp [s₁]; linarith [ht01.2]⟩
  have hs₁_eval : P.eval s₁ = (1 - t) • P.vertex vIdx + t • P.vertex b := by
    rw [P.eval_of_mem_edge ⟨b.1 - 1, hbm1_edge⟩ hs₁_edge]
    have hsub : s₁ - ((b.1 - 1 : ℕ) : ℝ) = t := by dsimp [s₁]; ring
    rw [hsub, Segment.eval_eq, PolygonalCurve.edge_start, PolygonalCurve.edge_finish]
    have hfin : (⟨b.1 - 1 + 1, by have := b.2; omega⟩ : Fin P.numVertices) = b := by
      ext; dsimp only; omega
    rw [hfin]
  have hSj_eval : (S.edge j).eval t = (1 - t) • P.vertex a + t • P.vertex b := by
    rw [Segment.eval_eq, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
      greedySimplification_vertex_eq, greedySimplification_vertex_eq]
  have hdiff : dist (P.eval s₁) ((S.edge j).eval t) ≤ μ := by
    rw [hs₁_eval, hSj_eval, dist_eq_norm]
    have hvec :
        (1 - t) • P.vertex vIdx + t • P.vertex b - ((1 - t) • P.vertex a + t • P.vertex b) =
          (1 - t) • (P.vertex vIdx - P.vertex a) := by
      module
    rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht01.2]), ← dist_eq_norm, dist_comm]
    nlinarith [ht01.1, ht01.2, dist_nonneg (x := P.vertex a) (y := P.vertex vIdx)]
  have hs₁_ball : dist (P.eval s₁) p ≤ r + μ := by
    calc
      dist (P.eval s₁) p ≤ dist (P.eval s₁) ((S.edge j).eval t) + dist ((S.edge j).eval t) p :=
        dist_triangle _ _ _
      _ ≤ μ + r := add_le_add hdiff htp
      _ = r + μ := by ring
  have hb_le : (b.1 : ℝ) ≤ P.paramLen := by
    rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
    exact_mod_cast Nat.le_sub_one_of_lt b.2
  by_cases hsub : ∀ s ∈ Set.Icc (a.1 : ℝ) (b.1 : ℝ), dist (P.eval s) p ≤ r + ℓ + μ
  · have hdist := P.dist_le_subcurveLengthInBall_of_subset (Nat.cast_nonneg _)
      (by exact_mod_cast hab.le) hb_le hsub
    rw [P.eval_natCast a, P.eval_natCast b] at hdist
    have hlenEq : ((S.edge j).length) = dist (P.vertex a) (P.vertex b) := by
      rw [Segment.length_eq_dist, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
        greedySimplification_vertex_eq, greedySimplification_vertex_eq]
    linarith
  · push Not at hsub
    obtain ⟨s₂, hs₂_in, hs₂_gt⟩ := hsub
    have hexit := P.sub_le_subcurveLengthInBall_of_exit (Nat.cast_nonneg _) hb_le hs₁_in hs₂_in
      (by linarith : r + μ ≤ r + ℓ + μ) hs₁_ball hs₂_gt.le
    linarith

/-- Each simplified edge `j` of `S = greedySimplification P μ` has length inside `B(p, r)` at
most twice the length of its corresponding subcurve `P[a_j, a_{j+1}]` inside `B(p, r + 2μ)`. -/
private theorem greedySimplification_edge_lengthInBall_le_two_mul {d : ℕ} (P : PolygonalCurve d)
    {μ r : ℝ} {p : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ)
    (j : Fin (greedySimplification P μ).numEdges) :
    ((greedySimplification P μ).edge j).lengthInBall p r ≤
      2 * P.subcurveLengthInBall
        ((greedySimplIndex P μ ⟨j.1, (greedySimplification P μ).edge_lt_numVertices j⟩).1 : ℝ)
        ((greedySimplIndex P μ ⟨j.1 + 1, (greedySimplification P μ).edge_succ_lt_numVertices j⟩).1 :
          ℝ)
        p (r + 2 * μ) := by
  let S := greedySimplification P μ
  set a := greedySimplIndex P μ ⟨j.1, S.edge_lt_numVertices j⟩
  set b := greedySimplIndex P μ ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩
  by_cases hint : (S.edge j).IntersectsBall p r
  · rcases le_or_gt ((S.edge j).lengthInBall p r) (2 * μ) with hsmall | hbig
    · have hA := greedySimplification_edge_subcurve_length_ge P hμ hμ.le j
        (greedySimplification_edge_length_ge P hμ j) hint
      have hrEq : r + μ + μ = r + 2 * μ := by ring
      rw [hrEq] at hA
      linarith
    · have hab : a.1 < b.1 :=
        greedySimplIndex_strictMono P hμ
          (show (⟨j.1, S.edge_lt_numVertices j⟩ : Fin S.numVertices) <
            ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩ from Nat.lt_succ_self j.1)
      have hbm1_lt : b.1 - 1 < P.numVertices := by have := b.2; omega
      have hbm1_edge : b.1 - 1 < P.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; have := b.2; omega
      set vIdx : Fin P.numVertices := ⟨b.1 - 1, hbm1_lt⟩
      have hv_dist : dist (P.vertex a) (P.vertex vIdx) < μ :=
        greedySimplification_intermediate_dist_lt P hμ j vIdx (by dsimp [vIdx]; omega)
          (by dsimp [vIdx]; omega)
      have hne : ((S.edge j).subBallParam 0 1 p r).Nonempty :=
        (Segment.intersectsBall_iff_subBallParam _ _ _).mp hint
      have hcomp := (S.edge j).isCompact_subBallParam 0 1 p r
      set t₁ := sInf ((S.edge j).subBallParam 0 1 p r)
      set t₂ := sSup ((S.edge j).subBallParam 0 1 p r)
      have ht₁_mem := ((S.edge j).mem_subBallParam_iff 0 1 p r t₁).mp (hcomp.sInf_mem hne)
      have ht₂_mem := ((S.edge j).mem_subBallParam_iff 0 1 p r t₂).mp (hcomp.sSup_mem hne)
      have ht₁₂ : t₁ ≤ t₂ := csInf_le_csSup hne hcomp.bddBelow hcomp.bddAbove
      have hIcc := (S.edge j).subBallParam_eq_Icc hne
      have hlenBall : (S.edge j).lengthInBall p r = (t₂ - t₁) * (S.edge j).length := by
        rw [Segment.lengthInBall_eq_subLengthInBall,
          (S.edge j).subLengthInBall_eq_dist_sInf_sSup hne,
          Segment.dist_eval_eval, abs_of_nonneg (sub_nonneg.mpr ht₁₂)]
      set e' : Segment d := P.edge ⟨b.1 - 1, hbm1_edge⟩
      have he'_start : e'.start = P.vertex vIdx := by
        dsimp [e', vIdx]; rw [PolygonalCurve.edge_start]
      have he'_finish : e'.finish = P.vertex b := by
        dsimp [e']; rw [PolygonalCurve.edge_finish]
        congr 1; ext; dsimp only; omega
      have hcast_b : ((b.1 - 1 : ℕ) : ℝ) + 1 = (b.1 : ℝ) := by
        have : b.1 - 1 + 1 = b.1 := by omega
        exact_mod_cast this
      have hsub : ∀ s ∈ Set.Icc (((b.1 - 1 : ℕ) : ℝ) + t₁) (((b.1 - 1 : ℕ) : ℝ) + t₂),
          dist (P.eval s) p ≤ r + 2 * μ := by
        intro s hs
        set t := s - ((b.1 - 1 : ℕ) : ℝ)
        have ht_in : t ∈ Set.Icc t₁ t₂ :=
          ⟨by dsimp [t]; linarith [hs.1], by dsimp [t]; linarith [hs.2]⟩
        have ht_ball : t ∈ Set.Icc (0 : ℝ) 1 ∧ dist ((S.edge j).eval t) p ≤ r := by
          rw [← (S.edge j).mem_subBallParam_iff 0 1 p r t, hIcc]
          exact ht_in
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ht_ball.1
        have hs_edge : s ∈ Set.Icc ((b.1 - 1 : ℕ) : ℝ) (((b.1 - 1 : ℕ) : ℝ) + 1) :=
          ⟨by linarith [ht01.1], by linarith [ht01.2]⟩
        have hs_eval : P.eval s = (1 - t) • P.vertex vIdx + t • P.vertex b := by
          rw [P.eval_of_mem_edge ⟨b.1 - 1, hbm1_edge⟩ hs_edge]
          change e'.eval t = _
          rw [Segment.eval_eq, he'_start, he'_finish]
        have hSj_eval : (S.edge j).eval t = (1 - t) • P.vertex a + t • P.vertex b := by
          rw [Segment.eval_eq, PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
            greedySimplification_vertex_eq, greedySimplification_vertex_eq]
        have hdiff : dist (P.eval s) ((S.edge j).eval t) ≤ μ := by
          rw [hs_eval, hSj_eval, dist_eq_norm]
          have hvec :
              (1 - t) • P.vertex vIdx + t • P.vertex b - ((1 - t) • P.vertex a + t • P.vertex b) =
                (1 - t) • (P.vertex vIdx - P.vertex a) := by
            module
          rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith [ht01.2]),
            ← dist_eq_norm, dist_comm]
          nlinarith [ht01.1, ht01.2, dist_nonneg (x := P.vertex a) (y := P.vertex vIdx)]
        calc
          dist (P.eval s) p ≤ dist (P.eval s) ((S.edge j).eval t) + dist ((S.edge j).eval t) p :=
            dist_triangle _ _ _
          _ ≤ μ + r := add_le_add hdiff ht_ball.2
          _ ≤ r + 2 * μ := by linarith
      have hu0 : 0 ≤ ((b.1 - 1 : ℕ) : ℝ) + t₁ := by
        linarith [Nat.cast_nonneg (α := ℝ) (b.1 - 1), ht₁_mem.1.1]
      have hv_le : ((b.1 - 1 : ℕ) : ℝ) + t₂ ≤ P.paramLen := by
        rw [PolygonalCurve.paramLen_eq, PolygonalCurve.numEdges_eq]
        have hbP : (b.1 : ℝ) ≤ ((P.numVertices - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_sub_one_of_lt b.2
        linarith [ht₂_mem.1.2]
      have hsub_len := P.dist_le_subcurveLengthInBall_of_subset hu0 (by linarith) hv_le hsub
      have hmono := P.subcurveLengthInBall_mono
        (u₁ := ((b.1 - 1 : ℕ) : ℝ) + t₁) (v₁ := ((b.1 - 1 : ℕ) : ℝ) + t₂)
        (u₂ := (a.1 : ℝ)) (v₂ := (b.1 : ℝ))
        (by
          have : (a.1 : ℝ) ≤ ((b.1 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show a.1 ≤ b.1 - 1 by omega)
          linarith [ht₁_mem.1.1])
        (by linarith [ht₂_mem.1.2]) p (r + 2 * μ)
      have hdist_e' :
          dist (P.eval (((b.1 - 1 : ℕ) : ℝ) + t₁)) (P.eval (((b.1 - 1 : ℕ) : ℝ) + t₂)) =
            (t₂ - t₁) * e'.length := by
        have h1 : ((b.1 - 1 : ℕ) : ℝ) + t₁ ∈
            Set.Icc ((b.1 - 1 : ℕ) : ℝ) (((b.1 - 1 : ℕ) : ℝ) + 1) :=
          ⟨by linarith [ht₁_mem.1.1], by linarith [ht₁_mem.1.2]⟩
        have h2 : ((b.1 - 1 : ℕ) : ℝ) + t₂ ∈
            Set.Icc ((b.1 - 1 : ℕ) : ℝ) (((b.1 - 1 : ℕ) : ℝ) + 1) :=
          ⟨by linarith [ht₂_mem.1.1], by linarith [ht₂_mem.1.2]⟩
        rw [P.eval_of_mem_edge ⟨b.1 - 1, hbm1_edge⟩ h1,
          P.eval_of_mem_edge ⟨b.1 - 1, hbm1_edge⟩ h2]
        have hs1 : ((b.1 - 1 : ℕ) : ℝ) + t₁ - ((b.1 - 1 : ℕ) : ℝ) = t₁ := by ring
        have hs2 : ((b.1 - 1 : ℕ) : ℝ) + t₂ - ((b.1 - 1 : ℕ) : ℝ) = t₂ := by ring
        rw [hs1, hs2]
        change dist (e'.eval t₁) (e'.eval t₂) = (t₂ - t₁) * e'.length
        rw [Segment.dist_eval_eval, abs_of_nonneg (sub_nonneg.mpr ht₁₂)]
      have htri : (S.edge j).length ≤ μ + e'.length := by
        rw [Segment.length_eq_dist, Segment.length_eq_dist, he'_start, he'_finish,
          PolygonalCurve.edge_start, PolygonalCurve.edge_finish,
          greedySimplification_vertex_eq, greedySimplification_vertex_eq]
        have := dist_triangle (P.vertex a) (P.vertex vIdx) (P.vertex b)
        linarith
      have htdiff_le : t₂ - t₁ ≤ 1 := by linarith [ht₁_mem.1.1, ht₂_mem.1.2]
      have hmul : (t₂ - t₁) * (S.edge j).length ≤ μ + (t₂ - t₁) * e'.length := by
        have h1 : (t₂ - t₁) * (S.edge j).length ≤ (t₂ - t₁) * (μ + e'.length) :=
          mul_le_mul_of_nonneg_left htri (sub_nonneg.mpr ht₁₂)
        nlinarith
      linarith
  · rw [Segment.lengthInBall_eq_zero_of_not_intersectsBall _ hint]
    exact mul_nonneg (by norm_num) (P.subcurveLengthInBall_nonneg _ _ _ _)

/-- **Lemma 1 ($6c$-packedness, `lem:simplificationIsClose`)**: If `P` is `c`-packed and `μ > 0`,
then its greedy `μ`-simplification `S` is `6c`-packed. -/
theorem greedySimplification_isPacked {d : ℕ} {P : PolygonalCurve d} {c μ : ℝ}
    (hP : IsPacked P c) (hμ : 0 < μ) :
    IsPacked (greedySimplification P μ) (6 * c) := by
  set S := greedySimplification P μ
  rw [isPacked_iff]
  intro p r hr
  let u : Fin S.numEdges → ℝ := fun j =>
    ((greedySimplIndex P μ ⟨j.1, S.edge_lt_numVertices j⟩).1 : ℝ)
  let v : Fin S.numEdges → ℝ := fun j =>
    ((greedySimplIndex P μ ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩).1 : ℝ)
  have huv : ∀ j : Fin S.numEdges, u j ≤ v j := fun j => by
    dsimp only [u, v]
    have hlt := greedySimplIndex_strictMono P hμ
      (show (⟨j.1, S.edge_lt_numVertices j⟩ : Fin S.numVertices) <
        ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩ from Nat.lt_succ_self j.1)
    exact_mod_cast hlt.le
  have hord : ∀ j₁ j₂ : Fin S.numEdges, j₁.1 < j₂.1 → v j₁ ≤ u j₂ := fun j₁ j₂ hlt => by
    dsimp only [u, v]
    by_cases hEq : j₁.1 + 1 = j₂.1
    · refine le_of_eq ?_
      congr 1
      exact congrArg (fun k => (greedySimplIndex P μ k).1) (Fin.ext hEq)
    · have hlt' := greedySimplIndex_strictMono P hμ
        (show (⟨j₁.1 + 1, S.edge_succ_lt_numVertices j₁⟩ : Fin S.numVertices) <
          ⟨j₂.1, S.edge_lt_numVertices j₂⟩ by
          change j₁.1 + 1 < j₂.1; omega)
      exact_mod_cast hlt'.le
  rcases le_or_gt μ r with hμr | hrμ
  · calc
      S.lengthInBall p r = ∑ j : Fin S.numEdges, (S.edge j).lengthInBall p r :=
        S.lengthInBall_eq_sum p r
      _ ≤ ∑ j : Fin S.numEdges, 2 * P.subcurveLengthInBall (u j) (v j) p (r + 2 * μ) :=
        Finset.sum_le_sum fun j _ => greedySimplification_edge_lengthInBall_le_two_mul P hμ j
      _ = 2 * ∑ j : Fin S.numEdges, P.subcurveLengthInBall (u j) (v j) p (r + 2 * μ) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * P.lengthInBall p (r + 2 * μ) := by
        gcongr
        exact P.sum_subcurveLengthInBall_le_lengthInBall u v huv hord p (r + 2 * μ)
      _ ≤ 2 * (c * (r + 2 * μ)) := by
        gcongr
        exact (isPacked_iff P c).mp hP p (r + 2 * μ) (by linarith)
      _ ≤ 6 * c * r := by
        have hc := hP.nonneg
        nlinarith
  · classical
    let F : Finset (Fin S.numEdges) := Finset.univ.filter fun j => (S.edge j).IntersectsBall p r
    have hcard_mul : (F.card : ℝ) * μ ≤ c * (r + 2 * μ) := by
      calc
        (F.card : ℝ) * μ = ∑ _j ∈ F, μ := by simp
        _ ≤ ∑ j ∈ F, P.subcurveLengthInBall (u j) (v j) p (r + 2 * μ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hint : (S.edge j).IntersectsBall p r := (Finset.mem_filter.mp hj).2
          have hA := greedySimplification_edge_subcurve_length_ge P hμ hμ.le j
            (greedySimplification_edge_length_ge P hμ j) hint
          have hrEq : r + μ + μ = r + 2 * μ := by ring
          rwa [hrEq] at hA
        _ ≤ ∑ j : Fin S.numEdges, P.subcurveLengthInBall (u j) (v j) p (r + 2 * μ) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => P.subcurveLengthInBall_nonneg _ _ _ _
        _ ≤ P.lengthInBall p (r + 2 * μ) :=
          P.sum_subcurveLengthInBall_le_lengthInBall u v huv hord p (r + 2 * μ)
        _ ≤ c * (r + 2 * μ) := (isPacked_iff P c).mp hP p (r + 2 * μ) (by linarith)
    have hcard : (F.card : ℝ) ≤ 3 * c := by
      have hc := hP.nonneg
      have h1 : (F.card : ℝ) * μ ≤ 3 * c * μ := by nlinarith
      exact le_of_mul_le_mul_right h1 hμ
    calc
      S.lengthInBall p r = ∑ j : Fin S.numEdges, (S.edge j).lengthInBall p r :=
        S.lengthInBall_eq_sum p r
      _ = ∑ j ∈ F, (S.edge j).lengthInBall p r := by
        symm
        refine Finset.sum_subset (Finset.subset_univ F) fun j _ hj => ?_
        have hnot : ¬ (S.edge j).IntersectsBall p r := by
          simpa [F] using hj
        exact Segment.lengthInBall_eq_zero_of_not_intersectsBall _ hnot
      _ ≤ ∑ _j ∈ F, (2 * r) :=
        Finset.sum_le_sum fun j _ => (S.edge j).lengthInBall_le_two_mul p hr.le
      _ = (F.card : ℝ) * (2 * r) := by simp
      _ ≤ (3 * c) * (2 * r) := by nlinarith
      _ = 6 * c * r := by ring

/-- Direct ball-intersection count for edges of `S = greedySimplification P μ`: any finite set `F`
of edges of `S` of length at least `ℓ > 0` intersecting `B(p, r)` (`r ≥ 0`) has cardinality at
most `c * (1 + (r + μ) / ℓ)`. -/
theorem card_greedySimplification_edges_intersect_ball_le {d : ℕ} {P : PolygonalCurve d}
    {c μ ℓ r : ℝ} (hP : IsPacked P c) (hμ : 0 < μ) (hℓ : 0 < ℓ) (hr : 0 ≤ r)
    (p : EuclideanSpace ℝ (Fin d))
    (F : Finset (Fin (greedySimplification P μ).numEdges))
    (hF : ∀ j ∈ F, ℓ ≤ ((greedySimplification P μ).edge j).length ∧
      ((greedySimplification P μ).edge j).IntersectsBall p r) :
    (F.card : ℝ) ≤ c * (1 + (r + μ) / ℓ) := by
  let S := greedySimplification P μ
  let u : Fin S.numEdges → ℝ := fun j =>
    ((greedySimplIndex P μ ⟨j.1, S.edge_lt_numVertices j⟩).1 : ℝ)
  let v : Fin S.numEdges → ℝ := fun j =>
    ((greedySimplIndex P μ ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩).1 : ℝ)
  have huv : ∀ j : Fin S.numEdges, u j ≤ v j := fun j => by
    dsimp only [u, v]
    have hlt := greedySimplIndex_strictMono P hμ
      (show (⟨j.1, S.edge_lt_numVertices j⟩ : Fin S.numVertices) <
        ⟨j.1 + 1, S.edge_succ_lt_numVertices j⟩ from Nat.lt_succ_self j.1)
    exact_mod_cast hlt.le
  have hord : ∀ j₁ j₂ : Fin S.numEdges, j₁.1 < j₂.1 → v j₁ ≤ u j₂ := fun j₁ j₂ hlt => by
    dsimp only [u, v]
    by_cases hEq : j₁.1 + 1 = j₂.1
    · refine le_of_eq ?_
      congr 1
      exact congrArg (fun k => (greedySimplIndex P μ k).1) (Fin.ext hEq)
    · have hlt' := greedySimplIndex_strictMono P hμ
        (show (⟨j₁.1 + 1, S.edge_succ_lt_numVertices j₁⟩ : Fin S.numVertices) <
          ⟨j₂.1, S.edge_lt_numVertices j₂⟩ by
          change j₁.1 + 1 < j₂.1; omega)
      exact_mod_cast hlt'.le
  have hmul : (F.card : ℝ) * ℓ ≤ c * (r + ℓ + μ) := by
    calc
      (F.card : ℝ) * ℓ = ∑ _j ∈ F, ℓ := by simp
      _ ≤ ∑ j ∈ F, P.subcurveLengthInBall (u j) (v j) p (r + ℓ + μ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hmem := hF j hj
        exact greedySimplification_edge_subcurve_length_ge P hμ hℓ.le j hmem.1 hmem.2
      _ ≤ ∑ j : Fin S.numEdges, P.subcurveLengthInBall (u j) (v j) p (r + ℓ + μ) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => P.subcurveLengthInBall_nonneg _ _ _ _
      _ ≤ P.lengthInBall p (r + ℓ + μ) :=
        P.sum_subcurveLengthInBall_le_lengthInBall u v huv hord p (r + ℓ + μ)
      _ ≤ c * (r + ℓ + μ) := (isPacked_iff P c).mp hP p (r + ℓ + μ) (by linarith)
  have hEq : c * (1 + (r + μ) / ℓ) * ℓ = c * (r + ℓ + μ) := by
    have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
    field_simp [hℓ0]
    ring
  exact le_of_mul_le_mul_right (by linarith) hℓ

end Papers.arxiv_2508_10537
