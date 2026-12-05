module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.MaxQueryAndCounterexamples
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Universal Optimality Theorems and Joint Non-Vacuity Witnesses

Combines the timestamp-optimal Dijkstra upper bounds (`Dijkstra.lean`, `IntervalBounds.lean`),
the repaired bottleneck-compressed Dijkstra comparison upper bound (`CompressedDijkstra.lean`),
and the binary / 3-way linear decision tree lower bounds (`DecisionTrees.lean`, `LowerBounds.lean`)
to establish the headline theorems of *Simpler Universally Optimal Dijkstra* (`arXiv:2504.17327`):

## Main definitions

* `Papers.arxiv_2504_17327.universalCost`: universal worst-case cost
  `Universal(A, G, s) := ⨆_{w ∈ W(G, s)} cost(w)` over all positive edge weightings with distinct
  shortest-path distances (`main.tex:197-202`), valued in `ℕ∞` to avoid boundedness artifacts.
* `Papers.arxiv_2504_17327.witnessDigraph` and `Papers.arxiv_2504_17327.witnessWeight`:
  concrete non-degenerate 5-vertex digraph combining a nontrivial bottleneck chain `[0, 1]`,
  a non-bottleneck diamond `{2, 3}`, a terminal bottleneck `{4}`, and a genuine forward edge.

## Main results

* `Papers.arxiv_2504_17327.dijkstraRun_universal_time_upper`: explicit `O(m + |V| + log₂ ℓ)`
  running-time bound for Dijkstra's algorithm with `BucketHeap` (`main.tex:451-461`).
* `Papers.arxiv_2504_17327.dijkstraRun_universally_optimal_time` and
  `Papers.arxiv_2504_17327.dijkstraRun_universally_optimal_time_tri`: **Main Theorem**
  (Theorem 1.2 in [Haeupler24], `main.tex:451-453`) — Dijkstra's algorithm with our
  timestamp-optimal heap has universally optimal running time against binary and 3-way linear
  decision trees (augmented by `m + |V|` input-reading time).
* `Papers.arxiv_2504_17327.compressedDijkstra_universally_optimal_comparisons` and
  `Papers.arxiv_2504_17327.compressedDijkstra_universally_optimal_comparisons_tri`:
  **Final Theorem** (`main.tex:666-668`) — repaired bottleneck-compressed Dijkstra is universally
  optimal with respect to edge-weight comparisons against arbitrary binary (factor `≤ 678`) and
  3-way (factor `≤ 1302`) linear decision trees, with zero additive constant.
* `Papers.arxiv_2504_17327.headline_joint_nonvacuity_witness`: unconditional joint non-vacuity
  witness simultaneously instantiating all headline theorems on a non-degenerate digraph.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

/-! ## Section 1: Universal Cost (`main.tex:195-203`) -/

section UniversalCostDef

variable {V : Type u}

/-- Universal cost `Universal(A, G, s) := sup_{w ∈ W(G, s)} cost(w)` over all valid positive
edge weightings with distinct shortest-path distances (`main.tex:199`), valued in `ℕ∞`. -/
noncomputable def universalCost (G : Digraph V) (s : V) (cost : (V → V → ℝ) → ℕ) : ℕ∞ :=
  ⨆ w : {w : V → V → ℝ // IsPosWeight G w ∧ HasDistinctDists G w s}, (cost w.1 : ℕ∞)

theorem universalCost_le_iff (G : Digraph V) (s : V) (cost : (V → V → ℝ) → ℕ) (B : ℕ∞) :
    universalCost G s cost ≤ B ↔
      ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s → (cost w : ℕ∞) ≤ B := by
  unfold universalCost
  rw [iSup_le_iff]
  exact ⟨fun h w hw hd ↦ h ⟨w, hw, hd⟩, fun h ⟨w, hw, hd⟩ ↦ h w hw hd⟩

theorem le_universalCost_of_valid (G : Digraph V) (s : V) (cost : (V → V → ℝ) → ℕ)
    {w : V → V → ℝ} (hw : IsPosWeight G w) (hd : HasDistinctDists G w s) :
    (cost w : ℕ∞) ≤ universalCost G s cost := by
  unfold universalCost
  exact le_iSup (fun x : {w : V → V → ℝ // IsPosWeight G w ∧ HasDistinctDists G w s} ↦
    (cost x.1 : ℕ∞)) ⟨w, hw, hd⟩

end UniversalCostDef

/-! ## Section 2: Main Theorem — Universal Time Optimality of Dijkstra (`main.tex:451-461`) -/

section TimeUniversalOptimality

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Explicit `O(m + |V| + log₂ ℓ(G, s))` running-time upper bound (`main.tex:455-458`) for
Dijkstra's algorithm with `BucketHeap`, in both `Nat.log 2` and `Real.logb 2` forms. -/
theorem dijkstraRun_universal_time_upper (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) :
    (dijkstraRun G w s).timeCost ≤
      22 * edgeCount G + 41 * Fintype.card V + 110 * Nat.log 2 (numLinearizations G s) ∧
    ((dijkstraRun G w s).timeCost : ℝ) ≤
      22 * (edgeCount G : ℝ) + 41 * (Fintype.card V : ℝ) +
      60 * Real.logb 2 (numLinearizations G s : ℝ) := by
  have hrt := dijkstraRun_runtime_bound G hw hreach
  obtain ⟨_, hreal_log, hnat_log⟩ := intervals_to_linearizations_better G hw hreach
  dsimp only at hrt hreal_log hnat_log
  have hnat : (dijkstraRun G w s).timeCost ≤
      22 * edgeCount G + 41 * Fintype.card V + 110 * Nat.log 2 (numLinearizations G s) := by
    omega
  refine ⟨hnat, ?_⟩
  -- Compare each `Nat.log 2 (b_v - a_v)` against `Real.logb 2 (b_v - a_v)` on `v ≠ s`:
  obtain ⟨_, _, _, _, _, _, _, _, hts, _, _⟩ := dijkstraRun_correct G hw hreach
  have hterm_le : ∀ v ∈ Finset.univ.erase s,
      (Nat.log 2 ((dijkstraRun G w s).popTimeVal v - (dijkstraRun G w s).pushTimeVal v) : ℝ) ≤
        Real.logb 2 (((dijkstraRun G w s).popTimeVal v -
          (dijkstraRun G w s).pushTimeVal v : ℕ) : ℝ) := fun v hv ↦ by
    have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
    obtain ⟨a, b, ha, hb, _, hab, _⟩ := hts v hvs
    have hpos : 0 < (dijkstraRun G w s).popTimeVal v - (dijkstraRun G w s).pushTimeVal v := by
      rw [DijkstraState.popTimeVal_eq, DijkstraState.pushTimeVal_eq, hb, ha]
      simp only [Option.getD_some]; omega
    set k := (dijkstraRun G w s).popTimeVal v - (dijkstraRun G w s).pushTimeVal v
    have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    exact hlog
  have hsum_le :
      ((∑ v ∈ Finset.univ.erase s,
        Nat.log 2 ((dijkstraRun G w s).popTimeVal v - (dijkstraRun G w s).pushTimeVal v) : ℕ) :
        ℝ) ≤
      6 * Real.logb 2 (numLinearizations G s : ℝ) := by
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum hterm_le).trans hreal_log
  have hrtR : ((dijkstraRun G w s).timeCost : ℝ) ≤
      22 * (edgeCount G : ℝ) + 41 * (Fintype.card V : ℝ) +
      10 * ((∑ v ∈ Finset.univ.erase s,
        Nat.log 2 ((dijkstraRun G w s).popTimeVal v - (dijkstraRun G w s).pushTimeVal v) : ℕ) :
        ℝ) := by
    exact_mod_cast hrt
  linarith

/-- **Main Theorem (Theorem 1.2 in [Haeupler24], `main.tex:451-453`)** for binary linear decision
trees: Dijkstra's algorithm with `BucketHeap` is universally optimal in running time. For any
fixed digraph `(G, s)` with all vertices reachable from `s` and any binary linear decision tree `T`
solving SSSP ordering on `(G, s)`, there exists a valid weighting `w̄` witnessing that for every
positive weighting `w`, `(dijkstraRun G w s).timeCost ≤ 110 * (m + |V| + T.queryCount w̄)`;
equivalently `universalCost(dijkstraRun) ≤ 110 * universalCost(m + |V| + T.queryCount)`. -/
theorem dijkstraRun_universally_optimal_time (G : Digraph V) {s : V} (hreach : AllReachable G s)
    (T : BinLinearDT V s) (hsol : T.SolvesSSSP G s) :
    (∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
      ∀ w : V → V → ℝ, IsPosWeight G w →
        (dijkstraRun G w s).timeCost ≤
          110 * (edgeCount G + Fintype.card V + T.queryCount wBar)) ∧
    universalCost G s (fun w ↦ (dijkstraRun G w s).timeCost) ≤
      (110 : ℕ∞) *
        universalCost G s (fun w ↦ edgeCount G + Fintype.card V + T.queryCount w) := by
  obtain ⟨wBar, hwBar, hdBar, _, hlog⟩ := binLinearDT_info_lower_bound G hreach T hsol
  have hpt : ∀ w : V → V → ℝ, IsPosWeight G w →
      (dijkstraRun G w s).timeCost ≤
        110 * (edgeCount G + Fintype.card V + T.queryCount wBar) := fun w hw ↦ by
    have hup := (dijkstraRun_universal_time_upper G hw hreach).1
    omega
  refine ⟨⟨wBar, hwBar, hdBar, hpt⟩, ?_⟩
  rw [universalCost_le_iff]
  intro w hw _
  have h1 : ((dijkstraRun G w s).timeCost : ℕ∞) ≤
      ((110 * (edgeCount G + Fintype.card V + T.queryCount wBar) : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (hpt w hw)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  exact h1.trans (mul_le_mul_right
    (le_universalCost_of_valid G s
      (fun w' ↦ edgeCount G + Fintype.card V + T.queryCount w') hwBar hdBar)
    (110 : ℕ∞))

/-- **Main Theorem (Theorem 1.2 in [Haeupler24], `main.tex:451-453`)** for 3-way linear decision
trees: universal time optimality with explicit constant `220`. -/
theorem dijkstraRun_universally_optimal_time_tri (G : Digraph V) {s : V}
    (hreach : AllReachable G s) (T : TriLinearDT V s) (hsol : T.SolvesSSSP G s) :
    (∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
      ∀ w : V → V → ℝ, IsPosWeight G w →
        (dijkstraRun G w s).timeCost ≤
          220 * (edgeCount G + Fintype.card V + T.queryCount wBar)) ∧
    universalCost G s (fun w ↦ (dijkstraRun G w s).timeCost) ≤
      (220 : ℕ∞) *
        universalCost G s (fun w ↦ edgeCount G + Fintype.card V + T.queryCount w) := by
  obtain ⟨wBar, hwBar, hdBar, _, hlog⟩ := triLinearDT_info_lower_bound G hreach T hsol
  have hpt : ∀ w : V → V → ℝ, IsPosWeight G w →
      (dijkstraRun G w s).timeCost ≤
        220 * (edgeCount G + Fintype.card V + T.queryCount wBar) := fun w hw ↦ by
    have hup := (dijkstraRun_universal_time_upper G hw hreach).1
    omega
  refine ⟨⟨wBar, hwBar, hdBar, hpt⟩, ?_⟩
  rw [universalCost_le_iff]
  intro w hw _
  have h1 : ((dijkstraRun G w s).timeCost : ℕ∞) ≤
      ((220 * (edgeCount G + Fintype.card V + T.queryCount wBar) : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (hpt w hw)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  exact h1.trans (mul_le_mul_right
    (le_universalCost_of_valid G s
      (fun w' ↦ edgeCount G + Fintype.card V + T.queryCount w') hwBar hdBar)
    (220 : ℕ∞))

end TimeUniversalOptimality

/-! ## Section 3: Final Theorem — Universal Comparison Optimality (`main.tex:666-674`) -/

section ComparisonUniversalOptimality

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Existence of at least one forward edge implies `numLinearizations G s ≥ 2`: either the edge
has rank gap `1` (giving `2` linearizations by `adj_forward_edges_linearizations_bound`) or rank
gap `≥ 2` (giving a distinct linearization via the half-integer shortcut weight construction
`shortcut_weight_spec`). -/
theorem two_le_numLinearizations_of_forwardEdgeCount_pos {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    (hpos : 0 < forwardEdgeCount G w s) :
    2 ≤ numLinearizations G s := by
  classical
  let L := distOrder G hdist
  have hL := distOrder_spec G hdist
  rw [forwardEdgeCount_eq] at hpos
  obtain ⟨eStar, heMem⟩ := Finset.card_pos.mp hpos
  have he_fwd : IsForwardEdge G w s eStar.1 eStar.2 := (Finset.mem_filter.mp heMem).2
  have hlt : orderRank L eStar.1 < orderRank L eStar.2 :=
    (orderRank_lt_iff hw hreach hL).mpr ((isForwardEdge_iff G w s eStar.1 eStar.2).mp he_fwd).2.1
  by_cases hgap1 : orderRank L eStar.2 = orderRank L eStar.1 + 1
  · have hbound := adj_forward_edges_linearizations_bound hw hreach hdist
    have hcard_pos : 1 ≤ (Finset.univ.filter fun e : V × V ↦
        IsForwardEdge G w s e.1 e.2 ∧
          orderRank (distOrder G hdist) e.2 = orderRank (distOrder G hdist) e.1 + 1).card :=
      Finset.card_pos.mpr ⟨eStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_fwd, hgap1⟩⟩
    have h2 : 2 ≤ 2 ^ (((Finset.univ.filter fun e : V × V ↦
        IsForwardEdge G w s e.1 e.2 ∧
          orderRank (distOrder G hdist) e.2 = orderRank (distOrder G hdist) e.1 + 1).card + 1) /
        2) := by
      have hexp : 1 ≤ ((Finset.univ.filter fun e : V × V ↦
          IsForwardEdge G w s e.1 e.2 ∧
            orderRank (distOrder G hdist) e.2 = orderRank (distOrder G hdist) e.1 + 1).card + 1) /
          2 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
    exact h2.trans hbound
  · have he_gap : orderRank L eStar.1 + 2 ≤ orderRank L eStar.2 := by omega
    let wBase : V × V → ℝ := fun e ↦
      if (dijkstraRun G w s).parent e.2 = some e.1 then
        ((orderRank L e.2 - orderRank L e.1 : ℕ) : ℝ)
      else (Fintype.card V : ℝ) + 1
    let wStar : V → V → ℝ := fun x y ↦ if (x, y) = eStar then 1 / 2 else wBase (x, y)
    obtain ⟨hwStar_pos, hdistStar, _, he_s, hgt_s⟩ :=
      shortcut_weight_spec hw hreach hdist he_fwd he_gap wStar
        (fun x y hpar ↦ by
          have hne : (x, y) ≠ eStar := fun h ↦ by
            rw [show x = eStar.1 from congrArg Prod.fst h,
              show y = eStar.2 from congrArg Prod.snd h] at hpar
            exact ((isForwardEdge_iff G w s eStar.1 eStar.2).mp he_fwd).2.2 hpar
          simp only [wStar, wBase, hne, hpar, ↓reduceIte]; rfl)
        (by simp [wStar])
        (fun x y _ hpar hne ↦ by simp [wStar, wBase, hne, hpar])
    let LStar := distOrder G hdistStar
    have hLStar_mem : LStar ∈ linearizations G s :=
      (mem_linearizations_iff G s LStar).mpr
        ((isLinearization_iff G).mpr ⟨wStar, hwStar_pos, hdistStar, distOrder_spec G hdistStar⟩)
    have hL_mem : L ∈ linearizations G s :=
      (mem_linearizations_iff G s L).mpr
        ((isLinearization_iff G).mpr ⟨w, hw, hdist, distOrder_spec G hdist⟩)
    have hL_ne : LStar ≠ L := fun hEq ↦ by
      have hv_ne : eStar.2 ≠ s := fun h ↦ by
        have : orderRank L eStar.2 = 0 := by rw [h]; exact orderRank_self L
        omega
      have hk_lt : orderRank L eStar.1 < Fintype.card {v : V // v ≠ s} := by
        have := orderRank_lt_card L eStar.2
        have hcard : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by ext x; simp,
            Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
          have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
        omega
      let x : {v : V // v ≠ s} := L ⟨orderRank L eStar.1, hk_lt⟩
      have hrx : orderRank L x.1 = orderRank L eStar.1 + 1 := by
        rw [orderRank_ne L x.2]; simp [x]
      have hxe : x.1 ≠ eStar.2 := fun h ↦ by rw [h] at hrx; omega
      have hlt_star : spDist G wStar s eStar.2 < spDist G wStar s x.1 := by
        have hgt_x : (orderRank L eStar.1 : ℝ) + 1 ≤ spDist G wStar s x.1 :=
          hgt_s x.1 hxe (by change orderRank L eStar.1 < orderRank L x.1; omega)
        have he_s' : spDist G wStar s eStar.2 = (orderRank L eStar.1 : ℝ) + 1 / 2 := he_s
        linarith
      have hord_star : LStar.symm ⟨eStar.2, hv_ne⟩ < LStar.symm x := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h1 | h2
        · exact hxe (congrArg Subtype.val (LStar.symm.injective h1))
        · have hsm := IsDistOrder.strictMono G (distOrder_spec G hdistStar) h2
          dsimp only at hsm
          have h1 : (distOrder G hdistStar) (LStar.symm x) = x := Equiv.apply_symm_apply LStar x
          have h2' : (distOrder G hdistStar) (LStar.symm ⟨eStar.2, hv_ne⟩) = ⟨eStar.2, hv_ne⟩ :=
            Equiv.apply_symm_apply LStar ⟨eStar.2, hv_ne⟩
          rw [h1, h2'] at hsm
          linarith
      rw [hEq] at hord_star
      have hrx_lt : orderRank L eStar.2 < orderRank L x.1 := by
        rw [orderRank_ne L hv_ne, orderRank_ne L x.2]
        exact Nat.add_lt_add_right hord_star 1
      omega
    have hsub : ({LStar, L} : Finset _) ⊆ linearizations G s := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hLStar_mem
      · rw [Finset.mem_singleton.mp hx']; exact hL_mem
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hL_ne, ← numLinearizations_eq] at h2
    exact h2

/-- **Final Theorem (`main.tex:666-668`)** for binary linear decision trees: repaired
bottleneck-compressed Dijkstra (`compressedDijkstra`) is universally optimal with respect to the
number of edge-weight comparisons (explicit factor `678`, zero additive constant). For every valid
weighting `w` and every binary linear decision tree `T` solving SSSP on `(G, s)`, there exists a
valid weighting `w̄` with `(compressedDijkstra G w s).compCost ≤ 678 * T.queryCount w̄`;
equivalently `universalCost(compCost) ≤ 678 * universalCost(T.queryCount)`. -/
theorem compressedDijkstra_universally_optimal_comparisons (G : Digraph V) {s : V}
    (hreach : AllReachable G s) (T : BinLinearDT V s) (hsol : T.SolvesSSSP G s) :
    (∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s →
      ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
        (compressedDijkstra G w s).compCost ≤ 678 * T.queryCount wBar) ∧
    universalCost G s (fun w ↦ (compressedDijkstra G w s).compCost) ≤
      (678 : ℕ∞) * universalCost G s (fun w ↦ T.queryCount w) := by
  obtain ⟨w₁, hw₁, hd₁, hpow₁, hlog₁⟩ := binLinearDT_info_lower_bound G hreach T hsol
  have hpt : ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s →
      ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
        (compressedDijkstra G w s).compCost ≤ 678 * T.queryCount wBar := by
    intro w hw hdist
    have hup := compressedDijkstra_comparisons G hw hreach hdist
    by_cases hfwd0 : forwardEdgeCount G w s = 0
    · exact ⟨w₁, hw₁, hd₁, by omega⟩
    · have h2le : 2 ≤ numLinearizations G s :=
        two_le_numLinearizations_of_forwardEdgeCount_pos hw hreach hdist (by omega)
      have hq1_pos : 1 ≤ T.queryCount w₁ := by
        by_contra h0
        have : T.queryCount w₁ = 0 := by omega
        rw [this] at hpow₁; omega
      obtain ⟨w₂, hw₂, hd₂, hfwd₂⟩ := binLinearDT_forward_edge_lower_bound G hw hreach hdist T hsol
      by_cases hcmp : T.queryCount w₁ ≥ T.queryCount w₂
      · exact ⟨w₁, hw₁, hd₁, by omega⟩
      · exact ⟨w₂, hw₂, hd₂, by omega⟩
  refine ⟨hpt, ?_⟩
  rw [universalCost_le_iff]
  intro w hw hdist
  obtain ⟨wBar, hwBar, hdBar, hle⟩ := hpt w hw hdist
  have h1 : ((compressedDijkstra G w s).compCost : ℕ∞) ≤
      ((678 * T.queryCount wBar : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
  rw [Nat.cast_mul] at h1
  exact h1.trans (mul_le_mul_right (le_universalCost_of_valid G s _ hwBar hdBar) 678)

/-- **Final Theorem (`main.tex:666-668`)** for 3-way linear decision trees: universal comparison
optimality of `compressedDijkstra` with explicit factor `1302` and zero additive constant. -/
theorem compressedDijkstra_universally_optimal_comparisons_tri (G : Digraph V) {s : V}
    (hreach : AllReachable G s) (T : TriLinearDT V s) (hsol : T.SolvesSSSP G s) :
    (∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s →
      ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
        (compressedDijkstra G w s).compCost ≤ 1302 * T.queryCount wBar) ∧
    universalCost G s (fun w ↦ (compressedDijkstra G w s).compCost) ≤
      (1302 : ℕ∞) * universalCost G s (fun w ↦ T.queryCount w) := by
  obtain ⟨w₁, hw₁, hd₁, hpow₃, hlog₃⟩ := triLinearDT_info_lower_bound G hreach T hsol
  have hpt : ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s →
      ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
        (compressedDijkstra G w s).compCost ≤ 1302 * T.queryCount wBar := by
    intro w hw hdist
    have hup := compressedDijkstra_comparisons G hw hreach hdist
    by_cases hfwd0 : forwardEdgeCount G w s = 0
    · exact ⟨w₁, hw₁, hd₁, by omega⟩
    · have h2le : 2 ≤ numLinearizations G s :=
        two_le_numLinearizations_of_forwardEdgeCount_pos hw hreach hdist (by omega)
      have hq1_pos : 1 ≤ T.queryCount w₁ := by
        by_contra h0
        have : T.queryCount w₁ = 0 := by omega
        rw [this] at hpow₃; omega
      obtain ⟨w₂, hw₂, hd₂, hfwd₂⟩ := triLinearDT_forward_edge_lower_bound G hw hreach hdist T hsol
      by_cases hcmp : T.queryCount w₁ ≥ T.queryCount w₂
      · exact ⟨w₁, hw₁, hd₁, by omega⟩
      · exact ⟨w₂, hw₂, hd₂, by omega⟩
  refine ⟨hpt, ?_⟩
  rw [universalCost_le_iff]
  intro w hw hdist
  obtain ⟨wBar, hwBar, hdBar, hle⟩ := hpt w hw hdist
  have h1 : ((compressedDijkstra G w s).compCost : ℕ∞) ≤
      ((1302 * T.queryCount wBar : ℕ) : ℕ∞) := Nat.cast_le.mpr hle
  rw [Nat.cast_mul] at h1
  exact h1.trans (mul_le_mul_right (le_universalCost_of_valid G s _ hwBar hdBar) 1302)

end ComparisonUniversalOptimality

/-! ## Section 4: Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- Concrete 5-vertex digraph on `Fin 5` combining:
- a nontrivial bottleneck chain `[0, 1]` (`L_0 = {0}`, `L_1 = {1}`),
- a non-bottleneck diamond `{2, 3}` (`L_2 = {2, 3}`, `nonBottleneckCount = 2 > 0`) with cross edge
  `2 → 3`, and
- a terminal bottleneck vertex `4` (`L_3 = {4}`). -/
def witnessDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ v = 4)

/-- Positive edge weights on `witnessDigraph` yielding distinct shortest-path distances
`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 5`. -/
def witnessWeight (u v : Fin 5) : ℝ :=
  if u = 1 ∧ v = 3 then 2
  else if u = 2 ∧ v = 3 then 10
  else if u = 2 ∧ v = 4 then 3
  else if u = 3 ∧ v = 4 then 3
  else 1

/-- **Unconditional non-degenerate joint non-vacuity witness**: on `(witnessDigraph, witnessWeight,
0)` all hypotheses of the headline theorems hold simultaneously with `forwardEdgeCount > 0`,
`numLinearizations ≥ 2`, `nonBottleneckCount > 0`, a nontrivial bottleneck chain `[0, 1]`, and
all main upper/lower-bound theorems instantiate concretely. -/
theorem headline_joint_nonvacuity_witness :
    AllReachable witnessDigraph 0 ∧
    IsPosWeight witnessDigraph witnessWeight ∧
    HasDistinctDists witnessDigraph witnessWeight 0 ∧
    IsBottleneckVertex witnessDigraph 0 0 ∧
    IsBottleneckVertex witnessDigraph 0 1 ∧
    ¬ IsBottleneckVertex witnessDigraph 0 2 ∧
    ¬ IsBottleneckVertex witnessDigraph 0 3 ∧
    IsBottleneckVertex witnessDigraph 0 4 ∧
    0 < nonBottleneckCount witnessDigraph 0 ∧
    0 < forwardEdgeCount witnessDigraph witnessWeight 0 ∧
    2 ≤ numLinearizations witnessDigraph 0 ∧
    (dijkstraRun witnessDigraph witnessWeight 0).timeCost ≤
      22 * edgeCount witnessDigraph + 41 * Fintype.card (Fin 5) +
      110 * Nat.log 2 (numLinearizations witnessDigraph 0) ∧
    (compressedDijkstra witnessDigraph witnessWeight 0).compCost ≤
      54 * forwardEdgeCount witnessDigraph witnessWeight 0 +
      408 * Nat.log 2 (numLinearizations witnessDigraph 0) ∧
    (∀ T : BinLinearDT (Fin 5) 0, T.SolvesSSSP witnessDigraph 0 →
      ∃ wBar, IsPosWeight witnessDigraph wBar ∧ HasDistinctDists witnessDigraph wBar 0 ∧
        (compressedDijkstra witnessDigraph witnessWeight 0).compCost ≤
          678 * T.queryCount wBar) := by
  have hpos : IsPosWeight witnessDigraph witnessWeight := IsPosWeight.mk _ fun u v _ ↦ by
    unfold witnessWeight; split_ifs <;> norm_num
  have h01 : witnessDigraph.Adj 0 1 := by simp [witnessDigraph]
  have h12 : witnessDigraph.Adj 1 2 := by simp [witnessDigraph]
  have h13 : witnessDigraph.Adj 1 3 := by simp [witnessDigraph]
  have h23 : witnessDigraph.Adj 2 3 := by simp [witnessDigraph]
  have h24 : witnessDigraph.Adj 2 4 := by simp [witnessDigraph]
  have hreach : AllReachable witnessDigraph 0 := AllReachable.mk _ fun v ↦ by
    fin_cases v
    · exact Reachable.of_walk _ .nil
    · exact Reachable.of_walk _ (.cons h01 .nil)
    · exact Reachable.of_walk _ (.cons h01 (.cons h12 .nil))
    · exact Reachable.of_walk _ (.cons h01 (.cons h13 .nil))
    · exact Reachable.of_walk _ (.cons h01 (.cons h12 (.cons h24 .nil)))
  -- Exact shortest-path distances `![0, 1, 2, 3, 5]`:
  let φ : Fin 5 → ℝ := ![0, 1, 2, 3, 5]
  have hφ_edge : ∀ a b, witnessDigraph.Adj a b → φ b - φ a ≤ witnessWeight a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [witnessDigraph] at hab <;>
      simp [φ, witnessWeight] <;> norm_num
  have hsp_eq : ∀ v : Fin 5, spDist witnessDigraph witnessWeight 0 v = φ v := fun v ↦ by
    apply le_antisymm
    · fin_cases v
      · exact (spDist_self _ hpos 0).le
      · have := spDist_le_weight _ hpos (.cons h01 .nil)
        simpa [φ, witnessWeight] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h12 .nil))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, witnessWeight] at this
        norm_num at this; simpa [φ] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h13 .nil))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, witnessWeight] at this
        norm_num at this; simpa [φ] using this
      · have := spDist_le_weight _ hpos (.cons h01 (.cons h12 (.cons h24 .nil)))
        simp only [DirWalk.weight_cons, DirWalk.weight_nil, witnessWeight] at this
        norm_num at this; simpa [φ] using this
    · obtain ⟨p, _, hp⟩ := exists_shortest_walk _ hpos (AllReachable.to_reachable _ hreach v)
      have hsub := DirWalk.sub_le_weight hφ_edge p
      have hφ0 : φ 0 = 0 := rfl
      rw [hφ0, sub_zero] at hsub
      linarith
  have hdist : HasDistinctDists witnessDigraph witnessWeight 0 :=
    HasDistinctDists.mk _ fun a b hab ↦ by
      dsimp only at hab; rw [hsp_eq a, hsp_eq b] at hab
      fin_cases a <;> fin_cases b <;> simp [φ] at hab ⊢
  -- Exact BFS hop-distances `![0, 1, 2, 2, 3]`:
  let hd : Fin 5 → ℕ := ![0, 1, 2, 2, 3]
  have hhd_edge : ∀ a b, witnessDigraph.Adj a b → hd b ≤ hd a + 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [witnessDigraph] at hab <;> simp [hd]
  have hwalk_hd : ∀ {a b : Fin 5} (p : DirWalk witnessDigraph a b), hd b ≤ hd a + p.length := by
    intro a b p; induction p with
    | nil => simp
    | cons h _ ih => have := hhd_edge _ _ h; simp only [DirWalk.length_cons]; omega
  have hhop_eq : ∀ v : Fin 5, hopDist witnessDigraph 0 v = hd v := fun v ↦ by
    apply le_antisymm
    · fin_cases v
      · exact (hopDist_self _ 0).le
      · exact (hopDist_le_length _ (.cons h01 .nil)).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h01 (.cons h12 .nil))).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h01 (.cons h13 .nil))).trans (by simp [hd])
      · exact (hopDist_le_length _ (.cons h01 (.cons h12 (.cons h24 .nil)))).trans (by simp [hd])
    · obtain ⟨p, hp⟩ := exists_hopDist_walk _ (AllReachable.to_reachable _ hreach v)
      have h1 := hwalk_hd p
      have hhd0 : hd 0 = 0 := rfl
      rw [hhd0, zero_add, hp] at h1
      exact h1
  have hb0 : IsBottleneckVertex witnessDigraph 0 0 := by
    rw [isBottleneckVertex_iff, hhop_eq 0]
    have hset : bfsLevel witnessDigraph 0 (hd 0) = {0} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]; fin_cases x <;> simp [hd]
    rw [hset, Finset.card_singleton]
  have hb1 : IsBottleneckVertex witnessDigraph 0 1 := by
    rw [isBottleneckVertex_iff, hhop_eq 1]
    have hset : bfsLevel witnessDigraph 0 (hd 1) = {1} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]; fin_cases x <;> simp [hd]
    rw [hset, Finset.card_singleton]
  have hnb2 : ¬ IsBottleneckVertex witnessDigraph 0 2 := by
    rw [isBottleneckVertex_iff, hhop_eq 2]
    have hset : bfsLevel witnessDigraph 0 (hd 2) = {2, 3} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]; fin_cases x <;> simp [hd]
    rw [hset, Finset.card_pair (by decide)]; omega
  have hnb3 : ¬ IsBottleneckVertex witnessDigraph 0 3 := by
    rw [isBottleneckVertex_iff, hhop_eq 3]
    have hset : bfsLevel witnessDigraph 0 (hd 3) = {2, 3} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]; fin_cases x <;> simp [hd]
    rw [hset, Finset.card_pair (by decide)]; omega
  have hb4 : IsBottleneckVertex witnessDigraph 0 4 := by
    rw [isBottleneckVertex_iff, hhop_eq 4]
    have hset : bfsLevel witnessDigraph 0 (hd 4) = {4} := by
      ext x; rw [mem_bfsLevel_iff, hhop_eq x]; fin_cases x <;> simp [hd]
    rw [hset, Finset.card_singleton]
  have hnb_pos : 0 < nonBottleneckCount witnessDigraph 0 := by
    have hdepth_le : bfsDepth witnessDigraph 0 ≤ 4 := by
      by_contra hgt
      obtain ⟨x, hx⟩ := bfsLevel_nonempty witnessDigraph hreach (k := 4) (by omega)
      have h4 := (mem_bfsLevel_iff witnessDigraph 0 4 x).mp hx
      rw [hhop_eq x] at h4
      fin_cases x <;> simp [hd] at h4
    have hnb_lb := (nonBottleneckCount_bounds witnessDigraph hreach).1
    have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega
  -- Since `parent 3` cannot be both `some 1` and `some 2`, at least one of `(1, 3)` or `(2, 3)`
  -- is a genuine forward edge!
  have hfwd_pos : 0 < forwardEdgeCount witnessDigraph witnessWeight 0 := by
    classical
    rw [forwardEdgeCount_eq]
    by_cases hp : (dijkstraRun witnessDigraph witnessWeight 0).parent 3 = some 2
    · refine Finset.card_pos.mpr ⟨(1, 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isForwardEdge_iff _ _ _ _ _).mpr ⟨h13, ?_, ?_⟩⟩⟩
      · rw [hsp_eq 1, hsp_eq 3]; norm_num [φ]
      · rw [hp]; decide
    · refine Finset.card_pos.mpr ⟨(2, 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isForwardEdge_iff _ _ _ _ _).mpr ⟨h23, ?_, hp⟩⟩⟩
      · rw [hsp_eq 2, hsp_eq 3]; norm_num [φ]
  have hell_ge2 : 2 ≤ numLinearizations witnessDigraph 0 :=
    two_le_numLinearizations_of_forwardEdgeCount_pos hpos hreach hdist hfwd_pos
  exact ⟨hreach, hpos, hdist, hb0, hb1, hnb2, hnb3, hb4, hnb_pos, hfwd_pos, hell_ge2,
    (dijkstraRun_universal_time_upper witnessDigraph hpos hreach).1,
    compressedDijkstra_comparisons witnessDigraph hpos hreach hdist,
    fun T hsol ↦ (compressedDijkstra_universally_optimal_comparisons witnessDigraph hreach T
      hsol).1 witnessWeight hpos hdist⟩

end JointNonVacuityWitness

end Papers.arxiv_2504_17327
