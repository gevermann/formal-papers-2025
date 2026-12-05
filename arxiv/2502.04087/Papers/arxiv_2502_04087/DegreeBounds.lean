module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.Basic
public import PaperLib.Combinatorics.GrundyDomination.Forest
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Metric Ball Bounds, Observation 1.1 Refutation, and Theorem 2.1

This module formalizes metric-ball cardinality bounds, the refutation of Observation 1.1's
claimed upward chain via $S_1(K_{1,3})$ (`SimpleGraph.subdividedClaw`), and repaired degree bounds
plus counterexamples for Theorem 2.1 from `m.tex`, using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Metric ball bounds**: `ncard_metricBall_one_le`, `card_metricBall_one_le`,
  `ncard_metricBall_two_le`, `card_metricBall_two_le`.
- **Observation 1.1 counterexample (`SimpleGraph.subdividedClaw`)**:
  `isKEfficientlyDominatable_subdividedClaw_one`, `mcr_subdividedClaw`,
  `gammaEB_subdividedClaw_one`, `gammaEB_subdividedClaw_two`,
  `exists_strict_anti_gammaEB_one_two`, `exists_strict_anti_gammaEB_mcr_one`.
- **Theorem 2.1 repaired bounds**: `card_le_one_add_maxDegree_sq_mul_gammaEB_two`,
  `two_mul_card_le_one_add_maxDegree_sq_mul_broadcastCost_of_one_free`,
  `two_mul_card_le_max_mul_gammaEB_two`, `two_mul_card_le_one_add_maxDegree_sq_mul_gammaEB_two`,
  `gammaEB_mul_one_add_minDegree_le_mul_card`, `gammaEB_one_mul_one_add_minDegree_le_card`,
  `gammaEB_two_mul_one_add_minDegree_le_card`,
  `gammaEB_two_mul_one_add_minDegree_le_two_mul_card`.
- **Theorem 2.1 counterexamples**: `not_thm21_lower_bound_pathGraph_three`,
  `not_thm21_upper_bound_cycleGraph_four`.

## Source correspondence and formalization notes

- `Observation 1.1` (`m.tex:196-198`): Reversing the source's claimed upward chain,
  `gammaEB_anti` gives $\gamma_{ebk_2}(G) \le \gamma_{ebk_1}(G)$, and $S_1(K_{1,3})$
  (`SimpleGraph.subdividedClaw`) witnesses $\gamma_{eb2} = 2 < 3 = \gamma_{eb1}$ with
  $\mathrm{mcr} = 1$.
- `Theorem 2.1` (`m.tex:222-228`):
  1. $2n \le (1 + \Delta^2)\gamma_{eb2}(G)$ needs $1$-free $2$-ELDBs or $\Delta \ge 3$;
     $n \le (1 + \Delta^2)\gamma_{eb2}(G)$ and $2n \le \max(2(1 + \Delta), 1 + \Delta^2)
     \gamma_{eb2}(G)$ hold generally, while `pathGraph 3` gives $2 \cdot 3 = 6 > 5 \cdot 1$.
  2. $\gamma_{eb2}(G)(1 + \delta) \le n$ holds when $\mathrm{mcr}(G) = 1$, and
     $\gamma_{eb2}(G)(1 + \delta) \le 2n$ holds generally, while `cycleGraph 4` gives
     $2 \cdot (1 + 2) = 6 > 4$.
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph

/-! ### 1. Metric Ball Cardinality Bounds and Broadcast Partition -/

lemma metricBall_one_eq_closedNeighborSet {V : Type*} (G : SimpleGraph V) (x : V) :
    G.metricBall x 1 = G.closedNeighborSet x := by
  ext y
  rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, G.mem_closedNeighborSet]
  exact ⟨fun h ↦ h.elim Or.inr (fun he ↦ Or.inl he.symm),
    fun h ↦ h.elim (fun he ↦ Or.inr he.symm) Or.inl⟩

section MetricBallBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma ncard_metricBall_one_eq (x : V) :
    (G.metricBall x 1).ncard = 1 + G.degree x := by
  classical
  rw [metricBall_one_eq_closedNeighborSet, ← G.coe_closedNeighborFinset x,
    Set.ncard_coe_finset, G.closedNeighborFinset_def x,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
    G.card_neighborFinset_eq_degree, Nat.add_comm]

/-- A closed metric ball of radius `1` has cardinality at most `1 + G.maxDegree`. -/
theorem ncard_metricBall_one_le (x : V) :
    (G.metricBall x 1).ncard ≤ 1 + G.maxDegree := by
  rw [ncard_metricBall_one_eq]
  exact Nat.add_le_add_left (G.degree_le_maxDegree x) 1

/-- `Nat.card` form of `ncard_metricBall_one_le`. -/
theorem card_metricBall_one_le (x : V) :
    Nat.card (G.metricBall x 1) ≤ 1 + G.maxDegree := by
  rw [Nat.card_coe_set_eq]
  exact ncard_metricBall_one_le G x

/-- A closed metric ball of radius `2` has cardinality at most `1 + G.maxDegree ^ 2`. -/
theorem ncard_metricBall_two_le (x : V) :
    (G.metricBall x 2).ncard ≤ 1 + G.maxDegree ^ 2 := by
  classical
  let S : Finset V := G.closedNeighborFinset x ∪
    (G.neighborFinset x).biUnion (fun y ↦ (G.neighborFinset y).erase x)
  have hmid {y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) : z ∈ (S : Set V) := by
    by_cases hzx : z = x
    · subst hzx
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        ((G.mem_closedNeighborFinset z z).mpr (Or.inl rfl)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, (G.mem_neighborFinset x y).mpr hxy,
          Finset.mem_erase.mpr ⟨hzx, (G.mem_neighborFinset y z).mpr hyz⟩⟩))
  have hsub : G.metricBall x 2 ⊆ (S : Set V) := by
    intro z hz
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hz
    cases p with
    | nil =>
      exact Finset.mem_coe.mpr (Finset.mem_union_left _
        ((G.mem_closedNeighborFinset x x).mpr (Or.inl rfl)))
    | cons hxy q =>
      cases q with
      | nil =>
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          ((G.mem_closedNeighborFinset x _).mpr (Or.inr hxy)))
      | cons hyw r =>
        have hrlen : r.length = 0 := by
          simp only [Walk.length_cons] at hp
          omega
        obtain rfl := Walk.eq_of_length_eq_zero hrlen
        exact hmid hxy hyw
  have hcard : (G.metricBall x 2).ncard ≤ S.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub S.finite_toSet
  have hbi : ((G.neighborFinset x).biUnion fun y ↦ (G.neighborFinset y).erase x).card ≤
      G.degree x * (G.maxDegree - 1) := by
    calc ((G.neighborFinset x).biUnion fun y ↦ (G.neighborFinset y).erase x).card
        ≤ ∑ y ∈ G.neighborFinset x, ((G.neighborFinset y).erase x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset x, (G.maxDegree - 1) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hx : x ∈ G.neighborFinset y :=
            (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm
          rw [Finset.card_erase_of_mem hx, G.card_neighborFinset_eq_degree]
          exact Nat.sub_le_sub_right (G.degree_le_maxDegree y) 1
      _ = G.degree x * (G.maxDegree - 1) := by
          rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
  have hclose : (G.closedNeighborFinset x).card = G.degree x + 1 := by
    rw [G.closedNeighborFinset_def x,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree]
  have hsum : G.degree x + 1 + G.degree x * (G.maxDegree - 1) ≤ 1 + G.maxDegree ^ 2 := by
    by_cases hdx : G.degree x = 0
    · simp [hdx]
    · have h1 : 1 ≤ G.maxDegree := by
        have := G.degree_le_maxDegree x
        omega
      have hdx_le : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
      have hmul : G.degree x + G.degree x * (G.maxDegree - 1) = G.degree x * G.maxDegree := by
        calc G.degree x + G.degree x * (G.maxDegree - 1)
            = G.degree x * 1 + G.degree x * (G.maxDegree - 1) := by rw [Nat.mul_one]
          _ = G.degree x * (1 + (G.maxDegree - 1)) := (Nat.mul_add _ _ _).symm
          _ = G.degree x * G.maxDegree := by rw [Nat.add_sub_of_le h1]
      calc G.degree x + 1 + G.degree x * (G.maxDegree - 1)
          = 1 + (G.degree x + G.degree x * (G.maxDegree - 1)) := by omega
        _ = 1 + G.degree x * G.maxDegree := by rw [hmul]
        _ ≤ 1 + G.maxDegree * G.maxDegree :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hdx_le) 1
        _ = 1 + G.maxDegree ^ 2 := by rw [sq]
  calc (G.metricBall x 2).ncard ≤ S.card := hcard
    _ ≤ (G.closedNeighborFinset x).card +
          ((G.neighborFinset x).biUnion fun y ↦ (G.neighborFinset y).erase x).card :=
        Finset.card_union_le _ _
    _ ≤ (G.degree x + 1) + G.degree x * (G.maxDegree - 1) := by
        rw [hclose]
        exact Nat.add_le_add_left hbi _
    _ ≤ 1 + G.maxDegree ^ 2 := hsum

/-- `Nat.card` form of `ncard_metricBall_two_le`. -/
theorem card_metricBall_two_le (x : V) :
    Nat.card (G.metricBall x 2) ≤ 1 + G.maxDegree ^ 2 := by
  rw [Nat.card_coe_set_eq]
  exact ncard_metricBall_two_le G x

lemma one_add_minDegree_le_ncard_metricBall {r : ℕ} (hr : 1 ≤ r) (x : V) :
    1 + G.minDegree ≤ (G.metricBall x r).ncard := by
  calc 1 + G.minDegree ≤ 1 + G.degree x := Nat.add_le_add_left (G.minDegree_le_degree x) 1
    _ = (G.metricBall x 1).ncard := (ncard_metricBall_one_eq G x).symm
    _ ≤ (G.metricBall x r).ncard :=
      Set.ncard_le_ncard (G.metricBall_mono hr) (Set.toFinite _)

end MetricBallBounds

private lemma card_eq_sum_ncard_metricBall_of_eldb {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} (hf : IsEfficientKLimitedBroadcast G k f) :
    Fintype.card V =
      ∑ v ∈ Finset.univ.filter (fun v ↦ decide (1 ≤ f v)),
        (G.metricBall v (f v)).ncard := by
  classical
  have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
  let S : Finset V := Finset.univ.filter (fun v ↦ decide (1 ≤ f v))
  let b : V → V := fun u ↦ (hu u).exists.choose
  have hb_dom : ∀ u : V, DominatesVertex G f (b u) u :=
    fun u ↦ (hu u).exists.choose_spec
  have hb_mem : ∀ u ∈ (Finset.univ : Finset V), b u ∈ S := fun u _ ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true ?_⟩
    exact (dominatesVertex_iff.mp (hb_dom u)).1
  have hfib : (Finset.univ : Finset V).card =
      ∑ v ∈ S, (Finset.univ.filter (fun u ↦ b u = v)).card :=
    Finset.card_eq_sum_card_fiberwise hb_mem
  rw [Finset.card_univ] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfv : 1 ≤ f v := by
    simpa using (Finset.mem_filter.mp hv).2
  have hset : ((Finset.univ.filter (fun u ↦ b u = v) : Finset V) : Set V) =
      G.metricBall v (f v) := by
    ext u
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      mem_metricBall_iff]
    constructor
    · rintro rfl
      rw [G.edist_comm]
      exact (dominatesVertex_iff.mp (hb_dom u)).2
    · intro hdu
      have hdom : DominatesVertex G f v u :=
        dominatesVertex_iff.mpr ⟨hfv, by rw [G.edist_comm]; exact hdu⟩
      exact (hu u).unique (hb_dom u) hdom
  rw [← Set.ncard_coe_finset, hset]

/-! ### 2. Observation 1.1 Counterexample: $S_1(K_{1,3})$ (`SimpleGraph.subdividedClaw`) -/

section Observation11Counterexample

private def subStarOneWitness : Fin 7 → ℕ :=
  fun v ↦ if v = 1 ∨ v = 5 ∨ v = 6 then 1 else 0

private lemma isEfficientKLimitedBroadcast_subStarOneWitness :
    IsEfficientKLimitedBroadcast subdividedClaw 1 subStarOneWitness := by
  rw [isEfficientKLimitedBroadcast_one_iff_isPerfectCode]
  refine ⟨fun v ↦ by dsimp only [subStarOneWitness]; split_ifs <;> omega, ?_⟩
  rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
  have hmem (v c : Fin 7) :
      (c ∈ ({v : Fin 7 | subStarOneWitness v = 1} : Set (Fin 7)) ∧
          v ∈ subdividedClaw.closedNeighborSet c) ↔
        (c = 1 ∨ c = 5 ∨ c = 6) ∧ (v = c ∨ subdividedClaw.Adj c v) := by
    simp only [Set.mem_ofPred_eq, subStarOneWitness, subdividedClaw.mem_closedNeighborSet]
    split_ifs with h <;> simp [h]
  simp_rw [ExistsUnique, hmem]
  decide

/-- `SimpleGraph.subdividedClaw` ($S_1(K_{1,3})$) is $1$-efficiently dominatable. -/
theorem isKEfficientlyDominatable_subdividedClaw_one :
    IsKEfficientlyDominatable subdividedClaw 1 :=
  isKEfficientlyDominatable_iff.mpr
    ⟨subStarOneWitness, isEfficientKLimitedBroadcast_subStarOneWitness⟩

/-- $\mathrm{mcr}(S_1(K_{1,3})) = 1$. -/
theorem mcr_subdividedClaw : mcr subdividedClaw = 1 :=
  le_antisymm
    (mcr_le_of_isKEfficientlyDominatable isKEfficientlyDominatable_subdividedClaw_one)
    (one_le_mcr ⟨1, isKEfficientlyDominatable_subdividedClaw_one⟩)

/-- For `SimpleGraph.subdividedClaw` ($S_1(K_{1,3})$), $\gamma_{eb1}(S_1(K_{1,3})) = 3$. -/
theorem gammaEB_subdividedClaw_one : gammaEB subdividedClaw 1 = 3 := by
  refine le_antisymm ?_ ?_
  · have hcost : broadcastCost subStarOneWitness = 3 := by
      rw [broadcastCost_def, Fin.sum_univ_seven]; decide
    exact (gammaEB_le_broadcastCost isEfficientKLimitedBroadcast_subStarOneWitness).trans_eq hcost
  · rw [gammaEB_def]
    refine le_csInf ⟨3, subStarOneWitness, isEfficientKLimitedBroadcast_subStarOneWitness,
      by rw [broadcastCost_def, Fin.sum_univ_seven]; decide⟩ ?_
    rintro c ⟨f, hf, rfl⟩
    have hb : ∀ v, f v ≤ 1 := (isEfficientKLimitedBroadcast_iff.mp hf).1
    have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
    have hdom_pair (u : Fin 7) : ∃ v, 1 ≤ f v ∧ (u = v ∨ subdividedClaw.Adj u v) := by
      obtain ⟨v, hv, -⟩ := hu u
      obtain ⟨hfv, hd⟩ := dominatesVertex_iff.mp hv
      rw [Nat.le_antisymm (hb v) hfv, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hd
      exact ⟨v, hfv, hd.elim Or.inr Or.inl⟩
    have h14 : 1 ≤ f 1 + f 4 := by
      obtain ⟨v, hfv, hvu⟩ := hdom_pair 4; fin_cases v <;> simp_all <;> omega
    have h25 : 1 ≤ f 2 + f 5 := by
      obtain ⟨v, hfv, hvu⟩ := hdom_pair 5; fin_cases v <;> simp_all <;> omega
    have h36 : 1 ≤ f 3 + f 6 := by
      obtain ⟨v, hfv, hvu⟩ := hdom_pair 6; fin_cases v <;> simp_all <;> omega
    rw [broadcastCost_def, Fin.sum_univ_seven]
    omega

private def subStarTwoWitness : Fin 7 → ℕ :=
  fun v ↦ if v = 0 then 2 else 0

private lemma isEfficientKLimitedBroadcast_subStarTwoWitness :
    IsEfficientKLimitedBroadcast subdividedClaw 2 subStarTwoWitness := by
  rw [isEfficientKLimitedBroadcast_iff]
  refine ⟨fun v ↦ by dsimp only [subStarTwoWitness]; split_ifs <;> omega, fun u ↦ ?_⟩
  refine ⟨0, dominatesVertex_iff.mpr ⟨by simp [subStarTwoWitness], ?_⟩, fun v hv ↦ ?_⟩
  · have h0 : subStarTwoWitness 0 = 2 := by simp [subStarTwoWitness]
    rw [h0, Nat.cast_ofNat]
    fin_cases u
    · simp
    · exact (Walk.edist_le (Adj.toWalk (by decide : subdividedClaw.Adj 1 0))).trans (by simp)
    · exact (Walk.edist_le (Adj.toWalk (by decide : subdividedClaw.Adj 2 0))).trans (by simp)
    · exact (Walk.edist_le (Adj.toWalk (by decide : subdividedClaw.Adj 3 0))).trans (by simp)
    · exact (Walk.edist_le (Walk.cons (by decide : subdividedClaw.Adj 4 1)
        (Walk.cons (by decide : subdividedClaw.Adj 1 0) Walk.nil))).trans (by simp)
    · exact (Walk.edist_le (Walk.cons (by decide : subdividedClaw.Adj 5 2)
        (Walk.cons (by decide : subdividedClaw.Adj 2 0) Walk.nil))).trans (by simp)
    · exact (Walk.edist_le (Walk.cons (by decide : subdividedClaw.Adj 6 3)
        (Walk.cons (by decide : subdividedClaw.Adj 3 0) Walk.nil))).trans (by simp)
  · have hfv := (dominatesVertex_iff.mp hv).1
    by_contra hne
    simp [subStarTwoWitness, hne] at hfv

/-- For `SimpleGraph.subdividedClaw` ($S_1(K_{1,3})$), $\gamma_{eb2}(S_1(K_{1,3})) = 2$. -/
theorem gammaEB_subdividedClaw_two : gammaEB subdividedClaw 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hcost : broadcastCost subStarTwoWitness = 2 := by
      rw [broadcastCost_def, Fin.sum_univ_seven]; decide
    exact (gammaEB_le_broadcastCost isEfficientKLimitedBroadcast_subStarTwoWitness).trans_eq hcost
  · rw [gammaEB_def]
    refine le_csInf ⟨2, subStarTwoWitness, isEfficientKLimitedBroadcast_subStarTwoWitness,
      by rw [broadcastCost_def, Fin.sum_univ_seven]; decide⟩ ?_
    rintro c ⟨f, hf, rfl⟩
    by_contra hlt
    have hc1 : broadcastCost f ≤ 1 := by omega
    have hu := (isEfficientKLimitedBroadcast_iff.mp hf).2
    obtain ⟨v, hv0, -⟩ := hu 0
    have hfv1 : 1 ≤ f v := (dominatesVertex_iff.mp hv0).1
    have hfv_le : f v ≤ broadcastCost f := by
      rw [broadcastCost_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hfv_eq : f v = 1 := by omega
    have hother : ∀ w : Fin 7, w ≠ v → f w = 0 := fun w hw ↦ by
      have hsum : f v + f w ≤ broadcastCost f := by
        rw [broadcastCost_def, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
        exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)) _
      omega
    have hall : ∀ u : Fin 7, u = v ∨ subdividedClaw.Adj u v := fun u ↦ by
      obtain ⟨w, hwu, -⟩ := hu u
      obtain ⟨hfw1, hdw⟩ := dominatesVertex_iff.mp hwu
      have hwv : w = v := by by_contra hne; have := hother w hne; omega
      subst hwv
      rw [hfv_eq, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hdw
      exact hdw.elim Or.inr Or.inl
    exact (by decide : ∀ x : Fin 7, ¬ ∀ u : Fin 7, u = x ∨ subdividedClaw.Adj u x) v hall

/-- **Refutation of Observation 1.1**: $S_1(K_{1,3})$ (`SimpleGraph.subdividedClaw`) is
$1$-efficiently dominatable while $\gamma_{eb2}(G) = 2 < 3 = \gamma_{eb1}(G)$. -/
theorem exists_strict_anti_gammaEB_one_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsKEfficientlyDominatable G 1 ∧ gammaEB G 2 < gammaEB G 1 :=
  ⟨Fin 7, inferInstance, subdividedClaw, isKEfficientlyDominatable_subdividedClaw_one, by
    rw [gammaEB_subdividedClaw_two, gammaEB_subdividedClaw_one]; omega⟩

/-- **Refutation of Observation 1.1** (`mcr = 1` form): $S_1(K_{1,3})$
(`SimpleGraph.subdividedClaw`) has $\mathrm{mcr}(G) = 1$ and $\gamma_{eb2}(G) < \gamma_{eb1}(G)$. -/
theorem exists_strict_anti_gammaEB_mcr_one :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      mcr G = 1 ∧ gammaEB G 2 < gammaEB G 1 :=
  ⟨Fin 7, inferInstance, subdividedClaw, mcr_subdividedClaw, by
    rw [gammaEB_subdividedClaw_two, gammaEB_subdividedClaw_one]; omega⟩

end Observation11Counterexample

/-! ### 3. Theorem 2.1: Repaired Degree Bounds -/

section Theorem21Bounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Repaired Theorem 2.1 lower bound (valid for every $2$-efficiently dominatable graph):
$|V(G)| \le (1 + \Delta(G)^2)\,\gamma_{eb2}(G)$. -/
theorem card_le_one_add_maxDegree_sq_mul_gammaEB_two (h2 : IsKEfficientlyDominatable G 2) :
    Fintype.card V ≤ (1 + G.maxDegree ^ 2) * gammaEB G 2 := by
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB h2
  rw [← hcost, broadcastCost_eq_sum_broadcastingVertices,
    card_eq_sum_ncard_metricBall_of_eldb hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have h1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
  have hle2 : f v ≤ 2 := (isEfficientKLimitedBroadcast_iff.mp hf).1 v
  interval_cases hfv : f v
  · calc (G.metricBall v 1).ncard ≤ 1 + G.maxDegree := ncard_metricBall_one_le G v
      _ ≤ 1 + G.maxDegree ^ 2 := by
          have hsq : G.maxDegree ≤ G.maxDegree ^ 2 := by
            rw [sq]
            exact Nat.le_mul_self _
          omega
      _ = (1 + G.maxDegree ^ 2) * 1 := (Nat.mul_one _).symm
  · calc (G.metricBall v 2).ncard ≤ 1 + G.maxDegree ^ 2 := ncard_metricBall_two_le G v
      _ ≤ (1 + G.maxDegree ^ 2) * 2 := by omega

/-- Repaired Theorem 2.1 lower bound (factor-$2$ version for $1$-free $2$-ELDBs):
if $f$ is a $2$-ELDB with `∀ v, f v ≠ 1`, then $2 |V(G)| \le (1 + \Delta(G)^2)\,\omega(f)$. -/
theorem two_mul_card_le_one_add_maxDegree_sq_mul_broadcastCost_of_one_free {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G 2 f) (hfree : ∀ v : V, f v ≠ 1) :
    2 * Fintype.card V ≤ (1 + G.maxDegree ^ 2) * broadcastCost f := by
  rw [broadcastCost_eq_sum_broadcastingVertices, card_eq_sum_ncard_metricBall_of_eldb hf,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have h1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
  have hle2 : f v ≤ 2 := (isEfficientKLimitedBroadcast_iff.mp hf).1 v
  have hne1 : f v ≠ 1 := hfree v
  have h2 : f v = 2 := by omega
  rw [h2]
  calc 2 * (G.metricBall v 2).ncard ≤ 2 * (1 + G.maxDegree ^ 2) :=
        Nat.mul_le_mul_left 2 (ncard_metricBall_two_le G v)
    _ = (1 + G.maxDegree ^ 2) * 2 := Nat.mul_comm _ _

/-- Repaired Theorem 2.1 lower bound (exact factor-$2$ version for general $2$-ELDBs):
$2 |V(G)| \le \max(2(1 + \Delta(G)),\, 1 + \Delta(G)^2)\,\gamma_{eb2}(G)$. -/
theorem two_mul_card_le_max_mul_gammaEB_two (h2 : IsKEfficientlyDominatable G 2) :
    2 * Fintype.card V ≤
      max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) * gammaEB G 2 := by
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB h2
  rw [← hcost, broadcastCost_eq_sum_broadcastingVertices,
    card_eq_sum_ncard_metricBall_of_eldb hf, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have h1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
  have hle2 : f v ≤ 2 := (isEfficientKLimitedBroadcast_iff.mp hf).1 v
  interval_cases hfv : f v
  · calc 2 * (G.metricBall v 1).ncard ≤ 2 * (1 + G.maxDegree) :=
          Nat.mul_le_mul_left 2 (ncard_metricBall_one_le G v)
      _ ≤ max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) := le_max_left _ _
      _ = max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) * 1 := (Nat.mul_one _).symm
  · calc 2 * (G.metricBall v 2).ncard ≤ 2 * (1 + G.maxDegree ^ 2) :=
          Nat.mul_le_mul_left 2 (ncard_metricBall_two_le G v)
      _ ≤ 2 * max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) :=
          Nat.mul_le_mul_left 2 (le_max_right _ _)
      _ = max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) * 2 := Nat.mul_comm _ _

/-- Repaired Theorem 2.1 lower bound under the sharp degree condition $\Delta(G) \ge 3$:
$2 |V(G)| \le (1 + \Delta(G)^2)\,\gamma_{eb2}(G)$. -/
theorem two_mul_card_le_one_add_maxDegree_sq_mul_gammaEB_two (hΔ : 3 ≤ G.maxDegree)
    (h2 : IsKEfficientlyDominatable G 2) :
    2 * Fintype.card V ≤ (1 + G.maxDegree ^ 2) * gammaEB G 2 := by
  have hmax : max (2 * (1 + G.maxDegree)) (1 + G.maxDegree ^ 2) = 1 + G.maxDegree ^ 2 := by
    refine max_eq_right ?_
    nlinarith
  simpa only [hmax] using two_mul_card_le_max_mul_gammaEB_two G h2

/-- General $k$-ELDB upper bound: $\gamma_{ebk}(G)(1 + \delta(G)) \le k |V(G)|$. -/
theorem gammaEB_mul_one_add_minDegree_le_mul_card {k : ℕ}
    (hk : IsKEfficientlyDominatable G k) :
    gammaEB G k * (1 + G.minDegree) ≤ k * Fintype.card V := by
  obtain ⟨f, hf, hcost⟩ := exists_isEfficientKLimitedBroadcast_cost_eq_gammaEB hk
  rw [← hcost, broadcastCost_eq_sum_broadcastingVertices,
    card_eq_sum_ncard_metricBall_of_eldb hf, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have h1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
  have hfk : f v ≤ k := (isEfficientKLimitedBroadcast_iff.mp hf).1 v
  calc f v * (1 + G.minDegree) ≤ k * (1 + G.minDegree) := Nat.mul_le_mul_right _ hfk
    _ ≤ k * (G.metricBall v (f v)).ncard :=
        Nat.mul_le_mul_left k (one_add_minDegree_le_ncard_metricBall G h1 v)

/-- Repaired Theorem 2.1 upper bound for $1$-efficiently dominatable graphs ($\gamma_{eb1}$):
$\gamma_{eb1}(G)(1 + \delta(G)) \le |V(G)|$. -/
theorem gammaEB_one_mul_one_add_minDegree_le_card (h1 : IsKEfficientlyDominatable G 1) :
    gammaEB G 1 * (1 + G.minDegree) ≤ Fintype.card V := by
  simpa only [Nat.one_mul] using gammaEB_mul_one_add_minDegree_le_mul_card G h1

/-- Repaired Theorem 2.1 upper bound for $1$-efficiently dominatable graphs ($\gamma_{eb2}$):
$\gamma_{eb2}(G)(1 + \delta(G)) \le |V(G)|$. -/
theorem gammaEB_two_mul_one_add_minDegree_le_card (h1 : IsKEfficientlyDominatable G 1) :
    gammaEB G 2 * (1 + G.minDegree) ≤ Fintype.card V :=
  calc gammaEB G 2 * (1 + G.minDegree)
      ≤ gammaEB G 1 * (1 + G.minDegree) :=
        Nat.mul_le_mul_right _ (gammaEB_anti h1 (by omega))
    _ ≤ Fintype.card V := gammaEB_one_mul_one_add_minDegree_le_card G h1

/-- Repaired Theorem 2.1 upper bound for general $2$-efficiently dominatable graphs:
$\gamma_{eb2}(G)(1 + \delta(G)) \le 2 |V(G)|$. -/
theorem gammaEB_two_mul_one_add_minDegree_le_two_mul_card
    (h2 : IsKEfficientlyDominatable G 2) :
    gammaEB G 2 * (1 + G.minDegree) ≤ 2 * Fintype.card V :=
  gammaEB_mul_one_add_minDegree_le_mul_card G h2

end Theorem21Bounds

/-! ### 4. Theorem 2.1 Counterexamples: $P_3$ and $C_4$ -/

section Theorem21Counterexamples

private def pathThreeWitness : Fin 3 → ℕ :=
  fun v ↦ if v = 1 then 1 else 0

private lemma isEfficientKLimitedBroadcast_pathThreeWitness :
    IsEfficientKLimitedBroadcast (pathGraph 3) 1 pathThreeWitness := by
  rw [isEfficientKLimitedBroadcast_one_iff_isPerfectCode]
  refine ⟨fun v ↦ by dsimp only [pathThreeWitness]; split_ifs <;> omega, ?_⟩
  have hset : {v : Fin 3 | pathThreeWitness v = 1} = ({1} : Set (Fin 3)) := by
    ext v
    simp [pathThreeWitness]
  rw [hset, isPerfectCode_iff_existsUnique_closedNeighborSet]
  intro v
  refine ⟨1, ⟨Set.mem_singleton 1, ?_⟩, fun c ⟨hc, _⟩ ↦ Set.mem_singleton_iff.mp hc⟩
  rw [(pathGraph 3).mem_closedNeighborSet]
  fin_cases v
  · exact Or.inr (by simp [pathGraph_adj])
  · exact Or.inl rfl
  · exact Or.inr (by simp [pathGraph_adj])

private lemma maxDegree_pathGraph_three : (pathGraph 3).maxDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
    have hlt := (pathGraph 3).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt
    omega
  · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ (pathGraph 3).neighborFinset 1 := by
      intro v hv
      rw [mem_neighborFinset, pathGraph_adj]
      fin_cases v <;> simp at hv ⊢
    have hcard : ({0, 2} : Finset (Fin 3)).card ≤ (pathGraph 3).degree 1 := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    exact ((by decide : ({0, 2} : Finset (Fin 3)).card = 2) ▸ hcard).trans
      ((pathGraph 3).degree_le_maxDegree 1)

/-- $\gamma_{eb2}(P_3) = 1$. -/
lemma gammaEB_pathGraph_three_two : gammaEB (pathGraph 3) 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hcost : broadcastCost pathThreeWitness = 1 := by
      rw [broadcastCost_def, Fin.sum_univ_three]; simp [pathThreeWitness]
    exact (gammaEB_le_broadcastCost
      (isEfficientKLimitedBroadcast_pathThreeWitness.mono (by omega))).trans_eq hcost
  · rw [gammaEB_def]
    refine le_csInf ⟨1, pathThreeWitness,
      isEfficientKLimitedBroadcast_pathThreeWitness.mono (by omega), ?_⟩ ?_
    · rw [broadcastCost_def, Fin.sum_univ_three]; simp [pathThreeWitness]
    · rintro c ⟨f, hf, rfl⟩
      obtain ⟨v, hv, -⟩ := (isEfficientKLimitedBroadcast_iff.mp hf).2 0
      have h1 : 1 ≤ f v := (dominatesVertex_iff.mp hv).1
      rw [broadcastCost_def]
      exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))

/-- Counterexample to the literal lower bound $2n \le (1 + \Delta^2)\gamma_{eb2}(G)$ in
Theorem 2.1: on `pathGraph 3`, $n = 3$, $\Delta = 2$, and $\gamma_{eb2}(P_3) = 1$, giving
$2 \cdot 3 = 6 > 5 = (1 + 2^2) \cdot 1$. -/
theorem not_thm21_lower_bound_pathGraph_three :
    2 * Fintype.card (Fin 3) >
      (1 + (pathGraph 3).maxDegree ^ 2) * gammaEB (pathGraph 3) 2 := by
  rw [Fintype.card_fin, maxDegree_pathGraph_three, gammaEB_pathGraph_three_two]
  omega

private def cycleFourWitness : Fin 4 → ℕ :=
  fun v ↦ if v = 0 then 2 else 0

private lemma isEfficientKLimitedBroadcast_cycleFourWitness :
    IsEfficientKLimitedBroadcast (cycleGraph 4) 2 cycleFourWitness := by
  rw [isEfficientKLimitedBroadcast_iff]
  refine ⟨fun v ↦ by dsimp only [cycleFourWitness]; split_ifs <;> omega, fun u ↦ ?_⟩
  refine ⟨0, dominatesVertex_iff.mpr ⟨by simp [cycleFourWitness], ?_⟩, fun v hv ↦ ?_⟩
  · have h0 : cycleFourWitness 0 = 2 := by simp [cycleFourWitness]
    rw [h0, Nat.cast_ofNat]
    fin_cases u
    · simp
    · exact (Walk.edist_le (Adj.toWalk (by decide : (cycleGraph 4).Adj 1 0))).trans (by simp)
    · exact (Walk.edist_le (Walk.cons (by decide : (cycleGraph 4).Adj 2 1)
        (Walk.cons (by decide : (cycleGraph 4).Adj 1 0) Walk.nil))).trans (by simp)
    · exact (Walk.edist_le (Adj.toWalk (by decide : (cycleGraph 4).Adj 3 0))).trans (by simp)
  · have hfv := (dominatesVertex_iff.mp hv).1
    by_contra hne
    simp [cycleFourWitness, hne] at hfv

private lemma minDegree_cycleGraph_four : (cycleGraph 4).minDegree = 2 :=
  IsRegularOfDegree.minDegree_eq (cycleGraph 4)
    (fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v))

/-- $\gamma_{eb2}(C_4) = 2$. -/
lemma gammaEB_cycleGraph_four_two : gammaEB (cycleGraph 4) 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hcost : broadcastCost cycleFourWitness = 2 := by
      rw [broadcastCost_def, Fin.sum_univ_four]
      decide
    exact (gammaEB_le_broadcastCost isEfficientKLimitedBroadcast_cycleFourWitness).trans_eq hcost
  · rw [gammaEB_def]
    refine le_csInf ⟨2, cycleFourWitness, isEfficientKLimitedBroadcast_cycleFourWitness, ?_⟩ ?_
    · rw [broadcastCost_def, Fin.sum_univ_four]
      decide
    · rintro c ⟨f, hf, rfl⟩
      by_contra hlt
      have hc1 : broadcastCost f ≤ 1 := by omega
      have hb1 : ∀ v : Fin 4, f v ≤ 1 := fun v ↦ by
        have hle : f v ≤ broadcastCost f := by
          rw [broadcastCost_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega
      have hf1 : IsEfficientKLimitedBroadcast (cycleGraph 4) 1 f :=
        isEfficientKLimitedBroadcast_iff.mpr ⟨hb1, (isEfficientKLimitedBroadcast_iff.mp hf).2⟩
      exact not_isPerfectCode_cycleGraph_four {v : Fin 4 | f v = 1}
        ((isEfficientKLimitedBroadcast_one_iff_isPerfectCode (cycleGraph 4) f).mp hf1).2

/-- Counterexample to the literal upper bound $\gamma_{eb2}(G)(1 + \delta(G)) \le n$ in
Theorem 2.1: on `cycleGraph 4`, $n = 4$, $\delta = 2$, and $\gamma_{eb2}(C_4) = 2$, giving
$2 \cdot (1 + 2) = 6 > 4$. -/
theorem not_thm21_upper_bound_cycleGraph_four :
    gammaEB (cycleGraph 4) 2 * (1 + (cycleGraph 4).minDegree) > Fintype.card (Fin 4) := by
  rw [gammaEB_cycleGraph_four_two, minDegree_cycleGraph_four, Fintype.card_fin]
  omega

end Theorem21Counterexamples

end Papers.arxiv_2502_04087
