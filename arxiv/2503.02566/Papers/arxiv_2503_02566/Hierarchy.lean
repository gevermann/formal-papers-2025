module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import Papers.arxiv_2503_02566.MA1Approx

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Hierarchy of Hub Covering Problem Variants (Lemmas 2 & 4 / `\label{lem4}`)

Formalizes the complete problem hierarchy (`main.tex`, lines 174,
356, 418–671, 800–907):

* **Lemma 2 (`\label{lem4}`, `main.tex:418–671`)**: `SA 2 ≤_p SA 1` and `MA 2 ≤_p MA 1`
  (`hcp2ToHCP1`, `lemma2_ma2_le_ma1`, `lemma2_sa2_le_sa1`, plus capacitated counterparts
  `lemma2_cap_ma2_le_cap_ma1`, `lemma2_cap_sa2_le_cap_sa1`), via the `{0, 1, 2}` metric with
  `α = 0.5` and `φ = 2.75`, including the 4-case path-length bounds (`P₁ = 2`, `P₂ = 2.5`,
  `P₃ ≥ 3`, `P₄ ≥ 3`) and the transferred `|B|²` and `|H|/(k+1)` polynomial-time approximation
  algorithms for MA 2 (`corollary_ma2_sq_approx`, `corollary_unweighted_ma2_brute_force_approx`).
* **Lemma 4 (`\label{lem6}`, `main.tex:800–907`)**: `SA/MA 3 ≤_p SA 2` and `SA/MA 3 ≤_p MA 2`
  (`sama3ToHCP2`, `lemma4_sama3_le_ma2`, `lemma4_sama3_le_sa2`, plus capacitated counterparts
  `lemma4_cap_sama3_le_cap_ma2`, `lemma4_cap_sama3_le_cap_sa2`), via complete hub-to-hub edges
  (`α = 0`) and tasks `{(b, b₀) | b ∈ B}`.
* **Full transitive hierarchy (`main.tex:174`)**: `MA 3 ≤_p MA 2 ≤_p MA 1` and
  `SA 3 ≤_p SA 2 ≤_p SA 1` (`hierarchy_sama3_le_ma1`, `hierarchy_sama3_le_sa1`, and capacitated
  chains `hierarchy_cap_sama3_le_cap_ma1`, `hierarchy_cap_sama3_le_cap_sa1`).
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Lemma 2: `SA 2 ≤_p SA 1` and `MA 2 ≤_p MA 1` -/

/-- Entry `(u, v)` of the `{0, 1, 2}` metric distance matrix constructed from `I : HCP2Instance`
(branches occupy indices `0 .. |B|-1`, hubs occupy `|B| .. |B|+|H|-1`). -/
@[expose] def hcp2DistEntry (I : HCP2Instance) (u v : ℕ) : ℕ :=
  if u = v then 0
  else if u < I.numBranches then
    if v < I.numBranches then 2
    else if I.bhAdjBool u (v - I.numBranches) then 1 else 2
  else
    if v < I.numBranches then
      if I.bhAdjBool v (u - I.numBranches) then 1 else 2
    else
      if I.hhAdjBool (u - I.numBranches) (v - I.numBranches) then 1 else 2

/-- Full `(|B|+|H|) × (|B|+|H|)` distance matrix induced by `I : HCP2Instance`. -/
@[expose] def hcp2DistMatrix (I : HCP2Instance) : List (List ℕ) :=
  let N := I.numBranches + I.hubCosts.length
  (List.range N).map fun u => (List.range N).map fun v => hcp2DistEntry I u v

/-- **Reduction from Variant 2 to Variant 1** (Lemma 2 / `\label{lem4}`, `main.tex:428–434`):
preserves branches, hubs, opening costs, and delivery tasks; equips existing edges with weight `1`,
non-edges with weight `2`, discount `α = 1/2`, and threshold `φ = 11/4 = 2.75`. -/
@[expose] def hcp2ToHCP1 (I : HCP2Instance) : HCP1Instance where
  numBranches := I.numBranches
  hubCosts := I.hubCosts
  tasks := I.tasks
  dist := hcp2DistMatrix I
  alphaNum := 1
  alphaDen := 2
  phiNum := 11
  phiDen := 4

private theorem hcp2DistEntry_self (I : HCP2Instance) (u : ℕ) : hcp2DistEntry I u u = 0 := by
  simp [hcp2DistEntry]

private theorem hcp2DistEntry_symm (I : HCP2Instance) (u v : ℕ) :
    hcp2DistEntry I u v = hcp2DistEntry I v u := by
  unfold hcp2DistEntry
  by_cases heq : u = v
  · subst heq; simp
  · have hne : v ≠ u := Ne.symm heq
    rw [ite_eq_right heq, ite_eq_right hne]
    by_cases hu : u < I.numBranches <;> by_cases hv : v < I.numBranches
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv, I.hhAdjBool_symm]

private theorem hcp2DistEntry_pos_of_ne (I : HCP2Instance) {u v : ℕ} (hne : u ≠ v) :
    1 ≤ hcp2DistEntry I u v := by
  unfold hcp2DistEntry
  rw [ite_eq_right hne]
  split_ifs <;> omega

private theorem hcp2DistEntry_le_two (I : HCP2Instance) (u v : ℕ) :
    hcp2DistEntry I u v ≤ 2 := by
  unfold hcp2DistEntry
  split_ifs <;> omega

private theorem hcp2DistEntry_triangle (I : HCP2Instance) (u v w : ℕ) :
    hcp2DistEntry I u w ≤ hcp2DistEntry I u v + hcp2DistEntry I v w := by
  by_cases huv : u = v
  · subst huv; simp [hcp2DistEntry_self]
  · by_cases hvw : v = w
    · subst hvw; simp [hcp2DistEntry_self]
    · have h1 := hcp2DistEntry_pos_of_ne I huv
      have h2 := hcp2DistEntry_pos_of_ne I hvw
      have h3 := hcp2DistEntry_le_two I u w
      omega

/-- Exact distance lookup in `hcp2ToHCP1 I`. -/
theorem hcp2ToHCP1_distAt (I : HCP2Instance) {u v : ℕ}
    (hu : u < I.numBranches + I.hubCosts.length) (hv : v < I.numBranches + I.hubCosts.length) :
    (hcp2ToHCP1 I).distAt u v = hcp2DistEntry I u v := by
  have h1 : u < (hcp2ToHCP1 I).dist.length := by simp [hcp2ToHCP1, hcp2DistMatrix, hu]
  have h2 : v < (hcp2ToHCP1 I).dist[u].length := by simp [hcp2ToHCP1, hcp2DistMatrix, hv]
  rw [HCP1Instance.distAt_of_lt _ h1 h2]
  simp [hcp2ToHCP1, hcp2DistMatrix]

/-- `hcp2ToHCP1 I` is always a strict metric (`main.tex:426`). -/
theorem hcp2ToHCP1_isMetric (I : HCP2Instance) : (hcp2ToHCP1 I).IsMetric := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hcp2ToHCP1, hcp2DistMatrix]
  · intro r hr
    simp only [hcp2ToHCP1, hcp2DistMatrix, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [hcp2ToHCP1]
  · intro u hu
    rw [hcp2ToHCP1_distAt I hu hu]
    exact hcp2DistEntry_self I u
  · intro u hu v hv
    rw [hcp2ToHCP1_distAt I hu hv, hcp2ToHCP1_distAt I hv hu]
    exact hcp2DistEntry_symm I u v
  · intro u hu v hv w hw
    rw [hcp2ToHCP1_distAt I hu hw, hcp2ToHCP1_distAt I hu hv, hcp2ToHCP1_distAt I hv hw]
    exact hcp2DistEntry_triangle I u v w
  · intro u hu v hv hzero
    rw [hcp2ToHCP1_distAt I hu hv] at hzero
    by_contra hne
    have := hcp2DistEntry_pos_of_ne I hne
    omega

/-- `hcp2ToHCP1 I` is well-formed whenever `I.TasksInRange`. -/
theorem hcp2ToHCP1_wellFormed {I : HCP2Instance} (hT : I.TasksInRange) :
    (hcp2ToHCP1 I).WellFormed :=
  ⟨by simp [hcp2ToHCP1], by simp [hcp2ToHCP1], by simp [hcp2ToHCP1],
    (hcp2ToHCP1_isMetric I).1, hT⟩

private theorem hcp2ToHCP1_bhDist (I : HCP2Instance) {b h : ℕ}
    (hb : b < I.numBranches) (hh : h < I.hubCosts.length) :
    (hcp2ToHCP1 I).bhDist b h = if I.bhAdjBool b h then 1 else 2 := by
  change (hcp2ToHCP1 I).distAt b (I.numBranches + h) = _
  rw [hcp2ToHCP1_distAt I (by omega) (by omega)]
  unfold hcp2DistEntry
  have hne : b ≠ I.numBranches + h := by omega
  have hge : ¬ I.numBranches + h < I.numBranches := by omega
  simp [hne, hb, hge]

private theorem hcp2ToHCP1_hbDist (I : HCP2Instance) {h' b' : ℕ}
    (hb' : b' < I.numBranches) (hh' : h' < I.hubCosts.length) :
    (hcp2ToHCP1 I).hbDist h' b' = if I.bhAdjBool b' h' then 1 else 2 := by
  change (hcp2ToHCP1 I).distAt (I.numBranches + h') b' = _
  rw [hcp2ToHCP1_distAt I (by omega) (by omega)]
  unfold hcp2DistEntry
  have hne : I.numBranches + h' ≠ b' := by omega
  have hge : ¬ I.numBranches + h' < I.numBranches := by omega
  simp [hne, hb', hge]

private theorem hcp2ToHCP1_hhDist (I : HCP2Instance) {h h' : ℕ}
    (hh : h < I.hubCosts.length) (hh' : h' < I.hubCosts.length) :
    (hcp2ToHCP1 I).hhDist h h' = if h = h' then 0 else if I.hhAdjBool h h' then 1 else 2 := by
  change (hcp2ToHCP1 I).distAt (I.numBranches + h) (I.numBranches + h') = _
  rw [hcp2ToHCP1_distAt I (by omega) (by omega)]
  unfold hcp2DistEntry
  have hge1 : ¬ I.numBranches + h < I.numBranches := by omega
  have hge2 : ¬ I.numBranches + h' < I.numBranches := by omega
  by_cases heq : h = h'
  · subst heq; simp
  · simp [heq, hge1, hge2]

/-- **Exact tour-validity equivalence for Lemma 2 (`\label{lem4}`, `main.tex:661–666`)**:
a tour `(b, h, h', b')` is valid in `hcp2ToHCP1 I` (length `≤ 2.75`) iff it is valid in `I`. -/
theorem hcp2ToHCP1_tourValidBool_eq (I : HCP2Instance) {b b' h h' : ℕ}
    (hb : b < I.numBranches) (hb' : b' < I.numBranches)
    (hh : h < I.hubCosts.length) (hh' : h' < I.hubCosts.length) :
    (hcp2ToHCP1 I).tourValidBool b h h' b' = I.tourValidBool b h h' b' := by
  rw [Bool.eq_iff_iff, HCP1Instance.tourValidBool_eq_true_iff,
    HCP2Instance.tourValidBool_eq_true_iff, HCP2Instance.hhTourValidBool_eq_or,
    hcp2ToHCP1_bhDist I hb hh, hcp2ToHCP1_hbDist I hb' hh', hcp2ToHCP1_hhDist I hh hh']
  simp only [hcp2ToHCP1]
  cases h1 : I.bhAdjBool b h <;> cases h2 : I.bhAdjBool b' h' <;>
    by_cases heq : h = h' <;> cases h3 : I.hhAdjBool h h' <;>
    simp [heq]

/-- Exact equivalence of MA 1 and MA 2 executable feasibility under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_isFeasibleMA1List_eq {I : HCP2Instance} (hT : I.TasksInRange) (Y : List ℕ) :
    (hcp2ToHCP1 I).isFeasibleMA1List Y = I.isFeasibleMA2List Y := by
  rw [Bool.eq_iff_iff, HCP1Instance.isFeasibleMA1List_eq_true_iff,
    HCP2Instance.isFeasibleMA2List_eq_true_iff]
  constructor
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun p hp => ?_⟩
    obtain ⟨h, hhY, h', hh'Y, hvt⟩ := hcov p hp
    rw [hcp2ToHCP1_tourValidBool_eq I (hT p hp).1 (hT p hp).2 (hlt h hhY) (hlt h' hh'Y)] at hvt
    exact ⟨h, hhY, h', hh'Y, hvt⟩
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun p hp => ?_⟩
    obtain ⟨h, hhY, h', hh'Y, hvt⟩ := hcov p hp
    refine ⟨h, hhY, h', hh'Y, ?_⟩
    rwa [hcp2ToHCP1_tourValidBool_eq I (hT p hp).1 (hT p hp).2 (hlt h hhY) (hlt h' hh'Y)]

/-- Exact equivalence of combinatorial MA 1 and MA 2 covers under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_isMA1Cover_iff {I : HCP2Instance} (hT : I.TasksInRange)
    (C : Finset (Fin I.hubCosts.length)) :
    (hcp2ToHCP1 I).IsMA1Cover C ↔ I.IsMA2Cover C := by
  constructor
  · intro h p hp
    obtain ⟨h1, hh1, h2, hh2, hvt⟩ := h p hp
    rw [hcp2ToHCP1_tourValidBool_eq I (hT p hp).1 (hT p hp).2 h1.isLt h2.isLt] at hvt
    exact ⟨h1, hh1, h2, hh2, hvt⟩
  · intro h p hp
    obtain ⟨h1, hh1, h2, hh2, hvt⟩ := h p hp
    refine ⟨h1, hh1, h2, hh2, ?_⟩
    rwa [hcp2ToHCP1_tourValidBool_eq I (hT p hp).1 (hT p hp).2 h1.isLt h2.isLt]

/-- Exact equivalence of SA 1 and SA 2 executable feasibility under `hcp2ToHCP1` (using the
Section 2 standing assumption `I.EveryBranchInTask`, `main.tex:232`). -/
theorem hcp2ToHCP1_isFeasibleSA1List_eq {I : HCP2Instance} (hT : I.TasksInRange)
    (hE : I.EveryBranchInTask) (sol : List ℕ × List ℕ) :
    (hcp2ToHCP1 I).isFeasibleSA1List sol = I.isFeasibleSA2List sol := by
  rw [Bool.eq_iff_iff, HCP1Instance.isFeasibleSA1List_eq_true_iff,
    HCP2Instance.isFeasibleSA2List_eq_true_iff]
  constructor
  · rintro ⟨hlt, hlen, hbr, htk⟩
    have hbh : ∀ b < I.numBranches, I.bhAdjBool b (sol.2.getD b 0) = true := by
      intro b hb
      obtain ⟨b', hmem | hmem⟩ := hE b hb
      · have hvt := htk (b, b') hmem
        have hb' : b' < I.numBranches := (hT (b, b') hmem).2
        rw [hcp2ToHCP1_tourValidBool_eq I hb hb' (hlt _ (hbr b hb)) (hlt _ (hbr b' hb'))] at hvt
        exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.1
      · have hvt := htk (b', b) hmem
        have hb' : b' < I.numBranches := (hT (b', b) hmem).1
        rw [hcp2ToHCP1_tourValidBool_eq I hb' hb (hlt _ (hbr b' hb')) (hlt _ (hbr b hb))] at hvt
        exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.2.1
    refine ⟨hlt, hlen, fun b hb => ⟨hbr b hb, hbh b hb⟩, fun p hp => ?_⟩
    have hvt := htk p hp
    have h1 := (hT p hp).1
    have h2 := (hT p hp).2
    rw [hcp2ToHCP1_tourValidBool_eq I h1 h2 (hlt _ (hbr p.1 h1)) (hlt _ (hbr p.2 h2))] at hvt
    exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.2.2
  · rintro ⟨hlt, hlen, hbr, htk⟩
    refine ⟨hlt, hlen, fun b hb => (hbr b hb).1, fun p hp => ?_⟩
    have h1 := (hT p hp).1
    have h2 := (hT p hp).2
    rw [hcp2ToHCP1_tourValidBool_eq I h1 h2 (hlt _ (hbr p.1 h1).1) (hlt _ (hbr p.2 h2).1),
      HCP2Instance.tourValidBool_eq_true_iff]
    exact ⟨(hbr p.1 h1).2, (hbr p.2 h2).2, htk p hp⟩

/-- Exact equivalence of combinatorial SA 1 and SA 2 solutions under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_isSA1Solution_iff {I : HCP2Instance} (hT : I.TasksInRange)
    (hE : I.EveryBranchInTask) (C : Finset (Fin I.hubCosts.length))
    (a : Fin I.numBranches → Fin I.hubCosts.length) :
    (hcp2ToHCP1 I).IsSA1Solution C a ↔ I.IsSA2Solution C a := by
  constructor
  · rintro ⟨haC, htk⟩
    have hbh : ∀ b : Fin I.numBranches, I.bhAdjBool b.1 (a b).1 = true := fun b => by
      obtain ⟨b', hmem | hmem⟩ := hE b.1 b.isLt
      · have hb' : b' < I.numBranches := (hT (b.1, b') hmem).2
        have hvt : (hcp2ToHCP1 I).tourValidBool b.1 (a b).1 (a ⟨b', hb'⟩).1 b' = true :=
          htk (b.1, b') hmem b.isLt hb'
        rw [hcp2ToHCP1_tourValidBool_eq I b.isLt hb' (a b).isLt (a ⟨b', hb'⟩).isLt] at hvt
        exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.1
      · have hb' : b' < I.numBranches := (hT (b', b.1) hmem).1
        have hvt : (hcp2ToHCP1 I).tourValidBool b' (a ⟨b', hb'⟩).1 (a b).1 b.1 = true :=
          htk (b', b.1) hmem hb' b.isLt
        rw [hcp2ToHCP1_tourValidBool_eq I hb' b.isLt (a ⟨b', hb'⟩).isLt (a b).isLt] at hvt
        exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.2.1
    refine ⟨fun b => ⟨haC b, hbh b⟩, fun p hp h1 h2 => ?_⟩
    have hvt : (hcp2ToHCP1 I).tourValidBool p.1 (a ⟨p.1, h1⟩).1 (a ⟨p.2, h2⟩).1 p.2 = true :=
      htk p hp h1 h2
    rw [hcp2ToHCP1_tourValidBool_eq I h1 h2 (a ⟨p.1, h1⟩).isLt (a ⟨p.2, h2⟩).isLt] at hvt
    exact (I.tourValidBool_eq_true_iff ..).1 hvt |>.2.2
  · rintro ⟨hbr, htk⟩
    refine ⟨fun b => (hbr b).1, fun p hp h1 h2 => ?_⟩
    change (hcp2ToHCP1 I).tourValidBool p.1 (a ⟨p.1, h1⟩).1 (a ⟨p.2, h2⟩).1 p.2 = true
    rw [hcp2ToHCP1_tourValidBool_eq I h1 h2 (a ⟨p.1, h1⟩).isLt (a ⟨p.2, h2⟩).isLt,
      HCP2Instance.tourValidBool_eq_true_iff]
    exact ⟨(hbr ⟨p.1, h1⟩).2, (hbr ⟨p.2, h2⟩).2, htk p hp h1 h2⟩

/-- Equality of MA 1 and MA 2 optima under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_optMA1_eq {I : HCP2Instance} (hT : I.TasksInRange) :
    (hcp2ToHCP1 I).optMA1 = I.optMA2 := by
  by_cases hF : I.MA2Feasible
  · have hF1 : (hcp2ToHCP1 I).MA1Feasible := by
      obtain ⟨C, hC⟩ := hF
      exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hcost⟩ := HCP2Instance.exists_optMA2 hF
      exact (HCP1Instance.optMA1_le ((hcp2ToHCP1_isMA1Cover_iff hT C).2 hC)).trans_eq hcost
    · obtain ⟨C, hC, hcost⟩ := HCP1Instance.exists_optMA1 hF1
      exact (HCP2Instance.optMA2_le ((hcp2ToHCP1_isMA1Cover_iff hT C).1 hC)).trans_eq hcost
  · have hF1 : ¬ (hcp2ToHCP1 I).MA1Feasible := fun ⟨C, hC⟩ =>
      hF ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).1 hC⟩
    rw [HCP1Instance.optMA1_eq_zero_of_not_feasible hF1,
      HCP2Instance.optMA2_eq_zero_of_not_feasible hF]

/-- Equality of capacitated MA 1 and MA 2 optima under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_capOptMA1_eq {I : HCP2Instance} (hT : I.TasksInRange) (p : ℕ) :
    (hcp2ToHCP1 I).capOptMA1 p = I.capOptMA2 p := by
  by_cases hF : I.CapMA2Feasible p
  · have hF1 : (hcp2ToHCP1 I).CapMA1Feasible p := by
      obtain ⟨C, hC, hc⟩ := hF
      exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC, hc⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hc, hcost⟩ := HCP2Instance.exists_capOptMA2 hF
      exact (HCP1Instance.capOptMA1_le ((hcp2ToHCP1_isMA1Cover_iff hT C).2 hC) hc).trans_eq hcost
    · obtain ⟨C, hC, hc, hcost⟩ := HCP1Instance.exists_capOptMA1 hF1
      exact (HCP2Instance.capOptMA2_le ((hcp2ToHCP1_isMA1Cover_iff hT C).1 hC) hc).trans_eq hcost
  · have hF1 : ¬ (hcp2ToHCP1 I).CapMA1Feasible p := fun ⟨C, hC, hc⟩ =>
      hF ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).1 hC, hc⟩
    rw [HCP1Instance.capOptMA1_eq_zero_of_not_feasible hF1,
      HCP2Instance.capOptMA2_eq_zero_of_not_feasible hF]

/-- Equality of SA 1 and SA 2 optima under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_optSA1_eq {I : HCP2Instance} (hT : I.TasksInRange) (hE : I.EveryBranchInTask) :
    (hcp2ToHCP1 I).optSA1 = I.optSA2 := by
  by_cases hF : I.SA2Feasible
  · have hF1 : (hcp2ToHCP1 I).SA1Feasible := by
      obtain ⟨C, a, h⟩ := hF
      exact ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 h⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, a, h, hcost⟩ := HCP2Instance.exists_optSA2 hF
      exact (HCP1Instance.optSA1_le ((hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 h)).trans_eq hcost
    · obtain ⟨C, a, h, hcost⟩ := HCP1Instance.exists_optSA1 hF1
      exact (HCP2Instance.optSA2_le ((hcp2ToHCP1_isSA1Solution_iff hT hE C a).1 h)).trans_eq hcost
  · have hF1 : ¬ (hcp2ToHCP1 I).SA1Feasible := fun ⟨C, a, h⟩ =>
      hF ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).1 h⟩
    rw [HCP1Instance.optSA1_eq_zero_of_not_feasible hF1,
      HCP2Instance.optSA2_eq_zero_of_not_feasible hF]

/-- Equality of capacitated SA 1 and SA 2 optima under `hcp2ToHCP1`. -/
theorem hcp2ToHCP1_capOptSA1_eq {I : HCP2Instance} (hT : I.TasksInRange)
    (hE : I.EveryBranchInTask) (p : ℕ) :
    (hcp2ToHCP1 I).capOptSA1 p = I.capOptSA2 p := by
  by_cases hF : I.CapSA2Feasible p
  · have hF1 : (hcp2ToHCP1 I).CapSA1Feasible p := by
      obtain ⟨C, a, h, hc⟩ := hF
      exact ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 h, hc⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, a, h, hc, hcost⟩ := HCP2Instance.exists_capOptSA2 hF
      exact (HCP1Instance.capOptSA1_le ((hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 h) hc).trans_eq
        hcost
    · obtain ⟨C, a, h, hc, hcost⟩ := HCP1Instance.exists_capOptSA1 hF1
      exact (HCP2Instance.capOptSA2_le ((hcp2ToHCP1_isSA1Solution_iff hT hE C a).1 h) hc).trans_eq
        hcost
  · have hF1 : ¬ (hcp2ToHCP1 I).CapSA1Feasible p := fun ⟨C, a, h, hc⟩ =>
      hF ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).1 h, hc⟩
    rw [HCP1Instance.capOptSA1_eq_zero_of_not_feasible hF1,
      HCP2Instance.capOptSA2_eq_zero_of_not_feasible hF]

/-- `hcp2ToHCP1` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_hcp2ToHCP1 :
    ComputableInPolyTime hcp2ToHCP1 encHCP2 encHCP1 := by
  unfold hcp2ToHCP1
  have hN : ComputableInPolyTime (fun I : HCP2Instance => I.numBranches + I.hubCosts.length)
      encHCP2 encUnary :=
    ComputableInPolyTime.unary_add' (encHCP2_numBranches_polyTime id')
      ((length_list encNat).comp (encHCP2_hubCosts_polyTime id'))
  have hdist : ComputableInPolyTime hcp2DistMatrix encHCP2 (encList (encList encNat)) := by
    unfold hcp2DistMatrix hcp2DistEntry
    refine mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    refine mapWithInput (ComputableInPolyTime.range.comp (hN.comp (fst _ _))) ?_
    have hI : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.1.1)
        (encPair (encPair encHCP2 encUnary) encUnary) encHCP2 :=
      (fst _ _).comp (fst _ _)
    have hnb : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.1.1.numBranches)
        (encPair (encPair encHCP2 encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (encHCP2_numBranches_polyTime hI)
    have hu : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.1.2)
        (encPair (encPair encHCP2 encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hv : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.2)
        (encPair (encPair encHCP2 encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    have hbh : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.1.1.bhEdges)
        (encPair (encPair encHCP2 encUnary) encUnary) (encList (encPair encNat encNat)) :=
      encHCP2_bhEdges_polyTime hI
    have hhh : ComputableInPolyTime (fun q : (HCP2Instance × ℕ) × ℕ => q.1.1.hhEdges)
        (encPair (encPair encHCP2 encUnary) encUnary) (encList (encPair encNat encNat)) :=
      encHCP2_hhEdges_polyTime hI
    have hu_sub := binary_sub' hu hnb
    have hv_sub := binary_sub' hv hnb
    have h_eq := decide_eq' hu hv
    have h_ul := binary_lt' hu hnb
    have h_vl := binary_lt' hv hnb
    have h_bh_uv := decide_mem hbh (hu.prod hv_sub)
    have h_bh_vu := decide_mem hbh (hv.prod hu_sub)
    have h_hh_uv := ComputableInPolyTime.bool_or'
      (decide_mem hhh (hu_sub.prod hv_sub)) (decide_mem hhh (hv_sub.prod hu_sub))
    have hite : ComputableInPolyTime
        (fun q : (HCP2Instance × ℕ) × ℕ =>
          if decide (q.1.2 = q.2) = true then (0 : ℕ)
          else if decide (q.1.2 < q.1.1.numBranches) = true then
            if decide (q.2 < q.1.1.numBranches) = true then 2
            else if decide ((q.1.2, q.2 - q.1.1.numBranches) ∈ q.1.1.bhEdges) = true then 1 else 2
          else if decide (q.2 < q.1.1.numBranches) = true then
            if decide ((q.2, q.1.2 - q.1.1.numBranches) ∈ q.1.1.bhEdges) = true then 1 else 2
          else if (decide ((q.1.2 - q.1.1.numBranches, q.2 - q.1.1.numBranches) ∈ q.1.1.hhEdges) ||
            decide ((q.2 - q.1.1.numBranches, q.1.2 - q.1.1.numBranches) ∈ q.1.1.hhEdges)) = true
            then 1 else 2)
        (encPair (encPair encHCP2 encUnary) encUnary) encNat :=
      h_eq.ite (const 0)
        (h_ul.ite
          (h_vl.ite (const 2) (h_bh_uv.ite (const 1) (const 2)))
          (h_vl.ite (h_bh_vu.ite (const 1) (const 2)) (h_hh_uv.ite (const 1) (const 2))))
    exact hite.of_enc_eq fun q => by
      have hbh1 : q.1.1.bhAdjBool q.1.2 (q.2 - q.1.1.numBranches) =
          decide ((q.1.2, q.2 - q.1.1.numBranches) ∈ q.1.1.bhEdges) :=
        Bool.eq_iff_iff.2 (by rw [HCP2Instance.bhAdjBool_eq_true_iff, decide_eq_true_eq])
      have hbh2 : q.1.1.bhAdjBool q.2 (q.1.2 - q.1.1.numBranches) =
          decide ((q.2, q.1.2 - q.1.1.numBranches) ∈ q.1.1.bhEdges) :=
        Bool.eq_iff_iff.2 (by rw [HCP2Instance.bhAdjBool_eq_true_iff, decide_eq_true_eq])
      have hhh1 : q.1.1.hhAdjBool (q.1.2 - q.1.1.numBranches) (q.2 - q.1.1.numBranches) =
          (decide ((q.1.2 - q.1.1.numBranches, q.2 - q.1.1.numBranches) ∈ q.1.1.hhEdges) ||
            decide ((q.2 - q.1.1.numBranches, q.1.2 - q.1.1.numBranches) ∈ q.1.1.hhEdges)) :=
        Bool.eq_iff_iff.2 (by
          rw [HCP2Instance.hhAdjBool_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq,
            decide_eq_true_eq])
      simp [hbh1, hbh2, hhh1]
  exact encHCP1_mk_polyTime
    (encHCP2_numBranches_polyTime id')
    (encHCP2_hubCosts_polyTime id')
    (encHCP2_tasks_polyTime id')
    hdist (const 1) (const 2) (const 11) (const 4)

/-- **Lemma 2 (`\label{lem4}`, MA part, `main.tex:418–420`)**: MA 2 reduces to MA 1 in polynomial
time preserving feasibility, cost, and approximation ratios identically (`MA 2 ≤_p MA 1`). -/
theorem lemma2_ma2_le_ma1 :
    ApproxPreservingReducible minMA2 minMA1 encHCP2 encHCP1
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨hcp2ToHCP1, fun _ Y => Y, computableInPolyTime_hcp2ToHCP1, snd _ _, ?_, ?_, ?_⟩
  · rintro I ⟨hT, ⟨C, hC⟩⟩
    exact ⟨hcp2ToHCP1_wellFormed hT, ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC⟩⟩
  · rintro I Y ⟨hT, _⟩ hY
    rw [minMA1_feasible, hcp2ToHCP1_isFeasibleMA1List_eq hT Y] at hY
    exact hY
  · rintro I ρ Y ⟨hT, _⟩ _ hcost
    simp only [minMA2_cost, minMA2_opt, minMA1_cost, minMA1_opt] at hcost ⊢
    rw [hcp2ToHCP1_optMA1_eq hT] at hcost
    exact hcost

/-- **Lemma 2 (`\label{lem4}`, SA part, `main.tex:418–420`)**: SA 2 reduces to SA 1 in polynomial
time preserving feasibility, cost, and approximation ratios identically (`SA 2 ≤_p SA 1`). -/
theorem lemma2_sa2_le_sa1 :
    ApproxPreservingReducible minSA2 minSA1 encHCP2 encHCP1
      encSASolution encSASolution (fun _ ρ => ρ) := by
  refine ⟨hcp2ToHCP1, fun _ sol => sol, computableInPolyTime_hcp2ToHCP1, snd _ _, ?_, ?_, ?_⟩
  · rintro I ⟨hT, hE, ⟨C, a, hsol⟩⟩
    exact ⟨hcp2ToHCP1_wellFormed hT, hE, ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 hsol⟩⟩
  · rintro I sol ⟨hT, hE, _⟩ hsol
    rw [minSA1_feasible, hcp2ToHCP1_isFeasibleSA1List_eq hT hE sol] at hsol
    exact hsol
  · rintro I ρ sol ⟨hT, hE, _⟩ _ hcost
    simp only [minSA2_cost, minSA2_opt, minSA1_cost, minSA1_opt] at hcost ⊢
    rw [hcp2ToHCP1_optSA1_eq hT hE] at hcost
    exact hcost

/-- Capacitated MA 2 reduces to capacitated MA 1 preserving hub budgets and costs identically. -/
theorem lemma2_cap_ma2_le_cap_ma1 :
    ApproxPreservingReducible minCapMA2 minCapMA1
      (encPair encHCP2 encNat) (encPair encHCP1 encNat)
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨fun q => (hcp2ToHCP1 q.1, q.2), fun _ Y => Y,
    (computableInPolyTime_hcp2ToHCP1.comp (fst _ _)).prod (snd _ _), snd _ _, ?_, ?_, ?_⟩
  · rintro ⟨I, p⟩ ⟨hT, ⟨C, hC, hc⟩⟩
    exact ⟨hcp2ToHCP1_wellFormed hT, ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC, hc⟩⟩
  · rintro ⟨I, p⟩ Y ⟨hT, _⟩ ⟨hY, hlen⟩
    exact ⟨by simpa [hcp2ToHCP1_isFeasibleMA1List_eq hT Y] using hY, hlen⟩
  · rintro ⟨I, p⟩ ρ Y ⟨hT, _⟩ _ hcost
    simp only [minCapMA2_cost, minCapMA2_opt, minCapMA1_cost, minCapMA1_opt] at hcost ⊢
    rw [hcp2ToHCP1_capOptMA1_eq hT p] at hcost
    exact hcost

/-- Capacitated SA 2 reduces to capacitated SA 1 preserving hub budgets and costs identically. -/
theorem lemma2_cap_sa2_le_cap_sa1 :
    ApproxPreservingReducible minCapSA2 minCapSA1
      (encPair encHCP2 encNat) (encPair encHCP1 encNat)
      encSASolution encSASolution (fun _ ρ => ρ) := by
  refine ⟨fun q => (hcp2ToHCP1 q.1, q.2), fun _ sol => sol,
    (computableInPolyTime_hcp2ToHCP1.comp (fst _ _)).prod (snd _ _), snd _ _, ?_, ?_, ?_⟩
  · rintro ⟨I, p⟩ ⟨hT, hE, ⟨C, a, hsol, hc⟩⟩
    exact ⟨hcp2ToHCP1_wellFormed hT, hE,
      ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hT hE C a).2 hsol, hc⟩⟩
  · rintro ⟨I, p⟩ sol ⟨hT, hE, _⟩ ⟨hsol, hlen⟩
    exact ⟨by simpa [hcp2ToHCP1_isFeasibleSA1List_eq hT hE sol] using hsol, hlen⟩
  · rintro ⟨I, p⟩ ρ sol ⟨hT, hE, _⟩ _ hcost
    simp only [minCapSA2_cost, minCapSA2_opt, minCapSA1_cost, minCapSA1_opt] at hcost ⊢
    rw [hcp2ToHCP1_capOptSA1_eq hT hE p] at hcost
    exact hcost

/-- **Corollary (Figure 1 / `main.tex:356`)**: MA 2 admits a polynomial-time `|B|²`-approximation
algorithm via Lemma 1 and Lemma 2. -/
@[expose] def ma2PairwiseApprox (I : HCP2Instance) : List ℕ :=
  ma1PairwiseApprox (hcp2ToHCP1 I)

/-- `ma2PairwiseApprox` runs in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ma2PairwiseApprox :
    ComputableInPolyTime ma2PairwiseApprox encHCP2 (encList encNat) :=
  computableInPolyTime_ma1PairwiseApprox.comp computableInPolyTime_hcp2ToHCP1

/-- `ma2PairwiseApprox` is a `|B|²`-approximation algorithm for MA 2 (`main.tex:162, 356`). -/
theorem corollary_ma2_sq_approx :
    minMA2.IsApprox (fun I => (I.numBranches : ℝ) ^ 2) ma2PairwiseApprox := by
  intro I ⟨hT, ⟨C, hC⟩⟩
  have h1 : minMA1.IsValid (hcp2ToHCP1 I) :=
    ⟨hcp2ToHCP1_wellFormed hT, ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC⟩⟩
  obtain ⟨hfeas, hcost⟩ := lemma1_ma1_sq_approx (hcp2ToHCP1 I) h1
  refine ⟨by
    rw [minMA1_feasible, hcp2ToHCP1_isFeasibleMA1List_eq hT] at hfeas
    exact hfeas, ?_⟩
  simp only [minMA2_cost, minMA2_opt, minMA1_cost, minMA1_opt, ma2PairwiseApprox] at hcost ⊢
  rw [hcp2ToHCP1_optMA1_eq hT] at hcost
  exact hcost

/-- Brute-force `max 1 (|H| / (k + 1))`-approximation algorithm for unweighted MA 2 via Lemma 2. -/
@[expose] def ma2BruteForceApprox (k : ℕ) (I : HCP2Instance) : List ℕ :=
  ma1BruteForceApprox k (hcp2ToHCP1 I)

/-- `ma2BruteForceApprox k` runs in polynomial time for every fixed constant `k`. -/
@[fun_prop] theorem computableInPolyTime_ma2BruteForceApprox (k : ℕ) :
    ComputableInPolyTime (ma2BruteForceApprox k) encHCP2 (encList encNat) :=
  (computableInPolyTime_ma1BruteForceApprox k).comp computableInPolyTime_hcp2ToHCP1

/-- `ma2BruteForceApprox k` achieves approximation ratio `max 1 (|H| / (k + 1))` on unweighted
MA 2. -/
theorem corollary_unweighted_ma2_brute_force_approx (k : ℕ) {I : HCP2Instance}
    (hValid : minMA2.IsValid I) (hu : IsUnweighted I.hubCosts) :
    minMA2.Feasible I (ma2BruteForceApprox k I) ∧
      minMA2.cost I (ma2BruteForceApprox k I) ≤
        max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * minMA2.opt I := by
  obtain ⟨hT, ⟨C, hC⟩⟩ := hValid
  have h1 : minUnweightedMA1.IsValid (hcp2ToHCP1 I) :=
    ⟨hcp2ToHCP1_wellFormed hT, hu, ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT C).2 hC⟩⟩
  obtain ⟨hfeas, hcost⟩ := lemma1_unweighted_ma1_brute_force_approx k (hcp2ToHCP1 I) h1
  refine ⟨by
    rw [minUnweightedMA1_feasible, hcp2ToHCP1_isFeasibleMA1List_eq hT] at hfeas
    exact hfeas, ?_⟩
  simp only [minMA2_cost, minMA2_opt, minUnweightedMA1_cost, minUnweightedMA1_opt,
    ma2BruteForceApprox] at hcost ⊢
  rw [hcp2ToHCP1_optMA1_eq hT] at hcost
  exact hcost

/-! ### Part 2: Lemma 4: `SA/MA 3 ≤_p SA 2` and `SA/MA 3 ≤_p MA 2` -/

/-- **Reduction from SA/MA 3 to SA 2 / MA 2** (Lemma 4 / `\label{lem6}`, `main.tex:808–813`):
keeps branches, hubs, branch-to-hub edges, and costs unchanged; fully connects all hubs (`α = 0`);
and sets delivery tasks `τ = {(b, 0) | b < |B|}` (empty when `|B| = 0`). -/
@[expose] def sama3ToHCP2 (I : SAMA3Instance) : HCP2Instance where
  numBranches := I.numBranches
  hubCosts := I.hubCosts
  bhEdges := I.bhEdges
  hhEdges := (List.range I.hubCosts.length).flatMap fun h =>
    (List.range I.hubCosts.length).map fun h' => (h, h')
  tasks := (List.range I.numBranches).map fun b => (b, 0)

/-- All tasks of `sama3ToHCP2 I` lie in `[0, |B|) × [0, |B|)`. -/
theorem sama3ToHCP2_tasksInRange (I : SAMA3Instance) : (sama3ToHCP2 I).TasksInRange := by
  intro p hp
  simp only [sama3ToHCP2, List.mem_map, List.mem_range] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  dsimp [sama3ToHCP2]
  exact ⟨hb, by omega⟩

/-- Every branch appears in a task of `sama3ToHCP2 I`. -/
theorem sama3ToHCP2_everyBranchInTask (I : SAMA3Instance) :
    (sama3ToHCP2 I).EveryBranchInTask := by
  intro b hb
  exact ⟨0, Or.inl (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)⟩

/-- All hub pairs are adjacent in `sama3ToHCP2 I`. -/
theorem sama3ToHCP2_hhTourValidBool (I : SAMA3Instance) {h h' : ℕ}
    (hh : h < I.hubCosts.length) (hh' : h' < I.hubCosts.length) :
    (sama3ToHCP2 I).hhTourValidBool h h' = true := by
  simp only [HCP2Instance.hhTourValidBool_eq_true_iff, sama3ToHCP2,
    List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl ⟨h, hh, h', hh', rfl⟩)

/-- Exact equivalence of MA 2 covers on `sama3ToHCP2 I` and SA/MA 3 covers on `I`. -/
theorem sama3ToHCP2_isMA2Cover_iff (I : SAMA3Instance) (C : Finset (Fin I.hubCosts.length)) :
    (sama3ToHCP2 I).IsMA2Cover C ↔ I.IsMA3Cover C := by
  constructor
  · intro h b
    have hmem : (b.1, 0) ∈ (sama3ToHCP2 I).tasks :=
      List.mem_map.2 ⟨b.1, List.mem_range.2 b.isLt, rfl⟩
    obtain ⟨h1, hh1, _, _, hvt⟩ := h (b.1, 0) hmem
    rw [HCP2Instance.tourValidBool_eq_true_iff, HCP2Instance.bhAdjBool_eq_true_iff] at hvt
    exact ⟨h1, hh1, hvt.1⟩
  · intro h p hp
    simp only [sama3ToHCP2, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    obtain ⟨h1, hh1, hbh1⟩ := h ⟨b, hb⟩
    obtain ⟨h0, hh0, hbh0⟩ := h ⟨0, by omega⟩
    refine ⟨h1, hh1, h0, hh0, ?_⟩
    rw [HCP2Instance.tourValidBool_eq_true_iff]
    exact ⟨(HCP2Instance.bhAdjBool_eq_true_iff ..).2 hbh1,
      (HCP2Instance.bhAdjBool_eq_true_iff ..).2 hbh0,
      sama3ToHCP2_hhTourValidBool I h1.isLt h0.isLt⟩

/-- Exact equivalence of SA 2 solutions on `sama3ToHCP2 I` and SA/MA 3 covers on `I`. -/
theorem sama3ToHCP2_isSA2Solution_iff (I : SAMA3Instance) (C : Finset (Fin I.hubCosts.length)) :
    (∃ a, (sama3ToHCP2 I).IsSA2Solution C a) ↔ I.IsMA3Cover C := by
  rw [← I.sa3_iff_ma3 C]
  constructor
  · rintro ⟨a, hbr, _⟩
    refine ⟨a, fun b => ?_⟩
    have := hbr b
    exact ⟨this.1, (HCP2Instance.bhAdjBool_eq_true_iff ..).1 this.2⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, fun b => ⟨(ha b).1, (HCP2Instance.bhAdjBool_eq_true_iff ..).2 (ha b).2⟩,
      fun p _ h1 h2 => sama3ToHCP2_hhTourValidBool I (a ⟨p.1, h1⟩).isLt (a ⟨p.2, h2⟩).isLt⟩

/-- Equality of MA 2 and SA/MA 3 optima under `sama3ToHCP2`. -/
theorem sama3ToHCP2_optMA2_eq (I : SAMA3Instance) : (sama3ToHCP2 I).optMA2 = I.optCost := by
  by_cases hF : I.Feasible
  · have hF2 : (sama3ToHCP2 I).MA2Feasible := by
      obtain ⟨C, hC⟩ := hF
      exact ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).2 hC⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
      exact (HCP2Instance.optMA2_le ((sama3ToHCP2_isMA2Cover_iff I C).2 hC)).trans_eq hcost
    · obtain ⟨C, hC, hcost⟩ := HCP2Instance.exists_optMA2 hF2
      exact (SAMA3Instance.optCost_le ((sama3ToHCP2_isMA2Cover_iff I C).1 hC)).trans_eq hcost
  · have hF2 : ¬ (sama3ToHCP2 I).MA2Feasible := fun ⟨C, hC⟩ =>
      hF ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).1 hC⟩
    rw [HCP2Instance.optMA2_eq_zero_of_not_feasible hF2,
      SAMA3Instance.optCost_eq_zero_of_not_feasible hF]

/-- Equality of capacitated MA 2 and SA/MA 3 optima under `sama3ToHCP2`. -/
theorem sama3ToHCP2_capOptMA2_eq (I : SAMA3Instance) (p : ℕ) :
    (sama3ToHCP2 I).capOptMA2 p = I.capOptCost p := by
  by_cases hF : I.CapFeasible p
  · have hF2 : (sama3ToHCP2 I).CapMA2Feasible p := by
      obtain ⟨C, hC, hc⟩ := hF
      exact ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).2 hC, hc⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hc, hcost⟩ := SAMA3Instance.exists_capOptCost hF
      exact (HCP2Instance.capOptMA2_le ((sama3ToHCP2_isMA2Cover_iff I C).2 hC) hc).trans_eq hcost
    · obtain ⟨C, hC, hc, hcost⟩ := HCP2Instance.exists_capOptMA2 hF2
      exact (SAMA3Instance.capOptCost_le ((sama3ToHCP2_isMA2Cover_iff I C).1 hC) hc).trans_eq hcost
  · have hF2 : ¬ (sama3ToHCP2 I).CapMA2Feasible p := fun ⟨C, hC, hc⟩ =>
      hF ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).1 hC, hc⟩
    rw [HCP2Instance.capOptMA2_eq_zero_of_not_feasible hF2,
      SAMA3Instance.capOptCost_eq_zero_of_not_feasible hF]

/-- Equality of SA 2 and SA/MA 3 optima under `sama3ToHCP2`. -/
theorem sama3ToHCP2_optSA2_eq (I : SAMA3Instance) : (sama3ToHCP2 I).optSA2 = I.optCost := by
  by_cases hF : I.Feasible
  · have hF2 : (sama3ToHCP2 I).SA2Feasible := by
      obtain ⟨C, hC⟩ := hF
      obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
      exact ⟨C, a, ha⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
      obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
      exact (HCP2Instance.optSA2_le ha).trans_eq hcost
    · obtain ⟨C, a, ha, hcost⟩ := HCP2Instance.exists_optSA2 hF2
      exact (SAMA3Instance.optCost_le ((sama3ToHCP2_isSA2Solution_iff I C).1 ⟨a, ha⟩)).trans_eq
        hcost
  · have hF2 : ¬ (sama3ToHCP2 I).SA2Feasible := fun ⟨C, a, ha⟩ =>
      hF ⟨C, (sama3ToHCP2_isSA2Solution_iff I C).1 ⟨a, ha⟩⟩
    rw [HCP2Instance.optSA2_eq_zero_of_not_feasible hF2,
      SAMA3Instance.optCost_eq_zero_of_not_feasible hF]

/-- Equality of capacitated SA 2 and SA/MA 3 optima under `sama3ToHCP2`. -/
theorem sama3ToHCP2_capOptSA2_eq (I : SAMA3Instance) (p : ℕ) :
    (sama3ToHCP2 I).capOptSA2 p = I.capOptCost p := by
  by_cases hF : I.CapFeasible p
  · have hF2 : (sama3ToHCP2 I).CapSA2Feasible p := by
      obtain ⟨C, hC, hc⟩ := hF
      obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
      exact ⟨C, a, ha, hc⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hc, hcost⟩ := SAMA3Instance.exists_capOptCost hF
      obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
      exact (HCP2Instance.capOptSA2_le ha hc).trans_eq hcost
    · obtain ⟨C, a, ha, hc, hcost⟩ := HCP2Instance.exists_capOptSA2 hF2
      have hC := (sama3ToHCP2_isSA2Solution_iff I C).1 ⟨a, ha⟩
      exact (SAMA3Instance.capOptCost_le hC hc).trans_eq hcost
  · have hF2 : ¬ (sama3ToHCP2 I).CapSA2Feasible p := fun ⟨C, a, ha, hc⟩ =>
      hF ⟨C, (sama3ToHCP2_isSA2Solution_iff I C).1 ⟨a, ha⟩, hc⟩
    rw [HCP2Instance.capOptSA2_eq_zero_of_not_feasible hF2,
      SAMA3Instance.capOptCost_eq_zero_of_not_feasible hF]

/-- `sama3ToHCP2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sama3ToHCP2 :
    ComputableInPolyTime sama3ToHCP2 encSAMA3 encHCP2 := by
  unfold sama3ToHCP2
  have hhrange : ComputableInPolyTime (fun I : SAMA3Instance => List.range I.hubCosts.length)
      encSAMA3 (encList encUnary) :=
    ComputableInPolyTime.range.comp ((length_list encNat).comp (encSAMA3_hubCosts_polyTime id'))
  have hhh : ComputableInPolyTime
      (fun I : SAMA3Instance => (List.range I.hubCosts.length).flatMap fun h =>
        (List.range I.hubCosts.length).map fun h' => (h, h'))
      encSAMA3 (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hhrange ?_
    refine mapWithInput (hhrange.comp (fst _ _)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (snd _ _))
  have htasks : ComputableInPolyTime
      (fun I : SAMA3Instance => (List.range I.numBranches).map fun b => (b, 0))
      encSAMA3 (encList (encPair encNat encNat)) := by
    refine mapWithInput (ComputableInPolyTime.range.comp (encSAMA3_numBranches_polyTime id')) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (snd _ _)).prod (const 0)
  exact encHCP2_mk_polyTime
    (encSAMA3_numBranches_polyTime id')
    (encSAMA3_hubCosts_polyTime id')
    (encSAMA3_bhEdges_polyTime id')
    hhh htasks

/-- Any feasible MA 2 open-hub list on `sama3ToHCP2 I` is feasible for `I`. -/
theorem isFeasibleSAMA3_of_ma2_sama3ToHCP2 {I : SAMA3Instance} {Y : List ℕ}
    (hY : (sama3ToHCP2 I).isFeasibleMA2List Y = true) : I.isFeasibleList Y = true := by
  obtain ⟨hlt, hcov⟩ := ((sama3ToHCP2 I).isFeasibleMA2List_eq_true_iff Y).1 hY
  refine (I.isFeasibleList_eq_true_iff Y).2 ⟨hlt, fun b => ?_⟩
  have hmem : (b.1, 0) ∈ (sama3ToHCP2 I).tasks :=
    List.mem_map.2 ⟨b.1, List.mem_range.2 b.isLt, rfl⟩
  obtain ⟨h, hhY, _, _, hvt⟩ := hcov (b.1, 0) hmem
  rw [HCP2Instance.tourValidBool_eq_true_iff, HCP2Instance.bhAdjBool_eq_true_iff] at hvt
  exact ⟨h, hhY, hvt.1⟩

private theorem isFeasibleSAMA3_of_sa2_sama3ToHCP2 {I : SAMA3Instance} {sol : List ℕ × List ℕ}
    (hsol : (sama3ToHCP2 I).isFeasibleSA2List sol = true) : I.isFeasibleList sol.1 = true := by
  obtain ⟨hlt, _, hbr, _⟩ := ((sama3ToHCP2 I).isFeasibleSA2List_eq_true_iff sol).1 hsol
  refine (I.isFeasibleList_eq_true_iff sol.1).2 ⟨hlt, fun b => ?_⟩
  obtain ⟨hmem, hbh⟩ := hbr b.1 b.isLt
  exact ⟨sol.2.getD b.1 0, hmem, (HCP2Instance.bhAdjBool_eq_true_iff ..).1 hbh⟩

/-- **Lemma 4 (`\label{lem6}`, MA part, `main.tex:800–802`)**: SA/MA 3 reduces to MA 2 in
polynomial time preserving feasibility, cost, and approximation ratios identically
(`MA 3 ≤_p MA 2`). -/
theorem lemma4_sama3_le_ma2 :
    ApproxPreservingReducible minSAMA3 minMA2 encSAMA3 encHCP2
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨sama3ToHCP2, fun _ Y => Y, computableInPolyTime_sama3ToHCP2, snd _ _, ?_, ?_, ?_⟩
  · rintro I ⟨C, hC⟩
    exact ⟨sama3ToHCP2_tasksInRange I, ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).2 hC⟩⟩
  · intro I Y _ hY
    exact isFeasibleSAMA3_of_ma2_sama3ToHCP2 hY
  · intro I ρ Y _ _ hcost
    simp only [minSAMA3_cost, minSAMA3_opt, minMA2_cost, minMA2_opt] at hcost ⊢
    rw [sama3ToHCP2_optMA2_eq I] at hcost
    exact hcost

/-- **Lemma 4 (`\label{lem6}`, SA part, `main.tex:800–802`)**: SA/MA 3 reduces to SA 2 in
polynomial time preserving feasibility, cost, and approximation ratios identically
(`SA 3 ≤_p SA 2`). -/
theorem lemma4_sama3_le_sa2 :
    ApproxPreservingReducible minSAMA3 minSA2 encSAMA3 encHCP2
      (encList encNat) encSASolution (fun _ ρ => ρ) := by
  refine ⟨sama3ToHCP2, fun _ sol => sol.1, computableInPolyTime_sama3ToHCP2,
    (fst _ _).comp (snd _ _), ?_, ?_, ?_⟩
  · rintro I ⟨C, hC⟩
    obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
    exact ⟨sama3ToHCP2_tasksInRange I, sama3ToHCP2_everyBranchInTask I, ⟨C, a, ha⟩⟩
  · intro I sol _ hsol
    exact isFeasibleSAMA3_of_sa2_sama3ToHCP2 hsol
  · intro I ρ sol _ _ hcost
    simp only [minSAMA3_cost, minSAMA3_opt, minSA2_cost, minSA2_opt] at hcost ⊢
    rw [sama3ToHCP2_optSA2_eq I] at hcost
    exact hcost

/-- Capacitated SA/MA 3 reduces to capacitated MA 2 preserving hub budgets and costs identically. -/
theorem lemma4_cap_sama3_le_cap_ma2 :
    ApproxPreservingReducible minCapSAMA3 minCapMA2
      (encPair encSAMA3 encNat) (encPair encHCP2 encNat)
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨fun q => (sama3ToHCP2 q.1, q.2), fun _ Y => Y,
    (computableInPolyTime_sama3ToHCP2.comp (fst _ _)).prod (snd _ _), snd _ _, ?_, ?_, ?_⟩
  · rintro ⟨I, p⟩ ⟨C, hC, hc⟩
    exact ⟨sama3ToHCP2_tasksInRange I, ⟨C, (sama3ToHCP2_isMA2Cover_iff I C).2 hC, hc⟩⟩
  · rintro ⟨I, p⟩ Y _ ⟨hY, hlen⟩
    exact ⟨isFeasibleSAMA3_of_ma2_sama3ToHCP2 hY, hlen⟩
  · rintro ⟨I, p⟩ ρ Y _ _ hcost
    simp only [minCapSAMA3_cost, minCapSAMA3_opt, minCapMA2_cost, minCapMA2_opt] at hcost ⊢
    rw [sama3ToHCP2_capOptMA2_eq I p] at hcost
    exact hcost

/-- Capacitated SA/MA 3 reduces to capacitated SA 2 preserving hub budgets and costs identically. -/
theorem lemma4_cap_sama3_le_cap_sa2 :
    ApproxPreservingReducible minCapSAMA3 minCapSA2
      (encPair encSAMA3 encNat) (encPair encHCP2 encNat)
      (encList encNat) encSASolution (fun _ ρ => ρ) := by
  refine ⟨fun q => (sama3ToHCP2 q.1, q.2), fun _ sol => sol.1,
    (computableInPolyTime_sama3ToHCP2.comp (fst _ _)).prod (snd _ _),
    (fst _ _).comp (snd _ _), ?_, ?_, ?_⟩
  · rintro ⟨I, p⟩ ⟨C, hC, hc⟩
    obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff I C).2 hC
    exact ⟨sama3ToHCP2_tasksInRange I, sama3ToHCP2_everyBranchInTask I, ⟨C, a, ha, hc⟩⟩
  · rintro ⟨I, p⟩ sol _ ⟨hsol, hlen⟩
    exact ⟨isFeasibleSAMA3_of_sa2_sama3ToHCP2 hsol, hlen⟩
  · rintro ⟨I, p⟩ ρ sol _ _ hcost
    simp only [minCapSAMA3_cost, minCapSAMA3_opt, minCapSA2_cost, minCapSA2_opt] at hcost ⊢
    rw [sama3ToHCP2_capOptSA2_eq I p] at hcost
    exact hcost

/-! ### Part 3: Full Transitive Hierarchy (`main.tex:174, 356`) -/

/-- Transitive MA hierarchy: `SA/MA 3 ≤_p MA 2 ≤_p MA 1`. -/
theorem hierarchy_sama3_le_ma1 :
    ApproxPreservingReducible minSAMA3 minMA1 encSAMA3 encHCP1
      (encList encNat) (encList encNat) (fun _ ρ => ρ) :=
  lemma4_sama3_le_ma2.trans lemma2_ma2_le_ma1

/-- Transitive SA hierarchy: `SA/MA 3 ≤_p SA 2 ≤_p SA 1`. -/
theorem hierarchy_sama3_le_sa1 :
    ApproxPreservingReducible minSAMA3 minSA1 encSAMA3 encHCP1
      (encList encNat) encSASolution (fun _ ρ => ρ) :=
  lemma4_sama3_le_sa2.trans lemma2_sa2_le_sa1

/-- Transitive capacitated MA hierarchy: `Cap SA/MA 3 ≤_p Cap MA 2 ≤_p Cap MA 1`. -/
theorem hierarchy_cap_sama3_le_cap_ma1 :
    ApproxPreservingReducible minCapSAMA3 minCapMA1
      (encPair encSAMA3 encNat) (encPair encHCP1 encNat)
      (encList encNat) (encList encNat) (fun _ ρ => ρ) :=
  lemma4_cap_sama3_le_cap_ma2.trans lemma2_cap_ma2_le_cap_ma1

/-- Transitive capacitated SA hierarchy: `Cap SA/MA 3 ≤_p Cap SA 2 ≤_p Cap SA 1`. -/
theorem hierarchy_cap_sama3_le_cap_sa1 :
    ApproxPreservingReducible minCapSAMA3 minCapSA1
      (encPair encSAMA3 encNat) (encPair encHCP1 encNat)
      (encList encNat) encSASolution (fun _ ρ => ρ) :=
  lemma4_cap_sama3_le_cap_sa2.trans lemma2_cap_sa2_le_cap_sa1

end Papers.arxiv_2503_02566
