module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Balanced Popularity in Multi-Product Billboard Advertisement", arXiv:2510.20600,
   https://arxiv.org/abs/2510.20600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.arxiv_2510_20600.HardnessEncoding
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# NP-Hardness and Constant-Factor Inapproximability of MPIM (Theorem 1)

This module proves Theorem 1 (`\label{NP-hard}`, `main.tex:150-152`) of Dildar Ali, Suman
Banerjee, and Yamuna Prasad, *Balanced Popularity in Multi-Product Billboard Advertisement*
(`arXiv:2510.20600`): the Multi-Product Influence Maximization Problem (MPIM) is `NP`-hard and
`NP`-hard to approximate within any constant factor (indeed within any positive factor unless
`P = NP`).

## Main results

* `Papers.arxiv_2510_20600.setCoverToMPIM_complete` and
  `Papers.arxiv_2510_20600.setCoverToMPIM_sound`: YES Set Cover instances map to MPIM instances
  with `optInfluence ≥ 4`, while NO instances map to `optInfluence = 0`.
* `Papers.arxiv_2510_20600.mpim_npHard`: `MPIMDecision` is `NP`-hard
  (Theorem 1, part 1).
* `Papers.arxiv_2510_20600.mpim_gap_npHard`: the maximization gap problem
  `PromiseProblem.gapMax (fun I => I.toMPIMInstance.optInfluence) (fun _ => 1) (fun _ => 0)` is
  `NP`-hard (Theorem 1, part 2).
* `Papers.arxiv_2510_20600.hasPositiveInfluenceBool_eq_true_iff`: exactness of the
  polynomial-time positive-influence decider.
* `Papers.arxiv_2510_20600.P_eq_NP_of_mpim_const_approx`: any polynomial-time `c`-approximation
  algorithm (`c > 0`) for MPIM implies `P = NP`.
-/

public section

namespace Papers.arxiv_2510_20600

open Cslib.Complexity Turing.MultiTapeTM

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem list_getD_eq_default {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private theorem sum_fin_two_of_eq {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ p : Fin n, f p = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_two f

/-! ### Correctness of Trivial YES and NO Boundary Instances -/

private theorem trivialYesMPIM_optInfluence_ge_four :
    4 ≤ trivialYesMPIM.toMPIMInstance.optInfluence := by
  let b0 : Fin trivialYesMPIM.numBillboards := ⟨0, by decide⟩
  let s0 : BillboardSlot (Fin trivialYesMPIM.numBillboards) := ⟨b0, 0, 1⟩
  let s1 : BillboardSlot (Fin trivialYesMPIM.numBillboards) := ⟨b0, 1, 1⟩
  let p0 : Fin trivialYesMPIM.budgets.length := ⟨0, by decide⟩
  let p1 : Fin trivialYesMPIM.budgets.length := ⟨1, by decide⟩
  let alloc : Fin trivialYesMPIM.budgets.length →
      Finset (BillboardSlot (Fin trivialYesMPIM.numBillboards)) :=
    fun p => if p = p0 then {s0} else {s1}
  have hs0 : s0 ∈ trivialYesMPIM.toBillboardDB.allSlots :=
    (trivialYesMPIM.toBillboardDB.mem_allSlots).2 ⟨b0, Finset.mem_univ _, 0, by decide, rfl⟩
  have hs1 : s1 ∈ trivialYesMPIM.toBillboardDB.allSlots :=
    (trivialYesMPIM.toBillboardDB.mem_allSlots).2 ⟨b0, Finset.mem_univ _, 1, by decide, rfl⟩
  have hprob : ∀ (s : BillboardSlot (Fin trivialYesMPIM.numBillboards))
      (u : Fin trivialYesMPIM.userTraces.length),
      influenceProb trivialYesMPIM.toBillboardDB trivialYesMPIM.toTrajectoryDB s u =
        if trivialYesMPIM.toTrajectoryDB.locInterval u s.startTime s.endTime =
            trivialYesMPIM.toBillboardDB.loc s.billboardId then 1 else 0 := fun s u =>
    influenceProb_eq_ite_one_zero trivialYesMPIM.toBillboardDB trivialYesMPIM.toTrajectoryDB
      (c := 1) one_pos (fun b _ => by
        have hb : b = b0 := Fin.ext (by
          have hlt := b.2
          simp only [trivialYesMPIM_numBillboards] at hlt
          dsimp only [b0]; omega)
        subst hb
        rw [FiniteMPIMInstance.toBillboardDB_size, trivialYesMPIM_billboardSizes]
        norm_num [b0])
      (Finset.mem_univ _) u
  let u0 : Fin trivialYesMPIM.userTraces.length := ⟨0, by decide⟩
  let u1 : Fin trivialYesMPIM.userTraces.length := ⟨1, by decide⟩
  let u2 : Fin trivialYesMPIM.userTraces.length := ⟨2, by decide⟩
  let u3 : Fin trivialYesMPIM.userTraces.length := ⟨3, by decide⟩
  have hp0 : trivialYesMPIM.toMPIMInstance.productInfluence p0 (alloc p0) = 2 := by
    have hrel0 : trivialYesMPIM.toTrajectoryDB.relevantUsers p0 = {u0, u1} := by
      ext u
      rw [TrajectoryDatabase.mem_relevantUsers]
      have hu : u = u0 ∨ u = u1 ∨ u = u2 ∨ u = u3 := by
        rcases u with ⟨val, hlt⟩
        have hlt4 : val < 4 := hlt
        interval_cases val <;> simp [u0, u1, u2, u3]
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq,
      FiniteMPIMInstance.toMPIMInstance_relevantUsers, hrel0]
    simp only [alloc, ↓reduceIte, userActivationProb_eq]
    rw [Finset.sum_pair (by decide : u0 ≠ u1), Finset.prod_singleton, Finset.prod_singleton]
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hs0, ↓reduceIte, hprob,
      FiniteMPIMInstance.toTrajectoryDB_locInterval, FiniteMPIMInstance.toBillboardDB_loc]
    simp [s0, b0, u0, u1]
    norm_num
  have hp1 : trivialYesMPIM.toMPIMInstance.productInfluence p1 (alloc p1) = 2 := by
    have hrel1 : trivialYesMPIM.toTrajectoryDB.relevantUsers p1 = {u2, u3} := by
      ext u
      rw [TrajectoryDatabase.mem_relevantUsers]
      have hu : u = u0 ∨ u = u1 ∨ u = u2 ∨ u = u3 := by
        rcases u with ⟨val, hlt⟩
        have hlt4 : val < 4 := hlt
        interval_cases val <;> simp [u0, u1, u2, u3]
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq,
      FiniteMPIMInstance.toMPIMInstance_relevantUsers, hrel1]
    have h10 : p1 ≠ p0 := by decide
    simp only [alloc, h10, ↓reduceIte, userActivationProb_eq]
    rw [Finset.sum_pair (by decide : u2 ≠ u3), Finset.prod_singleton, Finset.prod_singleton]
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hs1, ↓reduceIte, hprob,
      FiniteMPIMInstance.toTrajectoryDB_locInterval, FiniteMPIMInstance.toBillboardDB_loc]
    simp [s1, b0, u2, u3]
    norm_num
  have hpCases : ∀ p : Fin trivialYesMPIM.budgets.length, p = p0 ∨ p = p1 := by
    intro ⟨val, hlt⟩
    have hlt2 : val < 2 := hlt
    interval_cases val <;> simp [p0, p1]
  have hfeas : trivialYesMPIM.toMPIMInstance.IsFeasibleAllocation alloc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p _
      rcases hpCases p with rfl | rfl
      · intro s hs
        rw [FiniteMPIMInstance.toMPIMInstance_slots]
        simp only [alloc, ↓reduceIte, Finset.mem_singleton] at hs
        exact hs ▸ hs0
      · intro s hs
        rw [FiniteMPIMInstance.toMPIMInstance_slots]
        have h10 : p1 ≠ p0 := by decide
        simp only [alloc, h10, ↓reduceIte, Finset.mem_singleton] at hs
        exact hs ▸ hs1
    · intro p _
      rcases hpCases p with rfl | rfl
      · rw [FiniteMPIMInstance.toMPIMInstance_budget]
        simp only [alloc, ↓reduceIte, Finset.card_singleton]
        decide
      · rw [FiniteMPIMInstance.toMPIMInstance_budget]
        have h10 : p1 ≠ p0 := by decide
        simp only [alloc, h10, ↓reduceIte, Finset.card_singleton]
        decide
    · intro p _ q _ hpq
      rcases hpCases p with rfl | rfl <;> rcases hpCases q with rfl | rfl
      · exact absurd rfl hpq
      · simp only [alloc, ↓reduceIte, show p1 ≠ p0 by decide, Finset.disjoint_singleton]
        intro h; have := congrArg BillboardSlot.startTime h; simp [s0, s1] at this
      · simp only [alloc, ↓reduceIte, show p1 ≠ p0 by decide, Finset.disjoint_singleton]
        intro h; have := congrArg BillboardSlot.startTime h; simp [s0, s1] at this
      · exact absurd rfl hpq
    · intro p _ q _ hpq
      rw [FiniteMPIMInstance.toMPIMInstance_theta, trivialYesMPIM_theta]
      rcases hpCases p with rfl | rfl <;> rcases hpCases q with rfl | rfl
      · exact absurd rfl hpq
      · rw [hp0, hp1]; norm_num
      · rw [hp0, hp1]; norm_num
      · exact absurd rfl hpq
  have htot : trivialYesMPIM.toMPIMInstance.totalInfluence alloc = 4 := by
    rw [MPIMInstance.totalInfluence_eq, FiniteMPIMInstance.toMPIMInstance_products,
      sum_fin_two_of_eq (by decide : trivialYesMPIM.budgets.length = 2)]
    change trivialYesMPIM.toMPIMInstance.productInfluence p0 (alloc p0) +
      trivialYesMPIM.toMPIMInstance.productInfluence p1 (alloc p1) = 4
    rw [hp0, hp1]; norm_num
  exact htot.symm.le.trans (trivialYesMPIM.toMPIMInstance.totalInfluence_le_optInfluence hfeas)

private theorem trivialNoMPIM_optInfluence_eq_zero :
    trivialNoMPIM.toMPIMInstance.optInfluence = 0 := by
  apply le_antisymm _ trivialNoMPIM.toMPIMInstance.optInfluence_nonneg
  refine trivialNoMPIM.toMPIMInstance.optInfluence_le_of_forall fun alloc hfeas => ?_
  let b0 : Fin trivialNoMPIM.numBillboards := ⟨0, by decide⟩
  let s0 : BillboardSlot (Fin trivialNoMPIM.numBillboards) := ⟨b0, 0, 1⟩
  let p0 : Fin trivialNoMPIM.budgets.length := ⟨0, by decide⟩
  let p1 : Fin trivialNoMPIM.budgets.length := ⟨1, by decide⟩
  let u0 : Fin trivialNoMPIM.userTraces.length := ⟨0, by decide⟩
  let u1 : Fin trivialNoMPIM.userTraces.length := ⟨1, by decide⟩
  let u2 : Fin trivialNoMPIM.userTraces.length := ⟨2, by decide⟩
  let u3 : Fin trivialNoMPIM.userTraces.length := ⟨3, by decide⟩
  have hbEq : ∀ b : Fin trivialNoMPIM.numBillboards, b = b0 := fun b =>
    Fin.ext (by
      have hlt := b.2
      simp only [trivialNoMPIM_numBillboards] at hlt
      dsimp only [b0]; omega)
  have hprob : ∀ (s : BillboardSlot (Fin trivialNoMPIM.numBillboards))
      (u : Fin trivialNoMPIM.userTraces.length),
      influenceProb trivialNoMPIM.toBillboardDB trivialNoMPIM.toTrajectoryDB s u =
        if trivialNoMPIM.toTrajectoryDB.locInterval u s.startTime s.endTime =
            trivialNoMPIM.toBillboardDB.loc s.billboardId then 1 else 0 := fun s u =>
    influenceProb_eq_ite_one_zero trivialNoMPIM.toBillboardDB trivialNoMPIM.toTrajectoryDB
      (c := 1) one_pos (fun b _ => by
        have hb : b = b0 := hbEq b
        subst hb
        rw [FiniteMPIMInstance.toBillboardDB_size, trivialNoMPIM_billboardSizes]
        norm_num [b0])
      (Finset.mem_univ _) u
  have huCases : ∀ u : Fin trivialNoMPIM.userTraces.length,
      u = u0 ∨ u = u1 ∨ u = u2 ∨ u = u3 := by
    intro ⟨val, hlt⟩
    have hlt4 : val < 4 := hlt
    interval_cases val <;> simp [u0, u1, u2, u3]
  have hp0Mem : p0 ∈ trivialNoMPIM.toMPIMInstance.products := by
    rw [FiniteMPIMInstance.toMPIMInstance_products]; exact Finset.mem_univ _
  have hp1Mem : p1 ∈ trivialNoMPIM.toMPIMInstance.products := by
    rw [FiniteMPIMInstance.toMPIMInstance_products]; exact Finset.mem_univ _
  have hp0 : trivialNoMPIM.toMPIMInstance.productInfluence p0 (alloc p0) = 0 := by
    have hrel0 : trivialNoMPIM.toTrajectoryDB.relevantUsers p0 = {u0, u1} := by
      ext u
      rw [TrajectoryDatabase.mem_relevantUsers]
      rcases huCases u with rfl | rfl | rfl | rfl <;> decide
    have hzero : ∀ u ∈ trivialNoMPIM.toTrajectoryDB.relevantUsers p0,
        ∀ s ∈ alloc p0, trivialNoMPIM.toMPIMInstance.prob s u = 0 := by
      intro u hu s hs
      have hsAll : s ∈ trivialNoMPIM.toBillboardDB.allSlots := by
        simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using hfeas.subset_slots p0 hp0Mem hs
      obtain ⟨b, _, r, hr, rfl⟩ := (trivialNoMPIM.toBillboardDB.mem_allSlots).1 hsAll
      have hb : b = b0 := hbEq b
      have hr0 : r = 0 := by
        simp only [FiniteMPIMInstance.toBillboardDB_numTimeSteps, trivialNoMPIM_numTimeSteps] at hr
        omega
      subst hb hr0
      rw [hrel0] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [FiniteMPIMInstance.toMPIMInstance_prob]
      simp only [hsAll, ↓reduceIte, hprob, FiniteMPIMInstance.toTrajectoryDB_locInterval,
        FiniteMPIMInstance.toBillboardDB_loc]
      rcases hu with rfl | rfl <;> simp [b0, u0, u1]
    rw [MPIMInstance.productInfluence_eq, slotInfluence_eq,
      FiniteMPIMInstance.toMPIMInstance_relevantUsers]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [userActivationProb_eq]
    have hprod : ∏ s ∈ alloc p0, (1 - trivialNoMPIM.toMPIMInstance.prob s u) = 1 :=
      Finset.prod_eq_one fun s hs => by rw [hzero u hu s hs, sub_zero]
    rw [hprod, sub_self]
  have hp1_le : trivialNoMPIM.toMPIMInstance.productInfluence p1 (alloc p1) ≤ 1 := by
    have hbal := hfeas.balanced p1 hp1Mem p0 hp0Mem (by decide)
    rw [hp0, sub_zero, abs_of_nonneg (trivialNoMPIM.toMPIMInstance.productInfluence_nonneg p1 _),
      FiniteMPIMInstance.toMPIMInstance_theta, trivialNoMPIM_theta] at hbal
    simpa using hbal
  have hp1_eq : trivialNoMPIM.toMPIMInstance.productInfluence p1 (alloc p1) = 0 := by
    have hrel1 : trivialNoMPIM.toTrajectoryDB.relevantUsers p1 = {u2, u3} := by
      ext u
      rw [TrajectoryDatabase.mem_relevantUsers]
      rcases huCases u with rfl | rfl | rfl | rfl <;> decide
    by_cases hs0 : s0 ∈ alloc p1
    · have hs0All : s0 ∈ trivialNoMPIM.toBillboardDB.allSlots := by
        simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using
          hfeas.subset_slots p1 hp1Mem hs0
      have h2 : userActivationProb trivialNoMPIM.toMPIMInstance.prob u2 (alloc p1) = 1 := by
        rw [userActivationProb_eq]
        have hprod : ∏ s ∈ alloc p1, (1 - trivialNoMPIM.toMPIMInstance.prob s u2) = 0 := by
          refine Finset.prod_eq_zero hs0 ?_
          rw [FiniteMPIMInstance.toMPIMInstance_prob]
          simp only [hs0All, ↓reduceIte, hprob, FiniteMPIMInstance.toTrajectoryDB_locInterval,
            FiniteMPIMInstance.toBillboardDB_loc]
          simp [s0, b0, u2]
        rw [hprod, sub_zero]
      have h3 : userActivationProb trivialNoMPIM.toMPIMInstance.prob u3 (alloc p1) = 1 := by
        rw [userActivationProb_eq]
        have hprod : ∏ s ∈ alloc p1, (1 - trivialNoMPIM.toMPIMInstance.prob s u3) = 0 := by
          refine Finset.prod_eq_zero hs0 ?_
          rw [FiniteMPIMInstance.toMPIMInstance_prob]
          simp only [hs0All, ↓reduceIte, hprob, FiniteMPIMInstance.toTrajectoryDB_locInterval,
            FiniteMPIMInstance.toBillboardDB_loc]
          simp [s0, b0, u3]
        rw [hprod, sub_zero]
      have hsum : trivialNoMPIM.toMPIMInstance.productInfluence p1 (alloc p1) = 2 := by
        rw [MPIMInstance.productInfluence_eq, slotInfluence_eq,
          FiniteMPIMInstance.toMPIMInstance_relevantUsers, hrel1,
          Finset.sum_pair (by decide : u2 ≠ u3), h2, h3]
        norm_num
      linarith
    · have hempty : alloc p1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hsAll : s ∈ trivialNoMPIM.toBillboardDB.allSlots := by
          simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using
            hfeas.subset_slots p1 hp1Mem hs
        obtain ⟨b, _, r, hr, rfl⟩ := (trivialNoMPIM.toBillboardDB.mem_allSlots).1 hsAll
        have hb : b = b0 := hbEq b
        have hr0 : r = 0 := by
          simp only [FiniteMPIMInstance.toBillboardDB_numTimeSteps,
            trivialNoMPIM_numTimeSteps] at hr
          omega
        have hseq : (⟨b, trivialNoMPIM.toBillboardDB.tStart + r * trivialNoMPIM.toBillboardDB.delta,
            trivialNoMPIM.toBillboardDB.delta⟩ :
            BillboardSlot (Fin trivialNoMPIM.numBillboards)) = s0 := by
          ext
          · exact congrArg Fin.val hb
          · simp [hr0, s0]
          · rfl
        exact hs0 (hseq ▸ hs)
      rw [hempty, trivialNoMPIM.toMPIMInstance.productInfluence_empty]
  rw [MPIMInstance.totalInfluence_eq, FiniteMPIMInstance.toMPIMInstance_products,
    sum_fin_two_of_eq (by decide : trivialNoMPIM.budgets.length = 2)]
  change trivialNoMPIM.toMPIMInstance.productInfluence p0 (alloc p0) +
    trivialNoMPIM.toMPIMInstance.productInfluence p1 (alloc p1) ≤ 0
  rw [hp0, hp1_eq]
  norm_num

/-! ### Analysis of `setCoverGadgetMPIM` -/

section GadgetAnalysis

private def gadgetP0 (S : SetSystem) (k : ℕ) (U : List ℕ) :
    Fin (setCoverGadgetMPIM S k U).budgets.length := ⟨0, by simp⟩

private def gadgetP1 (S : SetSystem) (k : ℕ) (U : List ℕ) :
    Fin (setCoverGadgetMPIM S k U).budgets.length := ⟨1, by simp⟩

private theorem gadget_prod_cases (S : SetSystem) (k : ℕ) (U : List ℕ)
    (p : Fin (setCoverGadgetMPIM S k U).budgets.length) :
    p = gadgetP0 S k U ∨ p = gadgetP1 S k U := by
  rcases p with ⟨val, hlt⟩
  have hlt2 : val < 2 := by simpa using hlt
  interval_cases val
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem gadget_prob_eq (S : SetSystem) (k : ℕ) (U : List ℕ)
    (s : BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards))
    (u : Fin (setCoverGadgetMPIM S k U).userTraces.length) :
    let G := setCoverGadgetMPIM S k U
    influenceProb G.toBillboardDB G.toTrajectoryDB s u =
      if G.toTrajectoryDB.locInterval u s.startTime s.endTime = some 0 then 1 else 0 := by
  intro G
  have hconst : ∀ b ∈ G.toBillboardDB.billboards, G.toBillboardDB.size b = 1 := by
    intro b _
    have hb0 : b.1 = 0 := by
      have hlt : b.1 < 1 := b.2
      omega
    simp [G, hb0]
  have hloc : G.toBillboardDB.loc s.billboardId = some 0 := by
    have hb0 : s.billboardId.1 = 0 := by
      have hlt : s.billboardId.1 < 1 := s.billboardId.2
      omega
    simp [G, hb0]
  rw [influenceProb_eq_ite_one_zero G.toBillboardDB G.toTrajectoryDB one_pos hconst
    (Finset.mem_univ _) u, hloc]

private theorem gadget_traces_length (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).userTraces.length = 4 * U.length := by
  rw [setCoverGadgetMPIM_userTraces]
  simp
  omega

private theorem gadget_userTraces_get (S : SetSystem) (k : ℕ) (U : List ℕ) (idx : ℕ)
    (hidx : idx < (setCoverGadgetMPIM S k U).userTraces.length) :
    let G := setCoverGadgetMPIM S k U
    (idx < U.length →
      G.userTraces.getD idx [] =
        (S.sets.map fun A => if U[idx]! ∈ A then 0 else 1) ++ [1]) ∧
    (U.length ≤ idx → idx < 2 * U.length →
      G.userTraces.getD idx [] =
        (S.sets.map fun A => if U[idx - U.length]! ∈ A then 0 else 1) ++ [1]) ∧
    (2 * U.length ≤ idx →
      G.userTraces.getD idx [] = List.replicate S.sets.length 1 ++ [0]) := by
  intro G
  set t0 : List (List ℕ) := U.map fun u => (S.sets.map fun A => if u ∈ A then 0 else 1) ++ [1]
  set tr1 : List ℕ := List.replicate S.sets.length 1 ++ [0]
  set t1 : List (List ℕ) := List.replicate U.length tr1
  have ht0len : t0.length = U.length := List.length_map _
  have ht1len : t1.length = U.length := List.length_replicate
  have hG : G.userTraces = (t0 ++ t0) ++ (t1 ++ t1) := rfl
  have hidx' : idx < ((t0 ++ t0) ++ (t1 ++ t1)).length := by simpa only [← hG] using hidx
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    rw [List.getD_eq_getElem?_getD, hG, List.getElem?_eq_getElem hidx']
    dsimp only [Option.getD]
    rw [List.getElem_append_left (by simp [ht0len]; omega),
      List.getElem_append_left (by omega)]
    simp only [t0, List.getElem_map, getElem!_pos U idx h1]
  · intro h1 h2
    rw [List.getD_eq_getElem?_getD, hG, List.getElem?_eq_getElem hidx']
    dsimp only [Option.getD]
    rw [List.getElem_append_left (by simp [ht0len]; omega),
      List.getElem_append_right (by omega)]
    have hlt : idx - U.length < U.length := by omega
    simp only [t0, ht0len, List.getElem_map, getElem!_pos U (idx - U.length) hlt]
  · intro h1
    rw [List.getD_eq_getElem?_getD, hG, List.getElem?_eq_getElem hidx']
    dsimp only [Option.getD]
    rw [List.getElem_append_right (by simp [ht0len]; omega)]
    have hlt2 : idx - (t0 ++ t0).length < (t1 ++ t1).length := by
      simp only [List.length_append, ht0len, ht1len] at hidx' ⊢
      omega
    by_cases hmid : idx - (t0 ++ t0).length < t1.length
    · rw [List.getElem_append_left hmid]
      simp [t1, tr1]
    · rw [List.getElem_append_right (by omega)]
      simp [t1, tr1]

private theorem gadget_userProducts_get (S : SetSystem) (k : ℕ) (U : List ℕ) (idx : ℕ)
    (hidx : idx < (setCoverGadgetMPIM S k U).userTraces.length) :
    let G := setCoverGadgetMPIM S k U
    (idx < 2 * U.length → G.userProducts.getD idx [] = [0]) ∧
    (2 * U.length ≤ idx → G.userProducts.getD idx [] = [1]) := by
  intro G
  have hlen : (setCoverGadgetMPIM S k U).userTraces.length = 4 * U.length :=
    gadget_traces_length S k U
  have hplen : G.userProducts.length = 4 * U.length := by
    simp [G]; omega
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [list_getD_eq_getElem _ _ (by omega)]
    simp only [G, setCoverGadgetMPIM_userProducts]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [list_getD_eq_getElem _ _ (by omega)]
    simp only [G, setCoverGadgetMPIM_userProducts]
    rw [List.getElem_append_right (by simp; omega)]
    simp

private theorem gadget_slot_mem_allSlots_iff (S : SetSystem) (k : ℕ) (U : List ℕ)
    (s : BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards)) :
    s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots ↔
      s.startTime < S.sets.length + 1 ∧ s.duration = 1 := by
  rw [(setCoverGadgetMPIM S k U).toBillboardDB.mem_allSlots]
  constructor
  · rintro ⟨b, _, r, hr, rfl⟩
    refine ⟨?_, rfl⟩
    rw [FiniteMPIMInstance.toBillboardDB_numTimeSteps, setCoverGadgetMPIM_numTimeSteps] at hr
    simpa only [FiniteMPIMInstance.toBillboardDB_tStart, FiniteMPIMInstance.toBillboardDB_delta,
      zero_add, mul_one] using hr
  · rintro ⟨ht, hd⟩
    refine ⟨s.billboardId, Finset.mem_univ _, s.startTime, ?_, ?_⟩
    · rw [FiniteMPIMInstance.toBillboardDB_numTimeSteps, setCoverGadgetMPIM_numTimeSteps]
      exact ht
    · cases s
      simp only [FiniteMPIMInstance.toBillboardDB_tStart, FiniteMPIMInstance.toBillboardDB_delta,
        zero_add, mul_one] at hd ⊢
      subst hd; rfl

private theorem gadget_productInfluence_zero (S : SetSystem) (k : ℕ) (U : List ℕ)
    (S0 : Finset (BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards)))
    (hS0 : S0 ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots) :
    (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence (gadgetP0 S k U) S0 =
      2 * (((Finset.range U.length).filter fun r =>
        ∃ s ∈ S0, ∃ hlt : s.startTime < S.sets.length,
          U[r]! ∈ S.sets[s.startTime]'hlt).card : ℝ) := by
  have hS0' : S0 ⊆ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := by
    simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using hS0
  have hzo : ∀ s ∈ S0, ∀ u ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers
      (gadgetP0 S k U),
      (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 0 ∨
      (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1 := by
    intro s hs u _
    have hsAll : s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := hS0' hs
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte]
    have hp := gadget_prob_eq S k U s u
    dsimp only at hp
    rw [hp]
    split_ifs <;> simp
  rw [MPIMInstance.productInfluence_eq, slotInfluence_eq_card_covered_of_zero_one hzo]
  have hprob1 : ∀ (u : Fin (setCoverGadgetMPIM S k U).userTraces.length), u.1 < 2 * U.length →
      ((∃ s ∈ S0, (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1) ↔
        ∃ s ∈ S0, ∃ hlt : s.startTime < S.sets.length,
          (if u.1 < U.length then U[u.1]! else U[u.1 - U.length]!) ∈ S.sets[s.startTime]'hlt) := by
    intro u hu
    constructor
    · rintro ⟨s, hs, h1⟩
      have hsAll : s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := hS0' hs
      have hst : s.startTime < S.sets.length + 1 :=
        ((gadget_slot_mem_allSlots_iff S k U s).1 hsAll).1
      simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte]
        at h1
      have hp := gadget_prob_eq S k U s u
      dsimp only at hp
      rw [hp] at h1
      have hloc : (setCoverGadgetMPIM S k U).toTrajectoryDB.locInterval u s.startTime s.endTime =
          some 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte, zero_ne_one] at h1
      simp only [FiniteMPIMInstance.toTrajectoryDB_locInterval] at hloc
      have htr := gadget_userTraces_get S k U u.1 u.2
      by_cases hltU : u.1 < U.length
      · have htr0 := htr.1 hltU
        rw [htr0] at hloc
        by_cases hltS : s.startTime < S.sets.length
        · refine ⟨s, hs, hltS, ?_⟩
          rw [List.getElem?_append_left (by simp [hltS]), List.getElem?_map,
            List.getElem?_eq_getElem hltS] at hloc
          simp only [Option.map_some, Option.some.injEq] at hloc
          simp only [hltU, ↓reduceIte]
          by_contra hnot
          simp only [hnot, ↓reduceIte, one_ne_zero] at hloc
        · have heq : s.startTime = S.sets.length := by omega
          rw [heq, List.getElem?_append_right (by simp)] at hloc
          simp at hloc
      · have htr0 := htr.2.1 (by omega) hu
        rw [htr0] at hloc
        by_cases hltS : s.startTime < S.sets.length
        · refine ⟨s, hs, hltS, ?_⟩
          rw [List.getElem?_append_left (by simp [hltS]), List.getElem?_map,
            List.getElem?_eq_getElem hltS] at hloc
          simp only [Option.map_some, Option.some.injEq] at hloc
          simp only [hltU, ↓reduceIte]
          by_contra hnot
          simp only [hnot, ↓reduceIte, one_ne_zero] at hloc
        · have heq : s.startTime = S.sets.length := by omega
          rw [heq, List.getElem?_append_right (by simp)] at hloc
          simp at hloc
    · rintro ⟨s, hs, hltS, hmem⟩
      have hsAll : s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := hS0' hs
      refine ⟨s, hs, ?_⟩
      simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte]
      have hp := gadget_prob_eq S k U s u
      dsimp only at hp
      rw [hp]
      suffices hloc :
          (setCoverGadgetMPIM S k U).toTrajectoryDB.locInterval u s.startTime s.endTime = some 0 by
        simp only [hloc, ↓reduceIte]
      simp only [FiniteMPIMInstance.toTrajectoryDB_locInterval]
      have htr := gadget_userTraces_get S k U u.1 u.2
      by_cases hltU : u.1 < U.length
      · rw [htr.1 hltU, List.getElem?_append_left (by simp [hltS]), List.getElem?_map,
          List.getElem?_eq_getElem hltS]
        simp only [hltU, ↓reduceIte] at hmem
        simp only [Option.map_some, hmem, ↓reduceIte]
      · rw [htr.2.1 (by omega) hu, List.getElem?_append_left (by simp [hltS]), List.getElem?_map,
          List.getElem?_eq_getElem hltS]
        simp only [hltU, ↓reduceIte] at hmem
        simp only [Option.map_some, hmem, ↓reduceIte]
  have hrel0 : ∀ u : Fin (setCoverGadgetMPIM S k U).userTraces.length,
      u ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers (gadgetP0 S k U) ↔
        u.1 < 2 * U.length := by
    intro u
    rw [FiniteMPIMInstance.toMPIMInstance_relevantUsers, TrajectoryDatabase.mem_relevantUsers]
    simp only [FiniteMPIMInstance.toTrajectoryDB_users,
      FiniteMPIMInstance.toTrajectoryDB_relevantProducts, Finset.mem_univ, true_and,
      Finset.mem_filter, gadgetP0]
    have hp := gadget_userProducts_get S k U u.1 u.2
    by_cases hlt : u.1 < 2 * U.length
    · rw [hp.1 hlt]; simp [hlt]
    · rw [hp.2 (by omega)]; simp [hlt]
  set P : ℕ → Prop := fun r =>
    ∃ s ∈ S0, ∃ hlt : s.startTime < S.sets.length, U[r]! ∈ S.sets[s.startTime]'hlt
  classical
  let A := ((setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers (gadgetP0 S k U)).filter
    fun u => ∃ s ∈ S0, (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1
  let B1 := A.filter fun u => u.1 < U.length
  let B2 := A.filter fun u => ¬ u.1 < U.length
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  have hunion : B1 ∪ B2 = A := Finset.filter_union_filter_not_eq _ A
  have hlen4 : (setCoverGadgetMPIM S k U).userTraces.length = 4 * U.length :=
    gadget_traces_length S k U
  have hB1 : B1.card = ((Finset.range U.length).filter P).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      simp only [B1, A, Finset.mem_filter, hrel0] at hu
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hu.2, ?_⟩
      have h := (hprob1 u hu.1.1).1 hu.1.2
      simpa [P, hu.2] using h
    · intro u₁ _ u₂ _ h; exact Fin.ext h
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      let u : Fin (setCoverGadgetMPIM S k U).userTraces.length := ⟨r, by omega⟩
      have hu1 : u.1 = r := rfl
      refine ⟨u, ?_, hu1⟩
      simp only [B1, A, Finset.mem_filter, hrel0, hu1]
      refine ⟨⟨by omega, (hprob1 u (by omega)).2 ?_⟩, hr.1⟩
      simpa only [P, hu1, hr.1, ↓reduceIte] using hr.2
  have hB2 : B2.card = ((Finset.range U.length).filter P).card := by
    refine Finset.card_bij (fun u _ => u.1 - U.length) ?_ ?_ ?_
    · intro u hu
      simp only [B2, A, Finset.mem_filter, hrel0] at hu
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h := (hprob1 u hu.1.1).1 hu.1.2
      simpa [P, hu.2] using h
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [B2, Finset.mem_filter] at hu₁ hu₂
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      let u : Fin (setCoverGadgetMPIM S k U).userTraces.length := ⟨r + U.length, by omega⟩
      have hu1 : u.1 = r + U.length := rfl
      refine ⟨u, ?_, by omega⟩
      simp only [B2, A, Finset.mem_filter, hrel0, hu1]
      have hnot : ¬ r + U.length < U.length := by omega
      refine ⟨⟨by omega, (hprob1 u (by omega)).2 ?_⟩, hnot⟩
      simpa only [P, hu1, hnot, ↓reduceIte, Nat.add_sub_cancel] using hr.2
  have hAcard : A.card = 2 * ((Finset.range U.length).filter P).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hB1, hB2, two_mul]
  change (A.card : ℝ) = _
  rw [hAcard]
  push_cast
  rfl

private theorem gadget_productInfluence_one (S : SetSystem) (k : ℕ) (U : List ℕ)
    (S1 : Finset (BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards)))
    (hS1 : S1 ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots) :
    let sStar : BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards) :=
      ⟨⟨0, (setCoverGadgetMPIM S k U).numBillboards_pos⟩, S.sets.length, 1⟩
    (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence (gadgetP1 S k U) S1 =
      if sStar ∈ S1 then 2 * (U.length : ℝ) else 0 := by
  intro sStar
  have hS1' : S1 ⊆ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := by
    simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using hS1
  have hzo : ∀ s ∈ S1, ∀ u ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers
      (gadgetP1 S k U),
      (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 0 ∨
      (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1 := by
    intro s hs u _
    have hsAll : s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := hS1' hs
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte]
    have hp := gadget_prob_eq S k U s u
    dsimp only at hp
    rw [hp]
    split_ifs <;> simp
  rw [MPIMInstance.productInfluence_eq, slotInfluence_eq_card_covered_of_zero_one hzo]
  have hrel1 : ∀ u : Fin (setCoverGadgetMPIM S k U).userTraces.length,
      u ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers (gadgetP1 S k U) ↔
        2 * U.length ≤ u.1 := by
    intro u
    rw [FiniteMPIMInstance.toMPIMInstance_relevantUsers, TrajectoryDatabase.mem_relevantUsers]
    simp only [FiniteMPIMInstance.toTrajectoryDB_users,
      FiniteMPIMInstance.toTrajectoryDB_relevantProducts, Finset.mem_univ, true_and,
      Finset.mem_filter, gadgetP1]
    have hp := gadget_userProducts_get S k U u.1 u.2
    by_cases hlt : u.1 < 2 * U.length
    · have hge : ¬ 2 * U.length ≤ u.1 := by omega
      rw [hp.1 hlt]; simp [hge]
    · have hge : 2 * U.length ≤ u.1 := by omega
      rw [hp.2 hge]; simp [hge]
  have hprob1 : ∀ (u : Fin (setCoverGadgetMPIM S k U).userTraces.length), 2 * U.length ≤ u.1 →
      ∀ s ∈ S1, (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1 ↔ s = sStar := by
    intro u hu s hs
    have hsAll : s ∈ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := hS1' hs
    obtain ⟨hst, hdur⟩ := (gadget_slot_mem_allSlots_iff S k U s).1 hsAll
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte]
    have hp := gadget_prob_eq S k U s u
    dsimp only at hp
    rw [hp]
    have htr := (gadget_userTraces_get S k U u.1 u.2).2.2 hu
    constructor
    · intro h1
      have hloc : (setCoverGadgetMPIM S k U).toTrajectoryDB.locInterval u s.startTime s.endTime =
          some 0 := by
        by_contra hne; simp only [hne, ↓reduceIte, zero_ne_one] at h1
      simp only [FiniteMPIMInstance.toTrajectoryDB_locInterval, htr] at hloc
      by_cases hlt : s.startTime < S.sets.length
      · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate] at hloc
        simp [hlt] at hloc
      · have heq : s.startTime = S.sets.length := by omega
        ext
        · have hb1 : s.billboardId.1 < 1 := s.billboardId.2
          dsimp only [sStar]
          omega
        · exact heq
        · exact hdur
    · rintro rfl
      suffices hloc :
          (setCoverGadgetMPIM S k U).toTrajectoryDB.locInterval u sStar.startTime sStar.endTime =
            some 0 by
        simp only [hloc, ↓reduceIte]
      simp only [FiniteMPIMInstance.toTrajectoryDB_locInterval, htr, sStar]
      rw [List.getElem?_append_right (by simp)]
      simp
  have hlen4 : (setCoverGadgetMPIM S k U).userTraces.length = 4 * U.length :=
    gadget_traces_length S k U
  have hcard1 : ((setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers (gadgetP1 S k U)).card =
      2 * U.length := by
    rw [← Finset.card_range (2 * U.length)]
    refine Finset.card_bij (fun u _ => u.1 - 2 * U.length) ?_ ?_ ?_
    · intro u hu
      have hge := (hrel1 u).1 hu
      have hlt := u.2
      rw [Finset.mem_range]; omega
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (hrel1 u₁).1 hu₁
      have h2 := (hrel1 u₂).1 hu₂
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      let u : Fin (setCoverGadgetMPIM S k U).userTraces.length := ⟨r + 2 * U.length, by omega⟩
      have hu1 : u.1 = r + 2 * U.length := rfl
      refine ⟨u, (hrel1 u).2 (by omega), by omega⟩
  split_ifs with hsStar
  · have heq : (((setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers
        (gadgetP1 S k U)).filter fun u =>
        ∃ s ∈ S1, (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1) =
        (setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers (gadgetP1 S k U) := by
      rw [Finset.filter_eq_self]
      intro u hu
      exact ⟨sStar, hsStar, (hprob1 u ((hrel1 u).1 hu) sStar hsStar).2 rfl⟩
    rw [heq, hcard1]
    push_cast
    rfl
  · have heq : (((setCoverGadgetMPIM S k U).toMPIMInstance.relevantUsers
        (gadgetP1 S k U)).filter fun u =>
        ∃ s ∈ S1, (setCoverGadgetMPIM S k U).toMPIMInstance.prob s u = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro u hu ⟨s, hs, h1⟩
      have hss := (hprob1 u ((hrel1 u).1 hu) s hs).1 h1
      exact hsStar (hss ▸ hs)
    rw [heq]
    simp

private theorem gadget_complete (S : SetSystem) (k : ℕ)
    {U : List ℕ} (hU_ne : U ≠ []) (hU_mem : ∀ x, x ∈ U ↔ x ∈ S.ground)
    (hcov : (S, k) ∈ SetCover) :
    4 ≤ (setCoverGadgetMPIM S k U).toMPIMInstance.optInfluence := by
  obtain ⟨C, hCcov, hCcard⟩ := mem_SetCover_iff.1 hcov
  let mkSlot : ℕ → BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards) := fun t =>
    ⟨⟨0, (setCoverGadgetMPIM S k U).numBillboards_pos⟩, t, 1⟩
  let S0 : Finset (BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards)) :=
    C.image fun i => mkSlot i.1
  let sStar : BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards) := mkSlot S.sets.length
  let p0 := gadgetP0 S k U
  let p1 := gadgetP1 S k U
  have hp10 : p1 ≠ p0 := by
    intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let alloc : Fin (setCoverGadgetMPIM S k U).budgets.length →
      Finset (BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards)) :=
    fun p => if p = p0 then S0 else {sStar}
  have hS0_sub : S0 ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots := by
    rw [FiniteMPIMInstance.toMPIMInstance_slots]
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
    exact (gadget_slot_mem_allSlots_iff S k U _).2 ⟨Nat.lt_succ_of_lt i.2, rfl⟩
  have hS1_sub : ({sStar} : Finset _) ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots := by
    rw [FiniteMPIMInstance.toMPIMInstance_slots]
    intro s hs
    rw [Finset.mem_singleton.1 hs]
    exact (gadget_slot_mem_allSlots_iff S k U _).2 ⟨Nat.lt_succ_self _, rfl⟩
  have hp0 : (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p0 S0 =
      2 * (U.length : ℝ) := by
    rw [gadget_productInfluence_zero S k U S0 hS0_sub]
    have hall : ((Finset.range U.length).filter fun r =>
        ∃ s ∈ S0, ∃ hlt : s.startTime < S.sets.length, U[r]! ∈ S.sets[s.startTime]'hlt) =
        Finset.range U.length := by
      rw [Finset.filter_eq_self]
      intro r hr
      rw [Finset.mem_range] at hr
      have huG : U[r]! ∈ S.ground := by
        rw [getElem!_pos U r hr]
        exact (hU_mem _).1 (List.getElem_mem hr)
      obtain ⟨i, hiC, hui⟩ := hCcov _ huG
      exact ⟨mkSlot i.1, Finset.mem_image_of_mem _ hiC, i.2, hui⟩
    rw [hall, Finset.card_range]
    norm_num
  have hp1 : (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 {sStar} =
      2 * (U.length : ℝ) := by
    have h := gadget_productInfluence_one S k U {sStar} hS1_sub
    dsimp only at h
    simpa only [sStar, mkSlot, Finset.mem_singleton_self, ↓reduceIte] using h
  have hpcases : ∀ p : Fin (setCoverGadgetMPIM S k U).budgets.length, p = p0 ∨ p = p1 :=
    gadget_prod_cases S k U
  have hfeas : (setCoverGadgetMPIM S k U).toMPIMInstance.IsFeasibleAllocation alloc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p _
      rcases hpcases p with rfl | rfl
      · simpa only [alloc, ↓reduceIte] using hS0_sub
      · simpa only [alloc, hp10, ↓reduceIte] using hS1_sub
    · intro p _
      rcases hpcases p with rfl | rfl
      · rw [FiniteMPIMInstance.toMPIMInstance_budget]
        simp only [alloc, ↓reduceIte, p0, gadgetP0, setCoverGadgetMPIM_budgets, List.getD_cons_zero]
        exact Finset.card_image_le.trans (hCcard.trans (Nat.le_max_right 1 k))
      · rw [FiniteMPIMInstance.toMPIMInstance_budget]
        simp only [alloc, hp10, ↓reduceIte, Finset.card_singleton]
        simp [p1, gadgetP1]
    · intro p _ q _ hpq
      rcases hpcases p with rfl | rfl <;> rcases hpcases q with rfl | rfl
      · exact absurd rfl hpq
      · simp only [alloc, ↓reduceIte, hp10, Finset.disjoint_singleton_right]
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
        have hst : i.1 = S.sets.length := congrArg BillboardSlot.startTime hi
        omega
      · simp only [alloc, ↓reduceIte, hp10, Finset.disjoint_singleton_left]
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
        have hst : i.1 = S.sets.length := congrArg BillboardSlot.startTime hi
        omega
      · exact absurd rfl hpq
    · intro p _ q _ hpq
      rw [FiniteMPIMInstance.toMPIMInstance_theta, setCoverGadgetMPIM_theta]
      rcases hpcases p with rfl | rfl <;> rcases hpcases q with rfl | rfl
      · exact absurd rfl hpq
      · simp only [alloc, ↓reduceIte, hp10, hp0, hp1]
        norm_num
      · simp only [alloc, ↓reduceIte, hp10, hp0, hp1]
        norm_num
      · exact absurd rfl hpq
  have htot : (setCoverGadgetMPIM S k U).toMPIMInstance.totalInfluence alloc =
      4 * (U.length : ℝ) := by
    rw [MPIMInstance.totalInfluence_eq, FiniteMPIMInstance.toMPIMInstance_products,
      sum_fin_two_of_eq (by simp)]
    change (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p0 (alloc p0) +
      (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 (alloc p1) =
      4 * (U.length : ℝ)
    simp only [alloc, ↓reduceIte, hp10, hp0, hp1]
    ring
  have hUpos : (1 : ℝ) ≤ U.length := by
    have h : 1 ≤ U.length := List.length_pos_of_ne_nil hU_ne
    exact_mod_cast h
  have h4 : (4 : ℝ) ≤ (setCoverGadgetMPIM S k U).toMPIMInstance.totalInfluence alloc := by linarith
  exact h4.trans ((setCoverGadgetMPIM S k U).toMPIMInstance.totalInfluence_le_optInfluence hfeas)

private theorem gadget_sound (S : SetSystem) {k : ℕ} (hk : 0 < k)
    {U : List ℕ} (hU_mem : ∀ x, x ∈ U ↔ x ∈ S.ground)
    (hnot : (S, k) ∉ SetCover) :
    (setCoverGadgetMPIM S k U).toMPIMInstance.optInfluence = 0 := by
  apply le_antisymm _ (setCoverGadgetMPIM S k U).toMPIMInstance.optInfluence_nonneg
  refine (setCoverGadgetMPIM S k U).toMPIMInstance.optInfluence_le_of_forall fun alloc hfeas => ?_
  let p0 := gadgetP0 S k U
  let p1 := gadgetP1 S k U
  have hp01 : p0 ≠ p1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hp0Mem : p0 ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.products := by
    rw [FiniteMPIMInstance.toMPIMInstance_products]; exact Finset.mem_univ _
  have hp1Mem : p1 ∈ (setCoverGadgetMPIM S k U).toMPIMInstance.products := by
    rw [FiniteMPIMInstance.toMPIMInstance_products]; exact Finset.mem_univ _
  have hS0_sub : alloc p0 ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots :=
    hfeas.subset_slots p0 hp0Mem
  have hS1_sub : alloc p1 ⊆ (setCoverGadgetMPIM S k U).toMPIMInstance.slots :=
    hfeas.subset_slots p1 hp1Mem
  have hS0_all : alloc p0 ⊆ (setCoverGadgetMPIM S k U).toBillboardDB.allSlots := by
    simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using hS0_sub
  set covered := (Finset.range U.length).filter fun r =>
    ∃ s ∈ alloc p0, ∃ hlt : s.startTime < S.sets.length, U[r]! ∈ S.sets[s.startTime]'hlt
  have hp0 : (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p0 (alloc p0) =
      2 * (covered.card : ℝ) :=
    gadget_productInfluence_zero S k U (alloc p0) hS0_sub
  have hlt_n : covered.card < U.length := by
    by_contra hge
    have hle : covered.card ≤ U.length := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range U.length))
    have heq : covered.card = U.length := by omega
    have hfull : covered = Finset.range U.length :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_range]; omega)
    let C : Finset (Fin S.sets.length) :=
      Finset.univ.filter fun i : Fin S.sets.length =>
        ∃ s ∈ alloc p0, s.startTime = i.1
    have hCcard : C.card ≤ k := by
      have hcard_le : C.card ≤ (alloc p0).card := by
        refine Finset.card_le_card_of_injOn
          (fun i => (⟨⟨0, (setCoverGadgetMPIM S k U).numBillboards_pos⟩, i.1, 1⟩ :
            BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards))) ?_ ?_
        · intro i hi
          obtain ⟨s, hs, hst⟩ := (Finset.mem_filter.1 hi).2
          have hdur := ((gadget_slot_mem_allSlots_iff S k U s).1 (hS0_all hs)).2
          have hseq : s = ⟨⟨0, (setCoverGadgetMPIM S k U).numBillboards_pos⟩, i.1, 1⟩ := by
            ext
            · have hb1 : s.billboardId.1 < 1 := s.billboardId.2
              dsimp only
              omega
            · exact hst
            · exact hdur
          dsimp only
          exact hseq ▸ hs
        · intro i₁ _ i₂ _ h
          exact Fin.ext (congrArg BillboardSlot.startTime h)
      have hbud : (alloc p0).card ≤ max 1 k := by
        have hb := hfeas.budget_le p0 hp0Mem
        rw [FiniteMPIMInstance.toMPIMInstance_budget] at hb
        have hb0 : (setCoverGadgetMPIM S k U).budgets.getD p0.1 1 = k := by
          simp only [p0, gadgetP0, setCoverGadgetMPIM_budgets, List.getD_cons_zero]
        rwa [hb0] at hb
      have hmaxk : max 1 k = k := max_eq_right hk
      omega
    have hCcov : S.IsCover C := by
      intro x hx
      have hxU : x ∈ U := (hU_mem x).2 hx
      obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem hxU
      have hrcov : r ∈ covered := by rw [hfull, Finset.mem_range]; exact hr
      obtain ⟨s, hs, hlt, hmem⟩ := (Finset.mem_filter.1 hrcov).2
      refine ⟨⟨s.startTime, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, rfl⟩, ?_⟩
      simpa [getElem!_pos U r hr, hrx] using hmem
    exact hnot (mem_SetCover_iff.2 ⟨C, hCcov, hCcard⟩)
  let sStar : BillboardSlot (Fin (setCoverGadgetMPIM S k U).numBillboards) :=
    ⟨⟨0, (setCoverGadgetMPIM S k U).numBillboards_pos⟩, S.sets.length, 1⟩
  have hp1_eq : (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 (alloc p1) =
      if sStar ∈ alloc p1 then 2 * (U.length : ℝ) else 0 :=
    gadget_productInfluence_one S k U (alloc p1) hS1_sub
  have hbal : |(setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p0 (alloc p0) -
      (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 (alloc p1)| ≤ 1 := by
    simpa using hfeas.balanced p0 hp0Mem p1 hp1Mem hp01
  have hsStar_not : sStar ∉ alloc p1 := by
    intro hmem
    rw [hp0, hp1_eq] at hbal
    simp only [hmem, ↓reduceIte] at hbal
    have hcov_le : (covered.card : ℝ) + 1 ≤ U.length := by exact_mod_cast hlt_n
    rw [abs_le] at hbal
    linarith
  have hp1_zero : (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 (alloc p1) = 0 := by
    rw [hp1_eq]
    simp only [hsStar_not, ↓reduceIte]
  rw [hp0, hp1_zero, sub_zero, abs_of_nonneg (by positivity)] at hbal
  have hcov_zero : covered.card = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ covered.card := by
      have : 1 ≤ covered.card := Nat.pos_of_ne_zero hne
      exact_mod_cast this
    linarith
  rw [MPIMInstance.totalInfluence_eq, FiniteMPIMInstance.toMPIMInstance_products,
    sum_fin_two_of_eq (by simp)]
  change (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p0 (alloc p0) +
    (setCoverGadgetMPIM S k U).toMPIMInstance.productInfluence p1 (alloc p1) ≤ 0
  rw [hp0, hp1_zero, hcov_zero]
  norm_num

end GadgetAnalysis

/-- Completeness of `setCoverToMPIM`: YES instances of `SetCover` map to MPIM instances with
optimal influence at least `4`. -/
theorem setCoverToMPIM_complete {S : SetSystem} {k : ℕ} (h : (S, k) ∈ SetCover) :
    4 ≤ (setCoverToMPIM (S, k)).toMPIMInstance.optInfluence := by
  let U := S.ground.eraseDupsBy fun a b => decide (a = b)
  have hU_mem : ∀ x, x ∈ U ↔ x ∈ S.ground := fun _ => List.mem_eraseDupsBy_eq
  have hdef : setCoverToMPIM (S, k) =
      if U.isEmpty then trivialYesMPIM
      else if decide (k = 0) then trivialNoMPIM
      else setCoverGadgetMPIM S k U := rfl
  rw [hdef]
  by_cases hEmpty : U.isEmpty = true
  · have hif : (if U.isEmpty = true then trivialYesMPIM
        else if decide (k = 0) = true then trivialNoMPIM
        else setCoverGadgetMPIM S k U) = trivialYesMPIM := by simp [hEmpty]
    rw [hif]
    exact trivialYesMPIM_optInfluence_ge_four
  · have hU_ne : U ≠ [] := by
      intro hnil; exact hEmpty (by simp [hnil])
    have hk0 : k ≠ 0 := by
      rintro rfl
      obtain ⟨C, hC, hcard⟩ := mem_SetCover_iff.1 h
      have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil U hU_ne
      obtain ⟨i, hi, _⟩ := hC x ((hU_mem x).1 hx)
      rw [hCe] at hi
      exact Finset.notMem_empty i hi
    have hif : (if U.isEmpty = true then trivialYesMPIM
        else if decide (k = 0) = true then trivialNoMPIM
        else setCoverGadgetMPIM S k U) = setCoverGadgetMPIM S k U := by
      simp [hEmpty, hk0]
    rw [hif]
    exact gadget_complete S k hU_ne hU_mem h

/-- Soundness of `setCoverToMPIM`: NO instances of `SetCover` map to MPIM instances with
optimal influence `0`. -/
theorem setCoverToMPIM_sound {S : SetSystem} {k : ℕ} (h : (S, k) ∉ SetCover) :
    (setCoverToMPIM (S, k)).toMPIMInstance.optInfluence = 0 := by
  let U := S.ground.eraseDupsBy fun a b => decide (a = b)
  have hU_mem : ∀ x, x ∈ U ↔ x ∈ S.ground := fun _ => List.mem_eraseDupsBy_eq
  have hdef : setCoverToMPIM (S, k) =
      if U.isEmpty then trivialYesMPIM
      else if decide (k = 0) then trivialNoMPIM
      else setCoverGadgetMPIM S k U := rfl
  rw [hdef]
  have hEmpty : U.isEmpty = false := by
    by_contra htrue
    have hnil : U = [] := List.isEmpty_iff.1 (Bool.eq_true_of_not_eq_false htrue)
    have hcov : (S, k) ∈ SetCover := mem_SetCover_iff.2 ⟨∅, (fun x hx => by
      have := (hU_mem x).2 hx
      rw [hnil] at this
      exact nomatch this), Nat.zero_le _⟩
    exact h hcov
  by_cases hk0 : k = 0
  · subst hk0
    have hif : (if U.isEmpty = true then trivialYesMPIM
        else if decide (0 = 0) = true then trivialNoMPIM
        else setCoverGadgetMPIM S 0 U) = trivialNoMPIM := by
      simp [hEmpty]
    rw [hif]
    exact trivialNoMPIM_optInfluence_eq_zero
  · have hif : (if U.isEmpty = true then trivialYesMPIM
        else if decide (k = 0) = true then trivialNoMPIM
        else setCoverGadgetMPIM S k U) = setCoverGadgetMPIM S k U := by
      simp [hEmpty, hk0]
    rw [hif]
    exact gadget_sound S (Nat.pos_of_ne_zero hk0) hU_mem h

/-! ### Theorem 1: NP-Hardness and Constant-Factor Inapproximability -/

/-- **Theorem 1 (`\label{NP-hard}`, `main.tex:151-152`), Part 1**: the decision version of the
Multi-Product Influence Maximization Problem (`MPIMDecision`) is `NP`-hard under polynomial-time
many-one reductions from `Cslib.Complexity.SetCover`. -/
theorem mpim_npHard : NPHard encMPIMDecision MPIMDecision := by
  refine setCover_npHard.trans ⟨fun p => (setCoverToMPIM p, 1), ?_, ?_⟩
  · exact computableInPolyTime_setCoverToMPIM.prod (ComputableInPolyTime.const 1)
  · rintro ⟨S, k⟩
    constructor
    · intro h
      have hge := setCoverToMPIM_complete h
      obtain ⟨alloc, hfeas, hval⟩ := (setCoverToMPIM (S, k)).toMPIMInstance.exists_optAllocation
      refine ⟨alloc, hfeas, ?_⟩
      dsimp only
      rw [Nat.cast_one]
      linarith
    · rintro ⟨alloc, hfeas, hge⟩
      dsimp only at hfeas hge
      rw [Nat.cast_one] at hge
      by_contra hnot
      have h0 := setCoverToMPIM_sound hnot
      have hle := (setCoverToMPIM (S, k)).toMPIMInstance.totalInfluence_le_optInfluence hfeas
      linarith

/-- **Theorem 1 (`\label{NP-hard}`, `main.tex:151-152`), Part 2 (Gap Hardness)**: distinguishing
MPIM instances with `optInfluence ≥ 1` from those with `optInfluence = 0` is `NP`-hard. -/
theorem mpim_gap_npHard :
    PromiseProblem.NPHard encFiniteMPIM
      (PromiseProblem.gapMax (fun I : FiniteMPIMInstance => I.toMPIMInstance.optInfluence)
        (fun _ => 1) (fun _ => 0)) := by
  have hsc : PromiseProblem.NPHard encSetCover (PromiseProblem.ofSet SetCover) :=
    PromiseProblem.npHard_ofSet_iff.2 setCover_npHard
  refine hsc.trans ⟨setCoverToMPIM, computableInPolyTime_setCoverToMPIM, ?_, ?_⟩
  · rintro ⟨S, k⟩ h
    change 1 ≤ (setCoverToMPIM (S, k)).toMPIMInstance.optInfluence
    linarith [setCoverToMPIM_complete h]
  · rintro ⟨S, k⟩ h
    change (setCoverToMPIM (S, k)).toMPIMInstance.optInfluence ≤ 0 ∧ (0 : ℝ) < 1
    exact ⟨(setCoverToMPIM_sound h).le, zero_lt_one⟩

/-- `hasPositiveInfluenceBool` returns `true` iff the decoded allocation has strictly positive
total influence. -/
theorem hasPositiveInfluenceBool_eq_true_iff (I : FiniteMPIMInstance)
    (alloc : List (List (ℕ × ℕ))) :
    hasPositiveInfluenceBool I alloc = true ↔
      0 < I.toMPIMInstance.totalInfluence (I.decodeAlloc alloc) := by
  have hpos_iff :
      0 < I.toMPIMInstance.totalInfluence (I.decodeAlloc alloc) ↔
        ∃ p : Fin I.budgets.length, ∃ u ∈ I.toMPIMInstance.relevantUsers p,
          ∃ s ∈ I.decodeAlloc alloc p, 0 < I.toMPIMInstance.prob s u := by
    rw [MPIMInstance.totalInfluence_eq]
    constructor
    · intro hsum
      have hex : ∃ p ∈ I.toMPIMInstance.products,
          0 < I.toMPIMInstance.productInfluence p (I.decodeAlloc alloc p) := by
        by_contra hall
        push Not at hall
        have hle : ∑ p ∈ I.toMPIMInstance.products,
            I.toMPIMInstance.productInfluence p (I.decodeAlloc alloc p) ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      obtain ⟨p, _, hp⟩ := hex
      rw [MPIMInstance.productInfluence_eq, slotInfluence_eq] at hp
      have hexu : ∃ u ∈ I.toMPIMInstance.relevantUsers p,
          0 < userActivationProb I.toMPIMInstance.prob u (I.decodeAlloc alloc p) := by
        by_contra hall
        push Not at hall
        have hle : ∑ u ∈ I.toMPIMInstance.relevantUsers p,
            userActivationProb I.toMPIMInstance.prob u (I.decodeAlloc alloc p) ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      obtain ⟨u, hu, hact⟩ := hexu
      refine ⟨p, u, hu, ?_⟩
      by_contra hall
      push Not at hall
      have hprod : ∏ s ∈ I.decodeAlloc alloc p, (1 - I.toMPIMInstance.prob s u) = 1 :=
        Finset.prod_eq_one fun s hs => by
          have h0 := (I.toMPIMInstance.prob_mem_Icc s u).1
          have hle := hall s hs
          linarith
      rw [userActivationProb_eq, hprod, sub_self] at hact
      exact lt_irrefl 0 hact
    · rintro ⟨p, u, hu, s, hs, hprob⟩
      have hterm : 0 < userActivationProb I.toMPIMInstance.prob u (I.decodeAlloc alloc p) := by
        rw [userActivationProb_eq]
        have hle1 : ∏ t ∈ (I.decodeAlloc alloc p).erase s, (1 - I.toMPIMInstance.prob t u) ≤ 1 := by
          have hnn : ∀ t ∈ (I.decodeAlloc alloc p).erase s, 0 ≤ I.toMPIMInstance.prob t u :=
            fun t _ => (I.toMPIMInstance.prob_mem_Icc t u).1
          have hle : ∀ t ∈ (I.decodeAlloc alloc p).erase s, I.toMPIMInstance.prob t u ≤ 1 :=
            fun t _ => (I.toMPIMInstance.prob_mem_Icc t u).2
          have := userActivationProb_nonneg hnn hle
          rw [userActivationProb_eq] at this
          linarith
        have hmul : ∏ t ∈ I.decodeAlloc alloc p, (1 - I.toMPIMInstance.prob t u) =
            (1 - I.toMPIMInstance.prob s u) *
              ∏ t ∈ (I.decodeAlloc alloc p).erase s, (1 - I.toMPIMInstance.prob t u) :=
          (Finset.mul_prod_erase _ _ hs).symm
        rw [hmul]
        have hlt1 : 1 - I.toMPIMInstance.prob s u < 1 := by linarith
        have hnn_s : 0 ≤ 1 - I.toMPIMInstance.prob s u :=
          sub_nonneg.2 (I.toMPIMInstance.prob_mem_Icc s u).2
        have hprod_lt : (1 - I.toMPIMInstance.prob s u) *
            ∏ t ∈ (I.decodeAlloc alloc p).erase s, (1 - I.toMPIMInstance.prob t u) < 1 := by
          calc
            (1 - I.toMPIMInstance.prob s u) *
                ∏ t ∈ (I.decodeAlloc alloc p).erase s, (1 - I.toMPIMInstance.prob t u)
                ≤ (1 - I.toMPIMInstance.prob s u) * 1 :=
                  mul_le_mul_of_nonneg_left hle1 hnn_s
            _ = 1 - I.toMPIMInstance.prob s u := mul_one _
            _ < 1 := hlt1
        linarith
      have hp_pos : 0 < I.toMPIMInstance.productInfluence p (I.decodeAlloc alloc p) := by
        rw [MPIMInstance.productInfluence_eq, slotInfluence_eq]
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (fun v _ =>
            userActivationProb_nonneg (fun t _ => (I.toMPIMInstance.prob_mem_Icc t v).1)
              (fun t _ => (I.toMPIMInstance.prob_mem_Icc t v).2)) hu)
      exact lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun q _ => I.toMPIMInstance.productInfluence_nonneg q _)
          (by rw [FiniteMPIMInstance.toMPIMInstance_products]; exact Finset.mem_univ p))
  rw [hpos_iff, hasPositiveInfluenceBool_eq_true_iff_exists]
  constructor
  · rintro ⟨⟨sList, p⟩, hgetP, hpBud, ⟨st, hst, htLt, ⟨b, hbLt, rfl,
      ⟨⟨trace, u⟩, hgetU, hpMem, ⟨⟨loc, t'⟩, hgetT, rfl, rfl⟩⟩⟩⟩⟩
    dsimp only at hgetP hpBud hst hgetU hpMem hgetT
    have hu : u < I.userTraces.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetU
      cases hgetU
    have hsp : alloc.getD p [] = sList := by
      rw [List.getD_eq_getElem?_getD, hgetP]; rfl
    have htu : I.userTraces.getD u [] = trace := by
      rw [List.getD_eq_getElem?_getD, hgetU]; rfl
    let s : BillboardSlot (Fin I.numBillboards) := ⟨⟨st.1, hbLt⟩, st.2, 1⟩
    refine ⟨⟨p, hpBud⟩, ⟨u, hu⟩, ?_, s, ?_, ?_⟩
    · rw [FiniteMPIMInstance.toMPIMInstance_relevantUsers, TrajectoryDatabase.mem_relevantUsers]
      simp only [FiniteMPIMInstance.toTrajectoryDB_users,
        FiniteMPIMInstance.toTrajectoryDB_relevantProducts, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact hpMem
    · rw [I.mem_decodeAlloc]
      exact ⟨st, hsp.symm ▸ hst, hbLt, htLt, rfl⟩
    · have hsAll : s ∈ I.toBillboardDB.allSlots := by
        simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using
          I.decodeAlloc_subset_slots alloc ⟨p, hpBud⟩
            ((I.mem_decodeAlloc alloc ⟨p, hpBud⟩ s).2 ⟨st, hsp.symm ▸ hst, hbLt, htLt, rfl⟩)
      simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte, influenceProb_eq]
      have hlocEq : I.toTrajectoryDB.locInterval ⟨u, hu⟩ s.startTime s.endTime =
          I.toBillboardDB.loc s.billboardId := by
        simp only [FiniteMPIMInstance.toTrajectoryDB_locInterval,
          FiniteMPIMInstance.toBillboardDB_loc, s]
        rw [htu, hgetT]
      simp only [hlocEq, ↓reduceIte]
      exact div_pos (I.toBillboardDB.size_pos _ (Finset.mem_univ _))
        I.toBillboardDB.maxBillboardSize_pos
  · rintro ⟨p, u, hu, s, hs, hprob⟩
    obtain ⟨st, hst, hbLt, htLt, rfl⟩ := (I.mem_decodeAlloc alloc p s).1 hs
    have hsAll : (⟨⟨st.1, hbLt⟩, st.2, 1⟩ : BillboardSlot (Fin I.numBillboards)) ∈
        I.toBillboardDB.allSlots := by
      simpa only [FiniteMPIMInstance.toMPIMInstance_slots] using
        I.decodeAlloc_subset_slots alloc p hs
    simp only [FiniteMPIMInstance.toMPIMInstance_prob, hsAll, ↓reduceIte, influenceProb_eq] at hprob
    have hloc : (I.userTraces.getD u.1 [])[st.2]? = some (I.billboardLocs.getD st.1 0) := by
      by_contra hne
      have hne' : I.toTrajectoryDB.locInterval u st.2 (st.2 + 1) ≠
          I.toBillboardDB.loc ⟨st.1, hbLt⟩ := hne
      simp only [BillboardSlot.endTime_eq, hne', ↓reduceIte] at hprob
      exact lt_irrefl (0 : ℝ) hprob
    have hpLen : p.1 < alloc.length := by
      by_contra hge
      rw [list_getD_eq_default alloc [] (Nat.le_of_not_lt hge)] at hst
      exact nomatch hst
    have hrel : p.1 ∈ I.userProducts.getD u.1 [] := by
      rw [FiniteMPIMInstance.toMPIMInstance_relevantUsers, TrajectoryDatabase.mem_relevantUsers]
        at hu
      simpa only [FiniteMPIMInstance.toTrajectoryDB_relevantProducts, Finset.mem_filter,
        Finset.mem_univ, true_and] using hu.2
    have htrGet : I.userTraces[u.1]? = some (I.userTraces.getD u.1 []) := by
      rw [List.getElem?_eq_getElem u.2, list_getD_eq_getElem _ _ u.2]
    refine ⟨(alloc.getD p.1 [], p.1), by
        dsimp only
        rw [List.getElem?_eq_getElem hpLen, list_getD_eq_getElem alloc [] hpLen], p.2,
      st, hst, htLt, st.1, hbLt, rfl,
      (I.userTraces.getD u.1 [], u.1), by dsimp only; exact htrGet, hrel,
      (I.billboardLocs.getD st.1 0, st.2), by dsimp only; exact hloc, rfl, rfl⟩

/-- **Theorem 1 (`\label{NP-hard}`, `main.tex:151-152`), Part 3 (Inapproximability)**:
for every positive constant `c > 0`, if there exists a polynomial-time algorithm `A` returning a
feasible MPIM allocation with `totalInfluence (A I) ≥ c * optInfluence I` on every instance `I`,
then `P enc = NP enc` for every encoding `enc`. -/
theorem P_eq_NP_of_mpim_const_approx {A : FiniteMPIMInstance → List (List (ℕ × ℕ))} {c : ℝ}
    (hc : 0 < c)
    (hA : ComputableInPolyTime A encFiniteMPIM encMPIMAlloc)
    (hfeas : ∀ I : FiniteMPIMInstance, I.toMPIMInstance.IsFeasibleAllocation (I.decodeAlloc (A I)))
    (happrox : ∀ I : FiniteMPIMInstance, c * I.toMPIMInstance.optInfluence ≤
      I.toMPIMInstance.totalInfluence (I.decodeAlloc (A I)))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have hmemP : PromiseProblem.gapMax
      (fun I : FiniteMPIMInstance => I.toMPIMInstance.optInfluence) (fun _ => 1) (fun _ => 0) ∈
      PromiseP encFiniteMPIM := by
    rw [mem_PromiseP_iff]
    refine ⟨fun I => hasPositiveInfluenceBool I (A I),
      computableInPolyTime_hasPositiveInfluenceBool.comp (ComputableInPolyTime.id'.prod hA),
      ?_, ?_⟩
    · intro I hyes
      rw [hasPositiveInfluenceBool_eq_true_iff]
      have hge1 : 1 ≤ I.toMPIMInstance.optInfluence := hyes
      have hpos : 0 < c * I.toMPIMInstance.optInfluence := mul_pos hc (by linarith)
      exact lt_of_lt_of_le hpos (happrox I)
    · intro I hno
      have hle0 : I.toMPIMInstance.optInfluence ≤ 0 := hno.1
      have hle : I.toMPIMInstance.totalInfluence (I.decodeAlloc (A I)) ≤ 0 :=
        (I.toMPIMInstance.totalInfluence_le_optInfluence (hfeas I)).trans hle0
      by_contra hne
      have htrue : hasPositiveInfluenceBool I (A I) = true :=
        Bool.eq_true_of_not_eq_false hne
      have hpos := (hasPositiveInfluenceBool_eq_true_iff I (A I)).1 htrue
      linarith
  exact mpim_gap_npHard.P_eq_NP_of_mem_PromiseP hmemP enc

end Papers.arxiv_2510_20600
