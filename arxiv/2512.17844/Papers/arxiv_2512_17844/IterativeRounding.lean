module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.IRRankCount

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic LP Iterative Rounding Loop (Algorithm 1, `lem:intx`, `lem:cost1`, `lem:fes`)

This module implements the iterative rounding loop (`irInitState`, `irStepState`,
`ir_run_from_state`, `ir_driver`) and proves Lemmas `lem:intx`, `lem:cost1`, and `lem:fes`
(`main.tex:431-521`) uniformly for both hard-capacitated (`isHard = true`, Section 3) and
soft-capacitated (`isHard = false`, Section 2) C-PVC.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section IterativeRounding

variable {V : Type*} [Fintype V] [DecidableEq V] {ω : ℕ}

/-! ### Part 4: One-Step Transition, Loop Termination, and `lem:intx` / `lem:cost1` / `lem:fes` -/

section LoopExecution

variable {I : CPVCInstance V ω}

/-- Construct the initial `IRState` from an initial forbidden set `D₀` and an initial optimal
solution `(x₀, y₀)`. -/
noncomputable def irInitState (I : CPVCInstance V ω) (D₀ : Finset V) (x₀ : V → ℝ) : IRState I where
  D := D₀
  Uset := (Finset.univ \ D₀).filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x₀ v
  T := ∅
  owner _ := none
  xBar _ := 0
  yBar _ _ := 0

theorem irInitState_valid (I : CPVCInstance V ω) (D₀ : Finset V) (isHard : Bool) (x₀ : V → ℝ) :
    (irInitState I D₀ x₀).Valid I isHard := by
  refine ⟨Finset.filter_subset _ _, Finset.empty_subset _,
    fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ ↦ by simp [IRState.ownedBy_eq_filter, irInitState],
    fun _ _ _ ↦ by simp [irInitState],
    fun _ _ _ ↦ by simp [IRState.ownedBy_eq_filter, irInitState],
    fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ by positivity, fun _ _ _ _ ↦ by simp [irInitState],
    fun _ _ ↦ by simp [irInitState]⟩

theorem irInitState_feasible (I : CPVCInstance V ω) (D₀ : Finset V) (isHard : Bool)
    {x₀ : V → ℝ} {y₀ : Set V → V → ℝ}
    (hF : I.IsFracFeasible x₀ y₀) (hD0 : ∀ v ∈ D₀, x₀ v = 0)
    (hHard : isHard = true → ∀ v, x₀ v ≤ 1) :
    (irInitState I D₀ x₀).IsLPIRFeasible I isHard x₀ y₀ := by
  classical
  have hy0_D0 (e : Set V) (he : e ∈ I.H.edgeSet) (v : V) (hv : v ∈ D₀) : y₀ e v = 0 := by
    by_cases hve : v ∈ e
    · exact le_antisymm ((hF.y_le_x e he v hve).trans (hD0 v hv).le) (hF.y_nonneg e v)
    · exact hF.y_zero e v (Or.inr hve)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have heE : e ∈ I.H.edgeSet :=
      I.mem_edgeFinset.1 (by simpa [IRState.remEdges_eq_sdiff, irInitState] using he)
    simp only [irInitState, Finset.sum_const_zero, sub_zero]
    exact (Finset.sum_le_univ_sum_of_nonneg fun v ↦ hF.y_nonneg e v).trans (hF.edge_sum_le e heE)
  · intro g
    simp only [irInitState, Finset.inter_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
      Finset.sdiff_empty, Finset.sum_const_zero]
    have hsum : ∑ e ∈ I.groupEdges g, ∑ v ∈ (irInitState I D₀ x₀).incUndec e, y₀ e v =
        ∑ e ∈ I.groupEdges g, ∑ v : V, y₀ e v :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [IRState.sum_incUndec, IRState.undecided_eq_sdiff]
        dsimp only [irInitState]
        refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans
          (Finset.sum_subset (Finset.subset_univ (Finset.univ \ D₀)) fun v _ hv ↦ ?_)
        · split_ifs with hve
          · rfl
          · exact (hF.y_zero e v (Or.inr hve)).symm
        · have hvD : v ∈ D₀ := by
            by_contra hnot; exact hv (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩)
          exact hy0_D0 e (I.mem_groupEdges.1 he).1 v hvD
    exact (hF.group_cov g).trans_eq hsum.symm
  · intro e he v _ hve
    have heE : e ∈ I.H.edgeSet :=
      I.mem_edgeFinset.1 (by simpa [IRState.remEdges_eq_sdiff, irInitState] using he)
    exact hF.y_le_x e heE v hve
  · intro v _
    have hown0 : (irInitState I D₀ x₀).ownedBy v = ∅ := by
      simp [IRState.ownedBy_eq_filter, irInitState]
    have hrem : (irInitState I D₀ x₀).remEdges = I.edgeFinset := by
      simp [IRState.remEdges_eq_sdiff, irInitState]
    rw [hown0, Finset.card_empty, Nat.sub_zero]
    have hsub : (irInitState I D₀ x₀).remInc v ⊆ I.edgeFinset := fun e he ↦ by
      rw [IRState.mem_remInc, hrem] at he; exact he.1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hF.y_nonneg e v).trans
      (hF.cap_le v)
  · intro v _
    exact hF.x_nonneg v
  · intro _ u hu
    exact (Finset.mem_filter.1 hu).2
  · intro _ w hw
    have hw' := Finset.mem_sdiff.1 hw
    have hnot : ¬ (I.rank : ℝ)⁻¹ ≤ x₀ w := fun h ↦
      hw'.2 (Finset.mem_filter.2 ⟨hw'.1, h⟩)
    exact le_of_not_ge hnot
  · intro hh v _
    exact hHard hh v
  · intro e _ v _ _
    exact hF.y_nonneg e v

/-- Single step of Algorithm 1 (`main.tex:441-462`): prioritizes zero vertices `Z`, then a tight
edge `(e₀, u₀)` at `u₀ ∈ U`, then boundary vertices `U_=`. -/
noncomputable def irStepState (I : CPVCInstance V ω) (S : IRState I)
    (x : V → ℝ) (y : Set V → V → ℝ) : IRState I := by
  classical
  let Z := S.undecided.filter fun v ↦ x v = 0
  exact if _ : Z.Nonempty then
    { D := S.D ∪ Z
      Uset := (S.undecided \ Z).filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
      T := S.T
      owner := S.owner
      xBar := fun v ↦ if v ∈ Z then 0 else S.xBar v
      yBar := fun e v ↦ if v ∈ Z then 0 else S.yBar e v }
  else if hT : ∃ e ∈ S.remEdges, ∃ u ∈ S.undecided,
      (I.rank : ℝ)⁻¹ ≤ x u ∧ u ∈ e ∧ y e u = x u then
    let e₀ := hT.choose
    let u₀ := hT.choose_spec.2.choose
    { D := S.D
      Uset := S.undecided.filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
      T := insert e₀ S.T
      owner := fun e ↦ if e = e₀ then some u₀ else S.owner e
      xBar := S.xBar
      yBar := S.yBar }
  else
    let Ueq := S.undecided.filter fun v ↦ x v = (I.rank : ℝ)⁻¹
    if _ : Ueq.Nonempty then
      { D := S.D ∪ Ueq
        Uset := (S.undecided \ Ueq).filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
        T := S.T
        owner := S.owner
        xBar := fun v ↦ if v ∈ Ueq then 1 else S.xBar v
        yBar := fun e v ↦ if v ∈ Ueq ∧ e ∈ S.remEdges ∧ v ∈ e then y e v else S.yBar e v }
    else
      S

/-- Core one-step invariant, feasibility, cost-preservation, progress, and `lem:intx` step theorem
for `irStepState`. -/
theorem irStep_spec (S : IRState I) (isHard : Bool) (hRank : 1 ≤ I.rank)
    (hV : S.Valid I isHard) {x : V → ℝ} {y : Set V → V → ℝ}
    (hF : S.IsLPIRFeasible I isHard x y) (hnot : ¬ S.IsTerminating I x y) :
    let S' := irStepState I S x y
    S'.Valid I isHard ∧
    S'.IsLPIRFeasible I isHard x y ∧
    S'.fixedCost + (I.rank : ℝ) * S'.fracObj x = S.fixedCost + (I.rank : ℝ) * S.fracObj x ∧
    S.D.card + S.T.card < S'.D.card + S'.T.card ∧
    S.D ⊆ S'.D ∧
    (∀ v ∈ S.D, S'.xBar v = S.xBar v) ∧
    (∀ u ∈ S.undecided, (I.rank : ℝ)⁻¹ ≤ x u → u ∈ S'.Uset ∨ (u ∈ S'.D ∧ 1 ≤ S'.xBar u)) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  have hinv_le_one : (I.rank : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hRank)
  let Z := S.undecided.filter fun v ↦ x v = 0
  let Ueq := S.undecided.filter fun v ↦ x v = (I.rank : ℝ)⁻¹
  dsimp only [irStepState]
  by_cases hZ : Z.Nonempty
  · -- Branch 1: `Z ≠ ∅`
    rw [dite_eq_left hZ]
    set S' : IRState I :=
      { D := S.D ∪ Z
        Uset := (S.undecided \ Z).filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
        T := S.T
        owner := S.owner
        xBar := fun v ↦ if v ∈ Z then 0 else S.xBar v
        yBar := fun e v ↦ if v ∈ Z then 0 else S.yBar e v }
    have hdisj_DZ : Disjoint S.D Z :=
      Finset.disjoint_left.2 fun v hvD hvZ ↦ (Finset.mem_sdiff.1 (Finset.mem_filter.1 hvZ).1).2 hvD
    have hZ_sub_W : Z ⊆ S.Wset := by
      intro v hvZ
      have hv := Finset.mem_filter.1 hvZ
      refine Finset.mem_sdiff.2 ⟨hv.1, fun hu ↦ ?_⟩
      linarith [hF.x_lb_U rfl v hu]
    have hund' : S'.undecided = S.undecided \ Z := by
      ext v; simp [S', IRState.mem_undecided, Finset.mem_sdiff, Finset.mem_union]
    have hW'_sub : S'.Wset ⊆ S.Wset := by
      intro w hw
      rw [IRState.Wset_eq_sdiff, hund', Finset.mem_sdiff] at hw
      have hw1 := Finset.mem_sdiff.1 hw.1
      refine Finset.mem_sdiff.2 ⟨hw1.1, fun hu ↦ ?_⟩
      exact hw.2 (Finset.mem_filter.2 ⟨hw.1, hF.x_lb_U rfl w hu⟩)
    have hyZ0 (e : Set V) (he : e ∈ S.remEdges) (v : V) (hvZ : v ∈ Z) (hve : v ∈ e) :
        y e v = 0 := by
      have hv := Finset.mem_filter.1 hvZ
      exact le_antisymm ((hF.coupling e he v hv.1 hve).trans hv.2.le)
        (hF.y_nonneg e he v hv.1 hve)
    have howned_Z (v : V) (hvZ : v ∈ Z) : S.ownedBy v = ∅ := by
      ext e
      simp only [IRState.mem_ownedBy, Finset.notMem_empty, iff_false, not_and]
      intro heT hown
      exact hV.owner_not_W e heT v hown (hZ_sub_W hvZ)
    have hU'_sub : S'.Uset ⊆ S'.undecided := by rw [hund']; exact Finset.filter_subset _ _
    have hV' : S'.Valid I isHard := by
      refine ⟨hU'_sub, hV.T_sub, hV.owner_mem,
        fun e he v hown hw' ↦ hV.owner_not_W e he v hown (hW'_sub hw'),
        hV.owned_card_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hh v hvD'
        rcases Finset.mem_union.1 hvD' with hvD | hvZ
        · have hnot : v ∉ Z := Finset.disjoint_left.1 hdisj_DZ hvD
          simpa [S', hnot] using hV.xBar_le_one hh v hvD
        · simp [S', hvZ]
      · intro v hvD' hx0
        rcases Finset.mem_union.1 hvD' with hvD | hvZ
        · have hnot : v ∉ Z := Finset.disjoint_left.1 hdisj_DZ hvD
          simp only [S', ite_eq_right hnot] at hx0
          exact hV.owned_zero_of_xBar_zero v hvD hx0
        · exact howned_Z v hvZ
      · intro e v; dsimp only [S']
        split_ifs
        · exact le_rfl
        · exact hV.yBar_nonneg e v
      · intro e v hor
        dsimp only [S']
        split_ifs with hvZ
        · rfl
        · refine hV.yBar_zero_outside e v ?_
          rcases hor with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr fun hvD ↦ h (Finset.mem_union_left _ hvD))
      · intro e he v hvD'
        dsimp only [S']
        split_ifs with hvZ
        · exact hinv_pos.le
        · exact hV.yBar_le_invF e he v ((Finset.mem_union.1 hvD').resolve_right hvZ)
      · intro e he v hvD'
        dsimp only [S']
        split_ifs with hvZ
        · exact Nat.cast_nonneg _
        · exact hV.yBar_le_xBar e he v ((Finset.mem_union.1 hvD').resolve_right hvZ)
      · intro v hvD'
        dsimp only [S']
        split_ifs with hvZ
        · simp
        · exact hV.yBar_cap v ((Finset.mem_union.1 hvD').resolve_right hvZ)
    -- Sums over `S'.undecided` and `S'.D` match those over `S.undecided` and `S.D`:
    have hsum_y_eq (e : Set V) (he : e ∈ S.remEdges) :
        ∑ v ∈ S'.incUndec e, y e v =
          ∑ v ∈ S.incUndec e, y e v := by
      have hsub : S'.incUndec e ⊆ S.incUndec e := fun v hv ↦ by
        rw [IRState.mem_incUndec, hund', Finset.mem_sdiff] at hv
        exact IRState.mem_incUndec.2 ⟨hv.1.1, hv.2⟩
      refine Finset.sum_subset hsub fun v hv hnot ↦ ?_
      rw [IRState.mem_incUndec] at hv hnot
      have hvZ : v ∈ Z := by
        by_contra h
        exact hnot ⟨by rw [hund']; exact Finset.mem_sdiff.2 ⟨hv.1, h⟩, hv.2⟩
      exact hyZ0 e he v hvZ hv.2
    have hsum_yBar_eq (e : Set V) :
        ∑ v ∈ S'.incDec e, S'.yBar e v =
          ∑ v ∈ S.incDec e, S.yBar e v := by
      have hfilt : S'.incDec e =
          (S.incDec e) ∪ (Z.filter fun v ↦ v ∈ e) := by
        ext v
        simp only [IRState.mem_incDec, Finset.mem_union, Finset.mem_filter, S']
        tauto
      have hdisj_e : Disjoint (S.incDec e) (Z.filter fun v ↦ v ∈ e) :=
        Finset.disjoint_left.2 fun v h1 h2 ↦
          Finset.disjoint_left.1 hdisj_DZ (IRState.mem_incDec.1 h1).1 (Finset.mem_filter.1 h2).1
      rw [hfilt, Finset.sum_union hdisj_e]
      have h0 : ∑ v ∈ Z.filter (fun v ↦ v ∈ e), S'.yBar e v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [S', (Finset.mem_filter.1 hv).1]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hnot : v ∉ Z := Finset.disjoint_left.1 hdisj_DZ (IRState.mem_incDec.1 hv).1
      simp [S', hnot]
    have hF' : S'.IsLPIRFeasible I isHard x y := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [hsum_y_eq e he, hsum_yBar_eq e]; exact hF.edge_cov e he
      · intro g
        have hL : ∑ e ∈ I.groupEdges g \ S'.T, ∑ v ∈ S'.incDec e, S'.yBar e v =
            ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v :=
          Finset.sum_congr rfl fun e _ ↦ hsum_yBar_eq e
        have hR : ∑ e ∈ I.groupEdges g \ S'.T, ∑ v ∈ S'.incUndec e, y e v =
            ∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, y e v :=
          Finset.sum_congr rfl fun e he ↦ hsum_y_eq e
            (Finset.mem_sdiff.2
              ⟨I.mem_edgeFinset.2 (I.mem_groupEdges.1 (Finset.mem_sdiff.1 he).1).1,
                (Finset.mem_sdiff.1 he).2⟩)
        rw [hL, hR]; exact hF.group_cov g
      · intro e he v hv hve
        rw [hund'] at hv
        exact hF.coupling e he v (Finset.mem_sdiff.1 hv).1 hve
      · intro v hv
        rw [hund'] at hv
        exact hF.cap v (Finset.mem_sdiff.1 hv).1
      · intro v hv
        rw [hund'] at hv
        exact hF.x_nonneg v (Finset.mem_sdiff.1 hv).1
      · intro _ u hu; exact (Finset.mem_filter.1 hu).2
      · intro _ w hw
        rw [IRState.Wset_eq_sdiff, hund', Finset.mem_sdiff] at hw
        exact le_of_not_ge fun h ↦ hw.2 (Finset.mem_filter.2 ⟨hw.1, h⟩)
      · intro hh v hv
        rw [hund'] at hv
        exact hF.x_ub_hard hh v (Finset.mem_sdiff.1 hv).1
      · intro e he v hv hve
        rw [hund'] at hv
        exact hF.y_nonneg e he v (Finset.mem_sdiff.1 hv).1 hve
    have hcost : S'.fixedCost + (I.rank : ℝ) * S'.fracObj x =
        S.fixedCost + (I.rank : ℝ) * S.fracObj x := by
      have hfix : S'.fixedCost = S.fixedCost := by
        simp only [IRState.fixedCost_eq_sum, S', Finset.sum_union hdisj_DZ]
        have h0 : ∑ v ∈ Z, I.weight v * ((if v ∈ Z then 0 else S.xBar v : ℕ) : ℝ) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [hv]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hnot : v ∉ Z := Finset.disjoint_left.1 hdisj_DZ hv
        simp [hnot]
      have hfrac : S'.fracObj x = S.fracObj x := by
        simp only [IRState.fracObj_eq_sum, hund']
        exact Finset.sum_subset Finset.sdiff_subset fun v hv hnot ↦ by
          have hvZ : v ∈ Z := by
            by_contra h; exact hnot (Finset.mem_sdiff.2 ⟨hv, h⟩)
          simp [(Finset.mem_filter.1 hvZ).2]
      rw [hfix, hfrac]
    refine ⟨hV', hF', hcost, ?_, Finset.subset_union_left, ?_, ?_⟩
    · have hcard : S'.D.card = S.D.card + Z.card := Finset.card_union_of_disjoint hdisj_DZ
      have hpos : 0 < Z.card := Finset.card_pos.2 hZ
      dsimp only [S'] at hcard ⊢
      omega
    · intro v hvD
      have hnot : v ∉ Z := Finset.disjoint_left.1 hdisj_DZ hvD
      simp [S', hnot]
    · intro u hu hge
      refine Or.inl (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hu, fun huZ ↦ ?_⟩, hge⟩)
      linarith [(Finset.mem_filter.1 huZ).2]
  · -- `Z = ∅`: check tight edge branch
    rw [dite_eq_right hZ]
    by_cases hT : ∃ e ∈ S.remEdges, ∃ u ∈ S.undecided,
        (I.rank : ℝ)⁻¹ ≤ x u ∧ u ∈ e ∧ y e u = x u
    · -- Branch 2: assign tight edge `(e₀, u₀)` to `T`
      rw [dite_eq_left hT]
      set e₀ := hT.choose
      have he₀_rem : e₀ ∈ S.remEdges := hT.choose_spec.1
      set u₀ := hT.choose_spec.2.choose
      have hu₀_und : u₀ ∈ S.undecided := hT.choose_spec.2.choose_spec.1
      have hu₀_ge : (I.rank : ℝ)⁻¹ ≤ x u₀ := hT.choose_spec.2.choose_spec.2.1
      have hu₀_in : u₀ ∈ e₀ := hT.choose_spec.2.choose_spec.2.2.1
      have hu₀_tight : y e₀ u₀ = x u₀ := hT.choose_spec.2.choose_spec.2.2.2
      have he₀_notT : e₀ ∉ S.T := (Finset.mem_sdiff.1 he₀_rem).2
      have he₀_E : e₀ ∈ I.edgeFinset := (Finset.mem_sdiff.1 he₀_rem).1
      set S' : IRState I :=
        { D := S.D
          Uset := S.undecided.filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
          T := insert e₀ S.T
          owner := fun e ↦ if e = e₀ then some u₀ else S.owner e
          xBar := S.xBar
          yBar := S.yBar }
      have hrem' : S'.remEdges = S.remEdges.erase e₀ := by
        ext e
        simp only [S', IRState.mem_remEdges, Finset.mem_erase, Finset.mem_insert]
        tauto
      have howned'_u₀ : S'.ownedBy u₀ = insert e₀ (S.ownedBy u₀) := by
        ext e
        simp only [S', IRState.mem_ownedBy, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | heT, hown⟩
          · exact Or.inl rfl
          · by_cases heq : e = e₀
            · exact Or.inl heq
            · rw [ite_eq_right heq] at hown; exact Or.inr ⟨heT, hown⟩
        · rintro (rfl | ⟨heT, hown⟩)
          · simp
          · refine ⟨Or.inr heT, ?_⟩
            have hne : e ≠ e₀ := fun h ↦ he₀_notT (h ▸ heT)
            rwa [ite_eq_right hne]
      have howned'_ne {v : V} (hv : v ≠ u₀) : S'.ownedBy v = S.ownedBy v := by
        ext e
        simp only [S', IRState.mem_ownedBy, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | heT, hown⟩
          · simp only [↓reduceIte, Option.some.injEq] at hown
            exact absurd hown.symm hv
          · have hne : e ≠ e₀ := fun h ↦ he₀_notT (h ▸ heT)
            rw [ite_eq_right hne] at hown
            exact ⟨heT, hown⟩
        · rintro ⟨heT, hown⟩
          have hne : e ≠ e₀ := fun h ↦ he₀_notT (h ▸ heT)
          exact ⟨Or.inr heT, by rwa [ite_eq_right hne]⟩
      -- Key capacity check: `(S.ownedBy u₀).card + 1 ≤ I.cap u₀`!
      have hcap_u₀_lt : (S.ownedBy u₀).card + 1 ≤ I.cap u₀ := by
        have hcap := hF.cap u₀ hu₀_und
        have hle_sum : x u₀ ≤ ∑ e ∈ S.remInc u₀, y e u₀ := by
          rw [← hu₀_tight]
          exact Finset.single_le_sum
            (fun e he ↦ hF.y_nonneg e (Finset.mem_filter.1 he).1 u₀ hu₀_und
              (Finset.mem_filter.1 he).2)
            (Finset.mem_filter.2 ⟨he₀_rem, hu₀_in⟩)
        have hmul : (1 : ℝ) * x u₀ ≤ ((I.cap u₀ - (S.ownedBy u₀).card : ℕ) : ℝ) * x u₀ := by
          linarith
        have hpos : 0 < x u₀ := hinv_pos.trans_le hu₀_ge
        have h1le : (1 : ℝ) ≤ ((I.cap u₀ - (S.ownedBy u₀).card : ℕ) : ℝ) :=
          le_of_mul_le_mul_right hmul hpos
        have h1nat : 1 ≤ I.cap u₀ - (S.ownedBy u₀).card := by exact_mod_cast h1le
        have hle_old := hV.owned_card_le u₀
        omega
      have hW'_sub : S'.Wset ⊆ S.Wset := by
        intro w hw
        rw [IRState.Wset_eq_sdiff, Finset.mem_sdiff] at hw
        refine Finset.mem_sdiff.2 ⟨hw.1, fun hu ↦ ?_⟩
        exact hw.2 (Finset.mem_filter.2 ⟨hw.1, hF.x_lb_U rfl w hu⟩)
      have hV' : S'.Valid I isHard := by
        refine ⟨Finset.filter_subset _ _, Finset.insert_subset he₀_E hV.T_sub, ?_, ?_, ?_,
          hV.xBar_le_one, ?_, hV.yBar_nonneg, hV.yBar_zero_outside, ?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | heT
          · exact ⟨u₀, hu₀_in, by simp [S']⟩
          · have hne : e ≠ e₀ := fun h ↦ he₀_notT (h ▸ heT)
            obtain ⟨v, hve, hown⟩ := hV.owner_mem e heT
            exact ⟨v, hve, by simpa [S', hne] using hown⟩
        · intro e he v hown hw'
          rcases Finset.mem_insert.1 he with rfl | heT
          · simp only [S', ↓reduceIte, Option.some.injEq] at hown
            subst hown
            exact (Finset.mem_sdiff.1 hw').2 (Finset.mem_filter.2 ⟨hu₀_und, hu₀_ge⟩)
          · have hne : e ≠ e₀ := fun h ↦ he₀_notT (h ▸ heT)
            simp only [S', ite_eq_right hne] at hown
            exact hV.owner_not_W e heT v hown (hW'_sub hw')
        · intro v
          by_cases hv : v = u₀
          · subst hv
            rw [howned'_u₀, Finset.card_insert_of_notMem fun h ↦
              he₀_notT (IRState.mem_ownedBy.1 h).1]
            exact hcap_u₀_lt
          · rw [howned'_ne hv]; exact hV.owned_card_le v
        · intro v hvD hx0
          have hv_ne : v ≠ u₀ := fun h ↦ (Finset.mem_sdiff.1 hu₀_und).2 (h ▸ hvD)
          rw [howned'_ne hv_ne]
          exact hV.owned_zero_of_xBar_zero v hvD hx0
        · intro e he v hvD
          rw [hrem'] at he
          exact hV.yBar_le_invF e (Finset.mem_of_mem_erase he) v hvD
        · intro e he v hvD
          rw [hrem'] at he
          exact hV.yBar_le_xBar e (Finset.mem_of_mem_erase he) v hvD
        · intro v hvD
          have hv_ne : v ≠ u₀ := fun h ↦ (Finset.mem_sdiff.1 hu₀_und).2 (h ▸ hvD)
          rw [howned'_ne hv_ne, hrem']
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun e _ _ ↦ hV.yBar_nonneg e v).trans (hV.yBar_cap v hvD)
      have hF' : S'.IsLPIRFeasible I isHard x y := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he; rw [hrem'] at he; exact hF.edge_cov e (Finset.mem_of_mem_erase he)
        · intro g
          by_cases hg : I.group e₀ = g
          · have he₀_g : e₀ ∈ I.groupEdges g := I.mem_groupEdges.2 ⟨I.mem_edgeFinset.1 he₀_E, hg⟩
            have he₀_gsdiff : e₀ ∈ I.groupEdges g \ S.T := Finset.mem_sdiff.2 ⟨he₀_g, he₀_notT⟩
            have hinter : (I.groupEdges g ∩ S'.T).card = (I.groupEdges g ∩ S.T).card + 1 := by
              have heq : I.groupEdges g ∩ S'.T = insert e₀ (I.groupEdges g ∩ S.T) := by
                ext e; simp only [S', Finset.mem_inter, Finset.mem_insert]
                constructor
                · rintro ⟨heg, rfl | heT⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨heg, heT⟩
                · rintro (rfl | ⟨heg, heT⟩)
                  · exact ⟨he₀_g, Or.inl rfl⟩
                  · exact ⟨heg, Or.inr heT⟩
              rw [heq, Finset.card_insert_of_notMem fun h ↦ he₀_notT (Finset.mem_inter.1 h).2]
            have hsdiff : I.groupEdges g \ S'.T = (I.groupEdges g \ S.T).erase e₀ := by
              ext e; simp [S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
            have hcov0 := hF.edge_cov e₀ he₀_rem
            have hgrp := hF.group_cov g
            have hsplit1 : ∑ e ∈ I.groupEdges g \ S.T,
                ∑ v ∈ S.incDec e, S.yBar e v =
                (∑ v ∈ S.incDec e₀, S.yBar e₀ v) +
                ∑ e ∈ (I.groupEdges g \ S.T).erase e₀,
                  ∑ v ∈ S.incDec e, S.yBar e v :=
              (Finset.add_sum_erase _ _ he₀_gsdiff).symm
            have hsplit2 : ∑ e ∈ I.groupEdges g \ S.T,
                ∑ v ∈ S.incUndec e, y e v =
                (∑ v ∈ S.incUndec e₀, y e₀ v) +
                ∑ e ∈ (I.groupEdges g \ S.T).erase e₀,
                  ∑ v ∈ S.incUndec e, y e v :=
              (Finset.add_sum_erase _ _ he₀_gsdiff).symm
            rw [hinter, hsdiff]
            have hincU : ∀ e, S'.incUndec e = S.incUndec e := fun _ ↦ rfl
            have hincD : ∀ e, S'.incDec e = S.incDec e := fun _ ↦ rfl
            have hyB : ∀ e v, S'.yBar e v = S.yBar e v := fun _ _ ↦ rfl
            simp only [hincU, hincD, hyB]
            push_cast
            linarith
          · have he₀_notg : e₀ ∉ I.groupEdges g := fun h ↦ hg (I.mem_groupEdges.1 h).2
            have hinter : I.groupEdges g ∩ S'.T = I.groupEdges g ∩ S.T := by
              ext e; simp only [S', Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left fun heq ↦ he₀_notg (heq ▸ h1)⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
            have hsdiff : I.groupEdges g \ S'.T = I.groupEdges g \ S.T := by
              ext e; simp only [S', Finset.mem_sdiff, Finset.mem_insert, not_or]
              exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ he₀_notg (heq ▸ h1), h2⟩⟩
            rw [hinter, hsdiff]; exact hF.group_cov g
        · intro e he v hv hve
          rw [hrem'] at he; exact hF.coupling e (Finset.mem_of_mem_erase he) v hv hve
        · intro v hv
          by_cases hvu : v = u₀
          · subst hvu
            have hfilt : S'.remInc u₀ = (S.remInc u₀).erase e₀ := by
              ext e
              simp only [IRState.mem_remInc, hrem', Finset.mem_erase]
              tauto
            have hsum_er : y e₀ u₀ + ∑ e ∈ (S.remInc u₀).erase e₀, y e u₀ =
                ∑ e ∈ S.remInc u₀, y e u₀ :=
              Finset.add_sum_erase (S.remInc u₀) (fun e ↦ y e u₀)
                (IRState.mem_remInc.2 ⟨he₀_rem, hu₀_in⟩)
            have hcard_ow : (S'.ownedBy u₀).card = (S.ownedBy u₀).card + 1 := by
              rw [howned'_u₀, Finset.card_insert_of_notMem fun h ↦
                he₀_notT (IRState.mem_ownedBy.1 h).1]
            have hsub_cast : ((I.cap u₀ - (S'.ownedBy u₀).card : ℕ) : ℝ) =
                ((I.cap u₀ - (S.ownedBy u₀).card : ℕ) : ℝ) - 1 := by
              rw [hcard_ow]
              have h1 : I.cap u₀ - ((S.ownedBy u₀).card + 1) + 1 =
                  I.cap u₀ - (S.ownedBy u₀).card := by omega
              have h2 : ((I.cap u₀ - ((S.ownedBy u₀).card + 1) : ℕ) : ℝ) + 1 =
                  ((I.cap u₀ - (S.ownedBy u₀).card : ℕ) : ℝ) := by exact_mod_cast h1
              linarith
            rw [hfilt, hsub_cast]
            have hcap := hF.cap u₀ hu₀_und
            linarith
          · rw [howned'_ne hvu]
            have hsub : S'.remInc v ⊆ S.remInc v := fun e he ↦ by
              rw [IRState.mem_remInc, hrem'] at he
              exact IRState.mem_remInc.2 ⟨Finset.mem_of_mem_erase he.1, he.2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
              hF.y_nonneg e (IRState.mem_remInc.1 he).1 v hv (IRState.mem_remInc.1 he).2).trans
              (hF.cap v hv)
        · intro v hv; exact hF.x_nonneg v hv
        · intro _ u hu; exact (Finset.mem_filter.1 hu).2
        · intro _ w hw
          rw [IRState.Wset_eq_sdiff, Finset.mem_sdiff] at hw
          exact le_of_not_ge fun h ↦ hw.2 (Finset.mem_filter.2 ⟨hw.1, h⟩)
        · intro hh v hv; exact hF.x_ub_hard hh v hv
        · intro e he v hv hve
          rw [hrem'] at he; exact hF.y_nonneg e (Finset.mem_of_mem_erase he) v hv hve
      refine ⟨hV', hF', rfl, ?_, Subset.rfl, fun _ _ ↦ rfl,
        fun u hu hge ↦ Or.inl (Finset.mem_filter.2 ⟨hu, hge⟩)⟩
      have hcard : S'.T.card = S.T.card + 1 := Finset.card_insert_of_notMem he₀_notT
      dsimp only [S'] at hcard ⊢
      omega
    · -- Neither `Z` nor tight edge: `Ueq` MUST be nonempty since `¬ S.IsTerminating`!
      rw [dite_eq_right hT]
      have hUeq : Ueq.Nonempty := by
        by_contra hemp
        apply hnot
        refine ⟨fun v hv hx0 ↦ hZ ⟨v, Finset.mem_filter.2 ⟨hv, hx0⟩⟩,
          fun v hv hxeq ↦ hemp ⟨v, Finset.mem_filter.2 ⟨hv, hxeq⟩⟩,
          fun u hu hge e he hue hyeq ↦ hT ⟨e, he, u, hu, hge, hue, hyeq⟩⟩
      rw [dite_eq_left hUeq]
      set S' : IRState I :=
        { D := S.D ∪ Ueq
          Uset := (S.undecided \ Ueq).filter fun v ↦ (I.rank : ℝ)⁻¹ ≤ x v
          T := S.T
          owner := S.owner
          xBar := fun v ↦ if v ∈ Ueq then 1 else S.xBar v
          yBar := fun e v ↦ if v ∈ Ueq ∧ e ∈ S.remEdges ∧ v ∈ e then y e v else S.yBar e v }
      have hdisj_DU : Disjoint S.D Ueq :=
        Finset.disjoint_left.2 fun v hvD hvU ↦
          (Finset.mem_sdiff.1 (Finset.mem_filter.1 hvU).1).2 hvD
      have hund' : S'.undecided = S.undecided \ Ueq := by
        ext v; simp [S', IRState.mem_undecided, Finset.mem_sdiff, Finset.mem_union]
      have hW'_sub : S'.Wset ⊆ S.Wset := by
        intro w hw
        rw [IRState.Wset_eq_sdiff, hund', Finset.mem_sdiff] at hw
        have hw1 := Finset.mem_sdiff.1 hw.1
        refine Finset.mem_sdiff.2 ⟨hw1.1, fun hu ↦ ?_⟩
        exact hw.2 (Finset.mem_filter.2 ⟨hw.1, hF.x_lb_U rfl w hu⟩)
      have hU'_sub : S'.Uset ⊆ S'.undecided := by rw [hund']; exact Finset.filter_subset _ _
      have hV' : S'.Valid I isHard := by
        refine ⟨hU'_sub, hV.T_sub, hV.owner_mem,
          fun e he v hown hw' ↦ hV.owner_not_W e he v hown (hW'_sub hw'),
          hV.owned_card_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hh v hvD'
          rcases Finset.mem_union.1 hvD' with hvD | hvU
          · have hnot : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU hvD
            simpa [S', hnot] using hV.xBar_le_one hh v hvD
          · simp [S', hvU]
        · intro v hvD' hx0
          rcases Finset.mem_union.1 hvD' with hvD | hvU
          · have hnot : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU hvD
            simp only [S', ite_eq_right hnot] at hx0
            exact hV.owned_zero_of_xBar_zero v hvD hx0
          · simp [S', hvU] at hx0
        · intro e v
          dsimp only [S']
          split_ifs with h
          · exact hF.y_nonneg e h.2.1 v (Finset.mem_filter.1 h.1).1 h.2.2
          · exact hV.yBar_nonneg e v
        · intro e v hor
          dsimp only [S']
          split_ifs with h
          · exfalso
            rcases hor with hE | hve | hvD'
            · exact hE (I.mem_edgeFinset.1 (Finset.mem_sdiff.1 h.2.1).1)
            · exact hve h.2.2
            · exact hvD' (Finset.mem_union_right _ h.1)
          · refine hV.yBar_zero_outside e v ?_
            rcases hor with hE | hve | hvD'
            · exact Or.inl hE
            · exact Or.inr (Or.inl hve)
            · exact Or.inr (Or.inr fun hvD ↦ hvD' (Finset.mem_union_left _ hvD))
        · intro e he v hvD'
          dsimp only [S']
          split_ifs with h
          · have hxv : x v = (I.rank : ℝ)⁻¹ := (Finset.mem_filter.1 h.1).2
            exact (hF.coupling e he v (Finset.mem_filter.1 h.1).1 h.2.2).trans hxv.le
          · rcases Finset.mem_union.1 hvD' with hvD | hvU
            · exact hV.yBar_le_invF e he v hvD
            · have hnotD : v ∉ S.D := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hvU).1).2
              rw [hV.yBar_zero_outside e v (Or.inr (Or.inr hnotD))]
              exact hinv_pos.le
        · intro e he v hvD'
          by_cases hvU : v ∈ Ueq
          · have hnotD : v ∉ S.D := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hvU).1).2
            have hxv : x v = (I.rank : ℝ)⁻¹ := (Finset.mem_filter.1 hvU).2
            by_cases hve : v ∈ e
            · have heS : e ∈ S.remEdges := he
              simp only [S', hvU, heS, hve, and_self, ↓reduceIte, Nat.cast_one]
              exact ((hF.coupling e heS v (Finset.mem_filter.1 hvU).1 hve).trans hxv.le).trans
                hinv_le_one
            · simp only [S', hvU, hve, and_false, ↓reduceIte, Nat.cast_one]
              rw [hV.yBar_zero_outside e v (Or.inr (Or.inr hnotD))]
              exact zero_le_one
          · have hvD : v ∈ S.D := (Finset.mem_union.1 hvD').resolve_right hvU
            simp only [S', hvU, false_and, ↓reduceIte]
            exact hV.yBar_le_xBar e he v hvD
        · intro v hvD'
          have hrem_eq : S'.remEdges = S.remEdges := rfl
          have hown_eq : S'.ownedBy v = S.ownedBy v := rfl
          rw [hrem_eq, hown_eq]
          rcases Finset.mem_union.1 hvD' with hvD | hvU
          · have hnotU : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU hvD
            simpa [S', hnotU] using hV.yBar_cap v hvD
          · have hv_und : v ∈ S.undecided := (Finset.mem_filter.1 hvU).1
            have hxv : x v = (I.rank : ℝ)⁻¹ := (Finset.mem_filter.1 hvU).2
            have hnotD : v ∉ S.D := (Finset.mem_sdiff.1 hv_und).2
            have hsum_eq : ∑ e ∈ S.remEdges, S'.yBar e v =
                ∑ e ∈ S.remInc v, y e v := by
              rw [IRState.sum_remInc]
              refine Finset.sum_congr rfl fun e he ↦ ?_
              dsimp only [S']
              by_cases hve : v ∈ e
              · simp [hvU, he, hve]
              · simp [hve, hV.yBar_zero_outside e v (Or.inr (Or.inr hnotD))]
            rw [hsum_eq]
            simp only [S', hvU, ↓reduceIte, Nat.cast_one, mul_one]
            have hcap := hF.cap v hv_und
            rw [hxv] at hcap
            exact hcap.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hinv_le_one)
      -- Total coverage on every `e ∈ S.remEdges` is preserved identically!
      have hcov_sum_eq (e : Set V) (he : e ∈ S.remEdges) :
          (∑ v ∈ S'.incUndec e, y e v) +
            (∑ v ∈ S'.incDec e, S'.yBar e v) =
          (∑ v ∈ S.incUndec e, y e v) +
            (∑ v ∈ S.incDec e, S.yBar e v) := by
        have h1 : S.incUndec e =
            (S'.incUndec e) ∪ (Ueq.filter fun v ↦ v ∈ e) := by
          ext v
          simp only [IRState.mem_incUndec, Finset.mem_union, Finset.mem_filter, hund',
            Finset.mem_sdiff]
          constructor
          · rintro ⟨hv, hve⟩
            by_cases h : v ∈ Ueq
            · exact Or.inr ⟨h, hve⟩
            · exact Or.inl ⟨⟨hv, h⟩, hve⟩
          · rintro (⟨⟨hv, _⟩, hve⟩ | ⟨hvU, hve⟩)
            · exact ⟨hv, hve⟩
            · exact ⟨(Finset.mem_filter.1 hvU).1, hve⟩
        have h2 : S'.incDec e =
            (S.incDec e) ∪ (Ueq.filter fun v ↦ v ∈ e) := by
          ext v
          simp only [IRState.mem_incDec, Finset.mem_union, Finset.mem_filter, S']
          tauto
        have hd1 : Disjoint (S'.incUndec e) (Ueq.filter fun v ↦ v ∈ e) :=
          Finset.disjoint_left.2 fun v h1 h2 ↦ by
            have := (IRState.mem_incUndec.1 h1).1
            rw [hund', Finset.mem_sdiff] at this
            exact this.2 (Finset.mem_filter.1 h2).1
        have hd2 : Disjoint (S.incDec e) (Ueq.filter fun v ↦ v ∈ e) :=
          Finset.disjoint_left.2 fun v h1 h2 ↦
            Finset.disjoint_left.1 hdisj_DU (IRState.mem_incDec.1 h1).1 (Finset.mem_filter.1 h2).1
        rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
        have hU_eq : ∑ v ∈ Ueq.filter (fun v ↦ v ∈ e), S'.yBar e v =
            ∑ v ∈ Ueq.filter (fun v ↦ v ∈ e), y e v :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [Finset.mem_filter] at hv; simp [S', hv.1, he, hv.2]
        have hD_eq : ∑ v ∈ S.incDec e, S'.yBar e v =
            ∑ v ∈ S.incDec e, S.yBar e v :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hnotU : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU (IRState.mem_incDec.1 hv).1
            simp [S', hnotU]
        rw [hU_eq, hD_eq]; ring
      have hF' : S'.IsLPIRFeasible I isHard x y := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he; linarith [hF.edge_cov e he, hcov_sum_eq e he]
        · intro g
          have hsum_eq :
              (∑ e ∈ I.groupEdges g \ S'.T, ∑ v ∈ S'.incUndec e, y e v) +
              (∑ e ∈ I.groupEdges g \ S'.T, ∑ v ∈ S'.incDec e, S'.yBar e v) =
              (∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, y e v) +
              (∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e he ↦ hcov_sum_eq e ?_
            rw [Finset.mem_sdiff] at he
            exact Finset.mem_sdiff.2 ⟨I.mem_edgeFinset.2 (I.mem_groupEdges.1 he.1).1, he.2⟩
          have hgrp := hF.group_cov g
          have hTeq : S'.T = S.T := rfl
          rw [hTeq] at hsum_eq ⊢
          linarith
        · intro e he v hv hve
          rw [hund'] at hv; exact hF.coupling e he v (Finset.mem_sdiff.1 hv).1 hve
        · intro v hv
          rw [hund'] at hv; exact hF.cap v (Finset.mem_sdiff.1 hv).1
        · intro v hv
          rw [hund'] at hv; exact hF.x_nonneg v (Finset.mem_sdiff.1 hv).1
        · intro _ u hu; exact (Finset.mem_filter.1 hu).2
        · intro _ w hw
          rw [IRState.Wset_eq_sdiff, hund', Finset.mem_sdiff] at hw
          exact le_of_not_ge fun h ↦ hw.2 (Finset.mem_filter.2 ⟨hw.1, h⟩)
        · intro hh v hv
          rw [hund'] at hv; exact hF.x_ub_hard hh v (Finset.mem_sdiff.1 hv).1
        · intro e he v hv hve
          rw [hund'] at hv; exact hF.y_nonneg e he v (Finset.mem_sdiff.1 hv).1 hve
      have hcost : S'.fixedCost + (I.rank : ℝ) * S'.fracObj x =
          S.fixedCost + (I.rank : ℝ) * S.fracObj x := by
        have hfix : S'.fixedCost = S.fixedCost + ∑ v ∈ Ueq, I.weight v := by
          simp only [IRState.fixedCost_eq_sum, S', Finset.sum_union hdisj_DU]
          congr 1
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hnotU : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU hv
            simp [hnotU]
          · refine Finset.sum_congr rfl fun v hv ↦ by simp [hv]
        have hfrac : S.fracObj x = S'.fracObj x + (I.rank : ℝ)⁻¹ * ∑ v ∈ Ueq, I.weight v := by
          have hunion : S'.undecided ∪ Ueq = S.undecided := by
            rw [hund']; exact Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
          have hdisj : Disjoint S'.undecided Ueq := by
            rw [hund']; exact Finset.sdiff_disjoint
          simp only [IRState.fracObj_eq_sum]
          rw [← hunion, Finset.sum_union hdisj, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [(Finset.mem_filter.1 hv).2]; ring
        rw [hfix, hfrac]
        have hmul : (I.rank : ℝ) * (I.rank : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hf_pos.ne'
        calc S.fixedCost + ∑ v ∈ Ueq, I.weight v + (I.rank : ℝ) * S'.fracObj x
            = S.fixedCost + (I.rank : ℝ) * S'.fracObj x +
                ((I.rank : ℝ) * (I.rank : ℝ)⁻¹) * ∑ v ∈ Ueq, I.weight v := by rw [hmul]; ring
          _ = S.fixedCost + (I.rank : ℝ) * (S'.fracObj x +
                (I.rank : ℝ)⁻¹ * ∑ v ∈ Ueq, I.weight v) := by ring
      refine ⟨hV', hF', hcost, ?_, Finset.subset_union_left, ?_, ?_⟩
      · have hcard : S'.D.card = S.D.card + Ueq.card := Finset.card_union_of_disjoint hdisj_DU
        have hpos : 0 < Ueq.card := Finset.card_pos.2 hUeq
        dsimp only [S'] at hcard ⊢
        omega
      · intro v hvD
        have hnotU : v ∉ Ueq := Finset.disjoint_left.1 hdisj_DU hvD
        simp [S', hnotU]
      · intro u hu hge
        by_cases huU : u ∈ Ueq
        · exact Or.inr ⟨Finset.mem_union_right _ huU, by simp [S', huU]⟩
        · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hu, huU⟩, hge⟩)

/-- Final integral vertex multiplicity vector `x̄` produced by Algorithm 1 (`main.tex:465-469`):
keeps `S.xBar v` on decided vertices `v ∈ S.D` and rounds `⌈x v⌉₊` on `v ∈ V \ D`. -/
@[expose] noncomputable def irFinalX (S : IRState I) (x : V → ℝ) (v : V) : ℕ :=
  if v ∈ S.D then S.xBar v else Nat.ceil (x v)

omit [Fintype V] in
theorem irFinalX_of_mem_D (S : IRState I) (x : V → ℝ) {v : V} (hv : v ∈ S.D) :
    irFinalX S x v = S.xBar v :=
  ite_eq_left hv

omit [Fintype V] in
theorem irFinalX_of_notMem_D (S : IRState I) (x : V → ℝ) {v : V} (hv : v ∉ S.D) :
    irFinalX S x v = Nat.ceil (x v) :=
  ite_eq_right hv

/-- **Unified Lemma `lem:fes` (`main.tex:491-512`)**: for any valid state `S` and feasible
`LP-IR(S)` solution `(x, y)`, the rounded integral vector `irFinalX S x` extends to a feasible
fractional C-PVC solution (and hence, via `lem_flow_integral_rounding`, to a feasible integral
combinatorial solution `sol` with `sol.x = irFinalX S x`), preserving hard capacities when
`isHard = true` and zeroing out any initially forbidden vertices `D₀`. -/
theorem lem_fes_general (S : IRState I) (isHard : Bool) (hRank : 1 ≤ I.rank)
    (hV : S.Valid I isHard) {x : V → ℝ} {y : Set V → V → ℝ}
    (hF : S.IsLPIRFeasible I isHard x y) :
    (∃ yhat : Set V → V → ℝ, I.IsFracFeasible (fun v ↦ (irFinalX S x v : ℝ)) yhat) ∧
    (isHard = true → ∀ v : V, irFinalX S x v ≤ 1) ∧
    (∃ sol : CPVCSolution V,
      (edmondsKarpFlowRound I (irFinalX S x)).1 = some sol ∧
      I.IsSoftFeasibleSol sol ∧
      (isHard = true → I.IsHardFeasibleSol sol) ∧
      sol.x = irFinalX S x) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  have hinv_le_one : (I.rank : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hRank)
  let xbar := irFinalX S x
  let yhat (e : Set V) (v : V) : ℝ :=
    if e ∈ S.T then
      if S.owner e = some v then 1 else 0
    else if e ∈ S.remEdges ∧ v ∈ e then
      if v ∈ S.D then S.yBar e v else y e v
    else 0
  have hx_ge_one_of_owned (v : V) (e : Set V) (heT : e ∈ S.T) (hown : S.owner e = some v) :
      1 ≤ xbar v := by
    dsimp only [xbar, irFinalX]
    by_cases hvD : v ∈ S.D
    · rw [ite_eq_left hvD]
      by_contra h0
      have hbar0 : S.xBar v = 0 := by omega
      have hemp := hV.owned_zero_of_xBar_zero v hvD hbar0
      have hmem : e ∈ S.ownedBy v := Finset.mem_filter.2 ⟨heT, hown⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty e hmem
    · rw [ite_eq_right hvD]
      have hv_und : v ∈ S.undecided := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvD⟩
      have hvU : v ∈ S.Uset := by
        by_contra hnotU
        exact hV.owner_not_W e heT v hown (Finset.mem_sdiff.2 ⟨hv_und, hnotU⟩)
      have hpos : 0 < x v := hinv_pos.trans_le (hF.x_lb_U rfl v hvU)
      exact Nat.ceil_pos.2 hpos
  have hfrac : I.IsFracFeasible (fun v ↦ (xbar v : ℝ)) yhat := by
    refine ⟨fun v ↦ Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e v
      dsimp only [yhat]
      split_ifs with h1 h2 h3 h4
      · exact zero_le_one
      · exact le_rfl
      · exact hV.yBar_nonneg e v
      · exact hF.y_nonneg e h3.1 v (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h4⟩) h3.2
      · exact le_rfl
    · intro e v hor
      dsimp only [yhat]
      split_ifs with h1 h2 h3 h4
      · exfalso
        rcases hor with hE | hve
        · exact hE (I.mem_edgeFinset.1 (hV.T_sub h1))
        · obtain ⟨u, hue, hown⟩ := hV.owner_mem e h1
          rw [h2] at hown; injection hown with huv
          exact hve (huv ▸ hue)
      · rfl
      · exfalso
        rcases hor with hE | hve
        · exact hE (I.mem_edgeFinset.1 (Finset.mem_sdiff.1 h3.1).1)
        · exact hve h3.2
      · exfalso
        rcases hor with hE | hve
        · exact hE (I.mem_edgeFinset.1 (Finset.mem_sdiff.1 h3.1).1)
        · exact hve h3.2
      · rfl
    · intro e heE
      by_cases heT : e ∈ S.T
      · obtain ⟨u, _, hown⟩ := hV.owner_mem e heT
        have hsum : ∑ v : V, yhat e v = 1 := by
          rw [Finset.sum_eq_single u]
          · simp [yhat, heT, hown]
          · intro v _ hne; simp [yhat, heT, hown, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsum]
      · have heRem : e ∈ S.remEdges := Finset.mem_sdiff.2 ⟨I.mem_edgeFinset.2 heE, heT⟩
        have hsum : ∑ v : V, yhat e v =
            (∑ v ∈ S.incUndec e, y e v) +
            (∑ v ∈ S.incDec e, S.yBar e v) := by
          have hunion : S.undecided ∪ S.D = Finset.univ :=
            Finset.sdiff_union_of_subset (subset_univ _)
          have hdisj_u : Disjoint S.undecided S.D := Finset.sdiff_disjoint
          rw [← hunion, Finset.sum_union hdisj_u]
          congr 1
          · rw [IRState.sum_incUndec]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hnotD : v ∉ S.D := (Finset.mem_sdiff.1 hv).2
            by_cases hve : v ∈ e <;> simp [yhat, heT, heRem, hve, hnotD]
          · rw [IRState.sum_incDec]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            by_cases hve : v ∈ e <;> simp [yhat, heT, heRem, hve, hv]
        rw [hsum]
        linarith [hF.edge_cov e heRem]
    · intro g
      have hpart : I.groupEdges g = (I.groupEdges g ∩ S.T) ∪ (I.groupEdges g \ S.T) := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj_g : Disjoint (I.groupEdges g ∩ S.T) (I.groupEdges g \ S.T) :=
        Finset.disjoint_left.2 fun e h1 h2 ↦ (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
      rw [hpart, Finset.sum_union hdisj_g]
      have hT_sum : ∑ e ∈ I.groupEdges g ∩ S.T, ∑ v : V, yhat e v =
          ((I.groupEdges g ∩ S.T).card : ℝ) := by
        have h1 : ∀ e ∈ I.groupEdges g ∩ S.T, ∑ v : V, yhat e v = 1 := by
          intro e he
          have heT : e ∈ S.T := (Finset.mem_inter.1 he).2
          obtain ⟨u, _, hown⟩ := hV.owner_mem e heT
          rw [Finset.sum_eq_single u]
          · simp [yhat, heT, hown]
          · intro v _ hne; simp [yhat, heT, hown, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hR_sum : ∑ e ∈ I.groupEdges g \ S.T, ∑ v : V, yhat e v =
          (∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incUndec e, y e v) +
          (∑ e ∈ I.groupEdges g \ S.T, ∑ v ∈ S.incDec e, S.yBar e v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he' := Finset.mem_sdiff.1 he
        have heRem : e ∈ S.remEdges :=
          Finset.mem_sdiff.2 ⟨I.mem_edgeFinset.2 (I.mem_groupEdges.1 he'.1).1, he'.2⟩
        have hunion : S.undecided ∪ S.D = Finset.univ :=
          Finset.sdiff_union_of_subset (subset_univ _)
        have hdisj_u : Disjoint S.undecided S.D := Finset.sdiff_disjoint
        rw [← hunion, Finset.sum_union hdisj_u]
        congr 1
        · rw [IRState.sum_incUndec]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hnotD : v ∉ S.D := (Finset.mem_sdiff.1 hv).2
          by_cases hve : v ∈ e <;> simp [yhat, he'.2, heRem, hve, hnotD]
        · rw [IRState.sum_incDec]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          by_cases hve : v ∈ e <;> simp [yhat, he'.2, heRem, hve, hv]
      rw [hT_sum, hR_sum]
      linarith [hF.group_cov g]
    · intro v
      have hpart : I.edgeFinset = S.T ∪ S.remEdges := (Finset.union_sdiff_of_subset hV.T_sub).symm
      have hdisj_T : Disjoint S.T S.remEdges :=
        Finset.disjoint_left.2 fun e h1 h2 ↦ (Finset.mem_sdiff.1 h2).2 h1
      rw [hpart, Finset.sum_union hdisj_T]
      have hT_v : ∑ e ∈ S.T, yhat e v = ((S.ownedBy v).card : ℝ) := by
        rw [IRState.ownedBy_eq_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e heT ↦ ?_
        simp [yhat, heT]
      rw [hT_v]
      by_cases hvD : v ∈ S.D
      · have hR_v : ∑ e ∈ S.remEdges, yhat e v = ∑ e ∈ S.remEdges, S.yBar e v :=
          Finset.sum_congr rfl fun e heRem ↦ by
            have hnotT : e ∉ S.T := (Finset.mem_sdiff.1 heRem).2
            by_cases hve : v ∈ e
            · simp [yhat, hnotT, heRem, hve, hvD]
            · simp [yhat, hnotT, heRem, hve, hV.yBar_zero_outside e v (Or.inr (Or.inl hve))]
        rw [hR_v]
        have hxbar_v : xbar v = S.xBar v := by simp [xbar, irFinalX, hvD]
        rw [hxbar_v]
        by_cases hx0 : S.xBar v = 0
        · rw [hV.owned_zero_of_xBar_zero v hvD hx0]
          have hcap := hV.yBar_cap v hvD
          rw [hx0] at hcap ⊢
          simp only [Finset.card_empty, Nat.cast_zero, zero_add, mul_zero] at hcap ⊢
          exact hcap
        · have h1le : (1 : ℝ) ≤ (S.xBar v : ℝ) := by exact_mod_cast (by omega : 1 ≤ S.xBar v)
          have hcap := hV.yBar_cap v hvD
          have hle_cap : (S.ownedBy v).card ≤ I.cap v := hV.owned_card_le v
          have hsplit : ((S.ownedBy v).card : ℝ) + ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) =
              (I.cap v : ℝ) := by exact_mod_cast Nat.add_sub_of_le hle_cap
          have hmul1 : ((S.ownedBy v).card : ℝ) ≤ ((S.ownedBy v).card : ℝ) * (S.xBar v : ℝ) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) h1le
          nlinarith
      · have hv_und : v ∈ S.undecided := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvD⟩
        have hR_v : ∑ e ∈ S.remEdges, yhat e v =
            ∑ e ∈ S.remInc v, y e v := by
          rw [IRState.sum_remInc]
          refine Finset.sum_congr rfl fun e heRem ↦ ?_
          have hnotT : e ∉ S.T := (Finset.mem_sdiff.1 heRem).2
          by_cases hve : v ∈ e <;> simp [yhat, hnotT, heRem, hve, hvD]
        rw [hR_v]
        have hxbar_v : xbar v = Nat.ceil (x v) := by simp [xbar, irFinalX, hvD]
        rw [hxbar_v]
        have hcap := hF.cap v hv_und
        have hx_le_ceil : x v ≤ (Nat.ceil (x v) : ℝ) := Nat.le_ceil (x v)
        have hle_cap : (S.ownedBy v).card ≤ I.cap v := hV.owned_card_le v
        have hsplit : ((S.ownedBy v).card : ℝ) + ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) =
            (I.cap v : ℝ) := by exact_mod_cast Nat.add_sub_of_le hle_cap
        by_cases hown0 : S.ownedBy v = ∅
        · rw [hown0] at hcap ⊢
          simp only [Finset.card_empty, Nat.cast_zero, zero_add, Nat.sub_zero] at hcap ⊢
          exact hcap.trans (mul_le_mul_of_nonneg_left hx_le_ceil (Nat.cast_nonneg _))
        · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hown0
          have he0' := Finset.mem_filter.1 he0
          have h1le : 1 ≤ xbar v := hx_ge_one_of_owned v e0 he0'.1 he0'.2
          rw [hxbar_v] at h1le
          have h1R : (1 : ℝ) ≤ (Nat.ceil (x v) : ℝ) := by exact_mod_cast h1le
          have hmul1 : ((S.ownedBy v).card : ℝ) ≤ ((S.ownedBy v).card : ℝ) * (Nat.ceil (x v) : ℝ) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) h1R
          have hmul2 : ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) * x v ≤
              ((I.cap v - (S.ownedBy v).card : ℕ) : ℝ) * (Nat.ceil (x v) : ℝ) :=
            mul_le_mul_of_nonneg_left hx_le_ceil (Nat.cast_nonneg _)
          nlinarith
    · intro e heE v hve
      dsimp only [yhat]
      split_ifs with h1 h2 h3 h4
      · exact_mod_cast hx_ge_one_of_owned v e h1 h2
      · exact Nat.cast_nonneg _
      · have hxbar_v : xbar v = S.xBar v := by simp [xbar, irFinalX, h4]
        rw [hxbar_v]; exact hV.yBar_le_xBar e h3.1 v h4
      · have hxbar_v : xbar v = Nat.ceil (x v) := by simp [xbar, irFinalX, h4]
        rw [hxbar_v]
        exact (hF.coupling e h3.1 v (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h4⟩) hve).trans
          (Nat.le_ceil (x v))
      · exact Nat.cast_nonneg _
  have hhard : isHard = true → ∀ v : V, xbar v ≤ 1 := by
    intro hh v
    dsimp only [xbar, irFinalX]
    split_ifs with hvD
    · exact hV.xBar_le_one hh v hvD
    · have hv_und : v ∈ S.undecided := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvD⟩
      have hx_le1 : x v ≤ 1 := hF.x_ub_hard hh v hv_und
      exact Nat.ceil_le.2 (by simpa using hx_le1)
  obtain ⟨sol, hsome, hsoft, hsolx, _⟩ := lem_flow_integral_rounding I hfrac
  refine ⟨⟨yhat, hfrac⟩, hhard, sol, hsome, hsoft,
    fun hh ↦ ⟨hsoft, fun v ↦ hsolx ▸ hhard hh v⟩, hsolx⟩

/-- Full iterative rounding loop theorem (combining termination in `≤ |V| + |E|` iterations,
`lem:intx`, `lem:cost1`, `lem:count`, and `lem:fes`). -/
theorem ir_run_from_state (I : CPVCInstance V ω) (isHard : Bool) (hRank : 1 ≤ I.rank) :
    ∀ (k : ℕ) (S : IRState I) (z : IRVar I S → ℝ),
      S.Valid I isHard →
      Matrix.IsVertex (irMatrix I S isHard true) (irRhs I S isHard true) z →
      (∀ x y, S.IsLPIRFeasible I isHard x y → S.fracObj (decodeX S z) ≤ S.fracObj x) →
      Fintype.card V + I.edgeFinset.card - (S.D.card + S.T.card) ≤ k →
      ∃ (S_end : IRState I) (z_end : IRVar I S_end → ℝ) (iters : ℕ),
        iters ≤ k ∧
        S_end.Valid I isHard ∧
        Matrix.IsVertex (irMatrix I S_end isHard true) (irRhs I S_end isHard true) z_end ∧
        S_end.IsLPIRFeasible I isHard (decodeX S_end z_end) (decodeY S_end z_end) ∧
        (∀ x y, S_end.IsLPIRFeasible I isHard x y →
          S_end.fracObj (decodeX S_end z_end) ≤ S_end.fracObj x) ∧
        S_end.IsTerminating I (decodeX S_end z_end) (decodeY S_end z_end) ∧
        S_end.fixedCost + (I.rank : ℝ) * S_end.fracObj (decodeX S_end z_end) ≤
          S.fixedCost + (I.rank : ℝ) * S.fracObj (decodeX S z) ∧
        S.D ⊆ S_end.D ∧
        (∀ v ∈ S.D, S_end.xBar v = S.xBar v) ∧
        (∀ u ∈ S.undecided, (I.rank : ℝ)⁻¹ ≤ decodeX S z u →
          u ∈ S_end.Uset ∨ (u ∈ S_end.D ∧ 1 ≤ S_end.xBar u)) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  intro k
  induction k with
  | zero =>
    intro S z hV hvtx hopt hk
    have hFz := (irMatrix_mulVec_le_iff S isHard true hV.Uset_sub z).1
      (Matrix.isVertex_iff.1 hvtx).1
    have hterm : S.IsTerminating I (decodeX S z) (decodeY S z) := by
      by_contra hnot
      have hstep := irStep_spec S isHard hRank hV hFz hnot
      have hD_le : (irStepState I S (decodeX S z) (decodeY S z)).D.card ≤ Fintype.card V :=
        Finset.card_le_univ _
      have hT_le : (irStepState I S (decodeX S z) (decodeY S z)).T.card ≤ I.edgeFinset.card :=
        Finset.card_le_card hstep.1.T_sub
      have hprog := hstep.2.2.2.1
      omega
    refine ⟨S, z, 0, le_rfl, hV, hvtx, hFz, hopt, hterm, le_rfl, Subset.rfl, fun _ _ ↦ rfl,
      fun u hu hge ↦ ?_⟩
    by_cases huU : u ∈ S.Uset
    · exact Or.inl huU
    · exfalso
      have hle := hFz.x_ub_W rfl u (Finset.mem_sdiff.2 ⟨hu, huU⟩)
      exact hterm.no_boundary u hu (le_antisymm hle hge)
  | succ k ih =>
    intro S z hV hvtx hopt hk
    have hFz := (irMatrix_mulVec_le_iff S isHard true hV.Uset_sub z).1
      (Matrix.isVertex_iff.1 hvtx).1
    by_cases hterm : S.IsTerminating I (decodeX S z) (decodeY S z)
    · refine ⟨S, z, 0, Nat.zero_le _, hV, hvtx, hFz, hopt, hterm, le_rfl, Subset.rfl,
        fun _ _ ↦ rfl, fun u hu hge ↦ ?_⟩
      by_cases huU : u ∈ S.Uset
      · exact Or.inl huU
      · exfalso
        have hle := hFz.x_ub_W rfl u (Finset.mem_sdiff.2 ⟨hu, huU⟩)
        exact hterm.no_boundary u hu (le_antisymm hle hge)
    · obtain ⟨hV', hF', hcost_eq, hprog, hDsub, hxBar_eq, hintx_step⟩ :=
        irStep_spec S isHard hRank hV hFz hterm
      set S' := irStepState I S (decodeX S z) (decodeY S z)
      obtain ⟨z', hvtx', hFz', hopt'⟩ := exists_opt_vertex_LPIR S' isHard hV' ⟨_, _, hF'⟩
      have hD_le : S'.D.card ≤ Fintype.card V := Finset.card_le_univ _
      have hT_le : S'.T.card ≤ I.edgeFinset.card := Finset.card_le_card hV'.T_sub
      have hk' : Fintype.card V + I.edgeFinset.card - (S'.D.card + S'.T.card) ≤ k := by omega
      obtain ⟨S_end, z_end, iters, hiters, hVend, hvtx_end, hFend, hopt_end, hterm_end,
          hcost_end, hDsub_end, hxBar_end, hintx_end⟩ := ih S' z' hV' hvtx' hopt' hk'
      have hopt_le : S'.fracObj (decodeX S' z') ≤ S'.fracObj (decodeX S z) := hopt' _ _ hF'
      have hcost_tot : S_end.fixedCost + (I.rank : ℝ) * S_end.fracObj (decodeX S_end z_end) ≤
          S.fixedCost + (I.rank : ℝ) * S.fracObj (decodeX S z) := by
        have hmul := mul_le_mul_of_nonneg_left hopt_le hf_pos.le
        linarith
      refine ⟨S_end, z_end, iters + 1, Nat.succ_le_succ hiters, hVend, hvtx_end, hFend, hopt_end,
        hterm_end, hcost_tot, hDsub.trans hDsub_end, fun v hvD ↦ by
          rw [hxBar_end v (hDsub hvD), hxBar_eq v hvD],
        fun u hu hge ↦ ?_⟩
      rcases hintx_step u hu hge with huU' | ⟨huD', h1le⟩
      · exact hintx_end u (hV'.Uset_sub huU') (hFz'.x_lb_U rfl u huU')
      · exact Or.inr ⟨hDsub_end huD', by rwa [hxBar_end u huD']⟩

/-- Top-level iterative rounding driver starting from any forbidden set `D₀` and feasible initial
LP: solves the initial LP, executes at most `|V| + |E|` LP-IR iterations, and outputs a
terminating optimal extreme point together with `lem:intx`, `lem:cost1`, `lem:count`, and a
feasible integral solution via `edmondsKarpFlowRound`. -/
theorem ir_driver (I : CPVCInstance V ω) (D₀ : Finset V) (isHard : Bool) (hRank : 1 ≤ I.rank)
    (hFeas : ∃ x y, I.IsFracFeasible x y ∧ (∀ v ∈ D₀, x v = 0) ∧
      (isHard = true → ∀ v, x v ≤ 1)) :
    ∃ (xInit : V → ℝ) (yInit : Set V → V → ℝ) (S_end : IRState I) (z_end : IRVar I S_end → ℝ)
      (iters : ℕ) (sol : CPVCSolution V),
      -- Initial LP optimality:
      I.IsFracFeasible xInit yInit ∧
      (∀ v ∈ D₀, xInit v = 0) ∧
      (isHard = true → ∀ v, xInit v ≤ 1) ∧
      (∀ x y, I.IsFracFeasible x y → (∀ v ∈ D₀, x v = 0) → (isHard = true → ∀ v, x v ≤ 1) →
        I.fracCost xInit ≤ I.fracCost x) ∧
      -- Termination & iteration bound:
      iters ≤ Fintype.card V + I.edgeFinset.card ∧
      S_end.Valid I isHard ∧
      Matrix.IsVertex (irMatrix I S_end isHard true) (irRhs I S_end isHard true) z_end ∧
      S_end.IsLPIRFeasible I isHard (decodeX S_end z_end) (decodeY S_end z_end) ∧
      (∀ x y, S_end.IsLPIRFeasible I isHard x y →
        S_end.fracObj (decodeX S_end z_end) ≤ S_end.fracObj x) ∧
      S_end.IsTerminating I (decodeX S_end z_end) (decodeY S_end z_end) ∧
      -- Lemmas `lem:cost1` and `lem:count`:
      S_end.fixedCost + (I.rank : ℝ) * S_end.fracObj (decodeX S_end z_end) ≤
        (I.rank : ℝ) * I.fracCost xInit ∧
      S_end.Wset.card ≤
        (if isHard then (S_end.Uset.filter fun u ↦ decodeX S_end z_end u = 1).card else 0) + ω ∧
      -- Forbidden set preserved:
      D₀ ⊆ S_end.D ∧
      (∀ v ∈ D₀, S_end.xBar v = 0) ∧
      -- Final integral solution (`lem:fes` + `lem:flow`):
      (edmondsKarpFlowRound I (irFinalX S_end (decodeX S_end z_end))).1 = some sol ∧
      I.IsSoftFeasibleSol sol ∧
      (isHard = true → I.IsHardFeasibleSol sol) ∧
      sol.x = irFinalX S_end (decodeX S_end z_end) := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  obtain ⟨xInit, yInit, hFinit, hD0_init, hHard_init, hOpt_init⟩ :=
    exists_opt_initialLP I D₀ isHard hFeas
  let S₀ := irInitState I D₀ xInit
  have hV₀ : S₀.Valid I isHard := irInitState_valid I D₀ isHard xInit
  have hF₀ : S₀.IsLPIRFeasible I isHard xInit yInit :=
    irInitState_feasible I D₀ isHard hFinit hD0_init hHard_init
  obtain ⟨z₀, hvtx₀, hFz₀, hopt₀⟩ := exists_opt_vertex_LPIR S₀ isHard hV₀ ⟨xInit, yInit, hF₀⟩
  obtain ⟨S_end, z_end, iters, hiters, hVend, hvtx_end, hFend, hopt_end, hterm_end, hcost_end,
      hDsub, hxBar_eq, _⟩ :=
    ir_run_from_state I isHard hRank (Fintype.card V + I.edgeFinset.card) S₀ z₀ hV₀ hvtx₀ hopt₀
      (Nat.sub_le _ _)
  have hcount := lem_count_general S_end isHard hRank hVend hvtx_end hterm_end
  obtain ⟨_, _, sol, hsome, hsoft, hhard, hsolx⟩ :=
    lem_fes_general S_end isHard hRank hVend hFend
  have hcost0_le : S₀.fixedCost + (I.rank : ℝ) * S₀.fracObj (decodeX S₀ z₀) ≤
      (I.rank : ℝ) * I.fracCost xInit := by
    have hfix0 : S₀.fixedCost = 0 := by simp [S₀, irInitState, IRState.fixedCost_eq_sum]
    have hobj0 : S₀.fracObj (decodeX S₀ z₀) ≤ S₀.fracObj xInit := hopt₀ xInit yInit hF₀
    have hobj_eq : S₀.fracObj xInit = I.fracCost xInit := by
      simp only [S₀, irInitState, IRState.fracObj_eq_sum, IRState.undecided_eq_sdiff,
        CPVCInstance.fracCost_eq_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
        have hvD : v ∈ D₀ := by
          by_contra hnot; exact hv (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩)
        simp [hD0_init v hvD]
    rw [hfix0, zero_add, ← hobj_eq]
    exact mul_le_mul_of_nonneg_left hobj0 hf_pos.le
  refine ⟨xInit, yInit, S_end, z_end, iters, sol, hFinit, hD0_init, hHard_init, hOpt_init,
    hiters, hVend, hvtx_end, hFend, hopt_end, hterm_end, hcost_end.trans hcost0_le, hcount,
    hDsub, fun v hv ↦ hxBar_eq v hv, hsome, hsoft, hhard, hsolx⟩

end LoopExecution

end IterativeRounding

end Papers.arxiv_2512_17844
