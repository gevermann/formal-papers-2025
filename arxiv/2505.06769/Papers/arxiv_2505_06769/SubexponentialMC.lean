module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Mahdi JafariRaviz,
   Raimundo Saona, Jakub Svoboda, "Value Iteration with Guessing for Markov Chains and Markov
   Decision Processes", arXiv:2505.06769, https://arxiv.org/abs/2505.06769, DOI:
   https://doi.org/10.1007/978-3-031-90653-4_11. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_06769/README.md.
-/

public import Papers.arxiv_2505_06769.GuessingSetSolve

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3.5: Subexponential Algorithm and Headline Theorem 1 for Markov Chains

This module formalizes Section 3.5 (`main.tex:766–810`) of `arXiv:2505.06769` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Algorithm 3 (`\label{Algorithm: Approximate Value}`, `guessingVISolveReach`,
  `guessingVISolveSSP`)**, **Lemma (`\label{Result: subexponential MC Algorith}`,
  `subexponential_mc_algorithm_reach`, `subexponential_mc_algorithm_ssp`)**, and **Headline Theorem
  1
  (`\label{Result: subexponential MC}`, `subexponential_mc_reach`, `subexponential_mc_ssp`)**:
  `O((|S| + |E|) log |S|)` preprocessing time, linear `≤ 3 |S|` preprocessing space, sound
  `ε`-approximation, and `2^{\widetilde{O}(\sqrt{|S|})}` Bellman updates, together with a concrete
  non-degenerate multi-level probabilistic witness (`subexponential_mc_reach_nonvacuous`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section SubexponentialComplexityAndTheorem1

variable {S : Type*} [Fintype S]

/-- **Algorithm 3 (`\Call{Solve}{M, \varepsilon}`,
`main.tex:767–773`, Reachability)**: runs `markToGuess` followed by `solveWithGuessingSetReach`. -/
@[expose] def guessingVISolveReach (M : MDP S) (obj : ReachObj M) (ε : ℝ) : ApproxResult S :=
  solveWithGuessingSetReach M obj (markToGuess M obj.target) ε

/-- **Algorithm 3 (`\Call{Solve}{M, \varepsilon}`,
`main.tex:767–773`, SSP)**: runs `markToGuess` followed by `solveWithGuessingSetSSP`. -/
@[expose] def guessingVISolveSSP (M : MDP S) (obj : SSPObj M) (ε : ℝ) : ApproxResult S :=
  solveWithGuessingSetSSP M obj (markToGuess M obj.target) ε

private theorem bsearchReachAux_updates_le {subSolve : ℝ → ℝ → ApproxResult S} (M : MDP S)
    (obj : ReachObj M) (s : S) {ε : ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hsub : ∀ γ ε', 0 ≤ γ → γ ≤ obj.wMax → ε * M.minTransProb ^ Fintype.card S / 16 < ε' →
      ((subSolve γ ε').bellmanUpdates : ℝ) ≤ U) :
    ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ), 0 ≤ l_s → l_s ≤ u_s → u_s ≤ obj.wMax →
      ((bsearchReachAux subSolve M obj s ε r l_s u_s acc).2.2 : ℝ) ≤
        (acc : ℝ) + (r : ℝ) * (U + 2)
  | 0, _, _, acc, _, _, _ => by simp
  | r + 1, l_s, u_s, acc, hl0, hlu, hum => by
    rw [bsearchReachAux_succ]
    by_cases hstop : u_s - l_s ≤ ε / 2
    · rw [ite_eq_left hstop]; push_cast; nlinarith
    · rw [ite_eq_right hstop]
      push Not at hstop
      set γ := (l_s + u_s) / 2
      set ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
      have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
      have hγm : γ ≤ obj.wMax := by dsimp [γ]; linarith
      have hε'_gt : ε * M.minTransProb ^ Fintype.card S / 16 < ε' := by
        dsimp [ε']
        have hpow_pos : 0 < M.minTransProb ^ Fintype.card S := pow_pos M.minTransProb_pos _
        nlinarith
      have hcost := hsub γ ε' hγ0 hγm hε'_gt
      let γLow := reachBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s
      let γHigh := reachBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s
      let nb : ℝ × ℝ :=
        if γLow > γ then (γ, u_s)
        else if γHigh < γ then (l_s, γ)
        else ((l_s + γ) / 2, (u_s + γ) / 2)
      have hnb : 0 ≤ nb.1 ∧ nb.1 ≤ nb.2 ∧ nb.2 ≤ obj.wMax := by
        dsimp only [nb]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp [γ] <;> linarith
      have ih := bsearchReachAux_updates_le M obj s hU hsub r
        (acc + (subSolve γ ε').bellmanUpdates + 2) hnb.1 hnb.2.1 hnb.2.2
      calc _ ≤ ((acc + (subSolve γ ε').bellmanUpdates + 2 : ℕ) : ℝ) + (r : ℝ) * (U + 2) := ih
        _ ≤ (acc : ℝ) + (U + 2) + (r : ℝ) * (U + 2) := by push_cast; linarith
        _ = (acc : ℝ) + ((r + 1 : ℕ) : ℝ) * (U + 2) := by push_cast; ring

/-- Logarithmic branching factor `reachLogFactor N W δ ε` governing the binary-search rounds and
leaf IVI iterations on Reachability objectives. -/
@[expose] def reachLogFactor (N : ℕ) (W δ ε : ℝ) : ℝ :=
  2 * Real.log (max 2 (4 * W / ε)) + 2 * (N : ℝ) * Real.log (2 / δ) + 12

/-- **Lemma (`\label{Result: subexponential MC Algorith}`, `main.tex:757, 775–795`, Reachability)**:
for any marked set `I : Finset S` such that `Guess(M, I)` has `k_I` levels, Algorithm 2 executes at
most `2 * |S| * ((k_I + 1) / δ_min ^ k_I) * ((|I| + 1) * L) ^ (|I| + 1)` state Bellman updates,
where `L = reachLogFactor |S| obj.wMax δ_min ε`. -/
theorem subexponential_mc_algorithm_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (I : Finset S) {ε : ℝ} (hε : 0 < ε) :
    let res := solveWithGuessingSetReach M obj I ε
    let k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
    let L := reachLogFactor (Fintype.card S) obj.wMax M.minTransProb ε
    (∀ s, res.lower s ≤ valReach M obj s ∧ valReach M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε ∧
      (res.bellmanUpdates : ℝ) ≤
        2 * (Fintype.card S : ℝ) * (((k_I : ℝ) + 1) / M.minTransProb ^ k_I) *
          (((I.card : ℝ) + 1) * L) ^ (I.card + 1) := by
  obtain ⟨hbr, herr⟩ := solveWithGuessingSetReach_correct hMC hC I hε
  refine ⟨hbr, herr, ?_⟩
  -- Prove the general tree recurrence by induction on `m` with `I.card = m`, tracking `W ≥
  -- obj.wMax`,
  -- `δ ≤ M.minTransProb`, and `k_I` preserved on `M.makeAbsorbing s` + `I.erase s`!
  set N := Fintype.card S
  suffices ∀ (m : ℕ) {M : MDP S} {obj : ReachObj M} (I : Finset S), I.card = m →
      ∀ {W δ ε₀ : ℝ} {d : ℕ},
        obj.wMax ≤ W → 0 ≤ W → 0 < δ → δ ≤ M.minTransProb →
        0 < ε₀ →
        ∀ {ε : ℝ}, ε₀ * (δ ^ N / 16) ^ d ≤ ε →
        let k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
        let L₀ := reachLogFactor N W δ ε₀
        ((solveGuessAuxReach m M obj I ε).bellmanUpdates : ℝ) ≤
          2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I) *
            (((m + d : ℕ) : ℝ) + 1) * L₀ *
            ((((m + d : ℕ) : ℝ) + 1) * L₀) ^ m by
    have h0 := this I.card (M := M) (obj := obj) I rfl (W := obj.wMax) (δ := M.minTransProb)
      (ε₀ := ε) (d := 0) le_rfl obj.wMax_nonneg M.minTransProb_pos le_rfl hε (ε := ε) (by simp)
    exact (by simpa using h0 : _ ≤ _).trans_eq (by rw [pow_succ']; ring)
  intro m
  induction m with
  | zero =>
    intro M obj I hcard0 W δ ε₀ d hW hW0 hδ0 hδ_le hε₀ ε hε_ge
    obtain rfl : I = ∅ := Finset.card_eq_zero.mp hcard0
    simp only [solveGuessAuxReach_zero_bellmanUpdates, Finset.coe_empty, Set.union_empty,
      MDP.makeSetAbsorbing_empty, zero_add, pow_zero, mul_one]
    set k := M.mcNumLevels obj.target
    have hδ1 : δ ≤ 1 := hδ_le.trans M.minTransProb_le_one
    have hε_pos : 0 < ε :=
      (mul_pos hε₀ (pow_pos (div_pos (pow_pos hδ0 N) (by norm_num)) d)).trans_le hε_ge
    obtain ⟨_, _, ht_le⟩ := iviBlocks_spec obj.wMax_nonneg hε_pos
      (pow_pos M.minTransProb_pos k) (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)
    -- Bound `Real.log (max 1 (obj.wMax / ε))` using `W` and `ε₀ * (δ ^ N / 16) ^ d`!
    have hpow_ge : δ ^ k ≤ M.minTransProb ^ k := pow_le_pow_left₀ hδ0.le hδ_le k
    have hpow_pos : 0 < δ ^ k := pow_pos hδ0 k
    have hlog_le : Real.log (max 1 (obj.wMax / ε)) ≤
        ((d : ℝ) + 1) * reachLogFactor N W δ ε₀ - 3 := by
      have hmax_le : max 1 (obj.wMax / ε) ≤
          max 2 (4 * W / ε₀) * (16 / δ ^ N) ^ d := by
        have h16_ge1 : (1 : ℝ) ≤ 16 / δ ^ N := by
          rw [one_le_div (pow_pos hδ0 N)]
          exact (pow_le_one₀ hδ0.le hδ1).trans (by norm_num)
        have hpow16_ge1 : (1 : ℝ) ≤ (16 / δ ^ N) ^ d := one_le_pow₀ h16_ge1
        refine max_le ?_ ?_
        · calc (1 : ℝ) ≤ 2 * 1 := by norm_num
            _ ≤ max 2 (4 * W / ε₀) * (16 / δ ^ N) ^ d :=
              mul_le_mul (le_max_left _ _) hpow16_ge1 zero_le_one
                ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
        · have hw_div : obj.wMax / ε ≤ (W / ε₀) * (16 / δ ^ N) ^ d := by
            rw [div_le_iff₀ hε_pos]
            have h1 : obj.wMax ≤ W := hW
            have h2 : (W / ε₀) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d) = W := by
              have hne : (δ ^ N : ℝ) ≠ 0 := (pow_pos hδ0 N).ne'
              have hinv : (16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d = 1 := by
                rw [← mul_pow, div_mul_div_cancel₀ hne, div_self (by norm_num), one_pow]
              calc (W / ε₀) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d)
                  = (W / ε₀ * ε₀) * ((16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d) := by ring
                _ = W := by rw [div_mul_cancel₀ W hε₀.ne', hinv, mul_one]
            exact h1.trans (h2.symm.trans_le
              (mul_le_mul_of_nonneg_left hε_ge (by positivity)))
          refine hw_div.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact (div_le_div_of_nonneg_right (by linarith) hε₀.le).trans (le_max_right _ _)
      have hlog_prod : Real.log (max 1 (obj.wMax / ε)) ≤
          Real.log (max 2 (4 * W / ε₀)) + (d : ℝ) * Real.log (16 / δ ^ N) := by
        have hpos1 : 0 < max 2 (4 * W / ε₀) :=
          (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
        have hpos2 : 0 < (16 / δ ^ N) ^ d := by positivity
        calc Real.log (max 1 (obj.wMax / ε))
            ≤ Real.log (max 2 (4 * W / ε₀) * (16 / δ ^ N) ^ d) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
          _ = Real.log (max 2 (4 * W / ε₀)) + (d : ℝ) * Real.log (16 / δ ^ N) := by
              rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow]
      set NL := (N : ℝ) * Real.log (2 / δ)
      have hL2_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans (by norm_num)))
      have hNL_nn : 0 ≤ NL := mul_nonneg (Nat.cast_nonneg N) hL2_nn
      have hlog16 : Real.log (16 / δ ^ N) ≤ 4 + NL := by
        rw [Real.log_div (by norm_num) (pow_pos hδ0 N).ne', Real.log_pow]
        have hlog16_le : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
            calc (16 : ℝ) = 2 ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 4)
        have hlog_inv : -Real.log δ ≤ Real.log (2 / δ) := by
          rw [Real.log_div (by norm_num) hδ0.ne']
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        have hN_mul := mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg (α := ℝ) N)
        dsimp [NL]
        linarith
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      have hd_mul : (d : ℝ) * Real.log (16 / δ ^ N) ≤ 4 * (d : ℝ) + (d : ℝ) * NL := by
        have := mul_le_mul_of_nonneg_left hlog16 hd_nn
        linarith
      set LW := Real.log (max 2 (4 * W / ε₀))
      have hLW_nn : 0 ≤ LW :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have hd_LW : 0 ≤ (d : ℝ) * LW := mul_nonneg hd_nn hLW_nn
      have hd_NL : 0 ≤ (d : ℝ) * NL := mul_nonneg hd_nn hNL_nn
      have hexp : ((d : ℝ) + 1) * reachLogFactor N W δ ε₀ - 3 =
          2 * (d : ℝ) * LW + 2 * LW + 2 * ((d : ℝ) * NL) + 2 * NL + 12 * (d : ℝ) + 9 := by
        dsimp [reachLogFactor, LW, NL]; ring
      rw [hexp]
      linarith
    have ht_bound : (iviBlocks obj.wMax ε (M.minTransProb ^ k) : ℝ) ≤
        (((d : ℝ) + 1) * reachLogFactor N W δ ε₀) / δ ^ k := by
      have h1 : Real.log (max 1 (obj.wMax / ε)) / M.minTransProb ^ k ≤
          Real.log (max 1 (obj.wMax / ε)) / δ ^ k :=
        div_le_div_of_nonneg_left (Real.log_nonneg (le_max_left _ _)) hpow_pos hpow_ge
      have hpow_le1 : δ ^ k ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have h3 : (3 : ℝ) ≤ 3 / δ ^ k := by
        rw [le_div_iff₀ hpow_pos]; nlinarith
      calc (iviBlocks obj.wMax ε (M.minTransProb ^ k) : ℝ)
          ≤ Real.log (max 1 (obj.wMax / ε)) / M.minTransProb ^ k + 3 := ht_le
        _ ≤ Real.log (max 1 (obj.wMax / ε)) / δ ^ k + 3 / δ ^ k := add_le_add h1 h3
        _ = (Real.log (max 1 (obj.wMax / ε)) + 3) / δ ^ k := (add_div _ _ _).symm
        _ ≤ (((d : ℝ) + 1) * reachLogFactor N W δ ε₀) / δ ^ k :=
            div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    push_cast
    calc 2 * (N : ℝ) * (k : ℝ) * (iviBlocks obj.wMax ε (M.minTransProb ^ k) : ℝ)
        ≤ 2 * (N : ℝ) * ((k : ℝ) + 1) *
            ((((d : ℝ) + 1) * reachLogFactor N W δ ε₀) / δ ^ k) := by
          have ht_nn : (0 : ℝ) ≤ (iviBlocks obj.wMax ε (M.minTransProb ^ k) : ℝ) :=
            Nat.cast_nonneg _
          have hk_le : 2 * (N : ℝ) * (k : ℝ) ≤ 2 * (N : ℝ) * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul hk_le ht_bound ht_nn (by positivity)
      _ = 2 * (N : ℝ) * (((k : ℝ) + 1) / δ ^ k) * ((d : ℝ) + 1) *
            reachLogFactor N W δ ε₀ := by ring
  | succ m ih =>
    intro M obj I hcard W δ ε₀ d hW hW0 hδ0 hδ_le hε₀ ε hε_ge
    classical
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [solveGuessAuxReach_succ_bellmanUpdates_of_nonempty m M obj hI ε]
    set s := hI.choose
    set I' := I.erase s
    have hcard' : I'.card = m := by
      dsimp [I']
      rw [Finset.card_erase_of_mem hI.choose_spec, hcard]
      omega
    have hδ_le' : δ ≤ (M.makeAbsorbing s).minTransProb :=
      hδ_le.trans (M.minTransProb_le_makeAbsorbing s)
    have hk_eq : ∀ γ : ℝ,
        ((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
            ((obj.makeAbsorbing s γ).target ∪ ↑I') =
          (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I) := by
      intro γ
      have hset : insert s (↑I' : Set S) = (↑I : Set S) := by
        simpa [I'] using Finset.insert_erase hI.choose_spec |> congrArg ((↑) : Finset S → Set S)
      have hM_eq : (M.makeAbsorbing s).makeSetAbsorbing (↑I') = M.makeSetAbsorbing (↑I) := by
        rw [M.makeAbsorbing_makeSetAbsorbing, hset]
      have hT_eq : (obj.makeAbsorbing s γ).target ∪ ↑I' = obj.target ∪ ↑I := by
        change insert s obj.target ∪ ↑I' = obj.target ∪ ↑I
        rw [Set.insert_union, Set.union_comm obj.target, ← Set.insert_union, hset, Set.union_comm]
      rw [hM_eq, hT_eq]
    set k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
    set L₀ := reachLogFactor N W δ ε₀
    set K := 2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I)
    set B := (((m + 1 + d : ℕ) : ℝ) + 1) * L₀
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    have hδ1 : δ ≤ 1 := hδ_le.trans M.minTransProb_le_one
    have hL₀_ge12 : 12 ≤ L₀ := by
      dsimp [L₀, reachLogFactor]
      have h1 : 0 ≤ Real.log (max 2 (4 * W / ε₀)) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have h2 : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans (by norm_num)))
      have hN_L2 : 0 ≤ (N : ℝ) * Real.log (2 / δ) := mul_nonneg (Nat.cast_nonneg N) h2
      linarith
    have hB_ge12 : 12 ≤ B := by
      dsimp [B]
      have : (1 : ℝ) ≤ ((m + 1 + d : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1 + d)]
      nlinarith
    set U : ℝ := K * B * B ^ m
    have hU_nn : 0 ≤ U := by dsimp [U]; positivity
    let subSolve := fun γ ε' ↦
      solveGuessAuxReach m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
    have hsub_bound : ∀ γ ε', γ ≤ obj.wMax →
        ε₀ * (δ ^ N / 16) ^ (d + 1) ≤ ε' → ((subSolve γ ε').bellmanUpdates : ℝ) ≤ U := by
      intro γ ε' hγm hε'_ge
      have hW' : (obj.makeAbsorbing s γ).wMax ≤ W :=
        (obj.wMax_makeAbsorbing_le s hγm).trans hW
      have hrec := ih I' hcard' hW' hW0 hδ0 hδ_le' hε₀ hε'_ge
      have hadd_eq : m + (d + 1) = m + 1 + d := by omega
      calc ((subSolve γ ε').bellmanUpdates : ℝ)
          ≤ 2 * (N : ℝ) * (((((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
              ((obj.makeAbsorbing s γ).target ∪ ↑I') : ℝ) + 1) /
              δ ^ ((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
                ((obj.makeAbsorbing s γ).target ∪ ↑I')) *
              (((m + (d + 1) : ℕ) : ℝ) + 1) * L₀ *
              ((((m + (d + 1) : ℕ) : ℝ) + 1) * L₀) ^ m := hrec
        _ = U := by
          dsimp [U, K, B, L₀, k_I]
          rw [hk_eq γ, hadd_eq]
          ring
    set l₀ := initialLowerReach obj s
    set u₀ := initialUpperReach obj s
    set R := halveRounds (u₀ - l₀) ε
    have hl₀_0 : 0 ≤ l₀ := by
      by_cases hs : s ∈ obj.target <;> simp [l₀, hs, obj.weight_nonneg s]
    have hu₀_max : u₀ ≤ obj.wMax := by
      by_cases hs : s ∈ obj.target <;> simp [u₀, hs, obj.weight_le_wMax]
    have hl₀_u₀ : l₀ ≤ u₀ := by
      by_cases hs : s ∈ obj.target <;>
        simp [l₀, u₀, hs, obj.wMax_nonneg]
    set bsOut := bsearchReachAux subSolve M obj s ε R l₀ u₀ 0
    have hbs_cost : (bsOut.2.2 : ℝ) ≤ (0 : ℝ) + (R : ℝ) * (U + 2) := by
      simpa [bsOut] using bsearchReachAux_updates_le (subSolve := subSolve) M obj s hU_nn
        (fun γ ε' _ hγm hε'_gt ↦ hsub_bound γ ε' hγm (by
          have hpow_le : δ ^ N ≤ M.minTransProb ^ N := pow_le_pow_left₀ hδ0.le hδ_le N
          calc ε₀ * (δ ^ N / 16) ^ (d + 1)
              = (ε₀ * (δ ^ N / 16) ^ d) * (δ ^ N / 16) := by rw [pow_succ, mul_assoc]
            _ ≤ ε * (M.minTransProb ^ N / 16) :=
                mul_le_mul hε_ge (div_le_div_of_nonneg_right hpow_le (by norm_num)) (by positivity)
                  ((mul_pos hε₀ (by positivity)).le.trans hε_ge)
            _ = ε * M.minTransProb ^ N / 16 := by ring
            _ ≤ ε' := hε'_gt.le))
        R 0 hl₀_0 hl₀_u₀ hu₀_max
    have hbs_max : ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ), 0 ≤ l_s → l_s ≤ u_s → u_s ≤ obj.wMax →
        (bsearchReachAux subSolve M obj s ε r l_s u_s acc).1 ≤ obj.wMax ∧
          (bsearchReachAux subSolve M obj s ε r l_s u_s acc).2.1 ≤ obj.wMax := by
      intro r
      induction r with
      | zero => intro l_s u_s _ _ hlu hum; exact ⟨hlu.trans hum, hum⟩
      | succ r ihr =>
        intro l_s u_s acc hl0 hlu hum
        rw [bsearchReachAux_succ]
        by_cases hstop : u_s - l_s ≤ ε / 2
        · rw [ite_eq_left hstop]; exact ⟨hlu.trans hum, hum⟩
        · rw [ite_eq_right hstop]
          set γ := (l_s + u_s) / 2
          set ε' := (u_s - l_s) * M.minTransProb ^ N / 8
          let nb : ℝ × ℝ :=
            if reachBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s > γ then (γ, u_s)
            else if reachBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s < γ then (l_s,
              γ)
            else ((l_s + γ) / 2, (u_s + γ) / 2)
          have hnb : 0 ≤ nb.1 ∧ nb.1 ≤ nb.2 ∧ nb.2 ≤ obj.wMax := by
            dsimp only [nb]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp [γ] <;> linarith
          exact ihr _ hnb.1 hnb.2.1 hnb.2.2
    obtain ⟨hls_max, hus_max⟩ := hbs_max R 0 hl₀_0 hl₀_u₀ hu₀_max
    have hε4_ge : ε₀ * (δ ^ N / 16) ^ (d + 1) ≤ ε / 4 := by
      have hpow1 : δ ^ N ≤ 1 := pow_le_one₀ hδ0.le hδ1
      calc ε₀ * (δ ^ N / 16) ^ (d + 1)
          = (ε₀ * (δ ^ N / 16) ^ d) * (δ ^ N / 16) := by rw [pow_succ, mul_assoc]
        _ ≤ ε * (1 / 4) := mul_le_mul hε_ge (by linarith) (by positivity)
            ((mul_pos hε₀ (by positivity)).le.trans hε_ge)
        _ = ε / 4 := by ring
    have hlow_cost := hsub_bound bsOut.1 (ε / 4) hls_max hε4_ge
    have hhigh_cost := hsub_bound bsOut.2.1 (ε / 4) hus_max hε4_ge
    have hε_pos : 0 < ε :=
      (mul_pos hε₀ (pow_pos (div_pos (pow_pos hδ0 N) (by norm_num)) d)).trans_le hε_ge
    have hR_bound : (R : ℝ) + 4 ≤ B := by
      obtain ⟨_, hR_le⟩ := halveRounds_spec (by linarith : 0 ≤ u₀ - l₀) hε_pos
      have hu₀_sub_le : u₀ - l₀ ≤ W := by linarith
      have hmax_le : max 2 (4 * (u₀ - l₀) / ε) ≤
          max 2 (4 * W / ε₀) * (16 / δ ^ N) ^ d := by
        have hpow16_ge1 : (1 : ℝ) ≤ (16 / δ ^ N) ^ d :=
          one_le_pow₀ ((one_le_div (pow_pos hδ0 N)).mpr
            ((pow_le_one₀ hδ0.le hδ1).trans (by norm_num)))
        refine max_le ?_ ?_
        · calc (2 : ℝ) = 2 * 1 := by norm_num
            _ ≤ max 2 (4 * W / ε₀) * (16 / δ ^ N) ^ d :=
              mul_le_mul (le_max_left _ _) hpow16_ge1 zero_le_one
                ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
        · have hdiv : 4 * (u₀ - l₀) / ε ≤ (4 * W / ε₀) * (16 / δ ^ N) ^ d := by
            rw [div_le_iff₀ hε_pos]
            have hcancel : (4 * W / ε₀) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d) = 4 * W := by
              have hne : (δ ^ N : ℝ) ≠ 0 := (pow_pos hδ0 N).ne'
              have hinv : (16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d = 1 := by
                rw [← mul_pow, div_mul_div_cancel₀ hne, div_self (by norm_num), one_pow]
              calc (4 * W / ε₀) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d)
                  = (4 * W / ε₀ * ε₀) * ((16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d) := by ring
                _ = 4 * W := by rw [div_mul_cancel₀ _ hε₀.ne', hinv, mul_one]
            exact (by linarith : 4 * (u₀ - l₀) ≤ 4 * W).trans
              (hcancel.symm.trans_le (mul_le_mul_of_nonneg_left hε_ge (by positivity)))
          exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      set LW := Real.log (max 2 (4 * W / ε₀))
      set NL := (N : ℝ) * Real.log (2 / δ)
      have hLW_nn : 0 ≤ LW :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have hL2_nn : 0 ≤ Real.log (2 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans (by norm_num)))
      have hNL_nn : 0 ≤ NL := mul_nonneg (Nat.cast_nonneg N) hL2_nn
      have hlog_le : Real.log (max 2 (4 * (u₀ - l₀) / ε)) ≤
          LW + 4 * (d : ℝ) + (d : ℝ) * NL := by
        have hpos1 : 0 < max 2 (4 * W / ε₀) :=
          (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
        have hpos2 : 0 < (16 / δ ^ N) ^ d := by positivity
        have h1 := (Real.log_le_log ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
          hmax_le).trans_eq (by rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow])
        have hlog16 : Real.log (16 / δ ^ N) ≤ 4 + NL := by
          rw [Real.log_div (by norm_num) (pow_pos hδ0 N).ne', Real.log_pow]
          have hlog16_le : Real.log 16 ≤ 4 := by
            have : (16 : ℝ) ≤ Real.exp 4 := by
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
              calc (16 : ℝ) = 2 ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
                _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 4)
          have hlog_inv : -Real.log δ ≤ Real.log (2 / δ) := by
            rw [Real.log_div (by norm_num) hδ0.ne']
            linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
          have hN_mul := mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg (α := ℝ) N)
          dsimp [NL]
          linarith
        have hd_mul := mul_le_mul_of_nonneg_left hlog16 (Nat.cast_nonneg (α := ℝ) d)
        dsimp [LW] at h1 ⊢
        linarith
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hd_LW : 0 ≤ (d : ℝ) * LW := mul_nonneg hd_nn hLW_nn
      have hd_NL : 0 ≤ (d : ℝ) * NL := mul_nonneg hd_nn hNL_nn
      have hstep1 : (R : ℝ) + 4 ≤ ((d : ℝ) + 2) * L₀ := by
        have hexp : ((d : ℝ) + 2) * L₀ =
            2 * ((d : ℝ) * LW) + 4 * LW + 2 * ((d : ℝ) * NL) + 4 * NL + 12 * (d : ℝ) + 24 := by
          dsimp [L₀, reachLogFactor, LW, NL]; ring
        rw [hexp]
        linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_right
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
    --Notice `U ≥ 2` when `N ≥ 1` (`obj.target_nonempty` ensures `N ≥ 1`!), so `U + 2 ≤ 2 * U`?
    -- Wait: if `R + 4 ≤ B` and `U ≥ 1`, `(R : ℝ) * (U + 2) + 2 * U ≤ (R + 4) * U ≤ B * U`
    -- whenever `R ≤ U`? Even simpler: `U ≥ 2 * 1 * 1 * 12 = 24` (`N ≥ 1`, `(k_I + 1)/δ^k_I ≥ 1`,
    -- `B ≥ 12`), so `2 ≤ U` (`(R : ℝ) * 2 ≤ (R : ℝ) * U`? No, `(R : ℝ) * (U + 2) + 2 * U ≤ (R + 2)
    -- * 2 * U`
    -- — let's check: `2 ≤ U` gives `U + 2 ≤ 2 * U`? Wait that's `2 * R * U`, which would double!
    -- Instead, `2 * R ≤ 2 * B`, and `2 * B ≤ 2 * U` since `K ≥ 2` and `B ^ m ≥ 1`, so
    -- `(R : ℝ) * U + 2 * R + 2 * U ≤ (R : ℝ) * U + U + 2 * U`? No: `2 * R ≤ 2 * B ≤ K * B * B ^ m =
    -- U`!!
    -- YES!! CHECK THAT: `K = 2 * N * ((k_I + 1) / δ ^ k_I) ≥ 2 * 1 * 1 = 2` (since `N ≥ 1`),
    -- and `B ^ m ≥ 1` (since `B ≥ 12 ≥ 1`), so `2 * B ≤ K * B * B ^ m = U`!
    -- Since `(R : ℝ) ≤ B`, we have `2 * (R : ℝ) ≤ 2 * B ≤ U`, hence:
    -- `(R : ℝ) * (U + 2) + 2 * U = (R : ℝ) * U + 2 * (R : ℝ) + 2 * U ≤ (R + 3) * U ≤ B * U`!!)
    have hN_pos : 1 ≤ N := obj.target_nonempty.elim fun t _ ↦ Fintype.card_pos_iff.mpr ⟨t⟩
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
      have hk1 : (1 : ℝ) ≤ ((k_I : ℝ) + 1) / δ ^ k_I := by
        rw [one_le_div (pow_pos hδ0 k_I)]
        exact (pow_le_one₀ hδ0.le hδ1).trans (by linarith [Nat.cast_nonneg (α := ℝ) k_I])
      nlinarith
    have hBm_ge1 : 1 ≤ B ^ m := one_le_pow₀ (by linarith)
    have h2B_le_U : 2 * B ≤ U := by
      dsimp [U]
      calc 2 * B ≤ K * B := mul_le_mul_of_nonneg_right hK_ge2 (by linarith)
        _ = K * B * 1 := (mul_one _).symm
        _ ≤ K * B * B ^ m := mul_le_mul_of_nonneg_left hBm_ge1 (by positivity)
    have h2R_le_U : 2 * (R : ℝ) ≤ U := by linarith
    change ((bsOut.2.2 + (subSolve bsOut.1 (ε / 4)).bellmanUpdates +
      (subSolve bsOut.2.1 (ε / 4)).bellmanUpdates : ℕ) : ℝ) ≤ _
    push_cast
    calc (bsOut.2.2 : ℝ) + ((subSolve bsOut.1 (ε / 4)).bellmanUpdates : ℝ) +
            ((subSolve bsOut.2.1 (ε / 4)).bellmanUpdates : ℝ)
        ≤ (0 + (R : ℝ) * (U + 2)) + U + U := by linarith [hbs_cost, hlow_cost, hhigh_cost]
      _ = (R : ℝ) * U + 2 * (R : ℝ) + 2 * U := by ring
      _ ≤ (R : ℝ) * U + U + 2 * U := by linarith
      _ = ((R : ℝ) + 3) * U := by ring
      _ ≤ B * U := mul_le_mul_of_nonneg_right (by linarith) hU_nn
      _ = 2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I) * ((m : ℝ) + 1 + (d : ℝ) + 1) * L₀ *
            ((((m : ℝ) + 1 + (d : ℝ) + 1) * L₀)) ^ (m + 1) := by
          dsimp [U, K, B]; rw [pow_succ']; push_cast; ring

/-- **Theorem 1 (`\label{Result: subexponential MC}`, `main.tex:797–809`, Weighted Reachability)**:
Given a contracting Markov chain `M` with Reachability objective `obj` and accuracy `ε > 0`:
1. Preprocessing (`markToGuessTrace M obj.target`) runs in `O((|S| + |E|) log |S|)` steps
   (`≤ (|S| + |E|) * (6 * log₂(|S| + 1) + 1)`) and linear `≤ 3 * |S|` space;
2. `guessingVISolveReach M obj ε` computes bracketing vectors `l ≤ valReach M obj ≤ u` with
   `‖u - l‖ ≤ ε` (both `l` and `u` are `ε`-approximations of `valReach M obj`); and
3. The total number of state Bellman updates is `2^{\widetilde{O}(\sqrt{|S|})}`:
   at most `2 * |S| * ((√|S| + 1) / δ_min ^ ⌊√|S|⌋) * ((9 √|S| + 1) * L) ^ (⌊9 √|S|⌋ + 1)` where
   `L = reachLogFactor |S| obj.wMax δ_min ε`. -/
theorem subexponential_mc_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let prep := markToGuessTrace M obj.target
    let res := guessingVISolveReach M obj ε
    let N := Fintype.card S
    let L := reachLogFactor N obj.wMax M.minTransProb ε
    prep.steps ≤ (N + M.numEdges) * (6 * Nat.log 2 (N + 1) + 1) ∧
      prep.peakSpace ≤ 3 * N ∧
      (∀ s, res.lower s ≤ valReach M obj s ∧ valReach M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε ∧
      IsEpsApprox res.lower (valReach M obj) ε ∧
      IsEpsApprox res.upper (valReach M obj) ε ∧
      (res.bellmanUpdates : ℝ) ≤
        2 * (N : ℝ) * ((Real.sqrt N + 1) / M.minTransProb ^ Nat.sqrt N) *
          ((9 * Real.sqrt N + 1) * L) ^ (Nat.floor (9 * Real.sqrt N) + 1) := by
  obtain ⟨_, hprep_steps, hprep_space⟩ := markToGuess_complexity hMC obj.target_nonempty hC
  obtain ⟨_, hI_card, hk_le⟩ := markToGuess_sizes hMC obj.target_nonempty hC
  obtain ⟨hbr, herr, hupd⟩ :=
    subexponential_mc_algorithm_reach hMC hC (markToGuess M obj.target) hε
  set res := guessingVISolveReach M obj ε
  have hlow_approx : IsEpsApprox res.lower (valReach M obj) ε := by
    change ‖res.lower - valReach M obj‖ ≤ ε
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    have hs := hbr s
    have he := (le_abs_self _).trans ((norm_le_pi_norm _ s).trans herr)
    rw [Pi.sub_apply] at he
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [res, guessingVISolveReach]
    exact ⟨by linarith, by linarith⟩
  have hhigh_approx : IsEpsApprox res.upper (valReach M obj) ε := by
    change ‖res.upper - valReach M obj‖ ≤ ε
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    have hs := hbr s
    have he := (le_abs_self _).trans ((norm_le_pi_norm _ s).trans herr)
    rw [Pi.sub_apply] at he
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [res, guessingVISolveReach]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hprep_steps, hprep_space, hbr, herr, hlow_approx, hhigh_approx, hupd.trans ?_⟩
  set N := Fintype.card S
  set I := markToGuess M obj.target
  set k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
  set L := reachLogFactor N obj.wMax M.minTransProb ε
  have hk_real : (k_I : ℝ) ≤ Real.sqrt N := by
    calc (k_I : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_le.mpr hk_le
      _ ≤ Real.sqrt N := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq, ← Nat.cast_mul]
          exact Nat.cast_le.mpr (Nat.sqrt_le N)
  have hpow_ge : M.minTransProb ^ Nat.sqrt N ≤ M.minTransProb ^ k_I :=
    pow_le_pow_of_le_one M.minTransProb_pos.le M.minTransProb_le_one hk_le
  have hdiv_le : ((k_I : ℝ) + 1) / M.minTransProb ^ k_I ≤
      (Real.sqrt N + 1) / M.minTransProb ^ Nat.sqrt N :=
    div_le_div₀ (by positivity) (by linarith) (pow_pos M.minTransProb_pos _) hpow_ge
  have hI_floor : I.card ≤ Nat.floor (9 * Real.sqrt N) :=
    Nat.le_floor hI_card
  have hL_ge1 : 1 ≤ L := by
    dsimp [L, reachLogFactor]
    have h1 : 0 ≤ Real.log (max 2 (4 * obj.wMax / ε)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    have h2 : 0 ≤ Real.log (2 / M.minTransProb) :=
      Real.log_nonneg ((one_le_div M.minTransProb_pos).mpr
        (M.minTransProb_le_one.trans (by norm_num)))
    have hN_L2 : 0 ≤ (N : ℝ) * Real.log (2 / M.minTransProb) :=
      mul_nonneg (Nat.cast_nonneg N) h2
    linarith
  have hL_pos : 0 < L := by linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hbase_le : ((I.card : ℝ) + 1) * L ≤ (9 * Real.sqrt N + 1) * L :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hbase_ge1 : 1 ≤ (9 * Real.sqrt N + 1) * L := by
    have : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg N
    nlinarith
  have hexp_le : (((I.card : ℝ) + 1) * L) ^ (I.card + 1) ≤
      ((9 * Real.sqrt N + 1) * L) ^ (Nat.floor (9 * Real.sqrt N) + 1) :=
    (pow_le_pow_left₀ (mul_nonneg (by positivity) hL_pos.le) hbase_le _).trans
      (pow_le_pow_right₀ hbase_ge1 (Nat.add_le_add_right hI_floor 1))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hexp_le
    (pow_nonneg (mul_nonneg (by positivity) hL_pos.le) _)
    (mul_nonneg (by positivity)
      (div_nonneg (by positivity) (pow_nonneg M.minTransProb_pos.le _)))

private theorem bsearchSSPAux_updates_le {subSolve : ℝ → ℝ → ApproxResult S} (M : MDP S)
    (obj : SSPObj M) (s : S) {ε W_sub : ℝ} {U : ℝ} (hU : 0 ≤ U)
    (hsub : ∀ γ ε', γ ≤ W_sub → ε * M.minTransProb ^ Fintype.card S / 16 < ε' →
      ((subSolve γ ε').bellmanUpdates : ℝ) ≤ U) :
    ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ), l_s ≤ u_s → u_s ≤ W_sub →
      ((bsearchSSPAux subSolve M obj s ε r l_s u_s acc).2.2 : ℝ) ≤
        (acc : ℝ) + (r : ℝ) * (U + 2)
  | 0, _, _, acc, _, _ => by simp
  | r + 1, l_s, u_s, acc, hlu, hum => by
    rw [bsearchSSPAux_succ]
    by_cases hstop : u_s - l_s ≤ ε / 2
    · rw [ite_eq_left hstop]; push_cast; nlinarith
    · rw [ite_eq_right hstop]
      push Not at hstop
      set γ := (l_s + u_s) / 2
      set ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
      have hγm : γ ≤ W_sub := by dsimp [γ]; linarith
      have hε'_gt : ε * M.minTransProb ^ Fintype.card S / 16 < ε' := by
        dsimp [ε']
        have hpow_pos : 0 < M.minTransProb ^ Fintype.card S := pow_pos M.minTransProb_pos _
        nlinarith
      have hcost := hsub γ ε' hγm hε'_gt
      let γLow := sspBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s
      let γHigh := sspBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s
      let nb : ℝ × ℝ :=
        if γLow > γ then (γ, u_s)
        else if γHigh < γ then (l_s, γ)
        else ((l_s + γ) / 2, (u_s + γ) / 2)
      have hnb : nb.1 ≤ nb.2 ∧ nb.2 ≤ W_sub := by
        dsimp only [nb]; split_ifs <;> refine ⟨?_, ?_⟩ <;> dsimp [γ] <;> linarith
      have ih := bsearchSSPAux_updates_le M obj s hU hsub r
        (acc + (subSolve γ ε').bellmanUpdates + 2) hnb.1 hnb.2
      calc _ ≤ ((acc + (subSolve γ ε').bellmanUpdates + 2 : ℕ) : ℝ) + (r : ℝ) * (U + 2) := ih
        _ ≤ (acc : ℝ) + (U + 2) + (r : ℝ) * (U + 2) := by push_cast; linarith
        _ = (acc : ℝ) + ((r + 1 : ℕ) : ℝ) * (U + 2) := by push_cast; ring

/-- Logarithmic branching factor `sspLogFactor N W δ ε` governing the binary-search rounds and leaf
IVI iterations on SSP objectives (`main.tex:757, 795`). -/
@[expose] def sspLogFactor (N : ℕ) (W δ ε : ℝ) : ℝ :=
  2 * Real.log (max 2 (4 * W / ε)) + 4 * ((N : ℝ) + 1) * Real.log (2 * ((N : ℝ) + 1) / δ) + 12

/-- **Lemma (`\label{Result: subexponential MC Algorith}`, `main.tex:757, 775–795`, SSP)**:
for any marked set `I : Finset S` such that `Guess(M, I)` has `k_I` levels, Algorithm 2 on SSP
executes at most `2 * |S| * ((k_I + 1) / δ_min ^ k_I) * ((|I| + 1) * L) ^ (|I| + 1)` state Bellman
updates, where `L = sspLogFactor |S| obj.wMax δ_min ε`. -/
theorem subexponential_mc_algorithm_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (I : Finset S) {ε : ℝ} (hε : 0 < ε) :
    let res := solveWithGuessingSetSSP M obj I ε
    let k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
    let L := sspLogFactor (Fintype.card S) obj.wMax M.minTransProb ε
    (∀ s, res.lower s ≤ valSSP M obj s ∧ valSSP M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε ∧
      (res.bellmanUpdates : ℝ) ≤
        2 * (Fintype.card S : ℝ) * (((k_I : ℝ) + 1) / M.minTransProb ^ k_I) *
          (((I.card : ℝ) + 1) * L) ^ (I.card + 1) := by
  obtain ⟨hbr, herr⟩ := solveWithGuessingSetSSP_correct hMC hC I hε
  refine ⟨hbr, herr, ?_⟩
  set N := Fintype.card S
  -- At depth `d`, `obj.wMax ≤ W * (((N : ℝ) + 1) / δ ^ N) ^ d` and `ε ≥ ε₀ * (δ ^ N / 16) ^ d`!
  suffices ∀ (m : ℕ) {M : MDP S} {obj : SSPObj M} (I : Finset S), I.card = m →
      ∀ {W δ ε₀ : ℝ} {d : ℕ},
        obj.wMax ≤ W * (((N : ℝ) + 1) / δ ^ N) ^ d → 0 < W → 0 < δ → δ ≤ M.minTransProb →
        0 < ε₀ →
        ∀ {ε : ℝ}, ε₀ * (δ ^ N / 16) ^ d ≤ ε →
        let k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
        let L₀ := sspLogFactor N W δ ε₀
        ((solveGuessAuxSSP m M obj I ε).bellmanUpdates : ℝ) ≤
          2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I) *
            (((m + d : ℕ) : ℝ) + 1) * L₀ *
            ((((m + d : ℕ) : ℝ) + 1) * L₀) ^ m by
    have h0 := this I.card (M := M) (obj := obj) I rfl (W := obj.wMax) (δ := M.minTransProb)
      (ε₀ := ε) (d := 0) (by simp) obj.wMax_pos M.minTransProb_pos le_rfl hε (ε := ε) (by simp)
    exact (by simpa using h0 : _ ≤ _).trans_eq (by rw [pow_succ']; ring)
  intro m
  induction m with
  | zero =>
    intro M obj I hcard0 W δ ε₀ d hW hW0 hδ0 hδ_le hε₀ ε hε_ge
    obtain rfl : I = ∅ := Finset.card_eq_zero.mp hcard0
    simp only [solveGuessAuxSSP_zero_bellmanUpdates, Finset.coe_empty, Set.union_empty,
      MDP.makeSetAbsorbing_empty, zero_add, pow_zero, mul_one]
    set k := M.mcNumLevels obj.target
    set C := obj.wMax * ((k : ℝ) + 1) / M.minTransProb ^ k
    have hk_le_N : k ≤ N := numLevels_le_card M.mcChain obj.target
    have hδ1 : δ ≤ 1 := hδ_le.trans M.minTransProb_le_one
    have hC_nn : 0 ≤ C := by dsimp [C]; have := obj.wMax_pos; have := M.minTransProb_pos; positivity
    have hε_pos : 0 < ε :=
      (mul_pos hε₀ (pow_pos (div_pos (pow_pos hδ0 N) (by norm_num)) d)).trans_le hε_ge
    obtain ⟨_, _, ht_le⟩ := iviBlocks_spec hC_nn hε_pos
      (pow_pos M.minTransProb_pos k) (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)
    set mult := ((N : ℝ) + 1) / δ ^ N
    have hmult_ge1 : 1 ≤ mult := by
      dsimp [mult]
      rw [one_le_div (pow_pos hδ0 N)]
      exact (pow_le_one₀ hδ0.le hδ1).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hC_le : C ≤ W * mult ^ (d + 1) := by
      dsimp [C]
      have hpow_k : δ ^ N ≤ M.minTransProb ^ k :=
        (pow_le_pow_of_le_one hδ0.le hδ1 hk_le_N).trans (pow_le_pow_left₀ hδ0.le hδ_le k)
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk_le_N 1
      calc obj.wMax * ((k : ℝ) + 1) / M.minTransProb ^ k
          ≤ (W * mult ^ d) * ((N : ℝ) + 1) / δ ^ N :=
            div_le_div₀ (by positivity)
              (mul_le_mul hW hk1 (by positivity) (by positivity))
              (pow_pos hδ0 N) hpow_k
        _ = W * mult ^ (d + 1) := by dsimp [mult]; rw [pow_succ]; ring
    have hlog_le : Real.log (max 1 (C / ε)) ≤
        ((d : ℝ) + 1) * sspLogFactor N W δ ε₀ - 3 := by
      have hmax_le : max 1 (C / ε) ≤
          max 2 (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d := by
        have hpow16_ge1 : (1 : ℝ) ≤ (16 / δ ^ N) ^ d :=
          one_le_pow₀ ((one_le_div (pow_pos hδ0 N)).mpr
            ((pow_le_one₀ hδ0.le hδ1).trans (by norm_num)))
        have hmult_pow_ge1 : (1 : ℝ) ≤ mult ^ (d + 1) := one_le_pow₀ hmult_ge1
        refine max_le ?_ ?_
        · calc (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
            _ ≤ max 2 (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d :=
              mul_le_mul (mul_le_mul (le_max_left _ _) hmult_pow_ge1 zero_le_one
                ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)))
                hpow16_ge1 zero_le_one (by positivity)
        · have hc_div : C / ε ≤ (W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d := by
            rw [div_le_iff₀ hε_pos]
            have hcancel : (W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d *
                (ε₀ * (δ ^ N / 16) ^ d) = W * mult ^ (d + 1) := by
              have hne : (δ ^ N : ℝ) ≠ 0 := (pow_pos hδ0 N).ne'
              have hinv : (16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d = 1 := by
                rw [← mul_pow, div_mul_div_cancel₀ hne, div_self (by norm_num), one_pow]
              calc (W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d)
                  = (W / ε₀ * ε₀) * mult ^ (d + 1) * ((16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d) := by
                    ring
                _ = W * mult ^ (d + 1) := by rw [div_mul_cancel₀ _ hε₀.ne', hinv, mul_one]
            exact hC_le.trans (hcancel.symm.trans_le
              (mul_le_mul_of_nonneg_left hε_ge (by positivity)))
          refine hc_div.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity))
          exact (div_le_div_of_nonneg_right (by linarith) hε₀.le).trans (le_max_right _ _)
      have hpos1 : 0 < max 2 (4 * W / ε₀) :=
        (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
      have hpos2 : 0 < mult ^ (d + 1) := by positivity
      have hpos3 : 0 < (16 / δ ^ N) ^ d := by positivity
      have h1 := (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le).trans_eq
        (by rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
              Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_pow])
      set L_step := Real.log (2 * ((N : ℝ) + 1) / δ)
      set NL := ((N : ℝ) + 1) * L_step
      have hL_step_nn : 0 ≤ L_step :=
        Real.log_nonneg ((one_le_div hδ0).mpr
          (hδ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      have hNL_nn : 0 ≤ NL := mul_nonneg (by positivity) hL_step_nn
      have h2_le : -Real.log δ ≤ L_step := by
        dsimp [L_step]
        rw [Real.log_div (by positivity) hδ0.ne']
        have : 0 ≤ Real.log (2 * ((N : ℝ) + 1)) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
        linarith
      have hN_mul := mul_le_mul_of_nonneg_left h2_le (Nat.cast_nonneg (α := ℝ) N)
      have hlog_mult : Real.log mult ≤ NL := by
        dsimp [mult, NL]
        rw [Real.log_div (by positivity) (pow_pos hδ0 N).ne', Real.log_pow]
        have h1_le : Real.log ((N : ℝ) + 1) ≤ L_step :=
          Real.log_le_log (by positivity)
            ((le_div_iff₀ hδ0).mpr
              ((mul_le_mul_of_nonneg_left hδ1 (by positivity)).trans
                (by linarith [Nat.cast_nonneg (α := ℝ) N])))
        linarith
      have hlog16 : Real.log (16 / δ ^ N) ≤ 4 + NL := by
        dsimp [NL]
        rw [Real.log_div (by norm_num) (pow_pos hδ0 N).ne', Real.log_pow]
        have hlog16_le : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
            calc (16 : ℝ) = 2 ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 4)
        linarith
      set LW := Real.log (max 2 (4 * W / ε₀))
      have hLW_nn : 0 ≤ LW :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hm1 := mul_le_mul_of_nonneg_left hlog_mult (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hlog16 hd_nn
      have hd_LW : 0 ≤ (d : ℝ) * LW := mul_nonneg hd_nn hLW_nn
      have hd_NL : 0 ≤ (d : ℝ) * NL := mul_nonneg hd_nn hNL_nn
      push_cast at h1 hm1
      have hexp : ((d : ℝ) + 1) * sspLogFactor N W δ ε₀ - 3 =
          2 * ((d : ℝ) * LW) + 2 * LW + 4 * ((d : ℝ) * NL) + 4 * NL + 12 * (d : ℝ) + 9 := by
        dsimp [sspLogFactor, LW, NL, L_step]; ring
      dsimp [LW] at h1
      rw [hexp]
      linarith
    have hpow_pos : 0 < δ ^ k := pow_pos hδ0 k
    have hpow_ge : δ ^ k ≤ M.minTransProb ^ k := pow_le_pow_left₀ hδ0.le hδ_le k
    have ht_bound : (iviBlocks C ε (M.minTransProb ^ k) : ℝ) ≤
        (((d : ℝ) + 1) * sspLogFactor N W δ ε₀) / δ ^ k := by
      have h1 : Real.log (max 1 (C / ε)) / M.minTransProb ^ k ≤
          Real.log (max 1 (C / ε)) / δ ^ k :=
        div_le_div_of_nonneg_left (Real.log_nonneg (le_max_left _ _)) hpow_pos hpow_ge
      have h3 : (3 : ℝ) ≤ 3 / δ ^ k := by
        rw [le_div_iff₀ hpow_pos]
        nlinarith [pow_le_one₀ (n := k) hδ0.le hδ1]
      calc (iviBlocks C ε (M.minTransProb ^ k) : ℝ)
          ≤ (Real.log (max 1 (C / ε)) + 3) / δ ^ k := by
            rw [add_div]; exact (ht_le.trans (add_le_add h1 h3))
        _ ≤ (((d : ℝ) + 1) * sspLogFactor N W δ ε₀) / δ ^ k :=
            div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    push_cast
    calc 2 * (N : ℝ) * (k : ℝ) * (iviBlocks C ε (M.minTransProb ^ k) : ℝ)
        ≤ 2 * (N : ℝ) * ((k : ℝ) + 1) *
            ((((d : ℝ) + 1) * sspLogFactor N W δ ε₀) / δ ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            ht_bound (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (N : ℝ) * (((k : ℝ) + 1) / δ ^ k) * ((d : ℝ) + 1) *
            sspLogFactor N W δ ε₀ := by ring
  | succ m ih =>
    intro M obj I hcard W δ ε₀ d hW hW0 hδ0 hδ_le hε₀ ε hε_ge
    classical
    have hI : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [solveGuessAuxSSP_succ_bellmanUpdates_of_nonempty m M obj hI ε]
    set s := hI.choose
    set I' := I.erase s
    have hcard' : I'.card = m := by
      dsimp [I']
      rw [Finset.card_erase_of_mem hI.choose_spec, hcard]
      omega
    have hδ_le' : δ ≤ (M.makeAbsorbing s).minTransProb :=
      hδ_le.trans (M.minTransProb_le_makeAbsorbing s)
    have hδ1 : δ ≤ 1 := hδ_le.trans M.minTransProb_le_one
    have hk_eq : ∀ γ : ℝ,
        ((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
            ((obj.makeAbsorbing s γ).target ∪ ↑I') =
          (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I) := by
      intro γ
      have hset : insert s (↑I' : Set S) = (↑I : Set S) := by
        simpa [I'] using Finset.insert_erase hI.choose_spec |> congrArg ((↑) : Finset S → Set S)
      have hM_eq : (M.makeAbsorbing s).makeSetAbsorbing (↑I') = M.makeSetAbsorbing (↑I) := by
        rw [M.makeAbsorbing_makeSetAbsorbing, hset]
      have hT_eq : (obj.makeAbsorbing s γ).target ∪ ↑I' = obj.target ∪ ↑I := by
        change insert s obj.target ∪ ↑I' = obj.target ∪ ↑I
        rw [Set.insert_union, Set.union_comm obj.target, ← Set.insert_union, hset, Set.union_comm]
      rw [hM_eq, hT_eq]
    set k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
    set L₀ := sspLogFactor N W δ ε₀
    set K := 2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I)
    set B := (((m + 1 + d : ℕ) : ℝ) + 1) * L₀
    set U : ℝ := K * B * B ^ m
    set mult := ((N : ℝ) + 1) / δ ^ N
    set W_sub := W * mult ^ (d + 1)
    have hmult_ge1 : 1 ≤ mult := by
      dsimp [mult]; rw [one_le_div (pow_pos hδ0 N)]
      exact (pow_le_one₀ hδ0.le hδ1).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hL₀_ge12 : 12 ≤ L₀ := by
      dsimp [L₀, sspLogFactor]
      have h1 : 0 ≤ Real.log (max 2 (4 * W / ε₀)) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have h2 : 0 ≤ Real.log (2 * ((N : ℝ) + 1) / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr
          (hδ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      have hNL : 0 ≤ ((N : ℝ) + 1) * Real.log (2 * ((N : ℝ) + 1) / δ) :=
        mul_nonneg (by positivity) h2
      linarith
    have hB_ge12 : 12 ≤ B := by
      dsimp [B]
      have : (1 : ℝ) ≤ ((m + 1 + d : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 1 + d)]
      nlinarith
    have hU_nn : 0 ≤ U := by dsimp [U, K]; positivity
    let subSolve := fun γ ε' ↦
      solveGuessAuxSSP m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
    have hW_le_Wsub : obj.wMax ≤ W_sub := by
      calc obj.wMax ≤ W * mult ^ d := hW
        _ = W * mult ^ d * 1 := (mul_one _).symm
        _ ≤ W * mult ^ d * mult := mul_le_mul_of_nonneg_left hmult_ge1 (by positivity)
        _ = W_sub := by dsimp [W_sub]; rw [pow_succ, mul_assoc]
    have hsub_bound : ∀ γ ε', γ ≤ W_sub →
        ε₀ * (δ ^ N / 16) ^ (d + 1) ≤ ε' → ((subSolve γ ε').bellmanUpdates : ℝ) ≤ U := by
      intro γ ε' hγm hε'_ge
      have hW' : (obj.makeAbsorbing s γ).wMax ≤ W * mult ^ (d + 1) :=
        obj.wMax_makeAbsorbing_le s hW_le_Wsub hγm
      have hrec := ih I' hcard' hW' hW0 hδ0 hδ_le' hε₀ hε'_ge
      have hadd_eq : m + (d + 1) = m + 1 + d := by omega
      calc ((subSolve γ ε').bellmanUpdates : ℝ)
          ≤ 2 * (N : ℝ) * (((((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
              ((obj.makeAbsorbing s γ).target ∪ ↑I') : ℝ) + 1) /
              δ ^ ((M.makeAbsorbing s).makeSetAbsorbing (↑I')).mcNumLevels
                ((obj.makeAbsorbing s γ).target ∪ ↑I')) *
              (((m + (d + 1) : ℕ) : ℝ) + 1) * L₀ *
              ((((m + (d + 1) : ℕ) : ℝ) + 1) * L₀) ^ m := hrec
        _ = U := by
          dsimp [U, K, B, L₀, k_I]
          rw [hk_eq γ, hadd_eq]
          ring
    set l₀ := initialLowerSSP obj s
    set u₀ := initialUpperSSP M obj N s
    set R := halveRounds (u₀ - l₀) ε
    have hl₀_0 : 0 ≤ l₀ := by
      by_cases hs : s ∈ obj.target <;>
        simp [l₀, hs, (obj.weight_pos s).le, obj.wMin_pos.le]
    have hl₀_le_u₀ : l₀ ≤ u₀ := by
      by_cases hs : s ∈ obj.target
      · simp [l₀, u₀, hs]
      · simp only [l₀, u₀, initialLowerSSP_of_notMem obj hs,
          initialUpperSSP_of_notMem M obj N hs]
        have hw_pos := obj.wMax_pos
        calc obj.wMin ≤ obj.wMax := obj.wMin_le_wMax
          _ = obj.wMax * 1 / 1 := by ring
          _ ≤ obj.wMax * ((N : ℝ) + 1) / M.minTransProb ^ N :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) N]) hw_pos.le)
              (pow_pos M.minTransProb_pos N)
              (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)
    have hu₀_le_Wsub : u₀ ≤ W_sub := by
      by_cases hs : s ∈ obj.target
      · simp only [u₀, initialUpperSSP_of_mem M obj N hs]
        exact (obj.weight_le_wMax s).trans hW_le_Wsub
      · simp only [u₀, initialUpperSSP_of_notMem M obj N hs]
        calc obj.wMax * ((N : ℝ) + 1) / M.minTransProb ^ N
            ≤ (W * mult ^ d) * ((N : ℝ) + 1) / δ ^ N :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hW (by positivity))
                (pow_pos hδ0 N) (pow_le_pow_left₀ hδ0.le hδ_le N)
          _ = W_sub := by dsimp [W_sub, mult]; rw [pow_succ]; ring
    set bsOut := bsearchSSPAux subSolve M obj s ε R l₀ u₀ 0
    have hbs_cost : (bsOut.2.2 : ℝ) ≤ (0 : ℝ) + (R : ℝ) * (U + 2) := by
      simpa [bsOut] using bsearchSSPAux_updates_le (subSolve := subSolve) M obj s hU_nn
        (fun γ ε' hγm hε'_gt ↦ hsub_bound γ ε' hγm (by
          have hpow_le : δ ^ N ≤ M.minTransProb ^ N := pow_le_pow_left₀ hδ0.le hδ_le N
          calc ε₀ * (δ ^ N / 16) ^ (d + 1)
              = (ε₀ * (δ ^ N / 16) ^ d) * (δ ^ N / 16) := by rw [pow_succ, mul_assoc]
            _ ≤ ε * (M.minTransProb ^ N / 16) :=
                mul_le_mul hε_ge (div_le_div_of_nonneg_right hpow_le (by norm_num)) (by positivity)
                  ((mul_pos hε₀ (by positivity)).le.trans hε_ge)
            _ = ε * M.minTransProb ^ N / 16 := by ring
            _ ≤ ε' := hε'_gt.le))
        R 0 hl₀_le_u₀ hu₀_le_Wsub
    have hbs_max : ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ), l_s ≤ u_s → u_s ≤ W_sub →
        (bsearchSSPAux subSolve M obj s ε r l_s u_s acc).1 ≤ W_sub ∧
          (bsearchSSPAux subSolve M obj s ε r l_s u_s acc).2.1 ≤ W_sub := by
      intro r
      induction r with
      | zero => intro l_s u_s _ hlu hum; exact ⟨hlu.trans hum, hum⟩
      | succ r ihr =>
        intro l_s u_s acc hlu hum
        rw [bsearchSSPAux_succ]
        by_cases hstop : u_s - l_s ≤ ε / 2
        · rw [ite_eq_left hstop]; exact ⟨hlu.trans hum, hum⟩
        · rw [ite_eq_right hstop]
          set γ := (l_s + u_s) / 2
          set ε' := (u_s - l_s) * M.minTransProb ^ N / 8
          let nb : ℝ × ℝ :=
            if sspBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s > γ then (γ, u_s)
            else if sspBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s < γ then (l_s, γ)
            else ((l_s + γ) / 2, (u_s + γ) / 2)
          have hnb : nb.1 ≤ nb.2 ∧ nb.2 ≤ W_sub := by
            dsimp only [nb]; split_ifs <;> refine ⟨?_, ?_⟩ <;> dsimp [γ] <;> linarith
          exact ihr _ hnb.1 hnb.2
    obtain ⟨hls_max, hus_max⟩ := hbs_max R 0 hl₀_le_u₀ hu₀_le_Wsub
    have hε4_ge : ε₀ * (δ ^ N / 16) ^ (d + 1) ≤ ε / 4 := by
      have hpow1 : δ ^ N ≤ 1 := pow_le_one₀ hδ0.le hδ1
      calc ε₀ * (δ ^ N / 16) ^ (d + 1)
          = (ε₀ * (δ ^ N / 16) ^ d) * (δ ^ N / 16) := by rw [pow_succ, mul_assoc]
        _ ≤ ε * (1 / 4) := mul_le_mul hε_ge (by linarith) (by positivity)
            ((mul_pos hε₀ (by positivity)).le.trans hε_ge)
        _ = ε / 4 := by ring
    have hlow_cost := hsub_bound bsOut.1 (ε / 4) hls_max hε4_ge
    have hhigh_cost := hsub_bound bsOut.2.1 (ε / 4) hus_max hε4_ge
    have hε_pos : 0 < ε :=
      (mul_pos hε₀ (pow_pos (div_pos (pow_pos hδ0 N) (by norm_num)) d)).trans_le hε_ge
    have hR_bound : (R : ℝ) + 4 ≤ B := by
      obtain ⟨_, hR_le⟩ := halveRounds_spec (by linarith : 0 ≤ u₀ - l₀) hε_pos
      have hu₀_sub_le : u₀ - l₀ ≤ W_sub := by linarith
      have hmax_le : max 2 (4 * (u₀ - l₀) / ε) ≤
          max 2 (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d := by
        have hpow16_ge1 : (1 : ℝ) ≤ (16 / δ ^ N) ^ d :=
          one_le_pow₀ ((one_le_div (pow_pos hδ0 N)).mpr
            ((pow_le_one₀ hδ0.le hδ1).trans (by norm_num)))
        have hmult_pow_ge1 : (1 : ℝ) ≤ mult ^ (d + 1) := one_le_pow₀ hmult_ge1
        refine max_le ?_ ?_
        · calc (2 : ℝ) = 2 * 1 * 1 := by norm_num
            _ ≤ max 2 (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d :=
              mul_le_mul (mul_le_mul (le_max_left _ _) hmult_pow_ge1 zero_le_one
                ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)))
                hpow16_ge1 zero_le_one (by positivity)
        · have hdiv : 4 * (u₀ - l₀) / ε ≤ (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d := by
            rw [div_le_iff₀ hε_pos]
            have hcancel : (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d *
                (ε₀ * (δ ^ N / 16) ^ d) = 4 * W_sub := by
              have hne : (δ ^ N : ℝ) ≠ 0 := (pow_pos hδ0 N).ne'
              have hinv : (16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d = 1 := by
                rw [← mul_pow, div_mul_div_cancel₀ hne, div_self (by norm_num), one_pow]
              calc (4 * W / ε₀) * mult ^ (d + 1) * (16 / δ ^ N) ^ d * (ε₀ * (δ ^ N / 16) ^ d)
                  = (4 * W / ε₀ * ε₀) * mult ^ (d + 1) *
                      ((16 / δ ^ N) ^ d * (δ ^ N / 16) ^ d) := by ring
                _ = 4 * W_sub := by
                  dsimp [W_sub]; rw [div_mul_cancel₀ _ hε₀.ne', hinv, mul_one]; ring
            exact (by linarith : 4 * (u₀ - l₀) ≤ 4 * W_sub).trans
              (hcancel.symm.trans_le (mul_le_mul_of_nonneg_left hε_ge (by positivity)))
          exact hdiv.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
      have hpos1 : 0 < max 2 (4 * W / ε₀) :=
        (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
      have hpos2 : 0 < mult ^ (d + 1) := by positivity
      have hpos3 : 0 < (16 / δ ^ N) ^ d := by positivity
      have h1 := (Real.log_le_log ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
        hmax_le).trans_eq (by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
              Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_pow])
      set L_step := Real.log (2 * ((N : ℝ) + 1) / δ)
      set NL := ((N : ℝ) + 1) * L_step
      have hL_step_nn : 0 ≤ L_step :=
        Real.log_nonneg ((one_le_div hδ0).mpr
          (hδ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      have hNL_nn : 0 ≤ NL := mul_nonneg (by positivity) hL_step_nn
      have h2_le : -Real.log δ ≤ L_step := by
        dsimp [L_step]; rw [Real.log_div (by positivity) hδ0.ne']
        have : 0 ≤ Real.log (2 * ((N : ℝ) + 1)) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
        linarith
      have hN_mul := mul_le_mul_of_nonneg_left h2_le (Nat.cast_nonneg (α := ℝ) N)
      have hlog_mult : Real.log mult ≤ NL := by
        dsimp [mult, NL]
        rw [Real.log_div (by positivity) (pow_pos hδ0 N).ne', Real.log_pow]
        have h1_le : Real.log ((N : ℝ) + 1) ≤ L_step :=
          Real.log_le_log (by positivity)
            ((le_div_iff₀ hδ0).mpr
              ((mul_le_mul_of_nonneg_left hδ1 (by positivity)).trans
                (by linarith [Nat.cast_nonneg (α := ℝ) N])))
        linarith
      have hlog16 : Real.log (16 / δ ^ N) ≤ 4 + NL := by
        dsimp [NL]
        rw [Real.log_div (by norm_num) (pow_pos hδ0 N).ne', Real.log_pow]
        have hlog16_le : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
            calc (16 : ℝ) = 2 ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 4)
        linarith
      set LW := Real.log (max 2 (4 * W / ε₀))
      have hLW_nn : 0 ≤ LW :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hm1 := mul_le_mul_of_nonneg_left hlog_mult (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hlog16 hd_nn
      have hd_LW : 0 ≤ (d : ℝ) * LW := mul_nonneg hd_nn hLW_nn
      have hd_NL : 0 ≤ (d : ℝ) * NL := mul_nonneg hd_nn hNL_nn
      push_cast at h1 hm1
      dsimp [LW] at h1
      have hstep1 : (R : ℝ) + 4 ≤ ((d : ℝ) + 2) * L₀ := by
        have hexp : ((d : ℝ) + 2) * L₀ =
            2 * ((d : ℝ) * LW) + 4 * LW + 4 * ((d : ℝ) * NL) + 8 * NL + 12 * (d : ℝ) + 24 := by
          dsimp [L₀, sspLogFactor, LW, NL, L_step]; ring
        rw [hexp]
        linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_right
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
    have hN_pos : 1 ≤ N := obj.target_nonempty.elim fun t _ ↦ Fintype.card_pos_iff.mpr ⟨t⟩
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
      have hk1 : (1 : ℝ) ≤ ((k_I : ℝ) + 1) / δ ^ k_I := by
        rw [one_le_div (pow_pos hδ0 k_I)]
        exact (pow_le_one₀ hδ0.le hδ1).trans (by linarith [Nat.cast_nonneg (α := ℝ) k_I])
      nlinarith
    have h2R_le_U : 2 * (R : ℝ) ≤ U := by
      have hBm_ge1 : 1 ≤ B ^ m := one_le_pow₀ (by linarith)
      have h2B_le_U : 2 * B ≤ U := by
        dsimp [U]
        calc 2 * B ≤ K * B := mul_le_mul_of_nonneg_right hK_ge2 (by linarith)
          _ = K * B * 1 := (mul_one _).symm
          _ ≤ K * B * B ^ m := mul_le_mul_of_nonneg_left hBm_ge1 (by positivity)
      linarith
    change ((bsOut.2.2 + (subSolve bsOut.1 (ε / 4)).bellmanUpdates +
      (subSolve bsOut.2.1 (ε / 4)).bellmanUpdates : ℕ) : ℝ) ≤ _
    push_cast
    calc (bsOut.2.2 : ℝ) + ((subSolve bsOut.1 (ε / 4)).bellmanUpdates : ℝ) +
            ((subSolve bsOut.2.1 (ε / 4)).bellmanUpdates : ℝ)
        ≤ (0 + (R : ℝ) * (U + 2)) + U + U := by linarith [hbs_cost, hlow_cost, hhigh_cost]
      _ = (R : ℝ) * U + 2 * (R : ℝ) + 2 * U := by ring
      _ ≤ ((R : ℝ) + 3) * U := by linarith
      _ ≤ B * U := mul_le_mul_of_nonneg_right (by linarith) hU_nn
      _ = 2 * (N : ℝ) * (((k_I : ℝ) + 1) / δ ^ k_I) * ((m : ℝ) + 1 + (d : ℝ) + 1) * L₀ *
            ((((m : ℝ) + 1 + (d : ℝ) + 1) * L₀)) ^ (m + 1) := by
          dsimp [U, K, B]; rw [pow_succ']; push_cast; ring

/-- **Theorem 1 (`\label{Result: subexponential MC}`, `main.tex:797–809`, SSP)**:
Given a contracting Markov chain `M` with SSP objective `obj` and accuracy `ε > 0`:
1. Preprocessing (`markToGuessTrace M obj.target`) runs in `O((|S| + |E|) log |S|)` steps
   (`≤ (|S| + |E|) * (6 * log₂(|S| + 1) + 1)`) and linear `≤ 3 * |S|` space;
2. `guessingVISolveSSP M obj ε` computes bracketing vectors `l ≤ valSSP M obj ≤ u` with
   `‖u - l‖ ≤ ε` (both `l` and `u` are `ε`-approximations of `valSSP M obj`); and
3. The total number of state Bellman updates is `2^{\widetilde{O}(\sqrt{|S|})}`:
   at most `2 * |S| * ((√|S| + 1) / δ_min ^ ⌊√|S|⌋) * ((9 √|S| + 1) * L) ^ (⌊9 √|S|⌋ + 1)` where
   `L = sspLogFactor |S| obj.wMax δ_min ε`. -/
theorem subexponential_mc_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let prep := markToGuessTrace M obj.target
    let res := guessingVISolveSSP M obj ε
    let N := Fintype.card S
    let L := sspLogFactor N obj.wMax M.minTransProb ε
    prep.steps ≤ (N + M.numEdges) * (6 * Nat.log 2 (N + 1) + 1) ∧
      prep.peakSpace ≤ 3 * N ∧
      (∀ s, res.lower s ≤ valSSP M obj s ∧ valSSP M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε ∧
      IsEpsApprox res.lower (valSSP M obj) ε ∧
      IsEpsApprox res.upper (valSSP M obj) ε ∧
      (res.bellmanUpdates : ℝ) ≤
        2 * (N : ℝ) * ((Real.sqrt N + 1) / M.minTransProb ^ Nat.sqrt N) *
          ((9 * Real.sqrt N + 1) * L) ^ (Nat.floor (9 * Real.sqrt N) + 1) := by
  obtain ⟨_, hprep_steps, hprep_space⟩ := markToGuess_complexity hMC obj.target_nonempty hC
  obtain ⟨_, hI_card, hk_le⟩ := markToGuess_sizes hMC obj.target_nonempty hC
  obtain ⟨hbr, herr, hupd⟩ :=
    subexponential_mc_algorithm_ssp hMC hC (markToGuess M obj.target) hε
  set res := guessingVISolveSSP M obj ε
  have hlow_approx : IsEpsApprox res.lower (valSSP M obj) ε := by
    change ‖res.lower - valSSP M obj‖ ≤ ε
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    have hs := hbr s
    have he := (le_abs_self _).trans ((norm_le_pi_norm _ s).trans herr)
    rw [Pi.sub_apply] at he
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [res, guessingVISolveSSP]
    exact ⟨by linarith, by linarith⟩
  have hhigh_approx : IsEpsApprox res.upper (valSSP M obj) ε := by
    change ‖res.upper - valSSP M obj‖ ≤ ε
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    have hs := hbr s
    have he := (le_abs_self _).trans ((norm_le_pi_norm _ s).trans herr)
    rw [Pi.sub_apply] at he
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    dsimp only [res, guessingVISolveSSP]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hprep_steps, hprep_space, hbr, herr, hlow_approx, hhigh_approx, hupd.trans ?_⟩
  set N := Fintype.card S
  set I := markToGuess M obj.target
  set k_I := (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I)
  set L := sspLogFactor N obj.wMax M.minTransProb ε
  have hk_real : (k_I : ℝ) ≤ Real.sqrt N := by
    calc (k_I : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_le.mpr hk_le
      _ ≤ Real.sqrt N := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq, ← Nat.cast_mul]
          exact Nat.cast_le.mpr (Nat.sqrt_le N)
  have hpow_ge : M.minTransProb ^ Nat.sqrt N ≤ M.minTransProb ^ k_I :=
    pow_le_pow_of_le_one M.minTransProb_pos.le M.minTransProb_le_one hk_le
  have hdiv_le : ((k_I : ℝ) + 1) / M.minTransProb ^ k_I ≤
      (Real.sqrt N + 1) / M.minTransProb ^ Nat.sqrt N :=
    div_le_div₀ (by positivity) (by linarith) (pow_pos M.minTransProb_pos _) hpow_ge
  have hI_floor : I.card ≤ Nat.floor (9 * Real.sqrt N) :=
    Nat.le_floor hI_card
  have hL_ge1 : 1 ≤ L := by
    dsimp [L, sspLogFactor]
    have h1 : 0 ≤ Real.log (max 2 (4 * obj.wMax / ε)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    have h2 : 0 ≤ Real.log (2 * ((N : ℝ) + 1) / M.minTransProb) :=
      Real.log_nonneg ((one_le_div M.minTransProb_pos).mpr
        (M.minTransProb_le_one.trans (by linarith [Nat.cast_nonneg (α := ℝ) N])))
    have hNL : 0 ≤ ((N : ℝ) + 1) * Real.log (2 * ((N : ℝ) + 1) / M.minTransProb) :=
      mul_nonneg (by positivity) h2
    linarith
  have hL_pos : 0 < L := by linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hbase_le : ((I.card : ℝ) + 1) * L ≤ (9 * Real.sqrt N + 1) * L :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hbase_ge1 : 1 ≤ (9 * Real.sqrt N + 1) * L := by
    have : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg N
    nlinarith
  have hexp_le : (((I.card : ℝ) + 1) * L) ^ (I.card + 1) ≤
      ((9 * Real.sqrt N + 1) * L) ^ (Nat.floor (9 * Real.sqrt N) + 1) :=
    (pow_le_pow_left₀ (mul_nonneg (by positivity) hL_pos.le) hbase_le _).trans
      (pow_le_pow_right₀ hbase_ge1 (Nat.add_le_add_right hI_floor 1))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hexp_le
    (pow_nonneg (mul_nonneg (by positivity) hL_pos.le) _)
    (mul_nonneg (by positivity)
      (div_nonneg (by positivity) (pow_nonneg M.minTransProb_pos.le _)))

private def mcPairPMF {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b) : PMF α :=
  ⟨fun x ↦ if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0, by
    have h1 := (hasSum_ite_eq a (1 / 2 : ℝ≥0∞)).add (hasSum_ite_eq b (1 / 2 : ℝ≥0∞))
    rw [ENNReal.add_halves] at h1
    refine h1.congr_fun fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hne]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]⟩

@[simp] private theorem mcPairPMF_apply {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b)
    (x : α) :
    mcPairPMF a b hne x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 :=
  rfl

/-- **Joint Non-Vacuity Witness for Headline Theorem 1 (`subexponential_mc_reach_nonvacuous`)**:
exhibits a non-degenerate 4-state genuinely probabilistic multi-level contracting Markov chain
(`M.minTransProb < 1`, `2 ≤ M.mcNumLevels obj.target`) simultaneously satisfying all hypotheses of
`subexponential_mc_reach` and `subexponential_mc_ssp`. -/
theorem subexponential_mc_reach_nonvacuous :
    ∃ (M : MDP (Fin 4)) (objR : ReachObj M) (objS : SSPObj M),
      M.IsMarkovChain ∧ M.IsContracting objR.target ∧ M.IsContracting objS.target ∧
      M.minTransProb < 1 ∧ 2 ≤ M.mcNumLevels objR.target ∧
      IsEpsApprox (guessingVISolveReach M objR (1 / 10)).lower (valReach M objR) (1 / 10) ∧
      IsEpsApprox (guessingVISolveSSP M objS (1 / 10)).lower (valSSP M objS) (1 / 10) := by
  let p2 : PMF (Fin 4) := mcPairPMF 0 1 (by decide)
  let M : MDP (Fin 4) :=
    { isProb := fun x ↦ x == 2
      edges := fun x ↦ match x with
        | 0 => {0}
        | 1 => {1}
        | 2 => {0, 1}
        | 3 => {2}
      prob := fun x ↦ if x = 2 then p2 else PMF.pure x
      edges_nonempty := fun x ↦ by fin_cases x <;> simp
      edges_prob_iff := fun x hx y ↦ by
        have hx2 : x = 2 := by fin_cases x <;> simp at hx ⊢
        subst hx2
        fin_cases y <;> simp [p2] }
  let T : Set (Fin 4) := {0, 1}
  let objR : ReachObj M :=
    { target := T
      target_nonempty := ⟨0, Or.inl rfl⟩
      target_absorbing := fun s hs ↦ by
        rcases hs with rfl | rfl <;> simp [M]
      weight := fun x ↦ if x = 0 then 0 else 2
      weight_nonneg := fun x _ ↦ by split_ifs <;> norm_num }
  let objS : SSPObj M :=
    { target := T
      target_nonempty := ⟨0, Or.inl rfl⟩
      target_absorbing := fun s hs ↦ by
        rcases hs with rfl | rfl <;> simp [M]
      weight := fun _ ↦ 1
      weight_pos := fun _ ↦ zero_lt_one }
  have hMC : M.IsMarkovChain := by
    intro s hs
    fin_cases s
    · exact ⟨0, by simp [M], fun y hy ↦ by simpa [M] using hy⟩
    · exact ⟨1, by simp [M], fun y hy ↦ by simpa [M] using hy⟩
    · simp [M] at hs
    · exact ⟨2, by simp [M], fun y hy ↦ by simpa [M] using hy⟩
  have hC : M.IsContracting T := by
    intro σ x
    fin_cases x
    · exact reachesSet_of_mem (Or.inl rfl)
    · exact reachesSet_of_mem (Or.inr rfl)
    · exact ⟨0, Or.inl rfl,
        Relation.ReflTransGen.single (by rw [M.inducedChain_of_isProb σ rfl]; simp [M, p2])⟩
    · have hch3 : σ.choose 3 = 2 := by simpa [M] using σ.choose_mem 3 rfl
      refine ⟨0, Or.inl rfl, Relation.ReflTransGen.head (b := 2)
        (by rw [M.inducedChain_of_not_isProb σ rfl]; simp [hch3]) ?_⟩
      exact Relation.ReflTransGen.single (by rw [M.inducedChain_of_isProb σ rfl]; simp [M, p2])
  have hmin_lt1 : M.minTransProb < 1 := by
    have hle := M.minTransProb_le_prob (s := 2) (s' := 0) rfl (by simp [M, p2])
    have hp20 : (M.prob 2 0).toReal = 1 / 2 := by
      simp [M, p2]
    linarith
  have hlvl_ge2 : 2 ≤ M.mcNumLevels T := by
    have hreach : AllReachSet M.mcChain T := hC (Classical.arbitrary _)
    have hlvl3 : 2 ≤ levelIndex M.mcChain T 3 := by
      by_contra! hlt2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : levelIndex M.mcChain T 3 ≤ 1) with
        h0 | h1
      · have hmem := (levelIndex_eq_zero_iff_of_allReachSet hreach 3).mp h0
        simp [T] at hmem
      · obtain ⟨s', hs'_step, hs'_lvl⟩ := levelIndex_step_pred h1
        have hstep3 : M.mcChain 3 = PMF.pure 2 := M.mcChain_of_edges_eq_singleton rfl rfl
        have hs'2 : s' = 2 := by
          by_contra hne
          simp [hstep3, PMF.pure_apply, hne] at hs'_step
        subst hs'2
        have hmem2 := (levelIndex_eq_zero_iff_of_allReachSet hreach 2).mp hs'_lvl
        simp [T] at hmem2
    exact hlvl3.trans (levelIndex_le_numLevels M.mcChain T 3)
  obtain ⟨_, _, _, _, hR_approx, _, _⟩ := subexponential_mc_reach hMC (obj := objR) hC
    (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨_, _, _, _, hS_approx, _, _⟩ := subexponential_mc_ssp hMC (obj := objS) hC
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨M, objR, objS, hMC, hC, hC, hmin_lt1, hlvl_ge2, hR_approx, hS_approx⟩

end SubexponentialComplexityAndTheorem1

end Papers.arxiv_2505_06769
