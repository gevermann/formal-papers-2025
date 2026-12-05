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

public import Papers.arxiv_2505_06769.MarkovChainVI

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3.4: Recursive Guessing Value Iteration for Preprocessed Markov Chains

This module formalizes Section 3.4 (`main.tex:689–764`) of `arXiv:2505.06769` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Base-case Interval Value Iteration (`iviSolveReach`, `iviSolveSSP`)**: runs `k * t` Bellman
  updates (`k = M.mcNumLevels T`) to achieve `l ≤ val ≤ u` and `‖u - l‖ ≤ ε`.
* **Algorithm 2 (`\label{Algorithm: Approximate Value of preprocessed MC}`,
  `solveWithGuessingSetReach`, `solveWithGuessingSetSSP`)**: recursive binary-search guessing over a
  marked set `I : Finset S`, halving `[l_s, u_s]` via Corollary 1 and Lemma 3 until
  `u_s - l_s ≤ ε / 2`, followed by two `ε / 4`-accurate solves on `M[s = l_s]` and `M[s = u_s]`.
* **Lemma 7 (`\label{Result: Correctness of guessing}`, `solveWithGuessingSetReach_correct`,
  `solveWithGuessingSetSSP_correct`)**: soundness (`l ≤ val ≤ u`) and `ε`-accuracy (`‖u - l‖ ≤ ε`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section ReductionHelpers

variable {S : Type*} [Fintype S]

/-- Output bundle of Algorithms 2 and 3 (`main.tex:703–747, 767–773`), recording lower and upper
value bounds together with the total number of state Bellman updates executed. -/
structure ApproxResult (S : Type*) where
  /-- Certified lower-bound vector `\underline{v}`. -/
  lower : S → ℝ
  /-- Certified upper-bound vector `\overline{v}`. -/
  upper : S → ℝ
  /-- Total single-state Bellman updates (`|S|` per full-vector iteration, `1` per single-state
  query). -/
  bellmanUpdates : ℕ

/-- Making a state absorbing never decreases `MDP.minTransProb`. -/
theorem MDP.minTransProb_le_makeAbsorbing (P : MDP S) (s : S) :
    P.minTransProb ≤ (P.makeAbsorbing s).minTransProb := by
  refine MDP.le_minTransProb P.minTransProb_le_one fun a b hpa hne ↦ ?_
  have has : a ≠ s := fun h0 ↦ by subst h0; simp at hpa
  rw [MDP.makeAbsorbing_isProb_of_ne P has] at hpa
  rw [MDP.makeAbsorbing_prob_of_ne P has] at hne ⊢
  exact P.minTransProb_le_prob hpa hne

/-- Making a set of states absorbing never decreases `MDP.minTransProb`. -/
theorem MDP.minTransProb_le_makeSetAbsorbing (P : MDP S) (I : Set S) :
    P.minTransProb ≤ (P.makeSetAbsorbing I).minTransProb := by
  refine MDP.le_minTransProb P.minTransProb_le_one fun a b hpa hne ↦ ?_
  have haI : a ∉ I := fun h0 ↦ by simp [h0] at hpa
  rw [MDP.makeSetAbsorbing_isProb_of_notMem P haI] at hpa
  rw [MDP.makeSetAbsorbing_prob_of_notMem P haI] at hne ⊢
  exact P.minTransProb_le_prob hpa hne

/-- Sequential single-state absorption commutes with set absorption. -/
theorem MDP.makeAbsorbing_makeSetAbsorbing (P : MDP S) (s : S) (J : Set S) :
    (P.makeAbsorbing s).makeSetAbsorbing J = P.makeSetAbsorbing (insert s J) := by
  refine MDP.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · by_cases hxs : x = s
    · subst x; by_cases hsJ : s ∈ J <;> simp [hsJ]
    · by_cases hxJ : x ∈ J <;> simp [hxs, hxJ]
  · by_cases hxs : x = s
    · subst x; by_cases hsJ : s ∈ J <;> simp [hsJ]
    · by_cases hxJ : x ∈ J <;> simp [hxs, hxJ]
  · by_cases hxs : x = s
    · subst x; by_cases hsJ : s ∈ J <;> simp [hsJ]
    · by_cases hxJ : x ∈ J <;> simp [hxs, hxJ]

/-- Reduced `ReachObj` on `P.makeAbsorbing s` assigning terminal weight `max 0 γ` at `s`. -/
@[expose] def ReachObj.makeAbsorbing {P : MDP S} (obj : ReachObj P) (s : S) (γ : ℝ) :
    ReachObj (P.makeAbsorbing s) where
  target := insert s obj.target
  target_nonempty := Set.insert_nonempty s obj.target
  target_absorbing x hx := by
    change (P.makeAbsorbing s).edges x = {x}
    by_cases hxs : x = s
    · subst x; exact P.makeAbsorbing_edges_self s
    · rcases hx with rfl | hxT
      · exact absurd rfl hxs
      · rw [P.makeAbsorbing_edges_of_ne hxs]
        exact obj.target_absorbing x hxT
  weight y := @ite _ (y = s) (Classical.propDecidable _) (max 0 γ) (obj.weight y)
  weight_nonneg y hy := by
    by_cases hys : y = s
    · simp [hys]
    · rcases hy with rfl | hyT
      · exact absurd rfl hys
      · simp [hys, obj.weight_nonneg y hyT]

@[simp] theorem ReachObj.makeAbsorbing_target {P : MDP S} (obj : ReachObj P) (s : S) (γ : ℝ) :
    (obj.makeAbsorbing s γ).target = insert s obj.target := by rfl

@[simp] theorem ReachObj.makeAbsorbing_weight_self {P : MDP S} (obj : ReachObj P) (s : S) (γ : ℝ) :
    (obj.makeAbsorbing s γ).weight s = max 0 γ := by
  simp [ReachObj.makeAbsorbing]

@[simp] theorem ReachObj.makeAbsorbing_weight_of_ne {P : MDP S} (obj : ReachObj P) {s y : S}
    (γ : ℝ) (hy : y ≠ s) : (obj.makeAbsorbing s γ).weight y = obj.weight y := by
  simp [ReachObj.makeAbsorbing, hy]

/-- When `γ ≤ obj.wMax`, `(obj.makeAbsorbing s γ).wMax ≤ obj.wMax`. -/
theorem ReachObj.wMax_makeAbsorbing_le {P : MDP S} (obj : ReachObj P) (s : S) {γ : ℝ}
    (hγ : γ ≤ obj.wMax) : (obj.makeAbsorbing s γ).wMax ≤ obj.wMax := by
  refine ReachObj.wMax_le_of_forall_le _ fun x hx_mem ↦ ?_
  by_cases hxs : x = s
  · subst hxs; simp [max_le obj.wMax_nonneg hγ]
  · rcases hx_mem with rfl | hxT
    · exact absurd rfl hxs
    · simp [hxs, obj.weight_le_wMax hxT]

/-- Reduced `SSPObj` on `P.makeAbsorbing s` assigning positive weight `if 0 < γ then γ else
obj.wMin` at `s`. -/
@[expose] def SSPObj.makeAbsorbing {P : MDP S} (obj : SSPObj P) (s : S) (γ : ℝ) :
    SSPObj (P.makeAbsorbing s) where
  target := insert s obj.target
  target_nonempty := Set.insert_nonempty s obj.target
  target_absorbing x hx := by
    change (P.makeAbsorbing s).edges x = {x}
    by_cases hxs : x = s
    · subst x; exact P.makeAbsorbing_edges_self s
    · rcases hx with rfl | hxT
      · exact absurd rfl hxs
      · rw [P.makeAbsorbing_edges_of_ne hxs]
        exact obj.target_absorbing x hxT
  weight y := @ite _ (y = s) (Classical.propDecidable _) (if 0 < γ then γ else obj.wMin)
    (obj.weight y)
  weight_pos y := by
    by_cases hys : y = s
    · subst hys
      simp only [↓reduceIte]
      split_ifs with hpos
      · exact hpos
      · exact obj.wMin_pos
    · simp [hys, obj.weight_pos y]

@[simp] theorem SSPObj.makeAbsorbing_target {P : MDP S} (obj : SSPObj P) (s : S) (γ : ℝ) :
    (obj.makeAbsorbing s γ).target = insert s obj.target := by rfl

@[simp] theorem SSPObj.makeAbsorbing_weight_self {P : MDP S} (obj : SSPObj P) (s : S) (γ : ℝ) :
    (obj.makeAbsorbing s γ).weight s = if 0 < γ then γ else obj.wMin := by
  simp [SSPObj.makeAbsorbing]

@[simp] theorem SSPObj.makeAbsorbing_weight_of_ne {P : MDP S} (obj : SSPObj P) {s y : S}
    (γ : ℝ) (hy : y ≠ s) : (obj.makeAbsorbing s γ).weight y = obj.weight y := by
  simp [SSPObj.makeAbsorbing, hy]

/-- Upper bound on `(obj.makeAbsorbing s γ).wMax` when `γ ≤ max B obj.wMax`. -/
theorem SSPObj.wMax_makeAbsorbing_le {P : MDP S} (obj : SSPObj P) (s : S) {γ B : ℝ}
    (hw : obj.wMax ≤ B) (hγ : γ ≤ B) : (obj.makeAbsorbing s γ).wMax ≤ B := by
  refine SSPObj.wMax_le_of_forall_le _ fun x ↦ ?_
  by_cases hxs : x = s
  · subst hxs
    rw [SSPObj.makeAbsorbing_weight_self]
    split_ifs
    · exact hγ
    · exact obj.wMin_le_wMax.trans hw
  · rw [SSPObj.makeAbsorbing_weight_of_ne _ _ hxs]
    exact (obj.weight_le_wMax x).trans hw

end ReductionHelpers

section ArithmeticBounds

/-- Elementary bound `1 / 2 ≤ Real.log 2` derived directly from `Real.one_sub_le_exp_neg`. -/
private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.one_sub_le_exp_neg (1 / 2 : ℝ)]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at this
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log hexp_pos h2

/-- Number of `k`-step IVI blocks required to shrink initial interval width `C` below `ε` at rate
`1 - δk`. -/
@[expose] def iviBlocks (C ε δk : ℝ) : ℕ :=
  if C ≤ ε then 1 else Nat.ceil (Real.log (C / ε) / δk) + 2

theorem iviBlocks_spec {C ε δk : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hδ0 : 0 < δk)
    (hδ1 : δk ≤ 1) :
    1 ≤ iviBlocks C ε δk ∧
      (1 - δk) ^ (iviBlocks C ε δk - 1) * C ≤ ε ∧
      (iviBlocks C ε δk : ℝ) ≤ Real.log (max 1 (C / ε)) / δk + 3 := by
  unfold iviBlocks
  split_ifs with hle
  · refine ⟨le_rfl, by simpa using hle, ?_⟩
    have hlog_nn : 0 ≤ Real.log (max 1 (C / ε)) :=
      Real.log_nonneg (le_max_left 1 (C / ε))
    have hdiv_nn : 0 ≤ Real.log (max 1 (C / ε)) / δk := div_nonneg hlog_nn hδ0.le
    linarith
  · push Not at hle
    have hC_pos : 0 < C := hε.trans hle
    have hratio_gt1 : 1 < C / ε := (one_lt_div hε).mpr hle
    have hlog_pos : 0 < Real.log (C / ε) := Real.log_pos hratio_gt1
    have hx_pos : 0 ≤ Real.log (C / ε) / δk := div_nonneg hlog_pos.le hδ0.le
    set n := Nat.ceil (Real.log (C / ε) / δk)
    refine ⟨by omega, ?_, ?_⟩
    · have hn_ge : Real.log (C / ε) / δk ≤ ((n + 1 : ℕ) : ℝ) := by
        exact (Nat.le_ceil _).trans (by norm_cast; omega)
      have hmul_ge : Real.log (C / ε) ≤ ((n + 1 : ℕ) : ℝ) * δk :=
        (div_le_iff₀ hδ0).mp hn_ge
      have h1sub : 1 - δk ≤ Real.exp (-δk) := Real.one_sub_le_exp_neg δk
      have hpow_le : (1 - δk) ^ (n + 1) ≤ Real.exp (-(((n + 1 : ℕ) : ℝ) * δk)) := by
        calc (1 - δk) ^ (n + 1)
            ≤ (Real.exp (-δk)) ^ (n + 1) :=
              pow_le_pow_left₀ (by linarith) h1sub (n + 1)
          _ = Real.exp (((n + 1 : ℕ) : ℝ) * (-δk)) := (Real.exp_nat_mul (-δk) (n + 1)).symm
          _ = Real.exp (-(((n + 1 : ℕ) : ℝ) * δk)) := by ring_nf
      have hexp_le : Real.exp (-(((n + 1 : ℕ) : ℝ) * δk)) ≤ ε / C := by
        have hneg : -(((n + 1 : ℕ) : ℝ) * δk) ≤ Real.log (ε / C) := by
          have hinv : Real.log (ε / C) = -Real.log (C / ε) := by
            rw [← inv_div, Real.log_inv]
          linarith
        exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (div_pos hε hC_pos))
      have hprod := mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) hC
      have hcancel : ε / C * C = ε := div_mul_cancel₀ ε hC_pos.ne'
      simpa [Nat.add_sub_cancel, hcancel] using hprod
    · have hceil_lt : (n : ℝ) ≤ Real.log (C / ε) / δk + 1 :=
        (Nat.ceil_lt_add_one hx_pos).le
      rw [max_eq_right hratio_gt1.le]
      push_cast
      linarith

/-- Number of binary-search halving rounds to shrink interval width `W₀` to at most `ε / 2`. -/
@[expose] def halveRounds (W₀ ε : ℝ) : ℕ :=
  if W₀ ≤ ε / 2 then 0 else Nat.log 2 (Nat.ceil (2 * W₀ / ε)) + 1

theorem halveRounds_spec {W₀ ε : ℝ} (_hW : 0 ≤ W₀) (hε : 0 < ε) :
    W₀ / (2 : ℝ) ^ halveRounds W₀ ε ≤ ε / 2 ∧
      (halveRounds W₀ ε : ℝ) ≤ 2 * Real.log (max 2 (4 * W₀ / ε)) + 2 := by
  unfold halveRounds
  split_ifs with hle
  · refine ⟨by simpa using hle, ?_⟩
    have hlog_nn : 0 ≤ Real.log (max 2 (4 * W₀ / ε)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    linarith
  · push Not at hle
    have hgt1 : 1 < 2 * W₀ / ε := by
      rw [one_lt_div hε]; linarith
    set m := Nat.ceil (2 * W₀ / ε)
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
    constructor
    · have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
      have hpow_ge : 2 * W₀ / ε ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hm_lt.le)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by positivity
      rw [div_le_iff₀ hpow_pos]
      have := (div_le_iff₀ hε).mp hpow_ge
      linarith
    · have hpow_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_le_max : (m : ℝ) ≤ max 2 (4 * W₀ / ε) := by
        refine ( ?_ : (m : ℝ) ≤ 4 * W₀ / ε).trans (le_max_right _ _)
        have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * W₀ / ε)).le
        have h4 : 4 * W₀ / ε = 2 * (2 * W₀ / ε) := by ring
        have : 2 * W₀ / ε + 1 ≤ 4 * W₀ / ε := by linarith
        exact hlt.trans this
      have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (max 2 (4 * W₀ / ε)) :=
        Real.log_le_log (by positivity) ((by exact_mod_cast hpow_le :
          (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ)).trans hm_le_max)
      rw [Real.log_pow] at hlog_le
      have hlog2 := one_half_le_log_two
      have hn_nn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith

end ArithmeticBounds

section RecursiveGuessingAlgorithm

variable {S : Type*} [Fintype S]

/-- Base-case Interval Value Iteration solver (`I = ∅`) for Weighted Reachability
(`main.tex:706–708`). -/
@[expose] def iviSolveReach (M : MDP S) (obj : ReachObj M) (ε : ℝ) : ApproxResult S :=
  let k := M.mcNumLevels obj.target
  let t := iviBlocks obj.wMax ε (M.minTransProb ^ k)
  { lower := (reachBellmanMDP M obj.target obj.weight)^[k * t] (initialLowerReach obj)
    upper := (reachBellmanMDP M obj.target obj.weight)^[k * t] (initialUpperReach obj)
    bellmanUpdates := 2 * Fintype.card S * k * t }

/-- Base-case Interval Value Iteration solver (`I = ∅`) for SSP (`main.tex:706–708`). -/
@[expose] def iviSolveSSP (M : MDP S) (obj : SSPObj M) (ε : ℝ) : ApproxResult S :=
  let k := M.mcNumLevels obj.target
  let C := obj.wMax * ((k : ℝ) + 1) / M.minTransProb ^ k
  let t := iviBlocks C ε (M.minTransProb ^ k)
  { lower := (sspBellmanMDP M obj.target obj.weight)^[k * t] (initialLowerSSP obj)
    upper := (sspBellmanMDP M obj.target obj.weight)^[k * t] (initialUpperSSP M obj k)
    bellmanUpdates := 2 * Fintype.card S * k * t }

private theorem iviSolveReach_spec {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let res := iviSolveReach M obj ε
    (∀ s, res.lower s ≤ valReach M obj s ∧ valReach M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε := by
  intro res
  dsimp only [res, iviSolveReach]
  set k := M.mcNumLevels obj.target
  obtain ⟨ht1, ht_err, _⟩ := iviBlocks_spec obj.wMax_nonneg hε
    (pow_pos M.minTransProb_pos k) (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)
  refine ⟨fun s ↦ ?_, ?_⟩
  · obtain ⟨hl, hu, _⟩ := levels_vi_reach hMC hC ht1 (s := s) rfl
    exact ⟨hl, hu⟩
  · rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    obtain ⟨hl, hu, hdiff⟩ := levels_vi_reach hMC hC ht1 (s := s) rfl
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hle1 : 1 - M.minTransProb ^ M.mcLevelIndex obj.target s ≤ 1 := by
      linarith [pow_nonneg M.minTransProb_pos.le (M.mcLevelIndex obj.target s)]
    have hpow_nn : 0 ≤ (1 - M.minTransProb ^ k) ^ (iviBlocks obj.wMax ε (M.minTransProb ^ k) - 1) :=
      pow_nonneg (sub_nonneg.mpr (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)) _
    have h1 : (1 - M.minTransProb ^ M.mcLevelIndex obj.target s) *
        (1 - M.minTransProb ^ k) ^ (iviBlocks obj.wMax ε (M.minTransProb ^ k) - 1) * obj.wMax ≤
        (1 - M.minTransProb ^ k) ^ (iviBlocks obj.wMax ε (M.minTransProb ^ k) - 1) * obj.wMax := by
      refine mul_le_mul_of_nonneg_right ?_ obj.wMax_nonneg
      nlinarith
    exact hdiff.trans (h1.trans ht_err)

private theorem iviSolveSSP_spec {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let res := iviSolveSSP M obj ε
    (∀ s, res.lower s ≤ valSSP M obj s ∧ valSSP M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε := by
  intro res
  dsimp only [res, iviSolveSSP]
  set k := M.mcNumLevels obj.target
  set C := obj.wMax * ((k : ℝ) + 1) / M.minTransProb ^ k
  have hC_nn : 0 ≤ C := by
    dsimp [C]; have := obj.wMax_pos; have := M.minTransProb_pos; positivity
  obtain ⟨ht1, ht_err, _⟩ := iviBlocks_spec hC_nn hε
    (pow_pos M.minTransProb_pos k) (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)
  refine ⟨fun s ↦ ?_, ?_⟩
  · obtain ⟨hl, hu, _⟩ := levels_vi_ssp hMC hC ht1 (s := s) rfl
    exact ⟨hl, hu⟩
  · rw [pi_norm_le_iff_of_nonneg hε.le]
    intro s
    obtain ⟨hl, hu, hdiff⟩ := levels_vi_ssp hMC hC ht1 (s := s) rfl
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hle1 : 1 - M.minTransProb ^ M.mcLevelIndex obj.target s ≤ 1 := by
      linarith [pow_nonneg M.minTransProb_pos.le (M.mcLevelIndex obj.target s)]
    have hpow_nn : 0 ≤ (1 - M.minTransProb ^ k) ^ (iviBlocks C ε (M.minTransProb ^ k) - 1) :=
      pow_nonneg (sub_nonneg.mpr (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one)) _
    have h1 : (1 - M.minTransProb ^ M.mcLevelIndex obj.target s) *
        (1 - M.minTransProb ^ k) ^ (iviBlocks C ε (M.minTransProb ^ k) - 1) * C ≤
        (1 - M.minTransProb ^ k) ^ (iviBlocks C ε (M.minTransProb ^ k) - 1) * C := by
      refine mul_le_mul_of_nonneg_right ?_ hC_nn
      nlinarith
    exact hdiff.trans (h1.trans ht_err)

/-- Auxiliary binary-search loop inside Algorithm 2 for Reachability (`main.tex:713–737`). -/
@[expose] def bsearchReachAux (subSolve : ℝ → ℝ →
  ApproxResult S) (M : MDP S) (obj : ReachObj M) (s : S)
    (ε : ℝ) : ℕ → ℝ → ℝ → ℕ → ℝ × ℝ × ℕ
  | 0, l_s, u_s, acc => (l_s, u_s, acc)
  | r + 1, l_s, u_s, acc =>
    if u_s - l_s ≤ ε / 2 then (l_s, u_s, acc)
    else
      let γ := (l_s + u_s) / 2
      let ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
      let sub := subSolve γ ε'
      let γLow := reachBellmanMDP M obj.target obj.weight sub.lower s
      let γHigh := reachBellmanMDP M obj.target obj.weight sub.upper s
      let nextBounds :=
        if γLow > γ then (γ, u_s)
        else if γHigh < γ then (l_s, γ)
        else ((l_s + γ) / 2, (u_s + γ) / 2)
      bsearchReachAux subSolve M obj s ε r nextBounds.1 nextBounds.2 (acc + sub.bellmanUpdates + 2)

/-- Recursive helper for **Algorithm 2 (`solveWithGuessingSetReach`, `main.tex:703–747`)** indexed
by
cardinality fuel `m = I.card`. -/
@[expose] def solveGuessAuxReach : ℕ → (M : MDP S) → ReachObj M → Finset S → ℝ → ApproxResult S
  | 0, M, obj, _, ε => iviSolveReach M obj ε
  | m + 1, M, obj, I, ε => by
    classical
    exact if hI : I.Nonempty then
      let s := hI.choose
      let I' := I.erase s
      let subSolve := fun γ ε' ↦
        solveGuessAuxReach m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
      let l₀ := initialLowerReach obj s
      let u₀ := initialUpperReach obj s
      let R := halveRounds (u₀ - l₀) ε
      let (l_s, u_s, bsUpdates) := bsearchReachAux subSolve M obj s ε R l₀ u₀ 0
      let resLow := subSolve l_s (ε / 4)
      let resHigh := subSolve u_s (ε / 4)
      { lower := resLow.lower
        upper := resHigh.upper
        bellmanUpdates := bsUpdates + resLow.bellmanUpdates + resHigh.bellmanUpdates }
    else iviSolveReach M obj ε

/-- **Algorithm 2 (`\Call{ApproximateValue}{M, I, \varepsilon}`, `main.tex:703–747`,
Reachability)**. -/
abbrev solveWithGuessingSetReach (M : MDP S) (obj : ReachObj M) (I : Finset S) (ε : ℝ) :
    ApproxResult S :=
  solveGuessAuxReach I.card M obj I ε

@[simp] theorem solveGuessAuxReach_zero_bellmanUpdates (M : MDP S) (obj : ReachObj M)
    (I : Finset S) (ε : ℝ) :
    (solveGuessAuxReach 0 M obj I ε).bellmanUpdates =
      2 * Fintype.card S * M.mcNumLevels obj.target *
        iviBlocks obj.wMax ε (M.minTransProb ^ M.mcNumLevels obj.target) :=
  rfl

theorem solveGuessAuxReach_succ_bellmanUpdates_of_nonempty [DecidableEq S] (m : ℕ) (M : MDP S)
    (obj : ReachObj M) {I : Finset S} (hI : I.Nonempty) (ε : ℝ) :
    let s := hI.choose
    let subSolve := fun γ ε' ↦
      solveGuessAuxReach m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) (I.erase s) ε'
    let l₀ := initialLowerReach obj s
    let u₀ := initialUpperReach obj s
    let R := halveRounds (u₀ - l₀) ε
    let bs := bsearchReachAux subSolve M obj s ε R l₀ u₀ 0
    (solveGuessAuxReach (m + 1) M obj I ε).bellmanUpdates =
      bs.2.2 + (subSolve bs.1 (ε / 4)).bellmanUpdates +
        (subSolve bs.2.1 (ε / 4)).bellmanUpdates := by
  have h_erase : ∀ (inst1 inst2 : DecidableEq S) (x : S),
      @Finset.erase S inst1 I x = @Finset.erase S inst2 I x := fun inst1 inst2 x ↦ by
    have hinst : inst1 = inst2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    rw [hinst]
  simp only [solveGuessAuxReach, hI, ↓reduceDIte, h_erase _ ‹DecidableEq S›]

@[simp] theorem bsearchReachAux_zero (subSolve : ℝ → ℝ → ApproxResult S) (M : MDP S)
    (obj : ReachObj M) (s : S) (ε l_s u_s : ℝ) (acc : ℕ) :
    bsearchReachAux subSolve M obj s ε 0 l_s u_s acc = (l_s, u_s, acc) := rfl

theorem bsearchReachAux_succ (subSolve : ℝ → ℝ → ApproxResult S) (M : MDP S)
    (obj : ReachObj M) (s : S) (ε : ℝ) (r : ℕ) (l_s u_s : ℝ) (acc : ℕ) :
    bsearchReachAux subSolve M obj s ε (r + 1) l_s u_s acc =
      if u_s - l_s ≤ ε / 2 then (l_s, u_s, acc)
      else
        let γ := (l_s + u_s) / 2
        let ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
        let sub := subSolve γ ε'
        let γLow := reachBellmanMDP M obj.target obj.weight sub.lower s
        let γHigh := reachBellmanMDP M obj.target obj.weight sub.upper s
        let nextBounds :=
          if γLow > γ then (γ, u_s)
          else if γHigh < γ then (l_s, γ)
          else ((l_s + γ) / 2, (u_s + γ) / 2)
        bsearchReachAux subSolve M obj s ε r nextBounds.1 nextBounds.2
          (acc + sub.bellmanUpdates + 2) := rfl

/-- Auxiliary binary-search loop inside Algorithm 2 for SSP (`main.tex:713–737`). -/
@[expose] def bsearchSSPAux (subSolve : ℝ → ℝ → ApproxResult S) (M : MDP S) (obj : SSPObj M) (s : S)
    (ε : ℝ) : ℕ → ℝ → ℝ → ℕ → ℝ × ℝ × ℕ
  | 0, l_s, u_s, acc => (l_s, u_s, acc)
  | r + 1, l_s, u_s, acc =>
    if u_s - l_s ≤ ε / 2 then (l_s, u_s, acc)
    else
      let γ := (l_s + u_s) / 2
      let ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
      let sub := subSolve γ ε'
      let γLow := sspBellmanMDP M obj.target obj.weight sub.lower s
      let γHigh := sspBellmanMDP M obj.target obj.weight sub.upper s
      let nextBounds :=
        if γLow > γ then (γ, u_s)
        else if γHigh < γ then (l_s, γ)
        else ((l_s + γ) / 2, (u_s + γ) / 2)
      bsearchSSPAux subSolve M obj s ε r nextBounds.1 nextBounds.2 (acc + sub.bellmanUpdates + 2)

/-- Recursive helper for **Algorithm 2 (`solveWithGuessingSetSSP`, `main.tex:703–747`)** indexed by
cardinality fuel `m = I.card`. -/
@[expose] def solveGuessAuxSSP : ℕ → (M : MDP S) → SSPObj M → Finset S → ℝ → ApproxResult S
  | 0, M, obj, _, ε => iviSolveSSP M obj ε
  | m + 1, M, obj, I, ε => by
    classical
    exact if hI : I.Nonempty then
      let s := hI.choose
      let I' := I.erase s
      let subSolve := fun γ ε' ↦
        solveGuessAuxSSP m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
      let l₀ := initialLowerSSP obj s
      let u₀ := initialUpperSSP M obj (Fintype.card S) s
      let R := halveRounds (u₀ - l₀) ε
      let (l_s, u_s, bsUpdates) := bsearchSSPAux subSolve M obj s ε R l₀ u₀ 0
      let resLow := subSolve l_s (ε / 4)
      let resHigh := subSolve u_s (ε / 4)
      { lower := resLow.lower
        upper := resHigh.upper
        bellmanUpdates := bsUpdates + resLow.bellmanUpdates + resHigh.bellmanUpdates }
    else iviSolveSSP M obj ε

/-- **Algorithm 2 (`\Call{ApproximateValue}{M, I, \varepsilon}`, `main.tex:703–747`, SSP)**. -/
abbrev solveWithGuessingSetSSP (M : MDP S) (obj : SSPObj M) (I : Finset S) (ε : ℝ) :
    ApproxResult S :=
  solveGuessAuxSSP I.card M obj I ε

@[simp] theorem solveGuessAuxSSP_zero_bellmanUpdates (M : MDP S) (obj : SSPObj M)
    (I : Finset S) (ε : ℝ) :
    (solveGuessAuxSSP 0 M obj I ε).bellmanUpdates =
      2 * Fintype.card S * M.mcNumLevels obj.target *
        iviBlocks (obj.wMax * ((M.mcNumLevels obj.target : ℝ) + 1) /
          M.minTransProb ^ M.mcNumLevels obj.target)
          ε (M.minTransProb ^ M.mcNumLevels obj.target) :=
  rfl

theorem solveGuessAuxSSP_succ_bellmanUpdates_of_nonempty [DecidableEq S] (m : ℕ) (M : MDP S)
    (obj : SSPObj M) {I : Finset S} (hI : I.Nonempty) (ε : ℝ) :
    let s := hI.choose
    let subSolve := fun γ ε' ↦
      solveGuessAuxSSP m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) (I.erase s) ε'
    let l₀ := initialLowerSSP obj s
    let u₀ := initialUpperSSP M obj (Fintype.card S) s
    let R := halveRounds (u₀ - l₀) ε
    let bs := bsearchSSPAux subSolve M obj s ε R l₀ u₀ 0
    (solveGuessAuxSSP (m + 1) M obj I ε).bellmanUpdates =
      bs.2.2 + (subSolve bs.1 (ε / 4)).bellmanUpdates +
        (subSolve bs.2.1 (ε / 4)).bellmanUpdates := by
  have h_erase : ∀ (inst1 inst2 : DecidableEq S) (x : S),
      @Finset.erase S inst1 I x = @Finset.erase S inst2 I x := fun inst1 inst2 x ↦ by
    have hinst : inst1 = inst2 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    rw [hinst]
  simp only [solveGuessAuxSSP, hI, ↓reduceDIte, h_erase _ ‹DecidableEq S›]

@[simp] theorem bsearchSSPAux_zero (subSolve : ℝ → ℝ → ApproxResult S) (M : MDP S)
    (obj : SSPObj M) (s : S) (ε l_s u_s : ℝ) (acc : ℕ) :
    bsearchSSPAux subSolve M obj s ε 0 l_s u_s acc = (l_s, u_s, acc) := rfl

theorem bsearchSSPAux_succ (subSolve : ℝ → ℝ → ApproxResult S) (M : MDP S)
    (obj : SSPObj M) (s : S) (ε : ℝ) (r : ℕ) (l_s u_s : ℝ) (acc : ℕ) :
    bsearchSSPAux subSolve M obj s ε (r + 1) l_s u_s acc =
      if u_s - l_s ≤ ε / 2 then (l_s, u_s, acc)
      else
        let γ := (l_s + u_s) / 2
        let ε' := (u_s - l_s) * M.minTransProb ^ Fintype.card S / 8
        let sub := subSolve γ ε'
        let γLow := sspBellmanMDP M obj.target obj.weight sub.lower s
        let γHigh := sspBellmanMDP M obj.target obj.weight sub.upper s
        let nextBounds :=
          if γLow > γ then (γ, u_s)
          else if γHigh < γ then (l_s, γ)
          else ((l_s + γ) / 2, (u_s + γ) / 2)
        bsearchSSPAux subSolve M obj s ε r nextBounds.1 nextBounds.2
          (acc + sub.bellmanUpdates + 2) := rfl

/-- **Lemma 7 (`\label{Result: Correctness of guessing}`, `main.tex:749–764`, Reachability)**:
for every contracting Markov chain `M`, reachability objective `obj`, marked set `I : Finset S`, and
tolerance `ε > 0`, Algorithm 2 (`solveWithGuessingSetReach M obj I ε`) returns vectors bracketing
`valReach M obj` with sup-norm width at most `ε`. -/
theorem solveWithGuessingSetReach_correct {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (I : Finset S) {ε : ℝ} (hε : 0 < ε) :
    let res := solveWithGuessingSetReach M obj I ε
    (∀ s, res.lower s ≤ valReach M obj s ∧ valReach M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε := by
  suffices ∀ (m : ℕ) {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
      (hC : M.IsContracting obj.target) (I : Finset S), I.card ≤ m → ∀ {ε : ℝ}, 0 < ε →
      let res := solveGuessAuxReach m M obj I ε
      (∀ s, res.lower s ≤ valReach M obj s ∧ valReach M obj s ≤ res.upper s) ∧
        ‖res.upper - res.lower‖ ≤ ε from
    this I.card hMC hC I le_rfl hε
  intro m
  induction m with
  | zero =>
    intro M hMC obj hC I _ ε hε
    exact iviSolveReach_spec hMC hC hε
  | succ m ih =>
    intro M hMC obj hC I hcard ε hε
    classical
    simp only [solveGuessAuxReach]
    split_ifs with hI
    · set s := hI.choose
      set I' := I.erase s
      have hs_mem : s ∈ I := hI.choose_spec
      have hcard' : I'.card ≤ m := by
        have h1 : I'.card = I.card - 1 := Finset.card_erase_of_mem hs_mem
        have h2 : 1 ≤ I.card := Finset.card_pos.mpr hI
        omega
      have hMC' := hMC.makeAbsorbing s
      have hC' := hC.makeAbsorbing s
      let subSolve := fun γ ε' ↦
        solveGuessAuxReach m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
      set l₀ := initialLowerReach obj s
      set u₀ := initialUpperReach obj s
      set R := halveRounds (u₀ - l₀) ε
      have hl₀_0 : 0 ≤ l₀ := by
        by_cases hs : s ∈ obj.target <;> simp [l₀, hs, obj.weight_nonneg s]
      have hu₀_max : u₀ ≤ obj.wMax := by
        by_cases hs : s ∈ obj.target <;> simp [u₀, hs, obj.weight_le_wMax]
      obtain ⟨hl₀_val, hu₀_val⟩ := initialReach_brackets_val hC s
      have hbs : ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ),
          0 ≤ l_s → l_s ≤ valReach M obj s → valReach M obj s ≤ u_s → u_s ≤ obj.wMax →
          let out := bsearchReachAux subSolve M obj s ε r l_s u_s acc
          0 ≤ out.1 ∧ out.1 ≤ valReach M obj s ∧ valReach M obj s ≤ out.2.1 ∧
            out.2.1 ≤ obj.wMax ∧ out.2.1 - out.1 ≤ max (ε / 2) ((u_s - l_s) / (2 : ℝ) ^ r) := by
        intro r
        induction r with
        | zero =>
          intro l_s u_s acc hl0 hlv huv hum
          simp only [bsearchReachAux, pow_zero, div_one]
          exact ⟨hl0, hlv, huv, hum, le_max_right _ _⟩
        | succ r ihr =>
          intro l_s u_s acc hl0 hlv huv hum
          dsimp only [bsearchReachAux]
          by_cases hstop : u_s - l_s ≤ ε / 2
          · simp only [ite_eq_left hstop]
            exact ⟨hl0, hlv, huv, hum, hstop.trans (le_max_left _ _)⟩
          · simp only [ite_eq_right hstop]
            push Not at hstop
            set d := u_s - l_s
            set γ := (l_s + u_s) / 2
            set ε' := d * M.minTransProb ^ Fintype.card S / 8
            have hd_pos : 0 < d := by linarith
            have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
            have hγ_max : γ ≤ obj.wMax := by dsimp [γ]; linarith
            have hε' : 0 < ε' :=
              div_pos (mul_pos hd_pos (pow_pos M.minTransProb_pos _)) (by norm_num)
            obtain ⟨hsub_br, hsub_err⟩ :=
              ih hMC' (obj := obj.makeAbsorbing s γ) hC' I' hcard' hε'
            have hweight_eq : (obj.makeAbsorbing s γ).weight =
                fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y) := by
              ext y; by_cases hys : y = s <;> simp [ReachObj.makeAbsorbing, hys, max_eq_right hγ0]
            have hlower_le : ∀ x, (subSolve γ ε').lower x ≤
                reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
                  (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x :=
              fun x ↦ by
                have h1 := (hsub_br x).1
                rwa [valReach_eq_reachVal_of_isMarkovChain hMC', hweight_eq] at h1
            have hupper_ge : ∀ x, reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
                (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤
                (subSolve γ ε').upper x := fun x ↦ by
                have h2 := (hsub_br x).2
                rwa [valReach_eq_reachVal_of_isMarkovChain hMC', hweight_eq] at h2
            set γLow := reachBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s
            set γHigh := reachBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s
            have hgap : γHigh - γLow ≤ ε' := by
              have hlip := norm_reachBellmanMDP_sub_le M obj.target obj.weight
                (subSolve γ ε').upper (subSolve γ ε').lower
              exact (le_abs_self _).trans ((norm_le_pi_norm _ s).trans (hlip.trans hsub_err))
            set nextBounds : ℝ × ℝ :=
              if γLow > γ then (γ, u_s)
              else if γHigh < γ then (l_s, γ)
              else ((l_s + γ) / 2, (u_s + γ) / 2)
            have hnext : 0 ≤ nextBounds.1 ∧ nextBounds.1 ≤ valReach M obj s ∧
                valReach M obj s ≤ nextBounds.2 ∧ nextBounds.2 ≤ obj.wMax ∧
                nextBounds.2 - nextBounds.1 = d / 2 := by
              dsimp only [nextBounds]
              split_ifs with h1 h2
              · exact ⟨hγ0, (guess_verify_of_lower_reach hMC hC s γ hlower_le h1).le, huv, hum,
                  by dsimp [γ, d]; ring⟩
              · exact ⟨hl0, hlv, (guess_verify_of_upper_reach hMC hC s γ hupper_ge h2).le, hγ_max,
                  by dsimp [γ, d]; ring⟩
              · push Not at h1 h2
                have hpow_pos : 0 < M.minTransProb ^ Fintype.card S :=
                  pow_pos M.minTransProb_pos _
                have hlo_gt : γLow + M.minTransProb ^ Fintype.card S * (d / 4) > γ := by
                  dsimp [ε'] at hgap; nlinarith
                have hhi_lt : γHigh - M.minTransProb ^ Fintype.card S * (d / 4) < γ := by
                  dsimp [ε'] at hgap; nlinarith
                have hv_lo :=
                  (encompassing_lower_reach hMC hC s γ hlower_le (by linarith) hlo_gt).le
                have hv_hi :=
                  (encompassing_upper_reach hMC hC s γ hupper_ge (by linarith) hhi_lt).le
                refine ⟨by linarith, ?_, ?_, by linarith, by dsimp [γ, d]; ring⟩
                · have : (l_s + γ) / 2 = γ - d / 4 := by dsimp [γ, d]; ring
                  linarith
                · have : (u_s + γ) / 2 = γ + d / 4 := by dsimp [γ, d]; ring
                  linarith
            rcases hnext with ⟨hnl0, hnlv, hnuv, hnum, hndiff⟩
            obtain ⟨o0, ol, ou, omax, odiff⟩ :=
              ihr (acc + (subSolve γ ε').bellmanUpdates + 2) hnl0 hnlv hnuv hnum
            refine ⟨o0, ol, ou, omax, odiff.trans ?_⟩
            rw [hndiff, div_div, ← pow_succ']
      obtain ⟨hl_s0, hl_s_val, hu_s_val, _, hwidth_R⟩ :=
        hbs R 0 hl₀_0 hl₀_val hu₀_val hu₀_max
      set bsOut := bsearchReachAux subSolve M obj s ε R l₀ u₀ 0
      set l_s := bsOut.1
      set u_s := bsOut.2.1
      have hls_le_us : u_s - l_s ≤ ε / 2 := by
        have hR := (halveRounds_spec (by linarith : 0 ≤ u₀ - l₀) hε).1
        exact hwidth_R.trans (max_le le_rfl hR)
      obtain ⟨hlow_br, hlow_err⟩ :=
        ih hMC' (obj := obj.makeAbsorbing s l_s) hC' I' hcard' (by linarith : 0 < ε / 4)
      obtain ⟨hhigh_br, hhigh_err⟩ :=
        ih hMC' (obj := obj.makeAbsorbing s u_s) hC' I' hcard' (by linarith : 0 < ε / 4)
      have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
      have hval_low_eq : ∀ x, valReach (M.makeAbsorbing s) (obj.makeAbsorbing s l_s) x =
          affineBellmanVal (reduceChain M.mcChain s) (insert s obj.target)
            (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) l_s (obj.weight y)) 0 x := by
        intro x
        rw [valReach_eq_reachVal_of_isMarkovChain hMC', M.mcChain_makeAbsorbing hMC s]
        congr 1; ext y; by_cases hys : y = s <;>
          simp [ReachObj.makeAbsorbing, hys, max_eq_right hl_s0]
      have hu_s0 : 0 ≤ u_s := hl_s0.trans (hl_s_val.trans hu_s_val)
      have hval_high_eq : ∀ x, valReach (M.makeAbsorbing s) (obj.makeAbsorbing s u_s) x =
          affineBellmanVal (reduceChain M.mcChain s) (insert s obj.target)
            (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) u_s (obj.weight y)) 0 x := by
        intro x
        rw [valReach_eq_reachVal_of_isMarkovChain hMC', M.mcChain_makeAbsorbing hMC s]
        congr 1; ext y; by_cases hys : y = s <;>
          simp [ReachObj.makeAbsorbing, hys, max_eq_right hu_s0]
      have hbracket_x : ∀ x, valReach (M.makeAbsorbing s) (obj.makeAbsorbing s l_s) x ≤
            valReach M obj x ∧
          valReach M obj x ≤ valReach (M.makeAbsorbing s) (obj.makeAbsorbing s u_s) x ∧
          valReach (M.makeAbsorbing s) (obj.makeAbsorbing s u_s) x -
            valReach (M.makeAbsorbing s) (obj.makeAbsorbing s l_s) x ≤ ε / 2 := by
        intro x
        by_cases hsT : s ∈ obj.target
        · have hl0_w : l₀ = obj.weight s := by simp [l₀, hsT]
          have hu0_w : u₀ = obj.weight s := by simp [u₀, hsT]
          have hR0 : R = 0 := by simp [R, halveRounds, hl0_w, hu0_w, (half_pos hε).le]
          have hl_eq : l_s = obj.weight s := by simp [l_s, bsOut, hR0, hl0_w]
          have hu_eq : u_s = obj.weight s := by simp [u_s, bsOut, hR0, hu0_w]
          have hsame : valReach (M.makeAbsorbing s) (obj.makeAbsorbing s (obj.weight s)) x =
              valReach M obj x := by
            rw [valReach_eq_reachVal_of_isMarkovChain hMC',
              M.mcChain_makeAbsorbing hMC s, valReach_eq_reachVal_of_isMarkovChain hMC]
            have hw_id : (obj.makeAbsorbing s (obj.weight s)).weight = obj.weight := by
              ext y; by_cases hys : y = s
              · simp [hys, max_eq_right (obj.weight_nonneg s hsT)]
              · simp [hys]
            have hT_id : (obj.makeAbsorbing s (obj.weight s)).target = obj.target :=
              Set.insert_eq_of_mem hsT
            have hred_id : reduceChain M.mcChain s = M.mcChain := by
              ext a b
              by_cases has : a = s
              · rw [has, reduceChain_self, M.mcChain_of_isAbsorbing
                  (obj.target_absorbing s hsT)]
              · rw [reduceChain_of_ne _ has]
            rw [hw_id, hT_id, hred_id]
          rw [hl_eq, hu_eq, hsame]
          exact ⟨le_rfl, le_rfl, by linarith⟩
        · rw [hval_low_eq x, hval_high_eq x, valReach_eq_reachVal_of_isMarkovChain hMC]
          have hv_s : valReach M obj s = reachVal M.mcChain obj.target obj.weight s :=
            valReach_eq_reachVal_of_isMarkovChain hMC obj s
          rw [hv_s] at hl_s_val hu_s_val
          have hself := affineBellmanVal_insert_self_eq hreach obj.weight 0 hsT x
          have hlo := (affineBellmanVal_insert_mono hreach obj.weight 0 hsT hl_s_val x).trans_eq
            hself
          have hhi := hself.symm.trans_le
            (affineBellmanVal_insert_mono hreach obj.weight 0 hsT hu_s_val x)
          have hlip := abs_affineBellmanVal_insert_sub_le hreach obj.weight 0 hsT u_s l_s x
          rw [abs_of_nonneg (by linarith : 0 ≤ u_s - l_s)] at hlip
          exact ⟨hlo, hhi, (le_abs_self _).trans (hlip.trans hls_le_us)⟩
      refine ⟨fun x ↦ ?_, ?_⟩
      · obtain ⟨h1, h2, _⟩ := hbracket_x x
        exact ⟨(hlow_br x).1.trans h1, h2.trans (hhigh_br x).2⟩
      · rw [pi_norm_le_iff_of_nonneg hε.le]
        intro x
        obtain ⟨h1, h2, hmid⟩ := hbracket_x x
        have he_low : (subSolve l_s (ε / 4)).upper x - (subSolve l_s (ε / 4)).lower x ≤ ε / 4 :=
          (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hlow_err)
        have he_high : (subSolve u_s (ε / 4)).upper x - (subSolve u_s (ε / 4)).lower x ≤ ε / 4 :=
          (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hhigh_err)
        have hl_br := hlow_br x
        have hh_br := hhigh_br x
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
    · exact iviSolveReach_spec hMC hC hε

/-- **Lemma 7 (`\label{Result: Correctness of guessing}`, `main.tex:749–764`, SSP)**:
for every contracting Markov chain `M`, SSP objective `obj`, marked set `I : Finset S`, and
tolerance `ε > 0`, Algorithm 2 (`solveWithGuessingSetSSP M obj I ε`) returns vectors bracketing
`valSSP M obj` with sup-norm width at most `ε`. -/
theorem solveWithGuessingSetSSP_correct {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (I : Finset S) {ε : ℝ} (hε : 0 < ε) :
    let res := solveWithGuessingSetSSP M obj I ε
    (∀ s, res.lower s ≤ valSSP M obj s ∧ valSSP M obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε := by
  suffices ∀ (m : ℕ) {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
      (hC : M.IsContracting obj.target) (I : Finset S), I.card ≤ m → ∀ {ε : ℝ}, 0 < ε →
      let res := solveGuessAuxSSP m M obj I ε
      (∀ s, res.lower s ≤ valSSP M obj s ∧ valSSP M obj s ≤ res.upper s) ∧
        ‖res.upper - res.lower‖ ≤ ε from
    this I.card hMC hC I le_rfl hε
  intro m
  induction m with
  | zero =>
    intro M hMC obj hC I _ ε hε
    exact iviSolveSSP_spec hMC hC hε
  | succ m ih =>
    intro M hMC obj hC I hcard ε hε
    classical
    simp only [solveGuessAuxSSP]
    split_ifs with hI
    · set s := hI.choose
      set I' := I.erase s
      have hs_mem : s ∈ I := hI.choose_spec
      have hcard' : I'.card ≤ m := by
        have h1 : I'.card = I.card - 1 := Finset.card_erase_of_mem hs_mem
        have h2 : 1 ≤ I.card := Finset.card_pos.mpr hI
        omega
      have hMC' := hMC.makeAbsorbing s
      have hC' := hC.makeAbsorbing s
      let subSolve := fun γ ε' ↦
        solveGuessAuxSSP m (M.makeAbsorbing s) (obj.makeAbsorbing s γ) I' ε'
      set l₀ := initialLowerSSP obj s
      set u₀ := initialUpperSSP M obj (Fintype.card S) s
      set R := halveRounds (u₀ - l₀) ε
      have hl₀_pos : 0 < l₀ := by
        by_cases hs : s ∈ obj.target <;>
          simp [l₀, hs, obj.weight_pos s, obj.wMin_pos]
      obtain ⟨hl₀_val, hu₀_k⟩ := initialSSP_brackets_val hMC hC s
      have hu₀_val : valSSP M obj s ≤ u₀ := by
        refine hu₀_k.trans ?_
        by_cases hs : s ∈ obj.target
        · simp [u₀, hs]
        · simp only [u₀, initialUpperSSP_of_notMem _ _ _ hs]
          have hw_pos := obj.wMax_pos
          have hk_le : M.mcNumLevels obj.target ≤ Fintype.card S :=
            numLevels_le_card M.mcChain obj.target
          have hnum_le : obj.wMax * ((M.mcNumLevels obj.target : ℝ) + 1) ≤
              obj.wMax * ((Fintype.card S : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            exact_mod_cast Nat.add_le_add_right hk_le 1
          have hpow_ge : M.minTransProb ^ Fintype.card S ≤
              M.minTransProb ^ M.mcNumLevels obj.target :=
            pow_le_pow_of_le_one M.minTransProb_pos.le M.minTransProb_le_one hk_le
          exact div_le_div₀ (by positivity) hnum_le (pow_pos M.minTransProb_pos _) hpow_ge
      have hbs : ∀ (r : ℕ) {l_s u_s : ℝ} (acc : ℕ),
          0 < l_s → l_s ≤ valSSP M obj s → valSSP M obj s ≤ u_s →
          let out := bsearchSSPAux subSolve M obj s ε r l_s u_s acc
          0 < out.1 ∧ out.1 ≤ valSSP M obj s ∧ valSSP M obj s ≤ out.2.1 ∧
            out.2.1 - out.1 ≤ max (ε / 2) ((u_s - l_s) / (2 : ℝ) ^ r) := by
        intro r
        induction r with
        | zero =>
          intro l_s u_s acc hl0 hlv huv
          simp only [bsearchSSPAux, pow_zero, div_one]
          exact ⟨hl0, hlv, huv, le_max_right _ _⟩
        | succ r ihr =>
          intro l_s u_s acc hl0 hlv huv
          dsimp only [bsearchSSPAux]
          by_cases hstop : u_s - l_s ≤ ε / 2
          · simp only [ite_eq_left hstop]
            exact ⟨hl0, hlv, huv, hstop.trans (le_max_left _ _)⟩
          · simp only [ite_eq_right hstop]
            push Not at hstop
            set d := u_s - l_s
            set γ := (l_s + u_s) / 2
            set ε' := d * M.minTransProb ^ Fintype.card S / 8
            have hd_pos : 0 < d := by linarith
            have hγ0 : 0 < γ := by dsimp [γ]; linarith
            have hε' : 0 < ε' :=
              div_pos (mul_pos hd_pos (pow_pos M.minTransProb_pos _)) (by norm_num)
            obtain ⟨hsub_br, hsub_err⟩ :=
              ih hMC' (obj := obj.makeAbsorbing s γ) hC' I' hcard' hε'
            have hweight_eq : (obj.makeAbsorbing s γ).weight =
                fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y) := by
              ext y; by_cases hys : y = s <;> simp [SSPObj.makeAbsorbing, hys, hγ0]
            have hlower_le : ∀ x, (subSolve γ ε').lower x ≤
                sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
                  (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x :=
              fun x ↦ by
                have h1 := (hsub_br x).1
                rwa [valSSP_eq_sspVal_of_isMarkovChain hMC', hweight_eq] at h1
            have hupper_ge : ∀ x, sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
                (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤
                (subSolve γ ε').upper x := fun x ↦ by
                have h2 := (hsub_br x).2
                rwa [valSSP_eq_sspVal_of_isMarkovChain hMC', hweight_eq] at h2
            set γLow := sspBellmanMDP M obj.target obj.weight (subSolve γ ε').lower s
            set γHigh := sspBellmanMDP M obj.target obj.weight (subSolve γ ε').upper s
            have hgap : γHigh - γLow ≤ ε' := by
              have hlip := norm_sspBellmanMDP_sub_le M obj.target obj.weight
                (subSolve γ ε').upper (subSolve γ ε').lower
              exact (le_abs_self _).trans ((norm_le_pi_norm _ s).trans (hlip.trans hsub_err))
            set nextBounds : ℝ × ℝ :=
              if γLow > γ then (γ, u_s)
              else if γHigh < γ then (l_s, γ)
              else ((l_s + γ) / 2, (u_s + γ) / 2)
            have hnext : 0 < nextBounds.1 ∧ nextBounds.1 ≤ valSSP M obj s ∧
                valSSP M obj s ≤ nextBounds.2 ∧ nextBounds.2 - nextBounds.1 = d / 2 := by
              dsimp only [nextBounds]
              split_ifs with h1 h2
              · exact ⟨hγ0, (guess_verify_of_lower_ssp hMC hC s γ hlower_le h1).le, huv,
                  by dsimp [γ, d]; ring⟩
              · exact ⟨hl0, hlv, (guess_verify_of_upper_ssp hMC hC s γ hupper_ge h2).le,
                  by dsimp [γ, d]; ring⟩
              · push Not at h1 h2
                have hpow_pos : 0 < M.minTransProb ^ Fintype.card S :=
                  pow_pos M.minTransProb_pos _
                have hlo_gt : γLow + M.minTransProb ^ Fintype.card S * (d / 4) > γ := by
                  dsimp [ε'] at hgap; nlinarith
                have hhi_lt : γHigh - M.minTransProb ^ Fintype.card S * (d / 4) < γ := by
                  dsimp [ε'] at hgap; nlinarith
                have hv_lo :=
                  (encompassing_lower_ssp hMC hC s γ hlower_le (by linarith) hlo_gt).le
                have hv_hi :=
                  (encompassing_upper_ssp hMC hC s γ hupper_ge (by linarith) hhi_lt).le
                refine ⟨by linarith, ?_, ?_, by dsimp [γ, d]; ring⟩
                · have : (l_s + γ) / 2 = γ - d / 4 := by dsimp [γ, d]; ring
                  linarith
                · have : (u_s + γ) / 2 = γ + d / 4 := by dsimp [γ, d]; ring
                  linarith
            rcases hnext with ⟨hnl0, hnlv, hnuv, hndiff⟩
            obtain ⟨o0, ol, ou, odiff⟩ :=
              ihr (acc + (subSolve γ ε').bellmanUpdates + 2) hnl0 hnlv hnuv
            refine ⟨o0, ol, ou, odiff.trans ?_⟩
            rw [hndiff, div_div, ← pow_succ']
      obtain ⟨hl_s0, hl_s_val, hu_s_val, hwidth_R⟩ := hbs R 0 hl₀_pos hl₀_val hu₀_val
      set bsOut := bsearchSSPAux subSolve M obj s ε R l₀ u₀ 0
      set l_s := bsOut.1
      set u_s := bsOut.2.1
      have hls_le_us : u_s - l_s ≤ ε / 2 := by
        have hR := (halveRounds_spec (by linarith : 0 ≤ u₀ - l₀) hε).1
        exact hwidth_R.trans (max_le le_rfl hR)
      obtain ⟨hlow_br, hlow_err⟩ :=
        ih hMC' (obj := obj.makeAbsorbing s l_s) hC' I' hcard' (by linarith : 0 < ε / 4)
      obtain ⟨hhigh_br, hhigh_err⟩ :=
        ih hMC' (obj := obj.makeAbsorbing s u_s) hC' I' hcard' (by linarith : 0 < ε / 4)
      have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
      have hu_s0 : 0 < u_s := hl_s0.trans_le (hl_s_val.trans hu_s_val)
      have hval_eq : ∀ {γ : ℝ}, 0 < γ → ∀ x,
          valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s γ) x =
            affineBellmanVal (reduceChain M.mcChain s) (insert s obj.target)
              (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y))
              obj.weight x := by
        intro γ hγ x
        rw [valSSP_eq_sspVal_of_isMarkovChain hMC', M.mcChain_makeAbsorbing hMC s]
        have hw_eq : (obj.makeAbsorbing s γ).weight =
            fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y) := by
          ext y; by_cases hys : y = s <;> simp [SSPObj.makeAbsorbing, hys, hγ]
        rw [hw_eq]
        -- Outside `insert s obj.target`, `y ≠ s`, so stepCost agrees with `obj.weight`!
        let w' := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)
        have hQ : AllReachSet (reduceChain M.mcChain s) (insert s obj.target) :=
          hreach.insert_reduceChain s
        have hsame : sspVal (reduceChain M.mcChain s) (insert s obj.target) w' =
            affineBellmanVal (reduceChain M.mcChain s) (insert s obj.target) w' obj.weight := by
          refine affineBellman_fixedPt_unique hQ ?_
          have hfix : affineBellman (reduceChain M.mcChain s) (insert s obj.target) w' w'
              (sspVal (reduceChain M.mcChain s) (insert s obj.target) w') =
              sspVal (reduceChain M.mcChain s) (insert s obj.target) w' :=
            affineBellmanVal_isFixedPt hQ w' w'
          ext z
          by_cases hz : z ∈ insert s obj.target
          · rw [affineBellman_of_mem _ _ _ _ hz, ← hfix, affineBellman_of_mem _ _ _ _ hz]
          · have hzs : z ≠ s := fun h ↦ hz (h ▸ Set.mem_insert s obj.target)
            have hw'z : w' z = obj.weight z := by simp [w', hzs]
            rw [affineBellman_of_notMem _ w' obj.weight _ hz, ← hw'z,
              ← affineBellman_of_notMem _ w' w' _ hz, hfix]
        exact congrFun hsame x
      have hbracket_x : ∀ x, valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s l_s) x ≤
            valSSP M obj x ∧
          valSSP M obj x ≤ valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s u_s) x ∧
          valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s u_s) x -
            valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s l_s) x ≤ ε / 2 := by
        intro x
        by_cases hsT : s ∈ obj.target
        · have hl0_w : l₀ = obj.weight s := by simp [l₀, hsT]
          have hu0_w : u₀ = obj.weight s := by simp [u₀, hsT]
          have hR0 : R = 0 := by simp [R, halveRounds, hl0_w, hu0_w, (half_pos hε).le]
          have hl_eq : l_s = obj.weight s := by simp [l_s, bsOut, hR0, hl0_w]
          have hu_eq : u_s = obj.weight s := by simp [u_s, bsOut, hR0, hu0_w]
          have hsame : valSSP (M.makeAbsorbing s) (obj.makeAbsorbing s (obj.weight s)) x =
              valSSP M obj x := by
            rw [valSSP_eq_sspVal_of_isMarkovChain hMC', M.mcChain_makeAbsorbing hMC s,
              valSSP_eq_sspVal_of_isMarkovChain hMC]
            have hw_id : (obj.makeAbsorbing s (obj.weight s)).weight = obj.weight := by
              ext y; by_cases hys : y = s <;> simp [hys, obj.weight_pos s]
            have hT_id : (obj.makeAbsorbing s (obj.weight s)).target = obj.target :=
              Set.insert_eq_of_mem hsT
            have hred_id : reduceChain M.mcChain s = M.mcChain := by
              ext a b
              by_cases has : a = s
              · rw [has, reduceChain_self, M.mcChain_of_isAbsorbing
                  (obj.target_absorbing s hsT)]
              · rw [reduceChain_of_ne _ has]
            rw [hw_id, hT_id, hred_id]
          rw [hl_eq, hu_eq, hsame]
          exact ⟨le_rfl, le_rfl, by linarith⟩
        · rw [hval_eq hl_s0 x, hval_eq hu_s0 x, valSSP_eq_sspVal_of_isMarkovChain hMC]
          have hv_s : valSSP M obj s = sspVal M.mcChain obj.target obj.weight s :=
            valSSP_eq_sspVal_of_isMarkovChain hMC obj s
          rw [hv_s] at hl_s_val hu_s_val
          have hself := affineBellmanVal_insert_self_eq hreach obj.weight obj.weight hsT x
          have hlo :=
            (affineBellmanVal_insert_mono hreach obj.weight obj.weight hsT hl_s_val x).trans_eq
              hself
          have hhi := hself.symm.trans_le
            (affineBellmanVal_insert_mono hreach obj.weight obj.weight hsT hu_s_val x)
          have hlip :=
            abs_affineBellmanVal_insert_sub_le hreach obj.weight obj.weight hsT u_s l_s x
          rw [abs_of_nonneg (by linarith : 0 ≤ u_s - l_s)] at hlip
          exact ⟨hlo, hhi, (le_abs_self _).trans (hlip.trans hls_le_us)⟩
      refine ⟨fun x ↦ ?_, ?_⟩
      · obtain ⟨h1, h2, _⟩ := hbracket_x x
        exact ⟨(hlow_br x).1.trans h1, h2.trans (hhigh_br x).2⟩
      · rw [pi_norm_le_iff_of_nonneg hε.le]
        intro x
        obtain ⟨h1, h2, hmid⟩ := hbracket_x x
        have he_low : (subSolve l_s (ε / 4)).upper x - (subSolve l_s (ε / 4)).lower x ≤ ε / 4 :=
          (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hlow_err)
        have he_high : (subSolve u_s (ε / 4)).upper x - (subSolve u_s (ε / 4)).lower x ≤ ε / 4 :=
          (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hhigh_err)
        have hl_br := hlow_br x
        have hh_br := hhigh_br x
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
    · exact iviSolveSSP_spec hMC hC hε

end RecursiveGuessingAlgorithm

end Papers.arxiv_2505_06769
