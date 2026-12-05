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

public import Papers.arxiv_2505_06769.Reductions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3: Guessing Value Iteration for Markov Chains

This module formalizes Section 3 (`main.tex:480–810`) and the Section 3 proofs in Appendix C
(`main.tex:1349–1562`) of `arXiv:2505.06769` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Section 3.1 (Levels and Interval VI)**: Remark 1 (`\label{observation:no_return}`,
  `mc_observation_no_return`), initial-vector bracketing (`initialReach_brackets_val`,
  `initialSSP_brackets_val`, plus the sharp `w_max` domain counterexample
  `ssp_initial_upper_false_of_target_only_wMax`), and Lemma 1 (`\label{Result: Levels VI}`,
  `levels_vi_reach`, `levels_vi_ssp`).
* **Section 3.2 (Guessing in Markov Chains)**: Remark 2 (`reducedMC_unique_fixpoint_reach`,
  `reducedMC_unique_fixpoint_ssp`), Lemma 2 (`\label{Result: from_paper}`,
  `guess_verify_iff_reach`, `guess_verify_iff_ssp`), Corollary 1
  (`\label{Result: from_paper lower bound}`, `guess_verify_of_lower_reach`,
  `guess_verify_of_lower_ssp`), and Lemma 3 (`\label{Result: Encompassing}`,
  `encompassing_lower_reach`, `encompassing_upper_reach`, `encompassing_lower_ssp`,
  `encompassing_upper_ssp`).
* **Section 3.3 (Guessing to Decrease Levels)**: Lemma 4 (`\label{Lemma: Small Guess}`, literal
  integer-rounding counterexample `small_guess_literal_interval_counterexample` + sharp middle-third
  theorem `exists_small_level_middle_third`), Algorithm 1 (`\label{Algorithm: MtG}`, `markToGuess`),
  Lemma 5 (`\label{Result: Preprocessing sizes}`, `markToGuess_sizes`), and Lemma 6
  (`\label{Result: Preprocessing complexity}`, `markToGuess_complexity`).

Sections 3.4 and 3.5 (Algorithm 2, Lemma 7, Algorithm 3, the subexponential complexity recurrence,
and Headline Theorem 1) are formalized in `Papers.arxiv_2505_06769.SubexponentialMC`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section LevelsAndIVI

variable {S : Type*} [Fintype S]

private theorem mcChain_edge_iff {M : MDP S} (hMC : M.IsMarkovChain) (s s' : S) :
    M.mcChain s s' ≠ 0 ↔ s' ∈ M.edges s := by
  classical
  cases hps : M.isProb s
  · obtain ⟨u, hu_mem, hu_uniq⟩ := hMC s hps
    rw [M.mcChain_of_isMarkovChain_not_isProb hMC hps hu_mem]
    simp only [PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨fun h ↦ h ▸ hu_mem, fun hs' ↦ hu_uniq s' hs'⟩
  · simpa [hps] using (M.edges_prob_iff s hps s').symm

/-- **Remark 1 (`\label{observation:no_return}`, `main.tex:505–509`)**: in a contracting Markov
chain `M` with target set `T`, for every state `s` in level `i` (`M.mcLevelIndex T s = i`):
(1) the probability of reaching `T` within `i` steps is at least `M.minTransProb ^ i`; and
(2) if `i > 0`, `s` has at least one edge to level `i - 1` and no edge to any level `j < i - 1`. -/
theorem mc_observation_no_return {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hC : M.IsContracting T) {s : S} {i : ℕ} (hi : M.mcLevelIndex T s = i) :
    M.minTransProb ^ i ≤ 1 - survivalSet M.mcChain T i s ∧
      (0 < i → (∃ s' ∈ M.edges s, M.mcLevelIndex T s' = i - 1) ∧
        ∀ s' ∈ M.edges s, ∀ j < i - 1, M.mcLevelIndex T s' ≠ j) := by
  have hreach : AllReachSet M.mcChain T := hC (Classical.arbitrary M.Strategy)
  have hsurv := survivalSet_le_one_sub_pow_levelIndex hreach hi
  have hmin : M.minTransProb ≤ minPosProb M.mcChain :=
    M.minTransProb_le_minPosProb_inducedChain _
  have hpow : M.minTransProb ^ i ≤ (minPosProb M.mcChain) ^ i :=
    pow_le_pow_left₀ M.minTransProb_pos.le hmin i
  refine ⟨by linarith, fun hi_pos ↦ ⟨?_, ?_⟩⟩
  · have hi_succ : levelIndex M.mcChain T s = (i - 1) + 1 := by
      change M.mcLevelIndex T s = _
      omega
    obtain ⟨s', hstep, hs'_lvl⟩ := levelIndex_step_pred hi_succ
    exact ⟨s', (mcChain_edge_iff hMC s s').mp hstep, hs'_lvl⟩
  · intro s' hs' j hj h_eq
    have hi_succ : levelIndex M.mcChain T s = (i - 1) + 1 := by
      change M.mcLevelIndex T s = _
      omega
    have hge := levelIndex_step_ge hi_succ ((mcChain_edge_iff hMC s s').mpr hs')
    change i - 1 ≤ M.mcLevelIndex T s' at hge
    omega

/-- Initial vectors bracket `valReach` (`main.tex:538`): `\underline{v_0} ≤ val_P ≤ \overline{v_0}`
for Weighted Reachability on every contracting MDP `P`. -/
theorem initialReach_brackets_val {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) (s : S) :
    initialLowerReach obj s ≤ valReach P obj s ∧ valReach P obj s ≤ initialUpperReach obj s := by
  obtain ⟨_, _, σStar, hσStar⟩ := valReach_isFixedPt_and_optimalStrategy hC
  rw [← hσStar s]
  constructor
  · refine le_affineBellmanVal_of_le_affineBellman (hC σStar) (l := initialLowerReach obj)
      (fun x ↦ ?_) s
    by_cases hx : x ∈ obj.target
    · simp [hx]
    · rw [affineBellman_of_notMem _ _ _ _ hx, Pi.zero_apply, zero_add,
        initialLowerReach_of_notMem obj hx]
      refine expectStep_nonneg (fun y ↦ ?_) x
      by_cases hy : y ∈ obj.target <;> simp [hy, obj.weight_nonneg y]
  · refine affineBellmanVal_le_of_affineBellman_le (hC σStar) (u := initialUpperReach obj)
      (fun x ↦ ?_) s
    by_cases hx : x ∈ obj.target
    · simp [hx]
    · rw [affineBellman_of_notMem _ _ _ _ hx, Pi.zero_apply, zero_add,
        initialUpperReach_of_notMem obj hx]
      refine expectStep_le_of_forall_le (fun y ↦ ?_) x
      by_cases hy : y ∈ obj.target <;> simp [hy, obj.weight_le_wMax]

/-- Initial vectors bracket `valSSP` (`main.tex:538`): `\underline{v_0} ≤ val_M ≤ \overline{v_0}`
for SSP on every contracting Markov chain `M` with `k = M.mcNumLevels obj.target` levels. -/
theorem initialSSP_brackets_val {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) :
    initialLowerSSP obj s ≤ valSSP M obj s ∧
      valSSP M obj s ≤ initialUpperSSP M obj (M.mcNumLevels obj.target) s := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary M.Strategy)
  rw [valSSP_eq_sspVal_of_isMarkovChain hMC obj s]
  constructor
  · refine le_affineBellmanVal_of_le_affineBellman hreach (l := initialLowerSSP obj)
      (fun x ↦ ?_) s
    by_cases hx : x ∈ obj.target
    · simp [hx]
    · rw [initialLowerSSP_of_notMem obj hx, affineBellman_of_notMem _ _ _ _ hx]
      have hexp : obj.wMin ≤ expectStep M.mcChain (initialLowerSSP obj) x :=
        le_expectStep_of_forall_ge (fun y ↦ by
          by_cases hy : y ∈ obj.target <;> simp [hy, obj.wMin_le_weight_of_mem]) x
      linarith [obj.weight_pos x]
  · -- Level-graded algebraic supersolution `uGrad i = W + (W / δ ^ k) * ∑ r ∈ range i, δ ^ r`.
    set k := M.mcNumLevels obj.target
    set δ := M.minTransProb
    set W := obj.wMax
    have hδ0 : 0 < δ := M.minTransProb_pos
    have hδ1 : δ ≤ 1 := M.minTransProb_le_one
    have hW0 : 0 < W := obj.wMax_pos
    let uGrad : ℕ → ℝ := fun i ↦ W + (W / δ ^ k) * ∑ r ∈ Finset.range i, δ ^ r
    let uVec : S → ℝ := fun x ↦
      @ite _ (x ∈ obj.target) (Classical.propDecidable _) (obj.weight x)
        (uGrad (M.mcLevelIndex obj.target x))
    have huGrad_mono : ∀ {i j : ℕ}, i ≤ j → uGrad i ≤ uGrad j := fun hij ↦ by
      simp only [uGrad, add_le_add_iff_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun r _ _ ↦
        pow_nonneg hδ0.le r
    have huVec_le_uGrad : ∀ x, uVec x ≤ uGrad (M.mcLevelIndex obj.target x) := fun x ↦ by
      by_cases hx : x ∈ obj.target
      · have hl0 : M.mcLevelIndex obj.target x = 0 :=
          (levelIndex_eq_zero_iff_of_allReachSet hreach x).mpr hx
        simp only [uVec, hx, ↓reduceIte, hl0, uGrad, Finset.range_zero, Finset.sum_empty,
          mul_zero, add_zero]
        exact obj.weight_le_wMax x
      · simp [uVec, hx]
    have huGrad_le_top : ∀ i ≤ k, uGrad i ≤ W * ((k : ℝ) + 1) / δ ^ k := fun i hi ↦ by
      have hsum_le : ∑ r ∈ Finset.range k, δ ^ r ≤ (k : ℝ) := by
        calc ∑ r ∈ Finset.range k, δ ^ r
            ≤ ∑ _r ∈ Finset.range k, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ pow_le_one₀ hδ0.le hδ1
          _ = (k : ℝ) := by simp
      have h1 : uGrad i ≤ uGrad k := huGrad_mono hi
      have h2 : uGrad k ≤ W + (W / δ ^ k) * (k : ℝ) := by
        simp only [uGrad, add_le_add_iff_left]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      have h3 : W + (W / δ ^ k) * (k : ℝ) ≤ W * ((k : ℝ) + 1) / δ ^ k := by
        have hpow_le1 : δ ^ k ≤ 1 := pow_le_one₀ hδ0.le hδ1
        have hpow_pos : 0 < δ ^ k := pow_pos hδ0 k
        rw [le_div_iff₀ hpow_pos, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hpow_pos.ne']
        nlinarith
      linarith
    have hsuper : ∀ x, sspBellman M.mcChain obj.target obj.weight uVec x ≤ uVec x := fun x ↦ by
      by_cases hx : x ∈ obj.target
      · simp [uVec, hx]
      · rw [sspBellman_of_notMem _ _ _ hx]
        conv_rhs => simp only [uVec, ite_eq_right hx]
        set i := levelIndex M.mcChain obj.target x
        have hi_pos : 1 ≤ i := by
          by_contra! h0
          have := (levelIndex_eq_zero_iff_of_allReachSet hreach x).mp (by omega)
          exact hx this
        have hi_le : i ≤ k := levelIndex_le_numLevels M.mcChain obj.target x
        obtain ⟨xStar, hxStar_step, hxStar_lvl⟩ :=
          levelIndex_step_pred (P := M.mcChain) (T := obj.target) (s := x) (i := i - 1) (by omega)
        have hp_ge : δ ≤ (M.mcChain x xStar).toReal :=
          (M.minTransProb_le_minPosProb_inducedChain _).trans (minPosProb_le_toReal hxStar_step)
        have hu_star : uVec xStar ≤ uGrad (i - 1) :=
          (huVec_le_uGrad xStar).trans_eq (congrArg uGrad hxStar_lvl)
        have hu_all : ∀ y, uVec y ≤ uGrad k := fun y ↦
          (huVec_le_uGrad y).trans (huGrad_mono (levelIndex_le_numLevels M.mcChain obj.target y))
        have hexp : expectStep M.mcChain uVec x ≤
            δ * uGrad (i - 1) + (1 - δ) * uGrad k := by
          classical
          rw [expectStep_eq_add_sum_erase M.mcChain uVec x xStar]
          have hrest : ∑ y ∈ Finset.univ.erase xStar, (M.mcChain x y).toReal * uVec y ≤
              ∑ y ∈ Finset.univ.erase xStar, (M.mcChain x y).toReal * uGrad k :=
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (hu_all y) ENNReal.toReal_nonneg
          have herase : ∑ y ∈ Finset.univ.erase xStar, (M.mcChain x y).toReal =
              1 - (M.mcChain x xStar).toReal := by
            have := Finset.add_sum_erase Finset.univ (fun y ↦ (M.mcChain x y).toReal)
              (Finset.mem_univ xStar)
            rw [sum_toReal_apply] at this
            linarith
          rw [← Finset.sum_mul, herase] at hrest
          have hstar := mul_le_mul_of_nonneg_left hu_star
            (ENNReal.toReal_nonneg (a := M.mcChain x xStar))
          have hle_ik : uGrad (i - 1) ≤ uGrad k := huGrad_mono (by omega)
          nlinarith
        -- Exact telescoping identity `W + δ * uGrad (i - 1) + (1 - δ) * uGrad k = uGrad i`!
        have hgeom_k : (1 - δ) * ∑ r ∈ Finset.range k, δ ^ r = 1 - δ ^ k := by
          have := geom_sum_mul_neg δ k
          linarith
        have hshift_i : δ * ∑ r ∈ Finset.range (i - 1), δ ^ r + 1 =
            ∑ r ∈ Finset.range i, δ ^ r := by
          conv_rhs => rw [show i = (i - 1) + 1 by omega, Finset.sum_range_succ', pow_zero]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ (pow_succ' δ r).symm
        have hid : W + (δ * uGrad (i - 1) + (1 - δ) * uGrad k) = uGrad i := by
          simp only [uGrad]
          have hpow_ne : δ ^ k ≠ 0 := (pow_pos hδ0 k).ne'
          have h1 : δ * ((W / δ ^ k) * ∑ r ∈ Finset.range (i - 1), δ ^ r) =
              (W / δ ^ k) * (∑ r ∈ Finset.range i, δ ^ r - 1) := by
            rw [← mul_assoc, mul_comm δ, mul_assoc]
            congr 1
            linarith
          have h2 : (1 - δ) * ((W / δ ^ k) * ∑ r ∈ Finset.range k, δ ^ r) =
              (W / δ ^ k) * (1 - δ ^ k) := by
            rw [← mul_assoc, mul_comm (1 - δ), mul_assoc, hgeom_k]
          have h3 : (W / δ ^ k) * δ ^ k = W := div_mul_cancel₀ W hpow_ne
          linarith
        linarith [obj.weight_le_wMax x]
    have hval_le := affineBellmanVal_le_of_affineBellman_le hreach (u := uVec) hsuper s
    refine hval_le.trans ?_
    by_cases hs : s ∈ obj.target
    · simp [uVec, hs]
    · simp only [uVec, ite_eq_right hs, initialUpperSSP_of_notMem M obj k hs]
      exact huGrad_le_top (M.mcLevelIndex obj.target s)
        (levelIndex_le_numLevels M.mcChain obj.target s)

/-- **Formalization Note 1 Counterexample (`main.tex:376, 533`)**: on a 2-state contracting MC
where a non-target state has positive SSP cost exceeding `max_{t ∈ T} w(t)`, replacing `SSPObj.wMax`
(`max_{s ∈ S} w(s)`) by the target-only maximum `SSPObj.wMaxTarget` (`max_{t ∈ T} w(t)`) fails to
overapproximate `valSSP`. -/
theorem ssp_initial_upper_false_of_target_only_wMax :
    ∃ (M : MDP (Fin 2)) (obj : SSPObj M),
      M.IsMarkovChain ∧ M.IsContracting obj.target ∧
      obj.wMaxTarget * ((M.mcNumLevels obj.target : ℝ) + 1) /
        M.minTransProb ^ M.mcNumLevels obj.target < valSSP M obj 1 := by
  let M : MDP (Fin 2) :=
    { isProb := fun _ ↦ false
      edges := fun i ↦ if i = 0 then {0} else {0}
      prob := fun _ ↦ PMF.pure 0
      edges_nonempty := fun _ ↦ ⟨0, by split_ifs <;> simp⟩
      edges_prob_iff := fun _ hi ↦ by simp at hi }
  let obj : SSPObj M :=
    { target := {0}
      target_nonempty := ⟨0, rfl⟩
      target_absorbing := fun s hs ↦ by rcases hs with rfl; simp [M]
      weight := fun i ↦ if i = 0 then 1 else 3
      weight_pos := fun i ↦ by fin_cases i <;> norm_num }
  have hMC : M.IsMarkovChain := fun _ _ ↦ ⟨0, by simp [M], fun y hy ↦ by simpa [M] using hy⟩
  have hC : M.IsContracting obj.target := by
    intro σ x
    fin_cases x
    · exact reachesSet_of_mem rfl
    · have hch : σ.choose 1 = 0 := by simpa [M] using σ.choose_mem 1 rfl
      exact ⟨0, rfl, Relation.ReflTransGen.single (by simp [M, hch])⟩
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary M.Strategy)
  have hstep1 : M.mcChain 1 = PMF.pure 0 :=
    M.mcChain_of_edges_eq_singleton rfl (by simp [M])
  have hlvl0 : M.mcLevelIndex obj.target 0 = 0 :=
    (levelIndex_eq_zero_iff_of_allReachSet hreach 0).mpr rfl
  have hlvl1 : M.mcLevelIndex obj.target 1 = 1 := by
    refine le_antisymm ?_ ?_
    · exact levelIndex_le_of_reachInSteps M.mcChain obj.target
        (Or.inr ⟨0, by simp [hstep1], Or.inl rfl⟩)
    · by_contra! h0
      have := (levelIndex_eq_zero_iff_of_allReachSet hreach 1).mp (Nat.lt_one_iff.mp h0)
      simp [obj] at this
  have hk : M.mcNumLevels obj.target = 1 := by
    refine le_antisymm ?_ ?_
    · rw [numLevels_le_iff]
      intro x
      fin_cases x
      · exact hlvl0.le.trans (by decide)
      · exact hlvl1.le
    · exact (show levelIndex M.mcChain obj.target 1 = 1 from hlvl1) ▸
        levelIndex_le_numLevels M.mcChain obj.target 1
  have hminP : M.minTransProb = 1 :=
    MDP.minTransProb_eq_one_of_forall_not_isProb fun _ ↦ rfl
  have hTargetMax : obj.wMaxTarget = 1 :=
    le_antisymm (obj.wMaxTarget_le fun x hx ↦ by rcases hx with rfl; simp [obj])
      (by simpa [obj] using obj.le_wMaxTarget_of_mem (s := 0) rfl)
  have hval0 : sspVal M.mcChain obj.target obj.weight 0 = 1 := by
    simpa [obj] using affineBellmanVal_of_mem hreach obj.weight obj.weight
      (Set.mem_singleton (0 : Fin 2))
  have hval1 : valSSP M obj 1 = 4 := by
    rw [valSSP_eq_sspVal_of_isMarkovChain hMC obj 1]
    have hstep := affineBellmanVal_of_notMem hreach obj.weight obj.weight (s := 1) (by simp [obj])
    have hexp : expectStep M.mcChain (sspVal M.mcChain obj.target obj.weight) 1 = 1 := by
      rw [expectStep_of_eq_pure hstep1, hval0]
    change sspVal M.mcChain obj.target obj.weight 1 =
      obj.weight 1 + expectStep M.mcChain (sspVal M.mcChain obj.target obj.weight) 1 at hstep
    have hw1 : obj.weight 1 = 3 := rfl
    rw [hstep, hexp, hw1]
    norm_num
  refine ⟨M, obj, hMC, hC, ?_⟩
  rw [hTargetMax, hk, hminP, hval1]
  norm_num

/-- **Lemma 1 (`\label{Result: Levels VI}`, `main.tex:540–548`, Reachability)**: after `k * t`
(`t ≥ 1`, `k = M.mcNumLevels obj.target`) iterations of IVI on a contracting MC `M`, each state `s`
in level `i` has interval size at most `(1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * w_max`, and
the iterates bracket `valReach M obj`. -/
theorem levels_vi_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) {t : ℕ} (ht : 1 ≤ t) {i : ℕ} {s : S}
    (hi : M.mcLevelIndex obj.target s = i) :
    let k := M.mcNumLevels obj.target
    let l_kt := (reachBellmanMDP M obj.target obj.weight)^[k * t] (initialLowerReach obj)
    let u_kt := (reachBellmanMDP M obj.target obj.weight)^[k * t] (initialUpperReach obj)
    l_kt s ≤ valReach M obj s ∧ valReach M obj s ≤ u_kt s ∧
      u_kt s - l_kt s ≤
        (1 - M.minTransProb ^ i) * (1 - M.minTransProb ^ k) ^ (t - 1) * obj.wMax := by
  intro k l_kt u_kt
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary M.Strategy)
  have hB_eq : reachBellmanMDP M obj.target obj.weight =
    reachBellman M.mcChain obj.target obj.weight :=
    funext (reachBellmanMDP_eq_reachBellman hMC obj.target obj.weight)
  have hl_le : l_kt s ≤ valReach M obj s := by
    dsimp only [l_kt]
    have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
    have hiter : (reachBellmanMDP M obj.target obj.weight)^[k * t] (valReach M obj) =
      valReach M obj :=
      Function.IsFixedPt.iterate hfix _
    rw [← hiter, hB_eq]
    exact affineBellman_iterate_mono (k * t) (fun x ↦ (initialReach_brackets_val hC x).1) s
  have hu_ge : valReach M obj s ≤ u_kt s := by
    dsimp only [u_kt]
    have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
    have hiter : (reachBellmanMDP M obj.target obj.weight)^[k * t] (valReach M obj) =
      valReach M obj :=
      Function.IsFixedPt.iterate hfix _
    rw [← hiter, hB_eq]
    exact affineBellman_iterate_mono (k * t) (fun x ↦ (initialReach_brackets_val hC x).2) s
  refine ⟨hl_le, hu_ge, ?_⟩
  have hivi := affineBellman_ivi_interval_bound hreach obj.weight 0
    (initialLowerReach obj) (initialUpperReach obj) obj.wMax_nonneg
    (fun x hx ↦ by simp [hx])
    (fun x hx ↦ by simp [hx, abs_of_nonneg obj.wMax_nonneg])
    ht hi
  have hmin : M.minTransProb ≤ minPosProb M.mcChain :=
    M.minTransProb_le_minPosProb_inducedChain _
  have h1 : 1 - (minPosProb M.mcChain) ^ i ≤ 1 - M.minTransProb ^ i := by
    linarith [pow_le_pow_left₀ M.minTransProb_pos.le hmin i]
  have h2 : (1 - (minPosProb M.mcChain) ^ k) ^ (t - 1) ≤ (1 - M.minTransProb ^ k) ^ (t - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos _).le (minPosProb_le_one _)))
      (by linarith [pow_le_pow_left₀ M.minTransProb_pos.le hmin k]) (t - 1)
  have hprod : (1 - (minPosProb M.mcChain) ^ i) * (1 - (minPosProb M.mcChain) ^ k) ^ (t - 1) *
      obj.wMax ≤ (1 - M.minTransProb ^ i) * (1 - M.minTransProb ^ k) ^ (t - 1) * obj.wMax := by
    refine mul_le_mul_of_nonneg_right ?_ obj.wMax_nonneg
    exact mul_le_mul h1 h2
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos _).le (minPosProb_le_one _))) _)
      (sub_nonneg.mpr (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one))
  have hl_eq : l_kt s = (reachBellman M.mcChain obj.target obj.weight)^[k * t]
      (initialLowerReach obj) s := by dsimp only [l_kt]; rw [hB_eq]
  have hu_eq : u_kt s = (reachBellman M.mcChain obj.target obj.weight)^[k * t]
      (initialUpperReach obj) s := by dsimp only [u_kt]; rw [hB_eq]
  have habs := (le_abs_self (u_kt s - l_kt s)).trans
    (by simpa [hl_eq, hu_eq, k] using hivi)
  exact habs.trans hprod

/-- **Lemma 1 (`\label{Result: Levels VI}`, `main.tex:540–548`, SSP)**: after `k * t` (`t ≥ 1`,
`k = M.mcNumLevels obj.target`) iterations of IVI on a contracting MC `M`, each state `s` in level
`i` has interval size at most `(1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * C`, where
`C = w_max * (k + 1) / δ_min ^ k`, and the iterates bracket `valSSP M obj`. -/
theorem levels_vi_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) {t : ℕ} (ht : 1 ≤ t) {i : ℕ} {s : S}
    (hi : M.mcLevelIndex obj.target s = i) :
    let k := M.mcNumLevels obj.target
    let C := obj.wMax * ((k : ℝ) + 1) / M.minTransProb ^ k
    let l_kt := (sspBellmanMDP M obj.target obj.weight)^[k * t] (initialLowerSSP obj)
    let u_kt := (sspBellmanMDP M obj.target obj.weight)^[k * t] (initialUpperSSP M obj k)
    l_kt s ≤ valSSP M obj s ∧ valSSP M obj s ≤ u_kt s ∧
      u_kt s - l_kt s ≤
        (1 - M.minTransProb ^ i) * (1 - M.minTransProb ^ k) ^ (t - 1) * C := by
  intro k C l_kt u_kt
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary M.Strategy)
  have hB_eq : sspBellmanMDP M obj.target obj.weight = sspBellman M.mcChain obj.target obj.weight :=
    funext (sspBellmanMDP_eq_sspBellman hMC obj.target obj.weight)
  have hC_pos : 0 ≤ C := by
    dsimp [C]
    have := obj.wMax_pos
    have := M.minTransProb_pos
    positivity
  have hl_le : l_kt s ≤ valSSP M obj s := by
    dsimp only [l_kt]
    have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
    have hiter : (sspBellmanMDP M obj.target obj.weight)^[k * t] (valSSP M obj) = valSSP M obj :=
      Function.IsFixedPt.iterate hfix _
    rw [← hiter, hB_eq]
    exact affineBellman_iterate_mono (k * t) (fun x ↦ (initialSSP_brackets_val hMC hC x).1) s
  have hu_ge : valSSP M obj s ≤ u_kt s := by
    dsimp only [u_kt]
    have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
    have hiter : (sspBellmanMDP M obj.target obj.weight)^[k * t] (valSSP M obj) = valSSP M obj :=
      Function.IsFixedPt.iterate hfix _
    rw [← hiter, hB_eq]
    exact affineBellman_iterate_mono (k * t) (fun x ↦ (initialSSP_brackets_val hMC hC x).2) s
  refine ⟨hl_le, hu_ge, ?_⟩
  have hbound0 : ∀ x ∉ obj.target, |initialUpperSSP M obj k x - initialLowerSSP obj x| ≤ C := by
    intro x hx
    rw [initialUpperSSP_of_notMem M obj k hx, initialLowerSSP_of_notMem obj hx]
    have hge : obj.wMin ≤ C := by
      have h1 : obj.wMin ≤ obj.wMax := obj.wMin_le_wMax
      have hpow1 : M.minTransProb ^ k ≤ 1 := pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one
      have hpow_pos : 0 < M.minTransProb ^ k := pow_pos M.minTransProb_pos k
      dsimp [C]
      rw [le_div_iff₀ hpow_pos]
      have hw_pos := obj.wMax_pos
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith [obj.wMin_pos]
  have hivi := affineBellman_ivi_interval_bound hreach obj.weight obj.weight
    (initialLowerSSP obj) (initialUpperSSP M obj k) hC_pos
    (fun x hx ↦ by simp [hx]) hbound0 ht hi
  have hmin : M.minTransProb ≤ minPosProb M.mcChain :=
    M.minTransProb_le_minPosProb_inducedChain _
  have h1 : 1 - (minPosProb M.mcChain) ^ i ≤ 1 - M.minTransProb ^ i := by
    linarith [pow_le_pow_left₀ M.minTransProb_pos.le hmin i]
  have h2 : (1 - (minPosProb M.mcChain) ^ k) ^ (t - 1) ≤ (1 - M.minTransProb ^ k) ^ (t - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos _).le (minPosProb_le_one _)))
      (by linarith [pow_le_pow_left₀ M.minTransProb_pos.le hmin k]) (t - 1)
  have hprod : (1 - (minPosProb M.mcChain) ^ i) * (1 - (minPosProb M.mcChain) ^ k) ^ (t - 1) * C ≤
      (1 - M.minTransProb ^ i) * (1 - M.minTransProb ^ k) ^ (t - 1) * C := by
    refine mul_le_mul_of_nonneg_right ?_ hC_pos
    exact mul_le_mul h1 h2
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (minPosProb_pos _).le (minPosProb_le_one _))) _)
      (sub_nonneg.mpr (pow_le_one₀ M.minTransProb_pos.le M.minTransProb_le_one))
  have hl_eq : l_kt s = (sspBellman M.mcChain obj.target obj.weight)^[k * t]
      (initialLowerSSP obj) s := by dsimp only [l_kt]; rw [hB_eq]
  have hu_eq : u_kt s = (sspBellman M.mcChain obj.target obj.weight)^[k * t]
      (initialUpperSSP M obj k) s := by dsimp only [u_kt]; rw [hB_eq]
  exact ((le_abs_self (u_kt s - l_kt s)).trans
    (by simpa [hl_eq, hu_eq, k] using hivi)).trans hprod

end LevelsAndIVI

section GuessingInMC

variable {S : Type*} [Fintype S]

/-- **Remark 2 (`Uniqueness of fixpoints in reduced MCs`, `main.tex:566–569`)**: if Bellman updates
on a contracting MC `M` have a unique fixpoint, then for every state `s` and guess `γ : ℝ`, the
reduced MC `M[s = γ]` also has a unique fixpoint (for both Reachability and SSP). -/
theorem reducedMC_unique_fixpoint_reach {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hC : M.IsContracting T) (w : S → ℝ) (s : S) (γ : ℝ) :
    ∃! v : S → ℝ, reachBellmanMDP (M.makeAbsorbing s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)) v = v := by
  have hMC' := hMC.makeAbsorbing s
  have hC' := hC.makeAbsorbing s
  have hreach' : AllReachSet (M.makeAbsorbing s).mcChain (insert s T) :=
    hC' (Classical.arbitrary _)
  let term' := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)
  refine ⟨reachVal (M.makeAbsorbing s).mcChain (insert s T) term', ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [reachBellmanMDP_eq_reachBellman hMC']
    exact affineBellmanVal_isFixedPt hreach' term' 0
  · dsimp only at hv
    rw [reachBellmanMDP_eq_reachBellman hMC'] at hv
    exact affineBellman_fixedPt_unique hreach' hv

/-- **Remark 2 (`Uniqueness of fixpoints in reduced MCs`, `main.tex:566–569`, SSP)**. -/
theorem reducedMC_unique_fixpoint_ssp {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hC : M.IsContracting T) (w : S → ℝ) (s : S) (γ : ℝ) :
    ∃! v : S → ℝ, sspBellmanMDP (M.makeAbsorbing s) (insert s T)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)) v = v := by
  have hMC' := hMC.makeAbsorbing s
  have hC' := hC.makeAbsorbing s
  have hreach' : AllReachSet (M.makeAbsorbing s).mcChain (insert s T) :=
    hC' (Classical.arbitrary _)
  let w' := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)
  refine ⟨sspVal (M.makeAbsorbing s).mcChain (insert s T) w', ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [sspBellmanMDP_eq_sspBellman hMC']
    exact affineBellmanVal_isFixedPt hreach' w' w'
  · dsimp only at hv
    rw [sspBellmanMDP_eq_sspBellman hMC'] at hv
    exact affineBellman_fixedPt_unique hreach' hv

/-- Notice that outside `insert s T`, changing `stepCost` at `s` does not affect `affineBellman`! -/
private theorem sspVal_insert_stepCost_eq {P : Cslib.Probability.MarkovChain S} {T : Set S}
    (hreach : AllReachSet P T) (w : S → ℝ) (s : S) (γ : ℝ) :
    sspVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)) =
      affineBellmanVal (reduceChain P s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)) w := by
  have hQ : AllReachSet (reduceChain P s) (insert s T) := hreach.insert_reduceChain s
  let w' := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)
  refine affineBellman_fixedPt_unique hQ ?_
  have hfix : affineBellman (reduceChain P s) (insert s T) w' w'
      (sspVal (reduceChain P s) (insert s T) w') = sspVal (reduceChain P s) (insert s T) w' :=
    affineBellmanVal_isFixedPt hQ w' w'
  ext x
  by_cases hx : x ∈ insert s T
  · rw [affineBellman_of_mem _ _ _ _ hx, ← hfix, affineBellman_of_mem _ _ _ _ hx]
  · have hxs : x ≠ s := fun h ↦ hx (h ▸ Set.mem_insert s T)
    have hw'x : w' x = w x := by simp [w', hxs]
    rw [affineBellman_of_notMem _ _ _ _ hx, ← hw'x, ← affineBellman_of_notMem _ _ w' _ hx, hfix]

/-- **Lemma 2 (`\label{Result: from_paper}`, `main.tex:573–581`, Reachability)**: for `f =
val_{M[s = γ]}`, `BellmanUpdate(M, f, s) > γ ↔ val_M(s) > γ`. -/
theorem guess_verify_iff_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) :
    let f := reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y))
    reachBellmanMDP M obj.target obj.weight f s > γ ↔ valReach M obj s > γ := by
  intro f
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [reachBellmanMDP_eq_reachBellman hMC, valReach_eq_reachVal_of_isMarkovChain hMC]
  simpa [f, M.mcChain_makeAbsorbing hMC s] using
    gt_iff_affineBellman_insert_gt hreach obj.weight 0 s γ

/-- **Lemma 2 (`\label{Result: from_paper}`, `main.tex:573–581`, SSP)**: for `f = val_{M[s = γ]}`,
`BellmanUpdate(M, f, s) > γ ↔ val_M(s) > γ`. -/
theorem guess_verify_iff_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) :
    let f := sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y))
    sspBellmanMDP M obj.target obj.weight f s > γ ↔ valSSP M obj s > γ := by
  intro f
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [sspBellmanMDP_eq_sspBellman hMC, valSSP_eq_sspVal_of_isMarkovChain hMC]
  have hf_eq : f = affineBellmanVal (reduceChain M.mcChain s) (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) obj.weight := by
    simpa [f, M.mcChain_makeAbsorbing hMC s] using
      sspVal_insert_stepCost_eq hreach obj.weight s γ
  rw [hf_eq]
  exact gt_iff_affineBellman_insert_gt hreach obj.weight obj.weight s γ

/-- **Corollary 1 (`\label{Result: from_paper lower bound}`, `main.tex:584–592`, Reachability)**:
for any lower bound `f ≤ val_{M[s = γ]}`, if `BellmanUpdate(M, f, s) > γ`, then `val_M(s) > γ`. -/
theorem guess_verify_of_lower_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x)
    (hgt : reachBellmanMDP M obj.target obj.weight f s > γ) :
    valReach M obj s > γ := by
  refine (guess_verify_iff_reach hMC hC s γ).mp ?_
  exact hgt.trans_le (reachBellmanMDP_mono hf s)

/-- **Corollary 1 (`\label{Result: from_paper lower bound}`, `main.tex:584–592`, SSP)**. -/
theorem guess_verify_of_lower_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x)
    (hgt : sspBellmanMDP M obj.target obj.weight f s > γ) :
    valSSP M obj s > γ := by
  refine (guess_verify_iff_ssp hMC hC s γ).mp ?_
  exact hgt.trans_le (sspBellmanMDP_mono hf s)

/-- Symmetric upper-bound version of Corollary 1 (`main.tex:583`, Reachability). -/
theorem guess_verify_of_upper_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤ u x)
    (hlt : reachBellmanMDP M obj.target obj.weight u s < γ) :
    valReach M obj s < γ := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valReach_eq_reachVal_of_isMarkovChain hMC]
  refine (lt_iff_affineBellman_insert_lt hreach obj.weight 0 s γ).mp ?_
  have hmono := reachBellmanMDP_mono (P := M) (T := obj.target) (w := obj.weight) hu s
  rw [reachBellmanMDP_eq_reachBellman hMC, reachBellmanMDP_eq_reachBellman hMC] at hmono
  rw [reachBellmanMDP_eq_reachBellman hMC] at hlt
  simpa [M.mcChain_makeAbsorbing hMC s] using hmono.trans_lt hlt

/-- Symmetric upper-bound version of Corollary 1 (`main.tex:583`, SSP). -/
theorem guess_verify_of_upper_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤ u x)
    (hlt : sspBellmanMDP M obj.target obj.weight u s < γ) :
    valSSP M obj s < γ := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valSSP_eq_sspVal_of_isMarkovChain hMC]
  refine (lt_iff_affineBellman_insert_lt hreach obj.weight obj.weight s γ).mp ?_
  have hmono := sspBellmanMDP_mono (P := M) (T := obj.target) (w := obj.weight) hu s
  rw [sspBellmanMDP_eq_sspBellman hMC, sspBellmanMDP_eq_sspBellman hMC] at hmono
  rw [sspBellmanMDP_eq_sspBellman hMC] at hlt
  have heq := sspVal_insert_stepCost_eq hreach obj.weight s γ
  simpa [M.mcChain_makeAbsorbing hMC s, heq] using hmono.trans_lt hlt

/-- **Lemma 3 (`\label{Result: Encompassing}` / `\label{lemma:encompassing}`, `main.tex:599–608`,
Reachability)**: for `f ≤ val_{M[s = γ]}` and `ε > 0`, if
`BellmanUpdate(M, f, s) + δ_min ^ |S| * ε > γ`, then `val_M(s) > γ - ε`. -/
theorem encompassing_lower_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x)
    {ε : ℝ} (hε : 0 < ε)
    (hgt : reachBellmanMDP M obj.target obj.weight f s +
      M.minTransProb ^ Fintype.card S * ε > γ) :
    valReach M obj s > γ - ε := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valReach_eq_reachVal_of_isMarkovChain hMC]
  rw [reachBellmanMDP_eq_reachBellman hMC] at hgt
  have hpow : M.minTransProb ^ Fintype.card S ≤ (minPosProb M.mcChain) ^ Fintype.card S :=
    pow_le_pow_left₀ M.minTransProb_pos.le (M.minTransProb_le_minPosProb_inducedChain _) _
  have hgt' : reachBellman M.mcChain obj.target obj.weight f s +
      (minPosProb M.mcChain) ^ Fintype.card S * ε > γ := by nlinarith
  refine affineBellman_encompassing_lower hreach obj.weight 0 s γ ?_ hε hgt'
  intro x
  simpa [M.mcChain_makeAbsorbing hMC s] using hf x

/-- Symmetric upper-bound Lemma 3 for Reachability. -/
theorem encompassing_upper_reach {M : MDP S} (hMC : M.IsMarkovChain) {obj : ReachObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, reachVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤ u x)
    {ε : ℝ} (hε : 0 < ε)
    (hlt : reachBellmanMDP M obj.target obj.weight u s -
      M.minTransProb ^ Fintype.card S * ε < γ) :
    valReach M obj s < γ + ε := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valReach_eq_reachVal_of_isMarkovChain hMC]
  rw [reachBellmanMDP_eq_reachBellman hMC] at hlt
  have hpow : M.minTransProb ^ Fintype.card S ≤ (minPosProb M.mcChain) ^ Fintype.card S :=
    pow_le_pow_left₀ M.minTransProb_pos.le (M.minTransProb_le_minPosProb_inducedChain _) _
  have hlt' : reachBellman M.mcChain obj.target obj.weight u s -
      (minPosProb M.mcChain) ^ Fintype.card S * ε < γ := by nlinarith
  refine affineBellman_encompassing_upper hreach obj.weight 0 s γ ?_ hε hlt'
  intro x
  simpa [M.mcChain_makeAbsorbing hMC s] using hu x

/-- **Lemma 3 (`\label{Result: Encompassing}` / `\label{lemma:encompassing}`, `main.tex:599–608`,
SSP)**. -/
theorem encompassing_lower_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x)
    {ε : ℝ} (hε : 0 < ε)
    (hgt : sspBellmanMDP M obj.target obj.weight f s +
      M.minTransProb ^ Fintype.card S * ε > γ) :
    valSSP M obj s > γ - ε := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valSSP_eq_sspVal_of_isMarkovChain hMC]
  rw [sspBellmanMDP_eq_sspBellman hMC] at hgt
  have hpow : M.minTransProb ^ Fintype.card S ≤ (minPosProb M.mcChain) ^ Fintype.card S :=
    pow_le_pow_left₀ M.minTransProb_pos.le (M.minTransProb_le_minPosProb_inducedChain _) _
  have hgt' : sspBellman M.mcChain obj.target obj.weight f s +
      (minPosProb M.mcChain) ^ Fintype.card S * ε > γ := by nlinarith
  have heq := sspVal_insert_stepCost_eq hreach obj.weight s γ
  refine affineBellman_encompassing_lower hreach obj.weight obj.weight s γ ?_ hε hgt'
  intro x
  simpa [M.mcChain_makeAbsorbing hMC s, heq] using hf x

/-- Symmetric upper-bound Lemma 3 for SSP. -/
theorem encompassing_upper_ssp {M : MDP S} (hMC : M.IsMarkovChain) {obj : SSPObj M}
    (hC : M.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, sspVal (M.makeAbsorbing s).mcChain (insert s obj.target)
      (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)) x ≤ u x)
    {ε : ℝ} (hε : 0 < ε)
    (hlt : sspBellmanMDP M obj.target obj.weight u s -
      M.minTransProb ^ Fintype.card S * ε < γ) :
    valSSP M obj s < γ + ε := by
  have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
  rw [valSSP_eq_sspVal_of_isMarkovChain hMC]
  rw [sspBellmanMDP_eq_sspBellman hMC] at hlt
  have hpow : M.minTransProb ^ Fintype.card S ≤ (minPosProb M.mcChain) ^ Fintype.card S :=
    pow_le_pow_left₀ M.minTransProb_pos.le (M.minTransProb_le_minPosProb_inducedChain _) _
  have hlt' : sspBellman M.mcChain obj.target obj.weight u s -
      (minPosProb M.mcChain) ^ Fintype.card S * ε < γ := by nlinarith
  have heq := sspVal_insert_stepCost_eq hreach obj.weight s γ
  refine affineBellman_encompassing_upper hreach obj.weight obj.weight s γ ?_ hε hlt'
  intro x
  simpa [M.mcChain_makeAbsorbing hMC s, heq] using hu x

end GuessingInMC

section PreprocessingAndMarkToGuess

variable {S : Type*} [Fintype S]

/-- **Formalization Note 2 Counterexample (`\label{Lemma: Small Guess}`, `main.tex:629–633`)**:
there exists a contracting 48-state Markov chain with `k = 7` levels (`7 > √48`) such that every
integer level `i` in the literal real interval `[k / 3, 2 * k / 3]` (`i ∈ {3, 4}`) has
`|(M.levelSet T i)| = 21 > 144 / 7 = 3 * |S| / k`. -/
theorem small_guess_literal_interval_counterexample :
    ∃ (M : MDP (Fin 48)) (T : Set (Fin 48)),
      M.IsMarkovChain ∧ M.IsContracting T ∧ M.mcNumLevels T = 7 ∧
      Real.sqrt (Fintype.card (Fin 48)) < (M.mcNumLevels T : ℝ) ∧
      ∀ i : ℕ, (M.mcNumLevels T : ℝ) / 3 ≤ (i : ℝ) →
        (i : ℝ) ≤ 2 * (M.mcNumLevels T : ℝ) / 3 →
        (3 * (Fintype.card (Fin 48) : ℝ)) / (M.mcNumLevels T : ℝ) <
          ((M.levelSet T i).card : ℝ) := by
  -- Map `x : Fin 48` to its intended level `lvlOf x ∈ {0..7}`:
  -- `0 ↦ 0, 1 ↦ 1, 2 ↦ 2`, `3..23 ↦ 3` (21 states), `24..44 ↦ 4` (21 states),
  -- `45 ↦ 5, 46 ↦ 6, 47 ↦ 7`.
  let lvlOf : Fin 48 → ℕ := fun x ↦
    if x.1 = 0 then 0
    else if x.1 = 1 then 1
    else if x.1 = 2 then 2
    else if x.1 ≤ 23 then 3
    else if x.1 ≤ 44 then 4
    else if x.1 = 45 then 5
    else if x.1 = 46 then 6
    else 7
  -- Canonical representative at each level `0..6` for deterministic transitions down by 1 level.
  let nextOf : Fin 48 → Fin 48 := fun x ↦
    if x.1 = 0 then 0
    else if x.1 = 1 then 0
    else if x.1 = 2 then 1
    else if x.1 ≤ 23 then 2
    else if x.1 ≤ 44 then ⟨3, by decide⟩
    else if x.1 = 45 then ⟨24, by decide⟩
    else if x.1 = 46 then ⟨45, by decide⟩
    else ⟨46, by decide⟩
  let M : MDP (Fin 48) :=
    { isProb := fun _ ↦ false
      edges := fun x ↦ {nextOf x}
      prob := fun x ↦ PMF.pure (nextOf x)
      edges_nonempty := fun x ↦ ⟨nextOf x, rfl⟩
      edges_prob_iff := fun _ hi ↦ by simp at hi }
  let T : Set (Fin 48) := {0}
  have hMC : M.IsMarkovChain := fun x _ ↦ ⟨nextOf x, rfl, fun y hy ↦ hy⟩
  have hch_eq : ∀ σ : M.Strategy, ∀ x, σ.choose x = nextOf x := fun σ x ↦
    σ.choose_mem x rfl
  have hstep_lvl : ∀ x : Fin 48, x ≠ 0 → lvlOf (nextOf x) = lvlOf x - 1 := by
    intro x hx
    fin_cases x <;> first | exact absurd rfl hx | decide
  have hreach_lvl : ∀ m : ℕ, ∀ x : Fin 48, lvlOf x = m →
      ReachInSteps M.mcChain T m x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by fin_cases x <;> first | rfl | (simp [lvlOf] at hx)
      subst hx0
      exact rfl
    | succ m ih =>
      intro x hx
      have hx0 : x ≠ 0 := by intro h; subst h; simp [lvlOf] at hx
      refine Or.inr ⟨nextOf x, ?_, ih (nextOf x) (by rw [hstep_lvl x hx0, hx]; rfl)⟩
      have hstep_x : M.mcChain x = PMF.pure (nextOf x) :=
        M.mcChain_of_edges_eq_singleton rfl rfl
      simp [hstep_x]
  have hC : M.IsContracting T := by
    intro σ x
    have hEq : M.inducedChain σ = M.mcChain := M.inducedChain_eq_mcChain hMC σ
    rw [hEq]
    suffices ∀ (m : ℕ) (y : Fin 48), ReachInSteps M.mcChain T m y →
        ReachesSet M.mcChain T y from
      this (lvlOf x) x (hreach_lvl (lvlOf x) x rfl)
    intro m
    induction m with
    | zero => intro y hrin; exact reachesSet_of_mem hrin
    | succ m ih =>
      intro y hrin
      rcases hrin with h0 | ⟨z, hstep, hz⟩
      · exact ih y h0
      · exact reachesSet_of_step hstep (ih z hz)
  have hreach : AllReachSet M.mcChain T := hC (Classical.arbitrary M.Strategy)
  have hlvl_exact : ∀ x : Fin 48, M.mcLevelIndex T x = lvlOf x := by
    intro x
    suffices ∀ m : ℕ, ∀ y : Fin 48, lvlOf y = m → M.mcLevelIndex T y = m from
      this (lvlOf x) x rfl
    intro m
    induction m with
    | zero =>
      intro y hy
      have hy0 : y = 0 := by fin_cases y <;> first | rfl | (simp [lvlOf] at hy)
      subst hy0
      exact (levelIndex_eq_zero_iff_of_allReachSet hreach 0).mpr rfl
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by intro h; subst h; simp [lvlOf] at hy
      refine le_antisymm ?_ ?_
      · have hrin : ReachInSteps M.mcChain (ellZero M.mcChain T) (m + 1) y := by
          rw [ellZero_eq_of_allReachSet hreach]
          exact hreach_lvl (m + 1) y hy
        exact levelIndex_le_of_reachInSteps M.mcChain T hrin
      · by_contra! hlt
        rcases eq_or_ne (levelIndex M.mcChain T y) 0 with h0 | hpos
        · have hyT := (levelIndex_eq_zero_iff_of_allReachSet hreach y).mp h0
          exact hy0 hyT
        · obtain ⟨z, hz_step, hz_lvl⟩ :=
            levelIndex_step_pred (P := M.mcChain) (T := T) (s := y)
              (i := levelIndex M.mcChain T y - 1) (by omega)
          have hz_edge : z ∈ M.edges y := (mcChain_edge_iff hMC y z).mp hz_step
          have hz_eq : z = nextOf y := hz_edge
          have hnext_lvl : levelIndex M.mcChain T (nextOf y) = m :=
            ih (nextOf y) (by rw [hstep_lvl y hy0, hy]; rfl)
          rw [hz_eq, hnext_lvl] at hz_lvl
          change levelIndex M.mcChain T y < m + 1 at hlt
          omega
  have hk : M.mcNumLevels T = 7 := by
    refine le_antisymm ?_ ?_
    · rw [numLevels_le_iff]
      intro x
      change M.mcLevelIndex T x ≤ 7
      rw [hlvl_exact x]
      fin_cases x <;> decide
    · have h47 : levelIndex M.mcChain T ⟨47, by decide⟩ = 7 := hlvl_exact ⟨47, by decide⟩
      exact h47 ▸ levelIndex_le_numLevels M.mcChain T ⟨47, by decide⟩
  refine ⟨M, T, hMC, hC, hk, ?_, ?_⟩
  · rw [hk, Fintype.card_fin]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro i hlo hhi
    rw [hk] at hlo hhi
    have hi_bounds : 3 ≤ i ∧ i ≤ 4 := by
      constructor
      · by_contra! hlt3
        have : (i : ℝ) ≤ 2 := by exact_mod_cast (by omega : i ≤ 2)
        linarith
      · by_contra! hgt4
        have : (5 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 5 ≤ i)
        linarith
    have hcard_i : (M.levelSet T i).card = 21 := by
      have hset : M.levelSet T i = Finset.univ.filter (fun x : Fin 48 ↦ lvlOf x = i) := by
        ext x
        simp [hlvl_exact]
      rw [hset]
      rcases hi_bounds with ⟨h3, h4⟩
      interval_cases i <;> decide
    rw [hk, Fintype.card_fin, hcard_i]
    norm_num

/-- **Lemma 4 (`\label{Lemma: Small Guess}`, `main.tex:629–633`, sharp middle-third level bound)**:
for any contracting Markov chain `M` with `k = M.mcNumLevels T ≥ 1` levels, there exists a level
`i ∈ [⌈k / 3⌉, ⌊2k / 3⌋ + 1]` (`(k + 2) / 3 ≤ i ≤ 2 * k / 3 + 1`) such that:
1. `|(M.levelSet T i)| ≤ 3 * |S| / k` (`((M.levelSet T i).card : ℝ) ≤ 3 * |S| / k`),
2. `M.levelSet T i` is disjoint from `T`, and
3. transforming `M.levelSet T i` into target states (`Guess(M, ℓ_i)`) decreases the number of
   levels to at most `2 * k / 3`. -/
theorem exists_small_level_middle_third {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hC : M.IsContracting T) {k : ℕ}
    (hk_eq : M.mcNumLevels T = k) (hk_pos : 1 ≤ k) :
    ∃ i ∈ Finset.Icc ((k + 2) / 3) (2 * k / 3 + 1),
      ((M.levelSet T i).card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ) ∧
      Disjoint (↑(M.levelSet T i) : Set S) T ∧
      (M.makeSetAbsorbing (↑(M.levelSet T i))).mcNumLevels (T ∪ ↑(M.levelSet T i)) ≤ 2 * k / 3 := by
  classical
  set J := Finset.Icc ((k + 2) / 3) (2 * k / 3 + 1)
  have hJ_ne : J.Nonempty := ⟨(k + 2) / 3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hJ_card : (k : ℝ) < 3 * (J.card : ℝ) := by
    have hnat : k < 3 * J.card := by
      simp only [J, Nat.card_Icc]
      omega
    exact_mod_cast hnat
  obtain ⟨i, hiJ, hi_min⟩ := Finset.exists_min_image J (fun j ↦ (M.levelSet T j).card) hJ_ne
  have hi_bounds := Finset.mem_Icc.mp hiJ
  have hi_pos : 1 ≤ i := by omega
  have hreach : AllReachSet M.mcChain T := hC (Classical.arbitrary M.Strategy)
  -- Sum of `|ℓ_j|` over `j ∈ J` is at most `|S|` (in fact `< |S|` since `0 ∉ J` and `T ≠ ∅`).
  have hdisj_levels : (J : Set ℕ).PairwiseDisjoint (M.levelSet T) := by
    intro j₁ _ j₂ _ hjne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hjne ?_
    rw [MDP.mem_levelSet] at hs₁ hs₂
    exact hs₁.symm.trans hs₂
  have hsum_le_card : ∑ j ∈ J, (M.levelSet T j).card ≤ Fintype.card S := by
    rw [← Finset.card_biUnion hdisj_levels]
    exact Finset.card_le_univ _
  have hsmall : ((M.levelSet T i).card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ) := by
    have hmul : J.card * (M.levelSet T i).card ≤ ∑ j ∈ J, (M.levelSet T j).card := by
      calc J.card * (M.levelSet T i).card
          = ∑ _j ∈ J, (M.levelSet T i).card := by simp
        _ ≤ ∑ j ∈ J, (M.levelSet T j).card := Finset.sum_le_sum fun j hj ↦ hi_min j hj
    have hreal : (J.card : ℝ) * ((M.levelSet T i).card : ℝ) ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast hmul.trans hsum_le_card
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [le_div_iff₀ hk_real_pos]
    have hcard_nn : (0 : ℝ) ≤ ((M.levelSet T i).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdisj_T : Disjoint (↑(M.levelSet T i) : Set S) T := by
    refine Set.disjoint_left.mpr fun s hsI hsT ↦ ?_
    have hs_lvl : M.mcLevelIndex T s = i := by simpa using hsI
    have hs0 : M.mcLevelIndex T s = 0 :=
      (levelIndex_eq_zero_iff_of_allReachSet hreach s).mpr hsT
    omega
  -- Prove `Guess(M, ℓ_i)` has at most `2 * k / 3` levels.
  let Li : Set S := ↑(M.levelSet T i)
  let M' := M.makeSetAbsorbing Li
  let T' := T ∪ Li
  have hC' : M'.IsContracting T' := hC.makeSetAbsorbing Li
  have hreach' : AllReachSet M'.mcChain T' := hC' (Classical.arbitrary _)
  have hrow_eq : ∀ x ∉ Li, M'.mcChain x = M.mcChain x := fun x hxLi ↦
    M.mcChain_makeSetAbsorbing_of_notMem hMC hxLi
  have hbelow : ∀ j < i, ∀ x, M.mcLevelIndex T x = j →
      ReachInSteps M'.mcChain (ellZero M'.mcChain T') j x := by
    intro j
    induction j with
    | zero =>
      intro _ x hx0
      have hxT : x ∈ T := (levelIndex_eq_zero_iff_of_allReachSet hreach x).mp hx0
      rw [ellZero_eq_of_allReachSet hreach']
      exact Or.inl hxT
    | succ m ih =>
      intro hm_lt x hxm
      have hxLi : x ∉ Li := by
        intro hmem
        have : M.mcLevelIndex T x = i := by simpa [Li] using hmem
        omega
      obtain ⟨x', hstep, hx'_lvl⟩ := levelIndex_step_pred hxm
      refine Or.inr ⟨x', ?_, ih (by omega) x' hx'_lvl⟩
      rwa [hrow_eq x hxLi]
  have habove : ∀ d : ℕ, ∀ x, M.mcLevelIndex T x = i + d →
      ReachInSteps M'.mcChain (ellZero M'.mcChain T') d x := by
    intro d
    induction d with
    | zero =>
      intro x hxi
      rw [ellZero_eq_of_allReachSet hreach']
      exact Or.inr (by simpa [Li] using hxi)
    | succ m ih =>
      intro x hxim
      have hxLi : x ∉ Li := by
        intro hmem
        have : M.mcLevelIndex T x = i := by simpa [Li] using hmem
        omega
      obtain ⟨x', hstep, hx'_lvl⟩ :=
        levelIndex_step_pred (P := M.mcChain) (T := T) (s := x) (i := i + m) (by omega)
      refine Or.inr ⟨x', ?_, ih x' hx'_lvl⟩
      rwa [hrow_eq x hxLi]
  have hlvl_M' : M'.mcNumLevels T' ≤ 2 * k / 3 := by
    refine Finset.sup_le fun x _ ↦ ?_
    set j := M.mcLevelIndex T x
    have hj_le : j ≤ k := hk_eq ▸ levelIndex_le_numLevels M.mcChain T x
    by_cases hji : j < i
    · have hrin := hbelow j hji x rfl
      have hle_j : levelIndex M'.mcChain T' x ≤ j :=
        levelIndex_le_of_reachInSteps M'.mcChain T' hrin
      omega
    · have hrin := habove (j - i) x (by omega)
      have hle_d : levelIndex M'.mcChain T' x ≤ j - i :=
        levelIndex_le_of_reachInSteps M'.mcChain T' hrin
      omega
  exact ⟨i, hiJ, hsmall, hdisj_T, hlvl_M'⟩

/-- Selection of the smallest middle-third level `pickSmallMiddleLevel M T` in Algorithm 1
(`main.tex:660`). -/
@[expose] def pickSmallMiddleLevel (M : MDP S) (T : Set S) : Finset S := by
  classical
  let k := M.mcNumLevels T
  let J := Finset.Icc ((k + 2) / 3) (2 * k / 3 + 1)
  exact if hJ : J.Nonempty then
    M.levelSet T (Function.argminOn (fun j ↦ (M.levelSet T j).card) (↑J) hJ)
  else ∅

/-- Output record of instrumented **Algorithm 1 (`\Call{MarkToGuess}{}`, `main.tex:645–669`)**,
tracking the marked state set `marked`, total BFS + reduced-MC construction steps `steps`, and peak
working-set cardinality `peakSpace`. -/
structure MarkToGuessTrace (S : Type*) where
  /-- Set `I ⊆ S` of states marked for guessing. -/
  marked : Finset S
  /-- Total elementary graph/BFS operations executed across all recursive rounds. -/
  steps : ℕ
  /-- Peak number of states stored simultaneously in BFS queues/level sets and `marked`. -/
  peakSpace : ℕ

/-- **Algorithm 1 (`\Call{MarkToGuess}{}`, `main.tex:645–669`)**:
recursively performs a BFS from the target set (cost `|S| + |E|` steps, `2 * |S|` BFS frontier
entries) and, while `k > ⌊√|S|⌋`, marks the smallest level in `[⌈k/3⌉, ⌊2k/3⌋ + 1]` and recurses on
`Guess(M, I)` (cost `|S| + |E|` steps, accumulating `I` in linear `≤ 3 * |S|` space). -/
@[expose] def markToGuessAux (fuel : ℕ) (M : MDP S) (T : Set S) (baseCost : ℕ)
  : MarkToGuessTrace S := by
  classical
  exact match fuel with
  | 0 => { marked := ∅, steps := baseCost, peakSpace := 2 * Fintype.card S }
  | fuel' + 1 =>
    let k := M.mcNumLevels T
    if k ≤ Nat.sqrt (Fintype.card S) then
      { marked := ∅, steps := baseCost, peakSpace := 2 * Fintype.card S }
    else
      let I := pickSmallMiddleLevel M T
      let M' := M.makeSetAbsorbing (↑I)
      let recRes := markToGuessAux fuel' M' (T ∪ ↑I) baseCost
      { marked := recRes.marked ∪ I
        steps := recRes.steps + 2 * baseCost
        peakSpace := max recRes.peakSpace (2 * Fintype.card S + (recRes.marked ∪ I).card) }

/-- Top-level **Algorithm 1 (`markToGuess`, `main.tex:645–669`)** with
canonical fuel `Fintype.card S + 1` (guaranteed sufficient since `k ≤ |S|` decreases to at most
`2k/3` every round). -/
@[expose] def markToGuessTrace (M : MDP S) (T : Set S) : MarkToGuessTrace S :=
  markToGuessAux (Fintype.card S + 1) M T (Fintype.card S + M.numEdges)

/-- Set `I = markToGuess M T` returned by Algorithm 1 (`main.tex:652`). -/
@[expose] def markToGuess (M : MDP S) (T : Set S) : Finset S :=
  (markToGuessTrace M T).marked

private theorem pickSmallMiddleLevel_spec {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hC : M.IsContracting T) {k : ℕ}
    (hk_eq : M.mcNumLevels T = k) (hk_pos : 1 ≤ k) :
    let I := pickSmallMiddleLevel M T
    ((I.card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ)) ∧
      Disjoint (↑I : Set S) T ∧
      (M.makeSetAbsorbing (↑I)).mcNumLevels (T ∪ ↑I) ≤ 2 * k / 3 := by
  classical
  obtain ⟨i₀, hi₀J, hi₀_card, _, _⟩ :=
    exists_small_level_middle_third hMC hC hk_eq hk_pos
  set J := Finset.Icc ((k + 2) / 3) (2 * k / 3 + 1)
  have hJ_ne : J.Nonempty := ⟨i₀, by simpa [J, hk_eq] using hi₀J⟩
  let iStar := Function.argminOn (fun j ↦ (M.levelSet T j).card) (↑J) hJ_ne
  have hiStar_mem : iStar ∈ J := Function.argminOn_mem _ _ _
  have hiStar_le : (M.levelSet T iStar).card ≤ (M.levelSet T i₀).card :=
    Function.argminOn_le (fun j ↦ (M.levelSet T j).card) (↑J)
      (by simpa [J, hk_eq] using hi₀J)
  have hI_eq : pickSmallMiddleLevel M T = M.levelSet T iStar := by
    simp [pickSmallMiddleLevel, hk_eq, J, hJ_ne, iStar]
  intro I
  dsimp only [I]
  rw [hI_eq]
  have hcard_le : ((M.levelSet T iStar).card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ) :=
    (Nat.cast_le.mpr hiStar_le).trans hi₀_card
  have hreach : AllReachSet M.mcChain T := hC (Classical.arbitrary _)
  have hiStar_pos : 1 ≤ iStar := by
    have := (Finset.mem_Icc.mp hiStar_mem).1
    omega
  have hdisj : Disjoint (↑(M.levelSet T iStar) : Set S) T := by
    refine Set.disjoint_left.mpr fun s hsI hsT ↦ ?_
    have hs_lvl : M.mcLevelIndex T s = iStar := by simpa using hsI
    have hs0 : M.mcLevelIndex T s = 0 :=
      (levelIndex_eq_zero_iff_of_allReachSet hreach s).mpr hsT
    omega
  -- Apply the same level reduction argument to `iStar ∈ J`!
  let Li : Set S := ↑(M.levelSet T iStar)
  let M' := M.makeSetAbsorbing Li
  let T' := T ∪ Li
  have hC' : M'.IsContracting T' := hC.makeSetAbsorbing Li
  have hreach' : AllReachSet M'.mcChain T' := hC' (Classical.arbitrary _)
  have hrow_eq : ∀ x ∉ Li, M'.mcChain x = M.mcChain x := fun x hxLi ↦
    M.mcChain_makeSetAbsorbing_of_notMem hMC hxLi
  have hbelow : ∀ j < iStar, ∀ x, M.mcLevelIndex T x = j →
      ReachInSteps M'.mcChain (ellZero M'.mcChain T') j x := by
    intro j
    induction j with
    | zero =>
      intro _ x hx0
      rw [ellZero_eq_of_allReachSet hreach']
      exact Or.inl ((levelIndex_eq_zero_iff_of_allReachSet hreach x).mp hx0)
    | succ m ih =>
      intro hm_lt x hxm
      have hxLi : x ∉ Li := fun hmem ↦ by
        have : M.mcLevelIndex T x = iStar := by simpa [Li] using hmem
        omega
      obtain ⟨x', hstep, hx'_lvl⟩ := levelIndex_step_pred hxm
      exact Or.inr ⟨x', by rwa [hrow_eq x hxLi], ih (by omega) x' hx'_lvl⟩
  have habove : ∀ d : ℕ, ∀ x, M.mcLevelIndex T x = iStar + d →
      ReachInSteps M'.mcChain (ellZero M'.mcChain T') d x := by
    intro d
    induction d with
    | zero =>
      intro x hxi
      rw [ellZero_eq_of_allReachSet hreach']
      exact Or.inr (by simpa [Li] using hxi)
    | succ m ih =>
      intro x hxim
      have hxLi : x ∉ Li := fun hmem ↦ by
        have : M.mcLevelIndex T x = iStar := by simpa [Li] using hmem
        omega
      obtain ⟨x', hstep, hx'_lvl⟩ :=
        levelIndex_step_pred (P := M.mcChain) (T := T) (s := x) (i := iStar + m) (by omega)
      exact Or.inr ⟨x', by rwa [hrow_eq x hxLi], ih x' hx'_lvl⟩
  have hlvl_M' : M'.mcNumLevels T' ≤ 2 * k / 3 := by
    have hiStar_bounds := Finset.mem_Icc.mp hiStar_mem
    refine Finset.sup_le fun x _ ↦ ?_
    set j := M.mcLevelIndex T x
    have hj_le : j ≤ k := hk_eq ▸ levelIndex_le_numLevels M.mcChain T x
    by_cases hji : j < iStar
    · have hle_j : levelIndex M'.mcChain T' x ≤ j :=
        levelIndex_le_of_reachInSteps M'.mcChain T' (hbelow j hji x rfl)
      omega
    · have hle_d : levelIndex M'.mcChain T' x ≤ j - iStar :=
        levelIndex_le_of_reachInSteps M'.mcChain T' (habove (j - iStar) x (by omega))
      omega
  exact ⟨hcard_le, hdisj, hlvl_M'⟩

/-- Core inductive invariant for `markToGuessAux`: whenever `M.mcNumLevels T < fuel`,
`markToGuessAux` outputs `I` disjoint from `T` such that `Guess(M, I)` has `≤ Nat.sqrt |S|` levels,
`|I| ≤ 9 * √|S| - 6 * |S| / k` when `k > ⌊√|S|⌋`, and runs in `O(baseCost * log k)` steps and
`≤ 3 * |S|` peak space. -/
private theorem markToGuessAux_invariant (fuel : ℕ) :
    ∀ {M : MDP S}, M.IsMarkovChain → ∀ {T : Set S}, T.Nonempty → M.IsContracting T →
      ∀ (baseCost : ℕ), M.mcNumLevels T < fuel →
      let res := markToGuessAux fuel M T baseCost
      Disjoint (↑res.marked : Set S) T ∧
        (M.makeSetAbsorbing (↑res.marked)).mcNumLevels (T ∪ ↑res.marked) ≤
          Nat.sqrt (Fintype.card S) ∧
        ((res.marked.card : ℝ) ≤
          if M.mcNumLevels T ≤ Nat.sqrt (Fintype.card S) then 0
          else 9 * Real.sqrt (Fintype.card S) -
            6 * (Fintype.card S : ℝ) / (M.mcNumLevels T : ℝ)) ∧
        res.steps ≤ baseCost * (6 * Nat.log 2 (M.mcNumLevels T + 1) + 1) ∧
        res.peakSpace ≤ 3 * Fintype.card S := by
  classical
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro M hMC T hNE hC baseCost hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      set k := M.mcNumLevels T with hk_def
      by_cases hk_le : k ≤ Nat.sqrt (Fintype.card S)
      · simp only [markToGuessAux, ← hk_def, hk_le, ↓reduceIte, Finset.coe_empty,
          Set.empty_disjoint, true_and, Set.union_empty, Finset.card_empty, Nat.cast_zero,
          le_refl, MDP.makeSetAbsorbing_empty]
        exact ⟨Nat.le_mul_of_pos_right baseCost (Nat.succ_pos _), by omega⟩
      · push Not at hk_le
        have hk_pos : 1 ≤ k := by omega
        set I := pickSmallMiddleLevel M T with hI_def
        set M' := M.makeSetAbsorbing (↑I) with hM'_def
        set T' := T ∪ ↑I with hT'_def
        obtain ⟨hI_card, hI_disj, hk'_le⟩ :
            ((I.card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ)) ∧
            Disjoint (↑I : Set S) T ∧ M'.mcNumLevels T' ≤ 2 * k / 3 :=
          pickSmallMiddleLevel_spec hMC hC hk_def.symm hk_pos
        have hMC' : M'.IsMarkovChain := hMC.makeSetAbsorbing (↑I)
        have hNE' : T'.Nonempty := hNE.mono Set.subset_union_left
        have hC' : M'.IsContracting T' := hC.makeSetAbsorbing (↑I)
        have hk'_lt : M'.mcNumLevels T' < fuel' := by omega
        have hrec := ih fuel' (Nat.lt_succ_self fuel') hMC' hNE' hC' baseCost hk'_lt
        rcases hrec with ⟨hrec_disj, hrec_lvls, hrec_card, hrec_steps, hrec_space⟩
        simp only [markToGuessAux, ← hk_def, not_le.mpr hk_le, ↓reduceIte]
        rw [← hI_def, ← hM'_def, ← hT'_def]
        set recRes := markToGuessAux fuel' M' T' baseCost
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.coe_union, Set.disjoint_union_left]
          exact ⟨hrec_disj.mono_right Set.subset_union_left, hI_disj⟩
        · rw [Finset.coe_union, Set.union_comm (↑recRes.marked : Set S) (↑I),
            ← Set.union_assoc, ← MDP.makeSetAbsorbing_union]
          exact hrec_lvls
        · have hunion_le : ((recRes.marked ∪ I).card : ℝ) ≤
              (recRes.marked.card : ℝ) + (I.card : ℝ) := by
            exact_mod_cast Finset.card_union_le recRes.marked I
          have hn_sqrt_lt : Real.sqrt (Fintype.card S) < (k : ℝ) := by
            have hk_ge_succ : Nat.sqrt (Fintype.card S) + 1 ≤ k := hk_le
            have hsq : Fintype.card S < k * k :=
              (Nat.lt_succ_sqrt (Fintype.card S)).trans_le (Nat.mul_le_mul hk_ge_succ hk_ge_succ)
            have hsq_real : (Fintype.card S : ℝ) < (k : ℝ) * (k : ℝ) := by exact_mod_cast hsq
            exact Real.sqrt_lt' (Nat.cast_pos.mpr hk_pos) |>.mpr (by nlinarith)
          have hring : 9 * (Fintype.card S : ℝ) / (k : ℝ) =
              3 * (Fintype.card S : ℝ) / (k : ℝ) + 6 * (Fintype.card S : ℝ) / (k : ℝ) := by ring
          by_cases hk'_small : M'.mcNumLevels T' ≤ Nat.sqrt (Fintype.card S)
          · rw [ite_eq_left hk'_small] at hrec_card
            have h1 : ((recRes.marked ∪ I).card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (k : ℝ) := by
              linarith
            have h9 : 9 * (Fintype.card S : ℝ) / (k : ℝ) ≤ 9 * Real.sqrt (Fintype.card S) := by
              have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
              rw [div_le_iff₀ hk_rpos]
              have hsq_eq : Real.sqrt (Fintype.card S) * Real.sqrt (Fintype.card S) =
                  (Fintype.card S : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
              nlinarith [Real.sqrt_nonneg (Fintype.card S)]
            linarith
          · rw [ite_eq_right hk'_small] at hrec_card
            push Not at hk'_small
            have hk'_pos : 1 ≤ M'.mcNumLevels T' := by omega
            have hdiv_ge : 9 * (Fintype.card S : ℝ) / (k : ℝ) ≤
                6 * (Fintype.card S : ℝ) / (M'.mcNumLevels T' : ℝ) := by
              have hmul_r : 3 * (M'.mcNumLevels T' : ℝ) ≤ 2 * (k : ℝ) := by
                exact_mod_cast (by omega : 3 * M'.mcNumLevels T' ≤ 2 * k)
              have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
              have hk'_rpos : (0 : ℝ) < (M'.mcNumLevels T' : ℝ) := Nat.cast_pos.mpr hk'_pos
              rw [div_le_div_iff₀ hk_rpos hk'_rpos]
              nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S)]
            linarith
        · have hS_pos : 1 ≤ Fintype.card S :=
            hNE.elim fun t _ ↦ Fintype.card_pos_iff.mpr ⟨t⟩
          have hk_ge2 : 2 ≤ k := by
            have : 1 ≤ Nat.sqrt (Fintype.card S) := Nat.sqrt_pos.mpr hS_pos
            omega
          by_cases hk'_le_sqrt : M'.mcNumLevels T' ≤ Nat.sqrt (Fintype.card S)
          · have hrec_base : recRes.steps = baseCost := by
              cases hfuel' : fuel' with
              | zero => omega
              | succ f'' => simp [recRes, markToGuessAux, hfuel', hk'_le_sqrt]
            rw [hrec_base]
            have hlog_pos : 1 ≤ Nat.log 2 (k + 1) := Nat.log_pos (by omega) (by omega)
            nlinarith
          · push Not at hk'_le_sqrt
            by_cases hlog_lt : Nat.log 2 (M'.mcNumLevels T' + 1) < Nat.log 2 (k + 1)
            · nlinarith
            · cases hfuel' : fuel' with
              | zero => omega
              | succ f'' =>
                have hk'_ge2 : 2 ≤ M'.mcNumLevels T' := by
                  have : 1 ≤ Nat.sqrt (Fintype.card S) := Nat.sqrt_pos.mpr hS_pos
                  omega
                have hk_ge3 : 3 ≤ k := by omega
                set I' := pickSmallMiddleLevel M' T' with hI'_def
                set M'' := M'.makeSetAbsorbing (↑I') with hM''_def
                set T'' := T' ∪ ↑I' with hT''_def
                obtain ⟨_, _, hk''_le⟩ :
                    ((I'.card : ℝ) ≤ 3 * (Fintype.card S : ℝ) / (M'.mcNumLevels T' : ℝ)) ∧
                    Disjoint (↑I' : Set S) T' ∧
                    M''.mcNumLevels T'' ≤ 2 * M'.mcNumLevels T' / 3 :=
                  pickSmallMiddleLevel_spec hMC' hC' rfl (by omega)
                have hMC'' : M''.IsMarkovChain := hMC'.makeSetAbsorbing (↑I')
                have hNE'' : T''.Nonempty := hNE'.mono Set.subset_union_left
                have hC'' : M''.IsContracting T'' := hC'.makeSetAbsorbing (↑I')
                have h2_mul : 2 * (M''.mcNumLevels T'' + 1) ≤ k + 1 := by omega
                have hlog2_lt : Nat.log 2 (M''.mcNumLevels T'' + 1) < Nat.log 2 (k + 1) := by
                  have hadd1 : Nat.log 2 (2 * (M''.mcNumLevels T'' + 1)) =
                      Nat.log 2 (M''.mcNumLevels T'' + 1) + 1 := by
                    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
                  have hmono := Nat.log_mono_right (b := 2) h2_mul
                  omega
                have hk''_lt : M''.mcNumLevels T'' < f'' := by omega
                have hrec2 := ih f'' (by omega) hMC'' hNE'' hC'' baseCost hk''_lt
                have hsteps'' := hrec2.2.2.2.1
                have hrec_unfold : recRes.steps =
                    (markToGuessAux f'' M'' T'' baseCost).steps + 2 * baseCost := by
                  simp [recRes, hfuel', markToGuessAux, not_le.mpr hk'_le_sqrt,
                    ← hI'_def, ← hM''_def, ← hT''_def]
                rw [hrec_unfold]
                nlinarith
        · refine max_le hrec_space ?_
          have hcard_u : (recRes.marked ∪ I).card ≤ Fintype.card S := Finset.card_le_univ _
          omega

/-- **Lemma 5 (`\label{Result: Preprocessing sizes}`, `main.tex:673–680`)**: given a contracting
Markov chain `M` with nonempty target set `T`, the set `I = markToGuess M T` returned by Algorithm 1
is disjoint from `T`, has size `|I| ≤ 9 * √|S|` (`|I| ∈ O(√|S|)`), and reduces `Guess(M, I)` to at
most `⌊√|S|⌋` levels. -/
theorem markToGuess_sizes {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hNE : T.Nonempty) (hC : M.IsContracting T) :
    let I := markToGuess M T
    Disjoint (↑I : Set S) T ∧
      (I.card : ℝ) ≤ 9 * Real.sqrt (Fintype.card S) ∧
      (M.makeSetAbsorbing (↑I)).mcNumLevels (T ∪ ↑I) ≤ Nat.sqrt (Fintype.card S) := by
  have hfuel : M.mcNumLevels T < Fintype.card S + 1 :=
    Nat.lt_succ_of_le (numLevels_le_card M.mcChain T)
  obtain ⟨hdisj, hlvls, hcard, _, _⟩ :=
    markToGuessAux_invariant (Fintype.card S + 1) hMC hNE hC
      (Fintype.card S + M.numEdges) hfuel
  refine ⟨hdisj, ?_, hlvls⟩
  dsimp only [markToGuess, markToGuessTrace]
  split_ifs at hcard with hk
  · exact hcard.trans (by positivity)
  · have hnn : 0 ≤ 6 * (Fintype.card S : ℝ) / (M.mcNumLevels T : ℝ) := by positivity
    linarith

/-- **Lemma 6 (`\label{Result: Preprocessing complexity}`, `main.tex:682–687`)**: Algorithm 1
(`markToGuessTrace M T`) computes `markToGuess M T` in `O((|S| + |E|) log |S|)` elementary graph
operations (`≤ (|S| + |E|) * (6 * log₂(|S| + 1) + 1)`) and linear working space (`≤ 3 * |S|`). -/
theorem markToGuess_complexity {M : MDP S} (hMC : M.IsMarkovChain) {T : Set S}
    (hNE : T.Nonempty) (hC : M.IsContracting T) :
    let tr := markToGuessTrace M T
    tr.marked = markToGuess M T ∧
      tr.steps ≤ (Fintype.card S + M.numEdges) * (6 * Nat.log 2 (Fintype.card S + 1) + 1) ∧
      tr.peakSpace ≤ 3 * Fintype.card S := by
  have hle : M.mcNumLevels T ≤ Fintype.card S := numLevels_le_card M.mcChain T
  obtain ⟨_, _, _, hsteps, hspace⟩ :=
    markToGuessAux_invariant (Fintype.card S + 1) hMC hNE hC
      (Fintype.card S + M.numEdges) (Nat.lt_succ_of_le hle)
  have hlog : Nat.log 2 (M.mcNumLevels T + 1) ≤ Nat.log 2 (Fintype.card S + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hle 1)
  exact ⟨rfl, hsteps.trans (Nat.mul_le_mul_left _ (by omega)), hspace⟩

end PreprocessingAndMarkToGuess

end Papers.arxiv_2505_06769
