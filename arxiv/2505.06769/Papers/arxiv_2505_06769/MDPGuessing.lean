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

public import Papers.arxiv_2505_06769.SubexponentialMC

/-!
# Section 4: Optimal-Strategy Levels and Reduced-MDP Encompassing Verification

This module formalizes Section 4 (`main.tex:812–875`) and the reduced-MDP verification foundations
of Section 5 (`main.tex:877–973`) of `arXiv:2505.06769` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Section 4 (Theoretical Guessing for MDPs)**: Definition 4 (`MDP.optLevelIndex`,
  `MDP.optNumLevels`), Property 1 (`\label{obs:above}`, `reach_vi_ge_inducedChain`,
  `ssp_vi_le_inducedChain`), Formalization Note 3 counterexample
  (`ssp_mdp_lower_vi_speed_counterexample`), Lemma (`\label{Result: VI Speed for MDPs}`,
  `mdp_vi_speed_reach`, `mdp_vi_speed_ssp_upper`), and Remark
  (`\label{Result: subexponential for MDPs}`, `mdp_subexponential_given_optimal_strategy`).
* **Reduced-MDP Encompassing Bounds**: reduced-MDP fixed points (`valReachReduced`,
  `valSSPReduced`), monotonicity, Lipschitzness, and encompassing bounds
  (`mdp_encompassing_lower_reach`, `mdp_encompassing_upper_reach`, `mdp_encompassing_lower_ssp`,
  `mdp_encompassing_upper_ssp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section Section4OptimalStrategyLevels

variable {S : Type*} [Fintype S]

/-- `σ` is an **optimal positional strategy** for Weighted Reachability (`main.tex:383`). -/
@[expose] def MDP.IsOptimalReachStrategy (P : MDP S) (obj : ReachObj P) (σ : P.Strategy) : Prop :=
  ∀ s : S, reachVal (P.inducedChain σ) obj.target obj.weight s = valReach P obj s

/-- `σ` is an **optimal positional strategy** for SSP (`main.tex:385`). -/
@[expose] def MDP.IsOptimalSSPStrategy (P : MDP S) (obj : SSPObj P) (σ : P.Strategy) : Prop :=
  ∀ s : S, sspVal (P.inducedChain σ) obj.target obj.weight s = valSSP P obj s

/-- **Definition 4 (`Levels in MDPs`, `main.tex:831–844`)**: level index of state `s` in the induced
Markov chain `P_σ` of an optimal positional strategy `σ`. -/
@[expose] def MDP.optLevelIndex (P : MDP S) (T : Set S) (σ : P.Strategy) (s : S) : ℕ :=
  levelIndex (P.inducedChain σ) T s

/-- **Definition 4 (`Levels in MDPs`, `main.tex:831–844`)**: number of levels `k` of `P_σ`. -/
@[expose] def MDP.optNumLevels (P : MDP S) (T : Set S) (σ : P.Strategy) : ℕ :=
  numLevels (P.inducedChain σ) T

/-- **Property 1 (`\label{obs:above}`, `main.tex:846–850`, Reachability)**: for every positional
strategy `σ` and initial vector `v₀`, Reachability VI iterates on `P` pointwise dominate those on
`P_σ`. -/
theorem reach_vi_ge_inducedChain (P : MDP S) (T : Set S) (w v₀ : S → ℝ) (σ : P.Strategy) :
    ∀ (n : ℕ) (s : S),
      (reachBellman (P.inducedChain σ) T w)^[n] v₀ s ≤ (reachBellmanMDP P T w)^[n] v₀ s
  | 0, _ => le_rfl
  | n + 1, s => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (affineBellman_mono (reach_vi_ge_inducedChain P T w v₀ σ n) s).trans
      (reachBellman_inducedChain_le_reachBellmanMDP P T w _ σ s)

/-- **Property 1 (Dual for SSP, `main.tex:846–850`)**: because SSP minimizes at decision states,
SSP VI iterates on `P` lie at or below those on `P_σ` for every positional strategy `σ`. -/
theorem ssp_vi_le_inducedChain (P : MDP S) (T : Set S) (w v₀ : S → ℝ) (σ : P.Strategy) :
    ∀ (n : ℕ) (s : S),
      (sspBellmanMDP P T w)^[n] v₀ s ≤ (sspBellman (P.inducedChain σ) T w)^[n] v₀ s
  | 0, _ => le_rfl
  | n + 1, s => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (sspBellmanMDP_mono (ssp_vi_le_inducedChain P T w v₀ σ n) s).trans
      (sspBellmanMDP_le_sspBellman_inducedChain P T w _ σ s)

/-- **Formalization Note 3 Counterexample (`main.tex:846–862`)**: for SSP (minimization at decision
states), the lower VI iterate `\underline{v}_{k t}` on a contracting 5-state MDP need not satisfy
`valSSP(s) - \underline{v}_{k t}(s) ≤ (1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * C`: here `k =
1`,
`i = 1`, `t = 1`, `δ_min = 1` give RHS `= 0`, whereas `valSSP(3) - \underline{v}_1(3) = 11 - 2 = 9`.
-/
theorem ssp_mdp_lower_vi_speed_counterexample :
    ∃ (P : MDP (Fin 5)) (obj : SSPObj P) (σStar : P.Strategy),
      P.IsContracting obj.target ∧
      P.IsOptimalSSPStrategy obj σStar ∧
      P.optNumLevels obj.target σStar = 1 ∧
      P.optLevelIndex obj.target σStar 3 = 1 ∧
      ∀ C : ℝ,
        (1 - P.minTransProb ^ 1) * (1 - P.minTransProb ^ 1) ^ (1 - 1) * C <
          valSSP P obj 3 -
            (sspBellmanMDP P obj.target obj.weight)^[1] (initialLowerSSP obj) 3 := by
  let P : MDP (Fin 5) :=
    { isProb := fun _ ↦ false
      edges := fun x ↦ match x with
        | 0 => {0}
        | 1 => {1}
        | 2 => {2}
        | 3 => {1, 4}
        | 4 => {1, 2}
      prob := fun x ↦ PMF.pure x
      edges_nonempty := fun x ↦ by fin_cases x <;> simp
      edges_prob_iff := fun _ hx ↦ by simp at hx }
  let T : Set (Fin 5) := {0, 1, 2}
  let obj : SSPObj P :=
    { target := T
      target_nonempty := ⟨0, Or.inl rfl⟩
      target_absorbing := fun s hs ↦ by
        rcases hs with rfl | rfl | rfl <;> simp [P]
      weight := fun x ↦ match x with
        | 0 => 1
        | 1 => 10
        | 2 => 20
        | 3 => 1
        | 4 => 1
      weight_pos := fun x ↦ by fin_cases x <;> norm_num }
  let σStar : P.Strategy :=
    { choose := fun x ↦ match x with
        | 0 => 0
        | 1 => 1
        | 2 => 2
        | 3 => 1
        | 4 => 1
      choose_mem := fun x _ ↦ by fin_cases x <;> simp [P]
      choose_prob := fun _ hx ↦ by simp [P] at hx }
  have hC : P.IsContracting T := by
    intro σ x
    fin_cases x
    · exact reachesSet_of_mem (Or.inl rfl)
    · exact reachesSet_of_mem (Or.inr (Or.inl rfl))
    · exact reachesSet_of_mem (Or.inr (Or.inr rfl))
    · have h3 : σ.choose 3 ∈ ({1, 4} : Set (Fin 5)) := σ.choose_mem 3 rfl
      rcases h3 with h31 | h34
      · exact ⟨1, by simp [T],
          Relation.ReflTransGen.single (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h31])⟩
      · have h34' : σ.choose 3 = 4 := h34
        have h4 : σ.choose 4 ∈ ({1, 2} : Set (Fin 5)) := σ.choose_mem 4 rfl
        rcases h4 with h41 | h42
        · refine ⟨1, by simp [T], Relation.ReflTransGen.head (b := 4)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h34']) ?_⟩
          exact Relation.ReflTransGen.single
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h41])
        · have h42' : σ.choose 4 = 2 := h42
          refine ⟨2, by simp [T], Relation.ReflTransGen.head (b := 4)
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h34']) ?_⟩
          exact Relation.ReflTransGen.single
            (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h42'])
    · have h4 : σ.choose 4 ∈ ({1, 2} : Set (Fin 5)) := σ.choose_mem 4 rfl
      rcases h4 with h41 | h42
      · exact ⟨1, by simp [T],
          Relation.ReflTransGen.single (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h41])⟩
      · have h42' : σ.choose 4 = 2 := h42
        exact ⟨2, by simp [T],
          Relation.ReflTransGen.single (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h42'])⟩
  -- Compute exact optimal vector `vOpt = (1, 10, 20, 11, 11)`.
  let vOpt : Fin 5 → ℝ := fun x ↦ match x with
    | 0 => 1
    | 1 => 10
    | 2 => 20
    | 3 => 11
    | 4 => 11
  have hvOpt_fix : sspBellmanMDP P T obj.weight vOpt = vOpt := by
    ext x
    fin_cases x
    · simp [T, obj, vOpt]
    · simp [T, obj, vOpt]
    · simp [T, obj, vOpt]
    · have hmin3 : P.minEdge vOpt 3 = 10 := by
        refine le_antisymm ?_ ?_
        · simpa [vOpt] using P.minEdge_le vOpt (s := 3) (s' := 1) (by simp [P])
        · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_minEdge vOpt 3
          rw [← heq]
          rcases (by simpa [P] using hs' : s' = 1 ∨ s' = 4) with rfl | rfl <;> norm_num [vOpt]
      simp [T, P, hmin3, obj, vOpt]
      norm_num
    · have hmin4 : P.minEdge vOpt 4 = 10 := by
        refine le_antisymm ?_ ?_
        · simpa [vOpt] using P.minEdge_le vOpt (s := 4) (s' := 1) (by simp [P])
        · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_minEdge vOpt 4
          rw [← heq]
          rcases (by simpa [P] using hs' : s' = 1 ∨ s' = 2) with rfl | rfl <;> norm_num [vOpt]
      simp [T, P, hmin4, obj, vOpt]
      norm_num
  have hval_eq : valSSP P obj = vOpt :=
    ((valSSP_isFixedPt_and_optimalStrategy hC).2.1 vOpt hvOpt_fix).symm
  have hσ_fix : sspBellman (P.inducedChain σStar) T obj.weight vOpt = vOpt := by
    ext x
    fin_cases x
    · simp [T, obj, vOpt]
    · simp [T, obj, vOpt]
    · simp [T, obj, vOpt]
    · dsimp only
      rw [sspBellman_of_notMem _ _ _ (by simp [T]),
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb σStar rfl)]
      norm_num [σStar, obj, vOpt]
    · dsimp only
      rw [sspBellman_of_notMem _ _ _ (by simp [T]),
        expectStep_of_eq_pure (P.inducedChain_of_not_isProb σStar rfl)]
      norm_num [σStar, obj, vOpt]
  have hOpt : P.IsOptimalSSPStrategy obj σStar := by
    intro s
    rw [hval_eq]
    exact congrFun (affineBellman_fixedPt_unique (hC σStar) hσ_fix).symm s
  have hlvl : ∀ x : Fin 5, levelIndex (P.inducedChain σStar) T x = if x = 3 ∨
    x = 4 then 1 else 0 := by
    intro x
    fin_cases x
    · exact (levelIndex_eq_zero_iff_of_allReachSet (hC σStar) 0).mpr (by simp [T])
    · exact (levelIndex_eq_zero_iff_of_allReachSet (hC σStar) 1).mpr (by simp [T])
    · exact (levelIndex_eq_zero_iff_of_allReachSet (hC σStar) 2).mpr (by simp [T])
    · change levelIndex (P.inducedChain σStar) T 3 =
        if (3 : Fin 5) = 3 ∨ (3 : Fin 5) = 4 then 1 else 0
      simp only [true_or, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · exact levelIndex_le_of_reachInSteps (P.inducedChain σStar) T
          (Or.inr ⟨1, by rw [P.inducedChain_of_not_isProb σStar rfl]; simp [σStar],
            Or.inl (by simp [T])⟩)
      · by_contra! h0
        have := (levelIndex_eq_zero_iff_of_allReachSet (hC σStar) 3).mp (by omega)
        simp [T] at this
    · change levelIndex (P.inducedChain σStar) T 4 =
        if (4 : Fin 5) = 3 ∨ (4 : Fin 5) = 4 then 1 else 0
      simp only [or_true, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · exact levelIndex_le_of_reachInSteps (P.inducedChain σStar) T
          (Or.inr ⟨1, by rw [P.inducedChain_of_not_isProb σStar rfl]; simp [σStar],
            Or.inl (by simp [T])⟩)
      · by_contra! h0
        have := (levelIndex_eq_zero_iff_of_allReachSet (hC σStar) 4).mp (by omega)
        simp [T] at this
  have hk1 : P.optNumLevels T σStar = 1 := by
    refine le_antisymm ?_ ?_
    · rw [MDP.optNumLevels, numLevels_le_iff]
      intro x; rw [hlvl x]; split_ifs <;> omega
    · simpa [MDP.optNumLevels, hlvl 3] using levelIndex_le_numLevels (P.inducedChain σStar) T 3
  have hminP : P.minTransProb = 1 :=
    MDP.minTransProb_eq_one_of_forall_not_isProb fun _ ↦ rfl
  have hwMin : obj.wMin = 1 :=
    le_antisymm (obj.wMin_le_weight_of_mem (s := 0) (by simp [obj, T]))
      (obj.le_wMin_of_forall_ge fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> norm_num [obj])
  have hl1_3 : (sspBellmanMDP P T obj.weight)^[1] (initialLowerSSP obj) 3 = 2 := by
    have hmin_l0 : P.minEdge (initialLowerSSP obj) 3 = 1 := by
      refine le_antisymm ?_ ?_
      · have hle4 := P.minEdge_le (initialLowerSSP obj) (s := 3) (s' := 4) (by simp [P])
        simpa [obj, T, hwMin] using hle4
      · obtain ⟨s', hs', heq⟩ := P.exists_mem_edges_eq_minEdge (initialLowerSSP obj) 3
        rw [← heq]
        rcases (by simpa [P] using hs' : s' = 1 ∨ s' = 4) with rfl | rfl <;>
          simp [T, obj, hwMin]
    simp [T, P, hmin_l0, obj]
    norm_num
  refine ⟨P, obj, σStar, hC, hOpt, hk1, hlvl 3, fun C ↦ ?_⟩
  rw [hminP, hval_eq]
  change (1 - 1 ^ 1) * (1 - 1 ^ 1) ^ (1 - 1) * C <
    vOpt 3 - (sspBellmanMDP P T obj.weight)^[1] (initialLowerSSP obj) 3
  rw [hl1_3]
  norm_num [vOpt]

/-- **Lemma (`\label{Result: VI Speed for MDPs}`, `main.tex:853–862`, Reachability)**:
given a contracting MDP `P`, Reachability objective `obj`, and an optimal positional strategy
`σStar` inducing `k = P.optNumLevels obj.target σStar` levels, after `k * t` (`t ≥ 1`) Bellman
updates from `initialLowerReach obj`, every state `s` at level `i` in `P_{σStar}` satisfies
`l_{k t} s ≤ valReach P obj s` and
`valReach P obj s - l_{k t} s ≤ (1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * obj.wMax`. -/
theorem mdp_vi_speed_reach {P : MDP S} {obj : ReachObj P} (hC : P.IsContracting obj.target)
    {σStar : P.Strategy} (hOpt : P.IsOptimalReachStrategy obj σStar) {t : ℕ} (ht : 1 ≤ t)
    {i : ℕ} {s : S} (hi : P.optLevelIndex obj.target σStar s = i) :
    let k := P.optNumLevels obj.target σStar
    let l_kt := (reachBellmanMDP P obj.target obj.weight)^[k * t] (initialLowerReach obj)
    l_kt s ≤ valReach P obj s ∧
      valReach P obj s - l_kt s ≤
        (1 - P.minTransProb ^ i) * (1 - P.minTransProb ^ k) ^ (t - 1) * obj.wMax := by
  intro k l_kt
  have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
  have hl_le_val : l_kt s ≤ valReach P obj s := by
    have hall : ∀ (n : ℕ) (x : S),
        (reachBellmanMDP P obj.target obj.weight)^[n] (initialLowerReach obj) x ≤
          (reachBellmanMDP P obj.target obj.weight)^[n] (valReach P obj) x := by
      intro n
      induction n with
      | zero => exact fun x ↦ (initialReach_brackets_val hC x).1
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact reachBellmanMDP_mono ih x
    exact (hall (k * t) s).trans_eq (congrFun (Function.IsFixedPt.iterate hfix (k * t)) s)
  refine ⟨hl_le_val, ?_⟩
  let M := P.induceMC σStar
  let objM := obj.induceMC σStar
  have hMC : M.IsMarkovChain := P.isMarkovChain_induceMC σStar
  have hCM : M.IsContracting objM.target := hC.induceMC σStar
  have hk_eq : M.mcNumLevels objM.target = k := by
    change numLevels (P.induceMC σStar).mcChain obj.target =
      numLevels (P.inducedChain σStar) obj.target
    rw [P.mcChain_induceMC σStar]
  have hi_eq : M.mcLevelIndex objM.target s = i := by
    change levelIndex (P.induceMC σStar).mcChain obj.target s = i
    rw [P.mcChain_induceMC σStar]
    exact hi
  obtain ⟨_, hu_M, hgap_M⟩ := levels_vi_reach hMC (obj := objM) hCM ht hi_eq
  have hval_M : valReach M objM s = valReach P obj s := by
    rw [valReach_eq_reachVal_of_isMarkovChain hMC, P.mcChain_induceMC σStar]
    exact hOpt s
  have hfn : reachBellmanMDP M objM.target objM.weight =
      reachBellman (P.inducedChain σStar) obj.target obj.weight := by
    ext v y; rw [reachBellmanMDP_eq_reachBellman hMC, P.mcChain_induceMC σStar]; simp [objM]
  have hl_dom : (reachBellmanMDP M objM.target objM.weight)^[M.mcNumLevels objM.target * t]
      (initialLowerReach objM) s ≤ l_kt s := by
    rw [hfn, hk_eq, show initialLowerReach objM = initialLowerReach obj by simp [objM]]
    exact reach_vi_ge_inducedChain P obj.target obj.weight (initialLowerReach obj) σStar (k * t) s
  rw [hval_M] at hu_M
  rw [hk_eq] at hu_M hl_dom
  simp only [hk_eq, objM, ReachObj.induceMC_wMax, M, MDP.minTransProb_induceMC] at hgap_M
  linarith

/-- **Lemma (`\label{Result: VI Speed for MDPs}`, `main.tex:853–862`, SSP Repaired Upper Dual)**:
given a contracting MDP `P`, SSP objective `obj`, and an optimal positional strategy `σStar`
inducing `k = P.optNumLevels obj.target σStar` levels, after `k * t` (`t ≥ 1`) Bellman updates from
`initialUpperSSP P obj k`, every state `s` at level `i` in `P_{σStar}` satisfies
`valSSP P obj s ≤ u_{k t} s` and
`u_{k t} s - valSSP P obj s ≤ (1 - δ_min ^ i) * (1 - δ_min ^ k) ^ (t - 1) * C`. -/
theorem mdp_vi_speed_ssp_upper {P : MDP S} {obj : SSPObj P} (hC : P.IsContracting obj.target)
    {σStar : P.Strategy} (hOpt : P.IsOptimalSSPStrategy obj σStar) {t : ℕ} (ht : 1 ≤ t)
    {i : ℕ} {s : S} (hi : P.optLevelIndex obj.target σStar s = i) :
    let k := P.optNumLevels obj.target σStar
    let C := obj.wMax * ((k : ℝ) + 1) / P.minTransProb ^ k
    let u_kt := (sspBellmanMDP P obj.target obj.weight)^[k * t] (initialUpperSSP P obj k)
    valSSP P obj s ≤ u_kt s ∧
      u_kt s - valSSP P obj s ≤
        (1 - P.minTransProb ^ i) * (1 - P.minTransProb ^ k) ^ (t - 1) * C := by
  intro k C u_kt
  let M := P.induceMC σStar
  let objM := obj.induceMC σStar
  have hMC : M.IsMarkovChain := P.isMarkovChain_induceMC σStar
  have hCM : M.IsContracting objM.target := hC.induceMC σStar
  have hk_eq : M.mcNumLevels objM.target = k := by
    change numLevels (P.induceMC σStar).mcChain obj.target =
      numLevels (P.inducedChain σStar) obj.target
    rw [P.mcChain_induceMC σStar]
  have hi_eq : M.mcLevelIndex objM.target s = i := by
    change levelIndex (P.induceMC σStar).mcChain obj.target s = i
    rw [P.mcChain_induceMC σStar]
    exact hi
  have hval_le_u0 : ∀ x, valSSP P obj x ≤ initialUpperSSP P obj k x := fun x ↦ by
    have hM_br := (initialSSP_brackets_val hMC (obj := objM) hCM x).2
    have hvM : valSSP M objM x = valSSP P obj x := by
      rw [valSSP_eq_sspVal_of_isMarkovChain hMC, P.mcChain_induceMC σStar]
      exact hOpt x
    have hu0_eq : initialUpperSSP M objM (M.mcNumLevels objM.target) x =
        initialUpperSSP P obj k x := by
      rw [hk_eq]
      exact congrFun (initialUpperSSP_induceMC obj σStar k) x
    rwa [hvM, hu0_eq] at hM_br
  have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
  have hval_le_ukt : valSSP P obj s ≤ u_kt s := by
    have hall : ∀ (n : ℕ) (x : S),
        (sspBellmanMDP P obj.target obj.weight)^[n] (valSSP P obj) x ≤
          (sspBellmanMDP P obj.target obj.weight)^[n] (initialUpperSSP P obj k) x := by
      intro n
      induction n with
      | zero => exact hval_le_u0
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact sspBellmanMDP_mono ih x
    exact (congrFun (Function.IsFixedPt.iterate hfix (k * t)) s).symm.trans_le (hall (k * t) s)
  refine ⟨hval_le_ukt, ?_⟩
  obtain ⟨hl_M, _, hgap_M⟩ := levels_vi_ssp hMC (obj := objM) hCM ht hi_eq
  have hvM : valSSP M objM s = valSSP P obj s := by
    rw [valSSP_eq_sspVal_of_isMarkovChain hMC, P.mcChain_induceMC σStar]
    exact hOpt s
  have hfn : sspBellmanMDP M objM.target objM.weight =
      sspBellman (P.inducedChain σStar) obj.target obj.weight := by
    ext v y; rw [sspBellmanMDP_eq_sspBellman hMC, P.mcChain_induceMC σStar]; simp [objM]
  have hu_dom : u_kt s ≤ (sspBellmanMDP M objM.target objM.weight)^[M.mcNumLevels objM.target * t]
      (initialUpperSSP M objM (M.mcNumLevels objM.target)) s := by
    rw [hfn, hk_eq, show initialUpperSSP M objM k = initialUpperSSP P obj k by simp [M, objM]]
    exact ssp_vi_le_inducedChain P obj.target obj.weight (initialUpperSSP P obj k) σStar (k * t) s
  rw [hvM] at hl_M
  rw [hk_eq] at hl_M hu_dom
  simp only [hk_eq, objM, SSPObj.induceMC_wMax, M, MDP.minTransProb_induceMC] at hgap_M
  exact (by linarith : u_kt s - valSSP P obj s ≤ _).trans hgap_M

/-- **Remark (`\label{Result: subexponential for MDPs}`, `main.tex:864–875`)**:
given a contracting MDP `P` with Reachability objective `obj` and an optimal positional strategy
`σStar`, running Algorithm 1 (`markToGuess`) on `P_{σStar}` yields a guessing set `I` of size
`|I| ≤ 9 √|S|` reducing `P_{σStar}` to `≤ ⌊√|S|⌋` levels, and Algorithm 2 on `(P_{σStar}, I)`
computes an `ε`-approximation of the MDP value `valReach P obj` in `2^{\widetilde{O}(\sqrt{|S|})}`
Bellman updates. -/
theorem mdp_subexponential_given_optimal_strategy {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) {σStar : P.Strategy}
    (hOpt : P.IsOptimalReachStrategy obj σStar) {ε : ℝ} (hε : 0 < ε) :
    let M := P.induceMC σStar
    let objM := obj.induceMC σStar
    let I := markToGuess M obj.target
    let res := guessingVISolveReach M objM ε
    let N := Fintype.card S
    let L := reachLogFactor N obj.wMax P.minTransProb ε
    (I.card : ℝ) ≤ 9 * Real.sqrt N ∧
      (M.makeSetAbsorbing (↑I)).mcNumLevels (obj.target ∪ ↑I) ≤ Nat.sqrt N ∧
      (∀ s, res.lower s ≤ valReach P obj s ∧ valReach P obj s ≤ res.upper s) ∧
      ‖res.upper - res.lower‖ ≤ ε ∧
      IsEpsApprox res.lower (valReach P obj) ε ∧
      (res.bellmanUpdates : ℝ) ≤
        2 * (N : ℝ) * ((Real.sqrt N + 1) / P.minTransProb ^ Nat.sqrt N) *
          ((9 * Real.sqrt N + 1) * L) ^ (Nat.floor (9 * Real.sqrt N) + 1) := by
  intro M objM I res N L
  have hMC : M.IsMarkovChain := P.isMarkovChain_induceMC σStar
  have hCM : M.IsContracting objM.target := hC.induceMC σStar
  obtain ⟨_, hI_card, hk_le⟩ := markToGuess_sizes hMC objM.target_nonempty hCM
  obtain ⟨_, _, hbr, herr, happrox, _, hupd⟩ :=
    subexponential_mc_reach hMC (obj := objM) hCM hε
  have hval_eq : valReach M objM = valReach P obj := by
    ext s
    rw [valReach_eq_reachVal_of_isMarkovChain hMC, P.mcChain_induceMC σStar]
    exact hOpt s
  rw [hval_eq] at hbr happrox
  simp only [objM, ReachObj.induceMC_target] at hI_card hk_le
  simp only [objM, ReachObj.induceMC_wMax, M, MDP.minTransProb_induceMC] at hupd
  exact ⟨hI_card, hk_le, hbr, herr, happrox, hupd⟩

end Section4OptimalStrategyLevels

section ReducedMDPEncompassing

variable {S : Type*} [Fintype S]

/-- Unique Bellman fixed point of the reduced MDP `P[s = γ]` for Reachability (defined for all
`γ : ℝ`, agreeing with `valReach (P.makeAbsorbing s) (obj.makeAbsorbing s γ)` when `0 ≤ γ`). -/
@[expose] def valReachReduced (P : MDP S) {T : Set S} (hC : P.IsContracting T) (w : S → ℝ) (s : S)
    (γ : ℝ) : S → ℝ :=
  let w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)
  (contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s) w_γ).fixedPoint
    ((reachBellmanMDP (P.makeAbsorbing s) (insert s T) w_γ)^[Fintype.card S + 1])

/-- Unique Bellman fixed point of the reduced MDP `P[s = γ]` for SSP (defined for all `γ : ℝ`,
agreeing with `valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ)` when `0 < γ`). -/
@[expose] def valSSPReduced (P : MDP S) {T : Set S} (hC : P.IsContracting T) (w : S → ℝ) (s : S)
    (γ : ℝ) : S → ℝ :=
  let w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y)
  (contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s) w_γ).fixedPoint
    ((sspBellmanMDP (P.makeAbsorbing s) (insert s T) w_γ)^[Fintype.card S + 1])

/-- `valReachReduced` is a fixed point of the reduced Reachability Bellman operator. -/
theorem valReachReduced_isFixedPt {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) (s : S) (γ : ℝ) :
    reachBellmanMDP (P.makeAbsorbing s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y))
        (valReachReduced P hC w s γ) =
      valReachReduced P hC w s γ :=
  (contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s) _).isFixedPt_fixedPoint_iterate

/-- `valSSPReduced` is a fixed point of the reduced SSP Bellman operator. -/
theorem valSSPReduced_isFixedPt {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) (s : S) (γ : ℝ) :
    sspBellmanMDP (P.makeAbsorbing s) (insert s T)
        (fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (w y))
        (valSSPReduced P hC w s γ) =
      valSSPReduced P hC w s γ :=
  (contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s) _).isFixedPt_fixedPoint_iterate

/-- For `0 ≤ γ`, `valReachReduced` coincides with `valReach` on the reduced MDP. -/
theorem valReachReduced_eq_valReach {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) (s : S) {γ : ℝ} (hγ : 0 ≤ γ) :
    valReachReduced P hC obj.weight s γ =
      valReach (P.makeAbsorbing s) (obj.makeAbsorbing s γ) := by
  have hw : (obj.makeAbsorbing s γ).weight =
      fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y) := by
    ext y; by_cases hys : y = s <;> simp [hys, max_eq_right hγ]
  have hfix := (valReach_isFixedPt_and_optimalStrategy (hC.makeAbsorbing s)
    (obj := obj.makeAbsorbing s γ)).1
  rw [hw] at hfix
  exact ((contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s) _).fixedPoint_unique
    (Function.IsFixedPt.iterate hfix (Fintype.card S + 1))).symm

/-- For `0 < γ`, `valSSPReduced` coincides with `valSSP` on the reduced MDP. -/
theorem valSSPReduced_eq_valSSP {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) (s : S) {γ : ℝ} (hγ : 0 < γ) :
    valSSPReduced P hC obj.weight s γ =
      valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ) := by
  have hw : (obj.makeAbsorbing s γ).weight =
      fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y) := by
    ext y; by_cases hys : y = s <;> simp [hys, hγ]
  have hfix := (valSSP_isFixedPt_and_optimalStrategy (hC.makeAbsorbing s)
    (obj := obj.makeAbsorbing s γ)).1
  rw [hw] at hfix
  exact ((contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s) _).fixedPoint_unique
    (Function.IsFixedPt.iterate hfix (Fintype.card S + 1))).symm

/-- Substituting `γ = valReach P obj s` into `valReachReduced` recovers `valReach P obj`. -/
theorem valReachReduced_self {P : MDP S} {obj : ReachObj P} (hC : P.IsContracting obj.target)
    (s : S) :
    valReachReduced P hC obj.weight s (valReach P obj s) = valReach P obj := by
  symm
  have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
  refine (contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s) _).fixedPoint_unique
    (Function.IsFixedPt.iterate (funext fun x ↦ ?_) (Fintype.card S + 1))
  by_cases hxs : x = s
  · subst hxs; simp
  · by_cases hxT : x ∈ obj.target
    · have hins : x ∈ insert s obj.target := Set.mem_insert_of_mem s hxT
      have hv_x : valReach P obj x = obj.weight x := by
        rw [← hfix]; simp [hxT]
      simp [hins, hxs, hv_x]
    · have hnins : x ∉ insert s obj.target := fun h ↦ h.elim hxs hxT
      rw [reachBellmanMDP_congr_of_notMem (P₁ := P.makeAbsorbing s) (P₂ := P)
          (w₁ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) (valReach P obj s)
            (obj.weight y)) (w₂ := obj.weight)
          hnins hxT (by simp [hxs]) (by simp [hxs]) (by simp [hxs]), hfix]

/-- Substituting `γ = valSSP P obj s` into `valSSPReduced` recovers `valSSP P obj`. -/
theorem valSSPReduced_self {P : MDP S} {obj : SSPObj P} (hC : P.IsContracting obj.target)
    (s : S) :
    valSSPReduced P hC obj.weight s (valSSP P obj s) = valSSP P obj := by
  symm
  have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
  refine (contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s) _).fixedPoint_unique
    (Function.IsFixedPt.iterate (funext fun x ↦ ?_) (Fintype.card S + 1))
  by_cases hxs : x = s
  · subst hxs; simp
  · by_cases hxT : x ∈ obj.target
    · have hins : x ∈ insert s obj.target := Set.mem_insert_of_mem s hxT
      have hv_x : valSSP P obj x = obj.weight x := by
        rw [← hfix]; simp [hxT]
      simp [hins, hxs, hv_x]
    · have hnins : x ∉ insert s obj.target := fun h ↦ h.elim hxs hxT
      rw [sspBellmanMDP_congr_of_notMem (P₁ := P.makeAbsorbing s) (P₂ := P)
          (w₁ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) (valSSP P obj s)
            (obj.weight y)) (w₂ := obj.weight)
          hnins hxT (by simp [hxs]) (by simp [hxs]) (by simp [hxs]) (by simp [hxs]), hfix]

/-- `1`-Lipschitzness of `γ ↦ valReachReduced P hC w s γ` in sup-norm. -/
theorem norm_valReachReduced_sub_le {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) (s : S) (γ₁ γ₂ : ℝ) :
    ‖valReachReduced P hC w s γ₁ - valReachReduced P hC w s γ₂‖ ≤ |γ₁ - γ₂| := by
  set v₁ := valReachReduced P hC w s γ₁
  set v₂ := valReachReduced P hC w s γ₂
  set w₁ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₁ (w y)
  set w₂ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₂ (w y)
  set B₁ := reachBellmanMDP (P.makeAbsorbing s) (insert s T) w₁
  set B₂ := reachBellmanMDP (P.makeAbsorbing s) (insert s T) w₂
  have hv₂ : B₂ v₂ = v₂ := valReachReduced_isFixedPt hC w s γ₂
  -- Show by induction on `n` that `‖B₁^[n] v₂ - v₂‖ ≤ |γ₁ - γ₂|`, then pass to the limit `v₁`!
  have hstep1 : ∀ u : S → ℝ, ‖B₁ u - B₂ u‖ ≤ |γ₁ - γ₂| := fun u ↦ by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro x
    by_cases hx : x ∈ insert s T
    · by_cases hxs : x = s
      · subst hxs; simp [B₁, B₂, w₁, w₂]
      · rcases hx with rfl | hxT
        · exact absurd rfl hxs
        · simp [B₁, B₂, hxT, w₁, w₂, hxs]
    · dsimp only [Pi.sub_apply, B₁, B₂]
      rw [reachBellmanMDP_congr_of_notMem (w₁ := w₁) (w₂ := w₂) hx hx rfl rfl rfl]
      simp
  have hiter : ∀ n : ℕ, ‖B₁^[n] v₂ - v₂‖ ≤ |γ₁ - γ₂| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmax : ∀ x, |B₁ (B₁^[n] v₂) x - v₂ x| ≤ |γ₁ - γ₂| := fun x ↦ by
        have hv₂x : v₂ x = B₂ v₂ x := (congrFun hv₂ x).symm
        rw [hv₂x]
        by_cases hx : x ∈ insert s T
        · have := (norm_le_pi_norm _ x).trans (hstep1 (B₁^[n] v₂))
          have h2 : B₂ (B₁^[n] v₂) x = B₂ v₂ x := by simp [B₂, hx]
          rw [Pi.sub_apply, Real.norm_eq_abs, h2] at this
          exact this
        · have heq : B₁ (B₁^[n] v₂) x = B₂ (B₁^[n] v₂) x :=
            reachBellmanMDP_congr_of_notMem hx hx rfl rfl rfl
          rw [heq]
          exact (norm_le_pi_norm (B₂ (B₁^[n] v₂) - B₂ v₂) x).trans
            ((norm_reachBellmanMDP_sub_le _ _ _ _ _).trans ih)
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro x; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hmax x
  set N := Fintype.card S + 1
  have htend : Filter.Tendsto (fun m ↦ (B₁^[N])^[m] v₂ - v₂) Filter.atTop (𝓝 (v₁ - v₂)) :=
    ((contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s) w₁).tendsto_iterate_fixedPoint
      v₂).sub tendsto_const_nhds
  exact le_of_tendsto htend.norm (Filter.Eventually.of_forall fun m ↦ by
    rw [← Function.iterate_mul]; exact hiter (N * m))

/-- `1`-Lipschitzness of `γ ↦ valSSPReduced P hC w s γ` in sup-norm. -/
theorem norm_valSSPReduced_sub_le {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (w : S → ℝ) (s : S) (γ₁ γ₂ : ℝ) :
    ‖valSSPReduced P hC w s γ₁ - valSSPReduced P hC w s γ₂‖ ≤ |γ₁ - γ₂| := by
  set v₁ := valSSPReduced P hC w s γ₁
  set v₂ := valSSPReduced P hC w s γ₂
  set w₁ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₁ (w y)
  set w₂ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ₂ (w y)
  set B₁ := sspBellmanMDP (P.makeAbsorbing s) (insert s T) w₁
  set B₂ := sspBellmanMDP (P.makeAbsorbing s) (insert s T) w₂
  have hv₂ : B₂ v₂ = v₂ := valSSPReduced_isFixedPt hC w s γ₂
  have hiter : ∀ n : ℕ, ‖B₁^[n] v₂ - v₂‖ ≤ |γ₁ - γ₂| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro x
      have hv₂x : v₂ x = B₂ v₂ x := (congrFun hv₂ x).symm
      rw [Pi.sub_apply, Real.norm_eq_abs, hv₂x]
      by_cases hx : x ∈ insert s T
      · by_cases hxs : x = s
        · subst hxs; simp [B₁, B₂, w₁, w₂]
        · rcases hx with rfl | hxT
          · exact absurd rfl hxs
          · simp [B₁, B₂, hxT, w₁, w₂, hxs]
      · have hxs : x ≠ s := fun h ↦ hx (h ▸ Set.mem_insert s T)
        have heq : B₁ (B₁^[n] v₂) x = B₂ (B₁^[n] v₂) x :=
          sspBellmanMDP_congr_of_notMem hx hx (by simp [w₁, w₂, hxs]) rfl rfl rfl
        rw [heq]
        exact (norm_le_pi_norm (B₂ (B₁^[n] v₂) - B₂ v₂) x).trans
          ((norm_sspBellmanMDP_sub_le _ _ _ _ _).trans ih)
  set N := Fintype.card S + 1
  have htend : Filter.Tendsto (fun m ↦ (B₁^[N])^[m] v₂ - v₂) Filter.atTop (𝓝 (v₁ - v₂)) :=
    ((contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s) w₁).tendsto_iterate_fixedPoint
      v₂).sub tendsto_const_nhds
  exact le_of_tendsto htend.norm (Filter.Eventually.of_forall fun m ↦ by
    rw [← Function.iterate_mul]; exact hiter (N * m))

/-- **MDP Encompassing Verification (Reachability, Lower Bound)**: if `f ≤ valReachReduced P hC w s
γ`
and `reachBellmanMDP P T w f s + δ_min ^ |S| * ε > γ` (`ε ≥ 0`), then `valReach P obj s > γ - ε`. -/
theorem mdp_encompassing_lower_reach {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ valReachReduced P hC obj.weight s γ x) {ε : ℝ} (hε : 0 ≤ ε)
    (hgt : reachBellmanMDP P obj.target obj.weight f s +
      P.minTransProb ^ Fintype.card S * ε > γ) :
    valReach P obj s > γ - ε := by
  classical
  set v_γ := valReachReduced P hC obj.weight s γ
  set w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)
  let σ_red := reachGreedyStrategy (P.makeAbsorbing s) v_γ
  let σ_top := reachGreedyStrategy P v_γ
  let σ₁ : P.Strategy := MDP.Strategy.spliceAt s σ_top σ_red
  have hred_chain : reduceChain (P.inducedChain σ₁) s =
      (P.makeAbsorbing s).inducedChain σ_red :=
    MDP.reduceChain_inducedChain_spliceAt s σ_top σ_red
  have hv_γ_eq : v_γ = reachVal (reduceChain (P.inducedChain σ₁) s) (insert s obj.target) w_γ := by
    refine affineBellman_fixedPt_unique ((hC σ₁).insert_reduceChain s) ?_
    rw [hred_chain]
    ext x
    change reachBellman ((P.makeAbsorbing s).inducedChain σ_red) (insert s obj.target) w_γ v_γ x =
      v_γ x
    rw [reachBellman_reachGreedyStrategy]
    exact congrFun (valReachReduced_isFixedPt hC obj.weight s γ) x
  have htop_eq : reachBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s =
      reachBellmanMDP P obj.target obj.weight v_γ s := by
    have hrow : P.inducedChain σ₁ s = P.inducedChain σ_top s :=
      MDP.inducedChain_spliceAt_self s σ_top σ_red
    by_cases hsT : s ∈ obj.target
    · simp [hsT]
    · rw [reachBellman_of_notMem _ _ _ hsT, expectStep_congr_row hrow,
        ← reachBellman_of_notMem _ _ _ hsT, reachBellman_reachGreedyStrategy]
  have hmono := reachBellmanMDP_mono (P := P) (T := obj.target) (w := obj.weight) hf s
  have hval_ge : reachVal (P.inducedChain σ₁) obj.target obj.weight s ≤ valReach P obj s :=
    Finset.le_sup' (fun σ : P.Strategy ↦ reachVal (P.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ σ₁)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have h1 : reachBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s > γ := by
      linarith
    rw [hv_γ_eq] at h1
    have hgt1 := (gt_iff_affineBellman_insert_gt (hC σ₁) obj.weight 0 s γ).mp h1
    linarith
  · have hpow_le : P.minTransProb ^ Fintype.card S ≤
        (minPosProb (P.inducedChain σ₁)) ^ Fintype.card S :=
      pow_le_pow_left₀ P.minTransProb_pos.le (P.minTransProb_le_minPosProb_inducedChain σ₁) _
    have h1 : reachBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s +
        (minPosProb (P.inducedChain σ₁)) ^ Fintype.card S * ε > γ := by nlinarith
    have hgt1 := affineBellman_encompassing_lower (hC σ₁) obj.weight 0 s γ
      (fun x ↦ le_of_eq (congrFun hv_γ_eq x)) hε_pos h1
    linarith

/-- **MDP Encompassing Verification (Reachability, Upper Bound)**: if `valReachReduced P hC w s γ ≤
u`
and `reachBellmanMDP P T w u s - δ_min ^ |S| * ε < γ` (`ε ≥ 0`), then `valReach P obj s < γ + ε`. -/
theorem mdp_encompassing_upper_reach {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, valReachReduced P hC obj.weight s γ x ≤ u x) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : reachBellmanMDP P obj.target obj.weight u s -
      P.minTransProb ^ Fintype.card S * ε < γ) :
    valReach P obj s < γ + ε := by
  classical
  obtain ⟨_, _, σStar, hσStar⟩ := valReach_isFixedPt_and_optimalStrategy hC
  set v_γ := valReachReduced P hC obj.weight s γ
  set w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)
  let σStar_red : (P.makeAbsorbing s).Strategy := σStar.makeAbsorbing s
  have hred_eq : reduceChain (P.inducedChain σStar) s =
      (P.makeAbsorbing s).inducedChain σStar_red :=
    (MDP.inducedChain_strategy_makeAbsorbing σStar s).symm
  have hv_super : ∀ x, reachVal (reduceChain (P.inducedChain σStar) s) (insert s obj.target) w_γ x ≤
      u x := fun x ↦ by
    refine (affineBellmanVal_le_of_affineBellman_le ((hC σStar).insert_reduceChain s)
      (u := v_γ) (fun y ↦ ?_) x).trans (hu x)
    rw [hred_eq]
    exact (reachBellman_inducedChain_le_reachBellmanMDP (P.makeAbsorbing s)
      (insert s obj.target) w_γ v_γ σStar_red y).trans_eq
      (congrFun (valReachReduced_isFixedPt hC obj.weight s γ) y)
  have hle_top := reachBellman_inducedChain_le_reachBellmanMDP P obj.target obj.weight u σStar s
  rw [← hσStar s]
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hmono := affineBellman_mono (P := P.inducedChain σStar) (T := obj.target)
      (term := obj.weight) (stepCost := 0) hv_super s
    have h1 : reachBellman (P.inducedChain σStar) obj.target obj.weight
        (reachVal (reduceChain (P.inducedChain σStar) s) (insert s obj.target) w_γ) s < γ := by
      change affineBellman _ _ _ _ _ s < _
      linarith
    have hlt1 := (lt_iff_affineBellman_insert_lt (hC σStar) obj.weight 0 s γ).mp h1
    change affineBellmanVal _ _ _ _ s < _
    linarith
  · have hpow_le : P.minTransProb ^ Fintype.card S ≤
        (minPosProb (P.inducedChain σStar)) ^ Fintype.card S :=
      pow_le_pow_left₀ P.minTransProb_pos.le (P.minTransProb_le_minPosProb_inducedChain σStar) _
    have h1 : reachBellman (P.inducedChain σStar) obj.target obj.weight u s -
        (minPosProb (P.inducedChain σStar)) ^ Fintype.card S * ε < γ := by nlinarith
    exact affineBellman_encompassing_upper (hC σStar) obj.weight 0 s γ hv_super hε_pos h1

/-- **MDP Encompassing Verification (SSP, Lower Bound)**: if `f ≤ valSSPReduced P hC w s γ` and
`sspBellmanMDP P T w f s + δ_min ^ |S| * ε > γ` (`ε ≥ 0`), then `valSSP P obj s > γ - ε`. -/
theorem mdp_encompassing_lower_ssp {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) (s : S) (γ : ℝ) {f : S → ℝ}
    (hf : ∀ x, f x ≤ valSSPReduced P hC obj.weight s γ x) {ε : ℝ} (hε : 0 ≤ ε)
    (hgt : sspBellmanMDP P obj.target obj.weight f s +
      P.minTransProb ^ Fintype.card S * ε > γ) :
    valSSP P obj s > γ - ε := by
  classical
  obtain ⟨_, _, σStar, hσStar⟩ := valSSP_isFixedPt_and_optimalStrategy hC
  set v_γ := valSSPReduced P hC obj.weight s γ
  set w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)
  let σStar_red : (P.makeAbsorbing s).Strategy := σStar.makeAbsorbing s
  have hred_eq : reduceChain (P.inducedChain σStar) s =
      (P.makeAbsorbing s).inducedChain σStar_red :=
    (MDP.inducedChain_strategy_makeAbsorbing σStar s).symm
  have hv_sub : ∀ x, f x ≤ affineBellmanVal (reduceChain (P.inducedChain σStar) s)
      (insert s obj.target) w_γ obj.weight x := fun x ↦ by
    refine (hf x).trans (le_affineBellmanVal_of_le_affineBellman ((hC σStar).insert_reduceChain s)
      (l := v_γ) (fun y ↦ ?_) x)
    have heq_step : affineBellman (reduceChain (P.inducedChain σStar) s) (insert s obj.target)
        w_γ obj.weight v_γ y =
        sspBellman ((P.makeAbsorbing s).inducedChain σStar_red)
          (insert s obj.target) w_γ v_γ y := by
      rw [← hred_eq]
      by_cases hy : y ∈ insert s obj.target
      · simp [hy]
      · have hys : y ≠ s := fun h ↦ hy (h ▸ Set.mem_insert s obj.target)
        have hwy : w_γ y = obj.weight y := by simp [w_γ, hys]
        simp [hy, hwy]
    rw [heq_step]
    exact (congrFun (valSSPReduced_isFixedPt hC obj.weight s γ) y).symm.trans_le
      (sspBellmanMDP_le_sspBellman_inducedChain (P.makeAbsorbing s) (insert s obj.target)
        w_γ v_γ σStar_red y)
  have hge_top := sspBellmanMDP_le_sspBellman_inducedChain P obj.target obj.weight f σStar s
  rw [← hσStar s]
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have hmono := affineBellman_mono (P := P.inducedChain σStar) (T := obj.target)
      (term := obj.weight) (stepCost := obj.weight) hv_sub s
    have h1 : sspBellman (P.inducedChain σStar) obj.target obj.weight
        (affineBellmanVal (reduceChain (P.inducedChain σStar) s) (insert s obj.target)
          w_γ obj.weight) s > γ := by
      change affineBellman _ _ _ _ _ s > _
      linarith
    have hgt1 := (gt_iff_affineBellman_insert_gt (hC σStar) obj.weight obj.weight s γ).mp h1
    change affineBellmanVal _ _ _ _ s > _
    linarith
  · have hpow_le : P.minTransProb ^ Fintype.card S ≤
        (minPosProb (P.inducedChain σStar)) ^ Fintype.card S :=
      pow_le_pow_left₀ P.minTransProb_pos.le (P.minTransProb_le_minPosProb_inducedChain σStar) _
    have h1 : sspBellman (P.inducedChain σStar) obj.target obj.weight f s +
        (minPosProb (P.inducedChain σStar)) ^ Fintype.card S * ε > γ := by nlinarith
    exact affineBellman_encompassing_lower (hC σStar) obj.weight obj.weight s γ hv_sub hε_pos h1

/-- **MDP Encompassing Verification (SSP, Upper Bound)**: if `valSSPReduced P hC w s γ ≤ u` and
`sspBellmanMDP P T w u s - δ_min ^ |S| * ε < γ` (`ε ≥ 0`), then `valSSP P obj s < γ + ε`. -/
theorem mdp_encompassing_upper_ssp {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) (s : S) (γ : ℝ) {u : S → ℝ}
    (hu : ∀ x, valSSPReduced P hC obj.weight s γ x ≤ u x) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : sspBellmanMDP P obj.target obj.weight u s -
      P.minTransProb ^ Fintype.card S * ε < γ) :
    valSSP P obj s < γ + ε := by
  classical
  set v_γ := valSSPReduced P hC obj.weight s γ
  set w_γ := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) γ (obj.weight y)
  let σ_red := sspGreedyStrategy (P.makeAbsorbing s) v_γ
  let σ_top := sspGreedyStrategy P v_γ
  let σ₁ : P.Strategy := MDP.Strategy.spliceAt s σ_top σ_red
  have hred_chain : reduceChain (P.inducedChain σ₁) s =
      (P.makeAbsorbing s).inducedChain σ_red :=
    MDP.reduceChain_inducedChain_spliceAt s σ_top σ_red
  have hv_γ_eq : v_γ = affineBellmanVal (reduceChain (P.inducedChain σ₁) s)
      (insert s obj.target) w_γ obj.weight := by
    refine affineBellman_fixedPt_unique ((hC σ₁).insert_reduceChain s) ?_
    ext x
    by_cases hx : x ∈ insert s obj.target
    · have hfix_x := congrFun (valSSPReduced_isFixedPt hC obj.weight s γ) x
      rw [affineBellman_of_mem _ _ _ _ hx]
      simpa [hx, v_γ, w_γ] using hfix_x
    · have hxs : x ≠ s := fun h ↦ hx (h ▸ Set.mem_insert s obj.target)
      have hwx : w_γ x = obj.weight x := by simp [w_γ, hxs]
      rw [affineBellman_of_notMem _ _ _ _ hx, ← hwx,
        ← affineBellman_of_notMem _ _ w_γ _ hx, hred_chain]
      change sspBellman ((P.makeAbsorbing s).inducedChain σ_red) (insert s obj.target) w_γ v_γ x =
        v_γ x
      rw [sspBellman_sspGreedyStrategy]
      exact congrFun (valSSPReduced_isFixedPt hC obj.weight s γ) x
  have htop_eq : sspBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s =
      sspBellmanMDP P obj.target obj.weight v_γ s := by
    have hrow : P.inducedChain σ₁ s = P.inducedChain σ_top s :=
      MDP.inducedChain_spliceAt_self s σ_top σ_red
    by_cases hsT : s ∈ obj.target
    · simp [hsT]
    · rw [sspBellman_of_notMem _ _ _ hsT, expectStep_congr_row hrow,
        ← sspBellman_of_notMem _ _ _ hsT, sspBellman_sspGreedyStrategy]
  have hmono := sspBellmanMDP_mono (P := P) (T := obj.target) (w := obj.weight) hu s
  have hval_le : valSSP P obj s ≤ sspVal (P.inducedChain σ₁) obj.target obj.weight s :=
    Finset.inf'_le (fun σ : P.Strategy ↦ sspVal (P.inducedChain σ) obj.target obj.weight s)
      (Finset.mem_univ σ₁)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have h1 : sspBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s < γ := by linarith
    rw [hv_γ_eq] at h1
    have hlt1 := (lt_iff_affineBellman_insert_lt (hC σ₁) obj.weight obj.weight s γ).mp h1
    linarith
  · have hpow_le : P.minTransProb ^ Fintype.card S ≤
        (minPosProb (P.inducedChain σ₁)) ^ Fintype.card S :=
      pow_le_pow_left₀ P.minTransProb_pos.le (P.minTransProb_le_minPosProb_inducedChain σ₁) _
    have h1 : sspBellman (P.inducedChain σ₁) obj.target obj.weight v_γ s -
        (minPosProb (P.inducedChain σ₁)) ^ Fintype.card S * ε < γ := by nlinarith
    have hlt1 := affineBellman_encompassing_upper (hC σ₁) obj.weight obj.weight s γ
      (fun x ↦ le_of_eq (congrFun hv_γ_eq x).symm) hε_pos h1
    linarith

end ReducedMDPEncompassing

end Papers.arxiv_2505_06769
