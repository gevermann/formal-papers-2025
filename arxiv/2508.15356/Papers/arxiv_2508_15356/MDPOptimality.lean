module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.MarkovChainTheory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Stationary Optimality and Bellman Equations for Finite MDPs

This module proves unconditionally under standard Lean axioms that in any finite turn-based
Markov decision process with terminal payoffs in `[0, 1]`, there exists a pure stationary
strategy that simultaneously maximizes the expected payoff from every vertex over all
stationary strategies (Filar–Vrieze 1997; Baier–Katoen Theorem 10.109), and characterizes the
optimal value vector via the Bellman equations.

## Main results

- `StochasticGame.expectedPayoffFrom_le_of_bellman`: Bellman superharmonic upper bound.
- `StochasticGame.exists_pure_optimal_strategy`: existence of a simultaneously optimal pure
  stationary strategy via Howard policy improvement.
- `StochasticGame.mdpValueFrom_bellman`: Bellman equations for `mdpValueFrom`.
- `StochasticGame.mdpVal_attained_by_pure`: pure stationary attainment for `MarkovDecisionProcess`.
-/

public section

namespace Papers.arxiv_2508_15356

open scoped BigOperators
open Finset

namespace StochasticGame

variable {V Pl : Type*} [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]

/-- Updating a single vertex `v₀` of a pure strategy `π` to choose successor `w₀ ∈ E(v₀)`. -/
def PureStrategy.updateVertex {G : StochasticGame V Pl} {i : Pl}
    (π : G.PureStrategy i) (v₀ w₀ : V) (hw₀ : w₀ ∈ G.edges v₀) : G.PureStrategy i where
  choice v := if v = v₀ then w₀ else π.choice v
  choice_mem v ho hne := by
    split_ifs with hv
    · subst hv; exact hw₀
    · exact π.choice_mem v ho hne

/-- Any strategy profile's single-player deviation payoff is bounded above by any superharmonic
Bellman vector `m`. -/
theorem expectedPayoffFrom_le_of_bellman {G : StochasticGame V Pl} (σ : G.StrategyProfile)
    (i : Pl) (m : V → ℝ) (hm_nonneg : ∀ v, 0 ≤ m v)
    (hm_T : ∀ t ∈ G.terminals, G.payoff t i ≤ m t)
    (hm_player : ∀ v, G.owner v = some i → ∀ w ∈ G.edges v, m w ≤ m v)
    (hm_other : ∀ v, G.owner v ≠ some i → (G.edges v).Nonempty →
      ∑ w ∈ G.edges v, G.transitionMatrix σ v w * m w ≤ m v)
    (σ' : G.Strategy i) (v : V) :
    G.expectedPayoffFrom (σ.update i σ') i v ≤ m v := by
  rw [G.expectedPayoffFrom_eq_expectedReward]
  let P' := G.transitionMatrix (σ.update i σ')
  have hP' : IsStochastic P' := G.transitionMatrix_isStochastic (σ.update i σ')
  have hT' : ∀ t ∈ G.terminals, P' t t = 1 := fun t ht =>
    G.transitionMatrix_terminal_self (σ.update i σ') ((G.mem_terminals t).mp ht)
  refine expectedReward_le_of_superharmonic hP' hT' (fun t => G.payoff t i) m hm_nonneg hm_T ?_ v
  intro u
  by_cases ht : G.edges u = ∅
  · have hterm : G.isTerminal u := ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hself : P' u u = 1 := by
      dsimp only [P']
      rw [G.transitionMatrix_terminal (σ.update i σ') hterm u]
      simp
    rw [hself, one_mul]
    have hzero : ∑ w ∈ Finset.univ.erase u, P' u w * m w = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have hne : w ≠ u := (Finset.mem_erase.mp hw).1
        dsimp only [P']
        rw [G.transitionMatrix_terminal (σ.update i σ') hterm w]
        simp [hne]
    linarith
  · have hne : (G.edges u).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
    have hsub : ∑ w : V, P' u w * m w = ∑ w ∈ G.edges u, P' u w * m w := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.edges u))]
      intro w _ hw
      dsimp only [P']
      rw [G.transitionMatrix_eq_zero_of_not_mem (σ.update i σ') hne hw, zero_mul]
    rw [hsub]
    by_cases ho : G.owner u = some i
    · calc ∑ w ∈ G.edges u, P' u w * m w
          = ∑ w ∈ G.edges u, σ'.dist u w * m w :=
            Finset.sum_congr rfl fun w _ => by
              dsimp only [P']
              rw [G.transitionMatrix_player (σ.update i σ') hne ho w, StrategyProfile.update_self]
        _ ≤ ∑ w ∈ G.edges u, σ'.dist u w * m u :=
            Finset.sum_le_sum fun w hw =>
              mul_le_mul_of_nonneg_left (hm_player u ho w hw) (σ'.nonneg u w)
        _ = (∑ w ∈ G.edges u, σ'.dist u w) * m u := (Finset.sum_mul _ _ _).symm
        _ = m u := by rw [σ'.sum_eq_one u ho hne, one_mul]
    · have hsame : ∑ w ∈ G.edges u, P' u w * m w =
          ∑ w ∈ G.edges u, G.transitionMatrix σ u w * m w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [P']
        cases hou : G.owner u with
        | none =>
          rw [G.transitionMatrix_stochastic (σ.update i σ') hne hou w,
            G.transitionMatrix_stochastic σ hne hou w]
        | some j =>
          have hji : j ≠ i := fun h => ho (hou.trans (congrArg some h))
          rw [G.transitionMatrix_player (σ.update i σ') hne hou w,
            StrategyProfile.update_of_ne σ hji σ',
            G.transitionMatrix_player σ hne hou w]
      rw [hsame]
      exact hm_other u ho hne

/-- **Pure Stationary Optimality for Finite Terminal-Reward MDPs (Filar–Vrieze 1997;
Baier–Katoen Theorem 10.109)**: Fixing all players other than `i`, there exists a pure stationary
strategy `π*` for player `i` that simultaneously maximizes player `i`'s expected payoff from every
vertex `v ∈ V` over all stationary strategies `σ'`, and satisfies the Bellman inequalities. -/
theorem exists_pure_optimal_strategy (G : StochasticGame V Pl) [Nonempty V]
    (σ : G.StrategyProfile) (i : Pl) :
    ∃ π : G.PureStrategy i,
      (∀ v, G.owner v = some i → ∀ w ∈ G.edges v,
        G.expectedPayoffFrom (σ.update i π.toStrategy) i w ≤
          G.expectedPayoffFrom (σ.update i π.toStrategy) i v) ∧
      (∀ (σ' : G.Strategy i) (v : V),
        G.expectedPayoffFrom (σ.update i σ') i v ≤
          G.expectedPayoffFrom (σ.update i π.toStrategy) i v) := by
  classical
  let defaultV : V := Classical.arbitrary V
  let CanonPure : Finset (V → V) :=
    Finset.univ.filter fun f : V → V =>
      (∀ v, G.owner v = some i → (G.edges v).Nonempty → f v ∈ G.edges v) ∧
      (∀ v, ¬(G.owner v = some i ∧ (G.edges v).Nonempty) → f v = defaultV)
  have hCanon_ne : CanonPure.Nonempty := by
    let f₀ : V → V := fun v =>
      if h : G.owner v = some i ∧ (G.edges v).Nonempty then h.2.choose else defaultV
    refine ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro v ho hne
      simp only [f₀, ho, hne, and_self, ↓reduceDIte]
      exact hne.choose_spec
    · intro v hnot
      simp only [f₀, hnot, ↓reduceDIte]
  let mkPure : (f : V → V) → f ∈ CanonPure → G.PureStrategy i := fun f hf =>
    ⟨f, (Finset.mem_filter.mp hf).2.1⟩
  let score : (V → V) → ℝ := fun f =>
    if hf : f ∈ CanonPure then
      ∑ v : V, G.expectedPayoffFrom (σ.update i (mkPure f hf).toStrategy) i v
    else 0
  obtain ⟨fStar, hfStar, hfStar_max⟩ := CanonPure.exists_max_image score hCanon_ne
  let πStar : G.PureStrategy i := mkPure fStar hfStar
  let val : V → ℝ := fun v => G.expectedPayoffFrom (σ.update i πStar.toStrategy) i v
  have hbellman : ∀ v, G.owner v = some i → ∀ w ∈ G.edges v, val w ≤ val v := by
    intro v₀ ho₀ w₀ hw₀
    by_contra hlt
    push Not at hlt
    have hne₀ : (G.edges v₀).Nonempty := ⟨w₀, hw₀⟩
    let f' : V → V := Function.update fStar v₀ w₀
    have hf' : f' ∈ CanonPure := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro v ho hne
        by_cases hv : v = v₀
        · subst hv; simpa [f'] using hw₀
        · simpa [f', hv] using (Finset.mem_filter.mp hfStar).2.1 v ho hne
      · intro v hnot
        have hv : v ≠ v₀ := fun h => hnot ⟨h ▸ ho₀, h ▸ hne₀⟩
        simpa [f', hv] using (Finset.mem_filter.mp hfStar).2.2 v hnot
    let π' : G.PureStrategy i := mkPure f' hf'
    let P := G.transitionMatrix (σ.update i πStar.toStrategy)
    let P' := G.transitionMatrix (σ.update i π'.toStrategy)
    have hP : IsStochastic P := G.transitionMatrix_isStochastic _
    have hP' : IsStochastic P' := G.transitionMatrix_isStochastic _
    have hTP : ∀ t ∈ G.terminals, P t t = 1 := fun t ht =>
      G.transitionMatrix_terminal_self _ ((G.mem_terminals t).mp ht)
    have hTP' : ∀ t ∈ G.terminals, P' t t = 1 := fun t ht =>
      G.transitionMatrix_terminal_self _ ((G.mem_terminals t).mp ht)
    have hagree : ∀ v, v ≠ v₀ → ∀ w, P v w = P' v w := by
      intro v hv w
      dsimp only [P, P']
      by_cases ht : G.edges v = ∅
      · rw [G.transitionMatrix_terminal _ ht w, G.transitionMatrix_terminal _ ht w]
      · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        cases hov : G.owner v with
        | none =>
          rw [G.transitionMatrix_stochastic _ hne hov w, G.transitionMatrix_stochastic _ hne hov w]
        | some j =>
          rw [G.transitionMatrix_player _ hne hov w, G.transitionMatrix_player _ hne hov w]
          by_cases hji : j = i
          · subst hji
            rw [StrategyProfile.update_self, StrategyProfile.update_self,
              PureStrategy.toStrategy_dist, PureStrategy.toStrategy_dist]
            simp [πStar, π', mkPure, f', hv]
          · rw [StrategyProfile.update_of_ne σ hji, StrategyProfile.update_of_ne σ hji]
    have hP'v₀ : ∀ w, P' v₀ w = if w = w₀ then 1 else 0 := by
      intro w
      dsimp only [P']
      rw [G.transitionMatrix_player (σ.update i π'.toStrategy) hne₀ ho₀ w,
        StrategyProfile.update_self, PureStrategy.toStrategy_dist]
      simp [π', mkPure, f', ho₀, hne₀]
    have hv₀T : v₀ ∉ G.terminals := by
      rw [G.mem_terminals, G.isTerminal_iff]
      exact Finset.nonempty_iff_ne_empty.mp hne₀
    have hval_eq : ∀ u, val u = expectedReward P G.terminals (fun t => G.payoff t i) u := fun u =>
      G.expectedPayoffFrom_eq_expectedReward _ i u
    have hsubharm : ∀ v, val v ≤ ∑ w : V, P' v w * val w := by
      intro v
      by_cases hv : v = v₀
      · subst hv
        have hsum : ∑ w : V, P' v w * val w = val w₀ := by simp [hP'v₀]
        rw [hsum]
        exact hlt.le
      · dsimp only [val]
        rw [G.expectedPayoffFrom_eq_sum (σ.update i πStar.toStrategy) i v]
        exact le_of_eq (Finset.sum_congr rfl fun w _ => by
          have := hagree v hv w; dsimp only [P] at this; rw [this])
    have hcan_w₀ : CanReach (stopAt P v₀) w₀ G.terminals := by
      have hfp := firstPassage_decomposition hP hTP (fun t => G.payoff t i) hv₀T w₀
      rw [← hval_eq w₀, ← hval_eq v₀] at hfp
      by_contra hnot
      have h0 : expectedReward (stopAt P v₀) G.terminals (fun t => G.payoff t i) w₀ = 0 :=
        expectedReward_eq_zero_of_not_canReach (stopAt_isStochastic hP v₀) hnot _
      have hb : reachAbsorbingProb (stopAt P v₀) w₀ v₀ ≤ 1 :=
        reachAbsorbingProb_le_one (stopAt_isStochastic hP v₀) w₀ v₀
      have hv0 : 0 ≤ val v₀ := G.expectedPayoffFrom_nonneg _ i v₀
      nlinarith
    have hcan_P'_of_stop :
        ∀ u, CanReach (stopAt P v₀) u G.terminals → CanReach P' u G.terminals := by
      intro u hcan
      obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp hcan
      clear hcan
      induction k generalizing u with
      | zero =>
        obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hk)
        have : u = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
        exact canReach_of_mem hP' (this ▸ ht)
      | succ k ih =>
        have hu : u ≠ v₀ := by
          rintro rfl
          have h0 : ∑ t ∈ G.terminals, stepProb (stopAt P u) (k + 1) u t = 0 :=
            Finset.sum_eq_zero fun t ht =>
              stepProb_absorbing_ne (stopAt_isStochastic hP u) (stopAt_self P u)
                (fun h => hv₀T (h ▸ ht)) (k + 1)
          linarith
        obtain ⟨z, hSpos, hzpos⟩ :=
          exists_pos_step_of_sum_stepProb_succ_pos (stopAt_isStochastic hP v₀) hk
        have hP'uz : 0 < P' u z := by
          rw [← hagree u hu z, ← stopAt_of_ne P hu z]
          exact hSpos
        exact canReach_of_step hP' hP'uz (ih z hzpos)
    have hcan_v₀ : CanReach P' v₀ G.terminals := by
      refine canReach_of_step hP' ?_ (hcan_P'_of_stop w₀ hcan_w₀)
      simp [hP'v₀]
    have hval_zero_off : ∀ u, ¬ CanReach P' u G.terminals → val u = 0 := by
      intro u hnot
      have hfp := firstPassage_decomposition hP hTP (fun t => G.payoff t i) hv₀T u
      rw [← hval_eq u, ← hval_eq v₀] at hfp
      have hnotS : ¬ CanReach (stopAt P v₀) u G.terminals := fun h => hnot (hcan_P'_of_stop u h)
      have h0a : expectedReward (stopAt P v₀) G.terminals (fun t => G.payoff t i) u = 0 :=
        expectedReward_eq_zero_of_not_canReach (stopAt_isStochastic hP v₀) hnotS _
      have hnot_u_v₀ : ¬ CanReach (stopAt P v₀) u {v₀} := by
        intro hcan
        obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp hcan
        have hreach : ∀ m x, 0 < ∑ t ∈ ({v₀} : Finset V), stepProb (stopAt P v₀) m x t →
            CanReach P' x G.terminals := by
          intro m
          induction m with
          | zero =>
            intro x hx
            simp only [Finset.sum_singleton, stepProb_zero] at hx
            have hxv : x = v₀ := by by_contra h; simp [h] at hx
            exact hxv ▸ hcan_v₀
          | succ m ihm =>
            intro x hx
            by_cases hxv : x = v₀
            · exact hxv ▸ hcan_v₀
            · obtain ⟨z, hSpos, hzpos⟩ :=
                exists_pos_step_of_sum_stepProb_succ_pos (stopAt_isStochastic hP v₀) hx
              have hP'xz : 0 < P' x z := by
                rw [← hagree x hxv z, ← stopAt_of_ne P hxv z]
                exact hSpos
              exact canReach_of_step hP' hP'xz (ihm z hzpos)
        exact hnot (hreach k u hk)
      have h0b : reachAbsorbingProb (stopAt P v₀) u v₀ = 0 :=
        reachAbsorbingProb_eq_zero_of_not_canReach (stopAt_isStochastic hP v₀) hnot_u_v₀
          (Finset.mem_singleton_self v₀)
      rw [hfp, h0a, h0b, zero_mul, add_zero]
    let val' : V → ℝ := fun u => G.expectedPayoffFrom (σ.update i π'.toStrategy) i u
    have hval'_eq : ∀ u, val' u = expectedReward P' G.terminals (fun t => G.payoff t i) u :=
      fun u => G.expectedPayoffFrom_eq_expectedReward _ i u
    have hle_val' : ∀ u, val u ≤ val' u := by
      have hd0 := eq_zero_of_subharmonic_on_transient hP' hTP'
        (fun u => max (val u - val' u) 0)
        (fun _ => le_max_right _ _)
        (fun t ht => by
          have hterm : G.isTerminal t := (G.mem_terminals t).mp ht
          simp [val, val', G.expectedPayoffFrom_terminal _ i hterm])
        (fun u hnot => by
          have h1 : val u = 0 := hval_zero_off u hnot
          have h2 : val' u = 0 := by
            rw [hval'_eq u]
            exact expectedReward_eq_zero_of_not_canReach hP' hnot _
          simp [h1, h2])
        (fun u => by
          refine max_le ?_
            (Finset.sum_nonneg fun w _ => mul_nonneg (hP'.nonneg u w) (le_max_right _ _))
          have h1 : val u ≤ ∑ w : V, P' u w * val w := hsubharm u
          have h2 : val' u = ∑ w : V, P' u w * val' w :=
            G.expectedPayoffFrom_eq_sum (σ.update i π'.toStrategy) i u
          have hdiff : (∑ w : V, P' u w * val w) - (∑ w : V, P' u w * val' w) =
              ∑ w : V, P' u w * (val w - val' w) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun w _ => by ring
          calc val u - val' u
              ≤ (∑ w : V, P' u w * val w) - (∑ w : V, P' u w * val' w) := by linarith
            _ = ∑ w : V, P' u w * (val w - val' w) := hdiff
            _ ≤ ∑ w : V, P' u w * max (val w - val' w) 0 :=
                Finset.sum_le_sum fun w _ =>
                  mul_le_mul_of_nonneg_left (le_max_left _ _) (hP'.nonneg u w))
      intro u
      have := hd0 u
      linarith [le_max_left (val u - val' u) 0]
    have hstrict : val v₀ < val' v₀ := by
      have hstep : val' v₀ = val' w₀ := by
        calc val' v₀
            = ∑ u : V, P' v₀ u * val' u :=
              G.expectedPayoffFrom_eq_sum (σ.update i π'.toStrategy) i v₀
          _ = val' w₀ := by simp [hP'v₀]
      linarith [hle_val' w₀]
    have hscore_lt : score fStar < score f' := by
      simp only [score, hfStar, hf', ↓reduceDIte]
      exact Finset.sum_lt_sum (fun u _ => hle_val' u) ⟨v₀, Finset.mem_univ v₀, hstrict⟩
    linarith [hfStar_max f' hf']
  refine ⟨πStar, hbellman, fun σ' v => ?_⟩
  refine expectedPayoffFrom_le_of_bellman σ i val
    (fun u => G.expectedPayoffFrom_nonneg _ i u)
    (fun t ht => le_of_eq (G.expectedPayoffFrom_terminal _ i ((G.mem_terminals t).mp ht)).symm)
    hbellman ?_ σ' v
  intro u ho hne
  have heq := G.expectedPayoffFrom_nonterminal_eq_sum (σ.update i πStar.toStrategy) i hne
  have hsame : ∑ w ∈ G.edges u, G.transitionMatrix (σ.update i πStar.toStrategy) u w * val w =
      ∑ w ∈ G.edges u, G.transitionMatrix σ u w * val w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    cases hou : G.owner u with
    | none =>
      rw [G.transitionMatrix_stochastic (σ.update i πStar.toStrategy) hne hou w,
        G.transitionMatrix_stochastic σ hne hou w]
    | some j =>
      have hji : j ≠ i := fun h => ho (hou.trans (congrArg some h))
      rw [G.transitionMatrix_player (σ.update i πStar.toStrategy) hne hou w,
        StrategyProfile.update_of_ne σ hji _,
        G.transitionMatrix_player σ hne hou w]
  exact le_of_eq (hsame.symm.trans heq.symm)

/-- The optimal MDP value `mdpValueFrom G σ i v` is attained by a pure stationary strategy and
satisfies the Bellman equations (`main.tex:653, 837`). -/
theorem mdpValueFrom_bellman (G : StochasticGame V Pl) [Nonempty V]
    (σ : G.StrategyProfile) (i : Pl) :
    (∃ π : G.PureStrategy i, ∀ v,
      G.mdpValueFrom σ i v = G.expectedPayoffFrom (σ.update i π.toStrategy) i v) ∧
    (∀ v, 0 ≤ G.mdpValueFrom σ i v) ∧
    (∀ t ∈ G.terminals, G.mdpValueFrom σ i t = G.payoff t i) ∧
    (∀ v, G.owner v = some i → ∀ w ∈ G.edges v, G.mdpValueFrom σ i w ≤ G.mdpValueFrom σ i v) ∧
    (∀ v, G.owner v ≠ some i → (G.edges v).Nonempty →
      G.mdpValueFrom σ i v =
        ∑ w ∈ G.edges v, G.transitionMatrix σ v w * G.mdpValueFrom σ i w) := by
  obtain ⟨π, hbell, hopt⟩ := G.exists_pure_optimal_strategy σ i
  have hval_eq : ∀ v,
      G.mdpValueFrom σ i v = G.expectedPayoffFrom (σ.update i π.toStrategy) i v := by
    intro v
    rw [G.mdpValueFrom_eq_iSup]
    have hne : Nonempty (G.Strategy i) := ⟨π.toStrategy⟩
    have hbdd : BddAbove (Set.range fun σ' : G.Strategy i =>
        G.expectedPayoffFrom (σ.update i σ') i v) :=
      ⟨1, by rintro _ ⟨σ', rfl⟩; exact G.expectedPayoffFrom_le_one _ i v⟩
    exact le_antisymm (ciSup_le fun σ' => hopt σ' v)
      (le_ciSup (f := fun σ' : G.Strategy i => G.expectedPayoffFrom (σ.update i σ') i v)
        hbdd π.toStrategy)
  refine ⟨⟨π, hval_eq⟩, ?_, ?_, ?_, ?_⟩
  · intro v; rw [hval_eq v]; exact G.expectedPayoffFrom_nonneg _ i v
  · intro t ht; rw [hval_eq t]; exact G.expectedPayoffFrom_terminal _ i ((G.mem_terminals t).mp ht)
  · intro v ho w hw; rw [hval_eq v, hval_eq w]; exact hbell v ho w hw
  · intro v ho hne
    rw [hval_eq v, G.expectedPayoffFrom_nonterminal_eq_sum (σ.update i π.toStrategy) i hne]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hval_eq w]
    cases hov : G.owner v with
    | none =>
      rw [G.transitionMatrix_stochastic (σ.update i π.toStrategy) hne hov w,
        G.transitionMatrix_stochastic σ hne hov w]
    | some j =>
      have hji : j ≠ i := fun h => ho (hov.trans (congrArg some h))
      rw [G.transitionMatrix_player (σ.update i π.toStrategy) hne hov w,
        StrategyProfile.update_of_ne σ hji _,
        G.transitionMatrix_player σ hne hov w]

/-- Specialization of pure stationary optimality to one-player MDPs (`[FV97]`, `main.tex:837`). -/
theorem mdpVal_attained_by_pure (M : MarkovDecisionProcess V) [Nonempty V] :
    ∃ π : M.PureStrategy (), ∀ v,
      M.mdpVal v = M.expectedPayoffFrom (fun _ => π.toStrategy) () v := by
  let σ₀ : M.StrategyProfile := fun _ => (M.defaultPureStrategy ()).toStrategy
  obtain ⟨⟨π, hval⟩, _, _, _, _⟩ := M.mdpValueFrom_bellman σ₀ ()
  refine ⟨π, fun v => ?_⟩
  have hfun : ∀ σ : M.Strategy (), σ₀.update () σ = fun _ => σ := fun σ => by
    funext u; cases u; exact StrategyProfile.update_self σ₀ () σ
  have heq : M.mdpVal v = M.mdpValueFrom σ₀ () v := by
    rw [M.mdpVal_eq_iSup, M.mdpValueFrom_eq_iSup]
    simp_rw [hfun]
  rw [heq, hval v, hfun π.toStrategy]

end StochasticGame

end Papers.arxiv_2508_15356
