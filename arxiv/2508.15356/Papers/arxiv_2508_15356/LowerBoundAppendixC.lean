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

public import Papers.arxiv_2508_15356.LowerBoundReduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import Papers.arxiv_2508_15356.MarkovChainTheory
import Mathlib.Tactic

/-!
# NP-Hardness of Approximate Constrained Nash Equilibria (Appendix C)

This module formalizes **Appendix C (`main.tex:1328-1513`)** of arXiv:2508.15356, proving that
the approximate constrained stationary Nash equilibrium promise problem
`approxConstrainedNEProblem` is **NP-hard** via a polynomial-time Karp reduction from `SAT`:

* `satGame_sat_implies_exact_CNE` (**Proposition 1**, `main.tex:1402-1423`): if a normalized exact
  3-CNF formula `φ` is satisfiable, then `𝒢^φ` admits an exact constrained stationary Nash
  equilibrium giving Solver expected payoff `1`.
* `satGame_claim_payoff_solver` (**Claim `claim:payoff_solver`**, `main.tex:1453-1473`): if Solver
  achieves expected payoff `≥ 1 - 2^{-3m}` and visits a negative literal `(C_i, ¬x)` with
  probability `≥ 1/3`, then player `x` transitions to `t_solver` with probability
  `≤ (3 · 2^m - 2) / (2 · 2^{3m} - 1)`.
* `satGame_unsat_implies_no_eps_CNE` (**Proposition 2**, `main.tex:1430-1512`): if `φ` is
  unsatisfiable (`m ≥ 8`), then `𝒢^φ` admits no `2^{-3m}`-constrained stationary Nash equilibrium.
* `approxConstrainedNEProblem_npHard` (`main.tex:1477-1483`): `approxConstrainedNEProblem` is
  `PromiseProblem.NPHard` with respect to `encGameInstance`.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Cslib.Logic.PL Filter Topology

/-! ### Local transition helpers for `𝒢^φ` -/

private theorem satNextFin_ne_of_ge {φ : Norm3CNF} (i : Fin φ.clauses.length)
    (v : Fin (satGameOfNorm φ).numVertices) (hv : 4 * φ.clauses.length + 1 ≤ v.1) :
    v ≠ satNextFin i := by
  intro h; have := congrArg Fin.val h
  rw [satNextFin_eq] at this
  split_ifs at this <;> (simp only [satClV_val, satSV_val] at this; omega)

private theorem satClV_sum_eq_one {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (i : Fin φ.clauses.length) :
    ∑ r : Fin 3,
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satClV i) (satLitV i r) = 1 := by
  let G := (satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)
  have ho := satGame_clV_owner hφ i
  have he := satGame_clV_edges hφ i
  have hne : (G.edges (satClV i)).Nonempty := by rw [he]; exact ⟨satLitV i 0, by simp⟩
  have h1 : ∑ w ∈ G.edges (satClV i), G.transitionMatrix σ (satClV i) w = 1 := by
    simp_rw [G.transitionMatrix_player σ hne ho]
    exact (σ (satSolverPl φ)).sum_eq_one (satClV i) ho hne
  have h01 : satLitV i 0 ≠ satLitV i 1 := by
    intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
  have h02 : satLitV i 0 ≠ satLitV i 2 := by
    intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
  have h12 : satLitV i 1 ≠ satLitV i 2 := by
    intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
  rw [he, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton] at h1
  rw [Fin.sum_univ_three]
  linarith

private theorem satLitV_neg_sum_eq_one {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (i : Fin φ.clauses.length) (r : Fin 3)
    (hneg : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 = false) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satLitV i r) (satTSolverV φ) +
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satLitV i r) (satNextFin i) = 1 := by
  let G := (satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)
  obtain ⟨hx, ho, he⟩ := (satGame_litV_info hφ i r).2 hneg
  have hne : (G.edges (satLitV i r)).Nonempty := by rw [he]; exact ⟨satTSolverV φ, by simp⟩
  have hsum : ∑ w ∈ G.edges (satLitV i r), G.transitionMatrix σ (satLitV i r) w = 1 := by
    simp_rw [G.transitionMatrix_player σ hne ho]
    exact (σ (satVarPl ⟨_, hx⟩)).sum_eq_one (satLitV i r) ho hne
  have hne_end : satTSolverV φ ≠ satNextFin i :=
    satNextFin_ne_of_ge i (satTSolverV φ) (by rw [satTSolverV_val]; omega)
  rw [he, Finset.sum_pair hne_end] at hsum
  exact hsum

private theorem satLitV_pos_prob {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (i : Fin φ.clauses.length) (r : Fin 3)
    (hpos : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 = true) :
    ∃ hx : ((φ.clauses.getD i.1 tautClause3).litAt r.1).1 < φ.numVars,
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satLitV i r) (satTVarV ⟨_, hx⟩) = 1 / 2 ∧
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satLitV i r) (satNextFin i) = 1 / 2 ∧
      ∀ w, w ≠ satTVarV ⟨_, hx⟩ → w ≠ satNextFin i →
        ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
          σ (satLitV i r) w = 0 := by
  let G := (satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)
  obtain ⟨hx, ho, he, hpr⟩ := (satGame_litV_info hφ i r).1 hpos
  have hne : (G.edges (satLitV i r)).Nonempty := by rw [he]; exact ⟨satNextFin i, by simp⟩
  have hne_v : satNextFin i ≠ satTVarV ⟨_, hx⟩ :=
    (satNextFin_ne_of_ge i (satTVarV ⟨_, hx⟩) (by rw [satTVarV_val]; omega)).symm
  refine ⟨hx, ?_, ?_, fun w h1 h2 => ?_⟩
  · change G.transitionMatrix σ (satLitV i r) (satTVarV ⟨_, hx⟩) = 1 / 2
    rw [G.transitionMatrix_stochastic σ hne ho, hpr]; simp
  · change G.transitionMatrix σ (satLitV i r) (satNextFin i) = 1 / 2
    rw [G.transitionMatrix_stochastic σ hne ho, hpr]; simp only [hne_v, ↓reduceIte]
  · change G.transitionMatrix σ (satLitV i r) w = 0
    rw [G.transitionMatrix_stochastic σ hne ho, hpr]; simp only [h1, h2, ↓reduceIte]

/-! ### Universal terminal absorption and hitting-probability payoff identity -/

/-- Under ANY stationary strategy profile `σ`, every vertex of `𝒢^φ` can reach a terminal vertex. -/
private theorem satGame_canReach_terminals {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile) :
    ∀ v, CanReach
      (((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix σ)
      v ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).terminals := by
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hterm_reach : ∀ v : Fin (satGameOfNorm φ).numVertices,
      4 * φ.clauses.length + 1 ≤ v.1 → CanReach P v G.terminals := fun v hv =>
    canReach_of_mem hP ((satGame_terminal_iff hφ v).mpr hv)
  have hs_reach : CanReach P (satSV φ) G.terminals := by
    have hinfo := satGame_sV_info hφ
    have hne : (G.edges (satSV φ)).Nonempty := by rw [hinfo.2.1]; exact ⟨satTAllV φ, by simp⟩
    have hpos : 0 < P (satSV φ) (satTAllV φ) := by
      change 0 < G.transitionMatrix σ (satSV φ) (satTAllV φ)
      rw [G.transitionMatrix_stochastic σ hne hinfo.1, hinfo.2.2]
      have hne0 : satTAllV φ ≠ satClV ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; rw [satTAllV_val, satClV_val] at this; omega
      simp [hne0]
    exact canReach_of_step hP hpos (hterm_reach (satTAllV φ) (by rw [satTAllV_val]))
  have hcl_reach : ∀ d ≤ φ.clauses.length, ∀ i : Fin φ.clauses.length,
      φ.clauses.length - i.1 ≤ d →
      CanReach P (satClV i) G.terminals ∧
        ∀ r : Fin 3, CanReach P (satLitV i r) G.terminals := by
    intro d
    induction d with
    | zero => intro _ i hi; omega
    | succ d ih =>
      intro hd i hi
      have hnxt_reach : CanReach P (satNextFin i) G.terminals := by
        rw [satNextFin_eq]
        split_ifs with h
        · exact (ih (by omega) ⟨i.1 + 1, h⟩ (by dsimp only; omega)).1
        · exact hs_reach
      have hlit_reach : ∀ r : Fin 3, CanReach P (satLitV i r) G.terminals := by
        intro r
        cases hs : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2
        · have hsum := satLitV_neg_sum_eq_one hφ σ i r hs
          by_cases hp1 : 0 < P (satLitV i r) (satTSolverV φ)
          · exact canReach_of_step hP hp1
              (hterm_reach (satTSolverV φ) (by rw [satTSolverV_val]; omega))
          · have hp2 : 0 < P (satLitV i r) (satNextFin i) := by
              have hnn := hP.nonneg (satLitV i r) (satTSolverV φ); linarith
            exact canReach_of_step hP hp2 hnxt_reach
        · obtain ⟨hx, hpr, _, _⟩ := satLitV_pos_prob hφ σ i r hs
          have hpos : 0 < P (satLitV i r) (satTVarV ⟨_, hx⟩) := by linarith
          exact canReach_of_step hP hpos
            (hterm_reach (satTVarV ⟨_, hx⟩) (by rw [satTVarV_val]; omega))
      refine ⟨?_, hlit_reach⟩
      have hsum := satClV_sum_eq_one hφ σ i
      rw [Fin.sum_univ_three] at hsum
      by_cases h0 : 0 < P (satClV i) (satLitV i 0)
      · exact canReach_of_step hP h0 (hlit_reach 0)
      · by_cases h1 : 0 < P (satClV i) (satLitV i 1)
        · exact canReach_of_step hP h1 (hlit_reach 1)
        · have h2 : 0 < P (satClV i) (satLitV i 2) := by
            have := hP.nonneg (satClV i) (satLitV i 0)
            have := hP.nonneg (satClV i) (satLitV i 1); linarith
          exact canReach_of_step hP h2 (hlit_reach 2)
  intro v
  by_cases hv1 : v.1 < φ.clauses.length
  · have : v = satClV ⟨v.1, hv1⟩ := Fin.ext rfl
    rw [this]; exact (hcl_reach φ.clauses.length le_rfl ⟨v.1, hv1⟩ (by omega)).1
  · by_cases hv2 : v.1 < 4 * φ.clauses.length
    · let i : Fin φ.clauses.length := ⟨(v.1 - φ.clauses.length) / 3, by omega⟩
      let r : Fin 3 := ⟨(v.1 - φ.clauses.length) % 3, Nat.mod_lt _ (by decide)⟩
      have : v = satLitV i r := Fin.ext (by simp only [satLitV_val, i, r]; omega)
      rw [this]; exact (hcl_reach φ.clauses.length le_rfl i (by omega)).2 r
    · by_cases hvs : v.1 = 4 * φ.clauses.length
      · have : v = satSV φ := Fin.ext hvs; rw [this]; exact hs_reach
      · exact hterm_reach v (by omega)

/-- Expected payoff of player `p` from any vertex `v` equals `1 - u_p(v)`, where `u_p` is the
hitting probability of player `p`'s unique `0`-reward terminal `4m + 2 + p`. -/
private theorem satGame_expectedPayoff_eq_one_sub {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (p : Fin (satGameOfNorm φ).numPlayers) (v : Fin (satGameOfNorm φ).numVertices) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).expectedPayoffFrom σ p v =
      1 - expectedReward
        (((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix σ)
        ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).terminals
        (fun w => if w = ⟨4 * φ.clauses.length + 2 + p.1, by
            have := lt_of_lt_of_eq p.2 (satGameOfNorm_numPlayers φ)
            rw [satGameOfNorm_numVertices]; omega⟩ then 1 else 0) v := by
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hTabs : ∀ t ∈ G.terminals, P t t = 1 :=
    fun t ht => G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)
  let badT : Fin (satGameOfNorm φ).numVertices :=
    ⟨4 * φ.clauses.length + 2 + p.1, by
      have := lt_of_lt_of_eq p.2 (satGameOfNorm_numPlayers φ)
      rw [satGameOfNorm_numVertices]; omega⟩
  let u := expectedReward P G.terminals (fun w => if w = badT then 1 else 0)
  have heq : ∀ x, 1 - u x = expectedReward P G.terminals (fun w => G.payoff w p) x := by
    refine eq_expectedReward_of_harmonic hP hTabs _ (fun x => 1 - u x) ?_ ?_ ?_
    · intro t ht
      have hge := (satGame_terminal_iff hφ t).mp ht
      rw [satGame_terminal_payoff hφ t hge p]
      dsimp only [u]
      rw [expectedReward_terminal hP hTabs _ ht]
      have hiff : t = badT ↔ t.1 = 4 * φ.clauses.length + 2 + p.1 := by simp [badT, Fin.ext_iff]
      by_cases htb : t = badT
      · rw [htb]; simp [badT]
      · simp [htb, show ¬ (t.1 = 4 * φ.clauses.length + 2 + p.1) from fun h => htb (hiff.mpr h)]
    · intro x hnot
      exact absurd (satGame_canReach_terminals hφ σ x) hnot
    · intro x _ _
      have hu := expectedReward_eq_sum hP hTabs (fun w => if w = badT then 1 else 0) x
      have hsub : ∑ y, P x y * (1 - u y) = (∑ y, P x y) - ∑ y, P x y * u y := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hsub, hP.row_sum x, ← hu]
  change G.expectedPayoffFrom σ p v = 1 - u v
  rw [G.expectedPayoffFrom_eq_expectedReward, ← heq v]

private theorem satGame_expectedPayoff_solver {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile) :
    have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).expectedPayoff
        σ (satSolverPl φ) =
      1 - expectedReward
        (((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix σ)
        ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).terminals
        (fun w => if w = satTSolverV φ then 1 else 0) (satClV ⟨0, hm⟩) := by
  have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
  let G := (satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)
  have hinit : G.init = satClV ⟨0, hm⟩ := by rw [(satGameOfNorm φ).toStochasticGame_init]; rfl
  have hbad : (⟨4 * φ.clauses.length + 2 + (satSolverPl φ).1,
      by rw [satGameOfNorm_numVertices, satSolverPl_val]; omega⟩ :
        Fin (satGameOfNorm φ).numVertices) =
      satTSolverV φ := Fin.ext (by dsimp only; rw [satTSolverV_val, satSolverPl_val])
  change G.expectedPayoff σ (satSolverPl φ) = _
  rw [G.expectedPayoff_eq_init, hinit, satGame_expectedPayoff_eq_one_sub hφ σ (satSolverPl φ), hbad]

private theorem satGame_expectedPayoff_var {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (x : Fin φ.numVars) :
    have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).expectedPayoff
        σ (satVarPl x) =
      1 - expectedReward
        (((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix σ)
        ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).terminals
        (fun w => if w = satTVarV x then 1 else 0) (satClV ⟨0, hm⟩) := by
  have hm : 0 < φ.clauses.length := by have := hφ.clauses_ge; omega
  let G := (satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)
  have hinit : G.init = satClV ⟨0, hm⟩ := by rw [(satGameOfNorm φ).toStochasticGame_init]; rfl
  have hbad : (⟨4 * φ.clauses.length + 2 + (satVarPl x).1,
      by rw [satGameOfNorm_numVertices, satVarPl_val]; omega⟩ :
        Fin (satGameOfNorm φ).numVertices) =
      satTVarV x := Fin.ext (by dsimp only; rw [satTVarV_val, satVarPl_val]; omega)
  change G.expectedPayoff σ (satVarPl x) = _
  rw [G.expectedPayoff_eq_init, hinit, satGame_expectedPayoff_eq_one_sub hφ σ (satVarPl x), hbad]

/-! ### Proposition 1 (`main.tex:1402-1423`): Satisfiable `φ` ⇒ Exact Constrained NE -/

/-- **Proposition 1 (`main.tex:1402-1423`)**: If a valid `Norm3CNF` `φ` is satisfiable, then
`𝒢^φ` admits an exact constrained stationary Nash equilibrium (in fact a pure strategy profile)
giving Solver expected payoff `1`. -/
theorem satGame_sat_implies_exact_CNE {φ : Norm3CNF} (hφ : φ.Valid) (hsat : φ.Satisfiable) :
    let hg := satGameOfNorm_wellFormed hφ
    ∃ σ, ((satGameOfNorm φ).toStochasticGame hg).IsConstrainedNashEquilibrium
      ((satGameOfNorm φ).lowerVec hg) ((satGameOfNorm φ).upperVec hg) σ := by
  dsimp only
  obtain ⟨ν, hν⟩ := hsat
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hm : 0 < φ.clauses.length := by omega
  have hpick_ex : ∀ i : Fin φ.clauses.length,
      ∃ r : Fin 3, ν ((φ.clauses.getD i.1 tautClause3).litAt r.1).1 =
        ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 := by
    intro i
    have hmem : φ.clauses.getD i.1 tautClause3 ∈ φ.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; exact List.getElem_mem i.2
    rcases hν _ hmem with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  let pick : Fin φ.clauses.length → Fin 3 := fun i => Classical.choose (hpick_ex i)
  have hpick_spec : ∀ i : Fin φ.clauses.length,
      ν ((φ.clauses.getD i.1 tautClause3).litAt (pick i).1).1 =
        ((φ.clauses.getD i.1 tautClause3).litAt (pick i).1).2 :=
    fun i => Classical.choose_spec (hpick_ex i)
  let solverPure : G.PureStrategy (satSolverPl φ) :=
    { choice := fun v =>
        if hv : v.1 < φ.clauses.length then satLitV ⟨v.1, hv⟩ (pick ⟨v.1, hv⟩) else v
      choice_mem := fun v ho _ => by
        by_cases hv : v.1 < φ.clauses.length
        · have hveq : v = satClV ⟨v.1, hv⟩ := Fin.ext rfl
          simp only [hv, ↓reduceDIte]
          rw [show G.edges v = G.edges (satClV ⟨v.1, hv⟩) from congrArg G.edges hveq,
            satGame_clV_edges hφ]
          generalize pick ⟨v.1, hv⟩ = rp
          fin_cases rp <;> simp
        · exfalso
          by_cases hv2 : v.1 < 4 * φ.clauses.length
          · let i : Fin φ.clauses.length := ⟨(v.1 - φ.clauses.length) / 3, by omega⟩
            let r : Fin 3 := ⟨(v.1 - φ.clauses.length) % 3, Nat.mod_lt _ (by decide)⟩
            have hveq : v = satLitV i r := Fin.ext (by simp only [satLitV_val, i, r]; omega)
            rw [hveq] at ho
            have hinfo := satGame_litV_info hφ i r
            cases hs : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2
            · obtain ⟨_, hown, _⟩ := hinfo.2 hs; rw [hown] at ho; cases ho
            · obtain ⟨_, hown, _, _⟩ := hinfo.1 hs; rw [hown] at ho; cases ho
          · rw [satGame_owner_none_of_ge hφ v (by omega)] at ho; cases ho }
  let varPure : ∀ x : Fin φ.numVars, G.PureStrategy (satVarPl x) := fun x =>
    { choice := fun v =>
        if hv : φ.clauses.length ≤ v.1 ∧ v.1 < 4 * φ.clauses.length then
          satNextFin ⟨(v.1 - φ.clauses.length) / 3, by omega⟩
        else v
      choice_mem := fun v ho _ => by
        by_cases hv : φ.clauses.length ≤ v.1 ∧ v.1 < 4 * φ.clauses.length
        · let i : Fin φ.clauses.length := ⟨(v.1 - φ.clauses.length) / 3, by omega⟩
          let r : Fin 3 := ⟨(v.1 - φ.clauses.length) % 3, Nat.mod_lt _ (by decide)⟩
          have hveq : v = satLitV i r := Fin.ext (by simp only [satLitV_val, i, r]; omega)
          simp only [hv]
          rw [show G.edges v = G.edges (satLitV i r) from congrArg G.edges hveq]
          rw [hveq] at ho
          have hinfo := satGame_litV_info hφ i r
          cases hs : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2
          · obtain ⟨_, _, he⟩ := hinfo.2 hs; rw [he]; simp [i]
          · obtain ⟨_, hown, _, _⟩ := hinfo.1 hs; rw [hown] at ho; cases ho
        · exfalso
          by_cases hv1 : v.1 < φ.clauses.length
          · have hveq : v = satClV ⟨v.1, hv1⟩ := Fin.ext rfl
            rw [hveq, satGame_clV_owner hφ] at ho; cases ho
          · rw [satGame_owner_none_of_ge hφ v (by omega)] at ho; cases ho }
  let σ : G.StrategyProfile := fun p =>
    if hp0 : p.1 = 0 then
      have heq : p = satSolverPl φ := Fin.ext hp0
      heq ▸ solverPure.toStrategy
    else
      have hlt : p.1 - 1 < φ.numVars := by
        have := lt_of_lt_of_eq p.2 (satGameOfNorm_numPlayers φ); omega
      have heq : p = satVarPl ⟨p.1 - 1, hlt⟩ := Fin.ext (by rw [satVarPl_val]; dsimp only; omega)
      heq ▸ (varPure ⟨p.1 - 1, hlt⟩).toStrategy
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hTabsP : ∀ t ∈ G.terminals, P t t = 1 :=
    fun t ht => G.transitionMatrix_terminal_self σ ((G.mem_terminals t).mp ht)
  have hP_cl : ∀ (i : Fin φ.clauses.length) (w : Fin (satGameOfNorm φ).numVertices),
      P (satClV i) w = if w = satLitV i (pick i) then 1 else 0 := by
    intro i w
    have ho : G.owner (satClV i) = some (satSolverPl φ) := satGame_clV_owner hφ i
    have he := satGame_clV_edges hφ i
    have hne : (G.edges (satClV i)).Nonempty := by rw [he]; exact ⟨satLitV i 0, by simp⟩
    change G.transitionMatrix σ (satClV i) w = _
    rw [G.transitionMatrix_player σ hne ho]
    have hσ0 : σ (satSolverPl φ) = solverPure.toStrategy := by
      dsimp only [σ]; simp [satSolverPl_val]
    rw [hσ0, StochasticGame.PureStrategy.toStrategy_dist]
    simp only [ho, hne, true_and]
    simp only [solverPure, satClV_val, i.2, ↓reduceDIte, Fin.eta]
  have hP_neg : ∀ (i : Fin φ.clauses.length) (r : Fin 3),
      ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 = false →
      ∀ w, P (satLitV i r) w = if w = satNextFin i then 1 else 0 := by
    intro i r hs w
    obtain ⟨hx, ho, he⟩ := (satGame_litV_info hφ i r).2 hs
    let x : Fin φ.numVars := ⟨((φ.clauses.getD i.1 tautClause3).litAt r.1).1, hx⟩
    have ho' : G.owner (satLitV i r) = some (satVarPl x) := ho
    have hne : (G.edges (satLitV i r)).Nonempty := by rw [he]; exact ⟨satTSolverV φ, by simp⟩
    change G.transitionMatrix σ (satLitV i r) w = _
    rw [G.transitionMatrix_player σ hne ho']
    have hσx : σ (satVarPl x) = (varPure x).toStrategy := by
      have hpne : (satVarPl x).1 ≠ 0 := by rw [satVarPl_val]; omega
      dsimp only [σ]; simp only [hpne, ↓reduceDIte]; rfl
    rw [hσx, StochasticGame.PureStrategy.toStrategy_dist]
    have hcond : φ.clauses.length ≤ (satLitV i r).1 ∧ (satLitV i r).1 < 4 * φ.clauses.length := by
      rw [satLitV_val]; omega
    have hdiv : (⟨((satLitV i r).1 - φ.clauses.length) / 3, by rw [satLitV_val]; omega⟩ :
        Fin φ.clauses.length) = i := Fin.ext (by dsimp only; rw [satLitV_val]; omega)
    simp only [ho', hne, true_and]
    simp only [varPure, hcond, and_self, ↓reduceDIte, hdiv]
  -- Reachable set under `σ`: excludes `t_solver` and every `t_x` with `ν x = false`
  let reachSet : Fin (satGameOfNorm φ).numVertices → Prop := fun v =>
    v.1 < φ.clauses.length ∨ v = satSV φ ∨ v = satTAllV φ ∨
    (∃ y : Fin φ.numVars, ν y.1 = true ∧ v = satTVarV y) ∨
    (∃ i : Fin φ.clauses.length, v = satLitV i (pick i))
  have hreach_closed : ∀ v, reachSet v → ∀ w, 0 < P v w → reachSet w := by
    intro v hvis w hpos
    rcases hvis with hv1 | rfl | rfl | ⟨y, hνy, rfl⟩ | ⟨i, rfl⟩
    · have hveq : v = satClV ⟨v.1, hv1⟩ := Fin.ext rfl
      rw [hveq, hP_cl] at hpos
      split_ifs at hpos with hw
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨v.1, hv1⟩, hw⟩)))
      · linarith
    · have hinfo := satGame_sV_info hφ
      have hne : (G.edges (satSV φ)).Nonempty := by rw [hinfo.2.1]; exact ⟨satTAllV φ, by simp⟩
      change 0 < G.transitionMatrix σ (satSV φ) w at hpos
      rw [G.transitionMatrix_stochastic σ hne hinfo.1, hinfo.2.2] at hpos
      split_ifs at hpos with h1 h2
      · subst h1; exact Or.inl (by rw [satClV_val]; omega)
      · subst h2; exact Or.inr (Or.inr (Or.inl rfl))
      · linarith
    · have htt := hTabsP (satTAllV φ)
        ((satGame_terminal_iff hφ _).mpr (by rw [satTAllV_val]))
      by_cases hweq : w = satTAllV φ
      · subst hweq; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hP.eq_zero_of_absorbing htt hweq] at hpos; linarith
    · have htt := hTabsP (satTVarV y)
        ((satGame_terminal_iff hφ _).mpr (by rw [satTVarV_val]; omega))
      by_cases hweq : w = satTVarV y
      · subst hweq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hνy, rfl⟩)))
      · rw [hP.eq_zero_of_absorbing htt hweq] at hpos; linarith
    · have hnxt_vis : reachSet (satNextFin i) := by
        rw [satNextFin_eq]; split_ifs with h
        · exact Or.inl (by rw [satClV_val]; omega)
        · exact Or.inr (Or.inl rfl)
      cases hs : ((φ.clauses.getD i.1 tautClause3).litAt (pick i).1).2
      · rw [hP_neg i (pick i) hs] at hpos
        split_ifs at hpos with hw
        · subst hw; exact hnxt_vis
        · linarith
      · obtain ⟨hy, _, _, hzero_pos⟩ := satLitV_pos_prob hφ σ i (pick i) hs
        by_cases h1 : w = satTVarV ⟨_, hy⟩
        · subst h1
          have hspec := hpick_spec i; rw [hs] at hspec
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hy⟩, hspec, rfl⟩)))
        · by_cases h2 : w = satNextFin i
          · subst h2; exact hnxt_vis
          · have h0 := hzero_pos w h1 h2; linarith
  -- Any terminal `badT ∉ reachSet` has hitting probability `0` from `C_0` under `σ`
  have hnot_reach_zero : ∀ badT : Fin (satGameOfNorm φ).numVertices, ¬ reachSet badT →
      expectedReward P G.terminals (fun w => if w = badT then 1 else 0) (satClV ⟨0, hm⟩) = 0 := by
    intro badT hbad_not
    let gFun : Fin (satGameOfNorm φ).numVertices → ℝ :=
      fun v => @ite _ (reachSet v) (Classical.propDecidable _) 0 1
    have hsuper : ∀ v, ∑ w, P v w * gFun w ≤ gFun v := by
      intro v
      by_cases hvis : reachSet v
      · have hgv : gFun v = 0 := by simp [gFun, hvis]
        rw [hgv]
        have hsum0 : ∑ w, P v w * gFun w = 0 := Finset.sum_eq_zero fun w _ => by
          by_cases hp : 0 < P v w
          · simp [gFun, hreach_closed v hvis w hp]
          · have h0 : P v w = 0 := le_antisymm (not_lt.mp hp) (hP.nonneg v w)
            rw [h0, zero_mul]
        linarith
      · have hgv : gFun v = 1 := by simp [gFun, hvis]
        rw [hgv]
        calc ∑ w, P v w * gFun w ≤ ∑ w, P v w * 1 :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
                (by dsimp [gFun]; split_ifs <;> norm_num) (hP.nonneg v w)
          _ = 1 := by simp [hP.row_sum v]
    have hle := expectedReward_le_of_superharmonic hP hTabsP (fun w => if w = badT then 1 else 0)
      gFun (fun _ => by dsimp [gFun]; split_ifs <;> norm_num)
      (fun t _ => by
        by_cases htb : t = badT
        · subst htb; simp [gFun, hbad_not]
        · simp only [htb, ↓reduceIte]; dsimp [gFun]; split_ifs <;> norm_num)
      hsuper (satClV ⟨0, hm⟩)
    have hnn : 0 ≤ expectedReward P G.terminals (fun w => if w = badT then 1 else 0)
        (satClV ⟨0, hm⟩) :=
      expectedReward_nonneg hP G.terminals (fun _ _ => by split_ifs <;> norm_num) _
    have hcl0 : reachSet (satClV ⟨0, hm⟩) := Or.inl (by rw [satClV_val]; omega)
    exact le_antisymm (hle.trans_eq (by simp [gFun, hcl0])) hnn
  have hsolver_pay : G.expectedPayoff σ (satSolverPl φ) = 1 := by
    rw [satGame_expectedPayoff_solver hφ σ, hnot_reach_zero (satTSolverV φ)]
    · ring
    · rintro (h | h | h | ⟨y, _, h⟩ | ⟨i, h⟩)
      · rw [satTSolverV_val] at h; omega
      · have := congrArg Fin.val h; rw [satTSolverV_val, satSV_val] at this; omega
      · have := congrArg Fin.val h; rw [satTSolverV_val, satTAllV_val] at this; omega
      · have := congrArg Fin.val h; rw [satTSolverV_val, satTVarV_val] at this; omega
      · have := congrArg Fin.val h; rw [satTSolverV_val, satLitV_val] at this; omega
  refine ⟨σ, ⟨fun p σ_dev => ?_, fun p => ?_⟩⟩
  · by_cases hp0 : p.1 = 0
    · have hpeq : p = satSolverPl φ := Fin.ext hp0
      subst hpeq
      rw [hsolver_pay, G.expectedPayoff_eq_init]
      exact G.expectedPayoffFrom_le_one _ _ _
    · obtain ⟨x, rfl⟩ : ∃ x : Fin φ.numVars, p = satVarPl x :=
        ⟨⟨p.1 - 1, by have := lt_of_lt_of_eq p.2 (satGameOfNorm_numPlayers φ); omega⟩,
         Fin.ext (by rw [satVarPl_val]; dsimp only; omega)⟩
      cases hνx : ν x.1
      · have hpay1 : G.expectedPayoff σ (satVarPl x) = 1 := by
          rw [satGame_expectedPayoff_var hφ σ x, hnot_reach_zero (satTVarV x)]
          · ring
          · rintro (h | h | h | ⟨y, hνy, h⟩ | ⟨i, h⟩)
            · rw [satTVarV_val] at h; omega
            · have := congrArg Fin.val h; rw [satTVarV_val, satSV_val] at this; omega
            · have := congrArg Fin.val h; rw [satTVarV_val, satTAllV_val] at this; omega
            · have hxy : x.1 = y.1 := by
                have := congrArg Fin.val h; rw [satTVarV_val, satTVarV_val] at this; omega
              rw [hxy, hνy] at hνx; exact Bool.noConfusion hνx
            · have := congrArg Fin.val h; rw [satTVarV_val, satLitV_val] at this; omega
        rw [hpay1, G.expectedPayoff_eq_init]
        exact G.expectedPayoffFrom_le_one _ _ _
      · -- `ν x = true`: player `satVarPl x` owns no vertex in `reachSet`
        let σ' := σ.update (satVarPl x) σ_dev
        let Q := G.transitionMatrix σ'
        have hQ : IsStochastic Q := G.transitionMatrix_isStochastic σ'
        have hTabsQ : ∀ t ∈ G.terminals, Q t t = 1 :=
          fun t ht => G.transitionMatrix_terminal_self σ' ((G.mem_terminals t).mp ht)
        have hPQ_vis : ∀ v, reachSet v → ∀ w, P v w = Q v w := by
          intro v hvis w
          by_cases ht : G.edges v = ∅
          · exact (G.transitionMatrix_terminal σ ht w).trans
              (G.transitionMatrix_terminal σ' ht w).symm
          · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
            cases ho : G.owner v with
            | none =>
              exact (G.transitionMatrix_stochastic σ hne ho w).trans
                (G.transitionMatrix_stochastic σ' hne ho w).symm
            | some q =>
              have hqne : q ≠ satVarPl x := by
                intro hqeq; subst hqeq
                rcases hvis with hv1 | rfl | rfl | ⟨y, _, rfl⟩ | ⟨i, rfl⟩
                · have hveq : v = satClV ⟨v.1, hv1⟩ := Fin.ext rfl
                  rw [hveq, satGame_clV_owner hφ] at ho; cases ho
                · rw [satGame_owner_none_of_ge hφ _ (by rw [satSV_val])] at ho; cases ho
                · rw [satGame_owner_none_of_ge hφ _ (by rw [satTAllV_val]; omega)] at ho; cases ho
                · rw [satGame_owner_none_of_ge hφ _ (by rw [satTVarV_val]; omega)] at ho; cases ho
                · have hinfo := satGame_litV_info hφ i (pick i)
                  cases hs : ((φ.clauses.getD i.1 tautClause3).litAt (pick i).1).2
                  · obtain ⟨_, hown, _⟩ := hinfo.2 hs
                    rw [hown] at ho
                    have hxeq : ((φ.clauses.getD i.1 tautClause3).litAt (pick i).1).1 = x.1 := by
                      have hv := congrArg Fin.val (Option.some.inj ho)
                      rw [satVarPl_val, satVarPl_val] at hv; dsimp only at hv; omega
                    have hspec := hpick_spec i
                    rw [hs, hxeq, hνx] at hspec
                    exact Bool.noConfusion hspec
                  · obtain ⟨_, hown, _, _⟩ := hinfo.1 hs; rw [hown] at ho; cases ho
              change G.transitionMatrix σ v w = G.transitionMatrix σ' v w
              rw [G.transitionMatrix_player σ hne ho w, G.transitionMatrix_player σ' hne ho w]
              dsimp only [σ']
              rw [StochasticGame.StrategyProfile.update_of_ne σ hqne σ_dev]
        have hstep : ∀ steps v w, reachSet v → stepProb P steps v w = stepProb Q steps v w := by
          intro steps
          induction steps with
          | zero => intro _ _ _; rfl
          | succ steps ih =>
            intro v w hvis
            simp only [stepProb_succ]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hPQ_vis v hvis u]
            by_cases hp : 0 < P v u
            · rw [ih u w (hreach_closed v hvis u hp)]
            · have h0 : P v u = 0 := le_antisymm (not_lt.mp hp) (hP.nonneg v u)
              rw [← hPQ_vis v hvis u, h0, zero_mul, zero_mul]
        have hinit_vis : reachSet G.init := by
          rw [(satGameOfNorm φ).toStochasticGame_init]
          exact Or.inl (by dsimp only; rw [satGameOfNorm_init]; omega)
        have heq_pay : G.expectedPayoff σ' (satVarPl x) = G.expectedPayoff σ (satVarPl x) := by
          rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init,
            G.expectedPayoffFrom_eq_expectedReward, G.expectedPayoffFrom_eq_expectedReward]
          have hT1 := tendsto_stepReward_expectedReward hQ hTabsQ (fun w => G.payoff w (satVarPl x))
            G.init
          have hT2 := tendsto_stepReward_expectedReward hP hTabsP (fun w => G.payoff w (satVarPl x))
            G.init
          have hseq :
              (fun k => ∑ t ∈ G.terminals, stepProb Q k G.init t * G.payoff t (satVarPl x)) =
              fun k => ∑ t ∈ G.terminals, stepProb P k G.init t * G.payoff t (satVarPl x) :=
            funext fun k => Finset.sum_congr rfl fun t _ => by
              rw [hstep k G.init t hinit_vis]
          rw [hseq] at hT1
          exact tendsto_nhds_unique hT1 hT2
        linarith
  · rw [(satGameOfNorm φ).lowerVec_apply hg p, (satGameOfNorm φ).upperVec_apply hg p]
    have hupper_one : ((satGameOfNorm φ).upper.getD p.1 BinRat.one).val = 1 := by
      have hp_lt : p.1 < φ.numVars + 1 := p.2
      rw [satGameOfNorm_upper, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hp_lt, BinRat.val_one]
    rw [hupper_one]
    refine ⟨?_, by rw [G.expectedPayoff_eq_init]; exact G.expectedPayoffFrom_le_one σ p G.init⟩
    by_cases hp0 : p.1 = 0
    · have hpeq : p = satSolverPl φ := Fin.ext hp0
      have hlo : ((satGameOfNorm φ).lower.getD p.1 BinRat.zero).val = 1 := by
        rw [satGameOfNorm_lower, hp0]; simp [BinRat.val_one]
      rw [hlo, hpeq, hsolver_pay]
    · have hlo : ((satGameOfNorm φ).lower.getD p.1 BinRat.zero).val = 0 := by
        have hsub : p.1 = (p.1 - 1) + 1 := by omega
        have hlt : p.1 - 1 < φ.numVars := by
          have := lt_of_lt_of_eq p.2 (satGameOfNorm_numPlayers φ); omega
        rw [satGameOfNorm_lower, hsub, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_replicate]
        simp [hlt, BinRat.val_zero]
      rw [hlo, G.expectedPayoff_eq_init]
      exact G.expectedPayoffFrom_nonneg σ p G.init

/-! ### Pure renewal algebra on `Fin m` -/

/-- Prefix product `∏_{l < k} b_l` along the clause chain `C_0 → C_1 → … → C_{m-1} → s`. -/
private def satPref (m : ℕ) (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∏ l ∈ Finset.range k, if h : l < m then b ⟨l, h⟩ else 1

private theorem satPref_zero (m : ℕ) (b : Fin m → ℝ) : satPref m b 0 = 1 := by simp [satPref]

private theorem satPref_succ (m : ℕ) (b : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    satPref m b (k + 1) = satPref m b k * b ⟨k, hk⟩ := by simp [satPref, Finset.prod_range_succ, hk]

private theorem satPref_nonneg {m : ℕ} {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    0 ≤ satPref m b k :=
  Finset.prod_nonneg fun l _ => by
    split_ifs with h
    · exact hb ⟨l, h⟩
    · norm_num

private theorem satPref_le_one {m : ℕ} {b : Fin m → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (k : ℕ) : satPref m b k ≤ 1 := by
  induction k with
  | zero => simp [satPref_zero]
  | succ k ih =>
    unfold satPref; rw [Finset.prod_range_succ]
    change satPref m b k * (if h : k < m then b ⟨k, h⟩ else 1) ≤ 1
    have hk_nn := satPref_nonneg hb0 k
    split_ifs with h
    · nlinarith [hb0 ⟨k, h⟩, hb1 ⟨k, h⟩]
    · linarith

private theorem satPref_mono_of_le {m : ℕ} {b b' : Fin m → ℝ} (hb'0 : ∀ i, 0 ≤ b' i)
    (hle : ∀ i, b' i ≤ b i) (k : ℕ) : satPref m b' k ≤ satPref m b k := by
  induction k with
  | zero => simp [satPref_zero]
  | succ k ih =>
    unfold satPref; rw [Finset.prod_range_succ, Finset.prod_range_succ]
    change satPref m b' k * (if h : k < m then b' ⟨k, h⟩ else 1) ≤
      satPref m b k * (if h : k < m then b ⟨k, h⟩ else 1)
    have hnn := satPref_nonneg hb'0 k
    split_ifs with h
    · exact mul_le_mul ih (hle ⟨k, h⟩) (hb'0 ⟨k, h⟩) (hnn.trans ih)
    · linarith

private theorem satPref_eq_prod_univ {m : ℕ} (b : Fin m → ℝ) :
    satPref m b m = ∏ i : Fin m, b i := by
  unfold satPref
  rw [← Fin.prod_univ_eq_prod_range (fun l => if h : l < m then b ⟨l, h⟩ else 1) m]
  exact Finset.prod_congr rfl fun i _ => by simp [i.2]

private theorem satPref_sub_of_eq_except {m : ℕ} {b b' : Fin m → ℝ} (i : Fin m)
    (hb0 : ∀ l, 0 ≤ b l) (hb1 : ∀ l, b l ≤ 1) (hdiff : b' i ≤ b i)
    (heq : ∀ l : Fin m, l ≠ i → b' l = b l) :
    (b i - b' i) * satPref m b m ≤ satPref m b m - satPref m b' m := by
  rw [satPref_eq_prod_univ b, satPref_eq_prod_univ b']
  have hprod_eq : ∏ l ∈ Finset.univ.erase i, b' l = ∏ l ∈ Finset.univ.erase i, b l :=
    Finset.prod_congr rfl fun l hl => heq l (Finset.mem_erase.mp hl).1
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ b' (Finset.mem_univ i), hprod_eq]
  have hrest_nn : 0 ≤ ∏ l ∈ Finset.univ.erase i, b l :=
    Finset.prod_nonneg fun l _ => hb0 l
  have hbi_le : b i * ∏ l ∈ Finset.univ.erase i, b l ≤ ∏ l ∈ Finset.univ.erase i, b l := by
    nlinarith [hb1 i]
  nlinarith

private theorem satUnroll_cl {m : ℕ} (hm : 0 < m) (u a b : Fin m → ℝ) (u_s : ℝ)
    (hrec : ∀ i : Fin m, u i = a i + b i * (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else u_s)) :
    u ⟨0, hm⟩ = (∑ i : Fin m, satPref m b i.1 * a i) + satPref m b m * u_s := by
  have hind : ∀ k ≤ m,
      u ⟨0, hm⟩ =
        (∑ l ∈ Finset.range k, if h : l < m then satPref m b l * a ⟨l, h⟩ else 0) +
        satPref m b k * (if h : k < m then u ⟨k, h⟩ else u_s) := by
    intro k
    induction k with
    | zero => intro _; simp [satPref_zero, hm]
    | succ k ih =>
      intro hkm
      have hk : k < m := by omega
      have hprev := ih (by omega)
      rw [hprev, Finset.sum_range_succ, satPref_succ m b hk]
      simp only [hk, ↓reduceDIte]
      rw [hrec ⟨k, hk⟩]
      ring
  have hfinal := hind m le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at hfinal
  rw [hfinal]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < m then satPref m b l * a ⟨l, h⟩ else 0) m]
  exact Finset.sum_congr rfl fun i _ => by simp [i.2]

private theorem satPref_add_sum_ge {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, (1 : ℝ) / 2 ≤ a i + b i)
    {k : ℕ} (hk : k ≤ m) :
    ((1 : ℝ) / 2) ^ k ≤
      satPref m b k + ∑ l ∈ Finset.range k, if h : l < m then satPref m b l * a ⟨l, h⟩ else 0 := by
  induction k with
  | zero => simp [satPref_zero]
  | succ k ih =>
    have hlt : k < m := by omega
    have hprev := ih (by omega)
    have hS_nn : 0 ≤ ∑ l ∈ Finset.range k,
        if h : l < m then satPref m b l * a ⟨l, h⟩ else 0 :=
      Finset.sum_nonneg fun l _ => by
        split_ifs with h
        · exact mul_nonneg (satPref_nonneg hb l) (ha ⟨l, h⟩)
        · exact le_rfl
    have hpk_nn : 0 ≤ satPref m b k := satPref_nonneg hb k
    rw [Finset.sum_range_succ, satPref_succ m b hlt, pow_succ]
    simp only [hlt, ↓reduceDIte]
    have hstep := hab ⟨k, hlt⟩
    nlinarith

private theorem satChain_ge_half_pow_left {m : ℕ} (hm : 0 < m) {u : Fin m → ℝ} {u_s : ℝ}
    (hstep : ∀ l : Fin m,
      (1 : ℝ) / 2 * (if h : l.1 + 1 < m then u ⟨l.1 + 1, h⟩ else u_s) ≤ u l) :
    ∀ k (hk : k < m), ((1 : ℝ) / 2) ^ k * u ⟨k, hk⟩ ≤ u ⟨0, hm⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hk : k < m := by omega
    have hprev := ih hk
    have h1 := hstep ⟨k, hk⟩
    simp only [hkm, ↓reduceDIte] at h1
    have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
    calc ((1 : ℝ) / 2) ^ (k + 1) * u ⟨k + 1, hkm⟩
        = ((1 : ℝ) / 2) ^ k * ((1 : ℝ) / 2 * u ⟨k + 1, hkm⟩) := by rw [pow_succ]; ring
      _ ≤ ((1 : ℝ) / 2) ^ k * u ⟨k, hk⟩ := mul_le_mul_of_nonneg_left h1 hpow_nn
      _ ≤ u ⟨0, hm⟩ := hprev

private theorem satChain_ge_half_pow_right {m : ℕ} {u : Fin m → ℝ} {u_s : ℝ}
    (hstep : ∀ l : Fin m,
      (1 : ℝ) / 2 * (if h : l.1 + 1 < m then u ⟨l.1 + 1, h⟩ else u_s) ≤ u l) :
    ∀ d (i : Fin m), m - 1 - i.1 = d →
      ((1 : ℝ) / 2) ^ d * u_s ≤ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else u_s := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hnot : ¬ (i.1 + 1 < m) := by omega
    simp [hnot]
  | succ d ih =>
    intro i hi
    have hlt : i.1 + 1 < m := by omega
    simp only [hlt, ↓reduceDIte]
    have hnext := ih ⟨i.1 + 1, hlt⟩ (by dsimp only; omega)
    have h1 := hstep ⟨i.1 + 1, hlt⟩
    calc ((1 : ℝ) / 2) ^ (d + 1) * u_s
        = (1 : ℝ) / 2 * (((1 : ℝ) / 2) ^ d * u_s) := by rw [pow_succ]; ring
      _ ≤ (1 : ℝ) / 2 * (if h : i.1 + 1 + 1 < m then u ⟨i.1 + 1 + 1, h⟩ else u_s) :=
          mul_le_mul_of_nonneg_left hnext (by norm_num)
      _ ≤ u ⟨i.1 + 1, hlt⟩ := h1

/-- Pure real-arithmetic step showing the renewal gap exceeds `ε = 2^{-3m}` for `m ≥ 8`. -/
private theorem satRenewal_gap_gt_eps {m : ℕ} (hm8 : 8 ≤ m)
    {A_x A'_x R R' p_x p'_x : ℝ}
    (hpx_eq : p_x * (1 - R) = A_x) (hp'x_eq : p'_x * (1 - R') = A'_x)
    (hA'_le : A'_x ≤ A_x) (hAx_ge : (1 : ℝ) / 8 * ((1 : ℝ) / 2) ^ m ≤ A_x)
    (hR_drop : (1 : ℝ) / 16 * ((1 : ℝ) / 2) ^ m ≤ R - R')
    (hR'_nn : 0 ≤ R') (hR_le : R ≤ 1 / 2) :
    1 / (2 : ℝ) ^ (3 * m) < p_x - p'_x := by
  have h2m_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
  have hR'_le : R' ≤ R := by linarith
  have h1mR_pos : 0 < 1 - R := by linarith
  have h1mR'_pos : 0 < 1 - R' := by linarith
  have hprod_le1 : (1 - R) * (1 - R') ≤ 1 := by nlinarith
  have h1 : A_x * (R - R') ≤ (p_x - p'_x) * ((1 - R) * (1 - R')) := by
    have hid : (p_x - p'_x) * ((1 - R) * (1 - R')) =
        (p_x * (1 - R)) * (1 - R') - (p'_x * (1 - R')) * (1 - R) := by ring
    rw [hid, hpx_eq, hp'x_eq]
    nlinarith
  have h2 : (1 : ℝ) / 128 * (((1 : ℝ) / 2) ^ m) ^ 2 ≤ A_x * (R - R') := by nlinarith
  have hpx_ge : 0 ≤ p_x - p'_x := by
    have hprod_pos : 0 < (1 - R) * (1 - R') := mul_pos h1mR_pos h1mR'_pos
    have hAR_nn : 0 ≤ A_x * (R - R') := by nlinarith
    nlinarith
  have hgap : (1 : ℝ) / 128 * (((1 : ℝ) / 2) ^ m) ^ 2 ≤ p_x - p'_x := by nlinarith
  have h2m_ge : (256 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) hm8
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hε_eq : 1 / (2 : ℝ) ^ (3 * m) = (((1 : ℝ) / 2) ^ m) ^ 2 * ((1 : ℝ) / 2) ^ m := by
    rw [← pow_mul, ← pow_add, one_div_pow]; congr 2; omega
  have h2m_lt : ((1 : ℝ) / 2) ^ m < 1 / 128 := by
    rw [one_div_pow, div_lt_div_iff₀ h2m_pos (by norm_num)]; linarith
  have hsq_pos : (0 : ℝ) < (((1 : ℝ) / 2) ^ m) ^ 2 := by positivity
  rw [hε_eq]
  nlinarith

/-! ### Game-level 1-lap renewal equations for `𝒢^φ` -/

private theorem satGame_renewal {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (t : Fin (satGameOfNorm φ).numVertices) (ht_ge : 4 * φ.clauses.length + 2 ≤ t.1) :
    let hg := satGameOfNorm_wellFormed hφ
    let G := (satGameOfNorm φ).toStochasticGame hg
    let P := G.transitionMatrix σ
    let u := expectedReward P G.terminals (fun w => if w = t then 1 else 0)
    let m := φ.clauses.length
    let α : Fin m → Fin 3 → ℝ := fun i r => P (satClV i) (satLitV i r)
    let s : Fin m → Fin 3 → ℝ := fun i r => P (satLitV i r) (satNextFin i)
    let d : Fin m → Fin 3 → ℝ := fun i r => P (satLitV i r) t
    let a : Fin m → ℝ := fun i => ∑ r : Fin 3, α i r * d i r
    let b : Fin m → ℝ := fun i => ∑ r : Fin 3, α i r * s i r
    have hm : 0 < m := by have := hφ.clauses_ge; omega
    u (satSV φ) = (1 : ℝ) / 2 * u (satClV ⟨0, hm⟩) ∧
    (∀ i r, u (satLitV i r) = d i r + s i r * u (satNextFin i)) ∧
    (∀ i, u (satClV i) = a i + b i * u (satNextFin i)) ∧
    u (satClV ⟨0, hm⟩) * (1 - (1 : ℝ) / 2 * satPref m b m) =
      ∑ i : Fin m, satPref m b i.1 * a i := by
  dsimp only
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  let P := G.transitionMatrix σ
  let u := expectedReward P G.terminals (fun w => if w = t then 1 else 0)
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hm : 0 < φ.clauses.length := by omega
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hTabs : ∀ v ∈ G.terminals, P v v = 1 :=
    fun v hv => G.transitionMatrix_terminal_self σ ((G.mem_terminals v).mp hv)
  -- (1) At `s = 4m`: `u s = (1/2) * u C_0`
  have hu_s : u (satSV φ) = (1 : ℝ) / 2 * u (satClV ⟨0, hm⟩) := by
    have hinfo := satGame_sV_info hφ
    have hne : (G.edges (satSV φ)).Nonempty := by rw [hinfo.2.1]; exact ⟨satTAllV φ, by simp⟩
    have hsum : u (satSV φ) = ∑ w, P (satSV φ) w * u w :=
      expectedReward_eq_sum hP hTabs (fun w => if w = t then 1 else 0) (satSV φ)
    have hsub : ∑ w, P (satSV φ) w * u w =
        ∑ w ∈ ({satClV ⟨0, hm⟩, satTAllV φ} : Finset _), P (satSV φ) w * u w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ (satSV φ) w * u w = 0
      rw [G.transitionMatrix_stochastic σ hne hinfo.1, hinfo.2.2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [hw.1, hw.2]
    have hne_pair : satClV ⟨0, hm⟩ ≠ satTAllV φ := by
      intro h; have := congrArg Fin.val h; rw [satClV_val, satTAllV_val] at this; omega
    have hTAll_mem : satTAllV φ ∈ G.terminals :=
      (satGame_terminal_iff hφ _).mpr (by rw [satTAllV_val])
    have hTAll_ne : satTAllV φ ≠ t := by
      intro h; have := congrArg Fin.val h; rw [satTAllV_val] at this; omega
    have hu_tall : u (satTAllV φ) = 0 := by
      dsimp only [u]; rw [expectedReward_terminal hP hTabs _ hTAll_mem]; simp [hTAll_ne]
    have hPs0 : P (satSV φ) (satClV ⟨0, hm⟩) = 1 / 2 := by
      change G.transitionMatrix σ (satSV φ) (satClV ⟨0, hm⟩) = 1 / 2
      rw [G.transitionMatrix_stochastic σ hne hinfo.1, hinfo.2.2]; simp
    calc u (satSV φ) = ∑ w, P (satSV φ) w * u w := hsum
      _ = P (satSV φ) (satClV ⟨0, hm⟩) * u (satClV ⟨0, hm⟩) +
          P (satSV φ) (satTAllV φ) * u (satTAllV φ) := by rw [hsub, Finset.sum_pair hne_pair]
      _ = (1 : ℝ) / 2 * u (satClV ⟨0, hm⟩) := by rw [hPs0, hu_tall]; ring
  -- (2) At every literal vertex `(C_i, r)`: `u (satLitV i r) = d i r + s i r * u (satNextFin i)`
  have hu_lit : ∀ (i : Fin φ.clauses.length) (r : Fin 3),
      u (satLitV i r) = P (satLitV i r) t + P (satLitV i r) (satNextFin i) * u (satNextFin i) := by
    intro i r
    have hsum : u (satLitV i r) = ∑ w, P (satLitV i r) w * u w :=
      expectedReward_eq_sum hP hTabs (fun w => if w = t then 1 else 0) (satLitV i r)
    have hinfo := satGame_litV_info hφ i r
    have ht_ne_nxt : t ≠ satNextFin i := satNextFin_ne_of_ge i t (by omega)
    have htwo : ∀ (w₀ : Fin (satGameOfNorm φ).numVertices),
        w₀ ∈ G.terminals → w₀ ≠ satNextFin i →
        (∀ w, w ≠ w₀ → w ≠ satNextFin i → P (satLitV i r) w = 0) →
        u (satLitV i r) =
          P (satLitV i r) t + P (satLitV i r) (satNextFin i) * u (satNextFin i) := by
      intro w₀ hw₀_term hw₀_ne hsupp
      have hsub : ∑ w, P (satLitV i r) w * u w =
          ∑ w ∈ ({w₀, satNextFin i} : Finset _), P (satLitV i r) w * u w := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hsupp w hw.1 hw.2, zero_mul]
      have hu_w0 : u w₀ = if w₀ = t then 1 else 0 := by
        dsimp only [u]; exact expectedReward_terminal hP hTabs _ hw₀_term
      rw [hsum, hsub, Finset.sum_pair hw₀_ne, hu_w0]
      by_cases hwt : w₀ = t
      · subst hwt; simp
      · have hPt0 : P (satLitV i r) t = 0 := hsupp t (Ne.symm hwt) ht_ne_nxt
        simp [hwt, hPt0]
    cases hs : ((φ.clauses.getD i.1 tautClause3).litAt r.1).2
    · obtain ⟨_, ho, he⟩ := hinfo.2 hs
      have hne : (G.edges (satLitV i r)).Nonempty := by rw [he]; exact ⟨satTSolverV φ, by simp⟩
      refine htwo (satTSolverV φ)
        ((satGame_terminal_iff hφ _).mpr (by rw [satTSolverV_val]; omega))
        (satNextFin_ne_of_ge i (satTSolverV φ) (by rw [satTSolverV_val]; omega))
        fun w h1 h2 => ?_
      change G.transitionMatrix σ (satLitV i r) w = 0
      rw [G.transitionMatrix_player σ hne ho]
      exact (σ _).support_subset _ _ (by rw [he]; simp [h1, h2])
    · obtain ⟨hx, _, _, hzero_pos⟩ := satLitV_pos_prob hφ σ i r hs
      exact htwo (satTVarV ⟨_, hx⟩)
        ((satGame_terminal_iff hφ _).mpr (by rw [satTVarV_val]; omega))
        (satNextFin_ne_of_ge i (satTVarV ⟨_, hx⟩) (by rw [satTVarV_val]; omega))
        hzero_pos
  -- (3) At every clause vertex `C_i`: `u (satClV i) = a i + b i * u (satNextFin i)`
  have hu_cl : ∀ i : Fin φ.clauses.length,
      u (satClV i) =
        (∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) t) +
        (∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) (satNextFin i)) *
          u (satNextFin i) := by
    intro i
    have hsum : u (satClV i) = ∑ w, P (satClV i) w * u w :=
      expectedReward_eq_sum hP hTabs (fun w => if w = t then 1 else 0) (satClV i)
    have ho := satGame_clV_owner hφ i
    have he := satGame_clV_edges hφ i
    have hne : (G.edges (satClV i)).Nonempty := by rw [he]; exact ⟨satLitV i 0, by simp⟩
    have hsub : ∑ w, P (satClV i) w * u w =
        ∑ w ∈ G.edges (satClV i), P (satClV i) w * u w := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      change G.transitionMatrix σ (satClV i) w * u w = 0
      rw [G.transitionMatrix_player σ hne ho, (σ _).support_subset _ _ hw, zero_mul]
    have h01 : satLitV i 0 ≠ satLitV i 1 := by
      intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
    have h02 : satLitV i 0 ≠ satLitV i 2 := by
      intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
    have h12 : satLitV i 1 ≠ satLitV i 2 := by
      intro h; have := congrArg Fin.val h; simp only [satLitV_val] at this; omega
    rw [hsum, hsub, he, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton,
      Fin.sum_univ_three, Fin.sum_univ_three, hu_lit i 0, hu_lit i 1, hu_lit i 2]
    ring
  refine ⟨hu_s, hu_lit, hu_cl, ?_⟩
  -- (4) Unroll around the 1-lap cycle
  have hrec : ∀ i : Fin φ.clauses.length,
      u (satClV i) =
        (∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) t) +
        (∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) (satNextFin i)) *
          (if h : i.1 + 1 < φ.clauses.length then u (satClV ⟨i.1 + 1, h⟩) else u (satSV φ)) := by
    intro i
    have hnxt_eq : u (satNextFin i) =
        if h : i.1 + 1 < φ.clauses.length then u (satClV ⟨i.1 + 1, h⟩) else u (satSV φ) := by
      rw [satNextFin_eq]; split_ifs <;> rfl
    rw [← hnxt_eq]
    exact hu_cl i
  have hunroll := satUnroll_cl hm (fun i => u (satClV i))
    (fun i => ∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) t)
    (fun i => ∑ r : Fin 3, P (satClV i) (satLitV i r) * P (satLitV i r) (satNextFin i))
    (u (satSV φ)) hrec
  rw [hu_s] at hunroll
  linarith

/-! ### Claim `claim:payoff_solver` (`main.tex:1453-1473`) -/

/-- **Claim `claim:payoff_solver` (`main.tex:1453-1473`)**: In `𝒢^φ`, if Solver's expected payoff
is at least `1 - 2^{-3m}` and at clause `i` Solver plays a negative literal `(C_i, r₀)` with
probability at least `1/3`, then player `x` transitions from `(C_i, r₀)` to `t_solver` with
probability at most `(3 · 2^m - 2) / (2 · 2^{3m} - 1)`. -/
theorem satGame_claim_payoff_solver {φ : Norm3CNF} (hφ : φ.Valid)
    (σ : ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).StrategyProfile)
    (hsolver : 1 - 1 / (2 : ℝ) ^ (3 * φ.clauses.length) ≤
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).expectedPayoff
        σ (satSolverPl φ))
    (i : Fin φ.clauses.length) (r₀ : Fin 3)
    (hneg : ((φ.clauses.getD i.1 tautClause3).litAt r₀.1).2 = false)
    (hα : (1 : ℝ) / 3 ≤
      ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satClV i) (satLitV i r₀)) :
    ((satGameOfNorm φ).toStochasticGame (satGameOfNorm_wellFormed hφ)).transitionMatrix
        σ (satLitV i r₀) (satTSolverV φ) ≤
      (3 * (2 : ℝ) ^ φ.clauses.length - 2) / (2 * (2 : ℝ) ^ (3 * φ.clauses.length) - 1) := by
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hTabs : ∀ v ∈ G.terminals, P v v = 1 :=
    fun v hv => G.transitionMatrix_terminal_self σ ((G.mem_terminals v).mp hv)
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hm : 0 < φ.clauses.length := by omega
  let m := φ.clauses.length
  let u := expectedReward P G.terminals (fun w => if w = satTSolverV φ then 1 else 0)
  have hu_01 : ∀ v, 0 ≤ u v ∧ u v ≤ 1 := fun v =>
    ⟨expectedReward_nonneg hP _ (fun _ _ => by split_ifs <;> norm_num) v,
     expectedReward_le_one hP hTabs (fun _ _ => by split_ifs <;> norm_num) v⟩
  have hren := satGame_renewal hφ σ (satTSolverV φ) (by rw [satTSolverV_val])
  have hu_s : u (satSV φ) = (1 : ℝ) / 2 * u (satClV ⟨0, hm⟩) := hren.1
  have hu_lit : ∀ j r, u (satLitV j r) =
      P (satLitV j r) (satTSolverV φ) + P (satLitV j r) (satNextFin j) * u (satNextFin j) :=
    hren.2.1
  have hu_cl : ∀ j, u (satClV j) = ∑ r : Fin 3, P (satClV j) (satLitV j r) * u (satLitV j r) := by
    intro j
    have hcl := hren.2.2.1 j
    change u (satClV j) = _ at hcl
    rw [hcl]
    simp_rw [hu_lit j, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rfl
  let p := u (satClV ⟨0, hm⟩)
  have hp_le : p ≤ 1 / (2 : ℝ) ^ (3 * m) := by
    rw [satGame_expectedPayoff_solver hφ σ] at hsolver
    linarith
  have hα_sum : ∀ j : Fin m, ∑ r : Fin 3, P (satClV j) (satLitV j r) = 1 :=
    fun j => satClV_sum_eq_one hφ σ j
  have hlit_ge_half : ∀ (j : Fin m) (r : Fin 3),
      (1 : ℝ) / 2 * u (satNextFin j) ≤ u (satLitV j r) := by
    intro j r
    rw [hu_lit j r]
    have hnxt_01 := hu_01 (satNextFin j)
    cases hs : ((φ.clauses.getD j.1 tautClause3).litAt r.1).2
    · have hsum : P (satLitV j r) (satTSolverV φ) + P (satLitV j r) (satNextFin j) = 1 :=
        satLitV_neg_sum_eq_one hφ σ j r hs
      have hq_nn := hP.nonneg (satLitV j r) (satTSolverV φ)
      nlinarith
    · obtain ⟨_, _, hPs, _⟩ := satLitV_pos_prob hφ σ j r hs
      have hPq_nn := hP.nonneg (satLitV j r) (satTSolverV φ)
      have hPs' : P (satLitV j r) (satNextFin j) = 1 / 2 := hPs
      rw [hPs']; linarith
  have hcl_ge_half : ∀ j : Fin m,
      (1 : ℝ) / 2 * (if h : j.1 + 1 < m then u (satClV ⟨j.1 + 1, h⟩) else u (satSV φ)) ≤
        u (satClV j) := by
    intro j
    have hnxt_eq : u (satNextFin j) =
        if h : j.1 + 1 < m then u (satClV ⟨j.1 + 1, h⟩) else u (satSV φ) := by
      rw [satNextFin_eq]; split_ifs <;> rfl
    rw [← hnxt_eq, hu_cl j]
    calc (1 : ℝ) / 2 * u (satNextFin j)
        = (∑ r : Fin 3, P (satClV j) (satLitV j r)) * ((1 : ℝ) / 2 * u (satNextFin j)) := by
          rw [hα_sum j, one_mul]
      _ = ∑ r : Fin 3, P (satClV j) (satLitV j r) * ((1 : ℝ) / 2 * u (satNextFin j)) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ r : Fin 3, P (satClV j) (satLitV j r) * u (satLitV j r) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hlit_ge_half j r) (hP.nonneg _ _)
  let q := P (satLitV i r₀) (satTSolverV φ)
  have hq_nn : 0 ≤ q := hP.nonneg _ _
  have hs_i : P (satLitV i r₀) (satNextFin i) = 1 - q := by
    have hsum : q + P (satLitV i r₀) (satNextFin i) = 1 := satLitV_neg_sum_eq_one hφ σ i r₀ hneg
    linarith
  have hq_le_one : q ≤ 1 := by
    have := hP.nonneg (satLitV i r₀) (satNextFin i); linarith
  have hui_lb : (1 : ℝ) / 3 * q + (2 - q) / 3 * u (satNextFin i) ≤ u (satClV i) := by
    rw [hu_cl i, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hrest : ∑ r ∈ Finset.univ.erase r₀, P (satClV i) (satLitV i r) * u (satLitV i r) ≥
        (1 - P (satClV i) (satLitV i r₀)) * ((1 : ℝ) / 2 * u (satNextFin i)) := by
      have hsum_er : ∑ r ∈ Finset.univ.erase r₀, P (satClV i) (satLitV i r) =
          1 - P (satClV i) (satLitV i r₀) := by
        have := hα_sum i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at this
        linarith
      calc (1 - P (satClV i) (satLitV i r₀)) * ((1 : ℝ) / 2 * u (satNextFin i))
          = ∑ r ∈ Finset.univ.erase r₀,
              P (satClV i) (satLitV i r) * ((1 : ℝ) / 2 * u (satNextFin i)) := by
            rw [← Finset.sum_mul, hsum_er]
        _ ≤ ∑ r ∈ Finset.univ.erase r₀, P (satClV i) (satLitV i r) * u (satLitV i r) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (hlit_ge_half i r) (hP.nonneg _ _)
    have hlit0 : u (satLitV i r₀) = q + (1 - q) * u (satNextFin i) := by
      rw [hu_lit i r₀, hs_i]
    have hnxt_01 := hu_01 (satNextFin i)
    have hcoeff_nn : 0 ≤ q + ((1 : ℝ) / 2 - q) * u (satNextFin i) := by nlinarith
    have hα' : (1 : ℝ) / 3 ≤ P (satClV i) (satLitV i r₀) := hα
    have hα_mul : (1 : ℝ) / 3 * (q + ((1 : ℝ) / 2 - q) * u (satNextFin i)) ≤
        P (satClV i) (satLitV i r₀) * (q + ((1 : ℝ) / 2 - q) * u (satNextFin i)) :=
      mul_le_mul_of_nonneg_right hα' hcoeff_nn
    rw [hlit0]
    linarith
  have hleft : ((1 : ℝ) / 2) ^ i.1 * u (satClV i) ≤ p := by
    have h := satChain_ge_half_pow_left (u := fun j : Fin m => u (satClV j)) hm hcl_ge_half i.1 i.2
    simpa only [Fin.eta] using h
  have hright : ((1 : ℝ) / 2) ^ (m - i.1) * p ≤ u (satNextFin i) := by
    have hr := satChain_ge_half_pow_right (u := fun j : Fin m => u (satClV j)) hcl_ge_half
      (m - 1 - i.1) i rfl
    have hnxt_eq : u (satNextFin i) =
        if h : i.1 + 1 < m then u (satClV ⟨i.1 + 1, h⟩) else u (satSV φ) := by
      rw [satNextFin_eq]; split_ifs <;> rfl
    rw [hnxt_eq]
    have hexp : m - i.1 = (m - 1 - i.1) + 1 := by omega
    rw [hu_s] at hr ⊢
    rw [hexp, pow_succ]
    linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2_3m_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * m) := by positivity
  have hpow_i : ((1 : ℝ) / 2) ^ m * 2 ≤ ((1 : ℝ) / 2) ^ i.1 := by
    have h1 : ((1 : ℝ) / 2) ^ (m - 1) ≤ ((1 : ℝ) / 2) ^ i.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ((1 : ℝ) / 2) ^ m * 2 = ((1 : ℝ) / 2) ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    linarith
  have hpow_prod : ((1 : ℝ) / 2) ^ i.1 * ((1 : ℝ) / 2) ^ (m - i.1) = ((1 : ℝ) / 2) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
  have hp_ge_main :
      (2 / 3 : ℝ) * ((1 : ℝ) / 2) ^ m * q + (2 - q) / 3 * ((1 : ℝ) / 2) ^ m * p ≤ p := by
    have hpow_i_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ i.1 := by positivity
    have h2q_nn : (0 : ℝ) ≤ (2 - q) / 3 := by linarith
    have hstep1 : ((1 : ℝ) / 2) ^ i.1 *
        ((1 : ℝ) / 3 * q + (2 - q) / 3 * (((1 : ℝ) / 2) ^ (m - i.1) * p)) ≤ p := by
      calc ((1 : ℝ) / 2) ^ i.1 *
            ((1 : ℝ) / 3 * q + (2 - q) / 3 * (((1 : ℝ) / 2) ^ (m - i.1) * p))
          ≤ ((1 : ℝ) / 2) ^ i.1 * ((1 : ℝ) / 3 * q + (2 - q) / 3 * u (satNextFin i)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hright h2q_nn)) hpow_i_nn
        _ ≤ ((1 : ℝ) / 2) ^ i.1 * u (satClV i) := mul_le_mul_of_nonneg_left hui_lb hpow_i_nn
        _ ≤ p := hleft
    have hq_term : (2 / 3 : ℝ) * ((1 : ℝ) / 2) ^ m * q ≤
        ((1 : ℝ) / 2) ^ i.1 * ((1 : ℝ) / 3 * q) := by
      have : (2 / 3 : ℝ) * ((1 : ℝ) / 2) ^ m * q =
          (((1 : ℝ) / 2) ^ m * 2) * ((1 : ℝ) / 3 * q) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hpow_i (by linarith)
    have hp_term : (2 - q) / 3 * ((1 : ℝ) / 2) ^ m * p =
        ((1 : ℝ) / 2) ^ i.1 * ((2 - q) / 3 * (((1 : ℝ) / 2) ^ (m - i.1) * p)) := by
      rw [← hpow_prod]; ring
    linarith
  have hmul : 2 * q ≤ (3 * (2 : ℝ) ^ m - 2 + q) * p := by
    have hinv : (2 : ℝ) ^ m * ((1 : ℝ) / 2) ^ m = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ h2m_pos.ne']
    have hscaled :=
      mul_le_mul_of_nonneg_left hp_ge_main (show (0 : ℝ) ≤ 3 * (2 : ℝ) ^ m by positivity)
    have hsimp : 3 * (2 : ℝ) ^ m *
        ((2 / 3 : ℝ) * ((1 : ℝ) / 2) ^ m * q + (2 - q) / 3 * ((1 : ℝ) / 2) ^ m * p) =
        2 * q + (2 - q) * p := by
      calc 3 * (2 : ℝ) ^ m *
            ((2 / 3 : ℝ) * ((1 : ℝ) / 2) ^ m * q + (2 - q) / 3 * ((1 : ℝ) / 2) ^ m * p)
          = 2 * ((2 : ℝ) ^ m * ((1 : ℝ) / 2) ^ m) * q +
            (2 - q) * ((2 : ℝ) ^ m * ((1 : ℝ) / 2) ^ m) * p := by ring
        _ = 2 * q + (2 - q) * p := by rw [hinv]; ring
    linarith
  have h2m_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hq_bound1 : 2 * q ≤ (3 * (2 : ℝ) ^ m - 2 + q) * (1 / (2 : ℝ) ^ (3 * m)) :=
    hmul.trans (mul_le_mul_of_nonneg_left hp_le (by linarith))
  have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (3 * m) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * m) := one_le_pow₀ (by norm_num); linarith
  change q ≤ (3 * (2 : ℝ) ^ m - 2) / (2 * (2 : ℝ) ^ (3 * m) - 1)
  rw [le_div_iff₀ hden_pos]
  have hscaled2 := mul_le_mul_of_nonneg_right hq_bound1 h2_3m_pos.le
  have hcancel : (3 * (2 : ℝ) ^ m - 2 + q) * (1 / (2 : ℝ) ^ (3 * m)) * (2 : ℝ) ^ (3 * m) =
      3 * (2 : ℝ) ^ m - 2 + q := by field_simp
  rw [hcancel] at hscaled2
  linarith

/-! ### Proposition 2 (`main.tex:1430-1512`): Unsatisfiable `φ` ⇒ No `2^{-3m}`-CNE -/

/-- **Proposition 2 (`main.tex:1430-1512`)**: If a valid `Norm3CNF` `φ` (`m ≥ 8`) is unsatisfiable,
then `𝒢^φ` admits no `2^{-3m}`-constrained stationary Nash equilibrium. -/
theorem satGame_unsat_implies_no_eps_CNE {φ : Norm3CNF} (hφ : φ.Valid)
    (hunsat : ¬ φ.Satisfiable) :
    let hg := satGameOfNorm_wellFormed hφ
    ∀ σ, ¬ ((satGameOfNorm φ).toStochasticGame hg).IsEpsConstrainedNashEquilibrium
      (satGameOfNorm φ).eps.val
      ((satGameOfNorm φ).lowerVec hg) ((satGameOfNorm φ).upperVec hg) σ := by
  dsimp only
  intro σ ⟨hNE, hCon⟩
  let hg := satGameOfNorm_wellFormed hφ
  let G := (satGameOfNorm φ).toStochasticGame hg
  let P := G.transitionMatrix σ
  have hP : IsStochastic P := G.transitionMatrix_isStochastic σ
  have hm8 : 8 ≤ φ.clauses.length := hφ.clauses_ge
  have hm : 0 < φ.clauses.length := by omega
  let m := φ.clauses.length
  let ε : ℝ := 1 / (2 : ℝ) ^ (3 * m)
  have heps_eq : (satGameOfNorm φ).eps.val = ε := by
    rw [satGameOfNorm_eps, BinRat.val_mk]; dsimp only [ε, m]; norm_cast
  rw [heps_eq] at hNE hCon
  have hsolver : 1 - ε ≤ G.expectedPayoff σ (satSolverPl φ) := by
    have h0 := (hCon (satSolverPl φ)).1
    dsimp only at h0
    rw [(satGameOfNorm φ).lowerVec_apply hg (satSolverPl φ)] at h0
    have hlo : ((satGameOfNorm φ).lower.getD (satSolverPl φ).1 BinRat.zero).val = 1 := by
      rw [satGameOfNorm_lower, satSolverPl_val]; simp [BinRat.val_one]
    rw [hlo] at h0
    exact h0
  have hα_sum : ∀ i : Fin m, ∑ r : Fin 3, P (satClV i) (satLitV i r) = 1 :=
    fun i => satClV_sum_eq_one hφ σ i
  classical
  let ν : ℕ → Bool := fun x =>
    decide (∃ j : Fin m, ∃ r : Fin 3,
      ((φ.clauses.getD j.1 tautClause3).litAt r.1) = (x, true) ∧
      (1 : ℝ) / 3 ≤ P (satClV j) (satLitV j r))
  have hnot_eval : ¬ φ.Eval ν := fun h => hunsat ⟨ν, h⟩
  rw [Norm3CNF.eval_iff] at hnot_eval
  push Not at hnot_eval
  obtain ⟨c, hc_mem, hc0, hc1, hc2⟩ := hnot_eval
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc_mem
  let i : Fin m := ⟨idx, hidx⟩
  have hcl_eq : φ.clauses.getD i.1 tautClause3 = φ.clauses[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  have hfals : ∀ r : Fin 3,
      ν ((φ.clauses.getD i.1 tautClause3).litAt r.1).1 ≠
        ((φ.clauses.getD i.1 tautClause3).litAt r.1).2 := by
    intro r; rw [hcl_eq]
    fin_cases r
    · simpa [Clause3.litAt_zero] using hc0
    · simpa [Clause3.litAt_one] using hc1
    · simpa [Clause3.litAt_two] using hc2
  obtain ⟨r₀, hα_r₀⟩ : ∃ r₀ : Fin 3, (1 : ℝ) / 3 ≤ P (satClV i) (satLitV i r₀) := by
    by_contra hall; push Not at hall
    have hsum := hα_sum i
    rw [Fin.sum_univ_three] at hsum
    linarith [hall 0, hall 1, hall 2]
  let l₀ := (φ.clauses.getD i.1 tautClause3).litAt r₀.1
  have hneg : l₀.2 = false := by
    cases hpol : l₀.2
    · rfl
    · exfalso
      have hν_true : ν l₀.1 = true :=
        decide_eq_true ⟨i, r₀, Prod.ext rfl hpol, hα_r₀⟩
      exact hfals r₀ (by rw [hν_true, hpol])
  have hν_x : ν l₀.1 = true := by
    have hne := hfals r₀
    rw [show ((φ.clauses.getD i.1 tautClause3).litAt r₀.1).2 = false from hneg] at hne
    cases h : ν l₀.1
    · exact absurd h hne
    · rfl
  obtain ⟨j, r₁, hlit_jr1, hα_r₁⟩ := of_decide_eq_true hν_x
  obtain ⟨hx_lt, ho_i, he_i⟩ := (satGame_litV_info hφ i r₀).2 hneg
  let x : Fin φ.numVars := ⟨l₀.1, hx_lt⟩
  let q := P (satLitV i r₀) (satTSolverV φ)
  have hq_claim : q ≤ (3 * (2 : ℝ) ^ m - 2) / (2 * (2 : ℝ) ^ (3 * m) - 1) :=
    satGame_claim_payoff_solver hφ σ hsolver i r₀ hneg hα_r₀
  have hq_le_half : q ≤ 1 / 2 := by
    refine hq_claim.trans ?_
    have h2m_ge : (256 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [this]; exact pow_le_pow_right₀ (by norm_num) hm8
    have h2_3m_eq : (2 : ℝ) ^ (3 * m) = ((2 : ℝ) ^ m) ^ 3 := by rw [mul_comm, pow_mul]
    have hsq : (256 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by nlinarith
    have hcube : (256 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ m) ^ 3 := by nlinarith
    have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (3 * m) - 1 := by rw [h2_3m_eq]; linarith
    rw [div_le_iff₀ hden_pos, h2_3m_eq]
    nlinarith
  let σ_dev : G.Strategy (satVarPl x) :=
    { dist := fun v w =>
        if v = satLitV i r₀ then (if w = satTSolverV φ then 1 else 0)
        else (σ (satVarPl x)).dist v w
      nonneg := fun v w => by
        split_ifs
        · norm_num
        · norm_num
        · exact (σ (satVarPl x)).nonneg v w
      support_subset := fun v w hw => by
        split_ifs with hv hwt
        · subst hv hwt; exfalso; apply hw; rw [he_i]; simp
        · rfl
        · exact (σ (satVarPl x)).support_subset v w hw
      sum_eq_one := fun v ho hne => by
        by_cases hv : v = satLitV i r₀
        · subst hv
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (satTSolverV φ)]
          · simp
          · intro w _ hne; simp [hne]
          · intro hmem; exfalso; apply hmem; rw [he_i]; simp
        · simp only [hv, ↓reduceIte]
          exact (σ (satVarPl x)).sum_eq_one v ho hne }
  let σ' := σ.update (satVarPl x) σ_dev
  let P' := G.transitionMatrix σ'
  have hP' : IsStochastic P' := G.transitionMatrix_isStochastic σ'
  let a_s : Fin m → ℝ := fun k =>
    ∑ r : Fin 3, P (satClV k) (satLitV k r) * P (satLitV k r) (satTSolverV φ)
  let a_x : Fin m → ℝ := fun k =>
    ∑ r : Fin 3, P (satClV k) (satLitV k r) * P (satLitV k r) (satTVarV x)
  let b : Fin m → ℝ := fun k =>
    ∑ r : Fin 3, P (satClV k) (satLitV k r) * P (satLitV k r) (satNextFin k)
  let a'_x : Fin m → ℝ := fun k =>
    ∑ r : Fin 3, P' (satClV k) (satLitV k r) * P' (satLitV k r) (satTVarV x)
  let b' : Fin m → ℝ := fun k =>
    ∑ r : Fin 3, P' (satClV k) (satLitV k r) * P' (satLitV k r) (satNextFin k)
  have ha_s_nn : ∀ k, 0 ≤ a_s k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _)
  have ha_x_nn : ∀ k, 0 ≤ a_x k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _)
  have hb_nn : ∀ k, 0 ≤ b k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _)
  have hb'_nn : ∀ k, 0 ≤ b' k := fun k =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hP'.nonneg _ _) (hP'.nonneg _ _)
  have hb_le1 : ∀ k, b k ≤ 1 := fun k => by
    calc b k ≤ ∑ r : Fin 3, P (satClV k) (satLitV k r) * 1 :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hP.le_one _ _) (hP.nonneg _ _)
      _ = 1 := by simp [hα_sum k]
  have hab_ge_half : ∀ k : Fin m, (1 : ℝ) / 2 ≤ a_s k + b k := by
    intro k
    have hlit_sum : ∀ r : Fin 3,
        (1 : ℝ) / 2 ≤ P (satLitV k r) (satTSolverV φ) + P (satLitV k r) (satNextFin k) := by
      intro r
      cases hs : ((φ.clauses.getD k.1 tautClause3).litAt r.1).2
      · have hsum : P (satLitV k r) (satTSolverV φ) + P (satLitV k r) (satNextFin k) = 1 :=
          satLitV_neg_sum_eq_one hφ σ k r hs
        linarith
      · obtain ⟨_, _, hPs, _⟩ := satLitV_pos_prob hφ σ k r hs
        have hnn := hP.nonneg (satLitV k r) (satTSolverV φ)
        have hPs' : P (satLitV k r) (satNextFin k) = 1 / 2 := hPs
        linarith
    calc (1 : ℝ) / 2 = (∑ r : Fin 3, P (satClV k) (satLitV k r)) * ((1 : ℝ) / 2) := by
          rw [hα_sum k, one_mul]
      _ = ∑ r : Fin 3, P (satClV k) (satLitV k r) * ((1 : ℝ) / 2) := by rw [Finset.sum_mul]
      _ ≤ ∑ r : Fin 3, P (satClV k) (satLitV k r) *
            (P (satLitV k r) (satTSolverV φ) + P (satLitV k r) (satNextFin k)) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hlit_sum r) (hP.nonneg _ _)
      _ = a_s k + b k := by
          dsimp only [a_s, b]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hpref_lb : ∀ k ≤ m, (3 : ℝ) / 4 * ((1 : ℝ) / 2) ^ m ≤ satPref m b k := by
    intro k hk
    have hren_s := satGame_renewal hφ σ (satTSolverV φ) (by rw [satTSolverV_val])
    let u_s := expectedReward P G.terminals (fun w => if w = satTSolverV φ then 1 else 0)
    have hus_le : u_s (satClV ⟨0, hm⟩) ≤ ε := by
      rw [satGame_expectedPayoff_solver hφ σ] at hsolver
      linarith
    have hAs_le : ∑ l ∈ Finset.range k,
        (if h : l < m then satPref m b l * a_s ⟨l, h⟩ else 0) ≤ ε := by
      have hsub : ∑ l ∈ Finset.range k,
          (if h : l < m then satPref m b l * a_s ⟨l, h⟩ else 0) ≤
          ∑ l ∈ Finset.range m,
          (if h : l < m then satPref m b l * a_s ⟨l, h⟩ else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun l _ _ => by
          split_ifs with h
          · exact mul_nonneg (satPref_nonneg hb_nn l) (ha_s_nn ⟨l, h⟩)
          · exact le_rfl
      have hsum_eq : (∑ l ∈ Finset.range m,
          if h : l < m then satPref m b l * a_s ⟨l, h⟩ else 0) =
          ∑ l : Fin m, satPref m b l.1 * a_s l := by
        rw [← Fin.sum_univ_eq_sum_range (fun l =>
          if h : l < m then satPref m b l * a_s ⟨l, h⟩ else 0) m]
        exact Finset.sum_congr rfl fun l _ => by simp [l.2]
      have hR_nn : 0 ≤ (1 : ℝ) / 2 * satPref m b m := by linarith [satPref_nonneg hb_nn m]
      have hus_nn : 0 ≤ u_s (satClV ⟨0, hm⟩) :=
        expectedReward_nonneg hP _ (fun _ _ => by split_ifs <;> norm_num) _
      have hAs_eq : ∑ l : Fin m, satPref m b l.1 * a_s l =
          u_s (satClV ⟨0, hm⟩) * (1 - (1 : ℝ) / 2 * satPref m b m) := hren_s.2.2.2.symm
      nlinarith
    have hge := satPref_add_sum_ge ha_s_nn hb_nn hab_ge_half hk
    have hpow_k : ((1 : ℝ) / 2) ^ m ≤ ((1 : ℝ) / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hε_le : ε ≤ (1 : ℝ) / 4 * ((1 : ℝ) / 2) ^ m := by
      have h1 : ε = ((1 : ℝ) / 2) ^ (3 * m) := by dsimp [ε]; rw [one_div_pow]
      have h2 : ((1 : ℝ) / 2) ^ (3 * m) = (((1 : ℝ) / 2) ^ m) ^ 2 * ((1 : ℝ) / 2) ^ m := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h3 : (((1 : ℝ) / 2) ^ m) ^ 2 ≤ 1 / 4 := by
        have h4 : ((1 : ℝ) / 2) ^ m ≤ 1 / 2 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m)).trans_eq (pow_one _)
        have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
        nlinarith
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have hP'_cl : ∀ k : Fin m, ∀ w, P' (satClV k) w = P (satClV k) w := by
    intro k w
    have ho := satGame_clV_owner hφ k
    have he := satGame_clV_edges hφ k
    have hne : (G.edges (satClV k)).Nonempty := by rw [he]; exact ⟨satLitV k 0, by simp⟩
    have hpne : satSolverPl φ ≠ satVarPl x := by
      intro h; have := congrArg Fin.val h; rw [satSolverPl_val, satVarPl_val] at this; omega
    change G.transitionMatrix σ' (satClV k) w = G.transitionMatrix σ (satClV k) w
    rw [G.transitionMatrix_player σ' hne ho, G.transitionMatrix_player σ hne ho]
    dsimp only [σ']; rw [StochasticGame.StrategyProfile.update_of_ne σ hpne σ_dev]
  have hP'_lit_ne : ∀ (k : Fin m) (r : Fin 3), (k ≠ i ∨ r ≠ r₀) →
      ∀ w, P' (satLitV k r) w = P (satLitV k r) w := by
    intro k r hne_kr w
    have hvne : satLitV k r ≠ satLitV i r₀ := by
      intro h; have := congrArg Fin.val h; rw [satLitV_val, satLitV_val] at this
      have hk := k.2; have hi := i.2; have hr := r.2; have hr0 := r₀.2
      rcases hne_kr with hki | hrr
      · exact hki (Fin.ext (by omega))
      · exact hrr (Fin.ext (by omega))
    have hinfo := satGame_litV_info hφ k r
    change G.transitionMatrix σ' (satLitV k r) w = G.transitionMatrix σ (satLitV k r) w
    cases hs : ((φ.clauses.getD k.1 tautClause3).litAt r.1).2
    · obtain ⟨hx', ho, he⟩ := hinfo.2 hs
      have hne : (G.edges (satLitV k r)).Nonempty := by rw [he]; exact ⟨satTSolverV φ, by simp⟩
      rw [G.transitionMatrix_player σ' hne ho, G.transitionMatrix_player σ hne ho]
      dsimp only [σ']
      by_cases hq : satVarPl ⟨_, hx'⟩ = satVarPl x
      · rw [hq, StochasticGame.StrategyProfile.update_self]; simp [σ_dev, hvne]
      · rw [StochasticGame.StrategyProfile.update_of_ne σ hq σ_dev]
    · obtain ⟨_, ho, he, _⟩ := hinfo.1 hs
      have hne : (G.edges (satLitV k r)).Nonempty := by rw [he]; exact ⟨satNextFin k, by simp⟩
      rw [G.transitionMatrix_stochastic σ' hne ho, G.transitionMatrix_stochastic σ hne ho]
  have hP'_ir0 : ∀ w, P' (satLitV i r₀) w = if w = satTSolverV φ then 1 else 0 := by
    intro w
    have hne : (G.edges (satLitV i r₀)).Nonempty := by rw [he_i]; exact ⟨satTSolverV φ, by simp⟩
    change G.transitionMatrix σ' (satLitV i r₀) w = _
    rw [G.transitionMatrix_player σ' hne ho_i]
    change (σ.update (satVarPl x) σ_dev (satVarPl x)).dist (satLitV i r₀) w = _
    rw [StochasticGame.StrategyProfile.update_self]; simp [σ_dev]
  have ha'_eq : ∀ k : Fin m, a'_x k = a_x k := by
    intro k
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hP'_cl k]
    by_cases hkr : k = i ∧ r = r₀
    · obtain ⟨hk_eq, hr_eq⟩ := hkr
      rw [hk_eq, hr_eq]
      have hne_tx : satTVarV x ≠ satTSolverV φ := by
        intro h; have := congrArg Fin.val h; rw [satTVarV_val, satTSolverV_val] at this; omega
      have hP_zero : P (satLitV i r₀) (satTVarV x) = 0 := by
        have hne : (G.edges (satLitV i r₀)).Nonempty := by
          rw [he_i]; exact ⟨satTSolverV φ, by simp⟩
        change G.transitionMatrix σ (satLitV i r₀) (satTVarV x) = 0
        rw [G.transitionMatrix_player σ hne ho_i]
        have hne_nxt : satTVarV x ≠ satNextFin i :=
          satNextFin_ne_of_ge i (satTVarV x) (by rw [satTVarV_val]; omega)
        exact (σ _).support_subset _ _ (by rw [he_i]; simp [hne_tx, hne_nxt])
      rw [hP'_ir0, hP_zero]; simp [hne_tx]
    · have hdisj : k ≠ i ∨ r ≠ r₀ := by tauto
      rw [hP'_lit_ne k r hdisj]
  have hb'_eq : ∀ l : Fin m, l ≠ i → b' l = b l := by
    intro l hli
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hP'_cl l, hP'_lit_ne l r (Or.inl hli)]
  have hbi_drop : (1 : ℝ) / 6 ≤ b i - b' i := by
    have hne_end : satNextFin i ≠ satTSolverV φ :=
      (satNextFin_ne_of_ge i (satTSolverV φ) (by rw [satTSolverV_val]; omega)).symm
    have hsub_eq : b i - b' i = P (satClV i) (satLitV i r₀) * P (satLitV i r₀) (satNextFin i) := by
      dsimp only [b, b']
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
      · rw [hP'_cl i, hP'_ir0]; simp only [hne_end, ↓reduceIte]; ring
      · intro r _ hne; rw [hP'_cl i, hP'_lit_ne i r (Or.inr hne)]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs_i : P (satLitV i r₀) (satNextFin i) = 1 - q := by
      have hsum : q + P (satLitV i r₀) (satNextFin i) = 1 := satLitV_neg_sum_eq_one hφ σ i r₀ hneg
      linarith
    rw [hsub_eq, hs_i]
    nlinarith
  have hb'_le : ∀ l : Fin m, b' l ≤ b l := by
    intro l
    by_cases hli : l = i
    · subst hli; linarith
    · rw [hb'_eq l hli]
  let A_x : ℝ := ∑ k : Fin m, satPref m b k.1 * a_x k
  let A'_x : ℝ := ∑ k : Fin m, satPref m b' k.1 * a'_x k
  have hAx_ge : (1 : ℝ) / 8 * ((1 : ℝ) / 2) ^ m ≤ A_x := by
    have haj : (1 : ℝ) / 6 ≤ a_x j := by
      have hpol_j : ((φ.clauses.getD j.1 tautClause3).litAt r₁.1).2 = true :=
        congrArg Prod.snd hlit_jr1
      obtain ⟨hx', hpr_j, _, _⟩ := satLitV_pos_prob hφ σ j r₁ hpol_j
      have htx_eq : satTVarV ⟨((φ.clauses.getD j.1 tautClause3).litAt r₁.1).1, hx'⟩ =
          satTVarV x := Fin.ext (by
        have hfst := congrArg Prod.fst hlit_jr1
        rw [satTVarV_val, satTVarV_val]; dsimp only [x] at hfst ⊢; omega)
      have hP_jr1 : P (satLitV j r₁) (satTVarV x) = 1 / 2 := by
        rw [← htx_eq]; exact hpr_j
      have hle_sum : P (satClV j) (satLitV j r₁) * P (satLitV j r₁) (satTVarV x) ≤ a_x j :=
        Finset.single_le_sum (fun r _ => mul_nonneg (hP.nonneg _ _) (hP.nonneg _ _))
          (Finset.mem_univ r₁)
      rw [hP_jr1] at hle_sum
      linarith
    have hle_A : satPref m b j.1 * a_x j ≤ A_x :=
      Finset.single_le_sum (fun k _ => mul_nonneg (satPref_nonneg hb_nn k.1) (ha_x_nn k))
        (Finset.mem_univ j)
    have hpj := hpref_lb j.1 (le_of_lt j.2)
    have h2m_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
    nlinarith
  have hA'_le : A'_x ≤ A_x := Finset.sum_le_sum fun k _ => by
    rw [ha'_eq k]
    exact mul_le_mul_of_nonneg_right (satPref_mono_of_le hb'_nn hb'_le k.1) (ha_x_nn k)
  let R : ℝ := (1 : ℝ) / 2 * satPref m b m
  let R' : ℝ := (1 : ℝ) / 2 * satPref m b' m
  have hR_drop : (1 : ℝ) / 16 * ((1 : ℝ) / 2) ^ m ≤ R - R' := by
    have hdiff := satPref_sub_of_eq_except i hb_nn hb_le1 (hb'_le i) hb'_eq
    have hpm := hpref_lb m le_rfl
    have h2m_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
    dsimp only [R, R']
    nlinarith
  have hren_x := satGame_renewal hφ σ (satTVarV x) (by rw [satTVarV_val]; omega)
  have hren_x' := satGame_renewal hφ σ' (satTVarV x) (by rw [satTVarV_val]; omega)
  let p_x := expectedReward P G.terminals (fun w => if w = satTVarV x then 1 else 0)
    (satClV ⟨0, hm⟩)
  let p'_x := expectedReward P' G.terminals (fun w => if w = satTVarV x then 1 else 0)
    (satClV ⟨0, hm⟩)
  have hgt_eps : ε < p_x - p'_x :=
    satRenewal_gap_gt_eps hm8 hren_x.2.2.2 hren_x'.2.2.2 hA'_le hAx_ge hR_drop
      (by dsimp only [R']; linarith [satPref_nonneg hb'_nn m])
      (by dsimp only [R]; linarith [satPref_le_one hb_nn hb_le1 m])
  have hdev := hNE (satVarPl x) σ_dev
  have hpay_σ : G.expectedPayoff σ (satVarPl x) = 1 - p_x := satGame_expectedPayoff_var hφ σ x
  have hpay_σ' : G.expectedPayoff σ' (satVarPl x) = 1 - p'_x := satGame_expectedPayoff_var hφ σ' x
  change G.expectedPayoff σ' (satVarPl x) - ε ≤ G.expectedPayoff σ (satVarPl x) at hdev
  rw [hpay_σ, hpay_σ'] at hdev
  linarith

/-! ### Headline NP-Hardness Theorem (`main.tex:1477-1483`) -/

/-- **Theorem (`sec:lowerbounds` / Appendix C, `main.tex:1477-1483`)**: The approximate constrained
stationary Nash equilibrium promise problem `approxConstrainedNEProblem` is **NP-hard** (every
problem in `NP` reduces to it in deterministic polynomial time). -/
theorem approxConstrainedNEProblem_npHard :
    PromiseProblem.NPHard encGameInstance approxConstrainedNEProblem := by
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT ?_
  refine ⟨satGameInstance, computableInPolyTime_satGameInstance, ?_, ?_⟩
  · intro φ hφ_sat
    have hval := norm3CNF_valid φ
    have hsat := (norm3CNF_satisfiable_iff φ).mpr hφ_sat
    refine ⟨satGameOfNorm_wellFormed hval, ?_, satGame_sat_implies_exact_CNE hval hsat⟩
    rw [satGameInstance_eq, satGameOfNorm_eps, BinRat.val_mk]
    positivity
  · intro φ hφ_unsat
    have hval := norm3CNF_valid φ
    have hunsat : ¬ (norm3CNF φ).Satisfiable := fun h =>
      hφ_unsat ((norm3CNF_satisfiable_iff φ).mp h)
    refine ⟨satGameOfNorm_wellFormed hval, ?_, satGame_unsat_implies_no_eps_CNE hval hunsat⟩
    rw [satGameInstance_eq, satGameOfNorm_eps, BinRat.val_mk]
    positivity

end Papers.arxiv_2508_15356
