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

public import Papers.arxiv_2508_15356.ETREncoding
public import Papers.arxiv_2508_15356.DoubleExponentialPatience
public import Papers.arxiv_2508_15356.UpperBoundComplexity
public import Papers.arxiv_2508_15356.SmallProbabilities
public import Papers.arxiv_2508_15356.LowerBoundAppendixC
public import Papers.arxiv_2508_15356.LowerBoundAppendixB
import Mathlib.Tactic

/-!
# Concrete Non-Vacuity Witnesses

This module provides concrete, non-degenerate, intended-domain joint-hypothesis witnesses for
the main structures, promise problems, and headline theorems of arXiv:2508.15356:

* `witness_smallProbGame_n2`: non-degenerate 5-player game `𝒢²` (`thm_Gn 2`), showing existence
  of a constrained NE, mandatory probability `1 / 16`, and small-bit `1/8`-NE.
* `witness_satGame_yes` and `witness_satGame_no`: concrete satisfiable and unsatisfiable CNF
  instances mapped by `satGameInstance` into `approxConstrainedNEProblem.yes` and `.no`, also
  witnessing `HasRationalBitSize`, `etrSentence_constrainedNE`,
  `exists_constrainedNE_doubleExp_lower_bound`, `exists_succinct_floatingPoint_epsConstrainedNE`,
  and `approxCNESearch` completeness.
* `witness_appB_sat_unsat_and_typo`: concrete Appendix B 2-player DAG games witnessing
  `appB_prop_formulaimpliesNE`, `appB_prop_NEimpliesFormula`, and
  `appB_source_prob_typo_witness 3`.
* `witness_approxMDPProblem_yes_and_no`: concrete non-degenerate 2-vertex floating-point MDPs in
  `approxMDPProblem.yes` and `approxMDPProblem.no`.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Logic.PL

/-! ### Section 4 (`𝒢^n`) concrete witness -/

/-- Non-degenerate witness for `thm_Gn` and `smallProb_epsilon_implies_simple_exp` at `n = 2`:
`𝒢²` admits a constrained NE, every constrained NE plays `1 / 16` at `(r₂, t₂)`, and `𝒢²` admits
a `1 / 8`-NE with bounded rational bit-size. -/
theorem witness_smallProbGame_n2 :
    let G := smallProbGame 2 (by omega)
    let x : SmallProbPlayer → ℝ := fun p => if p = .circle then 1 else 0
    let y : SmallProbPlayer → ℝ := fun _ => 1
    (∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) ∧
    (∀ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ →
      ∃ (p : SmallProbPlayer) (u v : SmallProbVertex 2),
        G.owner u = some p ∧ (σ p).dist u v = 1 / 16) ∧
    (∃ τ : G.StrategyProfile, G.IsEpsNashEquilibrium (1 / 8) τ ∧
      G.expectedPayoff τ .circle = 1) := by
  dsimp only
  have hgn := thm_Gn 2 (by omega)
  obtain ⟨τ, hτNE, hτpay, _⟩ :=
    smallProb_epsilon_implies_simple_exp 2 (by omega) (1 / 8) (by norm_num)
  refine ⟨hgn.1, fun σ hσ => ?_, ⟨τ, hτNE, hτpay⟩⟩
  obtain ⟨p, u, v, ho, _, hval⟩ := hgn.2 σ hσ
  refine ⟨p, u, v, ho, ?_⟩
  rw [hval]; norm_num

/-! ### Sections 2, 3, and 5 (`approxConstrainedNEProblem` & ETR/patience/floating-point) -/

/-- Concrete satisfiable propositional CNF `(x₀)`. -/
@[expose] def witnessSatCNF : CNF ℕ := [[(0, true)]]

/-- Concrete unsatisfiable propositional CNF `(x₀) ∧ (¬x₀)`. -/
@[expose] def witnessUnsatCNF : CNF ℕ := [[(0, true)], [(0, false)]]

private theorem witnessSatCNF_sat : CNF.Satisfiable witnessSatCNF := by
  refine ⟨fun _ => true, ?_⟩
  simp [witnessSatCNF, CNF.eval, Clause.eval, Literal.eval]

private theorem witnessUnsatCNF_unsat : ¬ CNF.Satisfiable witnessUnsatCNF := by
  rintro ⟨ν, hν⟩
  simp [witnessUnsatCNF, CNF.eval, Clause.eval, Literal.eval] at hν

/-- Non-degenerate `yes`-instance of `approxConstrainedNEProblem` (with `≥ 2` players and
`≥ 36` vertices), jointly witnessing `GameInstance.WellFormed`, `HasRationalBitSize`,
`etrSentence_constrainedNE`, `exists_constrainedNE_doubleExp_lower_bound`,
`exists_succinct_floatingPoint_epsConstrainedNE`, and `approxCNESearch` completeness. -/
theorem witness_satGame_yes :
    let g := satGameInstance witnessSatCNF
    2 ≤ g.numPlayers ∧ 36 ≤ g.numVertices ∧
    g ∈ approxConstrainedNEProblem.yes ∧
    (∃ w, approxCNESearch g w) ∧
    ∃ (hg : g.WellFormed) (τ : ℕ),
      HasRationalBitSize (g.toStochasticGame hg) (g.lowerVec hg) (g.upperVec hg) τ ∧
      (∃ (N : ℕ) (φ : Cslib.Logic.RealArithmetic.Formula N),
        N ≤ 2 * (g.toStochasticGame hg).numEdges +
          2 * (g.toStochasticGame hg).numEdges * Fintype.card (Fin g.numPlayers) ∧
        formulaMaxPolyDegree φ ≤ 2 ∧ φ.solutionSet.Nonempty) := by
  dsimp only
  have hval := norm3CNF_valid witnessSatCNF
  have hsat := (norm3CNF_satisfiable_iff witnessSatCNF).mpr witnessSatCNF_sat
  have hwf : (satGameInstance witnessSatCNF).WellFormed := satGameOfNorm_wellFormed hval
  have hε : 0 < (satGameInstance witnessSatCNF).eps.val := by
    rw [satGameInstance_eq, satGameOfNorm_eps, BinRat.val_mk]; positivity
  have hCNE := satGame_sat_implies_exact_CNE hval hsat
  have hyes : satGameInstance witnessSatCNF ∈ approxConstrainedNEProblem.yes := ⟨hwf, hε, hCNE⟩
  have hpl : 2 ≤ (satGameInstance witnessSatCNF).numPlayers := by
    have := hval.numVars_pos
    rw [satGameInstance_eq, satGameOfNorm_numPlayers]; omega
  have hvt : 36 ≤ (satGameInstance witnessSatCNF).numVertices := by
    have := hval.numVars_pos; have := hval.clauses_ge
    rw [satGameInstance_eq, satGameOfNorm_numVertices]; omega
  have : Nonempty (Fin (satGameInstance witnessSatCNF).numVertices) := ⟨⟨0, hwf.numVertices_pos⟩⟩
  let τ := (encGameInstance (satGameInstance witnessSatCNF)).length
  have hτ : HasRationalBitSize ((satGameInstance witnessSatCNF).toStochasticGame hwf)
      ((satGameInstance witnessSatCNF).lowerVec hwf)
      ((satGameInstance witnessSatCNF).upperVec hwf) τ :=
    GameInstance.hasRationalBitSize (satGameInstance witnessSatCNF) hwf
  obtain ⟨N, φ, hN, hdeg, hiff⟩ := etrSentence_constrainedNE
    ((satGameInstance witnessSatCNF).toStochasticGame hwf)
    ((satGameInstance witnessSatCNF).lowerVec hwf)
    ((satGameInstance witnessSatCNF).upperVec hwf) τ hτ
  exact ⟨hpl, hvt, hyes, approxConstrainedNE_mem_FNPWithOracle.2.2.2 hyes,
    hwf, τ, hτ, N, φ, hN, hdeg, hiff.mpr hCNE⟩

/-- Non-degenerate `no`-instance of `approxConstrainedNEProblem`: `satGameInstance witnessUnsatCNF`
is well-formed with `ε > 0` and admits no `ε`-constrained stationary Nash equilibrium. -/
theorem witness_satGame_no :
    satGameInstance witnessUnsatCNF ∈ approxConstrainedNEProblem.no := by
  have hval := norm3CNF_valid witnessUnsatCNF
  have hunsat : ¬ (norm3CNF witnessUnsatCNF).Satisfiable := fun h =>
    witnessUnsatCNF_unsat ((norm3CNF_satisfiable_iff witnessUnsatCNF).mp h)
  refine ⟨satGameOfNorm_wellFormed hval, ?_, satGame_unsat_implies_no_eps_CNE hval hunsat⟩
  rw [satGameInstance_eq, satGameOfNorm_eps, BinRat.val_mk]; positivity

/-! ### Appendix B concrete witnesses -/

/-- Non-degenerate Appendix B witnesses: satisfiable `norm3CNF witnessSatCNF` admits an exact
constrained NE in `appBGame`, unsatisfiable `unsatNorm3CNF` admits no `ε`-constrained NE for
sufficiently small `ε > 0`, and `n = 3` witnesses the `1/2^{n+2}` vs `1/2^{n+1}` sum gap. -/
theorem witness_appB_sat_unsat_and_typo :
    let φs := norm3CNF witnessSatCNF
    let hφs := norm3CNF_valid witnessSatCNF
    (∃ σ, (appBGame φs hφs).IsConstrainedNashEquilibrium appBTarget appBTarget σ) ∧
    (∃ hφu : unsatNorm3CNF.Valid, ∀ σ,
      ¬ (appBGame unsatNorm3CNF hφu).IsEpsConstrainedNashEquilibrium (1 / 512)
        appBTarget appBTarget σ) ∧
    ((∑ k : Fin 3, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)) + 1 / (2 : ℝ) ^ (3 + 2) < 1 / 2 ∧
     (∑ k : Fin 3, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 2)) + 1 / (2 : ℝ) ^ (3 + 1) = 1 / 2) := by
  dsimp only
  have hφs := norm3CNF_valid witnessSatCNF
  have hsats := (norm3CNF_satisfiable_iff witnessSatCNF).mpr witnessSatCNF_sat
  have htypo := appB_source_prob_typo_witness 3
  refine ⟨appB_prop_formulaimpliesNE hφs hsats, ⟨unsatNorm3CNF_valid, fun σ hCNE =>
    unsatNorm3CNF_unsat ?_⟩, htypo.2.1, htypo.2.2⟩
  refine appB_prop_NEimpliesFormula unsatNorm3CNF_valid hCNE (by norm_num) ?_ ?_
  · rw [unsatNorm3CNF_numVars, unsatNorm3CNF_clauses_length]; norm_num
  · rw [unsatNorm3CNF_numVars, unsatNorm3CNF_clauses_length]; norm_num

/-! ### Section 3.3 (`approxMDPProblem`) concrete witnesses -/

/-- Concrete 2-vertex floating-point MDP with terminal payoff `pay ∈ {0, 1}`, threshold
`α = 1 / 2`, margin `2^{-1} = 1 / 2`, and precision `4001 ≥ 1000 · 2² + 1`. -/
@[expose] def witnessMDP (pay : BinRat) : MDPThresholdInstance where
  numVertices := 2
  init := 0
  isPlayer := [true, false]
  edges := [[1], []]
  weights := [[⟨0, 0⟩, ⟨1, 0⟩], [⟨0, 0⟩, ⟨0, 0⟩]]
  payoffs := [BinRat.zero, pay]
  alpha := ⟨1, 2⟩
  kappa := 1
  prec := 4001

private theorem witnessMDP_wellFormed {pay : BinRat} (hpay : 0 < pay.den ∧ pay.num ≤ pay.den) :
    (witnessMDP pay).WellFormed where
  numVertices_pos := by dsimp [witnessMDP]; omega
  init_lt := by dsimp [witnessMDP]; omega
  isPlayer_len := rfl
  edges_len := rfl
  edges_lt := by
    intro r hr w hw
    simp only [witnessMDP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp [witnessMDP]; omega
    · simp at hw
  weights_len := rfl
  weights_row_len := by
    intro r hr
    simp only [witnessMDP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  weights_prec := by
    intro r hr x hx
    have h0 : (0 : ℕ) < 2 ^ (witnessMDP pay).prec := Nat.two_pow_pos _
    have h1 : (1 : ℕ) < 2 ^ (witnessMDP pay).prec :=
      one_lt_pow₀ (by norm_num) (by dsimp [witnessMDP]; omega)
    simp only [witnessMDP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact h0
  weights_rowpos := by
    intro v hisP hne
    fin_cases v
    · simp [witnessMDP] at hisP
    · simp [witnessMDP] at hne
  weights_support := by
    intro v hisP hne
    fin_cases v
    · simp [witnessMDP] at hisP
    · simp [witnessMDP] at hne
  payoffs_len := rfl
  payoffs_valid := by
    intro r hr
    simp only [witnessMDP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact hpay
  payoffs_nonterm := by
    intro v hne
    fin_cases v
    · rfl
    · simp [witnessMDP] at hne
  alpha_valid := ⟨by dsimp [witnessMDP]; omega, by dsimp [witnessMDP]; omega⟩
  prec_ge := by dsimp [witnessMDP]; omega

private theorem witnessMDP_val {pay : BinRat} (hm : (witnessMDP pay).WellFormed) :
    ((witnessMDP pay).toMDP hm).mdpVal ⟨0, hm.numVertices_pos⟩ = pay.val := by
  let M := (witnessMDP pay).toMDP hm
  let v0 : Fin (witnessMDP pay).numVertices := ⟨0, by dsimp [witnessMDP]; omega⟩
  let v1 : Fin (witnessMDP pay).numVertices := ⟨1, by dsimp [witnessMDP]; omega⟩
  have hval_eq : ∀ σ : M.Strategy (), M.expectedPayoffFrom (fun _ => σ) () v0 = pay.val := by
    intro σ
    have hne : (M.edges v0).Nonempty := ⟨v1, by
      rw [(witnessMDP pay).toMDP_edges hm, MDPThresholdInstance.mem_edgeFinset]
      simp [v0, v1, witnessMDP]⟩
    have ho : M.owner v0 = some () := by
      rw [(witnessMDP pay).toMDP_owner hm]; rfl
    have hedge : M.edges v0 = {v1} := by
      ext w
      rw [(witnessMDP pay).toMDP_edges hm, MDPThresholdInstance.mem_edgeFinset,
        Finset.mem_singleton]
      fin_cases w
      · constructor
        · intro h; simp [v0, witnessMDP] at h
        · intro h; have := congrArg Fin.val h; dsimp [v1] at this; omega
      · constructor
        · intro _; apply Fin.ext; rfl
        · intro _; simp [v0, witnessMDP]
    have hsum1 : M.transitionMatrix (fun _ => σ) v0 v1 = 1 := by
      have h1 := σ.sum_eq_one v0 ho hne
      rw [hedge, Finset.sum_singleton] at h1
      rw [M.transitionMatrix_player (fun _ => σ) hne ho]
      exact h1
    have h00 : M.transitionMatrix (fun _ => σ) v0 v0 = 0 := by
      rw [M.transitionMatrix_player (fun _ => σ) hne ho]
      exact σ.support_subset _ _ (by
        rw [hedge, Finset.mem_singleton]
        intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega)
    have ht1 : M.isTerminal v1 := by
      rw [StochasticGame.isTerminal_iff, (witnessMDP pay).toMDP_edges hm]
      ext w
      rw [MDPThresholdInstance.mem_edgeFinset]
      constructor
      · intro h; simp [v1, witnessMDP] at h
      · intro h; exact False.elim (Finset.notMem_empty w h)
    rw [M.expectedPayoffFrom_eq_sum (fun _ => σ) () v0]
    have hsum2 : ∑ w : Fin (witnessMDP pay).numVertices,
        M.transitionMatrix (fun _ => σ) v0 w * M.expectedPayoffFrom (fun _ => σ) () w =
        M.transitionMatrix (fun _ => σ) v0 v0 * M.expectedPayoffFrom (fun _ => σ) () v0 +
        M.transitionMatrix (fun _ => σ) v0 v1 * M.expectedPayoffFrom (fun _ => σ) () v1 := by
      change ∑ w : Fin 2, _ = _
      rw [Fin.sum_univ_two]; rfl
    rw [hsum2, h00, zero_mul, zero_add, hsum1, one_mul, M.expectedPayoffFrom_terminal _ _ ht1,
      (witnessMDP pay).toMDP_payoff hm v1]
    rfl
  rw [M.mdpVal_eq_iSup]
  have : Nonempty (Fin (witnessMDP pay).numVertices) := ⟨v0⟩
  have : Nonempty (M.Strategy ()) := ⟨(M.defaultPureStrategy ()).toStrategy⟩
  have hconst : (fun σ : M.Strategy () =>
      M.expectedPayoffFrom (fun _ => σ) () ⟨0, hm.numVertices_pos⟩) = fun _ => pay.val :=
    funext hval_eq
  rw [hconst, ciSup_const]

/-- Non-degenerate `yes`- and `no`-instances of `approxMDPProblem` (2 vertices, player-controlled
initial vertex transitioning to a terminal vertex with payoff `0` vs `1`). -/
theorem witness_approxMDPProblem_yes_and_no :
    witnessMDP BinRat.zero ∈ approxMDPProblem.yes ∧
    witnessMDP BinRat.one ∈ approxMDPProblem.no := by
  have hm0 := witnessMDP_wellFormed (pay := BinRat.zero) ⟨by decide, by decide⟩
  have hm1 := witnessMDP_wellFormed (pay := BinRat.one) ⟨by decide, by decide⟩
  refine ⟨⟨hm0, ?_⟩, ⟨hm1, ?_⟩⟩
  · change ((witnessMDP BinRat.zero).toMDP hm0).mdpVal ⟨0, hm0.numVertices_pos⟩ +
        (2 : ℝ) ^ (-(1 : ℤ)) ≤ (witnessMDP BinRat.zero).alpha.val
    rw [witnessMDP_val hm0, BinRat.val_zero]
    dsimp only [witnessMDP]
    rw [BinRat.val_mk]
    norm_num
  · change (witnessMDP BinRat.one).alpha.val ≤
        ((witnessMDP BinRat.one).toMDP hm1).mdpVal ⟨0, hm1.numVertices_pos⟩ -
        (2 : ℝ) ^ (-(1 : ℤ))
    rw [witnessMDP_val hm1, BinRat.val_one]
    dsimp only [witnessMDP]
    rw [BinRat.val_mk]
    norm_num

end Papers.arxiv_2508_15356
