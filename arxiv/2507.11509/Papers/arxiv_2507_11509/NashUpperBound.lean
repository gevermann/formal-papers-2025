module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.KuhnBridge
public import Papers.arxiv_2507_11509.NFCCEUpperBound
public import CslibFrontier.Computability.Complexity.Classes.ExistsReal
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import CslibFrontier.Logics.RealArithmetic.FormulaTokenDecoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Existential Theory of the Reals Upper Bound for `NashThreshold`

This module proves the `∃ℝ` membership half of Proposition 1 (`theo:Nash-ExistRCom`):
`NashThreshold_mem_ExistsReal : NashThreshold ∈ ExistsReal encEFGInstance`.

Given an `EFGInstance`, we construct a polynomial-size existential real-arithmetic formula
`nashFormula inst` over behavioral-strategy variables `b_{i,I,a}` (indexed by `allISAct G`)
and scaled Bellman variables `Θ_{i,I} = G.cpDenom * θ_{i,I}` (indexed by `allIS G`). Using
`EFGInstance.hasNashEquilibrium_iff_exists_behavior_dp` from `KuhnBridge`, the solution set of
`nashFormula inst` is nonempty if and only if `inst ∈ NashThreshold`. Encoding the formula as a
flat prefix token stream yields a polynomial-time many-one reduction to `Cslib.Complexity.ETR`.
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Prefix Token Helpers for `Term` and `Formula` -/

private abbrev ttConst (z : ℤ) : TermToken := Sum.inl z
private abbrev ttVar (k : ℕ) : TermToken := Sum.inr (Sum.inl k)
private abbrev ttAdd : TermToken := Sum.inr (Sum.inr (Sum.inl ()))
private abbrev ttMul : TermToken := Sum.inr (Sum.inr (Sum.inr ()))

private abbrev ftFalse : FormulaToken := Sum.inl ()
private abbrev ftEqZero (w : List Bool) : FormulaToken := Sum.inr (Sum.inl w)
private abbrev ftLtZero (w : List Bool) : FormulaToken := Sum.inr (Sum.inr (Sum.inl w))
private abbrev ftNot : FormulaToken := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private abbrev ftAnd : FormulaToken := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))

/-- Sum of a list of real-arithmetic terms. -/
@[expose] def termSum {n : ℕ} (ts : List (Term n)) : Term n :=
  ts.foldr Term.add (.const 0)

/-- Product of a list of real-arithmetic terms. -/
@[expose] def termProd {n : ℕ} (ts : List (Term n)) : Term n :=
  ts.foldr Term.mul (.const 1)

/-- Subtraction `a - b` encoded as `a + (-1) * b`. -/
@[expose] def termSub {n : ℕ} (a b : Term n) : Term n :=
  .add a (.mul (.const (-1)) b)

/-- Nonnegativity constraint `0 ≤ t`, encoded as `¬ (t < 0)`. -/
@[expose] def termGeZero {n : ℕ} (t : Term n) : Formula n :=
  .not (.ltZero t)

/-- Conjunction of a list of real-arithmetic formulas. -/
@[expose] def formulaAndList {n : ℕ} (ps : List (Formula n)) : Formula n :=
  ps.foldr Formula.and (.not .false)

private theorem termSum_eval {n : ℕ} (x : Fin n → ℝ) (ts : List (Term n)) :
    (termSum ts).eval x = (ts.map (Term.eval x)).sum := by
  induction ts with
  | nil => simp [termSum, Term.eval]
  | cons t tl ih =>
    simp only [termSum, List.foldr_cons, Term.eval, List.map_cons, List.sum_cons]
    exact congrArg (t.eval x + ·) ih

private theorem termProd_eval {n : ℕ} (x : Fin n → ℝ) (ts : List (Term n)) :
    (termProd ts).eval x = (ts.map (Term.eval x)).prod := by
  induction ts with
  | nil => simp [termProd, Term.eval]
  | cons t tl ih =>
    simp only [termProd, List.foldr_cons, Term.eval, List.map_cons, List.prod_cons]
    exact congrArg (t.eval x * ·) ih

private theorem termSub_eval {n : ℕ} (x : Fin n → ℝ) (a b : Term n) :
    (termSub a b).eval x = a.eval x - b.eval x := by
  simp [termSub, Term.eval]
  ring

private theorem mem_solutionSet_termGeZero {n : ℕ} (x : Fin n → ℝ) (t : Term n) :
    x ∈ (termGeZero t).solutionSet ↔ 0 ≤ t.eval x := by
  simp [termGeZero, Formula.solutionSet]

private theorem mem_solutionSet_formulaAndList {n : ℕ} (x : Fin n → ℝ) (ps : List (Formula n)) :
    x ∈ (formulaAndList ps).solutionSet ↔ ∀ p ∈ ps, x ∈ p.solutionSet := by
  induction ps with
  | nil => simp [formulaAndList, Formula.solutionSet]
  | cons p tl ih =>
    simp only [formulaAndList, List.foldr_cons, Formula.solutionSet, Set.mem_inter_iff,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

private def termTokens {n : ℕ} : Term n → List TermToken
  | .const z => [ttConst z]
  | .var i => [ttVar i.1]
  | .add a b => ttAdd :: (termTokens a ++ termTokens b)
  | .mul a b => ttMul :: (termTokens a ++ termTokens b)

private def formulaTokens {n : ℕ} : Formula n → List FormulaToken
  | .false => [ftFalse]
  | .eqZero t => [ftEqZero (encTerm n t)]
  | .ltZero t => [ftLtZero (encTerm n t)]
  | .not p => ftNot :: formulaTokens p
  | .and p q => ftAnd :: (formulaTokens p ++ formulaTokens q)
  | .or p q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ::
      (formulaTokens p ++ formulaTokens q)

private theorem termTokens_eq_map_encTerm_tokens {n : ℕ} (t : Term n) :
    termTokens t = (encTerm_tokens n t).map TermToken.ofFin := by
  induction t with
  | const z => rfl
  | var i => rfl
  | add a b iha ihb =>
    simp [termTokens, encTerm_tokens, TermToken.ofFin, iha, ihb]
  | mul a b iha ihb =>
    simp [termTokens, encTerm_tokens, TermToken.ofFin, iha, ihb]

private theorem encTerm_eq_encList_termTokens {n : ℕ} (t : Term n) :
    encTerm n t = encList encTermToken (termTokens t) := by
  have h := (termTokensDecoder.decode_eq_some_iff (encTerm n t)
    ((encTerm_tokens n t).map TermToken.ofFin)).mp (termTokensDecoder_decode_encTerm t)
  rw [termTokens_eq_map_encTerm_tokens]
  exact h.symm

private theorem formulaTokens_eq_map_encFormula_tokens {n : ℕ} (p : Formula n) :
    formulaTokens p = (encFormula_tokens n p).map FormulaToken.encodeTerms := by
  induction p with
  | false => rfl
  | eqZero t => rfl
  | ltZero t => rfl
  | not p ih => simp [formulaTokens, encFormula_tokens, FormulaToken.encodeTerms, ih]
  | and p q ihp ihq => simp [formulaTokens, encFormula_tokens, FormulaToken.encodeTerms, ihp, ihq]
  | or p q ihp ihq => simp [formulaTokens, encFormula_tokens, FormulaToken.encodeTerms, ihp, ihq]

private theorem encFormula_eq_encList_formulaTokens {n : ℕ} (p : Formula n) :
    encFormula n p = encList encFormulaToken (formulaTokens p) := by
  have h := (formulaTokensDecoder.decode_eq_some_iff (encFormula n p)
    ((encFormula_tokens n p).map FormulaToken.encodeTerms)).mp
    (formulaTokensDecoder_decode_encFormula p)
  rw [formulaTokens_eq_map_encFormula_tokens]
  exact h.symm

private theorem termTokens_termSum {n : ℕ} (ts : List (Term n)) :
    termTokens (termSum ts) = (ts.map fun t => ttAdd :: termTokens t).flatten ++ [ttConst 0] := by
  induction ts with
  | nil => rfl
  | cons t tl ih =>
    simp only [termSum, List.foldr_cons, termTokens, List.map_cons, List.flatten_cons,
      List.cons_append, List.append_assoc]
    exact congrArg (fun l => ttAdd :: (termTokens t ++ l)) ih

private theorem termTokens_termProd {n : ℕ} (ts : List (Term n)) :
    termTokens (termProd ts) = (ts.map fun t => ttMul :: termTokens t).flatten ++ [ttConst 1] := by
  induction ts with
  | nil => rfl
  | cons t tl ih =>
    simp only [termProd, List.foldr_cons, termTokens, List.map_cons, List.flatten_cons,
      List.cons_append, List.append_assoc]
    exact congrArg (fun l => ttMul :: (termTokens t ++ l)) ih

private theorem termTokens_termSub {n : ℕ} (a b : Term n) :
    termTokens (termSub a b) =
      ttAdd :: (termTokens a ++ (ttMul :: ttConst (-1) :: termTokens b)) := rfl

private theorem formulaTokens_formulaAndList {n : ℕ} (ps : List (Formula n)) :
    formulaTokens (formulaAndList ps) =
      (ps.map fun p => ftAnd :: formulaTokens p).flatten ++ [ftNot, ftFalse] := by
  induction ps with
  | nil => rfl
  | cons p tl ih =>
    simp only [formulaAndList, List.foldr_cons, formulaTokens, List.map_cons, List.flatten_cons,
      List.cons_append, List.append_assoc]
    exact congrArg (fun l => ftAnd :: (formulaTokens p ++ l)) ih

/-! ### 2. Polynomial-Size Existential Real Formula for `NashThreshold` -/

/-- Number of real variables in the `∃ℝ` formula for game `G`: behavioral variables indexed by
`allISAct G`, Bellman variables indexed by `allIS G`, plus one sentinel slot. -/
@[expose] def nashNumVars (G : EFG) : ℕ :=
  (allISAct G).length + (allIS G).length + 1

/-- Index of behavioral variable `b_{i, I, a}` in `nashFormula`. -/
@[expose] def bVarIdx (G : EFG) (i I a : ℕ) : ℕ :=
  (allISAct G).idxOf ((i, I), a)

/-- Index of scaled Bellman variable `Θ_{i, I}` in `nashFormula`. -/
@[expose] def θVarIdx (G : EFG) (i I : ℕ) : ℕ :=
  (allISAct G).length + (allIS G).idxOf (i, I)

/-- `bVarIdx G i I a` is strictly below `nashNumVars G`. -/
theorem bVarIdx_lt (G : EFG) (i I a : ℕ) : bVarIdx G i I a < nashNumVars G := by
  have h := List.idxOf_le_length (l := allISAct G) (a := ((i, I), a))
  unfold bVarIdx nashNumVars
  omega

/-- `θVarIdx G i I` is strictly below `nashNumVars G`. -/
theorem θVarIdx_lt (G : EFG) (i I : ℕ) : θVarIdx G i I < nashNumVars G := by
  have h := List.idxOf_le_length (l := allIS G) (a := (i, I))
  unfold θVarIdx nashNumVars
  omega

/-- Variable term for behavioral probability `b_{i, I, a}`. -/
@[expose] def bVar (G : EFG) (i I a : ℕ) : Term (nashNumVars G) :=
  .var ⟨bVarIdx G i I a, bVarIdx_lt G i I a⟩

/-- Variable term for scaled Bellman value `Θ_{i, I}`. -/
@[expose] def θVar (G : EFG) (i I : ℕ) : Term (nashNumVars G) :=
  .var ⟨θVarIdx G i I, θVarIdx_lt G i I⟩

/-- Behavioral realization-weight term of player `j` reaching node `v`. -/
@[expose] def playerReachTerm (G : EFG) (j v : ℕ) : Term (nashNumVars G) :=
  termProd ((G.playerHistoryFast j v).map fun ia => bVar G j ia.1 ia.2)

/-- Product of all players' behavioral realization weights at node `v`. -/
@[expose] def allReachTerm (G : EFG) (v : ℕ) : Term (nashNumVars G) :=
  termProd ((List.range G.numPlayers).map fun j => playerReachTerm G j v)

/-- Product of all players `j ≠ i`'s behavioral realization weights at node `v`. -/
@[expose] def otherReachTerm (G : EFG) (i v : ℕ) : Term (nashNumVars G) :=
  termProd ((List.range G.numPlayers).map fun j =>
    if decide (j = i) then .const 1 else playerReachTerm G j v)

/-- Scaled leaf-payoff term for player `i` at history `h`. -/
@[expose] def leafPayoffSumTerm (G : EFG) (i : ℕ) (h : List (ℕ × ℕ)) : Term (nashNumVars G) :=
  termSum ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && decide (G.playerHistoryFast i v = h) then
      .mul (.const (G.scaledLeafPayoff v i)) (otherReachTerm G i v)
    else .const 0)

/-- Sum of child Bellman variables `Θ_{i, J}` whose information-set history equals `h`. -/
@[expose] def childThetaSumTerm (G : EFG) (i : ℕ) (h : List (ℕ × ℕ)) : Term (nashNumVars G) :=
  termSum ((G.infoSetsDedup i).map fun J =>
    if decide (G.infoSetHistoryFast i J = h) then θVar G i J else .const 0)

/-- Scaled honest expected payoff term for player `i`. -/
@[expose] def honestPayoffSumTerm (G : EFG) (i : ℕ) : Term (nashNumVars G) :=
  termSum ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v then
      .mul (.const (G.scaledLeafPayoff v i)) (allReachTerm G v)
    else .const 0)

/-- Nonnegativity constraints `b_{i, I, a} ≥ 0`. -/
@[expose] def nashNonnegFormulas (G : EFG) : List (Formula (nashNumVars G)) :=
  (allISAct G).map fun q => termGeZero (bVar G q.1.1 q.1.2 q.2)

/-- Simplex normalization constraints `∑_a b_{i, I, a} - 1 = 0`. -/
@[expose] def nashSumOneFormulas (G : EFG) : List (Formula (nashNumVars G)) :=
  (allIS G).map fun p =>
    .eqZero (termSub (termSum ((List.range (G.arityFast p.1 p.2)).map fun a =>
      bVar G p.1 p.2 a)) (.const 1))

/-- Scaled Bellman constraints `Θ_{i, I'} - (leafPayoffSum + childThetaSum) ≥ 0`. -/
@[expose] def nashBellmanFormulas (G : EFG) : List (Formula (nashNumVars G)) :=
  (allISAct G).map fun q =>
    let h := G.infoSetHistoryFast q.1.1 q.1.2 ++ [(q.1.2, q.2)]
    termGeZero (termSub (θVar G q.1.1 q.1.2)
      (.add (leafPayoffSumTerm G q.1.1 h) (childThetaSumTerm G q.1.1 h)))

/-- Scaled root constraints `honestPayoffSum - (leafPayoffSum [] + childThetaSum []) ≥ 0`. -/
@[expose] def nashRootFormulas (G : EFG) : List (Formula (nashNumVars G)) :=
  (List.range G.numPlayers).map fun i =>
    termGeZero (termSub (honestPayoffSumTerm G i)
      (.add (leafPayoffSumTerm G i []) (childThetaSumTerm G i [])))

/-- Scaled objective threshold constraint `∑_i w_i * honestPayoffSum_i - threshold ≥ 0`. -/
@[expose] def nashObjFormula (inst : EFGInstance) : Formula (nashNumVars inst.game) :=
  termGeZero (termSub
    (termSum ((List.range inst.game.numPlayers).map fun i =>
      .mul (.const (inst.scaledObjWeight i)) (honestPayoffSumTerm inst.game i)))
    (.const inst.scaledObjThresh))

/-- Complete existential real-arithmetic formula deciding `inst ∈ NashThreshold`. -/
@[expose] def nashFormula (inst : EFGInstance) : Formula (nashNumVars inst.game) :=
  if inst.validBool then
    formulaAndList
      (nashNonnegFormulas inst.game ++ nashSumOneFormulas inst.game ++
        nashBellmanFormulas inst.game ++ nashRootFormulas inst.game ++ [nashObjFormula inst])
  else .false

/-! ### 3. Semantic Equivalence with `NashThreshold` -/

private theorem list_sum_map_range_eq_fin {n : ℕ} (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem list_prod_map_range_eq_fin {n : ℕ} (f : ℕ → ℝ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ih, Fin.prod_univ_castSucc]
    rfl

private theorem eval_playerReachTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a)
    (j : Fin G.numPlayers) {v : ℕ} (hv : v < G.nodes.length) :
    (playerReachTerm G j.1 v).eval x = G.behaviorReach (b j) v := by
  unfold playerReachTerm; simp only [EFG.behaviorReach_eq, EFG.behaviorHistReach_eq]
  rw [termProd_eval, List.map_map, G.playerHistoryFast_eq_playerHistory hG.1 hv]
  congr 1
  refine List.map_congr_left fun ia hia => ?_
  have hI : ia.1 ∈ G.infoSetsList j.1 := G.mem_infoSetsList_of_mem_playerHistory hia
  have ha : ia.2 < G.arity j.1 ia.1 := G.action_lt_arity_of_mem_playerHistory hG hia
  simp only [Function.comp_apply, bVar, Term.eval, hI, ha, and_self, ↓reduceDIte]
  exact hb_eq j ⟨ia.1, hI⟩ ⟨ia.2, ha⟩

private theorem eval_allReachTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a)
    {v : ℕ} (hv : v < G.nodes.length) :
    (allReachTerm G v).eval x = ∏ j : Fin G.numPlayers, G.behaviorReach (b j) v := by
  unfold allReachTerm
  rw [termProd_eval, List.map_map, list_prod_map_range_eq_fin]
  refine Finset.prod_congr rfl fun j _ => eval_playerReachTerm hG x b hb_eq j hv

private theorem eval_otherReachTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a)
    (i : Fin G.numPlayers) {v : ℕ} (hv : v < G.nodes.length) :
    (otherReachTerm G i.1 v).eval x =
      ∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v := by
  unfold otherReachTerm
  rw [termProd_eval, List.map_map, list_prod_map_range_eq_fin,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : (Term.eval x (if decide (i.1 = i.1) then Term.const 1 else playerReachTerm G i.1 v)) =
      1 := by simp [Term.eval]
  simp only [Function.comp_apply] at hi ⊢
  rw [hi, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.1 ≠ i.1 := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
  simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact eval_playerReachTerm hG x b hb_eq j hv

private theorem eval_leafPayoffSumTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a)
    (i : Fin G.numPlayers) (h : List (ℕ × ℕ)) :
    (leafPayoffSumTerm G i.1 h).eval x =
      (G.cpDenom : ℝ) *
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v.1) := by
  classical
  unfold leafPayoffSumTerm
  rw [termSum_eval, List.map_map, list_sum_map_range_eq_fin, Finset.mul_sum]
  rw [show G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h) =
      Finset.univ.filter (fun v : Fin G.nodes.length =>
        G.isLeaf v.1 = true ∧ G.playerHistory i.1 v.1 = h) by
    ext v; simp [EFG.leaves_eq]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, G.playerHistoryFast_eq_playerHistory hG.1 v.2]
  by_cases hc : G.isLeaf v.1 = true ∧ G.playerHistory i.1 v.1 = h
  · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, and_self, Term.eval]
    rw [G.scaledLeafPayoff_cast_real hG v.2 i.1, eval_otherReachTerm hG x b hb_eq i v.2]
    ring
  · have hcf : (G.isLeaf v.1 && decide (G.playerHistory i.1 v.1 = h)) = false := by
      cases h1 : G.isLeaf v.1
      · simp
      · have h2 : G.playerHistory i.1 v.1 ≠ h := fun heq => hc ⟨h1, heq⟩
        simp [h2]
    simp [hc, hcf, Term.eval]

private theorem eval_childThetaSumTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (θ : ∀ i : Fin G.numPlayers, G.InfoSet i → ℝ)
    (hθ_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      x ⟨θVarIdx G i.1 I.1, θVarIdx_lt G i.1 I.1⟩ = (G.cpDenom : ℝ) * θ i I)
    (i : Fin G.numPlayers) (h : List (ℕ × ℕ)) :
    (childThetaSumTerm G i.1 h).eval x =
      (G.cpDenom : ℝ) *
        ∑ J ∈ Finset.univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ i J := by
  classical
  unfold childThetaSumTerm
  rw [termSum_eval, List.map_map, Finset.mul_sum, Finset.sum_filter]
  have hnd : (G.infoSetsDedup i.1).Nodup := G.nodup_infoSetsDedup i.1
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun J hJ => (⟨J, (G.mem_infoSetsDedup_iff i.1 J).mp
      (List.mem_toFinset.mp hJ)⟩ : G.InfoSet i))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => congrArg Subtype.val heq)
    (fun J _ => ⟨J.1, List.mem_toFinset.mpr ((G.mem_infoSetsDedup_iff i.1 J.1).mpr J.2), rfl⟩)
    fun J hJ => ?_
  let J' : G.InfoSet i := ⟨J, (G.mem_infoSetsDedup_iff i.1 J).mp (List.mem_toFinset.mp hJ)⟩
  simp only [Function.comp_apply]
  change Term.eval x (if decide (G.infoSetHistoryFast i.1 J'.1 = h) then θVar G i.1 J'.1
      else Term.const 0) =
    if G.infoSetHistory J' = h then (G.cpDenom : ℝ) * θ i J' else 0
  rw [G.infoSetHistoryFast_eq hG J']
  by_cases hh : G.infoSetHistory J' = h
  · simp only [hh, decide_true, ↓reduceIte, θVar, Term.eval]
    exact hθ_eq i J'
  · simp [hh, Term.eval]

private theorem eval_honestPayoffSumTerm {G : EFG} (hG : G.Valid) (x : Fin (nashNumVars G) → ℝ)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a)
    (i : Fin G.numPlayers) :
    (honestPayoffSumTerm G i.1).eval x =
      (G.cpDenom : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∏ j : Fin G.numPlayers, G.behaviorReach (b j) v.1) := by
  unfold honestPayoffSumTerm
  rw [termSum_eval, List.map_map, list_sum_map_range_eq_fin, Finset.mul_sum]
  simp only [EFG.leaves_eq]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply]
  by_cases hl : G.isLeaf v.1 = true
  · simp only [hl, ↓reduceIte, Term.eval]
    rw [G.scaledLeafPayoff_cast_real hG v.2 i.1, eval_allReachTerm hG x b hb_eq v.2]
    ring
  · simp [hl, Term.eval]

/-- The real solution set of `nashFormula inst` is nonempty if and only if
`inst ∈ NashThreshold`. -/
theorem nashFormula_solutionSet_nonempty_iff (inst : EFGInstance) :
    (nashFormula inst).solutionSet.Nonempty ↔ inst ∈ NashThreshold := by
  classical
  by_cases hv : inst.validBool = true
  · have hV : inst.Valid := (inst.validBool_eq_true_iff).mp hv
    have hG : inst.game.Valid := hV.1
    let G := inst.game
    have hDpos : (0 : ℝ) < (G.cpDenom : ℝ) := by exact_mod_cast G.cpDenom_pos
    have hOpos : (0 : ℝ) < (inst.objDenom : ℝ) := by exact_mod_cast inst.objDenom_pos
    have ha_fast : ∀ {i : Fin G.numPlayers} {I : G.InfoSet i} (a : G.Actions i I),
        a.1 < G.arityFast i.1 I.1 := fun {i I} a => by
      rw [G.arityFast_eq_arity hG I.2]; exact a.2
    rw [show inst ∈ NashThreshold ↔
        ∃ s, G.IsNashEquilibrium s ∧ inst.threshold ≤ inst.objValue (G.productPlan s) by
      simp [mem_NashThreshold_iff, hV, G]]
    rw [inst.hasNashEquilibrium_iff_exists_behavior_dp hG]
    unfold nashFormula
    simp only [hv, ↓reduceIte]
    constructor
    · rintro ⟨x, hx⟩
      rw [mem_solutionSet_formulaAndList] at hx
      let b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i :=
        fun i I a => x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩
      let θ : ∀ i : Fin G.numPlayers, G.InfoSet i → ℝ :=
        fun i I => x ⟨θVarIdx G i.1 I.1, θVarIdx_lt G i.1 I.1⟩ / (G.cpDenom : ℝ)
      have hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
          x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a := fun _ _ _ => rfl
      have hθ_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
          x ⟨θVarIdx G i.1 I.1, θVarIdx_lt G i.1 I.1⟩ = (G.cpDenom : ℝ) * θ i I := by
        intro i I; dsimp only [θ]; field_simp [ne_of_gt hDpos]
      refine ⟨b, θ, ?_, ?_, ?_⟩
      · intro i I
        refine ⟨fun a => ?_, ?_⟩
        · have hmem : termGeZero (bVar G i.1 I.1 a.1) ∈ nashNonnegFormulas G :=
            List.mem_map.mpr ⟨((i.1, I.1), a.1),
              (mem_allISAct_iff G i.1 I.1 a.1).mpr ⟨i.2, I.2, ha_fast a⟩, rfl⟩
          have hsat := hx (termGeZero (bVar G i.1 I.1 a.1))
            (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hmem))))
          rw [mem_solutionSet_termGeZero] at hsat
          exact hsat
        · have hmem : Formula.eqZero (termSub
              (termSum ((List.range (G.arityFast i.1 I.1)).map fun a => bVar G i.1 I.1 a))
              (.const 1)) ∈ nashSumOneFormulas G :=
            List.mem_map.mpr ⟨(i.1, I.1), (mem_allIS_iff G i.1 I.1).mpr ⟨i.2, I.2⟩, rfl⟩
          have hsat := hx (Formula.eqZero (termSub
              (termSum ((List.range (G.arityFast i.1 I.1)).map fun a => bVar G i.1 I.1 a))
              (.const 1)))
            (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hmem))))
          simp only [Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval, termSum_eval,
            List.map_map, bVar, G.arityFast_eq_arity hG I.2] at hsat
          rw [list_sum_map_range_eq_fin] at hsat
          simp only [Function.comp_apply, Term.eval, Int.cast_one] at hsat
          change (∑ a : G.Actions i I, b i I a) - 1 = 0 at hsat
          linarith
      · intro i
        refine ⟨fun I' a' => ?_, ?_⟩
        · have hmem : termGeZero (termSub (θVar G i.1 I'.1)
              (.add (leafPayoffSumTerm G i.1 (G.infoSetHistoryFast i.1 I'.1 ++ [(I'.1, a'.1)]))
                (childThetaSumTerm G i.1 (G.infoSetHistoryFast i.1 I'.1 ++ [(I'.1, a'.1)])))) ∈
              nashBellmanFormulas G :=
            List.mem_map.mpr ⟨((i.1, I'.1), a'.1),
              (mem_allISAct_iff G i.1 I'.1 a'.1).mpr ⟨i.2, I'.2, ha_fast a'⟩, rfl⟩
          have hsat := hx (termGeZero (termSub (θVar G i.1 I'.1)
              (.add (leafPayoffSumTerm G i.1 (G.infoSetHistoryFast i.1 I'.1 ++ [(I'.1, a'.1)]))
                (childThetaSumTerm G i.1 (G.infoSetHistoryFast i.1 I'.1 ++ [(I'.1, a'.1)])))))
            (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hmem)))
          rw [mem_solutionSet_termGeZero, termSub_eval] at hsat
          simp only [Term.eval] at hsat
          rw [G.infoSetHistoryFast_eq hG I',
            eval_leafPayoffSumTerm hG x b hb_eq i,
            eval_childThetaSumTerm hG x θ hθ_eq i] at hsat
          change 0 ≤ x ⟨θVarIdx G i.1 I'.1, θVarIdx_lt G i.1 I'.1⟩ - _ at hsat
          rw [hθ_eq i I'] at hsat
          nlinarith
        · have hmem : termGeZero (termSub (honestPayoffSumTerm G i.1)
              (.add (leafPayoffSumTerm G i.1 []) (childThetaSumTerm G i.1 []))) ∈
              nashRootFormulas G :=
            List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩
          have hsat := hx (termGeZero (termSub (honestPayoffSumTerm G i.1)
              (.add (leafPayoffSumTerm G i.1 []) (childThetaSumTerm G i.1 []))))
            (by simp only [List.mem_append]; exact Or.inl (Or.inr hmem))
          rw [mem_solutionSet_termGeZero, termSub_eval] at hsat
          simp only [Term.eval] at hsat
          rw [eval_honestPayoffSumTerm hG x b hb_eq i,
            eval_leafPayoffSumTerm hG x b hb_eq i,
            eval_childThetaSumTerm hG x θ hθ_eq i] at hsat
          nlinarith
      · have hsat := hx (nashObjFormula inst) (by simp)
        unfold nashObjFormula at hsat
        rw [mem_solutionSet_termGeZero, termSub_eval, termSum_eval, List.map_map,
          list_sum_map_range_eq_fin] at hsat
        simp only [Function.comp_apply, Term.eval] at hsat
        have hsum : (∑ i : Fin G.numPlayers,
            (inst.scaledObjWeight i.1 : ℝ) * (honestPayoffSumTerm G i.1).eval x) =
            (inst.objDenom : ℝ) * ∑ i : Fin G.numPlayers,
              (inst.objWeights.getD i.1 0 : ℝ) *
                ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (∏ j : Fin G.numPlayers, G.behaviorReach (b j) v.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inst.scaledObjWeight_cast_real i.1, eval_honestPayoffSumTerm hG x b hb_eq i]
          simp only [EFGInstance.objDenom_eq]
          push_cast
          ring
        rw [hsum, inst.scaledObjThresh_cast_real] at hsat
        nlinarith
    · rintro ⟨b, θ, hb, hdp, hobj⟩
      let Lb := allISAct G
      let Lθ := allIS G
      let x : Fin (nashNumVars G) → ℝ := fun k =>
        if h1 : k.1 < Lb.length then
          let q := Lb[k.1]
          if hq : q.1.1 < G.numPlayers ∧ q.1.2 ∈ G.infoSetsList q.1.1 ∧
              q.2 < G.arity q.1.1 q.1.2 then
            b ⟨q.1.1, hq.1⟩ ⟨q.1.2, hq.2.1⟩ ⟨q.2, hq.2.2⟩
          else 0
        else if h2 : k.1 - Lb.length < Lθ.length then
          let q := Lθ[k.1 - Lb.length]
          if hq : q.1 < G.numPlayers ∧ q.2 ∈ G.infoSetsList q.1 then
            (G.cpDenom : ℝ) * θ ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩
          else 0
        else 0
      have hb_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
          x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩ = b i I a := by
        intro i I a
        have hmem : ((i.1, I.1), a.1) ∈ Lb :=
          (mem_allISAct_iff G i.1 I.1 a.1).mpr ⟨i.2, I.2, ha_fast a⟩
        have hlt : bVarIdx G i.1 I.1 a.1 < Lb.length := List.idxOf_lt_length_iff.mpr hmem
        have hget : Lb[bVarIdx G i.1 I.1 a.1]'hlt = ((i.1, I.1), a.1) :=
          List.getElem_idxOf hlt
        have hval : ∀ q : (ℕ × ℕ) × ℕ, q = ((i.1, I.1), a.1) →
            (if hq : q.1.1 < G.numPlayers ∧ q.1.2 ∈ G.infoSetsList q.1.1 ∧
                q.2 < G.arity q.1.1 q.1.2 then
              b ⟨q.1.1, hq.1⟩ ⟨q.1.2, hq.2.1⟩ ⟨q.2, hq.2.2⟩
            else 0) = b i I a := by
          rintro _ rfl
          simp only [i.2, I.2, a.2, and_self, ↓reduceDIte]
          rfl
        dsimp only [x]
        rw [dite_eq_left hlt]
        exact hval _ hget
      have hθ_eq : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
          x ⟨θVarIdx G i.1 I.1, θVarIdx_lt G i.1 I.1⟩ = (G.cpDenom : ℝ) * θ i I := by
        intro i I
        have hmem : (i.1, I.1) ∈ Lθ := (mem_allIS_iff G i.1 I.1).mpr ⟨i.2, I.2⟩
        have hlt : Lθ.idxOf (i.1, I.1) < Lθ.length := List.idxOf_lt_length_iff.mpr hmem
        have hnot : ¬ (θVarIdx G i.1 I.1 < Lb.length) := by
          unfold θVarIdx; dsimp only [Lb]; omega
        have hsub : θVarIdx G i.1 I.1 - Lb.length = Lθ.idxOf (i.1, I.1) := by
          unfold θVarIdx; dsimp only [Lb, Lθ]; omega
        have hget : Lθ[θVarIdx G i.1 I.1 - Lb.length]'(by omega) = (i.1, I.1) := by
          simp [hsub, List.getElem_idxOf hlt]
        have hval : ∀ q : ℕ × ℕ, q = (i.1, I.1) →
            (if hq : q.1 < G.numPlayers ∧ q.2 ∈ G.infoSetsList q.1 then
              (G.cpDenom : ℝ) * θ ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩
            else 0) = (G.cpDenom : ℝ) * θ i I := by
          rintro _ rfl
          simp only [i.2, I.2, and_self, ↓reduceDIte]
          rfl
        dsimp only [x]
        rw [dite_eq_right hnot, dite_eq_left (by omega)]
        exact hval _ hget
      refine ⟨x, (mem_solutionSet_formulaAndList x _).mpr fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (((h1 | h2) | h3) | h4) | rfl
      · obtain ⟨⟨⟨iN, IN⟩, aN⟩, hmem, rfl⟩ := List.mem_map.mp h1
        obtain ⟨hi, hI, ha⟩ := (mem_allISAct_iff G iN IN aN).mp hmem
        let i : Fin G.numPlayers := ⟨iN, hi⟩
        let I : G.InfoSet i := ⟨IN, hI⟩
        let a : G.Actions i I := ⟨aN, by rw [← G.arityFast_eq_arity hG hI]; exact ha⟩
        rw [mem_solutionSet_termGeZero]
        change 0 ≤ x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩
        rw [hb_eq i I a]
        exact (hb i I).1 a
      · obtain ⟨⟨iN, IN⟩, hmem, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hi, hI⟩ := (mem_allIS_iff G iN IN).mp hmem
        let i : Fin G.numPlayers := ⟨iN, hi⟩
        let I : G.InfoSet i := ⟨IN, hI⟩
        simp only [Formula.solutionSet, Set.mem_ofPred_eq, termSub_eval, termSum_eval,
          List.map_map, bVar]
        rw [G.arityFast_eq_arity hG hI, list_sum_map_range_eq_fin]
        simp only [Function.comp_apply, Term.eval, Int.cast_one]
        have hsum : (∑ a : Fin (G.arity i.1 I.1),
            x ⟨bVarIdx G i.1 I.1 a.1, bVarIdx_lt G i.1 I.1 a.1⟩) = 1 := by
          trans ∑ a : G.Actions i I, b i I a
          · exact Finset.sum_congr rfl fun a _ => hb_eq i I a
          · exact (hb i I).2
        linarith
      · obtain ⟨⟨⟨iN, IN⟩, aN⟩, hmem, rfl⟩ := List.mem_map.mp h3
        obtain ⟨hi, hI, ha⟩ := (mem_allISAct_iff G iN IN aN).mp hmem
        let i : Fin G.numPlayers := ⟨iN, hi⟩
        let I' : G.InfoSet i := ⟨IN, hI⟩
        let a' : G.Actions i I' := ⟨aN, by rw [← G.arityFast_eq_arity hG hI]; exact ha⟩
        rw [mem_solutionSet_termGeZero, termSub_eval]
        simp only [Term.eval]
        rw [G.infoSetHistoryFast_eq hG I',
          eval_leafPayoffSumTerm hG x b hb_eq i,
          eval_childThetaSumTerm hG x θ hθ_eq i]
        change 0 ≤ x ⟨θVarIdx G i.1 I'.1, θVarIdx_lt G i.1 I'.1⟩ - _
        rw [hθ_eq i I']
        have hle := (hdp i).1 I' a'
        nlinarith
      · obtain ⟨iN, hiN, rfl⟩ := List.mem_map.mp h4
        let i : Fin G.numPlayers := ⟨iN, List.mem_range.mp hiN⟩
        rw [mem_solutionSet_termGeZero, termSub_eval]
        simp only [Term.eval]
        rw [eval_honestPayoffSumTerm hG x b hb_eq i,
          eval_leafPayoffSumTerm hG x b hb_eq i,
          eval_childThetaSumTerm hG x θ hθ_eq i]
        have hle := (hdp i).2
        nlinarith
      · unfold nashObjFormula
        rw [mem_solutionSet_termGeZero, termSub_eval, termSum_eval, List.map_map,
          list_sum_map_range_eq_fin]
        simp only [Function.comp_apply, Term.eval]
        have hsum : (∑ i : Fin G.numPlayers,
            (inst.scaledObjWeight i.1 : ℝ) * (honestPayoffSumTerm G i.1).eval x) =
            (inst.objDenom : ℝ) * ∑ i : Fin G.numPlayers,
              (inst.objWeights.getD i.1 0 : ℝ) *
                ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
                  (∏ j : Fin G.numPlayers, G.behaviorReach (b j) v.1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inst.scaledObjWeight_cast_real i.1, eval_honestPayoffSumTerm hG x b hb_eq i]
          simp only [EFGInstance.objDenom_eq]
          push_cast
          ring
        rw [hsum, inst.scaledObjThresh_cast_real]
        nlinarith
  · have hnotV : ¬ inst.Valid := fun hV => hv ((inst.validBool_eq_true_iff).mpr hV)
    unfold nashFormula
    simp only [hv, Bool.false_eq_true, ↓reduceIte, Formula.solutionSet, Set.not_nonempty_empty,
      false_iff]
    intro hmem
    exact hnotV hmem.1

/-! ### 4. Polynomial-Time Computability of `encFormula _ (nashFormula inst)` -/

private theorem ttConst_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f enc encIntBin) :
    ComputableInPolyTime (fun x => ttConst (f x)) enc encTermToken :=
  (sumInl encIntBin (encSum encUnary (encSum encUnit encUnit))).comp hf

private theorem ttVar_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => ttVar (f x)) enc encTermToken :=
  (sumInr encIntBin (encSum encUnary (encSum encUnit encUnit))).comp
    ((sumInl encUnary (encSum encUnit encUnit)).comp hf)

private theorem ftEqZero_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => ftEqZero (f x)) enc encFormulaToken :=
  (sumInr encUnit (encSum encBits (encSum encBits (encSum encUnit (encSum encUnit encUnit))))).comp
    ((sumInl encBits (encSum encBits (encSum encUnit (encSum encUnit encUnit)))).comp hf)

private theorem ftLtZero_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => ftLtZero (f x)) enc encFormulaToken :=
  (sumInr encUnit (encSum encBits (encSum encBits (encSum encUnit (encSum encUnit encUnit))))).comp
    ((sumInr encBits (encSum encBits (encSum encUnit (encSum encUnit encUnit)))).comp
      ((sumInl encBits (encSum encUnit (encSum encUnit encUnit))).comp hf))

private theorem encTermTokens_bits_polyTime {α : Type} {enc : α ↪ List Bool}
    {f : α → List TermToken}
    (hf : ComputableInPolyTime f enc (encList encTermToken)) :
    ComputableInPolyTime (fun x => encList encTermToken (f x)) enc encBits :=
  (ComputableInPolyTime.of_eq (encIn := encList encTermToken) (encOut := encBits)
    fun _ => rfl).comp hf

private theorem computableInPolyTime_bVarIdx :
    ComputableInPolyTime
      (fun p : EFG × ((ℕ × ℕ) × ℕ) => bVarIdx p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) encUnary := by
  let encK := encPair (encPair encUnary encNat) encUnary
  have hG := fst encEFG encK
  have hk := snd encEFG encK
  exact polyTime_of_eq
    ((idxOf encK).comp ((computableInPolyTime_allISAct.comp hG).prod hk)) fun _ => rfl

private theorem computableInPolyTime_θVarIdx :
    ComputableInPolyTime
      (fun p : EFG × (ℕ × ℕ) => θVarIdx p.1 p.2.1 p.2.2)
      (encPair encEFG (encPair encUnary encNat)) encUnary := by
  let encK := encPair encUnary encNat
  have hG := fst encEFG encK
  have hk := snd encEFG encK
  have hlen := (length (encPair (encPair encUnary encNat) encUnary)).comp
    (computableInPolyTime_allISAct.comp hG)
  have hidx := (idxOf encK).comp ((computableInPolyTime_allIS.comp hG).prod hk)
  exact polyTime_of_eq (unary_add.comp (hlen.prod hidx)) fun _ => rfl

private theorem computableInPolyTime_playerReachStep :
    ComputableInPolyTime
      (fun q : ((EFG × ℕ) × ℕ) × (ℕ × ℕ) =>
        [ttMul, ttVar (bVarIdx q.1.1.1 q.1.1.2 q.2.1 q.2.2)])
      (encPair (encPair (encPair encEFG encUnary) encUnary) (encPair encNat encUnary))
      (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encIn := encPair encA encUnary
  let encP := encPair encNat encUnary
  have hq1 := fst encIn encP
  have hq2 := snd encIn encP
  have hG := (fst encEFG encUnary).comp ((fst encA encUnary).comp hq1)
  have hj := (snd encEFG encUnary).comp ((fst encA encUnary).comp hq1)
  have hI := (fst encNat encUnary).comp hq2
  have ha := (snd encNat encUnary).comp hq2
  have hidx := computableInPolyTime_bVarIdx.comp (hG.prod ((hj.prod hI).prod ha))
  exact polyTime_of_eq
    (listCons_polyTime (const ttMul)
      (listCons_polyTime (ttVar_polyTime hidx) (const ([] : List TermToken)))) fun _ => rfl

private theorem flatMap_pair_polyTime {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {xs : α → List β} {f : α × β → List γ}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hf : ComputableInPolyTime f (encPair encA encB) (encList encC)) :
    ComputableInPolyTime (fun a => ((xs a).map fun b => f (a, b)).flatten)
      encA (encList encC) :=
  flatMap_map_polyTime (f := fun a b => f (a, b)) hxs hf

private theorem computableInPolyTime_playerReachTokens :
    ComputableInPolyTime
      (fun p : (EFG × ℕ) × ℕ => termTokens (playerReachTerm p.1.1 p.1.2 p.2))
      (encPair (encPair encEFG encUnary) encUnary) (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  have hG := (fst encEFG encUnary).comp (fst encA encUnary)
  have hj := (snd encEFG encUnary).comp (fst encA encUnary)
  have hv := snd encA encUnary
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hG.prod ((unary_to_binary.comp hj).prod hv))
  refine polyTime_of_eq
    (listAppend_polyTime (flatMap_pair_polyTime hhist computableInPolyTime_playerReachStep)
      (const [ttConst 1])) ?_
  intro ⟨⟨G, j⟩, v⟩
  simp [playerReachTerm, termTokens_termProd, bVar, List.map_map]
  rfl

private theorem computableInPolyTime_allReachStep :
    ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ => ttMul :: termTokens (playerReachTerm q.1.1 q.2 q.1.2))
      (encPair (encPair encEFG encUnary) encUnary) (encList encTermToken) := by
  let encIn := encPair encEFG encUnary
  have hq1 := fst encIn encUnary
  have hq2 := snd encIn encUnary
  have hG := (fst encEFG encUnary).comp hq1
  have hv := (snd encEFG encUnary).comp hq1
  have hpr := computableInPolyTime_playerReachTokens.comp ((hG.prod hq2).prod hv)
  exact polyTime_of_eq (listCons_polyTime (const ttMul) hpr) fun _ => rfl

private theorem computableInPolyTime_allReachTokens :
    ComputableInPolyTime
      (fun p : EFG × ℕ => termTokens (allReachTerm p.1 p.2))
      (encPair encEFG encUnary) (encList encTermToken) := by
  have hG := fst encEFG encUnary
  have hnp := encEFG_numPlayers_polyTime hG
  refine polyTime_of_eq
    (listAppend_polyTime
      (flatMap_pair_polyTime (unary_range' hnp) computableInPolyTime_allReachStep)
      (const [ttConst 1])) ?_
  intro ⟨G, v⟩
  simp [allReachTerm, termTokens_termProd, List.map_map]
  rfl

private theorem computableInPolyTime_otherReachStep :
    ComputableInPolyTime
      (fun q : ((EFG × ℕ) × ℕ) × ℕ =>
        ttMul :: (if decide (q.2 = q.1.1.2) then [ttConst 1]
          else termTokens (playerReachTerm q.1.1.1 q.2 q.1.2)))
      (encPair (encPair (encPair encEFG encUnary) encUnary) encUnary) (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encIn := encPair encA encUnary
  have hq1 := fst encIn encUnary
  have hq2 := snd encIn encUnary
  have hG := (fst encEFG encUnary).comp ((fst encA encUnary).comp hq1)
  have hi := (snd encEFG encUnary).comp ((fst encA encUnary).comp hq1)
  have hv := (snd encA encUnary).comp hq1
  have hpr := computableInPolyTime_playerReachTokens.comp ((hG.prod hq2).prod hv)
  exact polyTime_of_eq
    (listCons_polyTime (const ttMul)
      (ComputableInPolyTime.ite (decide_eq' hq2 hi) (const [ttConst 1]) hpr)) fun _ => rfl

private theorem computableInPolyTime_otherReachTokens :
    ComputableInPolyTime
      (fun p : (EFG × ℕ) × ℕ => termTokens (otherReachTerm p.1.1 p.1.2 p.2))
      (encPair (encPair encEFG encUnary) encUnary) (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  have hG := (fst encEFG encUnary).comp (fst encA encUnary)
  have hnp := encEFG_numPlayers_polyTime hG
  refine polyTime_of_eq
    (listAppend_polyTime
      (flatMap_pair_polyTime (unary_range' hnp) computableInPolyTime_otherReachStep)
      (const [ttConst 1])) ?_
  intro ⟨⟨G, i⟩, v⟩
  simp only [otherReachTerm, termTokens_termProd, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  by_cases h : j = i <;> simp [h, termTokens]

private theorem computableInPolyTime_leafPayoffSumStep :
    ComputableInPolyTime
      (fun q : ((EFG × ℕ) × List (ℕ × ℕ)) × ℕ =>
        ttAdd :: (if q.1.1.1.isLeaf q.2 && decide (q.1.1.1.playerHistoryFast q.1.1.2 q.2 = q.1.2)
          then ttMul :: ttConst (q.1.1.1.scaledLeafPayoff q.2 q.1.1.2) ::
            termTokens (otherReachTerm q.1.1.1 q.1.1.2 q.2)
          else [ttConst 0]))
      (encPair (encPair (encPair encEFG encUnary) (encList (encPair encNat encUnary))) encUnary)
      (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encH := encList (encPair encNat encUnary)
  let encIn := encPair encA encH
  have hq1 := fst encIn encUnary
  have hqv := snd encIn encUnary
  have hGI := (fst encA encH).comp hq1
  have hqG := (fst encEFG encUnary).comp hGI
  have hqi := (snd encEFG encUnary).comp hGI
  have hqh := (snd encA encH).comp hq1
  have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
  have hhist := computableInPolyTime_playerHistoryFast.comp
    (hqG.prod ((unary_to_binary.comp hqi).prod hqv))
  have hc := bool_and' hleaf (decide_eq' hhist hqh)
  have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
  have hreach := computableInPolyTime_otherReachTokens.comp ((hqG.prod hqi).prod hqv)
  have hthen := listCons_polyTime (const ttMul)
    (listCons_polyTime (ttConst_polyTime hpay) hreach)
  exact polyTime_of_eq
    (listCons_polyTime (const ttAdd) (ComputableInPolyTime.ite hc hthen (const [ttConst 0])))
    fun _ => rfl

private theorem computableInPolyTime_leafPayoffSumTokens :
    ComputableInPolyTime
      (fun p : (EFG × ℕ) × List (ℕ × ℕ) => termTokens (leafPayoffSumTerm p.1.1 p.1.2 p.2))
      (encPair (encPair encEFG encUnary) (encList (encPair encNat encUnary)))
      (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encH := encList (encPair encNat encUnary)
  have hG := (fst encEFG encUnary).comp (fst encA encH)
  have hnodes := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  refine polyTime_of_eq
    (listAppend_polyTime
      (flatMap_pair_polyTime (unary_range' hnodes) computableInPolyTime_leafPayoffSumStep)
      (const [ttConst 0])) ?_
  intro ⟨⟨G, i⟩, h⟩
  simp only [leafPayoffSumTerm, termTokens_termSum, List.map_map]
  congr 2
  refine List.map_congr_left fun v _ => ?_
  by_cases hc : G.isLeaf v = true ∧ G.playerHistoryFast i v = h
  · simp [hc.1, hc.2, termTokens]
  · have hcf : (G.isLeaf v && decide (G.playerHistoryFast i v = h)) = false := by
      cases h1 : G.isLeaf v
      · simp
      · have h2 : G.playerHistoryFast i v ≠ h := fun heq => hc ⟨h1, heq⟩
        simp [h2]
    simp [hc, hcf, termTokens]

private theorem computableInPolyTime_childThetaSumStep :
    ComputableInPolyTime
      (fun q : ((EFG × ℕ) × List (ℕ × ℕ)) × ℕ =>
        ttAdd :: (if decide (q.1.1.1.infoSetHistoryFast q.1.1.2 q.2 = q.1.2)
          then [ttVar (θVarIdx q.1.1.1 q.1.1.2 q.2)]
          else [ttConst 0]))
      (encPair (encPair (encPair encEFG encUnary) (encList (encPair encNat encUnary))) encNat)
      (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encH := encList (encPair encNat encUnary)
  let encIn := encPair encA encH
  have hq1 := fst encIn encNat
  have hqJ := snd encIn encNat
  have hGI := (fst encA encH).comp hq1
  have hqG := (fst encEFG encUnary).comp hGI
  have hqi := (snd encEFG encUnary).comp hGI
  have hqh := (snd encA encH).comp hq1
  have hhist := computableInPolyTime_infoSetHistoryFast.comp (hqG.prod (hqi.prod hqJ))
  have hc := decide_eq' hhist hqh
  have hidx := computableInPolyTime_θVarIdx.comp (hqG.prod (hqi.prod hqJ))
  have hthen := listCons_polyTime (ttVar_polyTime hidx) (const ([] : List TermToken))
  exact polyTime_of_eq
    (listCons_polyTime (const ttAdd) (ComputableInPolyTime.ite hc hthen (const [ttConst 0])))
    fun _ => rfl

private theorem computableInPolyTime_childThetaSumTokens :
    ComputableInPolyTime
      (fun p : (EFG × ℕ) × List (ℕ × ℕ) => termTokens (childThetaSumTerm p.1.1 p.1.2 p.2))
      (encPair (encPair encEFG encUnary) (encList (encPair encNat encUnary)))
      (encList encTermToken) := by
  let encA := encPair encEFG encUnary
  let encH := encList (encPair encNat encUnary)
  have hGI := fst encA encH
  have hG := (fst encEFG encUnary).comp hGI
  have hi := (snd encEFG encUnary).comp hGI
  have hIS := computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hi))
  refine polyTime_of_eq
    (listAppend_polyTime (flatMap_pair_polyTime hIS computableInPolyTime_childThetaSumStep)
      (const [ttConst 0])) ?_
  intro ⟨⟨G, i⟩, h⟩
  simp only [childThetaSumTerm, termTokens_termSum, List.map_map]
  congr 2
  refine List.map_congr_left fun J _ => ?_
  by_cases hc : G.infoSetHistoryFast i J = h <;> simp [hc, θVar, termTokens]

private theorem computableInPolyTime_honestPayoffSumStep :
    ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ =>
        ttAdd :: (if q.1.1.isLeaf q.2
          then ttMul :: ttConst (q.1.1.scaledLeafPayoff q.2 q.1.2) ::
            termTokens (allReachTerm q.1.1 q.2)
          else [ttConst 0]))
      (encPair (encPair encEFG encUnary) encUnary) (encList encTermToken) := by
  let encIn := encPair encEFG encUnary
  have hq1 := fst encIn encUnary
  have hqv := snd encIn encUnary
  have hqG := (fst encEFG encUnary).comp hq1
  have hqi := (snd encEFG encUnary).comp hq1
  have hleaf := computableInPolyTime_isLeaf.comp (hqG.prod hqv)
  have hpay := computableInPolyTime_scaledLeafPayoff.comp (hqG.prod (hqv.prod hqi))
  have hreach := computableInPolyTime_allReachTokens.comp (hqG.prod hqv)
  have hthen := listCons_polyTime (const ttMul)
    (listCons_polyTime (ttConst_polyTime hpay) hreach)
  exact polyTime_of_eq
    (listCons_polyTime (const ttAdd) (ComputableInPolyTime.ite hleaf hthen (const [ttConst 0])))
    fun _ => rfl

private theorem computableInPolyTime_honestPayoffSumTokens :
    ComputableInPolyTime
      (fun p : EFG × ℕ => termTokens (honestPayoffSumTerm p.1 p.2))
      (encPair encEFG encUnary) (encList encTermToken) := by
  have hG := fst encEFG encUnary
  have hnodes := (length encNodeSpec).comp (encEFG_nodes_polyTime hG)
  refine polyTime_of_eq
    (listAppend_polyTime
      (flatMap_pair_polyTime (unary_range' hnodes) computableInPolyTime_honestPayoffSumStep)
      (const [ttConst 0])) ?_
  intro ⟨G, i⟩
  simp only [honestPayoffSumTerm, termTokens_termSum, List.map_map]
  congr 2
  refine List.map_congr_left fun v _ => ?_
  cases hcond : G.isLeaf v <;> simp [hcond, termTokens]

private theorem ftAndNotLtZero_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → List TermToken} (hf : ComputableInPolyTime f encIn (encList encTermToken)) :
    ComputableInPolyTime (fun r => [ftAnd, ftNot, ftLtZero (encList encTermToken (f r))])
      encIn (encList encFormulaToken) :=
  polyTime_of_eq
    (listCons_polyTime (const ftAnd)
      (listCons_polyTime (const ftNot)
        (listCons_polyTime (ftLtZero_polyTime (encTermTokens_bits_polyTime hf))
          (const ([] : List FormulaToken)))))
    fun _ => rfl

private theorem computableInPolyTime_nonnegFormulaStep :
    ComputableInPolyTime
      (fun r : EFG × ((ℕ × ℕ) × ℕ) =>
        [ftAnd, ftNot, ftLtZero (encList encTermToken [ttVar (bVarIdx r.1 r.2.1.1 r.2.1.2 r.2.2)])])
      (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) (encList encFormulaToken) :=
  ftAndNotLtZero_polyTime
    (listCons_polyTime (ttVar_polyTime computableInPolyTime_bVarIdx) (const ([] : List TermToken)))

private theorem computableInPolyTime_nonnegFormulaTokens :
    ComputableInPolyTime
      (fun G : EFG => ((nashNonnegFormulas G).map fun p => ftAnd :: formulaTokens p).flatten)
      encEFG (encList encFormulaToken) := by
  refine polyTime_of_eq
    (flatMap_pair_polyTime computableInPolyTime_allISAct computableInPolyTime_nonnegFormulaStep) ?_
  intro G
  simp only [nashNonnegFormulas, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, termGeZero, formulaTokens, encTerm_eq_encList_termTokens, bVar,
    termTokens]

private theorem computableInPolyTime_sumOneInner :
    ComputableInPolyTime
      (fun s : (EFG × (ℕ × ℕ)) × ℕ => [ttAdd, ttVar (bVarIdx s.1.1 s.1.2.1 s.1.2.2 s.2)])
      (encPair (encPair encEFG (encPair encUnary encNat)) encUnary) (encList encTermToken) := by
  let encP := encPair encUnary encNat
  let encA := encPair encEFG encP
  have hs1 := fst encA encUnary
  have hsa := snd encA encUnary
  have hG := (fst encEFG encP).comp hs1
  have hp := (snd encEFG encP).comp hs1
  have hidx := computableInPolyTime_bVarIdx.comp (hG.prod (hp.prod hsa))
  exact polyTime_of_eq
    (listCons_polyTime (const ttAdd)
      (listCons_polyTime (ttVar_polyTime hidx) (const ([] : List TermToken)))) fun _ => rfl

private theorem computableInPolyTime_sumOneStep :
    ComputableInPolyTime
      (fun r : EFG × (ℕ × ℕ) =>
        [ftAnd, ftEqZero (encList encTermToken
          (ttAdd :: ((((List.range (r.1.arityFast r.2.1 r.2.2)).map fun a =>
              [ttAdd, ttVar (bVarIdx r.1 r.2.1 r.2.2 a)]).flatten ++ [ttConst 0]) ++
            [ttMul, ttConst (-1), ttConst 1])))])
      (encPair encEFG (encPair encUnary encNat)) (encList encFormulaToken) := by
  let encP := encPair encUnary encNat
  have hG := fst encEFG encP
  have hp := snd encEFG encP
  have hi := (fst encUnary encNat).comp hp
  have hI := (snd encUnary encNat).comp hp
  have har := computableInPolyTime_arityFast.comp (hG.prod ((unary_to_binary.comp hi).prod hI))
  have hsum := listAppend_polyTime
    (flatMap_pair_polyTime (unary_range' har) computableInPolyTime_sumOneInner)
    (const [ttConst 0])
  have hsub := listCons_polyTime (const ttAdd)
    (listAppend_polyTime hsum (const [ttMul, ttConst (-1), ttConst 1]))
  have hword := encTermTokens_bits_polyTime hsub
  exact polyTime_of_eq
    (listCons_polyTime (const ftAnd)
      (listCons_polyTime (ftEqZero_polyTime hword) (const ([] : List FormulaToken))))
    fun _ => rfl

private theorem computableInPolyTime_sumOneFormulaTokens :
    ComputableInPolyTime
      (fun G : EFG => ((nashSumOneFormulas G).map fun p => ftAnd :: formulaTokens p).flatten)
      encEFG (encList encFormulaToken) := by
  refine polyTime_of_eq
    (flatMap_pair_polyTime computableInPolyTime_allIS computableInPolyTime_sumOneStep) ?_
  intro G
  simp only [nashSumOneFormulas, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, formulaTokens, encTerm_eq_encList_termTokens, termTokens_termSub,
    termTokens_termSum, bVar, termTokens, List.map_map]
  rfl

private theorem computableInPolyTime_bellmanStep :
    ComputableInPolyTime
      (fun r : EFG × ((ℕ × ℕ) × ℕ) =>
        let h := r.1.infoSetHistoryFast r.2.1.1 r.2.1.2 ++ [(r.2.1.2, r.2.2)]
        [ftAnd, ftNot, ftLtZero (encList encTermToken
          (ttAdd :: ([ttVar (θVarIdx r.1 r.2.1.1 r.2.1.2)] ++
            (ttMul :: ttConst (-1) :: ttAdd ::
              (termTokens (leafPayoffSumTerm r.1 r.2.1.1 h) ++
                termTokens (childThetaSumTerm r.1 r.2.1.1 h))))))])
      (encPair encEFG (encPair (encPair encUnary encNat) encUnary)) (encList encFormulaToken) := by
  let encPI := encPair encUnary encNat
  let encQ := encPair encPI encUnary
  have hG := fst encEFG encQ
  have hq := snd encEFG encQ
  have hPI := (fst encPI encUnary).comp hq
  have hi := (fst encUnary encNat).comp hPI
  have hI := (snd encUnary encNat).comp hPI
  have ha := (snd encPI encUnary).comp hq
  have hhist0 := computableInPolyTime_infoSetHistoryFast.comp (hG.prod (hi.prod hI))
  have hpair := listCons_polyTime (hI.prod ha) (const ([] : List (ℕ × ℕ)))
  have hh := listAppend_polyTime hhist0 hpair
  have hidx := computableInPolyTime_θVarIdx.comp (hG.prod hPI)
  have hleaf := computableInPolyTime_leafPayoffSumTokens.comp ((hG.prod hi).prod hh)
  have hchild := computableInPolyTime_childThetaSumTokens.comp ((hG.prod hi).prod hh)
  have hrhs := listCons_polyTime (const ttMul)
    (listCons_polyTime (const (ttConst (-1)))
      (listCons_polyTime (const ttAdd) (listAppend_polyTime hleaf hchild)))
  have htoks := listCons_polyTime (const ttAdd)
    (listAppend_polyTime (listCons_polyTime (ttVar_polyTime hidx) (const ([] : List TermToken)))
      hrhs)
  exact ftAndNotLtZero_polyTime htoks

private theorem computableInPolyTime_bellmanFormulaTokens :
    ComputableInPolyTime
      (fun G : EFG => ((nashBellmanFormulas G).map fun p => ftAnd :: formulaTokens p).flatten)
      encEFG (encList encFormulaToken) := by
  refine polyTime_of_eq
    (flatMap_pair_polyTime computableInPolyTime_allISAct computableInPolyTime_bellmanStep) ?_
  intro G
  simp only [nashBellmanFormulas, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp [termGeZero, formulaTokens, encTerm_eq_encList_termTokens, termTokens_termSub,
    θVar, termTokens]

private theorem computableInPolyTime_rootStep :
    ComputableInPolyTime
      (fun r : EFG × ℕ =>
        [ftAnd, ftNot, ftLtZero (encList encTermToken
          (ttAdd :: (termTokens (honestPayoffSumTerm r.1 r.2) ++
            (ttMul :: ttConst (-1) :: ttAdd ::
              (termTokens (leafPayoffSumTerm r.1 r.2 []) ++
                termTokens (childThetaSumTerm r.1 r.2 []))))))])
      (encPair encEFG encUnary) (encList encFormulaToken) := by
  have hhon := computableInPolyTime_honestPayoffSumTokens
  have hnil : ComputableInPolyTime (fun _ : EFG × ℕ => ([] : List (ℕ × ℕ)))
      (encPair encEFG encUnary) (encList (encPair encNat encUnary)) :=
    const ([] : List (ℕ × ℕ))
  have hleaf := computableInPolyTime_leafPayoffSumTokens.comp
    ((id' (encIn := encPair encEFG encUnary)).prod hnil)
  have hchild := computableInPolyTime_childThetaSumTokens.comp
    ((id' (encIn := encPair encEFG encUnary)).prod hnil)
  have hrhs := listCons_polyTime (const ttMul)
    (listCons_polyTime (const (ttConst (-1)))
      (listCons_polyTime (const ttAdd) (listAppend_polyTime hleaf hchild)))
  exact ftAndNotLtZero_polyTime (listCons_polyTime (const ttAdd) (listAppend_polyTime hhon hrhs))

private theorem computableInPolyTime_rootFormulaTokens :
    ComputableInPolyTime
      (fun G : EFG => ((nashRootFormulas G).map fun p => ftAnd :: formulaTokens p).flatten)
      encEFG (encList encFormulaToken) := by
  have hnp := encEFG_numPlayers_polyTime (id' (encIn := encEFG))
  refine polyTime_of_eq
    (flatMap_pair_polyTime (unary_range' hnp) computableInPolyTime_rootStep) ?_
  intro G
  simp only [nashRootFormulas, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [termGeZero, formulaTokens, encTerm_eq_encList_termTokens, termTokens_termSub, termTokens]

private theorem computableInPolyTime_objStep :
    ComputableInPolyTime
      (fun r : EFGInstance × ℕ =>
        ttAdd :: ttMul :: ttConst (r.1.scaledObjWeight r.2) ::
          termTokens (honestPayoffSumTerm r.1.game r.2))
      (encPair encEFGInstance encUnary) (encList encTermToken) := by
  have hr1 := fst encEFGInstance encUnary
  have hri := snd encEFGInstance encUnary
  have hG := encEFGInstance_game_polyTime hr1
  have hw := computableInPolyTime_scaledObjWeight.comp (hr1.prod hri)
  have hhon := computableInPolyTime_honestPayoffSumTokens.comp (hG.prod hri)
  exact polyTime_of_eq
    (listCons_polyTime (const ttAdd)
      (listCons_polyTime (const ttMul) (listCons_polyTime (ttConst_polyTime hw) hhon)))
    fun _ => rfl

private theorem computableInPolyTime_objFormulaTokens :
    ComputableInPolyTime
      (fun inst : EFGInstance => ftAnd :: formulaTokens (nashObjFormula inst))
      encEFGInstance (encList encFormulaToken) := by
  have hG := encEFGInstance_game_polyTime (id' (encIn := encEFGInstance))
  have hnp := encEFG_numPlayers_polyTime hG
  have hsum := listAppend_polyTime
    (flatMap_pair_polyTime (unary_range' hnp) computableInPolyTime_objStep)
    (const [ttConst 0])
  have hthresh := listCons_polyTime (const ttMul)
    (listCons_polyTime (const (ttConst (-1)))
      (listCons_polyTime (ttConst_polyTime computableInPolyTime_scaledObjThresh)
        (const ([] : List TermToken))))
  have htoks := listCons_polyTime (const ttAdd) (listAppend_polyTime hsum hthresh)
  have hword := encTermTokens_bits_polyTime htoks
  refine polyTime_of_eq
    (listCons_polyTime (const ftAnd)
      (listCons_polyTime (const ftNot)
        (listCons_polyTime (ftLtZero_polyTime hword) (const ([] : List FormulaToken))))) ?_
  intro inst
  simp only [nashObjFormula, termGeZero, formulaTokens, encTerm_eq_encList_termTokens,
    termTokens_termSub, termTokens_termSum, termTokens, List.map_map]
  rfl

/-- The encoded existential real-arithmetic formula for `inst` is computable in polynomial time. -/
theorem computableInPolyTime_encNashFormula :
    ComputableInPolyTime (fun inst : EFGInstance => encFormula (nashNumVars inst.game)
      (nashFormula inst)) encEFGInstance encBits := by
  have hG := encEFGInstance_game_polyTime (id' (encIn := encEFGInstance))
  have h1 := computableInPolyTime_nonnegFormulaTokens.comp hG
  have h2 := computableInPolyTime_sumOneFormulaTokens.comp hG
  have h3 := computableInPolyTime_bellmanFormulaTokens.comp hG
  have h4 := computableInPolyTime_rootFormulaTokens.comp hG
  have h5 := computableInPolyTime_objFormulaTokens
  have hall := listAppend_polyTime
    (listAppend_polyTime
      (listAppend_polyTime
        (listAppend_polyTime (listAppend_polyTime h1 h2) h3) h4) h5)
    (const [ftNot, ftFalse])
  have htoks : ComputableInPolyTime
      (fun inst : EFGInstance => formulaTokens (nashFormula inst))
      encEFGInstance (encList encFormulaToken) := by
    refine polyTime_of_eq
      (ComputableInPolyTime.ite computableInPolyTime_instanceValidBool hall (const [ftFalse])) ?_
    intro inst
    by_cases hv : inst.validBool = true
    · simp only [hv, ↓reduceIte, nashFormula, formulaTokens_formulaAndList,
        List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      rfl
    · simp [hv, nashFormula, formulaTokens]
  have hbits := (ComputableInPolyTime.of_eq (encIn := encList encFormulaToken) (encOut := encBits)
    fun _ => rfl).comp htoks
  exact polyTime_of_eq hbits fun inst => (encFormula_eq_encList_formulaTokens _).symm

/-- **Proposition 1 (`theo:Nash-ExistRCom`, upper bound)**: `NashThreshold` lies in `∃ℝ`. -/
theorem NashThreshold_mem_ExistsReal :
    NashThreshold ∈ ExistsReal encEFGInstance := by
  refine ⟨fun inst => encFormula (nashNumVars inst.game) (nashFormula inst),
    computableInPolyTime_encNashFormula, fun inst => ?_⟩
  rw [encFormula_mem_ETR, nashFormula_solutionSet_nonempty_iff]

end Papers.arxiv_2507_11509
