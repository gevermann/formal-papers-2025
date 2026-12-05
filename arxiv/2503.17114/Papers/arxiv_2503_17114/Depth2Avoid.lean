module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Reductions
public import Papers.arxiv_2503_17114.KlivansServedioPTF
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Depth-2 Monotone and Multi-CNF Range Avoidance (`Proposition \ref{prop:special-case2}`)

This module formalizes `Proposition \ref{prop:special-case2}` unconditionally under standard Lean
axioms, proving deterministic polynomial-time (`FP`, and hence `FP^NP`) range avoidance for
multi-output CNF formulas (`MultiCNF`) and depth-`2` unbounded-fan-in monotone circuits
(`Depth2MonotoneCircuit`) whenever `m > 2 * ∑_{j ≤ d} C(m₂, j)` with `d = O(√(m₂ log s))`.

## Main definitions

* `Papers.arxiv_2503_17114.Depth2MonotoneCircuit`, `encDepth2Monotone`, `MultiCNF`,
  `encMultiCNF`: depth-`2` unbounded-fan-in monotone circuits and multi-output CNF instances.
* `Papers.arxiv_2503_17114.depth2ToMultiCNF`, `liftDepth2Avoid`: polynomial-time majority-layer
  flattening reduction from `Depth2MonotoneCircuit` to `MultiCNF`.
* `Papers.arxiv_2503_17114.solveMultiCNF`, `solveDepth2Monotone`: deterministic polynomial-time
  range-avoidance algorithms via Klivans–Servedio PTFs and rational nullspace elimination.

## Main results

* `Papers.arxiv_2503_17114.solveMultiCNF_avoids`, `computableInPolyTime_solveMultiCNF`:
  correctness and polynomial-time computability of `MultiCNF` range avoidance.
* `Papers.arxiv_2503_17114.solveDepth2Monotone_avoids`,
  `computableInPolyTime_solveDepth2Monotone`, `prop_special_case2`: correctness, `FP`, and `FP^NP`
  range avoidance for depth-`2` monotone circuits (`Proposition \ref{prop:special-case2}`).
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Complexity Cslib.LinearAlgebra Cslib.Logic.PL Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Depth-2 Monotone Circuits and Multi-CNF Carriers -/

/-- A depth-`2` unbounded-fan-in monotone circuit on `numInputs` inputs: each output is a top gate
`(isAnd, layer1)` whose children are depth-`1` monotone gates `(isAnd₁, vars)`. -/
@[ext]
structure Depth2MonotoneCircuit where
  /-- Number of inputs `m₂`. -/
  numInputs : ℕ
  /-- Output gates `(topIsAnd, layer1Gates)`. -/
  outputs : List (Bool × List (Bool × List ℕ))
  deriving DecidableEq

/-- Binary encoding of `Depth2MonotoneCircuit`. -/
enc_structure encDepth2Monotone : Depth2MonotoneCircuit where
  numInputs : encUnary,
  outputs : (encList (encPair encBool (encList (encPair encBool (encList encNat)))))

/-- Evaluate one output of a depth-`2` monotone circuit on `x : ℕ → Bool`. -/
@[expose]
def evalDepth2Output (x : ℕ → Bool) (g : Bool × List (Bool × List ℕ)) : Bool :=
  if g.1 then g.2.all (evalDepth1Gate x) else g.2.any (evalDepth1Gate x)

/-- Evaluate a depth-`2` monotone circuit on `x : Fin c.numInputs → Bool`. -/
@[expose]
def Depth2MonotoneCircuit.eval (c : Depth2MonotoneCircuit) (x : Fin c.numInputs → Bool) :
    List Bool :=
  c.outputs.map fun g =>
    evalDepth2Output (fun i => if h : i < c.numInputs then x ⟨i, h⟩ else false) g

/-- Total flattened clause-size bound of a depth-`2` monotone circuit: maximum over outputs of
the number of flattened clauses (`1` per opposite-type child gate, `vars.length` per same-type
child gate). -/
def Depth2MonotoneCircuit.maxFlattenedClauses (c : Depth2MonotoneCircuit) : ℕ :=
  (c.outputs.map fun g =>
    (g.2.map fun h => if h.1 == g.1 then h.2.length else 1).sum).foldl max 0

/-- A multi-output CNF instance on `numVars` Boolean variables. -/
@[ext]
structure MultiCNF where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- List of CNF output formulas. -/
  formulas : List (CNF ℕ)
  deriving DecidableEq

/-- Binary encoding of `MultiCNF`. -/
enc_structure encMultiCNF : MultiCNF where
  numVars : encUnary,
  formulas : (encList (encList (encList (encPair encNat encBool))))

/-- Evaluate a `MultiCNF` on `x : Fin c.numVars → Bool`. -/
@[expose]
def MultiCNF.eval (c : MultiCNF) (x : Fin c.numVars → Bool) : List Bool :=
  c.formulas.map fun φ => φ.eval (fun i => if h : i < c.numVars then x ⟨i, h⟩ else false)

/-! ### 2. Depth-2 Monotone Reduction to `MultiCNF` -/

/-- Flatten one top-`AND` output gate into a positive CNF formula. -/
@[expose]
def flattenAndOutput (layer1 : List (Bool × List ℕ)) : CNF ℕ :=
  layer1.flatMap fun h =>
    if h.1 then h.2.map (fun v => [(v, true)])
    else [h.2.map (fun v => (v, true))]

/-- `flatMap` formula for `flattenAndOutput`. -/
theorem flattenAndOutput_eq_flatMap (layer1 : List (Bool × List ℕ)) :
    flattenAndOutput layer1 =
      layer1.flatMap fun h =>
        if h.1 then h.2.map (fun v => [(v, true)])
        else [h.2.map (fun v => (v, true))] := rfl

/-- Flatten the negation of one top-`OR` output gate into a negative CNF formula. -/
@[expose]
def flattenNegOrOutput (layer1 : List (Bool × List ℕ)) : CNF ℕ :=
  layer1.flatMap fun h =>
    if h.1 then [h.2.map (fun v => (v, false))]
    else h.2.map (fun v => [(v, false)])

/-- `flatMap` formula for `flattenNegOrOutput`. -/
theorem flattenNegOrOutput_eq_flatMap (layer1 : List (Bool × List ℕ)) :
    flattenNegOrOutput layer1 =
      layer1.flatMap fun h =>
        if h.1 then [h.2.map (fun v => (v, false))]
        else h.2.map (fun v => [(v, false)]) := rfl

theorem eval_flattenAndOutput (x : ℕ → Bool) (layer1 : List (Bool × List ℕ)) :
    (flattenAndOutput layer1).eval x = evalDepth2Output x (true, layer1) := by
  induction layer1 with
  | nil => rfl
  | cons h rest ih =>
    simp only [flattenAndOutput, List.flatMap_cons, CNF.eval_append, evalDepth2Output, ↓reduceIte,
      List.all_cons] at ih ⊢
    rw [ih]
    congr 1
    rcases h with ⟨b, vs⟩
    cases b
    · simp only [evalDepth1Gate_false, Bool.false_eq_true, ↓reduceIte, CNF.eval_cons, CNF.eval_nil,
        Bool.and_true]
      induction vs with
      | nil => rfl
      | cons v vs ihv =>
        simp only [List.map_cons, Clause.eval_cons, Literal.eval, List.any_cons, ihv]
        cases x v <;> rfl
    · simp only [evalDepth1Gate_true, ↓reduceIte]
      induction vs with
      | nil => rfl
      | cons v vs ihv =>
        simp only [List.map_cons, CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval,
          Bool.or_false, List.all_cons, ihv]
        cases x v <;> rfl

theorem eval_flattenNegOrOutput (x : ℕ → Bool) (layer1 : List (Bool × List ℕ)) :
    (flattenNegOrOutput layer1).eval x = !evalDepth2Output x (false, layer1) := by
  induction layer1 with
  | nil => rfl
  | cons h rest ih =>
    simp only [flattenNegOrOutput, List.flatMap_cons, CNF.eval_append, evalDepth2Output,
      Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.not_or] at ih ⊢
    rw [ih]
    congr 1
    rcases h with ⟨b, vs⟩
    cases b
    · simp only [evalDepth1Gate_false, Bool.false_eq_true, ↓reduceIte]
      induction vs with
      | nil => rfl
      | cons v vs ihv =>
        simp only [List.map_cons, CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Literal.eval,
          Bool.or_false, List.any_cons, Bool.not_or, ihv]
        cases x v <;> rfl
    · simp only [evalDepth1Gate_true, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true]
      induction vs with
      | nil => rfl
      | cons v vs ihv =>
        simp only [List.map_cons, Clause.eval_cons, Literal.eval, List.all_cons, Bool.not_and, ihv]
        cases x v <;> rfl

theorem length_flattenAndOutput (layer1 : List (Bool × List ℕ)) :
    (flattenAndOutput layer1).length =
      (layer1.map fun h => if h.1 == true then h.2.length else 1).sum := by
  induction layer1 with
  | nil => rfl
  | cons h rest ih =>
    unfold flattenAndOutput
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    change _ + (flattenAndOutput rest).length = _
    rw [ih]
    cases h.1 <;> simp

theorem length_flattenNegOrOutput (layer1 : List (Bool × List ℕ)) :
    (flattenNegOrOutput layer1).length =
      (layer1.map fun h => if h.1 == false then h.2.length else 1).sum := by
  induction layer1 with
  | nil => rfl
  | cons h rest ih =>
    unfold flattenNegOrOutput
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    change _ + (flattenNegOrOutput rest).length = _
    rw [ih]
    cases h.1 <;> simp

/-- Selected polarity (`true` = keep top-`AND`, `false` = keep top-`OR` and negate). -/
@[expose]
def depth2MajorityPolarity (c : Depth2MonotoneCircuit) : Bool :=
  decide ((c.outputs.filter (fun g => !g.1)).length ≤ (c.outputs.filter (fun g => g.1)).length)

/-- Decision formula for `depth2MajorityPolarity`. -/
theorem depth2MajorityPolarity_eq_decide (c : Depth2MonotoneCircuit) :
    depth2MajorityPolarity c =
      decide ((c.outputs.filter (fun g => !g.1)).length ≤
        (c.outputs.filter (fun g => g.1)).length) := rfl

/-- Reduce a depth-`2` monotone circuit to a `MultiCNF` with at least `⌈m / 2⌉` formulas. -/
@[expose]
def depth2ToMultiCNF (c : Depth2MonotoneCircuit) : MultiCNF :=
  ⟨c.numInputs,
    if depth2MajorityPolarity c then
      (c.outputs.filter (fun g => g.1)).map (fun g => flattenAndOutput g.2)
    else
      (c.outputs.filter (fun g => !g.1)).map (fun g => flattenNegOrOutput g.2)⟩

/-- Constructor formula for `depth2ToMultiCNF`. -/
theorem depth2ToMultiCNF_eq_mk (c : Depth2MonotoneCircuit) :
    depth2ToMultiCNF c =
      ⟨c.numInputs,
        if depth2MajorityPolarity c then
          (c.outputs.filter (fun g => g.1)).map (fun g => flattenAndOutput g.2)
        else
          (c.outputs.filter (fun g => !g.1)).map (fun g => flattenNegOrOutput g.2)⟩ := rfl

/-- Lift an avoiding bitstring `y'` for `depth2ToMultiCNF c` back to an avoiding bitstring for
`c`, implemented as a single left fold over `c.outputs`. -/
@[expose]
def liftDepth2Avoid (c : Depth2MonotoneCircuit) (y' : List Bool) : List Bool :=
  let pol := depth2MajorityPolarity c
  (c.outputs.foldl
    (fun (st : List Bool × List Bool) g =>
      if g.1 == pol then
        let b := st.1.headD false
        (st.1.tail, st.2 ++ [if pol then b else !b])
      else
        (st.1, st.2 ++ [false]))
    (y', [])).2

theorem length_depth2ToMultiCNF_ge (c : Depth2MonotoneCircuit) :
    (c.outputs.length + 1) / 2 ≤ (depth2ToMultiCNF c).formulas.length := by
  have hsplit : (c.outputs.filter (fun g => g.1)).length +
      (c.outputs.filter (fun g => !g.1)).length = c.outputs.length := by
    induction c.outputs with
    | nil => rfl
    | cons g gs ih =>
      cases hg : g.1 <;> simp [hg] <;> omega
  unfold depth2ToMultiCNF depth2MajorityPolarity
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    simp only [List.length_map]
    omega
  · simp only [decide_eq_true_eq, not_le] at h
    simp only [List.length_map]
    omega

theorem liftDepth2Avoid_avoids (c : Depth2MonotoneCircuit) {y' : List Bool}
    (hy' : y'.length = (depth2ToMultiCNF c).formulas.length ∧
      ∀ x : Fin c.numInputs → Bool, (depth2ToMultiCNF c).eval x ≠ y') :
    (liftDepth2Avoid c y').length = c.outputs.length ∧
      ∀ x : Fin c.numInputs → Bool, c.eval x ≠ liftDepth2Avoid c y' := by
  let step (pol : Bool) (st : List Bool × List Bool) (g : Bool × List (Bool × List ℕ)) :
      List Bool × List Bool :=
    if g.1 == pol then
      let b := st.1.headD false
      (st.1.tail, st.2 ++ [if pol then b else !b])
    else
      (st.1, st.2 ++ [false])
  have hfold_inv : ∀ (pol : Bool) (outs : List (Bool × List (Bool × List ℕ)))
      (ys acc : List Bool),
      (outs.foldl (step pol) (ys, acc)).2.length = acc.length + outs.length ∧
      (∀ x : ℕ → Bool,
        ys.length = (outs.filter (fun g => g.1 == pol)).length →
        outs.map (evalDepth2Output x) = (outs.foldl (step pol) (ys, acc)).2.drop acc.length →
        (outs.filter (fun g => g.1 == pol)).map
          (fun g => if pol then (flattenAndOutput g.2).eval x
                    else (flattenNegOrOutput g.2).eval x) = ys) := by
    intro pol outs
    induction outs with
    | nil =>
      intro ys acc
      refine ⟨by simp, fun _ hlen _ => ?_⟩
      simp only [List.filter_nil, List.length_nil] at hlen
      exact (List.eq_nil_of_length_eq_zero hlen).symm
    | cons g gs ih =>
      intro ys acc
      simp only [List.foldl_cons]
      have hpref : ∀ (l : List (Bool × List (Bool × List ℕ))) (s : List Bool × List Bool),
          s.2 <+: (l.foldl (step pol) s).2 := by
        intro l; induction l with
        | nil => intro s; exact List.prefix_refl _
        | cons a as iha =>
          intro s
          have h1 : s.2 <+: (step pol s a).2 := by
            dsimp only [step]; split_ifs <;> exact List.prefix_append _ _
          exact h1.trans (iha _)
      by_cases hgp : g.1 == pol
      · have hstep_eq : step pol (ys, acc) g =
            (ys.tail, acc ++ [if pol then ys.headD false else !ys.headD false]) := by
          simp only [step, hgp, ↓reduceIte]
        rw [hstep_eq]
        have ⟨hlen, hproj⟩ := ih ys.tail (acc ++ [if pol then ys.headD false else !ys.headD false])
        refine ⟨by rw [hlen, List.length_append]; simp; omega, fun x hyl hmatch => ?_⟩
        simp only [List.filter_cons, hgp, ↓reduceIte, List.length_cons, List.map_cons] at hyl ⊢
        rcases ys with _ | ⟨b, bs⟩
        · simp at hyl
        · simp only [List.headD_cons, List.tail_cons] at hmatch hproj hlen ⊢
          have hget0 : evalDepth2Output x g = (if pol then b else !b) := by
            have h1 := congrArg (fun l => l.getD 0 false) hmatch
            simp only [List.map_cons, List.getD_cons_zero] at h1
            obtain ⟨suf, hsuf⟩ := hpref gs (bs, acc ++ [if pol then b else !b])
            have hdrop : (gs.foldl (step pol) (bs, acc ++ [if pol then b else !b])).2.drop
                acc.length = [if pol then b else !b] ++ suf := by
              rw [← hsuf, List.append_assoc, List.drop_left]
            rw [hdrop] at h1
            simpa using h1
          have htail : gs.map (evalDepth2Output x) =
              (gs.foldl (step pol) (bs, acc ++ [if pol then b else !b])).2.drop
                (acc ++ [if pol then b else !b]).length := by
            have h1 := congrArg List.tail hmatch
            simp only [List.map_cons, List.tail_cons, List.tail_drop] at h1
            simpa [List.length_append] using h1
          refine congrArg₂ List.cons ?_ (hproj x (by simpa using hyl) htail)
          have hg1 : g.1 = pol := beq_iff_eq.mp hgp
          cases hpol : pol
          · subst hg1
            rw [eval_flattenNegOrOutput]
            simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hget0 ⊢
            have h2 : evalDepth2Output x (false, g.2) = !b := by
              simpa [evalDepth2Output, hpol] using hget0
            rw [h2, Bool.not_not]
          · subst hg1
            rw [eval_flattenAndOutput]
            simpa [evalDepth2Output, hpol] using hget0
      · have hstep_eq : step pol (ys, acc) g = (ys, acc ++ [false]) := by
          simp only [step, hgp, Bool.false_eq_true, ↓reduceIte]
        rw [hstep_eq]
        have ⟨hlen, hproj⟩ := ih ys (acc ++ [false])
        refine ⟨by rw [hlen, List.length_append]; simp; omega, fun x hyl hmatch => ?_⟩
        simp only [List.filter_cons, hgp, Bool.false_eq_true, ↓reduceIte] at hyl ⊢
        have htail : gs.map (evalDepth2Output x) =
            (gs.foldl (step pol) (ys, acc ++ [false])).2.drop (acc ++ [false]).length := by
          have h1 := congrArg List.tail hmatch
          simp only [List.map_cons, List.tail_cons, List.tail_drop] at h1
          simpa [List.length_append] using h1
        exact hproj x hyl htail
  have ⟨hlen, hproj⟩ := hfold_inv (depth2MajorityPolarity c) c.outputs y' []
  refine ⟨by simpa [liftDepth2Avoid, step] using hlen, fun x hx => ?_⟩
  apply hy'.2 x
  have hpol_eq : (c.outputs.filter (fun g => g.1 == depth2MajorityPolarity c)).map
      (fun g => if depth2MajorityPolarity c then (flattenAndOutput g.2).eval
          (fun i => if h : i < c.numInputs then x ⟨i, h⟩ else false)
        else (flattenNegOrOutput g.2).eval
          (fun i => if h : i < c.numInputs then x ⟨i, h⟩ else false)) = y' := by
    refine hproj (fun i => if h : i < c.numInputs then x ⟨i, h⟩ else false) ?_
      (by simpa [Depth2MonotoneCircuit.eval, liftDepth2Avoid, step] using hx)
    rw [hy'.1]
    unfold depth2ToMultiCNF
    cases depth2MajorityPolarity c <;> simp
  unfold depth2ToMultiCNF MultiCNF.eval at *
  cases hp : depth2MajorityPolarity c
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hpol_eq ⊢
    simpa [List.map_map, Function.comp_def] using hpol_eq
  · simp only [hp, ↓reduceIte] at hpol_eq ⊢
    simpa [List.map_map, Function.comp_def] using hpol_eq

/-! ### 3. Multi-CNF and Depth-2 Monotone Avoidance Solvers -/

/-- Assemble the `D × m` rational matrix of PTF coefficients for a `MultiCNF`, run
`Cslib.LinearAlgebra.ratKernelBasis`, and read signs of the first kernel vector. -/
@[expose]
def solveMultiCNF (c : MultiCNF) : List Bool :=
  let n := c.numVars
  let m := c.formulas.length
  let s := (c.formulas.map List.length).foldl max 1
  let t := cnfPtfWidth n s
  let d := cnfPtfDegree n s
  let monoms := cappedSubsetsUpTo n d m
  let allLeaves := c.formulas.map fun φ => buildPtfLeaves n t (2 * m) φ
  let rows : List (List ℚ) := monoms.map fun S =>
    allLeaves.map fun leaves => ((ptfMonomialCoeff s leaves S : ℤ) : ℚ)
  let table : RatTable := ⟨monoms.length, m, rows⟩
  let vec := (ratKernelBasis table).headD []
  (List.range m).map fun j => decide ((0 : ℚ) < vec.getD j 0)

/-- Sign-reading expansion of `solveMultiCNF`. -/
theorem solveMultiCNF_eq_map (c : MultiCNF) :
    solveMultiCNF c =
      let n := c.numVars
      let m := c.formulas.length
      let s := (c.formulas.map List.length).foldl max 1
      let t := cnfPtfWidth n s
      let d := cnfPtfDegree n s
      let monoms := cappedSubsetsUpTo n d m
      let allLeaves := c.formulas.map fun φ => buildPtfLeaves n t (2 * m) φ
      let rows : List (List ℚ) := monoms.map fun S =>
        allLeaves.map fun leaves => ((ptfMonomialCoeff s leaves S : ℤ) : ℚ)
      let table : RatTable := ⟨monoms.length, m, rows⟩
      let vec := (ratKernelBasis table).headD []
      (List.range m).map fun j => decide ((0 : ℚ) < vec.getD j 0) := rfl

/-- Deterministic polynomial-time solver for depth-`2` monotone circuits (`Proposition 2`). -/
@[expose]
def solveDepth2Monotone (c : Depth2MonotoneCircuit) : List Bool :=
  liftDepth2Avoid c (solveMultiCNF (depth2ToMultiCNF c))

/-- **Correctness of `solveMultiCNF`**: Whenever every formula in `c : MultiCNF` has at most `s`
clauses and `ptfMonomialCount c.numVars (cnfPtfDegree c.numVars s) < c.formulas.length`,
`solveMultiCNF c` avoids `range(c)`. -/
theorem solveMultiCNF_avoids {c : MultiCNF}
    (hm : ptfMonomialCount c.numVars
      (cnfPtfDegree c.numVars ((c.formulas.map List.length).foldl max 1)) < c.formulas.length) :
    (solveMultiCNF c).length = c.formulas.length ∧
      ∀ x : Fin c.numVars → Bool, c.eval x ≠ solveMultiCNF c := by
  set n := c.numVars
  set m := c.formulas.length
  set s := (c.formulas.map List.length).foldl max 1
  set t := cnfPtfWidth n s
  set L := cnfPtfLeftDepth n s
  set d := cnfPtfDegree n s
  have hs1 : 1 ≤ s := by
    have hge : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init := by
      intro l
      induction l with
      | nil => intro _; exact le_rfl
      | cons a as ih => intro init; exact (le_max_left init a).trans (ih _)
    exact hge _ 1
  have hφ_le_s : ∀ φ ∈ c.formulas, φ.length ≤ s := by
    intro φ hφ
    have hge : ∀ (l : List ℕ) (init : ℕ) (a : ℕ), a ∈ l → a ≤ l.foldl max init := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons b bs ih =>
        intro init a ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact (le_max_right init a).trans (by
            have : ∀ (ls : List ℕ) (z : ℕ), z ≤ ls.foldl max z := by
              intro ls; induction ls with
              | nil => intro _; exact le_rfl
              | cons u us ihu => intro z; exact (le_max_left z u).trans (ihu _)
            exact this bs _)
        · exact ih _ a hmem
    exact hge (c.formulas.map List.length) 1 φ.length (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
  have hmono_L_le_d : ptfMonomialCount n L ≤ ptfMonomialCount n d := by
    by_cases hLn : L ≤ n
    · have hLd : L ≤ d := le_min hLn (Nat.le_add_right L t)
      exact ptfMonomialCount_mono hLd
    · have hd_eq : d = n := Nat.min_eq_left (by omega)
      rw [hd_eq]
      have hzero : ∀ j ∈ Finset.range (L + 1), j ∉ Finset.range (n + 1) → n.choose j = 0 := by
        intro j _ hj
        exact Nat.choose_eq_zero_of_lt (by simp at hj; omega)
      exact le_of_eq (Finset.sum_subset (Finset.range_mono (by omega)) hzero).symm
  have hfuel : 2 * ptfMonomialCount n L ≤ 2 * m := by omega
  have hmonoms_eq : cappedSubsetsUpTo n d m = allSubsetsUpTo n d :=
    cappedSubsetsUpTo_eq_allSubsetsUpTo hm.le
  refine ⟨by simp [solveMultiCNF, m], fun x hx => ?_⟩
  let x' : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
  let allLeaves := c.formulas.map fun φ => buildPtfLeaves n t (2 * m) φ
  let rows : List (List ℚ) := (allSubsetsUpTo n d).map fun S =>
    allLeaves.map fun leaves => ((ptfMonomialCoeff s leaves S : ℤ) : ℚ)
  let table : RatTable := ⟨(allSubsetsUpTo n d).length, m, rows⟩
  have hspec := rationalElim_spec table
  have hD_lt_m : table.numRows < table.numCols := by
    dsimp only [table]
    rw [(allSubsetsUpTo_spec n d).2.2.2]
    exact hm
  have hrank_le : (rationalElim table).rank ≤ table.numRows := by
    rw [hspec.2.2.2.2.1]
    exact Matrix.rank_le_height table.toMatrix
  have hker_pos : 0 < (ratKernelBasis table).length := by
    have hlen := hspec.2.2.2.2.2.2.2.2.2.2.1
    change (ratKernelBasis table).length = table.numCols - (rationalElim table).rank at hlen
    omega
  let cvec := (ratKernelBasis table).headD []
  have hcvec_eq : cvec = (ratKernelBasis table)[0]'hker_pos := by
    dsimp only [cvec]
    generalize h : ratKernelBasis table = l at hker_pos ⊢
    cases l with
    | nil => cases hker_pos
    | cons v vs => rfl
  let cfin : Fin m → ℚ := fun j => cvec.getD j.val 0
  have hli := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hspan := hspec.2.2.2.2.2.2.2.2.2.2.2.2
  have hcfin_ne : cfin ≠ 0 := by
    have hne := hli.ne_zero (⟨0, hker_pos⟩ : Fin (rationalElim table).kernelBasis.length)
    simpa [cfin, hcvec_eq, ratKernelBasis] using hne
  have hcfin_ker : Matrix.mulVec table.toMatrix cfin = 0 := by
    have hmem : cfin ∈ LinearMap.ker table.toMatrix.mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span
        ⟨⟨0, hker_pos⟩, by funext j; simp [cfin, hcvec_eq, ratKernelBasis]⟩
    exact LinearMap.mem_ker.mp hmem
  have hsum_zero : ∑ j : Fin m, cfin j *
      (((allSubsetsUpTo n d).map fun S =>
        ptfMonomialCoeff s (allLeaves.getD j.val []) S * evalMonomial x' S).sum : ℚ) = 0 := by
    have hrow_zero : ∀ i : Fin table.numRows,
        ∑ j : Fin m, table.toMatrix i j * cfin j = 0 := fun i => congrFun hcfin_ker i
    have htot : ∑ i : Fin table.numRows,
        (evalMonomial x' ((allSubsetsUpTo n d)[i.val]'i.isLt) : ℚ) *
          (∑ j : Fin m, table.toMatrix i j * cfin j) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hrow_zero i, mul_zero]
    have hrew : ∑ i : Fin table.numRows,
        (evalMonomial x' ((allSubsetsUpTo n d)[i.val]'i.isLt) : ℚ) *
          (∑ j : Fin m, table.toMatrix i j * cfin j) =
        ∑ j : Fin m, cfin j *
          ∑ i : Fin table.numRows, table.toMatrix i j *
            (evalMonomial x' ((allSubsetsUpTo n d)[i.val]'i.isLt) : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew] at htot
    rw [← htot]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hmat_entry : ∀ i : Fin table.numRows,
        table.toMatrix i j =
          ((ptfMonomialCoeff s (allLeaves.getD j.val [])
            ((allSubsetsUpTo n d)[i.val]'i.isLt) : ℤ) : ℚ) := by
      intro i
      rw [RowTable.toMatrix_apply, RowTable.entry]
      dsimp only [table, rows]
      have hj_all : j.val < allLeaves.length := by simp [allLeaves, m]
      have hi_rows : i.val < rows.length := by simp only [rows, List.length_map]; exact i.isLt
      rw [List.getD_eq_getElem rows _ hi_rows]
      simp only [rows, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simp [hj_all]), List.getElem_map,
        List.getD_eq_getElem _ _ hj_all]
    simp_rw [hmat_entry]
    have hlist_sum_fin : ∀ (l : List (List ℕ)) (g : List ℕ → ℚ),
        (l.map g).sum = ∑ i : Fin l.length, g l[i.val] := by
      intro l g
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.sum_cons, ih]
        exact (Fin.sum_univ_succ (n := as.length) (fun i => g (a :: as)[i.val])).symm
    have hcast_sum : ∀ l : List (List ℕ),
        ((l.map fun S =>
            ptfMonomialCoeff s (allLeaves.getD j.val []) S * evalMonomial x' S).sum : ℚ) =
        (l.map fun S => ((ptfMonomialCoeff s (allLeaves.getD j.val []) S : ℤ) : ℚ) *
          (evalMonomial x' S : ℚ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons S Ss ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ih]
    rw [hcast_sum (allSubsetsUpTo n d)]
    exact hlist_sum_fin (allSubsetsUpTo n d)
      (fun S => ((ptfMonomialCoeff s (allLeaves.getD j.val []) S : ℤ) : ℚ) *
        (evalMonomial x' S : ℚ))
  have hx_eval : ∀ j : Fin m, c.formulas[j.val].eval x' = decide ((0 : ℚ) < cfin j) := by
    intro j
    have hsolve_eq : solveMultiCNF c =
        (List.range m).map (fun k => decide ((0 : ℚ) < cvec.getD k 0)) := by
      unfold solveMultiCNF
      dsimp only [cvec, table, rows, allLeaves]
      rw [show c.numVars = n from rfl, show c.formulas.length = m from rfl,
        show (c.formulas.map List.length).foldl max 1 = s from rfl,
        show cnfPtfWidth n s = t from rfl, show cnfPtfDegree n s = d from rfl, hmonoms_eq]
    rw [hsolve_eq] at hx
    have h1 := congrArg (fun l => l.getD j.val false) hx
    have hj_m : j.val < m := j.isLt
    have hlhs : (c.eval x).getD j.val false = c.formulas[j.val].eval x' := by
      unfold MultiCNF.eval
      rw [List.getD_eq_getElem _ _ (by simp [hj_m, m]), List.getElem_map]
    have hrhs : ((List.range m).map (fun k => decide ((0 : ℚ) < cvec.getD k 0))).getD j.val false =
        decide ((0 : ℚ) < cfin j) := by
      rw [List.getD_eq_getElem _ _ (by simp [hj_m]), List.getElem_map, List.getElem_range]
    rw [hlhs, hrhs] at h1
    exact h1
  have hterm_nonneg : ∀ j : Fin m,
      0 ≤ cfin j * (((allSubsetsUpTo n d).map fun S =>
        ptfMonomialCoeff s (allLeaves.getD j.val []) S * evalMonomial x' S).sum : ℚ) := by
    intro j
    have hφ_mem : c.formulas[j.val] ∈ c.formulas := List.getElem_mem j.isLt
    have hptf := (cnf_ptf_tree_sound (hφ_le_s _ hφ_mem) hs1 hfuel).2 x
    have hleaves_j : allLeaves.getD j.val [] = buildPtfLeaves n t (2 * m) c.formulas[j.val] := by
      rw [List.getD_eq_getElem _ _ (by simp [allLeaves, m])]
      simp [allLeaves]
    rw [hleaves_j]
    have hx_j := hx_eval j
    by_cases hpos : (0 : ℚ) < cfin j
    · rw [decide_eq_true hpos] at hx_j
      have hp : (0 : ℚ) < (((allSubsetsUpTo n d).map fun S =>
          ptfMonomialCoeff s (buildPtfLeaves n t (2 * m) c.formulas[j.val]) S *
            evalMonomial x' S).sum : ℚ) := by exact_mod_cast hptf.1 hx_j
      exact mul_nonneg hpos.le hp.le
    · rw [decide_eq_false hpos] at hx_j
      have hn : (((allSubsetsUpTo n d).map fun S =>
          ptfMonomialCoeff s (buildPtfLeaves n t (2 * m) c.formulas[j.val]) S *
            evalMonomial x' S).sum : ℚ) < 0 := by exact_mod_cast hptf.2 hx_j
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hpos) hn.le
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, cfin j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcfin_ne (funext hall)
  have hterm_pos : 0 < cfin j₀ * (((allSubsetsUpTo n d).map fun S =>
      ptfMonomialCoeff s (allLeaves.getD j₀.val []) S * evalMonomial x' S).sum : ℚ) := by
    have hφ_mem : c.formulas[j₀.val] ∈ c.formulas := List.getElem_mem j₀.isLt
    have hptf := (cnf_ptf_tree_sound (hφ_le_s _ hφ_mem) hs1 hfuel).2 x
    have hleaves_j : allLeaves.getD j₀.val [] = buildPtfLeaves n t (2 * m) c.formulas[j₀.val] := by
      rw [List.getD_eq_getElem _ _ (by simp [allLeaves, m])]
      simp [allLeaves]
    rw [hleaves_j]
    have hx_j := hx_eval j₀
    rcases lt_or_gt_of_ne hj₀ with hneg | hpos
    · rw [decide_eq_false (not_lt.mpr hneg.le)] at hx_j
      have hn : (((allSubsetsUpTo n d).map fun S =>
          ptfMonomialCoeff s (buildPtfLeaves n t (2 * m) c.formulas[j₀.val]) S *
            evalMonomial x' S).sum : ℚ) < 0 := by exact_mod_cast hptf.2 hx_j
      exact mul_pos_of_neg_of_neg hneg hn
    · rw [decide_eq_true hpos] at hx_j
      have hp : (0 : ℚ) < (((allSubsetsUpTo n d).map fun S =>
          ptfMonomialCoeff s (buildPtfLeaves n t (2 * m) c.formulas[j₀.val]) S *
            evalMonomial x' S).sum : ℚ) := by exact_mod_cast hptf.1 hx_j
      exact mul_pos hpos hp
  have hsum_pos : 0 < ∑ j : Fin m, cfin j *
      (((allSubsetsUpTo n d).map fun S =>
        ptfMonomialCoeff s (allLeaves.getD j.val []) S * evalMonomial x' S).sum : ℚ) :=
    Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₀, Finset.mem_univ _, hterm_pos⟩
  linarith

/-- **Correctness of `solveDepth2Monotone` (`Proposition \ref{prop:special-case2}`)**:
Whenever `c : Depth2MonotoneCircuit` has `m` outputs, `m₂ = c.numInputs` inputs, and
`2 * ptfMonomialCount m₂ (cnfPtfDegreeBound m₂ (max 1 c.maxFlattenedClauses)) < m`
(where `cnfPtfDegreeBound m₂ s = min m₂ (4 * √(2 * m₂ * (log₂ s + 1)) + 4) = O(√(m₂ log s))`),
`solveDepth2Monotone c` avoids `range(c)`. -/
theorem solveDepth2Monotone_avoids {c : Depth2MonotoneCircuit}
    (hm : 2 * ptfMonomialCount c.numInputs
      (cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses)) < c.outputs.length) :
    (solveDepth2Monotone c).length = c.outputs.length ∧
      ∀ x : Fin c.numInputs → Bool, c.eval x ≠ solveDepth2Monotone c := by
  refine liftDepth2Avoid_avoids c (solveMultiCNF_avoids ?_)
  set cnf := depth2ToMultiCNF c
  have hnum_eq : cnf.numVars = c.numInputs := rfl
  have hs_le : ((cnf.formulas.map List.length).foldl max 1) ≤
      max 1 c.maxFlattenedClauses := by
    have hfold_le : ∀ (l : List ℕ) (init bound : ℕ), init ≤ bound → (∀ a ∈ l, a ≤ bound) →
        l.foldl max init ≤ bound := by
      intro l
      induction l with
      | nil => intro _ _ h _; exact h
      | cons a as ih =>
        intro init bound hi ha
        exact ih _ bound (max_le hi (ha a (List.mem_cons_self ..)))
          (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    refine hfold_le _ 1 (max 1 c.maxFlattenedClauses) (le_max_left _ _) fun a ha => ?_
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp ha
    have hle_max : ∀ g ∈ c.outputs,
        (g.2.map fun h => if h.1 == g.1 then h.2.length else 1).sum ≤ c.maxFlattenedClauses := by
      intro g hg
      have hmem : (g.2.map fun h => if h.1 == g.1 then h.2.length else 1).sum ∈
          c.outputs.map
            (fun g => (g.2.map fun h => if h.1 == g.1 then h.2.length else 1).sum) :=
        List.mem_map.mpr ⟨g, hg, rfl⟩
      have hge : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → x ≤ l.foldl max init := by
        intro l; induction l with
        | nil => intro _ _ h; cases h
        | cons b bs ih =>
          intro init x hx
          rcases List.mem_cons.mp hx with rfl | hmem'
          · exact (le_max_right init x).trans (by
              have : ∀ (ls : List ℕ) (z : ℕ), z ≤ ls.foldl max z := by
                intro ls; induction ls with
                | nil => intro _; exact le_rfl
                | cons u us ihu => intro z; exact (le_max_left z u).trans (ihu _)
              exact this bs _)
          · exact ih _ x hmem'
      exact hge _ 0 _ hmem
    unfold cnf depth2ToMultiCNF at hφ
    split_ifs at hφ with hpol
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hφ
      rcases List.mem_filter.mp hg with ⟨hgmem, hg1⟩
      rw [length_flattenAndOutput]
      have htmp : (g.2.map fun h => if h.1 == true then h.2.length else 1).sum ≤
          c.maxFlattenedClauses := by simpa [hg1] using hle_max g hgmem
      exact htmp.trans (le_max_right _ _)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hφ
      rcases List.mem_filter.mp hg with ⟨hgmem, hg1⟩
      have hg1f : g.1 = false := by simpa using hg1
      rw [length_flattenNegOrOutput]
      have htmp : (g.2.map fun h => if h.1 == false then h.2.length else 1).sum ≤
          c.maxFlattenedClauses := by simpa [hg1f] using hle_max g hgmem
      exact htmp.trans (le_max_right _ _)
  have hdeg_le : cnfPtfDegree cnf.numVars ((cnf.formulas.map List.length).foldl max 1) ≤
      cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses) := by
    rw [hnum_eq]
    exact (cnfPtfDegree_le_bound _ _).trans (cnfPtfDegreeBound_mono hs_le)
  have hcnt_le : ptfMonomialCount cnf.numVars
      (cnfPtfDegree cnf.numVars ((cnf.formulas.map List.length).foldl max 1)) ≤
      ptfMonomialCount c.numInputs
        (cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses)) := by
    rw [hnum_eq]
    exact ptfMonomialCount_mono hdeg_le
  have hcnf_len : (c.outputs.length + 1) / 2 ≤ cnf.formulas.length :=
    length_depth2ToMultiCNF_ge c
  omega

end Papers.arxiv_2503_17114
