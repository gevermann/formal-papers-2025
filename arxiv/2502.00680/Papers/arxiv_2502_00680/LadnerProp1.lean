module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Logics.RealArithmetic.Basic
public import CslibFrontier.Logics.RealArithmetic.Encoding
public import Papers.arxiv_2502_00680.BSSArith
public import Papers.arxiv_2502_00680.BSSTheorem1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Logics.RealArithmetic.FormulaTokenDecoding
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Papers.arxiv_2502_00680.BSSArithPolyTime
import Mathlib.Tactic.Ring

/-!
# Existential Real Formulas for `QPS⁰` and `NP` Machines (Proposition 1)

This module formalizes Proposition 1 of Section 4 of Meer and Wurm (`arXiv:2502.00680`): for each
input length `n ∈ ℕ`, there exist effectively (in fact polynomial-time) computable existential
first-order formulas over the real closed field `ℝ` with rational (integer after denominator
clearing) coefficients characterizing:
* (a) real solvability of `n`-bit `QPS⁰` instances (`proposition1a`);
* (b) accepting computations of any polynomial-time `NP` language or nondeterministic Turing
  machine on `n`-bit inputs (`proposition1b`, `proposition1b_of_ntm`).

## Main definitions

* `Papers.arxiv_2502_00680.ExistentialRealFormula`: an existential first-order formula
  `∃ y ∈ ℝ^m, φ(x, y)` with `n` free real variables and integer-polynomial matrix over
  `Cslib.Logic.RealArithmetic.Formula`.
* `Papers.arxiv_2502_00680.ExistentialRealFormula.Holds`: real satisfaction at `x : Fin n → ℝ`.
* `Papers.arxiv_2502_00680.encExistentialRealFormula`: canonical binary encoding pairing the
  unary existential-block length with `Cslib.Logic.RealArithmetic.encFormula`.
* `Papers.arxiv_2502_00680.bssToExistentialRealFormula`: uniform polynomial-time compilation of
  a rational BSS machine and polynomial time bound into an `ExistentialRealFormula n`.

## Main results

* `Papers.arxiv_2502_00680.computableInPolyTime_bssToExistentialRealFormula`: the compilation
  runs in polynomial time in unary `n` (and is hence Turing-computable).
* `Papers.arxiv_2502_00680.proposition1a`: Proposition 1(a) for `QPS0`.
* `Papers.arxiv_2502_00680.proposition1b`: Proposition 1(b) for any language in `NP encBits`.
* `Papers.arxiv_2502_00680.proposition1b_of_ntm`: Proposition 1(b) stated directly for any
  polynomial-time nondeterministic multi-tape Turing machine.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity Cslib.Logic.RealArithmetic
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Existential first-order formulas over `ℝ` -/

/-- An existential first-order formula `∃ y ∈ ℝ^numExists, matrix(x, y)` in the theory of `ℝ` as a
real closed field with integer (hence rational) coefficients and `n` free real variables. -/
@[ext]
structure ExistentialRealFormula (n : ℕ) where
  /-- Number of existentially quantified real variables. -/
  numExists : ℕ
  /-- Quantifier-free real-arithmetic formula in `n + numExists` variables. -/
  matrix : Formula (n + numExists)
  deriving DecidableEq, Repr

/-- Semantics of an existential real formula at a free-variable assignment `x : Fin n → ℝ`:
there exists `y : Fin φ.numExists → ℝ` such that `(x, y)` satisfies `φ.matrix`. -/
@[expose] def ExistentialRealFormula.Holds {n : ℕ} (φ : ExistentialRealFormula n)
    (x : Fin n → ℝ) : Prop :=
  ∃ y : Fin φ.numExists → ℝ, Fin.addCases x y ∈ φ.matrix.solutionSet

/-- Canonical binary encoding of an `ExistentialRealFormula n`: pair the unary existential-block
length with the prefix constructor-stream encoding `encFormula`. -/
@[expose] def encExistentialRealFormula (n : ℕ) (φ : ExistentialRealFormula n) : List Bool :=
  encPair encUnary encBits (φ.numExists, encFormula (n + φ.numExists) φ.matrix)

/-- Real vector associated with a bitstring `w` of length `n`, mapping `true ↦ 1` and
`false ↦ 0`. -/
@[expose] def bitVecOfWord {n : ℕ} (w : List Bool) (hw : w.length = n) : Fin n → ℝ :=
  fun i => if w[i.val]'(by omega) then 1 else 0

/-! ### Prefix token streams for `Term` and `Formula` -/

private def termTokens {n : ℕ} (t : Term n) : List TermToken :=
  (encTerm_tokens n t).map TermToken.ofFin

private theorem encList_termTokens {n : ℕ} (t : Term n) :
    encList encTermToken (termTokens t) = encTerm n t :=
  (termTokensDecoder.decode_eq_some_iff (encTerm n t) (termTokens t)).mp
    (termTokensDecoder_decode_encTerm t)

private theorem termTokens_const {n : ℕ} (z : ℤ) :
    termTokens (n := n) (.const z) = [.inl z] := rfl

private theorem termTokens_var {n : ℕ} (i : Fin n) :
    termTokens (n := n) (.var i) = [.inr (.inl i.val)] := rfl

private theorem termTokens_add {n : ℕ} (a b : Term n) :
    termTokens (.add a b) = .inr (.inr (.inl ())) :: (termTokens a ++ termTokens b) := by
  simp only [termTokens, encTerm_tokens, List.map_append, List.map_cons, List.append_nil]; rfl

private theorem termTokens_mul {n : ℕ} (a b : Term n) :
    termTokens (.mul a b) = .inr (.inr (.inr ())) :: (termTokens a ++ termTokens b) := by
  simp only [termTokens, encTerm_tokens, List.map_append, List.map_cons, List.append_nil]; rfl

private def formulaTokens {n : ℕ} (p : Formula n) : List FormulaToken :=
  (encFormula_tokens n p).map FormulaToken.encodeTerms

private theorem encList_formulaTokens {n : ℕ} (p : Formula n) :
    encList encFormulaToken (formulaTokens p) = encFormula n p :=
  (formulaTokensDecoder.decode_eq_some_iff (encFormula n p) (formulaTokens p)).mp
    (formulaTokensDecoder_decode_encFormula p)

private theorem formulaTokens_false {n : ℕ} :
    formulaTokens (n := n) .false = [.inl ()] := rfl

private theorem formulaTokens_eqZero {n : ℕ} (t : Term n) :
    formulaTokens (.eqZero t) = [.inr (.inl (encTerm n t))] := rfl

private theorem formulaTokens_not {n : ℕ} (p : Formula n) :
    formulaTokens (.not p) = .inr (.inr (.inr (.inl ()))) :: formulaTokens p := by
  simp only [formulaTokens, encFormula_tokens, List.map_cons, List.append_nil]; rfl

private theorem formulaTokens_and {n : ℕ} (p q : Formula n) :
    formulaTokens (.and p q) =
      .inr (.inr (.inr (.inr (.inl ())))) :: (formulaTokens p ++ formulaTokens q) := by
  simp only [formulaTokens, encFormula_tokens, List.map_append, List.map_cons, List.append_nil]
  rfl

/-! ### Sum of terms and conjunction of formulas -/

private def termSum {n : ℕ} : List (Term n) → Term n
  | [] => .const 0
  | t :: ts => .add t (termSum ts)

private theorem eval_termSum {n : ℕ} (v : Fin n → ℝ) (ts : List (Term n)) :
    (termSum ts).eval v = (ts.map (Term.eval v)).sum := by
  induction ts with
  | nil => simp [termSum, Term.eval]
  | cons t ts ih => simp [termSum, Term.eval, ih]

private theorem termTokens_termSum {n : ℕ} (ts : List (Term n)) :
    termTokens (termSum ts) =
      (ts.flatMap fun t => .inr (.inr (.inl ())) :: termTokens t) ++ [.inl 0] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [termSum, termTokens_add, List.flatMap_cons, List.cons_append, List.append_assoc, ih]

private def formulaAnd {n : ℕ} : List (Formula n) → Formula n
  | [] => .not .false
  | p :: ps => .and p (formulaAnd ps)

private theorem mem_solutionSet_formulaAnd {n : ℕ} (v : Fin n → ℝ) (ps : List (Formula n)) :
    v ∈ (formulaAnd ps).solutionSet ↔ ∀ p ∈ ps, v ∈ p.solutionSet := by
  induction ps with
  | nil => simp [formulaAnd, Formula.solutionSet]
  | cons p ps ih =>
    simp only [formulaAnd, Formula.solutionSet, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp,
      ih]

private theorem formulaTokens_formulaAnd {n : ℕ} (ps : List (Formula n)) :
    formulaTokens (formulaAnd ps) =
      (ps.flatMap fun p => .inr (.inr (.inr (.inr (.inl ())))) :: formulaTokens p) ++
        [.inr (.inr (.inr (.inl ()))), .inl ()] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [formulaAnd, formulaTokens_and, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

/-! ### Converting `QuadPoly` to an integer-coefficient `Term (n + m)` -/

private def polyCommonDen (p : QuadPoly) : ℕ :=
  p.quad.foldl (fun acc t => acc * t.2.den)
    (p.lin.foldl (fun acc t => acc * t.2.den) p.const.den)

private def polyClearedCoeff (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

private theorem foldl_mul_pos' {α : Type*} (f : α → ℕ) (hf : ∀ a, 0 < f a)
    (l : List α) (init : ℕ) (hinit : 0 < init) :
    0 < l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih => exact ih (init * f a) (Nat.mul_pos hinit (hf a))

private theorem polyCommonDen_pos (p : QuadPoly) : 0 < polyCommonDen p := by
  unfold polyCommonDen
  exact foldl_mul_pos' _ (fun t => t.2.den_pos) p.quad _
    (foldl_mul_pos' _ (fun t => t.2.den_pos) p.lin p.const.den p.const.den_pos)

private theorem dvd_foldl_mul_init' {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ∣ l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => exact dvd_refl init
  | cons a l ih => exact dvd_trans (dvd_mul_right init (f a)) (ih (init * f a))

private theorem dvd_foldl_mul_mem' {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) {x : α}
    (hx : x ∈ l) : f x ∣ l.foldl (fun acc a => acc * f a) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dvd_trans (dvd_mul_left (f x) init) (dvd_foldl_mul_init' f l (init * f x))
    · exact ih (init * f a) hx

private theorem const_den_dvd_polyCommonDen (p : QuadPoly) : p.const.den ∣ polyCommonDen p := by
  unfold polyCommonDen
  exact dvd_trans (dvd_foldl_mul_init' _ p.lin p.const.den) (dvd_foldl_mul_init' _ p.quad _)

private theorem lin_den_dvd_polyCommonDen (p : QuadPoly) {t : ℕ × ℚ} (ht : t ∈ p.lin) :
    t.2.den ∣ polyCommonDen p := by
  unfold polyCommonDen
  exact dvd_trans (dvd_foldl_mul_mem' _ p.lin p.const.den ht) (dvd_foldl_mul_init' _ p.quad _)

private theorem quad_den_dvd_polyCommonDen (p : QuadPoly) {t : (ℕ × ℕ) × ℚ} (ht : t ∈ p.quad) :
    t.2.den ∣ polyCommonDen p := by
  unfold polyCommonDen
  exact dvd_foldl_mul_mem' _ p.quad _ ht

private theorem polyClearedCoeff_cast_real {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((polyClearedCoeff D q : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  unfold polyClearedCoeff
  have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hrat : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
  push_cast
  rw [hrat, ← mul_div_assoc]
  refine (eq_div_iff hqden).mpr ?_
  calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
      = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
    _ = (q.num : ℝ) * (D : ℝ) := by rw [hmul]
    _ = (D : ℝ) * (q.num : ℝ) := by ring

private theorem list_mul_sum_real' (c : ℝ) (l : List ℝ) :
    c * l.sum = (l.map fun x => c * x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

/-- Integer-coefficient real-arithmetic term representing `polyCommonDen p * p(z)` in variables
`n, ..., n + m - 1` of `Fin (n + m)`. -/
private def quadPolyToTerm (n m : ℕ) (p : QuadPoly) : Term (n + m) :=
  let D := polyCommonDen p
  let linTs : List (Term (n + m)) := p.lin.map fun t =>
    if h : t.1 < m then
      .mul (.const (polyClearedCoeff D t.2)) (.var ⟨n + t.1, by omega⟩)
    else .const 0
  let quadTs : List (Term (n + m)) := p.quad.map fun t =>
    if h : t.1.1 < m ∧ t.1.2 < m then
      .mul (.const (polyClearedCoeff D t.2))
        (.mul (.var ⟨n + t.1.1, by omega⟩) (.var ⟨n + t.1.2, by omega⟩))
    else .const 0
  termSum (.const (polyClearedCoeff D p.const) :: (linTs ++ quadTs))

private theorem fin_addCases_right {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) {k : ℕ}
    (hk : k < m) :
    Fin.addCases x z ⟨n + k, by omega⟩ = z ⟨k, hk⟩ := by
  have heq : (⟨n + k, by omega⟩ : Fin (n + m)) = Fin.natAdd n ⟨k, hk⟩ := rfl
  rw [heq, Fin.addCases_right]

private theorem fin_addCases_left {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    Fin.addCases x z ⟨i.val, by omega⟩ = x i := by
  have heq : (⟨i.val, by omega⟩ : Fin (n + m)) = Fin.castAdd m i := rfl
  rw [heq, Fin.addCases_left]

private theorem eval_quadPolyToTerm {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (p : QuadPoly) :
    (quadPolyToTerm n m p).eval (Fin.addCases x z) = (polyCommonDen p : ℝ) * p.eval z := by
  unfold quadPolyToTerm
  rw [show p.eval z = (p.const : ℝ) +
      (p.lin.map fun t => if h : t.1 < m then (t.2 : ℝ) * z ⟨t.1, h⟩ else 0).sum +
      (p.quad.map fun t => if h : t.1.1 < m ∧ t.1.2 < m then
        (t.2 : ℝ) * z ⟨t.1.1, h.1⟩ * z ⟨t.1.2, h.2⟩ else 0).sum from by
      cases p; exact QuadPoly.eval_mk z _ _ _]
  rw [eval_termSum, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, List.map_map]
  simp only [Term.eval, Function.comp_def,
    polyClearedCoeff_cast_real (const_den_dvd_polyCommonDen p)]
  have hlin : (p.lin.map fun t =>
      (if h : t.1 < m then Term.mul (.const (polyClearedCoeff (polyCommonDen p) t.2))
        (.var ⟨n + t.1, by omega⟩) else .const 0).eval (Fin.addCases x z)).sum =
      (polyCommonDen p : ℝ) *
        (p.lin.map fun t => if h : t.1 < m then (t.2 : ℝ) * z ⟨t.1, h⟩ else 0).sum := by
    rw [list_mul_sum_real', List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_def]
    split_ifs with h
    · simp only [Term.eval, fin_addCases_right x z h,
        polyClearedCoeff_cast_real (lin_den_dvd_polyCommonDen p ht)]
      ring
    · simp [Term.eval]
  have hquad : (p.quad.map fun t =>
      (if h : t.1.1 < m ∧ t.1.2 < m then
        Term.mul (.const (polyClearedCoeff (polyCommonDen p) t.2))
          (.mul (.var ⟨n + t.1.1, by omega⟩) (.var ⟨n + t.1.2, by omega⟩))
        else .const 0).eval (Fin.addCases x z)).sum =
      (polyCommonDen p : ℝ) *
        (p.quad.map fun t =>
          if h : t.1.1 < m ∧ t.1.2 < m then
            (t.2 : ℝ) * z ⟨t.1.1, h.1⟩ * z ⟨t.1.2, h.2⟩
          else 0).sum := by
    rw [list_mul_sum_real', List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_def]
    split_ifs with h
    · simp only [Term.eval, fin_addCases_right x z h.1, fin_addCases_right x z h.2,
        polyClearedCoeff_cast_real (quad_den_dvd_polyCommonDen p ht)]
      ring
    · simp [Term.eval]
  rw [hlin, hquad]
  ring

private theorem eval_quadPolyToTerm_eq_zero_iff {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ)
    (p : QuadPoly) :
    (quadPolyToTerm n m p).eval (Fin.addCases x z) = 0 ↔ p.eval z = 0 := by
  rw [eval_quadPolyToTerm]
  have hpos : (polyCommonDen p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (polyCommonDen_pos p))
  exact mul_eq_zero.trans (by simp [hpos])

/-! ### Uniform BSS-to-`ExistentialRealFormula` compilation -/

/-- Uniform compilation of an oracle-free rational BSS machine `M` and polynomial time bound `p`
into an `ExistentialRealFormula n` for inputs of length `n`. Free variables `0, ..., n - 1` carry
the input bits; existential variables `n, ..., n + numVars - 1` encode the BSS computation trace. -/
def bssToExistentialRealFormula (M : RationalBSSMachine) (p : Polynomial ℕ) (n : ℕ) :
    ExistentialRealFormula n :=
  let L := ArithLayout.of M n (p.eval n)
  let m := L.numVars
  let inputEqs : List (Formula (n + m)) :=
    (List.finRange n).map fun i =>
      .eqZero (.add (.var ⟨i.val, by omega⟩)
        (.mul (.const (-1)) (.var ⟨n + L.vTape 0 (i.val + 1), by
          have hW : i.val + 1 < L.W := by rw [L.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
          have hlt := L.vTape_lt (Nat.zero_le L.T) hW
          omega⟩)))
  let coreEqs : List (Formula (n + m)) :=
    (arithmetizeBSSCore M n (p.eval n) []).polys.map fun q => .eqZero (quadPolyToTerm n m q)
  ⟨m, formulaAnd (inputEqs ++ coreEqs)⟩

/-- Semantic correctness of `bssToExistentialRealFormula`: for any oracle-free rational BSS machine
`M`, polynomial time bound `p`, and `n`-bit word `w`, the formula holds at `bitVecOfWord w hw` iff
`M.toReal` accepts `(bitsToReals w, z)` in `p(n)` steps for some real witness `z`. -/
theorem bssToExistentialRealFormula_holds_iff {M : RationalBSSMachine} (hfree : M.IsOracleFree)
    (p : Polynomial ℕ) {n : ℕ} (w : List Bool) (hw : w.length = n) :
    (bssToExistentialRealFormula M p n).Holds (bitVecOfWord w hw) ↔
      ∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z (p.eval n) := by
  have hsched := arithmetizeBSSCore_solvable_iff M n (p.eval n) [] (bitsToReals w)
    (by rw [length_bitsToReals, hw])
  rw [← (exists_congr fun z =>
    acceptsWithSched_iff_acceptsIn_of_isOracleFree (M.isOracleFree_toReal hfree) ∅ []
      (bitsToReals w) z (p.eval n)), ← hsched]
  unfold ExistentialRealFormula.Holds bssToExistentialRealFormula
  dsimp only
  set L := ArithLayout.of M n (p.eval n)
  refine exists_congr fun z => ?_
  rw [mem_solutionSet_formulaAnd]
  constructor
  · intro h
    constructor
    · intro i
      have hW : i.val + 1 < L.W := by rw [L.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
      have hk : L.vTape 0 (i.val + 1) < L.numVars := L.vTape_lt (Nat.zero_le L.T) hW
      have hmem : Formula.eqZero (.add (.var (n := n + L.numVars) ⟨i.val, by omega⟩)
          (.mul (.const (-1)) (.var ⟨n + L.vTape 0 (i.val + 1), by omega⟩))) ∈
          ((List.finRange n).map fun j : Fin n =>
            Formula.eqZero (.add (.var (n := n + L.numVars) ⟨j.val, by omega⟩)
              (.mul (.const (-1)) (.var ⟨n + L.vTape 0 (j.val + 1), by
                have hWj : j.val + 1 < L.W := by
                  rw [L.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
                have hltj := L.vTape_lt (Nat.zero_le L.T) hWj
                omega⟩)))) ++
          ((arithmetizeBSSCore M n (p.eval n) []).polys.map fun q =>
            .eqZero (quadPolyToTerm n L.numVars q)) := by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      have hev := h _ hmem
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, Int.cast_neg, Int.cast_one,
        fin_addCases_left] at hev
      rw [fin_addCases_right (bitVecOfWord w hw) z hk] at hev
      have heq : z ⟨L.vTape 0 (i.val + 1), hk⟩ = bitVecOfWord w hw i := by linarith
      rw [heq]
      simp [bitVecOfWord, bitsToReals_getElem w (by rw [length_bitsToReals, hw]; exact i.isLt)]
    · intro q hq
      have hmem : Formula.eqZero (quadPolyToTerm n L.numVars q) ∈
          ((List.finRange n).map fun j : Fin n =>
            Formula.eqZero (.add (.var (n := n + L.numVars) ⟨j.val, by omega⟩)
              (.mul (.const (-1)) (.var ⟨n + L.vTape 0 (j.val + 1), by
                have hWj : j.val + 1 < L.W := by
                  rw [L.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
                have hltj := L.vTape_lt (Nat.zero_le L.T) hWj
                omega⟩)))) ++
          ((arithmetizeBSSCore M n (p.eval n) []).polys.map fun q =>
            .eqZero (quadPolyToTerm n L.numVars q)) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hev := h _ hmem
      simp only [Formula.solutionSet, Set.mem_ofPred_eq] at hev
      exact (eval_quadPolyToTerm_eq_zero_iff _ z q).mp hev
  · rintro ⟨hin, hcore⟩ φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      have hW : i.val + 1 < L.W := by rw [L.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
      have hk : L.vTape 0 (i.val + 1) < L.numVars := L.vTape_lt (Nat.zero_le L.T) hW
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, Int.cast_neg, Int.cast_one,
        fin_addCases_left]
      rw [fin_addCases_right (bitVecOfWord w hw) z hk, hin i]
      simp only [bitVecOfWord,
        bitsToReals_getElem w (by rw [length_bitsToReals, hw]; exact i.isLt)]
      split_ifs <;> ring
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hφ
      simp only [Formula.solutionSet, Set.mem_ofPred_eq]
      exact (eval_quadPolyToTerm_eq_zero_iff _ z q).mpr (hcore q hq)

/-! ### Polynomial-time computability of `encExistentialRealFormula` -/

private theorem size_foldl_mul_le' {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    (l.foldl (fun acc a => acc * f a) init).size ≤ init.size + (l.map fun a => (f a).size).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (init * f a)
    have h2 := Nat.size_mul_le init (f a)
    omega

private theorem sum_size_le_length_encList' {α : Type*} {enc : α ↪ List Bool}
    (g : α → ℕ) (hg : ∀ a, g a ≤ (enc a).length) (l : List α) :
    (l.map g).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    have := hg a
    omega

private theorem size_take_foldl_mul_le' {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (i : ℕ) :
    ((l.take i).foldl (fun acc a => acc * f a) init).size ≤
      init.size + (l.map fun a => (f a).size).sum := by
  refine (size_foldl_mul_le' f (l.take i) init).trans (Nat.add_le_add_left ?_ _)
  conv_rhs => rw [← List.take_append_drop i l, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

private theorem length_encQuadPoly' (p : QuadPoly) :
    (encQuadPoly p).length =
      2 * (encRat p.const).length + 1 +
        (2 * (encList (encPair encUnary encRat) p.lin).length + 1 +
          (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length) := by
  rw [encQuadPoly_apply, length_encPair, length_encPair]

private theorem pt_qp_tuple :
    ComputableInPolyTime (fun p : QuadPoly => (p.const, (p.lin, p.quad)))
      encQuadPoly
      (encPair encRat (encPair (encList (encPair encUnary encRat))
        (encList (encPair (encPair encUnary encUnary) encRat)))) :=
  ComputableInPolyTime.of_enc_eq .id' fun p => (encQuadPoly_apply p).symm

private theorem pt_qp_const : ComputableInPolyTime QuadPoly.const encQuadPoly encRat :=
  (ComputableInPolyTime.fst _ _).comp pt_qp_tuple

private theorem pt_qp_lin :
    ComputableInPolyTime QuadPoly.lin encQuadPoly (encList (encPair encUnary encRat)) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp pt_qp_tuple)

private theorem pt_qp_quad :
    ComputableInPolyTime QuadPoly.quad encQuadPoly
      (encList (encPair (encPair encUnary encUnary) encRat)) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp pt_qp_tuple)

private theorem pt_qps_tuple :
    ComputableInPolyTime (fun inst : QPSInstance => (inst.numVars, inst.polys))
      encQPS (encPair encUnary (encList encQuadPoly)) :=
  ComputableInPolyTime.of_enc_eq .id' fun inst => (encQPS_apply inst).symm

attribute [local irreducible] encRat encIntBin encNat encUnary

private theorem pt_polyCommonDen : ComputableInPolyTime polyCommonDen encQuadPoly encNat := by
  have hStepLin : ComputableInPolyTime (fun p : ℕ × (ℕ × ℚ) => p.1 * p.2.2.den)
      (encPair encNat (encPair encUnary encRat)) encNat := by fun_prop
  have hd1 : ComputableInPolyTime
      (fun p : QuadPoly => p.lin.foldl (fun acc t => acc * t.2.den) p.const.den)
      encQuadPoly encNat := by
    refine ComputableInPolyTime.foldl'
      (encA := encPair encUnary encRat) (encB := encNat)
      (encL := encList (encPair encUnary encRat))
      pt_qp_lin (rat_den.comp pt_qp_const) hStepLin
      (B := fun p => (encQuadPoly p).length) PolyBounded.self (fun p i _ => ?_)
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine (size_take_foldl_mul_le' (fun t : ℕ × ℚ => t.2.den) p.lin p.const.den i).trans ?_
    have hc : p.const.den.size ≤ (encRat p.const).length := by rw [length_encRat]; omega
    have hlin : (p.lin.map fun t : ℕ × ℚ => t.2.den.size).sum ≤
        (encList (encPair encUnary encRat) p.lin).length :=
      sum_size_le_length_encList' (fun t : ℕ × ℚ => t.2.den.size) (fun t => by
        have := length_le_encPair_right encUnary encRat t; rw [length_encRat] at this; omega) p.lin
    have henc := length_encQuadPoly' p
    omega
  have hStepQuad : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℚ) => p.1 * p.2.2.den)
      (encPair encNat (encPair (encPair encUnary encUnary) encRat)) encNat := by fun_prop
  refine ComputableInPolyTime.foldl'
    (encA := encPair (encPair encUnary encUnary) encRat) (encB := encNat)
    (encL := encList (encPair (encPair encUnary encUnary) encRat))
    pt_qp_quad hd1 hStepQuad
    (B := fun p => (encQuadPoly p).length) PolyBounded.self (fun p i _ => ?_)
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine (size_take_foldl_mul_le' (fun t : (ℕ × ℕ) × ℚ => t.2.den) p.quad _ i).trans ?_
  have h2 := size_foldl_mul_le' (fun t : ℕ × ℚ => t.2.den) p.lin p.const.den
  have hc : p.const.den.size ≤ (encRat p.const).length := by rw [length_encRat]; omega
  have hlin : (p.lin.map fun t : ℕ × ℚ => t.2.den.size).sum ≤
      (encList (encPair encUnary encRat) p.lin).length :=
    sum_size_le_length_encList' (fun t : ℕ × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right encUnary encRat t; rw [length_encRat] at this; omega) p.lin
  have hquad : (p.quad.map fun t : (ℕ × ℕ) × ℚ => t.2.den.size).sum ≤
      (encList (encPair (encPair encUnary encUnary) encRat) p.quad).length :=
    sum_size_le_length_encList' (fun t : (ℕ × ℕ) × ℚ => t.2.den.size) (fun t => by
      have := length_le_encPair_right (encPair encUnary encUnary) encRat t
      rw [length_encRat] at this; omega) p.quad
  have henc := length_encQuadPoly' p
  omega

/-- Direct token stream for `quadPolyToTerm n m p`. -/
private def quadPolyTermTokens (n m : ℕ) (p : QuadPoly) : List TermToken :=
  let D := polyCommonDen p
  let constToks : List TermToken := [.inr (.inr (.inl ())), .inl (polyClearedCoeff D p.const)]
  let linToks : List TermToken := p.lin.flatMap fun t =>
    if t.1 < m then
      [.inr (.inr (.inl ())), .inr (.inr (.inr ())), .inl (polyClearedCoeff D t.2),
        .inr (.inl (n + t.1))]
    else [.inr (.inr (.inl ())), .inl 0]
  let quadToks : List TermToken := p.quad.flatMap fun t =>
    if t.1.1 < m ∧ t.1.2 < m then
      [.inr (.inr (.inl ())), .inr (.inr (.inr ())), .inl (polyClearedCoeff D t.2),
        .inr (.inr (.inr ())), .inr (.inl (n + t.1.1)), .inr (.inl (n + t.1.2))]
    else [.inr (.inr (.inl ())), .inl 0]
  constToks ++ (linToks ++ quadToks) ++ [.inl 0]

private theorem termTokens_quadPolyToTerm (n m : ℕ) (p : QuadPoly) :
    termTokens (quadPolyToTerm n m p) = quadPolyTermTokens n m p := by
  unfold quadPolyToTerm quadPolyTermTokens
  rw [termTokens_termSum, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_map]
  simp only [termTokens_const, List.cons_append, List.nil_append]
  congr 1
  congr 1
  congr 1
  congr 1
  · refine List.flatMap_congr fun t _ => ?_
    split_ifs with h
    · simp only [termTokens_mul, termTokens_const, termTokens_var, List.cons_append,
        List.nil_append]
    · simp only [termTokens_const]
  · refine List.flatMap_congr fun t _ => ?_
    split_ifs with h
    · simp only [termTokens_mul, termTokens_const, termTokens_var, List.cons_append,
        List.nil_append]
    · simp only [termTokens_const]

private theorem pt_polyClearedCoeff {α : Type} {encA : α ↪ List Bool}
    {fD : α → ℕ} {fq : α → ℚ}
    (hD : ComputableInPolyTime fD encA encNat) (hq : ComputableInPolyTime fq encA encRat) :
    ComputableInPolyTime (fun x => polyClearedCoeff (fD x) (fq x)) encA encIntBin :=
  intBin_mul.comp ((rat_num.comp hq).prod
    (intBin_natCast.comp (binary_div' hD (rat_den.comp hq))))

private theorem pt_quadPolyTermTokens :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => quadPolyTermTokens x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encQuadPoly) (encList encTermToken) := by
  let E := encPair (encPair encUnary encUnary) encQuadPoly
  have hn : ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => x.1.1) E encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => x.1.2) E encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => x.2) E encQuadPoly := by fun_prop
  have hD : ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => polyCommonDen x.2) E encNat :=
    pt_polyCommonDen.comp hp
  have hConstCoeff : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × QuadPoly => polyClearedCoeff (polyCommonDen x.2) x.2.const)
      E encIntBin :=
    pt_polyClearedCoeff hD (pt_qp_const.comp hp)
  have hConstToks : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × QuadPoly =>
        ([.inr (.inr (.inl ())), .inl (polyClearedCoeff (polyCommonDen x.2) x.2.const)] :
          List TermToken))
      E (encList encTermToken) := by
    fun_prop
  have hLinBody : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) =>
        (if y.2.1 < y.1.1.2 then
          [.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen y.1.2) y.2.2), .inr (.inl (y.1.1.1 + y.2.1))]
        else [.inr (.inr (.inl ())), .inl 0] : List TermToken))
      (encPair E (encPair encUnary encRat)) (encList encTermToken) := by
    let E1 := encPair E (encPair encUnary encRat)
    have hD' : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) => polyCommonDen y.1.2) E1 encNat :=
      hD.comp (fst _ _)
    have hcc : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) => polyClearedCoeff (polyCommonDen y.1.2) y.2.2)
        E1 encIntBin :=
      pt_polyClearedCoeff hD' (by fun_prop)
    have hidx : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) => y.1.1.1 + y.2.1) E1 encUnary := by fun_prop
    have hThen : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) =>
          ([.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen y.1.2) y.2.2),
            .inr (.inl (y.1.1.1 + y.2.1))] : List TermToken))
        E1 (encList encTermToken) := by fun_prop
    have hcond : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × (ℕ × ℚ) => decide (y.2.1 < y.1.1.2))
        E1 encBool := by fun_prop
    refine (ComputableInPolyTime.ite' hcond hThen
      (.const ([.inr (.inr (.inl ())), .inl 0] : List TermToken))).of_enc_eq fun y => ?_
    by_cases h : y.2.1 < y.1.1.2 <;> simp [h]
  have hLinToks : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × QuadPoly => x.2.lin.flatMap fun t =>
        (if t.1 < x.1.2 then
          [.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen x.2) t.2), .inr (.inl (x.1.1 + t.1))]
        else [.inr (.inr (.inl ())), .inl 0] : List TermToken))
      E (encList encTermToken) :=
    flatMapWithInput (pt_qp_lin.comp hp) hLinBody
  have hQuadBody : ComputableInPolyTime
      (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
        (if y.2.1.1 < y.1.1.2 ∧ y.2.1.2 < y.1.1.2 then
          [.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen y.1.2) y.2.2), .inr (.inr (.inr ())),
            .inr (.inl (y.1.1.1 + y.2.1.1)), .inr (.inl (y.1.1.1 + y.2.1.2))]
        else [.inr (.inr (.inl ())), .inl 0] : List TermToken))
      (encPair E (encPair (encPair encUnary encUnary) encRat)) (encList encTermToken) := by
    let E2 := encPair E (encPair (encPair encUnary encUnary) encRat)
    have hD' : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) => polyCommonDen y.1.2) E2 encNat :=
      hD.comp (fst _ _)
    have hcc : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
          polyClearedCoeff (polyCommonDen y.1.2) y.2.2) E2 encIntBin :=
      pt_polyClearedCoeff hD' (by fun_prop)
    have hi1 : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) => y.1.1.1 + y.2.1.1) E2 encUnary := by
      fun_prop
    have hi2 : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) => y.1.1.1 + y.2.1.2) E2 encUnary := by
      fun_prop
    have hThen : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
          ([.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen y.1.2) y.2.2), .inr (.inr (.inr ())),
            .inr (.inl (y.1.1.1 + y.2.1.1)), .inr (.inl (y.1.1.1 + y.2.1.2))] : List TermToken))
        E2 (encList encTermToken) := by fun_prop
    have hcond : ComputableInPolyTime
        (fun y : ((ℕ × ℕ) × QuadPoly) × ((ℕ × ℕ) × ℚ) =>
          decide (y.2.1.1 < y.1.1.2) && decide (y.2.1.2 < y.1.1.2))
        E2 encBool := by fun_prop
    refine (ComputableInPolyTime.ite' hcond hThen
      (.const ([.inr (.inr (.inl ())), .inl 0] : List TermToken))).of_enc_eq fun y => ?_
    by_cases h : y.2.1.1 < y.1.1.2 ∧ y.2.1.2 < y.1.1.2 <;> simp [h]
  have hQuadToks : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × QuadPoly => x.2.quad.flatMap fun t =>
        (if t.1.1 < x.1.2 ∧ t.1.2 < x.1.2 then
          [.inr (.inr (.inl ())), .inr (.inr (.inr ())),
            .inl (polyClearedCoeff (polyCommonDen x.2) t.2), .inr (.inr (.inr ())),
            .inr (.inl (x.1.1 + t.1.1)), .inr (.inl (x.1.1 + t.1.2))]
        else [.inr (.inr (.inl ())), .inl 0] : List TermToken))
      E (encList encTermToken) :=
    flatMapWithInput (pt_qp_quad.comp hp) hQuadBody
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hConstToks
      (ComputableInPolyTime.listAppend' hLinToks hQuadToks))
    (.const [.inl 0])).of_enc_eq fun _ => rfl

private theorem pt_arithRep (M : RationalBSSMachine) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun n : ℕ => arithmetizeBSS M (List.replicate n true) (p.eval n) [])
      encUnary encQPS := by
  have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_enc_eq .id' fun n => (encUnary_apply n).symm
  have hcomp := (computableInPolyTime_arithmetizeBSS_sched M p).comp
    (hrep.prod (.const ([] : List StepQuerySpec)))
  refine hcomp.of_enc_eq fun n => congrArg encQPS ?_
  simp only [Function.comp_apply, List.length_replicate]

private theorem take_arithmetizeBSS_polys (M : RationalBSSMachine) (n T : ℕ) :
    ((arithmetizeBSS M (List.replicate n true) T []).polys.take
      ((arithmetizeBSS M (List.replicate n true) T []).polys.length - n)) =
      (arithmetizeBSSCore M n T []).polys := by
  have hlen : (List.replicate n true).length = n := List.length_replicate
  generalize List.replicate n true = w at hlen ⊢
  subst hlen
  change (((arithmetizeBSSCore M w.length T []).polys ++ _).take
    (((arithmetizeBSSCore M w.length T []).polys ++ _).length - w.length)) = _
  simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel,
    List.take_left]

private theorem pt_takeLenSub {f g : ℕ → List QuadPoly}
    (hf : ComputableInPolyTime f encUnary (encList encQuadPoly))
    (heq : ∀ n, (f n).take ((f n).length - n) = g n) :
    ComputableInPolyTime g encUnary (encList encQuadPoly) :=
  (listTakeWithInput hf
    (unary_sub' ((ComputableInPolyTime.length_list encQuadPoly).comp hf) .id')).of_enc_eq
      fun n => congrArg (encList encQuadPoly) (heq n).symm

private theorem pt_corePolys (M : RationalBSSMachine) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun n : ℕ => (arithmetizeBSSCore M n (p.eval n) []).polys)
      encUnary (encList encQuadPoly) :=
  pt_takeLenSub
    ((ComputableInPolyTime.snd encUnary (encList encQuadPoly)).comp
      (pt_qps_tuple.comp (pt_arithRep M p)))
    fun n => take_arithmetizeBSS_polys M n (p.eval n)

private theorem pt_wrapEqZeroFormula {α : Type} {encA : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encA encBits) :
    ComputableInPolyTime
      (fun x => ([.inr (.inr (.inr (.inr (.inl ())))), .inr (.inl (f x))] : List FormulaToken))
      encA (encList encFormulaToken) :=
  ComputableInPolyTime.cons'
    (.const (.inr (.inr (.inr (.inr (.inl ())))) : FormulaToken))
    (ComputableInPolyTime.cons'
      ((ComputableInPolyTime.sumInr encUnit _).comp
        ((ComputableInPolyTime.sumInl encBits _).comp hf))
      (.const ([] : List FormulaToken)))

private theorem pt_inToks (M : RationalBSSMachine) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun n : ℕ => (List.range n).flatMap fun i =>
        ([.inr (.inr (.inr (.inr (.inl ())))),
          .inr (.inl (encList encTermToken
            [.inr (.inr (.inl ())), .inr (.inl i), .inr (.inr (.inr ())), .inl (-1),
             .inr (.inl (n + ((ArithLayout.of M n (p.eval n)).offTape + (i + 1))))]))] :
          List FormulaToken))
      encUnary (encList encFormulaToken) := by
  have hOffTape : ComputableInPolyTime
      (fun n : ℕ => (ArithLayout.of M n (p.eval n)).offTape) encUnary encUnary := by
    have hT : ComputableInPolyTime (fun n : ℕ => p.eval n) encUnary encUnary :=
      unary_eval p
    simp only [ArithLayout.offTape_eq, ArithLayout.of_C, ArithLayout.of_R, ArithLayout.of_T]
    fun_prop
  have hBody : ComputableInPolyTime
      (fun y : ℕ × ℕ =>
        ([.inr (.inr (.inr (.inr (.inl ())))),
          .inr (.inl (encList encTermToken
            [.inr (.inr (.inl ())), .inr (.inl y.2), .inr (.inr (.inr ())), .inl (-1),
             .inr (.inl (y.1 + ((ArithLayout.of M y.1 (p.eval y.1)).offTape + (y.2 + 1))))]))] :
          List FormulaToken))
      (encPair encUnary encUnary) (encList encFormulaToken) := by
    have hOff' : ComputableInPolyTime
        (fun y : ℕ × ℕ => (ArithLayout.of M y.1 (p.eval y.1)).offTape)
        (encPair encUnary encUnary) encUnary := hOffTape.comp (fst _ _)
    have hTermList : ComputableInPolyTime
        (fun y : ℕ × ℕ =>
          ([.inr (.inr (.inl ())), .inr (.inl y.2), .inr (.inr (.inr ())), .inl (-1),
            .inr (.inl (y.1 + ((ArithLayout.of M y.1 (p.eval y.1)).offTape + (y.2 + 1))))] :
            List TermToken))
        (encPair encUnary encUnary) (encList encTermToken) := by fun_prop
    exact pt_wrapEqZeroFormula (encoding_comp hTermList)
  exact flatMapWithInput (unary_range' .id') hBody

private theorem pt_numVars (M : RationalBSSMachine) (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun n : ℕ => (ArithLayout.of M n (p.eval n)).numVars) encUnary encUnary := by
  have h1 := (ComputableInPolyTime.fst encUnary (encList encQuadPoly)).comp
    (pt_qps_tuple.comp (pt_arithRep M p))
  refine h1.of_enc_eq fun n => congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  have hlen : (List.replicate n true).length = n := List.length_replicate
  generalize List.replicate n true = w at hlen ⊢
  subst hlen
  rfl

private theorem pt_mapQuadPolysToFormulaTokens {fNV : ℕ → ℕ} {fPolys : ℕ → List QuadPoly}
    {g : ℕ → ℕ → QuadPoly → List TermToken}
    (hg : ComputableInPolyTime (fun x : (ℕ × ℕ) × QuadPoly => g x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) encQuadPoly) (encList encTermToken))
    (hNV : ComputableInPolyTime fNV encUnary encUnary)
    (hPolys : ComputableInPolyTime fPolys encUnary (encList encQuadPoly)) :
    ComputableInPolyTime
      (fun n : ℕ => (fPolys n).flatMap fun q =>
        ([.inr (.inr (.inr (.inr (.inl ())))),
          .inr (.inl (encList encTermToken (g n (fNV n) q)))] :
          List FormulaToken))
      encUnary (encList encFormulaToken) := by
  have h1 : ComputableInPolyTime (fun y : ℕ × QuadPoly => ((y.1, fNV y.1), y.2))
      (encPair encUnary encQuadPoly) (encPair (encPair encUnary encUnary) encQuadPoly) :=
    ((fst encUnary encQuadPoly).prod (hNV.comp (fst encUnary encQuadPoly))).prod
      (snd encUnary encQuadPoly)
  have h2 : ComputableInPolyTime (fun y : ℕ × QuadPoly => g y.1 (fNV y.1) y.2)
      (encPair encUnary encQuadPoly) (encList encTermToken) := hg.comp h1
  have hBody : ComputableInPolyTime
      (fun y : ℕ × QuadPoly =>
        ([.inr (.inr (.inr (.inr (.inl ())))),
          .inr (.inl (encList encTermToken (g y.1 (fNV y.1) y.2)))] :
          List FormulaToken))
      (encPair encUnary encQuadPoly) (encList encFormulaToken) :=
    pt_wrapEqZeroFormula (encoding_comp h2)
  exact flatMapWithInput hPolys hBody

/-- **Polynomial-time computability of `bssToExistentialRealFormula`**: for any fixed rational BSS
machine `M` and polynomial time bound `p`, the map `n ↦ encExistentialRealFormula n (φ n)` is
computable in polynomial time in unary `n`. -/
theorem computableInPolyTime_bssToExistentialRealFormula (M : RationalBSSMachine)
    (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun n => encExistentialRealFormula n (bssToExistentialRealFormula M p n))
      encUnary encBits := by
  have hNumVars := pt_numVars M p
  have hInToks := pt_inToks M p
  have hCoreToks :=
    pt_mapQuadPolysToFormulaTokens pt_quadPolyTermTokens hNumVars (pt_corePolys M p)
  have hAllToks : ComputableInPolyTime
      (fun n : ℕ =>
        ((List.range n).flatMap fun i =>
          ([.inr (.inr (.inr (.inr (.inl ())))),
            .inr (.inl (encList encTermToken
              [.inr (.inr (.inl ())), .inr (.inl i), .inr (.inr (.inr ())), .inl (-1),
               .inr (.inl (n + ((ArithLayout.of M n (p.eval n)).offTape + (i + 1))))]))] :
            List FormulaToken)) ++
        ((arithmetizeBSSCore M n (p.eval n) []).polys.flatMap fun q =>
          ([.inr (.inr (.inr (.inr (.inl ())))),
            .inr (.inl (encList encTermToken
              (quadPolyTermTokens n (ArithLayout.of M n (p.eval n)).numVars q)))] :
            List FormulaToken)) ++
        [.inr (.inr (.inr (.inl ()))), .inl ()])
      encUnary (encList encFormulaToken) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hInToks hCoreToks)
      (.const ([.inr (.inr (.inr (.inl ()))), .inl ()] : List FormulaToken))
  have hPair : ComputableInPolyTime
      (fun n : ℕ => ((ArithLayout.of M n (p.eval n)).numVars,
        encList encFormulaToken
          (((List.range n).flatMap fun i =>
            ([.inr (.inr (.inr (.inr (.inl ())))),
              .inr (.inl (encList encTermToken
                [.inr (.inr (.inl ())), .inr (.inl i), .inr (.inr (.inr ())), .inl (-1),
                 .inr (.inl (n + ((ArithLayout.of M n (p.eval n)).offTape + (i + 1))))]))] :
              List FormulaToken)) ++
          ((arithmetizeBSSCore M n (p.eval n) []).polys.flatMap fun q =>
            ([.inr (.inr (.inr (.inr (.inl ())))),
              .inr (.inl (encList encTermToken
                (quadPolyTermTokens n (ArithLayout.of M n (p.eval n)).numVars q)))] :
              List FormulaToken)) ++
          [.inr (.inr (.inr (.inl ()))), .inl ()])))
      encUnary (encPair encUnary encBits) :=
    hNumVars.prod (encoding_comp hAllToks)
  refine (encoding_comp hPair).of_enc_eq fun n => ?_
  rw [encBits_apply]
  unfold encExistentialRealFormula bssToExistentialRealFormula
  dsimp only
  refine congrArg (encPair encUnary encBits)
    (congrArg (fun b => ((ArithLayout.of M n (p.eval n)).numVars, b)) ?_)
  rw [← encList_formulaTokens, formulaTokens_formulaAnd, List.flatMap_append, List.flatMap_map,
    List.flatMap_map]
  congr 1
  congr 1
  congr 1
  · have hfin : (List.finRange n).flatMap (fun i : Fin n =>
        (.inr (.inr (.inr (.inr (.inl ())))) : FormulaToken) ::
          formulaTokens (Formula.eqZero
            (.add (.var (n := n + (ArithLayout.of M n (p.eval n)).numVars) ⟨i.val, by omega⟩)
              (.mul (.const (-1))
                (.var ⟨n + (ArithLayout.of M n (p.eval n)).vTape 0 (i.val + 1), by
                  have hW : i.val + 1 < (ArithLayout.of M n (p.eval n)).W := by
                    rw [ArithLayout.lt_W_iff]; left; rw [ArithLayout.of_n]; omega
                  have hlt := (ArithLayout.of M n (p.eval n)).vTape_lt (Nat.zero_le _) hW
                  omega⟩))))) =
        (List.range n).flatMap fun i =>
          [.inr (.inr (.inr (.inr (.inl ())))),
            .inr (.inl (encList encTermToken
              [.inr (.inr (.inl ())), .inr (.inl i), .inr (.inr (.inr ())), .inl (-1),
               .inr (.inl (n + ((ArithLayout.of M n (p.eval n)).offTape + (i + 1))))]))] := by
      have hmap : (List.finRange n).map Fin.val = List.range n :=
        List.ext_getElem (by simp) fun j hj1 hj2 => by simp
      rw [← hmap, List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      simp only [formulaTokens_eqZero, ← encList_termTokens, termTokens_add, termTokens_mul,
        termTokens_var, termTokens_const, List.cons_append, List.nil_append,
        ArithLayout.vTape_zero]
    exact hfin
  · refine List.flatMap_congr fun q _ => ?_
    simp only [formulaTokens_eqZero, ← encList_termTokens, termTokens_quadPolyToTerm]

/-! ### Proposition 1(a) and Proposition 1(b) -/

/-- **Proposition 1(a)** (`arXiv:2502.00680`, Section 4): for every `n ∈ ℕ`, there exists an
effectively (polynomial-time) computable existential first-order formula `φ n` in the theory of
`ℝ` as a real closed field with rational (in fact integer) coefficients such that for every
`w ∈ {0, 1}^n`, `φ n` holds at `w` iff `w ∈ QPS0`. -/
theorem proposition1a :
    ∃ φ : ∀ n : ℕ, ExistentialRealFormula n,
      ComputableInPolyTime (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      IsComputable (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      ∀ (n : ℕ) (w : List Bool) (hw : w.length = n),
        (φ n).Holds (bitVecOfWord w hw) ↔ w ∈ QPS0 := by
  have hBP : QPS0 ∈ BP_NPR0 := BP_NPR0_eq_ExistsR.symm ▸ QPS0_mem_ExistsR
  obtain ⟨M, hfree, p, hM⟩ := hBP
  refine ⟨bssToExistentialRealFormula M p,
    computableInPolyTime_bssToExistentialRealFormula M p,
    (computableInPolyTime_bssToExistentialRealFormula M p).isComputable,
    fun n w hw => ?_⟩
  rw [bssToExistentialRealFormula_holds_iff hfree p w hw, ← hw, ← hM w]

/-- **Proposition 1(b)** (`arXiv:2502.00680`, Section 4, language form): for every language
`L ∈ NP encBits`, there exists a family of existential first-order formulas `φ n` over `ℝ` with
rational (in fact integer) coefficients, computable in polynomial time (hence Turing-computable)
in unary `n`, such that for every `w ∈ {0, 1}^n`, `φ n` holds at `w` iff `w ∈ L`. -/
theorem proposition1b {L : Set (List Bool)} (hL : L ∈ NP encBits) :
    ∃ φ : ∀ n : ℕ, ExistentialRealFormula n,
      ComputableInPolyTime (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      IsComputable (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      ∀ (n : ℕ) (w : List Bool) (hw : w.length = n),
        (φ n).Holds (bitVecOfWord w hw) ↔ w ∈ L := by
  have hBP : L ∈ BP_NPR0 := BP_NPR0_eq_ExistsR.symm ▸ NP_subset_ExistsR hL
  obtain ⟨M, hfree, p, hM⟩ := hBP
  refine ⟨bssToExistentialRealFormula M p,
    computableInPolyTime_bssToExistentialRealFormula M p,
    (computableInPolyTime_bssToExistentialRealFormula M p).isComputable,
    fun n w hw => ?_⟩
  rw [bssToExistentialRealFormula_holds_iff hfree p w hw, ← hw, ← hM w]

/-- **Proposition 1(b)** (`arXiv:2502.00680`, Section 4, NTM form): for every nondeterministic
multi-tape Turing machine `ntm` with finitely many states and polynomial time bound
`c * (|w| + 1)^d` deciding a language `L`, there exists an effectively (polynomial-time) computable
family of existential real formulas `φ n` with rational (integer) coefficients characterizing
accepting computations of `ntm` on `w ∈ {0, 1}^n`. -/
theorem proposition1b_of_ntm {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k Bool State) {L : Set (List Bool)} {c d : ℕ}
    (hdec : ntm.DecidesInTime encBits L fun w => c * (w.length + 1) ^ d) :
    ∃ φ : ∀ n : ℕ, ExistentialRealFormula n,
      ComputableInPolyTime (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      IsComputable (fun n => encExistentialRealFormula n (φ n)) encUnary encBits ∧
      ∀ (n : ℕ) (w : List Bool) (hw : w.length = n),
        (φ n).Holds (bitVecOfWord w hw) ↔ ntm.Accepts w := by
  have hL : L ∈ NP encBits :=
    mem_NP_of_decidableInPolyTime ⟨fun w => c * (w.length + 1) ^ d,
      PolyBounded.of_forall_le c d fun _ => le_rfl, k, State, inferInstance, ntm, hdec⟩
  obtain ⟨φ, hpt, hcomp, hiff⟩ := proposition1b hL
  exact ⟨φ, hpt, hcomp, fun n w hw => (hiff n w hw).trans (hdec w).2⟩

end Papers.arxiv_2502_00680
