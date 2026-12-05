module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Counting
public import Papers.arxiv_2502_02442.Defs
public import Papers.arxiv_2502_02442.VNPFormulaComb
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel

/-!
# Observation 12: 3-SAT Indicator Formula and Polynomial-Time Encoding

Formalizes Observation 12 (`boolean_sum.tex:1047-1056`): for every `n`, a polynomial-size
arithmetic formula `f_n(y, x)` evaluates to `0`/`1` indicating whether assignment `x` satisfies the
width-`≤ 3` CNF formula encoded by the clause-indicator bit-vector `y`, so its Boolean sum over `x`
evaluates to `SharpThreeSAT φ`, and both the bit-vector encoding and the RPN description of `f_n`
are computable in polynomial time.

## Main definitions

* `Papers.arxiv_2502_02442.threeSATClauseCount`: the number `1 + (2 * n) ^ 3` of clause slots.
* `Papers.arxiv_2502_02442.threeSATIndicatorFormula`: the Observation 12 arithmetic formula.
* `Papers.arxiv_2502_02442.encodeThreeCNFBits`: polynomial-time binary clause-indicator encoding.
* `Papers.arxiv_2502_02442.ArithFormulaCode`, `Papers.arxiv_2502_02442.formulaToRPN`:
  post-order (RPN) encoding of rational arithmetic formulas.

## Main results

* `Papers.arxiv_2502_02442.size_threeSATIndicatorFormula`: polynomial size bound for `f_n`.
* `Papers.arxiv_2502_02442.eval_booleanSum_threeSATIndicatorFormula`: Observation 12 evaluation
  identity `∑_x f_n(y(φ), x) = SharpThreeSAT φ`.
* `Papers.arxiv_2502_02442.computableInPolyTime_encodeThreeCNFBits`: polynomial-time encoding.
* `Papers.arxiv_2502_02442.computableInPolyTime_threeSATIndicatorFormula_toRPN`: polynomial-time
  RPN generation of `threeSATIndicatorFormula ℚ n`.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Complexity Cslib.Logic.PL
open MvPolynomial Turing.MultiTapeTM

/-! ### Explicit gate helpers (transparent for RPN reduction) -/

private def gConst {K : Type*} {N : ℕ} (c : K) : Formula (arithSignature K) N :=
  .gate (.const c) Fin.elim0

private def gAdd {K : Type*} {N : ℕ} (F G : Formula (arithSignature K) N) :
    Formula (arithSignature K) N :=
  .gate .add ![F, G]

private def gMul {K : Type*} {N : ℕ} (F G : Formula (arithSignature K) N) :
    Formula (arithSignature K) N :=
  .gate .mul ![F, G]

private theorem size_gConst {K : Type*} {N : ℕ} (c : K) :
    (gConst (N := N) c).size = 1 := by
  simp [gConst]

private theorem size_gAdd {K : Type*} {N : ℕ} (F G : Formula (arithSignature K) N) :
    (gAdd F G).size = F.size + G.size + 1 := by
  simp [gAdd, Fin.sum_univ_two]

private theorem size_gMul {K : Type*} {N : ℕ} (F G : Formula (arithSignature K) N) :
    (gMul F G).size = F.size + G.size + 1 := by
  simp [gMul, Fin.sum_univ_two]

private theorem fPoly_gConst {K : Type*} [CommRing K] {N : ℕ} (c : K) :
    fPoly (gConst (N := N) c) = C c := by
  rw [fPoly_eq, gConst, Formula.eval_gate]; rfl

private theorem fPoly_gAdd {K : Type*} [CommRing K] {N : ℕ}
    (F G : Formula (arithSignature K) N) :
    fPoly (gAdd F G) = fPoly F + fPoly G := by
  rw [fPoly_eq, gAdd, Formula.eval_gate, arithInterpretationWith_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, fPoly_eq]

private theorem fPoly_gMul {K : Type*} [CommRing K] {N : ℕ}
    (F G : Formula (arithSignature K) N) :
    fPoly (gMul F G) = fPoly F * fPoly G := by
  rw [fPoly_eq, gMul, Formula.eval_gate, arithInterpretationWith_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, fPoly_eq]

/-! ### Observation 12: 3-SAT indicator formula and binary encoding -/

section Observation12

/-- Number of clause-indicator variables `m_n = 1 + (2n)^3` for width-`≤ 3` CNFs on `n` variables:
slot `0` marks the empty clause and slots `1 .. (2n)^3` mark ordered triples of literals. -/
@[expose] def threeSATClauseCount (n : ℕ) : ℕ := 1 + (2 * n) ^ 3

/-- Encode a literal `(v, b)` as a natural number `2 * v + (if b then 1 else 0)`. -/
@[expose] def litCode (l : Literal ℕ) : ℕ := 2 * l.1 + if l.2 then 1 else 0

/-- Pack a triple `(a, b, c)` of literal codes `< m` into `Fin (m ^ 3)`. -/
@[expose] def tripleCode (m a b c : ℕ) : ℕ := (a * m + b) * m + c

/-- Clause slot index in `threeSATClauseCount n` for a clause `c`: `0` for the empty clause,
otherwise `1 + tripleCode (2*n)` on the clause padded to 3 literals by repeating its first
literal. -/
@[expose] def clauseSlot (n : ℕ) (c : Clause ℕ) : ℕ :=
  if c.isEmpty then 0
  else
    let l0 := c.getD 0 (0, false)
    let l1 := c.getD 1 l0
    let l2 := c.getD 2 l0
    1 + tripleCode (2 * n) (litCode l0) (litCode l1) (litCode l2)

/-- Binary clause-indicator encoding of `φ` of length `threeSATClauseCount φ.numVars`: invalid
(width `> 3`) formulas set slot `0` (forcing the indicator formula to `0`), while valid width-`≤ 3`
formulas densely relabel variables to `0 .. φ.numVars - 1` and set each occurring clause slot. -/
def encodeThreeCNFBits (φ : CNF ℕ) : List Bool :=
  let n := φ.numVars
  let m := threeSATClauseCount n
  if φ.all (fun c => decide (c.length ≤ 3)) then
    let codes := φ.denseRelabel.map (clauseSlot n)
    (List.range m).map (fun idx => codes.any (fun k => k == idx))
  else
    (List.range m).map (fun idx => idx == 0)

/-- Arithmetic formula evaluating to `1` iff literal code `u < 2 * n` is falsified by `x`. -/
def litFalseFormula (K : Type*) [One K] [Neg K] (n u : ℕ) :
    Formula (arithSignature K) (threeSATClauseCount n + n) :=
  let v : Fin (threeSATClauseCount n + n) :=
    if h : u / 2 < n then ⟨threeSATClauseCount n + u / 2, by omega⟩
    else ⟨0, by simp [threeSATClauseCount]⟩
  if u % 2 == 1 then gAdd (gConst 1) (gMul (gConst (-1)) (.input v))
  else .input v

/-- Single clause-check factor `1 - y_{1 + idx} * litFalse(a) * litFalse(b) * litFalse(c)`. -/
def clauseFactorFormula (K : Type*) [One K] [Neg K] (n idx : ℕ) :
    Formula (arithSignature K) (threeSATClauseCount n + n) :=
  let m := 2 * n
  let a := idx / (m * m)
  let b := (idx / m) % m
  let c := idx % m
  let yv : Fin (threeSATClauseCount n + n) :=
    if h : 1 + idx < threeSATClauseCount n then ⟨1 + idx, by omega⟩
    else ⟨0, by simp [threeSATClauseCount]⟩
  gAdd (gConst 1)
    (gMul (gConst (-1))
      (gMul (.input yv)
        (gMul (litFalseFormula K n a)
          (gMul (litFalseFormula K n b) (litFalseFormula K n c)))))

/-- Left-associated product of a list of formulas starting from an accumulator. -/
private def foldMulFormula {K : Type*} {N : ℕ} (init : Formula (arithSignature K) N)
    (fs : List (Formula (arithSignature K) N)) : Formula (arithSignature K) N :=
  fs.foldl gMul init

/-- The Observation 12 arithmetic formula `f_n(y, x)` (`boolean_sum.tex:1051-1052`) on
`threeSATClauseCount n + n` variables. -/
def threeSATIndicatorFormula (K : Type*) [One K] [Neg K] (n : ℕ) :
    Formula (arithSignature K) (threeSATClauseCount n + n) :=
  foldMulFormula
    (gAdd (gConst 1) (gMul (gConst (-1)) (.input ⟨0, by simp [threeSATClauseCount]⟩)))
    ((List.range ((2 * n) ^ 3)).map (clauseFactorFormula K n))

private theorem size_litFalseFormula {K : Type*} [One K] [Neg K] (n u : ℕ) :
    (litFalseFormula K n u).size ≤ 4 := by
  unfold litFalseFormula
  split_ifs <;> simp [size_gAdd, size_gMul, size_gConst, Formula.size]

private theorem size_clauseFactorFormula {K : Type*} [One K] [Neg K] (n idx : ℕ) :
    (clauseFactorFormula K n idx).size ≤ 20 := by
  unfold clauseFactorFormula
  simp only [size_gAdd, size_gMul, size_gConst, Formula.size]
  have h1 := size_litFalseFormula (K := K) n (idx / (2 * n * (2 * n)))
  have h2 := size_litFalseFormula (K := K) n (idx / (2 * n) % (2 * n))
  have h3 := size_litFalseFormula (K := K) n (idx % (2 * n))
  omega

private theorem size_foldMulFormula {K : Type*} {N : ℕ}
    (init : Formula (arithSignature K) N) (fs : List (Formula (arithSignature K) N))
    {B : ℕ} (hB : ∀ F ∈ fs, F.size ≤ B) :
    (foldMulFormula init fs).size ≤ init.size + fs.length * (B + 1) := by
  induction fs generalizing init with
  | nil => simp [foldMulFormula]
  | cons F fs ih =>
    simp only [foldMulFormula, List.foldl_cons] at ih ⊢
    have hF : F.size ≤ B := hB F (List.mem_cons_self ..)
    have hrest : ∀ G ∈ fs, G.size ≤ B := fun G hG => hB G (List.mem_cons_of_mem F hG)
    have hstep := ih (gMul init F) hrest
    rw [size_gMul] at hstep
    simp only [List.length_cons]
    nlinarith

/-- Size bound for `threeSATIndicatorFormula` (`boolean_sum.tex:1052`): at most
`21 * (2 * n) ^ 3 + 4`. -/
theorem size_threeSATIndicatorFormula (K : Type*) [One K] [Neg K] (n : ℕ) :
    (threeSATIndicatorFormula K n).size ≤ 21 * (2 * n) ^ 3 + 4 := by
  unfold threeSATIndicatorFormula
  have hbase : (gAdd (gConst (K := K) (N := threeSATClauseCount n + n) 1)
      (gMul (gConst (-1)) (.input ⟨0, by simp [threeSATClauseCount]⟩))).size = 4 := by
    simp [size_gAdd, size_gMul, size_gConst, Formula.size]
  have hfold := size_foldMulFormula
    (gAdd (gConst (K := K) (N := threeSATClauseCount n + n) 1)
      (gMul (gConst (-1)) (.input ⟨0, by simp [threeSATClauseCount]⟩)))
    ((List.range ((2 * n) ^ 3)).map (clauseFactorFormula K n))
    (B := 20)
    (fun F hF => by
      obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hF
      exact size_clauseFactorFormula n idx)
  rw [hbase, List.length_map, List.length_range] at hfold
  omega

private theorem fPoly_foldMulFormula {K : Type*} [CommRing K] {N : ℕ}
    (init : Formula (arithSignature K) N) (fs : List (Formula (arithSignature K) N)) :
    fPoly (foldMulFormula init fs) = fPoly init * (fs.map fPoly).prod := by
  induction fs generalizing init with
  | nil => simp [foldMulFormula]
  | cons F fs ih =>
    unfold foldMulFormula at ih ⊢
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih (gMul init F), fPoly_gMul, mul_assoc]

private theorem eval_litFalseFormula {K : Type*} [CommRing K] (n : ℕ)
    (y : Fin (threeSATClauseCount n) → K) (σ : Fin n → Bool) (l : Literal ℕ)
    (hl : l.1 < n) :
    MvPolynomial.eval
      (Fin.append y (fun i : Fin n => if σ i then (1 : K) else 0))
      (fPoly (litFalseFormula K n (litCode l))) =
    if Literal.eval (fun v => if h : v < n then σ ⟨v, h⟩ else false) l then 0 else 1 := by
  rcases l with ⟨v, b⟩
  simp only at hl
  have hdiv : litCode (v, b) / 2 = v := by
    cases b
    · simp [litCode]
    · simp [litCode]; omega
  have hmod : (litCode (v, b) % 2 == 1) = b := by
    cases b <;> simp [litCode]
  unfold litFalseFormula
  simp only [hdiv, hl, ↓reduceDIte, hmod]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, fPoly_input, eval_X,
      Literal.eval_mk, hl, ↓reduceDIte, beq_false]
    have happ : Fin.append y (fun i : Fin n => if σ i then (1 : K) else 0)
        ⟨threeSATClauseCount n + v, by omega⟩ =
        if σ ⟨v, hl⟩ then (1 : K) else 0 := by
      simpa using Fin.append_right y (fun i : Fin n => if σ i then (1 : K) else 0) ⟨v, hl⟩
    rw [happ]
    cases σ ⟨v, hl⟩ <;> simp
  · simp only [↓reduceIte, fPoly_gAdd, fPoly_gMul, fPoly_gConst, fPoly_input,
      map_add, map_mul, eval_C, eval_X, Literal.eval_mk, hl, ↓reduceDIte, beq_true]
    have happ : Fin.append y (fun i : Fin n => if σ i then (1 : K) else 0)
        ⟨threeSATClauseCount n + v, by omega⟩ =
        if σ ⟨v, hl⟩ then (1 : K) else 0 := by
      simpa using Fin.append_right y (fun i : Fin n => if σ i then (1 : K) else 0) ⟨v, hl⟩
    rw [happ]
    cases σ ⟨v, hl⟩ <;> simp

private theorem tripleCode_lt {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    tripleCode m a b c < m ^ 3 := by
  unfold tripleCode
  have h1 : a * m + b < m * m := by nlinarith
  have h2 : (a * m + b) * m + c < (m * m) * m := by nlinarith
  simpa [pow_succ, mul_assoc] using h2

private theorem tripleCode_decode {m a b c : ℕ} (_ha : a < m) (hb : b < m) (hc : c < m) :
    tripleCode m a b c / (m * m) = a ∧
    (tripleCode m a b c / m) % m = b ∧
    tripleCode m a b c % m = c := by
  have hm : 0 < m := by omega
  unfold tripleCode
  have hmod : ((a * m + b) * m + c) % m = c := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  have hdiv : ((a * m + b) * m + c) / m = a * m + b := by
    rw [Nat.mul_comm (a * m + b) m, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, add_zero]
  have hdivmod : (((a * m + b) * m + c) / m) % m = b := by
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdiv2 : ((a * m + b) * m + c) / (m * m) = a := by
    rw [← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm a m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt hb, add_zero]
  exact ⟨hdiv2, hdivmod, hmod⟩

private theorem eval_clauseFactor_eq_zero_or_one {K : Type*} [CommRing K] [DecidableEq K]
    (n idx : ℕ) (hidx : idx < (2 * n) ^ 3) (y : Fin (threeSATClauseCount n) → K)
    (hy : y ⟨1 + idx, by unfold threeSATClauseCount; omega⟩ = 0 ∨
      y ⟨1 + idx, by unfold threeSATClauseCount; omega⟩ = 1)
    (σ : Fin n → Bool) :
    let x := Fin.append y (fun i : Fin n => if σ i then (1 : K) else 0)
    let m := 2 * n
    let σ' : ℕ → Bool := fun v => if h : v < n then σ ⟨v, h⟩ else false
    let decodeLit : ℕ → Literal ℕ := fun u => (u / 2, u % 2 == 1)
    let c : Clause ℕ := [decodeLit (idx / (m * m)), decodeLit ((idx / m) % m), decodeLit (idx % m)]
    MvPolynomial.eval x (fPoly (clauseFactorFormula K n idx)) =
      if y ⟨1 + idx, by unfold threeSATClauseCount; omega⟩ = 0 then (1 : K)
      else if c.eval σ' then 1 else 0 := by
  intro x m σ' decodeLit c
  have h1lt : 1 + idx < threeSATClauseCount n := by unfold threeSATClauseCount; omega
  have hm : 0 < m := by
    by_contra h
    have hm0 : 2 * n = 0 := by omega
    have hpow0 : (2 * n) ^ 3 = 0 := by simp [hm0]
    omega
  have ha_lt : idx / (m * m) < 2 * n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hm)]
    simpa [m, pow_succ, mul_assoc] using hidx
  have hb_lt : (idx / m) % m < 2 * n := Nat.mod_lt _ hm
  have hc_lt : idx % m < 2 * n := Nat.mod_lt _ hm
  have hcode (u : ℕ) : litCode (decodeLit u) = u := by
    have hdm := Nat.div_add_mod u 2
    dsimp [decodeLit, litCode]
    cases h : u % 2 == 1 with
    | false =>
      have hne : u % 2 ≠ 1 := by simpa using h
      have hmod2 : u % 2 < 2 := Nat.mod_lt u (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have h1 : u % 2 = 1 := by simpa using h
      simp only [↓reduceIte]
      omega
  have eval_u (u : ℕ) (hu : u < 2 * n) :
      MvPolynomial.eval x (fPoly (litFalseFormula K n u)) =
        if Literal.eval σ' (decodeLit u) then 0 else 1 := by
    have h := eval_litFalseFormula (K := K) n y σ (decodeLit u) (by dsimp [decodeLit]; omega)
    simpa [x, σ', hcode u] using h
  unfold clauseFactorFormula
  simp only [h1lt, ↓reduceDIte, fPoly_gAdd, fPoly_gMul, fPoly_gConst, fPoly_input,
    map_add, map_mul, eval_C, eval_X]
  have happ : x ⟨1 + idx, by omega⟩ = y ⟨1 + idx, h1lt⟩ :=
    Fin.append_left y (fun i : Fin n => if σ i then (1 : K) else 0) ⟨1 + idx, h1lt⟩
  change 1 + (-1) * (x ⟨1 + idx, by omega⟩ *
    (MvPolynomial.eval x (fPoly (litFalseFormula K n (idx / (m * m)))) *
      (MvPolynomial.eval x (fPoly (litFalseFormula K n ((idx / m) % m))) *
        MvPolynomial.eval x (fPoly (litFalseFormula K n (idx % m)))))) = _
  rw [happ, eval_u _ ha_lt, eval_u _ hb_lt, eval_u _ hc_lt]
  rcases hy with hy0 | hy1
  · simp [hy0]
  · by_cases h10 : (1 : K) = 0
    · simp [hy1, h10]
    · simp only [hy1, one_mul, h10, ↓reduceIte, c, Clause.eval, List.any_cons, List.any_nil,
        Bool.or_false]
      by_cases h1 : Literal.eval σ' (decodeLit (idx / (m * m))) = true <;>
        by_cases h2 : Literal.eval σ' (decodeLit ((idx / m) % m)) = true <;>
        by_cases h3 : Literal.eval σ' (decodeLit (idx % m)) = true <;>
        simp [h1, h2, h3]

private theorem eval_threeSATIndicatorFormula_encode {K : Type*} [CommRing K]
    (φ : CNF ℕ) (σ : Fin φ.numVars → Bool) :
    let y : Fin (threeSATClauseCount φ.numVars) → K :=
      fun i => if (encodeThreeCNFBits φ).getD i.1 false then 1 else 0
    let σ' : ℕ → Bool := fun v => if h : v < φ.numVars then σ ⟨v, h⟩ else false
    MvPolynomial.eval
      (Fin.append y (fun i : Fin φ.numVars => if σ i then (1 : K) else 0))
      (fPoly (threeSATIndicatorFormula K φ.numVars)) =
    if φ.all (fun c => decide (c.length ≤ 3)) ∧ φ.denseRelabel.eval σ' then 1 else 0 := by
  classical
  intro y σ'
  let m : ℕ := 2 * φ.numVars
  let x : Fin (threeSATClauseCount φ.numVars + φ.numVars) → K :=
    Fin.append y (fun i : Fin φ.numVars => if σ i then (1 : K) else 0)
  have hy_getD (i : Fin (threeSATClauseCount φ.numVars)) :
      (encodeThreeCNFBits φ).getD i.1 false =
        if φ.all (fun c => decide (c.length ≤ 3)) then
          (φ.denseRelabel.map (clauseSlot φ.numVars)).any (fun k => k == i.1)
        else
          (i.1 == 0) := by
    unfold encodeThreeCNFBits
    split_ifs <;> simp [List.getD_eq_getElem?_getD, i.2]
  have hy01 (i : Fin (threeSATClauseCount φ.numVars)) : y i = 0 ∨ y i = 1 := by
    dsimp [y]
    cases (encodeThreeCNFBits φ).getD i.1 false <;> simp
  unfold threeSATIndicatorFormula
  rw [fPoly_foldMulFormula, map_mul, fPoly_gAdd, fPoly_gMul, fPoly_gConst, fPoly_gConst,
    fPoly_input, map_add, map_mul, eval_C, eval_C, eval_X]
  have happ0 : x ⟨0, by simp [threeSATClauseCount]⟩ = y ⟨0, by simp [threeSATClauseCount]⟩ :=
    Fin.append_left y (fun i : Fin φ.numVars => if σ i then (1 : K) else 0)
      ⟨0, by simp [threeSATClauseCount]⟩
  change (1 + (-1) * x ⟨0, by simp [threeSATClauseCount]⟩) *
    MvPolynomial.eval x
      (((List.range (m ^ 3)).map (clauseFactorFormula K φ.numVars)).map fPoly).prod = _
  rw [happ0]
  by_cases hvalid : φ.all (fun c => decide (c.length ≤ 3)) = true
  · simp only [hvalid, true_and]
    have hlist_prod :
        MvPolynomial.eval x
          (((List.range (m ^ 3)).map (clauseFactorFormula K φ.numVars)).map fPoly).prod =
        ((List.range (m ^ 3)).map fun idx =>
          MvPolynomial.eval x (fPoly (clauseFactorFormula K φ.numVars idx))).prod := by
      rw [List.map_map, map_list_prod, List.map_map]
      rfl
    rw [hlist_prod]
    have hslot_zero :
        ([] ∈ φ.denseRelabel → y ⟨0, by simp [threeSATClauseCount]⟩ = 1) ∧
        ([] ∉ φ.denseRelabel → y ⟨0, by simp [threeSATClauseCount]⟩ = 0) := by
      have h0 : (encodeThreeCNFBits φ).getD 0 false =
          (φ.denseRelabel.map (clauseSlot φ.numVars)).any (fun k => k == 0) := by
        simpa [hvalid] using hy_getD ⟨0, by simp [threeSATClauseCount]⟩
      have hiff : (φ.denseRelabel.map (clauseSlot φ.numVars)).any (fun k => k == 0) = true ↔
          [] ∈ φ.denseRelabel := by
        simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
        constructor
        · rintro ⟨k, ⟨c, hc, rfl⟩, hk0⟩
          unfold clauseSlot at hk0
          split_ifs at hk0 with hemp
          · rwa [List.isEmpty_iff.1 hemp] at hc
          · simp at hk0
        · intro hnil
          exact ⟨0, ⟨[], hnil, by simp [clauseSlot]⟩, rfl⟩
      constructor
      · intro hnil
        dsimp only [y]
        rw [h0, hiff.2 hnil]
        simp
      · intro hnot
        have hf : (φ.denseRelabel.map (clauseSlot φ.numVars)).any (fun k => k == 0) = false :=
          Bool.eq_false_iff.2 fun ht => hnot (hiff.1 ht)
        dsimp only [y]
        rw [h0, hf]
        simp
    have hclause_vars (c : Clause ℕ) (hc : c ∈ φ.denseRelabel) (l : Literal ℕ) (hl : l ∈ c) :
        l.1 < φ.numVars :=
      CNF.mem_vars_denseRelabel_lt φ (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩)
    have hclause_len (c : Clause ℕ) (hc : c ∈ φ.denseRelabel) : c.length ≤ 3 :=
      (CNF.all_length_le_denseRelabel φ).2
        (fun c' hc' => by simpa using (List.all_eq_true.1 hvalid c' hc')) c hc
    have hclause_pad (c : Clause ℕ) (hc : c ∈ φ.denseRelabel) (hne : c ≠ []) :
        ∃ a b d : ℕ, a < m ∧ b < m ∧ d < m ∧
          clauseSlot φ.numVars c = 1 + tripleCode m a b d ∧
          (c.eval σ' =
            Clause.eval σ' [(a / 2, a % 2 == 1), (b / 2, b % 2 == 1), (d / 2, d % 2 == 1)]) := by
      have hlen := hclause_len c hc
      have hdec (l : Literal ℕ) : (litCode l / 2, litCode l % 2 == 1) = l := by
        rcases l with ⟨v, p⟩
        cases p
        · simp [litCode]
        · simp only [litCode, ↓reduceIte, Prod.mk.injEq]
          exact ⟨by omega, by simp⟩
      have hlt (l : Literal ℕ) (hl : l ∈ c) : litCode l < m := by
        have := hclause_vars c hc l hl
        rcases l with ⟨v, p⟩
        cases p <;> (simp [litCode, m]; omega)
      match c, hc, hne, hlen with
      | [l0], hc, _, _ =>
        refine ⟨litCode l0, litCode l0, litCode l0,
          hlt l0 (by simp), hlt l0 (by simp), hlt l0 (by simp),
          by simp [clauseSlot, m], ?_⟩
        simp [Clause.eval, hdec]
      | [l0, l1], hc, _, _ =>
        refine ⟨litCode l0, litCode l1, litCode l0,
          hlt l0 (by simp), hlt l1 (by simp), hlt l0 (by simp),
          by simp [clauseSlot, m], ?_⟩
        simp only [Clause.eval, List.any_cons, List.any_nil, hdec, Bool.or_false]
        cases Literal.eval σ' l0 <;> cases Literal.eval σ' l1 <;> rfl
      | [l0, l1, l2], hc, _, _ =>
        refine ⟨litCode l0, litCode l1, litCode l2,
          hlt l0 (by simp), hlt l1 (by simp), hlt l2 (by simp),
          by simp [clauseSlot, m], ?_⟩
        simp [Clause.eval, hdec]
      | _ :: _ :: _ :: _ :: _, _, _, hlen => simp at hlen; omega
    by_cases hsat : φ.denseRelabel.eval σ' = true
    · simp only [hsat, ↓reduceIte]
      have hnil_not : [] ∉ φ.denseRelabel := by
        intro hnil
        have := (CNF.eval_eq_true_iff _ _).1 hsat [] hnil
        simp at this
      have hy0 : y ⟨0, by simp [threeSATClauseCount]⟩ = 0 := hslot_zero.2 hnil_not
      rw [hy0]
      have hall_one : ∀ idx ∈ List.range (m ^ 3),
          MvPolynomial.eval x (fPoly (clauseFactorFormula K φ.numVars idx)) = 1 := by
        intro idx hidx_mem
        have hidx : idx < m ^ 3 := List.mem_range.1 hidx_mem
        have h1lt : 1 + idx < threeSATClauseCount φ.numVars := by
          dsimp only [threeSATClauseCount, m] at hidx ⊢; omega
        have hev := eval_clauseFactor_eq_zero_or_one (K := K) φ.numVars idx hidx y
          (hy01 ⟨1 + idx, h1lt⟩) σ
        rw [hev]
        by_cases hy_z : y ⟨1 + idx, h1lt⟩ = 0
        · simp [hy_z]
        · simp only [hy_z, ↓reduceIte]
          have hbit : (encodeThreeCNFBits φ).getD (1 + idx) false = true := by
            cases hb : (encodeThreeCNFBits φ).getD (1 + idx) false
            · exfalso
              apply hy_z
              dsimp only [y]
              rw [hb]
              simp
            · rfl
          have hmem_slot := hy_getD ⟨1 + idx, h1lt⟩
          rw [hbit] at hmem_slot
          simp only [hvalid, ↓reduceIte] at hmem_slot
          obtain ⟨k, hk_mem, hk⟩ := List.any_eq_true.1 hmem_slot.symm
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk_mem
          have hk_eq : clauseSlot φ.numVars c = 1 + idx := by simpa using hk
          have hc_ne : c ≠ [] := by
            intro hnil; subst hnil; simp [clauseSlot] at hk_eq; omega
          obtain ⟨a, b, d, ha, hb, hd, hslot_eq, heval_eq⟩ := hclause_pad c hc hc_ne
          have htc : tripleCode m a b d = idx := by omega
          have hdec := tripleCode_decode ha hb hd
          rw [htc] at hdec
          have hcsat : c.eval σ' = true := (CNF.eval_eq_true_iff _ _).1 hsat c hc
          rw [heval_eq] at hcsat
          have hcsat' :
              Clause.eval σ'
                [(idx / (2 * φ.numVars * (2 * φ.numVars)) / 2,
                    idx / (2 * φ.numVars * (2 * φ.numVars)) % 2 == 1),
                  (idx / (2 * φ.numVars) % (2 * φ.numVars) / 2,
                    idx / (2 * φ.numVars) % (2 * φ.numVars) % 2 == 1),
                  (idx % (2 * φ.numVars) / 2, idx % (2 * φ.numVars) % 2 == 1)] = true := by
            simpa [m, hdec.1, hdec.2.1, hdec.2.2] using hcsat
          rw [hcsat']
          simp
      have hprod1 : ((List.range (m ^ 3)).map fun idx =>
          MvPolynomial.eval x (fPoly (clauseFactorFormula K φ.numVars idx))).prod = 1 :=
        List.prod_eq_one fun v hv => by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hv
          exact hall_one idx hidx
      rw [hprod1]
      ring
    · have hsf : φ.denseRelabel.eval σ' = false := Bool.eq_false_iff.2 hsat
      rw [hsf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hunsat : ∃ c ∈ φ.denseRelabel, c.eval σ' = false := by
        have hnot : ¬ ∀ c ∈ φ.denseRelabel, c.eval σ' = true := fun hall =>
          hsat ((CNF.eval_eq_true_iff _ _).2 hall)
        push Not at hnot
        obtain ⟨c, hc, hcf⟩ := hnot
        exact ⟨c, hc, Bool.eq_false_iff.2 hcf⟩
      obtain ⟨c, hc, hcf⟩ := hunsat
      by_cases hcnil : c = []
      · subst hcnil
        have hy1 : y ⟨0, by simp [threeSATClauseCount]⟩ = 1 := hslot_zero.1 hc
        rw [hy1]
        ring
      · obtain ⟨a, b, d, ha, hb, hd, hslot_eq, heval_eq⟩ := hclause_pad c hc hcnil
        set idx := tripleCode m a b d
        have hidx : idx < m ^ 3 := tripleCode_lt ha hb hd
        have h1lt : 1 + idx < threeSATClauseCount φ.numVars := by
          dsimp only [threeSATClauseCount, m] at hidx ⊢; omega
        have hdec := tripleCode_decode ha hb hd
        have hbit : (encodeThreeCNFBits φ).getD (1 + idx) false = true := by
          rw [hy_getD ⟨1 + idx, h1lt⟩]
          simp only [hvalid, ↓reduceIte, List.any_eq_true]
          exact ⟨1 + idx, List.mem_map.2 ⟨c, hc, hslot_eq⟩, by simp⟩
        have hy1 : y ⟨1 + idx, h1lt⟩ = 1 := by
          dsimp only [y]
          rw [hbit]
          simp
        have hfac0 : MvPolynomial.eval x (fPoly (clauseFactorFormula K φ.numVars idx)) = 0 := by
          have hev := eval_clauseFactor_eq_zero_or_one (K := K) φ.numVars idx hidx y
            (hy01 ⟨1 + idx, h1lt⟩) σ
          rw [hev, hy1]
          by_cases h10 : (1 : K) = 0
          · rw [← h10]; split_ifs <;> simp [h10]
          · simp only [h10, ↓reduceIte]
            rw [hcf] at heval_eq
            have hf' :
                Clause.eval σ'
                  [(idx / (2 * φ.numVars * (2 * φ.numVars)) / 2,
                      idx / (2 * φ.numVars * (2 * φ.numVars)) % 2 == 1),
                    (idx / (2 * φ.numVars) % (2 * φ.numVars) / 2,
                      idx / (2 * φ.numVars) % (2 * φ.numVars) % 2 == 1),
                    (idx % (2 * φ.numVars) / 2, idx % (2 * φ.numVars) % 2 == 1)] = false := by
              simpa [idx, m, hdec.1, hdec.2.1, hdec.2.2] using heval_eq.symm
            rw [hf']
            simp
        have hzero_mem : (0 : K) ∈ ((List.range (m ^ 3)).map fun i =>
            MvPolynomial.eval x (fPoly (clauseFactorFormula K φ.numVars i))) :=
          List.mem_map.2 ⟨idx, List.mem_range.2 hidx, hfac0⟩
        rw [List.prod_eq_zero hzero_mem, mul_zero]
  · have hvf : φ.all (fun c => decide (c.length ≤ 3)) = false := Bool.eq_false_iff.2 hvalid
    rw [hvf]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    have h0bit : (encodeThreeCNFBits φ).getD 0 false = true := by
      have := hy_getD ⟨0, by simp [threeSATClauseCount]⟩
      simpa [hvf] using this
    have hy1 : y ⟨0, by simp [threeSATClauseCount]⟩ = 1 := by
      dsimp only [y]
      rw [h0bit]
      simp
    rw [hy1]
    ring

private theorem eval_projection_eq {K : Type*} [CommRing K] {σ τ : Type*}
    (a : σ → K) (ρ : τ → σ ⊕ K) (P : MvPolynomial τ K) :
    MvPolynomial.eval a (projection ρ P) = MvPolynomial.eval (fun j => (ρ j).elim a id) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, projection_X, eval_X, hp]
    cases ρ j <;> simp

/-- **Observation 12 (`boolean_sum.tex:1047-1056`)**: evaluating the Boolean sum of
`threeSATIndicatorFormula K φ.numVars` at the binary clause-indicator encoding
`encodeThreeCNFBits φ` produces `(SharpThreeSAT φ : K)` over any commutative ring `K`. -/
theorem eval_booleanSum_threeSATIndicatorFormula (K : Type*) [CommRing K] (φ : CNF ℕ) :
    MvPolynomial.eval
      (fun i : Fin (threeSATClauseCount φ.numVars) =>
        if (encodeThreeCNFBits φ).getD i.1 false then (1 : K) else 0)
      (booleanSum φ.numVars (fPoly (threeSATIndicatorFormula K φ.numVars))) =
    (SharpThreeSAT φ : K) := by
  set n := φ.numVars
  set y : Fin (threeSATClauseCount n) → K :=
    fun i => if (encodeThreeCNFBits φ).getD i.1 false then 1 else 0
  rw [booleanSum, map_sum]
  have hterm (b : Fin n → Bool) :
      MvPolynomial.eval y
        (projection (booleanAssignment b) (fPoly (threeSATIndicatorFormula K n))) =
      if φ.all (fun c => decide (c.length ≤ 3)) ∧
          φ.denseRelabel.eval (fun v => if h : v < n then b ⟨v, h⟩ else false) then 1 else 0 := by
    have hcomp :
        MvPolynomial.eval y
          (projection (booleanAssignment b) (fPoly (threeSATIndicatorFormula K n))) =
        MvPolynomial.eval
          (Fin.append y (fun i : Fin n => if b i then (1 : K) else 0))
          (fPoly (threeSATIndicatorFormula K n)) := by
      rw [eval_projection_eq]
      congr 2
      funext i
      induction i using Fin.addCases with
      | left j => simp [booleanAssignment]
      | right k =>
        simp only [booleanAssignment, Sum.elim_inr, id_eq, Fin.append_right]
        cases b k <;> simp
    rw [hcomp]
    exact eval_threeSATIndicatorFormula_encode φ b
  simp_rw [hterm]
  unfold SharpThreeSAT
  by_cases hvalid : φ.all (fun c => decide (c.length ≤ 3)) = true
  · simp only [hvalid, true_and, ↓reduceIte, SharpSAT]
    rw [← CNF.modelCountOn_denseRelabel φ, CNF.modelCountOn, Finset.sum_boole]
    congr 1
    let e : (Fin n → Bool) ≃ (Finset.range n → Bool) :=
      Equiv.arrowCongr
        { toFun := fun i => ⟨i.1, Finset.mem_range.2 i.2⟩
          invFun := fun i => ⟨i.1, Finset.mem_range.1 i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (Equiv.refl Bool)
    have hcard : (Finset.univ.filter fun b : Fin n → Bool =>
        φ.denseRelabel.eval (fun v => if h : v < n then b ⟨v, h⟩ else false) = true).card =
      (Finset.univ.filter fun σ : Finset.range n → Bool =>
        φ.denseRelabel.eval (fun v => if h : v ∈ Finset.range n then σ ⟨v, h⟩ else false) =
          true).card := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hfun : (fun v => if h : v ∈ Finset.range n then e b ⟨v, h⟩ else false) =
            (fun v => if h : v < n then b ⟨v, h⟩ else false) := by
          funext v
          by_cases hv : v < n
          · simp [hv, Finset.mem_range, e]
          · simp [hv, Finset.mem_range]
        rwa [hfun]
      · intro b₁ _ b₂ _ h; exact e.injective h
      · intro σ hσ
        refine ⟨e.symm σ, ?_, e.apply_symm_apply σ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have hfun : (fun v => if h : v < n then e.symm σ ⟨v, h⟩ else false) =
            (fun v => if h : v ∈ Finset.range n then σ ⟨v, h⟩ else false) := by
          funext v
          by_cases hv : v < n
          · simp [hv, Finset.mem_range, e]
          · simp [hv, Finset.mem_range]
        rwa [hfun]
    exact hcard
  · simp [hvalid]

/-- `encodeThreeCNFBits` is computable in polynomial time (`boolean_sum.tex:1050`). -/
theorem computableInPolyTime_encodeThreeCNFBits :
    ComputableInPolyTime encodeThreeCNFBits encCNF encBits := by
  have hnum : ComputableInPolyTime (CNF.numVars (V := ℕ)) encCNF encUnary :=
    SAT.computableInPolyTime_numVars
  have hall : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
      encCNF encBool := computableInPolyTime_all_length_le 3
  have hrelabel : ComputableInPolyTime (CNF.denseRelabel (V := ℕ))
      encCNF (encList (encList (encPair encUnary encBool))) :=
    CNF.computableInPolyTime_denseRelabel_unary encNat
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => threeSATClauseCount φ.numVars)
      encCNF encUnary := by
    have h2 : ComputableInPolyTime (fun φ : CNF ℕ => 2 * φ.numVars) encCNF encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hnum
    have hpow : ComputableInPolyTime (fun φ : CNF ℕ => (2 * φ.numVars) ^ 3) encCNF encUnary :=
      (ComputableInPolyTime.unary_pow 3).comp h2
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hpow
  have hlit : ComputableInPolyTime litCode (encPair encUnary encBool) encUnary := by
    have h1 : ComputableInPolyTime (fun l : ℕ × Bool => 2 * l.1)
        (encPair encUnary encBool) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.fst encUnary encBool)
    have h2 : ComputableInPolyTime (fun l : ℕ × Bool => if l.2 then 1 else 0)
        (encPair encUnary encBool) encUnary :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.snd encUnary encBool)
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.unary_add' h1 h2
  have hslot : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => clauseSlot p.1.numVars p.2)
      (encPair encCNF (encList (encPair encUnary encBool))) encUnary := by
    let encIn := encPair encCNF (encList (encPair encUnary encBool))
    have hn : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.1.numVars) encIn encUnary :=
      hnum.comp (ComputableInPolyTime.fst _ _)
    have h2n : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => 2 * p.1.numVars) encIn encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    have hc : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2)
        encIn (encList (encPair encUnary encBool)) := ComputableInPolyTime.snd _ _
    have hemp : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty) encIn encBool :=
      (ComputableInPolyTime.listIsEmpty' _).comp hc
    have hl0 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.getD 0 (0, false))
        encIn (encPair encUnary encBool) :=
      ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 0) (0, false)
    have hget1 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.getD 1 (0, false))
        encIn (encPair encUnary encBool) :=
      ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 1) (0, false)
    have hget2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.getD 2 (0, false))
        encIn (encPair encUnary encBool) :=
      ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 2) (0, false)
    have hlen : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length) encIn encUnary :=
      (ComputableInPolyTime.length_list _).comp hc
    have hl1 : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => p.2.getD 1 (p.2.getD 0 (0, false)))
        encIn (encPair encUnary encBool) := by
      have hcond : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (1 < p.2.length))
          encIn encBool :=
        ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 1).prod hlen)
      have heq : (fun p : CNF ℕ × Clause ℕ => p.2.getD 1 (p.2.getD 0 (0, false))) =
          fun p => if decide (1 < p.2.length) then p.2.getD 1 (0, false)
            else p.2.getD 0 (0, false) := by
        funext p
        by_cases h : 1 < p.2.length
        · simp [List.getD_eq_getElem?_getD, h]
        · simp [List.getD_eq_getElem?_getD, h]
      rw [heq]
      exact ComputableInPolyTime.ite' hcond hget1 hl0
    have hl2 : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ => p.2.getD 2 (p.2.getD 0 (0, false)))
        encIn (encPair encUnary encBool) := by
      have hcond : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (2 < p.2.length))
          encIn encBool :=
        ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hlen)
      have heq : (fun p : CNF ℕ × Clause ℕ => p.2.getD 2 (p.2.getD 0 (0, false))) =
          fun p => if decide (2 < p.2.length) then p.2.getD 2 (0, false)
            else p.2.getD 0 (0, false) := by
        funext p
        by_cases h : 2 < p.2.length
        · simp [List.getD_eq_getElem?_getD, h]
        · simp [List.getD_eq_getElem?_getD, h]
      rw [heq]
      exact ComputableInPolyTime.ite' hcond hget2 hl0
    have ha := hlit.comp hl0
    have hb := hlit.comp hl1
    have hd := hlit.comp hl2
    have htriple : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ =>
          1 + tripleCode (2 * p.1.numVars)
            (litCode (p.2.getD 0 (0, false)))
            (litCode (p.2.getD 1 (p.2.getD 0 (0, false))))
            (litCode (p.2.getD 2 (p.2.getD 0 (0, false)))))
        encIn encUnary := by
      unfold tripleCode
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' ha h2n) hb) h2n) hd)
    exact ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const 0) htriple
  have hcodes : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.denseRelabel.map (clauseSlot φ.numVars))
      encCNF (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hrelabel hslot
  have hbranch1_list : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range (threeSATClauseCount φ.numVars)).map
          (fun idx => (φ.denseRelabel.map (clauseSlot φ.numVars)).any (fun k => k == idx)))
      encCNF (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hm) ?_
    refine ComputableInPolyTime.anyWithInput
      (hcodes.comp (ComputableInPolyTime.fst encCNF encUnary)) ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd encCNF encUnary).comp (ComputableInPolyTime.fst _ _))
  have hbranch2_list : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range (threeSATClauseCount φ.numVars)).map (fun idx => idx == 0))
      encCNF (encList encBool) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hm) ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd encCNF encUnary)
      (ComputableInPolyTime.const 0)
  have hlist : ComputableInPolyTime encodeThreeCNFBits encCNF (encList encBool) :=
    ComputableInPolyTime.ite' hall hbranch1_list hbranch2_list
  exact (bits_encList_polyTime encBool).2.comp hlist

end Observation12

/-! ### RPN encoding of arithmetic formulas -/

section RPN

/-- Post-order (RPN) encoding of an arithmetic formula over `ℚ`: `(numInputs, tokens)`. -/
abbrev ArithFormulaCode := ℕ × List (ℕ ⊕ ArithOp ℚ)

/-- Binary encoding of `ArithFormulaCode`. -/
@[expose] def encArithFormulaCode : ArithFormulaCode ↪ List Bool :=
  encPair encUnary (encList (encSum encUnary (ArithOp.encoding encRat)))

/-- Post-order (RPN) token list of an arithmetic formula over `ℚ`. -/
@[expose] def formulaRPNTokens {N : ℕ} : Formula (arithSignature ℚ) N → List (ℕ ⊕ ArithOp ℚ)
  | .input i => [.inl i.1]
  | .gate .add args => formulaRPNTokens (args 0) ++ formulaRPNTokens (args 1) ++ [.inr .add]
  | .gate .mul args => formulaRPNTokens (args 0) ++ formulaRPNTokens (args 1) ++ [.inr .mul]
  | .gate (.const c) _ => [.inr (.const c)]

/-- Full RPN code `(N, formulaRPNTokens F)` of a rational arithmetic formula. -/
@[expose] def formulaToRPN {N : ℕ} (F : Formula (arithSignature ℚ) N) : ArithFormulaCode :=
  (N, formulaRPNTokens F)

theorem formulaRPNTokens_input {N : ℕ} (i : Fin N) :
    formulaRPNTokens (.input i) = [.inl i.1] :=
  rfl

theorem formulaRPNTokens_const {N : ℕ} (c : ℚ) (args : Fin 0 → Formula (arithSignature ℚ) N) :
    formulaRPNTokens (.gate (.const c) args) = [.inr (.const c)] :=
  rfl

theorem formulaRPNTokens_add {N : ℕ} (args : Fin 2 → Formula (arithSignature ℚ) N) :
    formulaRPNTokens (.gate .add args) =
      formulaRPNTokens (args 0) ++ formulaRPNTokens (args 1) ++ [.inr .add] :=
  rfl

theorem formulaRPNTokens_mul {N : ℕ} (args : Fin 2 → Formula (arithSignature ℚ) N) :
    formulaRPNTokens (.gate .mul args) =
      formulaRPNTokens (args 0) ++ formulaRPNTokens (args 1) ++ [.inr .mul] :=
  rfl

theorem formulaToRPN_snd {N : ℕ} (F : Formula (arithSignature ℚ) N) :
    (formulaToRPN F).2 = formulaRPNTokens F :=
  rfl

private theorem formulaRPNTokens_foldMulFormula {N : ℕ}
    (init : Formula (arithSignature ℚ) N) (fs : List (Formula (arithSignature ℚ) N)) :
    formulaRPNTokens (foldMulFormula init fs) =
      formulaRPNTokens init ++ fs.flatMap (fun F => formulaRPNTokens F ++ [.inr .mul]) := by
  induction fs generalizing init with
  | nil => simp [foldMulFormula]
  | cons F fs ih =>
    unfold foldMulFormula at ih ⊢
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih (gMul init F)]
    simp only [gMul, formulaRPNTokens, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, List.append_assoc]

/-- Direct token-list formula for `litFalseFormula ℚ n u`. -/
private def litFalseTokens (n u : ℕ) : List (ℕ ⊕ ArithOp ℚ) :=
  let v := if u / 2 < n then threeSATClauseCount n + u / 2 else 0
  if u % 2 == 1 then [.inr (.const 1), .inr (.const (-1)), .inl v, .inr .mul, .inr .add]
  else [.inl v]

private theorem formulaRPNTokens_litFalseFormula (n u : ℕ) :
    formulaRPNTokens (litFalseFormula ℚ n u) = litFalseTokens n u := by
  unfold litFalseFormula litFalseTokens
  split_ifs <;> simp [gAdd, gMul, gConst, formulaRPNTokens]

/-- Direct token-list formula for `clauseFactorFormula ℚ n idx`. -/
private def clauseFactorTokens (n idx : ℕ) : List (ℕ ⊕ ArithOp ℚ) :=
  let m := 2 * n
  let a := idx / (m * m)
  let b := (idx / m) % m
  let c := idx % m
  let yv := if 1 + idx < threeSATClauseCount n then 1 + idx else 0
  [.inr (.const 1), .inr (.const (-1)), .inl yv] ++
    litFalseTokens n a ++ litFalseTokens n b ++ litFalseTokens n c ++
    [.inr .mul, .inr .mul, .inr .mul, .inr .mul, .inr .add]

private theorem formulaRPNTokens_clauseFactorFormula (n idx : ℕ) :
    formulaRPNTokens (clauseFactorFormula ℚ n idx) = clauseFactorTokens n idx := by
  unfold clauseFactorFormula clauseFactorTokens
  split_ifs <;> simp [gAdd, gMul, gConst, formulaRPNTokens, formulaRPNTokens_litFalseFormula,
    List.append_assoc]

/-- `n ↦ (threeSATIndicatorFormula ℚ n).toRPN` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATIndicatorFormula_toRPN :
    ComputableInPolyTime (fun n : ℕ => formulaToRPN (threeSATIndicatorFormula ℚ n))
      encUnary encArithFormulaCode := by
  let encTok : (ℕ ⊕ ArithOp ℚ) ↪ List Bool := encSum encUnary (ArithOp.encoding encRat)
  have hmc : ComputableInPolyTime threeSATClauseCount encUnary encUnary := by
    have h2 : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.unary_pow 3).comp h2)
  have hN : ComputableInPolyTime (fun n : ℕ => threeSATClauseCount n + n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hmc ComputableInPolyTime.id'
  have hlitTok : ComputableInPolyTime (fun p : ℕ × ℕ => litFalseTokens p.1 p.2)
      (encPair encUnary encUnary) (encList encTok) := by
    let eP := encPair encUnary encUnary
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eP encUnary :=
      ComputableInPolyTime.fst _ _
    have hu : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eP encUnary :=
      ComputableInPolyTime.snd _ _
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / 2) eP encUnary :=
      ComputableInPolyTime.unary_div' hu (ComputableInPolyTime.const 2)
    have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % 2) eP encUnary :=
      ComputableInPolyTime.unary_mod.comp (hu.prod (ComputableInPolyTime.const 2))
    have hcond_v : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 / 2 < p.1)) eP encBool :=
      ComputableInPolyTime.unary_lt.comp (hdiv.prod hn)
    have hv : ComputableInPolyTime
        (fun p : ℕ × ℕ => if p.2 / 2 < p.1 then threeSATClauseCount p.1 + p.2 / 2 else 0)
        eP encUnary := by
      have h := ComputableInPolyTime.ite' hcond_v
        (ComputableInPolyTime.unary_add' (hmc.comp hn) hdiv)
        (ComputableInPolyTime.const 0)
      simpa only [decide_eq_true_eq, Function.comp_def] using h
    have htokV : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (Sum.inl (if p.2 / 2 < p.1 then threeSATClauseCount p.1 + p.2 / 2 else 0) :
            ℕ ⊕ ArithOp ℚ))
        eP encTok :=
      (ComputableInPolyTime.sumInl encUnary (ArithOp.encoding encRat)).comp hv
    have hpos : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          [(.inr (.const 1) : ℕ ⊕ ArithOp ℚ), .inr (.const (-1)),
            .inl (if p.2 / 2 < p.1 then threeSATClauseCount p.1 + p.2 / 2 else 0),
            .inr .mul, .inr .add])
        eP (encList encTok) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
          (ComputableInPolyTime.cons' htokV
            (ComputableInPolyTime.const ([Sum.inr ArithOp.mul, Sum.inr ArithOp.add] :
              List (ℕ ⊕ ArithOp ℚ)))))
    have hneg : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          [(Sum.inl (if p.2 / 2 < p.1 then threeSATClauseCount p.1 + p.2 / 2 else 0) :
            ℕ ⊕ ArithOp ℚ)])
        eP (encList encTok) :=
      ComputableInPolyTime.cons' htokV (ComputableInPolyTime.const [])
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % 2 == 1) eP encBool :=
      ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite' hcond hpos hneg
  have hfacTok : ComputableInPolyTime
      (fun p : ℕ × ℕ => clauseFactorTokens p.1 p.2 ++ [Sum.inr ArithOp.mul])
      (encPair encUnary encUnary) (encList encTok) := by
    let eP := encPair encUnary encUnary
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eP encUnary :=
      ComputableInPolyTime.fst _ _
    have hidx : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eP encUnary :=
      ComputableInPolyTime.snd _ _
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1) eP encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
    have hm2 : ComputableInPolyTime (fun p : ℕ × ℕ => (2 * p.1) * (2 * p.1)) eP encUnary :=
      ComputableInPolyTime.unary_mul' hm hm
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / ((2 * p.1) * (2 * p.1))) eP encUnary :=
      ComputableInPolyTime.unary_div' hidx hm2
    have hb : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 / (2 * p.1)) % (2 * p.1)) eP encUnary :=
      ComputableInPolyTime.unary_mod.comp
        ((ComputableInPolyTime.unary_div' hidx hm).prod hm)
    have hc : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % (2 * p.1)) eP encUnary :=
      ComputableInPolyTime.unary_mod.comp (hidx.prod hm)
    have h1idx : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + p.2) eP encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hidx
    have hcond_y : ComputableInPolyTime
        (fun p : ℕ × ℕ => decide (1 + p.2 < threeSATClauseCount p.1)) eP encBool :=
      ComputableInPolyTime.unary_lt.comp (h1idx.prod (hmc.comp hn))
    have hyv : ComputableInPolyTime
        (fun p : ℕ × ℕ => if 1 + p.2 < threeSATClauseCount p.1 then 1 + p.2 else 0)
        eP encUnary := by
      have h := ComputableInPolyTime.ite' hcond_y h1idx (ComputableInPolyTime.const 0)
      simpa only [decide_eq_true_eq] using h
    have hpre : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          [(.inr (.const 1) : ℕ ⊕ ArithOp ℚ), .inr (.const (-1)),
            .inl (if 1 + p.2 < threeSATClauseCount p.1 then 1 + p.2 else 0)])
        eP (encList encTok) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
        (ComputableInPolyTime.cons' (ComputableInPolyTime.const _)
          (ComputableInPolyTime.cons'
            ((ComputableInPolyTime.sumInl encUnary (ArithOp.encoding encRat)).comp hyv)
            (ComputableInPolyTime.const [])))
    have hla := hlitTok.comp (hn.prod ha)
    have hlb := hlitTok.comp (hn.prod hb)
    have hlc := hlitTok.comp (hn.prod hc)
    have hsuf : ComputableInPolyTime
        (fun _ : ℕ × ℕ => ([.inr .mul, .inr .mul, .inr .mul, .inr .mul, .inr .add] :
          List (ℕ ⊕ ArithOp ℚ)))
        eP (encList encTok) := ComputableInPolyTime.const _
    have hcf : ComputableInPolyTime (fun p : ℕ × ℕ => clauseFactorTokens p.1 p.2)
        eP (encList encTok) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hpre hla) hlb) hlc)
        hsuf
    exact ComputableInPolyTime.listAppend' hcf
      (ComputableInPolyTime.const ([Sum.inr ArithOp.mul] : List (ℕ ⊕ ArithOp ℚ)))
  have htokens : ComputableInPolyTime
      (fun n : ℕ => formulaRPNTokens (threeSATIndicatorFormula ℚ n))
      encUnary (encList encTok) := by
    have heq : (fun n : ℕ => formulaRPNTokens (threeSATIndicatorFormula ℚ n)) =
        fun n =>
          ([.inr (.const 1), .inr (.const (-1)), .inl 0, .inr .mul, .inr .add] :
            List (ℕ ⊕ ArithOp ℚ)) ++
          (List.range ((2 * n) ^ 3)).flatMap
            (fun idx => clauseFactorTokens n idx ++ [Sum.inr ArithOp.mul]) :=
      funext fun n => by
        unfold threeSATIndicatorFormula
        rw [formulaRPNTokens_foldMulFormula, List.flatMap_map]
        simp only [gAdd, gMul, gConst, formulaRPNTokens, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, formulaRPNTokens_clauseFactorFormula]
        rfl
    rw [heq]
    have h2 : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
    have hrange : ComputableInPolyTime (fun n : ℕ => List.range ((2 * n) ^ 3))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.unary_range' ((ComputableInPolyTime.unary_pow 3).comp h2)
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.const _)
      (ComputableInPolyTime.flatMapWithInput hrange hfacTok)
  exact hN.prod htokens

end RPN

end Papers.arxiv_2502_02442
