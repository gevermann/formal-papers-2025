module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial

/-!
# Thiele Continued Fractions, Continuant Recurrences, and Inverse-Difference Interpolation

This module formalizes the algebraic and analytic foundations of Thiele continued-fraction rational
interpolation from Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational Approximation On
Discrete and Continuous Domains"* (`arXiv:2512.06140v1`), under standard Lean axioms.

## Main declarations

- `thieleEval`, `thieleContinuantPair`, `thieleNumPoly`, `thieleDenPoly`: finite Thiele
  continued-fraction evaluation over a field, coupled continuant polynomials over a commutative
  ring, non-dependent `Fin.snoc` specializations (`fin_snoc_castSucc`, `fin_snoc_last`,
  `fin_snoc_zero`), and the forward Wallis–Euler three-term recurrence (`thieleNumPoly_snoc_one`,
  `thieleDenPoly_snoc_one`, `thieleNumPoly_snoc`, `thieleDenPoly_snoc`).
- `thieleRatFunc`, `HasNonzeroThieleTails`, `thieleRatFunc_eq_algebraMap_div`,
  `ratFunc_eval_thieleRatFunc_eq_div`, `HasNonvanishingPartialDenoms`, `thieleEval_eq_poly_div`:
  continued-fraction representation in `RatFunc K` and equivalence with continuant polynomial
  quotients both in `RatFunc K` and pointwise over `K`.
- `thieleIter`, `thieleWeightsOfValues`, `thieleWeights`: inverse-difference weight iteration and
  inductive Thiele weight vector, with prefix stability (`thieleWeights_snoc`,
  `thieleWeights_snoc_castSucc`, `thieleWeights_snoc_last`, `thieleWeights_take`) and tail peeling
  (`thieleWeightsOfValues_comp_succ`) establishing $O(n)$ incremental weight updates.
- `IsNonDegenerateThieleStepValues`, `IsNonDegenerateThieleStep`,
  `eval_thieleNumPoly_eq_mul_eval_thieleDenPoly`, `eval_thiele_div_node`, `thieleEval_node`,
  `tendsto_thiele_div_node`, `eval_thieleDenPoly_ne_zero_of_isCoprime`,
  `ratFunc_eval_thieleRatFunc_node_of_isCoprime`,
  `forall_ratFunc_eval_thieleRatFunc_eq_of_isCoprime`, `thieleEval_last_node`: linearized,
  polynomial-quotient, continued-fraction, continuous-limit, all-node coprime `RatFunc.eval`, and
  unconditional newest-node Thiele interpolation theorems.
- `thiele_unattainable_point_witness`: concrete three-node witness on `ℂ` where all inverse
  differences have nonzero denominators yet simultaneous vanishing of numerator and denominator at
  an earlier node produces an unattainable interpolation point when coprimality fails.

## Source correspondence

In `paper.tex` (`arXiv:2512.06140v1`):
- Subsection 2.2 (`\label{sec:thiele}`, lines 89–108), Equation (5) and
  Equation (6): Thiele continued-fraction representation, recursive
  inverse-difference weight construction, generic all-node interpolation, and $O(n)$ single-node
  update work.
- Subsubsection 3.3.2 (`Thiele`, lines 205–208) and Subsection 3.4 (`\label{sec:approximation}`,
  lines 218–226): value-vector construction (`approximate(y, z)`) and incremental weight updates in
  `add_nodes!`.

## Formalization notes

None for the continued-fraction, inverse-difference, and interpolation results in this module (the
off-by-one shift in the generic rational type formula stated on line 105 of Subsection 2.2 is
analyzed in `Papers.arxiv_2512_06140.GreedyThiele`).
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2512_06140

/-! ### 1. Thiele Continued-Fraction Evaluation and Continuant Polynomials -/

/-- Pointwise evaluation of a finite $n$-node Thiele continued fraction
$d_0 + (x - z_0) / (d_1 + (x - z_1) / \cdots)$ over a field `K`. -/
def thieleEval {K : Type*} [Field K] : ∀ {n : ℕ}, (Fin n → K) → (Fin n → K) → K → K
  | 0, _, _, _ => 0
  | 1, _, d, _ => d 0
  | _ + 2, z, d, x => d 0 + (x - z 0) / thieleEval (z ∘ Fin.succ) (d ∘ Fin.succ) x

/-- Evaluation of the empty ($0$-node) Thiele continued fraction is identically `0`. -/
@[simp, grind =] theorem thieleEval_zero {K : Type*} [Field K] (z d : Fin 0 → K) (x : K) :
    thieleEval z d x = 0 := by rfl

/-- Evaluation of a $1$-node Thiele continued fraction returns the constant weight `d 0`. -/
@[simp, grind =] theorem thieleEval_one {K : Type*} [Field K] (z d : Fin 1 → K) (x : K) :
    thieleEval z d x = d 0 := by rfl

/-- Top-down unfolding step of `thieleEval` on `n + 2` nodes. -/
@[simp, grind =] theorem thieleEval_succ_succ {K : Type*} [Field K] {n : ℕ}
    (z d : Fin (n + 2) → K) (x : K) :
    thieleEval z d x = d 0 + (x - z 0) / thieleEval (z ∘ Fin.succ) (d ∘ Fin.succ) x := by rfl

/-- Closed-form evaluation of a $2$-node Thiele continued fraction `d 0 + (x - z 0) / d 1`. -/
theorem thieleEval_two {K : Type*} [Field K] (z d : Fin 2 → K) (x : K) :
    thieleEval z d x = d 0 + (x - z 0) / d 1 := by rfl

/-- Coupled continuant numerator-denominator polynomial pair `(P, Q)` of an $n$-node Thiele
continued fraction over a commutative ring `R`. -/
def thieleContinuantPair {R : Type*} [CommRing R] :
    ∀ {n : ℕ}, (Fin n → R) → (Fin n → R) → R[X] × R[X]
  | 0, _, _ => (0, 1)
  | 1, _, d => (C (d 0), 1)
  | _ + 2, z, d =>
      let pq := thieleContinuantPair (z ∘ Fin.succ) (d ∘ Fin.succ)
      (C (d 0) * pq.1 + (X - C (z 0)) * pq.2, pq.1)

/-- Continuant numerator polynomial of the $n$-node Thiele continued fraction over `R`. -/
@[expose] def thieleNumPoly {R : Type*} [CommRing R] {n : ℕ} (z d : Fin n → R) : R[X] :=
  (thieleContinuantPair z d).1

/-- Continuant denominator polynomial of the $n$-node Thiele continued fraction over `R`. -/
@[expose] def thieleDenPoly {R : Type*} [CommRing R] {n : ℕ} (z d : Fin n → R) : R[X] :=
  (thieleContinuantPair z d).2

/-- Definitional projection of `thieleNumPoly` from `thieleContinuantPair`. -/
theorem thieleNumPoly_def {R : Type*} [CommRing R] {n : ℕ} (z d : Fin n → R) :
    thieleNumPoly z d = (thieleContinuantPair z d).1 := by rfl

/-- Definitional projection of `thieleDenPoly` from `thieleContinuantPair`. -/
theorem thieleDenPoly_def {R : Type*} [CommRing R] {n : ℕ} (z d : Fin n → R) :
    thieleDenPoly z d = (thieleContinuantPair z d).2 := by rfl

/-- Continuant numerator polynomial on `0` nodes is `0`. -/
@[simp, grind =] theorem thieleNumPoly_zero {R : Type*} [CommRing R] (z d : Fin 0 → R) :
    thieleNumPoly z d = 0 := by rfl

/-- Continuant denominator polynomial on `0` nodes is `1`. -/
@[simp, grind =] theorem thieleDenPoly_zero {R : Type*} [CommRing R] (z d : Fin 0 → R) :
    thieleDenPoly z d = 1 := by rfl

/-- Continuant numerator polynomial on `1` node is the constant polynomial `C (d 0)`. -/
@[simp, grind =] theorem thieleNumPoly_one {R : Type*} [CommRing R] (z d : Fin 1 → R) :
    thieleNumPoly z d = C (d 0) := by rfl

/-- Continuant denominator polynomial on `1` node is `1`. -/
@[simp, grind =] theorem thieleDenPoly_one {R : Type*} [CommRing R] (z d : Fin 1 → R) :
    thieleDenPoly z d = 1 := by rfl

/-- Top-down recurrence for `thieleNumPoly` on `n + 2` nodes in terms of its `Fin.succ` tail. -/
@[simp, grind =] theorem thieleNumPoly_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) :
    thieleNumPoly z d = C (d 0) * thieleNumPoly (z ∘ Fin.succ) (d ∘ Fin.succ) +
      (X - C (z 0)) * thieleDenPoly (z ∘ Fin.succ) (d ∘ Fin.succ) := by rfl

/-- Top-down recurrence identifying `thieleDenPoly` on `n + 2` nodes with the tail numerator. -/
@[simp, grind =] theorem thieleDenPoly_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) :
    thieleDenPoly z d = thieleNumPoly (z ∘ Fin.succ) (d ∘ Fin.succ) := by rfl

/-- Non-dependent specialization of `Fin.snoc_castSucc` on `Fin (n + 1) → α`. -/
theorem fin_snoc_castSucc {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) (i : Fin n) :
    (Fin.snoc v x : Fin (n + 1) → α) i.castSucc = v i := Fin.snoc_castSucc (α := fun _ => α) x v i

/-- Non-dependent specialization of `Fin.snoc_last` on `Fin (n + 1) → α`. -/
theorem fin_snoc_last {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) :
    (Fin.snoc v x : Fin (n + 1) → α) (Fin.last n) = x := Fin.snoc_last (α := fun _ => α) x v

/-- First entry `(Fin.snoc v x) 0 = v 0` when `v : Fin (n + 1) → α`. -/
theorem fin_snoc_zero {α : Type*} {n : ℕ} (v : Fin (n + 1) → α) (x : α) :
    (Fin.snoc v x : Fin (n + 2) → α) 0 = v 0 := fin_snoc_castSucc v x 0

private lemma fin_init_snoc {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) :
    Fin.init (Fin.snoc v x : Fin (n + 1) → α) = v :=
  Fin.init_snoc (α := fun _ => α) x v

private lemma snoc_comp_succ {α : Type*} {n : ℕ} (v : Fin (n + 1) → α) (x : α) :
    (Fin.snoc v x : Fin (n + 2) → α) ∘ Fin.succ = Fin.snoc (v ∘ Fin.succ) x := by
  ext i; refine Fin.lastCases ?_ ?_ i
  · change (Fin.snoc v x : Fin (n + 2) → α) (Fin.last (n + 1)) =
      (Fin.snoc (v ∘ Fin.succ) x : Fin (n + 1) → α) (Fin.last n)
    rw [fin_snoc_last, fin_snoc_last]
  · intro j
    change (Fin.snoc v x : Fin (n + 2) → α) j.succ.castSucc =
      (Fin.snoc (v ∘ Fin.succ) x : Fin (n + 1) → α) j.castSucc
    rw [fin_snoc_castSucc, fin_snoc_castSucc, Function.comp_apply]

private lemma init_comp_succ {α : Type*} {n : ℕ} (v : Fin (n + 2) → α) :
    (Fin.init v) ∘ Fin.succ = Fin.init (v ∘ Fin.succ) := by ext i; rfl

/-- Initialization step of the forward continuant recurrence when appending a second node-weight
pair `(z_last, d_last)` to a single-node Thiele interpolant. -/
theorem thieleNumPoly_snoc_one {R : Type*} [CommRing R] (z d : Fin 1 → R) (z_last d_last : R) :
    thieleNumPoly (Fin.snoc z z_last) (Fin.snoc d d_last) =
      C d_last * thieleNumPoly z d + (X - C (z 0)) := by
  have hd1 : ((Fin.snoc d d_last : Fin 2 → R) ∘ Fin.succ) 0 = d_last :=
    fin_snoc_last d d_last
  rw [thieleNumPoly_succ_succ, thieleNumPoly_one, thieleDenPoly_one, thieleNumPoly_one,
    fin_snoc_zero z z_last, fin_snoc_zero d d_last, hd1]
  ring

/-- Initialization step for `thieleDenPoly` when appending a second node-weight pair. -/
theorem thieleDenPoly_snoc_one {R : Type*} [CommRing R] (z d : Fin 1 → R) (z_last d_last : R) :
    thieleDenPoly (Fin.snoc z z_last) (Fin.snoc d d_last) = C d_last * thieleDenPoly z d := by
  have hd1 : ((Fin.snoc d d_last : Fin 2 → R) ∘ Fin.succ) 0 = d_last :=
    fin_snoc_last d d_last
  rw [thieleDenPoly_succ_succ, thieleNumPoly_one, thieleDenPoly_one, hd1, mul_one]

private theorem thieleContinuant_snoc_pair {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (z d : Fin (n + 2) → R) (z_last d_last : R),
      thieleNumPoly (Fin.snoc z z_last) (Fin.snoc d d_last) =
        C d_last * thieleNumPoly z d +
          (X - C (z (Fin.last (n + 1)))) * thieleNumPoly (Fin.init z) (Fin.init d) ∧
      thieleDenPoly (Fin.snoc z z_last) (Fin.snoc d d_last) =
        C d_last * thieleDenPoly z d +
          (X - C (z (Fin.last (n + 1)))) * thieleDenPoly (Fin.init z) (Fin.init d)
  | 0, z, d, z_last, d_last => by
      have hid0 : Fin.init d 0 = d 0 := rfl
      have hzs : (z ∘ Fin.succ) 0 = z (Fin.last 1) := rfl
      constructor
      · rw [thieleNumPoly_succ_succ (Fin.snoc z z_last) (Fin.snoc d d_last), snoc_comp_succ,
          snoc_comp_succ, thieleNumPoly_snoc_one, thieleDenPoly_snoc_one, thieleNumPoly_succ_succ,
          thieleDenPoly_one, thieleNumPoly_one, thieleNumPoly_one, fin_snoc_zero z z_last,
          fin_snoc_zero d d_last, hid0, hzs]
        ring
      · rw [thieleDenPoly_succ_succ (Fin.snoc z z_last) (Fin.snoc d d_last), snoc_comp_succ,
          snoc_comp_succ, thieleNumPoly_snoc_one, thieleDenPoly_succ_succ z d, thieleDenPoly_one,
          hzs]
        ring
  | n + 1, z, d, z_last, d_last => by
      obtain ⟨ihP, ihQ⟩ := thieleContinuant_snoc_pair (z ∘ Fin.succ) (d ∘ Fin.succ) z_last d_last
      have hiz0 : Fin.init z 0 = z 0 := rfl
      have hid0 : Fin.init d 0 = d 0 := rfl
      have hzlast : (z ∘ Fin.succ) (Fin.last (n + 1)) = z (Fin.last (n + 2)) := rfl
      constructor
      · rw [thieleNumPoly_succ_succ (Fin.snoc z z_last) (Fin.snoc d d_last), snoc_comp_succ,
          snoc_comp_succ, ihP, ihQ, ← init_comp_succ z, ← init_comp_succ d, fin_snoc_zero z z_last,
          fin_snoc_zero d d_last, hzlast, thieleNumPoly_succ_succ z d,
          thieleNumPoly_succ_succ (Fin.init z) (Fin.init d), hiz0, hid0]
        ring
      · rw [thieleDenPoly_succ_succ (Fin.snoc z z_last) (Fin.snoc d d_last), snoc_comp_succ,
          snoc_comp_succ, ihP, ← init_comp_succ z, ← init_comp_succ d, hzlast,
          thieleDenPoly_succ_succ z d, thieleDenPoly_succ_succ (Fin.init z) (Fin.init d)]

/-- Forward Wallis–Euler three-term polynomial recurrence for `thieleNumPoly` when appending a new
node-weight pair `(z_last, d_last)` at the right end via `Fin.snoc`. -/
theorem thieleNumPoly_snoc {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) (z_last d_last : R) :
    thieleNumPoly (Fin.snoc z z_last) (Fin.snoc d d_last) =
      C d_last * thieleNumPoly z d +
        (X - C (z (Fin.last (n + 1)))) * thieleNumPoly (Fin.init z) (Fin.init d) :=
  (thieleContinuant_snoc_pair z d z_last d_last).1

/-- Forward Wallis–Euler three-term polynomial recurrence for `thieleDenPoly` when appending a new
node-weight pair `(z_last, d_last)` at the right end via `Fin.snoc`. -/
theorem thieleDenPoly_snoc {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) (z_last d_last : R) :
    thieleDenPoly (Fin.snoc z z_last) (Fin.snoc d d_last) =
      C d_last * thieleDenPoly z d +
        (X - C (z (Fin.last (n + 1)))) * thieleDenPoly (Fin.init z) (Fin.init d) :=
  (thieleContinuant_snoc_pair z d z_last d_last).2

/-! ### 2. Continued-Fraction Representation in `RatFunc K` and Pointwise Quotient Identity -/

/-- Finite Thiele continued fraction valued in `RatFunc K`, defined directly by the
continued-fraction recurrence. -/
def thieleRatFunc {K : Type*} [Field K] : ∀ {n : ℕ}, (Fin n → K) → (Fin n → K) → RatFunc K
  | 0, _, _ => 0
  | 1, _, d => RatFunc.C (d 0)
  | _ + 2, z, d =>
      RatFunc.C (d 0) + (RatFunc.X - RatFunc.C (z 0)) / thieleRatFunc (z ∘ Fin.succ) (d ∘ Fin.succ)

/-- Rational Thiele continued fraction on `0` nodes is `0`. -/
@[simp, grind =] theorem thieleRatFunc_zero {K : Type*} [Field K] (z d : Fin 0 → K) :
    thieleRatFunc z d = 0 := by rfl

/-- Rational Thiele continued fraction on `1` node is the constant `RatFunc.C (d 0)`. -/
@[simp, grind =] theorem thieleRatFunc_one {K : Type*} [Field K] (z d : Fin 1 → K) :
    thieleRatFunc z d = RatFunc.C (d 0) := by rfl

/-- Top-down continued-fraction unfolding of `thieleRatFunc` on `n + 2` nodes. -/
@[simp, grind =] theorem thieleRatFunc_succ_succ {K : Type*} [Field K] {n : ℕ}
    (z d : Fin (n + 2) → K) :
    thieleRatFunc z d = RatFunc.C (d 0) +
      (RatFunc.X - RatFunc.C (z 0)) / thieleRatFunc (z ∘ Fin.succ) (d ∘ Fin.succ) := by rfl

/-- Nonvanishing of all partial denominator continuant polynomials along the tails of a Thiele
continued fraction. -/
def HasNonzeroThieleTails {R : Type*} [CommRing R] : ∀ {n : ℕ}, (Fin n → R) → (Fin n → R) → Prop
  | 0, _, _ => True
  | 1, _, _ => True
  | _ + 2, z, d => thieleDenPoly z d ≠ 0 ∧ HasNonzeroThieleTails (z ∘ Fin.succ) (d ∘ Fin.succ)

/-- On `0` nodes, `HasNonzeroThieleTails` holds trivially. -/
@[simp, grind =] theorem hasNonzeroThieleTails_zero {R : Type*} [CommRing R] (z d : Fin 0 → R) :
    HasNonzeroThieleTails z d ↔ True := by rfl

/-- On `1` node, `HasNonzeroThieleTails` holds trivially. -/
@[simp, grind =] theorem hasNonzeroThieleTails_one {R : Type*} [CommRing R] (z d : Fin 1 → R) :
    HasNonzeroThieleTails z d ↔ True := by rfl

/-- Recursive unfolding of `HasNonzeroThieleTails` on `n + 2` nodes. -/
@[simp, grind =] theorem hasNonzeroThieleTails_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) :
    HasNonzeroThieleTails z d ↔
      thieleDenPoly z d ≠ 0 ∧ HasNonzeroThieleTails (z ∘ Fin.succ) (d ∘ Fin.succ) := by rfl

/-- `HasNonzeroThieleTails z d` implies that the top-level denominator `thieleDenPoly z d` is
nonzero over any nontrivial commutative ring. -/
theorem HasNonzeroThieleTails.thieleDenPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ {n : ℕ} {z d : Fin n → R}, HasNonzeroThieleTails z d → thieleDenPoly z d ≠ 0
  | 0, _, _, _ => one_ne_zero
  | 1, _, _, _ => one_ne_zero
  | _ + 2, _, _, h => h.1

/-- Coprimality of `(thieleNumPoly z d, thieleDenPoly z d)` over a field implies that every tail
denominator polynomial is nonzero (`HasNonzeroThieleTails z d`). -/
theorem HasNonzeroThieleTails.of_isCoprime {K : Type*} [Field K] :
    ∀ {n : ℕ} {z d : Fin n → K},
      IsCoprime (thieleNumPoly z d) (thieleDenPoly z d) → HasNonzeroThieleTails z d
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | _ + 2, z, d, hcop => by
      have hQ : thieleDenPoly z d ≠ 0 := fun hzero => by
        have hP : thieleNumPoly z d =
            (X - C (z 0)) * thieleDenPoly (z ∘ Fin.succ) (d ∘ Fin.succ) := by
          rw [thieleNumPoly_succ_succ, ← thieleDenPoly_succ_succ, hzero, mul_zero, zero_add]
        rw [hzero, isCoprime_zero_right, hP] at hcop
        exact Polynomial.not_isUnit_X_sub_C (z 0) (isUnit_of_mul_isUnit_left hcop)
      rcases hcop with ⟨u, v, huv⟩
      refine ⟨hQ, HasNonzeroThieleTails.of_isCoprime ⟨u * C (d 0) + v, u * (X - C (z 0)), ?_⟩⟩
      rw [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ] at huv
      linear_combination huv

/-- Whenever all partial continuant denominators are nonzero (`HasNonzeroThieleTails z d`),
`thieleRatFunc z d` equals `algebraMap (thieleNumPoly z d) / algebraMap (thieleDenPoly z d)`. -/
theorem thieleRatFunc_eq_algebraMap_div {K : Type*} [Field K] :
    ∀ {n : ℕ} (z d : Fin n → K), HasNonzeroThieleTails z d →
      thieleRatFunc z d =
        algebraMap K[X] (RatFunc K) (thieleNumPoly z d) /
          algebraMap K[X] (RatFunc K) (thieleDenPoly z d)
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp [← RatFunc.algebraMap_C]
  | _ + 2, z, d, ⟨hQ, htail⟩ => by
      rw [thieleRatFunc_succ_succ, thieleRatFunc_eq_algebraMap_div (z ∘ Fin.succ) (d ∘ Fin.succ)
        htail, ← thieleDenPoly_succ_succ, ← RatFunc.algebraMap_C (d 0), ← RatFunc.algebraMap_X,
        ← RatFunc.algebraMap_C (z 0), ← map_sub, div_div_eq_mul_div,
        add_div' _ _ _ (RatFunc.algebraMap_ne_zero hQ), thieleNumPoly_succ_succ,
        ← thieleDenPoly_succ_succ, map_add, map_mul, map_mul,
        mul_comm (algebraMap K[X] (RatFunc K) (C (d 0)))]

/-- For coprime `(thieleNumPoly z d, thieleDenPoly z d)`, `thieleRatFunc z d` equals the fraction
of continuant polynomials. -/
theorem thieleRatFunc_eq_algebraMap_div_of_isCoprime {K : Type*} [Field K] {n : ℕ}
    (z d : Fin n → K) (hcop : IsCoprime (thieleNumPoly z d) (thieleDenPoly z d)) :
    thieleRatFunc z d =
      algebraMap K[X] (RatFunc K) (thieleNumPoly z d) /
        algebraMap K[X] (RatFunc K) (thieleDenPoly z d) :=
  thieleRatFunc_eq_algebraMap_div z d (HasNonzeroThieleTails.of_isCoprime hcop)

/-- Wherever all tail continuant denominators are nonzero (`HasNonzeroThieleTails z d`) and
`thieleDenPoly z d` does not vanish at `x`, `RatFunc.eval` of `thieleRatFunc z d` at `x` equals the
quotient of continuant polynomial evaluations. -/
theorem ratFunc_eval_thieleRatFunc_eq_div {K : Type*} [Field K] {n : ℕ}
    (z d : Fin n → K) (htails : HasNonzeroThieleTails z d) {x : K}
    (hden : (thieleDenPoly z d).eval x ≠ 0) :
    RatFunc.eval (RingHom.id K) x (thieleRatFunc z d) =
      (thieleNumPoly z d).eval x / (thieleDenPoly z d).eval x := by
  let P := thieleNumPoly z d
  let Q := thieleDenPoly z d
  let r := thieleRatFunc z d
  have hQ : Q ≠ 0 := htails.thieleDenPoly_ne_zero
  have hr_eq : r = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    thieleRatFunc_eq_algebraMap_div z d htails
  have hdvd : r.denom ∣ Q := hr_eq ▸ RatFunc.denom_div_dvd P Q
  have hrden_ne : r.denom.eval x ≠ 0 := fun h0 =>
    hden (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0)
  have hmul : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr hr_eq
  have heval_mul : r.num.eval x * Q.eval x = P.eval x * r.denom.eval x := by
    simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval x) hmul
  change r.num.eval x / r.denom.eval x = P.eval x / Q.eval x
  exact (div_eq_div_iff hrden_ne hden).mpr heval_mul

/-- Pointwise nonvanishing of all partial denominators of the Thiele continued fraction at `x`. -/
def HasNonvanishingPartialDenoms {R : Type*} [CommRing R] :
    ∀ {n : ℕ}, (Fin n → R) → (Fin n → R) → R → Prop
  | 0, _, _, _ => True
  | 1, _, _, _ => True
  | _ + 2, z, d, x =>
      (thieleDenPoly z d).eval x ≠ 0 ∧ HasNonvanishingPartialDenoms (z ∘ Fin.succ) (d ∘ Fin.succ) x

/-- On `0` nodes, `HasNonvanishingPartialDenoms` holds trivially at every point `x`. -/
@[simp, grind =] theorem hasNonvanishingPartialDenoms_zero {R : Type*} [CommRing R]
    (z d : Fin 0 → R) (x : R) : HasNonvanishingPartialDenoms z d x ↔ True := by rfl

/-- On `1` node, `HasNonvanishingPartialDenoms` holds trivially at every point `x`. -/
@[simp, grind =] theorem hasNonvanishingPartialDenoms_one {R : Type*} [CommRing R]
    (z d : Fin 1 → R) (x : R) : HasNonvanishingPartialDenoms z d x ↔ True := by rfl

/-- Recursive unfolding of `HasNonvanishingPartialDenoms` on `n + 2` nodes. -/
@[simp, grind =] theorem hasNonvanishingPartialDenoms_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (z d : Fin (n + 2) → R) (x : R) :
    HasNonvanishingPartialDenoms z d x ↔
      (thieleDenPoly z d).eval x ≠ 0 ∧
        HasNonvanishingPartialDenoms (z ∘ Fin.succ) (d ∘ Fin.succ) x := by rfl

/-- `HasNonvanishingPartialDenoms z d x` implies `(thieleDenPoly z d).eval x ≠ 0` over any
nontrivial commutative ring. -/
theorem HasNonvanishingPartialDenoms.eval_thieleDenPoly_ne_zero
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ {n : ℕ} {z d : Fin n → R} {x : R},
      HasNonvanishingPartialDenoms z d x → (thieleDenPoly z d).eval x ≠ 0
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | _ + 2, _, _, _, h => h.1

/-- At any point `x : K` where every partial continuant denominator is nonzero, `thieleEval z d x`
equals `(thieleNumPoly z d).eval x / (thieleDenPoly z d).eval x`. -/
theorem thieleEval_eq_poly_div {K : Type*} [Field K] :
    ∀ {n : ℕ} (z d : Fin n → K) (x : K), HasNonvanishingPartialDenoms z d x →
      thieleEval z d x = (thieleNumPoly z d).eval x / (thieleDenPoly z d).eval x
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | _ + 2, z, d, x, ⟨hQ, htail⟩ => by
      rw [thieleEval_succ_succ, thieleEval_eq_poly_div (z ∘ Fin.succ) (d ∘ Fin.succ) x htail,
        ← thieleDenPoly_succ_succ, div_div_eq_mul_div, add_div' _ _ _ hQ, thieleNumPoly_succ_succ,
        ← thieleDenPoly_succ_succ]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, mul_comm (d 0)]

/-- Equivalence between nonvanishing of continuant tail polynomials at `x` and nonvanishing of the
continued-fraction partial denominators `thieleEval` along all tails at `x`. -/
theorem hasNonvanishingPartialDenoms_succ_succ_iff_thieleEval {K : Type*} [Field K] {n : ℕ}
    (z d : Fin (n + 2) → K) (x : K) :
    HasNonvanishingPartialDenoms z d x ↔
      thieleEval (z ∘ Fin.succ) (d ∘ Fin.succ) x ≠ 0 ∧
        HasNonvanishingPartialDenoms (z ∘ Fin.succ) (d ∘ Fin.succ) x := by
  rw [hasNonvanishingPartialDenoms_succ_succ]
  refine and_congr_left fun htail => ?_
  rw [thieleEval_eq_poly_div (z ∘ Fin.succ) (d ∘ Fin.succ) x htail, ← thieleDenPoly_succ_succ]
  exact (div_ne_zero_iff.trans (and_iff_left htail.eval_thieleDenPoly_ne_zero)).symm

/-! ### 3. Inverse-Difference Weight Iteration and Prefix Stability -/

private def thieleIterAux {K : Type*} [Field K] (z_new y_new : K) :
    ∀ {m : ℕ}, (Fin m → K) → (Fin m → K) → ∀ k : ℕ, k ≤ m → K
  | _, _, _, 0, _ => y_new
  | m, z_prev, d_prev, k + 1, hk =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      (z_new - z_prev ⟨k, hk'⟩) /
        (thieleIterAux z_new y_new z_prev d_prev k (Nat.le_of_lt hk') - d_prev ⟨k, hk'⟩)

/-- Auxiliary inverse-difference iteration computing $u_0, \ldots, u_m$ for `(z_new, y_new)` given
previous nodes `z_prev` and weights `d_prev`: $u_0 = y_{\mathrm{new}}$ and
$u_{k+1} = (z_{\mathrm{new}} - z_k) / (u_k - d_k)$. -/
def thieleIter {K : Type*} [Field K] (z_new y_new : K) {m : ℕ}
    (z_prev d_prev : Fin m → K) (i : Fin (m + 1)) : K :=
  thieleIterAux z_new y_new z_prev d_prev i.1 (Nat.le_of_lt_succ i.2)

/-- Initial iterate `thieleIter z_new y_new z_prev d_prev 0 = y_new`. -/
@[simp, grind =] theorem thieleIter_zero {K : Type*} [Field K] (z_new y_new : K) {m : ℕ}
    (z_prev d_prev : Fin m → K) : thieleIter z_new y_new z_prev d_prev 0 = y_new := by rfl

/-- Step equation `u_{k+1} = (z_new - z_k) / (u_k - d_k)` for `thieleIter`. -/
@[simp, grind =] theorem thieleIter_succ {K : Type*} [Field K] (z_new y_new : K) {m : ℕ}
    (z_prev d_prev : Fin m → K) (k : Fin m) :
    thieleIter z_new y_new z_prev d_prev k.succ =
      (z_new - z_prev k) / (thieleIter z_new y_new z_prev d_prev k.castSucc - d_prev k) := by rfl

/-- Tail-shift identity for `thieleIter` when peeling off `(z_prev 0, d_prev 0)`. -/
theorem thieleIter_succ_tail {K : Type*} [Field K] (z_new y_new : K) {m : ℕ}
    (z_prev d_prev : Fin (m + 1) → K) (i : Fin (m + 1)) :
    thieleIter z_new y_new z_prev d_prev i.succ =
      thieleIter z_new ((z_new - z_prev 0) / (y_new - d_prev 0))
        (z_prev ∘ Fin.succ) (d_prev ∘ Fin.succ) i := by
  induction i using Fin.induction with
  | zero => rw [thieleIter_succ, Fin.castSucc_zero, thieleIter_zero, thieleIter_zero]
  | succ k ih =>
      rw [thieleIter_succ, thieleIter_succ]
      change (z_new - z_prev k.succ) /
          (thieleIter z_new y_new z_prev d_prev k.castSucc.succ - d_prev k.succ) = _
      rw [ih]; rfl

/-- Closed-form three-step inverse-difference formula `thieleIter z_new y_new z d (Fin.last 3)`
given three prior node-weight pairs. -/
theorem thieleIter_three_last {K : Type*} [Field K] (z_new y_new : K) (z d : Fin 3 → K) :
    thieleIter z_new y_new z d (Fin.last 3) =
      (z_new - z 2) / ((z_new - z 1) / ((z_new - z 0) / (y_new - d 0) - d 1) - d 2) := by
  have h3 : (Fin.last 3 : Fin 4) = (2 : Fin 3).succ := rfl
  have h2 : (2 : Fin 3).castSucc = (1 : Fin 3).succ := rfl
  have h1 : (1 : Fin 3).castSucc = (0 : Fin 3).succ := rfl
  rw [h3, thieleIter_succ, h2, thieleIter_succ, h1, thieleIter_succ, Fin.castSucc_zero,
    thieleIter_zero]

/-- Inductive Thiele weight vector `d : Fin n → K` determined by prescribed target values `y` at
nodes `z`. -/
def thieleWeightsOfValues {K : Type*} [Field K] :
    ∀ {n : ℕ}, (Fin n → K) → (Fin n → K) → Fin n → K
  | 0, _, _ => Fin.elim0
  | m + 1, y, z =>
      let d_prev := thieleWeightsOfValues (Fin.init y) (Fin.init z)
      Fin.snoc d_prev
        (thieleIter (z (Fin.last m)) (y (Fin.last m)) (Fin.init z) d_prev (Fin.last m))

/-- Inductive Thiele weight vector `d : Fin n → K` for `f : K → K` at nodes `z : Fin n → K`. -/
@[expose] def thieleWeights {K : Type*} [Field K] (f : K → K) {n : ℕ} (z : Fin n → K) : Fin n → K :=
  thieleWeightsOfValues (f ∘ z) z

/-- Definitional unfolding of `thieleWeights` in terms of `thieleWeightsOfValues`. -/
theorem thieleWeights_def {K : Type*} [Field K] (f : K → K) {n : ℕ} (z : Fin n → K) :
    thieleWeights f z = thieleWeightsOfValues (f ∘ z) z := by rfl

/-- Appending `(y_new, z_new)` via `Fin.snoc` appends a single `thieleIter` weight to
`thieleWeightsOfValues y z`. -/
@[simp, grind =] theorem thieleWeightsOfValues_snoc {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (y_new z_new : K) :
    thieleWeightsOfValues (Fin.snoc y y_new) (Fin.snoc z z_new) =
      Fin.snoc (thieleWeightsOfValues y z)
        (thieleIter z_new y_new z (thieleWeightsOfValues y z) (Fin.last n)) := by
  dsimp [thieleWeightsOfValues]
  rw [fin_init_snoc y y_new, fin_init_snoc z z_new, fin_snoc_last y y_new, fin_snoc_last z z_new]

/-- Prefix stability of `thieleWeightsOfValues` on the initial `n` indices upon `Fin.snoc`. -/
@[simp, grind =] theorem thieleWeightsOfValues_snoc_castSucc {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (y_new z_new : K) (i : Fin n) :
    thieleWeightsOfValues (Fin.snoc y y_new) (Fin.snoc z z_new) i.castSucc =
      thieleWeightsOfValues y z i := by rw [thieleWeightsOfValues_snoc, fin_snoc_castSucc]

/-- Formula for the final weight of `thieleWeightsOfValues` upon appending `(y_new, z_new)`. -/
@[simp, grind =] theorem thieleWeightsOfValues_snoc_last {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (y_new z_new : K) :
    thieleWeightsOfValues (Fin.snoc y y_new) (Fin.snoc z z_new) (Fin.last n) =
      thieleIter z_new y_new z (thieleWeightsOfValues y z) (Fin.last n) := by
  rw [thieleWeightsOfValues_snoc, fin_snoc_last]

/-- Appending a new node `z_new` via `Fin.snoc` updates `thieleWeights f` by appending the single
`n`-step `thieleIter` value and keeping all `n` prior weights intact. -/
theorem thieleWeights_snoc {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (z_new : K) :
    thieleWeights f (Fin.snoc z z_new) =
      Fin.snoc (thieleWeights f z)
        (thieleIter z_new (f z_new) z (thieleWeights f z) (Fin.last n)) := by
  have hcomp : f ∘ (Fin.snoc z z_new : Fin (n + 1) → K) = Fin.snoc (f ∘ z) (f z_new) := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  rw [thieleWeights, hcomp, thieleWeightsOfValues_snoc, ← thieleWeights]

/-- Prefix stability of `thieleWeights` on the initial `n` indices when appending `z_new`. -/
@[simp, grind =] theorem thieleWeights_snoc_castSucc {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (z_new : K) (i : Fin n) :
    thieleWeights f (Fin.snoc z z_new) i.castSucc = thieleWeights f z i := by
  rw [thieleWeights_snoc, fin_snoc_castSucc]

/-- Formula for the newly appended weight `thieleWeights f (Fin.snoc z z_new) (Fin.last n)`. -/
@[simp, grind =] theorem thieleWeights_snoc_last {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (z_new : K) :
    thieleWeights f (Fin.snoc z z_new) (Fin.last n) =
      thieleIter z_new (f z_new) z (thieleWeights f z) (Fin.last n) := by
  rw [thieleWeights_snoc, fin_snoc_last]

/-- General prefix-restriction stability for `thieleWeightsOfValues`. -/
theorem thieleWeightsOfValues_take {K : Type*} [Field K] :
    ∀ {n m : ℕ} (h : m ≤ n) (y z : Fin n → K) (i : Fin m),
      thieleWeightsOfValues y z ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ =
        thieleWeightsOfValues
          (fun k : Fin m => y ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩)
          (fun k : Fin m => z ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩) i
  | 0, m, h, _, _, i => by
      obtain rfl := Nat.eq_zero_of_le_zero h
      exact Fin.elim0 i
  | n' + 1, m, h, y, z, i => by
      rcases Nat.of_le_succ h with hlt | rfl
      · have hy : y = Fin.snoc (Fin.init y) (y (Fin.last n')) := (Fin.snoc_init_self y).symm
        have hz : z = Fin.snoc (Fin.init z) (z (Fin.last n')) := (Fin.snoc_init_self z).symm
        have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ : Fin (n' + 1)) =
            (⟨i.1, Nat.lt_of_lt_of_le i.2 hlt⟩ : Fin n').castSucc := rfl
        conv_lhs => rw [hy, hz, hcast, thieleWeightsOfValues_snoc_castSucc]
        exact thieleWeightsOfValues_take hlt (Fin.init y) (Fin.init z) i
      · rfl

/-- General prefix-restriction stability for `thieleWeights f z`. -/
theorem thieleWeights_take {K : Type*} [Field K] (f : K → K) {n m : ℕ} (h : m ≤ n)
    (z : Fin n → K) (i : Fin m) :
    thieleWeights f z ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ =
      thieleWeights f (fun k : Fin m => z ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩) i :=
  thieleWeightsOfValues_take h (f ∘ z) z i

/-- The initial weight `thieleWeightsOfValues y z 0` equals `y 0`. -/
@[simp, grind =] theorem thieleWeightsOfValues_zero_apply {K : Type*} [Field K] {n : ℕ}
    (y z : Fin (n + 1) → K) : thieleWeightsOfValues y z 0 = y 0 :=
  (thieleWeightsOfValues_take (Nat.succ_le_succ (Nat.zero_le n)) y z (0 : Fin 1)).trans
    (fin_snoc_last Fin.elim0 (y 0))

/-- The initial weight `thieleWeights f z 0` equals `f (z 0)`. -/
@[simp, grind =] theorem thieleWeights_zero_apply {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) : thieleWeights f z 0 = f (z 0) :=
  thieleWeightsOfValues_zero_apply (f ∘ z) z

/-- Tail-peeling identity for `thieleWeightsOfValues`: the tail weights `(d 1, ..., d n)` equal
`thieleWeightsOfValues` for the first-order inverse differences `(z_{i+1} - z_0) / (y_{i+1} - y_0)`
on the tail nodes `z ∘ Fin.succ`. -/
theorem thieleWeightsOfValues_comp_succ {K : Type*} [Field K] :
    ∀ {n : ℕ} (y z : Fin (n + 1) → K),
      thieleWeightsOfValues y z ∘ Fin.succ =
        thieleWeightsOfValues (fun i : Fin n => (z i.succ - z 0) / (y i.succ - y 0))
          (z ∘ Fin.succ)
  | 0, _, _ => by ext i; exact Fin.elim0 i
  | m + 1, y, z => by
      have ih := thieleWeightsOfValues_comp_succ (Fin.init y) (Fin.init z)
      have hz0 : Fin.init z 0 = z 0 := rfl
      have hy0 : Fin.init y 0 = y 0 := rfl
      have hd0 := thieleWeightsOfValues_zero_apply (Fin.init y) (Fin.init z)
      have hy'_snoc : (fun i : Fin (m + 1) => (z i.succ - z 0) / (y i.succ - y 0)) =
          Fin.snoc (fun i : Fin m =>
            (Fin.init z i.succ - Fin.init z 0) / (Fin.init y i.succ - Fin.init y 0))
            ((z (Fin.last (m + 1)) - z 0) / (y (Fin.last (m + 1)) - y 0)) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
      have hzs_snoc : z ∘ Fin.succ = Fin.snoc (Fin.init z ∘ Fin.succ) (z (Fin.last (m + 1))) := by
        conv_lhs => rw [← Fin.snoc_init_self z]
        exact snoc_comp_succ (Fin.init z) (z (Fin.last (m + 1)))
      have hlhs : thieleWeightsOfValues y z ∘ Fin.succ =
          Fin.snoc (thieleWeightsOfValues (Fin.init y) (Fin.init z) ∘ Fin.succ)
            (thieleIter (z (Fin.last (m + 1))) (y (Fin.last (m + 1))) (Fin.init z)
              (thieleWeightsOfValues (Fin.init y) (Fin.init z)) (Fin.last (m + 1))) :=
        snoc_comp_succ _ _
      have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [hlhs, ih, hy'_snoc, hzs_snoc, thieleWeightsOfValues_snoc]
      congr 1
      rw [hlast, thieleIter_succ_tail, ih, hz0, hd0, hy0]

/-! ### 4. Exact Thiele Interpolation and Unattainable-Point Sharpness -/

/-- Prefix non-breakdown condition for the inverse-difference weight iteration up through node
index `j` for prescribed values `y` and nodes `z`: for every `i ≤ j` and every `k < i`, the
inverse-difference denominator `u_k - d_k` computed from the prefix weights is nonzero. -/
@[expose]
def IsNonDegenerateThieleStepValues {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (j : Fin n) : Prop :=
  ∀ i : Fin n, i ≤ j →
    let z_prev : Fin i.1 → K := fun k => z ⟨k.1, Nat.lt_trans k.2 i.2⟩
    let y_prev : Fin i.1 → K := fun k => y ⟨k.1, Nat.lt_trans k.2 i.2⟩
    let d_prev : Fin i.1 → K := thieleWeightsOfValues y_prev z_prev
    ∀ k : Fin i.1, thieleIter (z i) (y i) z_prev d_prev k.castSucc - d_prev k ≠ 0

/-- Characterization of `IsNonDegenerateThieleStepValues` in terms of the full weight vector
`thieleWeightsOfValues y z` via prefix stability. -/
theorem isNonDegenerateThieleStepValues_iff {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (j : Fin n) :
    IsNonDegenerateThieleStepValues y z j ↔
      ∀ i : Fin n, i ≤ j → ∀ k : Fin i.1,
        thieleIter (z i) (y i)
            (fun m : Fin i.1 => z ⟨m.1, Nat.lt_trans m.2 i.2⟩)
            (fun m : Fin i.1 => thieleWeightsOfValues y z ⟨m.1, Nat.lt_trans m.2 i.2⟩) k.castSucc -
          thieleWeightsOfValues y z ⟨k.1, Nat.lt_trans k.2 i.2⟩ ≠ 0 := by
  refine forall₂_congr fun i _ => ?_
  have hd : (fun m : Fin i.1 => thieleWeightsOfValues y z ⟨m.1, Nat.lt_trans m.2 i.2⟩) =
      thieleWeightsOfValues
        (fun m : Fin i.1 => y ⟨m.1, Nat.lt_trans m.2 i.2⟩)
        (fun m : Fin i.1 => z ⟨m.1, Nat.lt_trans m.2 i.2⟩) := by
    ext m
    exact thieleWeightsOfValues_take (Nat.le_of_lt i.2) y z m
  refine forall_congr' fun k => ?_
  have hk : thieleWeightsOfValues y z ⟨k.1, Nat.lt_trans k.2 i.2⟩ =
      thieleWeightsOfValues
        (fun m : Fin i.1 => y ⟨m.1, Nat.lt_trans m.2 i.2⟩)
        (fun m : Fin i.1 => z ⟨m.1, Nat.lt_trans m.2 i.2⟩) k :=
    congrFun hd k
  rw [hd, hk]

/-- Prefix non-breakdown condition for the inverse-difference weight iteration up through node
index `j` for `f` and nodes `z`. -/
@[expose]
def IsNonDegenerateThieleStep {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (j : Fin n) : Prop :=
  IsNonDegenerateThieleStepValues (f ∘ z) z j

/-- Characterization of `IsNonDegenerateThieleStep` in terms of `thieleWeights`. -/
theorem isNonDegenerateThieleStep_iff {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (j : Fin n) :
    IsNonDegenerateThieleStep f z j ↔
      ∀ i : Fin n, i ≤ j → ∀ k : Fin i.1,
        thieleIter (z i) (f (z i))
            (fun m : Fin i.1 => z ⟨m.1, Nat.lt_trans m.2 i.2⟩)
            (fun m : Fin i.1 => thieleWeights f z ⟨m.1, Nat.lt_trans m.2 i.2⟩) k.castSucc -
          thieleWeights f z ⟨k.1, Nat.lt_trans k.2 i.2⟩ ≠ 0 :=
  isNonDegenerateThieleStepValues_iff (f ∘ z) z j

/-- Prefix non-degeneracy of inverse-difference steps is downward closed in the node index. -/
theorem isNonDegenerateThieleStepValues_mono {K : Type*} [Field K] {n : ℕ}
    {y z : Fin n → K} {i j : Fin n} (hij : i ≤ j)
    (hj : IsNonDegenerateThieleStepValues y z j) :
    IsNonDegenerateThieleStepValues y z i :=
  fun r hr => hj r (le_trans hr hij)

/-- Prefix non-degeneracy of inverse-difference steps for `f` is downward closed in the node
index. -/
theorem isNonDegenerateThieleStep_mono {K : Type*} [Field K] {f : K → K} {n : ℕ}
    {z : Fin n → K} {i j : Fin n} (hij : i ≤ j)
    (hj : IsNonDegenerateThieleStep f z j) :
    IsNonDegenerateThieleStep f z i :=
  isNonDegenerateThieleStepValues_mono hij hj

/-- Prefix non-degeneracy at the final node `Fin.last n` is equivalent to non-degeneracy at every
node `j : Fin (n + 1)`. -/
theorem isNonDegenerateThieleStepValues_last_iff {K : Type*} [Field K] {n : ℕ}
    (y z : Fin (n + 1) → K) :
    IsNonDegenerateThieleStepValues y z (Fin.last n) ↔
      ∀ j : Fin (n + 1), IsNonDegenerateThieleStepValues y z j :=
  ⟨fun h j => isNonDegenerateThieleStepValues_mono (Fin.le_last j) h, fun h => h (Fin.last n)⟩

/-- Prefix non-degeneracy for `f` at the final node `Fin.last n` is equivalent to non-degeneracy at
every node `j : Fin (n + 1)`. -/
theorem isNonDegenerateThieleStep_last_iff {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) :
    IsNonDegenerateThieleStep f z (Fin.last n) ↔
      ∀ j : Fin (n + 1), IsNonDegenerateThieleStep f z j :=
  isNonDegenerateThieleStepValues_last_iff (f ∘ z) z

/-- At the initial node `0`, `IsNonDegenerateThieleStepValues` holds vacuously. -/
@[simp]
theorem isNonDegenerateThieleStepValues_zero {K : Type*} [Field K] {n : ℕ}
    (y z : Fin (n + 1) → K) :
    IsNonDegenerateThieleStepValues y z 0 := by
  rw [isNonDegenerateThieleStepValues_iff]
  intro i hi k
  have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
  subst hi0
  exact Fin.elim0 k

/-- At the initial node `0`, `IsNonDegenerateThieleStep` holds vacuously. -/
@[simp]
theorem isNonDegenerateThieleStep_zero {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) :
    IsNonDegenerateThieleStep f z 0 :=
  isNonDegenerateThieleStepValues_zero (f ∘ z) z

/-- Tail decomposition of `IsNonDegenerateThieleStepValues` at a successor node `i.succ`. -/
theorem isNonDegenerateThieleStepValues_succ_iff {K : Type*} [Field K] {n : ℕ}
    (y z : Fin (n + 1) → K) (i : Fin n) :
    IsNonDegenerateThieleStepValues y z i.succ ↔
      (∀ m : Fin n, m ≤ i → y m.succ - y 0 ≠ 0) ∧
        IsNonDegenerateThieleStepValues
          (fun m : Fin n => (z m.succ - z 0) / (y m.succ - y 0)) (z ∘ Fin.succ) i := by
  let y' : Fin n → K := fun m => (z m.succ - z 0) / (y m.succ - y 0)
  rw [isNonDegenerateThieleStepValues_iff, isNonDegenerateThieleStepValues_iff]
  have hstep : ∀ (m : Fin n) (s : Fin m.1),
      thieleIter (z m.succ) (y m.succ)
          (fun t : Fin (m.1 + 1) => z ⟨t.1, Nat.lt_trans t.2 m.succ.2⟩)
          (fun t : Fin (m.1 + 1) => thieleWeightsOfValues y z ⟨t.1, Nat.lt_trans t.2 m.succ.2⟩)
          s.succ.castSucc -
        thieleWeightsOfValues y z ⟨s.succ.1, Nat.lt_trans s.succ.2 m.succ.2⟩ =
      thieleIter ((z ∘ Fin.succ) m) (y' m)
          (fun t : Fin m.1 => (z ∘ Fin.succ) ⟨t.1, Nat.lt_trans t.2 m.2⟩)
          (fun t : Fin m.1 => thieleWeightsOfValues y' (z ∘ Fin.succ) ⟨t.1, Nat.lt_trans t.2 m.2⟩)
          s.castSucc -
        thieleWeightsOfValues y' (z ∘ Fin.succ) ⟨s.1, Nat.lt_trans s.2 m.2⟩ := by
    intro m s
    let z_prev : Fin (m.1 + 1) → K := fun t => z ⟨t.1, Nat.lt_trans t.2 m.succ.2⟩
    let d_prev : Fin (m.1 + 1) → K :=
      fun t => thieleWeightsOfValues y z ⟨t.1, Nat.lt_trans t.2 m.succ.2⟩
    have hz0 : z_prev 0 = z 0 := rfl
    have hd0 : d_prev 0 = y 0 := thieleWeightsOfValues_zero_apply y z
    have hz_tail : z_prev ∘ Fin.succ =
        fun t : Fin m.1 => (z ∘ Fin.succ) ⟨t.1, Nat.lt_trans t.2 m.2⟩ := rfl
    have hd_tail : d_prev ∘ Fin.succ =
        fun t : Fin m.1 =>
          thieleWeightsOfValues y' (z ∘ Fin.succ) ⟨t.1, Nat.lt_trans t.2 m.2⟩ := by
      ext t
      change (thieleWeightsOfValues y z ∘ Fin.succ) ⟨t.1, Nat.lt_trans t.2 m.2⟩ = _
      rw [thieleWeightsOfValues_comp_succ]
    have hcast : (s.succ : Fin (m.1 + 1)).castSucc = s.castSucc.succ := rfl
    have hd_s : d_prev s.succ = (d_prev ∘ Fin.succ) s := rfl
    change thieleIter (z m.succ) (y m.succ) z_prev d_prev s.succ.castSucc - d_prev s.succ = _
    rw [hcast, thieleIter_succ_tail, hz0, hd0, hd_s, hz_tail, hd_tail]
    rfl
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm s => ?_⟩
    · have h0 := h m.succ (Fin.succ_le_succ_iff.mpr hm) (0 : Fin (m.1 + 1))
      simpa [thieleWeightsOfValues_zero_apply] using h0
    · exact (hstep m s).symm.trans_ne (h m.succ (Fin.succ_le_succ_iff.mpr hm) s.succ)
  · rintro ⟨h0, htail⟩ r hr k
    cases r using Fin.cases with
    | zero => exact Fin.elim0 k
    | succ m =>
      have hmi : m ≤ i := Fin.succ_le_succ_iff.mp hr
      cases k using Fin.cases with
      | zero => simpa [thieleWeightsOfValues_zero_apply] using h0 m hmi
      | succ s => exact (hstep m s).trans_ne (htail m hmi s)

/-- Linearized Thiele interpolation identity for prescribed values: `P(z_j) = y_j * Q(z_j)`. -/
theorem eval_thieleNumPoly_eq_mul_eval_thieleDenPoly_values {K : Type*} [Field K] :
    ∀ {n : ℕ} (y z : Fin (n + 1) → K) (j : Fin (n + 1)),
      (∀ i : Fin (n + 1), IsNonDegenerateThieleStepValues y z i) →
      (thieleNumPoly z (thieleWeightsOfValues y z)).eval (z j) =
        y j * (thieleDenPoly z (thieleWeightsOfValues y z)).eval (z j)
  | 0, y, z, j, _ => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp
  | m + 1, y, z, j, hnd => by
      revert hnd
      refine Fin.cases (fun _ => by simp [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ])
        (fun i hnd => ?_) j
      obtain ⟨hy0_all, hnd_tail_last⟩ :=
        (isNonDegenerateThieleStepValues_succ_iff y z (Fin.last m)).mp (hnd (Fin.last (m + 1)))
      have hy0 : y i.succ - y 0 ≠ 0 := hy0_all i (Fin.le_last i)
      let y' : Fin (m + 1) → K := fun s => (z s.succ - z 0) / (y s.succ - y 0)
      have hnd_tail : ∀ s : Fin (m + 1), IsNonDegenerateThieleStepValues y' (z ∘ Fin.succ) s :=
        (isNonDegenerateThieleStepValues_last_iff y' (z ∘ Fin.succ)).mp hnd_tail_last
      have ih := eval_thieleNumPoly_eq_mul_eval_thieleDenPoly_values y' (z ∘ Fin.succ) i hnd_tail
      rw [← thieleWeightsOfValues_comp_succ y z] at ih
      change (thieleNumPoly (z ∘ Fin.succ) (thieleWeightsOfValues y z ∘ Fin.succ)).eval (z i.succ) =
          y' i *
            (thieleDenPoly (z ∘ Fin.succ) (thieleWeightsOfValues y z ∘ Fin.succ)).eval (z i.succ)
        at ih
      rw [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ, thieleWeightsOfValues_zero_apply]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
      have hmul : (y i.succ - y 0) *
          (thieleNumPoly (z ∘ Fin.succ) (thieleWeightsOfValues y z ∘ Fin.succ)).eval (z i.succ) =
          (z i.succ - z 0) *
            (thieleDenPoly (z ∘ Fin.succ) (thieleWeightsOfValues y z ∘ Fin.succ)).eval
              (z i.succ) := by
        rw [ih]; dsimp [y']; rw [← mul_assoc, mul_div_cancel₀ _ hy0]
      linear_combination -hmul

/-- Unconditional linearized Thiele interpolation theorem: whenever every inverse-difference step
on `z` has nonzero denominators, `P(z_j) = f(z_j) * Q(z_j)` at each node `z j`. -/
theorem eval_thieleNumPoly_eq_mul_eval_thieleDenPoly {K : Type*} [Field K]
    (f : K → K) {n : ℕ} (z : Fin (n + 1) → K) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i) :
    (thieleNumPoly z (thieleWeights f z)).eval (z j) =
      f (z j) * (thieleDenPoly z (thieleWeights f z)).eval (z j) :=
  eval_thieleNumPoly_eq_mul_eval_thieleDenPoly_values (f ∘ z) z j hnd

/-- Exact polynomial-quotient Thiele interpolation at any node `z j` when all inverse-difference
steps on `z` are non-degenerate and `thieleDenPoly` is nonzero at `z j`. -/
theorem eval_thiele_div_node {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i)
    (hQ : (thieleDenPoly z (thieleWeights f z)).eval (z j) ≠ 0) :
    (thieleNumPoly z (thieleWeights f z)).eval (z j) /
        (thieleDenPoly z (thieleWeights f z)).eval (z j) = f (z j) := by
  rw [eval_thieleNumPoly_eq_mul_eval_thieleDenPoly f z j hnd, mul_div_cancel_right₀ _ hQ]

/-- Exact continued-fraction evaluation `thieleEval z (thieleWeights f z) (z j) = f (z j)` whenever
all partial denominators are nonzero at `z j` and all inverse-difference steps on `z` do not break
down. -/
theorem thieleEval_node {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i)
    (hden : HasNonvanishingPartialDenoms z (thieleWeights f z) (z j)) :
    thieleEval z (thieleWeights f z) (z j) = f (z j) := by
  rw [thieleEval_eq_poly_div z (thieleWeights f z) (z j) hden]
  exact eval_thiele_div_node f z j hnd hden.eval_thieleDenPoly_ne_zero

/-- Over `ℂ`, whenever `(thieleDenPoly z (thieleWeights f z)).eval (z j) ≠ 0` and all
inverse-difference steps on `z` do not break down, `P(w) / Q(w)` has continuous limit `f (z j)` at
`z j`. -/
theorem tendsto_thiele_div_node (f : ℂ → ℂ) {n : ℕ}
    (z : Fin (n + 1) → ℂ) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i)
    (hQ : (thieleDenPoly z (thieleWeights f z)).eval (z j) ≠ 0) :
    Filter.Tendsto
      (fun w : ℂ =>
        (thieleNumPoly z (thieleWeights f z)).eval w /
          (thieleDenPoly z (thieleWeights f z)).eval w)
      (nhds (z j)) (nhds (f (z j))) := by
  have hcont : ContinuousAt
      (fun w : ℂ =>
        (thieleNumPoly z (thieleWeights f z)).eval w /
          (thieleDenPoly z (thieleWeights f z)).eval w) (z j) :=
    (thieleNumPoly z (thieleWeights f z)).continuousAt.div
      (thieleDenPoly z (thieleWeights f z)).continuousAt hQ
  rw [← eval_thiele_div_node f z j hnd hQ]
  exact hcont.tendsto

/-- Under coprimality of `(thieleNumPoly, thieleDenPoly)` and non-degenerate inverse-difference
steps on `z`, the continuant denominator polynomial cannot vanish at `z j`. -/
theorem eval_thieleDenPoly_ne_zero_of_isCoprime {K : Type*} [Field K]
    (f : K → K) {n : ℕ} (z : Fin (n + 1) → K) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i)
    (hcop : IsCoprime (thieleNumPoly z (thieleWeights f z))
      (thieleDenPoly z (thieleWeights f z))) :
    (thieleDenPoly z (thieleWeights f z)).eval (z j) ≠ 0 := by
  intro hQ0
  have hP0 : (thieleNumPoly z (thieleWeights f z)).eval (z j) = 0 := by
    rw [eval_thieleNumPoly_eq_mul_eval_thieleDenPoly f z j hnd, hQ0, mul_zero]
  have hP_dvd : X - C (z j) ∣ thieleNumPoly z (thieleWeights f z) :=
    Polynomial.dvd_iff_isRoot.mpr hP0
  have hQ_dvd : X - C (z j) ∣ thieleDenPoly z (thieleWeights f z) :=
    Polynomial.dvd_iff_isRoot.mpr hQ0
  exact Polynomial.not_isUnit_X_sub_C (z j) (hcop.isUnit_of_dvd' hP_dvd hQ_dvd)

/-- Exact `RatFunc.eval` interpolation at node `z j` whenever all inverse-difference steps on `z`
are non-degenerate and `(thieleNumPoly, thieleDenPoly)` are coprime, requiring zero extra
denominator assumptions. -/
theorem ratFunc_eval_thieleRatFunc_node_of_isCoprime {K : Type*} [Field K]
    (f : K → K) {n : ℕ} (z : Fin (n + 1) → K) (j : Fin (n + 1))
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i)
    (hcop : IsCoprime (thieleNumPoly z (thieleWeights f z))
      (thieleDenPoly z (thieleWeights f z))) :
    RatFunc.eval (RingHom.id K) (z j) (thieleRatFunc z (thieleWeights f z)) = f (z j) := by
  have hQ : (thieleDenPoly z (thieleWeights f z)).eval (z j) ≠ 0 :=
    eval_thieleDenPoly_ne_zero_of_isCoprime f z j hnd hcop
  rw [ratFunc_eval_thieleRatFunc_eq_div z (thieleWeights f z)
    (HasNonzeroThieleTails.of_isCoprime hcop) hQ]
  exact eval_thiele_div_node f z j hnd hQ

/-- Generic all-node Thiele interpolation in `RatFunc K`: when all inverse-difference steps are
non-degenerate and the continuant polynomials `(thieleNumPoly, thieleDenPoly)` are coprime,
`thieleRatFunc z (thieleWeights f z)` interpolates `(z j, f (z j))` at every node
`j : Fin (n + 1)` with zero extra denominator hypotheses. -/
theorem forall_ratFunc_eval_thieleRatFunc_eq_of_isCoprime {K : Type*} [Field K]
    (f : K → K) {n : ℕ} (z : Fin (n + 1) → K)
    (hnd : ∀ j : Fin (n + 1), IsNonDegenerateThieleStep f z j)
    (hcop : IsCoprime (thieleNumPoly z (thieleWeights f z))
      (thieleDenPoly z (thieleWeights f z))) :
    ∀ j : Fin (n + 1),
      RatFunc.eval (RingHom.id K) (z j) (thieleRatFunc z (thieleWeights f z)) = f (z j) :=
  fun j => ratFunc_eval_thieleRatFunc_node_of_isCoprime f z j hnd hcop

/-- At the newest node `Fin.last n`, injectivity of `z` and non-degeneracy of all
inverse-difference steps automatically guarantee `HasNonvanishingPartialDenoms`. -/
theorem hasNonvanishingPartialDenoms_last_of_injective_values {K : Type*} [Field K] :
    ∀ {n : ℕ} (y z : Fin (n + 1) → K),
      Function.Injective z →
      (∀ i : Fin (n + 1), IsNonDegenerateThieleStepValues y z i) →
      HasNonvanishingPartialDenoms z (thieleWeightsOfValues y z) (z (Fin.last n))
  | 0, _, _, _, _ => trivial
  | m + 1, y, z, hz, hnd => by
      have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      obtain ⟨hy0_all, hnd_tail_last⟩ :=
        (isNonDegenerateThieleStepValues_succ_iff y z (Fin.last m)).mp (hnd (Fin.last (m + 1)))
      have hy0 : y (Fin.last m).succ - y 0 ≠ 0 := hy0_all (Fin.last m) (le_refl _)
      let y' : Fin (m + 1) → K := fun s => (z s.succ - z 0) / (y s.succ - y 0)
      have hnd_tail : ∀ s : Fin (m + 1), IsNonDegenerateThieleStepValues y' (z ∘ Fin.succ) s :=
        (isNonDegenerateThieleStepValues_last_iff y' (z ∘ Fin.succ)).mp hnd_tail_last
      have ih := hasNonvanishingPartialDenoms_last_of_injective_values y' (z ∘ Fin.succ)
        (hz.comp (Fin.succ_injective _)) hnd_tail
      rw [← thieleWeightsOfValues_comp_succ y z] at ih
      rw [hlast]
      refine ⟨?_, ih⟩
      rw [thieleDenPoly_succ_succ]
      have hlin := eval_thieleNumPoly_eq_mul_eval_thieleDenPoly_values y' (z ∘ Fin.succ)
        (Fin.last m) hnd_tail
      rw [← thieleWeightsOfValues_comp_succ y z] at hlin
      change (thieleNumPoly (z ∘ Fin.succ) (thieleWeightsOfValues y z ∘ Fin.succ)).eval
          ((z ∘ Fin.succ) (Fin.last m)) ≠ 0
      rw [hlin]
      exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (hz.ne (Fin.succ_ne_zero _))) hy0)
        ih.eval_thieleDenPoly_ne_zero

/-- Nonvanishing of all partial denominators at the newest node `Fin.last n` for `f : K → K` on
injective nodes `z` with non-degenerate inverse-difference steps. -/
theorem hasNonvanishingPartialDenoms_last_node {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (hz : Function.Injective z)
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i) :
    HasNonvanishingPartialDenoms z (thieleWeights f z) (z (Fin.last n)) :=
  hasNonvanishingPartialDenoms_last_of_injective_values (f ∘ z) z hz hnd

/-- Automatic nonvanishing of `(thieleDenPoly z (thieleWeights f z)).eval (z (Fin.last n))` at the
newest node `Fin.last n` for injective `z` and non-degenerate inverse differences. -/
theorem eval_thieleDenPoly_last_node_ne_zero {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (hz : Function.Injective z)
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i) :
    (thieleDenPoly z (thieleWeights f z)).eval (z (Fin.last n)) ≠ 0 :=
  (hasNonvanishingPartialDenoms_last_node f z hz hnd).eval_thieleDenPoly_ne_zero

/-- Unconditional polynomial-quotient interpolation at the newest node `Fin.last n` with zero extra
denominator hypotheses. -/
theorem eval_thiele_div_last_node {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (hz : Function.Injective z)
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i) :
    (thieleNumPoly z (thieleWeights f z)).eval (z (Fin.last n)) /
        (thieleDenPoly z (thieleWeights f z)).eval (z (Fin.last n)) = f (z (Fin.last n)) :=
  eval_thiele_div_node f z (Fin.last n) hnd (eval_thieleDenPoly_last_node_ne_zero f z hz hnd)

/-- Unconditional continued-fraction interpolation at the newest node `Fin.last n` with zero extra
denominator hypotheses. -/
theorem thieleEval_last_node {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin (n + 1) → K) (hz : Function.Injective z)
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f z i) :
    thieleEval z (thieleWeights f z) (z (Fin.last n)) = f (z (Fin.last n)) :=
  thieleEval_node f z (Fin.last n) hnd (hasNonvanishingPartialDenoms_last_node f z hz hnd)

/-- Explicit closed-form formula for the three-node Thiele weight vector `thieleWeights f z`. -/
theorem thieleWeights_three_eq {K : Type*} [Field K] (f : K → K) (z : Fin 3 → K) :
    thieleWeights f z =
      ![f (z 0),
        (z 1 - z 0) / (f (z 1) - f (z 0)),
        (z 2 - z 1) /
          ((z 2 - z 0) / (f (z 2) - f (z 0)) - (z 1 - z 0) / (f (z 1) - f (z 0)))] := by
  have hz2 : Fin.init z = Fin.snoc ![z 0] (z 1) := by ext i; fin_cases i <;> rfl
  have hz3 : z = Fin.snoc (Fin.init z) (z 2) := (Fin.snoc_init_self z).symm
  have hd1 : thieleWeights f ![z 0] = ![f (z 0)] := by
    ext i; fin_cases i; exact thieleWeights_zero_apply f ![z 0]
  have hd2 : thieleWeights f (Fin.init z) = ![f (z 0), (z 1 - z 0) / (f (z 1) - f (z 0))] := by
    rw [hz2, thieleWeights_snoc, hd1]
    ext i; fin_cases i
    · exact fin_snoc_zero _ _
    · exact fin_snoc_last _ _
  conv_lhs => rw [hz3, thieleWeights_snoc, hd2]
  ext i; fin_cases i
  · exact fin_snoc_zero _ _
  · exact fin_snoc_castSucc _ _ (1 : Fin 2)
  · exact fin_snoc_last _ _

/-- Sufficient inverse-difference nonvanishing criterion for `IsNonDegenerateThieleStep` at all
three nodes of `z : Fin 3 → K`. -/
theorem isNonDegenerateThieleStep_three_iff {K : Type*} [Field K]
    (f : K → K) (z : Fin 3 → K)
    (h10 : f (z 1) - f (z 0) ≠ 0)
    (h20 : f (z 2) - f (z 0) ≠ 0)
    (h21 : (z 2 - z 0) / (f (z 2) - f (z 0)) - (z 1 - z 0) / (f (z 1) - f (z 0)) ≠ 0) :
    ∀ j : Fin 3, IsNonDegenerateThieleStep f z j := by
  have hlast : IsNonDegenerateThieleStep f z (Fin.last 2) := by
    change IsNonDegenerateThieleStepValues (f ∘ z) z (1 : Fin 2).succ
    refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr ⟨fun m _ => ?_, ?_⟩
    · fin_cases m
      · exact h10
      · exact h20
    · change IsNonDegenerateThieleStepValues _ _ (0 : Fin 1).succ
      refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr ⟨fun m _ => ?_, ?_⟩
      · fin_cases m
        exact h21
      · exact isNonDegenerateThieleStepValues_zero _ _
  exact (isNonDegenerateThieleStep_last_iff f z).mp hlast

/-- Concrete three-node unattainable-point witness on `ℂ` (`z = ![0, 1, 2]`,
`![f 0, f 1, f 2] = ![0, 1, 1]`): all inverse-difference denominators are nonzero
(`d = ![0, 1, 1]`), yet `thieleNumPoly = X` and `thieleDenPoly = X` vanish simultaneously at
`z 0 = 0`, reducing `thieleRatFunc` to `1 ≠ 0 = f (z 0)`. -/
theorem thiele_unattainable_point_witness :
    let z : Fin 3 → ℂ := ![0, 1, 2]
    let f : ℂ → ℂ := fun w => w * (3 - w) / 2
    let d := thieleWeights f z
    Function.Injective z ∧
      (f (z 0) = 0 ∧ f (z 1) = 1 ∧ f (z 2) = 1) ∧
      (∀ j : Fin 3, IsNonDegenerateThieleStep f z j) ∧
      d = ![0, 1, 1] ∧
      thieleNumPoly z d = X ∧
      thieleDenPoly z d = X ∧
      (thieleNumPoly z d).eval (z 0) = 0 ∧
      (thieleDenPoly z d).eval (z 0) = 0 ∧
      thieleRatFunc z d = 1 ∧
      (thieleRatFunc z d).num.eval (z 0) / (thieleRatFunc z d).denom.eval (z 0) ≠ f (z 0) := by
  intro z f d
  have hz : Function.Injective z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hf : f (z 0) = 0 ∧ f (z 1) = 1 ∧ f (z 2) = 1 := by simp [z, f]; norm_num
  have hd_eq : d = ![0, 1, 1] := by
    change thieleWeights f z = ![0, 1, 1]
    rw [thieleWeights_three_eq]
    ext i; fin_cases i <;> simp [z, f] <;> norm_num
  have hnd : ∀ j : Fin 3, IsNonDegenerateThieleStep f z j :=
    isNonDegenerateThieleStep_three_iff f z (by simp [z, f]; norm_num) (by simp [z, f]; norm_num)
      (by simp [z, f]; norm_num)
  have hP : thieleNumPoly z d = X := by
    rw [hd_eq]; simp [z, thieleNumPoly_succ_succ, thieleDenPoly_succ_succ]
  have hQ : thieleDenPoly z d = X := by
    rw [hd_eq]; simp [z, thieleDenPoly_succ_succ, thieleNumPoly_succ_succ]
  have htails : HasNonzeroThieleTails z d := by
    refine ⟨hQ ▸ Polynomial.X_ne_zero, ?_, trivial⟩
    rw [hd_eq]; simp [thieleDenPoly_succ_succ]
  have hrat : thieleRatFunc z d = 1 := by
    rw [thieleRatFunc_eq_algebraMap_div z d htails, hP, hQ,
      div_self (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)]
  refine ⟨hz, hf, hnd, hd_eq, hP, hQ, ?_, ?_, hrat, ?_⟩
  · rw [hP]; simp [z]
  · rw [hQ]; simp [z]
  · rw [hrat, RatFunc.num_one, RatFunc.denom_one, eval_one, div_one, hf.1]
    exact one_ne_zero

private example :
    let z : Fin 3 → ℂ := ![0, 1, 2]
    let f : ℂ → ℂ := fun w => w * (w - 1) / 2
    ¬ IsNonDegenerateThieleStep f z (Fin.last 2) := by
  intro z f h
  have h1 := ((isNonDegenerateThieleStepValues_succ_iff (f ∘ z) z (1 : Fin 2)).mp h).1
    (0 : Fin 2) (Fin.zero_le _)
  simp [z, f] at h1

end Papers.arxiv_2512_06140
