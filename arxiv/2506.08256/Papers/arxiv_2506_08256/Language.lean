module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics

/-!
# Language, Axioms, and Semantic Bridge for Weak Arithmetic (`PA⁻`, `Σ`, `Σ'`)

This module defines the first-order language `arithmeticLang` with primitive symbols
`{+, ·, 0, 1, <}`, the axioms `A1`–`A15` of `PA⁻` (Section 2 of `arXiv:2506.08256`), the
predicates `π₁` (irreducible), `π₂` (prime), `≤`, `∣`, `ϱ` (relatively prime), `σ` (consecutive
primes), the numerals `n̄`, the additional axioms `A16`–`A21` (Sections 3–4), the theories
`Σ` and `Σ'`, and the weak and strong generalized Schatunowsky sentences `GSʷ` and `GSˢ`.

It also records literal-source sentence variants used to prove the counterexample theorems in
`README.md` (`## Formalization Notes`), provides a clean semantic bridge from `FirstOrder.Language`
realization to algebraic operations in any `arithmeticLang.Structure`, and proves equation (3):
`PA⁻ ⊨ ∀ x, π₂(x) → π₁(x)`.

## Main definitions

* `Papers.arxiv_2506_08256.arithmeticLang`: the first-order language `{+, ·, 0, 1, <}`.
* `Papers.arxiv_2506_08256.paMinus`: the 15-axiom theory `PA⁻` (`A1`–`A15`).
* `Papers.arxiv_2506_08256.theorySigma`: `PA⁻ ∪ {A16, A17, A18, A19}`.
* `Papers.arxiv_2506_08256.theorySigmaPrime`: `Σ ∪ {A20, A21}`.
* `Papers.arxiv_2506_08256.gsWeak`, `Papers.arxiv_2506_08256.gsStrong`: the weak and strong
  generalized Schatunowsky sentences.

## Main results

* `Papers.arxiv_2506_08256.eq_3_pi2_imp_pi1`: `PA⁻ ⊨ᵇ ∀ x, π₂(x) → π₁(x)` (eq. (3)).
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language

/-- Function symbols of the language of ordered arithmetic `{+, ·, 0, 1, <}` (Section 2). -/
inductive ArithFunc : ℕ → Type
  /-- Constant symbol `0`. -/
  | zero : ArithFunc 0
  /-- Constant symbol `1`. -/
  | one : ArithFunc 0
  /-- Binary addition symbol `+`. -/
  | add : ArithFunc 2
  /-- Binary multiplication symbol `·`. -/
  | mul : ArithFunc 2
  deriving DecidableEq

/-- Relation symbols of the language of ordered arithmetic `{+, ·, 0, 1, <}` (Section 2). -/
inductive ArithRel : ℕ → Type
  /-- Strict order relation `<`. -/
  | lt : ArithRel 2
  deriving DecidableEq

/-- The first-order language of `PA⁻` with primitive symbols `+, ·, 0, 1, <` (Section 2). -/
@[expose]
def arithmeticLang : Language.{0, 0} where
  Functions := ArithFunc
  Relations := ArithRel

/-- Construct an `arithmeticLang.Structure` from standard algebraic and order operations. -/
@[instance_reducible, expose]
def arithStructureOf (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] :
    arithmeticLang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1

section Syntax

variable {α : Type*} {n : ℕ}

/-- Constant term `0` in `arithmeticLang`. -/
def zeroT : arithmeticLang.Term (α ⊕ Fin n) :=
  Constants.term (L := arithmeticLang) ArithFunc.zero

/-- Constant term `1` in `arithmeticLang`. -/
def oneT : arithmeticLang.Term (α ⊕ Fin n) :=
  Constants.term (L := arithmeticLang) ArithFunc.one

/-- Addition term `t₁ + t₂` in `arithmeticLang`. -/
def addT (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.Term (α ⊕ Fin n) :=
  Functions.apply₂ (L := arithmeticLang) ArithFunc.add t₁ t₂

/-- Multiplication term `t₁ · t₂` in `arithmeticLang`. -/
def mulT (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.Term (α ⊕ Fin n) :=
  Functions.apply₂ (L := arithmeticLang) ArithFunc.mul t₁ t₂

/-- Square term `t · t` in `arithmeticLang`. -/
def sqT (t : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.Term (α ⊕ Fin n) :=
  mulT t t

/-- Numeral term `ū` in `arithmeticLang`: `0̄ = 0`, `1̄ = 1`, `(u+2)̄ = (u+1)̄ + 1` (Section 2). -/
def numeralT : ℕ → arithmeticLang.Term (α ⊕ Fin n)
  | 0 => zeroT
  | 1 => oneT
  | u + 2 => addT (numeralT (u + 1)) oneT

/-- Bound variable term with index `i : Fin n` in a formula with `n` bound variables. -/
def bv (i : Fin n) : arithmeticLang.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Lift a term with `n` bound variables into a context with `n + k` bound variables. -/
def liftT (k : ℕ) (t : arithmeticLang.Term (α ⊕ Fin n)) :
    arithmeticLang.Term (α ⊕ Fin (n + k)) :=
  t.relabel (Sum.map id (Fin.castAdd k))

/-- Atomic strict-inequality formula `t₁ < t₂`. -/
def ltF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := arithmeticLang) ArithRel.lt t₁ t₂

/-- Defined non-strict inequality formula `t₁ ≤ t₂ :⇔ t₁ < t₂ ∨ t₁ = t₂` (Section 2). -/
def leF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  ltF t₁ t₂ ⊔ t₁.bdEqual t₂

/-- Defined divisibility formula `t₁ ∣ t₂ :⇔ (∃ z) t₁ · z = t₂` (Section 2). -/
def dvdF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  BoundedFormula.ex
    ((mulT (liftT 1 t₁) (bv (Fin.last n))).bdEqual (liftT 1 t₂))

/-- Defined irreducibility formula `π₁(t)` (eq. (1), Section 2):
`∀ a b, 1 < t ∧ (t = a · b → (a = 1 ∨ b = 1))`. -/
def pi1F (t : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  let t2 : arithmeticLang.Term (α ⊕ Fin (n + 2)) := liftT 2 t
  let a : arithmeticLang.Term (α ⊕ Fin (n + 2)) := bv ⟨n, by omega⟩
  let b : arithmeticLang.Term (α ⊕ Fin (n + 2)) := bv ⟨n + 1, by omega⟩
  BoundedFormula.all (BoundedFormula.all
    (ltF oneT t2 ⊓ (t2.bdEqual (mulT a b) ⟹ (a.bdEqual oneT ⊔ b.bdEqual oneT))))

/-- Defined primality formula `π₂(t)` (eq. (2), Section 2):
`∀ a b c, ∃ d, 1 < t ∧ (t · c = a · b → (t · d = a ∨ t · d = b))`. -/
def pi2F (t : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  let t4 : arithmeticLang.Term (α ⊕ Fin (n + 4)) := liftT 4 t
  let a : arithmeticLang.Term (α ⊕ Fin (n + 4)) := bv ⟨n, by omega⟩
  let b : arithmeticLang.Term (α ⊕ Fin (n + 4)) := bv ⟨n + 1, by omega⟩
  let c : arithmeticLang.Term (α ⊕ Fin (n + 4)) := bv ⟨n + 2, by omega⟩
  let d : arithmeticLang.Term (α ⊕ Fin (n + 4)) := bv ⟨n + 3, by omega⟩
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.ex
    (ltF oneT t4 ⊓
      ((mulT t4 c).bdEqual (mulT a b) ⟹
        ((mulT t4 d).bdEqual a ⊔ (mulT t4 d).bdEqual b))))))

/-- Defined relative-primality formula `ϱ(t₁, t₂) :⇔ ∀ d, d ∣ t₁ ∧ d ∣ t₂ → d = 1` (Section 2). -/
def coprimeF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  let d : arithmeticLang.Term (α ⊕ Fin (n + 1)) := bv (Fin.last n)
  BoundedFormula.all
    ((dvdF d (liftT 1 t₁) ⊓ dvdF d (liftT 1 t₂)) ⟹ d.bdEqual oneT)

/-- Open formula `σ_u(a, b) :⇔ π₂(a) ∧ π₂(b) ∧ a < b ∧ (a < u ∧ π₂(u) → b ≤ u)` (Section 3). -/
def consecPrimeOpenF (a b u : arithmeticLang.Term (α ⊕ Fin n)) :
    arithmeticLang.BoundedFormula α n :=
  pi2F a ⊓ pi2F b ⊓ ltF a b ⊓ ((ltF a u ⊓ pi2F u) ⟹ leF b u)

/-- Consecutive-primes formula `σ(a, b) :⇔ ∀ u, σ_u(a, b)` (Section 3). -/
def consecPrimeF (a b : arithmeticLang.Term (α ⊕ Fin n)) :
    arithmeticLang.BoundedFormula α n :=
  BoundedFormula.all
    (consecPrimeOpenF (liftT 1 a) (liftT 1 b) (bv (Fin.last n)))

/-- Formula stating `n` is `p`-good: every totative `t` of `n` coprime to all primes `≤ p`
is prime (Sections 1 & 4). -/
def isPGoodF (p m : arithmeticLang.Term (α ⊕ Fin n)) : arithmeticLang.BoundedFormula α n :=
  let m1 : arithmeticLang.Term (α ⊕ Fin (n + 1)) := liftT 1 m
  let t : arithmeticLang.Term (α ⊕ Fin (n + 1)) := bv (Fin.last n)
  let p2 : arithmeticLang.Term (α ⊕ Fin (n + 2)) := liftT 2 p
  let t2 : arithmeticLang.Term (α ⊕ Fin (n + 2)) := liftT 1 t
  let v : arithmeticLang.Term (α ⊕ Fin (n + 2)) := bv (Fin.last (n + 1))
  let coprimeSmall : arithmeticLang.BoundedFormula α (n + 1) :=
    BoundedFormula.all ((leF v p2 ⊓ pi2F v) ⟹ coprimeF v t2)
  BoundedFormula.all
    ((ltF oneT t ⊓ ltF t m1 ⊓ coprimeF t m1 ⊓ coprimeSmall) ⟹ pi2F t)

/-- Formula witnessing that `m` is not `p`-good (Sections 1 & 4):
`∃ q, ϱ(q, m) ∧ q < m ∧ 1 < q ∧ (∀ u, u ≤ p ∧ π₂(u) → ϱ(u, q)) ∧ ¬π₂(q)`. -/
def notPGoodWitnessF (p m : arithmeticLang.Term (α ⊕ Fin n)) :
    arithmeticLang.BoundedFormula α n :=
  let m1 : arithmeticLang.Term (α ⊕ Fin (n + 1)) := liftT 1 m
  let q : arithmeticLang.Term (α ⊕ Fin (n + 1)) := bv (Fin.last n)
  let p2 : arithmeticLang.Term (α ⊕ Fin (n + 2)) := liftT 2 p
  let q2 : arithmeticLang.Term (α ⊕ Fin (n + 2)) := liftT 1 q
  let u : arithmeticLang.Term (α ⊕ Fin (n + 2)) := bv (Fin.last (n + 1))
  let coprimeSmall : arithmeticLang.BoundedFormula α (n + 1) :=
    BoundedFormula.all ((leF u p2 ⊓ pi2F u) ⟹ coprimeF u q2)
  BoundedFormula.ex
    (coprimeF q m1 ⊓ ltF q m1 ⊓ ltF oneT q ⊓ coprimeSmall ⊓ ∼(pi2F q))

end Syntax

section Axioms

/-- Axiom A1: `(x + y) + z = x + (y + z)`. -/
def ax1 : arithmeticLang.Sentence :=
  ∀' ∀' ∀' (addT (addT (bv 0) (bv 1)) (bv 2)).bdEqual (addT (bv 0) (addT (bv 1) (bv 2)))

/-- Axiom A2: `x + y = y + x`. -/
def ax2 : arithmeticLang.Sentence :=
  ∀' ∀' (addT (bv 0) (bv 1)).bdEqual (addT (bv 1) (bv 0))

/-- Axiom A3: `(x · y) · z = x · (y · z)`. -/
def ax3 : arithmeticLang.Sentence :=
  ∀' ∀' ∀' (mulT (mulT (bv 0) (bv 1)) (bv 2)).bdEqual (mulT (bv 0) (mulT (bv 1) (bv 2)))

/-- Axiom A4: `x · y = y · x`. -/
def ax4 : arithmeticLang.Sentence :=
  ∀' ∀' (mulT (bv 0) (bv 1)).bdEqual (mulT (bv 1) (bv 0))

/-- Axiom A5: `x · (y + z) = x · y + x · z`. -/
def ax5 : arithmeticLang.Sentence :=
  ∀' ∀' ∀'
    (mulT (bv 0) (addT (bv 1) (bv 2))).bdEqual (addT (mulT (bv 0) (bv 1)) (mulT (bv 0) (bv 2)))

/-- Axiom A6: `x + 0 = x ∧ x · 0 = 0`. -/
def ax6 : arithmeticLang.Sentence :=
  ∀' ((addT (bv 0) zeroT).bdEqual (bv 0) ⊓ (mulT (bv 0) zeroT).bdEqual zeroT)

/-- Axiom A7: `x · 1 = x`. -/
def ax7 : arithmeticLang.Sentence :=
  ∀' (mulT (bv 0) oneT).bdEqual (bv 0)

/-- Axiom A8: `(x < y ∧ y < z) → x < z`. -/
def ax8 : arithmeticLang.Sentence :=
  ∀' ∀' ∀' ((ltF (bv 0) (bv 1) ⊓ ltF (bv 1) (bv 2)) ⟹ ltF (bv 0) (bv 2))

/-- Axiom A9: `¬ (x < x)`. -/
def ax9 : arithmeticLang.Sentence :=
  ∀' ∼(ltF (bv 0) (bv 0))

/-- Axiom A10: `x < y ∨ x = y ∨ y < x`. -/
def ax10 : arithmeticLang.Sentence :=
  ∀' ∀' (ltF (bv 0) (bv 1) ⊔ (bv 0).bdEqual (bv 1) ⊔ ltF (bv 1) (bv 0))

/-- Axiom A11: `x < y → x + z < y + z`. -/
def ax11 : arithmeticLang.Sentence :=
  ∀' ∀' ∀' (ltF (bv 0) (bv 1) ⟹ ltF (addT (bv 0) (bv 2)) (addT (bv 1) (bv 2)))

/-- Axiom A12: `(0 < z ∧ x < y) → x · z < y · z`. -/
def ax12 : arithmeticLang.Sentence :=
  ∀' ∀' ∀'
    ((ltF zeroT (bv 2) ⊓ ltF (bv 0) (bv 1)) ⟹ ltF (mulT (bv 0) (bv 2)) (mulT (bv 1) (bv 2)))

/-- Axiom A13: `∀ x y, ∃ z, x < y → x + z = y`. -/
def ax13 : arithmeticLang.Sentence :=
  ∀' ∀' ∃' (ltF (bv 0) (bv 1) ⟹ (addT (bv 0) (bv 2)).bdEqual (bv 1))

/-- Axiom A14: `0 < 1 ∧ (0 < x → (1 < x ∨ x = 1))`. -/
def ax14 : arithmeticLang.Sentence :=
  ∀' (ltF zeroT oneT ⊓ (ltF zeroT (bv 0) ⟹ (ltF oneT (bv 0) ⊔ (bv 0).bdEqual oneT)))

/-- Axiom A15: `0 < x ∨ x = 0`. -/
def ax15 : arithmeticLang.Sentence :=
  ∀' (ltF zeroT (bv 0) ⊔ (bv 0).bdEqual zeroT)

/-- The theory `PA⁻` consisting of axioms `A1`–`A15` (Section 2). -/
def paMinus : arithmeticLang.Theory :=
  {ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15}

/-- Sentence of equation (3): `∀ x, π₂(x) → π₁(x)` (Section 2). -/
def pi2ImpPi1Sentence : arithmeticLang.Sentence :=
  ∀' (pi2F (bv 0) ⟹ pi1F (bv 0))

/-- Axiom A16 (Section 3): every prime `p` has a successor prime `S(p)`. -/
def ax16 : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    (pi2F (bv 0) ⟹
      (ltF (bv 0) (bv 1) ⊓ pi2F (bv 1) ⊓
        ((pi2F (bv 2) ⊓ ltF (bv 0) (bv 2)) ⟹ leF (bv 1) (bv 2))))

/-- Axiom A17 (Section 3): every prime `p > 2̄` has a predecessor prime `P(p)`. -/
def ax17 : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    ((ltF (numeralT 2) (bv 0) ⊓ pi2F (bv 0)) ⟹
      (ltF (bv 1) (bv 0) ⊓ pi2F (bv 1) ⊓
        ((pi2F (bv 2) ⊓ ltF (bv 2) (bv 0)) ⟹ leF (bv 2) (bv 1))))

/-- Axiom A18 (Section 3): every `n > 4̄` has a largest prime `p` with `p² < n`. -/
def ax18 : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    (ltF (numeralT 4) (bv 0) ⟹
      (pi2F (bv 1) ⊓ ltF (sqT (bv 1)) (bv 0) ⊓
        ((ltF (bv 1) (bv 2) ⊓ pi2F (bv 2)) ⟹ leF (bv 0) (sqT (bv 2)))))

/-- Axiom A19 (Section 3): for consecutive primes `r < p < q` with `17̄ < q`, `q² < 2̄ · p · r`. -/
def ax19 : arithmeticLang.Sentence :=
  ∀' ∀' ∀'
    ((ltF (numeralT 17) (bv 2) ⊓ consecPrimeF (bv 0) (bv 1) ⊓ consecPrimeF (bv 1) (bv 2)) ⟹
      ltF (sqT (bv 2)) (mulT (mulT (numeralT 2) (bv 1)) (bv 0)))

/-- Axiom A20 (Section 4): every `n > 1` has a prime divisor. -/
def ax20 : arithmeticLang.Sentence :=
  ∀' ∃' (ltF oneT (bv 0) ⟹ (pi2F (bv 1) ⊓ dvdF (bv 1) (bv 0)))

/-- Axiom A21 (Section 4): for consecutive primes `p < q`, there exists `k` with
`k · p < q² < (k + 1) · p`. -/
def ax21 : arithmeticLang.Sentence :=
  ∀' ∀' ∃'
    (consecPrimeF (bv 0) (bv 1) ⟹
      (ltF (mulT (bv 2) (bv 0)) (sqT (bv 1)) ⊓
        ltF (sqT (bv 1)) (mulT (addT (bv 2) oneT) (bv 0))))

/-- The theory `Σ = PA⁻ ∪ {A16, A17, A18, A19}` (Section 4). -/
def theorySigma : arithmeticLang.Theory :=
  paMinus ∪ {ax16, ax17, ax18, ax19}

/-- The theory `Σ' = Σ ∪ {A20, A21}` (Section 4). -/
def theorySigmaPrime : arithmeticLang.Theory :=
  theorySigma ∪ {ax20, ax21}

/-- Weak generalized Schatunowsky sentence `GSʷ` (Section 4): for every prime `p`, there exists `n`
such that no `m ≥ n` is `p`-good. -/
def gsWeak : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    ((pi2F (bv 0) ⊓ leF (bv 1) (bv 2)) ⟹ notPGoodWitnessF (bv 0) (bv 2))

/-- Strong generalized Schatunowsky sentence `GSˢ` (Section 4): for every prime `p`, there exists
a largest `p`-good element `n` (`n` is `p`-good and no `m > n` is `p`-good). -/
def gsStrong : arithmeticLang.Sentence :=
  ∀' ∃'
    (pi2F (bv 0) ⟹
      (isPGoodF (bv 0) (bv 1) ⊓
        ∀' (ltF (bv 1) (bv 2) ⟹ notPGoodWitnessF (bv 0) (bv 2))))

/-- Literal display of A16 without inner parentheses around `(π₂(u) ∧ p < u → q ≤ u)`
(for Formalization Notes counterexample). -/
def ax16Literal : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    (pi2F (bv 0) ⟹
      ((ltF (bv 0) (bv 1) ⊓ pi2F (bv 1) ⊓ pi2F (bv 2) ⊓ ltF (bv 0) (bv 2)) ⟹
        leF (bv 1) (bv 2)))

/-- Literal display of A17 with inner parentheses restored but missing the `2̄ < p` guard
(for Formalization Notes counterexample). -/
def ax17NoGtTwo : arithmeticLang.Sentence :=
  ∀' ∃' ∀'
    (pi2F (bv 0) ⟹
      (ltF (bv 1) (bv 0) ⊓ pi2F (bv 1) ⊓
        ((pi2F (bv 2) ⊓ ltF (bv 2) (bv 0)) ⟹ leF (bv 2) (bv 1))))

/-- Literal prenex display of A19 with `∀ u` hoisted outside the implication
(for Formalization Notes counterexample). -/
def ax19LiteralPrenexU : arithmeticLang.Sentence :=
  ∀' ∀' ∀' ∀'
    ((ltF (numeralT 17) (bv 2) ⊓
        consecPrimeOpenF (bv 0) (bv 1) (bv 3) ⊓
        consecPrimeOpenF (bv 1) (bv 2) (bv 3)) ⟹
      ltF (sqT (bv 2)) (mulT (mulT (numeralT 2) (bv 1)) (bv 0)))

/-- Literal prenex display of A21 with `∀ u` hoisted outside the implication
(for Formalization Notes counterexample). -/
def ax21LiteralPrenexU : arithmeticLang.Sentence :=
  ∀' ∀' ∀' ∃'
    (consecPrimeOpenF (bv 0) (bv 1) (bv 2) ⟹
      (ltF (mulT (bv 3) (bv 0)) (sqT (bv 1)) ⊓
        ltF (sqT (bv 1)) (mulT (addT (bv 3) oneT) (bv 0))))

/-- Literal display of `GSˢ` with `n ≤ m` instead of `n < m`
(for Formalization Notes counterexample). -/
def gsStrongLiteralLe : arithmeticLang.Sentence :=
  ∀' ∃'
    (pi2F (bv 0) ⟹
      (isPGoodF (bv 0) (bv 1) ⊓
        ∀' (leF (bv 1) (bv 2) ⟹ notPGoodWitnessF (bv 0) (bv 2))))

/-- Literal prenex display of `GSˢ` with `∀ v` hoisted outside the `p`-goodness implication
(for Formalization Notes counterexample). -/
def gsStrongLiteralPrenexV : arithmeticLang.Sentence :=
  ∀' ∃'
    (pi2F (bv 0) ⟹
      ((∀' ∀'
        ((ltF oneT (bv 2) ⊓ ltF (bv 2) (bv 1) ⊓ coprimeF (bv 2) (bv 1) ⊓
            ((leF (bv 3) (bv 0) ⊓ pi2F (bv 3)) ⟹ coprimeF (bv 3) (bv 2))) ⟹
          pi2F (bv 2))) ⊓
        ∀' (ltF (bv 1) (bv 2) ⟹ notPGoodWitnessF (bv 0) (bv 2))))

end Axioms

section Semantics

variable {M : Type*} [arithmeticLang.Structure M]

/-- Interpretation of the constant `0` in an `arithmeticLang`-structure `M`. -/
def aZero : M :=
  Structure.funMap (L := arithmeticLang) ArithFunc.zero Fin.elim0

/-- Interpretation of the constant `1` in an `arithmeticLang`-structure `M`. -/
def aOne : M :=
  Structure.funMap (L := arithmeticLang) ArithFunc.one Fin.elim0

/-- Interpretation of addition `+` in an `arithmeticLang`-structure `M`. -/
def aAdd (x y : M) : M :=
  Structure.funMap (L := arithmeticLang) ArithFunc.add ![x, y]

/-- Interpretation of multiplication `·` in an `arithmeticLang`-structure `M`. -/
def aMul (x y : M) : M :=
  Structure.funMap (L := arithmeticLang) ArithFunc.mul ![x, y]

/-- Interpretation of the strict order `<` in an `arithmeticLang`-structure `M`. -/
def aLT (x y : M) : Prop :=
  Structure.RelMap (L := arithmeticLang) ArithRel.lt ![x, y]

/-- Interpretation of `≤` (`x < y ∨ x = y`) in an `arithmeticLang`-structure `M`. -/
def aLE (x y : M) : Prop :=
  aLT x y ∨ x = y

/-- Interpretation of divisibility `x ∣ y` (`∃ z, x · z = y`) in an `arithmeticLang`-structure. -/
def aDvd (x y : M) : Prop :=
  ∃ z : M, aMul x z = y

/-- Interpretation of numerals `ū` in an `arithmeticLang`-structure `M`. -/
def aNum : ℕ → M
  | 0 => aZero
  | 1 => aOne
  | u + 2 => aAdd (aNum (u + 1)) aOne

/-- Interpretation of irreducibility `π₁(x)` in an `arithmeticLang`-structure `M`. -/
def aPi1 (x : M) : Prop :=
  ∀ a b : M, aLT aOne x ∧ (x = aMul a b → a = aOne ∨ b = aOne)

/-- Interpretation of primality `π₂(x)` in an `arithmeticLang`-structure `M`. -/
def aPi2 (x : M) : Prop :=
  ∀ a b c : M, ∃ d : M, aLT aOne x ∧ (aMul x c = aMul a b → aMul x d = a ∨ aMul x d = b)

/-- Interpretation of relative primality `ϱ(m, n)` in an `arithmeticLang`-structure `M`. -/
def aCoprime (m n : M) : Prop :=
  ∀ d : M, aDvd d m ∧ aDvd d n → d = aOne

/-- Interpretation of `σ_u(a, b)` in an `arithmeticLang`-structure `M`. -/
def aConsecPrimeAt (a b u : M) : Prop :=
  aPi2 a ∧ aPi2 b ∧ aLT a b ∧ (aLT a u ∧ aPi2 u → aLE b u)

/-- Interpretation of consecutive primes `σ(a, b)` in an `arithmeticLang`-structure `M`. -/
def aConsecPrime (a b : M) : Prop :=
  ∀ u : M, aConsecPrimeAt a b u

/-- Interpretation of `m` being `p`-good in an `arithmeticLang`-structure `M`. -/
def aIsPGood (p m : M) : Prop :=
  ∀ t : M,
    aLT aOne t ∧ aLT t m ∧ aCoprime t m ∧ (∀ v : M, aLE v p ∧ aPi2 v → aCoprime v t) → aPi2 t

/-- Interpretation of the non-`p`-good witness formula in an `arithmeticLang`-structure `M`. -/
def aNotPGoodWitness (p m : M) : Prop :=
  ∃ q : M,
    aCoprime q m ∧ aLT q m ∧ aLT aOne q ∧
      (∀ u : M, aLE u p ∧ aPi2 u → aCoprime u q) ∧ ¬aPi2 q

/-- Characterization of `aLE`. -/
theorem aLE_iff {x y : M} : aLE x y ↔ aLT x y ∨ x = y := Iff.rfl

/-- Characterization of `aDvd`. -/
theorem aDvd_iff {x y : M} : aDvd x y ↔ ∃ z : M, aMul x z = y := Iff.rfl

/-- `aNum 0 = aZero`. -/
@[simp]
theorem aNum_zero : aNum (M := M) 0 = aZero := by rfl

/-- `aNum 1 = aOne`. -/
@[simp]
theorem aNum_one : aNum (M := M) 1 = aOne := by rfl

/-- `aNum (u + 2) = aAdd (aNum (u + 1)) aOne`. -/
@[simp]
theorem aNum_add_two (u : ℕ) : aNum (M := M) (u + 2) = aAdd (aNum (u + 1)) aOne := by rfl

/-- Characterization of `aPi1`. -/
theorem aPi1_iff {x : M} :
    aPi1 x ↔ ∀ a b : M, aLT aOne x ∧ (x = aMul a b → a = aOne ∨ b = aOne) := Iff.rfl

/-- Characterization of `aPi2`. -/
theorem aPi2_iff {x : M} :
    aPi2 x ↔
      ∀ a b c : M, ∃ d : M, aLT aOne x ∧ (aMul x c = aMul a b → aMul x d = a ∨ aMul x d = b) :=
  Iff.rfl

/-- Characterization of `aCoprime`. -/
theorem aCoprime_iff {m n : M} :
    aCoprime m n ↔ ∀ d : M, aDvd d m ∧ aDvd d n → d = aOne := Iff.rfl

/-- Characterization of `aConsecPrimeAt`. -/
theorem aConsecPrimeAt_iff {a b u : M} :
    aConsecPrimeAt a b u ↔ aPi2 a ∧ aPi2 b ∧ aLT a b ∧ (aLT a u ∧ aPi2 u → aLE b u) := Iff.rfl

/-- Characterization of `aConsecPrime`. -/
theorem aConsecPrime_iff {a b : M} :
    aConsecPrime a b ↔ ∀ u : M, aConsecPrimeAt a b u := Iff.rfl

/-- If `a` and `b` are consecutive primes (in a nonempty model), then `a` is prime. -/
theorem aConsecPrime.left_pi2 {a b : M} (h : aConsecPrime a b) : aPi2 a := (h a).1

/-- If `a` and `b` are consecutive primes, then `b` is prime. -/
theorem aConsecPrime.right_pi2 {a b : M} (h : aConsecPrime a b) : aPi2 b := (h a).2.1

/-- If `a` and `b` are consecutive primes, then `a < b`. -/
theorem aConsecPrime.lt {a b : M} (h : aConsecPrime a b) : aLT a b := (h a).2.2.1

/-- If `a` and `b` are consecutive primes and `u` is a prime with `a < u`, then `b ≤ u`. -/
theorem aConsecPrime.le_of_lt_pi2 {a b u : M} (h : aConsecPrime a b)
    (hau : aLT a u) (hu : aPi2 u) : aLE b u := (h u).2.2.2 ⟨hau, hu⟩

/-- Constructor for `aConsecPrime`. -/
theorem aConsecPrime.mk {a b : M} (ha : aPi2 a) (hb : aPi2 b) (hab : aLT a b)
    (hmin : ∀ u : M, aLT a u → aPi2 u → aLE b u) : aConsecPrime a b :=
  fun u ↦ ⟨ha, hb, hab, fun ⟨hau, hu⟩ ↦ hmin u hau hu⟩

/-- Characterization of `aIsPGood`. -/
theorem aIsPGood_iff {p m : M} :
    aIsPGood p m ↔
      ∀ t : M,
        aLT aOne t ∧ aLT t m ∧ aCoprime t m ∧ (∀ v : M, aLE v p ∧ aPi2 v → aCoprime v t) →
          aPi2 t := Iff.rfl

/-- Characterization of `aNotPGoodWitness`. -/
theorem aNotPGoodWitness_iff {p m : M} :
    aNotPGoodWitness p m ↔
      ∃ q : M,
        aCoprime q m ∧ aLT q m ∧ aLT aOne q ∧
          (∀ u : M, aLE u p ∧ aPi2 u → aCoprime u q) ∧ ¬aPi2 q := Iff.rfl

/-- Evaluation of `aZero` under `arithStructureOf`. -/
@[simp]
theorem aZero_arithStructureOf {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LT N] :
    @aZero N (arithStructureOf N) = 0 := by rfl

/-- Evaluation of `aOne` under `arithStructureOf`. -/
@[simp]
theorem aOne_arithStructureOf {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LT N] :
    @aOne N (arithStructureOf N) = 1 := by rfl

/-- Evaluation of `aAdd` under `arithStructureOf`. -/
@[simp]
theorem aAdd_arithStructureOf {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LT N] (x y : N) :
    @aAdd N (arithStructureOf N) x y = x + y := by rfl

/-- Evaluation of `aMul` under `arithStructureOf`. -/
@[simp]
theorem aMul_arithStructureOf {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LT N] (x y : N) :
    @aMul N (arithStructureOf N) x y = x * y := by rfl

/-- Evaluation of `aLT` under `arithStructureOf`. -/
@[simp]
theorem aLT_arithStructureOf {N : Type*} [Zero N] [One N] [Add N] [Mul N] [LT N] (x y : N) :
    @aLT N (arithStructureOf N) x y ↔ x < y := Iff.rfl

variable {α : Type*} {n : ℕ} {v : α → M} {xs : Fin n → M}

@[simp]
theorem realize_zeroT : (zeroT (α := α) (n := n)).realize (Sum.elim v xs) = aZero (M := M) := by
  simp only [zeroT, aZero, Constants.term, Term.realize]
  congr 1
  exact Subsingleton.elim _ _

@[simp]
theorem realize_oneT : (oneT (α := α) (n := n)).realize (Sum.elim v xs) = aOne (M := M) := by
  simp only [oneT, aOne, Constants.term, Term.realize]
  congr 1
  exact Subsingleton.elim _ _

@[simp]
theorem realize_addT (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (addT t₁ t₂).realize (Sum.elim v xs) =
      aAdd (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [addT, aAdd, Functions.apply₂, Term.realize]
  congr 1
  ext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp]
theorem realize_mulT (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (mulT t₁ t₂).realize (Sum.elim v xs) =
      aMul (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [mulT, aMul, Functions.apply₂, Term.realize]
  congr 1
  ext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

@[simp]
theorem realize_sqT (t : arithmeticLang.Term (α ⊕ Fin n)) :
    (sqT t).realize (Sum.elim v xs) =
      aMul (t.realize (Sum.elim v xs)) (t.realize (Sum.elim v xs)) :=
  realize_mulT t t

@[simp]
theorem realize_numeralT (u : ℕ) :
    (numeralT (α := α) (n := n) u).realize (Sum.elim v xs) = aNum (M := M) u := by
  match u with
  | 0 => exact realize_zeroT
  | 1 => exact realize_oneT
  | k + 2 =>
    simp only [numeralT, aNum, realize_addT, realize_oneT, realize_numeralT (k + 1)]

@[simp]
theorem realize_bv (i : Fin n) : (bv (α := α) i).realize (Sum.elim v xs) = xs i := by
  simp only [bv, Term.realize, Sum.elim_inr]

private theorem realize_liftT_one (t : arithmeticLang.Term (α ⊕ Fin n)) (x : M) :
    (liftT 1 t).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  ext (a | i)
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    have h1 : Fin.castAdd 1 i = i.castSucc := rfl
    rw [h1, Fin.snoc_castSucc]

private theorem realize_liftT_two (t : arithmeticLang.Term (α ⊕ Fin n)) (x y : M) :
    (liftT 2 t).realize (Sum.elim v (Fin.snoc (Fin.snoc xs x) y)) =
      t.realize (Sum.elim v xs) := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  ext (a | i)
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    have h1 : Fin.castAdd 2 i = i.castSucc.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem realize_liftT_four (t : arithmeticLang.Term (α ⊕ Fin n)) (a b c d : M) :
    (liftT 4 t).realize
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d)) =
      t.realize (Sum.elim v xs) := by
  simp only [liftT, Term.realize_relabel]
  congr 1
  ext (w | i)
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr]
    have h1 : Fin.castAdd 4 i = (((i.castSucc).castSucc).castSucc).castSucc := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

@[simp]
theorem realize_ltF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (ltF t₁ t₂).Realize v xs ↔
      aLT (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [ltF, aLT, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.Realize]
  refine iff_of_eq (congrArg (Structure.RelMap (L := arithmeticLang) ArithRel.lt) ?_)
  ext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Realization of `leF` as `aLE`. -/
theorem realize_leF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (leF t₁ t₂).Realize v xs ↔
      aLE (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [leF, aLE, BoundedFormula.realize_sup, realize_ltF, BoundedFormula.realize_bdEqual]

/-- Realization of `dvdF` as `aDvd`. -/
theorem realize_dvdF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (dvdF t₁ t₂).Realize v xs ↔
      aDvd (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [dvdF, aDvd, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_mulT,
    realize_bv, Fin.snoc_last, realize_liftT_one]

/-- Realization of `pi1F` as `aPi1`. -/
theorem realize_pi1F (t : arithmeticLang.Term (α ⊕ Fin n)) :
    (pi1F t).Realize v xs ↔ aPi1 (t.realize (Sum.elim v xs)) := by
  simp only [pi1F, aPi1, BoundedFormula.realize_all, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_ltF, realize_oneT, realize_mulT, realize_bv, realize_liftT_two]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  have h0 : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := rfl
  have h1 : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
  rw [h0, h1, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]

/-- Realization of `pi2F` as `aPi2`. -/
theorem realize_pi2F (t : arithmeticLang.Term (α ⊕ Fin n)) :
    (pi2F t).Realize v xs ↔ aPi2 (t.realize (Sum.elim v xs)) := by
  simp only [pi2F, aPi2, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_ltF, realize_oneT, realize_mulT, realize_bv,
    realize_liftT_four]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦
    exists_congr fun d ↦ ?_
  have h0 : (⟨n, by omega⟩ : Fin (n + 4)) = ((Fin.last n).castSucc.castSucc).castSucc := rfl
  have h1 : (⟨n + 1, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 1)).castSucc.castSucc := rfl
  have h2 : (⟨n + 2, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 2)).castSucc := rfl
  have h3 : (⟨n + 3, by omega⟩ : Fin (n + 4)) = Fin.last (n + 3) := rfl
  rw [h0, h1, h2, h3, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last,
    Fin.snoc_last, Fin.snoc_last]

/-- Realization of `coprimeF` as `aCoprime`. -/
theorem realize_coprimeF (t₁ t₂ : arithmeticLang.Term (α ⊕ Fin n)) :
    (coprimeF t₁ t₂).Realize v xs ↔
      aCoprime (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [coprimeF, aCoprime, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_dvdF, BoundedFormula.realize_bdEqual, realize_bv,
    realize_oneT, Fin.snoc_last, realize_liftT_one]

/-- Realization of `consecPrimeOpenF` as `aConsecPrimeAt`. -/
theorem realize_consecPrimeOpenF (a b u : arithmeticLang.Term (α ⊕ Fin n)) :
    (consecPrimeOpenF a b u).Realize v xs ↔
      aConsecPrimeAt (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs))
        (u.realize (Sum.elim v xs)) := by
  simp only [consecPrimeOpenF, aConsecPrimeAt, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, realize_pi2F, realize_ltF, realize_leF, and_assoc]

/-- Realization of `consecPrimeF` as `aConsecPrime`. -/
theorem realize_consecPrimeF (a b : arithmeticLang.Term (α ⊕ Fin n)) :
    (consecPrimeF a b).Realize v xs ↔
      aConsecPrime (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [consecPrimeF, aConsecPrime, BoundedFormula.realize_all, realize_consecPrimeOpenF,
    realize_liftT_one, realize_bv, Fin.snoc_last]

/-- Realization of `isPGoodF` as `aIsPGood`. -/
theorem realize_isPGoodF (p m : arithmeticLang.Term (α ⊕ Fin n)) :
    (isPGoodF p m).Realize v xs ↔
      aIsPGood (p.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs)) := by
  simp only [isPGoodF, aIsPGood, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_ltF, realize_leF, realize_oneT, realize_pi2F,
    realize_coprimeF, realize_bv, Fin.snoc_last, realize_liftT_one, realize_liftT_two, and_assoc]

/-- Realization of `notPGoodWitnessF` as `aNotPGoodWitness`. -/
theorem realize_notPGoodWitnessF (p m : arithmeticLang.Term (α ⊕ Fin n)) :
    (notPGoodWitnessF p m).Realize v xs ↔
      aNotPGoodWitness (p.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs)) := by
  simp only [notPGoodWitnessF, aNotPGoodWitness, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_coprimeF, realize_ltF, realize_leF, realize_oneT,
    realize_pi2F, realize_bv, Fin.snoc_last, realize_liftT_one, realize_liftT_two, and_assoc]

/-- Realization of `ax1` (associativity of addition). -/
theorem realize_ax1 :
    M ⊨ ax1 ↔ ∀ x y z : M, aAdd (aAdd x y) z = aAdd x (aAdd y z) := by
  simp only [Sentence.Realize, ax1, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_addT, realize_bv]
  rfl

/-- Realization of `ax2` (commutativity of addition). -/
theorem realize_ax2 : M ⊨ ax2 ↔ ∀ x y : M, aAdd x y = aAdd y x := by
  simp only [Sentence.Realize, ax2, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_addT, realize_bv]
  rfl

/-- Realization of `ax3` (associativity of multiplication). -/
theorem realize_ax3 :
    M ⊨ ax3 ↔ ∀ x y z : M, aMul (aMul x y) z = aMul x (aMul y z) := by
  simp only [Sentence.Realize, ax3, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_mulT, realize_bv]
  rfl

/-- Realization of `ax4` (commutativity of multiplication). -/
theorem realize_ax4 : M ⊨ ax4 ↔ ∀ x y : M, aMul x y = aMul y x := by
  simp only [Sentence.Realize, ax4, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_mulT, realize_bv]
  rfl

/-- Realization of `ax5` (left distributivity). -/
theorem realize_ax5 :
    M ⊨ ax5 ↔ ∀ x y z : M, aMul x (aAdd y z) = aAdd (aMul x y) (aMul x z) := by
  simp only [Sentence.Realize, ax5, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_addT, realize_mulT, realize_bv]
  rfl

/-- Realization of `ax6` (`x + 0 = x ∧ x · 0 = 0`). -/
theorem realize_ax6 : M ⊨ ax6 ↔ ∀ x : M, aAdd x aZero = x ∧ aMul x aZero = aZero := by
  simp only [Sentence.Realize, ax6, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_addT, realize_mulT,
    realize_zeroT, realize_bv]
  rfl

/-- Realization of `ax7` (`x · 1 = x`). -/
theorem realize_ax7 : M ⊨ ax7 ↔ ∀ x : M, aMul x aOne = x := by
  simp only [Sentence.Realize, ax7, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_bdEqual, realize_mulT, realize_oneT, realize_bv]
  rfl

/-- Realization of `ax8` (transitivity of `<`). -/
theorem realize_ax8 : M ⊨ ax8 ↔ ∀ x y z : M, aLT x y ∧ aLT y z → aLT x z := by
  simp only [Sentence.Realize, ax8, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_ltF, realize_bv]
  rfl

/-- Realization of `ax9` (irreflexivity of `<`). -/
theorem realize_ax9 : M ⊨ ax9 ↔ ∀ x : M, ¬aLT x x := by
  simp only [Sentence.Realize, ax9, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, realize_ltF, realize_bv]
  rfl

/-- Realization of `ax10` (trichotomy of `<`). -/
theorem realize_ax10 : M ⊨ ax10 ↔ ∀ x y : M, aLT x y ∨ x = y ∨ aLT y x := by
  simp only [Sentence.Realize, ax10, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_sup, realize_ltF, BoundedFormula.realize_bdEqual, realize_bv, or_assoc]
  rfl

/-- Realization of `ax11` (order compatibility with addition). -/
theorem realize_ax11 : M ⊨ ax11 ↔ ∀ x y z : M, aLT x y → aLT (aAdd x z) (aAdd y z) := by
  simp only [Sentence.Realize, ax11, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_ltF, realize_addT, realize_bv]
  rfl

/-- Realization of `ax12` (order compatibility with positive multiplication). -/
theorem realize_ax12 :
    M ⊨ ax12 ↔ ∀ x y z : M, aLT aZero z ∧ aLT x y → aLT (aMul x z) (aMul y z) := by
  simp only [Sentence.Realize, ax12, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_ltF, realize_zeroT,
    realize_mulT, realize_bv]
  rfl

/-- Realization of `ax13` (subtraction for `<`). -/
theorem realize_ax13 : M ⊨ ax13 ↔ ∀ x y : M, ∃ z : M, aLT x y → aAdd x z = y := by
  simp only [Sentence.Realize, ax13, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, realize_ltF,
    BoundedFormula.realize_bdEqual, realize_addT, realize_bv]
  rfl

/-- Realization of `ax14` (discreteness at `0 < 1`). -/
theorem realize_ax14 :
    M ⊨ ax14 ↔ ∀ x : M, aLT (aZero : M) aOne ∧ (aLT aZero x → aLT aOne x ∨ x = aOne) := by
  simp only [Sentence.Realize, ax14, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    realize_ltF, realize_zeroT, realize_oneT, BoundedFormula.realize_bdEqual, realize_bv]
  rfl

/-- Realization of `ax15` (nonnegativity). -/
theorem realize_ax15 : M ⊨ ax15 ↔ ∀ x : M, aLT aZero x ∨ x = aZero := by
  simp only [Sentence.Realize, ax15, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_sup, realize_ltF, realize_zeroT, BoundedFormula.realize_bdEqual,
    realize_bv]
  rfl

/-- Construct `M ⊨ paMinus` by verifying the 15 axioms `A1`–`A15`. -/
theorem models_paMinus_of_axioms
    (h1 : ∀ x y z : M, aAdd (aAdd x y) z = aAdd x (aAdd y z))
    (h2 : ∀ x y : M, aAdd x y = aAdd y x)
    (h3 : ∀ x y z : M, aMul (aMul x y) z = aMul x (aMul y z))
    (h4 : ∀ x y : M, aMul x y = aMul y x)
    (h5 : ∀ x y z : M, aMul x (aAdd y z) = aAdd (aMul x y) (aMul x z))
    (h6 : ∀ x : M, aAdd x aZero = x ∧ aMul x aZero = aZero)
    (h7 : ∀ x : M, aMul x aOne = x)
    (h8 : ∀ x y z : M, aLT x y ∧ aLT y z → aLT x z)
    (h9 : ∀ x : M, ¬aLT x x)
    (h10 : ∀ x y : M, aLT x y ∨ x = y ∨ aLT y x)
    (h11 : ∀ x y z : M, aLT x y → aLT (aAdd x z) (aAdd y z))
    (h12 : ∀ x y z : M, aLT aZero z ∧ aLT x y → aLT (aMul x z) (aMul y z))
    (h13 : ∀ x y : M, ∃ z : M, aLT x y → aAdd x z = y)
    (h14 : ∀ x : M, aLT (aZero : M) aOne ∧ (aLT aZero x → aLT aOne x ∨ x = aOne))
    (h15 : ∀ x : M, aLT aZero x ∨ x = aZero) : M ⊨ paMinus := by
  rw [Theory.model_iff]
  intro φ hφ
  simp only [paMinus, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact realize_ax1.2 h1
  · exact realize_ax2.2 h2
  · exact realize_ax3.2 h3
  · exact realize_ax4.2 h4
  · exact realize_ax5.2 h5
  · exact realize_ax6.2 h6
  · exact realize_ax7.2 h7
  · exact realize_ax8.2 h8
  · exact realize_ax9.2 h9
  · exact realize_ax10.2 h10
  · exact realize_ax11.2 h11
  · exact realize_ax12.2 h12
  · exact realize_ax13.2 h13
  · exact realize_ax14.2 h14
  · exact realize_ax15.2 h15

/-- Realization of `ax16` (existence of successor prime). -/
theorem realize_ax16 :
    M ⊨ ax16 ↔
      ∀ p : M, ∃ q : M, ∀ u : M,
        aPi2 p → aLT p q ∧ aPi2 q ∧ (aPi2 u ∧ aLT p u → aLE q u) := by
  simp only [Sentence.Realize, ax16, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_bv, and_assoc]
  rfl

/-- Realization of `ax17` (existence of predecessor prime for primes `> 2̄`). -/
theorem realize_ax17 :
    M ⊨ ax17 ↔
      ∀ p : M, ∃ q : M, ∀ u : M,
        aLT (aNum 2) p ∧ aPi2 p → aLT q p ∧ aPi2 q ∧ (aPi2 u ∧ aLT u p → aLE u q) := by
  simp only [Sentence.Realize, ax17, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_numeralT, realize_bv, and_assoc]
  rfl

/-- Realization of `ax18` (largest prime whose square is `< n`, for `n > 4̄`). -/
theorem realize_ax18 :
    M ⊨ ax18 ↔
      ∀ n : M, ∃ p : M, ∀ q : M,
        aLT (aNum 4) n →
          aPi2 p ∧ aLT (aMul p p) n ∧ (aLT p q ∧ aPi2 q → aLE n (aMul q q)) := by
  simp only [Sentence.Realize, ax18, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_numeralT, realize_sqT, realize_bv, and_assoc]
  rfl

/-- Realization of `ax19` (`17̄ < q ∧ σ(r, p) ∧ σ(p, q) → q² < 2̄ · p · r`). -/
theorem realize_ax19 :
    M ⊨ ax19 ↔
      ∀ r p q : M,
        aLT (aNum 17) q ∧ aConsecPrime r p ∧ aConsecPrime p q →
          aLT (aMul q q) (aMul (aMul (aNum 2) p) r) := by
  simp only [Sentence.Realize, ax19, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_consecPrimeF, realize_ltF,
    realize_numeralT, realize_sqT, realize_mulT, realize_bv, and_assoc]
  rfl

/-- Realization of `ax20` (every `n > 1` has a prime divisor). -/
theorem realize_ax20 :
    M ⊨ ax20 ↔ ∀ n : M, ∃ p : M, aLT aOne n → aPi2 p ∧ aDvd p n := by
  simp only [Sentence.Realize, ax20, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_ltF, realize_oneT, realize_pi2F, realize_dvdF, realize_bv]
  rfl

/-- Realization of `ax21` (quotient of `q²` by preceding prime `p`). -/
theorem realize_ax21 :
    M ⊨ ax21 ↔
      ∀ p q : M, ∃ k : M,
        aConsecPrime p q →
          aLT (aMul k p) (aMul q q) ∧ aLT (aMul q q) (aMul (aAdd k aOne) p) := by
  simp only [Sentence.Realize, ax21, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_consecPrimeF, realize_ltF, realize_mulT, realize_addT, realize_oneT, realize_sqT,
    realize_bv]
  rfl

/-- Realization of `gsWeak`. -/
theorem realize_gsWeak :
    M ⊨ gsWeak ↔
      ∀ p : M, ∃ n : M, ∀ m : M, aPi2 p ∧ aLE n m → aNotPGoodWitness p m := by
  simp only [Sentence.Realize, gsWeak, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_leF, realize_notPGoodWitnessF, realize_bv]
  rfl

/-- Realization of `gsStrong`. -/
theorem realize_gsStrong :
    M ⊨ gsStrong ↔
      ∀ p : M, ∃ n : M,
        aPi2 p → aIsPGood p n ∧ ∀ m : M, aLT n m → aNotPGoodWitness p m := by
  simp only [Sentence.Realize, gsStrong, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_isPGoodF, realize_ltF, realize_notPGoodWitnessF, realize_bv]
  rfl

/-- Realization of `pi2ImpPi1Sentence`. -/
theorem realize_pi2ImpPi1Sentence :
    M ⊨ pi2ImpPi1Sentence ↔ ∀ x : M, aPi2 x → aPi1 x := by
  simp only [Sentence.Realize, pi2ImpPi1Sentence, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_pi2F, realize_pi1F, realize_bv]
  rfl

/-- Realization of `ax16Literal`. -/
theorem realize_ax16Literal :
    M ⊨ ax16Literal ↔
      ∀ p : M, ∃ q : M, ∀ u : M,
        aPi2 p → (aLT p q ∧ aPi2 q ∧ aPi2 u ∧ aLT p u → aLE q u) := by
  simp only [Sentence.Realize, ax16Literal, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_bv, and_assoc]
  rfl

/-- Realization of `ax17NoGtTwo`. -/
theorem realize_ax17NoGtTwo :
    M ⊨ ax17NoGtTwo ↔
      ∀ p : M, ∃ q : M, ∀ u : M,
        aPi2 p → aLT q p ∧ aPi2 q ∧ (aPi2 u ∧ aLT u p → aLE u q) := by
  simp only [Sentence.Realize, ax17NoGtTwo, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_bv, and_assoc]
  rfl

/-- Realization of `ax19LiteralPrenexU`. -/
theorem realize_ax19LiteralPrenexU :
    M ⊨ ax19LiteralPrenexU ↔
      ∀ r p q u : M,
        aLT (aNum 17) q ∧ aConsecPrimeAt r p u ∧ aConsecPrimeAt p q u →
          aLT (aMul q q) (aMul (aMul (aNum 2) p) r) := by
  simp only [Sentence.Realize, ax19LiteralPrenexU, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_consecPrimeOpenF, realize_ltF,
    realize_numeralT, realize_sqT, realize_mulT, realize_bv, and_assoc]
  rfl

/-- Realization of `ax21LiteralPrenexU`. -/
theorem realize_ax21LiteralPrenexU :
    M ⊨ ax21LiteralPrenexU ↔
      ∀ p q u : M, ∃ k : M,
        aConsecPrimeAt p q u →
          aLT (aMul k p) (aMul q q) ∧ aLT (aMul q q) (aMul (aAdd k aOne) p) := by
  simp only [Sentence.Realize, ax21LiteralPrenexU, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_consecPrimeOpenF, realize_ltF, realize_mulT, realize_addT, realize_oneT, realize_sqT,
    realize_bv]
  rfl

/-- Realization of `gsStrongLiteralLe`. -/
theorem realize_gsStrongLiteralLe :
    M ⊨ gsStrongLiteralLe ↔
      ∀ p : M, ∃ n : M,
        aPi2 p → aIsPGood p n ∧ ∀ m : M, aLE n m → aNotPGoodWitness p m := by
  simp only [Sentence.Realize, gsStrongLiteralLe, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_isPGoodF, realize_leF, realize_notPGoodWitnessF, realize_bv]
  rfl

/-- Realization of `gsStrongLiteralPrenexV`. -/
theorem realize_gsStrongLiteralPrenexV :
    M ⊨ gsStrongLiteralPrenexV ↔
      ∀ p : M, ∃ n : M,
        aPi2 p →
          (∀ t v : M,
            (aLT aOne t ∧ aLT t n ∧ aCoprime t n ∧ (aLE v p ∧ aPi2 v → aCoprime v t)) →
              aPi2 t) ∧
          (∀ m : M, aLT n m → aNotPGoodWitness p m) := by
  simp only [Sentence.Realize, gsStrongLiteralPrenexV, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_pi2F, realize_ltF, realize_leF, realize_coprimeF, realize_oneT,
    realize_notPGoodWitnessF, realize_bv, and_assoc]
  rfl

end Semantics

section PAMinusArithmetic

variable {M : Type*} [arithmeticLang.Structure M] [M ⊨ paMinus]

/-- Extract an individual axiom from `M ⊨ paMinus`. -/
theorem models_of_paMinus {φ : arithmeticLang.Sentence} (hφ : φ ∈ paMinus) : M ⊨ φ :=
  Theory.realize_sentence_of_mem paMinus hφ

/-- Associativity of addition in `PA⁻` (A1). -/
theorem pa_add_assoc (x y z : M) : aAdd (aAdd x y) z = aAdd x (aAdd y z) :=
  realize_ax1.1 (models_of_paMinus (by simp [paMinus])) x y z

/-- Commutativity of addition in `PA⁻` (A2). -/
theorem pa_add_comm (x y : M) : aAdd x y = aAdd y x :=
  realize_ax2.1 (models_of_paMinus (by simp [paMinus])) x y

/-- Associativity of multiplication in `PA⁻` (A3). -/
theorem pa_mul_assoc (x y z : M) : aMul (aMul x y) z = aMul x (aMul y z) :=
  realize_ax3.1 (models_of_paMinus (by simp [paMinus])) x y z

/-- Commutativity of multiplication in `PA⁻` (A4). -/
theorem pa_mul_comm (x y : M) : aMul x y = aMul y x :=
  realize_ax4.1 (models_of_paMinus (by simp [paMinus])) x y

/-- Left distributivity in `PA⁻` (A5). -/
theorem pa_left_distrib (x y z : M) : aMul x (aAdd y z) = aAdd (aMul x y) (aMul x z) :=
  realize_ax5.1 (models_of_paMinus (by simp [paMinus])) x y z

/-- Right distributivity in `PA⁻`. -/
theorem pa_right_distrib (x y z : M) : aMul (aAdd x y) z = aAdd (aMul x z) (aMul y z) := by
  rw [pa_mul_comm, pa_left_distrib, pa_mul_comm z x, pa_mul_comm z y]

/-- Right additive identity in `PA⁻` (A6). -/
theorem pa_add_zero (x : M) : aAdd x aZero = x :=
  (realize_ax6.1 (models_of_paMinus (by simp [paMinus])) x).1

/-- Left additive identity in `PA⁻`. -/
theorem pa_zero_add (x : M) : aAdd aZero x = x := by
  rw [pa_add_comm, pa_add_zero]

/-- Right multiplicative absorption by `0` in `PA⁻` (A6). -/
theorem pa_mul_zero (x : M) : aMul x aZero = aZero :=
  (realize_ax6.1 (models_of_paMinus (by simp [paMinus])) x).2

/-- Left multiplicative absorption by `0` in `PA⁻`. -/
theorem pa_zero_mul (x : M) : aMul aZero x = aZero := by
  rw [pa_mul_comm, pa_mul_zero]

/-- Right multiplicative identity in `PA⁻` (A7). -/
theorem pa_mul_one (x : M) : aMul x aOne = x :=
  realize_ax7.1 (models_of_paMinus (by simp [paMinus])) x

/-- Left multiplicative identity in `PA⁻`. -/
theorem pa_one_mul (x : M) : aMul aOne x = x := by
  rw [pa_mul_comm, pa_mul_one]

/-- Transitivity of `<` in `PA⁻` (A8). -/
theorem pa_lt_trans {x y z : M} (hxy : aLT x y) (hyz : aLT y z) : aLT x z :=
  realize_ax8.1 (models_of_paMinus (by simp [paMinus])) x y z ⟨hxy, hyz⟩

/-- Irreflexivity of `<` in `PA⁻` (A9). -/
theorem pa_lt_irrefl (x : M) : ¬aLT x x :=
  realize_ax9.1 (models_of_paMinus (by simp [paMinus])) x

/-- Trichotomy of `<` in `PA⁻` (A10). -/
theorem pa_lt_trichotomy (x y : M) : aLT x y ∨ x = y ∨ aLT y x :=
  realize_ax10.1 (models_of_paMinus (by simp [paMinus])) x y

/-- Strict order compatibility with right addition in `PA⁻` (A11). -/
theorem pa_add_lt_add_right {x y : M} (h : aLT x y) (z : M) : aLT (aAdd x z) (aAdd y z) :=
  realize_ax11.1 (models_of_paMinus (by simp [paMinus])) x y z h

/-- Strict order compatibility with left addition in `PA⁻`. -/
theorem pa_add_lt_add_left {x y : M} (h : aLT x y) (z : M) : aLT (aAdd z x) (aAdd z y) := by
  rw [pa_add_comm z x, pa_add_comm z y]
  exact pa_add_lt_add_right h z

/-- Strict order compatibility with positive right multiplication in `PA⁻` (A12). -/
theorem pa_mul_lt_mul_right {x y z : M} (hz : aLT aZero z) (hxy : aLT x y) :
    aLT (aMul x z) (aMul y z) :=
  realize_ax12.1 (models_of_paMinus (by simp [paMinus])) x y z ⟨hz, hxy⟩

/-- Strict order compatibility with positive left multiplication in `PA⁻`. -/
theorem pa_mul_lt_mul_left {x y z : M} (hz : aLT aZero z) (hxy : aLT x y) :
    aLT (aMul z x) (aMul z y) := by
  rw [pa_mul_comm z x, pa_mul_comm z y]
  exact pa_mul_lt_mul_right hz hxy

/-- Subtraction for `<` in `PA⁻` (A13). -/
theorem pa_exists_add_of_lt {x y : M} (h : aLT x y) : ∃ z : M, aAdd x z = y := by
  obtain ⟨z, hz⟩ := realize_ax13.1 (models_of_paMinus (by simp [paMinus])) x y
  exact ⟨z, hz h⟩

/-- Positivity of `1` in `PA⁻` (A14). -/
theorem pa_zero_lt_one : aLT (aZero : M) aOne :=
  (realize_ax14.1 (models_of_paMinus (by simp [paMinus])) aZero).1

/-- Discreteness at `1` in `PA⁻` (A14): every positive element is `≥ 1`. -/
theorem pa_one_le_of_pos {x : M} (hx : aLT aZero x) : aLE aOne x := by
  rcases (realize_ax14.1 (models_of_paMinus (by simp [paMinus])) x).2 hx with h | rfl
  · exact Or.inl h
  · exact Or.inr rfl

/-- Nonnegativity in `PA⁻` (A15): `0 ≤ x` for all `x`. -/
theorem pa_zero_le (x : M) : aLE aZero x :=
  (realize_ax15.1 (models_of_paMinus (by simp [paMinus])) x).imp id Eq.symm

/-- Asymmetry of `<` in `PA⁻`. -/
theorem pa_lt_asymm {x y : M} (h : aLT x y) : ¬aLT y x :=
  fun h' ↦ pa_lt_irrefl x (pa_lt_trans h h')

/-- Inequality from `<` in `PA⁻`. -/
theorem pa_ne_of_lt {x y : M} (h : aLT x y) : x ≠ y :=
  fun h' ↦ pa_lt_irrefl x (h' ▸ h)

omit [M ⊨ paMinus] in
/-- Reflexivity of `aLE`. -/
theorem pa_le_refl (x : M) : aLE x x := Or.inr rfl

omit [M ⊨ paMinus] in
/-- Strict inequality implies weak inequality `aLE`. -/
theorem pa_le_of_lt {x y : M} (h : aLT x y) : aLE x y := Or.inl h

/-- Transitivity of `aLE` in `PA⁻`. -/
theorem pa_le_trans {x y z : M} (hxy : aLE x y) (hyz : aLE y z) : aLE x z := by
  rcases hxy with hxy | rfl
  · rcases hyz with hyz | rfl
    · exact Or.inl (pa_lt_trans hxy hyz)
    · exact Or.inl hxy
  · exact hyz

/-- Mixed transitivity `aLT` then `aLE` in `PA⁻`. -/
theorem pa_lt_of_lt_of_le {x y z : M} (hxy : aLT x y) (hyz : aLE y z) : aLT x z := by
  rcases hyz with hyz | rfl
  · exact pa_lt_trans hxy hyz
  · exact hxy

/-- Mixed transitivity `aLE` then `aLT` in `PA⁻`. -/
theorem pa_lt_of_le_of_lt {x y z : M} (hxy : aLE x y) (hyz : aLT y z) : aLT x z := by
  rcases hxy with hxy | rfl
  · exact pa_lt_trans hxy hyz
  · exact hyz

/-- Antisymmetry of `aLE` in `PA⁻`. -/
theorem pa_le_antisymm {x y : M} (hxy : aLE x y) (hyx : aLE y x) : x = y := by
  rcases hxy with hxy | rfl
  · rcases hyx with hyx | rfl
    · exact False.elim (pa_lt_asymm hxy hyx)
    · rfl
  · rfl

/-- Negation of reversed strict inequality from `aLE` in `PA⁻`. -/
theorem pa_not_lt_of_le {x y : M} (h : aLE x y) : ¬aLT y x := by
  rcases h with h | rfl
  · exact pa_lt_asymm h
  · exact pa_lt_irrefl x

/-- `aLE` from negated strict inequality in `PA⁻`. -/
theorem pa_le_of_not_lt {x y : M} (h : ¬aLT y x) : aLE x y := by
  rcases pa_lt_trichotomy x y with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact Or.inr rfl
  · exact False.elim (h hgt)

/-- Strict inequality from negated `aLE` in `PA⁻`. -/
theorem pa_lt_of_not_le {x y : M} (h : ¬aLE y x) : aLT x y := by
  rcases pa_lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (h (Or.inr rfl))
  · exact False.elim (h (Or.inl hgt))

/-- Monotonicity of right addition with respect to `aLE` in `PA⁻`. -/
theorem pa_add_le_add_right {x y : M} (h : aLE x y) (z : M) : aLE (aAdd x z) (aAdd y z) := by
  rcases h with h | rfl
  · exact Or.inl (pa_add_lt_add_right h z)
  · exact Or.inr rfl

/-- Monotonicity of left addition with respect to `aLE` in `PA⁻`. -/
theorem pa_add_le_add_left {x y : M} (h : aLE x y) (z : M) : aLE (aAdd z x) (aAdd z y) := by
  rcases h with h | rfl
  · exact Or.inl (pa_add_lt_add_left h z)
  · exact Or.inr rfl

/-- Monotonicity of right multiplication with respect to `aLE` in `PA⁻`. -/
theorem pa_mul_le_mul_right {x y z : M} (h : aLE x y) : aLE (aMul x z) (aMul y z) := by
  rcases pa_zero_le z with hz | hz
  · rcases h with h | rfl
    · exact Or.inl (pa_mul_lt_mul_right hz h)
    · exact Or.inr rfl
  · rw [← hz, pa_mul_zero, pa_mul_zero]
    exact Or.inr rfl

/-- Monotonicity of left multiplication with respect to `aLE` in `PA⁻`. -/
theorem pa_mul_le_mul_left {x y z : M} (h : aLE x y) : aLE (aMul z x) (aMul z y) := by
  rw [pa_mul_comm z x, pa_mul_comm z y]
  exact pa_mul_le_mul_right h

/-- Left cancellation of positive multiplication in `PA⁻`. -/
theorem pa_mul_cancel_left {z x y : M} (hz : aLT aZero z) (h : aMul z x = aMul z y) : x = y := by
  rcases pa_lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (pa_ne_of_lt (pa_mul_lt_mul_left hz hlt) h)
  · rfl
  · exact False.elim (pa_ne_of_lt (pa_mul_lt_mul_left hz hgt) h.symm)

/-- Right cancellation of positive multiplication in `PA⁻`. -/
theorem pa_mul_cancel_right {z x y : M} (hz : aLT aZero z) (h : aMul x z = aMul y z) : x = y := by
  rw [pa_mul_comm x z, pa_mul_comm y z] at h
  exact pa_mul_cancel_left hz h

/-- Right cancellation of addition in `PA⁻`. -/
theorem pa_add_cancel_right {z x y : M} (h : aAdd x z = aAdd y z) : x = y := by
  rcases pa_lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (pa_ne_of_lt (pa_add_lt_add_right hlt z) h)
  · rfl
  · exact False.elim (pa_ne_of_lt (pa_add_lt_add_right hgt z) h.symm)

/-- Product of positive elements is positive in `PA⁻`. -/
theorem pa_mul_pos {x y : M} (hx : aLT aZero x) (hy : aLT aZero y) : aLT aZero (aMul x y) := by
  have h := pa_mul_lt_mul_right hy hx
  rwa [pa_zero_mul] at h

/-- The only unit in a model of `PA⁻` is `1`. -/
theorem pa_eq_one_of_mul_eq_one {a b : M} (h : aMul a b = aOne) : a = aOne ∧ b = aOne := by
  have ha0 : aLT aZero a := by
    rcases pa_zero_le a with hpos | h0
    · exact hpos
    · rw [← h0, pa_zero_mul] at h
      exact False.elim (pa_ne_of_lt pa_zero_lt_one h)
  have hb0 : aLT aZero b := by
    rcases pa_zero_le b with hpos | h0
    · exact hpos
    · rw [← h0, pa_mul_zero] at h
      exact False.elim (pa_ne_of_lt pa_zero_lt_one h)
  have ha1 : aLE aOne a := pa_one_le_of_pos ha0
  have hb1 : aLE aOne b := pa_one_le_of_pos hb0
  have ha : a = aOne := by
    rcases ha1 with hgt | hEq
    · have h1 : aLT b (aMul a b) := by
        have := pa_mul_lt_mul_right hb0 hgt
        rwa [pa_one_mul] at this
      rw [h] at h1
      exact False.elim (pa_not_lt_of_le hb1 h1)
    · exact hEq.symm
  rw [ha, pa_one_mul] at h
  exact ⟨ha, h⟩

/-- Every prime (`π₂`) in a model of `PA⁻` is irreducible (`π₁`). -/
theorem pa_pi1_of_pi2 {x : M} (hx : aPi2 x) : aPi1 x := by
  intro a b
  have h1x : aLT aOne x := (hx a b aOne).choose_spec.1
  refine ⟨h1x, fun hab ↦ ?_⟩
  obtain ⟨d, _, hd⟩ := hx a b aOne
  rw [pa_mul_one] at hd
  have hx0 : aLT aZero x := pa_lt_trans pa_zero_lt_one h1x
  rcases hd hab with hda | hdb
  · have hmul : aMul x (aMul d b) = aMul x aOne := by
      rw [← pa_mul_assoc, hda, ← hab, pa_mul_one]
    have hdb1 : aMul d b = aOne := pa_mul_cancel_left hx0 hmul
    exact Or.inr (pa_eq_one_of_mul_eq_one hdb1).2
  · have hmul : aMul x (aMul d a) = aMul x aOne := by
      rw [← pa_mul_assoc, hdb, pa_mul_comm, ← hab, pa_mul_one]
    have hda1 : aMul d a = aOne := pa_mul_cancel_left hx0 hmul
    exact Or.inl (pa_eq_one_of_mul_eq_one hda1).2

end PAMinusArithmetic

/-- **Equation (3) (Section 2)**: `PA⁻ ⊨ ∀ x, π₂(x) → π₁(x)`. Every prime element in a model of
`PA⁻` is irreducible. -/
theorem eq_3_pi2_imp_pi1 : paMinus ⊨ᵇ pi2ImpPi1Sentence := by
  rw [Theory.models_sentence_iff]
  intro M
  exact realize_pi2ImpPi1Sentence.2 fun x hx ↦ pa_pi1_of_pi2 hx

/-- `paMinus` is a subtheory of `theorySigma`. -/
theorem paMinus_subset_theorySigma : paMinus ⊆ theorySigma := Set.subset_union_left

/-- `ax16` belongs to `theorySigma`. -/
theorem ax16_mem_theorySigma : ax16 ∈ theorySigma := Or.inr (by simp)

/-- `ax17` belongs to `theorySigma`. -/
theorem ax17_mem_theorySigma : ax17 ∈ theorySigma := Or.inr (by simp)

/-- `ax18` belongs to `theorySigma`. -/
theorem ax18_mem_theorySigma : ax18 ∈ theorySigma := Or.inr (by simp)

/-- `ax19` belongs to `theorySigma`. -/
theorem ax19_mem_theorySigma : ax19 ∈ theorySigma := Or.inr (by simp)

/-- `theorySigma` is a subtheory of `theorySigmaPrime`. -/
theorem theorySigma_subset_theorySigmaPrime : theorySigma ⊆ theorySigmaPrime :=
  Set.subset_union_left

/-- `ax20` belongs to `theorySigmaPrime`. -/
theorem ax20_mem_theorySigmaPrime : ax20 ∈ theorySigmaPrime := Or.inr (by simp)

/-- `ax21` belongs to `theorySigmaPrime`. -/
theorem ax21_mem_theorySigmaPrime : ax21 ∈ theorySigmaPrime := Or.inr (by simp)

/-- Construct `M ⊨ theorySigma` from models of `paMinus` and `A16`–`A19`. -/
theorem models_theorySigma_of {M : Type*} [arithmeticLang.Structure M]
    (hpa : M ⊨ paMinus) (h16 : M ⊨ ax16) (h17 : M ⊨ ax17) (h18 : M ⊨ ax18) (h19 : M ⊨ ax19) :
    M ⊨ theorySigma := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact hpa.realize_of_mem φ hφ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> assumption

/-- Construct `M ⊨ theorySigmaPrime` from models of `theorySigma`, `A20`, and `A21`. -/
theorem models_theorySigmaPrime_of {M : Type*} [arithmeticLang.Structure M]
    (hs : M ⊨ theorySigma) (h20 : M ⊨ ax20) (h21 : M ⊨ ax21) : M ⊨ theorySigmaPrime := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact hs.realize_of_mem φ hφ
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl <;> assumption

end Papers.arxiv_2506_08256
