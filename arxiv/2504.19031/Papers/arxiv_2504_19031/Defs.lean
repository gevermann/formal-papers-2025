module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Offutt, "Automatic Bounds on
   Constant Term Sequences Modulo Primes", arXiv:2504.19031 (v1),
   https://arxiv.org/abs/2504.19031v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.BalancedPath
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant Term Sequences, Cardinal Lattice Walks, and Base-2 Automata

Core definitions and foundational results for constant term sequences of univariate and
multivariate Laurent polynomials, symmetric Laurent degrees, two-dimensional cardinal lattice paths
returning to the origin, and the illustrative four-state base-2 deterministic finite automaton with
output, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_19031.MvLaurentPoly`, `mvVar`, `mvVarInv`, `mvConstantTerm`,
  `mvConstantTermSeq`: multivariate Laurent polynomials over `Fin m → ℤ`, coordinate monomials
  `x_i` and `x_i⁻¹`, constant term extraction `\mathrm{ct}[F]`, and constant term sequences
  `A(n) = \mathrm{ct}[P(x)^n Q(x)]`.
- `Papers.arxiv_2504_19031.constantTerm`, `constantTermSeq`, `modConstantTermSeq`,
  `univariateMvLaurentEquiv`: univariate Laurent constant term operators on `R[T;T⁻¹]`, modular
  constant term sequences `A_p(n) = \mathrm{ct}(P^n) \bmod p`, and the `R`-algebra equivalence
  `R[T;T⁻¹] ≃ₐ[R] AddMonoidAlgebra R (Fin 1 → ℤ)`.
- `Papers.arxiv_2504_19031.mvLaurentDeg`, `laurentDeg`: symmetric maximum-coordinate Laurent
  degree `\deg(P)` with support bounds, subadditivity under multiplication, power bounds, and
  monotonicity under coefficient ring homomorphisms.
- `Papers.arxiv_2504_19031.cardinalStepSet`, `OriginReturningCardinalPath`, `cardinalWalkPoly`,
  `mvConstantTermSeq_cardinalWalkPoly_eq_card`, `originReturn_iff_stepCounts_eq`,
  `mvConstantTermSeq_cardinalWalkPoly_even`, `mvConstantTermSeq_cardinalWalkPoly_of_odd`:
  combinatorial and closed-form analysis of `P(x, y) = x⁻¹ + x + y⁻¹ + y`, step-balance
  characterization (`L = R` and `D = U`), central binomial square formula `\binom{2k}{k}^2`, odd
  vanishing, initial sequence terms `n = 0, …, 8`, and the three explicit 6-step paths.
- `Papers.arxiv_2504_19031.base2ExampleDFAO`, `base2ExampleSeq`, `isAutomatic_base2ExampleSeq`,
  `output_eval_base2ExampleDFAO_append_zero`: the four-state base-2 finite automaton over `𝔽_2`,
  automaticity of its sequence, trailing-zero padding invariance, and state runs for `n = 0, …, 4`.

## Source correspondence

- `main.tex`, Section 1 (Introduction, lines 68–73):
  `modConstantTermSeq`, `modConstantTermSeq_eq_constantTermSeq_map`,
  `dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero`.
- `main.tex`, Section 2, Definition 2.1 (lines 81–90):
  `mvConstantTerm`, `mvConstantTermSeq`, `constantTerm`, `constantTermSeq`,
  `univariateMvLaurentEquiv`.
- `main.tex`, Section 2.1 (Motivating Example and TikZ diagram,
  lines 92–143): `cardinalStepSet`, `OriginReturningCardinalPath`, `cardinalWalkPoly`,
  `mvConstantTermSeq_cardinalWalkPoly_eq_card`, `originReturn_iff_stepCounts_eq`,
  `mvConstantTermSeq_cardinalWalkPoly_even`, `mvConstantTermSeq_cardinalWalkPoly_of_odd`,
  `mvConstantTermSeq_cardinalWalkPoly_pos_of_even`, `card_originReturningCardinalPath_six`,
  `cardinalPathRURDLL`, `cardinalPathUULDDR`, `cardinalPathDLDRUU`.
- `main.tex`, Section 2.2, Figure 1 (`\label{fig:base2fsm}`,
  lines 168–202): `base2ExampleDFAO`, `base2ExampleSeq`, `isAutomatic_base2ExampleSeq`,
  `output_eval_base2ExampleDFAO_append_zero`, and the explicit runs for `n = 0, 1, 2, 3, 4`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LaurentPolynomial
open Finset

namespace Papers.arxiv_2504_19031

/-! ### Multivariate Laurent Polynomials and Constant Term Sequences -/

/-- Multivariate Laurent polynomial ring in `m` variables with coefficients in `R`, modeled as the
additive monoid algebra `AddMonoidAlgebra R (Fin m → ℤ)`. -/
abbrev MvLaurentPoly (R : Type*) [Semiring R] (m : ℕ) : Type _ :=
  AddMonoidAlgebra R (Fin m → ℤ)

/-- The `i`-th positive coordinate variable `x_i` in `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def mvVar (R : Type*) [Semiring R] {m : ℕ} (i : Fin m) :
    AddMonoidAlgebra R (Fin m → ℤ) :=
  AddMonoidAlgebra.single (Pi.single i 1) 1

/-- Definitional characterization of `mvVar`. -/
theorem mvVar_def (R : Type*) [Semiring R] {m : ℕ} (i : Fin m) :
    mvVar R i = AddMonoidAlgebra.single (Pi.single i 1) 1 := rfl

/-- The `i`-th inverse coordinate variable `x_i⁻¹` in `AddMonoidAlgebra R (Fin m → ℤ)`. -/
noncomputable def mvVarInv (R : Type*) [Semiring R] {m : ℕ} (i : Fin m) :
    AddMonoidAlgebra R (Fin m → ℤ) :=
  AddMonoidAlgebra.single (Pi.single i (-1)) 1

/-- Definitional characterization of `mvVarInv`. -/
theorem mvVarInv_def (R : Type*) [Semiring R] {m : ℕ} (i : Fin m) :
    mvVarInv R i = AddMonoidAlgebra.single (Pi.single i (-1)) 1 := rfl

section MvLaurentSemiring

variable {R S : Type*} [Semiring R] [Semiring S] {m : ℕ}

@[simp, grind =] theorem coeff_mvVar (i : Fin m) (e : Fin m → ℤ) :
    (mvVar R i).coeff e = if Pi.single i 1 = e then 1 else 0 := by
  simp [mvVar_def, Finsupp.single_apply]

@[simp, grind =] theorem coeff_mvVarInv (i : Fin m) (e : Fin m → ℤ) :
    (mvVarInv R i).coeff e = if Pi.single i (-1) = e then 1 else 0 := by
  simp [mvVarInv_def, Finsupp.single_apply]

@[simp, grind =] theorem mvVar_mul_mvVarInv (i : Fin m) : mvVar R i * mvVarInv R i = 1 := by
  rw [mvVar_def, mvVarInv_def, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add,
    add_neg_cancel, Pi.single_zero, AddMonoidAlgebra.one_def]

@[simp, grind =] theorem mvVarInv_mul_mvVar (i : Fin m) : mvVarInv R i * mvVar R i = 1 := by
  rw [mvVarInv_def, mvVar_def, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add,
    neg_add_cancel, Pi.single_zero, AddMonoidAlgebra.one_def]

@[simp, grind =] theorem mapRingHom_mvVar (φ : R →+* S) (i : Fin m) :
    AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ (mvVar R i) = mvVar S i := by simp [mvVar_def]

@[simp, grind =] theorem mapRingHom_mvVarInv (φ : R →+* S) (i : Fin m) :
    AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ (mvVarInv R i) = mvVarInv S i := by
  simp [mvVarInv_def]

/-- Constant term `\mathrm{ct}[F]` of an `m`-variate Laurent polynomial `F`, extracting the
coefficient of the zero exponent vector `0 : Fin m → ℤ`. -/
def mvConstantTerm (F : AddMonoidAlgebra R (Fin m → ℤ)) : R := F.coeff 0

/-- Definitional characterization of `mvConstantTerm`. -/
theorem mvConstantTerm_def (F : AddMonoidAlgebra R (Fin m → ℤ)) : mvConstantTerm F = F.coeff 0 :=
  rfl

@[simp, grind =] theorem mvConstantTerm_zero :
    mvConstantTerm (0 : AddMonoidAlgebra R (Fin m → ℤ)) = 0 := rfl

@[simp, grind =] theorem mvConstantTerm_one :
    mvConstantTerm (1 : AddMonoidAlgebra R (Fin m → ℤ)) = 1 := by simp [mvConstantTerm_def]

@[simp, grind =] theorem mvConstantTerm_add (F G : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTerm (F + G) = mvConstantTerm F + mvConstantTerm G := rfl

@[simp, grind =] theorem mvConstantTerm_sum {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTerm (∑ i ∈ s, f i) = ∑ i ∈ s, mvConstantTerm (f i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, mvConstantTerm_add, ih]

@[simp, grind =] theorem mvConstantTerm_smul {A : Type*} [SMulZeroClass A R] (c : A)
    (F : AddMonoidAlgebra R (Fin m → ℤ)) : mvConstantTerm (c • F) = c • mvConstantTerm F := rfl

@[simp, grind =] theorem mvConstantTerm_single (e : Fin m → ℤ) (r : R) :
    mvConstantTerm (AddMonoidAlgebra.single e r) = if e = 0 then r else 0 := by
  simp [mvConstantTerm_def, Finsupp.single_apply]

/-- Applying a coefficient ring homomorphism commutes with multivariate constant term extraction. -/
@[simp, grind =] theorem map_mvConstantTerm (φ : R →+* S) (F : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTerm (AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ F) = φ (mvConstantTerm F) := by
  simp [mvConstantTerm_def]

/-- Constant term sequence `A(n) = \mathrm{ct}[P(x)^n Q(x)]` attached to multivariate Laurent
polynomials `P` and `Q`. -/
noncomputable def mvConstantTermSeq (P Q : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) : R :=
  mvConstantTerm (P ^ n * Q)

/-- Definitional characterization of `mvConstantTermSeq`. -/
theorem mvConstantTermSeq_def (P Q : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq P Q n = mvConstantTerm (P ^ n * Q) := rfl

/-- At `Q = 1`, `mvConstantTermSeq P 1 n` extracts `\mathrm{ct}[P^n]`. -/
theorem mvConstantTermSeq_one (P : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq P 1 n = mvConstantTerm (P ^ n) := by rw [mvConstantTermSeq_def, mul_one]

@[simp, grind =] theorem mvConstantTermSeq_zero (P Q : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTermSeq P Q 0 = mvConstantTerm Q := by
  rw [mvConstantTermSeq_def, pow_zero, one_mul]

/-- Initial term `\mathrm{ct}[P^0 \cdot 1] = 1` of the unshifted constant term sequence. -/
theorem mvConstantTermSeq_one_zero (P : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTermSeq P 1 0 = 1 := by simp

@[simp, grind =] theorem mvConstantTermSeq_zero_right (P : AddMonoidAlgebra R (Fin m → ℤ))
    (n : ℕ) : mvConstantTermSeq P 0 n = 0 := by
  rw [mvConstantTermSeq_def, mul_zero, mvConstantTerm_zero]

@[simp, grind =] theorem mvConstantTermSeq_one_left (Q : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq 1 Q n = mvConstantTerm Q := by
  rw [mvConstantTermSeq_def, one_pow, one_mul]

/-- Step recurrence `\mathrm{ct}[P^{n+1} Q] = \mathrm{ct}[P^n (P Q)]`. -/
theorem mvConstantTermSeq_succ (P Q : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq P Q (n + 1) = mvConstantTermSeq P (P * Q) n := by
  rw [mvConstantTermSeq_def, mvConstantTermSeq_def, pow_succ, mul_assoc]

/-- Base-`k` decomposition `\mathrm{ct}[P^{k q + a} Q] = \mathrm{ct}[(P^k)^q (P^a Q)]`. -/
theorem mvConstantTermSeq_mul_add (P Q : AddMonoidAlgebra R (Fin m → ℤ)) (k q a : ℕ) :
    mvConstantTermSeq P Q (k * q + a) = mvConstantTermSeq (P ^ k) (P ^ a * Q) q := by
  rw [mvConstantTermSeq_def, mvConstantTermSeq_def, pow_add, pow_mul, mul_assoc]

/-- Coefficient ring homomorphisms commute with `mvConstantTermSeq`. -/
@[simp, grind =] theorem map_mvConstantTermSeq (φ : R →+* S)
    (P Q : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq (AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ P)
      (AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ Q) n = φ (mvConstantTermSeq P Q n) := by
  rw [mvConstantTermSeq_def, mvConstantTermSeq_def, ← map_pow, ← map_mul, map_mvConstantTerm]

@[simp, grind =] theorem mvConstantTermSeq_mapRingHom_one (φ : R →+* S)
    (P : AddMonoidAlgebra R (Fin m → ℤ)) (n : ℕ) :
    mvConstantTermSeq (AddMonoidAlgebra.mapRingHom (Fin m → ℤ) φ P) 1 n =
      φ (mvConstantTermSeq P 1 n) := by
  simpa using map_mvConstantTermSeq φ P 1 n

end MvLaurentSemiring

section MvLaurentRing

variable {R : Type*} [Ring R] {m : ℕ}

@[simp, grind =] theorem mvConstantTerm_neg (F : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTerm (-F) = -mvConstantTerm F := rfl

@[simp, grind =] theorem mvConstantTerm_sub (F G : AddMonoidAlgebra R (Fin m → ℤ)) :
    mvConstantTerm (F - G) = mvConstantTerm F - mvConstantTerm G := rfl

end MvLaurentRing

/-! ### Univariate Laurent Polynomials, Modular Sequences, and `Fin 1` Equivalence -/

section UnivariateSemiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Constant term `\mathrm{ct}[F]` of a univariate Laurent polynomial `F : R[T;T⁻¹]`. -/
def constantTerm (F : R[T;T⁻¹]) : R := F.coeff 0

/-- Definitional characterization of `constantTerm`. -/
theorem constantTerm_def (F : R[T;T⁻¹]) : constantTerm F = F.coeff 0 := rfl

@[simp, grind =] theorem constantTerm_zero : constantTerm (0 : R[T;T⁻¹]) = 0 := rfl

@[simp, grind =] theorem constantTerm_one : constantTerm (1 : R[T;T⁻¹]) = 1 := by
  simp [constantTerm_def]

@[simp, grind =] theorem constantTerm_C (a : R) : constantTerm (LaurentPolynomial.C a) = a := by
  simp [constantTerm_def]

@[simp, grind =] theorem constantTerm_T (k : ℤ) :
    constantTerm (LaurentPolynomial.T k : R[T;T⁻¹]) = if k = 0 then 1 else 0 := by
  simp [constantTerm_def]

@[simp, grind =] theorem constantTerm_C_mul_T (a : R) (k : ℤ) :
    constantTerm (LaurentPolynomial.C a * LaurentPolynomial.T k) = if k = 0 then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, constantTerm_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

@[simp, grind =] theorem constantTerm_add (F G : R[T;T⁻¹]) :
    constantTerm (F + G) = constantTerm F + constantTerm G := rfl

@[simp, grind =] theorem constantTerm_sum {ι : Type*} (s : Finset ι) (f : ι → R[T;T⁻¹]) :
    constantTerm (∑ i ∈ s, f i) = ∑ i ∈ s, constantTerm (f i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, constantTerm_add, ih]

@[simp, grind =] theorem constantTerm_smul {A : Type*} [SMulZeroClass A R] (c : A) (F : R[T;T⁻¹]) :
    constantTerm (c • F) = c • constantTerm F := rfl

/-- Applying a coefficient ring homomorphism commutes with univariate constant term extraction. -/
@[simp, grind =] theorem map_constantTerm (φ : R →+* S) (F : R[T;T⁻¹]) :
    constantTerm (AddMonoidAlgebra.mapRingHom ℤ φ F) = φ (constantTerm F) := by
  simp [constantTerm_def]

/-- Univariate constant term sequence `A(n) = \mathrm{ct}[P(t)^n Q(t)]` on `R[T;T⁻¹]`. -/
noncomputable def constantTermSeq (P Q : R[T;T⁻¹]) (n : ℕ) : R := (P ^ n * Q).coeff 0

/-- Definitional characterization of `constantTermSeq`. -/
theorem constantTermSeq_def (P Q : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq P Q n = (P ^ n * Q).coeff 0 := rfl

/-- Expression of `constantTermSeq` via `constantTerm`. -/
theorem constantTermSeq_eq_constantTerm (P Q : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq P Q n = constantTerm (P ^ n * Q) := rfl

/-- At `Q = 1`, `constantTermSeq P 1 n` equals `(P ^ n).coeff 0`. -/
theorem constantTermSeq_one (P : R[T;T⁻¹]) (n : ℕ) : constantTermSeq P 1 n = (P ^ n).coeff 0 := by
  rw [constantTermSeq_def, mul_one]

@[simp, grind =] theorem constantTermSeq_zero (P Q : R[T;T⁻¹]) :
    constantTermSeq P Q 0 = constantTerm Q := by
  rw [constantTermSeq_eq_constantTerm, pow_zero, one_mul]

/-- Initial value `\mathrm{ct}[P^0 \cdot 1] = 1` of the unshifted univariate sequence. -/
theorem constantTermSeq_one_zero (P : R[T;T⁻¹]) : constantTermSeq P 1 0 = 1 := by simp

@[simp, grind =] theorem constantTermSeq_zero_right (P : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq P 0 n = 0 := by
  rw [constantTermSeq_def, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

@[simp, grind =] theorem constantTermSeq_one_left (Q : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq 1 Q n = constantTerm Q := by
  rw [constantTermSeq_eq_constantTerm, one_pow, one_mul]

/-- Step recurrence `\mathrm{ct}[P^{n+1} Q] = \mathrm{ct}[P^n (P Q)]` for univariate Laurent
polynomials. -/
theorem constantTermSeq_succ (P Q : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq P Q (n + 1) = constantTermSeq P (P * Q) n := by
  rw [constantTermSeq_def, constantTermSeq_def, pow_succ, mul_assoc]

/-- Base-`k` decomposition `\mathrm{ct}[P^{k q + a} Q] = \mathrm{ct}[(P^k)^q (P^a Q)]` for
univariate Laurent polynomials. -/
theorem constantTermSeq_mul_add (P Q : R[T;T⁻¹]) (k q a : ℕ) :
    constantTermSeq P Q (k * q + a) = constantTermSeq (P ^ k) (P ^ a * Q) q := by
  rw [constantTermSeq_def, constantTermSeq_def, pow_add, pow_mul, mul_assoc]

/-- Coefficient ring homomorphisms commute with `constantTermSeq`. -/
@[simp, grind =] theorem map_constantTermSeq (φ : R →+* S) (P Q : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq (AddMonoidAlgebra.mapRingHom ℤ φ P)
      (AddMonoidAlgebra.mapRingHom ℤ φ Q) n = φ (constantTermSeq P Q n) := by
  rw [constantTermSeq_eq_constantTerm, constantTermSeq_eq_constantTerm, ← map_pow, ← map_mul,
    map_constantTerm]

@[simp, grind =] theorem constantTermSeq_mapRingHom_one (φ : R →+* S) (P : R[T;T⁻¹]) (n : ℕ) :
    constantTermSeq (AddMonoidAlgebra.mapRingHom ℤ φ P) 1 n = φ (constantTermSeq P 1 n) := by
  simpa using map_constantTermSeq φ P 1 n

end UnivariateSemiring

section UnivariateRing

variable {R : Type*} [Ring R]

@[simp, grind =] theorem constantTerm_neg (F : R[T;T⁻¹]) : constantTerm (-F) = -constantTerm F :=
  rfl

@[simp, grind =] theorem constantTerm_sub (F G : R[T;T⁻¹]) :
    constantTerm (F - G) = constantTerm F - constantTerm G := rfl

end UnivariateRing

/-- Modular constant term sequence `A_p(n) = \mathrm{ct}(P^n) \bmod p` in `ZMod p` for an integer
Laurent polynomial `P : ℤ[T;T⁻¹]`. -/
noncomputable def modConstantTermSeq (P : ℤ[T;T⁻¹]) (p : ℕ) (n : ℕ) : ZMod p :=
  ((P ^ n).coeff 0 : ZMod p)

/-- Definitional characterization of `modConstantTermSeq`. -/
theorem modConstantTermSeq_def (P : ℤ[T;T⁻¹]) (p : ℕ) (n : ℕ) :
    modConstantTermSeq P p n = ((P ^ n).coeff 0 : ZMod p) := rfl

@[simp, grind =] theorem modConstantTermSeq_zero (P : ℤ[T;T⁻¹]) (p : ℕ) :
    modConstantTermSeq P p 0 = 1 := by simp [modConstantTermSeq_def]

/-- Reducing `\mathrm{ct}(P^n)` modulo `p` agrees with the constant term sequence of the reduced
Laurent polynomial over `ZMod p`. -/
theorem modConstantTermSeq_eq_constantTermSeq_map (P : ℤ[T;T⁻¹]) (p : ℕ) (n : ℕ) :
    modConstantTermSeq P p n =
      constantTermSeq (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) P) 1 n := by
  rw [constantTermSeq_mapRingHom_one, constantTermSeq_one, Int.coe_castRingHom,
    modConstantTermSeq_def]

/-- `p` divides `\mathrm{ct}(P^n)` in `ℤ` if and only if `modConstantTermSeq P p n = 0`. -/
theorem dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero (P : ℤ[T;T⁻¹]) (p : ℕ) (n : ℕ) :
    (p : ℤ) ∣ (P ^ n).coeff 0 ↔ modConstantTermSeq P p n = 0 := by
  rw [modConstantTermSeq_def, ZMod.intCast_zmod_eq_zero_iff_dvd]

@[simp, grind =] theorem modConstantTermSeq_eq_zero_iff_dvd (P : ℤ[T;T⁻¹]) (p : ℕ) (n : ℕ) :
    modConstantTermSeq P p n = 0 ↔ (p : ℤ) ∣ (P ^ n).coeff 0 :=
  (dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero P p n).symm

section UnivariateMvEquiv

/-- Canonical `R`-algebra equivalence between univariate Laurent polynomials `R[T;T⁻¹]` and
1-variable Laurent polynomials `AddMonoidAlgebra R (Fin 1 → ℤ)`. -/
noncomputable def univariateMvLaurentEquiv (R : Type*) [CommSemiring R] :
    R[T;T⁻¹] ≃ₐ[R] AddMonoidAlgebra R (Fin 1 → ℤ) :=
  AddMonoidAlgebra.domCongr R R (AddEquiv.funUnique (Fin 1) ℤ).symm

/-- Definitional characterization of `univariateMvLaurentEquiv`. -/
theorem univariateMvLaurentEquiv_def (R : Type*) [CommSemiring R] :
    univariateMvLaurentEquiv R =
      AddMonoidAlgebra.domCongr R R (AddEquiv.funUnique (Fin 1) ℤ).symm := rfl

@[simp, grind =] theorem coeff_univariateMvLaurentEquiv {R : Type*} [CommSemiring R]
    (F : R[T;T⁻¹]) (e : Fin 1 → ℤ) :
    (univariateMvLaurentEquiv R F).coeff e = F.coeff (e 0) := by
  rw [univariateMvLaurentEquiv_def, AddMonoidAlgebra.coeff_domCongr]; rfl

@[simp, grind =] theorem coeff_univariateMvLaurentEquiv_symm {R : Type*} [CommSemiring R]
    (G : AddMonoidAlgebra R (Fin 1 → ℤ)) (k : ℤ) :
    ((univariateMvLaurentEquiv R).symm G).coeff k = G.coeff (fun _ ↦ k) := by
  rw [univariateMvLaurentEquiv_def, AddMonoidAlgebra.domCongr_symm,
    AddMonoidAlgebra.coeff_domCongr]; rfl

/-- `univariateMvLaurentEquiv` preserves constant terms. -/
@[simp, grind =] theorem mvConstantTerm_univariateMvLaurentEquiv {R : Type*} [CommSemiring R]
    (F : R[T;T⁻¹]) : mvConstantTerm (univariateMvLaurentEquiv R F) = constantTerm F := by
  rw [mvConstantTerm_def, coeff_univariateMvLaurentEquiv, Pi.zero_apply, constantTerm_def]

@[simp, grind =] theorem constantTerm_univariateMvLaurentEquiv_symm {R : Type*} [CommSemiring R]
    (G : AddMonoidAlgebra R (Fin 1 → ℤ)) :
    constantTerm ((univariateMvLaurentEquiv R).symm G) = mvConstantTerm G := by
  rw [constantTerm_def, coeff_univariateMvLaurentEquiv_symm, mvConstantTerm_def]; rfl

/-- `univariateMvLaurentEquiv` intertwines multivariate and univariate constant term sequences. -/
@[simp, grind =] theorem mvConstantTermSeq_univariateMvLaurentEquiv {R : Type*} [CommSemiring R]
    (P Q : R[T;T⁻¹]) (n : ℕ) :
    mvConstantTermSeq (univariateMvLaurentEquiv R P) (univariateMvLaurentEquiv R Q) n =
      constantTermSeq P Q n := by
  rw [mvConstantTermSeq_def, ← map_pow, ← map_mul, mvConstantTerm_univariateMvLaurentEquiv,
    constantTermSeq_eq_constantTerm]

/-- Unshifted constant term sequence invariance under `univariateMvLaurentEquiv`. -/
theorem mvConstantTermSeq_univariateMvLaurentEquiv_one {R : Type*} [CommSemiring R]
    (P : R[T;T⁻¹]) (n : ℕ) :
    mvConstantTermSeq (univariateMvLaurentEquiv R P) 1 n = constantTermSeq P 1 n := by
  simpa using mvConstantTermSeq_univariateMvLaurentEquiv P 1 n

/-- `univariateMvLaurentEquiv` commutes with coefficient ring homomorphisms. -/
theorem mapRingHom_univariateMvLaurentEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) φ (univariateMvLaurentEquiv R P) =
      univariateMvLaurentEquiv S (AddMonoidAlgebra.mapRingHom ℤ φ P) := by
  ext e; simp

end UnivariateMvEquiv

/-! ### Symmetric Laurent Degrees -/

section Degrees

variable {R S : Type*} [Semiring R] [Semiring S] {r : ℕ}

/-- Symmetric coordinate Laurent degree `\deg(P)` of an `r`-variate Laurent polynomial `P`: the
maximum of `|e_i|` over all `e` in the support of `P` and all coordinates `i : Fin r`. -/
def mvLaurentDeg (P : AddMonoidAlgebra R (Fin r → ℤ)) : ℕ :=
  P.coeff.support.sup fun e ↦ Finset.univ.sup fun i ↦ (e i).natAbs

/-- Definitional characterization of `mvLaurentDeg`. -/
theorem mvLaurentDeg_def (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg P = P.coeff.support.sup fun e ↦ Finset.univ.sup fun i ↦ (e i).natAbs := rfl

/-- Symmetric Laurent degree `\deg(P)` of a univariate Laurent polynomial `P : R[T;T⁻¹]`: the
maximum of `|k|` over all `k` in the support of `P` (with `\deg(0) = 0`). -/
def laurentDeg (P : R[T;T⁻¹]) : ℕ := P.coeff.support.sup Int.natAbs

/-- Definitional characterization of `laurentDeg`. -/
theorem laurentDeg_def (P : R[T;T⁻¹]) : laurentDeg P = P.coeff.support.sup Int.natAbs := rfl

/-- Upper-bound characterization of `mvLaurentDeg`. -/
theorem mvLaurentDeg_le_iff {P : AddMonoidAlgebra R (Fin r → ℤ)} {d : ℕ} :
    mvLaurentDeg P ≤ d ↔ ∀ e ∈ P.coeff.support, ∀ i : Fin r, (e i).natAbs ≤ d := by
  simp [mvLaurentDeg_def]

/-- Upper-bound characterization of `laurentDeg`. -/
theorem laurentDeg_le_iff {P : R[T;T⁻¹]} {d : ℕ} :
    laurentDeg P ≤ d ↔ ∀ k ∈ P.coeff.support, k.natAbs ≤ d := by simp [laurentDeg_def]

/-- Every exponent vector in the support of `P` has coordinate absolute values at most
`mvLaurentDeg P`. -/
theorem natAbs_le_mvLaurentDeg_of_mem_support {P : AddMonoidAlgebra R (Fin r → ℤ)}
    {e : Fin r → ℤ} (he : e ∈ P.coeff.support) (i : Fin r) : (e i).natAbs ≤ mvLaurentDeg P :=
  mvLaurentDeg_le_iff.mp le_rfl e he i

/-- Any nonzero coefficient of `P` occurs at coordinates of absolute value at most
`mvLaurentDeg P`. -/
theorem le_mvLaurentDeg_of_coeff_ne_zero {P : AddMonoidAlgebra R (Fin r → ℤ)}
    {e : Fin r → ℤ} (he : P.coeff e ≠ 0) (i : Fin r) : (e i).natAbs ≤ mvLaurentDeg P :=
  natAbs_le_mvLaurentDeg_of_mem_support (Finsupp.mem_support_iff.mpr he) i

/-- Coefficients at exponent vectors having a coordinate strictly exceeding `mvLaurentDeg P` in
absolute value vanish. -/
theorem apply_eq_zero_of_mvLaurentDeg_lt_natAbs {P : AddMonoidAlgebra R (Fin r → ℤ)}
    {e : Fin r → ℤ} {i : Fin r} (h : mvLaurentDeg P < (e i).natAbs) : P.coeff e = 0 := by
  by_contra hne
  exact not_le_of_gt h (le_mvLaurentDeg_of_coeff_ne_zero hne i)

/-- Every exponent in the support of a univariate Laurent polynomial `P` has absolute value at most
`laurentDeg P`. -/
theorem natAbs_le_laurentDeg_of_mem_support {P : R[T;T⁻¹]} {k : ℤ} (hk : k ∈ P.coeff.support) :
    k.natAbs ≤ laurentDeg P :=
  laurentDeg_le_iff.mp le_rfl k hk

/-- Any nonzero coefficient of a univariate Laurent polynomial `P` occurs at an exponent of
absolute value at most `laurentDeg P`. -/
theorem le_laurentDeg_of_coeff_ne_zero {P : R[T;T⁻¹]} {k : ℤ} (hk : P.coeff k ≠ 0) :
    k.natAbs ≤ laurentDeg P :=
  natAbs_le_laurentDeg_of_mem_support (Finsupp.mem_support_iff.mpr hk)

/-- Coefficients of `P : R[T;T⁻¹]` outside `[-laurentDeg P, laurentDeg P]` vanish. -/
theorem coeff_eq_zero_of_laurentDeg_lt_natAbs {P : R[T;T⁻¹]} {k : ℤ}
    (h : laurentDeg P < k.natAbs) : P.coeff k = 0 := by
  by_contra hne
  exact not_le_of_gt h (le_laurentDeg_of_coeff_ne_zero hne)

/-- Exact degree criterion: if `laurentDeg P ≤ d` and some exponent `k` with `|k| = d` has nonzero
coefficient, then `laurentDeg P = d`. -/
theorem laurentDeg_eq_of_le_of_coeff_ne_zero {P : R[T;T⁻¹]} {d : ℕ}
    (hle : laurentDeg P ≤ d) {k : ℤ} (hkd : k.natAbs = d) (hk : P.coeff k ≠ 0) :
    laurentDeg P = d :=
  le_antisymm hle (hkd ▸ le_laurentDeg_of_coeff_ne_zero hk)

/-- Every univariate Laurent polynomial with `laurentDeg P ≤ d` expands over the symmetric interval
`[-d, d]`. -/
theorem eq_sum_Icc_of_laurentDeg_le (P : R[T;T⁻¹]) {d : ℕ} (hd : laurentDeg P ≤ d) :
    P = ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      LaurentPolynomial.C (P.coeff k) * LaurentPolynomial.T k := by
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ k : ℤ, (LaurentPolynomial.C (P.coeff k) * LaurentPolynomial.T k).coeff m =
      if k = m then P.coeff k else 0 := fun k ↦ by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hm : m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ)
  · simp [hm]
  · rw [Finset.sum_eq_zero]
    · refine coeff_eq_zero_of_laurentDeg_lt_natAbs (lt_of_le_of_lt hd ?_)
      rw [Finset.mem_Icc] at hm; omega
    · intro k hk
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [hkm]

@[simp, grind =] theorem mvLaurentDeg_zero :
    mvLaurentDeg (0 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by simp [mvLaurentDeg_def]

@[simp, grind =] theorem laurentDeg_zero : laurentDeg (0 : R[T;T⁻¹]) = 0 := by simp [laurentDeg_def]

/-- Symmetric multivariate Laurent degree of a single monomial is bounded by its maximum coordinate
absolute value. -/
theorem mvLaurentDeg_single_le (e : Fin r → ℤ) (a : R) :
    mvLaurentDeg (AddMonoidAlgebra.single e a) ≤ Finset.univ.sup fun i ↦ (e i).natAbs := by
  rw [mvLaurentDeg_le_iff]
  intro e' he' i
  have he_eq : e' = e := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  rw [he_eq]
  exact Finset.le_sup (f := fun j : Fin r ↦ (e j).natAbs) (Finset.mem_univ i)

@[simp, grind =] theorem mvLaurentDeg_one :
    mvLaurentDeg (1 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by
  refine Nat.eq_zero_of_le_zero ((mvLaurentDeg_single_le (0 : Fin r → ℤ) (1 : R)).trans ?_)
  simp

@[simp, grind =] theorem laurentDeg_C (a : R) : laurentDeg (LaurentPolynomial.C a) = 0 := by
  rw [← LaurentPolynomial.single_eq_C, laurentDeg_def]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun k hk ↦ ?_)
  have hk0 : k = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  simp [hk0]

@[simp, grind =] theorem laurentDeg_one : laurentDeg (1 : R[T;T⁻¹]) = 0 := by
  rw [← map_one LaurentPolynomial.C, laurentDeg_C]

@[simp, grind =] theorem laurentDeg_natCast (n : ℕ) : laurentDeg (n : R[T;T⁻¹]) = 0 := by
  rw [← map_natCast LaurentPolynomial.C, laurentDeg_C]

/-- Symmetric degree bound `\deg(a t^k) ≤ |k|` for a univariate Laurent monomial. -/
theorem laurentDeg_C_mul_T_le (a : R) (k : ℤ) :
    laurentDeg (LaurentPolynomial.C a * LaurentPolynomial.T k) ≤ k.natAbs := by
  rw [laurentDeg_le_iff]
  intro m hm
  have hmk : m = k := Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T a k hm)
  simp [hmk]

/-- Exact symmetric degree `\deg(a t^k) = |k|` for a nonzero coefficient `a ≠ 0`. -/
theorem laurentDeg_C_mul_T {a : R} (ha : a ≠ 0) (k : ℤ) :
    laurentDeg (LaurentPolynomial.C a * LaurentPolynomial.T k) = k.natAbs := by
  rw [laurentDeg_def, LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero ha k,
    Finset.sup_singleton]

@[simp, grind =] theorem laurentDeg_T [Nontrivial R] (k : ℤ) :
    laurentDeg (LaurentPolynomial.T k : R[T;T⁻¹]) = k.natAbs := by
  rw [← one_mul (LaurentPolynomial.T k), ← map_one LaurentPolynomial.C]
  exact laurentDeg_C_mul_T one_ne_zero k

@[simp, grind =] theorem mvLaurentDeg_mvVar [Nontrivial R] (i : Fin r) :
    mvLaurentDeg (mvVar R i) = 1 := by
  apply le_antisymm
  · refine (mvLaurentDeg_single_le (Pi.single i 1) (1 : R)).trans ?_
    rw [Finset.sup_le_iff]; intro j _; by_cases hji : j = i <;> simp [hji]
  · have hne : (mvVar R i).coeff (Pi.single i 1) ≠ 0 := by simp
    simpa using le_mvLaurentDeg_of_coeff_ne_zero hne i

@[simp, grind =] theorem mvLaurentDeg_mvVarInv [Nontrivial R] (i : Fin r) :
    mvLaurentDeg (mvVarInv R i) = 1 := by
  apply le_antisymm
  · refine (mvLaurentDeg_single_le (Pi.single i (-1)) (1 : R)).trans ?_
    rw [Finset.sup_le_iff]; intro j _; by_cases hji : j = i <;> simp [hji]
  · have hne : (mvVarInv R i).coeff (Pi.single i (-1)) ≠ 0 := by simp
    simpa using le_mvLaurentDeg_of_coeff_ne_zero hne i

/-- Symmetric multivariate Laurent degree of a sum is at most the maximum of the degrees. -/
theorem mvLaurentDeg_add_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg (P + Q) ≤ max (mvLaurentDeg P) (mvLaurentDeg Q) := by
  rw [mvLaurentDeg_le_iff]
  intro e he i
  rcases Finset.mem_union.mp (Finsupp.support_add he) with heP | heQ
  · exact (natAbs_le_mvLaurentDeg_of_mem_support heP i).trans (le_max_left _ _)
  · exact (natAbs_le_mvLaurentDeg_of_mem_support heQ i).trans (le_max_right _ _)

/-- Symmetric univariate Laurent degree of a sum is at most the maximum of the degrees. -/
theorem laurentDeg_add_le (P Q : R[T;T⁻¹]) :
    laurentDeg (P + Q) ≤ max (laurentDeg P) (laurentDeg Q) := by
  rw [laurentDeg_le_iff]
  intro k hk
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with hkP | hkQ
  · exact (natAbs_le_laurentDeg_of_mem_support hkP).trans (le_max_left _ _)
  · exact (natAbs_le_laurentDeg_of_mem_support hkQ).trans (le_max_right _ _)

/-- Scalar multiplication does not increase `mvLaurentDeg`. -/
theorem mvLaurentDeg_smul_le {A : Type*} [SMulZeroClass A R] (c : A)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) : mvLaurentDeg (c • P) ≤ mvLaurentDeg P := by
  rw [mvLaurentDeg_le_iff]
  exact fun e he i ↦ natAbs_le_mvLaurentDeg_of_mem_support (Finsupp.support_smul he) i

/-- Scalar multiplication does not increase `laurentDeg`. -/
theorem laurentDeg_smul_le {A : Type*} [SMulZeroClass A R] (c : A) (P : R[T;T⁻¹]) :
    laurentDeg (c • P) ≤ laurentDeg P := by
  rw [laurentDeg_le_iff]
  exact fun k hk ↦ natAbs_le_laurentDeg_of_mem_support (Finsupp.support_smul hk)

/-- Symmetric multivariate Laurent degree is subadditive under multiplication. -/
theorem mvLaurentDeg_mul_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg (P * Q) ≤ mvLaurentDeg P + mvLaurentDeg Q := by
  classical
  rw [mvLaurentDeg_le_iff]
  intro e he i
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset P Q he)
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (natAbs_le_mvLaurentDeg_of_mem_support he₁ i) (natAbs_le_mvLaurentDeg_of_mem_support he₂ i))

/-- Symmetric univariate Laurent degree is subadditive under multiplication. -/
theorem laurentDeg_mul_le (P Q : R[T;T⁻¹]) :
    laurentDeg (P * Q) ≤ laurentDeg P + laurentDeg Q := by
  rw [laurentDeg_le_iff]
  intro k hk
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset P Q hk)
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (natAbs_le_laurentDeg_of_mem_support hk₁) (natAbs_le_laurentDeg_of_mem_support hk₂))

/-- Power bound `\deg(P^k) ≤ k \cdot \deg(P)` for multivariate Laurent polynomials. -/
theorem mvLaurentDeg_pow_le (P : AddMonoidAlgebra R (Fin r → ℤ)) (k : ℕ) :
    mvLaurentDeg (P ^ k) ≤ k * mvLaurentDeg P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mvLaurentDeg_mul_le (P ^ k) P).trans (Nat.add_le_add_right ih _)

/-- Power bound `\deg(P^k) ≤ k \cdot \deg(P)` for univariate Laurent polynomials. -/
theorem laurentDeg_pow_le (P : R[T;T⁻¹]) (k : ℕ) :
    laurentDeg (P ^ k) ≤ k * laurentDeg P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (laurentDeg_mul_le (P ^ k) P).trans (Nat.add_le_add_right ih _)

/-- Applying a coefficient ring homomorphism cannot increase `mvLaurentDeg`. -/
theorem mvLaurentDeg_mapRingHom_le (φ : R →+* S) (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ P) ≤ mvLaurentDeg P := by
  rw [mvLaurentDeg_le_iff]
  intro e he i
  refine le_mvLaurentDeg_of_coeff_ne_zero (fun h0 ↦ ?_) i
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom, h0, map_zero] at he
  exact he rfl

/-- Applying a coefficient ring homomorphism cannot increase `laurentDeg`. -/
theorem laurentDeg_mapRingHom_le (φ : R →+* S) (P : R[T;T⁻¹]) :
    laurentDeg (AddMonoidAlgebra.mapRingHom ℤ φ P) ≤ laurentDeg P := by
  rw [laurentDeg_le_iff]
  intro k hk
  refine le_laurentDeg_of_coeff_ne_zero fun h0 ↦ ?_
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom, h0, map_zero] at hk
  exact hk rfl

end Degrees

/-- `univariateMvLaurentEquiv` preserves the symmetric Laurent degree. -/
@[simp, grind =] theorem mvLaurentDeg_univariateMvLaurentEquiv {R : Type*} [CommSemiring R]
    (P : R[T;T⁻¹]) : mvLaurentDeg (univariateMvLaurentEquiv R P) = laurentDeg P := by
  apply le_antisymm
  · rw [mvLaurentDeg_le_iff]
    intro e he i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Finsupp.mem_support_iff, coeff_univariateMvLaurentEquiv] at he
    exact le_laurentDeg_of_coeff_ne_zero he
  · rw [laurentDeg_le_iff]
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    have hne : (univariateMvLaurentEquiv R P).coeff (fun _ ↦ k) ≠ 0 := by simpa using hk
    exact le_mvLaurentDeg_of_coeff_ne_zero hne 0

section DegreesRing

variable {R : Type*} [Ring R] {r : ℕ}

@[simp, grind =] theorem mvLaurentDeg_neg (P : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg (-P) = mvLaurentDeg P := by simp [mvLaurentDeg_def]

@[simp, grind =] theorem laurentDeg_neg (P : R[T;T⁻¹]) : laurentDeg (-P) = laurentDeg P := by
  simp [laurentDeg_def]

@[simp, grind =] theorem laurentDeg_intCast (z : ℤ) : laurentDeg (z : R[T;T⁻¹]) = 0 := by
  rw [← map_intCast (LaurentPolynomial.C (R := R)), laurentDeg_C]

/-- Symmetric multivariate Laurent degree of a difference is at most the maximum of the degrees. -/
theorem mvLaurentDeg_sub_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvLaurentDeg (P - Q) ≤ max (mvLaurentDeg P) (mvLaurentDeg Q) := by
  rw [sub_eq_add_neg, ← mvLaurentDeg_neg Q]; exact mvLaurentDeg_add_le P (-Q)

/-- Symmetric univariate Laurent degree of a difference is at most the maximum of the degrees. -/
theorem laurentDeg_sub_le (P Q : R[T;T⁻¹]) :
    laurentDeg (P - Q) ≤ max (laurentDeg P) (laurentDeg Q) := by
  rw [sub_eq_add_neg, ← laurentDeg_neg Q]; exact laurentDeg_add_le P (-Q)

end DegreesRing

/-! ### Two-Dimensional Cardinal Lattice Paths Returning to the Origin -/

/-- Set of four unit cardinal step vectors `{(-1, 0), (1, 0), (0, -1), (0, 1)}` in `ℤ²`. -/
def cardinalStepSet : Set (Fin 2 → ℤ) := {![-1, 0], ![1, 0], ![0, -1], ![0, 1]}

/-- Definitional characterization of `cardinalStepSet`. -/
theorem cardinalStepSet_def : cardinalStepSet = {![-1, 0], ![1, 0], ![0, -1], ![0, 1]} := rfl

@[simp, grind =] theorem mem_cardinalStepSet_iff {v : Fin 2 → ℤ} :
    v ∈ cardinalStepSet ↔ v = ![-1, 0] ∨ v = ![1, 0] ∨ v = ![0, -1] ∨ v = ![0, 1] := Iff.rfl

/-- Two-dimensional cardinal lattice paths of length `n` beginning and ending at `(0, 0)`. -/
abbrev OriginReturningCardinalPath (n : ℕ) : Type :=
  {γ : Combinatorics.LatticeStepPath cardinalStepSet n //
    γ.vertex 0 = ![0, 0] ∧ γ.vertex (Fin.last n) = ![0, 0]}

/-- Enumeration of the four unit cardinal step vectors indexed by `Fin 4`. -/
def cardinalStepEquiv : Fin 4 ≃ cardinalStepSet where
  toFun
    | 0 => ⟨![-1, 0], by simp⟩
    | 1 => ⟨![1, 0], by simp⟩
    | 2 => ⟨![0, -1], by simp⟩
    | 3 => ⟨![0, 1], by simp⟩
  invFun v :=
    if v.1 0 = -1 then 0 else if v.1 0 = 1 then 1 else if v.1 1 = -1 then 2 else 3
  left_inv a := by fin_cases a <;> rfl
  right_inv v := by
    rcases mem_cardinalStepSet_iff.mp v.2 with h | h | h | h <;>
      (apply Subtype.ext; dsimp only; rw [h]; rfl)

/-- Finite-type instance on `cardinalStepSet` (of cardinality `4`). -/
instance instFintypeCardinalStepSet : Fintype cardinalStepSet :=
  Fintype.ofEquiv (Fin 4) cardinalStepEquiv

/-- The cardinal step set has exact cardinality `4`. -/
@[grind =] theorem card_cardinalStepSet : Fintype.card cardinalStepSet = 4 := by
  simpa using Fintype.card_congr cardinalStepEquiv.symm

private theorem zero_vec2_eq : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl

private theorem vertex_eq_add_sum_stepVec {S : Set (Fin 2 → ℤ)} {n : ℕ}
    (γ : Combinatorics.LatticeStepPath S n) (j : ℕ) (hj : j ≤ n) :
    γ.vertex ⟨j, Nat.lt_succ_of_le hj⟩ =
      γ.vertex 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), γ.stepVec i := by
  induction j with
  | zero => simp
  | succ j ih =>
    let k : Fin n := ⟨j, hj⟩
    have hstep := γ.vertex_succ_eq_add_stepVec k
    have hcast : k.castSucc = ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ := rfl
    have hsucc : k.succ = ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
    have hfilter : Finset.univ.filter (fun i : Fin n ↦ i.val < j + 1) =
        insert k (Finset.univ.filter (fun i : Fin n ↦ i.val < j)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]
      omega
    have hk_not_mem : k ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by simp [k]
    rw [← hsucc, hstep, hcast, ih (Nat.le_of_succ_le hj), hfilter, Finset.sum_insert hk_not_mem]
    abel

/-- Endpoint displacement identity `γ.vertex (Fin.last n) = γ.vertex 0 + ∑ i, γ.stepVec i`. -/
theorem vertex_last_eq_add_sum_stepVec {S : Set (Fin 2 → ℤ)} {n : ℕ}
    (γ : Combinatorics.LatticeStepPath S n) :
    γ.vertex (Fin.last n) = γ.vertex 0 + ∑ i : Fin n, γ.stepVec i := by
  have h := vertex_eq_add_sum_stepVec γ n le_rfl
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by ext i; simp
  simpa [Fin.last, hfilter] using h

private theorem filter_succ_eq_insert {n : ℕ} (k : Fin n) :
    Finset.univ.filter (fun i : Fin n ↦ i.val < k.succ.val) =
      insert k (Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Cardinal lattice path of length `n` starting at `(0, 0)` with prescribed step sequence `s`. -/
def pathOfStepSeq {n : ℕ} (s : Fin n → cardinalStepSet) :
    Combinatorics.LatticeStepPath cardinalStepSet n where
  vertex j := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j.val), (s i).1
  step_mem k := by
    have hk : k ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val) := by
      simp [Fin.val_castSucc]
    rw [filter_succ_eq_insert k, Finset.sum_insert hk, add_sub_cancel_right]
    exact (s k).2

private theorem stepVec_pathOfStepSeq {n : ℕ} (s : Fin n → cardinalStepSet) (k : Fin n) :
    (pathOfStepSeq s).stepVec k = (s k).1 := by
  rw [Combinatorics.LatticeStepPath.stepVec_def]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.succ.val), (s i).1) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val), (s i).1) = (s k).1
  have hk : k ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k.castSucc.val) := by
    simp [Fin.val_castSucc]
  rw [filter_succ_eq_insert k, Finset.sum_insert hk, add_sub_cancel_right]

/-- Equivalence between `OriginReturningCardinalPath n` and zero-sum sequences of `n` cardinal
step vectors. -/
def originReturningCardinalPathEquiv (n : ℕ) :
    OriginReturningCardinalPath n ≃
      {s : Fin n → cardinalStepSet // ∑ i : Fin n, (s i).1 = 0} where
  toFun γ := ⟨fun i ↦ ⟨γ.1.stepVec i, γ.1.stepVec_mem i⟩, by
    have h := vertex_last_eq_add_sum_stepVec γ.1
    have h0 : γ.1.vertex 0 = 0 := γ.2.1.trans zero_vec2_eq
    have h1 : γ.1.vertex (Fin.last n) = 0 := γ.2.2.trans zero_vec2_eq
    rw [h0, h1, zero_add] at h
    exact h.symm⟩
  invFun s := ⟨pathOfStepSeq s.1, by
    constructor
    · change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (s.1 i).1) = ![0, 0]
      simp [zero_vec2_eq]
    · have h := vertex_last_eq_add_sum_stepVec (pathOfStepSeq s.1)
      have h0 : (pathOfStepSeq s.1).vertex 0 = 0 := by
        change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), (s.1 i).1) = 0; simp
      rw [h, h0, zero_add]; simp_rw [stepVec_pathOfStepSeq]; rw [s.2, zero_vec2_eq]⟩
  left_inv γ := by
    apply Subtype.ext
    refine Combinatorics.LatticeStepPath.ext_start_stepVec ?_ fun i ↦ stepVec_pathOfStepSeq _ i
    rw [γ.2.1]
    change (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 0), _) = ![0, 0]
    simp [zero_vec2_eq]
  right_inv s := by
    apply Subtype.ext
    funext i
    exact Subtype.ext (stepVec_pathOfStepSeq s.1 i)

/-- Finite-type instance on `OriginReturningCardinalPath n`. -/
noncomputable instance instFintypeOriginReturningCardinalPath (n : ℕ) :
    Fintype (OriginReturningCardinalPath n) :=
  Fintype.ofEquiv _ (originReturningCardinalPathEquiv n).symm

/-- Generating Laurent polynomial `P(x, y) = x⁻¹ + x + y⁻¹ + y` for two-dimensional cardinal
lattice walks. -/
noncomputable def cardinalWalkPoly : AddMonoidAlgebra ℤ (Fin 2 → ℤ) :=
  mvVarInv ℤ 0 + mvVar ℤ 0 + mvVarInv ℤ 1 + mvVar ℤ 1

/-- Definitional characterization of `cardinalWalkPoly`. -/
theorem cardinalWalkPoly_def :
    cardinalWalkPoly = mvVarInv ℤ 0 + mvVar ℤ 0 + mvVarInv ℤ 1 + mvVar ℤ 1 := rfl

@[simp, grind =] theorem mvLaurentDeg_cardinalWalkPoly : mvLaurentDeg cardinalWalkPoly = 1 := by
  apply le_antisymm
  · rw [cardinalWalkPoly_def]
    refine (mvLaurentDeg_add_le _ _).trans (max_le ?_ (mvLaurentDeg_mvVar 1).le)
    refine (mvLaurentDeg_add_le _ _).trans (max_le ?_ (mvLaurentDeg_mvVarInv 1).le)
    exact (mvLaurentDeg_add_le _ _).trans
      (max_le (mvLaurentDeg_mvVarInv 0).le (mvLaurentDeg_mvVar 0).le)
  · have hne : cardinalWalkPoly.coeff ![1, 0] ≠ 0 := by
      have hp0 : Pi.single (0 : Fin 2) (-1 : ℤ) ≠ ![1, 0] := fun h ↦ by
        have := congrFun h 0; norm_num at this
      have hp1 : Pi.single (0 : Fin 2) (1 : ℤ) = ![1, 0] := by ext i; fin_cases i <;> rfl
      have hp2 : Pi.single (1 : Fin 2) (-1 : ℤ) ≠ ![1, 0] := fun h ↦ by
        have := congrFun h 0; norm_num at this
      have hp3 : Pi.single (1 : Fin 2) (1 : ℤ) ≠ ![1, 0] := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp [cardinalWalkPoly_def, hp0, hp1, hp2, hp3]
    simpa using le_mvLaurentDeg_of_coeff_ne_zero hne 0

private theorem cardinalWalkPoly_eq_sum_steps :
    cardinalWalkPoly = ∑ v : cardinalStepSet, AddMonoidAlgebra.single v.1 (1 : ℤ) := by
  rw [← cardinalStepEquiv.sum_comp, Fin.sum_univ_four, cardinalWalkPoly_def, mvVarInv_def,
    mvVar_def, mvVarInv_def, mvVar_def]
  have h0 : Pi.single (0 : Fin 2) (-1 : ℤ) = ![-1, 0] := by ext i; fin_cases i <;> rfl
  have h1 : Pi.single (0 : Fin 2) (1 : ℤ) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have h2 : Pi.single (1 : Fin 2) (-1 : ℤ) = ![0, -1] := by ext i; fin_cases i <;> rfl
  have h3 : Pi.single (1 : Fin 2) (1 : ℤ) = ![0, 1] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3]; rfl

private theorem cardinalWalkPoly_pow_eq_sum (n : ℕ) :
    cardinalWalkPoly ^ n =
      ∑ s : Fin n → cardinalStepSet, AddMonoidAlgebra.single (∑ i : Fin n, (s i).1) (1 : ℤ) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, cardinalWalkPoly_eq_sum_steps, Finset.sum_mul_sum]
    simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← Fintype.sum_prod_type']
    let e : ((Fin n → cardinalStepSet) × cardinalStepSet) ≃ (Fin (n + 1) → cardinalStepSet) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun s ↦ (Fin.init s, s (Fin.last n))
        left_inv := fun p ↦ Prod.ext (by ext i; simp) (by simp)
        right_inv := fun s ↦ Fin.snoc_init_self s }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; symm; rw [Fin.sum_univ_castSucc]; simp [e]

/-- Combinatorial constant-term theorem for cardinal walks: `\mathrm{ct}[(x⁻¹ + x + y⁻¹ + y)^n]`
equals the number of `n`-step cardinal lattice paths beginning and ending at `(0, 0)`. -/
theorem mvConstantTermSeq_cardinalWalkPoly_eq_card (n : ℕ) :
    mvConstantTermSeq cardinalWalkPoly 1 n =
      (Fintype.card (OriginReturningCardinalPath n) : ℤ) := by
  rw [mvConstantTermSeq_one, cardinalWalkPoly_pow_eq_sum, mvConstantTerm_sum]
  simp_rw [mvConstantTerm_single]
  rw [Finset.sum_boole, ← Fintype.card_subtype,
    Fintype.card_congr (originReturningCardinalPathEquiv n)]

/-- Number of steps of a cardinal lattice path `γ` equal to a given displacement vector `v`. -/
def cardinalStepCount {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n)
    (v : Fin 2 → ℤ) : ℕ := #{i : Fin n | γ.stepVec i = v}

/-- Definitional characterization of `cardinalStepCount`. -/
theorem cardinalStepCount_def {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n)
    (v : Fin 2 → ℤ) : cardinalStepCount γ v = #{i : Fin n | γ.stepVec i = v} := rfl

/-- Number of left steps `(-1, 0)` along `γ`. -/
def leftStepCount {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) : ℕ :=
  cardinalStepCount γ ![-1, 0]

/-- Definitional characterization of `leftStepCount`. -/
theorem leftStepCount_def {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    leftStepCount γ = cardinalStepCount γ ![-1, 0] := rfl

/-- Number of right steps `(1, 0)` along `γ`. -/
def rightStepCount {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) : ℕ :=
  cardinalStepCount γ ![1, 0]

/-- Definitional characterization of `rightStepCount`. -/
theorem rightStepCount_def {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    rightStepCount γ = cardinalStepCount γ ![1, 0] := rfl

/-- Number of down steps `(0, -1)` along `γ`. -/
def downStepCount {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) : ℕ :=
  cardinalStepCount γ ![0, -1]

/-- Definitional characterization of `downStepCount`. -/
theorem downStepCount_def {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    downStepCount γ = cardinalStepCount γ ![0, -1] := rfl

/-- Number of up steps `(0, 1)` along `γ`. -/
def upStepCount {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) : ℕ :=
  cardinalStepCount γ ![0, 1]

/-- Definitional characterization of `upStepCount`. -/
theorem upStepCount_def {n : ℕ} (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    upStepCount γ = cardinalStepCount γ ![0, 1] := rfl

private theorem cardinalVec_ne {a b c d : ℤ} (h : a ≠ c ∨ b ≠ d) :
    (![a, b] : Fin 2 → ℤ) ≠ ![c, d] := by
  intro heq
  rcases h with h0 | h1
  · exact h0 (congrFun heq 0)
  · exact h1 (congrFun heq 1)

private theorem sum_stepVec_coord_zero {n : ℕ}
    (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    (∑ i : Fin n, γ.stepVec i 0) = (rightStepCount γ : ℤ) - (leftStepCount γ : ℤ) := by
  rw [rightStepCount_def, leftStepCount_def, cardinalStepCount_def, cardinalStepCount_def,
    Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mem_cardinalStepSet_iff.mp (γ.stepVec_mem i) with h | h | h | h <;> rw [h]
  · simp [cardinalVec_ne (Or.inl (by decide : (-1 : ℤ) ≠ 1))]
  · simp [cardinalVec_ne (Or.inl (by decide : (1 : ℤ) ≠ -1))]
  · simp [cardinalVec_ne (Or.inl (by decide : (0 : ℤ) ≠ 1)),
      cardinalVec_ne (Or.inl (by decide : (0 : ℤ) ≠ -1))]
  · simp [cardinalVec_ne (Or.inl (by decide : (0 : ℤ) ≠ 1)),
      cardinalVec_ne (Or.inl (by decide : (0 : ℤ) ≠ -1))]

private theorem sum_stepVec_coord_one {n : ℕ}
    (γ : Combinatorics.LatticeStepPath cardinalStepSet n) :
    (∑ i : Fin n, γ.stepVec i 1) = (upStepCount γ : ℤ) - (downStepCount γ : ℤ) := by
  rw [upStepCount_def, downStepCount_def, cardinalStepCount_def, cardinalStepCount_def,
    Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mem_cardinalStepSet_iff.mp (γ.stepVec_mem i) with h | h | h | h <;> rw [h]
  · simp [cardinalVec_ne (Or.inr (by decide : (0 : ℤ) ≠ 1)),
      cardinalVec_ne (Or.inr (by decide : (0 : ℤ) ≠ -1))]
  · simp [cardinalVec_ne (Or.inr (by decide : (0 : ℤ) ≠ 1)),
      cardinalVec_ne (Or.inr (by decide : (0 : ℤ) ≠ -1))]
  · simp [cardinalVec_ne (Or.inr (by decide : (-1 : ℤ) ≠ 1))]
  · simp [cardinalVec_ne (Or.inr (by decide : (1 : ℤ) ≠ -1))]

/-- Step-balance characterization: an `n`-step cardinal lattice path starting at `(0, 0)` returns
to `(0, 0)` if and only if its left and right step counts are equal and its down and up step counts
are equal. -/
theorem originReturn_iff_stepCounts_eq {n : ℕ}
    (γ : Combinatorics.LatticeStepPath cardinalStepSet n) (h0 : γ.vertex 0 = ![0, 0]) :
    γ.vertex (Fin.last n) = ![0, 0] ↔
      leftStepCount γ = rightStepCount γ ∧ downStepCount γ = upStepCount γ := by
  rw [vertex_last_eq_add_sum_stepVec, h0, zero_vec2_eq, zero_add]
  constructor
  · intro hend
    have hx := congrFun hend 0
    have hy := congrFun hend 1
    simp only [Finset.sum_apply, Pi.zero_apply] at hx hy
    rw [sum_stepVec_coord_zero] at hx; rw [sum_stepVec_coord_one] at hy; omega
  · rintro ⟨hlr, hdu⟩
    ext i; fin_cases i
    · simp [Fin.zero_eta, sum_stepVec_coord_zero, hlr]
    · simp [Fin.mk_one, sum_stepVec_coord_one, hdu]

/-- Every `OriginReturningCardinalPath` has equal numbers of left/right steps and down/up steps. -/
theorem stepCounts_eq_of_originReturning {n : ℕ} (γ : OriginReturningCardinalPath n) :
    leftStepCount γ.1 = rightStepCount γ.1 ∧ downStepCount γ.1 = upStepCount γ.1 :=
  (originReturn_iff_stepCounts_eq γ.1 γ.2.1).mp γ.2.2

/-! ### Closed-Form Binomial Square and Parity Laws via Orthogonal Coordinates -/

private def diagCoordHom : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun e := ![e 0 + e 1, e 0 - e 1]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

private theorem diagCoordHom_eq_zero_iff {e : Fin 2 → ℤ} : diagCoordHom e = 0 ↔ e = 0 := by
  constructor
  · intro h
    have h0 : e 0 + e 1 = 0 := congrFun h 0
    have h1 : e 0 - e 1 = 0 := congrFun h 1
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> omega
  · rintro rfl; exact map_zero diagCoordHom

private theorem mvConstantTerm_mapDomain_diagCoordHom (F : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    mvConstantTerm (AddMonoidAlgebra.mapDomainRingHom ℤ diagCoordHom F) = mvConstantTerm F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ ih₁ ih₂ => rw [map_add, mvConstantTerm_add, mvConstantTerm_add, ih₁, ih₂]
  | single e r =>
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      mvConstantTerm_single, mvConstantTerm_single]
    simp [diagCoordHom_eq_zero_iff]

private def coordEmbed0 : ℤ →+ (Fin 2 → ℤ) where
  toFun a := ![a, 0]
  map_zero' := zero_vec2_eq
  map_add' a b := by ext i; fin_cases i <;> simp

private def coordEmbed1 : ℤ →+ (Fin 2 → ℤ) where
  toFun b := ![0, b]
  map_zero' := zero_vec2_eq
  map_add' a b := by ext i; fin_cases i <;> simp

private theorem mvConstantTerm_mul_coordEmbed (F G : ℤ[T;T⁻¹]) :
    mvConstantTerm
      (AddMonoidAlgebra.mapDomainRingHom ℤ coordEmbed0 F *
        AddMonoidAlgebra.mapDomainRingHom ℤ coordEmbed1 G) =
      constantTerm F * constantTerm G := by
  induction F using LaurentPolynomial.induction_on' with
  | add F₁ F₂ ih₁ ih₂ =>
    rw [map_add, add_mul, mvConstantTerm_add, constantTerm_add, add_mul, ih₁, ih₂]
  | C_mul_T a r =>
    induction G using LaurentPolynomial.induction_on' with
    | add G₁ G₂ ih₁ ih₂ =>
      rw [map_add, mul_add, mvConstantTerm_add, constantTerm_add, mul_add, ih₁, ih₂]
    | C_mul_T b s =>
      simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.single_mul_single, mvConstantTerm_single]
      simp_rw [LaurentPolynomial.single_eq_C_mul_T, constantTerm_C_mul_T]
      have hab : coordEmbed0 a + coordEmbed1 b = 0 ↔ a = 0 ∧ b = 0 := by
        constructor
        · intro h
          exact ⟨by simpa [coordEmbed0, coordEmbed1] using congrFun h 0,
            by simpa [coordEmbed0, coordEmbed1] using congrFun h 1⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [if_congr hab rfl rfl]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

private theorem mapDomain_diagCoordHom_cardinalWalkPoly :
    AddMonoidAlgebra.mapDomainRingHom ℤ diagCoordHom cardinalWalkPoly =
      AddMonoidAlgebra.mapDomainRingHom ℤ coordEmbed0
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
      AddMonoidAlgebra.mapDomainRingHom ℤ coordEmbed1
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
  simp only [cardinalWalkPoly_def, mvVarInv_def, mvVar_def, LaurentPolynomial.T, map_add,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, add_mul, mul_add,
    AddMonoidAlgebra.single_mul_single, one_mul]
  have e0 : diagCoordHom (Pi.single 0 (-1)) = coordEmbed0 (-1) + coordEmbed1 (-1) := by
    ext i; fin_cases i <;> simp [diagCoordHom, coordEmbed0, coordEmbed1]
  have e1 : diagCoordHom (Pi.single 0 1) = coordEmbed0 1 + coordEmbed1 1 := by
    ext i; fin_cases i <;> simp [diagCoordHom, coordEmbed0, coordEmbed1]
  have e2 : diagCoordHom (Pi.single 1 (-1)) = coordEmbed0 (-1) + coordEmbed1 1 := by
    ext i; fin_cases i <;> simp [diagCoordHom, coordEmbed0, coordEmbed1]
  have e3 : diagCoordHom (Pi.single 1 1) = coordEmbed0 1 + coordEmbed1 (-1) := by
    ext i; fin_cases i <;> simp [diagCoordHom, coordEmbed0, coordEmbed1]
  rw [e0, e1, e2, e3]
  abel

/-- Factorization of the 2D cardinal walk constant term as the square of the 1D random walk
constant term `\mathrm{ct}[(t + t⁻¹)^n]^2`. -/
theorem mvConstantTermSeq_cardinalWalkPoly_eq_sq_onedim (n : ℕ) :
    mvConstantTermSeq cardinalWalkPoly 1 n =
      constantTerm ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ n) ^ 2 := by
  rw [mvConstantTermSeq_one, ← mvConstantTerm_mapDomain_diagCoordHom, map_pow,
    mapDomain_diagCoordHom_cardinalWalkPoly, mul_pow, ← map_pow, ← map_pow,
    mvConstantTerm_mul_coordEmbed, sq]

private theorem constantTerm_T_add_T_inv_pow (n : ℕ) :
    constantTerm ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ^ n) =
      ∑ i ∈ Finset.range (n + 1),
        if (i : ℤ) - ((n - i : ℕ) : ℤ) = 0 then (Nat.choose n i : ℤ) else 0 := by
  rw [add_pow, constantTerm_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_natCast LaurentPolynomial.C, mul_comm _ (LaurentPolynomial.C _),
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_neg_one,
    ← LaurentPolynomial.T_add, ← sub_eq_add_neg, constantTerm_C_mul_T]

/-- Closed-form binomial-square formula at even lengths:
`\mathrm{ct}[(x⁻¹ + x + y⁻¹ + y)^{2k}] = \binom{2k}{k}^2`. -/
theorem mvConstantTermSeq_cardinalWalkPoly_even (k : ℕ) :
    mvConstantTermSeq cardinalWalkPoly 1 (2 * k) = (Nat.choose (2 * k) k : ℤ) ^ 2 := by
  rw [mvConstantTermSeq_cardinalWalkPoly_eq_sq_onedim, constantTerm_T_add_T_inv_pow]
  congr 1
  rw [Finset.sum_eq_single k]
  · have hk : (k : ℤ) - ((2 * k - k : ℕ) : ℤ) = 0 := by omega
    simp [hk]
  · intro i hi hik
    rw [Finset.mem_range] at hi
    have hne : (i : ℤ) - ((2 * k - i : ℕ) : ℤ) ≠ 0 := by omega
    simp [hne]
  · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk

/-- Parity vanishing at odd lengths: `\mathrm{ct}[(x⁻¹ + x + y⁻¹ + y)^n] = 0` for odd `n`. -/
theorem mvConstantTermSeq_cardinalWalkPoly_of_odd {n : ℕ} (hn : Odd n) :
    mvConstantTermSeq cardinalWalkPoly 1 n = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [mvConstantTermSeq_cardinalWalkPoly_eq_sq_onedim, constantTerm_T_add_T_inv_pow]
  have hsum : (∑ i ∈ Finset.range (2 * k + 1 + 1),
      if (i : ℤ) - ((2 * k + 1 - i : ℕ) : ℤ) = 0 then (Nat.choose (2 * k + 1) i : ℤ) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hne : (i : ℤ) - ((2 * k + 1 - i : ℕ) : ℤ) ≠ 0 := by omega
    simp [hne]
  rw [hsum]; ring

/-- Strict positivity at even lengths: `0 < \mathrm{ct}[(x⁻¹ + x + y⁻¹ + y)^n]` for even `n`. -/
theorem mvConstantTermSeq_cardinalWalkPoly_pos_of_even {n : ℕ} (hn : Even n) :
    0 < mvConstantTermSeq cardinalWalkPoly 1 n := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, mvConstantTermSeq_cardinalWalkPoly_even]
  have hpos : (0 : ℤ) < (Nat.choose (2 * k) k : ℤ) := by exact_mod_cast Nat.choose_pos (by omega)
  exact pow_pos hpos 2

/-- Cardinality of `OriginReturningCardinalPath (2 * k)` equals `Nat.choose (2 * k) k ^ 2`. -/
theorem card_originReturningCardinalPath_even (k : ℕ) :
    Fintype.card (OriginReturningCardinalPath (2 * k)) = Nat.choose (2 * k) k ^ 2 := by
  have h := mvConstantTermSeq_cardinalWalkPoly_eq_card (2 * k)
  rw [mvConstantTermSeq_cardinalWalkPoly_even] at h
  exact_mod_cast h.symm

/-- Cardinality of `OriginReturningCardinalPath n` is `0` for odd `n`. -/
theorem card_originReturningCardinalPath_of_odd {n : ℕ} (hn : Odd n) :
    Fintype.card (OriginReturningCardinalPath n) = 0 := by
  have h := mvConstantTermSeq_cardinalWalkPoly_eq_card n
  rw [mvConstantTermSeq_cardinalWalkPoly_of_odd hn] at h
  exact_mod_cast h.symm

/-! ### Explicit Initial Values and Illustrated 6-Step Cardinal Paths -/

/-- Initial term `A(0) = 1` of the cardinal walk constant-term sequence. -/
theorem mvConstantTermSeq_cardinalWalkPoly_zero :
    mvConstantTermSeq cardinalWalkPoly 1 0 = 1 :=
  mvConstantTermSeq_one_zero cardinalWalkPoly

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_one :
    mvConstantTermSeq cardinalWalkPoly 1 1 = 0 :=
  mvConstantTermSeq_cardinalWalkPoly_of_odd ⟨0, rfl⟩

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_two :
    mvConstantTermSeq cardinalWalkPoly 1 2 = 4 :=
  (mvConstantTermSeq_cardinalWalkPoly_even 1).trans (by decide)

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_three :
    mvConstantTermSeq cardinalWalkPoly 1 3 = 0 :=
  mvConstantTermSeq_cardinalWalkPoly_of_odd ⟨1, rfl⟩

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_four :
    mvConstantTermSeq cardinalWalkPoly 1 4 = 36 :=
  (mvConstantTermSeq_cardinalWalkPoly_even 2).trans (by decide)

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_five :
    mvConstantTermSeq cardinalWalkPoly 1 5 = 0 :=
  mvConstantTermSeq_cardinalWalkPoly_of_odd ⟨2, rfl⟩

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_six :
    mvConstantTermSeq cardinalWalkPoly 1 6 = 400 :=
  (mvConstantTermSeq_cardinalWalkPoly_even 3).trans (by decide)

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_seven :
    mvConstantTermSeq cardinalWalkPoly 1 7 = 0 :=
  mvConstantTermSeq_cardinalWalkPoly_of_odd ⟨3, rfl⟩

@[simp] theorem mvConstantTermSeq_cardinalWalkPoly_eight :
    mvConstantTermSeq cardinalWalkPoly 1 8 = 4900 :=
  (mvConstantTermSeq_cardinalWalkPoly_even 4).trans (by decide)

/-- There are `400` origin-returning two-dimensional cardinal lattice paths of length `6`. -/
theorem card_originReturningCardinalPath_six :
    Fintype.card (OriginReturningCardinalPath 6) = 400 :=
  (card_originReturningCardinalPath_even 3).trans (by decide)

private theorem cardinalStep_of_coords {v : Fin 2 → ℤ}
    (h : (v 0 = -1 ∧ v 1 = 0) ∨ (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = -1) ∨
      (v 0 = 0 ∧ v 1 = 1)) : v ∈ cardinalStepSet := by
  rw [mem_cardinalStepSet_iff]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext a; fin_cases a <;> assumption
  · right; left; ext a; fin_cases a <;> assumption
  · right; right; left; ext a; fin_cases a <;> assumption
  · right; right; right; ext a; fin_cases a <;> assumption

/-- The 6-step origin-returning cardinal path `(R, U, R, D, L, L)` visiting
`(0, 0) → (1, 0) → (1, 1) → (2, 1) → (2, 0) → (1, 0) → (0, 0)`. -/
def cardinalPathRURDLL : OriginReturningCardinalPath 6 :=
  ⟨{ vertex := fun k ↦ match k.val with
       | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![1, 1] | 3 => ![2, 1]
       | 4 => ![2, 0] | 5 => ![1, 0] | _ => ![0, 0]
     step_mem := by intro i; fin_cases i <;> exact cardinalStep_of_coords (by decide) },
   by constructor <;> rfl⟩

/-- The 6-step origin-returning cardinal path `(U, U, L, D, D, R)` visiting
`(0, 0) → (0, 1) → (0, 2) → (-1, 2) → (-1, 1) → (-1, 0) → (0, 0)`. -/
def cardinalPathUULDDR : OriginReturningCardinalPath 6 :=
  ⟨{ vertex := fun k ↦ match k.val with
       | 0 => ![0, 0] | 1 => ![0, 1] | 2 => ![0, 2] | 3 => ![-1, 2]
       | 4 => ![-1, 1] | 5 => ![-1, 0] | _ => ![0, 0]
     step_mem := by intro i; fin_cases i <;> exact cardinalStep_of_coords (by decide) },
   by constructor <;> rfl⟩

/-- The 6-step origin-returning cardinal path `(D, L, D, R, U, U)` visiting
`(0, 0) → (0, -1) → (-1, -1) → (-1, -2) → (0, -2) → (0, -1) → (0, 0)`. -/
def cardinalPathDLDRUU : OriginReturningCardinalPath 6 :=
  ⟨{ vertex := fun k ↦ match k.val with
       | 0 => ![0, 0] | 1 => ![0, -1] | 2 => ![-1, -1] | 3 => ![-1, -2]
       | 4 => ![0, -2] | 5 => ![0, -1] | _ => ![0, 0]
     step_mem := by intro i; fin_cases i <;> exact cardinalStep_of_coords (by decide) },
   by constructor <;> rfl⟩

/-- `cardinalPathRURDLL` and `cardinalPathUULDDR` are distinct 6-step paths. -/
theorem cardinalPathRURDLL_ne_cardinalPathUULDDR :
    cardinalPathRURDLL ≠ cardinalPathUULDDR := by
  intro h
  have hv := congrFun (congrFun (congrArg (fun γ ↦ γ.1.vertex) h) 1) 0
  norm_num [cardinalPathRURDLL, cardinalPathUULDDR] at hv

/-- `cardinalPathRURDLL` and `cardinalPathDLDRUU` are distinct 6-step paths. -/
theorem cardinalPathRURDLL_ne_cardinalPathDLDRUU :
    cardinalPathRURDLL ≠ cardinalPathDLDRUU := by
  intro h
  have hv := congrFun (congrFun (congrArg (fun γ ↦ γ.1.vertex) h) 1) 0
  norm_num [cardinalPathRURDLL, cardinalPathDLDRUU] at hv

/-- `cardinalPathUULDDR` and `cardinalPathDLDRUU` are distinct 6-step paths. -/
theorem cardinalPathUULDDR_ne_cardinalPathDLDRUU :
    cardinalPathUULDDR ≠ cardinalPathDLDRUU := by
  intro h
  have hv := congrFun (congrFun (congrArg (fun γ ↦ γ.1.vertex) h) 1) 1
  norm_num [cardinalPathUULDDR, cardinalPathDLDRUU] at hv

/-- The three illustrated 6-step origin-returning cardinal lattice paths are pairwise distinct. -/
theorem nodup_exampleCardinalPaths :
    [cardinalPathRURDLL, cardinalPathUULDDR, cardinalPathDLDRUU].Nodup := by
  simp [cardinalPathRURDLL_ne_cardinalPathUULDDR, cardinalPathRURDLL_ne_cardinalPathDLDRUU,
    cardinalPathUULDDR_ne_cardinalPathDLDRUU]

/-! ### Base-2 Finite Automaton Example -/

/-- Four-state deterministic finite automaton with output over alphabet `Fin 2` and output `ZMod 2`,
with start state `0`, outputs `(1, 1, 0, 0)`, and transitions `(0, 0) ↦ 1`, `(0, 1) ↦ 2`,
`(1, 0) ↦ 0`, `(1, 1) ↦ 3`, `(2, 0) ↦ 3`, `(2, 1) ↦ 0`, and `(3, _) ↦ 3`. -/
def base2ExampleDFAO : TauCeti.DFAO (Fin 2) (Fin 4) (ZMod 2) where
  step q d :=
    match q, d with
    | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 3 | 2, 0 => 3 | 2, 1 => 0 | 3, _ => 3
  start := 0
  output q := match q with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0

@[simp, grind =] theorem base2ExampleDFAO_start : base2ExampleDFAO.start = 0 := rfl

/-- Sequence over `ZMod 2` computed by `base2ExampleDFAO` on least-significant-first base-2
digits. -/
def base2ExampleSeq (n : ℕ) : ZMod 2 :=
  base2ExampleDFAO.output (base2ExampleDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)))

/-- Definitional characterization of `base2ExampleSeq`. -/
theorem base2ExampleSeq_def (n : ℕ) :
    base2ExampleSeq n =
      base2ExampleDFAO.output (base2ExampleDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) := rfl

/-- `base2ExampleSeq` is 2-automatic. -/
theorem isAutomatic_base2ExampleSeq : TauCeti.IsAutomatic 2 base2ExampleSeq :=
  base2ExampleDFAO.isAutomatic

/-- Stepping on digit `0` preserves the output of every state of `base2ExampleDFAO`. -/
@[simp, grind =] theorem output_step_base2ExampleDFAO_zero (q : Fin 4) :
    base2ExampleDFAO.output (base2ExampleDFAO.step q 0) = base2ExampleDFAO.output q := by
  fin_cases q <;> rfl

/-- Appending a trailing (most-significant) zero digit preserves the output of
`base2ExampleDFAO`, reconciling `Nat.digits 2 0 = []` with the single-digit `[0]` convention. -/
@[grind =] theorem output_eval_base2ExampleDFAO_append_zero (w : List (Fin 2)) :
    base2ExampleDFAO.output (base2ExampleDFAO.eval (w ++ [0])) =
      base2ExampleDFAO.output (base2ExampleDFAO.eval w) := by
  rw [TauCeti.DFAO.eval_append_singleton, output_step_base2ExampleDFAO_zero]

/-- Appending any number of trailing zero digits preserves the output of `base2ExampleDFAO`. -/
theorem output_eval_base2ExampleDFAO_append_replicate_zero (w : List (Fin 2)) (k : ℕ) :
    base2ExampleDFAO.output (base2ExampleDFAO.eval (w ++ List.replicate k 0)) =
      base2ExampleDFAO.output (base2ExampleDFAO.eval w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have hrep : w ++ List.replicate (k + 1) (0 : Fin 2) = (w ++ [0]) ++ List.replicate k 0 := by
      rw [List.replicate_succ, show 0 :: List.replicate k (0 : Fin 2) = [0] ++ List.replicate k 0
        from rfl, ← List.append_assoc]
    rw [hrep, ih, output_eval_base2ExampleDFAO_append_zero]

/-- State reached on the single-digit word `[0]` for `n = 0` (`q₀ → q₁`, outputting `1`). -/
theorem eval_base2ExampleDFAO_singleton_zero :
    base2ExampleDFAO.eval [0] = 1 ∧ base2ExampleDFAO.output (base2ExampleDFAO.eval [0]) = 1 := by
  simp [base2ExampleDFAO]

/-- State run and output for `n = 1` (binary `1`, digits `[1]`: `q₀ → q₂`, outputting `0`). -/
theorem eval_base2ExampleDFAO_digits_one :
    (Nat.digits 2 1).map (Fin.ofNat 2) = [1] ∧
      base2ExampleDFAO.eval [1] = 2 ∧ base2ExampleSeq 1 = 0 := by
  simp [base2ExampleSeq_def, base2ExampleDFAO]

/-- State run and output for `n = 2` (binary `10`, least-significant-first digits `[0, 1]`:
`q₀ → q₁ → q₃`, outputting `0`). -/
theorem eval_base2ExampleDFAO_digits_two :
    (Nat.digits 2 2).map (Fin.ofNat 2) = [0, 1] ∧
      base2ExampleDFAO.eval [0] = 1 ∧ base2ExampleDFAO.eval [0, 1] = 3 ∧
      base2ExampleSeq 2 = 0 := by
  have hd : (Nat.digits 2 2).map (Fin.ofNat 2) = [0, 1] := by decide
  rw [base2ExampleSeq_def, hd]
  simp [base2ExampleDFAO]

/-- State run and output for `n = 3` (binary `11`, digits `[1, 1]`: `q₀ → q₂ → q₀`,
outputting `1`). -/
theorem eval_base2ExampleDFAO_digits_three :
    (Nat.digits 2 3).map (Fin.ofNat 2) = [1, 1] ∧
      base2ExampleDFAO.eval [1] = 2 ∧ base2ExampleDFAO.eval [1, 1] = 0 ∧
      base2ExampleSeq 3 = 1 := by
  have hd : (Nat.digits 2 3).map (Fin.ofNat 2) = [1, 1] := by decide
  rw [base2ExampleSeq_def, hd]
  simp [base2ExampleDFAO]

/-- State run and output for `n = 4` (binary `100`, least-significant-first digits `[0, 0, 1]`:
`q₀ → q₁ → q₀ → q₂`, outputting `0`). -/
theorem eval_base2ExampleDFAO_digits_four :
    (Nat.digits 2 4).map (Fin.ofNat 2) = [0, 0, 1] ∧
      base2ExampleDFAO.eval [0] = 1 ∧ base2ExampleDFAO.eval [0, 0] = 0 ∧
      base2ExampleDFAO.eval [0, 0, 1] = 2 ∧ base2ExampleSeq 4 = 0 := by
  have hd : (Nat.digits 2 4).map (Fin.ofNat 2) = [0, 0, 1] := by decide
  rw [base2ExampleSeq_def, hd]
  simp [base2ExampleDFAO]

@[simp] theorem base2ExampleSeq_zero : base2ExampleSeq 0 = 1 := by
  simp [base2ExampleSeq_def, base2ExampleDFAO]

@[simp] theorem base2ExampleSeq_one : base2ExampleSeq 1 = 0 :=
  eval_base2ExampleDFAO_digits_one.2.2

@[simp] theorem base2ExampleSeq_two : base2ExampleSeq 2 = 0 :=
  eval_base2ExampleDFAO_digits_two.2.2.2

@[simp] theorem base2ExampleSeq_three : base2ExampleSeq 3 = 1 :=
  eval_base2ExampleDFAO_digits_three.2.2.2

@[simp] theorem base2ExampleSeq_four : base2ExampleSeq 4 = 0 :=
  eval_base2ExampleDFAO_digits_four.2.2.2.2

end Papers.arxiv_2504_19031
