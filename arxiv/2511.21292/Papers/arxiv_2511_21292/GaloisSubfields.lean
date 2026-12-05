module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Algebra.ZMod
public import Papers.arxiv_2511_21292.ExplicitAutomorphisms
public import Papers.arxiv_2511_21292.WeierstrassSemigroup
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField

import PaperLib.FieldTheory.FunctionField.ZetaDivisibility
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Defining Equations and Genera of Galois Subfields of the Abdón–Torres Curve

Develops the $\mathbb{F}_2[T]$-module structure via iterated Frobenius squaring on
characteristic-$2$ algebras and on the zero locus $\Omega = \{c \in k : h(c) = 0\}$, constructs the
product subgroups $G = C_m N_p \le \mathrm{Aut}(F / k)$ associated to $m \mid (2^n + 1)$ and
$p(T) \mid H(T)$, proves the explicit fixed-subfield equation
$w^{(2^n + 1) / m} = z^{H(T) / p(T)}$ with $w = x^m$ and $z = y^{p(T)}$, establishes Hasse–Weil
maximality and the genus formula $g = \frac{2^n + 1 - m}{2 m} (2^{n - 1 - \deg p} - 1)$, and proves
both the repaired specializations and compiling finite-field counterexamples for the two
corollaries at the end of Section 4.2.

## Main declarations

- `Papers.arxiv_2511_21292.frobeniusPolyAct`, `Papers.arxiv_2511_21292.frobeniusPolyEnd`,
  `Papers.arxiv_2511_21292.abdonTorresOperatorPoly`,
  `Papers.arxiv_2511_21292.frobeniusKernelSubmodule`,
  `Papers.arxiv_2511_21292.frobeniusKernelAddSubgroup`,
  `Papers.arxiv_2511_21292.frobeniusKernelFinset`.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.cyclicSubgroupOfOrder`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.verticalKernelSubgroup`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.productAutSubgroup`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.productAutSubgroupMulEquiv`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.pow_div_eq_frobeniusPolyAct_divByMonic`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.fixedField_productAutSubgroup`.
- `Papers.arxiv_2511_21292.genus_of_frobeniusPolyAct_divByMonic_eq_pow`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.isMaximal_fixedField_productAutSubgroup`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.isMaximal_adjoin_pow_frobeniusPolyAct`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_adjoin_pow_frobeniusPolyAct`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_fixedField_productAutSubgroup`.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.fixedField_cyclicSubgroupOfOrder`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_adjoin_pow_y`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.fixedField_verticalKernelSubgroup`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_adjoin_x_frobeniusPolyAct`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_adjoin_pow_succ_frobeniusPolyAct`,
  `Papers.arxiv_2511_21292.exists_galoisField_two_six_cyclicFixedField_genus_counterexample`,
  `Papers.arxiv_2511_21292.exists_galoisField_two_six_literalEq_genus_counterexample`,
  `Papers.arxiv_2511_21292.exists_galoisField_two_eight_verticalFixedField_genus_counterexample`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`), Section 4.2 (`L678–761`):
  - Frobenius $\mathbb{F}_2[T]$-action and kernel submodules (`L681–691`): `frobeniusPolyAct`,
    `frobeniusPolyEnd`, `abdonTorresOperatorPoly`, `frobeniusKernelSubmodule`,
    `frobeniusKernelAddSubgroup`, `frobeniusKernelFinset`.
  - Proposition `\label{prop:subfld_eqn}` (`L692–726`):
    `IsAbdonTorresCoordinates.cyclicSubgroupOfOrder`,
    `IsAbdonTorresCoordinates.verticalKernelSubgroup`,
    `IsAbdonTorresCoordinates.productAutSubgroup`,
    `IsAbdonTorresCoordinates.productAutSubgroupMulEquiv`,
    `IsAbdonTorresCoordinates.pow_div_eq_frobeniusPolyAct_divByMonic`,
    `IsAbdonTorresCoordinates.fixedField_productAutSubgroup`.
  - Theorem `\label{thm:5.2}` (`L728–746`):
    `genus_of_frobeniusPolyAct_divByMonic_eq_pow`,
    `IsAbdonTorresCoordinates.isMaximal_fixedField_productAutSubgroup`,
    `IsAbdonTorresCoordinates.isMaximal_adjoin_pow_frobeniusPolyAct`,
    `IsAbdonTorresCoordinates.genus_adjoin_pow_frobeniusPolyAct`,
    `IsAbdonTorresCoordinates.genus_fixedField_productAutSubgroup`.
  - Unlabelled corollaries (`L748–753` and `L755–760`): repaired fixed-field, maximality, and genus
    specializations together with finite-field counterexamples to the printed formulas.

## Formalization Notes

1. First corollary after `\label{thm:5.2}` (`arXiv:2511.21292v1`, `L748–753`, Errata Item 2):
   specializing `\label{thm:5.2}` to $p(T) = 1$ ($d = 0$, $z^{q/2} + \cdots + z = w^{(q+1)/m}$)
   gives genus $\frac{q + 1 - m}{2 m} (2^{n-1} - 1)$, whereas `L752` prints the $m = 1$ formula
   $2^{n-1} (2^{n-1-d} - 1)$ with unbound parameter $d$. Over $\mathbb{F}_{64}$ ($n = 3$, $q = 8$)
   with $m = 3$, $g = 3$, which is not of the form $4 (2^{2 - d} - 1)$ for any $d \in \mathbb{N}$
   (`exists_galoisField_two_six_cyclicFixedField_genus_counterexample`).
2. Second corollary after `\label{thm:5.2}` (`arXiv:2511.21292v1`, `L755–760`, Errata Item 3):
   `L758–759` writes $z^{H(T)/p(T)} = w$ with genus $\frac{q + 1 - m}{2 m} (2^{n-1} - 1)$ (leaving
   $m$ unbound). The literal equation $z^{H(T)/p(T)} = w$ ($m = q + 1$) defines the rational
   function field $\mathbb{F}_{q^2}(z)$ of genus $0$
   (`exists_galoisField_two_six_literalEq_genus_counterexample`), while the $m = 1$ specialization
   $z^{H(T)/p(T)} = x^{q + 1}$ fixed by $N_p$ has genus $2^{n-1} (2^{n - 1 - d} - 1)$, which equals
   $24$ over $\mathbb{F}_{256}$ ($n = 4$, $p(T) = T + 1$, $d = 1$) and disagrees with
   $\frac{17 - m}{2 m} \cdot 7$ for all $m \in \mathbb{N}$
   (`exists_galoisField_two_eight_verticalFixedField_genus_counterexample`).
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

/-! ### 1. Frobenius Polynomial Action, Operator Polynomial, and Kernel Subspaces -/

/-- Action $z^{f(T)} = f(\tau)(z) = \sum_i a_i z^{2^i}$ of a polynomial $f \in \mathbb{F}_2[X]$ via
iterated squaring on a semiring `R`. -/
noncomputable def frobeniusPolyAct {R : Type*} [Semiring R] (f : (ZMod 2)[X]) (z : R) : R :=
  f.sum fun i a ↦ a.val • z ^ (2 ^ i)

theorem frobeniusPolyAct_def {R : Type*} [Semiring R] (f : (ZMod 2)[X]) (z : R) :
    frobeniusPolyAct f z = f.sum fun i a ↦ a.val • z ^ (2 ^ i) := by rfl

/-- Over any commutative $\mathbb{F}_2$-algebra, `frobeniusPolyAct f z` coincides with evaluating
Ore's $2$-linearized polynomial $\mathcal{L}_2(f)$ at `z`. -/
theorem frobeniusPolyAct_eq_aeval_qLinearizedMap {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (f : (ZMod 2)[X]) (z : R) :
    frobeniusPolyAct f z = aeval z (Polynomial.qLinearizedMap (ZMod 2) 2 f) := by
  rw [frobeniusPolyAct_def, Polynomial.qLinearizedMap_apply, Polynomial.sum_def,
    Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  conv_rhs => rw [← ZMod.natCast_zmod_val (f.coeff i), Nat.cast_smul_eq_nsmul]

private theorem eval₂_map_qLinearizedMap_eq_frobeniusPolyAct {R S : Type*} [CommRing R] [CommRing S]
    (φ : ZMod 2 →+* R) (ψ : R →+* S) (f : (ZMod 2)[X]) (z : S) :
    eval₂ ψ z ((Polynomial.qLinearizedMap (ZMod 2) 2 f).map φ) = frobeniusPolyAct f z := by
  let _ : Algebra (ZMod 2) S := (ψ.comp φ).toAlgebra
  rw [eval₂_map]; exact (frobeniusPolyAct_eq_aeval_qLinearizedMap f z).symm

@[simp] theorem frobeniusPolyAct_zero_left {R : Type*} [Semiring R] (z : R) :
    frobeniusPolyAct 0 z = 0 := by simp [frobeniusPolyAct]

@[simp] theorem frobeniusPolyAct_zero_right {R : Type*} [Semiring R] (f : (ZMod 2)[X]) :
    frobeniusPolyAct f (0 : R) = 0 := by
  rw [frobeniusPolyAct_def, Polynomial.sum_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [zero_pow (Nat.two_pow_pos i).ne', smul_zero]

@[simp] theorem frobeniusPolyAct_X_pow {R : Type*} [Semiring R] (i : ℕ) (z : R) :
    frobeniusPolyAct (X ^ i) z = z ^ (2 ^ i) := by
  simp [frobeniusPolyAct, ← monomial_one_right_eq_X_pow, show (1 : ZMod 2).val = 1 from rfl]

@[simp] theorem frobeniusPolyAct_one {R : Type*} [Semiring R] (z : R) :
    frobeniusPolyAct 1 z = z := by simpa using frobeniusPolyAct_X_pow 0 z

@[simp] theorem frobeniusPolyAct_X {R : Type*} [Semiring R] (z : R) :
    frobeniusPolyAct X z = z ^ 2 := by simpa using frobeniusPolyAct_X_pow 1 z

/-- Semiring homomorphisms commute with `frobeniusPolyAct`. -/
theorem map_frobeniusPolyAct {R S M : Type*} [Semiring R] [Semiring S] [FunLike M R S]
    [RingHomClass M R S] (φ : M) (f : (ZMod 2)[X]) (z : R) :
    φ (frobeniusPolyAct f z) = frobeniusPolyAct f (φ z) := by
  simp [frobeniusPolyAct_def, Polynomial.sum_def, map_sum, map_pow]

/-- Additivity of `frobeniusPolyAct` in the polynomial argument in characteristic $2$. -/
theorem frobeniusPolyAct_add_left {R : Type*} [CommRing R] [CharP R 2]
    (f g : (ZMod 2)[X]) (z : R) :
    frobeniusPolyAct (f + g) z = frobeniusPolyAct f z + frobeniusPolyAct g z := by
  let _ : Algebra (ZMod 2) R := ZMod.algebra R 2
  simp [frobeniusPolyAct_eq_aeval_qLinearizedMap, map_add]

/-- Additivity of `frobeniusPolyAct` in the ring element in characteristic $2$. -/
theorem frobeniusPolyAct_add_right {R : Type*} [CommRing R] [CharP R 2]
    (f : (ZMod 2)[X]) (z₁ z₂ : R) :
    frobeniusPolyAct f (z₁ + z₂) = frobeniusPolyAct f z₁ + frobeniusPolyAct f z₂ := by
  let _ : Algebra (ZMod 2) R := ZMod.algebra R 2
  have hb (z : R) :
      frobeniusPolyAct f z = (aeval (FiniteField.frobeniusAlgHom (ZMod 2) R).toLinearMap f) z := by
    have h1 := Polynomial.aeval_qLinearizedMap_eq_frobeniusAlgHom (F := ZMod 2) (A := R) f z
    rw [ZMod.card 2] at h1
    exact (frobeniusPolyAct_eq_aeval_qLinearizedMap f z).trans h1
  rw [hb, hb, hb, map_add]

theorem frobeniusPolyAct_sub_right {R : Type*} [CommRing R] [CharP R 2]
    (f : (ZMod 2)[X]) (z₁ z₂ : R) :
    frobeniusPolyAct f (z₁ - z₂) = frobeniusPolyAct f z₁ - frobeniusPolyAct f z₂ := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, frobeniusPolyAct_add_right]

/-- Symbolic composition law $z^{(f \cdot g)(T)} = (z^{g(T)})^{f(T)}$ in characteristic $2$. -/
theorem frobeniusPolyAct_mul {R : Type*} [CommRing R] [CharP R 2]
    (f g : (ZMod 2)[X]) (z : R) :
    frobeniusPolyAct (f * g) z = frobeniusPolyAct f (frobeniusPolyAct g z) := by
  let _ : Algebra (ZMod 2) R := ZMod.algebra R 2
  have hcomp := Polynomial.qLinearizedMap_comp (F := ZMod 2) f g
  rw [Nat.card_zmod 2] at hcomp
  rw [frobeniusPolyAct_eq_aeval_qLinearizedMap, frobeniusPolyAct_eq_aeval_qLinearizedMap,
    frobeniusPolyAct_eq_aeval_qLinearizedMap, ← hcomp, Polynomial.aeval_comp]

/-- The $\mathbb{F}_2$-linear endomorphism ring homomorphism
$\phi : \mathbb{F}_2[X] \to \mathrm{End}_{\mathbb{F}_2}(R)$ sending $f(T)$ to $f(\tau)$. -/
noncomputable def frobeniusPolyEnd (R : Type*) [CommRing R] [Algebra (ZMod 2) R] :
    (ZMod 2)[X] →+* Module.End (ZMod 2) R :=
  (Polynomial.aeval (FiniteField.frobeniusAlgHom (ZMod 2) R).toLinearMap).toRingHom

theorem frobeniusPolyEnd_def (R : Type*) [CommRing R] [Algebra (ZMod 2) R] :
    frobeniusPolyEnd R =
      (Polynomial.aeval (FiniteField.frobeniusAlgHom (ZMod 2) R).toLinearMap).toRingHom := by rfl

@[simp] theorem frobeniusPolyEnd_apply {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (f : (ZMod 2)[X]) (z : R) :
    frobeniusPolyEnd R f z = frobeniusPolyAct f z := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [frobeniusPolyEnd_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← Polynomial.aeval_qLinearizedMap_eq_frobeniusAlgHom, hcard,
    frobeniusPolyAct_eq_aeval_qLinearizedMap]

/-- The operator polynomial $H(T) = \sum_{j=0}^{n-1} T^j \in \mathbb{F}_2[X]$ lifting the
Abdón–Torres additive polynomial $h(Y) = \sum_{j=0}^{n-1} Y^{2^j}$. -/
noncomputable def abdonTorresOperatorPoly (n : ℕ) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range n, X ^ j

theorem abdonTorresOperatorPoly_def (n : ℕ) :
    abdonTorresOperatorPoly n = ∑ j ∈ Finset.range n, X ^ j := by rfl

@[simp] theorem abdonTorresOperatorPoly_zero : abdonTorresOperatorPoly 0 = 0 := by
  simp [abdonTorresOperatorPoly]

theorem abdonTorresOperatorPoly_succ (n : ℕ) :
    abdonTorresOperatorPoly (n + 1) = abdonTorresOperatorPoly n + X ^ n := by
  rw [abdonTorresOperatorPoly_def, Finset.sum_range_succ, abdonTorresOperatorPoly_def]

/-- Geometric-series identity $(X - 1) H(X) = X^n - 1$ in $\mathbb{F}_2[X]$. -/
theorem mul_abdonTorresOperatorPoly (n : ℕ) :
    (X - 1) * abdonTorresOperatorPoly n = X ^ n - 1 := by
  rw [mul_comm, abdonTorresOperatorPoly_def, geom_sum_mul]

/-- Quotient representation $H(X) = (X^n - 1) /_{\mathrm{m}} (X - 1)$ in $\mathbb{F}_2[X]$. -/
theorem abdonTorresOperatorPoly_eq_divByMonic (n : ℕ) :
    abdonTorresOperatorPoly n = (X ^ n - 1) /ₘ (X - 1) := by
  rw [← mul_abdonTorresOperatorPoly n,
    mul_divByMonic_cancel_left _ (by simpa using monic_X_sub_C (1 : ZMod 2))]

private theorem degree_abdonTorresOperatorPoly_lt :
    ∀ n : ℕ, (abdonTorresOperatorPoly n).degree < (n : WithBot ℕ)
  | 0 => by simp
  | m + 1 => by
      have hlt : (m : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
      rw [abdonTorresOperatorPoly_succ]
      exact (degree_add_le _ _).trans_lt
        (max_lt ((degree_abdonTorresOperatorPoly_lt m).trans hlt)
          ((degree_X_pow_le _).trans_lt hlt))

/-- For $1 \le n$, `abdonTorresOperatorPoly n` is monic. -/
theorem monic_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) :
    (abdonTorresOperatorPoly n).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [abdonTorresOperatorPoly_succ, add_comm]
  exact monic_X_pow_add (degree_abdonTorresOperatorPoly_lt m)

theorem abdonTorresOperatorPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    abdonTorresOperatorPoly n ≠ 0 := (monic_abdonTorresOperatorPoly hn).ne_zero

/-- For $1 \le n$, `abdonTorresOperatorPoly n` has degree $n - 1$. -/
theorem natDegree_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) :
    (abdonTorresOperatorPoly n).natDegree = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [abdonTorresOperatorPoly_succ, add_comm, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow,
    Nat.add_sub_cancel]
  rw [degree_X_pow]; exact degree_abdonTorresOperatorPoly_lt m

/-- Ore's $2$-linearized lift sends `abdonTorresOperatorPoly n` to `abdonTorresPoly (ZMod 2) n`. -/
@[simp] theorem qLinearizedMap_abdonTorresOperatorPoly (n : ℕ) :
    Polynomial.qLinearizedMap (ZMod 2) 2 (abdonTorresOperatorPoly n) =
      abdonTorresPoly (ZMod 2) n := by
  simp [abdonTorresOperatorPoly_def, abdonTorresPoly_def, map_sum]

/-- Acting by `abdonTorresOperatorPoly n` evaluates `abdonTorresPoly R n` in characteristic $2$. -/
@[simp] theorem frobeniusPolyAct_abdonTorresOperatorPoly {R : Type*} [CommRing R] [CharP R 2]
    (n : ℕ) (z : R) :
    frobeniusPolyAct (abdonTorresOperatorPoly n) z = (abdonTorresPoly R n).eval z := by
  let _ : Algebra (ZMod 2) R := ZMod.algebra R 2
  rw [frobeniusPolyAct_eq_aeval_qLinearizedMap, qLinearizedMap_abdonTorresOperatorPoly,
    aeval_abdonTorresPoly_eq_eval]

private theorem monic_of_ne_zero_zmod_two {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Monic.def]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) p.leadingCoeff with h0 | h1
  · exact absurd h0 (leadingCoeff_ne_zero.mpr hp)
  · exact h1

/-- For $1 \le n$, every divisor of `abdonTorresOperatorPoly n` in $\mathbb{F}_2[X]$ is monic. -/
theorem monic_of_dvd_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) : p.Monic :=
  monic_of_ne_zero_zmod_two fun h0 ↦
    abdonTorresOperatorPoly_ne_zero hn (zero_dvd_iff.mp (h0 ▸ hp))

/-- Every divisor `p` of `abdonTorresOperatorPoly n` ($1 \le n$) has $\deg p \le n - 1$. -/
theorem natDegree_le_of_dvd_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) : p.natDegree ≤ n - 1 :=
  natDegree_abdonTorresOperatorPoly hn ▸
    natDegree_le_of_dvd hp (abdonTorresOperatorPoly_ne_zero hn)

/-- Exact factorization $p \cdot (H /_{\mathrm{m}} p) = H$ for any divisor $p \mid H$. -/
theorem mul_divByMonic_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    p * (abdonTorresOperatorPoly n /ₘ p) = abdonTorresOperatorPoly n := by
  have hmod := (modByMonic_eq_zero_iff_dvd (monic_of_dvd_abdonTorresOperatorPoly hn hp)).mpr hp
  have hdiv := modByMonic_add_div (abdonTorresOperatorPoly n) p
  rwa [hmod, zero_add] at hdiv

/-- For $1 \le n$ and $p \mid H$, the quotient $H /_{\mathrm{m}} p$ also divides $H$. -/
theorem divByMonic_abdonTorresOperatorPoly_dvd {n : ℕ} (hn : 1 ≤ n) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    abdonTorresOperatorPoly n /ₘ p ∣ abdonTorresOperatorPoly n :=
  ⟨p, (mul_divByMonic_abdonTorresOperatorPoly hn hp).symm.trans (mul_comm _ _)⟩

/-- Degree formula $\deg(H /_{\mathrm{m}} p) = n - 1 - \deg p$ for $1 \le n$ and $p \mid H$. -/
theorem natDegree_divByMonic_abdonTorresOperatorPoly {n : ℕ} (hn : 1 ≤ n) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    (abdonTorresOperatorPoly n /ₘ p).natDegree = n - 1 - p.natDegree := by
  have hmul := congrArg Polynomial.natDegree (mul_divByMonic_abdonTorresOperatorPoly hn hp)
  have hp0 := (monic_of_dvd_abdonTorresOperatorPoly hn hp).ne_zero
  have hq0 := (monic_of_dvd_abdonTorresOperatorPoly hn
    (divByMonic_abdonTorresOperatorPoly_dvd hn hp)).ne_zero
  rw [natDegree_mul hp0 hq0, natDegree_abdonTorresOperatorPoly hn] at hmul
  omega

/-- The $\mathbb{F}_2$-linear kernel subspace $\ker(p(\tau)) \subseteq k$ of $p \in \mathbb{F}_2[X]$
over an $\mathbb{F}_2$-algebra field `k`. -/
noncomputable def frobeniusKernelSubmodule (k : Type*) [Field k] [Algebra (ZMod 2) k]
    (p : (ZMod 2)[X]) : Submodule (ZMod 2) k :=
  LinearMap.ker (frobeniusPolyEnd k p)

@[simp] theorem mem_frobeniusKernelSubmodule {k : Type*} [Field k] [Algebra (ZMod 2) k]
    {p : (ZMod 2)[X]} {c : k} :
    c ∈ frobeniusKernelSubmodule k p ↔ frobeniusPolyAct p c = 0 := by
  rw [frobeniusKernelSubmodule, LinearMap.mem_ker, frobeniusPolyEnd_apply]

/-- $\mathbb{F}_2[X]$-invariance of `frobeniusKernelSubmodule k p`. -/
theorem frobeniusPolyEnd_mem_frobeniusKernelSubmodule {k : Type*} [Field k] [Algebra (ZMod 2) k]
    (p q : (ZMod 2)[X]) {c : k} (hc : c ∈ frobeniusKernelSubmodule k p) :
    frobeniusPolyEnd k q c ∈ frobeniusKernelSubmodule k p := by
  rw [frobeniusKernelSubmodule, LinearMap.mem_ker] at hc ⊢
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hc, map_zero]

/-- The additive subgroup $\ker(p(\tau)) = \{c \in k : c^{p(T)} = 0\}$ of a characteristic-$2$
field `k`. -/
noncomputable def frobeniusKernelAddSubgroup (k : Type*) [Field k] [CharP k 2]
    (p : (ZMod 2)[X]) : AddSubgroup k where
  carrier := {c : k | frobeniusPolyAct p c = 0}
  zero_mem' := frobeniusPolyAct_zero_right p
  add_mem' ha hb := by dsimp at ha hb ⊢; rw [frobeniusPolyAct_add_right, ha, hb, add_zero]
  neg_mem' ha := by dsimp at ha ⊢; rwa [CharTwo.neg_eq]

@[simp] theorem mem_frobeniusKernelAddSubgroup {k : Type*} [Field k] [CharP k 2]
    {p : (ZMod 2)[X]} {c : k} :
    c ∈ frobeniusKernelAddSubgroup k p ↔ frobeniusPolyAct p c = 0 := by rfl

/-- $\mathbb{F}_2[X]$-invariance of `frobeniusKernelAddSubgroup k p`. -/
theorem frobeniusPolyAct_mem_frobeniusKernelAddSubgroup {k : Type*} [Field k] [CharP k 2]
    {p : (ZMod 2)[X]} (q : (ZMod 2)[X]) {c : k}
    (hc : c ∈ frobeniusKernelAddSubgroup k p) :
    frobeniusPolyAct q c ∈ frobeniusKernelAddSubgroup k p := by
  rw [mem_frobeniusKernelAddSubgroup] at hc ⊢
  rw [← frobeniusPolyAct_mul, mul_comm, frobeniusPolyAct_mul, hc, frobeniusPolyAct_zero_right]

/-- The finite set $\ker(p(\tau)) = \{c \in k : c^{p(T)} = 0\}$ over a finite field `k`. -/
noncomputable def frobeniusKernelFinset (k : Type*) [Field k] [Finite k]
    (p : (ZMod 2)[X]) : Finset k :=
  (Set.toFinite {c : k | frobeniusPolyAct p c = 0}).toFinset

@[simp] theorem mem_frobeniusKernelFinset {k : Type*} [Field k] [Finite k]
    {p : (ZMod 2)[X]} {c : k} :
    c ∈ frobeniusKernelFinset k p ↔ frobeniusPolyAct p c = 0 := by
  simp [frobeniusKernelFinset]

/-- Whenever $p \mid H(T)$, `frobeniusKernelFinset k p` is contained in $\Omega$. -/
theorem frobeniusKernelFinset_subset_abdonTorresZeroSet {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    frobeniusKernelFinset k p ⊆ abdonTorresZeroSet k n := by
  obtain ⟨q, hq⟩ := hp; intro c hc
  rw [mem_abdonTorresZeroSet, ← frobeniusPolyAct_abdonTorresOperatorPoly, hq, mul_comm,
    frobeniusPolyAct_mul, mem_frobeniusKernelFinset.mp hc, frobeniusPolyAct_zero_right]

/-- Over $\mathbb{F}_{(2^n)^2}$ ($1 \le n$), for every $p \mid H(T)$ the kernel
`frobeniusKernelFinset k p` has cardinality $2^{\deg p}$. -/
theorem card_frobeniusKernelFinset {k : Type*} [Field k] [Finite k] [CharP k 2] {n : ℕ}
    (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    (frobeniusKernelFinset k p).card = 2 ^ p.natDegree := by
  classical
  have hp_monic := monic_of_dvd_abdonTorresOperatorPoly hn hp
  have hqp_monic : (Polynomial.qLinearizedMap (ZMod 2) 2 p).Monic :=
    (Polynomial.monic_qLinearizedMap_iff (by decide)).mpr hp_monic
  set L : k[X] := (Polynomial.qLinearizedMap (ZMod 2) 2 p).map (ZMod.castHom dvd_rfl k)
  have hL_monic : L.Monic := hqp_monic.map _
  have hL_deg : L.natDegree = 2 ^ p.natDegree := by
    dsimp only [L]
    rw [hqp_monic.natDegree_map, Polynomial.natDegree_qLinearizedMap (by decide) hp_monic.ne_zero]
  have hdvd_zmod : Polynomial.qLinearizedMap (ZMod 2) 2 p ∣ abdonTorresPoly (ZMod 2) n := by
    have hd := Polynomial.qLinearizedMap_dvd_iff (F := ZMod 2) p (abdonTorresOperatorPoly n)
    rw [Nat.card_zmod 2, qLinearizedMap_abdonTorresOperatorPoly] at hd
    exact hd.mpr hp
  obtain ⟨M, hM⟩ := Polynomial.map_dvd (ZMod.castHom dvd_rfl k) hdvd_zmod
  rw [map_abdonTorresPoly] at hM
  have hM0 : M ≠ 0 := right_ne_zero_of_mul (hM ▸ (monic_abdonTorresPoly hn).ne_zero)
  have hdeg_sum : 2 ^ (n - 1) = L.natDegree + M.natDegree := by
    rw [← natDegree_abdonTorresPoly (R := k) hn, hM, natDegree_mul hL_monic.ne_zero hM0]
  have hL_eval (c : k) : L.eval c = frobeniusPolyAct p c := by
    rw [← eval₂_id, eval₂_map_qLinearizedMap_eq_frobeniusPolyAct]
  have hsub : abdonTorresZeroSet k n ⊆ frobeniusKernelFinset k p ∪ M.roots.toFinset := fun c hc ↦ by
    have hmul0 : L.eval c * M.eval c = 0 := by
      rw [← eval_mul, ← hM]; exact mem_abdonTorresZeroSet.mp hc
    rw [Finset.mem_union]
    exact (mul_eq_zero.mp hmul0).imp (fun hLc ↦ mem_frobeniusKernelFinset.mpr (hL_eval c ▸ hLc))
      fun hMc ↦ Multiset.mem_toFinset.mpr ((mem_roots hM0).mpr hMc)
  have hKp_le : (frobeniusKernelFinset k p).card ≤ L.natDegree :=
    card_le_degree_of_subset_roots fun c hc ↦ (mem_roots hL_monic.ne_zero).mpr
      (IsRoot.def.mpr ((hL_eval c).trans (mem_frobeniusKernelFinset.mp hc)))
  have hM_le : M.roots.toFinset.card ≤ M.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' M)
  have htot : 2 ^ (n - 1) ≤ (frobeniusKernelFinset k p).card + M.roots.toFinset.card := by
    rw [← card_abdonTorresZeroSet hn hk]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Complete linear factorization $\mathcal{L}_2(p) = \prod_{c \in \ker p(\tau)} (X - c)$ over
$\mathbb{F}_{(2^n)^2}$ for any divisor $p \mid H(T)$. -/
theorem map_qLinearizedMap_eq_prod_frobeniusKernelFinset {k : Type*} [Field k] [Finite k]
    [CharP k 2] {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    (Polynomial.qLinearizedMap (ZMod 2) 2 p).map (ZMod.castHom dvd_rfl k) =
      ∏ c ∈ frobeniusKernelFinset k p, (X - C c) := by
  have hp_monic := monic_of_dvd_abdonTorresOperatorPoly hn hp
  have hqp_monic : (Polynomial.qLinearizedMap (ZMod 2) 2 p).Monic :=
    (Polynomial.monic_qLinearizedMap_iff (by decide)).mpr hp_monic
  have hdvd : (∏ c ∈ frobeniusKernelFinset k p, (X - C c)) ∣
      (Polynomial.qLinearizedMap (ZMod 2) 2 p).map (ZMod.castHom dvd_rfl k) :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hbc ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ hxy ↦ hxy) hbc)
      fun c hc ↦ dvd_iff_isRoot.mpr <| by
        rw [IsRoot.def, ← eval₂_id, eval₂_map_qLinearizedMap_eq_frobeniusPolyAct]
        exact mem_frobeniusKernelFinset.mp hc
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c) (hqp_monic.map _) hdvd ?_
  rw [hqp_monic.natDegree_map, Polynomial.natDegree_qLinearizedMap (by decide) hp_monic.ne_zero,
    natDegree_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c]
  simp [card_frobeniusKernelFinset hn hk hp]

/-- Over $\mathbb{F}_{(2^n)^2}$, the additive polynomial of `frobeniusKernelAddSubgroup k p`
($p \mid H(T)$) coincides with the mapped $2$-linearized polynomial $\mathcal{L}_2(p)$. -/
theorem additivePolynomial_frobeniusKernelAddSubgroup {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) [Fintype (frobeniusKernelAddSubgroup k p)] :
    (frobeniusKernelAddSubgroup k p).additivePolynomial =
      (Polynomial.qLinearizedMap (ZMod 2) 2 p).map (ZMod.castHom dvd_rfl k) := by
  rw [AddSubgroup.additivePolynomial_eq_prod,
    map_qLinearizedMap_eq_prod_frobeniusKernelFinset hn hk hp]
  refine Finset.prod_bij (fun c _ ↦ (c : k)) (fun c _ ↦ mem_frobeniusKernelFinset.mpr c.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, mem_frobeniusKernelFinset.mp hc⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

/-! ### 2. Product Subgroups $G = C_m N_p$ and Defining Equations of Fixed Subfields -/

/-- Whenever $p \mid H(T)$ and $c^{p(T)} = 0$ in characteristic $2$, $h(c) = 0$. -/
theorem eval_abdonTorresPoly_eq_zero_of_frobeniusPolyAct_eq_zero {R : Type*} [CommRing R]
    [CharP R 2] {n : ℕ} {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) {c : R}
    (hc : frobeniusPolyAct p c = 0) : (abdonTorresPoly R n).eval c = 0 := by
  obtain ⟨q, hq⟩ := hp
  rw [← frobeniusPolyAct_abdonTorresOperatorPoly, hq, mul_comm, frobeniusPolyAct_mul, hc,
    frobeniusPolyAct_zero_right]

/-- Whenever $m \mid (2^n + 1)$ and $a^m = 1$, we have $a^{2^n + 1} = 1$. -/
theorem pow_succ_eq_one_of_dvd {k : Type*} [Monoid k] {n m : ℕ} (hm : m ∣ 2 ^ n + 1)
    {a : k} (ha : a ^ m = 1) : a ^ (2 ^ n + 1) = 1 := by
  obtain ⟨r, hr⟩ := hm; rw [hr, pow_mul, ha, one_pow]

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

section SubfieldEquations

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

private theorem autOfTriple_scaling_pow_apply_x {a : k} (ha : a ^ (2 ^ n + 1) = 1) :
    ∀ r : ℕ, ((h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n)) ^ r) x =
      algebraMap k F (a ^ r) * x
  | 0 => by simp
  | r + 1 => by
      rw [pow_succ', AlgEquiv.mul_apply, autOfTriple_scaling_pow_apply_x ha r, map_mul,
        AlgEquiv.commutes, h.autOfTriple_apply_x, map_zero, add_zero, pow_succ', map_mul]; ring

private theorem autOfTriple_scaling_pow_apply_y {a : k} (ha : a ^ (2 ^ n + 1) = 1) :
    ∀ r : ℕ, ((h.autOfTriple hk ha (eval_abdonTorresPoly_zero_eq_zero_pow k n)) ^ r) y = y
  | 0 => by simp
  | r + 1 => by
      rw [pow_succ', AlgEquiv.mul_apply, autOfTriple_scaling_pow_apply_y ha r,
        h.autOfTriple_apply_y]; simp [zero_pow (Nat.two_pow_pos n).ne']

/-- The cyclic scaling subgroup $C_m = \{[a, 0, 0] : a^m = 1\} \le C$ of order $m$ for a divisor
$m \mid (2^n + 1)$. -/
noncomputable def cyclicSubgroupOfOrder {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (a : k) (ha : a ^ m = 1),
    σ = h.autOfTriple hk (pow_succ_eq_one_of_dvd hm_dvd ha)
      (eval_abdonTorresPoly_zero_eq_zero_pow k n)}
  mul_mem' := by
    rintro _ _ ⟨a₂, ha₂, rfl⟩ ⟨a₁, ha₁, rfl⟩
    refine ⟨a₁ * a₂, by rw [mul_pow, ha₁, ha₂, one_mul], ?_⟩
    rw [h.autOfTriple_mul, h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']
  one_mem' := ⟨1, one_pow m, (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, by rw [inv_pow, ha, inv_one], ?_⟩
    rw [h.autOfTriple_inv, h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']

theorem mem_cyclicSubgroupOfOrder_iff_apply {m : ℕ} {hm_dvd : m ∣ 2 ^ n + 1} {σ : F ≃ₐ[k] F} :
    σ ∈ h.cyclicSubgroupOfOrder hk hm_dvd ↔
      ∃ a : k, a ^ m = 1 ∧ σ x = algebraMap k F a * x ∧ σ y = y := by
  refine ⟨fun ⟨a, ha, hσ⟩ ↦ ?_, fun ⟨a, ha, hσx, hσy⟩ ↦
    ⟨a, ha, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩⟩
  · subst hσ; exact ⟨a, ha, by simp, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
  · intro u hu; rcases Set.mem_insert_iff.mp hu with hux | hu
    · rw [hux]; simp [hσx]
    · rw [Set.mem_singleton_iff.mp hu]; simp [hσy, zero_pow (Nat.two_pow_pos n).ne']

theorem cyclicSubgroupOfOrder_le_cyclicAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    h.cyclicSubgroupOfOrder hk hm_dvd ≤ h.cyclicAutSubgroup hk := by
  rintro _ ⟨a, ha, rfl⟩
  exact (h.mem_cyclicAutSubgroup_iff hk).mpr ⟨a, pow_succ_eq_one_of_dvd hm_dvd ha, rfl⟩

/-- `cyclicSubgroupOfOrder` consists of those elements of `cyclicAutSubgroup` of order dividing
`m`. -/
theorem mem_cyclicSubgroupOfOrder_iff_pow_eq_one {m : ℕ} {hm_dvd : m ∣ 2 ^ n + 1}
    {σ : F ≃ₐ[k] F} :
    σ ∈ h.cyclicSubgroupOfOrder hk hm_dvd ↔ σ ∈ h.cyclicAutSubgroup hk ∧ σ ^ m = 1 := by
  refine ⟨fun hσ ↦ ⟨h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd hσ, ?_⟩,
    fun ⟨hσC, hpow⟩ ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hσ
    refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top fun u hu ↦ ?_
    rcases Set.mem_insert_iff.mp hu with hux | hu
    · rw [hux, autOfTriple_scaling_pow_apply_x h hk _ m, ha, map_one, one_mul, AlgEquiv.one_apply]
    · rw [Set.mem_singleton_iff.mp hu, autOfTriple_scaling_pow_apply_y h hk _ m,
        AlgEquiv.one_apply]
  · obtain ⟨a, ha, rfl⟩ := (h.mem_cyclicAutSubgroup_iff hk).mp hσC
    have hx := congrArg (· x) hpow
    rw [autOfTriple_scaling_pow_apply_x h hk ha m, AlgEquiv.one_apply] at hx
    exact ⟨a, (algebraMap k F).injective <|
      mul_right_cancel₀ h.transcendental_x.ne_zero (by rwa [map_one, one_mul]), rfl⟩

/-- The subgroup $C_m$ is cyclic. -/
theorem isCyclic_cyclicSubgroupOfOrder {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    IsCyclic (h.cyclicSubgroupOfOrder hk hm_dvd) := by
  have := h.isCyclic_cyclicAutSubgroup hk
  exact Subgroup.isCyclic_of_le (h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd)

/-- The subgroup $C_m$ has cardinality $m$. -/
theorem natCard_cyclicSubgroupOfOrder {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    Nat.card (h.cyclicSubgroupOfOrder hk hm_dvd) = m := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  set C := h.cyclicAutSubgroup hk
  have hC_card := h.natCard_cyclicAutSubgroup hk
  have := h.isCyclic_cyclicAutSubgroup hk
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hC_card]; positivity)
  let _ : Fintype C := Fintype.ofFinite C
  have hle : Nat.card (h.cyclicSubgroupOfOrder hk hm_dvd) ≤ m := by
    let emb : h.cyclicSubgroupOfOrder hk hm_dvd → {g : C // g ^ m = 1} := fun u ↦
      ⟨⟨u.1, h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd u.2⟩,
        Subtype.ext ((h.mem_cyclicSubgroupOfOrder_iff_pow_eq_one hk).mp u.2).2⟩
    calc Nat.card (h.cyclicSubgroupOfOrder hk hm_dvd)
        ≤ Nat.card {g : C // g ^ m = 1} := Nat.card_le_card_of_injective emb fun _ _ heq ↦
          Subtype.ext (congrArg (fun z : {g : C // g ^ m = 1} ↦ (z.1 : F ≃ₐ[k] F)) heq)
      _ = (Finset.univ.filter fun g : C ↦ g ^ m = 1).card := by
          rw [Nat.card_eq_fintype_card,
            Fintype.card_of_subtype (Finset.univ.filter fun g : C ↦ g ^ m = 1) (by simp)]
      _ ≤ m := IsCyclic.card_pow_eq_one_le hm_pos
  have hge : m ≤ Nat.card (h.cyclicSubgroupOfOrder hk hm_dvd) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
    rw [hC_card] at hg
    set r := (2 ^ n + 1) / m
    have hrm : r * m = 2 ^ n + 1 := Nat.div_mul_cancel hm_dvd
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
      rw [hr0, zero_mul] at hrm; exact (by positivity : 0 < 2 ^ n + 1).ne hrm
    have hg_pow : (g ^ r) ^ m = 1 := by rw [← pow_mul, hrm, ← hg, pow_orderOf_eq_one]
    set u₀ : h.cyclicSubgroupOfOrder hk hm_dvd := ⟨(g ^ r : C),
      (h.mem_cyclicSubgroupOfOrder_iff_pow_eq_one hk).mpr
        ⟨(g ^ r).2, by rw [← Subgroup.coe_pow, hg_pow, Subgroup.coe_one]⟩⟩
    have hord : orderOf u₀ = m := by
      have h1 : orderOf u₀ = orderOf (g ^ r) := by
        rw [← Subgroup.orderOf_coe u₀, ← Subgroup.orderOf_coe (g ^ r)]
      rw [h1, orderOf_pow, hg, ← hrm, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ hr_pos]
    have : Finite (h.cyclicSubgroupOfOrder hk hm_dvd) :=
      Finite.of_injective _ (Subgroup.inclusion_injective
        (h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd))
    exact hord.symm.le.trans (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard u₀))
  omega

/-- Uniqueness of $C_m$: a subgroup of `cyclicAutSubgroup` has cardinality $m$ if and only if it
equals `cyclicSubgroupOfOrder hk hm_dvd`. -/
theorem eq_cyclicSubgroupOfOrder_iff {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    (H : Subgroup (F ≃ₐ[k] F)) :
    (H ≤ h.cyclicAutSubgroup hk ∧ Nat.card H = m) ↔ H = h.cyclicSubgroupOfOrder hk hm_dvd := by
  refine ⟨fun ⟨hHC, hHcard⟩ ↦ ?_, fun hH ↦
    hH ▸ ⟨h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd,
      h.natCard_cyclicSubgroupOfOrder hk hm_dvd⟩⟩
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  have hle : H ≤ h.cyclicSubgroupOfOrder hk hm_dvd := fun σ hσ ↦ by
    rw [h.mem_cyclicSubgroupOfOrder_iff_pow_eq_one hk]
    refine ⟨hHC hσ, ?_⟩
    have hpow : (⟨σ, hσ⟩ : H) ^ m = 1 := by
      rw [← hHcard, ← Fintype.card_eq_nat_card]; exact pow_card_eq_one
    simpa using congrArg Subtype.val hpow
  have hCm_card := h.natCard_cyclicSubgroupOfOrder hk hm_dvd
  have : Finite (h.cyclicSubgroupOfOrder hk hm_dvd) := Nat.finite_of_card_ne_zero (by omega)
  exact Subgroup.eq_of_le_of_card_ge hle (by omega)

/-- There is a unique subgroup of `cyclicAutSubgroup` of order $m$ when $m \mid (2^n + 1)$. -/
theorem existsUnique_le_cyclicAutSubgroup_natCard_eq {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    ∃! H : Subgroup (F ≃ₐ[k] F), H ≤ h.cyclicAutSubgroup hk ∧ Nat.card H = m :=
  ⟨h.cyclicSubgroupOfOrder hk hm_dvd,
    ⟨h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd,
      h.natCard_cyclicSubgroupOfOrder hk hm_dvd⟩,
    fun H hH ↦ (h.eq_cyclicSubgroupOfOrder_iff hk hm_dvd H).mp hH⟩

@[simp] theorem cyclicSubgroupOfOrder_one :
    h.cyclicSubgroupOfOrder hk (one_dvd (2 ^ n + 1)) = ⊥ := by
  ext σ
  rw [h.mem_cyclicSubgroupOfOrder_iff_pow_eq_one hk, Subgroup.mem_bot, pow_one]
  exact ⟨And.right, fun h1 ↦ ⟨h1 ▸ one_mem _, h1⟩⟩

@[simp] theorem cyclicSubgroupOfOrder_self :
    h.cyclicSubgroupOfOrder hk (dvd_rfl : 2 ^ n + 1 ∣ 2 ^ n + 1) = h.cyclicAutSubgroup hk := by
  ext σ; rw [h.mem_cyclicSubgroupOfOrder_iff_apply hk, h.mem_cyclicAutSubgroup_iff_apply hk]

/-- The vertical Frobenius-kernel subgroup $N_p = \{[1, 0, c] : c^{p(T)} = 0\} \le N_0$ for any
divisor $p \mid H(T)$. -/
noncomputable def verticalKernelSubgroup (p : (ZMod 2)[X]) (hp : p ∣ abdonTorresOperatorPoly n) :
    Subgroup (F ≃ₐ[k] F) where
  carrier := {σ | ∃ (c : k) (hc : frobeniusPolyAct p c = 0),
    σ = h.autOfTriple hk (one_pow _) (b := 0) (c := c) (by
      have := h.char_two
      rw [eval_abdonTorresPoly_eq_zero_of_frobeniusPolyAct_eq_zero hp hc,
        zero_pow (by positivity)])}
  mul_mem' := by
    have := h.char_two
    rintro _ _ ⟨c₂, hc₂, rfl⟩ ⟨c₁, hc₁, rfl⟩
    rw [h.autOfTriple_mul]
    refine ⟨c₁ + c₂, by rw [frobeniusPolyAct_add_right, hc₁, hc₂, add_zero], ?_⟩
    rw [h.autOfTriple_inj]; simp [zero_pow (Nat.two_pow_pos n).ne']
  one_mem' := ⟨0, frobeniusPolyAct_zero_right p, (h.autOfTriple_one hk _ _).symm⟩
  inv_mem' := by
    have := h.char_two
    rintro _ ⟨c, hc, rfl⟩
    rw [h.autOfTriple_inv]
    refine ⟨c ^ (2 ^ n), ?_, by rw [h.autOfTriple_inj]; simp⟩
    have hinv := frobeniusPolyAct_mem_frobeniusKernelAddSubgroup (X ^ n)
      (mem_frobeniusKernelAddSubgroup.mpr hc)
    rwa [mem_frobeniusKernelAddSubgroup, frobeniusPolyAct_X_pow] at hinv

theorem mem_verticalKernelSubgroup_iff_apply {p : (ZMod 2)[X]} {hp : p ∣ abdonTorresOperatorPoly n}
    {σ : F ≃ₐ[k] F} :
    σ ∈ h.verticalKernelSubgroup hk p hp ↔
      ∃ c : k, frobeniusPolyAct p c = 0 ∧ σ x = x ∧ σ y = y + algebraMap k F c := by
  refine ⟨fun ⟨c, hc, hσ⟩ ↦ ?_, fun ⟨c, hc, hσx, hσy⟩ ↦
    ⟨c, hc, IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_⟩⟩
  · subst hσ; exact ⟨c, hc, by simp, by simp [zero_pow (Nat.two_pow_pos n).ne']⟩
  · intro u hu; rcases Set.mem_insert_iff.mp hu with hux | hu
    · rw [hux]; simp [hσx]
    · rw [Set.mem_singleton_iff.mp hu]; simp [hσy, zero_pow (Nat.two_pow_pos n).ne']

theorem verticalKernelSubgroup_le_verticalAutSubgroup (p : (ZMod 2)[X])
    (hp : p ∣ abdonTorresOperatorPoly n) :
    h.verticalKernelSubgroup hk p hp ≤ h.verticalAutSubgroup hk := by
  have := h.char_two; rintro _ ⟨c, hc, rfl⟩
  exact (h.mem_verticalAutSubgroup_iff hk).mpr
    ⟨c, eval_abdonTorresPoly_eq_zero_of_frobeniusPolyAct_eq_zero hp hc, rfl⟩

/-- The vertical kernel subgroup $N_p$ has cardinality $2^{\deg p}$. -/
theorem natCard_verticalKernelSubgroup (p : (ZMod 2)[X]) (hp : p ∣ abdonTorresOperatorPoly n) :
    Nat.card (h.verticalKernelSubgroup hk p hp) = 2 ^ p.natDegree := by
  classical
  have := h.char_two
  let f : frobeniusKernelFinset k p → h.verticalKernelSubgroup hk p hp := fun c ↦
    ⟨h.autOfTriple hk (one_pow _) (b := 0) (c := c.1) (by
      rw [eval_abdonTorresPoly_eq_zero_of_frobeniusPolyAct_eq_zero hp
        (mem_frobeniusKernelFinset.mp c.2), zero_pow (by positivity)]),
      c.1, mem_frobeniusKernelFinset.mp c.2, rfl⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ heq ↦
        Subtype.ext (((h.autOfTriple_inj hk _ _ _ _).mp (congrArg Subtype.val heq)).2.2),
      fun ⟨_, c, hc, rfl⟩ ↦ ⟨⟨c, mem_frobeniusKernelFinset.mpr hc⟩, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_frobeniusKernelFinset h.one_le hk hp]

@[simp] theorem verticalKernelSubgroup_one :
    h.verticalKernelSubgroup hk 1 (one_dvd _) = ⊥ := by
  ext σ; rw [h.mem_verticalKernelSubgroup_iff_apply hk, Subgroup.mem_bot]
  refine ⟨fun ⟨c, hc, hσx, hσy⟩ ↦ ?_, fun h1 ↦ ⟨0, frobeniusPolyAct_zero_right 1, by simp [h1]⟩⟩
  rw [frobeniusPolyAct_one] at hc; subst hc
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top fun u hu ↦ ?_
  rcases Set.mem_insert_iff.mp hu with hux | hu
  · rw [hux]; simp [hσx]
  · rw [Set.mem_singleton_iff.mp hu]; simp [hσy]

/-- The abelian product subgroup $G = C_m N_p \le \mathrm{Aut}(F / k)$ for $m \mid (2^n + 1)$ and
$p \mid H(T)$. -/
noncomputable def productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) : Subgroup (F ≃ₐ[k] F) :=
  h.cyclicSubgroupOfOrder hk hm_dvd ⊔ h.verticalKernelSubgroup hk p hp

/-- Elements of $C_m$ and $N_p$ commute elementwise. -/
theorem mul_comm_of_mem_cyclicSubgroupOfOrder_verticalKernelSubgroup {m : ℕ}
    {hm_dvd : m ∣ 2 ^ n + 1} {p : (ZMod 2)[X]} {hp : p ∣ abdonTorresOperatorPoly n}
    {σ τ : F ≃ₐ[k] F} (hσ : σ ∈ h.cyclicSubgroupOfOrder hk hm_dvd)
    (hτ : τ ∈ h.verticalKernelSubgroup hk p hp) : σ * τ = τ * σ := by
  obtain ⟨a, ha, rfl⟩ := hσ; obtain ⟨c, hc, rfl⟩ := hτ
  rw [h.autOfTriple_mul, h.autOfTriple_mul, h.autOfTriple_inj]
  simp [zero_pow (Nat.two_pow_pos n).ne']

/-- The subgroups $C_m$ and $N_p$ intersect trivially. -/
theorem cyclicSubgroupOfOrder_inf_verticalKernelSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    h.cyclicSubgroupOfOrder hk hm_dvd ⊓ h.verticalKernelSubgroup hk p hp = ⊥ := by
  ext σ; rw [Subgroup.mem_inf, Subgroup.mem_bot]
  refine ⟨fun ⟨⟨a, ha, h₁⟩, ⟨c, hc, h₂⟩⟩ ↦ ?_, fun h1 ↦ h1 ▸ ⟨one_mem _, one_mem _⟩⟩
  obtain ⟨ha1, -, hc0⟩ := (h.autOfTriple_inj hk _ _ _ _).mp (h₁.symm.trans h₂)
  subst ha1; subst hc0; exact h₁.trans (h.autOfTriple_one hk _ _)

/-- Direct-product isomorphism $(C_m \times N_p) \simeq^* G$. -/
noncomputable def productAutSubgroupMulEquiv {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    (h.cyclicSubgroupOfOrder hk hm_dvd × h.verticalKernelSubgroup hk p hp) ≃*
      h.productAutSubgroup hk hm_dvd hp :=
  MulEquiv.ofBijective
    ({ toFun q := ⟨q.1.1 * q.2.1, Subgroup.mul_mem_sup q.1.2 q.2.2⟩
       map_one' := Subtype.ext (mul_one 1)
       map_mul' q₁ q₂ := Subtype.ext <| by
         dsimp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
         calc (q₁.1.1 * q₂.1.1) * (q₁.2.1 * q₂.2.1)
             = q₁.1.1 * (q₂.1.1 * q₁.2.1) * q₂.2.1 := by group
           _ = q₁.1.1 * (q₁.2.1 * q₂.1.1) * q₂.2.1 := by
               rw [h.mul_comm_of_mem_cyclicSubgroupOfOrder_verticalKernelSubgroup hk q₂.1.2 q₁.2.2]
           _ = (q₁.1.1 * q₁.2.1) * (q₂.1.1 * q₂.2.1) := by group } :
      (h.cyclicSubgroupOfOrder hk hm_dvd × h.verticalKernelSubgroup hk p hp) →*
        h.productAutSubgroup hk hm_dvd hp)
    ⟨fun q₁ q₂ heq ↦ by
      have hmul : q₁.1.1 * q₁.2.1 = q₂.1.1 * q₂.2.1 := congrArg Subtype.val heq
      have hmem : q₂.1.1⁻¹ * q₁.1.1 ∈
          (h.cyclicSubgroupOfOrder hk hm_dvd ⊓ h.verticalKernelSubgroup hk p hp :
            Subgroup (F ≃ₐ[k] F)) := by
        rw [Subgroup.mem_inf]
        refine ⟨mul_mem (inv_mem q₂.1.2) q₁.1.2, ?_⟩
        have heq' : q₂.1.1⁻¹ * q₁.1.1 = q₂.2.1 * q₁.2.1⁻¹ := by
          calc q₂.1.1⁻¹ * q₁.1.1 = q₂.1.1⁻¹ * (q₁.1.1 * q₁.2.1) * q₁.2.1⁻¹ := by group
            _ = q₂.2.1 * q₁.2.1⁻¹ := by rw [hmul]; group
        rw [heq']; exact mul_mem q₂.2.2 (inv_mem q₁.2.2)
      rw [h.cyclicSubgroupOfOrder_inf_verticalKernelSubgroup hk hm_dvd hp, Subgroup.mem_bot,
        inv_mul_eq_one] at hmem
      exact Prod.ext (Subtype.ext hmem.symm) (Subtype.ext (mul_left_cancel (hmem ▸ hmul))),
     fun ⟨g, hg⟩ ↦ by
      let S : Subgroup (F ≃ₐ[k] F) :=
        { carrier := {σ | ∃ (u : h.cyclicSubgroupOfOrder hk hm_dvd)
            (v : h.verticalKernelSubgroup hk p hp), σ = u.1 * v.1}
          one_mem' := ⟨1, 1, (mul_one 1).symm⟩
          mul_mem' := by
            rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
            refine ⟨u₁ * u₂, v₁ * v₂, ?_⟩
            dsimp only [Subgroup.coe_mul]
            calc (u₁.1 * v₁.1) * (u₂.1 * v₂.1) = u₁.1 * (v₁.1 * u₂.1) * v₂.1 := by group
              _ = u₁.1 * (u₂.1 * v₁.1) * v₂.1 := by
                  rw [(h.mul_comm_of_mem_cyclicSubgroupOfOrder_verticalKernelSubgroup hk
                    u₂.2 v₁.2).symm]
              _ = (u₁.1 * u₂.1) * (v₁.1 * v₂.1) := by group
          inv_mem' := by
            rintro _ ⟨u, v, rfl⟩
            refine ⟨u⁻¹, v⁻¹, (mul_inv_rev u.1 v.1).trans
              (h.mul_comm_of_mem_cyclicSubgroupOfOrder_verticalKernelSubgroup hk
                (inv_mem u.2) (inv_mem v.2)).symm⟩ }
      have hle : h.productAutSubgroup hk hm_dvd hp ≤ S := sup_le
        (fun u hu ↦ ⟨⟨u, hu⟩, 1, (mul_one u).symm⟩)
        (fun v hv ↦ ⟨1, ⟨v, hv⟩, (one_mul v).symm⟩)
      obtain ⟨u, v, rfl⟩ := hle hg
      exact ⟨(u, v), rfl⟩⟩

/-- Explicit action characterization of $G = C_m N_p$. -/
theorem mem_productAutSubgroup_iff_apply {m : ℕ} {hm_dvd : m ∣ 2 ^ n + 1} {p : (ZMod 2)[X]}
    {hp : p ∣ abdonTorresOperatorPoly n} {σ : F ≃ₐ[k] F} :
    σ ∈ h.productAutSubgroup hk hm_dvd hp ↔
      ∃ a c : k, a ^ m = 1 ∧ frobeniusPolyAct p c = 0 ∧
        σ x = algebraMap k F a * x ∧ σ y = y + algebraMap k F c := by
  constructor
  · intro hσ
    obtain ⟨⟨u, v⟩, huv⟩ := (h.productAutSubgroupMulEquiv hk hm_dvd hp).surjective ⟨σ, hσ⟩
    have hmul : u.1 * v.1 = σ := congrArg Subtype.val huv
    obtain ⟨a, ha, hux, huy⟩ := (h.mem_cyclicSubgroupOfOrder_iff_apply hk).mp u.2
    obtain ⟨c, hc, hvx, hvy⟩ := (h.mem_verticalKernelSubgroup_iff_apply hk).mp v.2
    subst hmul
    exact ⟨a, c, ha, hc, by rw [AlgEquiv.mul_apply, hvx, hux],
      by rw [AlgEquiv.mul_apply, hvy, map_add, huy, AlgEquiv.commutes]⟩
  · rintro ⟨a, c, ha, hc, hσx, hσy⟩
    set σ₁ := h.autOfTriple hk (pow_succ_eq_one_of_dvd hm_dvd ha)
      (eval_abdonTorresPoly_zero_eq_zero_pow k n)
    set σ₂ := h.autOfTriple hk (one_pow _) (b := 0) (c := c) (by
      have := h.char_two
      rw [eval_abdonTorresPoly_eq_zero_of_frobeniusPolyAct_eq_zero hp hc,
        zero_pow (by positivity)])
    have heq : σ = σ₁ * σ₂ :=
      IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top fun u hu ↦ by
        rcases Set.mem_insert_iff.mp hu with hux | hu
        · rw [hux]; simp [σ₁, σ₂, hσx]
        · rw [Set.mem_singleton_iff.mp hu]; simp [σ₁, σ₂, hσy, zero_pow (Nat.two_pow_pos n).ne']
    rw [heq]; exact Subgroup.mul_mem_sup ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩

/-- The product subgroup $G = C_m N_p$ is commutative. -/
theorem isMulCommutative_productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    IsMulCommutative (h.productAutSubgroup hk hm_dvd hp) := by
  refine ⟨⟨fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ Subtype.ext ?_⟩⟩
  obtain ⟨a₁, c₁, -, -, hσx, hσy⟩ := (h.mem_productAutSubgroup_iff_apply hk).mp hσ
  obtain ⟨a₂, c₂, -, -, hτx, hτy⟩ := (h.mem_productAutSubgroup_iff_apply hk).mp hτ
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top fun u hu ↦ ?_
  rcases Set.mem_insert_iff.mp hu with hux | hu
  · rw [hux]; simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, hσx, hτx, map_mul,
      AlgEquiv.commutes]; ring
  · rw [Set.mem_singleton_iff.mp hu]; simp only [Subgroup.coe_mul, AlgEquiv.mul_apply, hσy, hτy,
      map_add, AlgEquiv.commutes]; ring

/-- The product subgroup $G = C_m N_p$ has cardinality $m \cdot 2^{\deg p}$. -/
theorem natCard_productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    Nat.card (h.productAutSubgroup hk hm_dvd hp) = m * 2 ^ p.natDegree := by
  rw [← Nat.card_congr (h.productAutSubgroupMulEquiv hk hm_dvd hp).toEquiv, Nat.card_prod,
    h.natCard_cyclicSubgroupOfOrder hk hm_dvd, h.natCard_verticalKernelSubgroup hk p hp]

theorem productAutSubgroup_le_explicitAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    h.productAutSubgroup hk hm_dvd hp ≤ h.explicitAutSubgroup hk :=
  sup_le
    ((h.cyclicSubgroupOfOrder_le_cyclicAutSubgroup hk hm_dvd).trans
      (h.cyclicAutSubgroup_le_explicitAutSubgroup hk))
    ((h.verticalKernelSubgroup_le_verticalAutSubgroup hk p hp).trans
      ((h.verticalAutSubgroup_le_translationAutSubgroup hk).trans
        (h.translationAutSubgroup_le_explicitAutSubgroup hk)))

omit [Finite k] hk in
/-- Defining algebraic relation $(x^m)^{(2^n + 1) / m} = (y^{p(T)})^{H(T) / p(T)}$ for the
invariant coordinates $w = x^m$ and $z = y^{p(T)}$. -/
theorem pow_div_eq_frobeniusPolyAct_divByMonic {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    (x ^ m) ^ ((2 ^ n + 1) / m) =
      frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) (frobeniusPolyAct p y) := by
  have := h.charP_top
  rw [← pow_mul, Nat.mul_div_cancel' hm_dvd, ← frobeniusPolyAct_mul, mul_comm,
    mul_divByMonic_abdonTorresOperatorPoly h.one_le hp, frobeniusPolyAct_abdonTorresOperatorPoly,
    h.eval_equation]

/-- **Explicit fixed subfield of $G = C_m N_p$**: for $m \mid (2^n + 1)$ and $p \mid H(T)$, the
fixed subfield of $G = C_m N_p$ is $k(x^m, y^{p(T)})$. -/
theorem fixedField_productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    IntermediateField.fixedField (h.productAutSubgroup hk hm_dvd hp) =
      k⟮x ^ m, frobeniusPolyAct p y⟯ := by
  have := h.char_two; have := h.charP_top
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  set G := h.productAutSubgroup hk hm_dvd hp
  set w : F := x ^ m
  set z : F := frobeniusPolyAct p y
  set K₀ : IntermediateField k F := k⟮w, z⟯
  have hK₀_le : K₀ ≤ IntermediateField.fixedField G := by
    rw [IntermediateField.adjoin_le_iff]; intro u hu
    rcases Set.mem_insert_iff.mp hu with huw | hu
    · rw [huw]; intro ⟨σ, hσ⟩
      obtain ⟨a, _, ha, -, hσx, -⟩ := (h.mem_productAutSubgroup_iff_apply hk).mp hσ
      change σ (x ^ m) = x ^ m; rw [map_pow, hσx, mul_pow, ← map_pow, ha, map_one, one_mul]
    · rw [Set.mem_singleton_iff.mp hu]; intro ⟨σ, hσ⟩
      obtain ⟨_, c, -, hc, -, hσy⟩ := (h.mem_productAutSubgroup_iff_apply hk).mp hσ
      change σ (frobeniusPolyAct p y) = frobeniusPolyAct p y
      rw [map_frobeniusPolyAct σ, hσy, frobeniusPolyAct_add_right,
        ← map_frobeniusPolyAct (algebraMap k F), hc, map_zero, add_zero]
  have hwK₀ : w ∈ K₀ := IntermediateField.subset_adjoin k _ (by simp)
  have hzK₀ : z ∈ K₀ := IntermediateField.subset_adjoin k _ (by simp)
  have hp_monic := monic_of_dvd_abdonTorresOperatorPoly h.one_le hp
  have hqp_monic : (Polynomial.qLinearizedMap (ZMod 2) 2 p).Monic :=
    (Polynomial.monic_qLinearizedMap_iff (by decide)).mpr hp_monic
  set Lp : K₀[X] := (Polynomial.qLinearizedMap (ZMod 2) 2 p).map (ZMod.castHom dvd_rfl K₀)
  have hLp_deg : Lp.degree = (2 ^ p.natDegree : ℕ) := by
    rw [degree_eq_natDegree (hqp_monic.map _).ne_zero, hqp_monic.natDegree_map,
      Polynomial.natDegree_qLinearizedMap (by decide) hp_monic.ne_zero]
  have hQy_monic : (Lp - C (⟨z, hzK₀⟩ : K₀)).Monic :=
    (hqp_monic.map _).sub_of_left (degree_C_le.trans_lt (by
      rw [hLp_deg]; exact_mod_cast Nat.two_pow_pos p.natDegree))
  have hQy_deg : (Lp - C (⟨z, hzK₀⟩ : K₀)).natDegree = 2 ^ p.natDegree := by
    rw [natDegree_sub_C, hqp_monic.natDegree_map,
      Polynomial.natDegree_qLinearizedMap (by decide) hp_monic.ne_zero]
  have hy_aeval : aeval y (Lp - C (⟨z, hzK₀⟩ : K₀)) = 0 := by
    rw [map_sub, aeval_C, aeval_def, eval₂_map_qLinearizedMap_eq_frobeniusPolyAct]
    exact sub_self z
  have hy_int : IsIntegral K₀ y := ⟨_, hQy_monic, by rw [← aeval_def]; exact hy_aeval⟩
  set E' : IntermediateField K₀ F := K₀⟮y⟯
  have : FiniteDimensional K₀ E' := IntermediateField.adjoin.finiteDimensional hy_int
  have hK₀E'_le : Module.finrank K₀ E' ≤ 2 ^ p.natDegree := by
    rw [IntermediateField.adjoin.finrank hy_int, ← hQy_deg]
    exact natDegree_le_of_dvd (minpoly.dvd K₀ y hy_aeval) hQy_monic.ne_zero
  have hwE' : w ∈ E' := IntermediateField.algebraMap_mem E' ⟨w, hwK₀⟩
  have hE'x_top : E'⟮x⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| eq_top_iff.mpr <| by
    rw [← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]; intro u hu
    rcases Set.mem_insert_iff.mp hu with hux | hu
    · rw [hux]; exact IntermediateField.mem_adjoin_simple_self E' x
    · rw [Set.mem_singleton_iff.mp hu]
      exact IntermediateField.algebraMap_mem E'⟮x⟯ ⟨y, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hPx_monic : (X ^ m - C (⟨w, hwE'⟩ : E') : E'[X]).Monic := monic_X_pow_sub_C _ hm_pos.ne'
  have hx_aeval : aeval x (X ^ m - C (⟨w, hwE'⟩ : E') : E'[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self (x ^ m)
  have hx_int : IsIntegral E' x := ⟨_, hPx_monic, by rw [← aeval_def]; exact hx_aeval⟩
  have : FiniteDimensional E' F := by
    have := IntermediateField.adjoin.finiteDimensional hx_int
    rw [hE'x_top] at this; exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hE'F_le : Module.finrank E' F ≤ m := by
    rw [← IntermediateField.finrank_top', ← hE'x_top, IntermediateField.adjoin.finrank hx_int,
      ← natDegree_X_pow_sub_C (n := m) (a := (⟨w, hwE'⟩ : E'))]
    exact natDegree_le_of_dvd (minpoly.dvd E' x hx_aeval) hPx_monic.ne_zero
  have : FiniteDimensional K₀ F := Module.Finite.trans E' F
  have hK₀F_le : Module.finrank K₀ F ≤ m * 2 ^ p.natDegree := by
    rw [← Module.finrank_mul_finrank K₀ E' F, mul_comm]
    exact Nat.mul_le_mul hE'F_le hK₀E'_le
  have hcardG := h.natCard_productAutSubgroup hk hm_dvd hp
  have hgpos : 0 < m * 2 ^ p.natDegree := Nat.mul_pos hm_pos (Nat.two_pow_pos _)
  have : Finite G := Nat.finite_of_card_ne_zero (hcardG.trans_ne hgpos.ne')
  let _ : Fintype G := Fintype.ofFinite G
  have hGF : Module.finrank (IntermediateField.fixedField G) F = m * 2 ^ p.natDegree :=
    (FixedPoints.finrank_eq_card G F).trans (by rw [← Nat.card_eq_fintype_card, hcardG])
  set L' : IntermediateField K₀ F := IntermediateField.extendScalars hK₀_le
  have : FiniteDimensional K₀ L' := FiniteDimensional.left K₀ L' F
  have hmul := Module.finrank_mul_finrank K₀ L' F
  have hL'F : Module.finrank L' F = m * 2 ^ p.natDegree := hGF
  rw [hL'F] at hmul
  have hpos : 0 < Module.finrank K₀ L' := Module.finrank_pos
  exact (IntermediateField.eq_of_le_of_finrank_eq' hK₀_le (by nlinarith)).symm

end SubfieldEquations

end IsAbdonTorresCoordinates

/-! ### 3. Maximality and Genus Formula for $w^{(2^n + 1)/m} = z^{H(T)/p(T)}$ -/

private theorem equation_model_props {k E : Type*} [Field k] [Finite k] [CharP k 2]
    [Field E] [Algebra k E] {n m : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2)
    (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) {w z : E}
    (hw : Transcendental k w) (hgen : k⟮w, z⟯ = ⊤)
    (heq : frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) z = w ^ ((2 ^ n + 1) / m)) :
    IsFunctionField k E ∧ IsIntegrallyClosedIn k E ∧
      genus k E * (2 * m) = (2 ^ n + 1 - m) * (2 ^ (n - 1 - p.natDegree) - 1) := by
  classical
  have hcharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
  set r := abdonTorresOperatorPoly n /ₘ p
  have hr_dvd := divByMonic_abdonTorresOperatorPoly_dvd hn hp
  have hr_deg := natDegree_divByMonic_abdonTorresOperatorPoly hn hp
  set K₀ : IntermediateField k E := k⟮w⟯
  have hK₀_ff : IsFunctionField k K₀ := hw.isFunctionField_adjoin
  have hK₀_ex : IsIntegrallyClosedIn k K₀ := hw.isIntegrallyClosedIn_adjoin
  have hK₀z : K₀⟮z⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  let _ : Fintype (frobeniusKernelAddSubgroup k r) := Fintype.ofFinite _
  set V : AddSubgroup K₀ := (frobeniusKernelAddSubgroup k r).map (algebraMap k K₀).toAddMonoidHom
  let eV : frobeniusKernelAddSubgroup k r ≃ V :=
    Equiv.ofBijective (fun c ↦ ⟨algebraMap k K₀ c.1, c.1, c.2, rfl⟩)
      ⟨fun _ _ hc ↦ Subtype.ext ((algebraMap k K₀).injective (congrArg Subtype.val hc)),
        fun ⟨_, c, hc, hcv⟩ ↦ ⟨⟨c, hc⟩, Subtype.ext hcv⟩⟩
  let _ : Fintype V := Fintype.ofEquiv _ eV
  have hV_card : Fintype.card V = 2 ^ (n - 1 - p.natDegree) := by
    have hcard_r : Fintype.card (frobeniusKernelAddSubgroup k r) =
        (frobeniusKernelFinset k r).card := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun c _ ↦ (c : k)) (fun c _ ↦ mem_frobeniusKernelFinset.mpr c.2)
        (fun _ _ _ _ hc ↦ Subtype.ext hc)
        (fun c hc ↦ ⟨⟨c, mem_frobeniusKernelFinset.mp hc⟩, Finset.mem_univ _, rfl⟩)
    rw [← Fintype.card_congr eV, hcard_r, card_frobeniusKernelFinset hn hk hr_dvd, hr_deg]
  have hV_alg : ∀ c ∈ V, IsAlgebraic k c := by
    rintro _ ⟨c₀, _, rfl⟩; exact isAlgebraic_algebraMap c₀
  have haeval_V_E (t : E) : aeval t V.additivePolynomial = frobeniusPolyAct r t := by
    rw [AddSubgroup.aeval_additivePolynomial, ← eV.prod_comp]
    have hprod : (∏ c : frobeniusKernelAddSubgroup k r, (t - algebraMap K₀ E (eV c))) =
        aeval t (frobeniusKernelAddSubgroup k r).additivePolynomial := by
      rw [AddSubgroup.aeval_additivePolynomial]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hc : (eV c : K₀) = algebraMap k K₀ c.1 := rfl
      rw [hc, ← IsScalarTower.algebraMap_apply k K₀ E]
    rw [hprod, additivePolynomial_frobeniusKernelAddSubgroup hn hk hr_dvd, aeval_def,
      eval₂_map_qLinearizedMap_eq_frobeniusPolyAct]
  have haeval_V_K₀ (t : K₀) : aeval t V.additivePolynomial = frobeniusPolyAct r t := by
    rw [AddSubgroup.aeval_additivePolynomial, ← eV.prod_comp]
    have hprod : (∏ c : frobeniusKernelAddSubgroup k r, (t - algebraMap K₀ K₀ (eV c))) =
        aeval t (frobeniusKernelAddSubgroup k r).additivePolynomial := by
      rw [AddSubgroup.aeval_additivePolynomial]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hc : (eV c : K₀) = algebraMap k K₀ c.1 := rfl
      simp [hc]
    rw [hprod, additivePolynomial_frobeniusKernelAddSubgroup hn hk hr_dvd, aeval_def,
      eval₂_map_qLinearizedMap_eq_frobeniusPolyAct]
  set s := (2 ^ n + 1) / m
  have hsm : s * m = 2 ^ n + 1 := Nat.div_mul_cancel hm_dvd
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by
    rw [hs0, zero_mul] at hsm; exact (by positivity : 0 < 2 ^ n + 1).ne hsm
  have hs_cop : (Fintype.card V).Coprime s := by
    rw [hV_card]
    refine Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ?_))
    by_contra hs_even
    have h2 : 2 ∣ 2 ^ n + 1 := by
      rw [← hsm]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) m
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h2' : 2 ∣ 2 ^ (m' + 1) := ⟨2 ^ m', by ring⟩
    have := (Nat.dvd_add_right h2').mp h2
    omega
  set gw := IntermediateField.AdjoinSimple.gen k w
  set u : K₀ := gw ^ s
  have hz_eq : aeval z V.additivePolynomial = algebraMap K₀ E u := by
    rw [haeval_V_E, heq, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
  set ew : RatFunc k ≃ₐ[k] K₀ := RatFunc.algEquivOfTranscendental w hw
  have hew_gen : ew.symm gw = RatFunc.X := ew.injective <| by
    rw [AlgEquiv.apply_symm_apply]
    exact (Subtype.ext (RatFunc.algEquivOfTranscendental_X w hw)).symm
  set P_inf : Place k K₀ := Place.mapEquiv ew (Place.infty k)
  have hord_map (Q : Place k (RatFunc k)) (f : K₀) :
      (Place.mapEquiv ew Q).ord f = Q.ord (ew.symm f) := by
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Place.ord_equivOfRingEquiv]; rfl
  have hP_deg : P_inf.degree = 1 := by
    dsimp only [P_inf]
    rw [Place.mapEquiv_eq_equivOfRingEquiv, Place.degree_equivOfRingEquiv, Place.degree_infty]
  have hP_ord_gw : P_inf.ord gw = -1 := by
    dsimp only [P_inf]; rw [hord_map, hew_gen, Place.ord_infty, RatFunc.intDegree_X]
  have hu0 : u - aeval (0 : K₀) V.additivePolynomial = gw ^ s := by
    rw [haeval_V_K₀, frobeniusPolyAct_zero_right, sub_zero]
  have hpole : ∀ P ∈ ({P_inf} : Finset (Place k K₀)),
      ∃ v : K₀, P.ord (u - aeval v V.additivePolynomial) = -(s : ℤ) ∧
        0 < s ∧ (Fintype.card V).Coprime s := by
    intro P hP; rw [Finset.mem_singleton.mp hP]
    refine ⟨0, ?_, hs_pos, hs_cop⟩
    rw [hu0, P_inf.ord_pow, hP_ord_gw]; ring
  have hreg : ∀ P ∉ ({P_inf} : Finset (Place k K₀)),
      ∃ v : K₀, u - aeval v V.additivePolynomial ∈ P.integers := by
    intro P hP
    have hPne : P ≠ P_inf := Finset.notMem_singleton.mp hP
    set Q₀ := (Place.mapEquiv ew).symm P
    have hQ₀ : Q₀ ≠ Place.infty k := fun h0 ↦ hPne <| by
      rw [← (Place.mapEquiv ew).apply_symm_apply P]; exact congrArg _ h0
    have hX : 0 ≤ Q₀.ord RatFunc.X := (Place.mem_integers_iff_ord_nonneg _).mp
      (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ₀))
    have hgw_int : gw ∈ P.integers := by
      rw [Place.mem_integers_iff_ord_nonneg, ← (Place.mapEquiv ew).apply_symm_apply P,
        hord_map, hew_gen]
      exact hX
    exact ⟨0, hu0 ▸ pow_mem hgw_int s⟩
  let _ : FiniteDimensional K₀ E := V.finiteDimensional_of_aeval_additivePolynomial_eq hz_eq hK₀z
  have hE_ff : IsFunctionField k E := hK₀_ff.finite_extension
  obtain ⟨v₀, hv₀_ord, _, _⟩ := hpole P_inf (Finset.mem_singleton_self P_inf)
  have hE_ex : IsIntegrallyClosedIn k E :=
    isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole V hK₀_ff hK₀_ex hV_alg hK₀z
      hz_eq P_inf ⟨v₀, by omega, by rwa [hv₀_ord, Int.gcd_neg, Int.gcd_natCast_natCast]⟩
  have hhur := two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles V hK₀_ff hK₀_ex
    hV_alg hK₀z hz_eq {P_inf} (fun _ ↦ s) (Finset.singleton_nonempty P_inf) hpole hreg
  rw [genus_adjoin_simple_eq_zero (x := w), Finset.sum_singleton, hP_deg, hV_card] at hhur
  have hqV_pos : 1 ≤ 2 ^ (n - 1 - p.natDegree) := Nat.two_pow_pos _
  have hm_le : m ≤ 2 ^ n + 1 := Nat.le_of_dvd (by positivity) hm_dvd
  refine ⟨hE_ff, hE_ex, ?_⟩
  zify [hqV_pos, hm_le]
  calc (genus k E : ℤ) * (2 * (m : ℤ))
      = (m : ℤ) * (2 * (genus k E : ℤ)) := by ring
    _ = (m : ℤ) * (((2 ^ (n - 1 - p.natDegree) : ℕ) - 1 : ℤ) * ((s : ℤ) - 1)) := by
        congr 1; push_cast at hhur ⊢; linarith
    _ = (((2 ^ n + 1 : ℕ) : ℤ) - (m : ℤ)) * (((2 ^ (n - 1 - p.natDegree) : ℕ) : ℤ) - 1) := by
        have hsmZ : (s : ℤ) * (m : ℤ) = ((2 ^ n + 1 : ℕ) : ℤ) := by exact_mod_cast hsm
        linear_combination (((2 ^ (n - 1 - p.natDegree) : ℕ) : ℤ) - 1) * hsmZ

/-- **Standalone equation-level function-field structure**: any field $E = k(w, z)$ over
$\mathbb{F}_{(2^n)^2}$ ($1 \le n$) with transcendental $w$ and
$z^{H(T)/p(T)} = w^{(2^n + 1)/m}$ ($m \mid 2^n + 1$, $p \mid H(T)$) is an algebraic function field
with exact constant field $k$. -/
theorem isFunctionField_of_frobeniusPolyAct_divByMonic_eq_pow {k E : Type*} [Field k] [Finite k]
    [CharP k 2] [Field E] [Algebra k E] {n m : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2)
    (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) {w z : E}
    (hw : Transcendental k w) (hgen : k⟮w, z⟯ = ⊤)
    (heq : frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) z = w ^ ((2 ^ n + 1) / m)) :
    IsFunctionField k E ∧ IsIntegrallyClosedIn k E := by
  obtain ⟨hff, hex, -⟩ := equation_model_props hn hk hm_dvd hp hw hgen heq
  exact ⟨hff, hex⟩

/-- **Standalone equation-level genus formula** (under standard Lean axioms): for any function
field $E = k(w, z)$ over $\mathbb{F}_{(2^n)^2}$ ($1 \le n$) with transcendental $w$ satisfying
$z^{H(T)/p(T)} = w^{(2^n + 1)/m}$ ($m \mid 2^n + 1$, $p \mid H(T)$), the genus of $E / k$ equals
$\frac{2^n + 1 - m}{2 m} (2^{n - 1 - \deg p} - 1)$. -/
theorem genus_of_frobeniusPolyAct_divByMonic_eq_pow {k E : Type*} [Field k] [Finite k] [CharP k 2]
    [Field E] [Algebra k E] {n m : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2)
    (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) {w z : E}
    (hw : Transcendental k w) (hgen : k⟮w, z⟯ = ⊤)
    (heq : frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) z = w ^ ((2 ^ n + 1) / m)) :
    genus k E = (2 ^ n + 1 - m) * (2 ^ (n - 1 - p.natDegree) - 1) / (2 * m) := by
  obtain ⟨-, -, hmul⟩ := equation_model_props hn hk hm_dvd hp hw hgen heq
  have hm_pos : 0 < 2 * m := Nat.mul_pos two_pos (Nat.pos_of_dvd_of_pos hm_dvd (by positivity))
  rw [← hmul, Nat.mul_div_left _ hm_pos]

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

/-- For any positive exponent $m$, $x^m$ is transcendental over $k$. -/
theorem transcendental_x_pow {m : ℕ} (hm : 0 < m) : Transcendental k (x ^ m) :=
  fun halg ↦ h.transcendental_x (halg.of_pow hm)

section GenusAndMaximality

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

omit [Finite k] hk in
private theorem subfield_coords {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    ∃ w z : ↥k⟮x ^ m, frobeniusPolyAct p y⟯,
      Transcendental k w ∧ k⟮w, z⟯ = ⊤ ∧
        frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) z = w ^ ((2 ^ n + 1) / m) := by
  set L : IntermediateField k F := k⟮x ^ m, frobeniusPolyAct p y⟯
  set wL : L := ⟨x ^ m, IntermediateField.subset_adjoin k _ (by simp)⟩
  set zL : L := ⟨frobeniusPolyAct p y, IntermediateField.subset_adjoin k _ (by simp)⟩
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by positivity)
  have hwL : Transcendental k wL := fun halg ↦
    h.transcendental_x_pow hm_pos (halg.algHom L.val)
  have hgenL : k⟮wL, zL⟯ = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    have hmap : L ≤ k⟮wL, zL⟯.map L.val := by
      rw [IntermediateField.adjoin_le_iff]; intro v hv
      rcases Set.mem_insert_iff.mp hv with hvw | hv
      · rw [hvw]; exact (IntermediateField.mem_map _).mpr
          ⟨wL, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
      · rw [Set.mem_singleton_iff.mp hv]; exact (IntermediateField.mem_map _).mpr
          ⟨zL, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
    obtain ⟨v, hv, hvu⟩ := (IntermediateField.mem_map _).mp (hmap u.2)
    exact L.val.injective hvu ▸ hv
  have heqL : frobeniusPolyAct (abdonTorresOperatorPoly n /ₘ p) zL = wL ^ ((2 ^ n + 1) / m) :=
    L.val.injective <| by
      rw [map_frobeniusPolyAct L.val.toRingHom, map_pow]
      exact (h.pow_div_eq_frobeniusPolyAct_divByMonic hm_dvd hp).symm
  exact ⟨wL, zL, hwL, hgenL, heqL⟩

/-- The invariant subfield $k(x^m, y^{p(T)})$ is an algebraic function field over $k$. -/
theorem isFunctionField_adjoin_pow_frobeniusPolyAct {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    IsFunctionField k ↥k⟮x ^ m, frobeniusPolyAct p y⟯ := by
  have := h.char_two; obtain ⟨w, z, hw, hgen, heq⟩ := subfield_coords h hm_dvd hp
  exact (isFunctionField_of_frobeniusPolyAct_divByMonic_eq_pow h.one_le hk hm_dvd hp hw hgen heq).1

omit [Finite k] hk in
/-- $k$ is integrally closed in $k(x^m, y^{p(T)})$. -/
theorem isIntegrallyClosedIn_adjoin_pow_frobeniusPolyAct {m : ℕ} (_hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (_hp : p ∣ abdonTorresOperatorPoly n) :
    IsIntegrallyClosedIn k ↥k⟮x ^ m, frobeniusPolyAct p y⟯ :=
  FunctionField.isIntegrallyClosedIn_intermediateField h.isIntegrallyClosedIn _

/-- **Genus of $k(x^m, y^{p(T)})$** (under standard Lean axioms):
$g(k(x^m, y^{p(T)})) = \frac{2^n + 1 - m}{2 m} (2^{n - 1 - \deg p} - 1)$. -/
theorem genus_adjoin_pow_frobeniusPolyAct {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    genus k ↥k⟮x ^ m, frobeniusPolyAct p y⟯ =
      (2 ^ n + 1 - m) * (2 ^ (n - 1 - p.natDegree) - 1) / (2 * m) := by
  have := h.char_two; obtain ⟨w, z, hw, hgen, heq⟩ := subfield_coords h hm_dvd hp
  exact genus_of_frobeniusPolyAct_divByMonic_eq_pow h.one_le hk hm_dvd hp hw hgen heq

/-- **Genus of the fixed field $F^G$** ($G = C_m N_p$, under standard Lean axioms). -/
theorem genus_fixedField_productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    genus k (IntermediateField.fixedField (h.productAutSubgroup hk hm_dvd hp)) =
      (2 ^ n + 1 - m) * (2 ^ (n - 1 - p.natDegree) - 1) / (2 * m) := by
  let e := IntermediateField.equivOfEq (h.fixedField_productAutSubgroup hk hm_dvd hp)
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)).symm.trans
    (h.genus_adjoin_pow_frobeniusPolyAct hk hm_dvd hp)

/-- **Maximality of the fixed field $F^G$** ($G = C_m N_p$). -/
theorem isMaximal_fixedField_productAutSubgroup {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    have : Finite (h.productAutSubgroup hk hm_dvd hp) := Nat.finite_of_card_ne_zero <| by
      rw [h.natCard_productAutSubgroup hk hm_dvd hp]
      exact (Nat.mul_pos (Nat.pos_of_dvd_of_pos hm_dvd (by positivity)) (Nat.two_pow_pos _)).ne'
    FunctionField.IsMaximal (h.isFunctionField.fixedField (h.productAutSubgroup hk hm_dvd hp)) := by
  have : Finite (h.productAutSubgroup hk hm_dvd hp) := Nat.finite_of_card_ne_zero <| by
    rw [h.natCard_productAutSubgroup hk hm_dvd hp]
    exact (Nat.mul_pos (Nat.pos_of_dvd_of_pos hm_dvd (by positivity)) (Nat.two_pow_pos _)).ne'
  exact FunctionField.isMaximal_fixedField h.isFunctionField h.isIntegrallyClosedIn _
    (h.isMaximal hk)

/-- **Maximality of $k(x^m, y^{p(T)})$** over $\mathbb{F}_{(2^n)^2}$. -/
theorem isMaximal_adjoin_pow_frobeniusPolyAct {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1)
    {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    FunctionField.IsMaximal (h.isFunctionField_adjoin_pow_frobeniusPolyAct hk hm_dvd hp) := by
  have : Finite (h.productAutSubgroup hk hm_dvd hp) := Nat.finite_of_card_ne_zero <| by
    rw [h.natCard_productAutSubgroup hk hm_dvd hp]
    exact (Nat.mul_pos (Nat.pos_of_dvd_of_pos hm_dvd (by positivity)) (Nat.two_pow_pos _)).ne'
  let e := IntermediateField.equivOfEq (h.fixedField_productAutSubgroup hk hm_dvd hp)
  exact (FunctionField.isMaximal_iff_of_algEquiv
    (h.isFunctionField.fixedField (h.productAutSubgroup hk hm_dvd hp))
    (h.isFunctionField_adjoin_pow_frobeniusPolyAct hk hm_dvd hp) e).mp
    (h.isMaximal_fixedField_productAutSubgroup hk hm_dvd hp)

/-! ### 4. Repaired Specializations and Finite-Field Counterexamples -/

/-- Fixed subfield of the cyclic scaling subgroup $C_m$: $F^{C_m} = k(x^m, y)$. -/
theorem fixedField_cyclicSubgroupOfOrder {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    IntermediateField.fixedField (h.cyclicSubgroupOfOrder hk hm_dvd) = k⟮x ^ m, y⟯ := by
  simpa [productAutSubgroup, h.verticalKernelSubgroup_one hk] using
    h.fixedField_productAutSubgroup hk hm_dvd (one_dvd (abdonTorresOperatorPoly n))

theorem isFunctionField_adjoin_pow_y {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    IsFunctionField k ↥k⟮x ^ m, y⟯ := by
  rw [← frobeniusPolyAct_one y]
  exact h.isFunctionField_adjoin_pow_frobeniusPolyAct hk hm_dvd
    (one_dvd (abdonTorresOperatorPoly n))

/-- **Repaired genus of $k(x^m, y)$** ($h(y) = (x^m)^{(2^n + 1)/m}$, $p(T) = 1$, $d = 0$, under
standard Lean axioms): $g(k(x^m, y)) = \frac{2^n + 1 - m}{2 m} (2^{n - 1} - 1)$. -/
theorem genus_adjoin_pow_y {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    genus k ↥k⟮x ^ m, y⟯ = (2 ^ n + 1 - m) * (2 ^ (n - 1) - 1) / (2 * m) := by
  rw [← frobeniusPolyAct_one y]
  simpa using h.genus_adjoin_pow_frobeniusPolyAct hk hm_dvd (one_dvd (abdonTorresOperatorPoly n))

/-- **Repaired genus of $F^{C_m}$** (under standard Lean axioms). -/
theorem genus_fixedField_cyclicSubgroupOfOrder {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    genus k (IntermediateField.fixedField (h.cyclicSubgroupOfOrder hk hm_dvd)) =
      (2 ^ n + 1 - m) * (2 ^ (n - 1) - 1) / (2 * m) := by
  let e := IntermediateField.equivOfEq (h.fixedField_cyclicSubgroupOfOrder hk hm_dvd)
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)).symm.trans
    (h.genus_adjoin_pow_y hk hm_dvd)

/-- **Maximality of $k(x^m, y)$** over $\mathbb{F}_{(2^n)^2}$. -/
theorem isMaximal_adjoin_pow_y {m : ℕ} (hm_dvd : m ∣ 2 ^ n + 1) :
    FunctionField.IsMaximal (h.isFunctionField_adjoin_pow_y hk hm_dvd) := by
  let e := IntermediateField.equivOfEq
    (by simp : k⟮x ^ m, frobeniusPolyAct (1 : (ZMod 2)[X]) y⟯ = k⟮x ^ m, y⟯)
  exact (FunctionField.isMaximal_iff_of_algEquiv _ _ e).mp
    (h.isMaximal_adjoin_pow_frobeniusPolyAct hk hm_dvd (one_dvd _))

omit [Finite k] hk in
/-- Literal $m = 2^n + 1$ specialization ($z^{H(T)/p(T)} = w$): since
$x^{2^n + 1} = (y^{p(T)})^{H(T)/p(T)} \in k(y^{p(T)})$, the subfield $k(x^{2^n + 1}, y^{p(T)})$
collapses to the simple extension $k(y^{p(T)})$. -/
theorem adjoin_pow_succ_frobeniusPolyAct_eq {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    k⟮x ^ (2 ^ n + 1), frobeniusPolyAct p y⟯ = k⟮frobeniusPolyAct p y⟯ := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun u hu ↦ ?_)
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  rcases Set.mem_insert_iff.mp hu with huw | hu
  · rw [huw]
    have hrel := h.pow_div_eq_frobeniusPolyAct_divByMonic (dvd_rfl : 2 ^ n + 1 ∣ 2 ^ n + 1) hp
    rw [Nat.div_self (by positivity), pow_one] at hrel
    rw [hrel, frobeniusPolyAct_def, Polynomial.sum_def]
    exact sum_mem fun i _ ↦ nsmul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _) _
  · rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.mem_adjoin_simple_self _ _

/-- Fixed subfield of $C \cdot N_p$: $F^{C N_p} = k(y^{p(T)})$. -/
theorem fixedField_cyclicAutSubgroup_sup_verticalKernelSubgroup {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    IntermediateField.fixedField (h.cyclicAutSubgroup hk ⊔ h.verticalKernelSubgroup hk p hp) =
      k⟮frobeniusPolyAct p y⟯ := by
  rw [← h.cyclicSubgroupOfOrder_self hk, ← productAutSubgroup,
    h.fixedField_productAutSubgroup hk dvd_rfl hp, h.adjoin_pow_succ_frobeniusPolyAct_eq hp]

/-- **Literal $z^{H(T)/p(T)} = w$ genus specialization** ($m = 2^n + 1$, under standard Lean
axioms): $k(x^{2^n + 1}, y^{p(T)})$ has genus $0$. -/
theorem genus_adjoin_pow_succ_frobeniusPolyAct {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    genus k ↥k⟮x ^ (2 ^ n + 1), frobeniusPolyAct p y⟯ = 0 := by
  rw [h.genus_adjoin_pow_frobeniusPolyAct hk dvd_rfl hp, Nat.sub_self, zero_mul, Nat.zero_div]

/-- **Literal $z^{H(T)/p(T)} = w$ maximality** (under standard Lean axioms, via genus zero). -/
theorem isMaximal_adjoin_pow_succ_frobeniusPolyAct {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    FunctionField.IsMaximal (h.isFunctionField_adjoin_pow_frobeniusPolyAct hk dvd_rfl hp) :=
  FunctionField.isMaximal_of_genus_eq_zero _
    (h.isIntegrallyClosedIn_adjoin_pow_frobeniusPolyAct dvd_rfl hp)
    (h.genus_adjoin_pow_succ_frobeniusPolyAct hk hp)

/-- Fixed subfield of the vertical kernel subgroup $N_p$: $F^{N_p} = k(x, y^{p(T)})$. -/
theorem fixedField_verticalKernelSubgroup (p : (ZMod 2)[X]) (hp : p ∣ abdonTorresOperatorPoly n) :
    IntermediateField.fixedField (h.verticalKernelSubgroup hk p hp) =
      k⟮x, frobeniusPolyAct p y⟯ := by
  simpa [productAutSubgroup, h.cyclicSubgroupOfOrder_one hk] using
    h.fixedField_productAutSubgroup hk (one_dvd (2 ^ n + 1)) hp

theorem isFunctionField_adjoin_x_frobeniusPolyAct {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    IsFunctionField k ↥k⟮x, frobeniusPolyAct p y⟯ := by
  rw [← pow_one x]
  exact h.isFunctionField_adjoin_pow_frobeniusPolyAct hk (one_dvd (2 ^ n + 1)) hp

/-- **Repaired $m = 1$ genus specialization** ($z^{H(T)/p(T)} = x^{2^n + 1}$, under standard Lean
axioms): $g(k(x, y^{p(T)})) = 2^{n - 1} (2^{n - 1 - \deg p} - 1)$. -/
theorem genus_adjoin_x_frobeniusPolyAct {p : (ZMod 2)[X]} (hp : p ∣ abdonTorresOperatorPoly n) :
    genus k ↥k⟮x, frobeniusPolyAct p y⟯ = 2 ^ (n - 1) * (2 ^ (n - 1 - p.natDegree) - 1) := by
  have hg := h.genus_adjoin_pow_frobeniusPolyAct hk (one_dvd (2 ^ n + 1)) hp
  rw [pow_one, Nat.add_sub_cancel, mul_one] at hg
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [hg, Nat.add_sub_cancel, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ two_pos]

/-- **Repaired genus of $F^{N_p}$** (under standard Lean axioms). -/
theorem genus_fixedField_verticalKernelSubgroup (p : (ZMod 2)[X])
    (hp : p ∣ abdonTorresOperatorPoly n) :
    genus k (IntermediateField.fixedField (h.verticalKernelSubgroup hk p hp)) =
      2 ^ (n - 1) * (2 ^ (n - 1 - p.natDegree) - 1) := by
  let e := IntermediateField.equivOfEq (h.fixedField_verticalKernelSubgroup hk p hp)
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)).symm.trans
    (h.genus_adjoin_x_frobeniusPolyAct hk hp)

/-- **Maximality of $k(x, y^{p(T)})$** over $\mathbb{F}_{(2^n)^2}$. -/
theorem isMaximal_adjoin_x_frobeniusPolyAct {p : (ZMod 2)[X]}
    (hp : p ∣ abdonTorresOperatorPoly n) :
    FunctionField.IsMaximal (h.isFunctionField_adjoin_x_frobeniusPolyAct hk hp) := by
  let e := IntermediateField.equivOfEq
    (by simp : k⟮x ^ 1, frobeniusPolyAct p y⟯ = k⟮x, frobeniusPolyAct p y⟯)
  exact (FunctionField.isMaximal_iff_of_algEquiv _ _ e).mp
    (h.isMaximal_adjoin_pow_frobeniusPolyAct hk (one_dvd _) hp)

end GenusAndMaximality

end IsAbdonTorresCoordinates

/-- **Finite-field counterexample over $\mathbb{F}_{64}$ (`GaloisField 2 6`, $n = 3$, $q = 8$,
$m = 3 \mid 9$, under standard Lean axioms)**: the cyclic-quotient subfield
$\mathbb{F}_{64}(x^3, y)$ satisfies $h(y) = (x^3)^3$ and has genus $3$, which does not equal
$2^{3 - 1} (2^{3 - 1 - d} - 1)$ for any $d \in \mathbb{N}$. -/
theorem exists_galoisField_two_six_cyclicFixedField_genus_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 6) F) (x y : F)
      (h : IsAbdonTorresCoordinates (GaloisField 2 6) 3 x y)
      (hk : Nat.card (GaloisField 2 6) = (2 ^ 3) ^ 2),
      let L := (GaloisField 2 6)⟮x ^ 3, y⟯
      (abdonTorresPoly F 3).eval y = (x ^ 3) ^ ((2 ^ 3 + 1) / 3) ∧
        L = IntermediateField.fixedField (h.cyclicSubgroupOfOrder hk (by decide : 3 ∣ 2 ^ 3 + 1)) ∧
        genus (GaloisField 2 6) ↥L = 3 ∧
        ∀ d : ℕ, genus (GaloisField 2 6) ↥L ≠ 2 ^ (3 - 1) * (2 ^ (3 - 1 - d) - 1) := by
  have hk : Nat.card (GaloisField 2 6) = (2 ^ 3) ^ 2 := by
    rw [GaloisField.card 2 6 (by omega)]; norm_num
  obtain ⟨F, hF, halg, x, y, h⟩ :=
    exists_isAbdonTorresCoordinates (GaloisField 2 6) (n := 3) (by decide)
  let _ := hF; let _ := halg
  have hrel : (abdonTorresPoly F 3).eval y = (x ^ 3) ^ ((2 ^ 3 + 1) / 3) := by
    rw [h.eval_equation, ← pow_mul]; rfl
  have hg : genus (GaloisField 2 6) ↥(GaloisField 2 6)⟮x ^ 3, y⟯ = 3 := by
    rw [h.genus_adjoin_pow_y hk (by decide : 3 ∣ 2 ^ 3 + 1)]; decide
  exact ⟨F, hF, halg, x, y, h, hk, hrel,
    (h.fixedField_cyclicSubgroupOfOrder hk (by decide)).symm, hg,
    fun d ↦ by rw [hg]; change 3 ≠ 4 * (2 ^ (2 - d) - 1); omega⟩

/-- **Finite-field counterexample over $\mathbb{F}_{64}$ (`GaloisField 2 6`, $n = 3$, $q = 8$,
$p(T) = 1$, under standard Lean axioms)**: for the literal equation $z^{H(T)/p(T)} = w$ with
$w = x^9$ and $z = y$, $\mathbb{F}_{64}(w, z)$ has genus $0$, which disagrees with
$\frac{2^3 + 1 - m}{2 m} (2^{3 - 1} - 1)$ for every proper divisor $m \mid 9$ ($m < 9$). -/
theorem exists_galoisField_two_six_literalEq_genus_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 6) F) (x y : F)
      (_ : IsAbdonTorresCoordinates (GaloisField 2 6) 3 x y),
      let w := x ^ (2 ^ 3 + 1)
      let z := frobeniusPolyAct (1 : (ZMod 2)[X]) y
      let L := (GaloisField 2 6)⟮w, z⟯
      Transcendental (GaloisField 2 6) w ∧
        frobeniusPolyAct (abdonTorresOperatorPoly 3 /ₘ 1) z = w ∧
        genus (GaloisField 2 6) ↥L = 0 ∧
        ∀ m : ℕ, m ∣ 2 ^ 3 + 1 → m < 2 ^ 3 + 1 →
          genus (GaloisField 2 6) ↥L ≠ (2 ^ 3 + 1 - m) * (2 ^ (3 - 1) - 1) / (2 * m) := by
  have hk : Nat.card (GaloisField 2 6) = (2 ^ 3) ^ 2 := by
    rw [GaloisField.card 2 6 (by omega)]; norm_num
  obtain ⟨F, hF, halg, x, y, h⟩ :=
    exists_isAbdonTorresCoordinates (GaloisField 2 6) (n := 3) (by decide)
  let _ := hF; let _ := halg
  have hrel := h.pow_div_eq_frobeniusPolyAct_divByMonic (dvd_rfl : 2 ^ 3 + 1 ∣ 2 ^ 3 + 1)
    (one_dvd (abdonTorresOperatorPoly 3))
  rw [Nat.div_self (by decide), pow_one] at hrel
  have hg := h.genus_adjoin_pow_succ_frobeniusPolyAct hk (one_dvd (abdonTorresOperatorPoly 3))
  refine ⟨F, hF, halg, x, y, h, h.transcendental_x_pow (by decide), hrel.symm, hg,
    fun m hm_dvd hm_lt ↦ ?_⟩
  rw [hg]
  exact (by decide : ∀ m < 2 ^ 3 + 1, m ∣ 2 ^ 3 + 1 →
    0 ≠ (2 ^ 3 + 1 - m) * (2 ^ (3 - 1) - 1) / (2 * m)) m hm_lt hm_dvd

/-- **Finite-field counterexample over $\mathbb{F}_{256}$ (`GaloisField 2 8`, $n = 4$, $q = 16$,
$p(T) = T + 1$, $d = 1$, under standard Lean axioms)**: the vertical-kernel fixed subfield
$\mathbb{F}_{256}(x, y^{T + 1})$ satisfies $(y^{T + 1})^{H(T)/(T + 1)} = x^{17}$ and has genus
$24$, which disagrees with $\frac{2^4 + 1 - m}{2 m} (2^{4 - 1} - 1)$ for every $m \in \mathbb{N}$
(in particular for every divisor $m \mid 17$). -/
theorem exists_galoisField_two_eight_verticalFixedField_genus_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 8) F) (x y : F)
      (h : IsAbdonTorresCoordinates (GaloisField 2 8) 4 x y)
      (hk : Nat.card (GaloisField 2 8) = (2 ^ 4) ^ 2) (hp : X + 1 ∣ abdonTorresOperatorPoly 4),
      let z := frobeniusPolyAct (X + 1 : (ZMod 2)[X]) y
      let L := (GaloisField 2 8)⟮x, z⟯
      (X + 1 : (ZMod 2)[X]).natDegree = 1 ∧
        frobeniusPolyAct (abdonTorresOperatorPoly 4 /ₘ (X + 1)) z = x ^ (2 ^ 4 + 1) ∧
        L = IntermediateField.fixedField (h.verticalKernelSubgroup hk (X + 1) hp) ∧
        genus (GaloisField 2 8) ↥L = 24 ∧
        ∀ m : ℕ, genus (GaloisField 2 8) ↥L ≠ (2 ^ 4 + 1 - m) * (2 ^ (4 - 1) - 1) / (2 * m) := by
  have hk : Nat.card (GaloisField 2 8) = (2 ^ 4) ^ 2 := by
    rw [GaloisField.card 2 8 (by omega)]; norm_num
  have hp : (X + 1 : (ZMod 2)[X]) ∣ abdonTorresOperatorPoly 4 :=
    ⟨X ^ 2 + 1, by simp [abdonTorresOperatorPoly_def, Finset.sum_range_succ]; ring⟩
  have hp_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
  obtain ⟨F, hF, halg, x, y, h⟩ :=
    exists_isAbdonTorresCoordinates (GaloisField 2 8) (n := 4) (by decide)
  let _ := hF; let _ := halg
  have hrel := h.pow_div_eq_frobeniusPolyAct_divByMonic (one_dvd (2 ^ 4 + 1)) hp
  rw [Nat.div_one, pow_one] at hrel
  have hg : genus (GaloisField 2 8) ↥(GaloisField 2 8)⟮x, frobeniusPolyAct (X + 1) y⟯ = 24 := by
    rw [h.genus_adjoin_x_frobeniusPolyAct hk hp, hp_deg]; decide
  refine ⟨F, hF, halg, x, y, h, hk, hp, hp_deg, hrel.symm,
    (h.fixedField_verticalKernelSubgroup hk (X + 1) hp).symm, hg, fun m ↦ ?_⟩
  rw [hg]
  by_cases hm : m < 18
  · exact (by decide : ∀ m < 18, 24 ≠ (2 ^ 4 + 1 - m) * (2 ^ (4 - 1) - 1) / (2 * m)) m hm
  · rw [Nat.sub_eq_zero_of_le (by omega : 2 ^ 4 + 1 ≤ m), zero_mul, Nat.zero_div]; decide

end Papers.arxiv_2511_21292
