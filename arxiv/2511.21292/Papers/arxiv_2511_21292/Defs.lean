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

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldZeta
public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.FieldTheory.FunctionField.Different.Divisor
public import TauCeti.FieldTheory.FunctionField.Hermitian.Translation
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Fixed
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Hermitian.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.TotallyRamified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.FieldTheory.Separable.SimpleRoot

/-!
# The Abdón–Torres Function Field and Its Ramification and Rational Places

Defines the Abdón–Torres additive polynomial $h(Y) = \sum_{j=0}^{n-1} Y^{2^j}$, its finite-field
fibers and zero locus $\Omega$, the coordinate structure `IsAbdonTorresCoordinates` for the
Artin–Schreier function field $h(y) = x^{2^n + 1}$ in characteristic $2$, its ramification,
different divisor, genus, realization as an involution-fixed subfield of the Hermitian function
field, rational places $P_\infty$ and $P_{a,b}$, Hasse–Weil maximality over $\mathbb{F}_{2^{2n}}$,
and the principal divisors of $x - a$ and $y - b$.

## Main declarations

- `Papers.arxiv_2511_21292.abdonTorresPoly`, `Papers.arxiv_2511_21292.abdonTorresFiber`,
  `Papers.arxiv_2511_21292.abdonTorresZeroSet`: $h(X)$, fiber $T_e$, and zero set $\Omega$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates`: coordinate structure for $F = k(x, y)$
  with $h(y) = x^{2^n + 1}$, $2 \le n$, and $\mathrm{char}(k) = 2$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.inftyPlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.differentExponent_inftyPlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.genus_eq`: ramification at $\infty$,
  unramifiedness away from $P_\infty$, and $g(F) = 2^n (2^n - 2) / 4$.
- `Papers.arxiv_2511_21292.hermitianFixedField_isAbdonTorresCoordinates`,
  `Papers.arxiv_2511_21292.exists_isAbdonTorresCoordinates`: Hermitian fixed-subfield model.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.affinePlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.rationalPlaceCard_eq`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_x_sub_C`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_y_sub_C_of_eval_eq_zero`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 2.3, Proposition `\label{prop:ram_Y2}` (items (1)–(5)), and
  Section 3.1–3.2 principal divisor formulas for $x - a$ and $y - b$ ($b \in \Omega$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

/-! ### 1. The Abdón–Torres Polynomial and Its Finite-Field Fibers -/

/-- The Abdón–Torres polynomial $h(X) = \sum_{j=0}^{n-1} X^{2^j}$ over a semiring `R`. -/
noncomputable def abdonTorresPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range n, X ^ (2 ^ j)

theorem abdonTorresPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    abdonTorresPoly R n = ∑ j ∈ Finset.range n, X ^ (2 ^ j) := by rfl

@[simp] theorem abdonTorresPoly_zero (R : Type*) [Semiring R] : abdonTorresPoly R 0 = 0 := by
  simp [abdonTorresPoly]

theorem abdonTorresPoly_succ (R : Type*) [Semiring R] (n : ℕ) :
    abdonTorresPoly R (n + 1) = abdonTorresPoly R n + X ^ (2 ^ n) := by
  rw [abdonTorresPoly, Finset.sum_range_succ, abdonTorresPoly]

@[simp] theorem eval_abdonTorresPoly {R : Type*} [Semiring R] (n : ℕ) (b : R) :
    (abdonTorresPoly R n).eval b = ∑ j ∈ Finset.range n, b ^ (2 ^ j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [abdonTorresPoly_succ, eval_add, eval_X_pow, Finset.sum_range_succ, ih]

@[simp] theorem aeval_abdonTorresPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (n : ℕ) (b : A) : aeval b (abdonTorresPoly R n) = ∑ j ∈ Finset.range n, b ^ (2 ^ j) := by
  simp [abdonTorresPoly]

theorem aeval_abdonTorresPoly_eq_eval {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (n : ℕ) (b : A) : aeval b (abdonTorresPoly R n) = (abdonTorresPoly A n).eval b := by simp

@[simp] theorem map_abdonTorresPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (abdonTorresPoly R n).map f = abdonTorresPoly S n := by
  simp [abdonTorresPoly, Polynomial.map_sum]

private theorem degree_abdonTorresPoly_lt {R : Type*} [Semiring R] :
    ∀ n : ℕ, (abdonTorresPoly R n).degree < (2 ^ n : ℕ)
  | 0 => by simp
  | m + 1 => by
      have hpow : ((2 ^ m : ℕ) : WithBot ℕ) < (2 ^ (m + 1) : ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
      rw [abdonTorresPoly_succ]
      exact (degree_add_le _ _).trans_lt
        (max_lt ((degree_abdonTorresPoly_lt m).trans hpow) ((degree_X_pow_le _).trans_lt hpow))

/-- For $1 \le n$, the Abdón–Torres polynomial is monic. -/
theorem monic_abdonTorresPoly {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    (abdonTorresPoly R n).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [abdonTorresPoly_succ, add_comm]
  exact monic_X_pow_add (degree_abdonTorresPoly_lt m)

/-- Over a nontrivial semiring and for $1 \le n$, `abdonTorresPoly R n` has degree $2^{n-1}$. -/
theorem natDegree_abdonTorresPoly {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (abdonTorresPoly R n).natDegree = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [abdonTorresPoly_succ, add_comm, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow,
    Nat.add_sub_cancel]
  rw [degree_X_pow]; exact degree_abdonTorresPoly_lt m

theorem degree_abdonTorresPoly {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (abdonTorresPoly R n).degree = (2 ^ (n - 1) : ℕ) := by
  rw [degree_eq_natDegree (monic_abdonTorresPoly hn).ne_zero, natDegree_abdonTorresPoly hn]

theorem monic_abdonTorresPoly_sub_C {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) (e : R) :
    (abdonTorresPoly R n - C e).Monic := by
  nontriviality R
  exact (monic_abdonTorresPoly hn).sub_of_left
    (degree_C_le.trans_lt (by rw [degree_abdonTorresPoly hn]; exact_mod_cast Nat.two_pow_pos _))

theorem natDegree_abdonTorresPoly_sub_C {R : Type*} [Ring R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) (e : R) : (abdonTorresPoly R n - C e).natDegree = 2 ^ (n - 1) := by
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, natDegree_abdonTorresPoly hn]
  rw [← C_neg, degree_abdonTorresPoly hn]
  exact degree_C_le.trans_lt (by exact_mod_cast Nat.two_pow_pos _)

theorem eval_abdonTorresPoly_zero {R : Type*} [Semiring R] (n : ℕ) :
    (abdonTorresPoly R n).eval (0 : R) = 0 := by simp

/-- Additivity of the Abdón–Torres polynomial in characteristic $2$. -/
theorem eval_abdonTorresPoly_add {R : Type*} [CommRing R] [CharP R 2] (n : ℕ) (a b : R) :
    (abdonTorresPoly R n).eval (a + b) =
      (abdonTorresPoly R n).eval a + (abdonTorresPoly R n).eval b := by
  simp only [eval_abdonTorresPoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ add_pow_expChar_pow a b 2 j

theorem eval_abdonTorresPoly_sub {R : Type*} [CommRing R] [CharP R 2] (n : ℕ) (a b : R) :
    (abdonTorresPoly R n).eval (a - b) =
      (abdonTorresPoly R n).eval a - (abdonTorresPoly R n).eval b := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, eval_abdonTorresPoly_add]

/-- Telescoping identity $h(b^2 + b) = b^{2^n} + b$ in characteristic $2$ for $1 \le n$. -/
theorem eval_abdonTorresPoly_sq_add_self {R : Type*} [CommRing R] [CharP R 2]
    {n : ℕ} (_hn : 1 ≤ n) (b : R) :
    (abdonTorresPoly R n).eval (b ^ 2 + b) = b ^ (2 ^ n) + b := by
  have hterm (j : ℕ) : (b ^ 2 + b) ^ (2 ^ j) = b ^ (2 ^ (j + 1)) - b ^ (2 ^ j) := by
    rw [add_pow_expChar_pow _ _ 2 j, ← pow_mul, mul_comm 2, ← pow_succ, CharTwo.sub_eq_add]
  rw [eval_abdonTorresPoly]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun j ↦ b ^ (2 ^ j)) n, pow_zero, pow_one, CharTwo.sub_eq_add]

/-- Telescoping identity $h(b)^2 + h(b) = b^{2^n} + b$ in characteristic $2$ for $1 \le n$. -/
theorem sq_add_eval_abdonTorresPoly {R : Type*} [CommRing R] [CharP R 2]
    {n : ℕ} (hn : 1 ≤ n) (b : R) :
    (abdonTorresPoly R n).eval b ^ 2 + (abdonTorresPoly R n).eval b = b ^ (2 ^ n) + b := by
  have hsq : (abdonTorresPoly R n).eval b ^ 2 = (abdonTorresPoly R n).eval (b ^ 2) := by
    rw [eval_abdonTorresPoly, eval_abdonTorresPoly, ← frobenius_def, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [frobenius_def, ← pow_mul, mul_comm, pow_mul]
  rw [hsq, ← eval_abdonTorresPoly_add, eval_abdonTorresPoly_sq_add_self hn]

/-- In characteristic $2$ with $1 \le n$, the formal derivative of `abdonTorresPoly R n` is $1$. -/
@[simp] theorem derivative_abdonTorresPoly {R : Type*} [CommRing R] [CharP R 2]
    {n : ℕ} (hn : 1 ≤ n) : derivative (abdonTorresPoly R n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [abdonTorresPoly, Finset.sum_range_succ', map_add, pow_zero, pow_one, derivative_X, map_sum]
  suffices ∑ i ∈ Finset.range m, derivative ((X : R[X]) ^ 2 ^ (i + 1)) = 0 by rw [this, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h2 : ((2 ^ (i + 1) : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, pow_succ, CharP.cast_eq_zero, mul_zero]
  rw [derivative_X_pow, h2, map_zero, zero_mul]

/-- Over a field of characteristic $2$ and $1 \le n$, $h(X) - e$ is separable for every $e$. -/
theorem separable_abdonTorresPoly_sub_C {k : Type*} [Field k] [CharP k 2] {n : ℕ}
    (hn : 1 ≤ n) (e : k) : (abdonTorresPoly k n - C e).Separable := by
  rw [Separable, derivative_sub, derivative_abdonTorresPoly hn, derivative_C, sub_zero]
  exact isCoprime_one_right

/-- The fiber $T_e = \{b \in k : h(b) = e\}$ of the Abdón–Torres polynomial over a finite field. -/
noncomputable def abdonTorresFiber (k : Type*) [Field k] [Finite k] (n : ℕ) (e : k) : Finset k :=
  (Set.toFinite {b : k | (abdonTorresPoly k n).eval b = e}).toFinset

theorem abdonTorresFiber_def (k : Type*) [Field k] [Finite k] (n : ℕ) (e : k) :
    abdonTorresFiber k n e =
      (Set.toFinite {b : k | (abdonTorresPoly k n).eval b = e}).toFinset := by rfl

@[simp] theorem mem_abdonTorresFiber {k : Type*} [Field k] [Finite k] {n : ℕ} {e b : k} :
    b ∈ abdonTorresFiber k n e ↔ (abdonTorresPoly k n).eval b = e := by simp [abdonTorresFiber]

@[simp] theorem coe_abdonTorresFiber (k : Type*) [Field k] [Finite k] (n : ℕ) (e : k) :
    (abdonTorresFiber k n e : Set k) = {b : k | (abdonTorresPoly k n).eval b = e} := by ext; simp

/-- The zero set $\Omega = \{c \in k : h(c) = 0\}$ of the Abdón–Torres polynomial. -/
noncomputable def abdonTorresZeroSet (k : Type*) [Field k] [Finite k] (n : ℕ) : Finset k :=
  abdonTorresFiber k n 0

theorem abdonTorresZeroSet_def (k : Type*) [Field k] [Finite k] (n : ℕ) :
    abdonTorresZeroSet k n = abdonTorresFiber k n 0 := by rfl

@[simp] theorem mem_abdonTorresZeroSet {k : Type*} [Field k] [Finite k] {n : ℕ} {c : k} :
    c ∈ abdonTorresZeroSet k n ↔ (abdonTorresPoly k n).eval c = 0 := by simp [abdonTorresZeroSet]

@[simp] theorem coe_abdonTorresZeroSet (k : Type*) [Field k] [Finite k] (n : ℕ) :
    (abdonTorresZeroSet k n : Set k) = {c : k | (abdonTorresPoly k n).eval c = 0} := by ext; simp

theorem mem_abdonTorresFiber_add_iff {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} {e b c : k} (hb : (abdonTorresPoly k n).eval b = e) :
    b + c ∈ abdonTorresFiber k n e ↔ c ∈ abdonTorresZeroSet k n := by
  rw [mem_abdonTorresFiber, eval_abdonTorresPoly_add, hb, add_eq_left, mem_abdonTorresZeroSet]

/-- Over $\mathbb{F}_{(2^n)^2}$ ($1 \le n$), every $e$ with $e^{2^n} + e = 0$ satisfies
$|T_e| = 2^{n-1}$. -/
theorem card_abdonTorresFiber_of_pow_add_self_eq_zero {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {e : k} (he : e ^ (2 ^ n) + e = 0) :
    (abdonTorresFiber k n e).card = 2 ^ (n - 1) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set S : Finset k := Finset.univ.filter fun v : k ↦ v ^ (2 ^ n) + v = e
  have hScard : S.card = 2 ^ n := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun v ↦ v ^ (2 ^ n) + v = e)
        fun v ↦ by simp [S])]
    exact FiniteField.natCard_pow_add_self_eq (p := 2) hk (CharTwo.add_eq_zero.mp he)
  let f : k → k := fun v ↦ v ^ 2 + v
  have hf_sub : S.image f ⊆ abdonTorresFiber k n e := fun b hb ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    rw [mem_abdonTorresFiber, eval_abdonTorresPoly_sq_add_self hn, (Finset.mem_filter.mp hv).2]
  have hfib : ∀ b ∈ S.image f, ({w ∈ S | f w = b} : Finset k).card ≤ 2 := fun b hb ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
    refine (Finset.card_le_card (t := {v, v + 1}) fun w hw ↦ ?_).trans Finset.card_le_two
    have hfw : w ^ 2 + w = v ^ 2 + v := (Finset.mem_filter.mp hw).2
    have hfac : (w + v) * (w + v + 1) = 0 := by
      calc (w + v) * (w + v + 1) = (w ^ 2 + w) + (v ^ 2 + v) + 2 * (w * v) := by ring
      _ = 0 := by rw [hfw, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (mul_eq_zero.mp hfac).imp CharTwo.add_eq_zero.mp fun h2 ↦
      CharTwo.add_eq_zero.mp (by rwa [add_assoc] at h2)
  have hle_sum : 2 ^ n ≤ (S.image f).card * 2 := by
    rw [← hScard, Finset.card_eq_sum_card_image f S]
    simpa [smul_eq_mul] using Finset.sum_le_sum hfib
  have hlow : 2 ^ (n - 1) ≤ (abdonTorresFiber k n e).card := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : 2 ^ m ≤ (S.image f).card := by rw [pow_succ] at hle_sum; omega
    simpa [Nat.add_sub_cancel] using this.trans (Finset.card_le_card hf_sub)
  have hupp : (abdonTorresFiber k n e).card ≤ 2 ^ (n - 1) := by
    refine (card_le_degree_of_subset_roots (p := abdonTorresPoly k n - C e) fun b hb ↦ ?_).trans
      (natDegree_abdonTorresPoly_sub_C hn e).le
    rw [mem_roots (monic_abdonTorresPoly_sub_C hn e).ne_zero, IsRoot.def, eval_sub, eval_C,
      sub_eq_zero]
    exact mem_abdonTorresFiber.mp hb
  omega

/-- Complete linear factorization $h(X) - e = \prod_{b \in T_e} (X - b)$ when $e^{2^n} + e = 0$. -/
theorem abdonTorresPoly_sub_C_eq_prod {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) {e : k} (he : e ^ (2 ^ n) + e = 0) :
    abdonTorresPoly k n - C e = ∏ b ∈ abdonTorresFiber k n e, (X - C b) := by
  have hdvd : (∏ b ∈ abdonTorresFiber k n e, (X - C b)) ∣ abdonTorresPoly k n - C e :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hbc ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ hxy ↦ hxy) hbc)
      fun b hb ↦ dvd_iff_isRoot.mpr (by simp [IsRoot.def, mem_abdonTorresFiber.mp hb])
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b) (monic_abdonTorresPoly_sub_C hn e) hdvd ?_
  rw [natDegree_abdonTorresPoly_sub_C hn e, natDegree_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b]
  simp [card_abdonTorresFiber_of_pow_add_self_eq_zero hn hk he]

theorem card_abdonTorresZeroSet {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) :
    (abdonTorresZeroSet k n).card = 2 ^ (n - 1) :=
  card_abdonTorresFiber_of_pow_add_self_eq_zero hn hk (by rw [zero_pow (by positivity), add_zero])

theorem pow_succ_two_pow_pow_add_self {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hk : Nat.card k = (2 ^ n) ^ 2) (a : k) :
    (a ^ (2 ^ n + 1)) ^ (2 ^ n) + a ^ (2 ^ n + 1) = 0 := by
  let _ : Fintype k := Fintype.ofFinite k
  have hpow : a ^ ((2 ^ n) ^ 2) = a := by
    rw [← hk, ← Fintype.card_eq_nat_card]; exact FiniteField.pow_card a
  rw [← pow_mul, add_mul, one_mul, ← sq, pow_add, hpow, pow_succ', CharTwo.add_self_eq_zero]

theorem card_abdonTorresFiber_pow {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) (a : k) :
    (abdonTorresFiber k n (a ^ (2 ^ n + 1))).card = 2 ^ (n - 1) :=
  card_abdonTorresFiber_of_pow_add_self_eq_zero hn hk (pow_succ_two_pow_pow_add_self hk a)

theorem abdonTorresPoly_sub_C_pow_eq_prod {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) (a : k) :
    abdonTorresPoly k n - C (a ^ (2 ^ n + 1)) =
      ∏ b ∈ abdonTorresFiber k n (a ^ (2 ^ n + 1)), (X - C b) :=
  abdonTorresPoly_sub_C_eq_prod hn hk (pow_succ_two_pow_pow_add_self hk a)

/-! ### 2. Canonical Abdón–Torres Coordinates -/

/-- **Abdón–Torres coordinates** with parameter $n \ge 2$ over a field `k` of characteristic $2$:
`x` is transcendental over `k`, `x` and `y` generate `F`, and
$\sum_{j=0}^{n-1} y^{2^j} = x^{2^n+1}$. -/
structure IsAbdonTorresCoordinates (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]
    (n : ℕ) (x y : F) : Prop where
  /-- The exponent satisfies $2 \le n$, so $q = 2^n \ge 4$. -/
  two_le : 2 ≤ n
  /-- The constant field has characteristic $2$. -/
  char_two : CharP k 2
  /-- The first coordinate `x` is transcendental over `k`. -/
  transcendental_x : Transcendental k x
  /-- The coordinates `x` and `y` generate `F` over `k`. -/
  adjoin_eq_top : k⟮x, y⟯ = ⊤
  /-- Defining Artin–Schreier equation $h(y) = x^{2^n + 1}$. -/
  equation : aeval y (abdonTorresPoly k n) = x ^ (2 ^ n + 1)

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

theorem one_le : 1 ≤ n := Nat.one_le_of_lt h.two_le

theorem charP_top : CharP F 2 :=
  have := h.char_two; charP_of_injective_algebraMap (algebraMap k F).injective 2

theorem charP_adjoin_x : CharP k⟮x⟯ 2 :=
  have := h.char_two; charP_of_injective_algebraMap (algebraMap k k⟮x⟯).injective 2

theorem eval_equation : (abdonTorresPoly F n).eval y = x ^ (2 ^ n + 1) := by
  rw [← aeval_abdonTorresPoly_eq_eval (R := k), h.equation]

theorem transcendental_y : Transcendental k y := fun hy ↦ h.transcendental_x <| by
  have hy_mem : y ∈ algebraicClosure k F := mem_algebraicClosure_iff.mpr hy
  have hsum : aeval y (abdonTorresPoly k n) ∈ algebraicClosure k F := by
    rw [aeval_abdonTorresPoly]; exact sum_mem fun j _ ↦ pow_mem hy_mem _
  rw [h.equation, mem_algebraicClosure_iff] at hsum
  exact hsum.of_pow (by positivity)

theorem adjoin_adjoin_eq_top : k⟮x⟯⟮y⟯ = ⊤ :=
  IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, h.adjoin_eq_top,
      IntermediateField.restrictScalars_top]

private theorem aeval_poly :
    aeval y (abdonTorresPoly k⟮x⟯ n -
      C (IntermediateField.AdjoinSimple.gen k x ^ (2 ^ n + 1))) = 0 := by
  rw [map_sub, aeval_abdonTorresPoly_eq_eval, aeval_C, map_pow,
    IntermediateField.AdjoinSimple.algebraMap_gen, h.eval_equation, sub_self]

theorem isIntegral_adjoin_x : IsIntegral k⟮x⟯ y :=
  ⟨_, monic_abdonTorresPoly_sub_C h.one_le _, by rw [← aeval_def]; exact h.aeval_poly⟩

theorem finiteDimensional_adjoin_x : FiniteDimensional k⟮x⟯ F := by
  have := IntermediateField.adjoin.finiteDimensional h.isIntegral_adjoin_x
  rw [h.adjoin_adjoin_eq_top] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem algebraIsIntegral_adjoin_x : Algebra.IsIntegral k⟮x⟯ F :=
  have := h.finiteDimensional_adjoin_x; inferInstance

theorem isSeparable_adjoin_x : Algebra.IsSeparable k⟮x⟯ F := by
  have := h.charP_adjoin_x
  have hsep : IsSeparable k⟮x⟯ y := isSeparable_of_aeval_derivative_ne_zero h.aeval_poly (by
    rw [derivative_sub, derivative_abdonTorresPoly h.one_le, derivative_C, sub_zero, map_one]
    exact one_ne_zero)
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k⟮x⟯ F).mpr hsep
  rw [h.adjoin_adjoin_eq_top] at this
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

theorem isFunctionField : IsFunctionField k F :=
  have := h.finiteDimensional_adjoin_x; h.transcendental_x.isFunctionField_adjoin.finite_extension

omit h in
private theorem ord_eval_abdonTorresPoly_of_ord_neg {P : Place k F} {z : F} (hz : P.ord z < 0) :
    ∀ {m : ℕ}, 1 ≤ m → P.ord ((abdonTorresPoly F m).eval z) = (2 ^ (m - 1) : ℤ) * P.ord z
  | 1, _ => by simp [abdonTorresPoly]
  | m + 2, _ => by
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have ih := ord_eval_abdonTorresPoly_of_ord_neg hz (Nat.le_add_left 1 m)
      have hm_neg : (2 ^ m : ℤ) * P.ord z < 0 := mul_neg_of_pos_of_neg (by positivity) hz
      rw [show m + 1 - 1 = m by omega] at ih
      have h10 : (abdonTorresPoly F (m + 1)).eval z ≠ 0 := fun h0 ↦ by
        rw [h0, P.ord_zero] at ih; exact hm_neg.ne ih.symm
      have hlt : P.ord (z ^ (2 ^ (m + 1))) < P.ord ((abdonTorresPoly F (m + 1)).eval z) := by
        rw [ih, P.ord_pow, pow_succ]; push_cast; linarith
      rw [abdonTorresPoly_succ, eval_add, eval_X_pow, show m + 2 - 1 = m + 1 by omega,
        P.ord_add_eq_min_of_ord_ne h10 (pow_ne_zero _ hz0) hlt.ne', min_eq_right hlt.le, P.ord_pow]
      push_cast; rfl

/-- At any pole `P` of `x`, $2^{n-1} \mathrm{ord}_P(y) = (2^n + 1) \mathrm{ord}_P(x)$. -/
theorem mul_ord_y_eq {P : Place k F} (hP : P.ord x < 0) :
    (2 ^ (n - 1) : ℤ) * P.ord y = (2 ^ n + 1 : ℤ) * P.ord x := by
  have hrhs : P.ord ((abdonTorresPoly F n).eval y) = (2 ^ n + 1 : ℤ) * P.ord x := by
    rw [h.eval_equation, P.ord_pow]; push_cast; ring
  have hy : P.ord y < 0 := by
    by_contra! hy'
    have hy_mem := P.mem_integers_iff_ord_nonneg.mpr hy'
    have hmem : (abdonTorresPoly F n).eval y ∈ P.integers := by
      rw [eval_abdonTorresPoly]; exact sum_mem fun j _ ↦ pow_mem hy_mem _
    have := P.mem_integers_iff_ord_nonneg.mp hmem
    nlinarith [show (0 : ℤ) < 2 ^ n + 1 by positivity]
  rw [← ord_eval_abdonTorresPoly_of_ord_neg hy h.one_le, hrhs]

private theorem isCoprime_two_pow_pred_succ : IsCoprime (2 ^ (n - 1) : ℤ) (2 ^ n + 1 : ℤ) := by
  have h2n : (2 ^ n : ℤ) = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; simp [pow_succ, mul_comm]
  exact ⟨-2, 1, by linarith⟩

/-- **Extension degree**: $[F : k(x)] = 2^{n-1}$. -/
theorem finrank_adjoin_x : Module.finrank k⟮x⟯ F = 2 ^ (n - 1) := by
  classical
  have hF := h.isFunctionField; have := h.finiteDimensional_adjoin_x
  have hdeg := Divisor.degree_poles hF (Units.mk0 x h.transcendental_x.ne_zero) h.transcendental_x
  rw [Units.val_mk0] at hdeg
  have hdvd : (2 ^ (n - 1) : ℤ) ∣ (Module.finrank k⟮x⟯ F : ℤ) := by
    rw [← hdeg, Divisor.degree_apply]
    refine Finset.dvd_sum fun P _ ↦ Dvd.dvd.mul_right ?_ _
    rw [← WeilDivisor.coeff, Divisor.coeff_poles, Units.val_mk0]
    by_cases hP : P.ord x < 0
    · rw [max_eq_left (by omega), dvd_neg]
      exact h.isCoprime_two_pow_pred_succ.dvd_of_dvd_mul_left ⟨P.ord y, (h.mul_ord_y_eq hP).symm⟩
    · rw [max_eq_right (by omega)]; exact dvd_zero _
  have hge : 2 ^ (n - 1) ≤ Module.finrank k⟮x⟯ F :=
    Nat.le_of_dvd Module.finrank_pos (by exact_mod_cast hdvd)
  have hle : Module.finrank k⟮x⟯ F ≤ 2 ^ (n - 1) := by
    rw [← IntermediateField.finrank_top', ← h.adjoin_adjoin_eq_top,
      IntermediateField.adjoin.finrank h.isIntegral_adjoin_x,
      ← natDegree_abdonTorresPoly_sub_C (R := k⟮x⟯) h.one_le
        (IntermediateField.AdjoinSimple.gen k x ^ (2 ^ n + 1))]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ h.aeval_poly)
      (monic_abdonTorresPoly_sub_C h.one_le _).ne_zero
  omega

theorem minpoly_adjoin_x :
    minpoly k⟮x⟯ y =
      abdonTorresPoly k⟮x⟯ n - C (IntermediateField.AdjoinSimple.gen k x ^ (2 ^ n + 1)) := by
  have hint := h.isIntegral_adjoin_x
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_abdonTorresPoly_sub_C h.one_le _) (minpoly.dvd _ _ h.aeval_poly) ?_).symm
  rw [natDegree_abdonTorresPoly_sub_C h.one_le, ← IntermediateField.adjoin.finrank hint,
    h.adjoin_adjoin_eq_top, IntermediateField.finrank_top', h.finrank_adjoin_x]

/-! ### 3. Ramification, Different Exponent, and Genus -/

/-- The `k`-algebra equivalence `RatFunc k ≃ₐ[k] k⟮x⟯` sending `RatFunc.X` to `x`. -/
noncomputable def ratFuncEquiv : RatFunc k ≃ₐ[k] k⟮x⟯ :=
  RatFunc.algEquivOfTranscendental x h.transcendental_x

/-- The infinity place of `k⟮x⟯` corresponding to `Place.infty k`. -/
noncomputable def baseInftyPlace : Place k k⟮x⟯ :=
  Place.mapEquiv h.ratFuncEquiv (Place.infty k)

/-- The finite degree-$1$ place of `k⟮x⟯` at $x = a$. -/
noncomputable def baseAffinePlace (a : k) : Place k k⟮x⟯ :=
  Place.mapEquiv h.ratFuncEquiv (Place.adicOfIrreducible (irreducible_X_sub_C a))

@[simp] theorem degree_baseInftyPlace : h.baseInftyPlace.degree = 1 := by
  rw [baseInftyPlace, Place.mapEquiv_eq_equivOfRingEquiv, Place.degree_equivOfRingEquiv,
    Place.degree_infty]

@[simp] theorem degree_baseAffinePlace (a : k) : (h.baseAffinePlace a).degree = 1 := by
  rw [baseAffinePlace, Place.mapEquiv_eq_equivOfRingEquiv, Place.degree_equivOfRingEquiv,
    Place.degree_adicOfIrreducible_X_sub_C]

private theorem symm_ratFuncEquiv_gen :
    h.ratFuncEquiv.symm (IntermediateField.AdjoinSimple.gen k x) = RatFunc.X := by
  apply h.ratFuncEquiv.injective; rw [AlgEquiv.apply_symm_apply]
  exact (Subtype.ext (RatFunc.algEquivOfTranscendental_X x h.transcendental_x)).symm

private theorem ord_mapEquiv_ratFuncEquiv (Q : Place k (RatFunc k)) (f : k⟮x⟯) :
    (Place.mapEquiv h.ratFuncEquiv Q).ord f = Q.ord (h.ratFuncEquiv.symm f) := by
  rw [Place.mapEquiv_eq_equivOfRingEquiv, Place.ord_equivOfRingEquiv]; rfl

@[simp] theorem ord_baseInftyPlace_gen :
    h.baseInftyPlace.ord (IntermediateField.AdjoinSimple.gen k x) = -1 := by
  rw [baseInftyPlace, h.ord_mapEquiv_ratFuncEquiv, h.symm_ratFuncEquiv_gen, Place.ord_infty,
    RatFunc.intDegree_X]

@[simp] theorem ord_baseAffinePlace_gen_sub_C (a : k) :
    (h.baseAffinePlace a).ord (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) =
      1 := by
  rw [baseAffinePlace, h.ord_mapEquiv_ratFuncEquiv, map_sub, h.symm_ratFuncEquiv_gen,
    AlgEquiv.commutes, RatFunc.algebraMap_eq_C, Place.ord_adicOfIrreducible_X_sub_C_self]

theorem baseAffinePlace_ne_baseInftyPlace (a : k) : h.baseAffinePlace a ≠ h.baseInftyPlace := by
  intro heq
  have h1 := congrArg (·.ord (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a)) heq
  rw [h.ord_baseAffinePlace_gen_sub_C, baseInftyPlace, h.ord_mapEquiv_ratFuncEquiv, map_sub,
    h.symm_ratFuncEquiv_gen, AlgEquiv.commutes, RatFunc.algebraMap_eq_C, Place.ord_infty,
    ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.intDegree_polynomial,
    natDegree_X_sub_C] at h1
  omega

private theorem gen_mem_integers_of_ne_baseInftyPlace {P₀ : Place k k⟮x⟯}
    (hP₀ : P₀ ≠ h.baseInftyPlace) :
    IntermediateField.AdjoinSimple.gen k x ∈ P₀.integers := by
  set Q₀ := (Place.mapEquiv h.ratFuncEquiv).symm P₀
  have hQ₀ : Q₀ ≠ Place.infty k := fun h0 ↦ hP₀ <| by
    rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀]; exact congrArg _ h0
  have hX : 0 ≤ Q₀.ord RatFunc.X := (Place.mem_integers_iff_ord_nonneg _).mp
    (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ₀))
  rw [Place.mem_integers_iff_ord_nonneg, ← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀,
    h.ord_mapEquiv_ratFuncEquiv, h.symm_ratFuncEquiv_gen]
  exact hX

private theorem ord_gen_sub_C_eq_zero_of_ne {P₀ : Place k k⟮x⟯} (hinf : P₀ ≠ h.baseInftyPlace)
    {a : k} (ha : P₀ ≠ h.baseAffinePlace a) :
    P₀.ord (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) = 0 := by
  set Q₀ := (Place.mapEquiv h.ratFuncEquiv).symm P₀
  have hQinf : Q₀ ≠ Place.infty k := fun h0 ↦ hinf <| by
    rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀]; exact congrArg _ h0
  have hQa : Q₀ ≠ Place.adicOfIrreducible (irreducible_X_sub_C a) := fun h0 ↦ ha <| by
    rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀]; exact congrArg _ h0
  rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀, h.ord_mapEquiv_ratFuncEquiv,
    map_sub, h.symm_ratFuncEquiv_gen, AlgEquiv.commutes, RatFunc.algebraMap_eq_C]
  exact Place.ord_X_sub_C_eq_zero_of_ne a hQa hQinf

private theorem eq_baseInftyPlace_or_exists_baseAffinePlace {P₀ : Place k k⟮x⟯}
    (hdeg : P₀.degree = 1) : P₀ = h.baseInftyPlace ∨ ∃ a : k, P₀ = h.baseAffinePlace a := by
  set Q₀ := (Place.mapEquiv h.ratFuncEquiv).symm P₀
  have hQdeg : Q₀.degree = 1 := by
    have : (Place.mapEquiv h.ratFuncEquiv Q₀).degree = 1 := by
      rw [Equiv.apply_symm_apply]; exact hdeg
    rwa [Place.mapEquiv_eq_equivOfRingEquiv, Place.degree_equivOfRingEquiv] at this
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQdeg with h0 | ⟨a, ha⟩
  · refine Or.inl ?_
    rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀]; exact congrArg _ h0
  · refine Or.inr ⟨a, ?_⟩
    rw [← (Place.mapEquiv h.ratFuncEquiv).apply_symm_apply P₀]; exact congrArg _ ha

private theorem isTotallyRamified_of_restrict_eq_baseInftyPlace [Algebra.IsIntegral k⟮x⟯ F]
    {P : Place k F} (hP : P.restrict k k⟮x⟯ = h.baseInftyPlace) :
    Place.IsTotallyRamified k⟮x⟯ P := by
  let _ := h.finiteDimensional_adjoin_x
  have hordx : P.ord x = -(Place.ramificationIdx k⟮x⟯ P : ℤ) := by
    conv_lhs => rw [← IntermediateField.AdjoinSimple.algebraMap_gen k x]
    rw [Place.ord_algebraMap_restrict k k⟮x⟯ P, hP, h.ord_baseInftyPlace_gen, mul_neg_one]
  have hxneg : P.ord x < 0 :=
    hordx ▸ neg_neg_of_pos (Nat.cast_pos.mpr (Place.ramificationIdx_pos k⟮x⟯ P))
  have hrel := h.mul_ord_y_eq hxneg
  rw [hordx, mul_neg] at hrel
  have hdvd : (2 ^ (n - 1) : ℤ) ∣ (Place.ramificationIdx k⟮x⟯ P : ℤ) :=
    h.isCoprime_two_pow_pred_succ.dvd_of_dvd_mul_left ⟨-P.ord y, by linarith⟩
  have hge := Nat.le_of_dvd (Place.ramificationIdx_pos k⟮x⟯ P) (by exact_mod_cast hdvd)
  have hle : Place.ramificationIdx k⟮x⟯ P ≤ 2 ^ (n - 1) :=
    h.finrank_adjoin_x ▸ Place.ramificationIdx_le_finrank k⟮x⟯ P
  rw [Place.isTotallyRamified_iff, h.finrank_adjoin_x]; omega

private theorem exists_restrict_eq_baseInftyPlace :
    let _ := h.algebraIsIntegral_adjoin_x
    ∃ P : Place k F, P.restrict k k⟮x⟯ = h.baseInftyPlace := by
  let _ := h.finiteDimensional_adjoin_x
  exact Place.restrict_surjective_of_finiteDimensional h.transcendental_x.isFunctionField_adjoin
    h.isFunctionField h.baseInftyPlace

/-- The unique place $P_\infty$ of $F$ lying over the infinity place of `k⟮x⟯`. -/
noncomputable def inftyPlace : Place k F :=
  Classical.choose h.exists_restrict_eq_baseInftyPlace

@[simp] theorem restrict_inftyPlace [Algebra.IsIntegral k⟮x⟯ F] :
    h.inftyPlace.restrict k k⟮x⟯ = h.baseInftyPlace :=
  Classical.choose_spec h.exists_restrict_eq_baseInftyPlace

theorem isTotallyRamified_inftyPlace [Algebra.IsIntegral k⟮x⟯ F] :
    Place.IsTotallyRamified k⟮x⟯ h.inftyPlace :=
  h.isTotallyRamified_of_restrict_eq_baseInftyPlace h.restrict_inftyPlace

theorem eq_inftyPlace_iff_restrict [Algebra.IsIntegral k⟮x⟯ F] {P : Place k F} :
    P = h.inftyPlace ↔ P.restrict k k⟮x⟯ = h.baseInftyPlace := by
  let _ := h.finiteDimensional_adjoin_x
  exact ⟨fun hP ↦ hP ▸ h.restrict_inftyPlace, fun hP ↦ Place.eq_of_isTotallyRamified k k⟮x⟯
    h.isTotallyRamified_inftyPlace (hP.trans h.restrict_inftyPlace.symm)⟩

@[simp] theorem ramificationIdx_inftyPlace [Algebra.IsIntegral k⟮x⟯ F] :
    Place.ramificationIdx k⟮x⟯ h.inftyPlace = 2 ^ (n - 1) := by
  rw [← h.finrank_adjoin_x, ← Place.isTotallyRamified_iff]; exact h.isTotallyRamified_inftyPlace

@[simp] theorem relativeDegree_inftyPlace [Algebra.IsIntegral k⟮x⟯ F] :
    Place.relativeDegree k k⟮x⟯ h.inftyPlace = 1 := by
  let _ := h.finiteDimensional_adjoin_x
  exact Place.relativeDegree_eq_one_of_isTotallyRamified k k⟮x⟯ h.isTotallyRamified_inftyPlace

@[simp] theorem degree_inftyPlace : h.inftyPlace.degree = 1 := by
  let _ := h.finiteDimensional_adjoin_x
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯, h.restrict_inftyPlace,
    h.degree_baseInftyPlace, h.relativeDegree_inftyPlace, mul_one]

@[simp] theorem ord_inftyPlace_x : h.inftyPlace.ord x = -(2 ^ (n - 1) : ℤ) := by
  let _ := h.finiteDimensional_adjoin_x
  conv_lhs => arg 2; rw [← IntermediateField.AdjoinSimple.algebraMap_gen k x]
  rw [Place.ord_algebraMap_restrict k k⟮x⟯, h.restrict_inftyPlace, h.ord_baseInftyPlace_gen,
    h.ramificationIdx_inftyPlace, mul_neg_one]; rfl

@[simp] theorem ord_inftyPlace_y : h.inftyPlace.ord y = -((2 ^ n + 1 : ℕ) : ℤ) := by
  have hrel := h.mul_ord_y_eq (by rw [h.ord_inftyPlace_x]; exact neg_neg_of_pos (by positivity))
  rw [h.ord_inftyPlace_x] at hrel
  refine mul_left_cancel₀ (by positivity : (2 ^ (n - 1) : ℤ) ≠ 0) (by push_cast; linarith)

theorem ord_inftyPlace_sq_div_y : h.inftyPlace.ord (x ^ 2 / y) = 1 := by
  rw [h.inftyPlace.ord_div (pow_ne_zero 2 h.transcendental_x.ne_zero) h.transcendental_y.ne_zero,
    h.inftyPlace.ord_pow, h.ord_inftyPlace_x, h.ord_inftyPlace_y]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring

theorem isIntegrallyClosedIn : IsIntegrallyClosedIn k F := by
  let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  exact isIntegrallyClosedIn_of_isTotallyRamified h.transcendental_x.isIntegrallyClosedIn_adjoin
    h.isTotallyRamified_inftyPlace

theorem x_mem_integers_of_ne_inftyPlace {Q : Place k F} (hQ : Q ≠ h.inftyPlace) :
    x ∈ Q.integers := by
  let _ := h.finiteDimensional_adjoin_x
  have hgen := h.gen_mem_integers_of_ne_baseInftyPlace (mt h.eq_inftyPlace_iff_restrict.mpr hQ)
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen k x]
  exact (Place.mem_integers_restrict_iff k k⟮x⟯ Q _).mp hgen

theorem y_mem_integers_of_ne_inftyPlace {Q : Place k F} (hQ : Q ≠ h.inftyPlace) :
    y ∈ Q.integers := by
  by_contra hy
  rw [Q.mem_integers_iff_ord_nonneg, not_le] at hy
  have hord : Q.ord ((abdonTorresPoly F n).eval y) < 0 := by
    rw [ord_eval_abdonTorresPoly_of_ord_neg hy h.one_le]
    exact mul_neg_of_pos_of_neg (by positivity) hy
  rw [h.eval_equation] at hord
  have := Q.mem_integers_iff_ord_nonneg.mp
    (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQ) (2 ^ n + 1))
  omega

/-- Every place $Q \ne P_\infty$ has different exponent $0$ over `k⟮x⟯`. -/
theorem differentExponent_eq_zero_of_ne_inftyPlace [FiniteDimensional k⟮x⟯ F]
    [Algebra.IsSeparable k⟮x⟯ F] {Q : Place k F} (hQ : Q ≠ h.inftyPlace) :
    Place.differentExponent k k⟮x⟯ Q = 0 := by
  have := h.charP_adjoin_x
  have hgen := h.gen_mem_integers_of_ne_baseInftyPlace (mt h.eq_inftyPlace_iff_restrict.mpr hQ)
  refine Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one k k⟮x⟯
    h.adjoin_adjoin_eq_top (monic_abdonTorresPoly_sub_C h.one_le _) (fun i ↦ ?_) h.aeval_poly ?_
  · rw [coeff_sub, coeff_C]
    have hcoeff : ∀ m : ℕ, (abdonTorresPoly k⟮x⟯ m).coeff i ∈ (Q.restrict k k⟮x⟯).integers := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [abdonTorresPoly_succ, coeff_add, coeff_X_pow]
          exact add_mem ih (by split_ifs; exacts [one_mem _, zero_mem _])
    refine sub_mem (hcoeff n) (by split_ifs; exacts [pow_mem hgen _, zero_mem _])
  · rw [derivative_sub, derivative_abdonTorresPoly h.one_le, derivative_C, sub_zero, map_one,
      Valuation.map_one]

/-- Every place $Q \ne P_\infty$ is unramified over `k⟮x⟯`. -/
theorem ramificationIdx_eq_one_of_ne_inftyPlace [Algebra.IsIntegral k⟮x⟯ F]
    {Q : Place k F} (hQ : Q ≠ h.inftyPlace) : Place.ramificationIdx k⟮x⟯ Q = 1 := by
  let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  have hle := Place.ramificationIdx_le_differentExponent_add_one k k⟮x⟯ Q
  rw [h.differentExponent_eq_zero_of_ne_inftyPlace hQ, zero_add] at hle
  exact le_antisymm hle (Place.ramificationIdx_pos k⟮x⟯ Q)

/-- **Different exponent at $P_\infty$**: $d(P_\infty \mid \infty) = ((2^n)^2 - 4) / 2$. -/
theorem differentExponent_inftyPlace [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] :
    Place.differentExponent k k⟮x⟯ h.inftyPlace = ((2 ^ n) ^ 2 - 4) / 2 := by
  have := h.charP_adjoin_x; have := h.charP_top
  set m := 2 ^ (n - 1)
  have hm2 : 2 ≤ m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    simpa [m, pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)
  set z : F := x ^ 2 / y
  have hzord : h.inftyPlace.ord z = 1 := h.ord_inftyPlace_sq_div_y
  have hzint : IsIntegral (h.inftyPlace.restrict k k⟮x⟯).integers z :=
    (Place.isIntegral_iff_forall_restrict_eq_mem_integers h.isFunctionField
      (h.inftyPlace.restrict k k⟮x⟯)).mpr fun Q hQ ↦ by
      rw [Place.eq_of_isTotallyRamified k k⟮x⟯ h.isTotallyRamified_inftyPlace hQ]
      exact h.inftyPlace.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hd := Place.differentExponent_eq_ord_aeval_derivative_minpoly k k⟮x⟯
    (Place.algebra_adjoin_integralClosure_eq_top_of_isTotallyRamified k k⟮x⟯
      h.isTotallyRamified_inftyPlace (z := ⟨z, hzint⟩) hzord)
  change (Place.differentExponent k k⟮x⟯ h.inftyPlace : ℤ) =
    h.inftyPlace.ord (aeval z (derivative (minpoly k⟮x⟯ z))) at hd
  set gx := IntermediateField.AdjoinSimple.gen k x
  set φ : k⟮x⟯[X] :=
    X ^ m - ∑ j ∈ Finset.range n, C (gx ^ (2 ^ (j + 1)) * (gx ^ (2 ^ n + 1))⁻¹) * X ^ (m - 2 ^ j)
  have hsum_deg :
      (∑ j ∈ Finset.range n,
        C (gx ^ (2 ^ (j + 1)) * (gx ^ (2 ^ n + 1))⁻¹) * X ^ (m - 2 ^ j)).degree <
          (m : WithBot ℕ) :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j _ ↦
      (degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.sub_lt (by omega) (Nat.two_pow_pos j))))
  have hφ_monic : φ.Monic := by
    dsimp only [φ]; rw [sub_eq_add_neg]; exact monic_X_pow_add ((degree_neg _).trans_lt hsum_deg)
  have hφ_deg : φ.natDegree = m := by
    dsimp only [φ]; rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]; exact (degree_neg _).trans_lt hsum_deg
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hy0 : y ≠ 0 := h.transcendental_y.ne_zero
  have hφ_aeval : aeval z φ = 0 := by
    dsimp only [φ]; rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero]
    have hyz : y * z = x ^ 2 := mul_div_cancel₀ _ hy0
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        aeval z (C (gx ^ (2 ^ (j + 1)) * (gx ^ (2 ^ n + 1))⁻¹) * X ^ (m - 2 ^ j)) =
          (x ^ (2 ^ n + 1))⁻¹ * (y ^ (2 ^ j) * z ^ m) := by
      have hjle : 2 ^ j ≤ m :=
        Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
      rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_inv₀, map_pow, map_pow,
        IntermediateField.AdjoinSimple.algebraMap_gen,
        show z ^ m = z ^ (2 ^ j) * z ^ (m - 2 ^ j) by rw [← pow_add, Nat.add_sub_of_le hjle],
        ← mul_assoc (y ^ (2 ^ j)), ← mul_pow, hyz, ← pow_mul, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← eval_abdonTorresPoly,
      h.eval_equation, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have hminz : minpoly k⟮x⟯ z = φ := by
    have hintz : IsIntegral k⟮x⟯ z := Algebra.IsIntegral.isIntegral z
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintz) hφ_monic
      (minpoly.dvd _ _ hφ_aeval) ?_).symm
    rw [hφ_deg, ← IntermediateField.adjoin.finrank hintz,
      Place.adjoin_eq_top_of_isTotallyRamified_of_ord_eq_one k⟮x⟯ h.isTotallyRamified_inftyPlace
        hzord,
      IntermediateField.finrank_top', h.finrank_adjoin_x]
  have hder : derivative φ = C (gx ^ 2 * (gx ^ (2 ^ n + 1))⁻¹) * X ^ (m - 2) := by
    dsimp only [φ]; rw [derivative_sub, derivative_X_pow]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    have hm_eq : m = 2 * 2 ^ r := by
      dsimp only [m]; rw [show r + 2 - 1 = r + 1 by omega, pow_succ, mul_comm]
    have hm_zero : ((m : ℕ) : k⟮x⟯) = 0 := by
      rw [hm_eq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    rw [hm_zero, map_zero, zero_mul, zero_sub, ← derivative_neg, CharTwo.neg_eq,
      Finset.sum_range_succ', map_add, map_sum]
    have htail : ∑ i ∈ Finset.range (r + 1),
        derivative (C (gx ^ (2 ^ (i + 1 + 1)) * (gx ^ (2 ^ (r + 2) + 1))⁻¹) *
          X ^ (m - 2 ^ (i + 1))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [derivative_C_mul_X_pow]
      have hcast : ((m - 2 ^ (i + 1) : ℕ) : k⟮x⟯) = 0 := by
        rw [hm_eq, show 2 ^ (i + 1) = 2 * 2 ^ i by ring, ← Nat.mul_sub, Nat.cast_mul,
          CharP.cast_eq_zero, zero_mul]
      rw [hcast, mul_zero, map_zero, zero_mul]
    rw [htail, zero_add, pow_zero, pow_one, derivative_C_mul_X_pow]
    have hodd : ((m - 1 : ℕ) : k⟮x⟯) = 1 := by
      rw [show m - 1 = 2 * (2 ^ r - 1) + 1 by have := Nat.two_pow_pos r; omega,
        Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one]
    rw [hodd, mul_one]; rfl
  rw [hminz, hder, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_inv₀, map_pow, map_pow,
    IntermediateField.AdjoinSimple.algebraMap_gen,
    h.inftyPlace.ord_mul (mul_ne_zero (pow_ne_zero 2 hx0) (inv_ne_zero (pow_ne_zero _ hx0)))
      (pow_ne_zero _ (div_ne_zero (pow_ne_zero 2 hx0) hy0)),
    h.inftyPlace.ord_mul (pow_ne_zero 2 hx0) (inv_ne_zero (pow_ne_zero _ hx0)),
    h.inftyPlace.ord_inv, h.inftyPlace.ord_pow, h.inftyPlace.ord_pow, h.inftyPlace.ord_pow,
    h.ord_inftyPlace_x, hzord, mul_one, show (2 ^ (n - 1) : ℤ) = (m : ℤ) from rfl] at hd
  have h2n : 2 ^ n = 2 * m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hdiv : ((2 ^ n) ^ 2 - 4) / 2 = 2 * m ^ 2 - 2 := by
    have hsq : (2 ^ n) ^ 2 = 4 * m ^ 2 := by rw [h2n]; ring
    rw [hsq]; omega
  rw [hdiv]
  have hd' : (Place.differentExponent k k⟮x⟯ h.inftyPlace : ℤ) = ((2 * m ^ 2 - 2 : ℕ) : ℤ) := by
    rw [hd, h2n, Nat.cast_sub (by nlinarith : 2 ≤ 2 * m ^ 2), Nat.cast_sub hm2]; push_cast; ring
  exact_mod_cast hd'

/-- The different divisor of `F / k⟮x⟯` is $(((2^n)^2 - 4) / 2) P_\infty$. -/
theorem different_adjoin_x [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] :
    Divisor.different k F h.transcendental_x.isFunctionField_adjoin =
      ((((2 ^ n) ^ 2 - 4) / 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_different, WeilDivisor.coeff_zsmul]
  by_cases hQ : Q = h.inftyPlace
  · subst hQ; rw [WeilDivisor.coeff_ofPoint_self, mul_one, h.differentExponent_inftyPlace]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero,
      h.differentExponent_eq_zero_of_ne_inftyPlace hQ, Nat.cast_zero]

/-- **Genus formula**: $4 g(F) = 2^n (2^n - 2)$. -/
theorem four_mul_genus_eq : 4 * genus k F = 2 ^ n * (2 ^ n - 2) := by
  let _ := h.finiteDimensional_adjoin_x; let _ := h.isSeparable_adjoin_x
  have hF₀ := h.transcendental_x.isFunctionField_adjoin
  have hH := hurwitz_genus_formula hF₀ h.isFunctionField
    h.transcendental_x.isIntegrallyClosedIn_adjoin h.isIntegrallyClosedIn
  have hg₀ : genus k k⟮x⟯ = 0 := by
    rw [genus_eq_of_ringEquiv (RingEquiv.refl k) h.ratFuncEquiv.toRingEquiv
      (fun c ↦ h.ratFuncEquiv.commutes c), genus_ratFunc]
  have hdeg_diff : Divisor.degree (Divisor.different k F hF₀) =
      ((((2 ^ n) ^ 2 - 4) / 2 : ℕ) : ℤ) := by
    rw [h.different_adjoin_x, Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace]
    simp
  rw [Module.finrank_self, h.finrank_adjoin_x, hg₀, hdeg_diff] at hH
  set m := 2 ^ (n - 1)
  have hm2 : 2 ≤ m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
    simpa [m, pow_add] using Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)
  have h2n : 2 ^ n = 2 * m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    dsimp only [m]; rw [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hdiv : ((2 ^ n) ^ 2 - 4) / 2 = 2 * m ^ 2 - 2 := by
    have hsq : (2 ^ n) ^ 2 = 4 * m ^ 2 := by rw [h2n]; ring
    rw [hsq]; omega
  rw [hdiv, Nat.cast_sub (by nlinarith : 2 ≤ 2 * m ^ 2)] at hH
  push_cast at hH
  have hg_nat : genus k F = m * (m - 1) := by
    have : (genus k F : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; linarith
    exact_mod_cast this
  rw [hg_nat, h2n]
  zify [show 1 ≤ m by omega, show 2 ≤ 2 * m by omega]; ring

/-- **Genus of the Abdón–Torres function field**: $g(F) = 2^n (2^n - 2) / 4$. -/
theorem genus_eq : genus k F = 2 ^ n * (2 ^ n - 2) / 4 := by
  have := h.four_mul_genus_eq; omega

end IsAbdonTorresCoordinates

/-! ### 4. Realization Inside the Hermitian Function Field and Existence -/

/-- The involution $\sigma(u) = u$, $\sigma(v) = v + 1$ of a Hermitian function field
$v^{2^n} + v = u^{2^n + 1}$ in characteristic $2$. -/
noncomputable def hermitianInvolution {k H : Type*} [Field k] [CharP k 2] [Field H] [Algebra k H]
    {n : ℕ} (hn : 1 ≤ n) {u v : H} (hH : IsHermitianCoordinates k (2 ^ n) u v) : H ≃ₐ[k] H :=
  hH.translation (p := 2) (n := n) (Nat.one_lt_two_pow (by omega)) (zero_pow (by positivity))
    (by rw [one_pow, CharTwo.add_self_eq_zero, zero_pow (by positivity)])

@[simp] theorem hermitianInvolution_apply_u {k H : Type*} [Field k] [CharP k 2] [Field H]
    [Algebra k H] {n : ℕ} (hn : 1 ≤ n) {u v : H} (hH : IsHermitianCoordinates k (2 ^ n) u v) :
    hermitianInvolution hn hH u = u := by simp [hermitianInvolution]

@[simp] theorem hermitianInvolution_apply_v {k H : Type*} [Field k] [CharP k 2] [Field H]
    [Algebra k H] {n : ℕ} (hn : 1 ≤ n) {u v : H} (hH : IsHermitianCoordinates k (2 ^ n) u v) :
    hermitianInvolution hn hH v = v + 1 := by
  simp [hermitianInvolution, zero_pow (Nat.two_pow_pos n).ne']

/-- **Realization as a fixed subfield of the Hermitian function field**: for any Hermitian function
field $H = k(u, v)$ with $v^{2^n} + v = u^{2^n + 1}$ ($n \ge 2$, $\mathrm{char}(k) = 2$), the fixed
subfield $H^{\langle \sigma \rangle}$ under $\sigma(u) = u$, $\sigma(v) = v + 1$ has Abdón–Torres
coordinates $(u, v^2 + v)$. -/
theorem hermitianFixedField_isAbdonTorresCoordinates {k H : Type*} [Field k] [CharP k 2]
    [Field H] [Algebra k H] {n : ℕ} (hn : 2 ≤ n) {u v : H}
    (hH : IsHermitianCoordinates k (2 ^ n) u v) :
    ∃ (hu : u ∈ IntermediateField.fixedField (Subgroup.zpowers
          (hermitianInvolution (Nat.one_le_of_lt hn) hH)))
      (hy : v ^ 2 + v ∈ IntermediateField.fixedField (Subgroup.zpowers
          (hermitianInvolution (Nat.one_le_of_lt hn) hH))),
      IsAbdonTorresCoordinates k n
        (⟨u, hu⟩ : IntermediateField.fixedField
          (Subgroup.zpowers (hermitianInvolution (Nat.one_le_of_lt hn) hH)))
        (⟨v ^ 2 + v, hy⟩ : IntermediateField.fixedField
          (Subgroup.zpowers (hermitianInvolution (Nat.one_le_of_lt hn) hH))) := by
  have := charP_of_injective_algebraMap (algebraMap k H).injective 2
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  set σ := hermitianInvolution hn1 hH
  set G := Subgroup.zpowers σ
  set Y₂ := IntermediateField.fixedField G
  have hσ_sq : σ ^ 2 = 1 := by
    rw [sq]; refine IntermediateField.algEquiv_ext_of_adjoin_eq_top hH.adjoin_eq_top ?_
    rintro z (rfl | rfl)
    · simp [σ]
    · simp [σ, add_assoc, CharTwo.add_self_eq_zero]
  have hord : orderOf σ = 2 :=
    orderOf_eq_prime hσ_sq fun h1 ↦ by simpa [σ] using congrArg (· v) h1
  have hmem_of_fix {z : H} (hz : σ z = z) : z ∈ Y₂ := fun ⟨_, hg⟩ ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (σ ^ m) z = z; rw [← zpow_mod_orderOf, hord]
    rcases Int.emod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]
    · simp [h1, hz]
  have hu : u ∈ Y₂ := hmem_of_fix (hermitianInvolution_apply_u hn1 hH)
  have hy : v ^ 2 + v ∈ Y₂ := hmem_of_fix (by
    rw [map_add, map_pow, hermitianInvolution_apply_v, add_pow_expChar _ _ 2, one_pow,
      add_add_add_comm, CharTwo.add_self_eq_zero, add_zero])
  refine ⟨hu, hy, hn, inferInstance, fun halg ↦ hH.transcendental_x
    ((isAlgebraic_algHom_iff Y₂.val Y₂.val.injective).mpr halg), ?_, ?_⟩
  · set x₀ : Y₂ := ⟨u, hu⟩; set y₀ : Y₂ := ⟨v ^ 2 + v, hy⟩
    set E := k⟮x₀, y₀⟯.map Y₂.val
    suffices hEY : E = Y₂ by
      apply IntermediateField.map_injective Y₂.val
      change E = IntermediateField.map Y₂.val ⊤
      rw [hEY, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    have hEY_le : E ≤ Y₂ := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := (IntermediateField.mem_map k⟮x₀, y₀⟯).mp hz; exact w.2
    have huE : u ∈ E := (IntermediateField.mem_map k⟮x₀, y₀⟯).mpr
      ⟨x₀, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
    have hyE : v ^ 2 + v ∈ E := (IntermediateField.mem_map k⟮x₀, y₀⟯).mpr
      ⟨y₀, IntermediateField.subset_adjoin k _ (by simp), rfl⟩
    have hEv_top : E⟮v⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| eq_top_iff.mpr <| by
      rw [← hH.adjoin_eq_top, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact IntermediateField.algebraMap_mem E⟮v⟯ ⟨z, huE⟩
      · rw [Set.mem_singleton_iff.mp hz]; exact IntermediateField.mem_adjoin_simple_self E v
    have hpol_monic : (X ^ 2 + X - C (⟨v ^ 2 + v, hyE⟩ : E) : E[X]).Monic := by
      rw [add_sub_assoc]; exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by norm_num))
    have hpol_deg : (X ^ 2 + X - C (⟨v ^ 2 + v, hyE⟩ : E) : E[X]).natDegree = 2 := by
      rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
      rw [degree_X_pow]; exact (degree_X_sub_C_le _).trans_lt (by norm_num)
    have hv_int : IsIntegral E v := ⟨_, hpol_monic, by simp⟩
    have : FiniteDimensional E H := by
      have := IntermediateField.adjoin.finiteDimensional hv_int
      rw [hEv_top] at this; exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    have hEH_le : Module.finrank E H ≤ 2 := by
      rw [← IntermediateField.finrank_top', ← hEv_top, IntermediateField.adjoin.finrank hv_int,
        ← hpol_deg]
      exact natDegree_le_of_dvd (minpoly.dvd E v (by simp)) hpol_monic.ne_zero
    have hcardG : Nat.card G = 2 := by rw [Nat.card_zpowers, hord]
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype G := Fintype.ofFinite G
    have hY₂H : Module.finrank Y₂ H = 2 :=
      (FixedPoints.finrank_eq_card G H).trans (by rw [← Nat.card_eq_fintype_card, hcardG])
    let _ : Algebra E Y₂ := (IntermediateField.inclusion hEY_le).toRingHom.toAlgebra
    have : IsScalarTower E Y₂ H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional E Y₂ := FiniteDimensional.left E Y₂ H
    have : Module.Free E Y₂ := Module.Free.of_divisionRing E Y₂
    have hmul := Module.finrank_mul_finrank E Y₂ H
    rw [hY₂H] at hmul
    have hpos : 0 < Module.finrank E Y₂ := Module.finrank_pos
    exact IntermediateField.eq_of_le_of_finrank_eq' hEY_le (by omega)
  · apply Y₂.val.injective
    simp only [aeval_abdonTorresPoly, map_sum, map_pow]
    rw [← eval_abdonTorresPoly]
    exact (eval_abdonTorresPoly_sq_add_self hn1 v).trans hH.equation

universe u in
/-- **Existence of the Abdón–Torres function field**: over every field `k` of characteristic $2$
and for every $n \ge 2$, there exists a field extension `F / k` with Abdón–Torres coordinates. -/
theorem exists_isAbdonTorresCoordinates (k : Type u) [Field k] [CharP k 2] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      ∃ x y : F, IsAbdonTorresCoordinates k n x y := by
  obtain ⟨H, _, _, u, v, hH⟩ :=
    exists_isHermitianCoordinates k (q := 2 ^ n) (Nat.one_lt_two_pow (by omega))
  obtain ⟨hu, hy, hAT⟩ := hermitianFixedField_isAbdonTorresCoordinates hn hH
  exact ⟨IntermediateField.fixedField
    (Subgroup.zpowers (hermitianInvolution (Nat.one_le_of_lt hn) hH)),
    inferInstance, inferInstance, ⟨u, hu⟩, ⟨v ^ 2 + v, hy⟩, hAT⟩

/-! ### 5. Affine Rational Places, Hasse–Weil Maximality, and Principal Divisors -/

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

private theorem exists_affinePlace {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    let _ := h.algebraIsIntegral_adjoin_x
    ∃ P : Place k F, P.restrict k k⟮x⟯ = h.baseAffinePlace a ∧
      P.valuation (y - algebraMap k F b) < 1 := by
  let _ := h.finiteDimensional_adjoin_x
  set P₀ := h.baseAffinePlace a
  set gxInt : P₀.integers := ⟨IntermediateField.AdjoinSimple.gen k x,
    h.gen_mem_integers_of_ne_baseInftyPlace (h.baseAffinePlace_ne_baseInftyPlace a)⟩
  set φ : P₀.integers[X] := abdonTorresPoly P₀.integers n - C (gxInt ^ (2 ^ n + 1))
  have hmin : φ.map (algebraMap P₀.integers k⟮x⟯) = minpoly k⟮x⟯ y := by
    rw [h.minpoly_adjoin_x]; simp [φ, gxInt, Polynomial.map_sub]
  have hres_gx : IsLocalRing.residue P₀.integers gxInt = algebraMap k P₀.ResidueField a := by
    rw [IsScalarTower.algebraMap_apply k P₀.integers P₀.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
      P₀.residue_eq_zero_iff_valuation_lt_one]
    change P₀.valuation (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) < 1
    have hne : IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a ≠ 0 := fun h0 ↦ by
      have := congrArg (algebraMap k⟮x⟯ F) (sub_eq_zero.mp h0)
      rw [IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply] at this
      exact h.transcendental_x (this ▸ isAlgebraic_algebraMap a)
    rw [P₀.valuation_eq_exp_neg_ord hne, h.ord_baseAffinePlace_gen_sub_C, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]; omega
  set g : P₀.integers[X] := X - C (algebraMap k P₀.integers b)
  have hg_map : g.map (IsLocalRing.residue P₀.integers) =
      X - C (algebraMap k P₀.ResidueField b) := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      IsScalarTower.algebraMap_apply k P₀.integers P₀.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  have hdvd : g.map (IsLocalRing.residue P₀.integers) ∣
      φ.map (IsLocalRing.residue P₀.integers) := by
    rw [hg_map, show φ.map (IsLocalRing.residue P₀.integers) =
        (abdonTorresPoly k n - C (a ^ (2 ^ n + 1))).map (algebraMap k P₀.ResidueField) by
        simp [φ, Polynomial.map_sub, hres_gx],
      ← Polynomial.map_C, ← Polynomial.map_X (algebraMap k P₀.ResidueField), ← Polynomial.map_sub]
    exact Polynomial.map_dvd _ (dvd_iff_isRoot.mpr (by simp [IsRoot.def, hb]))
  obtain ⟨P, hP, hv, -⟩ := Place.exists_restrict_eq_of_irreducible_map_residue (k' := k)
    h.transcendental_x.isFunctionField_adjoin P₀ y hmin
    (hg_map ▸ irreducible_X_sub_C _) hdvd
  exact ⟨P, hP, by rwa [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hv⟩

/-- The affine place $P_{a,b}$ of $F$ associated to $(a, b) \in k^2$ with $h(b) = a^{2^n + 1}$. -/
noncomputable def affinePlace {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) : Place k F :=
  Classical.choose (h.exists_affinePlace hb)

@[simp] theorem restrict_affinePlace [Algebra.IsIntegral k⟮x⟯ F] {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).restrict k k⟮x⟯ = h.baseAffinePlace a :=
  (Classical.choose_spec (h.exists_affinePlace hb)).1

theorem valuation_affinePlace_y_sub_C_lt_one {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).valuation (y - algebraMap k F b) < 1 :=
  (Classical.choose_spec (h.exists_affinePlace hb)).2

theorem affinePlace_ne_inftyPlace {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    h.affinePlace hb ≠ h.inftyPlace := fun heq ↦ by
  let _ := h.finiteDimensional_adjoin_x
  have : (h.affinePlace hb).restrict k k⟮x⟯ = h.inftyPlace.restrict k k⟮x⟯ := by rw [heq]
  rw [h.restrict_affinePlace, h.restrict_inftyPlace] at this
  exact h.baseAffinePlace_ne_baseInftyPlace a this

@[simp] theorem ord_affinePlace_x_sub_C {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).ord (x - algebraMap k F a) = 1 := by
  let _ := h.finiteDimensional_adjoin_x
  conv_lhs => arg 2; rw [show x - algebraMap k F a =
    algebraMap k⟮x⟯ F (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) by
    rw [map_sub, IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]]
  rw [Place.ord_algebraMap_restrict k k⟮x⟯, h.restrict_affinePlace, h.ord_baseAffinePlace_gen_sub_C,
    h.ramificationIdx_eq_one_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb), Nat.cast_one,
    one_mul]

theorem valuation_affinePlace_x_sub_C_lt_one {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).valuation (x - algebraMap k F a) < 1 := by
  have hne : x - algebraMap k F a ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  rw [(h.affinePlace hb).valuation_eq_exp_neg_ord hne, h.ord_affinePlace_x_sub_C,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem one_le_ord_affinePlace_y_sub_C {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    1 ≤ (h.affinePlace hb).ord (y - algebraMap k F b) := by
  have hne : y - algebraMap k F b ≠ 0 := fun h0 ↦
    h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
  have hv := h.valuation_affinePlace_y_sub_C_lt_one hb
  rw [(h.affinePlace hb).valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero,
    WithZero.exp_lt_exp] at hv; omega

omit h in
private theorem eq_of_valuation_sub_lt_one {P : Place k F} {z : F} {c₁ c₂ : k}
    (h₁ : P.valuation (z - algebraMap k F c₁) < 1)
    (h₂ : P.valuation (z - algebraMap k F c₂) < 1) : c₁ = c₂ := by
  by_contra hne
  have hlt : P.valuation (algebraMap k F (c₂ - c₁)) < 1 :=
    (show algebraMap k F (c₂ - c₁) = (z - algebraMap k F c₁) - (z - algebraMap k F c₂) by
      rw [map_sub]; ring) ▸ Valuation.map_sub_lt _ h₁ h₂
  rw [P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap _)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hne)))] at hlt
  exact lt_irrefl _ hlt

/-- Distinct pairs $(a_1, b_1) \ne (a_2, b_2)$ determine distinct places $P_{a,b}$. -/
@[simp] theorem affinePlace_inj {a₁ b₁ a₂ b₂ : k}
    (hb₁ : (abdonTorresPoly k n).eval b₁ = a₁ ^ (2 ^ n + 1))
    (hb₂ : (abdonTorresPoly k n).eval b₂ = a₂ ^ (2 ^ n + 1)) :
    h.affinePlace hb₁ = h.affinePlace hb₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun heq ↦ ⟨eq_of_valuation_sub_lt_one (h.valuation_affinePlace_x_sub_C_lt_one hb₁)
      (heq ▸ h.valuation_affinePlace_x_sub_C_lt_one hb₂),
    eq_of_valuation_sub_lt_one (h.valuation_affinePlace_y_sub_C_lt_one hb₁)
      (heq ▸ h.valuation_affinePlace_y_sub_C_lt_one hb₂)⟩,
   fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

private theorem ord_inftyPlace_sub_C {z : F} (hz : h.inftyPlace.ord z < 0) (c : k) :
    h.inftyPlace.ord (z - algebraMap k F c) = h.inftyPlace.ord z := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hca_ord : h.inftyPlace.ord (algebraMap k F c) = 0 :=
      h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap c)
    rw [sub_eq_add_neg, h.inftyPlace.ord_add_eq_min_of_ord_ne hz0
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hc0))
      (by rw [h.inftyPlace.ord_neg, hca_ord]; exact hz.ne),
      h.inftyPlace.ord_neg, hca_ord, min_eq_left hz.le]

omit h in
private theorem coeff_finset_sum {ι X : Type*} (s : Finset ι)
    (d : ι → WeilDivisor X) (x : X) : (∑ i ∈ s, d i).coeff x = ∑ i ∈ s, (d i).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, Finset.sum_insert hnot,
      WeilDivisor.coeff_add, ih]

section FiniteFieldPlaces

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

theorem restrict_eq_baseAffinePlace_iff [Algebra.IsIntegral k⟮x⟯ F] {a : k} {P : Place k F} :
    P.restrict k k⟮x⟯ = h.baseAffinePlace a ↔
      ∃ (b : k) (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)), P = h.affinePlace hb := by
  let _ := h.finiteDimensional_adjoin_x; have := h.char_two
  refine ⟨fun hP ↦ ?_, fun ⟨_, hb, hP⟩ ↦ hP ▸ h.restrict_affinePlace hb⟩
  let R : {b : k // b ∈ abdonTorresFiber k n (a ^ (2 ^ n + 1))} → Place k F :=
    fun u ↦ h.affinePlace (mem_abdonTorresFiber.mp u.2)
  have himg := Place.image_eq_setOf_restrict_eq (k := k) (k' := k) (F := k⟮x⟯) (F' := F)
    (P := h.baseAffinePlace a) (s := Finset.univ) R
    (fun u _ ↦ h.restrict_affinePlace (mem_abdonTorresFiber.mp u.2))
    (fun _ _ _ _ heq ↦ Subtype.ext ((h.affinePlace_inj _ _).mp heq).2)
    (by rw [Finset.card_univ, Fintype.card_coe, card_abdonTorresFiber_pow h.one_le hk a,
      h.finrank_adjoin_x])
  have hmem : P ∈ {P' : Place k F | P'.restrict k k⟮x⟯ = h.baseAffinePlace a} := hP
  rw [← himg] at hmem
  obtain ⟨⟨b, hb⟩, -, rfl⟩ := hmem
  exact ⟨b, mem_abdonTorresFiber.mp hb, rfl⟩

/-- Over $\mathbb{F}_{(2^n)^2}$, every affine place $P_{a,b}$ is rational ($\deg P_{a,b} = 1$). -/
@[simp] theorem degree_affinePlace {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) : (h.affinePlace hb).degree = 1 := by
  classical
  let _ := h.finiteDimensional_adjoin_x; have := h.char_two
  set T := (abdonTorresFiber k n (a ^ (2 ^ n + 1))).attach
  let R : {c : k // c ∈ abdonTorresFiber k n (a ^ (2 ^ n + 1))} → Place k F :=
    fun u ↦ h.affinePlace (mem_abdonTorresFiber.mp u.2)
  have hRinj : Function.Injective R := fun _ _ heq ↦ Subtype.ext ((h.affinePlace_inj _ _).mp heq).2
  have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k k⟮x⟯ (h.baseAffinePlace a)
    (T.map ⟨R, hRinj⟩) fun P' hP' ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hP'
      exact h.restrict_affinePlace (mem_abdonTorresFiber.mp u.2)
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk] at hle
  have hT : T.card = 2 ^ (n - 1) :=
    Finset.card_attach.trans (card_abdonTorresFiber_pow h.one_le hk a)
  rw [h.finrank_adjoin_x, ← hT] at hle
  have h1le (u : {c : k // c ∈ abdonTorresFiber k n (a ^ (2 ^ n + 1))}) :
      1 ≤ Place.ramificationIdx k⟮x⟯ (R u) * Place.relativeDegree k k⟮x⟯ (R u) := by
    simpa using Nat.mul_le_mul (Place.ramificationIdx_pos k⟮x⟯ (R u))
      (Place.one_le_relativeDegree k k⟮x⟯ (R u))
  have heq := (Finset.sum_eq_sum_iff_of_le (s := T) fun u _ ↦ h1le u).mp
    (le_antisymm (by simpa using Finset.sum_le_sum fun u (_ : u ∈ T) ↦ h1le u) (by simpa using hle))
  have hu₀ := heq ⟨b, mem_abdonTorresFiber.mpr hb⟩ (Finset.mem_attach _ _)
  rw [h.ramificationIdx_eq_one_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb), one_mul] at hu₀
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯, h.restrict_affinePlace,
    h.degree_baseAffinePlace, ← hu₀, mul_one]

@[simp] theorem evalAtRational_affinePlace_x {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb)
      ⟨x, h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)⟩ = a :=
  (Place.evalAtRational_eq_iff_valuation_sub_lt_one _ _ a).mpr
    (h.valuation_affinePlace_x_sub_C_lt_one hb)

@[simp] theorem evalAtRational_affinePlace_y {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb)
      ⟨y, h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)⟩ = b :=
  (Place.evalAtRational_eq_iff_valuation_sub_lt_one _ _ b).mpr
    (h.valuation_affinePlace_y_sub_C_lt_one hb)

/-- **Classification of rational places**: every degree-$1$ place of `F` over $\mathbb{F}_{(2^n)^2}$
is either `h.inftyPlace` or `h.affinePlace hb` for $(a, b)$ with $h(b) = a^{2^n + 1}$. -/
theorem eq_inftyPlace_or_exists_affinePlace {P : Place k F} (hP : P.degree = 1) :
    P = h.inftyPlace ∨
      ∃ (a b : k) (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)), P = h.affinePlace hb := by
  let _ := h.finiteDimensional_adjoin_x
  have hdeg := Nat.eq_one_of_mul_eq_one_right
    ((Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ P).symm.trans hP)
  rcases h.eq_baseInftyPlace_or_exists_baseAffinePlace hdeg with hinf | ⟨a, ha⟩
  · exact Or.inl (h.eq_inftyPlace_iff_restrict.mpr hinf)
  · obtain ⟨b, hb, hp⟩ := (h.restrict_eq_baseAffinePlace_iff hk).mp ha
    exact Or.inr ⟨a, b, hb, hp⟩

theorem eq_affinePlace_of_valuation_lt_one {P : Place k F} {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1))
    (hxP : P.valuation (x - algebraMap k F a) < 1)
    (hyP : P.valuation (y - algebraMap k F b) < 1) : P = h.affinePlace hb := by
  let _ := h.finiteDimensional_adjoin_x
  have hne0 : x - algebraMap k F a ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  have hxP_ord : 0 < P.ord (x - algebraMap k F a) := by
    rw [P.valuation_eq_exp_neg_ord hne0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hxP; omega
  have hne_inf : P ≠ h.inftyPlace := by
    rintro rfl
    rw [h.ord_inftyPlace_sub_C (by rw [h.ord_inftyPlace_x]; exact neg_neg_of_pos (by positivity)),
      h.ord_inftyPlace_x] at hxP_ord
    exact not_lt_of_ge hxP_ord.le (neg_neg_of_pos (by positivity))
  have hpos : 0 < (P.restrict k k⟮x⟯).ord
      (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) := by
    rwa [← Place.ord_algebraMap_pos_iff k k⟮x⟯ P, map_sub,
      IntermediateField.AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have hres : P.restrict k k⟮x⟯ = h.baseAffinePlace a := by
    by_contra hnea
    exact hpos.ne'
      (h.ord_gen_sub_C_eq_zero_of_ne (mt h.eq_inftyPlace_iff_restrict.mpr hne_inf) hnea)
  obtain ⟨b', hb', hPb'⟩ := (h.restrict_eq_baseAffinePlace_iff hk).mp hres
  have hbb' : b = b' := eq_of_valuation_sub_lt_one (hPb' ▸ hyP)
    (h.valuation_affinePlace_y_sub_C_lt_one hb')
  subst hbb'; exact hPb'

/-- **Number of rational places**: $N(F) = 1 + (2^n)^3 / 2$. -/
theorem rationalPlaceCard_eq : rationalPlaceCard h.isFunctionField = 1 + (2 ^ n) ^ 3 / 2 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k; have := h.char_two
  set S : Finset (k × k) := Finset.univ.filter fun p ↦
    (abdonTorresPoly k n).eval p.2 = p.1 ^ (2 ^ n + 1)
  have hScard : S.card = (2 ^ n) ^ 3 / 2 := by
    have hbij : S = Finset.univ.biUnion fun a : k ↦
        (abdonTorresFiber k n (a ^ (2 ^ n + 1))).image fun b ↦ (a, b) := by ext ⟨a, b⟩; simp [S]
    rw [hbij, Finset.card_biUnion fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm]
    have hterm (a : k) :
        ((abdonTorresFiber k n (a ^ (2 ^ n + 1))).image fun b ↦ (a, b)).card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injective _ fun _ _ hpair ↦ (Prod.mk.inj hpair).2,
        card_abdonTorresFiber_pow h.one_le hk a]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hk, smul_eq_mul]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    rw [Nat.add_sub_cancel, show (2 ^ (m + 1)) ^ 2 * 2 ^ m = 4 * (2 ^ m) ^ 3 by ring,
      show (2 ^ (m + 1)) ^ 3 = 8 * (2 ^ m) ^ 3 by ring]
    omega
  let φ : {p : k × k // p ∈ S} → Place k F := fun u ↦ h.affinePlace (Finset.mem_filter.mp u.2).2
  have hφ_inj : Function.Injective φ := fun _ _ heq ↦ by
    obtain ⟨ha, hb⟩ := (h.affinePlace_inj _ _).mp heq; exact Subtype.ext (Prod.ext ha hb)
  set R : Finset (Place k F) := insert h.inftyPlace (S.attach.map ⟨φ, hφ_inj⟩)
  have hinf : h.inftyPlace ∉ S.attach.map ⟨φ, hφ_inj⟩ := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists,
      Function.Embedding.coeFn_mk]
    exact fun _ ↦ h.affinePlace_ne_inftyPlace _
  have hR_set : (R : Set (Place k F)) = {P : Place k F | P.degree = 1} := by
    ext P
    simp only [R, Finset.coe_insert, Finset.coe_map, Finset.coe_attach,
      Function.Embedding.coeFn_mk, Set.image_univ, Set.mem_insert_iff, Set.mem_range,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun hdeg ↦ ?_⟩
    · rintro (rfl | ⟨u, rfl⟩); exacts [h.degree_inftyPlace, h.degree_affinePlace hk _]
    · rcases h.eq_inftyPlace_or_exists_affinePlace hk hdeg with rfl | ⟨a, b, hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
  rw [rationalPlaceCard_def, ← hR_set, Set.ncard_coe_finset, Finset.card_insert_of_notMem hinf,
    Finset.card_map, Finset.card_attach, hScard, add_comm]

/-- **Hasse–Weil maximality**: $N(F) = (2^n)^2 + 1 + 2 \cdot 2^n \cdot g(F)$. -/
theorem rationalPlaceCard_eq_hasseWeilBound :
    rationalPlaceCard h.isFunctionField = (2 ^ n) ^ 2 + 1 + 2 * 2 ^ n * genus k F := by
  rw [h.rationalPlaceCard_eq hk]
  have hg := h.four_mul_genus_eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  have h2n : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [h2n] at hg ⊢
  have hsub : 4 * 2 ^ m - 2 = 2 * (2 * 2 ^ m - 1) := by have := Nat.two_pow_pos m; omega
  rw [hsub] at hg
  have hgen : genus k F = 2 * 2 ^ m * (2 * 2 ^ m - 1) := by nlinarith
  rw [hgen, show (4 * 2 ^ m) ^ 3 / 2 = 32 * (2 ^ m) ^ 3 by
    rw [show (4 * 2 ^ m) ^ 3 = 64 * (2 ^ m) ^ 3 by ring]; omega]
  have := Nat.two_pow_pos m
  zify [show 1 ≤ 2 * 2 ^ m by omega]; ring

/-- **Principal divisor of $x - a$**:
$(x - a) = -2^{n-1} P_\infty + \sum_{b \in T_{a^{2^n+1}}} P_{a,b}$. -/
theorem principal_x_sub_C (a : k) :
    Divisor.principal h.isFunctionField
      (Units.mk0 (x - algebraMap k F a)
        (fun h0 ↦ h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a))) =
      -(2 ^ (n - 1) : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
        ∑ u ∈ (abdonTorresFiber k n (a ^ (2 ^ n + 1))).attach,
          WeilDivisor.ofPoint (h.affinePlace (mem_abdonTorresFiber.mp u.2)) := by
  classical
  let _ := h.finiteDimensional_adjoin_x
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    coeff_finset_sum]
  by_cases hPinf : P = h.inftyPlace
  · subst hPinf
    rw [h.ord_inftyPlace_sub_C (by rw [h.ord_inftyPlace_x]; exact neg_neg_of_pos (by positivity)),
      h.ord_inftyPlace_x, WeilDivisor.coeff_ofPoint_self, mul_one,
      Finset.sum_eq_zero fun _ _ ↦
        WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace _).symm,
      add_zero]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hPinf, mul_zero, zero_add]
    by_cases hPa : P.restrict k k⟮x⟯ = h.baseAffinePlace a
    · obtain ⟨b₀, hb₀, rfl⟩ := (h.restrict_eq_baseAffinePlace_iff hk).mp hPa
      rw [h.ord_affinePlace_x_sub_C, Finset.sum_eq_single ⟨b₀, mem_abdonTorresFiber.mpr hb₀⟩
        (fun _ _ hu ↦ WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
          hu (Subtype.ext ((h.affinePlace_inj _ _).mp heq.symm).2))
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot), WeilDivisor.coeff_ofPoint_self]
    · rw [Finset.sum_eq_zero fun _ _ ↦ WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
        hPa (by rw [heq]; exact h.restrict_affinePlace _),
        show x - algebraMap k F a =
          algebraMap k⟮x⟯ F (IntermediateField.AdjoinSimple.gen k x - algebraMap k k⟮x⟯ a) by
          rw [map_sub, IntermediateField.AdjoinSimple.algebraMap_gen,
            ← IsScalarTower.algebraMap_apply],
        Place.ord_algebraMap_restrict k k⟮x⟯,
        h.ord_gen_sub_C_eq_zero_of_ne (mt h.eq_inftyPlace_iff_restrict.mpr hPinf) hPa, mul_zero]

/-- **Principal divisor of $x - a$ parameterized by $\Omega$**: given $h(b) = a^{2^n + 1}$,
$(x - a) = -2^{n-1} P_\infty + \sum_{c \in \Omega} P_{a, b + c}$. -/
theorem principal_x_sub_C_of_eval_eq {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    Divisor.principal h.isFunctionField
      (Units.mk0 (x - algebraMap k F a)
        (fun h0 ↦ h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a))) =
      -(2 ^ (n - 1) : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
        ∑ c ∈ (abdonTorresZeroSet k n).attach,
          WeilDivisor.ofPoint (h.affinePlace (a := a) (b := b + c.1) (by
            have := h.char_two
            rw [eval_abdonTorresPoly_add, hb, mem_abdonTorresZeroSet.mp c.2, add_zero])) := by
  have := h.char_two
  rw [h.principal_x_sub_C hk a]; congr 1
  refine (Finset.sum_bij (fun c _ ↦ ⟨b + c.1, (mem_abdonTorresFiber_add_iff hb).mpr c.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ heq ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val heq))) (fun u _ ↦ ?_)
    fun _ _ ↦ rfl).symm
  refine ⟨⟨u.1 + b, ?_⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
  · rw [mem_abdonTorresZeroSet, eval_abdonTorresPoly_add, mem_abdonTorresFiber.mp u.2, hb,
      CharTwo.add_self_eq_zero]
  · dsimp only; rw [add_comm b, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Principal divisor of $y - b$ for $b \in \Omega$**: when $h(b) = 0$,
$(y - b) = (2^n + 1)(P_{0,b} - P_\infty)$. -/
theorem principal_y_sub_C_of_eval_eq_zero {b : k} (hb : (abdonTorresPoly k n).eval b = 0) :
    Divisor.principal h.isFunctionField
      (Units.mk0 (y - algebraMap k F b)
        (fun h0 ↦ h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b))) =
      (2 ^ n + 1 : ℤ) •
        (WeilDivisor.ofPoint (h.affinePlace (a := 0) (b := b)
          (by rw [hb, zero_pow (by positivity)])) - WeilDivisor.ofPoint h.inftyPlace) := by
  classical
  have := h.char_two; have := h.charP_top
  have hb₀ : (abdonTorresPoly k n).eval b = (0 : k) ^ (2 ^ n + 1) := by
    rw [hb, zero_pow (by positivity)]
  set P₀ := h.affinePlace hb₀
  set u := Units.mk0 (y - algebraMap k F b)
    (fun h0 ↦ h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b))
  have hord_inf : h.inftyPlace.ord (u : F) = -((2 ^ n + 1 : ℕ) : ℤ) := by
    rw [Units.val_mk0, h.ord_inftyPlace_sub_C
      (by rw [h.ord_inftyPlace_y]; exact neg_neg_of_pos (by positivity)), h.ord_inftyPlace_y]
  have hord_out : ∀ Q : Place k F, Q ≠ h.inftyPlace → Q ≠ P₀ → Q.ord (u : F) = 0 := by
    intro Q hQinf hQP₀
    have hnn := Q.mem_integers_iff_ord_nonneg.mp
      (sub_mem (h.y_mem_integers_of_ne_inftyPlace hQinf) (Q.algebraMap_mem_integers b))
    by_contra hne0
    have hv_lt : Q.valuation (y - algebraMap k F b) < 1 := by
      change Q.valuation (u : F) < 1
      rw [Q.valuation_eq_exp_neg_ord u.ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact neg_neg_of_pos (lt_of_le_of_ne hnn (Ne.symm hne0))
    have hxpow_lt : Q.valuation (x ^ (2 ^ n + 1)) < 1 := by
      rw [← h.eval_equation, show (abdonTorresPoly F n).eval y =
          (abdonTorresPoly F n).eval (y - algebraMap k F b) by
        rw [eval_abdonTorresPoly_sub, ← map_abdonTorresPoly (algebraMap k F), eval_map_apply, hb,
          map_zero, sub_zero], eval_abdonTorresPoly]
      exact Q.valuation.map_sum_lt one_ne_zero fun j _ ↦ by
        rw [map_pow]; exact pow_lt_one₀ zero_le hv_lt (Nat.two_pow_pos j).ne'
    have hx_lt : Q.valuation (x - algebraMap k F 0) < 1 := by
      rw [map_zero, sub_zero]; by_contra! hx_ge
      exact not_lt_of_ge (map_pow Q.valuation x (2 ^ n + 1) ▸ one_le_pow₀ hx_ge) hxpow_lt
    exact hQP₀ (h.eq_affinePlace_of_valuation_lt_one hk hb₀ hx_lt hv_lt)
  have hsupp : (Divisor.principal h.isFunctionField u).support ⊆ {P₀, h.inftyPlace} := fun Q hQ ↦ by
    rw [Divisor.mem_support_principal_iff] at hQ; rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hnot; exact hQ (hord_out Q hnot.2 hnot.1)
  have hdeg0 := Divisor.degree_principal h.isFunctionField u
  rw [Divisor.degree_eq_sum_support, Finset.sum_subset hsupp (fun Q _ hQnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hQnot, zero_mul]),
    Finset.sum_pair (h.affinePlace_ne_inftyPlace hb₀), ← WeilDivisor.coeff, ← WeilDivisor.coeff,
    Divisor.coeff_principal, Divisor.coeff_principal, hord_inf, h.degree_inftyPlace,
    h.degree_affinePlace hk hb₀] at hdeg0
  have hord_P₀ : P₀.ord (u : F) = (2 ^ n + 1 : ℤ) := by push_cast at hdeg0; linarith
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]
  by_cases hQ₁ : Q = P₀
  · subst hQ₁; rw [hord_P₀, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb₀), sub_zero, mul_one]
  · by_cases hQ₂ : Q = h.inftyPlace
    · subst hQ₂; rw [hord_inf, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
        WeilDivisor.coeff_ofPoint_self]; push_cast; ring
    · rw [hord_out Q hQ₂ hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
        WeilDivisor.coeff_ofPoint_of_ne hQ₂, sub_self, mul_zero]

end FiniteFieldPlaces

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
