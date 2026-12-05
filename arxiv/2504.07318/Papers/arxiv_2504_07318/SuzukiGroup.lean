module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function
   Fields", arXiv:2504.07318, https://arxiv.org/abs/2504.07318. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Decomposition Group $A(P_\infty)$ of the Suzuki Function Field

This module formalizes the decomposition group $A(P_\infty)$ of the rational place $P_\infty$ of
the Suzuki function field over $K = \mathbb{F}_q$ with $q = 2^{2s+1} = 2 q_0^2$, $q_0 = 2^s$,
$s \ge 1$, from `arXiv:2504.07318` ("The Automorphism Group of the Suzuki Function Field",
`paper.md:28-59`, and "Encryption Scheme Based on the Automorphism Group of the Suzuki Function
Field", `paper.md:113-139`, `205`).

## Main definitions

* `suzukiQ0`, `suzukiQ`: the parameters $q_0 = 2^s$ and $q = 2^{2s+1} = 2 q_0^2$.
* `SuzukiDecomp K s`: the decomposition group $A(P_\infty) = \{S(a, b, c) \mid a \in K^\times,
  b, c \in K\}$ with multiplication
  $[a_1, b_1, c_1] \cdot [a_2, b_2, c_2] = [a_1 a_2, a_2 b_1 + b_2,
  a_2^{2q_0+1} c_1 + a_2 b_2^{2q_0} b_1 + c_2]$.
* `suzukiTwoSubgroup K s`: the normal Sylow $2$-subgroup $U(q) = \{S(1, b, c) \mid b, c \in K\}$
  of order $q^2$.
* `suzukiCenterSubgroup K s`: the abelian normal subgroup $\{S(1, 0, c) \mid c \in K\}$ of order
  $q$ (the center of $U(q)$, though not of $A(P_\infty)$).
* `paperF1`, `paperF2`: the coordinate maps $S(a_1, a_2, a_3) \mapsto S(1, a_1, a_2)$ and
  $S(a_1, a_2, a_3) \mapsto S(1, 0, a_2)$ from Steps 6 and 8 (`paper.md:135, 138`), together with
  the genuine quotient homomorphism `suzukiTwoProj` on $U(q)$.

## Main results

* `card_suzukiDecomp`, `card_suzukiTwoSubgroup`, `card_suzukiCenterSubgroup`: exact group orders
  $|A(P_\infty)| = q^2(q - 1)$, $|U(q)| = q^2$, and $|Z(U(q))| = q$.
* `card_suzukiTwoSubgroup_lt_suzukiDecomp`: $|U(q)| < |A(P_\infty)|$ for $s \ge 1$ (Remark 1).
* `center_suzukiTwoSubgroup_eq`: the center of $U(q)$ is $\{S(1, 0, c) \mid c \in K\}$.
* `center_suzukiDecomp_eq_bot`, `refute_center_suzukiDecomp_eq_thirdCoord`: refutes the claim
  (`paper.md:119`) that $Z(A(P_\infty)) = \{S(1, 0, c) \mid c \in K\}$ of order $q$; in fact
  $Z(A(P_\infty)) = \{1\}$.
* `commutator_suzukiDecomp_eq_suzukiTwoSubgroup`,
  `monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one`, `refute_paperF1_hom`, `refute_paperF2_hom`:
  proves $[A(P_\infty), A(P_\infty)] = U(q)$ and that every group homomorphism
  $A(P_\infty) \to A(P_\infty)$ landing in $U(q)$ is trivial, refuting the homomorphism claims for
  $f_1$ and $f_2$ in Steps 6 and 8 (`paper.md:135, 138`).
* `refute_suzukiTwoSubgroup_iso_pgl3`: refutes the Remark 1 claim (`paper.md:59`) that the
  order-$q^2$ Suzuki $2$-group is isomorphic to $\mathrm{PGL}(3, \mathbb{F}_q)$.
* `paperF1_mul_secondCoord_c`, `refute_step7_product_formula`: records the exact exponent $2 q_0$
  and refutes the exponent $q_0$ written in Step 7 (`paper.md:136`).
* `refute_secondCoord_isSubgroup`: refutes the Conclusion claim (`paper.md:205`) that
  $\{S(1, b, 0) \mid b \in K\}$ forms a subgroup of $U(q)$.
* `galoisField_two_three_witness`: unconditional non-vacuity witness on $\mathbb{F}_8$ ($s = 1$).
-/

public section

namespace Papers.arxiv_2504_07318

section BaseField

/-- The half-exponent parameter $q_0 = 2^s$ of the Suzuki field (`paper.md:28`). -/
public abbrev suzukiQ0 (s : ℕ) : ℕ := 2 ^ s

/-- The field cardinality $q = 2^{2s+1} = 2 q_0^2$ of the Suzuki field (`paper.md:28`). -/
public abbrev suzukiQ (s : ℕ) : ℕ := 2 ^ (2 * s + 1)

/-- Relation $q = 2 q_0^2$ between `suzukiQ s` and `suzukiQ0 s` (`paper.md:28, 59, 123`). -/
public theorem suzukiQ_eq_two_mul_sq (s : ℕ) :
    suzukiQ s = 2 * (suzukiQ0 s) ^ 2 := by
  simp only [suzukiQ, suzukiQ0]
  rw [pow_succ, ← pow_mul, mul_comm 2 s, mul_comm _ 2]

/-- Power formula $q_0 = 2^s$. -/
public theorem suzukiQ0_eq_pow (s : ℕ) : suzukiQ0 s = 2 ^ s := rfl

/-- Power formula $q = 2^{2s+1}$. -/
public theorem suzukiQ_eq_pow (s : ℕ) : suzukiQ s = 2 ^ (2 * s + 1) := rfl

/-- Power formula $2 q_0 = 2^{s+1}$. -/
public theorem two_mul_suzukiQ0_eq_pow (s : ℕ) : 2 * suzukiQ0 s = 2 ^ (s + 1) := by
  simp only [suzukiQ0, pow_succ, mul_comm]

/-- Positivity $0 < q_0$. -/
public theorem suzukiQ0_pos (s : ℕ) : 0 < suzukiQ0 s := by
  simp only [suzukiQ0]
  positivity

/-- Nonvanishing $2 q_0 \ne 0$. -/
public theorem two_mul_suzukiQ0_ne_zero (s : ℕ) : 2 * suzukiQ0 s ≠ 0 := by
  have := suzukiQ0_pos s
  omega

/-- Lower bound $2 \le q$ for all $s \in \mathbb{N}$. -/
public theorem suzukiQ_ge_two (s : ℕ) : 2 ≤ suzukiQ s := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 * s + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Evenness $2 \mid q$ for all $s \in \mathbb{N}$. -/
public theorem two_dvd_suzukiQ (s : ℕ) : 2 ∣ suzukiQ s := by
  rw [suzukiQ_eq_pow]
  exact dvd_pow_self 2 (by omega)

/-- Concrete value $q = 8$ for $s = 1$. -/
public theorem suzukiQ_one : suzukiQ 1 = 8 := by
  norm_num [suzukiQ]

/-- Frobenius additivity $(u + v)^q = u^q + v^q$ in any commutative ring of characteristic $2$. -/
public theorem add_pow_suzukiQ_charTwo {R : Type*} [CommRing R] [CharP R 2] (s : ℕ) (u v : R) :
    (u + v) ^ suzukiQ s = u ^ suzukiQ s + v ^ suzukiQ s := by
  rw [suzukiQ_eq_pow, add_pow_char_pow]

/-- Frobenius additivity $(u + v)^{2 q_0} = u^{2 q_0} + v^{2 q_0}$ in any commutative ring of
characteristic $2$. -/
public theorem add_pow_two_mul_suzukiQ0_charTwo {R : Type*} [CommRing R] [CharP R 2]
    (s : ℕ) (u v : R) :
    (u + v) ^ (2 * suzukiQ0 s) = u ^ (2 * suzukiQ0 s) + v ^ (2 * suzukiQ0 s) := by
  rw [two_mul_suzukiQ0_eq_pow, add_pow_char_pow]

/-- Frobenius additivity $(u + v)^{q_0} = u^{q_0} + v^{q_0}$ in any commutative ring of
characteristic $2$. -/
public theorem add_pow_suzukiQ0_charTwo {R : Type*} [CommRing R] [CharP R 2] (s : ℕ) (u v : R) :
    (u + v) ^ suzukiQ0 s = u ^ suzukiQ0 s + v ^ suzukiQ0 s := by
  rw [suzukiQ0_eq_pow, add_pow_char_pow]

/-- Lower bound $q \ge 8$ for $s \ge 1$. -/
public theorem suzukiQ_ge_eight {s : ℕ} (hs : 1 ≤ s) : 8 ≤ suzukiQ s := by
  have h : 3 ≤ 2 * s + 1 := by omega
  calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (2 * s + 1) := Nat.pow_le_pow_right (by omega) h

/-- Lower bound $2 \le q_0$ for $s \ge 1$. -/
public theorem suzukiQ0_ge_two {s : ℕ} (hs : 1 ≤ s) : 2 ≤ suzukiQ0 s := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs

/-- Strict inequality $2 q_0 < q$ for $s \ge 1$. -/
public theorem two_mul_suzukiQ0_lt_suzukiQ {s : ℕ} (hs : 1 ≤ s) :
    2 * suzukiQ0 s < suzukiQ s := by
  rw [suzukiQ_eq_two_mul_sq]
  have hq0 : 2 ≤ suzukiQ0 s := suzukiQ0_ge_two hs
  nlinarith

/-- Any finite field of cardinality $q = 2^{2s+1}$ has characteristic $2$. -/
public theorem charP_two_of_card_eq_suzukiQ {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hcard : Fintype.card K = suzukiQ s) : CharP K 2 := by
  have hp : Nat.Prime (ringChar K) := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
    · exact hprime
    · exfalso
      have : CharP K 0 := hzero ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact not_finite_iff_infinite.mpr
        (Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective) (Finite.of_fintype K)
  have hdvd : ringChar K ∣ Fintype.card K := by
    have h1 : addOrderOf (1 : K) = ringChar K := by
      rw [addOrderOf_eq_iff (Nat.Prime.pos hp)]
      refine ⟨?_, fun m hlt hm ↦ ?_⟩
      · simp
      · intro h
        rw [nsmul_eq_mul, mul_one, ringChar.spec] at h
        exact Nat.not_dvd_of_pos_of_lt hm hlt h
    rw [← h1]
    exact addOrderOf_dvd_card
  rw [hcard] at hdvd
  have h2 : ringChar K = 2 := by
    have hdiv2 : ringChar K ∣ 2 := hp.dvd_of_dvd_pow hdvd
    exact (Nat.dvd_prime Nat.prime_two).mp hdiv2 |>.resolve_left hp.ne_one
  exact h2 ▸ ringChar.charP K

/-- Every element of a field of order $q = 2^{2s+1}$ satisfies $x^q = x$. -/
public theorem pow_suzukiQ_eq_self {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hcard : Fintype.card K = suzukiQ s) (x : K) : x ^ suzukiQ s = x := by
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Frobenius additivity $(x + y)^{2 q_0} = x^{2 q_0} + y^{2 q_0}$ in characteristic $2$. -/
public theorem add_pow_two_mul_suzukiQ0 {K : Type*} [Field K] [CharP K 2] (s : ℕ) (x y : K) :
    (x + y) ^ (2 * suzukiQ0 s) = x ^ (2 * suzukiQ0 s) + y ^ (2 * suzukiQ0 s) :=
  add_pow_two_mul_suzukiQ0_charTwo s x y

/-- Frobenius additivity $(x + y)^{q_0} = x^{q_0} + y^{q_0}$ in characteristic $2$. -/
public theorem add_pow_suzukiQ0 {K : Type*} [Field K] [CharP K 2] (s : ℕ) (x y : K) :
    (x + y) ^ suzukiQ0 s = x ^ suzukiQ0 s + y ^ suzukiQ0 s :=
  add_pow_suzukiQ0_charTwo s x y

/-- In $\mathbb{F}_q$ ($q = 2 q_0^2$), raising to $2 q_0 + 1$ followed by $2 q_0 - 1$ is the
identity map. -/
public theorem pow_two_mul_suzukiQ0_add_one_pow_sub_one {K : Type*} [Field K] [Fintype K]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) (a : K) :
    (a ^ (2 * suzukiQ0 s + 1)) ^ (2 * suzukiQ0 s - 1) = a := by
  have hq0 : 2 ≤ suzukiQ0 s := suzukiQ0_ge_two hs
  have hexp : (2 * suzukiQ0 s + 1) * (2 * suzukiQ0 s - 1) = 2 * suzukiQ s - 1 := by
    rw [suzukiQ_eq_two_mul_sq]
    zify [show 1 ≤ 2 * suzukiQ0 s by omega, show 1 ≤ 2 * (2 * suzukiQ0 s ^ 2) by nlinarith]
    ring
  rw [← pow_mul, hexp]
  by_cases ha : a = 0
  · subst ha
    have hpos : 2 * suzukiQ s - 1 ≠ 0 := by
      have := suzukiQ_ge_eight hs
      omega
    exact zero_pow hpos
  · have hq : 1 ≤ 2 * suzukiQ s := by
      have := suzukiQ_ge_eight hs
      omega
    apply mul_right_cancel₀ ha
    rw [← pow_succ, Nat.sub_add_cancel hq, mul_comm 2 (suzukiQ s), pow_mul,
      pow_suzukiQ_eq_self hcard, sq]

/-- In $\mathbb{F}_q$ ($q = 2 q_0^2$), raising to $2 q_0 - 1$ followed by $2 q_0 + 1$ is the
identity map. -/
public theorem pow_two_mul_suzukiQ0_sub_one_pow_add_one {K : Type*} [Field K] [Fintype K]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) (a : K) :
    (a ^ (2 * suzukiQ0 s - 1)) ^ (2 * suzukiQ0 s + 1) = a := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_two_mul_suzukiQ0_add_one_pow_sub_one hs hcard a

/-- In $\mathbb{F}_q$ ($q = 2 q_0^2$), $a^{2 q_0 + 1} = 1$ iff $a = 1$. -/
public theorem pow_two_mul_suzukiQ0_add_one_eq_one_iff {K : Type*} [Field K] [Fintype K]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) {a : K} :
    a ^ (2 * suzukiQ0 s + 1) = 1 ↔ a = 1 := by
  constructor
  · intro h
    have h1 := congrArg (fun x : K ↦ x ^ (2 * suzukiQ0 s - 1)) h
    simpa only [pow_two_mul_suzukiQ0_add_one_pow_sub_one hs hcard, one_pow] using h1
  · rintro rfl
    exact one_pow _

/-- In $\mathbb{F}_q$ ($q = 2 q_0^2$), $a^{2 q_0 - 1} = 1$ iff $a = 1$. -/
public theorem pow_two_mul_suzukiQ0_sub_one_eq_one_iff {K : Type*} [Field K] [Fintype K]
    {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) {a : K} :
    a ^ (2 * suzukiQ0 s - 1) = 1 ↔ a = 1 := by
  constructor
  · intro h
    have h1 := congrArg (fun x : K ↦ x ^ (2 * suzukiQ0 s + 1)) h
    simpa only [pow_two_mul_suzukiQ0_sub_one_pow_add_one hs hcard, one_pow] using h1
  · rintro rfl
    exact one_pow _

/-- Every Suzuki base field $K = \mathbb{F}_q$ ($s \ge 1$) contains an element distinct from
$0$ and $1$. -/
public theorem exists_ne_zero_ne_one {K : Type*} [Field K] [Fintype K] {s : ℕ}
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  classical
  have hgt : 2 < Fintype.card K := by
    rw [hcard]
    have := suzukiQ_ge_eight hs
    omega
  have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card := by
    calc
      ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
      _ < Fintype.card K := hgt
      _ = (Finset.univ : Finset K).card := rfl
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha.1, ha.2⟩

end BaseField

section SuzukiDecompGroup

/-- The decomposition group $A(P_\infty)$ of the Suzuki function field at the place at infinity,
parameterized by triples $S(a, b, c) = [a, b, c]$ with $a \in K^\times$ and $b, c \in K$
(`paper.md:52-58, 113-119`). -/
@[ext]
public structure SuzukiDecomp (K : Type*) (s : ℕ) [Field K] where
  /-- The multiplicative scaling coordinate $a \in K^\times$. -/
  a : Kˣ
  /-- The linear translation coordinate $b \in K$. -/
  b : K
  /-- The constant translation coordinate $c \in K$. -/
  c : K

/-- Equivalence between `SuzukiDecomp K s` and the product `Kˣ × K × K`. -/
public def suzukiDecompEquiv (K : Type*) (s : ℕ) [Field K] :
    SuzukiDecomp K s ≃ Kˣ × K × K where
  toFun g := (g.a, g.b, g.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section CardAndGroup

variable {K : Type*} [Field K] {s : ℕ}

public instance instDecidableEqSuzukiDecomp [DecidableEq K] :
    DecidableEq (SuzukiDecomp K s) :=
  (suzukiDecompEquiv K s).decidableEq

public instance instFintypeSuzukiDecomp [Fintype K] [DecidableEq K] :
    Fintype (SuzukiDecomp K s) :=
  Fintype.ofEquiv (Kˣ × K × K) (suzukiDecompEquiv K s).symm

/-- Exact group order $|A(P_\infty)| = q^2 (q - 1)$ (`paper.md:58, 119`). -/
public theorem card_suzukiDecomp [Fintype K] [DecidableEq K] :
    Fintype.card (SuzukiDecomp K s) = (Fintype.card K) ^ 2 * (Fintype.card K - 1) := by
  rw [Fintype.card_congr (suzukiDecompEquiv K s), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_units]
  ring

/-- `Nat.card` form of $|A(P_\infty)| = q^2 (q - 1)$ without needing `[DecidableEq K]`. -/
public theorem natCard_suzukiDecomp [Fintype K] :
    Nat.card (SuzukiDecomp K s) = (Fintype.card K) ^ 2 * (Fintype.card K - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, card_suzukiDecomp]

section GroupInstance

variable [CharP K 2]

private lemma neg_eq_self_charTwo (x : K) : -x = x :=
  CharTwo.neg_eq x

/-- The group structure on $A(P_\infty)$ (`paper.md:52-57, 117-119`):
$[a_1, b_1, c_1] \cdot [a_2, b_2, c_2] =
[a_1 a_2,\; a_2 b_1 + b_2,\; a_2^{2 q_0 + 1} c_1 + a_2 b_2^{2 q_0} b_1 + c_2]$. -/
public instance instGroupSuzukiDecomp : Group (SuzukiDecomp K s) where
  one := ⟨1, 0, 0⟩
  mul g₁ g₂ :=
    ⟨g₁.a * g₂.a,
      (g₂.a : K) * g₁.b + g₂.b,
      (g₂.a : K) ^ (2 * suzukiQ0 s + 1) * g₁.c +
        (g₂.a : K) * g₂.b ^ (2 * suzukiQ0 s) * g₁.b + g₂.c⟩
  inv g :=
    ⟨g.a⁻¹,
      -(g.a⁻¹ : K) * g.b,
      ((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) -
        (g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c⟩
  mul_assoc g₁ g₂ g₃ := by
    ext : 1
    · exact mul_assoc g₁.a g₂.a g₃.a
    · change (g₃.a : K) * ((g₂.a : K) * g₁.b + g₂.b) + g₃.b =
        ((g₂.a * g₃.a : Kˣ) : K) * g₁.b + ((g₃.a : K) * g₂.b + g₃.b)
      push_cast
      ring
    · change (g₃.a : K) ^ (2 * suzukiQ0 s + 1) *
          ((g₂.a : K) ^ (2 * suzukiQ0 s + 1) * g₁.c +
            (g₂.a : K) * g₂.b ^ (2 * suzukiQ0 s) * g₁.b + g₂.c) +
          (g₃.a : K) * g₃.b ^ (2 * suzukiQ0 s) * ((g₂.a : K) * g₁.b + g₂.b) + g₃.c =
        ((g₂.a * g₃.a : Kˣ) : K) ^ (2 * suzukiQ0 s + 1) * g₁.c +
          ((g₂.a * g₃.a : Kˣ) : K) * ((g₃.a : K) * g₂.b + g₃.b) ^ (2 * suzukiQ0 s) * g₁.b +
          ((g₃.a : K) ^ (2 * suzukiQ0 s + 1) * g₂.c +
            (g₃.a : K) * g₃.b ^ (2 * suzukiQ0 s) * g₂.b + g₃.c)
      push_cast
      rw [add_pow_two_mul_suzukiQ0 s ((g₃.a : K) * g₂.b) g₃.b, mul_pow]
      ring
  one_mul g := by
    ext : 1
    · exact one_mul g.a
    · change (g.a : K) * 0 + g.b = g.b
      ring
    · change (g.a : K) ^ (2 * suzukiQ0 s + 1) * 0 +
          (g.a : K) * g.b ^ (2 * suzukiQ0 s) * 0 + g.c = g.c
      ring
  mul_one g := by
    ext : 1
    · exact mul_one g.a
    · change ((1 : Kˣ) : K) * g.b + 0 = g.b
      simp
    · change ((1 : Kˣ) : K) ^ (2 * suzukiQ0 s + 1) * g.c +
          ((1 : Kˣ) : K) * (0 : K) ^ (2 * suzukiQ0 s) * g.b + 0 = g.c
      have hpos : 2 * suzukiQ0 s ≠ 0 := two_mul_suzukiQ0_ne_zero s
      simp [zero_pow hpos]
  inv_mul_cancel g := by
    ext : 1
    · exact inv_mul_cancel g.a
    · change (g.a : K) * (-(g.a⁻¹ : K) * g.b) + g.b = 0
      rw [neg_mul, neg_eq_self_charTwo, ← mul_assoc, mul_inv_cancel₀ g.a.ne_zero, one_mul,
        CharTwo.add_self_eq_zero]
    · change (g.a : K) ^ (2 * suzukiQ0 s + 1) *
          (((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) -
            (g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c) +
          (g.a : K) * g.b ^ (2 * suzukiQ0 s) * (-(g.a⁻¹ : K) * g.b) + g.c = 0
      rw [sub_eq_add_neg, neg_eq_self_charTwo, neg_mul, neg_eq_self_charTwo]
      have h1 : (g.a : K) ^ (2 * suzukiQ0 s + 1) * ((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) =
          g.b ^ (2 * suzukiQ0 s + 1) := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ g.a.ne_zero, one_pow, one_mul]
      have h2 : (g.a : K) ^ (2 * suzukiQ0 s + 1) * ((g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c) =
          g.c := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ g.a.ne_zero, one_pow, one_mul]
      have h3 : (g.a : K) * g.b ^ (2 * suzukiQ0 s) * ((g.a⁻¹ : K) * g.b) =
          g.b ^ (2 * suzukiQ0 s + 1) := by
        calc
          (g.a : K) * g.b ^ (2 * suzukiQ0 s) * ((g.a⁻¹ : K) * g.b)
              = ((g.a : K) * (g.a⁻¹ : K)) * (g.b ^ (2 * suzukiQ0 s) * g.b) := by ring
          _ = 1 * g.b ^ (2 * suzukiQ0 s + 1) := by
                rw [mul_inv_cancel₀ g.a.ne_zero, pow_succ]
          _ = g.b ^ (2 * suzukiQ0 s + 1) := one_mul _
      rw [mul_add, h1, h2, h3]
      calc
        g.b ^ (2 * suzukiQ0 s + 1) + g.c + g.b ^ (2 * suzukiQ0 s + 1) + g.c
            = (g.b ^ (2 * suzukiQ0 s + 1) + g.b ^ (2 * suzukiQ0 s + 1)) + (g.c + g.c) := by ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

@[simp]
public theorem one_a : (1 : SuzukiDecomp K s).a = 1 := rfl

@[simp]
public theorem one_b : (1 : SuzukiDecomp K s).b = 0 := rfl

@[simp]
public theorem one_c : (1 : SuzukiDecomp K s).c = 0 := rfl

@[simp]
public theorem mul_a (g₁ g₂ : SuzukiDecomp K s) : (g₁ * g₂).a = g₁.a * g₂.a := rfl

@[simp]
public theorem mul_b (g₁ g₂ : SuzukiDecomp K s) :
    (g₁ * g₂).b = (g₂.a : K) * g₁.b + g₂.b := rfl

@[simp]
public theorem mul_c (g₁ g₂ : SuzukiDecomp K s) :
    (g₁ * g₂).c =
      (g₂.a : K) ^ (2 * suzukiQ0 s + 1) * g₁.c +
        (g₂.a : K) * g₂.b ^ (2 * suzukiQ0 s) * g₁.b + g₂.c := rfl

@[simp]
public theorem inv_a (g : SuzukiDecomp K s) : g⁻¹.a = g.a⁻¹ := rfl

@[simp]
public theorem inv_b (g : SuzukiDecomp K s) : g⁻¹.b = (g.a⁻¹ : K) * g.b := by
  change -(g.a⁻¹ : K) * g.b = (g.a⁻¹ : K) * g.b
  rw [neg_mul, neg_eq_self_charTwo]

@[simp]
public theorem inv_c (g : SuzukiDecomp K s) :
    g⁻¹.c = ((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) +
      (g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c := by
  change ((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) -
      (g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c = _
  rw [sub_eq_add_neg, neg_eq_self_charTwo]

/-- Exact check of the paper's inverse formula (`paper.md:56, 117`). -/
public theorem inv_eq_mk (g : SuzukiDecomp K s) :
    g⁻¹ = ⟨g.a⁻¹, -(g.a⁻¹ : K) * g.b,
      ((g.a⁻¹ : K) * g.b) ^ (2 * suzukiQ0 s + 1) -
        (g.a⁻¹ : K) ^ (2 * suzukiQ0 s + 1) * g.c⟩ := rfl

end GroupInstance

end CardAndGroup

section SubgroupsAndStructure

open scoped commutatorElement

/-- The canonical projection homomorphism $A(P_\infty) \to K^\times$, $S(a, b, c) \mapsto a$. -/
public def suzukiDecompProjA (K : Type*) (s : ℕ) [Field K] [CharP K 2] :
    SuzukiDecomp K s →* Kˣ where
  toFun g := g.a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The normal Sylow $2$-subgroup $U(q) = \{S(1, b, c) \mid b, c \in K\}$ of $A(P_\infty)$
(`paper.md:205`), isomorphic to the Suzuki $2$-group of order $q^2$. -/
public def suzukiTwoSubgroup (K : Type*) (s : ℕ) [Field K] [CharP K 2] :
    Subgroup (SuzukiDecomp K s) :=
  (suzukiDecompProjA K s).ker

/-- Equivalence $U(q) \simeq K \times K$. -/
public def suzukiTwoSubgroupEquiv (K : Type*) (s : ℕ) [Field K] [CharP K 2] :
    suzukiTwoSubgroup K s ≃ K × K where
  toFun g := (g.1.b, g.1.c)
  invFun t := ⟨⟨1, t.1, t.2⟩, rfl⟩
  left_inv g := by
    ext : 1
    exact SuzukiDecomp.ext g.2.symm rfl rfl
  right_inv _ := rfl

/-- The subgroup $\{S(1, 0, c) \mid c \in K\} \le A(P_\infty)$ of order $q$, which is the center
of $U(q)$ (and a normal abelian subgroup of $A(P_\infty)$, though not the center of $A(P_\infty)$).
-/
public def suzukiCenterSubgroup (K : Type*) (s : ℕ) [Field K] [CharP K 2] :
    Subgroup (SuzukiDecomp K s) where
  carrier := {g | g.a = 1 ∧ g.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · simp [hx.1, hy.1]
    · simp [hx.2, hy.2]
  inv_mem' {x} hx := by
    refine ⟨?_, ?_⟩
    · simp [hx.1]
    · simp [hx.2]

/-- Group isomorphism $\{S(1, 0, c) \mid c \in K\} \simeq^* \mathrm{Multiplicative}\ K$. -/
public def suzukiCenterEquivAdditive (K : Type*) (s : ℕ) [Field K] [CharP K 2] :
    suzukiCenterSubgroup K s ≃* Multiplicative K where
  toFun g := Multiplicative.ofAdd g.1.c
  invFun c := ⟨⟨1, 0, Multiplicative.toAdd c⟩, ⟨rfl, rfl⟩⟩
  left_inv g := by
    ext : 1
    exact SuzukiDecomp.ext g.2.1.symm g.2.2.symm rfl
  right_inv _ := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd ((x.1 * y.1).c) = Multiplicative.ofAdd (x.1.c + y.1.c)
    simp [x.2.2, y.2.1, y.2.2]

variable {K : Type*} [Field K] [CharP K 2] {s : ℕ}

/-- Membership characterization for $U(q)$. -/
public theorem mem_suzukiTwoSubgroup_iff (g : SuzukiDecomp K s) :
    g ∈ suzukiTwoSubgroup K s ↔ g.a = 1 :=
  Iff.rfl

public instance instNormalSuzukiTwoSubgroup : (suzukiTwoSubgroup K s).Normal :=
  (suzukiDecompProjA K s).normal_ker

/-- Order of the Suzuki $2$-subgroup: $|U(q)| = q^2$ (`paper.md:59, 205`). -/
public theorem natCard_suzukiTwoSubgroup [Fintype K] :
    Nat.card (suzukiTwoSubgroup K s) = (Fintype.card K) ^ 2 := by
  rw [Nat.card_congr (suzukiTwoSubgroupEquiv K s), Nat.card_prod, Nat.card_eq_fintype_card, sq]

/-- Remark 1 (`paper.md:59`): for $s \ge 1$ ($q \ge 8$), $|A(P_\infty)| > |U(q)|$. -/
public theorem card_suzukiTwoSubgroup_lt_suzukiDecomp [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Nat.card (suzukiTwoSubgroup K s) < Nat.card (SuzukiDecomp K s) := by
  rw [natCard_suzukiTwoSubgroup, natCard_suzukiDecomp, hcard]
  have hq : 8 ≤ suzukiQ s := suzukiQ_ge_eight hs
  have hsub : 2 ≤ suzukiQ s - 1 := by omega
  have hpos : 0 < suzukiQ s ^ 2 := by positivity
  nlinarith

/-- Membership characterization for $\{S(1, 0, c) \mid c \in K\}$. -/
public theorem mem_suzukiCenterSubgroup_iff (g : SuzukiDecomp K s) :
    g ∈ suzukiCenterSubgroup K s ↔ g.a = 1 ∧ g.b = 0 :=
  Iff.rfl

public instance instNormalSuzukiCenterSubgroup : (suzukiCenterSubgroup K s).Normal where
  conj_mem x hx g := by
    refine ⟨?_, ?_⟩
    · simp [hx.1]
    · simp [hx.1, hx.2, CharTwo.add_self_eq_zero]

/-- Order of $\{S(1, 0, c) \mid c \in K\}$ is $q$. -/
public theorem natCard_suzukiCenterSubgroup [Fintype K] :
    Nat.card (suzukiCenterSubgroup K s) = Fintype.card K := by
  rw [Nat.card_congr ((suzukiCenterEquivAdditive K s).toEquiv.trans Multiplicative.toAdd),
    Nat.card_eq_fintype_card]

/-- Inclusion of $\{S(1, 0, c)\}$ into $U(q)$. -/
public theorem suzukiCenterSubgroup_le_suzukiTwoSubgroup :
    suzukiCenterSubgroup K s ≤ suzukiTwoSubgroup K s :=
  fun _ hg ↦ hg.1

/-- The center of the Suzuki $2$-subgroup $U(q)$ is exactly $\{S(1, 0, c) \mid c \in K\}$
(`paper.md:119, 205`). -/
public theorem mem_center_suzukiTwoSubgroup_iff [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (g : suzukiTwoSubgroup K s) :
    g ∈ Subgroup.center (suzukiTwoSubgroup K s) ↔ g.1.b = 0 := by
  have hga : g.1.a = 1 := (mem_suzukiTwoSubgroup_iff g.1).mp g.2
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    by_contra hb
    obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one hs hcard
    let d : suzukiTwoSubgroup K s := ⟨⟨1, u * g.1.b, 0⟩, rfl⟩
    have hcomm := congrArg (fun x : suzukiTwoSubgroup K s ↦ x.1.c) (hg d)
    simp only [Subgroup.coe_mul, mul_c, hga, Units.val_one, one_pow, one_mul, mul_zero, zero_add,
      add_zero, d] at hcomm
    have hcancel : (u * g.1.b) ^ (2 * suzukiQ0 s) * g.1.b =
        g.1.b ^ (2 * suzukiQ0 s) * (u * g.1.b) := by
      rw [add_comm (g.1.c)] at hcomm
      exact (add_right_cancel hcomm).symm
    rw [mul_pow] at hcancel
    have hpow : u ^ (2 * suzukiQ0 s) = u := by
      have hnz : g.1.b ^ (2 * suzukiQ0 s) * g.1.b ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hb
      apply mul_right_cancel₀ hnz
      calc
        u ^ (2 * suzukiQ0 s) * (g.1.b ^ (2 * suzukiQ0 s) * g.1.b)
            = u ^ (2 * suzukiQ0 s) * g.1.b ^ (2 * suzukiQ0 s) * g.1.b := by ring
        _ = g.1.b ^ (2 * suzukiQ0 s) * (u * g.1.b) := hcancel
        _ = u * (g.1.b ^ (2 * suzukiQ0 s) * g.1.b) := by ring
    have hu_pow : u ^ (2 * suzukiQ0 s - 1) = 1 := by
      have hpos : 1 ≤ 2 * suzukiQ0 s := by
        have := suzukiQ0_ge_two hs
        omega
      apply mul_right_cancel₀ hu0
      rw [← pow_succ, Nat.sub_add_cancel hpos, hpow, one_mul]
    exact hu1 ((pow_two_mul_suzukiQ0_sub_one_eq_one_iff hs hcard).mp hu_pow)
  · intro hb
    rw [Subgroup.mem_center_iff]
    intro x
    have hxa : x.1.a = 1 := (mem_suzukiTwoSubgroup_iff x.1).mp x.2
    apply Subtype.ext
    ext : 1
    · simp [hga, hxa]
    · simp [hga, hxa, hb]
    · simp [hga, hxa, hb, add_comm]

/-- Cardinality of the center of the Suzuki $2$-subgroup $U(q)$ is $q$. -/
public theorem natCard_center_suzukiTwoSubgroup [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Nat.card (Subgroup.center (suzukiTwoSubgroup K s)) = Fintype.card K := by
  let e : Subgroup.center (suzukiTwoSubgroup K s) ≃ K :=
    { toFun := fun g ↦ g.1.1.c
      invFun := fun c ↦
        ⟨⟨⟨1, 0, c⟩, rfl⟩, (mem_center_suzukiTwoSubgroup_iff hs hcard _).mpr rfl⟩
      left_inv := fun g ↦ by
        ext : 1
        ext : 1
        have hb : g.1.1.b = 0 := (mem_center_suzukiTwoSubgroup_iff hs hcard g.1).mp g.2
        exact SuzukiDecomp.ext g.1.2.symm hb.symm rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

/-- The genuine MST3 homomorphism $f_2|_{U(q)} : U(q) \to Z(U(q))$ given by
$S(1, b, c) \mapsto S(1, 0, b)$ (Step 8 restricted to $U(q)$, `paper.md:138`). -/
public def suzukiTwoProj [Fintype K] (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    suzukiTwoSubgroup K s →* Subgroup.center (suzukiTwoSubgroup K s) where
  toFun g := ⟨⟨⟨1, 0, g.1.b⟩, rfl⟩, (mem_center_suzukiTwoSubgroup_iff hs hcard _).mpr rfl⟩
  map_one' := by
    ext : 1
    ext : 1
    exact SuzukiDecomp.ext rfl rfl rfl
  map_mul' x y := by
    have hya : y.1.a = 1 := (mem_suzukiTwoSubgroup_iff y.1).mp y.2
    apply Subtype.ext
    apply Subtype.ext
    ext : 1
    · simp
    · simp
    · simp [Subgroup.coe_mul, mul_b, mul_c, hya, two_mul_suzukiQ0_ne_zero s]

/-- The homomorphism `suzukiTwoProj` on $U(q)$ is surjective and has kernel $Z(U(q))$. -/
public theorem suzukiTwoProj_surjective_and_ker [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Function.Surjective (suzukiTwoProj (K := K) (s := s) hs hcard) ∧
      (suzukiTwoProj (K := K) (s := s) hs hcard).ker =
        Subgroup.center (suzukiTwoSubgroup K s) := by
  constructor
  · intro z
    refine ⟨⟨⟨1, z.1.1.c, 0⟩, rfl⟩, ?_⟩
    ext : 1
    ext : 1
    have hb : z.1.1.b = 0 := (mem_center_suzukiTwoSubgroup_iff hs hcard z.1).mp z.2
    exact SuzukiDecomp.ext z.1.2.symm hb.symm rfl
  · ext g
    rw [MonoidHom.mem_ker, mem_center_suzukiTwoSubgroup_iff hs hcard]
    constructor
    · intro h
      exact congrArg (fun z : Subgroup.center (suzukiTwoSubgroup K s) ↦ z.1.1.c) h
    · intro hb
      apply Subtype.ext
      apply Subtype.ext
      exact SuzukiDecomp.ext rfl rfl hb

/-! ### Refutation 1: Center of $A(P_\infty)$ (`paper.md:119`) -/

/-- The center of the full decomposition group $A(P_\infty)$ is trivial for every $s \ge 1$. -/
public theorem center_suzukiDecomp_eq_bot [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Subgroup.center (SuzukiDecomp K s) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  -- Step 1: commuting with S(1, 1, 0) forces g.a = 1.
  have ha : g.a = 1 := by
    have hcomm := congrArg SuzukiDecomp.b (hg ⟨1, 1, 0⟩)
    simp only [mul_b, Units.val_one, one_mul, mul_one] at hcomm
    have hsub := congrArg (fun x : K ↦ x + g.b) hcomm
    simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
    have ha1 : (g.a : K) = 1 := by
      have : (g.a : K) + g.b + g.b = 1 + (g.b + g.b) := by
        calc
          (g.a : K) + g.b + g.b = g.b + 1 + g.b := by rw [← hcomm]
          _ = 1 + (g.b + g.b) := by ring
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using this
    exact Units.ext ha1
  -- Step 2: since g ∈ U(q) and g is central in A(P_∞), g is central in U(q), so g.b = 0.
  have hb : g.b = 0 := by
    have hgU : (⟨g, ha⟩ : suzukiTwoSubgroup K s) ∈ Subgroup.center (suzukiTwoSubgroup K s) := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact Subtype.ext (hg x.1)
    exact (mem_center_suzukiTwoSubgroup_iff hs hcard ⟨g, ha⟩).mp hgU
  -- Step 3: commuting with S(u, 0, 0) for u ≠ 0, 1 forces g.c = 0.
  have hc : g.c = 0 := by
    obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one hs hcard
    let uUnit : Kˣ := Units.mk0 u hu0
    have hcomm := congrArg SuzukiDecomp.c (hg ⟨uUnit, 0, 0⟩)
    have hpos : 2 * suzukiQ0 s ≠ 0 := by
      simp only [suzukiQ0]
      positivity
    simp only [mul_c, ha, hb, Units.val_one, one_pow, zero_pow hpos, mul_zero,
      add_zero, zero_add, Units.val_mk0, uUnit] at hcomm
    have hdiff : (u ^ (2 * suzukiQ0 s + 1) + 1) * g.c = 0 := by
      calc
        (u ^ (2 * suzukiQ0 s + 1) + 1) * g.c
            = u ^ (2 * suzukiQ0 s + 1) * g.c + g.c := by ring
        _ = g.c + g.c := by rw [← hcomm]
        _ = 0 := CharTwo.add_self_eq_zero _
    have hne : u ^ (2 * suzukiQ0 s + 1) + 1 ≠ 0 := by
      intro hzero
      have heq : u ^ (2 * suzukiQ0 s + 1) = 1 := by
        have := congrArg (fun x : K ↦ x + 1) hzero
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
      exact hu1 ((pow_two_mul_suzukiQ0_add_one_eq_one_iff hs hcard).mp heq)
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  exact Subgroup.mem_bot.mpr (SuzukiDecomp.ext ha hb hc)

/-- Refutation of `paper.md:119`: $Z(A(P_\infty)) \ne \{S(1, 0, c) \mid c \in K\}$ and
$|Z(A(P_\infty))| = 1 \ne q$ for every $s \ge 1$ and $K = \mathbb{F}_q$. -/
public theorem refute_center_suzukiDecomp_eq_thirdCoord [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    Subgroup.center (SuzukiDecomp K s) ≠ suzukiCenterSubgroup K s ∧
      Nat.card (Subgroup.center (SuzukiDecomp K s)) = 1 ∧
      Nat.card (Subgroup.center (SuzukiDecomp K s)) ≠ suzukiQ s := by
  have hbot := center_suzukiDecomp_eq_bot (K := K) (s := s) hs hcard
  have hcard1 : Nat.card (Subgroup.center (SuzukiDecomp K s)) = 1 := by
    rw [hbot, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y ↦ Subtype.ext (by
      rw [Subgroup.mem_bot.mp x.2, Subgroup.mem_bot.mp y.2])⟩, ⟨⟨1, Subgroup.one_mem _⟩⟩⟩
  have hq : 8 ≤ suzukiQ s := suzukiQ_ge_eight hs
  refine ⟨?_, hcard1, by omega⟩
  intro heq
  have h1 : (⟨1, 0, 1⟩ : SuzukiDecomp K s) ∈ suzukiCenterSubgroup K s := ⟨rfl, rfl⟩
  rw [← heq, hbot, Subgroup.mem_bot] at h1
  have h01 : (1 : K) = 0 := congrArg SuzukiDecomp.c h1
  exact one_ne_zero h01

/-! ### Refutation 2: Commutator Subgroup & Homomorphism Impossibility (Steps 6 & 8) -/

/-- The derived subgroup of $A(P_\infty)$ equals the entire Sylow $2$-subgroup $U(q)$. -/
public theorem commutator_suzukiDecomp_eq_suzukiTwoSubgroup [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    commutator (SuzukiDecomp K s) = suzukiTwoSubgroup K s := by
  apply le_antisymm
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, mem_suzukiTwoSubgroup_iff, commutatorElement_def]
    simp
  · intro g hg
    rw [mem_suzukiTwoSubgroup_iff] at hg
    obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one hs hcard
    let uUnit : Kˣ := Units.mk0 u hu0
    have hu_add : u + 1 ≠ 0 := by
      intro hzero
      have : u = 1 := by
        have := congrArg (fun x : K ↦ x + 1) hzero
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
      exact hu1 this
    have hu_pow_add : u ^ (2 * suzukiQ0 s + 1) + 1 ≠ 0 := by
      intro hzero
      have : u ^ (2 * suzukiQ0 s + 1) = 1 := by
        have := congrArg (fun x : K ↦ x + 1) hzero
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
      exact hu1 ((pow_two_mul_suzukiQ0_add_one_eq_one_iff hs hcard).mp this)
    -- Step 1: every S(1, 0, z) is a commutator ⁅S(u⁻¹, 0, 0), S(1, 0, c₀)⁆.
    have hthird : ∀ z : K, (⟨1, 0, z⟩ : SuzukiDecomp K s) ∈ commutator (SuzukiDecomp K s) := by
      intro z
      let c₀ : K := z * (u ^ (2 * suzukiQ0 s + 1) + 1)⁻¹
      have hcomm :
          ⁅(⟨uUnit⁻¹, 0, 0⟩ : SuzukiDecomp K s), (⟨1, 0, c₀⟩ : SuzukiDecomp K s)⁆ =
            ⟨1, 0, z⟩ := by
        rw [commutatorElement_def]
        have hpos : 2 * suzukiQ0 s ≠ 0 := by
          simp only [suzukiQ0]
          positivity
        ext : 1
        · simp
        · simp
        · simp only [mul_c, inv_c, inv_a, mul_b, inv_b, inv_inv, Units.val_one, one_pow,
            one_mul, zero_pow hpos, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, zero_add,
            Units.val_mk0, inv_one, uUnit]
          calc
            u ^ (2 * suzukiQ0 s + 1) * c₀ + c₀
                = (u ^ (2 * suzukiQ0 s + 1) + 1) * c₀ := by ring
            _ = (u ^ (2 * suzukiQ0 s + 1) + 1) * (z * (u ^ (2 * suzukiQ0 s + 1) + 1)⁻¹) := rfl
            _ = z * ((u ^ (2 * suzukiQ0 s + 1) + 1) * (u ^ (2 * suzukiQ0 s + 1) + 1)⁻¹) := by ring
            _ = z * 1 := by rw [mul_inv_cancel₀ hu_pow_add]
            _ = z := mul_one z
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    -- Step 2: obtain a commutator w with w.a = 1 and w.b = g.b.
    let b₀ : K := g.b * (u + 1)⁻¹
    let w : SuzukiDecomp K s := ⁅(⟨uUnit⁻¹, 0, 0⟩ : SuzukiDecomp K s), ⟨1, b₀, 0⟩⁆
    have hw_mem : w ∈ commutator (SuzukiDecomp K s) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hw_a : w.a = 1 := by
      simp [w, commutatorElement_def]
    have hw_b : w.b = g.b := by
      simp only [w, commutatorElement_def, mul_b, inv_b, inv_a, inv_inv, Units.val_one,
        one_mul, mul_zero, zero_add, add_zero, Units.val_mk0, inv_one, uUnit]
      calc
        u * b₀ + b₀ = (u + 1) * b₀ := by ring
        _ = (u + 1) * (g.b * (u + 1)⁻¹) := rfl
        _ = g.b * ((u + 1) * (u + 1)⁻¹) := by ring
        _ = g.b * 1 := by rw [mul_inv_cancel₀ hu_add]
        _ = g.b := mul_one g.b
    -- Step 3: adjust the third coordinate by S(1, 0, w.c + g.c).
    have hg_eq : g = w * ⟨1, 0, w.c + g.c⟩ := by
      have hpos : 2 * suzukiQ0 s ≠ 0 := by
        simp only [suzukiQ0]
        positivity
      ext : 1
      · simp [hg, hw_a]
      · simp [hw_b]
      · simp only [mul_c, Units.val_one, one_pow, one_mul, zero_pow hpos, mul_zero, zero_mul,
          add_zero]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hg_eq]
    exact Subgroup.mul_mem _ hw_mem (hthird (w.c + g.c))

/-- Every element of the Sylow $2$-subgroup $U(q)$ has fourth power equal to $1$. -/
public theorem pow_four_eq_one_of_mem_suzukiTwoSubgroup {g : SuzukiDecomp K s}
    (hg : g ∈ suzukiTwoSubgroup K s) : g ^ 4 = 1 := by
  rw [mem_suzukiTwoSubgroup_iff] at hg
  have hsq : g ^ 2 = ⟨1, 0, g.b ^ (2 * suzukiQ0 s + 1)⟩ := by
    rw [sq]
    ext : 1
    · simp [hg]
    · simp [hg, CharTwo.add_self_eq_zero]
    · simp only [mul_c, hg, Units.val_one, one_pow, one_mul]
      calc
        g.c + g.b ^ (2 * suzukiQ0 s) * g.b + g.c
            = (g.c + g.c) + g.b ^ (2 * suzukiQ0 s + 1) := by rw [pow_succ]; ring
        _ = g.b ^ (2 * suzukiQ0 s + 1) := by rw [CharTwo.add_self_eq_zero, zero_add]
  have h4 : g ^ 4 = (g ^ 2) * (g ^ 2) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
  rw [h4, hsq]
  have hpos : 2 * suzukiQ0 s ≠ 0 := by
    simp only [suzukiQ0]
    positivity
  ext : 1
  · simp
  · simp
  · simp [zero_pow hpos, CharTwo.add_self_eq_zero]

/-- Structural impossibility theorem: every group homomorphism $\phi : A(P_\infty) \to A(P_\infty)$
whose image lies in $U(q)$ (including any homomorphism into $\{S(1, 0, c)\}$) is identically
trivial. -/
public theorem monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (φ : SuzukiDecomp K s →* SuzukiDecomp K s)
    (hφ : ∀ g, φ g ∈ suzukiTwoSubgroup K s) (g : SuzukiDecomp K s) :
    φ g = 1 := by
  -- Step 1: φ vanishes on every scaling element S(a, 0, 0), since its order divides both q - 1 and
  -- 4.
  have hscale : ∀ a : Kˣ, φ ⟨a, 0, 0⟩ = 1 := by
    intro a
    have hpow_mk : ∀ n : ℕ, (⟨a, 0, 0⟩ : SuzukiDecomp K s) ^ n = ⟨a ^ n, 0, 0⟩ := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ, ih]
        ext : 1
        · rw [mul_a, pow_succ]
        · simp
        · simp
    have hq_sub : (⟨a, 0, 0⟩ : SuzukiDecomp K s) ^ (suzukiQ s - 1) = 1 := by
      rw [hpow_mk]
      ext : 1
      · apply Units.ext
        rw [one_a, Units.val_pow_eq_pow_val, Units.val_one]
        have hmul : (a : K) ^ (suzukiQ s - 1) * (a : K) = (a : K) := by
          have hq1 : 1 ≤ suzukiQ s := by
            have := suzukiQ_ge_eight hs
            omega
          rw [← pow_succ, Nat.sub_add_cancel hq1, pow_suzukiQ_eq_self hcard]
        exact mul_right_cancel₀ a.ne_zero (by simpa only [one_mul] using hmul)
      · rfl
      · rfl
    have hφ_sub : (φ ⟨a, 0, 0⟩) ^ (suzukiQ s - 1) = 1 := by
      rw [← map_pow, hq_sub, map_one]
    have hφ_four : (φ ⟨a, 0, 0⟩) ^ 4 = 1 :=
      pow_four_eq_one_of_mem_suzukiTwoSubgroup (hφ _)
    have hφ_q : (φ ⟨a, 0, 0⟩) ^ (suzukiQ s) = 1 := by
      have hdiv : suzukiQ s = 4 * 2 ^ (2 * s - 1) := by
        simp only [suzukiQ]
        have hexp : 2 * s + 1 = 2 + (2 * s - 1) := by omega
        rw [hexp, pow_add]
        norm_num
      rw [hdiv, pow_mul, hφ_four, one_pow]
    have hq1 : 1 ≤ suzukiQ s := by
      have := suzukiQ_ge_eight hs
      omega
    have hmul : (φ ⟨a, 0, 0⟩) ^ (suzukiQ s - 1) * φ ⟨a, 0, 0⟩ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hq1, hφ_q]
    simpa only [hφ_sub, one_mul] using hmul
  -- Step 2: φ vanishes on U(q) = [A(P_∞), A(P_∞)] via conjugation by S(u⁻¹, 0, 0).
  obtain ⟨u, hu0, hu1⟩ := exists_ne_zero_ne_one hs hcard
  let uUnit : Kˣ := Units.mk0 u hu0
  have hu_add : u + 1 ≠ 0 := by
    intro hzero
    have : u = 1 := by
      have := congrArg (fun x : K ↦ x + 1) hzero
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
    exact hu1 this
  have hu_pow_add : u ^ (2 * suzukiQ0 s + 1) + 1 ≠ 0 := by
    intro hzero
    have : u ^ (2 * suzukiQ0 s + 1) = 1 := by
      have := congrArg (fun x : K ↦ x + 1) hzero
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
    exact hu1 ((pow_two_mul_suzukiQ0_add_one_eq_one_iff hs hcard).mp this)
  have hφ_third : ∀ z : K, φ ⟨1, 0, z⟩ = 1 := by
    intro z
    let c₀ : K := z * (u ^ (2 * suzukiQ0 s + 1) + 1)⁻¹
    have hcomm :
        ⁅(⟨uUnit⁻¹, 0, 0⟩ : SuzukiDecomp K s), (⟨1, 0, c₀⟩ : SuzukiDecomp K s)⁆ = ⟨1, 0, z⟩ := by
      rw [commutatorElement_def]
      have hpos : 2 * suzukiQ0 s ≠ 0 := by
        simp only [suzukiQ0]
        positivity
      ext : 1
      · simp
      · simp
      · simp only [mul_c, inv_c, inv_a, mul_b, inv_b, inv_inv, Units.val_one, one_pow,
          one_mul, zero_pow hpos, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, zero_add,
          Units.val_mk0, inv_one, uUnit]
        calc
          u ^ (2 * suzukiQ0 s + 1) * c₀ + c₀
              = (u ^ (2 * suzukiQ0 s + 1) + 1) * c₀ := by ring
          _ = z * ((u ^ (2 * suzukiQ0 s + 1) + 1) * (u ^ (2 * suzukiQ0 s + 1) + 1)⁻¹) := by
                dsimp only [c₀]; ring
          _ = z := by rw [mul_inv_cancel₀ hu_pow_add, mul_one]
    rw [← hcomm, commutatorElement_def]
    simp [map_mul, map_inv, hscale]
  -- Step 3: decompose arbitrary g = S(g.a, 0, 0) * w * S(1, 0, w.c + g.c).
  let b₀ : K := g.b * (u + 1)⁻¹
  let w : SuzukiDecomp K s := ⁅(⟨uUnit⁻¹, 0, 0⟩ : SuzukiDecomp K s), ⟨1, b₀, 0⟩⁆
  have hw_a : w.a = 1 := by simp [w, commutatorElement_def]
  have hw_b : w.b = g.b := by
    simp only [w, commutatorElement_def, mul_b, inv_b, inv_a, inv_inv, Units.val_one,
      one_mul, mul_zero, zero_add, add_zero, Units.val_mk0, inv_one, uUnit]
    calc
      u * b₀ + b₀ = (u + 1) * b₀ := by ring
      _ = g.b * ((u + 1) * (u + 1)⁻¹) := by dsimp only [b₀]; ring
      _ = g.b := by rw [mul_inv_cancel₀ hu_add, mul_one]
  have hφ_w : φ w = 1 := by
    simp [w, commutatorElement_def, map_mul, map_inv, hscale]
  have hg_eq : g = ⟨g.a, 0, 0⟩ * (w * ⟨1, 0, w.c + g.c⟩) := by
    have hpos : 2 * suzukiQ0 s ≠ 0 := by
      simp only [suzukiQ0]
      positivity
    ext : 1
    · simp [hw_a]
    · simp [hw_a, hw_b]
    · simp only [mul_c, Units.val_one, one_pow, one_mul, zero_pow hpos, mul_zero, zero_mul,
        add_zero, zero_add]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hg_eq, map_mul, map_mul, hscale, hφ_w, hφ_third, one_mul, one_mul]

/-- Corollary: every group homomorphism $A(P_\infty) \to U(q)$ is identically trivial. -/
public theorem monoidHom_to_suzukiTwoSubgroup_eq_one [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (φ : SuzukiDecomp K s →* suzukiTwoSubgroup K s) (g : SuzukiDecomp K s) :
    φ g = 1 := by
  apply Subtype.ext
  exact monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one hs hcard
    ((suzukiTwoSubgroup K s).subtype.comp φ) (fun x ↦ (φ x).2) g

/-- Corollary: every group homomorphism $A(P_\infty) \to \{S(1, 0, c) \mid c \in K\}$ is
identically trivial. -/
public theorem monoidHom_to_suzukiCenterSubgroup_eq_one [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s)
    (φ : SuzukiDecomp K s →* suzukiCenterSubgroup K s) (g : SuzukiDecomp K s) :
    φ g = 1 := by
  apply Subtype.ext
  exact monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one hs hcard
    ((suzukiCenterSubgroup K s).subtype.comp φ)
    (fun x ↦ suzukiCenterSubgroup_le_suzukiTwoSubgroup (φ x).2) g

omit [CharP K 2] in
/-- The paper's Step 6 map $f_1(S(a_1, a_2, a_3)) = S(1, a_1, a_2)$ (`paper.md:135`). -/
@[expose]
public def paperF1 (g : SuzukiDecomp K s) : SuzukiDecomp K s :=
  ⟨1, (g.a : K), g.b⟩

omit [CharP K 2] in
@[simp]
public theorem paperF1_a (g : SuzukiDecomp K s) : (paperF1 g).a = 1 := rfl

omit [CharP K 2] in
@[simp]
public theorem paperF1_b (g : SuzukiDecomp K s) : (paperF1 g).b = (g.a : K) := rfl

omit [CharP K 2] in
@[simp]
public theorem paperF1_c (g : SuzukiDecomp K s) : (paperF1 g).c = g.b := rfl

omit [CharP K 2] in
/-- The paper's Step 8 coordinate map $f_2(S(a_1, a_2, a_3)) = S(1, 0, a_2)$ (`paper.md:138`). -/
@[expose]
public def paperF2 (g : SuzukiDecomp K s) : SuzukiDecomp K s :=
  ⟨1, 0, g.b⟩

omit [CharP K 2] in
@[simp]
public theorem paperF2_a (g : SuzukiDecomp K s) : (paperF2 g).a = 1 := rfl

omit [CharP K 2] in
@[simp]
public theorem paperF2_b (g : SuzukiDecomp K s) : (paperF2 g).b = 0 := rfl

omit [CharP K 2] in
@[simp]
public theorem paperF2_c (g : SuzukiDecomp K s) : (paperF2 g).c = g.b := rfl

/-- Refutation of Step 6 (`paper.md:135`): $f_1(S(a_1, a_2, a_3)) = S(1, a_1, a_2)$ does not
preserve the identity element and is not a group homomorphism on $A(P_\infty)$. -/
public theorem refute_paperF1_hom :
    paperF1 (1 : SuzukiDecomp K s) ≠ 1 ∧
      ¬ ∃ φ : SuzukiDecomp K s →* SuzukiDecomp K s, ∀ g, φ g = paperF1 g := by
  have h1 : paperF1 (1 : SuzukiDecomp K s) ≠ 1 := by
    intro h
    exact one_ne_zero (congrArg SuzukiDecomp.b h)
  refine ⟨h1, ?_⟩
  rintro ⟨φ, hφ⟩
  exact h1 (by rw [← hφ 1, map_one])

/-- Refutation of Step 8 (`paper.md:138`): extending $f_2(S(a_1, a_2, a_3)) = S(1, 0, a_2)$ to
$A(P_\infty)$ is not a group homomorphism for any $s \ge 1$. -/
public theorem refute_paperF2_hom [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    ¬ ∃ φ : SuzukiDecomp K s →* SuzukiDecomp K s, ∀ g, φ g = paperF2 g := by
  rintro ⟨φ, hφ⟩
  have htriv := monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one hs hcard φ
    (fun g ↦ by rw [hφ g]; rfl) ⟨1, 1, 0⟩
  rw [hφ ⟨1, 1, 0⟩] at htriv
  exact one_ne_zero (congrArg SuzukiDecomp.c htriv)

/-! ### Refutation 3: Step 7 Product Exponent (`paper.md:136`) -/

/-- Exact third coordinate of $f_1(g) \cdot S(1, b, 0)$ in $A(P_\infty)$: the exponent on $b$ is
$2 q_0$, not $q_0$. -/
public theorem paperF1_mul_secondCoord_c (g : SuzukiDecomp K s) (b : K) :
    (paperF1 g * ⟨1, b, 0⟩).c = g.b + (g.a : K) * b ^ (2 * suzukiQ0 s) := by
  simp only [mul_c, paperF1_b, paperF1_c, Units.val_one, one_pow, one_mul, add_zero]
  ring

/-- Refutation of the Step 7 product formula (`paper.md:136`): for every $s \in \mathbb{N}$ and
every $b \in \mathbb{F}_q \setminus \{0, 1\}$, the third coordinate of
$f_1(g) \cdot S(1, b, 0)$ differs from $g.b + g.a \cdot b^{q_0}$. -/
public theorem refute_step7_product_formula [Fintype K]
    (hcard : Fintype.card K = suzukiQ s)
    (g : SuzukiDecomp K s) {b : K} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (paperF1 g * ⟨1, b, 0⟩).c ≠ g.b + (g.a : K) * b ^ (suzukiQ0 s) := by
  rw [paperF1_mul_secondCoord_c]
  intro heq
  have hmul : (g.a : K) * b ^ (2 * suzukiQ0 s) = (g.a : K) * b ^ (suzukiQ0 s) :=
    add_left_cancel heq
  have hpow : b ^ (2 * suzukiQ0 s) = b ^ (suzukiQ0 s) := mul_left_cancel₀ g.a.ne_zero hmul
  rw [two_mul, pow_add] at hpow
  have hq0_eq : b ^ (suzukiQ0 s) = 1 :=
    mul_left_cancel₀ (pow_ne_zero _ hb0) (by simpa only [mul_one] using hpow)
  have hb_eq : b = 1 := by
    have hpow2 : (b ^ (suzukiQ0 s)) ^ (2 * suzukiQ0 s) = 1 := by rw [hq0_eq, one_pow]
    have hexp : suzukiQ0 s * (2 * suzukiQ0 s) = suzukiQ s := by
      rw [suzukiQ_eq_two_mul_sq]; ring
    rw [← pow_mul, hexp, pow_suzukiQ_eq_self hcard] at hpow2
    exact hpow2
  exact hb1 hb_eq

/-! ### Refutation 4: Conclusion Subgroup Claim (`paper.md:205`) -/

/-- Refutation of `paper.md:205`: the set $\{S(1, b, 0) \mid b \in K\}$ used for $\beta_{(1)}$
blocks is not a subgroup of $A(P_\infty)$ (nor of $U(q)$). -/
public theorem refute_secondCoord_isSubgroup :
    ¬ ∃ H : Subgroup (SuzukiDecomp K s),
      (H : Set (SuzukiDecomp K s)) = {g | g.a = 1 ∧ g.c = 0} := by
  rintro ⟨H, hH⟩
  have hmem : (⟨1, 1, 0⟩ : SuzukiDecomp K s) ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact ⟨rfl, rfl⟩
  have hsq : (⟨1, 1, 0⟩ : SuzukiDecomp K s) * ⟨1, 1, 0⟩ ∈ H := H.mul_mem hmem hmem
  rw [← SetLike.mem_coe, hH] at hsq
  have hc : ((⟨1, 1, 0⟩ : SuzukiDecomp K s) * ⟨1, 1, 0⟩).c = 0 := hsq.2
  simp only [mul_c, Units.val_one, one_pow, one_mul, mul_zero, zero_add, add_zero] at hc
  exact one_ne_zero hc

/-! ### Refutation 5: Remark 1 Claim $U(q) \cong \mathrm{PGL}(3, \mathbb{F}_q)$ (`paper.md:59`) -/

private def upperUnitriangular3 (u v w : K) : Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then u
    else if i = 1 ∧ j = 2 then v
    else if i = 0 ∧ j = 2 then w
    else 0
  inv := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then -u
    else if i = 1 ∧ j = 2 then -v
    else if i = 0 ∧ j = 2 then u * v - w
    else 0
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring

private def diagUnit0 (a : Kˣ) : Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.diagonal ![((a : K)), 1, 1]
  inv := Matrix.diagonal ![((a⁻¹ : K)), 1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

private def diagUnit1 (a : Kˣ) : Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.diagonal ![1, ((a : K)), 1]
  inv := Matrix.diagonal ![1, ((a⁻¹ : K)), 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Refutation of Remark 1 (`paper.md:59`): the order-$q^2$ Suzuki $2$-subgroup $U(q)$ is not
isomorphic to $\mathrm{PGL}(3, K) = \mathrm{GL}_3(K) / Z(\mathrm{GL}_3(K))$, because
$|\mathrm{PGL}(3, K)| \ge q^3 > q^2 = |U(q)|$. -/
public theorem refute_suzukiTwoSubgroup_iso_pgl3 [Fintype K]
    (hs : 1 ≤ s) (hcard : Fintype.card K = suzukiQ s) :
    IsEmpty (suzukiTwoSubgroup K s ≃*
      (Matrix.GeneralLinearGroup (Fin 3) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) K))) := by
  constructor
  intro e
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_ne_one hs hcard
  let aUnit : Kˣ := Units.mk0 a ha0
  have ha_sub : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  let f : K × K × K →
      Matrix.GeneralLinearGroup (Fin 3) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) K) :=
    fun t ↦ QuotientGroup.mk (upperUnitriangular3 t.1 t.2.1 t.2.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ heq
    have hmem :
        (upperUnitriangular3 u₁ v₁ w₁)⁻¹ * upperUnitriangular3 u₂ v₂ w₂ ∈
          Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) K) :=
      QuotientGroup.eq.mp heq
    rw [Subgroup.mem_center_iff] at hmem
    let C := (upperUnitriangular3 u₁ v₁ w₁)⁻¹ * upperUnitriangular3 u₂ v₂ w₂
    have hcomm0 : diagUnit0 aUnit * C = C * diagUnit0 aUnit := hmem (diagUnit0 aUnit)
    have hcomm1 : diagUnit1 aUnit * C = C * diagUnit1 aUnit := hmem (diagUnit1 aUnit)
    have h01 : (diagUnit0 aUnit * C).val 0 1 = (C * diagUnit0 aUnit).val 0 1 :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) K ↦ M.val 0 1) hcomm0
    have h02 : (diagUnit0 aUnit * C).val 0 2 = (C * diagUnit0 aUnit).val 0 2 :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) K ↦ M.val 0 2) hcomm0
    have h12 : (diagUnit1 aUnit * C).val 1 2 = (C * diagUnit1 aUnit).val 1 2 :=
      congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) K ↦ M.val 1 2) hcomm1
    have hC01 : C.val 0 1 = u₂ - u₁ := by
      change ((upperUnitriangular3 u₁ v₁ w₁).inv * (upperUnitriangular3 u₂ v₂ w₂).val) 0 1 = _
      simp [upperUnitriangular3, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have hC12 : C.val 1 2 = v₂ - v₁ := by
      change ((upperUnitriangular3 u₁ v₁ w₁).inv * (upperUnitriangular3 u₂ v₂ w₂).val) 1 2 = _
      simp [upperUnitriangular3, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have hC02 : C.val 0 2 = w₂ - w₁ - u₁ * (v₂ - v₁) := by
      change ((upperUnitriangular3 u₁ v₁ w₁).inv * (upperUnitriangular3 u₂ v₂ w₂).val) 0 2 = _
      simp [upperUnitriangular3, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    have hD0_01 : a * C.val 0 1 = C.val 0 1 := by
      simpa [diagUnit0, Matrix.mul_apply, Fin.sum_univ_three, aUnit] using h01
    have hD0_02 : a * C.val 0 2 = C.val 0 2 := by
      simpa [diagUnit0, Matrix.mul_apply, Fin.sum_univ_three, aUnit] using h02
    have hD1_12 : a * C.val 1 2 = C.val 1 2 := by
      simpa [diagUnit1, Matrix.mul_apply, Fin.sum_univ_three, aUnit] using h12
    have hzero01 : C.val 0 1 = 0 := by
      have : (a - 1) * C.val 0 1 = 0 := by linear_combination hD0_01
      exact (mul_eq_zero.mp this).resolve_left ha_sub
    have hzero12 : C.val 1 2 = 0 := by
      have : (a - 1) * C.val 1 2 = 0 := by linear_combination hD1_12
      exact (mul_eq_zero.mp this).resolve_left ha_sub
    have hzero02 : C.val 0 2 = 0 := by
      have : (a - 1) * C.val 0 2 = 0 := by linear_combination hD0_02
      exact (mul_eq_zero.mp this).resolve_left ha_sub
    have hu : u₁ = u₂ := by linear_combination -hC01.symm.trans hzero01
    have hv : v₁ = v₂ := by linear_combination -hC12.symm.trans hzero12
    have hw : w₁ = w₂ := by
      rw [hC02, hv, sub_self, mul_zero, sub_zero] at hzero02
      exact (sub_eq_zero.mp hzero02).symm
    exact Prod.ext hu (Prod.ext hv hw)
  have hle : Nat.card (K × K × K) ≤
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) K)) :=
    Nat.card_le_card_of_injective f hf_inj
  have hcard_pgl :
      Nat.card (Matrix.GeneralLinearGroup (Fin 3) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin 3) K)) = (Fintype.card K) ^ 2 := by
    rw [← Nat.card_congr e.toEquiv, natCard_suzukiTwoSubgroup]
  have hcard_prod : Nat.card (K × K × K) = (Fintype.card K) ^ 3 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card]
    ring
  rw [hcard_prod, hcard_pgl, hcard] at hle
  have hq : 8 ≤ suzukiQ s := suzukiQ_ge_eight hs
  nlinarith

end SubgroupsAndStructure

end SuzukiDecompGroup

section NonVacuity

/-- Unconditional intended-domain non-vacuity witness for the Suzuki base field and decomposition
group over $\mathbb{F}_8$ ($s = 1$, $q_0 = 2$, $q = 8$, $|A(P_\infty)| = 448$, $|U(8)| = 64$,
$|Z(A(P_\infty))| = 1$). -/
public theorem galoisField_two_three_witness :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      1 ≤ (1 : ℕ) ∧
      Fintype.card K = suzukiQ 1 ∧
      Nat.card (SuzukiDecomp K 1) = 448 ∧
      Nat.card (suzukiTwoSubgroup K 1) = 64 ∧
      Nat.card (Subgroup.center (SuzukiDecomp K 1)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = suzukiQ 1 := by
    simpa [suzukiQ] using GaloisField.card 2 3 (by decide)
  have hchar : CharP (GaloisField 2 3) 2 := charP_two_of_card_eq_suzukiQ hcard
  refine ⟨GaloisField 2 3, inferInstance, inferInstance, hchar, le_rfl, hcard, ?_, ?_, ?_⟩
  · rw [natCard_suzukiDecomp, hcard]
    norm_num [suzukiQ]
  · rw [natCard_suzukiTwoSubgroup, hcard]
    norm_num [suzukiQ]
  · exact (refute_center_suzukiDecomp_eq_thirdCoord (K := GaloisField 2 3) (s := 1)
      le_rfl hcard).2.1

end NonVacuity

end Papers.arxiv_2504_07318

end
