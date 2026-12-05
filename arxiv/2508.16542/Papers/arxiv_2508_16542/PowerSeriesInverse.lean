module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "A Novel Approach to
   find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and
   Integrable mKdV Equations", arXiv:2508.16542 (v1), https://arxiv.org/abs/2508.16542v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16542.Defs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multiplicative Inverse of Formal Power Series and Series Summation Techniques

This module formalizes Section 3 of Prakash Kumar Das, *A Novel Approach to find Exact Solutions
of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable mKdV Equations*
(`arXiv:2508.16542v1`), together with the shift-by-$\zeta$ factorization used when the constant
coefficient vanishes.

## Main declarations

- `Papers.arxiv_2508_16542.PowerSeries.IsMultInverse`: predicate asserting that $B(\zeta)$ is a
  multiplicative inverse of $A(\zeta)$ over a commutative ring $R$ with $a_0 \in R^\times$.
- `Papers.arxiv_2508_16542.existsUnique_isMultInverse` and
  `Papers.arxiv_2508_16542.existsUnique_isMultInverse_field`: existence and uniqueness of the
  multiplicative inverse in $R\llbracket X \rrbracket$ and $K\llbracket X \rrbracket$.
- `Papers.arxiv_2508_16542.coeff_invOfUnit_eq_multInvRec` and
  `Papers.arxiv_2508_16542.mul_mk_eq_one_of_rec`: equivalence between the multiplicative inverse
  $A(\zeta)^{-1}$ and the recurrence `multInvRec`.
- `Papers.arxiv_2508_16542.shift_eq_mk_coeff_succ` and
  `Papers.arxiv_2508_16542.mul_invOfUnit_shift_eq_X`: shift factorization
  $A(\zeta) = \zeta A_1(\zeta)$ and $A(\zeta) A_1(\zeta)^{-1} = \zeta$.
- `Papers.arxiv_2508_16542.eq_sum_range_of_coeff_eq_zero_gt` and
  `Papers.arxiv_2508_16542.hasSum_eq_inv_sum_range`: formal and analytic truncation theorems
  for finite-support inverse series.
- `Papers.arxiv_2508_16542.one_sub_C_mul_X_mul_mk_eq_of_geomTail`,
  `Papers.arxiv_2508_16542.hasSum_geomTail`, and
  `Papers.arxiv_2508_16542.hasSum_eq_inv_geomTailSum_of_cauchy`: formal generating identity and
  analytic summation for geometric-tail inverse series.

## Source correspondence

- Definition 3.1 (`mvp.tex:200-203`): `PowerSeries.IsMultInverse`, `existsUnique_isMultInverse`,
  `existsUnique_isMultInverse_field`.
- Recurrence `\eqref{mi1}` (`mvp.tex:205-208`): `coeff_invOfUnit_eq_multInvRec`,
  `mul_mk_eq_one_of_rec`, `mk_mul_eq_one_of_rec`.
- Shift-by-$\zeta$ reduction (`mvp.tex:402`, `mvp.tex:676`): `shift_eq_mk_coeff_succ`,
  `mul_invOfUnit_shift_eq_X`.
- Section 3.1, Technique 1 (`mvp.tex:212`): `eq_sum_range_of_coeff_eq_zero_gt`,
  `hasSum_mul_sum_range_eq_one`, `hasSum_eq_inv_sum_range`.
- Section 3.1, Technique 2 (`mvp.tex:213`): `one_sub_C_mul_X_mul_mk_eq_of_geomTail`,
  `hasSum_geomTail`, `hasSum_geomTail_real`, `hasSum_eq_inv_geomTailSum_of_cauchy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16542

open Finset BigOperators

/-! ### Multiplicative inverse of formal power series -/

/-- A formal power series $B(\zeta) = \sum_{n=0}^\infty b_n \zeta^n$ over a commutative ring $R$
is a multiplicative inverse of $A(\zeta) = \sum_{n=0}^\infty a_n \zeta^n$ if the constant
coefficient $a_0$ is a unit in $R$ and $A(\zeta) \cdot B(\zeta) = 1$. -/
def PowerSeries.IsMultInverse {R : Type*} [CommRing R] (A B : PowerSeries R) : Prop :=
  IsUnit (PowerSeries.constantCoeff A) ∧ A * B = 1

@[simp]
theorem PowerSeries.isMultInverse_iff {R : Type*} [CommRing R] (A B : PowerSeries R) :
    PowerSeries.IsMultInverse A B ↔ IsUnit (PowerSeries.constantCoeff A) ∧ A * B = 1 :=
  Iff.rfl

theorem PowerSeries.isMultInverse_def {R : Type*} [CommRing R] (A B : PowerSeries R) :
    PowerSeries.IsMultInverse A B = (IsUnit (PowerSeries.constantCoeff A) ∧ A * B = 1) :=
  propext (PowerSeries.isMultInverse_iff A B)

/-- `PowerSeries.invOfUnit A u` is a multiplicative inverse of `A` whenever `u` equals the
constant coefficient of `A`. -/
theorem isMultInverse_invOfUnit {R : Type*} [CommRing R] (A : PowerSeries R) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) :
    PowerSeries.IsMultInverse A (PowerSeries.invOfUnit A u) :=
  ⟨⟨u, hu⟩, PowerSeries.mul_invOfUnit A u hu.symm⟩

/-- Any multiplicative inverse `B` of `A` over a commutative ring equals `PowerSeries.invOfUnit A u`
when `(u : R) = PowerSeries.constantCoeff A`. -/
theorem eq_invOfUnit_of_isMultInverse {R : Type*} [CommRing R] {A B : PowerSeries R}
    (hB : PowerSeries.IsMultInverse A B) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) :
    B = PowerSeries.invOfUnit A u := by
  calc
    B = 1 * B := (one_mul B).symm
    _ = (PowerSeries.invOfUnit A u * A) * B := by
        rw [PowerSeries.invOfUnit_mul A u hu.symm]
    _ = PowerSeries.invOfUnit A u * (A * B) := mul_assoc _ _ _
    _ = PowerSeries.invOfUnit A u := by rw [hB.2, mul_one]

/-- Uniqueness of the multiplicative inverse of a formal power series over a commutative ring. -/
theorem isMultInverse_unique {R : Type*} [CommRing R] {A B₁ B₂ : PowerSeries R}
    (h₁ : PowerSeries.IsMultInverse A B₁) (h₂ : PowerSeries.IsMultInverse A B₂) :
    B₁ = B₂ := by
  rcases h₁.1 with ⟨u, hu⟩
  exact (eq_invOfUnit_of_isMultInverse h₁ u hu).trans
    (eq_invOfUnit_of_isMultInverse h₂ u hu).symm

/-- Existence and uniqueness of the multiplicative inverse of a formal power series over a
commutative ring when the constant coefficient is a unit. -/
theorem existsUnique_isMultInverse {R : Type*} [CommRing R] {A : PowerSeries R}
    (hu : IsUnit (PowerSeries.constantCoeff A)) :
    ∃! B : PowerSeries R, PowerSeries.IsMultInverse A B := by
  rcases hu with ⟨u, h⟩
  exact ⟨PowerSeries.invOfUnit A u, isMultInverse_invOfUnit A u h,
    fun _ hB ↦ eq_invOfUnit_of_isMultInverse hB u h⟩

/-- Over a field $K$, `A⁻¹` is a multiplicative inverse of `A` whenever `constantCoeff A ≠ 0`. -/
theorem isMultInverse_inv {K : Type*} [Field K] {A : PowerSeries K}
    (hA : PowerSeries.constantCoeff A ≠ 0) :
    PowerSeries.IsMultInverse A A⁻¹ :=
  ⟨isUnit_iff_ne_zero.mpr hA, PowerSeries.mul_inv_cancel A hA⟩

/-- Over a field $K$, any multiplicative inverse `B` of `A` equals `A⁻¹`. -/
theorem eq_inv_of_isMultInverse {K : Type*} [Field K] {A B : PowerSeries K}
    (hB : PowerSeries.IsMultInverse A B) :
    B = A⁻¹ := by
  have hA : PowerSeries.constantCoeff A ≠ 0 := isUnit_iff_ne_zero.mp hB.1
  exact (PowerSeries.eq_inv_iff_mul_eq_one hA).mpr (by rw [mul_comm, hB.2])

/-- Over a field $K$, there exists a unique multiplicative inverse of `A` whenever
`PowerSeries.constantCoeff A ≠ 0`. -/
theorem existsUnique_isMultInverse_field {K : Type*} [Field K] {A : PowerSeries K}
    (hA : PowerSeries.constantCoeff A ≠ 0) :
    ∃! B : PowerSeries K, PowerSeries.IsMultInverse A B :=
  ⟨A⁻¹, isMultInverse_inv hA, fun _ hB ↦ eq_inv_of_isMultInverse hB⟩

/-! ### Recursive coefficient formula and shift-by-$\zeta$ reduction -/

/-- The coefficients of `PowerSeries.invOfUnit A u` satisfy the recurrence `multInvRec`. -/
theorem coeff_invOfUnit_eq_multInvRec {R : Type*} [CommRing R] (A : PowerSeries R) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit A u) =
      multInvRec (fun k ↦ PowerSeries.coeff k A) (u⁻¹ : Rˣ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
        multInvRec_zero]
    | succ k =>
      have hmul : PowerSeries.coeff (k + 1) (A * PowerSeries.invOfUnit A u) = 0 := by
        rw [PowerSeries.mul_invOfUnit A u hu.symm, PowerSeries.coeff_one]
        simp
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.invOfUnit A u)),
        Finset.sum_range_succ'] at hmul
      have h0 : PowerSeries.coeff 0 A * PowerSeries.coeff (k + 1 - 0) (PowerSeries.invOfUnit A u) =
          (u : R) * PowerSeries.coeff (k + 1) (PowerSeries.invOfUnit A u) := by
        rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu]
      have hsum : ∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff (j + 1) A *
            PowerSeries.coeff (k + 1 - (j + 1)) (PowerSeries.invOfUnit A u) =
          ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff (j + 1) A *
              multInvRec (fun m ↦ PowerSeries.coeff m A) (u⁻¹ : Rˣ) (k - j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub]
        have hlt : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
        rw [ih (k - j) hlt]
      rw [h0, hsum, add_eq_zero_iff_eq_neg'] at hmul
      have hsol := congr_arg (fun x : R ↦ (u⁻¹ : Rˣ) * x) hmul
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_neg, ← neg_mul] at hsol
      rw [multInvRec_succ]
      exact hsol

/-- Over a field $K$, the coefficients of `A⁻¹` satisfy `multInvRec` when `constantCoeff A ≠ 0`. -/
theorem coeff_inv_eq_multInvRec {K : Type*} [Field K] (A : PowerSeries K)
    (hA : PowerSeries.constantCoeff A ≠ 0) (n : ℕ) :
    PowerSeries.coeff n A⁻¹ =
      multInvRec (fun k ↦ PowerSeries.coeff k A) (PowerSeries.constantCoeff A)⁻¹ n := by
  have h := coeff_invOfUnit_eq_multInvRec A (Units.mk0 _ hA) rfl n
  simpa using h

/-- Any sequence `b : ℕ → R` satisfying the recurrence initial value and step equals
`multInvRec a uInv`. -/
theorem eq_multInvRec_of_rec {R : Type*} [Ring R] (a : ℕ → R) (uInv : R) (b : ℕ → R)
    (hb0 : b 0 = uInv)
    (hbsucc : ∀ k, b (k + 1) = -uInv * ∑ j ∈ Finset.range (k + 1), a (j + 1) * b (k - j))
    (n : ℕ) :
    b n = multInvRec a uInv n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hb0, multInvRec_zero]
    | succ k =>
      rw [hbsucc k, multInvRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
      rw [ih (k - j) hlt]

/-- A sequence `b : ℕ → R` satisfying the multiplicative-inverse recurrence defines the same
formal power series as `PowerSeries.invOfUnit A u`. -/
theorem mk_eq_invOfUnit_of_rec {R : Type*} [CommRing R] (A : PowerSeries R) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) (b : ℕ → R)
    (hb0 : b 0 = (u⁻¹ : Rˣ))
    (hbsucc : ∀ k, b (k + 1) =
      -(u⁻¹ : Rˣ) * ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (j + 1) A * b (k - j)) :
    PowerSeries.mk b = PowerSeries.invOfUnit A u := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_invOfUnit_eq_multInvRec A u hu n]
  exact eq_multInvRec_of_rec (fun k ↦ PowerSeries.coeff k A) (u⁻¹ : Rˣ) b hb0 hbsucc n

/-- Converse of the recurrence: if `b` satisfies the multiplicative-inverse recurrence for `A`,
then `A * PowerSeries.mk b = 1`. -/
theorem mul_mk_eq_one_of_rec {R : Type*} [CommRing R] (A : PowerSeries R) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) (b : ℕ → R)
    (hb0 : b 0 = (u⁻¹ : Rˣ))
    (hbsucc : ∀ k, b (k + 1) =
      -(u⁻¹ : Rˣ) * ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (j + 1) A * b (k - j)) :
    A * PowerSeries.mk b = 1 := by
  rw [mk_eq_invOfUnit_of_rec A u hu b hb0 hbsucc, PowerSeries.mul_invOfUnit A u hu.symm]

/-- Left-inverse form of the recurrence converse: if `b` satisfies the multiplicative-inverse
recurrence for `A`, then `PowerSeries.mk b * A = 1`. -/
theorem mk_mul_eq_one_of_rec {R : Type*} [CommRing R] (A : PowerSeries R) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A) (b : ℕ → R)
    (hb0 : b 0 = (u⁻¹ : Rˣ))
    (hbsucc : ∀ k, b (k + 1) =
      -(u⁻¹ : Rˣ) * ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (j + 1) A * b (k - j)) :
    PowerSeries.mk b * A = 1 := by
  rw [mul_comm, mul_mk_eq_one_of_rec A u hu b hb0 hbsucc]

/-- If `A = PowerSeries.X * A₁`, then `A₁` is recovered by shifting the coefficients of `A`. -/
theorem shift_eq_mk_coeff_succ {R : Type*} [Semiring R] {A A₁ : PowerSeries R}
    (hA : A = PowerSeries.X * A₁) :
    A₁ = PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) A) := by
  ext n
  rw [PowerSeries.coeff_mk, hA, PowerSeries.coeff_succ_X_mul]

/-- Shift-by-`X` multiplicative inverse identity: if `A = PowerSeries.X * A₁` and `u` is the unit
constant coefficient of `A₁`, then `A * PowerSeries.invOfUnit A₁ u = PowerSeries.X`. -/
theorem mul_invOfUnit_shift_eq_X {R : Type*} [CommRing R] {A A₁ : PowerSeries R}
    (hA : A = PowerSeries.X * A₁) (u : Rˣ)
    (hu : (u : R) = PowerSeries.constantCoeff A₁) :
    A * PowerSeries.invOfUnit A₁ u = PowerSeries.X := by
  calc
    A * PowerSeries.invOfUnit A₁ u = (PowerSeries.X * A₁) * PowerSeries.invOfUnit A₁ u := by
      rw [hA]
    _ = PowerSeries.X * (A₁ * PowerSeries.invOfUnit A₁ u) := mul_assoc _ _ _
    _ = PowerSeries.X * 1 := by rw [PowerSeries.mul_invOfUnit A₁ u hu.symm]
    _ = PowerSeries.X := mul_one _

/-- If `PowerSeries.constantCoeff A = 0`, then `A` factors as `PowerSeries.X` times its shifted
power series. -/
theorem eq_X_mul_mk_coeff_succ {R : Type*} [Ring R] {A : PowerSeries R}
    (hA0 : PowerSeries.constantCoeff A = 0) :
    A = PowerSeries.X * PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) A) := by
  have h := PowerSeries.sub_const_eq_X_mul_shift A
  rw [hA0, map_zero, sub_zero] at h
  exact h

/-! ### Technique 1: Truncating the inverse power series -/

/-- A formal power series whose coefficients vanish beyond index `N` equals its finite partial
sum up to `N`. -/
theorem eq_sum_range_of_coeff_eq_zero_gt {R : Type*} [Semiring R] (B : PowerSeries R) (N : ℕ)
    (hB : ∀ n > N, PowerSeries.coeff n B = 0) :
    B = ∑ n ∈ Finset.range (N + 1), PowerSeries.C (PowerSeries.coeff n B) * PowerSeries.X ^ n := by
  ext m
  rw [map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  by_cases hm : m ≤ N
  · have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm
      exact ite_eq_right_iff.mpr fun h ↦ (hnm h.symm).elim
    · intro hnot
      exact (hnot hmem).elim
  · have hgt : m > N := Nat.lt_of_not_ge hm
    rw [hB m hgt, Finset.sum_eq_zero]
    intro n hn
    have hne : m ≠ n := by
      have hnlt : n < N + 1 := Finset.mem_range.mp hn
      omega
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- If `B = PowerSeries.invOfUnit A u` has vanishing coefficients beyond `N`, then `B` equals its
truncated polynomial representation. -/
theorem invOfUnit_eq_sum_range_of_coeff_eq_zero_gt {R : Type*} [CommRing R] (A : PowerSeries R)
    (u : Rˣ) (N : ℕ) (hB : ∀ n > N, PowerSeries.coeff n (PowerSeries.invOfUnit A u) = 0) :
    PowerSeries.invOfUnit A u =
      ∑ n ∈ Finset.range (N + 1),
        PowerSeries.C (PowerSeries.coeff n (PowerSeries.invOfUnit A u)) * PowerSeries.X ^ n :=
  eq_sum_range_of_coeff_eq_zero_gt (PowerSeries.invOfUnit A u) N hB

/-- Analytic truncation theorem over a normed field: if `b` vanishes beyond `N`, `∑ a_n ζ^n`
has sum `S`, and the formal power series product of `a` with the truncated `b`-polynomial is `1`,
then `S * ∑_{n=0}^N b_n ζ^n = 1`. -/
theorem hasSum_mul_sum_range_eq_one {K : Type*} [NormedField K] {a b : ℕ → K} {ζ S : K}
    (N : ℕ) (hb : ∀ n > N, b n = 0) (ha : HasSum (fun n ↦ a n * ζ ^ n) S)
    (hAB : PowerSeries.mk a *
      (∑ n ∈ Finset.range (N + 1), PowerSeries.C (b n) * PowerSeries.X ^ n) = 1) :
    S * (∑ n ∈ Finset.range (N + 1), b n * ζ ^ n) = 1 := by
  have hB_eq :
      (∑ n ∈ Finset.range (N + 1), PowerSeries.C (b n) * PowerSeries.X ^ n) =
        PowerSeries.mk b := by
    symm
    convert eq_sum_range_of_coeff_eq_zero_gt (PowerSeries.mk b) N
      (fun n hn ↦ by rw [PowerSeries.coeff_mk]; exact hb n hn) using 2 with n
    rw [PowerSeries.coeff_mk]
  rw [hB_eq] at hAB
  have hcauchy : ∀ m : ℕ,
      ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 = if m = 0 then 1 else 0 := by
    intro m
    have hm := congr_arg (PowerSeries.coeff m) hAB
    simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one] using hm
  have hterm : ∀ k ∈ Finset.range (N + 1),
      HasSum (fun m : ℕ ↦ if k ≤ m then a (m - k) * b k * ζ ^ m else 0)
        (S * (b k * ζ ^ k)) := by
    intro k _
    have hk1 : HasSum (fun n : ℕ ↦ a n * b k * ζ ^ (n + k)) (S * (b k * ζ ^ k)) := by
      have hmul := ha.mul_right (b k * ζ ^ k)
      convert hmul using 1
      ext n
      rw [pow_add]
      ring
    have hinj : Function.Injective (fun n : ℕ ↦ n + k) := add_left_injective k
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro m hm
      refine ite_eq_right_iff.mpr fun hkm ↦ (hm ⟨m - k, Nat.sub_add_cancel hkm⟩).elim
    · convert hk1 using 1
      ext n
      simp
  have hsum := hasSum_sum hterm
  have hrhs :
      (∑ k ∈ Finset.range (N + 1), S * (b k * ζ ^ k)) =
        S * (∑ k ∈ Finset.range (N + 1), b k * ζ ^ k) :=
    (Finset.mul_sum _ _ _).symm
  rw [hrhs] at hsum
  have hlhs :
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        if k ≤ m then a (m - k) * b k * ζ ^ m else 0) =
      (fun m : ℕ ↦ if m = 0 then (1 : K) else 0) := by
    ext m
    have hfactor :
        (∑ k ∈ Finset.range (N + 1), if k ≤ m then a (m - k) * b k * ζ ^ m else 0) =
          (∑ k ∈ Finset.range (N + 1), if k ≤ m then a (m - k) * b k else 0) * ζ ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor]
    have hcoeff :
        (∑ k ∈ Finset.range (N + 1), if k ≤ m then a (m - k) * b k else 0) =
          ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j)]
      have h1 :
          (∑ k ∈ Finset.range (N + 1), if k ≤ m then a (m - k) * b k else 0) =
            ∑ k ∈ Finset.range (max N m + 1), if k ≤ m then a (m - k) * b k else 0 := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left N m))) ?_
        intro k _ hkN
        have hgt : k > N :=
          Nat.lt_of_not_ge (fun hle ↦ hkN (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
        simp [hb k hgt]
      have h2 :
          (∑ k ∈ Finset.range (m + 1), a (m - k) * b k) =
            ∑ k ∈ Finset.range (max N m + 1), if k ≤ m then a (m - k) * b k else 0 := by
        have h2a :
            (∑ k ∈ Finset.range (m + 1), a (m - k) * b k) =
              ∑ k ∈ Finset.range (m + 1), if k ≤ m then a (m - k) * b k else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hkm).elim).symm
        rw [h2a]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right N m))) ?_
        intro k _ hkm
        have hnot : ¬ k ≤ m := fun hle ↦ hkm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        exact ite_eq_right_iff.mpr fun hle ↦ (hnot hle).elim
      have hrefl :
          (∑ k ∈ Finset.range (m + 1), a (m - k) * b k) =
            ∑ k ∈ Finset.range (m + 1), a k * b (m - k) := by
        calc
          (∑ k ∈ Finset.range (m + 1), a (m - k) * b k) =
              ∑ k ∈ Finset.range (m + 1), a (m - k) * b (m - (m - k)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
          _ = ∑ k ∈ Finset.range (m + 1), a k * b (m - k) := by
            simpa [Nat.succ_sub_one] using
              Finset.sum_range_reflect (fun k ↦ a k * b (m - k)) (m + 1)
      rw [h1, ← h2, hrefl]
    rw [hcoeff, hcauchy m]
    split_ifs with hm0
    · subst hm0; simp
    · simp
  rw [hlhs] at hsum
  exact hsum.unique (hasSum_single 0 fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ (hm h).elim)

/-- Under the hypotheses of `hasSum_mul_sum_range_eq_one`, if the truncated inverse sum is
nonzero then `S` equals its multiplicative inverse `(∑_{n=0}^N b_n ζ^n)⁻¹`. -/
theorem hasSum_eq_inv_sum_range {K : Type*} [NormedField K] {a b : ℕ → K} {ζ S : K}
    (N : ℕ) (hb : ∀ n > N, b n = 0) (ha : HasSum (fun n ↦ a n * ζ ^ n) S)
    (hAB : PowerSeries.mk a *
      (∑ n ∈ Finset.range (N + 1), PowerSeries.C (b n) * PowerSeries.X ^ n) = 1)
    (hBne : (∑ n ∈ Finset.range (N + 1), b n * ζ ^ n) ≠ 0) :
    S = (∑ n ∈ Finset.range (N + 1), b n * ζ ^ n)⁻¹ :=
  (mul_eq_one_iff_eq_inv₀ hBne).mp (hasSum_mul_sum_range_eq_one N hb ha hAB)

/-! ### Technique 2: Summing infinite geometric-tail series -/

/-- Formal power series identity for a sequence `b` satisfying `b (n + 1) = r * b n` for all
`n ≥ N`: multiplying `PowerSeries.mk b` by `1 - C r * X` collapses the infinite tail to a
single monomial at `X ^ N`. -/
theorem one_sub_C_mul_X_mul_mk_eq_of_geomTail {R : Type*} [Ring R] (b : ℕ → R) (N : ℕ) (r : R)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) :
    (1 - PowerSeries.C r * PowerSeries.X) * PowerSeries.mk b =
      (1 - PowerSeries.C r * PowerSeries.X) *
        (∑ n ∈ Finset.range N, PowerSeries.C (b n) * PowerSeries.X ^ n) +
        PowerSeries.C (b N) * PowerSeries.X ^ N := by
  rw [← sub_eq_iff_eq_add', ← mul_sub]
  ext m
  set T : PowerSeries R :=
    PowerSeries.mk b - ∑ n ∈ Finset.range N, PowerSeries.C (b n) * PowerSeries.X ^ n
  have hT : ∀ k : ℕ, PowerSeries.coeff k T = if N ≤ k then b k else 0 := by
    intro k
    simp only [T, map_sub, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul_X_pow]
    by_cases hk : N ≤ k
    · have hzero : (∑ n ∈ Finset.range N, if k = n then b n else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnN : n < N := Finset.mem_range.mp hn
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hzero, sub_zero, ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim]
    · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
      rw [Finset.sum_eq_single k, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, sub_self,
        ite_eq_right_iff.mpr fun hle ↦ (hk hle).elim]
      · intro n _ hnk; exact ite_eq_right_iff.mpr fun h ↦ (hnk h.symm).elim
      · intro hnot; exact (hnot hmem).elim
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul_X_pow]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, hT 0]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hnot : ¬ N ≤ 0 := by omega
      rw [ite_eq_right_iff.mpr fun hle ↦ (hnot hle).elim,
        ite_eq_right_iff.mpr fun h0N ↦ (hN0 h0N.symm).elim]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, hT (k + 1), hT k]
    by_cases hk1 : k + 1 < N
    · have h1 : ¬ N ≤ k + 1 := by omega
      have h2 : ¬ N ≤ k := by omega
      have hne : k + 1 ≠ N := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, sub_zero]
    · by_cases heq : k + 1 = N
      · have h1 : N ≤ k + 1 := by omega
        have h2 : ¬ N ≤ k := by omega
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          ite_eq_left_iff.mpr fun hnot ↦ (hnot heq).elim, mul_zero, sub_zero, heq]
      · have hge : k ≥ N := by omega
        have h1 : N ≤ k + 1 := by omega
        have hne : k + 1 ≠ N := heq
        rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1).elim,
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hge).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hb k hge, sub_self]

/-- Geometric tail formula: for `b (n + 1) = r * b n` (`n ≥ N`), we have
`b (N + k) = r ^ k * b N` for all `k : ℕ`. -/
theorem geomTail_coeff_add {R : Type*} [Semiring R] (b : ℕ → R) (N : ℕ) (r : R)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (k : ℕ) :
    b (N + k) = r ^ k * b N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, hb (N + k) (Nat.le_add_right N k), ih, pow_succ', mul_assoc]

/-- Analytic summation of a geometric-tail series over a normed field `𝕜`: if
`b (n + 1) = r * b n` for all `n ≥ N` and `‖r * ζ‖ < 1`, then `∑' n, b n * ζ ^ n` converges to
`geomTailSum b N r ζ`. -/
theorem hasSum_geomTail {𝕜 : Type*} [NormedField 𝕜] (b : ℕ → 𝕜) (N : ℕ) (r ζ : 𝕜)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : ‖r * ζ‖ < 1) :
    HasSum (fun n : ℕ ↦ b n * ζ ^ n) (geomTailSum b N r ζ) := by
  have hnorm_summable : Summable (fun n : ℕ ↦ ‖b n * ζ ^ n‖) := by
    have hgeom_n : HasSum (fun k : ℕ ↦ ‖r * ζ‖ ^ k) (1 - ‖r * ζ‖)⁻¹ :=
      hasSum_geometric_of_lt_one (norm_nonneg _) hrζ
    have htail_n :
        HasSum (fun k : ℕ ↦ ‖b (N + k) * ζ ^ (N + k)‖)
          (‖b N * ζ ^ N‖ * (1 - ‖r * ζ‖)⁻¹) := by
      have hmul := hgeom_n.mul_left ‖b N * ζ ^ N‖
      have hfn :
          (fun k : ℕ ↦ ‖b N * ζ ^ N‖ * ‖r * ζ‖ ^ k) =
            (fun k : ℕ ↦ ‖b (N + k) * ζ ^ (N + k)‖) := by
        ext k
        rw [geomTail_coeff_add b N r hb k, pow_add]
        simp only [norm_mul, norm_pow]
        ring
      rwa [hfn] at hmul
    have hshift_n :
        Filter.Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + N), ‖b n * ζ ^ n‖)
          Filter.atTop (nhds ((∑ n ∈ Finset.range N, ‖b n * ζ ^ n‖) +
            ‖b N * ζ ^ N‖ * (1 - ‖r * ζ‖)⁻¹)) := by
      have hsplit :
          (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + N), ‖b n * ζ ^ n‖) =
            (fun k : ℕ ↦ (∑ n ∈ Finset.range N, ‖b n * ζ ^ n‖) +
              ∑ j ∈ Finset.range k, ‖b (N + j) * ζ ^ (N + j)‖) := by
        ext k
        rw [Nat.add_comm k N, Finset.sum_range_add]
      rw [hsplit]
      exact htail_n.tendsto_sum_nat.const_add _
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ norm_nonneg _) _).mpr
      ((Filter.tendsto_add_atTop_iff_nat N).mp hshift_n)).summable
  have hgeom : HasSum (fun k : ℕ ↦ (r * ζ) ^ k) (1 - r * ζ)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hrζ
  have htail_base :
      HasSum (fun k : ℕ ↦ (b N * ζ ^ N) * (r * ζ) ^ k) ((b N * ζ ^ N) / (1 - r * ζ)) := by
    rw [div_eq_mul_inv]
    exact hgeom.mul_left (b N * ζ ^ N)
  have htail_fn :
      (fun k : ℕ ↦ (b N * ζ ^ N) * (r * ζ) ^ k) =
        (fun k : ℕ ↦ b (N + k) * ζ ^ (N + k)) := by
    ext k
    rw [geomTail_coeff_add b N r hb k, pow_add, mul_pow]
    ring
  rw [htail_fn] at htail_base
  have htail_tendsto := htail_base.tendsto_sum_nat
  have hshift :
      Filter.Tendsto
        (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + N), b n * ζ ^ n)
        Filter.atTop (nhds (geomTailSum b N r ζ)) := by
    have hsplit :
        (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + N), b n * ζ ^ n) =
          (fun k : ℕ ↦ (∑ n ∈ Finset.range N, b n * ζ ^ n) +
            ∑ j ∈ Finset.range k, b (N + j) * ζ ^ (N + j)) := by
      ext k
      rw [Nat.add_comm k N, Finset.sum_range_add]
    rw [hsplit, geomTailSum_apply]
    exact htail_tendsto.const_add _
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_summable).mpr
    ((Filter.tendsto_add_atTop_iff_nat N).mp hshift)

/-- Summability of a geometric-tail series over a normed field `𝕜`. -/
theorem summable_geomTail {𝕜 : Type*} [NormedField 𝕜] (b : ℕ → 𝕜) (N : ℕ) (r ζ : 𝕜)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : ‖r * ζ‖ < 1) :
    Summable (fun n : ℕ ↦ b n * ζ ^ n) :=
  (hasSum_geomTail b N r ζ hb hrζ).summable

/-- Closed-form `tsum` evaluation of a geometric-tail series over a normed field `𝕜`. -/
theorem tsum_geomTail {𝕜 : Type*} [NormedField 𝕜] (b : ℕ → 𝕜) (N : ℕ) (r ζ : 𝕜)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : ‖r * ζ‖ < 1) :
    (∑' n : ℕ, b n * ζ ^ n) = geomTailSum b N r ζ :=
  (hasSum_geomTail b N r ζ hb hrζ).tsum_eq

/-- Real-variable specialization of `hasSum_geomTail` under `|r * ζ| < 1`. -/
theorem hasSum_geomTail_real (b : ℕ → ℝ) (N : ℕ) (r ζ : ℝ)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : |r * ζ| < 1) :
    HasSum (fun n : ℕ ↦ b n * ζ ^ n) (geomTailSum b N r ζ) :=
  hasSum_geomTail b N r ζ hb (by simpa [Real.norm_eq_abs] using hrζ)

/-- Real-variable specialization of `summable_geomTail` under `|r * ζ| < 1`. -/
theorem summable_geomTail_real (b : ℕ → ℝ) (N : ℕ) (r ζ : ℝ)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : |r * ζ| < 1) :
    Summable (fun n : ℕ ↦ b n * ζ ^ n) :=
  (hasSum_geomTail_real b N r ζ hb hrζ).summable

/-- Real-variable specialization of `tsum_geomTail` under `|r * ζ| < 1`. -/
theorem tsum_geomTail_real (b : ℕ → ℝ) (N : ℕ) (r ζ : ℝ)
    (hb : ∀ n ≥ N, b (n + 1) = r * b n) (hrζ : |r * ζ| < 1) :
    (∑' n : ℕ, b n * ζ ^ n) = geomTailSum b N r ζ :=
  (hasSum_geomTail_real b N r ζ hb hrζ).tsum_eq

/-- Closed-form inverse deduction from a geometric-tail inverse series: if
`S * geomTailSum b N r ζ = 1` and `geomTailSum b N r ζ ≠ 0`, then
`S = (geomTailSum b N r ζ)⁻¹`. -/
theorem eq_inv_geomTailSum_of_mul_eq_one {𝕜 : Type*} [DivisionRing 𝕜] (b : ℕ → 𝕜)
    (N : ℕ) (r ζ S : 𝕜)
    (hprod : S * geomTailSum b N r ζ = 1) (hne : geomTailSum b N r ζ ≠ 0) :
    S = (geomTailSum b N r ζ)⁻¹ :=
  (mul_eq_one_iff_eq_inv₀ hne).mp hprod

/-- Cauchy-product derivation of `S = (geomTailSum b N r ζ)⁻¹` over a normed field `𝕜`
when `PowerSeries.mk a * PowerSeries.mk b = 1`, `∑ a_n ζ^n` converges absolutely to `S`, and `b`
has a convergent geometric tail with `‖r * ζ‖ < 1`. -/
theorem hasSum_eq_inv_geomTailSum_of_cauchy {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ → 𝕜} {ζ S : 𝕜} (N : ℕ) (r : 𝕜)
    (ha : HasSum (fun n ↦ a n * ζ ^ n) S)
    (ha_norm : Summable (fun n ↦ ‖a n * ζ ^ n‖))
    (hb : ∀ n ≥ N, b (n + 1) = r * b n)
    (hrζ : ‖r * ζ‖ < 1)
    (hAB : PowerSeries.mk a * PowerSeries.mk b = 1)
    (hne : geomTailSum b N r ζ ≠ 0) :
    S = (geomTailSum b N r ζ)⁻¹ := by
  have hb_norm : Summable (fun n ↦ ‖b n * ζ ^ n‖) := by
    have hbn : ∀ n ≥ N, ‖b (n + 1)‖ = ‖r‖ * ‖b n‖ := fun n hn ↦ by rw [hb n hn, norm_mul]
    have hζn : ‖‖r‖ * ‖ζ‖‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg r) (norm_nonneg ζ)), ← norm_mul]
      exact hrζ
    have hs := summable_geomTail (fun n ↦ ‖b n‖) N ‖r‖ ‖ζ‖ hbn hζn
    convert hs using 1
    ext n
    rw [norm_mul, norm_pow]
  have hb_sum : HasSum (fun n ↦ b n * ζ ^ n) (geomTailSum b N r ζ) :=
    hasSum_geomTail b N r ζ hb hrζ
  have hcauchy : ∀ m : ℕ,
      ∑ p ∈ Finset.antidiagonal m, (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2) =
        if m = 0 then 1 else 0 := by
    intro m
    have hm := congr_arg (PowerSeries.coeff m) hAB
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one] at hm
    have hterm :
        (∑ p ∈ Finset.antidiagonal m, (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2)) =
          (∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) * ζ ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      calc
        (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2) = (a p.1 * b p.2) * (ζ ^ p.1 * ζ ^ p.2) := by
          ring
        _ = (a p.1 * b p.2) * ζ ^ (p.1 + p.2) := by rw [← pow_add]
        _ = (a p.1 * b p.2) * ζ ^ m := by rw [hadd]
    rw [hterm, hm]
    split_ifs with hm0
    · subst hm0; simp
    · simp
  have hprod_tsum :
      (∑' n, a n * ζ ^ n) * (∑' n, b n * ζ ^ n) =
        ∑' m, ∑ p ∈ Finset.antidiagonal m, (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2) :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm'
      ha_norm ha.summable hb_norm hb_sum.summable
  rw [ha.tsum_eq, hb_sum.tsum_eq] at hprod_tsum
  have h1 :
      (∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m, (a p.1 * ζ ^ p.1) * (b p.2 * ζ ^ p.2)) = 1 := by
    simp_rw [hcauchy]
    exact tsum_ite_eq 0 1
  rw [h1] at hprod_tsum
  exact (mul_eq_one_iff_eq_inv₀ hne).mp hprod_tsum

end Papers.arxiv_2508_16542
