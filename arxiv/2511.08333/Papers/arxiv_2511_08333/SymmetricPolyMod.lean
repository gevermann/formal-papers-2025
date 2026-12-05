module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2511_08333.Defs
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Algebra.Polynomial.Derivative
import Papers.arxiv_2511_08333.GraphWalks

/-!
# Truncated Polynomial Congruence, Geometric Factors, and Exponent Expansion

Polynomial coefficient truncation equivalence `PolyModEq`, truncated geometric Euler-product
factors `signedGeomFactor` and `geomFactor`, recursive exponent extraction `bPair`, the divisor
power-sum identity for `G.toDigraph.adjMatrix ℤ`, parity of odd-index exponents, and the
totient-divisor double sum identity supporting the Greaves–Yatsyna upper bound (`\label{thm:symUB}`,
`paper.tex:90-102`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».PolyModEq`: coefficient agreement up to degree $K$.
- `Papers.«arxiv-2511.08333».signedGeomFactor`, `Papers.«arxiv-2511.08333».geomFactor`: truncated
  polynomial representations of $(1 - s X^m)^b \bmod X^{K+1}$.
- `Papers.«arxiv-2511.08333».bPair`: recursive Euler-product exponent sequence matching the
  characteristic polynomial coefficients of $A(G)$.
- `Papers.«arxiv-2511.08333».intPolyPowerSum_eq_sum_divisors_b`,
  `Papers.«arxiv-2511.08333».even_b_of_odd`,
  `Papers.«arxiv-2511.08333».sum_divisors_totient_mul_sum_divisors`: power-sum divisor identity,
  parity of odd-index exponents, and totient-divisor summation identity.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 1 (`paper.tex:90-102`, `\label{thm:symUB}`): supporting polynomial arithmetic and
    Euler-product factorization for the Greaves–Yatsyna upper bound.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Truncated polynomial equivalence modulo $X^{K+1}$ -/

/-- Agreement of two polynomials in all coefficients of degree at most $K$. -/
def PolyModEq {R : Type*} [Semiring R] (K : ℕ) (p q : R[X]) : Prop :=
  ∀ k ≤ K, p.coeff k = q.coeff k

/-- Definitional equation for `PolyModEq`. -/
lemma polyModEq_def {R : Type*} [Semiring R] (K : ℕ) (p q : R[X]) :
    PolyModEq K p q = (∀ k ≤ K, p.coeff k = q.coeff k) := by
  rfl

/-- Characterization of `PolyModEq` in terms of coefficients up to degree $K$. -/
@[simp]
theorem polyModEq_iff {R : Type*} [Semiring R] {K : ℕ} {p q : R[X]} :
    PolyModEq K p q ↔ ∀ k ≤ K, p.coeff k = q.coeff k := by
  rfl

/-- Reflexivity of `PolyModEq`. -/
theorem polyModEq_refl {R : Type*} [Semiring R] (K : ℕ) (p : R[X]) : PolyModEq K p p :=
  fun _ _ ↦ rfl

/-- Symmetry of `PolyModEq`. -/
theorem polyModEq_symm {R : Type*} [Semiring R] {K : ℕ} {p q : R[X]}
    (h : PolyModEq K p q) : PolyModEq K q p :=
  fun k hk ↦ (h k hk).symm

/-- Transitivity of `PolyModEq`. -/
theorem polyModEq_trans {R : Type*} [Semiring R] {K : ℕ} {p q r : R[X]}
    (h1 : PolyModEq K p q) (h2 : PolyModEq K q r) : PolyModEq K p r :=
  fun k hk ↦ (h1 k hk).trans (h2 k hk)

/-- Addition preserves `PolyModEq`. -/
theorem polyModEq_add {R : Type*} [Semiring R] {K : ℕ} {p₁ q₁ p₂ q₂ : R[X]}
    (h1 : PolyModEq K p₁ q₁) (h2 : PolyModEq K p₂ q₂) :
    PolyModEq K (p₁ + p₂) (q₁ + q₂) := by
  intro k hk
  simp [h1 k hk, h2 k hk]

/-- Negation preserves `PolyModEq`. -/
theorem polyModEq_neg {R : Type*} [Ring R] {K : ℕ} {p q : R[X]}
    (h : PolyModEq K p q) : PolyModEq K (-p) (-q) := by
  intro k hk
  simp [h k hk]

/-- Subtraction preserves `PolyModEq`. -/
theorem polyModEq_sub {R : Type*} [Ring R] {K : ℕ} {p₁ q₁ p₂ q₂ : R[X]}
    (h1 : PolyModEq K p₁ q₁) (h2 : PolyModEq K p₂ q₂) :
    PolyModEq K (p₁ - p₂) (q₁ - q₂) := by
  intro k hk
  simp [h1 k hk, h2 k hk]

/-- Multiplication preserves `PolyModEq`. -/
theorem polyModEq_mul {R : Type*} [Semiring R] {K : ℕ} {p₁ q₁ p₂ q₂ : R[X]}
    (h1 : PolyModEq K p₁ q₁) (h2 : PolyModEq K p₂ q₂) :
    PolyModEq K (p₁ * p₂) (q₁ * q₂) := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

/-- Powers preserve `PolyModEq`. -/
theorem polyModEq_pow {R : Type*} [Semiring R] {K : ℕ} {p q : R[X]}
    (h : PolyModEq K p q) (m : ℕ) : PolyModEq K (p ^ m) (q ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => simpa [pow_succ] using polyModEq_mul ih h

/-- Finite products preserve `PolyModEq`. -/
theorem polyModEq_prod {R ι : Type*} [CommSemiring R] (s : Finset ι) {K : ℕ}
    {f g : ι → R[X]} (h : ∀ i ∈ s, PolyModEq K (f i) (g i)) :
    PolyModEq K (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      exact polyModEq_mul (h a (mem_insert_self a s))
        (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Polynomial coefficient mapping preserves `PolyModEq`. -/
theorem polyModEq_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {K : ℕ}
    {p q : R[X]} (h : PolyModEq K p q) : PolyModEq K (p.map φ) (q.map φ) := by
  intro k hk
  simp [h k hk]

/-- Monotonicity of `PolyModEq` in the truncation degree bound. -/
theorem polyModEq_mono {R : Type*} [Semiring R] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {p q : R[X]}
    (h : PolyModEq K₂ p q) : PolyModEq K₁ p q :=
  fun k hk ↦ h k (hk.trans hK)

/-- Any monomial $X^d$ with $d > K$ is `PolyModEq K` to $0$. -/
theorem polyModEq_X_pow_zero {R : Type*} [Semiring R] {K d : ℕ} (hd : K < d) :
    PolyModEq K (X ^ d : R[X]) 0 := by
  intro k hk
  simp [Polynomial.coeff_X_pow, show k ≠ d by omega]

private lemma coeff_X_mul_derivative {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (X * Polynomial.derivative p).coeff k =
      if k = 0 then 0 else (k : R) * p.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
      rw [ite_eq_right_iff.mpr (by omega), Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring

private lemma polyModEq_X_mul_derivative {R : Type*} [CommSemiring R] {K : ℕ} {p q : R[X]}
    (h : PolyModEq K p q) :
    PolyModEq K (X * Polynomial.derivative p) (X * Polynomial.derivative q) := by
  intro k hk
  rw [coeff_X_mul_derivative, coeff_X_mul_derivative]
  split_ifs with hk0
  · rfl
  · rw [h k hk]

/-! ### Truncated geometric factors and Euler-product exponent extraction -/

/-- Truncated polynomial representation of $(1 - s X^m)^b \bmod X^{K+1}$ for $b \in \mathbb{Z}$. -/
noncomputable def signedGeomFactor (s : ℤ) (m : ℕ) (b : ℤ) (K : ℕ) : ℤ[X] :=
  if 0 ≤ b then (1 - C s * X ^ m) ^ b.natAbs
  else (∑ j ∈ range (K + 1), (C s * X ^ m) ^ j) ^ b.natAbs

/-- Definitional equation for `signedGeomFactor`. -/
lemma signedGeomFactor_def (s : ℤ) (m : ℕ) (b : ℤ) (K : ℕ) :
    signedGeomFactor s m b K =
      if 0 ≤ b then (1 - C s * X ^ m) ^ b.natAbs
      else (∑ j ∈ range (K + 1), (C s * X ^ m) ^ j) ^ b.natAbs := by
  rfl

/-- Truncated polynomial representation of $(1 - X^m)^b \bmod X^{K+1}$ for $b \in \mathbb{Z}$. -/
noncomputable def geomFactor (m : ℕ) (b : ℤ) (K : ℕ) : ℤ[X] :=
  signedGeomFactor 1 m b K

/-- Expanded piecewise formula for `geomFactor`. -/
theorem geomFactor_def (m : ℕ) (b : ℤ) (K : ℕ) :
    geomFactor m b K =
      if 0 ≤ b then (1 - X ^ m) ^ b.natAbs
      else (∑ j ∈ range (K + 1), X ^ (j * m)) ^ b.natAbs := by
  simp only [geomFactor, signedGeomFactor, map_one, one_mul]
  split_ifs with hb
  · rfl
  · congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm m j]

/-- Truncated geometric-series inverse identity for $(1 - s X^m)$ modulo $X^{K+1}$. -/
theorem polyModEq_one_sub_mul_geom_sum {s : ℤ} {m K : ℕ} (hm : 1 ≤ m) :
    PolyModEq K ((1 - C s * X ^ m) * ∑ j ∈ range (K + 1), (C s * X ^ m) ^ j) 1 := by
  have hgeom : (1 - C s * X ^ m) * ∑ j ∈ range (K + 1), (C s * X ^ m) ^ j =
      1 - (C s * X ^ m) ^ (K + 1) := by
    have h := geom_sum_mul (C s * X ^ m) (K + 1)
    linear_combination -h
  rw [hgeom, mul_pow, ← pow_mul]
  have hzero : PolyModEq K (C s ^ (K + 1) * X ^ (m * (K + 1))) 0 := by
    intro k hk
    rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by intro heq; subst heq; nlinarith), mul_zero, Polynomial.coeff_zero]
  simpa using polyModEq_sub (polyModEq_refl K (1 : ℤ[X])) hzero

private lemma polyModEq_signedGeomFactor_linear {s : ℤ} {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K)
    (b : ℤ) :
    PolyModEq m (signedGeomFactor s m b K) (1 - C (s * b) * X ^ m) := by
  have hsq : PolyModEq m (X ^ (2 * m) : ℤ[X]) 0 := polyModEq_X_pow_zero (by omega)
  have hpow_lin : ∀ (t : ℤ) (d : ℕ),
      PolyModEq m ((1 + C t * X ^ m) ^ d) (1 + C (t * (d : ℤ)) * X ^ m) := by
    intro t d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ]
        have hmul := polyModEq_mul ih (polyModEq_refl m (1 + C t * X ^ m))
        have hC : C (t * ((d + 1 : ℕ) : ℤ)) = C (t * (d : ℤ)) + C t := by
          rw [show t * ((d + 1 : ℕ) : ℤ) = t * (d : ℤ) + t by push_cast; ring, map_add]
        have hexp : (1 + C (t * (d : ℤ)) * X ^ m) * (1 + C t * X ^ m) =
            1 + C (t * ((d + 1 : ℕ) : ℤ)) * X ^ m +
              (C (t * (d : ℤ) * t)) * X ^ (2 * m) := by
          simp only [hC, map_mul, show (2 * m : ℕ) = m + m by omega, pow_add]; ring
        have hzero : PolyModEq m (C (t * (d : ℤ) * t) * X ^ (2 * m)) 0 := by
          intro k hk
          rw [Polynomial.coeff_C_mul, hsq k hk, Polynomial.coeff_zero, mul_zero]
        refine polyModEq_trans hmul ?_
        rw [hexp]
        simpa using polyModEq_add (polyModEq_refl m (1 + C (t * ((d + 1 : ℕ) : ℤ)) * X ^ m)) hzero
  dsimp [signedGeomFactor]
  split_ifs with hb
  · have hlin := hpow_lin (-s) b.natAbs
    have hneg : 1 - C s * X ^ m = 1 + C (-s) * X ^ m := by rw [map_neg]; ring
    have hrhs : 1 + C (-s * (b.natAbs : ℤ)) * X ^ m = 1 - C (s * b) * X ^ m := by
      have hbn : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb
      rw [hbn, show -s * b = -(s * b) by ring, map_neg]; ring
    rw [hneg]
    rw [hrhs] at hlin
    exact hlin
  · have hsum : PolyModEq m (∑ j ∈ range (K + 1), (C s * X ^ m) ^ j) (1 + C s * X ^ m) := by
      intro k hk
      have hge2 : ∀ j ∈ Icc 2 K, (Polynomial.lcoeff ℤ k) ((C s * X ^ m) ^ j) = 0 := by
        intro j hj
        rw [mem_Icc] at hj
        change ((C s * X ^ m) ^ j).coeff k = 0
        rw [mul_pow, ← pow_mul, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hlt : k < m * j := by nlinarith
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      have hsplit : range (K + 1) = insert 0 (insert 1 (Icc 2 K)) := by
        ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
      change (Polynomial.lcoeff ℤ k) (∑ j ∈ range (K + 1), (C s * X ^ m) ^ j) = _
      rw [hsplit, map_sum, sum_insert (by simp), sum_insert (by simp),
        sum_eq_zero hge2, add_zero, pow_zero, pow_one, Polynomial.lcoeff_apply,
        Polynomial.lcoeff_apply, ← Polynomial.coeff_add]
    have hlin := polyModEq_trans (polyModEq_pow hsum b.natAbs) (hpow_lin s b.natAbs)
    have hrhs : 1 + C (s * (b.natAbs : ℤ)) * X ^ m = 1 - C (s * b) * X ^ m := by
      have hbn : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [hbn, show s * (-b) = -(s * b) by ring, map_neg]; ring
    rwa [hrhs] at hlin

private lemma signedGeomFactor_coeff_zero {s : ℤ} {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) (b : ℤ) :
    (signedGeomFactor s m b K).coeff 0 = 1 := by
  have h := polyModEq_signedGeomFactor_linear (s := s) hm hmK b 0 (Nat.zero_le m)
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
    mul_zero, sub_zero]

private lemma signedGeomFactor_coeff_lt {s : ℤ} {m K k : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K)
    (hk1 : 1 ≤ k) (hkm : k < m) (b : ℤ) :
    (signedGeomFactor s m b K).coeff k = 0 := by
  have h := polyModEq_signedGeomFactor_linear (s := s) hm hmK b k hkm.le
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
    mul_zero, sub_zero]

private lemma signedGeomFactor_coeff_self {s : ℤ} {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) (b : ℤ) :
    (signedGeomFactor s m b K).coeff m = -(s * b) := by
  have h := polyModEq_signedGeomFactor_linear (s := s) hm hmK b m le_rfl
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
    mul_one, zero_sub]

private lemma geomFactor_X_mul_derivative {m K : ℕ} (hm : 1 ≤ m) (d : ℤ) :
    PolyModEq K (X * Polynomial.derivative (geomFactor m d K))
      (-C ((m : ℤ) * d) * (∑ j ∈ Icc 1 K, X ^ (j * m)) * geomFactor m d K) := by
  let H : ℤ[X] := ∑ j ∈ range (K + 1), X ^ (j * m)
  let L : ℤ[X] := ∑ j ∈ Icc 1 K, X ^ (j * m)
  have hH_eq : H = ∑ j ∈ range (K + 1), ((C (1 : ℤ) * X ^ m) ^ j) := by
    refine sum_congr rfl fun j _ ↦ by rw [map_one, one_mul, ← pow_mul, mul_comm j m]
  have hH_inv : PolyModEq K ((1 - X ^ m) * H) 1 := by
    rw [hH_eq]
    simpa [map_one, one_mul] using polyModEq_one_sub_mul_geom_sum (s := 1) (K := K) hm
  have hXH : PolyModEq K (X ^ m * H) L := by
    have hmul : X ^ m * H = ∑ j ∈ range (K + 1), X ^ ((j + 1) * m) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ ↦ by
        rw [← pow_add, show m + j * m = (j + 1) * m by ring]
    rw [hmul, sum_range_succ]
    have hshift : ∑ j ∈ range K, X ^ ((j + 1) * m) = L := by
      refine sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by rw [mem_range] at hj; exact mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ by rw [mem_Icc] at hi; exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift]
    have hzero : PolyModEq K (X ^ ((K + 1) * m) : ℤ[X]) 0 :=
      polyModEq_X_pow_zero (R := ℤ) (by nlinarith)
    simpa using polyModEq_add (polyModEq_refl K L) hzero
  have hpos_deriv : ∀ (a : ℕ),
      (1 - X ^ m) * (X * Polynomial.derivative ((1 - X ^ m : ℤ[X]) ^ a)) =
        -C ((m : ℤ) * (a : ℤ)) * X ^ m * (1 - X ^ m) ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
        rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_one, Polynomial.derivative_X_pow, zero_sub]
        have hx : X * (-(C (m : ℤ) * X ^ (m - 1))) = -C (m : ℤ) * X ^ m := by
          rw [show X * -(C (m : ℤ) * X ^ (m - 1)) = -C (m : ℤ) * (X ^ (m - 1) * X) by ring,
            ← pow_succ, show m - 1 + 1 = m by omega]
        have hCm : C ((m : ℤ) * ((a + 1 : ℕ) : ℤ)) = C ((m : ℤ) * (a : ℤ)) + C (m : ℤ) := by
          rw [show (m : ℤ) * ((a + 1 : ℕ) : ℤ) = (m : ℤ) * (a : ℤ) + (m : ℤ) by
            push_cast; ring, map_add]
        calc
          (1 - X ^ m) * (X * (Polynomial.derivative ((1 - X ^ m) ^ a) * (1 - X ^ m) +
              (1 - X ^ m) ^ a * -(C (m : ℤ) * X ^ (m - 1))))
              = ((1 - X ^ m) * (X * Polynomial.derivative ((1 - X ^ m) ^ a))) * (1 - X ^ m) +
                  (1 - X ^ m) * (1 - X ^ m) ^ a * (X * -(C (m : ℤ) * X ^ (m - 1))) := by ring
          _ = (-C ((m : ℤ) * (a : ℤ)) * X ^ m * (1 - X ^ m) ^ a) * (1 - X ^ m) +
                (1 - X ^ m) * (1 - X ^ m) ^ a * (-C (m : ℤ) * X ^ m) := by rw [ih, hx]
          _ = -C ((m : ℤ) * ((a + 1 : ℕ) : ℤ)) * X ^ m * ((1 - X ^ m) ^ a * (1 - X ^ m)) := by
              rw [hCm]; ring
  rw [geomFactor_def]
  split_ifs with hd
  · have hdn : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    have hmul : PolyModEq K
        (H * ((1 - X ^ m) * (X * Polynomial.derivative ((1 - X ^ m) ^ d.natAbs))))
        (H * (-C ((m : ℤ) * (d.natAbs : ℤ)) * X ^ m * (1 - X ^ m) ^ d.natAbs)) := by
      rw [hpos_deriv d.natAbs]
      exact polyModEq_refl K _
    have h1 : H * ((1 - X ^ m) * (X * Polynomial.derivative ((1 - X ^ m) ^ d.natAbs))) =
        ((1 - X ^ m) * H) * (X * Polynomial.derivative ((1 - X ^ m) ^ d.natAbs)) := by ring
    have h2 : H * (-C ((m : ℤ) * (d.natAbs : ℤ)) * X ^ m * (1 - X ^ m) ^ d.natAbs) =
        -C ((m : ℤ) * d) * (X ^ m * H) * (1 - X ^ m) ^ d.natAbs := by
      rw [hdn]; ring
    rw [h1, h2] at hmul
    have hL := polyModEq_mul (polyModEq_refl K (-C ((m : ℤ) * d)))
      (polyModEq_mul hXH (polyModEq_refl K ((1 - X ^ m) ^ d.natAbs)))
    have hLHS := polyModEq_mul hH_inv
      (polyModEq_refl K (X * Polynomial.derivative ((1 - X ^ m) ^ d.natAbs)))
    rw [one_mul] at hLHS
    refine polyModEq_trans (polyModEq_symm hLHS) (polyModEq_trans hmul ?_)
    simpa [mul_assoc] using hL
  · have hdn : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
    let q : ℤ[X] := (1 - X ^ m) ^ d.natAbs
    let g : ℤ[X] := H ^ d.natAbs
    have hqg : PolyModEq K (q * g) 1 := by
      have hmul : q * g = ((1 - X ^ m) * H) ^ d.natAbs := by simp [q, g, mul_pow]
      rw [hmul]
      simpa using polyModEq_pow hH_inv d.natAbs
    have hderiv_qg := polyModEq_X_mul_derivative hqg
    have hprod_rule : X * Polynomial.derivative (q * g) =
        (X * Polynomial.derivative q) * g + q * (X * Polynomial.derivative g) := by
      rw [Polynomial.derivative_mul]; ring
    have hzero_deriv : X * Polynomial.derivative (1 : ℤ[X]) = 0 := by simp
    rw [hprod_rule, hzero_deriv] at hderiv_qg
    have hmul_g := polyModEq_mul (polyModEq_refl K g) hderiv_qg
    rw [mul_zero] at hmul_g
    have hqg_g : PolyModEq K (g * (q * (X * Polynomial.derivative g)))
        (X * Polynomial.derivative g) := by
      have h1 := polyModEq_mul hqg (polyModEq_refl K (X * Polynomial.derivative g))
      rw [one_mul] at h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1
    have hq_deriv : PolyModEq K (X * Polynomial.derivative q)
        (-C ((m : ℤ) * (d.natAbs : ℤ)) * L * q) := by
      have h1 := polyModEq_mul hH_inv (polyModEq_refl K (X * Polynomial.derivative q))
      rw [one_mul] at h1
      have h2 : (1 - X ^ m) * H * (X * Polynomial.derivative q) =
          H * ((1 - X ^ m) * (X * Polynomial.derivative ((1 - X ^ m) ^ d.natAbs))) := by
        simp [q]; ring
      rw [h2, hpos_deriv d.natAbs] at h1
      have h3 : H * (-C ((m : ℤ) * (d.natAbs : ℤ)) * X ^ m * (1 - X ^ m) ^ d.natAbs) =
          -C ((m : ℤ) * (d.natAbs : ℤ)) * (X ^ m * H) * q := by
        simp [q]; ring
      rw [h3] at h1
      have h4 := polyModEq_mul (polyModEq_refl K (-C ((m : ℤ) * (d.natAbs : ℤ))))
        (polyModEq_mul hXH (polyModEq_refl K q))
      exact polyModEq_trans (polyModEq_symm h1) (by simpa [mul_assoc] using h4)
    have hg_step : PolyModEq K (g * ((X * Polynomial.derivative q) * g))
        (-C ((m : ℤ) * (d.natAbs : ℤ)) * L * g) := by
      have h1 := polyModEq_mul (polyModEq_refl K g)
        (polyModEq_mul hq_deriv (polyModEq_refl K g))
      have h2 := polyModEq_mul (polyModEq_refl K (-C ((m : ℤ) * (d.natAbs : ℤ)) * L)) hqg
      rw [mul_one] at h2
      refine polyModEq_trans h1 ?_
      rw [show g * (-C ((m : ℤ) * (d.natAbs : ℤ)) * L * q * g) =
        (-C ((m : ℤ) * (d.natAbs : ℤ)) * L * (q * g)) * g by ring]
      exact polyModEq_mul h2 (polyModEq_refl K g)
    have hneg_d : -(-C ((m : ℤ) * (d.natAbs : ℤ)) * L * g) = -C ((m : ℤ) * d) * L * g := by
      rw [hdn, show (m : ℤ) * -d = -((m : ℤ) * d) by ring, map_neg]; ring
    have hfinal : PolyModEq K (X * Polynomial.derivative g)
        (-(-C ((m : ℤ) * (d.natAbs : ℤ)) * L * g)) := by
      intro k hk
      have heq := hmul_g k hk
      have hs1 := hg_step k hk
      have hs2 := hqg_g k hk
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_zero] at heq
      rw [Polynomial.coeff_neg]
      linarith
    exact polyModEq_trans hfinal (by rw [hneg_d]; exact polyModEq_refl K _)

private lemma polyModEq_X_mul_derivative_prod {K : ℕ} (s : Finset ℕ) (f A : ℕ → ℤ[X])
    (hf : ∀ m ∈ s, PolyModEq K (X * Polynomial.derivative (f m)) (-A m * f m)) :
    PolyModEq K (X * Polynomial.derivative (∏ m ∈ s, f m))
      (-(∑ m ∈ s, A m) * ∏ m ∈ s, f m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [prod_insert ha, sum_insert ha, Polynomial.derivative_mul]
      have h1 := polyModEq_mul (hf a (mem_insert_self a s)) (polyModEq_refl K (∏ m ∈ s, f m))
      have h2 := polyModEq_mul (polyModEq_refl K (f a))
        (ih fun m hm ↦ hf m (mem_insert_of_mem hm))
      have hsum := polyModEq_add h1 h2
      have hrewrite :
          X * (Polynomial.derivative (f a) * ∏ m ∈ s, f m +
            f a * Polynomial.derivative (∏ m ∈ s, f m)) =
            (X * Polynomial.derivative (f a)) * ∏ m ∈ s, f m +
              f a * (X * Polynomial.derivative (∏ m ∈ s, f m)) := by ring
      have hrhs : -A a * f a * ∏ m ∈ s, f m + f a * (-(∑ m ∈ s, A m) * ∏ m ∈ s, f m) =
          -(A a + ∑ m ∈ s, A m) * (f a * ∏ m ∈ s, f m) := by ring
      rw [hrewrite]
      rwa [hrhs] at hsum

/-- Recursive construction of the Euler-product exponent sequence and truncated partial product
matching a given sequence of descending coefficients `cA`. -/
noncomputable def bPair (cA : ℕ → ℤ) (K : ℕ) : ℕ → (ℕ → ℤ) × ℤ[X]
  | 0 => (fun _ ↦ 0, 1)
  | m + 1 =>
      let prev := bPair cA K m
      let bm := prev.2.coeff (m + 1) - cA (m + 1)
      (fun k ↦ if k = m + 1 then bm else prev.1 k, prev.2 * geomFactor (m + 1) bm K)

/-- Base step of `bPair`. -/
theorem bPair_zero (cA : ℕ → ℤ) (K : ℕ) : bPair cA K 0 = (fun _ ↦ 0, 1) := by
  rfl

/-- Successor step of `bPair`. -/
theorem bPair_succ (cA : ℕ → ℤ) (K m : ℕ) :
    bPair cA K (m + 1) =
      let prev := bPair cA K m
      let bm := prev.2.coeff (m + 1) - cA (m + 1)
      (fun k ↦ if k = m + 1 then bm else prev.1 k, prev.2 * geomFactor (m + 1) bm K) := by
  rfl

/-- Stability of the first component of `bPair` once the index is at most `m`. -/
theorem bPair_fst_stable (cA : ℕ → ℤ) (K : ℕ) :
    ∀ {m j k : ℕ}, m ≤ j → k ≤ m → (bPair cA K j).1 k = (bPair cA K m).1 k := by
  intro m j k hmj hkm
  induction j with
  | zero =>
      obtain rfl : m = 0 := by omega
      rfl
  | succ j ih =>
      rcases eq_or_lt_of_le hmj with rfl | hlt
      · rfl
      · dsimp [bPair]
        rw [ite_eq_right_iff.mpr (by omega)]
        exact ih (by omega)

/-- Product formula for the second component of `bPair` for `m ≤ K`. -/
theorem bPair_snd_eq_prod (cA : ℕ → ℤ) (K : ℕ) :
    ∀ m : ℕ, (bPair cA K m).2 = ∏ i ∈ Icc 1 m, geomFactor i ((bPair cA K K).1 i) K ∨ m > K := by
  intro m
  induction m with
  | zero => left; simp [bPair]
  | succ m ih =>
      by_cases hmK : m + 1 ≤ K
      · left
        rcases ih with ih | hgt
        · have hbf : (bPair cA K K).1 (m + 1) =
              (bPair cA K m).2.coeff (m + 1) - cA (m + 1) := by
            rw [bPair_fst_stable cA K hmK (le_refl (m + 1))]
            simp [bPair]
          dsimp [bPair]
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
            ext i; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp), hbf, ih, mul_comm]
        · omega
      · right; omega

/-- Value of the exponent sequence of `bPair` at index $0$. -/
theorem bPair_fst_zero (cA : ℕ → ℤ) (K : ℕ) : (bPair cA K K).1 0 = 0 := by
  rw [bPair_fst_stable cA K (Nat.zero_le K) (le_refl 0)]
  rfl

/-- Matching of coefficients up to degree `m` for the second component of `bPair`. -/
theorem bPair_snd_coeff_eq (cA : ℕ → ℤ) (hc0 : cA 0 = 1) (K : ℕ) :
    ∀ {m : ℕ}, m ≤ K → ∀ k ≤ m, (bPair cA K m).2.coeff k = cA k := by
  intro m hm
  induction m with
  | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [bPair, hc0]
  | succ m ih =>
      intro k hk
      dsimp [bPair]
      rw [Polynomial.coeff_mul]
      let g := geomFactor (m + 1) ((bPair cA K m).2.coeff (m + 1) - cA (m + 1)) K
      have hg0 : g.coeff 0 = 1 :=
        signedGeomFactor_coeff_zero (by omega : 1 ≤ m + 1) hm _
      have hglt : ∀ j ∈ Icc 1 m, g.coeff j = 0 := fun j hj ↦ by
        rw [mem_Icc] at hj
        exact signedGeomFactor_coeff_lt (by omega : 1 ≤ m + 1) hm hj.1 (by omega) _
      have hgm : g.coeff (m + 1) = -((bPair cA K m).2.coeff (m + 1) - cA (m + 1)) := by
        simpa [g, geomFactor] using
          signedGeomFactor_coeff_self (s := 1) (by omega : 1 ≤ m + 1) hm
            ((bPair cA K m).2.coeff (m + 1) - cA (m + 1))
      rcases lt_or_eq_of_le hk with hlt | rfl
      · have hterm : ∀ x ∈ antidiagonal k, x ≠ (k, 0) →
            (bPair cA K m).2.coeff x.1 * g.coeff x.2 = 0 := by
          intro x hx hne
          rw [mem_antidiagonal] at hx
          have hx2 : 1 ≤ x.2 := by
            by_contra hx0
            exact hne (Prod.ext (by omega) (by omega))
          rw [hglt x.2 (mem_Icc.mpr ⟨hx2, by omega⟩), mul_zero]
        rw [sum_eq_single (k, 0) hterm (fun hnot ↦ absurd (mem_antidiagonal.mpr (add_zero k)) hnot),
          hg0, mul_one]
        exact ih (by omega) k (by omega)
      · have hsplit :
            ∑ x ∈ antidiagonal (m + 1), (bPair cA K m).2.coeff x.1 * g.coeff x.2 =
              (bPair cA K m).2.coeff (m + 1) * g.coeff 0 +
                (bPair cA K m).2.coeff 0 * g.coeff (m + 1) := by
          have hsub : {(m + 1, 0), (0, m + 1)} ⊆ antidiagonal (m + 1) := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp
          rw [← Finset.sum_subset hsub]
          · rw [sum_insert (by simp), sum_singleton]
          · intro x hx hnot
            rw [mem_antidiagonal] at hx
            simp only [mem_insert, mem_singleton, not_or] at hnot
            have hx2_ge : 1 ≤ x.2 := by
              by_contra h0
              exact hnot.1 (Prod.ext (by omega) (by omega))
            have hx2_le : x.2 ≤ m := by
              by_contra hm1
              exact hnot.2 (Prod.ext (by omega) (by omega))
            rw [hglt x.2 (mem_Icc.mpr ⟨hx2_ge, hx2_le⟩), mul_zero]
        rw [hsplit, hg0, mul_one, ih (by omega) 0 (Nat.zero_le m), hc0, one_mul, hgm]
        ring

/-- Power sum identity expressing $\mathsf{p}_k(\mathrm{Char}_{A(G)})$ as the divisor sum
$\sum_{m \mid k} m b_m$ for $1 \le k \le 2r$. -/
theorem intPolyPowerSum_eq_sum_divisors_b {n r : ℕ} (G : SimpleGraph (Fin n)) :
    let A := G.toDigraph.adjMatrix ℤ
    let cA : ℕ → ℤ := fun k ↦ polyTopCoeff A.charpoly k
    let b : ℕ → ℤ := (bPair cA (2 * r) (2 * r)).1
    ∀ k ∈ Icc 1 (2 * r), intPolyPowerSum A.charpoly k = ∑ m ∈ k.divisors, (m : ℤ) * b m := by
  intro A cA b
  let K := 2 * r
  have hc0 : cA 0 = 1 := polyTopCoeff_monic_zero (Matrix.charpoly_monic A)
  let P : ℤ[X] := ∏ m ∈ Icc 1 K, geomFactor m (b m) K
  let C_poly : ℤ[X] := ∑ k ∈ range (K + 1), C (cA k) * X ^ k
  have hPC : PolyModEq K P C_poly := by
    intro k hk
    have hP_eq : P = (bPair cA K K).2 := by
      rcases bPair_snd_eq_prod cA K K with h | hgt
      · exact h.symm
      · omega
    rw [hP_eq, bPair_snd_coeff_eq cA hc0 K le_rfl k hk]
    symm
    dsimp [C_poly]
    change (Polynomial.lcoeff ℤ k) (∑ i ∈ range (K + 1), C (cA i) * X ^ i) = cA k
    rw [map_sum, sum_eq_single k]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  let L_m (m : ℕ) : ℤ[X] := C ((m : ℤ) * b m) * ∑ j ∈ Icc 1 K, X ^ (j * m)
  have hP_deriv : PolyModEq K (X * Polynomial.derivative P) (-(∑ m ∈ Icc 1 K, L_m m) * P) :=
    polyModEq_X_mul_derivative_prod (Icc 1 K) (fun m ↦ geomFactor m (b m) K) L_m fun m hm ↦ by
      rw [mem_Icc] at hm
      simpa [L_m, mul_assoc] using geomFactor_X_mul_derivative hm.1 (b m)
  have hC_deriv : PolyModEq K (X * Polynomial.derivative C_poly)
      (-(∑ m ∈ Icc 1 K, L_m m) * C_poly) :=
    polyModEq_trans (polyModEq_X_mul_derivative (polyModEq_symm hPC))
      (polyModEq_trans hP_deriv
        (polyModEq_mul (polyModEq_refl K (-∑ m ∈ Icc 1 K, L_m m)) hPC))
  have hL_coeff_zero : (∑ m ∈ Icc 1 K, L_m m).coeff 0 = 0 := by
    change (Polynomial.lcoeff ℤ 0) (∑ m ∈ Icc 1 K, L_m m) = 0
    rw [map_sum]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [mem_Icc] at hm
    change (C ((m : ℤ) * b m) * ∑ j ∈ Icc 1 K, X ^ (j * m)).coeff 0 = 0
    rw [Polynomial.coeff_C_mul]
    change (m : ℤ) * b m * (Polynomial.lcoeff ℤ 0) (∑ j ∈ Icc 1 K, X ^ (j * m)) = 0
    rw [map_sum, sum_eq_zero (fun j hj ↦ by
      rw [mem_Icc] at hj
      simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ j * m by nlinarith]), mul_zero]
  have hL_coeff : ∀ s ∈ Icc 1 K,
      (∑ m ∈ Icc 1 K, L_m m).coeff s = ∑ m ∈ s.divisors, (m : ℤ) * b m := by
    intro s hs
    rw [mem_Icc] at hs
    change (Polynomial.lcoeff ℤ s) (∑ m ∈ Icc 1 K, L_m m) = _
    rw [map_sum]
    have hterm : ∀ m ∈ Icc 1 K,
        (Polynomial.lcoeff ℤ s) (L_m m) = if m ∣ s then (m : ℤ) * b m else 0 := by
      intro m hm
      rw [mem_Icc] at hm
      change (C ((m : ℤ) * b m) * ∑ j ∈ Icc 1 K, X ^ (j * m)).coeff s = _
      rw [Polynomial.coeff_C_mul]
      change (m : ℤ) * b m * (Polynomial.lcoeff ℤ s) (∑ j ∈ Icc 1 K, X ^ (j * m)) = _
      rw [map_sum]
      by_cases hmd : m ∣ s
      · rcases hmd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by nlinarith
        have hqK : q ≤ K := by nlinarith
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q, hq⟩ h)]
        rw [sum_eq_single q]
        · simp [hq, mul_comm q m]
        · intro j _ hne
          simp [show s ≠ j * m by intro heq; apply hne; nlinarith]
        · intro hnot
          exact absurd (mem_Icc.mpr ⟨hq1, hqK⟩) hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmd)]
        rw [sum_eq_zero (fun j _ ↦ by
          simp [show s ≠ j * m by intro heq; exact hmd ⟨j, heq.trans (mul_comm j m)⟩]),
          mul_zero]
    rw [sum_congr rfl hterm, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hmd⟩
      exact ⟨hmd, by omega⟩
    · rintro ⟨hmd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hmd hs.1, (Nat.le_of_dvd hs.1 hmd).trans hs.2⟩, hmd⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rw [mem_Icc] at hk
      have heq := hC_deriv k hk.2
      rw [coeff_X_mul_derivative, ite_eq_right_iff.mpr (by omega), neg_mul,
        Polynomial.coeff_neg, Polynomial.coeff_mul] at heq
      have hC_coeff : ∀ j ≤ K, C_poly.coeff j = cA j := fun j hj ↦ by
        dsimp [C_poly]
        change (Polynomial.lcoeff ℤ j) (∑ i ∈ range (K + 1), C (cA i) * X ^ i) = cA j
        rw [map_sum, sum_eq_single j]
        · simp
        · intro i _ hne
          simp [hne.symm]
        · intro hnot
          exact absurd (mem_range.mpr (by omega)) hnot
      have hanti :
          ∑ x ∈ antidiagonal k, (∑ m ∈ Icc 1 K, L_m m).coeff x.1 * C_poly.coeff x.2 =
            (∑ m ∈ k.divisors, (m : ℤ) * b m) +
              ∑ i ∈ Icc 1 (k - 1), cA i * ∑ m ∈ (k - i).divisors, (m : ℤ) * b m := by
        have hbij :
            ∑ x ∈ antidiagonal k, (∑ m ∈ Icc 1 K, L_m m).coeff x.1 * C_poly.coeff x.2 =
              ∑ i ∈ range (k + 1), (∑ m ∈ Icc 1 K, L_m m).coeff (k - i) * C_poly.coeff i := by
          refine sum_bij (fun x _ ↦ x.2)
            (fun x hx ↦ by rw [mem_antidiagonal] at hx; exact mem_range.mpr (by omega))
            (fun x₁ hx₁ x₂ hx₂ heq ↦ by
              rw [mem_antidiagonal] at hx₁ hx₂; ext <;> omega)
            (fun i hi ↦ by
              rw [mem_range] at hi; exact ⟨(k - i, i), mem_antidiagonal.mpr (by omega), rfl⟩)
            (fun x hx ↦ by rw [mem_antidiagonal] at hx; rw [show k - x.2 = x.1 by omega])
        rw [hbij]
        have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
          ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
        by_cases hk1 : k = 1
        · subst hk1
          rw [show range 2 = insert 0 {1} by decide, sum_insert (by simp), sum_singleton,
            Nat.sub_zero, Nat.sub_self, hL_coeff_zero, zero_mul, add_zero, hC_coeff 0 (by omega),
            hc0, mul_one, hL_coeff 1 (mem_Icc.mpr ⟨le_rfl, hk.2⟩)]
          simp
        · have h1k : 1 < k := by omega
          rw [hrange, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega), Nat.sub_zero, Nat.sub_self,
            hL_coeff_zero, zero_mul, zero_add, hC_coeff 0 (by omega), hc0, mul_one,
            hL_coeff k (mem_Icc.mpr hk)]
          congr 1
          refine sum_congr rfl fun i hi ↦ ?_
          rw [mem_Icc] at hi
          rw [hC_coeff i (by omega), hL_coeff (k - i) (mem_Icc.mpr ⟨by omega, by omega⟩), mul_comm]
      rw [hC_coeff k hk.2, hanti] at heq
      have hnewt := intPolyPowerSum_monic_newton (Matrix.charpoly_monic A) hk.1
      have hsum_ih :
          ∑ i ∈ Icc 1 (k - 1), cA i * intPolyPowerSum A.charpoly (k - i) =
            ∑ i ∈ Icc 1 (k - 1), cA i * ∑ m ∈ (k - i).divisors, (m : ℤ) * b m := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_Icc] at hi
        rw [ih (k - i) (by omega) (mem_Icc.mpr ⟨by omega, by omega⟩)]
      rw [hsum_ih] at hnewt
      linarith

/-- For any simple graph $G$ and odd $k$, $2$ divides $\mathsf{p}_k(\mathrm{Char}_{A(G)})$. -/
theorem two_dvd_intPolyPowerSum_of_odd {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ {k : ℕ}, Odd k → (2 : ℤ) ∣ intPolyPowerSum (G.toDigraph.adjMatrix ℤ).charpoly k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      let A := G.toDigraph.adjMatrix ℤ
      have hnewt := intPolyPowerSum_monic_newton
        (Matrix.charpoly_monic A) (Nat.one_le_iff_ne_zero.mpr hk.pos.ne')
      rw [hnewt, dvd_neg]
      refine dvd_add ?_ ?_
      · refine Finset.dvd_sum fun i hi ↦ ?_
        rw [mem_Icc] at hi
        rcases Nat.even_or_odd i with hev | hodd
        · refine dvd_mul_of_dvd_right (ih (k - i) (by omega) ?_) _
          rcases hk with ⟨a, rfl⟩
          rcases hev with ⟨b, rfl⟩
          exact ⟨a - b, by omega⟩
        · exact dvd_mul_of_dvd_left (even_polyTopCoeff_charpoly_adjMatrix_of_odd G hodd) _
      · exact dvd_mul_of_dvd_right (even_polyTopCoeff_charpoly_adjMatrix_of_odd G hk) _

/-- Evenness of the Euler-product exponent `b m` for odd indices `m ∈ Icc 1 (2 * r)`. -/
theorem even_b_of_odd {n r : ℕ} (G : SimpleGraph (Fin n)) :
    let A := G.toDigraph.adjMatrix ℤ
    let cA : ℕ → ℤ := fun k ↦ polyTopCoeff A.charpoly k
    let b : ℕ → ℤ := (bPair cA (2 * r) (2 * r)).1
    ∀ m ∈ Icc 1 (2 * r), Odd m → Even (b m) := by
  intro A cA b m hm hmodd
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rw [mem_Icc] at hm
      have hpow := intPolyPowerSum_eq_sum_divisors_b G (r := r) m (mem_Icc.mpr hm)
      change intPolyPowerSum A.charpoly m = ∑ d ∈ m.divisors, (d : ℤ) * b d at hpow
      have hdvd := two_dvd_intPolyPowerSum_of_odd G hmodd
      rw [hpow, ← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)] at hdvd
      have hprop : (2 : ℤ) ∣ ∑ d ∈ m.divisors.erase m, (d : ℤ) * b d := by
        refine Finset.dvd_sum fun d hd ↦ ?_
        rw [mem_erase, Nat.mem_divisors] at hd
        have hd_dvd : d ∣ m := hd.2.1
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm.1
        have hd_lt : d < m := Nat.lt_of_le_of_ne (Nat.le_of_dvd hm.1 hd_dvd) hd.1
        have hd_odd : Odd d := hmodd.of_dvd_nat hd_dvd
        exact dvd_mul_of_dvd_right
          (even_iff_two_dvd.mp (ih d hd_lt (mem_Icc.mpr ⟨hd_pos, by omega⟩) hd_odd)) _
      have hmdvd : (2 : ℤ) ∣ (m : ℤ) * b m := (dvd_add_left hprop).mp hdvd
      rcases hmodd with ⟨t, ht⟩
      have hcop : IsCoprime (2 : ℤ) (m : ℤ) :=
        ⟨-(t : ℤ), 1, by rw [show (m : ℤ) = 2 * (t : ℤ) + 1 by exact_mod_cast ht]; ring⟩
      exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_left hmdvd)

/-- Möbius-style totient inversion identity over divisors of a positive natural number `N`. -/
theorem sum_divisors_totient_mul_sum_divisors (N : ℕ) (hN : 1 ≤ N) (b : ℕ → ℤ) :
    ∑ d ∈ N.divisors, (Nat.totient (N / d) : ℤ) * ∑ m ∈ d.divisors, (m : ℤ) * b m =
      (N : ℤ) * ∑ m ∈ N.divisors, b m := by
  have hsum :
      ∑ d ∈ N.divisors, (Nat.totient (N / d) : ℤ) * ∑ m ∈ d.divisors, (m : ℤ) * b m =
        ∑ d ∈ N.divisors, ∑ m ∈ d.divisors, (Nat.totient (N / d) : ℤ) * ((m : ℤ) * b m) := by
    refine sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
  rw [hsum]
  let S : Finset (ℕ × ℕ) :=
    (N.divisors ×ˢ N.divisors).filter fun x ↦ x.2 ∣ x.1
  have hL :
      (∑ d ∈ N.divisors, ∑ m ∈ d.divisors, (Nat.totient (N / d) : ℤ) * ((m : ℤ) * b m)) =
        ∑ x ∈ S, (Nat.totient (N / x.1) : ℤ) * ((x.2 : ℤ) * b x.2) := by
    rw [Finset.sum_sigma']
    refine sum_bij (fun x _ ↦ (x.1, x.2))
      (fun ⟨d, m⟩ hx ↦ by
        rw [mem_sigma, Nat.mem_divisors, Nat.mem_divisors] at hx
        rw [mem_filter, mem_product, Nat.mem_divisors, Nat.mem_divisors]
        exact ⟨⟨hx.1, ⟨dvd_trans hx.2.1 hx.1.1, by omega⟩⟩, hx.2.1⟩)
      (fun ⟨d₁, m₁⟩ _ ⟨d₂, m₂⟩ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq; cases heq.1; cases heq.2; rfl)
      (fun ⟨d, m⟩ hx ↦ by
        rw [mem_filter, mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
        exact ⟨⟨d, m⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr hx.1.1,
          Nat.mem_divisors.mpr ⟨hx.2, (Nat.pos_of_dvd_of_pos hx.1.1.1 (by omega)).ne'⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hR :
      (N : ℤ) * ∑ m ∈ N.divisors, b m =
        ∑ m ∈ N.divisors, (m : ℤ) * b m * ∑ s ∈ (N / m).divisors, (Nat.totient ((N / m) / s) : ℤ) :=
    by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [Nat.mem_divisors] at hm
      have hsum_tot : ∑ s ∈ (N / m).divisors, Nat.totient ((N / m) / s) = N / m := by
        have hrev : ∑ s ∈ (N / m).divisors, Nat.totient ((N / m) / s) =
            ∑ q ∈ (N / m).divisors, Nat.totient q :=
          sum_bij (fun s _ ↦ (N / m) / s)
            (fun s hs ↦ by
              rw [Nat.mem_divisors] at hs
              exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hs.1, hs.2⟩)
            (fun s₁ hs₁ s₂ hs₂ heq ↦ by
              rw [Nat.mem_divisors] at hs₁ hs₂
              have h1 := Nat.mul_div_cancel' hs₁.1
              have h2 := Nat.mul_div_cancel' hs₂.1
              rw [← heq] at h2
              have hdiv_pos : 0 < N / m / s₁ := by
                rcases hs₁.1 with ⟨q, hq⟩
                have hq0 : q ≠ 0 := by
                  intro h0; subst h0; rw [mul_zero] at hq; exact hs₁.2 hq
                rw [hq, Nat.mul_div_cancel_left _
                  (Nat.pos_of_dvd_of_pos hs₁.1 (Nat.pos_of_ne_zero hs₁.2))]
                exact Nat.pos_of_ne_zero hq0
              exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm))
            (fun q hq ↦ by
              rw [Nat.mem_divisors] at hq
              exact ⟨(N / m) / q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq.1, hq.2⟩,
                Nat.div_div_self hq.1 hq.2⟩)
            (fun _ _ ↦ rfl)
        rw [hrev, Nat.sum_totient]
      have htotZ :
          (∑ s ∈ (N / m).divisors, (Nat.totient ((N / m) / s) : ℤ)) = ((N / m : ℕ) : ℤ) := by
        exact_mod_cast hsum_tot
      rw [htotZ, show (m : ℤ) * b m * ((N / m : ℕ) : ℤ) = ((m * (N / m) : ℕ) : ℤ) * b m by
        push_cast; ring, Nat.mul_div_cancel' hm.1]
  rw [hL, hR]
  rw [show ∑ m ∈ N.divisors, (m : ℤ) * b m *
        ∑ s ∈ (N / m).divisors, (Nat.totient ((N / m) / s) : ℤ) =
      ∑ m ∈ N.divisors, ∑ s ∈ (N / m).divisors,
        (Nat.totient ((N / m) / s) : ℤ) * ((m : ℤ) * b m) from
    sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]; refine sum_congr rfl fun s _ ↦ by ring]
  rw [Finset.sum_sigma']
  symm
  refine sum_bij (fun x _ ↦ (x.1 * x.2, x.1))
    (fun ⟨m, s⟩ hx ↦ by
      rw [mem_sigma, Nat.mem_divisors, Nat.mem_divisors] at hx
      have hmul : m * s ∣ N := by
        rcases hx.1.1 with ⟨q, hq⟩
        rw [hq, Nat.mul_div_cancel_left _
          (Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2))] at hx
        rcases hx.2.1 with ⟨r, hr⟩
        exact ⟨r, by rw [hq, hr]; ring⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hmul, by omega⟩,
        Nat.mem_divisors.mpr hx.1⟩, dvd_mul_right _ _⟩)
    (fun ⟨m₁, s₁⟩ hx₁ ⟨m₂, s₂⟩ hx₂ heq ↦ by
      rw [mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      have hm1_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hx₁.1.1 (by omega)
      obtain rfl : m₁ = m₂ := heq.2
      have hs : s₁ = s₂ := mul_left_cancel₀ hm1_pos.ne' heq.1
      subst hs; rfl)
    (fun y hy ↦ by
      rw [mem_filter, mem_product, Nat.mem_divisors, Nat.mem_divisors] at hy
      have hy2_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hy.1.2.1 (by omega)
      refine ⟨⟨y.2, y.1 / y.2⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr hy.1.2,
        Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩, ?_⟩
      · exact (Nat.div_dvd_iff_dvd_mul hy.2 hy2_pos).mpr
          (by rw [Nat.mul_div_cancel' hy.1.2.1]; exact hy.1.1.1)
      · exact Nat.div_ne_zero_iff.mpr ⟨hy2_pos.ne', Nat.le_of_dvd (by omega) hy.1.2.1⟩
      · exact Prod.ext (Nat.mul_div_cancel' hy.2) rfl)
    (fun ⟨m, s⟩ hx ↦ by
      rw [mem_sigma, Nat.mem_divisors] at hx
      rw [Nat.div_div_eq_div_mul, mul_comm m s])

end Papers.arxiv_2511_08333
