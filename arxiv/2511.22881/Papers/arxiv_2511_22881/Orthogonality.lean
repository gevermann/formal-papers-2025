module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22881.Defs
public import Papers.arxiv_2511_22881.FourierInterpolation
public import Papers.arxiv_2511_22881.SignedHalfSums
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality in Signed Half Sums and Signed-Half-Sum Reduction

This module formalizes the joint-vanishing characterization of low-degree square-root polynomials,
orthogonality in signed half sums, and reduction to lower-order signed half sums, following Chnaras
and Kupinsky (`arXiv:2511.22881v1`), proved under standard Lean axioms.

## Main declarations

- `highDegreeOddIndices`, `natDegree_fourierSquareRootPoly_le_iff`: characterization of degree
  $\le m$ square-root polynomials via the joint signed-half-sum zero set $V_{r, K_m}^{(\zeta)}$.
- `prefixSignedSum`, `prefixSignedSum_eq_signedHalfSum_of_dvd`,
  `signedHalfSum_eq_prefixSignedSum_mul`: block factorization of $H_{r, k}(\varepsilon)$ for sign
  patterns periodic up to sign.
- `signedHalfSum_of_isAlternatingPeriodic_domain`, `signedHalfSum_of_isAlternatingPeriodic`,
  `isAlternatingPeriodic_of_vanishing_outside_odd_class`,
  `isAlternatingPeriodic_div_of_vanishing_outside_odd_class`, `orthogonality_criterion_iff`:
  forward and converse directions of the orthogonality criterion for odd moduli $M \mid D$.
- `counterexample_orthogonality_criterion_even_modulus_p13`,
  `counterexample_orthogonality_criterion_proper_divisor_p19`: counterexamples showing why the
  converse of the orthogonality criterion requires $M$ to be odd ($p = 13, r = 6, d = 1, M = 6$)
  and why a proper odd divisor $M \mid D$ yields alternating periodicity of order $r / M$ rather
  than $d$ unless $d = a(\varepsilon)$ ($p = 19, r = 9, d = 1, D = 9, M = 3$).
- `ReducesToSignedHalfSumLiteral`, `ReducesToScaledSignedHalfSum`,
  `reducesToScaledSignedHalfSum_alternatingOrder`,
  `counterexample_reducesToSignedHalfSumLiteral_p19`: literal vs. scaled signed-half-sum reduction
  at alternating order $a(\varepsilon)$ and disproof of the unscaled index at $p = 19$.

## Source correspondence

- `main.tex:794–823` (Proposition 5.5, low-degree polynomials via joint vanishing sets)
- `main.tex:1072–1095` (`lem:orthogonality_structure`, Lemma 5.14)
- `main.tex:1097–1202` (`thm:orthogonality_criterion`, Theorem 5.15)
- `main.tex:1204–1220` (Definition 5.16 and Proposition 5.17, reduction to $(a(\varepsilon), k / D)$
  signed half sums)

## Formalization Notes

- In Theorem 5.15 (`thm:orthogonality_criterion`, `main.tex:1097–1115`), if $M \mid D$ is even,
  a single odd residue class modulo $M$ can come from an odd divisor of $M / 2$ while $D$ is even
  (`counterexample_orthogonality_criterion_even_modulus_p13`), and if $1 < M < D$ is a proper odd
  divisor without assuming $d = a(\varepsilon)$, vanishing outside one odd class modulo $M$ forces
  alternating periodicity of order $r / M > d$ rather than $M = D$
  (`counterexample_orthogonality_criterion_proper_divisor_p19`, repaired in
  `isAlternatingPeriodic_div_of_vanishing_outside_odd_class`).
- In Definition 5.16 and Proposition 5.17 (`main.tex:1204–1220`), the reduced signed half sum over
  $\eta = \zeta^D$ has scaled frequency $k / D$ (`reducesToScaledSignedHalfSum_alternatingOrder`)
  rather than unscaled $k$ (`counterexample_reducesToSignedHalfSumLiteral_p19`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset FiniteField

private lemma odd_prime_half {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    0 < (p - 1) / 2 ∧ 2 * ((p - 1) / 2) = p - 1 ∧ p - 1 = 2 * ((p - 1) / 2) ∧
      (2 : ZMod p) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  refine ⟨by omega, by omega, by omega, fun h2 ↦ ?_⟩
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2))
  omega

private lemma signCast_neg_one_pow {R : Type*} [Ring R] (n : ℕ) :
    signCast (R := R) ((-1 : ℤˣ) ^ n) = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, signCast_mul, ih, signCast_neg_one, pow_succ]

private lemma signCast_neg_one_pow_units {R : Type*} [Ring R] (n : ℕ) :
    signCast (R := R) ((-1 : ℤˣ) ^ n) = (((-1 : Rˣ) ^ n : Rˣ) : R) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, signCast_mul, ih, signCast_neg_one, pow_succ, Units.val_mul, Units.val_neg,
      Units.val_one]

private lemma isPrimitiveRoot_of_pow_eq_one {R : Type*} [CommMonoid R] (x : R) (k : ℕ)
    (hk : 0 < k) (h1 : x ^ k = 1) (hne : ∀ r < k, 0 < r → x ^ r ≠ 1) : IsPrimitiveRoot x k := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨h1, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hpow : x ^ l = x ^ (l % k) := by
    conv_lhs => rw [← Nat.div_add_mod l k]
    rw [pow_add, pow_mul, h1, one_pow, one_mul]
  exact hne (l % k) (Nat.mod_lt l hk)
    (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)) (hpow ▸ hl)

/-! ### Low-degree square-root polynomials via joint vanishing sets -/

/-- The odd frequency set $K_m = \{1 - 2(m + 1), \dots, 1 - 2(r - 1)\} \subseteq \mathbb{Z}$
indexing coefficients above degree $m$. -/
def highDegreeOddIndices (r m : ℕ) : Set ℤ :=
  ((Finset.Icc (m + 1) (r - 1)).image fun k : ℕ ↦ 1 - 2 * (k : ℤ) : Set ℤ)

theorem highDegreeOddIndices_def (r m : ℕ) :
    highDegreeOddIndices r m =
      ((Finset.Icc (m + 1) (r - 1)).image fun k : ℕ ↦ 1 - 2 * (k : ℤ) : Set ℤ) := by rfl

@[simp, grind =]
theorem mem_highDegreeOddIndices {r m : ℕ} {z : ℤ} :
    z ∈ highDegreeOddIndices r m ↔
      ∃ k : ℕ, m + 1 ≤ k ∧ k ≤ r - 1 ∧ 1 - 2 * (k : ℤ) = z := by
  simp only [highDegreeOddIndices, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, and_assoc]

/-- Every element of `highDegreeOddIndices r m` is an odd integer. -/
theorem odd_of_mem_highDegreeOddIndices {r m : ℕ} {z : ℤ} (hz : z ∈ highDegreeOddIndices r m) :
    Odd z := by
  obtain ⟨k, -, -, rfl⟩ := mem_highDegreeOddIndices.mp hz; exact ⟨-(k : ℤ), by ring⟩

/-- A reduced square-root polynomial $f_\varepsilon$ has degree at most $m$ if and only if
$\varepsilon \in V_{r, K_m}^{(\zeta)}$. -/
theorem natDegree_fourierSquareRootPoly_le_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (ε : SignVec ((p - 1) / 2)) (m : ℕ) :
    (fourierSquareRootPoly (ζ : ZMod p) ε).natDegree ≤ m ↔
      ε ∈ signedHalfSumJointZeroSet ((p - 1) / 2) ζ (highDegreeOddIndices ((p - 1) / 2) m) := by
  obtain ⟨hr_pos, h2r, hr2, -⟩ := odd_prime_half hp
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) ((p - 1) / 2) := hζ.pow (by omega) hr2
  have hr_ne := natCast_ne_zero_of_isPrimitiveRoot hr_pos hζ2
  have hdeg_lt := natDegree_fourierSquareRootPoly_lt hr_pos hζ2 ε
  rw [natDegree_le_iff_coeff_eq_zero, mem_signedHalfSumJointZeroSet]
  refine ⟨fun hcoeff z hz ↦ ?_, fun hzero k hmk ↦ ?_⟩
  · obtain ⟨k, hmk, hkr, rfl⟩ := mem_highDegreeOddIndices.mp hz
    have hc := coeff_fourierSquareRootPoly_units hr_pos hζ2 ε (by omega : k < (p - 1) / 2)
    rw [hcoeff k (by omega)] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (inv_ne_zero hr_ne)
  · by_cases hk_lt : k < (p - 1) / 2
    · rw [coeff_fourierSquareRootPoly_units hr_pos hζ2 ε hk_lt,
        hzero _ (mem_highDegreeOddIndices.mpr ⟨k, by omega, by omega, rfl⟩), mul_zero]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_lt (not_lt.mp hk_lt))

/-! ### Block factorization, orthogonality criterion, and signed-half-sum reduction -/

/-- The prefix signed sum $B_k = \sum_{y=0}^{d-1} \varepsilon_y \zeta^{y k}$. -/
def prefixSignedSum {R : Type*} [CommRing R] {r : ℕ} (ζ : Rˣ) (d : ℕ) (k : ℤ)
    (ε : SignVec r) (hd : d ≤ r) : R :=
  ∑ y : Fin d, signCast (ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd⟩) *
    ((ζ ^ ((y : ℕ) * k : ℤ) : Rˣ) : R)

theorem prefixSignedSum_def {R : Type*} [CommRing R] {r : ℕ} (ζ : Rˣ) (d : ℕ) (k : ℤ)
    (ε : SignVec r) (hd : d ≤ r) :
    prefixSignedSum ζ d k ε hd =
      ∑ y : Fin d, signCast (ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd⟩) *
        ((ζ ^ ((y : ℕ) * k : ℤ) : Rˣ) : R) := by rfl

/-- When $(r / d) \mid k$, $B_k$ equals $H_{d, k / (r / d)}^{(\zeta^{r / d})}$ on the length-$d$
prefix of $\varepsilon$. -/
theorem prefixSignedSum_eq_signedHalfSum_of_dvd {R : Type*} [CommRing R] {r d : ℕ} (ζ : Rˣ)
    {k : ℤ} (ε : SignVec r) (hd : d ≤ r) (hdvd : ((r / d : ℕ) : ℤ) ∣ k) :
    prefixSignedSum ζ d k ε hd =
      signedHalfSum (ζ ^ (r / d)) (k / ((r / d : ℕ) : ℤ))
        (fun y : Fin d ↦ ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd⟩) := by
  rw [prefixSignedSum_def, signedHalfSum_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 2; rw [← zpow_natCast ζ (r / d), ← zpow_mul]; congr 1
  rw [show ((r / d : ℕ) : ℤ) * ((y : ℕ) * (k / ((r / d : ℕ) : ℤ))) =
    (y : ℕ) * (((r / d : ℕ) : ℤ) * (k / ((r / d : ℕ) : ℤ))) by ring, Int.mul_ediv_cancel' hdvd]

/-- Block factorization of $H_{r, k}^{(\zeta)}(\varepsilon)$ for a sign vector $\varepsilon$ that
is $d$-periodic up to sign $\delta \in E_{r / d}$. -/
theorem signedHalfSum_eq_prefixSignedSum_mul {R : Type*} [CommRing R] {r d : ℕ} (ζ : Rˣ)
    (k : ℤ) {δ : SignVec (r / d)} {ε : SignVec r} (hper : IsPeriodicUpToSign d δ ε)
    (hd : d ≤ r) :
    signedHalfSum ζ k ε =
      prefixSignedSum ζ d k ε hd *
        ∑ x : Fin (r / d), signCast (δ x) * (((ζ ^ d) ^ ((x : ℕ) * k : ℤ) : Rˣ) : R) := by
  obtain ⟨hd_dvd, hd_pos, hblk⟩ := (isPeriodicUpToSign_def d δ ε).mp hper
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  have hxy_lt : ∀ (x : Fin (r / d)) (y : Fin d), d * (x : ℕ) + (y : ℕ) < r := fun x y ↦ by
    have : d * ((x : ℕ) + 1) ≤ r := (Nat.mul_le_mul_left d x.isLt).trans_eq hdD
    rw [mul_add, mul_one] at this; omega
  let e : Fin (r / d) × Fin d ≃ Fin r :=
    { toFun := fun p ↦ ⟨d * (p.1 : ℕ) + (p.2 : ℕ), hxy_lt p.1 p.2⟩
      invFun := fun n ↦
        (⟨(n : ℕ) / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hdD]; exact n.isLt)⟩,
          ⟨(n : ℕ) % d, Nat.mod_lt _ hd_pos⟩)
      left_inv := fun ⟨x, y⟩ ↦ by
        ext <;> dsimp
        · rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt y.isLt, add_zero]
        · rw [mul_comm d (x : ℕ), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt]
      right_inv := fun n ↦ Fin.ext (Nat.div_add_mod (n : ℕ) d) }
  rw [signedHalfSum_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, prefixSignedSum_def,
    Finset.sum_mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp [e]; rw [hblk x y (hxy_lt x y), signCast_mul]
  have hzpow : ζ ^ (((d : ℤ) * (x : ℕ) + (y : ℕ)) * k) =
      (ζ ^ d) ^ ((x : ℕ) * k : ℤ) * ζ ^ ((y : ℕ) * k : ℤ) := by
    rw [← zpow_natCast ζ d, ← zpow_mul, ← zpow_add]; congr 1; ring
  rw [hzpow, Units.val_mul]; ring

private theorem isPrimitiveRoot_neg_pow_of_odd_quot {R : Type*} [CommRing R] [IsDomain R]
    {r d : ℕ} (hr : 0 < r) (hd_dvd : d ∣ r) (hodd : Odd (r / d))
    {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) (2 * r)) :
    IsPrimitiveRoot ((-(ζ ^ d) : Rˣ) : R) (r / d) := by
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  have hζ2d : IsPrimitiveRoot ((ζ : R) ^ (2 * d)) (r / d) :=
    hζ.pow (by omega) (by rw [show 2 * d * (r / d) = 2 * (d * (r / d)) by ring, hdD])
  rw [IsPrimitiveRoot.iff_def]; refine ⟨?_, fun l hl ↦ hζ2d.dvd_of_pow_eq_one l ?_⟩
  · rw [Units.val_neg, Units.val_pow_eq_pow_val, neg_pow, hodd.neg_one_pow, ← pow_mul, hdD,
      primitiveRoot_two_mul_pow_eq_neg_one hr hζ]; ring
  · calc ((ζ : R) ^ (2 * d)) ^ l = (((-(ζ ^ d) : Rˣ) : R) ^ 2) ^ l := by
          rw [Units.val_neg, Units.val_pow_eq_pow_val]; ring
      _ = (((-(ζ ^ d) : Rˣ) : R) ^ l) ^ 2 := pow_right_comm _ 2 l
      _ = 1 := by rw [hl, one_pow]

/-- Over any integral domain, if $\varepsilon \in E_r$ is alternating periodic of order $d$ with
$D = r / d$ odd and $k$ is odd, then $H_{r, k}^{(\zeta)}(\varepsilon)$ equals $D B_k$ when
$D \mid k$ and $0$ otherwise. -/
theorem signedHalfSum_of_isAlternatingPeriodic_domain {R : Type*} [CommRing R] [IsDomain R]
    {r d : ℕ} (hr : 0 < r) {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) (2 * r))
    {ε : SignVec r} (hper : IsAlternatingPeriodic d ε) (hodd : Odd (r / d)) (hd : d ≤ r)
    {k : ℤ} (hk : Odd k) :
    signedHalfSum ζ k ε =
      if ((r / d : ℕ) : ℤ) ∣ k then ((r / d : ℕ) : R) * prefixSignedSum ζ d k ε hd else 0 := by
  obtain ⟨hd_dvd, -, _⟩ :=
    (isPeriodicUpToSign_def d _ ε).mp ((isAlternatingPeriodic_def d ε).mp hper)
  rw [signedHalfSum_eq_prefixSignedSum_mul ζ k ((isAlternatingPeriodic_def d ε).mp hper) hd]
  let γ : Rˣ := -(ζ ^ d)
  have hγ_prim := isPrimitiveRoot_neg_pow_of_odd_quot hr hd_dvd hodd hζ
  have hterm : ∀ x : Fin (r / d),
      signCast ((-1 : ℤˣ) ^ (x : ℕ)) * (((ζ ^ d) ^ ((x : ℕ) * k : ℤ) : Rˣ) : R) =
        ((γ ^ ((x : ℕ) * k : ℤ) : Rˣ) : R) := fun x ↦ by
    obtain ⟨m, rfl⟩ := hk
    have hneg_k : (-1 : Rˣ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add, zpow_one, zpow_mul, show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp,
        one_zpow, one_mul]
    have hγ_pow : γ ^ ((x : ℕ) * (2 * m + 1) : ℤ) =
        (-1 : Rˣ) ^ (x : ℕ) * (ζ ^ d) ^ ((x : ℕ) * (2 * m + 1) : ℤ) := by
      rw [show γ = (-1 : Rˣ) * (ζ ^ d) by ext; simp [γ], mul_zpow, mul_comm ((x : ℕ) : ℤ),
        zpow_mul, hneg_k, zpow_natCast]
    rw [hγ_pow, Units.val_mul, signCast_neg_one_pow_units]
  simp_rw [hterm]; rw [sum_zpow_primitiveRoot_eq hγ_prim k]; split_ifs <;> ring

/-- Modulo an odd prime $p$, if $\varepsilon \in E_{(p - 1)/2}$ is alternating periodic of order
$d$ with $D = \frac{p - 1}{2} / d$ odd and $k$ is odd, then $H_{r, k}^{(\zeta)}(\varepsilon)$
equals $D B_k$ when $D \mid k$ and $0$ otherwise. -/
theorem signedHalfSum_of_isAlternatingPeriodic {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    {ε : SignVec ((p - 1) / 2)} (hper : IsAlternatingPeriodic d ε)
    (hodd : Odd (((p - 1) / 2) / d)) (hd : d ≤ (p - 1) / 2) {k : ℤ} (hk : Odd k) :
    signedHalfSum ζ k ε =
      if ((((p - 1) / 2) / d : ℕ) : ℤ) ∣ k then
        ((((p - 1) / 2) / d : ℕ) : ZMod p) * prefixSignedSum ζ d k ε hd
      else 0 := by
  obtain ⟨hr_pos, h2r, -, -⟩ := odd_prime_half hp
  exact signedHalfSum_of_isAlternatingPeriodic_domain hr_pos (by rwa [h2r]) hper hodd hd hk

private lemma isCoprime_odd_two_int {D : ℕ} (hD : Odd D) : IsCoprime (D : ℤ) 2 := by
  obtain ⟨m, rfl⟩ := hD; exact ⟨1, -(m : ℤ), by push_cast; ring⟩

/-- Converse orthogonality criterion at modulus $D = r / d$ ($D$ odd): if
$H_{r, k}^{(\zeta)}(\varepsilon) = 0$ for all odd $k$ with $D \nmid (k - \alpha)$, then
$D \mid \alpha$ and $\varepsilon$ is alternating periodic of order $d$. -/
theorem isAlternatingPeriodic_of_vanishing_outside_odd_class {p d : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hodd : Odd (((p - 1) / 2) / d))
    {ε : SignVec ((p - 1) / 2)} {α : ℤ}
    (hvan : ∀ k : ℤ, Odd k → ¬(((((p - 1) / 2) / d : ℕ) : ℤ) ∣ (k - α)) →
      signedHalfSum ζ k ε = 0) :
    (((((p - 1) / 2) / d : ℕ) : ℤ) ∣ α) ∧ IsAlternatingPeriodic d ε := by
  obtain ⟨hr_pos, h2r, hr2, h2_ne⟩ := odd_prime_half hp
  let r := (p - 1) / 2; let D := r / d
  have hdD : d * D = r := Nat.mul_div_cancel' hd_dvd
  have hζ2 : IsPrimitiveRoot ((ζ : ZMod p) ^ 2) r := hζ.pow (by omega) hr2
  let f := fourierSquareRootPoly (ζ : ZMod p) ε
  have hf_ne := fourierSquareRootPoly_ne_zero hr_pos hζ2 ε
  have hf_deg := natDegree_fourierSquareRootPoly_lt hr_pos hζ2 ε
  let k₀ := f.natDegree
  have hdvd_of_coeff : ∀ {j : ℕ}, j < r → f.coeff j ≠ 0 → (D : ℤ) ∣ (1 - 2 * (j : ℤ) - α) := by
    intro j hj hcj; by_contra hnd
    rw [coeff_fourierSquareRootPoly_units hr_pos hζ2 ε hj,
      hvan (1 - 2 * (j : ℤ)) ⟨-(j : ℤ), by ring⟩ hnd, mul_zero] at hcj; exact hcj rfl
  have hk₀_mod := hdvd_of_coeff hf_deg (leadingCoeff_ne_zero.mpr hf_ne)
  have hj_diff : ∀ {j : ℕ}, j < r → f.coeff j ≠ 0 → (D : ℤ) ∣ ((j : ℤ) - (k₀ : ℤ)) :=
    fun {j} hj hcj ↦ by
      have hsub := dvd_sub hk₀_mod (hdvd_of_coeff hj hcj)
      rw [show (1 - 2 * (k₀ : ℤ) - α) - (1 - 2 * (j : ℤ) - α) = 2 * ((j : ℤ) - (k₀ : ℤ)) by
        ring] at hsub
      exact (isCoprime_odd_two_int hodd).dvd_of_dvd_mul_left hsub
  have heval_scale : ∀ (u : (ZMod p)ˣ), u ^ D = 1 → ∀ a : ZMod p,
      f.eval ((u : ZMod p) * a) = (u : ZMod p) ^ k₀ * f.eval a := fun u huD a ↦ by
    rw [Polynomial.eval_eq_sum_range' hf_deg _, Polynomial.eval_eq_sum_range' hf_deg a,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hcj : f.coeff j = 0
    · simp [f, hcj]
    · obtain ⟨t, ht⟩ := hj_diff (Finset.mem_range.mp hj) hcj
      have huj : u ^ j = u ^ k₀ := by
        rw [← zpow_natCast u j, show (j : ℤ) = (k₀ : ℤ) + (D : ℤ) * t by linarith,
          zpow_add, zpow_mul, zpow_natCast u k₀, zpow_natCast u D, huD, one_zpow, mul_one]
      have huj_val : (u : ZMod p) ^ j = (u : ZMod p) ^ k₀ := by
        simpa only [Units.val_pow_eq_pow_val] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) huj
      rw [mul_pow, huj_val]; ring
  let bu : (ZMod p)ˣ := ζ ^ (2 * d)
  have hζ_prim_u : IsPrimitiveRoot ζ (2 * r) := IsPrimitiveRoot.coe_units_iff.mp (by rwa [h2r])
  have hbu_D : bu ^ D = 1 := by
    dsimp [bu]; rw [← pow_mul, show 2 * d * D = 2 * r by rw [← hdD]; ring, hζ_prim_u.pow_eq_one]
  have hf_sq := computesSquareRootsOn_fourierSquareRootPoly hζ2 ε
  have hf1 := computesSquareRootsOn_iff.mp hf_sq 1 (one_mem_subgroupNodes _ hr_pos)
  have hbu_mem : (bu : ZMod p) ∈ subgroupNodes r ((ζ : ZMod p) ^ 2) := by
    have hpow1 : bu ^ r = 1 := by
      dsimp [bu]
      rw [← pow_mul, show 2 * d * r = (2 * r) * d by ring, pow_mul, hζ_prim_u.pow_eq_one, one_pow]
    rw [subgroupNodes_eq_quadraticResidues hp hζ2, mem_quadraticResidues_zmod_iff_pow_eq_one hp]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (Units.val : (ZMod p)ˣ → ZMod p) hpow1
  have hfbu := computesSquareRootsOn_iff.mp hf_sq (bu : ZMod p) hbu_mem
  have hbu_eq : bu ^ (2 * k₀) = bu := by
    apply Units.ext; have hev := congrArg (· ^ 2) (heval_scale bu hbu_D 1)
    rw [mul_one, hfbu, mul_pow, hf1, mul_one, ← pow_mul, mul_comm k₀ 2] at hev
    simpa only [Units.val_pow_eq_pow_val] using hev.symm
  have hdvd_2k₀ : (D : ℤ) ∣ (2 * (k₀ : ℤ) - 1) := by
    have hz1 : ζ ^ ((2 * d : ℤ) * (2 * (k₀ : ℤ) - 1)) = 1 := by
      rw [mul_sub, mul_one, zpow_sub,
        show (2 * d : ℤ) * (2 * (k₀ : ℤ)) = ((2 * d * (2 * k₀) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_mul ζ (2 * d) (2 * k₀), show ζ ^ (2 * d) = bu by rfl, hbu_eq,
        show (2 * d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact mul_inv_cancel bu
    have hdvd_2r := (hζ_prim_u.zpow_eq_one_iff_dvd _).mp hz1
    rw [show ((2 * r : ℕ) : ℤ) = (2 * d : ℤ) * (D : ℤ) by
      exact_mod_cast (show 2 * r = 2 * d * D by rw [← hdD]; ring)] at hdvd_2r
    exact (mul_dvd_mul_iff_left (by positivity : (2 * d : ℤ) ≠ 0)).mp hdvd_2r
  have hdvd_α : (D : ℤ) ∣ α := by
    have hsum := dvd_add hk₀_mod hdvd_2k₀
    rwa [show (1 - 2 * (k₀ : ℤ) - α) + (2 * (k₀ : ℤ) - 1) = -α by ring, dvd_neg] at hsum
  refine ⟨hdvd_α, ?_⟩; rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
  refine ⟨hd_dvd, hd_pos, fun x y hxy ↦ ?_⟩
  obtain ⟨m, hm⟩ := hdvd_2k₀
  have hm_odd : Odd m := by
    rcases Int.even_or_odd m with ⟨t, rfl⟩ | hmo
    · exfalso; have ⟨u, hu⟩ := hodd
      have hu_z : (D : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      have hpar : 2 * (k₀ : ℤ) - 1 = 2 * ((2 * (u : ℤ) + 1) * t) := by rw [hm, hu_z]; ring
      omega
    · exact hmo
  let hy_r : (y : ℕ) < r := lt_of_le_of_lt (Nat.le_add_left _ _) hxy
  have hev_xy := heval_scale (bu ^ (x : ℕ)) (by rw [pow_right_comm, hbu_D, one_pow])
    (((ζ : ZMod p) ^ 2) ^ (y : ℕ))
  have hlhs : ((bu ^ (x : ℕ) : (ZMod p)ˣ) : ZMod p) * ((ζ : ZMod p) ^ 2) ^ (y : ℕ) =
      ((ζ : ZMod p) ^ 2) ^ (d * (x : ℕ) + (y : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, show (bu : ZMod p) = ((ζ : ZMod p) ^ 2) ^ d by
      dsimp [bu]; rw [pow_mul], ← pow_mul, ← pow_add]
  rw [hlhs, eval_fourierSquareRootPoly_pow hζ2 ε ⟨d * (x : ℕ) + (y : ℕ), hxy⟩,
    eval_fourierSquareRootPoly_pow hζ2 ε ⟨(y : ℕ), hy_r⟩] at hev_xy; dsimp at hev_xy
  have hpow_k₀ : ((bu : ZMod p) ^ (x : ℕ)) ^ k₀ =
      signCast ((-1 : ℤˣ) ^ (x : ℕ)) * (ζ : ZMod p) ^ (d * (x : ℕ)) := by
    have hzr : ζ ^ r = -1 := by
      ext; rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      exact primitiveRoot_two_mul_pow_eq_neg_one hr_pos (by rwa [h2r])
    obtain ⟨w, rfl⟩ := hm_odd
    have hneg_m : (-1 : (ZMod p)ˣ) ^ (2 * w + 1) = -1 := by
      rw [zpow_add, zpow_one, zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by ext; simp,
        one_zpow, one_mul]
    have hu_eq : (bu ^ (x : ℕ)) ^ k₀ = (-1 : (ZMod p)ˣ) ^ (x : ℕ) * ζ ^ (d * (x : ℕ)) := by
      dsimp [bu]
      rw [← pow_mul, ← pow_mul, ← zpow_natCast ζ,
        show ((2 * d * ((x : ℕ) * k₀) : ℕ) : ℤ) =
          ((d * (x : ℕ) : ℕ) : ℤ) * (2 * (k₀ : ℤ)) by push_cast; ring,
        show (2 * (k₀ : ℤ)) = 1 + (D : ℤ) * (2 * w + 1) by linarith,
        mul_add, mul_one, zpow_add, zpow_natCast,
        show ((d * (x : ℕ) : ℕ) : ℤ) * ((D : ℤ) * (2 * w + 1)) =
          (r : ℤ) * ((2 * w + 1) * (x : ℕ)) by
          have : (r : ℤ) = (d : ℤ) * (D : ℤ) := by exact_mod_cast hdD.symm
          rw [this]; push_cast; ring,
        zpow_mul, zpow_natCast ζ r, hzr, zpow_mul, hneg_m, zpow_natCast, mul_comm]
    rw [← Units.val_pow_eq_pow_val bu (x : ℕ), ← Units.val_pow_eq_pow_val (bu ^ (x : ℕ)) k₀,
      hu_eq, Units.val_mul, signCast_neg_one_pow_units, Units.val_pow_eq_pow_val ζ (d * (x : ℕ))]
  rw [hpow_k₀, show signCast (R := ZMod p) ((-1 : ℤˣ) ^ (x : ℕ)) * (ζ : ZMod p) ^ (d * (x : ℕ)) *
      (signCast (ε ⟨(y : ℕ), hy_r⟩) * (ζ : ZMod p) ^ (y : ℕ)) =
    (signCast ((-1 : ℤˣ) ^ (x : ℕ)) * signCast (ε ⟨(y : ℕ), hy_r⟩)) *
      ((ζ : ZMod p) ^ (d * (x : ℕ)) * (ζ : ZMod p) ^ (y : ℕ)) by ring,
    ← signCast_mul, ← pow_add] at hev_xy
  exact signCast_injective h2_ne (mul_right_cancel₀ (pow_ne_zero _ (Units.ne_zero ζ)) hev_xy)

/-- General converse orthogonality criterion for any odd divisor $M \mid D$ ($D = r / d$): if
$H_{r, k}^{(\zeta)}(\varepsilon) = 0$ for all odd $k$ with $M \nmid (k - \alpha)$, then
$M \mid \alpha$ and $\varepsilon$ is alternating periodic of order $r / M$ (a multiple of $d$). -/
theorem isAlternatingPeriodic_div_of_vanishing_outside_odd_class {p d M : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hM_dvd : M ∣ ((p - 1) / 2) / d)
    (hM_odd : Odd M) {ε : SignVec ((p - 1) / 2)} {α : ℤ}
    (hvan : ∀ k : ℤ, Odd k → ¬((M : ℤ) ∣ (k - α)) → signedHalfSum ζ k ε = 0) :
    ((M : ℤ) ∣ α) ∧ d ∣ ((p - 1) / 2) / M ∧ IsAlternatingPeriodic (((p - 1) / 2) / M) ε := by
  obtain ⟨hr_pos, -, -, -⟩ := odd_prime_half hp
  let r := (p - 1) / 2
  have hdD : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
  obtain ⟨q, hq⟩ := hM_dvd
  have hM_pos : 0 < M := hM_odd.pos
  have hr_eq : (d * q) * M = r := by rw [mul_assoc, mul_comm q M, ← hq, hdD]
  have hd'_eq : r / M = d * q := Nat.div_eq_of_eq_mul_left hM_pos hr_eq.symm
  have hd'_dvd : r / M ∣ r := ⟨M, by rw [hd'_eq, hr_eq]⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hr_eq; omega
  have hd'_pos : 0 < r / M := by rw [hd'_eq]; exact Nat.mul_pos hd_pos hq_pos
  have hr_div_d' : r / (r / M) = M :=
    Nat.div_eq_of_eq_mul_right hd'_pos (by rw [hd'_eq, ← hr_eq, mul_comm])
  have hodd_d' : Odd (((p - 1) / 2) / (r / M)) := by change Odd (r / (r / M)); rwa [hr_div_d']
  have hvan_d' : ∀ k : ℤ, Odd k → ¬(((((p - 1) / 2) / (r / M) : ℕ) : ℤ) ∣ (k - α)) →
      signedHalfSum ζ k ε = 0 := by
    intro k hk hnd
    refine hvan k hk ?_
    change ¬(((r / (r / M) : ℕ) : ℤ) ∣ (k - α)) at hnd
    rwa [hr_div_d'] at hnd
  have hmain := isAlternatingPeriodic_of_vanishing_outside_odd_class hp hζ hd'_dvd hd'_pos
    hodd_d' hvan_d'
  change (((r / (r / M) : ℕ) : ℤ) ∣ α) ∧ IsAlternatingPeriodic (r / M) ε at hmain
  rw [hr_div_d'] at hmain
  exact ⟨hmain.1, ⟨q, hd'_eq⟩, hmain.2⟩

/-- Necessary and sufficient orthogonality criterion at odd quotient $D = r / d$. -/
theorem orthogonality_criterion_iff {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (hd_dvd : d ∣ (p - 1) / 2) (hd_pos : 0 < d) (hodd : Odd (((p - 1) / 2) / d))
    (ε : SignVec ((p - 1) / 2)) :
    (∃ α : ℤ, ∀ k : ℤ, Odd k → ¬(((((p - 1) / 2) / d : ℕ) : ℤ) ∣ (k - α)) →
      signedHalfSum ζ k ε = 0) ↔ IsAlternatingPeriodic d ε := by
  obtain ⟨hr_pos, -, -, -⟩ := odd_prime_half hp
  refine ⟨fun ⟨α, hvan⟩ ↦
    (isAlternatingPeriodic_of_vanishing_outside_odd_class hp hζ hd_dvd hd_pos hodd hvan).2,
    fun hper ↦ ⟨0, fun k hk hndvd ↦ ?_⟩⟩
  rw [sub_zero] at hndvd
  rw [signedHalfSum_of_isAlternatingPeriodic hp hζ hper hodd (Nat.le_of_dvd hr_pos hd_dvd) hk,
    ite_eq_right_iff.mpr fun hdvd ↦ absurd hdvd hndvd]

local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The primitive $12$-th root $2 \in (\mathrm{ZMod}\ 13)^\times$. -/
def p13PrimRoot : (ZMod 13)ˣ := Units.mkOfMulEqOne (2 : ZMod 13) (7 : ZMod 13) (by decide)

theorem p13PrimRoot_def :
    p13PrimRoot = Units.mkOfMulEqOne (2 : ZMod 13) (7 : ZMod 13) (by decide) := by rfl

@[simp] theorem val_p13PrimRoot : (p13PrimRoot : ZMod 13) = 2 := by rfl

/-- The sign vector $(1, 1, -1, -1, 1, 1) \in E_6$ of alternating order $2$. -/
def p13EvenModulusSignVec : SignVec 6 := fun i ↦ (-1 : ℤˣ) ^ ((i : ℕ) / 2)

theorem p13EvenModulusSignVec_def (i : Fin 6) :
    p13EvenModulusSignVec i = (-1 : ℤˣ) ^ ((i : ℕ) / 2) := by rfl

/-- At $p = 13$ ($r = 6, d = 1, D = M = 6, \zeta = 2, \alpha = 3$), `p13EvenModulusSignVec` is
$1$-periodic up to sign and its signed half sums vanish outside the single odd residue class
$k \equiv 3 \pmod 6$ (with $H_{6, 3}^{(2)} = 1 \ne 0$), yet $D = 6$ is even and
`¬ IsAlternatingPeriodic 1 p13EvenModulusSignVec`. -/
theorem counterexample_orthogonality_criterion_even_modulus_p13 :
    IsPrimitiveRoot (p13PrimRoot : ZMod 13) (13 - 1) ∧
      (∃ δ : SignVec 6, IsPeriodicUpToSign 1 δ p13EvenModulusSignVec) ∧
      (∀ k : ℤ, Odd k → ¬((6 : ℤ) ∣ (k - 3)) →
        signedHalfSum p13PrimRoot k p13EvenModulusSignVec = 0) ∧
      signedHalfSum p13PrimRoot 3 p13EvenModulusSignVec ≠ 0 ∧
      ¬ Odd (((13 - 1) / 2) / 1) ∧
      ¬ IsAlternatingPeriodic 1 p13EvenModulusSignVec := by
  have hprim : IsPrimitiveRoot (p13PrimRoot : ZMod 13) 12 := by
    rw [val_p13PrimRoot]
    exact isPrimitiveRoot_of_pow_eq_one (2 : ZMod 13) 12 (by decide) (by decide)
      fun r hr1 hr2 ↦ by interval_cases r <;> decide
  have hper1 : IsPeriodicUpToSign 1 p13EvenModulusSignVec p13EvenModulusSignVec := by
    rw [isPeriodicUpToSign_def]
    refine ⟨one_dvd _, by decide, fun x y _ ↦ ?_⟩
    fin_cases y
    simp [p13EvenModulusSignVec_def]
  have hper2 : IsAlternatingPeriodic 2 p13EvenModulusSignVec := by
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨⟨3, rfl⟩, by decide, fun x y _ ↦ ?_⟩
    rw [p13EvenModulusSignVec_def, p13EvenModulusSignVec_def]; dsimp
    fin_cases x <;> fin_cases y <;> decide
  have hvan : ∀ k : ℤ, Odd k → ¬((6 : ℤ) ∣ (k - 3)) →
      signedHalfSum p13PrimRoot k p13EvenModulusSignVec = 0 := fun k hk hnd6 ↦ by
    have hnd3 : ¬((3 : ℤ) ∣ k) := by
      rintro ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := hk
      have ht_odd : Odd t := by
        rcases Int.even_or_odd t with ⟨u, rfl⟩ | ho
        · omega
        · exact ho
      obtain ⟨u, rfl⟩ := ht_odd
      exact hnd6 ⟨u, by ring⟩
    have h := signedHalfSum_of_isAlternatingPeriodic (p := 13) (d := 2) (by decide) hprim hper2
      (by decide) (by decide) hk
    simpa [show ((13 - 1) / 2 / 2 : ℕ) = 3 by decide, hnd3] using h
  have hH : ∀ c : ℕ, signedHalfSum p13PrimRoot c p13EvenModulusSignVec =
      ∑ n ∈ Finset.range 6, (-1 : ZMod 13) ^ (n / 2) * (2 : ZMod 13) ^ (n * c) := fun c ↦ by
    rw [signedHalfSum_def, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [p13EvenModulusSignVec_def, signCast_neg_one_pow, ← Nat.cast_mul, zpow_natCast,
      Units.val_pow_eq_pow_val, val_p13PrimRoot]
  have hH3 : signedHalfSum p13PrimRoot 3 p13EvenModulusSignVec = 1 := (hH 3).trans (by decide)
  have hnot1 : ¬ IsAlternatingPeriodic 1 p13EvenModulusSignVec := fun h1 ↦ by
    obtain ⟨-, -, hblk⟩ := (isPeriodicUpToSign_def 1 _ _).mp ((isAlternatingPeriodic_def 1 _).mp h1)
    have hb := hblk ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    rw [p13EvenModulusSignVec_def, p13EvenModulusSignVec_def] at hb; dsimp at hb
    exact absurd hb (by decide)
  exact ⟨hprim, ⟨p13EvenModulusSignVec, hper1⟩, hvan, by rw [hH3]; decide, by decide, hnot1⟩

/-- Unscaled reduction predicate: $d$ is the least positive divisor of $r$ such that
$H_{r, k}^{(\zeta)}(\varepsilon) = \beta H_{d, k}^{(\eta)}(\varepsilon')$ on a single odd residue
class modulo $r / d$ and $0$ outside it. -/
def ReducesToSignedHalfSumLiteral {p r : ℕ} (ζ : (ZMod p)ˣ) (d : ℕ) (ε : SignVec r) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧
    ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
      ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
        if ((r / m : ℕ) : ℤ) ∣ (k - α) then (β : ZMod p) * signedHalfSum η k ε' else 0} d

theorem reducesToSignedHalfSumLiteral_def {p r : ℕ} (ζ : (ZMod p)ˣ) (d : ℕ) (ε : SignVec r) :
    ReducesToSignedHalfSumLiteral ζ d ε ↔
      IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧
        ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
          ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
            if ((r / m : ℕ) : ℤ) ∣ (k - α) then (β : ZMod p) * signedHalfSum η k ε' else 0} d :=
  by rfl

@[simp, grind =]
theorem reducesToSignedHalfSumLiteral_iff {p r : ℕ} {ζ : (ZMod p)ˣ} {d : ℕ} {ε : SignVec r} :
    ReducesToSignedHalfSumLiteral ζ d ε ↔
      IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧
        ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
          ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
            if ((r / m : ℕ) : ℤ) ∣ (k - α) then (β : ZMod p) * signedHalfSum η k ε' else 0} d :=
  by rfl

/-- Scaled reduction predicate: $d$ is the least positive divisor of $r$ with $r / d$ odd such that
$H_{r, k}^{(\zeta)}(\varepsilon) = \beta H_{d, k / (r / d)}^{(\eta)}(\varepsilon')$ on a single odd
residue class modulo $r / d$ and $0$ outside it. -/
def ReducesToScaledSignedHalfSum {p r : ℕ} (ζ : (ZMod p)ˣ) (d : ℕ) (ε : SignVec r) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧ Odd (r / m) ∧
    ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
      ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
        if ((r / m : ℕ) : ℤ) ∣ (k - α) then
          (β : ZMod p) * signedHalfSum η (k / ((r / m : ℕ) : ℤ)) ε'
        else 0} d

theorem reducesToScaledSignedHalfSum_def {p r : ℕ} (ζ : (ZMod p)ˣ) (d : ℕ) (ε : SignVec r) :
    ReducesToScaledSignedHalfSum ζ d ε ↔
      IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧ Odd (r / m) ∧
        ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
          ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
            if ((r / m : ℕ) : ℤ) ∣ (k - α) then
              (β : ZMod p) * signedHalfSum η (k / ((r / m : ℕ) : ℤ)) ε'
            else 0} d := by rfl

@[simp, grind =]
theorem reducesToScaledSignedHalfSum_iff {p r : ℕ} {ζ : (ZMod p)ˣ} {d : ℕ} {ε : SignVec r} :
    ReducesToScaledSignedHalfSum ζ d ε ↔
      IsLeast {m : ℕ | 0 < m ∧ m ∣ r ∧ Odd (r / m) ∧
        ∃ (α : ℤ) (β η : (ZMod p)ˣ) (ε' : SignVec m), IsPrimitiveRoot (η : ZMod p) (2 * m) ∧
          ∀ k : ℤ, Odd k → signedHalfSum ζ k ε =
            if ((r / m : ℕ) : ℤ) ∣ (k - α) then
              (β : ZMod p) * signedHalfSum η (k / ((r / m : ℕ) : ℤ)) ε'
            else 0} d := by rfl

/-- For every odd prime $p$ and every $\varepsilon \in E_{(p - 1)/2}$,
$H_{r, k}^{(\zeta)}(\varepsilon)$ reduces in the scaled sense to an $(a(\varepsilon), k / D)$-signed
half sum. -/
theorem reducesToScaledSignedHalfSum_alternatingOrder {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (p - 1))
    (ε : SignVec ((p - 1) / 2)) :
    ReducesToScaledSignedHalfSum ζ (alternatingOrder ε) ε := by
  obtain ⟨hr_pos, h2r, -, -⟩ := odd_prime_half hp
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  let r := (p - 1) / 2; let d := alternatingOrder ε; let D := r / d
  have hd_pos := alternatingOrder_pos hr_pos ε
  have hd_dvd := alternatingOrder_dvd hr_pos ε
  have hd_odd := odd_div_alternatingOrder hr_pos ε
  have hd_per := alternatingOrder_isAlternatingPeriodic hr_pos ε
  have hd_le := Nat.le_of_dvd hr_pos hd_dvd
  have hdD : d * D = r := Nat.mul_div_cancel' hd_dvd
  have hD_ne : (D : ZMod p) ≠ 0 := fun h0 ↦ by
    have hp_le_D : p ≤ D := Nat.le_of_dvd hd_odd.pos ((ZMod.natCast_eq_zero_iff D p).mp h0)
    have hD_le_r : D ≤ (p - 1) / 2 := Nat.div_le_self ((p - 1) / 2) d
    omega
  let β : (ZMod p)ˣ := (IsUnit.mk0 (D : ZMod p) hD_ne).unit
  have hη_prim : IsPrimitiveRoot ((ζ ^ D : (ZMod p)ˣ) : ZMod p) (2 * d) := by
    rw [Units.val_pow_eq_pow_val]
    exact hζ.pow (by omega) (by rw [← h2r, show (p - 1) / 2 = d * D from hdD.symm]; ring)
  rw [reducesToScaledSignedHalfSum_def]
  refine ⟨⟨hd_pos, hd_dvd, hd_odd, 0, β, ζ ^ D,
    fun y : Fin d ↦ ε ⟨(y : ℕ), lt_of_lt_of_le y.isLt hd_le⟩, hη_prim, fun k hk ↦ ?_⟩, ?_⟩
  · rw [sub_zero, signedHalfSum_of_isAlternatingPeriodic hp hζ hd_per hd_odd hd_le hk]
    split_ifs with hdvd
    · rw [(IsUnit.mk0 (D : ZMod p) hD_ne).unit_spec,
        prefixSignedSum_eq_signedHalfSum_of_dvd ζ ε hd_le hdvd]
    · rfl
  · rintro m ⟨hm_pos, hm_dvd, hm_odd, α, β', η', ε', -, hform⟩
    exact alternatingOrder_le_of_isAlternatingPeriodic hr_pos hm_odd
      (isAlternatingPeriodic_of_vanishing_outside_odd_class hp hζ hm_dvd hm_pos hm_odd
        fun k hk hndvd ↦ by
          rw [hform k hk, ite_eq_right_iff.mpr fun hdvd ↦ absurd hdvd hndvd]).2

local instance instFactPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The primitive $18$-th root $2 \in (\mathrm{ZMod}\ 19)^\times$. -/
def p19PrimRoot : (ZMod 19)ˣ := Units.mkOfMulEqOne (2 : ZMod 19) (10 : ZMod 19) (by decide)

theorem p19PrimRoot_def :
    p19PrimRoot = Units.mkOfMulEqOne (2 : ZMod 19) (10 : ZMod 19) (by decide) := by rfl

@[simp] theorem val_p19PrimRoot : (p19PrimRoot : ZMod 19) = 2 := by rfl

/-- The sign vector $(-1, -1, -1, 1, 1, 1, -1, -1, -1) \in E_9$ of alternating order $3$. -/
def p19CounterexampleSignVec : SignVec 9 := fun i ↦ (-1 : ℤˣ) ^ ((i : ℕ) / 3) * (-1 : ℤˣ)

theorem p19CounterexampleSignVec_def (i : Fin 9) :
    p19CounterexampleSignVec i = (-1 : ℤˣ) ^ ((i : ℕ) / 3) * (-1 : ℤˣ) := by rfl

/-- At $p = 19$ ($r = 9, d = 1, D = 9, M = 3, \zeta = 2, \alpha = 0$), `p19CounterexampleSignVec`
is $1$-periodic up to sign and vanishes outside $k \equiv 0 \pmod 3$ for odd $k$ (with
$H_{9, 3}^{(2)} = 9 \ne 0$), yet $M = 3 < 9 = D$ and
`¬ IsAlternatingPeriodic 1 p19CounterexampleSignVec` (since `a(ε) = 3 = r / M`). -/
theorem counterexample_orthogonality_criterion_proper_divisor_p19 :
    IsPrimitiveRoot (p19PrimRoot : ZMod 19) (19 - 1) ∧
      Odd (((19 - 1) / 2) / 1) ∧
      3 ∣ (((19 - 1) / 2) / 1) ∧ Odd 3 ∧
      (∃ δ : SignVec 9, IsPeriodicUpToSign 1 δ p19CounterexampleSignVec) ∧
      (∀ k : ℤ, Odd k → ¬((3 : ℤ) ∣ (k - 0)) →
        signedHalfSum p19PrimRoot k p19CounterexampleSignVec = 0) ∧
      signedHalfSum p19PrimRoot 3 p19CounterexampleSignVec ≠ 0 ∧
      3 ≠ ((19 - 1) / 2) / 1 ∧
      ¬ IsAlternatingPeriodic 1 p19CounterexampleSignVec := by
  have hprim : IsPrimitiveRoot (p19PrimRoot : ZMod 19) 18 := by
    rw [val_p19PrimRoot]
    exact isPrimitiveRoot_of_pow_eq_one (2 : ZMod 19) 18 (by decide) (by decide)
      fun r hr1 hr2 ↦ by interval_cases r <;> decide
  have hper1 : IsPeriodicUpToSign 1 (-p19CounterexampleSignVec) p19CounterexampleSignVec := by
    rw [isPeriodicUpToSign_def]
    refine ⟨one_dvd _, by decide, fun x y _ ↦ ?_⟩
    fin_cases y
    rw [Pi.neg_apply, p19CounterexampleSignVec_def, p19CounterexampleSignVec_def]; dsimp
    fin_cases x <;> decide
  have hper3 : IsAlternatingPeriodic 3 p19CounterexampleSignVec := by
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨⟨3, rfl⟩, by decide, fun x y _ ↦ ?_⟩
    rw [p19CounterexampleSignVec_def, p19CounterexampleSignVec_def]; dsimp
    fin_cases x <;> fin_cases y <;> decide
  have hvan : ∀ k : ℤ, Odd k → ¬((3 : ℤ) ∣ (k - 0)) →
      signedHalfSum p19PrimRoot k p19CounterexampleSignVec = 0 := fun k hk hnd3 ↦ by
    rw [sub_zero] at hnd3
    have h := signedHalfSum_of_isAlternatingPeriodic (p := 19) (d := 3) (by decide) hprim hper3
      (by decide) (by decide) hk
    simpa [show ((19 - 1) / 2 / 3 : ℕ) = 3 by decide, hnd3] using h
  have hH : ∀ c : ℕ, signedHalfSum p19PrimRoot c p19CounterexampleSignVec =
      ∑ n ∈ Finset.range 9,
        ((-1 : ZMod 19) ^ (n / 3) * (-1 : ZMod 19)) * (2 : ZMod 19) ^ (n * c) := fun c ↦ by
    rw [signedHalfSum_def, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [p19CounterexampleSignVec_def, signCast_mul, signCast_neg_one_pow, signCast_neg_one,
      ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, val_p19PrimRoot]
  have hH3 : signedHalfSum p19PrimRoot 3 p19CounterexampleSignVec = 9 := (hH 3).trans (by decide)
  have hnot1 : ¬ IsAlternatingPeriodic 1 p19CounterexampleSignVec := fun h1 ↦ by
    obtain ⟨-, -, hblk⟩ := (isPeriodicUpToSign_def 1 _ _).mp ((isAlternatingPeriodic_def 1 _).mp h1)
    have hb := hblk ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    rw [p19CounterexampleSignVec_def, p19CounterexampleSignVec_def] at hb; dsimp at hb
    exact absurd hb (by decide)
  exact ⟨hprim, by decide, by decide, by decide, ⟨-p19CounterexampleSignVec, hper1⟩, hvan,
    by rw [hH3]; decide, by decide, hnot1⟩

/-- At $p = 19$ ($r = 9, \zeta = 2$), `p19CounterexampleSignVec` has alternating order $3$ yet
fails the unscaled reduction predicate `ReducesToSignedHalfSumLiteral`. -/
theorem counterexample_reducesToSignedHalfSumLiteral_p19 :
    Nat.Prime 19 ∧ 19 ≠ 2 ∧ IsPrimitiveRoot (p19PrimRoot : ZMod 19) (19 - 1) ∧
      alternatingOrder p19CounterexampleSignVec = 3 ∧
      ¬ReducesToSignedHalfSumLiteral p19PrimRoot
        (alternatingOrder p19CounterexampleSignVec) p19CounterexampleSignVec := by
  have hprim : IsPrimitiveRoot (p19PrimRoot : ZMod 19) 18 := by
    rw [val_p19PrimRoot]
    exact isPrimitiveRoot_of_pow_eq_one (2 : ZMod 19) 18 (by decide) (by decide)
      fun r hr1 hr2 ↦ by interval_cases r <;> decide
  have hper3 : IsAlternatingPeriodic 3 p19CounterexampleSignVec := by
    rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
    refine ⟨⟨3, rfl⟩, by decide, fun x y _ ↦ ?_⟩
    rw [p19CounterexampleSignVec_def, p19CounterexampleSignVec_def]; dsimp
    fin_cases x <;> fin_cases y <;> decide
  have hord3 : alternatingOrder p19CounterexampleSignVec = 3 := by
    have hle := alternatingOrder_le_of_isAlternatingPeriodic (by decide) (by decide) hper3
    have hdvd := alternatingOrder_dvd (by decide) p19CounterexampleSignVec
    have hpos := alternatingOrder_pos (by decide) p19CounterexampleSignVec
    have hne1 : alternatingOrder p19CounterexampleSignVec ≠ 1 := fun h1 ↦ by
      have hp1 := alternatingOrder_isAlternatingPeriodic (by decide) p19CounterexampleSignVec
      rw [h1, isAlternatingPeriodic_def, isPeriodicUpToSign_def] at hp1
      have h01 := hp1.2.2 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      rw [p19CounterexampleSignVec_def, p19CounterexampleSignVec_def] at h01; dsimp at h01
      exact absurd h01 (by decide)
    interval_cases alternatingOrder p19CounterexampleSignVec <;> simp_all
  refine ⟨by decide, by decide, hprim, hord3, ?_⟩
  rw [hord3, reducesToSignedHalfSumLiteral_def]; rintro ⟨⟨-, -, α, β, η, ε', hη, hform⟩, -⟩
  have hH : ∀ c : ℕ, signedHalfSum p19PrimRoot c p19CounterexampleSignVec =
      ∑ n ∈ Finset.range 9,
        ((-1 : ZMod 19) ^ (n / 3) * (-1 : ZMod 19)) * (2 : ZMod 19) ^ (n * c) := fun c ↦ by
    rw [signedHalfSum_def, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [p19CounterexampleSignVec_def, signCast_mul, signCast_neg_one_pow, signCast_neg_one,
      ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, val_p19PrimRoot]
  have hH3 : signedHalfSum p19PrimRoot 3 p19CounterexampleSignVec = 9 := (hH 3).trans (by decide)
  have hH9 : signedHalfSum p19PrimRoot 9 p19CounterexampleSignVec = 16 := (hH 9).trans (by decide)
  have hf3 := hform 3 ⟨1, by ring⟩; have hf9 := hform 9 ⟨4, by ring⟩
  rw [hH3] at hf3; rw [hH9] at hf9
  have hd3 : ((9 / 3 : ℕ) : ℤ) ∣ (3 - α) := by
    by_contra hnd; rw [ite_eq_right_iff.mpr fun hd ↦ absurd hd hnd] at hf3
    exact (by decide : (9 : ZMod 19) ≠ 0) hf3
  have hd9 : ((9 / 3 : ℕ) : ℤ) ∣ (9 - α) := by
    by_contra hnd; rw [ite_eq_right_iff.mpr fun hd ↦ absurd hd hnd] at hf9
    exact (by decide : (16 : ZMod 19) ≠ 0) hf9
  rw [ite_eq_left_iff.mpr fun hnd ↦ absurd hd3 hnd] at hf3
  rw [ite_eq_left_iff.mpr fun hnd ↦ absurd hd9 hnd] at hf9
  have hη6 : η ^ (6 : ℤ) = 1 := by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hη.pow_eq_one)
  have hsame : signedHalfSum η 3 ε' = signedHalfSum η 9 ε' := by
    rw [signedHalfSum_def, signedHalfSum_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 2
    rw [show ((n : ℕ) * 9 : ℤ) = ((n : ℕ) * 3 : ℤ) + 6 * (n : ℕ) by ring,
      zpow_add, zpow_mul η 6 (n : ℕ), hη6, one_zpow, mul_one]
  rw [← hsame, ← hf3] at hf9; exact (by decide : (16 : ZMod 19) ≠ 9) hf9

end Papers.arxiv_2511_22881
