module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Eigenvalue
   equations for sieved polynomials or proving Askey right again", arXiv:2507.03862,
   https://arxiv.org/abs/2507.03862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2507_03862.UnsievedDunkl

/-!
# Dunkl Eigenvalue Equation for Sieved Jacobi CMV Polynomials

Formalizes Section 5 (Eq. (5.1) through Theorem `\label{thm_5.4}`, Eqs. (5.13)–(5.27), and the
ultraspherical specialization Eqs. (5.38)–(5.39)) of `arXiv:2507.03862`:
* **Reflections and roots of unity**: `reflOp` (Eq. (5.1)) and `primRoot` (Eq. (5.2)).
* **Root-of-unity sum lemma (Lemma 5.3)**: `primRoot_partial_fraction_sum` (`\label{sumgen}`,
  Eq. (5.12)), `primRoot_sum_one` (`\label{sum1}`, Eq. (5.8)), and `primRoot_sum_two`
  (`\label{sum2}`, Eq. (5.9)).
* **CMV Dunkl eigenvalue theorem**: Dunkl operator `sievedDunklOpL`,
  coefficients `sievedDunklCoeffA` and `sievedDunklCoeffB`, eigenvalues `sievedCmvEigenvalue`,
  `sievedDunklOpL_sievedJacobiPsiFun`, `sievedDunklCoeffA_ultraspherical`, and
  `sievedDunklCoeffB_ultraspherical`.

The self-adjointness theorem on the unit circle is formalized in
`Papers.arxiv_2507_03862.CmvSelfAdjoint`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset Real
open scoped LaurentPolynomial

/-! ### Reflection Operators $R_k$ and Primitive Root of Unity $q$ -/

/-- The circle reflection operator $R_j f(z) = f(q^j / z)$ (`\label{R_i_def}`, Eq. (5.1)). -/
def reflOp (q : ℂ) (j : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f (q ^ j / z)

theorem reflOp_def (q : ℂ) (j : ℕ) (f : ℂ → ℂ) (z : ℂ) : reflOp q j f z = f (q ^ j / z) := rfl

@[simp, grind =]
theorem reflOp_apply (q : ℂ) (j : ℕ) (f : ℂ → ℂ) (z : ℂ) : reflOp q j f z = f (q ^ j / z) := rfl

theorem reflOp_zero (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : reflOp q 0 f z = reflInv f z := by
  simp [reflOp, one_div]

/-- The canonical primitive $N$-th root of unity $q = \exp(2\pi i / N)$ (`\label{q_def}`,
Eq. (5.2)). -/
def primRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem primRoot_def (N : ℕ) :
    primRoot N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := rfl

theorem isPrimitiveRoot_primRoot {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (primRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-! ### Lemma 5.3: Partial Fraction Sums over Roots of Unity -/

private lemma geom_sum₂_rev (a z : ℂ) (N : ℕ) :
    (∑ m ∈ range N, a ^ (N - 1 - m) * z ^ m) * (a - z) = a ^ N - z ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : ∑ m ∈ range N, a ^ (N - m) * z ^ m =
        a * ∑ m ∈ range N, a ^ (N - 1 - m) * z ^ m := by
      rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
      have hm' : m < N := mem_range.mp hm
      rw [show N - m = (N - 1 - m) + 1 by omega, pow_succ']; ring
    rw [hsum]; linear_combination a * ih

private lemma sum_pow_eq_of_isPrimitiveRoot {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    {h m : ℕ} (hh : h < N) (hm : m < N) :
     ∑ l ∈ range N, (q ^ (N + h - m)) ^ l = if m = h then (N : ℂ) else 0 := by
  split_ifs with hmh
  · subst hmh; rw [Nat.add_sub_cancel, hq.pow_eq_one]; simp
  · set ζ := q ^ (N + h - m)
    have hζN : ζ ^ N = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
    have hζ1 : ζ - 1 ≠ 0 := by
      intro hsub; rcases hq.dvd_of_pow_eq_one (N + h - m) (sub_eq_zero.mp hsub) with ⟨k, hk⟩
      rcases k with _ | _ | k <;> simp [Nat.mul_succ] at hk <;> omega
    have hgeom : (∑ l ∈ range N, ζ ^ l) * (ζ - 1) = 0 := by
      have hg := geom_sum₂_rev 1 ζ N; simp only [one_pow, one_mul] at hg
      have hneg : (∑ l ∈ range N, ζ ^ l) * (ζ - 1) = -((∑ l ∈ range N, ζ ^ l) * (1 - ζ)) := by ring
      rw [hneg, hg, hζN, sub_self, neg_zero]
    exact (mul_eq_zero.mp hgeom).resolve_right hζ1

/-- General root-of-unity sum (`\label{sumgen}`, Eq. (5.12) in the proof of Lemma 5.3): for
$0 \le h < N$ and $1 - z^N \ne 0$,
$\sum_{l=0}^{N-1} \frac{q^{l(h+1)}}{q^l - z} = N \frac{z^h}{1 - z^N}$. -/
theorem primRoot_partial_fraction_sum {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    {h : ℕ} (hh : h < N) {z : ℂ} (hzN : 1 - z ^ N ≠ 0) :
    ∑ l ∈ range N, q ^ (l * (h + 1)) / (q ^ l - z) = (N : ℂ) * z ^ h / (1 - z ^ N) := by
  have hqlN (l : ℕ) : (q ^ l) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hqlz (l : ℕ) : q ^ l - z ≠ 0 := by
    intro hsub; apply hzN; rw [← sub_eq_zero.mp hsub, hqlN, sub_self]
  apply mul_right_cancel₀ hzN; rw [div_mul_cancel₀ _ hzN, sum_mul]
  have hterm (l : ℕ) : q ^ (l * (h + 1)) / (q ^ l - z) * (1 - z ^ N) =
      ∑ m ∈ range N, z ^ m * (q ^ (N + h - m)) ^ l := by
    have hg := geom_sum₂_rev (q ^ l) z N; rw [hqlN l] at hg
    rw [← hg, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (hqlz l), mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' : m < N := mem_range.mp hm
    have hexp : l * (h + 1) + l * (N - 1 - m) = (N + h - m) * l := by
      have h1 : (h + 1) + (N - 1 - m) = N + h - m := by omega
      calc l * (h + 1) + l * (N - 1 - m) = l * ((h + 1) + (N - 1 - m)) := by ring
        _ = (N + h - m) * l := by rw [h1, mul_comm]
    rw [← mul_assoc, ← pow_mul, ← pow_add, hexp, pow_mul, mul_comm]
  simp_rw [hterm]; rw [sum_comm]
  have hinner : ∀ m ∈ range N,
      (∑ l ∈ range N, z ^ m * (q ^ (N + h - m)) ^ l) = if m = h then z ^ h * (N : ℂ) else 0 := by
    intro m hm; rw [← mul_sum, sum_pow_eq_of_isPrimitiveRoot hq hh (mem_range.mp hm)]
    split_ifs with hmh
    · subst hmh; rfl
    · ring
  rw [sum_congr rfl hinner, sum_ite_eq' (range N) h,
    ite_eq_left_iff.mpr fun hmem ↦ (hmem (mem_range.mpr hh)).elim, mul_comm]

/-- First specialized root-of-unity sum of **Lemma 5.3** (`\label{sum1}`, Eq. (5.8)) for even shift
$j = 2m$ ($0 \le m < N$):
$z^2 \sum_{l=0}^{N-1} \frac{q^{-l m}}{q^l - z^2} = N \frac{z^{2N - 2m}}{1 - z^{2N}}$. -/
theorem primRoot_sum_one {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    {m : ℕ} (hm : m < N) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    z ^ 2 * ∑ l ∈ range N, (q ^ l) ^ (-(m : ℤ)) / (q ^ l - z ^ 2) =
      (N : ℂ) * z ^ (2 * N - 2 * m) / (1 - z ^ (2 * N)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hh : N - 1 - m < N := by omega
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hterm (l : ℕ) : (q ^ l) ^ (-(m : ℤ)) = q ^ (l * (N - 1 - m + 1)) := by
    rw [show N - 1 - m + 1 = N - m by omega, zpow_neg, zpow_natCast, ← pow_mul]
    apply mul_right_cancel₀ (pow_ne_zero (l * m) hq0)
    rw [inv_mul_cancel₀ (pow_ne_zero (l * m) hq0), ← pow_add,
      show l * (N - m) + l * m = N * l by
        have hnm : N - m + m = N := Nat.sub_add_cancel (le_of_lt hm)
        calc l * (N - m) + l * m = l * (N - m + m) := by ring
          _ = N * l := by rw [hnm, mul_comm],
      pow_mul, hq.pow_eq_one, one_pow]
  simp_rw [hterm]
  rw [primRoot_partial_fraction_sum hq hh hz2N', mul_div_assoc',
    show z ^ 2 * ((N : ℂ) * (z ^ 2) ^ (N - 1 - m)) =
      (N : ℂ) * (z ^ 2 * (z ^ 2) ^ (N - 1 - m)) by ring,
    ← pow_succ', ← pow_mul, ← pow_mul, show 2 * (N - 1 - m + 1) = 2 * N - 2 * m by omega]

private lemma primRoot_half_pow_eq_neg_one {M : ℕ} (hM : 0 < M) {q : ℂ}
    (hq : IsPrimitiveRoot q (2 * M)) : q ^ M = -1 := by
  have hsq : (q ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hq.pow_eq_one]
  have hne1 : q ^ M ≠ 1 := by
    intro h1; rcases hq.dvd_of_pow_eq_one M h1 with ⟨k, hk⟩
    rcases k with _ | k <;> simp [Nat.mul_succ] at hk <;> omega
  have hfac : (q ^ M - 1) * (q ^ M + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact (hne1 (sub_eq_zero.mp h)).elim
  · linear_combination h

/-- Second specialized root-of-unity sum of **Lemma 5.3** (`\label{sum2}`, Eq. (5.9)) for even
$N = 2M$ and even shift $j = 2m$ ($0 \le m < M$):
$z^2 \sum_{l=0}^{N-1} \frac{(-1)^l q^{-l m}}{q^l - z^2} = N \frac{z^{N - 2m}}{1 - z^{2N}}$. -/
theorem primRoot_sum_two {M : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q (2 * M))
    {m : ℕ} (hm : m < M) {z : ℂ} (hz2N : 1 - z ^ (2 * (2 * M)) ≠ 0) :
    z ^ 2 * ∑ l ∈ range (2 * M), (-1 : ℂ) ^ l * (q ^ l) ^ (-(m : ℤ)) / (q ^ l - z ^ 2) =
      ((2 * M : ℕ) : ℂ) * z ^ (2 * M - 2 * m) / (1 - z ^ (2 * (2 * M))) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hqM : q ^ M = -1 := primRoot_half_pow_eq_neg_one (by omega) hq
  have hh : M - 1 - m < 2 * M := by omega
  have hz2N' : 1 - (z ^ 2) ^ (2 * M) ≠ 0 := by rwa [← pow_mul]
  have hterm (l : ℕ) : (-1 : ℂ) ^ l * (q ^ l) ^ (-(m : ℤ)) = q ^ (l * (M - 1 - m + 1)) := by
    rw [show M - 1 - m + 1 = M - m by omega, ← hqM, ← pow_mul, zpow_neg, zpow_natCast, ← pow_mul]
    apply mul_right_cancel₀ (pow_ne_zero (l * m) hq0)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (l * m) hq0), mul_one, ← pow_add,
      show l * (M - m) + l * m = M * l by
        have hmm : M - m + m = M := Nat.sub_add_cancel (le_of_lt hm)
        calc l * (M - m) + l * m = l * (M - m + m) := by ring
          _ = M * l := by rw [hmm, mul_comm]]
  simp_rw [hterm]
  rw [primRoot_partial_fraction_sum hq hh hz2N', mul_div_assoc',
    show z ^ 2 * (((2 * M : ℕ) : ℂ) * (z ^ 2) ^ (M - 1 - m)) =
      ((2 * M : ℕ) : ℂ) * (z ^ 2 * (z ^ 2) ^ (M - 1 - m)) by ring,
    ← pow_succ', ← pow_mul, ← pow_mul, show 2 * (M - 1 - m + 1) = 2 * M - 2 * m by omega]

/-! ### Theorem 5.4: Dunkl Eigenvalue Equation for Sieved Jacobi CMV Polynomials -/

/-- The parity sign factor $\sigma_k = \alpha + \beta + 1 + (-1)^k (\alpha - \beta)$ in $A_k(z; N)$
for even $N$ (`\label{A_ev}`, Eq. (5.15)). -/
def sievedDunklSigma (α β : ℂ) (k : ℕ) : ℂ := α + β + 1 + (-1 : ℂ) ^ k * (α - β)

theorem sievedDunklSigma_def (α β : ℂ) (k : ℕ) :
    sievedDunklSigma α β k = α + β + 1 + (-1 : ℂ) ^ k * (α - β) := rfl

/-- The half-power root factor $\rho_k = q^{k/2}$ for even $k$ and $q^{(k-N)/2}$ for odd $k$ in
$A_k(z; N)$ for odd $N$ (`\label{A_odd}`, Eq. (5.16)). -/
def sievedDunklRho (q : ℂ) (N k : ℕ) : ℂ :=
  if Even k then q ^ (k / 2) else q ^ (((k : ℤ) - (N : ℤ)) / 2)

/-- Rational coefficients $A_k(z; N)$ of the sieved Dunkl operator $L(N)$ (`\label{A_ev}`, Eqs.
(5.15)–(5.16)). -/
def sievedDunklCoeffA (α β q : ℂ) (N k : ℕ) (z : ℂ) : ℂ :=
  if Even N then sievedDunklSigma α β k * z ^ 2 / (q ^ k - z ^ 2)
  else ((α + β + 1) * z ^ 2 + sievedDunklRho q N k * (α - β) * z) / (q ^ k - z ^ 2)

theorem sievedDunklCoeffA_def (α β q : ℂ) (N k : ℕ) (z : ℂ) :
    sievedDunklCoeffA α β q N k z =
      if Even N then sievedDunklSigma α β k * z ^ 2 / (q ^ k - z ^ 2)
      else ((α + β + 1) * z ^ 2 + sievedDunklRho q N k * (α - β) * z) / (q ^ k - z ^ 2) := rfl

/-- The Dunkl differential-reflection operator
$L(N) = z \partial_z + \sum_{k=0}^{N-1} A_k(z; N)(R_k - \mathcal{I})$ diagonalizing the sieved
Jacobi CMV Laurent polynomials $\psi_n(z; N)$ (`\label{L(N)}`, Eq. (5.14)). -/
def sievedDunklOpL (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv f z + ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (reflOp q k f z - f z)

theorem sievedDunklOpL_def (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sievedDunklOpL α β q N f z =
      z * deriv f z + ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (reflOp q k f z - f z) := rfl

/-- Eigenvalues $\lambda_n(N) = -n/2$ for even $n$ and $(n+1)/2 + (\alpha+\beta+1)N$ for odd $n$
of the sieved Jacobi CMV Laurent polynomials $\psi_n(z; N)$ (`\label{lambda(N)}`, Eq. (5.17)). -/
def sievedCmvEigenvalue (α β : ℂ) (N n : ℕ) : ℂ :=
  if Even n then -(n : ℂ) / 2 else ((n : ℂ) + 1) / 2 + (α + β + 1) * (N : ℂ)

theorem sievedCmvEigenvalue_def (α β : ℂ) (N n : ℕ) :
    sievedCmvEigenvalue α β N n =
      if Even n then -(n : ℂ) / 2 else ((n : ℂ) + 1) / 2 + (α + β + 1) * (N : ℂ) := rfl

@[simp, grind =]
theorem sievedCmvEigenvalue_one (α β : ℂ) (n : ℕ) :
    sievedCmvEigenvalue α β 1 n = unsievedCmvEigenvalue α β n := by
  rw [sievedCmvEigenvalue_def, unsievedCmvEigenvalue_def]; split_ifs <;> push_cast <;> ring

theorem sievedCmvEigenvalue_two_mul (α β : ℂ) (N m : ℕ) :
    sievedCmvEigenvalue α β N (2 * m) = -(m : ℂ) := by
  rw [sievedCmvEigenvalue, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]; push_cast; ring

theorem sievedCmvEigenvalue_two_mul_add_one (α β : ℂ) (N m : ℕ) :
    sievedCmvEigenvalue α β N (2 * m + 1) = (m : ℂ) + 1 + (α + β + 1) * (N : ℂ) := by
  have hnot : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  rw [sievedCmvEigenvalue, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; push_cast; ring

/-- The summed potential $B(z) = N \frac{(\alpha+\beta+1)z^{2N} + (\alpha-\beta)z^N}{z^{2N} - 1}$
in the expanded presentation of $L(N)$ (`\label{B_expl}`, Eq. (5.27)). -/
def sievedDunklCoeffB (α β : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ) * (((α + β + 1) * z ^ (2 * N) + (α - β) * z ^ N) / (z ^ (2 * N) - 1))

theorem sievedDunklCoeffB_def (α β : ℂ) (N : ℕ) (z : ℂ) :
    sievedDunklCoeffB α β N z =
      (N : ℂ) * (((α + β + 1) * z ^ (2 * N) + (α - β) * z ^ N) / (z ^ (2 * N) - 1)) := rfl

theorem sievedDunklRho_eq_pow {M : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q (2 * M + 1)) (k : ℕ) :
    sievedDunklRho q (2 * M + 1) k = q ^ (k * (M + 1)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  dsimp only [sievedDunklRho]
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul r)).elim,
      Nat.mul_div_cancel_left r (by decide : 0 < 2),
      show 2 * r * (M + 1) = (2 * M + 1) * r + r by ring,
      pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  · have hno : ¬Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim,
      show (((2 * r + 1 : ℕ) : ℤ) - ((2 * M + 1 : ℕ) : ℤ)) / 2 = (r : ℤ) - (M : ℤ) by omega,
      zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    apply mul_right_cancel₀ (pow_ne_zero M hq0)
    rw [div_mul_cancel₀ _ (pow_ne_zero M hq0), ← pow_add,
      show (2 * r + 1) * (M + 1) + M = (2 * M + 1) * (r + 1) + r by ring,
      pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]

/-- Unified weighted sum of $A_l(z; N) q^{-l m}$ for $2m < N$ across both even and odd $N$
(combining Eqs. (5.8), (5.9), and (5.12) in the proof of Theorem 5.4). -/
theorem sum_sievedDunklCoeffA_form_plus (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {m : ℕ} (hm : 2 * m < N) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    ∑ l ∈ range N, sievedDunklCoeffA α β q N l z * (q ^ l) ^ (-(m : ℤ)) =
      (N : ℂ) * (((α + β + 1) * z ^ (2 * N) + (α - β) * z ^ N) / (1 - z ^ (2 * N))) *
        z ^ (-(2 * (m : ℤ))) := by
  by_cases hzh : z = 0
  · subst hzh; simp [sievedDunklCoeffA, zero_pow (by omega : 2 * N ≠ 0), zero_pow hN.ne']
  · have hmN : m < N := by omega
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · have hNe : Even (2 * M) := even_two_mul M
      have hterm (l : ℕ) : sievedDunklCoeffA α β q (2 * M) l z * (q ^ l) ^ (-(m : ℤ)) =
          (α + β + 1) * (z ^ 2 * ((q ^ l) ^ (-(m : ℤ)) / (q ^ l - z ^ 2))) +
            (α - β) * (z ^ 2 * ((-1 : ℂ) ^ l * (q ^ l) ^ (-(m : ℤ)) / (q ^ l - z ^ 2))) := by
        rw [sievedDunklCoeffA, ite_eq_left_iff.mpr fun h ↦ (h hNe).elim, sievedDunklSigma]; ring
      simp_rw [hterm]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
        primRoot_sum_one hq hmN hz2N, primRoot_sum_two hq (by omega : m < M) hz2N]
      have hpow1 : (z ^ (2 * (2 * M) - 2 * m) : ℂ) = z ^ (2 * (2 * M)) * z ^ (-(2 * (m : ℤ))) := by
        rw [← zpow_natCast z (2 * (2 * M) - 2 * m), ← zpow_natCast z (2 * (2 * M)),
          ← zpow_add₀ hzh]; congr 1; omega
      have hpow2 : (z ^ (2 * M - 2 * m) : ℂ) = z ^ (2 * M) * z ^ (-(2 * (m : ℤ))) := by
        rw [← zpow_natCast z (2 * M - 2 * m), ← zpow_natCast z (2 * M), ← zpow_add₀ hzh]
        congr 1; omega
      rw [hpow1, hpow2]; ring
    · have hNo : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
      have hterm (l : ℕ) : sievedDunklCoeffA α β q (2 * M + 1) l z * (q ^ l) ^ (-(m : ℤ)) =
          (α + β + 1) * (z ^ 2 * ((q ^ l) ^ (-(m : ℤ)) / (q ^ l - z ^ 2))) +
            (α - β) * (z * (q ^ (l * (M - m + 1)) / (q ^ l - z ^ 2))) := by
        rw [sievedDunklCoeffA, ite_eq_right_iff.mpr fun h ↦ (hNo h).elim,
          sievedDunklRho_eq_pow hq l]
        have hq0 : q ≠ 0 := hq.ne_zero (by omega)
        have hqpow : q ^ (l * (M + 1)) * (q ^ l) ^ (-(m : ℤ)) = q ^ (l * (M - m + 1)) := by
          rw [zpow_neg, zpow_natCast, ← pow_mul]; apply mul_right_cancel₀ (pow_ne_zero (l * m) hq0)
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (l * m) hq0), mul_one, ← pow_add,
            show l * (M - m + 1) + l * m = l * (M + 1) by
              have hmM : M - m + 1 + m = M + 1 := by omega
              calc l * (M - m + 1) + l * m = l * (M - m + 1 + m) := by ring
                _ = l * (M + 1) := by rw [hmM]]
        rw [add_div, add_mul]; congr 1
        · ring
        · calc q ^ (l * (M + 1)) * (α - β) * z / (q ^ l - z ^ 2) * (q ^ l) ^ (-(m : ℤ))
              = (α - β) * (z * ((q ^ (l * (M + 1)) * (q ^ l) ^ (-(m : ℤ))) / (q ^ l - z ^ 2))) := by
                ring
            _ = (α - β) * (z * (q ^ (l * (M - m + 1)) / (q ^ l - z ^ 2))) := by rw [hqpow]
      simp_rw [hterm]
      have hz2N' : 1 - (z ^ 2) ^ (2 * M + 1) ≠ 0 := by rwa [← pow_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
        primRoot_sum_one hq hmN hz2N,
        primRoot_partial_fraction_sum hq (by omega : M - m < 2 * M + 1) hz2N']
      have hpow1 : (z ^ (2 * (2 * M + 1) - 2 * m) : ℂ) =
          z ^ (2 * (2 * M + 1)) * z ^ (-(2 * (m : ℤ))) := by
        rw [← zpow_natCast z (2 * (2 * M + 1) - 2 * m), ← zpow_natCast z (2 * (2 * M + 1)),
          ← zpow_add₀ hzh]; congr 1; omega
      have hpow2 : z * z ^ (2 * (M - m)) = z ^ (2 * M + 1) * z ^ (-(2 * (m : ℤ))) := by
        rw [← pow_succ', ← zpow_natCast z (2 * (M - m) + 1), ← zpow_natCast z (2 * M + 1),
          ← zpow_add₀ hzh]; congr 1; omega
      simp only [← pow_mul, hpow1]
      linear_combination (α - β) * ((2 * M + 1 : ℕ) : ℂ) / (1 - z ^ (2 * (2 * M + 1))) * hpow2

/-- Unified weighted sum of $A_l(z; N) q^{l p}$ for $1 \le p$ and $2p \le N$ across both even and
odd $N$ (used for the $\psi_k(z^{-N}; 1)$ branch in the proof of Theorem 5.4). -/
theorem sum_sievedDunklCoeffA_form_minus (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ N) {z : ℂ}
    (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    ∑ l ∈ range N, sievedDunklCoeffA α β q N l z * (q ^ l) ^ p =
      (N : ℂ) * (((α + β + 1) + (α - β) * z ^ N) / (1 - z ^ (2 * N))) * z ^ (2 * p) := by
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hpN : p - 1 < N := by omega
  have hpow1 : z ^ 2 * z ^ (2 * (p - 1)) = z ^ (2 * p) := by
    rw [← pow_add, show 2 + 2 * (p - 1) = 2 * p by omega]
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · have hNe : Even (2 * M) := even_two_mul M
    have hqM : q ^ M = -1 := primRoot_half_pow_eq_neg_one (by omega) hq
    have hterm (l : ℕ) : sievedDunklCoeffA α β q (2 * M) l z * (q ^ l) ^ p =
        (α + β + 1) * (z ^ 2 * (q ^ (l * (p - 1 + 1)) / (q ^ l - z ^ 2))) +
          (α - β) * (z ^ 2 * (q ^ (l * (M + p - 1 + 1)) / (q ^ l - z ^ 2))) := by
      rw [sievedDunklCoeffA, ite_eq_left_iff.mpr fun h ↦ (h hNe).elim, sievedDunklSigma,
        Nat.sub_add_cancel hp1, Nat.sub_add_cancel (by omega : 1 ≤ M + p), ← hqM, ← pow_mul,
        ← pow_mul]
      have h1 : q ^ (M * l) * q ^ (l * p) = q ^ (l * (M + p)) := by
        rw [← pow_add, show M * l + l * p = l * (M + p) by ring]
      calc ((α + β + 1 + q ^ (M * l) * (α - β)) * z ^ 2 / (q ^ l - z ^ 2)) * q ^ (l * p)
          = (α + β + 1) * (z ^ 2 * (q ^ (l * p) / (q ^ l - z ^ 2))) +
              (α - β) * (z ^ 2 * ((q ^ (M * l) * q ^ (l * p)) / (q ^ l - z ^ 2))) := by ring
        _ = (α + β + 1) * (z ^ 2 * (q ^ (l * p) / (q ^ l - z ^ 2))) +
              (α - β) * (z ^ 2 * (q ^ (l * (M + p)) / (q ^ l - z ^ 2))) := by rw [h1]
    simp_rw [hterm]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      primRoot_partial_fraction_sum hq hpN hz2N',
      primRoot_partial_fraction_sum hq (by omega : M + p - 1 < 2 * M) hz2N']
    have hpow2 : z ^ 2 * z ^ (2 * (M + p - 1)) = z ^ (2 * M) * z ^ (2 * p) := by
      rw [← pow_add, ← pow_add, show 2 + 2 * (M + p - 1) = 2 * M + 2 * p by omega]
    simp only [← pow_mul]
    linear_combination (α + β + 1) * ((2 * M : ℕ) : ℂ) / (1 - z ^ (2 * (2 * M))) * hpow1 +
      (α - β) * ((2 * M : ℕ) : ℂ) / (1 - z ^ (2 * (2 * M))) * hpow2
  · have hNo : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
    have hterm (l : ℕ) : sievedDunklCoeffA α β q (2 * M + 1) l z * (q ^ l) ^ p =
        (α + β + 1) * (z ^ 2 * (q ^ (l * (p - 1 + 1)) / (q ^ l - z ^ 2))) +
          (α - β) * (z * (q ^ (l * (M + p + 1)) / (q ^ l - z ^ 2))) := by
      rw [sievedDunklCoeffA, ite_eq_right_iff.mpr fun h ↦ (hNo h).elim, sievedDunklRho_eq_pow hq l,
        Nat.sub_add_cancel hp1, ← pow_mul]
      have h1 : q ^ (l * (M + 1)) * q ^ (l * p) = q ^ (l * (M + p + 1)) := by
        rw [← pow_add, show l * (M + 1) + l * p = l * (M + p + 1) by ring]
      calc (((α + β + 1) * z ^ 2 + q ^ (l * (M + 1)) * (α - β) * z) / (q ^ l - z ^ 2)) * q ^ (l * p)
          = (α + β + 1) * (z ^ 2 * (q ^ (l * p) / (q ^ l - z ^ 2))) +
              (α - β) * (z * ((q ^ (l * (M + 1)) * q ^ (l * p)) / (q ^ l - z ^ 2))) := by ring
        _ = (α + β + 1) * (z ^ 2 * (q ^ (l * p) / (q ^ l - z ^ 2))) +
              (α - β) * (z * (q ^ (l * (M + p + 1)) / (q ^ l - z ^ 2))) := by rw [h1]
    simp_rw [hterm]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      primRoot_partial_fraction_sum hq hpN hz2N',
      primRoot_partial_fraction_sum hq (by omega : M + p < 2 * M + 1) hz2N']
    have hpow2 : z * z ^ (2 * (M + p)) = z ^ (2 * M + 1) * z ^ (2 * p) := by
      rw [← pow_succ', ← pow_add, show 2 * (M + p) + 1 = (2 * M + 1) + 2 * p by omega]
    simp only [← pow_mul]
    linear_combination (α + β + 1) * ((2 * M + 1 : ℕ) : ℂ) / (1 - z ^ (2 * (2 * M + 1))) * hpow1 +
      (α - β) * ((2 * M + 1 : ℕ) : ℂ) / (1 - z ^ (2 * (2 * M + 1))) * hpow2

/-- Explicit closed form of $-\sum_{k=0}^{N-1} A_k(z; N) = B(z)$ (`\label{B_expl}`, Eq. (5.27)),
independent of the parity of $N$. -/
theorem neg_sum_sievedDunklCoeffA_eq_B (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    -∑ k ∈ range N, sievedDunklCoeffA α β q N k z = sievedDunklCoeffB α β N z := by
  have h0 := sum_sievedDunklCoeffA_form_plus α β hN hq (by omega : 2 * 0 < N) hz2N
  simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one] at h0
  rw [h0, sievedDunklCoeffB, show z ^ (2 * N) - 1 = -(1 - z ^ (2 * N)) by ring, div_neg]; ring

/-- Equivalent presentation of $L(N)$ in terms of $B(z) = -\sum_{k=0}^{N-1} A_k(z; N)$
(`\label{L(N)_B}`, Eq. (5.26)). -/
theorem sievedDunklOpL_eq_add_B (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (f : ℂ → ℂ) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedDunklOpL α β q N f z =
      z * deriv f z + (∑ k ∈ range N, sievedDunklCoeffA α β q N k z * reflOp q k f z) +
        sievedDunklCoeffB α β N z * f z := by
  rw [sievedDunklOpL, ← neg_sum_sievedDunklCoeffA_eq_B α β hN hq hz2N]
  have hsum : ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (reflOp q k f z - f z) =
      (∑ k ∈ range N, sievedDunklCoeffA α β q N k z * reflOp q k f z) -
        (∑ k ∈ range N, sievedDunklCoeffA α β q N k z) * f z := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

private lemma z_mul_deriv_zpow_mul_comp_pow (p : LaurentPolynomial ℂ) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (fun w ↦ w ^ (-(m : ℤ)) * laurentEval p (w ^ N)) z =
      -(m : ℂ) * z ^ (-(m : ℤ)) * laurentEval p (z ^ N) +
        (N : ℂ) * z ^ (-(m : ℤ)) * (z ^ N * deriv (laurentEval p) (z ^ N)) := by
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hd1 := hasDerivAt_zpow (-(m : ℤ)) z (Or.inl hz)
  have hd2 : HasDerivAt (fun w : ℂ ↦ laurentEval p (w ^ N))
      (deriv (laurentEval p) (z ^ N) * ((N : ℂ) * z ^ (N - 1))) z := by
    rw [(hasDerivAt_laurentEval p hzN).deriv]
    exact (hasDerivAt_laurentEval p hzN).comp z (hasDerivAt_pow N z)
  have hmul : HasDerivAt (fun w : ℂ ↦ w ^ (-(m : ℤ)) * laurentEval p (w ^ N)) _ z := hd1.mul hd2
  rw [hmul.deriv]
  have hzpow1 : z * z ^ (-(m : ℤ) - 1) = z ^ (-(m : ℤ)) := by
    nth_rw 1 [← zpow_one z]; rw [← zpow_add₀ hz, add_sub_cancel]
  have hzpow2 : z * z ^ (N - 1) = z ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
  push_cast
  calc z * (-(m : ℂ) * z ^ (-(m : ℤ) - 1) * laurentEval p (z ^ N) +
          z ^ (-(m : ℤ)) * (deriv (laurentEval p) (z ^ N) * ((N : ℂ) * z ^ (N - 1))))
      = -(m : ℂ) * (z * z ^ (-(m : ℤ) - 1)) * laurentEval p (z ^ N) +
          (N : ℂ) * z ^ (-(m : ℤ)) * ((z * z ^ (N - 1)) * deriv (laurentEval p) (z ^ N)) := by ring
    _ = -(m : ℂ) * z ^ (-(m : ℤ)) * laurentEval p (z ^ N) +
          (N : ℂ) * z ^ (-(m : ℤ)) * (z ^ N * deriv (laurentEval p) (z ^ N)) := by
        rw [hzpow1, hzpow2]

private lemma z_mul_deriv_pow_mul_comp_inv_pow (p : LaurentPolynomial ℂ) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (fun w ↦ w ^ m * laurentEval p ((w ^ N)⁻¹)) z =
      (m : ℂ) * z ^ m * laurentEval p ((z ^ N)⁻¹) -
        (N : ℂ) * z ^ m * ((z ^ N)⁻¹ * deriv (laurentEval p) ((z ^ N)⁻¹)) := by
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hzNi : (z ^ N)⁻¹ ≠ 0 := inv_ne_zero hzN
  have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := hasDerivAt_pow m z
  have hd2 : HasDerivAt (fun w : ℂ ↦ laurentEval p ((w ^ N)⁻¹))
      (deriv (laurentEval p) ((z ^ N)⁻¹) * (-((N : ℂ) * z ^ (N - 1)) / (z ^ N) ^ 2)) z := by
    rw [(hasDerivAt_laurentEval p hzNi).deriv]
    exact HasDerivAt.comp z (hasDerivAt_laurentEval p hzNi) ((hasDerivAt_pow N z).inv hzN)
  have hmul : HasDerivAt (fun w : ℂ ↦ w ^ m * laurentEval p ((w ^ N)⁻¹)) _ z := hd1.mul hd2
  rw [hmul.deriv]
  have hzpow2 : z * z ^ (N - 1) = z ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
  have h1 : z * ((m : ℂ) * z ^ (m - 1)) = (m : ℂ) * z ^ m := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel,
        show z * (((r + 1 : ℕ) : ℂ) * z ^ r) = ((r + 1 : ℕ) : ℂ) * (z * z ^ r) by ring, ← pow_succ']
  have h2 : z * (-((N : ℂ) * z ^ (N - 1)) / (z ^ N) ^ 2) = -(N : ℂ) * (z ^ N)⁻¹ := by
    rw [mul_div_assoc', show z * -((N : ℂ) * z ^ (N - 1)) = -(N : ℂ) * (z * z ^ (N - 1)) by ring,
      hzpow2, sq, mul_div_mul_right _ _ hzN, div_eq_mul_inv]
  calc z * ((m : ℂ) * z ^ (m - 1) * laurentEval p ((z ^ N)⁻¹) +
          z ^ m * (deriv (laurentEval p) ((z ^ N)⁻¹) * (-((N : ℂ) * z ^ (N - 1)) / (z ^ N) ^ 2)))
      = (z * ((m : ℂ) * z ^ (m - 1))) * laurentEval p ((z ^ N)⁻¹) +
          z ^ m * (deriv (laurentEval p) ((z ^ N)⁻¹) *
            (z * (-((N : ℂ) * z ^ (N - 1)) / (z ^ N) ^ 2))) := by ring
    _ = (m : ℂ) * z ^ m * laurentEval p ((z ^ N)⁻¹) -
          (N : ℂ) * z ^ m * ((z ^ N)⁻¹ * deriv (laurentEval p) ((z ^ N)⁻¹)) := by rw [h1, h2]; ring

/-- Action of $L(N)$ on the positive-branch factorized CMV polynomial
$w \mapsto w^{-m} \psi_k(w^N; 1)$ for $2m < N$ (`\label{psi_nu}`–`\label{eig_int}`,
Eqs. (5.18)–(5.23)). -/
theorem sievedDunklOpL_form_plus (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {m : ℕ} (hm : 2 * m < N)
    (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    let g := sievedJacobiPsiFun α β 1 k
    sievedDunklOpL α β q N (fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N)) z =
      ((N : ℂ) * unsievedCmvEigenvalue α β k - (m : ℂ)) * (z ^ (-(m : ℤ)) * g (z ^ N)) := by
  intro g
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hzN2 : 1 - (z ^ N) ^ 2 ≠ 0 := by rwa [← pow_mul, mul_comm N 2]
  have hK := cherednikOpK_sievedJacobiPsiFun_one α β k hden hzN hzN2
  rw [cherednikOpK_def, reflInv_apply] at hK
  have hrefl (l : ℕ) : reflOp q l (fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N)) z -
      (z ^ (-(m : ℤ)) * g (z ^ N)) =
      (q ^ l) ^ (-(m : ℤ)) * z ^ (m : ℤ) * g ((z ^ N)⁻¹) - z ^ (-(m : ℤ)) * g (z ^ N) := by
    dsimp only [reflOp]
    have hqN : (q ^ l / z) ^ N = (z ^ N)⁻¹ := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, one_div]
    rw [hqN, div_zpow, zpow_neg (z : ℂ), div_inv_eq_mul]
  have hsum : ∑ l ∈ range N, sievedDunklCoeffA α β q N l z *
      (reflOp q l (fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N)) z - (z ^ (-(m : ℤ)) * g (z ^ N))) =
      (N : ℂ) * cherednikG α β (z ^ N) * z ^ (-(m : ℤ)) * (g ((z ^ N)⁻¹) - g (z ^ N)) := by
    simp_rw [hrefl]
    have hsplit : ∀ l ∈ range N, sievedDunklCoeffA α β q N l z *
        ((q ^ l) ^ (-(m : ℤ)) * z ^ (m : ℤ) * g ((z ^ N)⁻¹) - z ^ (-(m : ℤ)) * g (z ^ N)) =
        (sievedDunklCoeffA α β q N l z * (q ^ l) ^ (-(m : ℤ))) * (z ^ (m : ℤ) * g ((z ^ N)⁻¹)) -
          sievedDunklCoeffA α β q N l z * (z ^ (-(m : ℤ)) * g (z ^ N)) := fun l _ ↦ by ring
    rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_mul, ← sum_mul,
      sum_sievedDunklCoeffA_form_plus α β hN hq hm hz2N]
    have h0 := sum_sievedDunklCoeffA_form_plus α β hN hq (by omega : 2 * 0 < N) hz2N
    simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one] at h0; rw [h0]
    have hzm : z ^ (-(2 * (m : ℤ))) * z ^ (m : ℤ) = z ^ (-(m : ℤ)) := by
      rw [← zpow_add₀ hz]; congr 1; omega
    have hG : ((α + β + 1) * z ^ (2 * N) + (α - β) * z ^ N) / (1 - z ^ (2 * N)) =
        cherednikG α β (z ^ N) := by
      rw [cherednikG_def, show z ^ (2 * N) = (z ^ N) ^ 2 by rw [mul_comm, pow_mul]]; ring
    rw [hG]; linear_combination (N : ℂ) * cherednikG α β (z ^ N) * g ((z ^ N)⁻¹) * hzm
  have hder : z * deriv (fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N)) z =
      -(m : ℂ) * z ^ (-(m : ℤ)) * g (z ^ N) +
        (N : ℂ) * z ^ (-(m : ℤ)) * (z ^ N * deriv g (z ^ N)) :=
    z_mul_deriv_zpow_mul_comp_pow (sievedJacobiPsi α β 1 k) hN m hz
  rw [sievedDunklOpL, hder, hsum]; linear_combination (N : ℂ) * z ^ (-(m : ℤ)) * hK

private lemma cherednikG_inv (α β : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ((α + β + 1) + (α - β) * w) / (1 - w ^ 2) = -cherednikG α β w⁻¹ := by
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have h1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have h2 : w ^ 2 * (w ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hw2_ne
  rw [cherednikG_def,
    ← mul_div_mul_left (w⁻¹ * ((α + β + 1) * w⁻¹ + (α - β))) (1 - w⁻¹ ^ 2) hw2_ne, inv_pow,
    show w ^ 2 * (w⁻¹ * ((α + β + 1) * w⁻¹ + (α - β))) =
      (α + β + 1) * (w ^ 2 * (w ^ 2)⁻¹) + (α - β) * w * (w * w⁻¹) by ring,
    show w ^ 2 * (1 - (w ^ 2)⁻¹) = w ^ 2 - w ^ 2 * (w ^ 2)⁻¹ by ring,
    h1, h2, show w ^ 2 - 1 = -(1 - w ^ 2) by ring, div_neg, neg_neg]; ring

private lemma cherednikG_inv_add (α β : ℂ) {w : ℂ} (hw : w ≠ 0) (hw2 : 1 - w ^ 2 ≠ 0) :
    cherednikG α β w⁻¹ + cherednikG α β w = -(α + β + 1) := by
  have h1 : cherednikG α β w⁻¹ = -(((α + β + 1) + (α - β) * w) / (1 - w ^ 2)) := by
    linear_combination cherednikG_inv α β hw
  rw [h1, cherednikG_def]; field_simp [hw2]; ring

/-- Action of $L(N)$ on the negative-branch factorized CMV polynomial
$w \mapsto w^p \psi_k(w^{-N}; 1)$ for $1 \le p$ and $2p \le N$ (`\label{psi_nu}`–`\label{eig_int}`,
Eqs. (5.18)–(5.23)). -/
theorem sievedDunklOpL_form_minus (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ N)
    (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    let g := sievedJacobiPsiFun α β 1 k
    sievedDunklOpL α β q N (fun w ↦ w ^ p * g ((w ^ N)⁻¹)) z =
      (-(N : ℂ) * unsievedCmvEigenvalue α β k + (p : ℂ) + (α + β + 1) * (N : ℂ)) *
        (z ^ p * g ((z ^ N)⁻¹)) := by
  intro g
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hzNi : (z ^ N)⁻¹ ≠ 0 := inv_ne_zero hzN
  have hzN2 : 1 - (z ^ N) ^ 2 ≠ 0 := by rwa [← pow_mul, mul_comm N 2]
  have hzNi2 : 1 - ((z ^ N)⁻¹) ^ 2 ≠ 0 := by
    intro h0; apply hzN2; have h1 : ((z ^ N)⁻¹) ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    rw [inv_pow] at h1; rw [inv_eq_one.mp h1, sub_self]
  have hK := cherednikOpK_sievedJacobiPsiFun_one α β k hden hzNi hzNi2
  rw [cherednikOpK_def, reflInv_apply, inv_inv] at hK
  have hrefl (l : ℕ) : reflOp q l (fun w ↦ w ^ p * g ((w ^ N)⁻¹)) z - (z ^ p * g ((z ^ N)⁻¹)) =
      (q ^ l) ^ p * (z ^ p)⁻¹ * g (z ^ N) - z ^ p * g ((z ^ N)⁻¹) := by
    dsimp only [reflOp]
    have hqN : (((q ^ l / z) ^ N)⁻¹) = z ^ N := by
      rw [div_pow, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, one_div, inv_inv]
    rw [hqN, div_pow, div_eq_mul_inv]
  have hsum : ∑ l ∈ range N, sievedDunklCoeffA α β q N l z *
      (reflOp q l (fun w ↦ w ^ p * g ((w ^ N)⁻¹)) z - (z ^ p * g ((z ^ N)⁻¹))) =
      -(N : ℂ) * cherednikG α β ((z ^ N)⁻¹) * z ^ p * g (z ^ N) -
        (N : ℂ) * cherednikG α β (z ^ N) * z ^ p * g ((z ^ N)⁻¹) := by
    simp_rw [hrefl]
    have hsplit : ∀ l ∈ range N, sievedDunklCoeffA α β q N l z *
        ((q ^ l) ^ p * (z ^ p)⁻¹ * g (z ^ N) - z ^ p * g ((z ^ N)⁻¹)) =
        (sievedDunklCoeffA α β q N l z * (q ^ l) ^ p) * ((z ^ p)⁻¹ * g (z ^ N)) -
          sievedDunklCoeffA α β q N l z * (z ^ p * g ((z ^ N)⁻¹)) := fun l _ ↦ by ring
    rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_mul, ← sum_mul,
      sum_sievedDunklCoeffA_form_minus α β hN hq hp1 hp2 hz2N]
    have h0 := sum_sievedDunklCoeffA_form_plus α β hN hq (by omega : 2 * 0 < N) hz2N
    simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero, mul_one] at h0; rw [h0]
    have hzp : z ^ (2 * p) * (z ^ p)⁻¹ = z ^ p := by
      rw [two_mul, pow_add, mul_inv_cancel_right₀ (pow_ne_zero p hz)]
    have hG1 : ((α + β + 1) * z ^ (2 * N) + (α - β) * z ^ N) / (1 - z ^ (2 * N)) =
        cherednikG α β (z ^ N) := by
      rw [cherednikG_def, show z ^ (2 * N) = (z ^ N) ^ 2 by rw [mul_comm, pow_mul]]; ring
    have hG2 : ((α + β + 1) + (α - β) * z ^ N) / (1 - z ^ (2 * N)) =
        -cherednikG α β ((z ^ N)⁻¹) := by
      rw [show z ^ (2 * N) = (z ^ N) ^ 2 by rw [mul_comm, pow_mul]]; exact cherednikG_inv α β hzN
    rw [hG1, hG2]; linear_combination -(N : ℂ) * cherednikG α β ((z ^ N)⁻¹) * g (z ^ N) * hzp
  have hder : z * deriv (fun w ↦ w ^ p * g ((w ^ N)⁻¹)) z =
      (p : ℂ) * z ^ p * g ((z ^ N)⁻¹) - (N : ℂ) * z ^ p * ((z ^ N)⁻¹ * deriv g ((z ^ N)⁻¹)) :=
    z_mul_deriv_pow_mul_comp_inv_pow (sievedJacobiPsi α β 1 k) hN p hz
  rw [sievedDunklOpL, hder, hsum]
  linear_combination
    -(N : ℂ) * z ^ p * hK - (N : ℂ) * z ^ p * g ((z ^ N)⁻¹) * cherednikG_inv_add α β hzN hzN2

private lemma sievedDunklOpL_congr_nhds (α β q : ℂ) (N : ℕ) {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hderiv : f₁ =ᶠ[nhds z] f₂) (hrefl : ∀ k ∈ range N, reflOp q k f₁ z = reflOp q k f₂ z) :
    sievedDunklOpL α β q N f₁ z = sievedDunklOpL α β q N f₂ z := by
  dsimp only [sievedDunklOpL]; rw [hderiv.deriv_eq, hderiv.eq_of_nhds]; congr 1
  refine sum_congr rfl fun k hk ↦ by rw [hrefl k hk]

/-- **Theorem 5.4** (`\label{thm_5.4}`, Eqs. (5.13)–(5.17)):
the sieved Jacobi CMV Laurent polynomials $\psi_n(z; N)$ satisfy
$L(N) \psi_n(z; N) = \lambda_n(N) \psi_n(z; N)$. -/
theorem sievedDunklOpL_sievedJacobiPsiFun (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedDunklOpL α β q N (sievedJacobiPsiFun α β N n) z =
      sievedCmvEigenvalue α β N n * sievedJacobiPsiFun α β N n z := by
  have hqlz (l : ℕ) : q ^ l / z ≠ 0 := div_ne_zero (pow_ne_zero l (hq.ne_zero hN.ne')) hz
  have hnkj : N * (n / N) + n % N = n := Nat.div_add_mod n N
  have hj : n % N < N := Nat.mod_lt n hN
  rw [← hnkj]; generalize n / N = k, n % N = j at hj ⊢
  let g := sievedJacobiPsiFun α β 1 k
  have hg_eq (w : ℂ) : cmvPsiFun (jacobiVerblunsky α β) k w = g w :=
    (sievedCmvPsiFun_one_left (jacobiVerblunsky α β) k w).symm
  rcases Nat.even_or_odd k with hk | hk
  · rcases Nat.even_or_odd' j with ⟨m, hjm | hjm⟩
    · have hm : 2 * m < N := by omega
      have hfun (w : ℂ) (hw : w ≠ 0) :
          sievedJacobiPsiFun α β N (N * k + j) w = w ^ (-(m : ℤ)) * g (w ^ N) := by
        rw [sievedJacobiPsiFun_def, sievedCmvPsiFun_k_even _ hN hk hj hw, hjm,
          ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim,
          Nat.mul_div_cancel_left m (by decide : 0 < 2), hg_eq]
      have hnhds : sievedJacobiPsiFun α β N (N * k + j) =ᶠ[nhds z]
          fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hfun w hw
      rw [sievedDunklOpL_congr_nhds α β q N hnhds (fun l _ ↦ hfun (q ^ l / z) (hqlz l)),
        sievedDunklOpL_form_plus α β hN hq k hm hden hz hz2N, hfun z hz]; congr 1
      rcases hk with ⟨r, hr⟩
      rw [hr, hjm, show r + r = 2 * r by ring, unsievedCmvEigenvalue_two_mul,
        show N * (2 * r) + 2 * m = 2 * (N * r + m) by ring, sievedCmvEigenvalue_two_mul]
      push_cast; ring
    · have hp1 : 1 ≤ m + 1 := by omega
      have hp2 : 2 * (m + 1) ≤ N := by omega
      have hno : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      have hfun (w : ℂ) (hw : w ≠ 0) :
          sievedJacobiPsiFun α β N (N * k + j) w = w ^ (m + 1) * g ((w ^ N)⁻¹) := by
        rw [sievedJacobiPsiFun_def, sievedCmvPsiFun_k_even _ hN hk hj hw, hjm,
          ite_eq_right_iff.mpr fun h ↦ (hno h).elim,
          show (2 * m + 1 + 1) / 2 = m + 1 by omega, zpow_natCast, hg_eq]
      have hnhds : sievedJacobiPsiFun α β N (N * k + j) =ᶠ[nhds z]
          fun w ↦ w ^ (m + 1) * g ((w ^ N)⁻¹) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hfun w hw
      rw [sievedDunklOpL_congr_nhds α β q N hnhds (fun l _ ↦ hfun (q ^ l / z) (hqlz l)),
        sievedDunklOpL_form_minus α β hN hq k hp1 hp2 hden hz hz2N, hfun z hz]; congr 1
      rcases hk with ⟨r, hr⟩
      rw [hr, hjm, show r + r = 2 * r by ring, unsievedCmvEigenvalue_two_mul,
        show N * (2 * r) + (2 * m + 1) = 2 * (N * r + m) + 1 by ring,
        sievedCmvEigenvalue_two_mul_add_one]; push_cast; ring
  · rcases Nat.even_or_odd (N * k + j) with hne | hno
    · let p := (N - j) / 2
      rcases hk with ⟨r, hr⟩; rcases hne with ⟨s, hs⟩
      have hNk : N * k = 2 * (N * r) + N := by rw [hr]; ring
      have hp1 : 1 ≤ p := by dsimp only [p]; omega
      have hp2 : 2 * p ≤ N := by dsimp only [p]; omega
      have hfun (w : ℂ) (hw : w ≠ 0) :
          sievedJacobiPsiFun α β N (N * k + j) w = w ^ p * g ((w ^ N)⁻¹) := by
        rw [sievedJacobiPsiFun_def, sievedCmvPsiFun_k_odd_n_even _ hN ⟨r, hr⟩ hj ⟨s, hs⟩ hw,
          zpow_natCast, hg_eq]
      have hnhds : sievedJacobiPsiFun α β N (N * k + j) =ᶠ[nhds z]
          fun w ↦ w ^ p * g ((w ^ N)⁻¹) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hfun w hw
      rw [sievedDunklOpL_congr_nhds α β q N hnhds (fun l _ ↦ hfun (q ^ l / z) (hqlz l)),
        sievedDunklOpL_form_minus α β hN hq k hp1 hp2 hden hz hz2N, hfun z hz]; congr 1
      have h2s : N * k + j = 2 * s := by omega
      have hp_eq : 2 * p = N - j := by dsimp only [p]; omega
      have hs_eq : (s : ℂ) = ((N : ℂ) * (r : ℂ) + (N : ℂ) - (p : ℂ)) := by
        have hcast : (2 * (s : ℂ)) + 2 * (p : ℂ) = 2 * ((N : ℂ) * (r : ℂ) + (N : ℂ)) := by
          exact_mod_cast (by omega : 2 * s + 2 * p = 2 * (N * r + N))
        linear_combination hcast / 2
      rw [h2s, hr, unsievedCmvEigenvalue_two_mul_add_one, sievedCmvEigenvalue_two_mul, hs_eq]; ring
    · let m := (N - 1 - j) / 2
      rcases hk with ⟨r, hr⟩; rcases hno with ⟨s, hs⟩
      have hNk : N * k = 2 * (N * r) + N := by rw [hr]; ring
      have hm : 2 * m < N := by dsimp only [m]; omega
      have hexp : (-(N : ℤ) + (j : ℤ) + 1) / 2 = -(m : ℤ) := by dsimp only [m]; omega
      have hfun (w : ℂ) (hw : w ≠ 0) :
          sievedJacobiPsiFun α β N (N * k + j) w = w ^ (-(m : ℤ)) * g (w ^ N) := by
        rw [sievedJacobiPsiFun_def, sievedCmvPsiFun_k_odd_n_odd _ hN ⟨r, hr⟩ hj ⟨s, hs⟩ hw,
          hexp, hg_eq]
      have hnhds : sievedJacobiPsiFun α β N (N * k + j) =ᶠ[nhds z]
          fun w ↦ w ^ (-(m : ℤ)) * g (w ^ N) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hfun w hw
      rw [sievedDunklOpL_congr_nhds α β q N hnhds (fun l _ ↦ hfun (q ^ l / z) (hqlz l)),
        sievedDunklOpL_form_plus α β hN hq k hm hden hz hz2N, hfun z hz]; congr 1
      have hm_eq : 2 * m = N - 1 - j := by dsimp only [m]; omega
      have hs_eq : (s : ℂ) = (N : ℂ) * (r : ℂ) + (N : ℂ) - 1 - (m : ℂ) := by
        have hcast : 2 * (s : ℂ) + 2 * (m : ℂ) + 2 = 2 * ((N : ℂ) * (r : ℂ) + (N : ℂ)) := by
          exact_mod_cast (by omega : 2 * s + 2 * m + 2 = 2 * (N * r + N))
        linear_combination hcast / 2
      rw [hs, hr, unsievedCmvEigenvalue_two_mul_add_one, sievedCmvEigenvalue_two_mul_add_one, hs_eq]
      ring

/-! ### Ultraspherical Specialization of $A_k(z; N)$ and $B(z)$ -/

/-- Ultraspherical specialization ($\beta = \alpha$) of $A_k(z; N)$. -/
theorem sievedDunklCoeffA_ultraspherical (α q : ℂ) (N k : ℕ) (z : ℂ) :
    sievedDunklCoeffA α α q N k z = (2 * α + 1) * z ^ 2 / (q ^ k - z ^ 2) := by
  dsimp only [sievedDunklCoeffA, sievedDunklSigma]; split_ifs <;> ring

/-- Ultraspherical specialization ($\beta = \alpha$) of $B(z)$. -/
theorem sievedDunklCoeffB_ultraspherical (α : ℂ) (N : ℕ) (z : ℂ) :
    sievedDunklCoeffB α α N z = (N : ℂ) * ((2 * α + 1) * z ^ (2 * N) / (z ^ (2 * N) - 1)) := by
  dsimp only [sievedDunklCoeffB]; ring

end Papers.arxiv_2507_03862
