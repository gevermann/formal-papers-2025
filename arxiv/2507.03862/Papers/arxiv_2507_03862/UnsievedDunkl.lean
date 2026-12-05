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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import Papers.arxiv_2507_03862.SievedJacobi

/-!
# Classical Jacobi Identification and the Unsieved Cherednik–Dunkl Eigenvalue Equation

Formalizes the first part of Section 5 (up to and including Lemma 5.1 and Remark 5.2) of Vinet and
Zhedanov, *Eigenvalue equations for sieved polynomials or proving Askey right again*
(`arXiv:2507.03862`):

* **Identification of $P_n(x; 1)$ and $Q_n(x; 1)$ with classical Jacobi polynomials**: proves that
  the unsieved Szegő polynomials $P_n(x; 1)$ and $Q_n(x; 1)$ coincide with the monic rescaled
  classical Jacobi polynomials $P_n^{(\alpha,\beta)}(x/2)$ and $P_n^{(\alpha+1,\beta+1)}(x/2)$ on
  $[-2, 2]$ (`sievedJacobiP_one_eq_monic_jacobiPoly`, `sievedJacobiQ_one_eq_sievedJacobiP_shift`,
  `sievedJacobiQ_one_eq_monic_jacobiPoly`).
* **Derivative relation and circle-variable Jacobi ODE**: proves Eq. (5.6),
  $z \partial_z P_n(x(z); 1) = n(z - z^{-1}) Q_{n-1}(x(z); 1)$ (`laurentZDeriv_sievedJacobiP_one`,
  `z_mul_deriv_eval_sievedJacobiP_one`), and Eq. (5.7), the second-order
  differential equation for $P_n(x(z); 1)$ in the circle variable $z$
  (`laurentZDeriv_sq_sievedJacobiP_one`, `sievedJacobiP_one_z_ode`).
* **Lemma 5.1**: defines the Cherednik–Dunkl differential-reflection operator
  $\mathcal{K} = z \partial_z +
  \frac{z((\alpha+\beta+1)z + \alpha - \beta)}{1 - z^2}(R_- - \mathcal{I})$
  (`cherednikOpK`, Eq. (5.3)) and eigenvalues $\mu_n$ (`unsievedCmvEigenvalue`, Eq. (5.5)), and
  proves $\mathcal{K} \psi_n(z; 1) = \mu_n \psi_n(z; 1)$
  (`cherednikOpK_sievedJacobiPsiFun_one`, Eq. (5.4)).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset Polynomial
open scoped LaurentPolynomial

/-! ### Section 5, Part 1: Identification with Classical Jacobi Polynomials -/

private lemma succ_mul_choose_eq_sub (a : ℂ) (k : ℕ) :
    ((k : ℂ) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma hden_of_eq {α β d : ℂ} (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0)
    (m : ℕ) (hm : (m : ℂ) + α + β + 2 = d) : d ≠ 0 :=
  hm ▸ hden m

/-- Derivative parameter-shift identity for classical Jacobi polynomials:
$(P_{n+1}^{(\alpha,\beta)})'(X) = \frac{n + \alpha + \beta + 2}{2} P_n^{(\alpha+1,\beta+1)}(X)$. -/
theorem derivative_jacobiPoly_succ (α β : ℂ) (n : ℕ) :
    (jacobiPoly ℂ α β (n + 1)).derivative =
      C (((n : ℂ) + α + β + 2) / 2) * jacobiPoly ℂ (α + 1) (β + 1) n := by
  let A : ℂ[X] := C (2 : ℂ)⁻¹ * (X - 1)
  have hAd : A.derivative = C (2 : ℂ)⁻¹ := by simp [A]
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  change (∑ j ∈ range (n + 2),
      C (Ring.choose (α + ((n + 1 : ℕ) : ℂ)) (n + 1 - j) *
        Ring.choose (((n + 1 : ℕ) : ℂ) + α + β + j) j) * A ^ j).derivative =
    C (((n : ℂ) + α + β + 2) / 2) * ∑ r ∈ range (n + 1),
      C (Ring.choose (α + 1 + (n : ℂ)) (n - r) *
        Ring.choose ((n : ℂ) + (α + 1) + (β + 1) + r) r) * A ^ r
  rw [sum_range_succ', derivative_add, pow_zero, mul_one, derivative_C, add_zero,
    derivative_sum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [derivative_C_mul, derivative_pow, hAd, Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel,
    show α + ((n + 1 : ℕ) : ℂ) = α + 1 + (n : ℂ) by push_cast; ring]
  have hch := succ_mul_choose_eq_sub (((n + 1 : ℕ) : ℂ) + α + β + ((r + 1 : ℕ) : ℂ)) r
  have harg1 : ((n + 1 : ℕ) : ℂ) + α + β + ((r + 1 : ℕ) : ℂ) - (r : ℂ) =
      (n : ℂ) + α + β + 2 := by push_cast; ring
  have harg2 : ((n + 1 : ℕ) : ℂ) + α + β + ((r + 1 : ℕ) : ℂ) =
      (n : ℂ) + (α + 1) + (β + 1) + (r : ℂ) := by push_cast; ring
  rw [harg1, harg2] at hch
  have hscalar : Ring.choose (α + 1 + (n : ℂ)) (n - r) *
      Ring.choose (((n + 1 : ℕ) : ℂ) + α + β + ((r + 1 : ℕ) : ℂ)) (r + 1) *
      (((r + 1 : ℕ) : ℂ) * (2 : ℂ)⁻¹) =
      (((n : ℂ) + α + β + 2) / 2) *
        (Ring.choose (α + 1 + (n : ℂ)) (n - r) *
          Ring.choose ((n : ℂ) + (α + 1) + (β + 1) + (r : ℂ)) r) := by
    rw [harg2, div_eq_mul_inv]
    push_cast at hch ⊢
    linear_combination (2 : ℂ)⁻¹ * Ring.choose (α + 1 + (n : ℂ)) (n - r) * hch
  have hscalar' := congrArg C hscalar
  simp only [map_mul] at hscalar' ⊢
  linear_combination A ^ r * hscalar'

/-- Monic rescaling factor converting $P_n^{(\alpha,\beta)}(X / 2)$ into the monic Jacobi
polynomial on $[-2, 2]$. -/
def monicJacobiScale (α β : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 4 / (α + β + 2)
  | n + 2 =>
    monicJacobiScale α β (n + 1) *
      (4 * ((n : ℂ) + 2) * ((n : ℂ) + α + β + 2) /
        ((2 * (n : ℂ) + α + β + 3) * (2 * (n : ℂ) + α + β + 4)))

theorem monicJacobiScale_shift (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    monicJacobiScale (α + 1) (β + 1) n =
      ((n : ℂ) + α + β + 2) / (4 * ((n : ℂ) + 1)) * monicJacobiScale α β (n + 1) := by
  induction n with
  | zero =>
    dsimp only [monicJacobiScale]
    have h0 : α + β + 2 ≠ 0 := hden_of_eq hden 0 (by push_cast; ring)
    push_cast
    field_simp [h0]
    ring
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [monicJacobiScale]
      have h0 : α + β + 2 ≠ 0 := hden_of_eq hden 0 (by push_cast; ring)
      have h1 : 2 * (0 : ℂ) + α + β + 3 ≠ 0 := hden_of_eq hden 1 (by push_cast; ring)
      have h2 : 2 * (0 : ℂ) + α + β + 4 ≠ 0 := hden_of_eq hden 2 (by push_cast; ring)
      have h2' : (α + 1) + (β + 1) + 2 ≠ 0 := hden_of_eq hden 2 (by push_cast; ring)
      push_cast
      field_simp [h0, h1, h2, h2']
      ring
    | succ r =>
      change monicJacobiScale (α + 1) (β + 1) (r + 1) *
          (4 * ((r : ℂ) + 2) * ((r : ℂ) + (α + 1) + (β + 1) + 2) /
            ((2 * (r : ℂ) + (α + 1) + (β + 1) + 3) *
              (2 * (r : ℂ) + (α + 1) + (β + 1) + 4))) =
        (((r + 1 + 1 : ℕ) : ℂ) + α + β + 2) / (4 * (((r + 1 + 1 : ℕ) : ℂ) + 1)) *
          (monicJacobiScale α β (r + 2) *
            (4 * (((r + 1 : ℕ) : ℂ) + 2) * (((r + 1 : ℕ) : ℂ) + α + β + 2) /
              ((2 * ((r + 1 : ℕ) : ℂ) + α + β + 3) *
                (2 * ((r + 1 : ℕ) : ℂ) + α + β + 4))))
      rw [ih]
      have hm1 : ((r : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
      have hm2 : ((r : ℂ) + 1 + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 2)
      have hd1 : 2 * (r : ℂ) + (α + 1) + (β + 1) + 3 ≠ 0 :=
        hden_of_eq hden (2 * r + 3) (by push_cast; ring)
      have hd2 : 2 * (r : ℂ) + (α + 1) + (β + 1) + 4 ≠ 0 :=
        hden_of_eq hden (2 * r + 4) (by push_cast; ring)
      have hd1' : 2 * ((r : ℂ) + 1) + α + β + 3 ≠ 0 :=
        hden_of_eq hden (2 * r + 3) (by push_cast; ring)
      have hd2' : 2 * ((r : ℂ) + 1) + α + β + 4 ≠ 0 :=
        hden_of_eq hden (2 * r + 4) (by push_cast; ring)
      push_cast
      field_simp [hm1, hm2, hd1, hd2, hd1', hd2']
      ring

theorem jacobiVerblunsky_two (α β : ℂ) :
    jacobiVerblunsky α β 2 = (β - α) / (α + β + 4) := by
  have h := jacobiVerblunsky_two_mul α β 1
  rw [Nat.cast_one, show 2 * (1 : ℂ) + α + β + 2 = α + β + 4 by ring] at h
  exact h

theorem jacobiVerblunsky_three (α β : ℂ) :
    jacobiVerblunsky α β 3 = -(α + β + 1) / (α + β + 5) := by
  have h := jacobiVerblunsky_two_mul_add_one α β 1
  rw [Nat.cast_one, show 2 * (1 : ℂ) + α + β + 3 = α + β + 5 by ring] at h
  exact h

theorem szegoRecB_jacobiVerblunsky (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    szegoRecB (jacobiVerblunsky α β) (n + 1) =
      2 * (β ^ 2 - α ^ 2) /
        ((2 * (n : ℂ) + α + β + 2) * (2 * (n : ℂ) + α + β + 4)) := by
  have hd0 : 2 * (n : ℂ) + α + β + 2 ≠ 0 :=
    hden_of_eq hden (2 * n) (by push_cast; ring)
  have hd1 : 2 * (n : ℂ) + α + β + 3 ≠ 0 :=
    hden_of_eq hden (2 * n + 1) (by push_cast; ring)
  have hd2 : 2 * (n : ℂ) + α + β + 4 ≠ 0 :=
    hden_of_eq hden (2 * n + 2) (by push_cast; ring)
  rw [szegoRecB_succ, show 2 * n + 2 = 2 * (n + 1) by omega,
    jacobiVerblunsky_two_mul α β (n + 1), jacobiVerblunsky_two_mul α β n,
    jacobiVerblunsky_two_mul_add_one α β n,
    show 2 * ((n + 1 : ℕ) : ℂ) + α + β + 2 = 2 * (n : ℂ) + α + β + 4 by push_cast; ring]
  field_simp [hd0, hd1, hd2]
  ring

theorem szegoRecTildeB_jacobiVerblunsky (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    szegoRecTildeB (jacobiVerblunsky α β) (n + 1) =
      szegoRecB (jacobiVerblunsky (α + 1) (β + 1)) (n + 1) := by
  have hden' : ∀ m : ℕ, (m : ℂ) + (α + 1) + (β + 1) + 2 ≠ 0 := fun m ↦
    hden_of_eq hden (m + 2) (by push_cast; ring)
  have hd4 : 2 * (n : ℂ) + α + β + 4 ≠ 0 :=
    hden_of_eq hden (2 * n + 2) (by push_cast; ring)
  have hd5 : 2 * (n : ℂ) + α + β + 5 ≠ 0 :=
    hden_of_eq hden (2 * n + 3) (by push_cast; ring)
  have hd6 : 2 * (n : ℂ) + α + β + 6 ≠ 0 :=
    hden_of_eq hden (2 * n + 4) (by push_cast; ring)
  rw [szegoRecB_jacobiVerblunsky (α + 1) (β + 1) n hden', szegoRecTildeB_def,
    show 2 * (n + 1) + 2 = 2 * (n + 2) by omega,
    jacobiVerblunsky_two_mul α β (n + 1), jacobiVerblunsky_two_mul α β (n + 2),
    jacobiVerblunsky_two_mul_add_one α β (n + 1),
    show 2 * ((n + 1 : ℕ) : ℂ) + α + β + 2 = 2 * (n : ℂ) + α + β + 4 by push_cast; ring,
    show 2 * ((n + 1 : ℕ) : ℂ) + α + β + 3 = 2 * (n : ℂ) + α + β + 5 by push_cast; ring,
    show 2 * ((n + 2 : ℕ) : ℂ) + α + β + 2 = 2 * (n : ℂ) + α + β + 6 by push_cast; ring,
    show 2 * (n : ℂ) + (α + 1) + (β + 1) + 2 = 2 * (n : ℂ) + α + β + 4 by ring,
    show 2 * (n : ℂ) + (α + 1) + (β + 1) + 4 = 2 * (n : ℂ) + α + β + 6 by ring]
  field_simp [hd4, hd5, hd6]
  ring

theorem szegoRecTildeU_jacobiVerblunsky (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    szegoRecTildeU (jacobiVerblunsky α β) (n + 1) =
      szegoRecU (jacobiVerblunsky (α + 1) (β + 1)) (n + 1) := by
  have hd3 : 2 * (n : ℂ) + α + β + 3 ≠ 0 :=
    hden_of_eq hden (2 * n + 1) (by push_cast; ring)
  have hd4 : 2 * (n : ℂ) + α + β + 4 ≠ 0 :=
    hden_of_eq hden (2 * n + 2) (by push_cast; ring)
  have hd5 : 2 * (n : ℂ) + α + β + 5 ≠ 0 :=
    hden_of_eq hden (2 * n + 3) (by push_cast; ring)
  cases n with
  | zero =>
    rw [szegoRecTildeU_def, szegoRecU_succ]
    change (1 + jacobiVerblunsky α β 1) * (1 - jacobiVerblunsky α β 3) *
        (1 - (jacobiVerblunsky α β 2) ^ 2) =
      (1 + jacobiVerblunsky (α + 1) (β + 1) 1) * (1 - (-1)) *
        (1 - (jacobiVerblunsky (α + 1) (β + 1) 0) ^ 2)
    rw [jacobiVerblunsky_one, jacobiVerblunsky_three, jacobiVerblunsky_two,
      jacobiVerblunsky_one (α + 1) (β + 1), jacobiVerblunsky_zero (α + 1) (β + 1),
      show (α + 1) + (β + 1) + 2 = α + β + 4 by ring,
      show (α + 1) + (β + 1) + 3 = α + β + 5 by ring]
    have h3 : α + β + 3 ≠ 0 := by simpa using hd3
    have h4 : α + β + 4 ≠ 0 := by simpa using hd4
    have h5 : α + β + 5 ≠ 0 := by simpa using hd5
    field_simp [h3, h4, h5]
    ring
  | succ m =>
    rw [szegoRecTildeU_def, szegoRecU_succ]
    have hverb1 : verblunskyExt (jacobiVerblunsky α β) (2 * (m + 1 + 1)) =
        jacobiVerblunsky α β (2 * (m + 1) + 1) := rfl
    have hverb2 : verblunskyExt (jacobiVerblunsky (α + 1) (β + 1)) (2 * (m + 1)) =
        jacobiVerblunsky (α + 1) (β + 1) (2 * m + 1) := rfl
    rw [hverb1, hverb2, show 2 * (m + 1 + 1) + 1 = 2 * (m + 2) + 1 by omega,
      jacobiVerblunsky_two_mul_add_one α β (m + 1),
      jacobiVerblunsky_two_mul_add_one α β (m + 2),
      jacobiVerblunsky_two_mul α β (m + 2),
      jacobiVerblunsky_two_mul_add_one (α + 1) (β + 1) (m + 1),
      jacobiVerblunsky_two_mul_add_one (α + 1) (β + 1) m,
      jacobiVerblunsky_two_mul (α + 1) (β + 1) (m + 1),
      show 2 * ((m + 2 : ℕ) : ℂ) + α + β + 3 = 2 * ((m + 1 : ℕ) : ℂ) + α + β + 5 by
        push_cast; ring,
      show 2 * ((m + 2 : ℕ) : ℂ) + α + β + 2 = 2 * ((m + 1 : ℕ) : ℂ) + α + β + 4 by
        push_cast; ring,
      show 2 * ((m + 1 : ℕ) : ℂ) + (α + 1) + (β + 1) + 3 =
        2 * ((m + 1 : ℕ) : ℂ) + α + β + 5 by push_cast; ring,
      show 2 * (m : ℂ) + (α + 1) + (β + 1) + 3 =
        2 * ((m + 1 : ℕ) : ℂ) + α + β + 3 by push_cast; ring,
      show 2 * ((m + 1 : ℕ) : ℂ) + (α + 1) + (β + 1) + 2 =
        2 * ((m + 1 : ℕ) : ℂ) + α + β + 4 by push_cast; ring]
    field_simp [hd3, hd4, hd5]
    ring

/-- The unsieved companion Szegő polynomials $Q_n(x; 1)$ at parameters $(\alpha, \beta)$ coincide
with the unsieved first-kind Szegő polynomials $P_n(x; 1)$ at shifted parameters
$(\alpha + 1, \beta + 1)$ (Proof of Lemma 5.1). -/
theorem sievedJacobiQ_one_eq_sievedJacobiP_shift (α β : ℂ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    ∀ n : ℕ, sievedJacobiQ α β 1 n = sievedJacobiP (α + 1) (β + 1) 1 n := by
  have hsv1 : sievedVerblunsky (jacobiVerblunsky α β) 1 = jacobiVerblunsky α β :=
    funext (sievedVerblunsky_one _)
  have hsv2 : sievedVerblunsky (jacobiVerblunsky (α + 1) (β + 1)) 1 =
      jacobiVerblunsky (α + 1) (β + 1) :=
    funext (sievedVerblunsky_one _)
  have h1 : sievedJacobiQ α β 1 1 = sievedJacobiP (α + 1) (β + 1) 1 1 := by
    rw [sievedJacobiQ_def, sievedSzegoQ_def, sievedJacobiP_def, sievedSzegoP_def,
      hsv1, hsv2, szegoQ_succ, szegoP_one, szegoP_one, szegoQ_zero, mul_one]
    change C ((1 - jacobiVerblunsky α β 1) / 2) * (X - C (2 * jacobiVerblunsky α β 0)) +
        C ((1 + jacobiVerblunsky α β 1) / 2) * (X + C (2 * jacobiVerblunsky α β 2)) =
      X - C (2 * jacobiVerblunsky (α + 1) (β + 1) 0)
    have hX : C ((1 - jacobiVerblunsky α β 1) / 2) + C ((1 + jacobiVerblunsky α β 1) / 2) = 1 := by
      rw [← map_add, ← map_one C]
      congr 1
      ring
    have hd0 : α + β + 2 ≠ 0 := hden_of_eq hden 0 (by push_cast; ring)
    have hd1 : α + β + 3 ≠ 0 := hden_of_eq hden 1 (by push_cast; ring)
    have hd2 : α + β + 4 ≠ 0 := hden_of_eq hden 2 (by push_cast; ring)
    have hC : C ((1 - jacobiVerblunsky α β 1) / 2) * C (2 * jacobiVerblunsky α β 0) -
        C ((1 + jacobiVerblunsky α β 1) / 2) * C (2 * jacobiVerblunsky α β 2) =
        C (2 * jacobiVerblunsky (α + 1) (β + 1) 0) := by
      rw [← map_mul, ← map_mul, ← map_sub]
      congr 1
      rw [jacobiVerblunsky_zero, jacobiVerblunsky_one, jacobiVerblunsky_two,
        jacobiVerblunsky_zero (α + 1) (β + 1),
        show (α + 1) + (β + 1) + 2 = α + β + 4 by ring]
      field_simp [hd0, hd1, hd2]
      ring
    linear_combination X * hX - hC
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · exact h1
    · have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      rw [sievedJacobiQ_def, sievedSzegoQ_def, sievedJacobiP_def, sievedSzegoP_def,
        hsv1, hsv2] at ih0 ih1 ⊢
      have hrecQ := szegoQ_three_term (jacobiVerblunsky α β) m
      have hrecP := szegoP_three_term (jacobiVerblunsky (α + 1) (β + 1)) m
      rw [ih0, ih1, szegoRecTildeB_jacobiVerblunsky α β m hden,
        szegoRecTildeU_jacobiVerblunsky α β m hden] at hrecQ
      linear_combination hrecQ - hrecP

/-- Identification of the unsieved first-kind polynomial $P_n(X; 1)$ with the monic rescaled
classical Jacobi polynomial $P_n^{(\alpha,\beta)}(X / 2)$ on $[-2, 2]$ (Proof of Lemma 5.1). -/
theorem sievedJacobiP_one_eq_monic_jacobiPoly (α β : ℂ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    ∀ n : ℕ,
      sievedJacobiP α β 1 n =
        C (monicJacobiScale α β n) * (jacobiPoly ℂ α β n).comp (C (1 / 2 : ℂ) * X) := by
  have hsv : sievedVerblunsky (jacobiVerblunsky α β) 1 = jacobiVerblunsky α β :=
    funext (sievedVerblunsky_one _)
  have hbase1 :
      sievedJacobiP α β 1 1 =
        C (monicJacobiScale α β 1) * (jacobiPoly ℂ α β 1).comp (C (1 / 2 : ℂ) * X) := by
    dsimp only [monicJacobiScale]
    rw [sievedJacobiP_def, sievedSzegoP_def, hsv, szegoP_one, jacobiVerblunsky_zero, jacobiPoly_one]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    have hd0 : α + β + 2 ≠ 0 := hden_of_eq hden 0 (by push_cast; ring)
    have hc1 : C (4 / (α + β + 2)) * (C ((α + β + 2) / 2) * (C (1 / 2 : ℂ) * X)) = X := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      have hscalar : 4 / (α + β + 2) * ((α + β + 2) / 2) * (1 / 2 : ℂ) = 1 := by
        field_simp [hd0]; ring
      rw [hscalar, map_one, one_mul]
    have hc2 : C (4 / (α + β + 2)) * C ((α - β) / 2) = -C (2 * ((β - α) / (α + β + 2))) := by
      rw [← map_mul, ← map_neg]; congr 1; field_simp [hd0]; ring
    rw [mul_add, hc1, hc2, sub_eq_add_neg]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [monicJacobiScale]
    · exact hbase1
    · have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      rw [sievedJacobiP_def, sievedSzegoP_def, hsv] at ih0 ih1 ⊢
      have hd0 : 2 * ((m : ℂ) + 1) + α + β ≠ 0 :=
        hden_of_eq hden (2 * m) (by push_cast; ring)
      have hd1 : 2 * ((m : ℂ) + 1) + α + β + 1 ≠ 0 :=
        hden_of_eq hden (2 * m + 1) (by push_cast; ring)
      have hd2 : 2 * ((m : ℂ) + 1) + α + β + 2 ≠ 0 :=
        hden_of_eq hden (2 * m + 2) (by push_cast; ring)
      have hrecP := szegoP_three_term (jacobiVerblunsky α β) m
      have hrecJ := congrArg (fun P : ℂ[X] ↦ C (2 * monicJacobiScale α β (m + 1)) *
        P.comp (C (1 / 2 : ℂ) * X)) (X_mul_jacobiPoly_succ ℂ α β m hd0 hd1 hd2)
      simp only [mul_comp, add_comp, C_comp, X_comp] at hrecJ
      have hLHS : C (2 * monicJacobiScale α β (m + 1)) *
          (C (1 / 2 : ℂ) * X * (jacobiPoly ℂ α β (m + 1)).comp (C (1 / 2 : ℂ) * X)) =
          X * (C (monicJacobiScale α β (m + 1)) *
            (jacobiPoly ℂ α β (m + 1)).comp (C (1 / 2 : ℂ) * X)) := by
        rw [show C (2 * monicJacobiScale α β (m + 1)) *
            (C (1 / 2 : ℂ) * X * (jacobiPoly ℂ α β (m + 1)).comp (C (1 / 2 : ℂ) * X)) =
            (C (2 * monicJacobiScale α β (m + 1)) * C (1 / 2 : ℂ)) *
              (X * (jacobiPoly ℂ α β (m + 1)).comp (C (1 / 2 : ℂ) * X)) by ring,
          ← map_mul, show 2 * monicJacobiScale α β (m + 1) * (1 / 2 : ℂ) =
            monicJacobiScale α β (m + 1) by ring]
        ring
      have hC2 : C (2 * monicJacobiScale α β (m + 1)) *
          C (2 * ((m : ℂ) + 2) * ((m : ℂ) + α + β + 2) /
            ((2 * ((m : ℂ) + 1) + α + β + 1) * (2 * ((m : ℂ) + 1) + α + β + 2))) =
          C (monicJacobiScale α β (m + 2)) := by
        rw [← map_mul]; congr 1
        change 2 * monicJacobiScale α β (m + 1) * _ =
          monicJacobiScale α β (m + 1) *
            (4 * ((m : ℂ) + 2) * ((m : ℂ) + α + β + 2) /
              ((2 * (m : ℂ) + α + β + 3) * (2 * (m : ℂ) + α + β + 4)))
        ring
      have hCB : C (2 * monicJacobiScale α β (m + 1)) *
          C ((β ^ 2 - α ^ 2) /
            ((2 * ((m : ℂ) + 1) + α + β) * (2 * ((m : ℂ) + 1) + α + β + 2))) =
          C (szegoRecB (jacobiVerblunsky α β) (m + 1)) * C (monicJacobiScale α β (m + 1)) := by
        rw [szegoRecB_jacobiVerblunsky α β m hden, ← map_mul, ← map_mul]; congr 1; ring
      have hCU : C (2 * monicJacobiScale α β (m + 1)) *
          C (2 * ((m : ℂ) + 1 + α) * ((m : ℂ) + 1 + β) /
            ((2 * ((m : ℂ) + 1) + α + β) * (2 * ((m : ℂ) + 1) + α + β + 1))) =
          C (szegoRecU (jacobiVerblunsky α β) (m + 1)) * C (monicJacobiScale α β m) := by
        rw [← map_mul, ← map_mul]; congr 1
        cases m with
        | zero =>
          dsimp only [monicJacobiScale]
          rw [szegoRecU_succ]
          simp only [mul_zero, zero_add, verblunskyExt_zero, jacobiVerblunsky_one,
            jacobiVerblunsky_zero, Nat.cast_zero]
          have h0 : α + β + 2 ≠ 0 := hden_of_eq hden 0 (by push_cast; ring)
          have h1 : α + β + 3 ≠ 0 := hden_of_eq hden 1 (by push_cast; ring)
          rw [show 2 * (1 : ℂ) + α + β = α + β + 2 by ring,
            show α + β + 2 + 1 = α + β + 3 by ring]
          field_simp [h0, h1]; ring
        | succ r =>
          change 2 * (monicJacobiScale α β (r + 1) *
              (4 * ((r : ℂ) + 2) * ((r : ℂ) + α + β + 2) /
                ((2 * (r : ℂ) + α + β + 3) * (2 * (r : ℂ) + α + β + 4)))) * _ =
            szegoRecU (jacobiVerblunsky α β) (r + 1 + 1) * monicJacobiScale α β (r + 1)
          rw [szegoRecU_succ,
            show verblunskyExt (jacobiVerblunsky α β) (2 * (r + 1)) =
              jacobiVerblunsky α β (2 * r + 1) by rfl,
            jacobiVerblunsky_two_mul_add_one α β (r + 1),
            jacobiVerblunsky_two_mul_add_one α β r,
            jacobiVerblunsky_two_mul α β (r + 1),
            show 2 * ((r + 1 : ℕ) : ℂ) + α + β + 3 = 2 * (r : ℂ) + α + β + 5 by push_cast; ring,
            show 2 * ((r + 1 : ℕ) : ℂ) + α + β + 2 = 2 * (r : ℂ) + α + β + 4 by push_cast; ring,
            show 2 * (((r + 1 : ℕ) : ℂ) + 1) + α + β = 2 * (r : ℂ) + α + β + 4 by push_cast; ring,
            show 2 * (r : ℂ) + α + β + 4 + 1 = 2 * (r : ℂ) + α + β + 5 by ring]
          have hr3 : 2 * (r : ℂ) + α + β + 3 ≠ 0 :=
            hden_of_eq hden (2 * r + 1) (by push_cast; ring)
          have hr4 : 2 * (r : ℂ) + α + β + 4 ≠ 0 :=
            hden_of_eq hden (2 * r + 2) (by push_cast; ring)
          have hr5 : 2 * (r : ℂ) + α + β + 5 ≠ 0 :=
            hden_of_eq hden (2 * r + 3) (by push_cast; ring)
          push_cast; field_simp [hr3, hr4, hr5]; ring
      rw [hLHS, mul_add, mul_add, ← mul_assoc (C (2 * _)), ← mul_assoc (C (2 * _)),
        ← mul_assoc (C (2 * _)), hC2, hCB, hCU,
        mul_assoc (C (szegoRecB (jacobiVerblunsky α β) (m + 1))),
        mul_assoc (C (szegoRecU (jacobiVerblunsky α β) (m + 1))), ← ih1, ← ih0] at hrecJ
      linear_combination hrecP - hrecJ.symm

/-- Identification of the unsieved companion polynomial $Q_n(X; 1)$ with the monic rescaled
classical Jacobi polynomial $P_n^{(\alpha+1,\beta+1)}(X / 2)$ on $[-2, 2]$ (Proof of Lemma 5.1). -/
theorem sievedJacobiQ_one_eq_monic_jacobiPoly (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    sievedJacobiQ α β 1 n =
      C (monicJacobiScale (α + 1) (β + 1) n) *
        (jacobiPoly ℂ (α + 1) (β + 1) n).comp (C (1 / 2 : ℂ) * X) := by
  have hden' : ∀ m : ℕ, (m : ℂ) + (α + 1) + (β + 1) + 2 ≠ 0 := fun m ↦
    hden_of_eq hden (m + 2) (by push_cast; ring)
  rw [sievedJacobiQ_one_eq_sievedJacobiP_shift α β hden n,
    sievedJacobiP_one_eq_monic_jacobiPoly (α + 1) (β + 1) hden' n]

/-- Polynomial derivative relation $(P_{n+1}(X; 1))' = (n + 1) Q_n(X; 1)$ underlying Eq. (5.6). -/
theorem derivative_sievedJacobiP_one_succ (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    (sievedJacobiP α β 1 (n + 1)).derivative =
      C ((n : ℂ) + 1) * sievedJacobiQ α β 1 n := by
  rw [sievedJacobiP_one_eq_monic_jacobiPoly α β hden (n + 1),
    sievedJacobiQ_one_eq_monic_jacobiPoly α β n hden, derivative_C_mul, derivative_comp,
    derivative_C_mul, derivative_X, mul_one, derivative_jacobiPoly_succ, mul_comp, C_comp,
    monicJacobiScale_shift α β n hden]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hscalar : C (monicJacobiScale α β (n + 1)) * C (((n : ℂ) + α + β + 2) / 2) *
      C (1 / 2 : ℂ) =
      C ((n : ℂ) + 1) * C (((n : ℂ) + α + β + 2) / (4 * ((n : ℂ) + 1)) *
        monicJacobiScale α β (n + 1)) := by
    simp only [← map_mul]
    congr 1
    field_simp [hn1]
    ring
  linear_combination ((jacobiPoly ℂ (α + 1) (β + 1) n).comp (C (1 / 2 : ℂ) * X)) * hscalar

/-- Rescaled Jacobi second-order differential equation on $[-2, 2]$ for the unsieved polynomial
$P_n(X; 1)$:
$(4 - X^2) P_n''(X; 1) + (2(\beta - \alpha) - (\alpha + \beta + 2) X) P_n'(X; 1) +
n(n + \alpha + \beta + 1) P_n(X; 1) = 0$. -/
theorem sievedJacobiP_one_ode (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    (C 4 - X ^ 2) * (sievedJacobiP α β 1 n).derivative.derivative +
      (C (2 * (β - α)) - C (α + β + 2) * X) * (sievedJacobiP α β 1 n).derivative +
      C ((n : ℂ) * ((n : ℂ) + α + β + 1)) * sievedJacobiP α β 1 n = 0 := by
  let J := jacobiPoly ℂ α β n
  have hP := sievedJacobiP_one_eq_monic_jacobiPoly α β hden n
  have hd1 : (J.comp (C (1 / 2 : ℂ) * X)).derivative =
      C (1 / 2 : ℂ) * J.derivative.comp (C (1 / 2 : ℂ) * X) := by
    rw [derivative_comp, derivative_C_mul, derivative_X, mul_one, mul_comm]
  have hd2 : (J.comp (C (1 / 2 : ℂ) * X)).derivative.derivative =
      C (1 / 4 : ℂ) * J.derivative.derivative.comp (C (1 / 2 : ℂ) * X) := by
    rw [hd1, derivative_C_mul, derivative_comp, derivative_C_mul, derivative_X, mul_one,
      ← mul_assoc, ← map_mul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 by norm_num]
  have hode := congrArg (fun P : ℂ[X] ↦ C (monicJacobiScale α β n) *
    P.comp (C (1 / 2 : ℂ) * X)) (jacobiPoly_ode ℂ α β n)
  simp only [add_comp, sub_comp, mul_comp, pow_comp, one_comp, X_comp, C_comp, zero_comp,
    mul_zero] at hode
  have h1 : (C 4 - X ^ 2) * C (1 / 4 : ℂ) = 1 - (C (1 / 2 : ℂ) * X) ^ 2 := by
    rw [mul_pow, ← map_pow, show (C 4 : ℂ[X]) = 4 by simpa using map_ofNat C 4,
      show (C (1 / 4 : ℂ) : ℂ[X]) = C ((1 / 2 : ℂ) ^ 2) by norm_num]
    have h4 : (4 : ℂ[X]) * C ((1 / 2 : ℂ) ^ 2) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    linear_combination h4
  have h2 : (C (2 * (β - α)) - C (α + β + 2) * X) * C (1 / 2 : ℂ) =
      C (β - α) - C (α + β + 2) * (C (1 / 2 : ℂ) * X) := by
    have hc : C (2 * (β - α)) * C (1 / 2 : ℂ) = C (β - α) := by
      rw [← map_mul]; congr 1; ring
    linear_combination hc
  rw [hP, derivative_C_mul, derivative_C_mul, hd2, hd1]
  linear_combination hode +
    (C (monicJacobiScale α β n) * J.derivative.derivative.comp (C (1 / 2 : ℂ) * X)) * h1 +
    (C (monicJacobiScale α β n) * J.derivative.comp (C (1 / 2 : ℂ) * X)) * h2

/-- Laurent-polynomial form of Eq. (5.6):
$z \partial_z P_{n+1}(x(z); 1) = (n + 1)(z - z^{-1}) Q_n(x(z); 1)$. -/
theorem laurentZDeriv_sievedJacobiP_one (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    laurentZDeriv (toSymLaurent (sievedJacobiP α β 1 (n + 1))) =
      LaurentPolynomial.C ((n : ℂ) + 1) * laurentPhi *
        toSymLaurent (sievedJacobiQ α β 1 n) := by
  rw [laurentZDeriv_toSymLaurent, derivative_sievedJacobiP_one_succ α β n hden,
    toSymLaurent_mul, toSymLaurent_C]
  ring

/-- Analytic derivative form of Eq. (5.6):
$z \partial_z P_{n+1}(z + z^{-1}; 1) = (n + 1)(z - z^{-1}) Q_n(z + z^{-1}; 1)$ for $z \ne 0$. -/
theorem z_mul_deriv_eval_sievedJacobiP_one (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (fun w ↦ (sievedJacobiP α β 1 (n + 1)).eval (w + w⁻¹)) z =
      ((n : ℂ) + 1) * (z - z⁻¹) * (sievedJacobiQ α β 1 n).eval (z + z⁻¹) := by
  have hev : (fun w ↦ (sievedJacobiP α β 1 (n + 1)).eval (w + w⁻¹)) =ᶠ[nhds z]
      laurentEval (toSymLaurent (sievedJacobiP α β 1 (n + 1))) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact (laurentEval_toSymLaurent _ hw).symm
  rw [hev.deriv_eq, z_mul_deriv_laurentEval _ hz, laurentZDeriv_sievedJacobiP_one α β n hden,
    laurentEval_mul _ _ hz, laurentEval_C_mul, laurentEval_laurentPhi,
    laurentEval_toSymLaurent _ hz]

/-- Cleared-denominator Laurent-polynomial form of the Jacobi differential equation in the circle
variable $z$ (`\label{DEP}`, Eq. (5.7)). -/
theorem laurentZDeriv_sq_sievedJacobiP_one (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) :
    let P := toSymLaurent (sievedJacobiP α β 1 n)
    laurentPhi * (laurentZDeriv (laurentZDeriv P) - laurentZDeriv P) +
      (LaurentPolynomial.C (α + β + 2) * LaurentPolynomial.T 1 +
        LaurentPolynomial.C (2 * (α - β)) +
        LaurentPolynomial.C (α + β) * LaurentPolynomial.T (-1)) * laurentZDeriv P =
      LaurentPolynomial.C ((n : ℂ) * ((n : ℂ) + α + β + 1)) * laurentPhi * P := by
  intro P
  let F := sievedJacobiP α β 1 n
  have h1 : laurentZDeriv P = laurentPhi * toSymLaurent F.derivative :=
    laurentZDeriv_toSymLaurent F
  have h2 : laurentZDeriv (laurentZDeriv P) =
      laurentX * toSymLaurent F.derivative +
        laurentPhi ^ 2 * toSymLaurent F.derivative.derivative := by
    rw [h1, laurentZDeriv_mul, laurentZDeriv_laurentPhi, laurentZDeriv_toSymLaurent]; ring
  have hode := congrArg toSymLaurent (sievedJacobiP_one_ode α β n hden)
  simp only [toSymLaurent_add, toSymLaurent_sub, toSymLaurent_mul, toSymLaurent_pow,
    toSymLaurent_C, toSymLaurent_X, toSymLaurent_zero] at hode
  have hsq : LaurentPolynomial.C 4 - laurentX ^ 2 = -laurentPhi ^ 2 := by
    linear_combination -(laurentX_sq_sub_four)
  rw [hsq] at hode
  have hlin : (laurentX - laurentPhi) +
      (LaurentPolynomial.C (α + β + 2) * LaurentPolynomial.T 1 +
        LaurentPolynomial.C (2 * (α - β)) +
        LaurentPolynomial.C (α + β) * LaurentPolynomial.T (-1)) =
      -(LaurentPolynomial.C (2 * (β - α)) - LaurentPolynomial.C (α + β + 2) * laurentX) := by
    rw [laurentX_def, laurentPhi_def,
      show (2 * (α - β) : ℂ) = (α - β) + (α - β) by ring,
      show (2 * (β - α) : ℂ) = -((α - β) + (α - β)) by ring,
      show (α + β + 2 : ℂ) = (α + β) + 1 + 1 by ring]
    simp only [map_add, map_sub, map_neg, map_one]; ring
  rw [h2, h1]; dsimp only [P]
  linear_combination -laurentPhi * hode + (laurentPhi * toSymLaurent F.derivative) * hlin

/-- Differential equation for the unsieved Jacobi polynomials $P_n(x(z); 1)$ in the circle
variable $z$ (`\label{DEP}`, Eq. (5.7)):
$z^2 \partial_z^2 P_n(x(z); 1) +
z \frac{(\alpha+\beta+2)z^2 + 2(\alpha-\beta)z + \alpha+\beta}{z^2 - 1} \partial_z P_n(x(z); 1)
= n(n + \alpha + \beta + 1) P_n(x(z); 1)$. -/
theorem sievedJacobiP_one_z_ode (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz2 : z ^ 2 - 1 ≠ 0) :
    z ^ 2 * deriv (deriv (fun w ↦ (sievedJacobiP α β 1 n).eval (w + w⁻¹))) z +
      z * (((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / (z ^ 2 - 1)) *
        deriv (fun w ↦ (sievedJacobiP α β 1 n).eval (w + w⁻¹)) z =
      (n : ℂ) * ((n : ℂ) + α + β + 1) * (sievedJacobiP α β 1 n).eval (z + z⁻¹) := by
  let P := toSymLaurent (sievedJacobiP α β 1 n)
  have hev : (fun w ↦ (sievedJacobiP α β 1 n).eval (w + w⁻¹)) =ᶠ[nhds z] laurentEval P := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact (laurentEval_toSymLaurent _ hw).symm
  have hev2 : deriv (fun w ↦ (sievedJacobiP α β 1 n).eval (w + w⁻¹)) =ᶠ[nhds z]
      deriv (laurentEval P) := hev.deriv
  rw [hev2.deriv_eq, hev.deriv_eq, z_sq_mul_deriv_deriv_laurentEval P hz,
    show z * (((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / (z ^ 2 - 1)) *
        deriv (laurentEval P) z =
      (((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / (z ^ 2 - 1)) *
        (z * deriv (laurentEval P) z) by ring,
    z_mul_deriv_laurentEval P hz, ← laurentEval_toSymLaurent _ hz]
  have hL := congrArg (fun q ↦ laurentEval q z) (laurentZDeriv_sq_sievedJacobiP_one α β n hden)
  simp only [laurentEval_add, laurentEval_mul _ _ hz, laurentEval_laurentPhi,
    laurentEval_C, laurentEval_T, zpow_one, zpow_neg_one] at hL
  have hphi : z - z⁻¹ = (z ^ 2 - 1) / z := by field_simp [hz]
  have hcoef : (α + β + 2) * z + 2 * (α - β) + (α + β) * z⁻¹ =
      ((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / z := by field_simp [hz]
  have hcancel : (z ^ 2 - 1) / z *
      (((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / (z ^ 2 - 1)) =
      ((α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β)) / z := by field_simp [hz, hz2]
  rw [hphi, hcoef] at hL
  apply mul_left_cancel₀ (div_ne_zero hz2 hz)
  linear_combination hL + laurentEval (laurentZDeriv P) z * hcancel

/-! ### Lemma 5.1: Unsieved Cherednik–Dunkl Eigenvalue Equation -/

/-- The circle inversion reflection operator $R_- f(z) = f(z^{-1})$ (`\label{KJop}`, Eq. (5.3)). -/
def reflInv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z⁻¹

theorem reflInv_def (f : ℂ → ℂ) (z : ℂ) : reflInv f z = f z⁻¹ := rfl

@[simp, grind =]
theorem reflInv_apply (f : ℂ → ℂ) (z : ℂ) : reflInv f z = f z⁻¹ :=
  rfl

/-- Rational coefficient $G(z) = \frac{z((\alpha+\beta+1)z + \alpha - \beta)}{1 - z^2}$ of the
unsieved Cherednik–Dunkl operator $\mathcal{K}$ (`\label{KJop}`, Eq. (5.3)). -/
def cherednikG (α β z : ℂ) : ℂ :=
  z * ((α + β + 1) * z + (α - β)) / (1 - z ^ 2)

theorem cherednikG_def (α β z : ℂ) :
    cherednikG α β z = z * ((α + β + 1) * z + (α - β)) / (1 - z ^ 2) := rfl

/-- The unsieved Cherednik–Dunkl differential-reflection operator
$\mathcal{K} = z \partial_z +
\frac{z((\alpha+\beta+1)z + \alpha - \beta)}{1 - z^2}(R_- - \mathcal{I})$
(`\label{KJop}`, Eq. (5.3)). -/
def cherednikOpK (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv f z + cherednikG α β z * (reflInv f z - f z)

theorem cherednikOpK_def (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    cherednikOpK α β f z = z * deriv f z + cherednikG α β z * (reflInv f z - f z) := rfl

/-- Eigenvalues $\mu_n = -n/2$ for even $n$ and $(n+1)/2 + \alpha + \beta + 1$ for odd $n$ of the
unsieved CMV Laurent polynomials $\psi_n(z; 1)$ (`\label{l_JOPUC}`, Eq. (5.5)). -/
def unsievedCmvEigenvalue (α β : ℂ) (n : ℕ) : ℂ :=
  if Even n then -(n : ℂ) / 2 else ((n : ℂ) + 1) / 2 + α + β + 1

theorem unsievedCmvEigenvalue_def (α β : ℂ) (n : ℕ) :
    unsievedCmvEigenvalue α β n =
      if Even n then -(n : ℂ) / 2 else ((n : ℂ) + 1) / 2 + α + β + 1 := rfl

@[simp, grind =]
theorem unsievedCmvEigenvalue_zero (α β : ℂ) :
    unsievedCmvEigenvalue α β 0 = 0 := by
  simp [unsievedCmvEigenvalue]

theorem unsievedCmvEigenvalue_two_mul (α β : ℂ) (m : ℕ) :
    unsievedCmvEigenvalue α β (2 * m) = -(m : ℂ) := by
  rw [unsievedCmvEigenvalue, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]
  push_cast; ring

theorem unsievedCmvEigenvalue_two_mul_add_one (α β : ℂ) (m : ℕ) :
    unsievedCmvEigenvalue α β (2 * m + 1) = (m : ℂ) + 1 + α + β + 1 := by
  have hnot : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  rw [unsievedCmvEigenvalue, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  push_cast; ring

private lemma cmvPsiFun_eq_laurentEval (a : ℕ → ℂ) (n : ℕ) :
    cmvPsiFun a n = laurentEval (cmvPsi a n) :=
  rfl

/-- **Lemma 5.1** (`\label{Lemma 1}`,
Eqs. (5.3)–(5.5)): the unsieved Jacobi CMV Laurent polynomials $\psi_n(z; 1)$ satisfy the
Cherednik–Dunkl eigenvalue equation $\mathcal{K} \psi_n(z; 1) = \mu_n \psi_n(z; 1)$. -/
theorem cherednikOpK_sievedJacobiPsiFun_one (α β : ℂ) (n : ℕ)
    (hden : ∀ m : ℕ, (m : ℂ) + α + β + 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) (hz2 : 1 - z ^ 2 ≠ 0) :
    cherednikOpK α β (sievedJacobiPsiFun α β 1 n) z =
      unsievedCmvEigenvalue α β n * sievedJacobiPsiFun α β 1 n z := by
  let a := jacobiVerblunsky α β
  have hsv1 : sievedVerblunsky a 1 = a := funext (sievedVerblunsky_one a)
  have hsv : sievedJacobiPsiFun α β 1 n = cmvPsiFun a n :=
    funext (sievedCmvPsiFun_one_left a n)
  have hC2 : (LaurentPolynomial.C 2 : LaurentPolynomial ℂ) = 1 + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  rw [hsv]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero =>
      have h0 : cmvPsiFun a 0 = fun _ ↦ 1 := funext (cmvPsiFun_zero _)
      simp [cherednikOpK, h0]
    | succ r =>
      rw [unsievedCmvEigenvalue_two_mul]
      let P := toSymLaurent (sievedJacobiP α β 1 (r + 1))
      let Q := toSymLaurent (sievedJacobiQ α β 1 r)
      have hP_eq : P = toSymLaurent (szegoP a (r + 1)) := by
        dsimp only [P, a]; rw [sievedJacobiP_def, sievedSzegoP_def, hsv1]
      have hQ_eq : Q = toSymLaurent (szegoQ a r) := by
        dsimp only [Q, a]; rw [sievedJacobiQ_def, sievedSzegoQ_def, hsv1]
      have hpsi : cmvPsi a (2 * (r + 1)) =
          LaurentPolynomial.C (1 / 2 : ℂ) *
            (LaurentPolynomial.C (1 - a (2 * r + 1)) * P -
              LaurentPolynomial.C (1 + a (2 * r + 1)) * laurentPhi * Q) := by
        rw [hP_eq, hQ_eq]; exact cmvPsi_even_eq_szego a r
      have hrel : laurentZDeriv P = LaurentPolynomial.C ((r : ℂ) + 1) * laurentPhi * Q :=
        laurentZDeriv_sievedJacobiP_one α β r hden
      have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hQ : laurentPhi * Q = LaurentPolynomial.C (((r : ℂ) + 1)⁻¹) * laurentZDeriv P := by
        rw [hrel, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr1, map_one, one_mul]
      have ha1 : a (2 * r + 1) = -(α + β + 1) / (2 * (r : ℂ) + α + β + 3) :=
        jacobiVerblunsky_two_mul_add_one α β r
      have hd1 : 2 * (r : ℂ) + α + β + 3 ≠ 0 :=
        hden_of_eq hden (2 * r + 1) (by push_cast; ring)
      have hratio : 1 - a (2 * r + 1) =
          (1 + a (2 * r + 1)) * (((r : ℂ) + 1)⁻¹ * ((r : ℂ) + 1 + α + β + 1)) := by
        rw [ha1]; field_simp [hd1, hr1]; ring
      have hpsiP : cmvPsi a (2 * (r + 1)) =
          LaurentPolynomial.C ((1 / 2 : ℂ) * (1 + a (2 * r + 1)) * ((r : ℂ) + 1)⁻¹) *
            (LaurentPolynomial.C ((r : ℂ) + 1 + α + β + 1) * P - laurentZDeriv P) := by
        rw [hpsi, mul_assoc (LaurentPolynomial.C (1 + a (2 * r + 1))), hQ, hratio]
        simp only [map_mul]; ring
      have hdiff : (cmvPsi a (2 * (r + 1))).invert - cmvPsi a (2 * (r + 1)) =
          LaurentPolynomial.C ((1 / 2 : ℂ) * (1 + a (2 * r + 1)) * ((r : ℂ) + 1)⁻¹) *
            (LaurentPolynomial.C 2 * laurentZDeriv P) := by
        have hinv : (laurentZDeriv P).invert = -laurentZDeriv P := by
          rw [hrel, map_mul, map_mul, LaurentPolynomial.invert_C, invert_laurentPhi,
            invert_toSymLaurent]; ring
        have hPinv : P.invert = P := invert_toSymLaurent _
        rw [hpsiP]
        simp only [map_mul, map_sub, LaurentPolynomial.invert_C, hPinv, hinv, hC2]; ring
      have hode := laurentZDeriv_sq_sievedJacobiP_one α β (r + 1) hden
      rw [cherednikOpK, reflInv_apply, cmvPsiFun_eq_laurentEval, z_mul_deriv_laurentEval _ hz,
        ← laurentEval_invert, ← laurentEval_sub, hdiff, hpsiP,
        laurentZDeriv_C_mul, laurentZDeriv_sub, laurentZDeriv_C_mul]
      set c := (1 / 2 : ℂ) * (1 + a (2 * r + 1)) * ((r : ℂ) + 1)⁻¹
      simp only [laurentEval_C_mul, laurentEval_sub]
      have hode_eval := congrArg (fun q ↦ laurentEval q z) hode
      simp only [laurentEval_add, laurentEval_sub, laurentEval_mul _ _ hz, laurentEval_laurentPhi,
        laurentEval_C, laurentEval_T, zpow_one, zpow_neg_one] at hode_eval
      rw [cherednikG]
      apply mul_left_cancel₀ hz2
      have hphi_eq : z * (z - z⁻¹) = -(1 - z ^ 2) := by field_simp [hz]; ring
      have hmid_eq : z * ((α + β + 2) * z + 2 * (α - β) + (α + β) * z⁻¹) =
          (α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β) := by field_simp [hz]
      have hG_eq : (1 - z ^ 2) * (z * ((α + β + 1) * z + (α - β)) / (1 - z ^ 2)) =
          z * ((α + β + 1) * z + (α - β)) := mul_div_cancel₀ _ hz2
      push_cast at hode_eval ⊢
      linear_combination
        c * z * hode_eval -
        c * (laurentEval (laurentZDeriv (laurentZDeriv P)) z -
          laurentEval (laurentZDeriv P) z -
          ((r : ℂ) + 1) * ((r : ℂ) + 1 + α + β + 1) * laurentEval P z) * hphi_eq -
        c * laurentEval (laurentZDeriv P) z * hmid_eq +
        c * 2 * laurentEval (laurentZDeriv P) z * hG_eq
  · rw [unsievedCmvEigenvalue_two_mul_add_one]
    let P := toSymLaurent (sievedJacobiP α β 1 (m + 1))
    let Q := toSymLaurent (sievedJacobiQ α β 1 m)
    have hP_eq : P = toSymLaurent (szegoP a (m + 1)) := by
      dsimp only [P, a]; rw [sievedJacobiP_def, sievedSzegoP_def, hsv1]
    have hQ_eq : Q = toSymLaurent (szegoQ a m) := by
      dsimp only [Q, a]; rw [sievedJacobiQ_def, sievedSzegoQ_def, hsv1]
    have hpsi : cmvPsi a (2 * m + 1) =
        LaurentPolynomial.C (1 / 2 : ℂ) * (P + laurentPhi * Q) := by
      rw [hP_eq, hQ_eq]; exact cmvPsi_odd_eq_szego a m
    have hrel : laurentZDeriv P = LaurentPolynomial.C ((m : ℂ) + 1) * laurentPhi * Q :=
      laurentZDeriv_sievedJacobiP_one α β m hden
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hQ : laurentPhi * Q = LaurentPolynomial.C (((m : ℂ) + 1)⁻¹) * laurentZDeriv P := by
      rw [hrel, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm1, map_one, one_mul]
    have hpsiP : cmvPsi a (2 * m + 1) =
        LaurentPolynomial.C ((1 / 2 : ℂ) * ((m : ℂ) + 1)⁻¹) *
          (LaurentPolynomial.C ((m : ℂ) + 1) * P + laurentZDeriv P) := by
      have h1 : LaurentPolynomial.C (((m : ℂ) + 1)⁻¹) * LaurentPolynomial.C ((m : ℂ) + 1) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hm1, map_one]
      rw [hpsi, hQ, map_mul]
      linear_combination -(LaurentPolynomial.C (1 / 2 : ℂ) * P) * h1
    have hdiff : (cmvPsi a (2 * m + 1)).invert - cmvPsi a (2 * m + 1) =
        LaurentPolynomial.C ((1 / 2 : ℂ) * ((m : ℂ) + 1)⁻¹) *
          (-(LaurentPolynomial.C 2 * laurentZDeriv P)) := by
      have hinv : (laurentZDeriv P).invert = -laurentZDeriv P := by
        rw [hrel, map_mul, map_mul, LaurentPolynomial.invert_C, invert_laurentPhi,
          invert_toSymLaurent]; ring
      have hPinv : P.invert = P := invert_toSymLaurent _
      rw [hpsiP]
      simp only [map_mul, map_add, LaurentPolynomial.invert_C, hPinv, hinv, hC2]; ring
    have hode := laurentZDeriv_sq_sievedJacobiP_one α β (m + 1) hden
    rw [cherednikOpK, reflInv_apply, cmvPsiFun_eq_laurentEval, z_mul_deriv_laurentEval _ hz,
      ← laurentEval_invert, ← laurentEval_sub, hdiff, hpsiP,
      laurentZDeriv_C_mul, laurentZDeriv_add, laurentZDeriv_C_mul]
    set c := (1 / 2 : ℂ) * ((m : ℂ) + 1)⁻¹
    simp only [laurentEval_C_mul, laurentEval_add, laurentEval_neg]
    have hode_eval := congrArg (fun q ↦ laurentEval q z) hode
    simp only [laurentEval_add, laurentEval_sub, laurentEval_mul _ _ hz, laurentEval_laurentPhi,
      laurentEval_C, laurentEval_T, zpow_one, zpow_neg_one] at hode_eval
    rw [cherednikG]
    apply mul_left_cancel₀ hz2
    have hphi_eq : z * (z - z⁻¹) = -(1 - z ^ 2) := by field_simp [hz]; ring
    have hmid_eq : z * ((α + β + 2) * z + 2 * (α - β) + (α + β) * z⁻¹) =
        (α + β + 2) * z ^ 2 + 2 * (α - β) * z + (α + β) := by field_simp [hz]
    have hG_eq : (1 - z ^ 2) * (z * ((α + β + 1) * z + (α - β)) / (1 - z ^ 2)) =
        z * ((α + β + 1) * z + (α - β)) := mul_div_cancel₀ _ hz2
    push_cast at hode_eval ⊢
    linear_combination
      -c * z * hode_eval +
      c * (laurentEval (laurentZDeriv (laurentZDeriv P)) z -
        laurentEval (laurentZDeriv P) z -
        ((m : ℂ) + 1) * ((m : ℂ) + 1 + α + β + 1) * laurentEval P z) * hphi_eq +
      c * laurentEval (laurentZDeriv P) z * hmid_eq +
      c * (-2 * laurentEval (laurentZDeriv P) z) * hG_eq

end Papers.arxiv_2507_03862
