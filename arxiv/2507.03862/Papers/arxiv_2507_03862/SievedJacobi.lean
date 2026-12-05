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

public import Papers.arxiv_2507_03862.SzegoLaurent

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sieved Jacobi OPUC, CMV Laurent Polynomials, and Sieved Jacobi OPRL

Formalizes Section 4 of Vinet and Zhedanov, *Eigenvalue equations for sieved polynomials or
proving Askey right again* (`arXiv:2507.03862`):

* **Section 4.1 (Sieved Jacobi OPUC and CMV Laurent polynomials)**: the Jacobi Verblunsky
  parameters $a_n$ (`jacobiVerblunsky`, Eq. (4.1)), the sieved Verblunsky
  parameters $a_n(N)$ (`sievedVerblunsky`, Eq. (4.2)), the sieved Jacobi unit
  circle weight $\rho(\theta; N)$ (`sievedJacobiWeight`, Eqs. (4.4) and (5.29)),
  the Ismail–Li sieved OPUC factorization $\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$
  (`sievedOpucPhi_eq`, `sievedJacobiPhi_eq`, Eq. (4.5)), and the parity
  factorization of the sieved CMV Laurent polynomials $\psi_{Nk+j}(z; N)$ in terms of
  $\psi_k(z^{\pm N}; 1)$ (`sievedCmvPsiFun_k_even`, `sievedCmvPsiFun_k_odd_N_even`,
  `sievedCmvPsiFun_k_odd_N_odd`, Eqs. (4.6)–(4.9)), together with
  the concrete counterexample `errata_eq_4_7_counterexample` documenting that the outer parity
  split in Eqs. (4.7)–(4.9) is by the quotient $k = n / N$ rather than $n$.
* **Section 4.2 (Sieved Jacobi OPRL)**: the sieved Jacobi polynomials of the first and second kind
  $P_n(x; N)$ and $Q_n(x; N)$ (`sievedJacobiP`, `sievedJacobiQ`, Eqs. (4.11)–(4.12)).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset Polynomial
open scoped LaurentPolynomial

/-! ### Section 4.1: Jacobi Verblunsky Parameters and Sieved OPUC -/

/-- The Jacobi Verblunsky parameters
$a_n = -\frac{\alpha + 1/2 + (-1)^{n+1}(\beta + 1/2)}{n + \alpha + \beta + 2}$
(`\label{an_sol}`, Eq. (4.1)). -/
def jacobiVerblunsky (α β : ℂ) (n : ℕ) : ℂ :=
  -(α + 1 / 2 + (-1 : ℂ) ^ (n + 1) * (β + 1 / 2)) / ((n : ℂ) + α + β + 2)

theorem jacobiVerblunsky_two_mul (α β : ℂ) (m : ℕ) :
    jacobiVerblunsky α β (2 * m) = (β - α) / (2 * (m : ℂ) + α + β + 2) := by
  rw [jacobiVerblunsky, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  push_cast
  ring

theorem jacobiVerblunsky_two_mul_add_one (α β : ℂ) (m : ℕ) :
    jacobiVerblunsky α β (2 * m + 1) = -(α + β + 1) / (2 * (m : ℂ) + α + β + 3) := by
  rw [jacobiVerblunsky, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq,
    one_pow, one_mul]
  push_cast
  ring

theorem jacobiVerblunsky_zero (α β : ℂ) :
    jacobiVerblunsky α β 0 = (β - α) / (α + β + 2) := by
  simpa using jacobiVerblunsky_two_mul α β 0

theorem jacobiVerblunsky_one (α β : ℂ) :
    jacobiVerblunsky α β 1 = -(α + β + 1) / (α + β + 3) := by
  simpa using jacobiVerblunsky_two_mul_add_one α β 0

/-- Sieved Verblunsky parameters $a_n(N) = a_{k-1}$ if $n = N k - 1$ and $0$ otherwise
(`\label{sieving}`, Eq. (4.2)). -/
def sievedVerblunsky (a : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if (n + 1) % N = 0 then a (n / N) else 0

theorem sievedVerblunsky_def (a : ℕ → ℂ) (N n : ℕ) :
    sievedVerblunsky a N n = if (n + 1) % N = 0 then a (n / N) else 0 := rfl

@[simp, grind =]
theorem sievedVerblunsky_one (a : ℕ → ℂ) (n : ℕ) :
    sievedVerblunsky a 1 n = a n := by
  simp [sievedVerblunsky, Nat.mod_one]

theorem sievedVerblunsky_mul_add_of_lt (a : ℕ → ℂ) {N : ℕ} (k : ℕ) {j : ℕ} (hj : j + 1 < N) :
    sievedVerblunsky a N (N * k + j) = 0 := by
  have hN : 0 < N := by omega
  have hmod : (N * k + j + 1) % N = j + 1 := by
    rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [sievedVerblunsky, hmod, ite_eq_right_iff.mpr fun h ↦ (by omega)]

theorem sievedVerblunsky_mul_add_pred (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    sievedVerblunsky a N (N * k + (N - 1)) = a k := by
  have hmod : (N * k + (N - 1) + 1) % N = 0 := by
    rw [add_assoc, Nat.sub_add_cancel hN, ← Nat.mul_succ, Nat.mul_mod_right]
  have hdiv : (N * k + (N - 1)) / N = k := by
    rw [Nat.mul_add_div hN, Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hN zero_lt_one)),
      add_zero]
  rw [sievedVerblunsky, ite_eq_left_iff.mpr fun h ↦ (h hmod).elim, hdiv]

theorem sievedVerblunsky_mul_sub_one (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    sievedVerblunsky a N (N * (k + 1) - 1) = a k := by
  have heq : N * (k + 1) - 1 = N * k + (N - 1) := by
    rw [Nat.mul_succ, Nat.add_sub_assoc hN]
  rw [heq, sievedVerblunsky_mul_add_pred a hN k]

/-- Sieved OPUC $\Phi_n(z; N)$ associated to a Verblunsky sequence $a$ (Section 4.1). -/
def sievedOpucPhi (a : ℕ → ℂ) (N n : ℕ) : ℂ[X] :=
  opucRecPhi (sievedVerblunsky a N) n

/-- Sieved Jacobi OPUC $\Phi_n(z; N)$ (`\label{ort_sJOPUC}`, Eqs. (4.3)–(4.5)). -/
def sievedJacobiPhi (α β : ℂ) (N n : ℕ) : ℂ[X] :=
  sievedOpucPhi (jacobiVerblunsky α β) N n

@[simp, grind =]
theorem sievedOpucPhi_one_left (a : ℕ → ℂ) (n : ℕ) :
    sievedOpucPhi a 1 n = opucRecPhi a n := by
  unfold sievedOpucPhi
  have h : sievedVerblunsky a 1 = a := funext (sievedVerblunsky_one a)
  rw [h]

@[simp, grind =]
theorem sievedJacobiPhi_one_left (α β : ℂ) (n : ℕ) :
    sievedJacobiPhi α β 1 n = opucRecPhi (jacobiVerblunsky α β) n :=
  sievedOpucPhi_one_left (jacobiVerblunsky α β) n

/-- The sieved Jacobi unit-circle weight
$\rho(\theta; N) = (1 - \cos N\theta)^{\alpha+1/2}(1 + \cos N\theta)^{\beta+1/2}$
(`\label{rho_N}`, Eqs. (4.4) and (5.29)). -/
def sievedJacobiWeight (α β : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2) * (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2)

theorem sievedJacobiWeight_def (α β : ℝ) (N : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N θ =
      (1 - Real.cos ((N : ℝ) * θ)) ^ (α + 1 / 2) * (1 + Real.cos ((N : ℝ) * θ)) ^ (β + 1 / 2) :=
  rfl

theorem sievedJacobiWeight_eq_one (α β : ℝ) (N : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N θ = sievedJacobiWeight α β 1 ((N : ℝ) * θ) := by
  simp [sievedJacobiWeight]

theorem sievedJacobiWeight_neg (α β : ℝ) (N : ℕ) (θ : ℝ) :
    sievedJacobiWeight α β N (-θ) = sievedJacobiWeight α β N θ := by
  simp [sievedJacobiWeight, mul_neg, Real.cos_neg]

theorem sievedJacobiWeight_nonneg (α β : ℝ) (N : ℕ) (θ : ℝ) :
    0 ≤ sievedJacobiWeight α β N θ := by
  refine mul_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg ?_ _)
  · linarith [Real.cos_le_one ((N : ℝ) * θ)]
  · linarith [Real.neg_one_le_cos ((N : ℝ) * θ)]

/-- Simultaneous Ismail–Li factorization of $\Phi_{Nk+j}(z; N)$ and $\Phi_{Nk+j}^*(z; N)$:
$\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$ and $\Phi_{Nk+j}^*(z; N) = \Phi_k^*(z^N; 1)$ for
$0 \le j < N$ (`\label{Phi(N)}`, Eq. (4.5)). -/
theorem sievedOpucPhi_and_star_eq (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) {j : ℕ}, j < N →
      sievedOpucPhi a N (N * k + j) = X ^ j * (opucRecPhi a k).comp (X ^ N) ∧
        opucRecPhiStar (sievedVerblunsky a N) (N * k + j) =
          (opucRecPhiStar a k).comp (X ^ N) := by
  have hinner : ∀ (k : ℕ),
      (sievedOpucPhi a N (N * k) = (opucRecPhi a k).comp (X ^ N) ∧
        opucRecPhiStar (sievedVerblunsky a N) (N * k) =
          (opucRecPhiStar a k).comp (X ^ N)) →
      ∀ {j : ℕ}, j < N →
        sievedOpucPhi a N (N * k + j) = X ^ j * (opucRecPhi a k).comp (X ^ N) ∧
          opucRecPhiStar (sievedVerblunsky a N) (N * k + j) =
            (opucRecPhiStar a k).comp (X ^ N) := by
    intro k hk0 j
    induction j with
    | zero =>
      intro _
      simpa using hk0
    | succ m ihm =>
      intro hm1
      rcases ihm (Nat.lt_of_succ_lt hm1) with ⟨ihPhi, ihStar⟩
      have ha0 : sievedVerblunsky a N (N * k + m) = 0 :=
        sievedVerblunsky_mul_add_of_lt a k hm1
      rw [show N * k + (m + 1) = (N * k + m) + 1 by omega]
      constructor
      · rw [sievedOpucPhi, opucRecPhi_succ, ha0, map_zero, zero_mul, sub_zero,
          ← sievedOpucPhi, ihPhi, pow_succ']
        ring
      · rw [opucRecPhiStar_succ, ha0, map_zero, zero_mul, zero_mul, sub_zero, ihStar]
  intro k
  induction k with
  | zero =>
    refine hinner 0 ?_
    simp [sievedOpucPhi]
  | succ m ihm =>
    refine hinner (m + 1) ?_
    have hpred : N - 1 < N := Nat.sub_lt hN zero_lt_one
    rcases ihm hpred with ⟨hPhi_pred, hStar_pred⟩
    have hstep : N * (m + 1) = (N * m + (N - 1)) + 1 := by
      rw [Nat.mul_succ, add_assoc, Nat.sub_add_cancel hN]
    have ha : sievedVerblunsky a N (N * m + (N - 1)) = a m :=
      sievedVerblunsky_mul_add_pred a hN m
    have hX : X * X ^ (N - 1) = (X ^ N : ℂ[X]) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    constructor
    · rw [hstep, sievedOpucPhi, opucRecPhi_succ, ← sievedOpucPhi, hPhi_pred, hStar_pred, ha,
        ← mul_assoc, hX, opucRecPhi_succ, sub_comp, mul_comp, mul_comp, X_comp, C_comp]
    · rw [hstep, opucRecPhiStar_succ, ← sievedOpucPhi, hPhi_pred, hStar_pred, ha,
        opucRecPhiStar_succ, sub_comp, mul_comp, mul_comp, X_comp, C_comp]
      linear_combination -(C (a m) * (opucRecPhi a m).comp (X ^ N)) * hX

/-- Ismail–Li factorization of the sieved OPUC:
$\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$ for $0 \le j < N$ (`\label{Phi(N)}`, Eq. (4.5)). -/
theorem sievedOpucPhi_eq (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) {j : ℕ} (hj : j < N) :
    sievedOpucPhi a N (N * k + j) = X ^ j * (opucRecPhi a k).comp (X ^ N) :=
  (sievedOpucPhi_and_star_eq a hN k hj).1

/-- Ismail–Li factorization of the sieved Jacobi OPUC:
$\Phi_{Nk+j}(z; N) = z^j \Phi_k(z^N; 1)$ for $0 \le j < N$ (`\label{Phi(N)}`, Eq. (4.5)). -/
theorem sievedJacobiPhi_eq (α β : ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) {j : ℕ} (hj : j < N) :
    sievedJacobiPhi α β N (N * k + j) = X ^ j * (sievedJacobiPhi α β 1 k).comp (X ^ N) := by
  rw [sievedJacobiPhi, sievedJacobiPhi_one_left, sievedOpucPhi_eq _ hN k hj]

theorem eval_sievedOpucPhi_eq (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) {j : ℕ} (hj : j < N)
    (z : ℂ) :
    (sievedOpucPhi a N (N * k + j)).eval z = z ^ j * (opucRecPhi a k).eval (z ^ N) := by
  rw [sievedOpucPhi_eq a hN k hj, eval_mul, eval_pow, eval_X, eval_comp, eval_pow, eval_X]

theorem eval_sievedJacobiPhi_eq (α β : ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) {j : ℕ} (hj : j < N)
    (z : ℂ) :
    (sievedJacobiPhi α β N (N * k + j)).eval z =
      z ^ j * (sievedJacobiPhi α β 1 k).eval (z ^ N) := by
  rw [sievedJacobiPhi, sievedJacobiPhi_one_left, eval_sievedOpucPhi_eq _ hN k hj]

/-! ### Sieved CMV Laurent Polynomials and Parity Factorizations -/

/-- Sieved CMV Laurent polynomials $\psi_n(z; N)$ for a general Verblunsky sequence $a$
(`\label{sieved_psi}`, Eq. (4.6)). -/
def sievedCmvPsi (a : ℕ → ℂ) (N n : ℕ) : LaurentPolynomial ℂ :=
  cmvPsi (sievedVerblunsky a N) n

/-- Complex evaluation $\psi_n(z; N)$ of the sieved CMV Laurent polynomials
(`\label{sieved_psi}`, Eq. (4.6)). -/
def sievedCmvPsiFun (a : ℕ → ℂ) (N n : ℕ) (z : ℂ) : ℂ :=
  cmvPsiFun (sievedVerblunsky a N) n z

theorem sievedCmvPsiFun_def (a : ℕ → ℂ) (N n : ℕ) (z : ℂ) :
    sievedCmvPsiFun a N n z = cmvPsiFun (sievedVerblunsky a N) n z := rfl

/-- Sieved Jacobi CMV Laurent polynomials $\psi_n(z; N) \in \mathbb{C}[T; T^{-1}]$
(`\label{sieved_psi}`, Eq. (4.6)). -/
def sievedJacobiPsi (α β : ℂ) (N n : ℕ) : LaurentPolynomial ℂ :=
  sievedCmvPsi (jacobiVerblunsky α β) N n

/-- Complex evaluation $\psi_n(z; N)$ of the sieved Jacobi CMV Laurent polynomials
(`\label{sieved_psi}`, Eq. (4.6)). -/
def sievedJacobiPsiFun (α β : ℂ) (N n : ℕ) (z : ℂ) : ℂ :=
  sievedCmvPsiFun (jacobiVerblunsky α β) N n z

theorem sievedJacobiPsiFun_def (α β : ℂ) (N n : ℕ) (z : ℂ) :
    sievedJacobiPsiFun α β N n z = sievedCmvPsiFun (jacobiVerblunsky α β) N n z := rfl

theorem sievedJacobiPsiFun_eq_def (α β : ℂ) (N n : ℕ) :
    sievedJacobiPsiFun α β N n = sievedCmvPsiFun (jacobiVerblunsky α β) N n := rfl

@[simp, grind =]
theorem sievedCmvPsi_one_left (a : ℕ → ℂ) (n : ℕ) :
    sievedCmvPsi a 1 n = cmvPsi a n := by
  unfold sievedCmvPsi
  have h : sievedVerblunsky a 1 = a := funext (sievedVerblunsky_one a)
  rw [h]

@[simp, grind =]
theorem sievedCmvPsiFun_one_left (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    sievedCmvPsiFun a 1 n z = cmvPsiFun a n z := by
  rw [sievedCmvPsiFun, cmvPsiFun_def, cmvPsiFun_def, ← sievedCmvPsi, sievedCmvPsi_one_left]

@[simp, grind =]
theorem sievedJacobiPsiFun_zero (α β : ℂ) (N : ℕ) (z : ℂ) :
    sievedJacobiPsiFun α β N 0 z = 1 := by
  simp [sievedJacobiPsiFun, sievedCmvPsiFun]

/-- Pointwise definition $\psi_{2n}(z; N) = z^n \Phi_{2n}(z^{-1}; N)$ (`\label{sieved_psi}`,
Eq. (4.6a)). -/
theorem sievedJacobiPsiFun_two_mul (α β : ℂ) (N n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sievedJacobiPsiFun α β N (2 * n) z =
      z ^ n * (sievedJacobiPhi α β N (2 * n)).eval z⁻¹ :=
  cmvPsiFun_two_mul (sievedVerblunsky (jacobiVerblunsky α β) N) n hz

/-- Pointwise definition $\psi_{2n+1}(z; N) = z^{-n} \Phi_{2n+1}(z; N)$ (`\label{sieved_psi}`,
Eq. (4.6b)). -/
theorem sievedJacobiPsiFun_two_mul_add_one (α β : ℂ) (N n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sievedJacobiPsiFun α β N (2 * n + 1) z =
      z ^ (-(n : ℤ)) * (sievedJacobiPhi α β N (2 * n + 1)).eval z :=
  cmvPsiFun_two_mul_add_one (sievedVerblunsky (jacobiVerblunsky α β) N) n hz

/-- Factorization of $\psi_{Nk+j}(z; N)$ when $k$ is even (`\label{psi-psi_n_even}`, Eq. (4.7);
note that the outer parity condition is $k$ even rather than $n$ even):
$\psi_{Nk+j}(z; N) = z^{-j/2} \psi_k(z^N; 1)$ for $j$ even and
$z^{(j+1)/2} \psi_k(z^{-N}; 1)$ for $j$ odd. -/
theorem sievedCmvPsiFun_k_even (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) {k j : ℕ}
    (hk : Even k) (hj : j < N) {z : ℂ} (hz : z ≠ 0) :
    sievedCmvPsiFun a N (N * k + j) z =
      if Even j then
        z ^ (-((j / 2 : ℕ) : ℤ)) * cmvPsiFun a k (z ^ N)
      else
        z ^ (((j + 1) / 2 : ℕ) : ℤ) * cmvPsiFun a k ((z ^ N)⁻¹) := by
  rcases hk with ⟨r, rfl⟩
  have hkr : r + r = 2 * r := by omega
  rw [hkr]
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  by_cases hje : Even j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hje).elim]
    rcases hje with ⟨s, rfl⟩
    have hjs : s + s = 2 * s := by omega
    rw [hjs] at hj ⊢
    have hindex : N * (2 * r) + 2 * s = 2 * (N * r + s) := by ring
    rw [hindex, sievedCmvPsiFun, cmvPsiFun_two_mul _ (N * r + s) hz, ← hindex, ← sievedOpucPhi,
      eval_sievedOpucPhi_eq a hN (2 * r) hj z⁻¹, cmvPsiFun_two_mul a r hzN,
      Nat.mul_div_right s two_pos, ← inv_pow z N, ← zpow_natCast z (N * r + s),
      ← zpow_natCast z⁻¹ (2 * s), inv_zpow, ← zpow_neg, ← zpow_natCast (z ^ N) r,
      ← zpow_natCast z N, ← zpow_mul]
    rw [← mul_assoc, ← zpow_add₀ hz, ← mul_assoc, ← zpow_add₀ hz]
    congr 2
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hje h).elim]
    rcases Nat.not_even_iff_odd.mp hje with ⟨s, rfl⟩
    have hindex : N * (2 * r) + (2 * s + 1) = 2 * (N * r + s) + 1 := by ring
    have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
    rw [hindex, sievedCmvPsiFun, cmvPsiFun_two_mul_add_one _ (N * r + s) hz, ← hindex,
      ← sievedOpucPhi, eval_sievedOpucPhi_eq a hN (2 * r) hj z,
      cmvPsiFun_two_mul a r (inv_ne_zero hzN), inv_inv, hdiv,
      ← zpow_natCast z (2 * s + 1),
      ← zpow_natCast (z ^ N)⁻¹ r, inv_zpow, ← zpow_neg, ← zpow_natCast z N, ← zpow_mul]
    rw [← mul_assoc, ← zpow_add₀ hz, ← mul_assoc, ← zpow_add₀ hz]
    congr 2
    push_cast
    ring

/-- Factorization of $\psi_{Nk+j}(z; N)$ when $k$ is odd and $n = N k + j$ is even (covering the
$j$-even branch of Eq. (4.8) `\label{psi-psi_n_odd_N_even}` for even $N$ and the $j$-odd branch of
Eq. (4.9) `\label{psi-psi_n_odd_N_odd}` for odd $N$):
$\psi_{Nk+j}(z; N) = z^{(N-j)/2} \psi_k(z^{-N}; 1)$. -/
theorem sievedCmvPsiFun_k_odd_n_even (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) {k j : ℕ}
    (hk : Odd k) (hj : j < N) (hne : Even (N * k + j)) {z : ℂ} (hz : z ≠ 0) :
    sievedCmvPsiFun a N (N * k + j) z =
      z ^ (((N - j) / 2 : ℕ) : ℤ) * cmvPsiFun a k ((z ^ N)⁻¹) := by
  rcases hk with ⟨r, rfl⟩
  rcases hne with ⟨m, hm⟩
  have h2m : N * (2 * r + 1) + j = 2 * m := by omega
  have hlin : 2 * ((N : ℤ) * (r : ℤ)) + (N : ℤ) + (j : ℤ) = 2 * (m : ℤ) := by
    calc 2 * ((N : ℤ) * (r : ℤ)) + (N : ℤ) + (j : ℤ)
        = ((N * (2 * r + 1) + j : ℕ) : ℤ) := by push_cast; ring
      _ = 2 * (m : ℤ) := by rw [h2m]; push_cast; ring
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hpow : ((z ^ N)⁻¹) ^ (-(r : ℤ)) = z ^ ((N : ℤ) * (r : ℤ)) := by
    rw [inv_zpow, zpow_neg, inv_inv, ← zpow_natCast z N, ← zpow_mul]
  rw [h2m, sievedCmvPsiFun, cmvPsiFun_two_mul _ m hz, ← h2m, ← sievedOpucPhi,
    eval_sievedOpucPhi_eq a hN (2 * r + 1) hj z⁻¹,
    cmvPsiFun_two_mul_add_one a r (inv_ne_zero hzN), hpow, inv_pow z N,
    ← zpow_natCast z m, ← zpow_natCast z⁻¹ j, inv_zpow, ← zpow_neg,
    ← mul_assoc, ← zpow_add₀ hz, ← mul_assoc, ← zpow_add₀ hz]
  congr 2
  omega

/-- Factorization of $\psi_{Nk+j}(z; N)$ when $k$ is odd and $n = N k + j$ is odd (covering the
$j$-odd branch of Eq. (4.8) `\label{psi-psi_n_odd_N_even}` for even $N$ and the $j$-even branch of
Eq. (4.9) `\label{psi-psi_n_odd_N_odd}` for odd $N$):
$\psi_{Nk+j}(z; N) = z^{(-N+j+1)/2} \psi_k(z^N; 1)$. -/
theorem sievedCmvPsiFun_k_odd_n_odd (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) {k j : ℕ}
    (hk : Odd k) (hj : j < N) (hno : Odd (N * k + j)) {z : ℂ} (hz : z ≠ 0) :
    sievedCmvPsiFun a N (N * k + j) z =
      z ^ ((-(N : ℤ) + (j : ℤ) + 1) / 2) * cmvPsiFun a k (z ^ N) := by
  rcases hk with ⟨r, rfl⟩
  rcases hno with ⟨m, hm⟩
  have hlin : 2 * ((N : ℤ) * (r : ℤ)) + (N : ℤ) + (j : ℤ) = 2 * (m : ℤ) + 1 := by
    calc 2 * ((N : ℤ) * (r : ℤ)) + (N : ℤ) + (j : ℤ)
        = ((N * (2 * r + 1) + j : ℕ) : ℤ) := by push_cast; ring
      _ = 2 * (m : ℤ) + 1 := by rw [hm]; push_cast; ring
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hpow : (z ^ N) ^ (-(r : ℤ)) = z ^ (-((N : ℤ) * (r : ℤ))) := by
    rw [← zpow_natCast z N, ← zpow_mul, mul_neg]
  rw [hm, sievedCmvPsiFun, cmvPsiFun_two_mul_add_one _ m hz, ← hm, ← sievedOpucPhi,
    eval_sievedOpucPhi_eq a hN (2 * r + 1) hj z, cmvPsiFun_two_mul_add_one a r hzN,
    hpow, ← zpow_natCast z j,
    ← mul_assoc, ← zpow_add₀ hz, ← mul_assoc, ← zpow_add₀ hz]
  congr 2
  omega

/-- Combined factorization of $\psi_{Nk+j}(z; N)$ when $k$ is odd and $N$ is even
(`\label{psi-psi_n_odd_N_even}`, Eq. (4.8)). -/
theorem sievedCmvPsiFun_k_odd_N_even (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (hNe : Even N) {k j : ℕ}
    (hk : Odd k) (hj : j < N) {z : ℂ} (hz : z ≠ 0) :
    sievedCmvPsiFun a N (N * k + j) z =
      if Even j then
        z ^ (((N - j) / 2 : ℕ) : ℤ) * cmvPsiFun a k ((z ^ N)⁻¹)
      else
        z ^ ((-(N : ℤ) + (j : ℤ) + 1) / 2) * cmvPsiFun a k (z ^ N) := by
  by_cases hje : Even j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hje).elim]
    exact sievedCmvPsiFun_k_odd_n_even a hN hk hj ((hNe.mul_right k).add hje) hz
  · rw [ite_eq_right_iff.mpr fun h ↦ (hje h).elim]
    have hjo : Odd j := Nat.not_even_iff_odd.mp hje
    exact sievedCmvPsiFun_k_odd_n_odd a hN hk hj ((hNe.mul_right k).add_odd hjo) hz

/-- Combined factorization of $\psi_{Nk+j}(z; N)$ when $k$ is odd and $N$ is odd
(`\label{psi-psi_n_odd_N_odd}`, Eq. (4.9)). -/
theorem sievedCmvPsiFun_k_odd_N_odd (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (hNo : Odd N) {k j : ℕ}
    (hk : Odd k) (hj : j < N) {z : ℂ} (hz : z ≠ 0) :
    sievedCmvPsiFun a N (N * k + j) z =
      if Even j then
        z ^ ((-(N : ℤ) + (j : ℤ) + 1) / 2) * cmvPsiFun a k (z ^ N)
      else
        z ^ (((N - j) / 2 : ℕ) : ℤ) * cmvPsiFun a k ((z ^ N)⁻¹) := by
  by_cases hje : Even j
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hje).elim]
    exact sievedCmvPsiFun_k_odd_n_odd a hN hk hj ((hNo.mul hk).add_even hje) hz
  · rw [ite_eq_right_iff.mpr fun h ↦ (hje h).elim]
    have hjo : Odd j := Nat.not_even_iff_odd.mp hje
    exact sievedCmvPsiFun_k_odd_n_even a hN hk hj ((hNo.mul hk).add_odd hjo) hz

/-- Concrete counterexample to the literal prose condition "$n$ is even" in Eq. (4.7): at $N =
2, k = 1, j = 0, n = N k + j = 2$ (where $n = 2$ and $j = 0$
are even while $k = 1$ is odd) and $\alpha = \beta = 0, z = 2$, $\psi_2(2; 2) = 1/2$ (matching
Eq. (4.8) for $k$ odd, $N$ even, $j$ even), whereas the $j$-even formula of Eq. (4.7) evaluates to
$2^0 \psi_1(2^2; 1) = 4 \ne 1/2$. -/
theorem errata_eq_4_7_counterexample :
    sievedJacobiPsiFun 0 0 2 2 2 = 1 / 2 ∧
      (2 : ℂ) ^ (-((0 / 2 : ℕ) : ℤ)) * sievedJacobiPsiFun 0 0 1 1 ((2 : ℂ) ^ 2) = 4 ∧
      sievedJacobiPsiFun 0 0 2 2 2 ≠
        (2 : ℂ) ^ (-((0 / 2 : ℕ) : ℤ)) * sievedJacobiPsiFun 0 0 1 1 ((2 : ℂ) ^ 2) := by
  have h1 : sievedJacobiPsiFun 0 0 1 1 ((2 : ℂ) ^ 2) = 4 := by
    rw [sievedJacobiPsiFun, sievedCmvPsiFun_one_left, cmvPsiFun_def, cmvPsi_one, laurentEval_sub,
      laurentEval_T, laurentEval_C, jacobiVerblunsky_zero]
    norm_num
  have h2 : sievedJacobiPsiFun 0 0 2 2 2 = 1 / 2 := by
    have h := sievedCmvPsiFun_k_odd_n_even (jacobiVerblunsky 0 0) (by decide : 0 < 2)
      odd_one (by decide : 0 < 2) (by decide : Even (2 * 1 + 0)) (by norm_num : (2 : ℂ) ≠ 0)
    rw [sievedJacobiPsiFun, show (2 : ℕ) = 2 * 1 + 0 by rfl, h, cmvPsiFun_def, cmvPsi_one,
      laurentEval_sub, laurentEval_T, laurentEval_C, jacobiVerblunsky_zero]
    norm_num
  refine ⟨h2, by rw [h1]; norm_num, ?_⟩
  rw [h2, h1]
  norm_num

/-! ### Section 4.2: Sieved Jacobi Orthogonal Polynomials on the Real Line -/

/-- Sieved Szegő polynomials of the first kind $P_n(x; N)$ for a Verblunsky sequence $a$
(`\label{P_sieved}`, Eq. (4.11)). -/
def sievedSzegoP (a : ℕ → ℂ) (N n : ℕ) : ℂ[X] :=
  szegoP (sievedVerblunsky a N) n

theorem sievedSzegoP_def (a : ℕ → ℂ) (N n : ℕ) :
    sievedSzegoP a N n = szegoP (sievedVerblunsky a N) n := rfl

/-- Sieved Szegő polynomials of the second kind $Q_n(x; N)$ for a Verblunsky sequence $a$
(`\label{Q_sieved}`, Eq. (4.12)). -/
def sievedSzegoQ (a : ℕ → ℂ) (N n : ℕ) : ℂ[X] :=
  szegoQ (sievedVerblunsky a N) n

theorem sievedSzegoQ_def (a : ℕ → ℂ) (N n : ℕ) :
    sievedSzegoQ a N n = szegoQ (sievedVerblunsky a N) n := rfl

/-- Sieved Jacobi polynomials of the first kind $P_n(x; N) \in \mathbb{C}[X]$
(`\label{P_sieved}`, Eq. (4.11)). -/
def sievedJacobiP (α β : ℂ) (N n : ℕ) : ℂ[X] :=
  sievedSzegoP (jacobiVerblunsky α β) N n

theorem sievedJacobiP_def (α β : ℂ) (N n : ℕ) :
    sievedJacobiP α β N n = sievedSzegoP (jacobiVerblunsky α β) N n := rfl

theorem sievedJacobiP_eq_szegoP (α β : ℂ) (N n : ℕ) :
    sievedJacobiP α β N n = szegoP (sievedVerblunsky (jacobiVerblunsky α β) N) n := rfl

/-- Sieved Jacobi polynomials of the second kind $Q_n(x; N) \in \mathbb{C}[X]$
(`\label{Q_sieved}`, Eq. (4.12)). -/
def sievedJacobiQ (α β : ℂ) (N n : ℕ) : ℂ[X] :=
  sievedSzegoQ (jacobiVerblunsky α β) N n

theorem sievedJacobiQ_def (α β : ℂ) (N n : ℕ) :
    sievedJacobiQ α β N n = sievedSzegoQ (jacobiVerblunsky α β) N n := rfl

theorem sievedJacobiQ_eq_szegoQ (α β : ℂ) (N n : ℕ) :
    sievedJacobiQ α β N n = szegoQ (sievedVerblunsky (jacobiVerblunsky α β) N) n := rfl

@[simp, grind =]
theorem sievedJacobiP_zero (α β : ℂ) (N : ℕ) : sievedJacobiP α β N 0 = 1 :=
  rfl

@[simp, grind =]
theorem sievedJacobiQ_zero (α β : ℂ) (N : ℕ) : sievedJacobiQ α β N 0 = 1 :=
  rfl

/-- Representation of $P_{n+1}(x(z); N)$ in terms of $\psi_{2n+2}(z; N)$ and $\psi_{2n+1}(z; N)$
(`\label{P_sieved}`, Eq. (4.11)). -/
theorem sievedJacobiP_eq_sievedJacobiPsi (α β : ℂ) (N n : ℕ) :
    toSymLaurent (sievedJacobiP α β N (n + 1)) =
      sievedJacobiPsi α β N (2 * (n + 1)) +
        LaurentPolynomial.C (1 + sievedVerblunsky (jacobiVerblunsky α β) N (2 * n + 1)) *
          sievedJacobiPsi α β N (2 * n + 1) :=
  szegoP_eq_cmvPsi (sievedVerblunsky (jacobiVerblunsky α β) N) n

/-- Representation of $(z - z^{-1}) Q_n(x(z); N)$ in terms of $\psi_{2n+2}(z; N)$ and
$\psi_{2n+1}(z; N)$ (`\label{Q_sieved}`, Eq. (4.12)). -/
theorem sievedJacobiQ_eq_sievedJacobiPsi (α β : ℂ) (N n : ℕ) :
    laurentPhi * toSymLaurent (sievedJacobiQ α β N n) =
      -sievedJacobiPsi α β N (2 * (n + 1)) +
        LaurentPolynomial.C (1 - sievedVerblunsky (jacobiVerblunsky α β) N (2 * n + 1)) *
          sievedJacobiPsi α β N (2 * n + 1) :=
  szegoQ_eq_cmvPsi (sievedVerblunsky (jacobiVerblunsky α β) N) n

/-- Pointwise form of Eq. (4.11):
$P_{n+1}(z + z^{-1}; N) = \psi_{2n+2}(z; N) + (1 + a_{2n+1}(N)) \psi_{2n+1}(z; N)$. -/
theorem eval_sievedJacobiP_eq_sievedJacobiPsiFun (α β : ℂ) (N n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (sievedJacobiP α β N (n + 1)).eval (z + z⁻¹) =
      sievedJacobiPsiFun α β N (2 * (n + 1)) z +
        (1 + sievedVerblunsky (jacobiVerblunsky α β) N (2 * n + 1)) *
          sievedJacobiPsiFun α β N (2 * n + 1) z :=
  eval_szegoP_eq_cmvPsiFun (sievedVerblunsky (jacobiVerblunsky α β) N) n hz

/-- Pointwise form of Eq. (4.12):
$(z - z^{-1}) Q_n(z + z^{-1}; N) = -\psi_{2n+2}(z; N) + (1 - a_{2n+1}(N)) \psi_{2n+1}(z; N)$. -/
theorem eval_sievedJacobiQ_eq_sievedJacobiPsiFun (α β : ℂ) (N n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z - z⁻¹) * (sievedJacobiQ α β N n).eval (z + z⁻¹) =
      -sievedJacobiPsiFun α β N (2 * (n + 1)) z +
        (1 - sievedVerblunsky (jacobiVerblunsky α β) N (2 * n + 1)) *
          sievedJacobiPsiFun α β N (2 * n + 1) z :=
  eval_szegoQ_eq_cmvPsiFun (sievedVerblunsky (jacobiVerblunsky α β) N) n hz

end Papers.arxiv_2507_03862
