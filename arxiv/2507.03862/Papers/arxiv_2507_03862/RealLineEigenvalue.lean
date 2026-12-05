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

public import Papers.arxiv_2507_03862.CmvEigenvalue

/-!
# Eigenvalue Equations for Sieved Jacobi Polynomials on the Real Line

Formalizes Section 6 (Eqs. (6.1)–(6.21), Theorem 6.1, and Theorem 6.2) of Vinet and Zhedanov,
*Eigenvalue equations for sieved polynomials or proving Askey right again* (`arXiv:2507.03862`):

* **Quadratic Dunkl operator $H(N)$ and eigenvalues**: `sievedRealLineOpH` (Eq. (6.1)),
  `sievedQuadraticEigenvalue` (Eq. (6.3)), `sievedRealLineEigenvalue` (Eq. (6.5)),
  `sievedQuadraticEigenvalue_two_mul`, `sievedQuadraticEigenvalue_two_mul_add_one`,
  `sievedQuadraticEigenvalue_two_mul_sub_one` (Eq. (6.4)), and
  `sievedRealLineOpH_sievedJacobiPsiFun` (Eq. (6.2)).
* **Theorem 6.1**: `sievedPhi`
  (Eq. (6.9)), `sievedSecondKindOpH` (Eq. (6.8)), `sievedRealLineOpH_sievedJacobiP` (Eq. (6.6)),
  and `sievedSecondKindOpH_sievedJacobiQ` (Eq. (6.7)).
* **Theorem 6.2 (`\label{Prop4}`, `\label{H(N)_sum}`–`\label{T_k_f}`)**: `rotOp` (Eq. (6.21)),
  `sievedRealLineCoeffD`, `sievedRealLineCoeffE`, `sievedRealLineCoeffC` (Eqs. (6.12), (6.13),
  (6.18)), `sievedDunklCoeffA_add_period` (Eq. (6.14)), `sievedRealLineCoeffE_eq_zero` (Eq. (6.15)),
  `sievedDunklCoeffB_add_refl_sub_eq_zero` (Eq. (6.16)), `sievedRealLineCoeffD_eq_z_mul_deriv`
  (Eq. (6.17)), `reflOp_comp_add_inv_eq_rotOp` (Eq. (6.19)), and `sievedRealLineOpH_eq_refl`,
  `sievedRealLineOpH_eval_add_inv_eq_refl_and_rot` (Eq. (6.20)).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset
open scoped LaurentPolynomial

/-! ### Quadratic Dunkl Operator $H(N)$ and Eigenvalues $\Lambda_n(N)$ -/

/-- The quadratic Dunkl operator $H(N) = L^2(N) - N(\alpha+\beta+1)L(N)$ (`\label{H(N)}`,
Eq. (6.1)). -/
def sievedRealLineOpH (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  sievedDunklOpL α β q N (sievedDunklOpL α β q N f) z -
    (N : ℂ) * (α + β + 1) * sievedDunklOpL α β q N f z

/-- The quadratic CMV eigenvalue $\tilde{\lambda}_n(N) = \lambda_n^2(N) - N(\alpha+\beta+1)
\lambda_n(N)$ (`\label{tlam}`, Eq. (6.3)). -/
def sievedQuadraticEigenvalue (α β : ℂ) (N n : ℕ) : ℂ :=
  sievedCmvEigenvalue α β N n ^ 2 - (N : ℂ) * (α + β + 1) * sievedCmvEigenvalue α β N n

/-- The real-line sieved Jacobi eigenvalue $\Lambda_n(N) = n(n + N(\alpha+\beta+1))$
(`\label{Lambda_n}`, Eq. (6.5)). -/
def sievedRealLineEigenvalue (α β : ℂ) (N n : ℕ) : ℂ :=
  (n : ℂ) * ((n : ℂ) + (N : ℂ) * (α + β + 1))

theorem sievedRealLineEigenvalue_def (α β : ℂ) (N n : ℕ) :
    sievedRealLineEigenvalue α β N n = (n : ℂ) * ((n : ℂ) + (N : ℂ) * (α + β + 1)) := rfl

@[simp, grind =]
theorem sievedRealLineEigenvalue_zero (α β : ℂ) (N : ℕ) :
    sievedRealLineEigenvalue α β N 0 = 0 := by simp [sievedRealLineEigenvalue]

/-- Even-index specialization $\tilde{\lambda}_{2n}(N) = \Lambda_n(N)$ (`\label{tl_eo}`,
Eq. (6.4)). -/
theorem sievedQuadraticEigenvalue_two_mul (α β : ℂ) (N n : ℕ) :
    sievedQuadraticEigenvalue α β N (2 * n) = sievedRealLineEigenvalue α β N n := by
  rw [sievedQuadraticEigenvalue, sievedCmvEigenvalue_two_mul, sievedRealLineEigenvalue]; ring

/-- Odd-index specialization $\tilde{\lambda}_{2m+1}(N) = \Lambda_{m+1}(N)$ (`\label{tl_eo}`,
Eq. (6.4)). -/
theorem sievedQuadraticEigenvalue_two_mul_add_one (α β : ℂ) (N m : ℕ) :
    sievedQuadraticEigenvalue α β N (2 * m + 1) = sievedRealLineEigenvalue α β N (m + 1) := by
  rw [sievedQuadraticEigenvalue, sievedCmvEigenvalue_two_mul_add_one, sievedRealLineEigenvalue]
  push_cast; ring

/-- Odd-index specialization $\tilde{\lambda}_{2n-1}(N) = \Lambda_n(N)$ for $n \ge 1$
(`\label{tl_eo}`, Eq. (6.4)). -/
theorem sievedQuadraticEigenvalue_two_mul_sub_one (α β : ℂ) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    sievedQuadraticEigenvalue α β N (2 * n - 1) = sievedRealLineEigenvalue α β N n := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  exact sievedQuadraticEigenvalue_two_mul_add_one α β N m

theorem sievedDunklOpL_const_mul (α β q : ℂ) (N : ℕ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    sievedDunklOpL α β q N (fun w ↦ c * f w) z = c * sievedDunklOpL α β q N f z := by
  rw [sievedDunklOpL_def, sievedDunklOpL_def, deriv_const_mul_field]
  simp only [reflOp_apply]
  have hsum : ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (c * f (q ^ k / z) - c * f z) =
      c * ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (f (q ^ k / z) - f z) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

theorem sievedDunklOpL_add (α β q : ℂ) (N : ℕ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    sievedDunklOpL α β q N (fun w ↦ f w + g w) z =
      sievedDunklOpL α β q N f z + sievedDunklOpL α β q N g z := by
  have hadd : HasDerivAt (fun w ↦ f w + g w) (deriv f z + deriv g z) z :=
    hf.hasDerivAt.add hg.hasDerivAt
  rw [sievedDunklOpL_def, sievedDunklOpL_def, sievedDunklOpL_def, hadd.deriv]
  simp only [reflOp_apply]
  have hsum : ∑ k ∈ range N,
      sievedDunklCoeffA α β q N k z * ((f (q ^ k / z) + g (q ^ k / z)) - (f z + g z)) =
      (∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (f (q ^ k / z) - f z)) +
        ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (g (q ^ k / z) - g z) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

private lemma one_sub_refl_pow_two_mul_ne_zero {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N) (k : ℕ)
    {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) : 1 - (q ^ k / z) ^ (2 * N) ≠ 0 := by
  have hq2N : (q ^ k) ^ (2 * N) = 1 := by
    rw [← pow_mul, show k * (2 * N) = N * (2 * k) by ring, pow_mul, hq.pow_eq_one, one_pow]
  rw [div_pow, hq2N, one_div]; intro h0; apply hz2N
  rw [inv_eq_one.mp (sub_eq_zero.mp h0).symm, sub_self]

private lemma sievedDunklOpL_congr_open (α β q : ℂ) (N : ℕ) {U : Set ℂ} (hU : IsOpen U)
    {f₁ f₂ : ℂ → ℂ} (heq : ∀ w ∈ U, f₁ w = f₂ w) {z : ℂ} (hz : z ∈ U)
    (hrefl : ∀ k ∈ range N, q ^ k / z ∈ U) :
    sievedDunklOpL α β q N f₁ z = sievedDunklOpL α β q N f₂ z := by
  have hnhds : f₁ =ᶠ[nhds z] f₂ := by filter_upwards [hU.mem_nhds hz] with w hw using heq w hw
  rw [sievedDunklOpL_def, sievedDunklOpL_def, hnhds.deriv_eq, hnhds.eq_of_nhds]; congr 1
  refine sum_congr rfl fun k hk ↦ by rw [reflOp_apply, reflOp_apply, heq (q ^ k / z) (hrefl k hk)]

/-- Eigenvalue equation $H(N) \psi_n(z; N) = \tilde{\lambda}_n(N) \psi_n(z; N)$ for the sieved
Jacobi CMV Laurent polynomials (`\label{H_psi}`, Eq. (6.2)). -/
theorem sievedRealLineOpH_sievedJacobiPsiFun (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (sievedJacobiPsiFun α β N n) z =
      sievedQuadraticEigenvalue α β N n * sievedJacobiPsiFun α β N n z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  let ψ := sievedJacobiPsiFun α β N n
  let lam := sievedCmvEigenvalue α β N n
  have hL_z : sievedDunklOpL α β q N ψ z = lam * ψ z :=
    sievedDunklOpL_sievedJacobiPsiFun α β hN hq n hden hz hz2N
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ 1 - w ^ (2 * N) ≠ 0} :=
    isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage (by fun_prop))
  have hL2 : sievedDunklOpL α β q N (sievedDunklOpL α β q N ψ) z = lam ^ 2 * ψ z := by
    rw [sievedDunklOpL_congr_open α β q N hopen
      (fun u hu ↦ sievedDunklOpL_sievedJacobiPsiFun α β hN hq n hden hu.1 hu.2) ⟨hz, hz2N⟩
      (fun k _ ↦ ⟨div_ne_zero (pow_ne_zero k hq0) hz, one_sub_refl_pow_two_mul_ne_zero hq k hz2N⟩),
      sievedDunklOpL_const_mul, hL_z]; ring
  dsimp only [sievedRealLineOpH, sievedQuadraticEigenvalue]; rw [hL2, hL_z]; ring

/-! ### Theorem 6.1: Eigenvalue Equations for $P_n(x(z); N)$ and $Q_n(x(z); N)$ -/

/-- The Laurent factor $\phi(z) = z - z^{-1}$ relating first- and second-kind operators
(`\label{phi(z)}`, Eq. (6.9)). -/
def sievedPhi (z : ℂ) : ℂ := z - z⁻¹

theorem sievedPhi_def (z : ℂ) : sievedPhi z = z - z⁻¹ := rfl

/-- The conjugated second-kind operator $\tilde{H}(N) = \phi(z)^{-1} H(N) \phi(z)$
(`\label{tH}`, Eq. (6.8)). -/
def sievedSecondKindOpH (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (sievedPhi z)⁻¹ * sievedRealLineOpH α β q N (fun w ↦ sievedPhi w * f w) z

theorem sievedSecondKindOpH_def (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sievedSecondKindOpH α β q N f z =
      (sievedPhi z)⁻¹ * sievedRealLineOpH α β q N (fun w ↦ sievedPhi w * f w) z := rfl

private lemma sievedRealLineOpH_linear_comb_psi (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (m : ℕ) (c₂ c₁ : ℂ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0)
    {f : ℂ → ℂ} (hf : ∀ w : ℂ, w ≠ 0 →
      f w = c₂ * sievedJacobiPsiFun α β N (2 * (m + 1)) w +
        c₁ * sievedJacobiPsiFun α β N (2 * m + 1) w)
    {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N f z = sievedRealLineEigenvalue α β N (m + 1) * f z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  let ψ₂ := sievedJacobiPsiFun α β N (2 * (m + 1))
  let ψ₁ := sievedJacobiPsiFun α β N (2 * m + 1)
  let lam₂ := sievedCmvEigenvalue α β N (2 * (m + 1))
  let lam₁ := sievedCmvEigenvalue α β N (2 * m + 1)
  have hL_on (w : ℂ) (hw : w ≠ 0) (hw2N : 1 - w ^ (2 * N) ≠ 0) :
      sievedDunklOpL α β q N f w = (c₂ * lam₂) * ψ₂ w + (c₁ * lam₁) * ψ₁ w := by
    have h1 : sievedDunklOpL α β q N f w =
        sievedDunklOpL α β q N (fun u ↦ c₂ * ψ₂ u + c₁ * ψ₁ u) w :=
      sievedDunklOpL_congr_open α β q N isOpen_compl_singleton (fun u hu ↦ hf u hu) hw
        (fun k _ ↦ div_ne_zero (pow_ne_zero k hq0) hw)
    have hd₂ : DifferentiableAt ℂ (fun u ↦ c₂ * ψ₂ u) w :=
      ((hasDerivAt_laurentEval (sievedJacobiPsi α β N (2 * (m + 1))) hw).const_mul
        c₂).differentiableAt
    have hd₁ : DifferentiableAt ℂ (fun u ↦ c₁ * ψ₁ u) w :=
      ((hasDerivAt_laurentEval (sievedJacobiPsi α β N (2 * m + 1)) hw).const_mul
        c₁).differentiableAt
    rw [h1, sievedDunklOpL_add α β q N hd₂ hd₁, sievedDunklOpL_const_mul, sievedDunklOpL_const_mul,
      sievedDunklOpL_sievedJacobiPsiFun α β hN hq (2 * (m + 1)) hden hw hw2N,
      sievedDunklOpL_sievedJacobiPsiFun α β hN hq (2 * m + 1) hden hw hw2N]; ring
  have hopen : IsOpen {w : ℂ | w ≠ 0 ∧ 1 - w ^ (2 * N) ≠ 0} :=
    isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage (by fun_prop))
  have hL2 : sievedDunklOpL α β q N (sievedDunklOpL α β q N f) z =
      (c₂ * lam₂ ^ 2) * ψ₂ z + (c₁ * lam₁ ^ 2) * ψ₁ z := by
    have h1 : sievedDunklOpL α β q N (sievedDunklOpL α β q N f) z =
        sievedDunklOpL α β q N (fun u ↦ (c₂ * lam₂) * ψ₂ u + (c₁ * lam₁) * ψ₁ u) z :=
      sievedDunklOpL_congr_open α β q N hopen (fun u hu ↦ hL_on u hu.1 hu.2) ⟨hz, hz2N⟩
        (fun k _ ↦ ⟨div_ne_zero (pow_ne_zero k hq0) hz, one_sub_refl_pow_two_mul_ne_zero hq k hz2N⟩)
    have hd₂ : DifferentiableAt ℂ (fun u ↦ (c₂ * lam₂) * ψ₂ u) z :=
      ((hasDerivAt_laurentEval (sievedJacobiPsi α β N (2 * (m + 1))) hz).const_mul
        (c₂ * lam₂)).differentiableAt
    have hd₁ : DifferentiableAt ℂ (fun u ↦ (c₁ * lam₁) * ψ₁ u) z :=
      ((hasDerivAt_laurentEval (sievedJacobiPsi α β N (2 * m + 1)) hz).const_mul
        (c₁ * lam₁)).differentiableAt
    rw [h1, sievedDunklOpL_add α β q N hd₂ hd₁, sievedDunklOpL_const_mul, sievedDunklOpL_const_mul,
      sievedDunklOpL_sievedJacobiPsiFun α β hN hq (2 * (m + 1)) hden hz hz2N,
      sievedDunklOpL_sievedJacobiPsiFun α β hN hq (2 * m + 1) hden hz hz2N]; ring
  have hq₂ := sievedQuadraticEigenvalue_two_mul α β N (m + 1)
  have hq₁ := sievedQuadraticEigenvalue_two_mul_add_one α β N m
  dsimp only [sievedRealLineOpH, sievedQuadraticEigenvalue] at hq₁ hq₂ ⊢
  rw [hL2, hL_on z hz hz2N, hf z hz, ← hq₂]
  linear_combination c₁ * ψ₁ z * hq₁ - c₁ * ψ₁ z * hq₂

/-- First-kind real-line eigenvalue equation of **Theorem 6.1** (`\label{HPL}`, Eq. (6.6)):
$H(N) P_n(z + z^{-1}; N) = \Lambda_n(N) P_n(z + z^{-1}; N)$. -/
theorem sievedRealLineOpH_sievedJacobiP (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (fun w ↦ (sievedJacobiP α β N n).eval (w + w⁻¹)) z =
      sievedRealLineEigenvalue α β N n * (sievedJacobiP α β N n).eval (z + z⁻¹) := by
  cases n with
  | zero =>
    have h0 (w : ℂ) : (sievedJacobiP α β N 0).eval (w + w⁻¹) = sievedJacobiPsiFun α β N 0 w := by
      simp [sievedJacobiPsiFun_def, sievedCmvPsiFun_def, cmvPsiFun_def]
    rw [funext h0, sievedRealLineOpH_sievedJacobiPsiFun α β hN hq 0 hden hz hz2N]
    simp [sievedQuadraticEigenvalue, sievedCmvEigenvalue_def]
  | succ m =>
    refine sievedRealLineOpH_linear_comb_psi α β hN hq m 1
      (1 + sievedVerblunsky (jacobiVerblunsky α β) N (2 * m + 1)) hden (fun w hw ↦ ?_) hz hz2N
    rw [eval_sievedJacobiP_eq_sievedJacobiPsiFun α β N m hw, one_mul]

/-- Unconjugated second-kind eigenvalue equation
$H(N) ((w - w^{-1}) Q_n(w + w^{-1}; N))(z) = \Lambda_{n+1}(N) (z - z^{-1}) Q_n(z + z^{-1}; N)$
(leading to `\label{HQL}`, Eq. (6.7)). -/
theorem sievedRealLineOpH_mul_sievedPhi_sievedJacobiQ (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (fun w ↦ sievedPhi w * (sievedJacobiQ α β N n).eval (w + w⁻¹)) z =
      sievedRealLineEigenvalue α β N (n + 1) *
        (sievedPhi z * (sievedJacobiQ α β N n).eval (z + z⁻¹)) := by
  refine sievedRealLineOpH_linear_comb_psi α β hN hq n (-1)
    (1 - sievedVerblunsky (jacobiVerblunsky α β) N (2 * n + 1)) hden (fun w hw ↦ ?_) hz hz2N
  dsimp only [sievedPhi]; rw [eval_sievedJacobiQ_eq_sievedJacobiPsiFun α β N n hw]; ring

/-- Second-kind real-line eigenvalue equation of **Theorem 6.1** (`\label{HQL}`, Eq. (6.7)):
$\tilde{H}(N) Q_n(z + z^{-1}; N) = \Lambda_{n+1}(N) Q_n(z + z^{-1}; N)$. -/
theorem sievedSecondKindOpH_sievedJacobiQ (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedSecondKindOpH α β q N (fun w ↦ (sievedJacobiQ α β N n).eval (w + w⁻¹)) z =
      sievedRealLineEigenvalue α β N (n + 1) * (sievedJacobiQ α β N n).eval (z + z⁻¹) := by
  have hphi : sievedPhi z ≠ 0 := by
    dsimp only [sievedPhi]; intro h0; apply hz2N
    have h1 : z ^ 2 = 1 := by
      rw [sq]; nth_rw 2 [sub_eq_zero.mp h0]; exact mul_inv_cancel₀ hz
    rw [pow_mul, h1, one_pow, sub_self]
  dsimp only [sievedSecondKindOpH]
  rw [sievedRealLineOpH_mul_sievedPhi_sievedJacobiQ α β hN hq n hden hz hz2N]
  linear_combination
    (sievedRealLineEigenvalue α β N (n + 1) * (sievedJacobiQ α β N n).eval (z + z⁻¹)) *
      inv_mul_cancel₀ hphi

/-- **Theorem 6.1** (`\label{HPL}`, Eqs. (6.6)–(6.7)): the sieved Jacobi polynomials
of the first and second kind satisfy $H(N) P_n(x(z); N) = \Lambda_n(N) P_n(z + z^{-1}; N)$ and
$\tilde{H}(N) Q_n(x(z); N) = \Lambda_{n+1}(N) Q_n(z + z^{-1}; N)$. -/
theorem sievedRealLineOpH_sievedJacobiP_and_Q (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (n : ℕ) (hden : ∀ r : ℕ, (r : ℂ) + α + β + 2 ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (fun w ↦ (sievedJacobiP α β N n).eval (w + w⁻¹)) z =
        sievedRealLineEigenvalue α β N n * (sievedJacobiP α β N n).eval (z + z⁻¹) ∧
      sievedSecondKindOpH α β q N (fun w ↦ (sievedJacobiQ α β N n).eval (w + w⁻¹)) z =
        sievedRealLineEigenvalue α β N (n + 1) * (sievedJacobiQ α β N n).eval (z + z⁻¹) :=
  ⟨sievedRealLineOpH_sievedJacobiP α β hN hq n hden hz hz2N,
    sievedSecondKindOpH_sievedJacobiQ α β hN hq n hden hz hz2N⟩

/-! ### Rotation Operators $T_k$, Coefficient Identities, and Theorem 6.2 -/

/-- The rotation operator $T_k f(z) = f(q^k z)$ (`\label{rot}`,
Eqs. (6.11), (6.21)), indexed by $k \in \mathbb{Z}$ so that $T_{-k} f(z) = f(q^{-k} z)$. -/
def rotOp (q : ℂ) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f (q ^ k * z)

@[simp, grind =]
theorem rotOp_apply (q : ℂ) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : rotOp q k f z = f (q ^ k * z) := rfl

theorem rotOp_zero (q : ℂ) (f : ℂ → ℂ) (z : ℂ) : rotOp q 0 f z = f z := by simp [rotOp]

/-- On any inversion-symmetric function $f(w^{-1}) = f(w)$, the reflection operator $R_k$ coincides
with the inverse rotation operator $T_{-k}$ (`\label{R=T}`, Eq. (6.19)). -/
theorem reflOp_eq_rotOp_of_inv_symm (q : ℂ) (k : ℕ) {f : ℂ → ℂ} (hsym : ∀ w : ℂ, f w⁻¹ = f w)
    (z : ℂ) : reflOp q k f z = rotOp q (-(k : ℤ)) f z := by
  rw [reflOp_apply, rotOp_apply, ← hsym (q ^ k / z), inv_div, zpow_neg, zpow_natCast,
    div_eq_inv_mul]

/-- For any symmetric function $f(w) = F(w + w^{-1})$ of $x = z + z^{-1}$,
$R_k f(z) = T_{-k} f(z)$ (`\label{R=T}`, Eq. (6.19)). -/
theorem reflOp_comp_add_inv_eq_rotOp (q : ℂ) (k : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    reflOp q k (fun w ↦ F (w + w⁻¹)) z = rotOp q (-(k : ℤ)) (fun w ↦ F (w + w⁻¹)) z :=
  reflOp_eq_rotOp_of_inv_symm q k (fun w ↦ by rw [inv_inv, add_comm]) z

/-- Cyclic periodicity $A_{k+N}(z; N) = A_k(z; N)$ of the Dunkl coefficients (`\label{cycl_A}`,
Eq. (6.14)). -/
theorem sievedDunklCoeffA_add_period (α β : ℂ) {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N) (k : ℕ)
    (z : ℂ) : sievedDunklCoeffA α β q N (k + N) z = sievedDunklCoeffA α β q N k z := by
  have hqk : q ^ (k + N) = q ^ k := by rw [pow_add, hq.pow_eq_one, mul_one]
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · have hNe : Even (2 * M) := even_two_mul M
    have hsigma : sievedDunklSigma α β (k + 2 * M) = sievedDunklSigma α β k := by
      rw [sievedDunklSigma_def, sievedDunklSigma_def, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    simp only [sievedDunklCoeffA_def, hNe, ↓reduceIte, hqk, hsigma]
  · have hNo : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
    have hrho : sievedDunklRho q (2 * M + 1) (k + (2 * M + 1)) =
        sievedDunklRho q (2 * M + 1) k := by
      rw [sievedDunklRho_eq_pow hq, sievedDunklRho_eq_pow hq, add_mul, pow_add,
        pow_mul q (2 * M + 1), hq.pow_eq_one, one_pow, mul_one]
    simp only [sievedDunklCoeffA_def, hNo, ↓reduceIte, hqk, hrho]

/-- Reflection identity $B(z) + B(q^k / z) - N(\alpha+\beta+1) = 0$ (`\label{BB=0}`, Eq. (6.16)). -/
theorem sievedDunklCoeffB_add_refl_sub_eq_zero (α β : ℂ) {N : ℕ} {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedDunklCoeffB α β N z + sievedDunklCoeffB α β N (q ^ k / z) -
      (N : ℂ) * (α + β + 1) = 0 := by
  have hqkN : (q ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hqk2N : (q ^ k) ^ (2 * N) = 1 := by rw [mul_comm 2 N, pow_mul, hqkN, one_pow]
  have hzN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hz2N' : z ^ (2 * N) ≠ 0 := pow_ne_zero (2 * N) hz
  have hden : z ^ (2 * N) - 1 ≠ 0 := fun h ↦ hz2N (by linear_combination -h)
  have h1 : z ^ N * (z ^ N)⁻¹ = 1 := mul_inv_cancel₀ hzN
  have h2 : z ^ (2 * N) * (z ^ (2 * N))⁻¹ = 1 := mul_inv_cancel₀ hz2N'
  rw [sievedDunklCoeffB_def, sievedDunklCoeffB_def, div_pow, div_pow, hqkN, hqk2N, one_div,
    one_div, ← mul_div_mul_left ((α + β + 1) * (z ^ (2 * N))⁻¹ + (α - β) * (z ^ N)⁻¹)
      ((z ^ (2 * N))⁻¹ - 1) hz2N',
    show z ^ (2 * N) * ((α + β + 1) * (z ^ (2 * N))⁻¹ + (α - β) * (z ^ N)⁻¹) =
      (α + β + 1) * (z ^ (2 * N) * (z ^ (2 * N))⁻¹) + (α - β) * z ^ N * (z ^ N * (z ^ N)⁻¹) by
      rw [show z ^ (2 * N) = z ^ N * z ^ N by rw [two_mul, pow_add]]; ring,
    show z ^ (2 * N) * ((z ^ (2 * N))⁻¹ - 1) = z ^ (2 * N) * (z ^ (2 * N))⁻¹ - z ^ (2 * N) by ring,
    h1, h2, show 1 - z ^ (2 * N) = -(z ^ (2 * N) - 1) by ring, div_neg]
  field_simp [hden]; ring

/-- The reflection coefficient $D_k(z; N) = A_k(z; N)(B(z) + B(q^k / z) - N(\alpha+\beta+1)) +
z A_k'(z; N)$ in the expansion of $H(N)$ (`\label{E_k_gen}`, Eq. (6.12)). -/
def sievedRealLineCoeffD (α β q : ℂ) (N k : ℕ) (z : ℂ) : ℂ :=
  sievedDunklCoeffA α β q N k z *
    (sievedDunklCoeffB α β N z + sievedDunklCoeffB α β N (q ^ k / z) - (N : ℂ) * (α + β + 1)) +
    z * deriv (sievedDunklCoeffA α β q N k) z

/-- Simplification $D_k(z; N) = z A_k'(z; N)$ (`\label{E=zA}`, Eq. (6.17)). -/
theorem sievedRealLineCoeffD_eq_z_mul_deriv (α β : ℂ) {N : ℕ} {q : ℂ}
    (hq : IsPrimitiveRoot q N) (k : ℕ) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineCoeffD α β q N k z = z * deriv (sievedDunklCoeffA α β q N k) z := by
  dsimp only [sievedRealLineCoeffD]
  rw [sievedDunklCoeffB_add_refl_sub_eq_zero α β hq k hz hz2N, mul_zero, zero_add]

/-- Explicit derivative of $A_k(z; N)$ for both even and odd $N$ away from $q^k - z^2 = 0$. -/
theorem hasDerivAt_sievedDunklCoeffA (α β q : ℂ) (N k : ℕ) {z : ℂ} (hqz : q ^ k - z ^ 2 ≠ 0) :
    HasDerivAt (sievedDunklCoeffA α β q N k)
      (if Even N then 2 * sievedDunklSigma α β k * q ^ k * z / (q ^ k - z ^ 2) ^ 2
      else (2 * (α + β + 1) * q ^ k * z + sievedDunklRho q N k * (α - β) * (q ^ k + z ^ 2)) /
        (q ^ k - z ^ 2) ^ 2) z := by
  have hd_z2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have hd_den : HasDerivAt (fun w : ℂ ↦ q ^ k - w ^ 2) (0 - 2 * z) z :=
    (hasDerivAt_const z (q ^ k)).sub hd_z2
  by_cases hNe : Even N
  · have hfun : sievedDunklCoeffA α β q N k =
        fun w ↦ sievedDunklSigma α β k * w ^ 2 / (q ^ k - w ^ 2) := by
      ext w; simp [sievedDunklCoeffA_def, hNe]
    rw [hfun, ite_eq_left_iff.mpr fun h ↦ (h hNe).elim]
    refine ((hd_z2.const_mul (sievedDunklSigma α β k)).div hd_den hqz).congr_deriv ?_; ring
  · have hfun : sievedDunklCoeffA α β q N k =
        fun w ↦ ((α + β + 1) * w ^ 2 + sievedDunklRho q N k * (α - β) * w) / (q ^ k - w ^ 2) := by
      ext w; simp [sievedDunklCoeffA_def, hNe]
    rw [hfun, ite_eq_right_iff.mpr fun h ↦ (hNe h).elim]
    have hd_num : HasDerivAt (fun w : ℂ ↦ (α + β + 1) * w ^ 2 + sievedDunklRho q N k * (α - β) * w)
        _ z := (hd_z2.const_mul (α + β + 1)).add ((hasDerivAt_id z).const_mul
      (sievedDunklRho q N k * (α - β)))
    refine (hd_num.div hd_den hqz).congr_deriv ?_; ring

/-- The rotation coefficient $E_k(z; N) = \sum_{i=0}^{N-1} A_i(z; N) A_{i+k}(q^i / z; N)$ in the
expansion of $H(N)$ (`\label{G_k_sum}`, Eq. (6.13)). -/
def sievedRealLineCoeffE (α β q : ℂ) (N k : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range N, sievedDunklCoeffA α β q N i z * sievedDunklCoeffA α β q N (i + k) (q ^ i / z)

/-- Vanishing of the rotation coefficients $E_k(z; N) = 0$ for $1 \le k < N$ (`\label{G=0}`,
Eq. (6.15)). -/
theorem sievedRealLineCoeffE_eq_zero (α β : ℂ) {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineCoeffE α β q N k z = 0 := by
  have hN : 0 < N := by omega
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  by_cases hz : z = 0
  · subst hz; refine sum_eq_zero fun i _ ↦ by simp [sievedDunklCoeffA_def]
  · have hqk1 : 1 - q ^ k ≠ 0 := by
      intro h0; rcases hq.dvd_of_pow_eq_one k (sub_eq_zero.mp h0).symm with ⟨m, hm⟩
      rcases m with _ | m <;> simp [Nat.mul_succ] at hm <;> omega
    have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
    have hqkzN : (q ^ k * z ^ 2) ^ N = (z ^ 2) ^ N := by
      rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hq.pow_eq_one, one_pow, one_mul]
    have hqkz2N' : 1 - (q ^ k * z ^ 2) ^ N ≠ 0 := by rwa [hqkzN]
    have hqiz (i : ℕ) : q ^ i - z ^ 2 ≠ 0 := fun h0 ↦ hz2N' (by
      rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
    have hqikz (i : ℕ) : q ^ i - q ^ k * z ^ 2 ≠ 0 := fun h0 ↦ hqkz2N' (by
      rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
    have hden_refl (i : ℕ) : q ^ (i + k) - (q ^ i / z) ^ 2 =
        -(q ^ i / z ^ 2) * (q ^ i - q ^ k * z ^ 2) := by
      rw [pow_add, div_pow]; field_simp [hz]; ring
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · have hNe : Even (2 * M) := even_two_mul M
      have hqM : q ^ M = -1 := by
        have hsq : (q ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hq.pow_eq_one]
        have hne1 : q ^ M ≠ 1 := by
          intro h1; rcases hq.dvd_of_pow_eq_one M h1 with ⟨m, hm⟩
          rcases m with _ | m <;> simp [Nat.mul_succ] at hm <;> omega
        rcases mul_eq_zero.mp (by linear_combination hsq : (q ^ M - 1) * (q ^ M + 1) = 0) with h | h
        · exact (hne1 (sub_eq_zero.mp h)).elim
        · linear_combination h
      have hterm (i : ℕ) :
          sievedDunklCoeffA α β q (2 * M) i z *
              sievedDunklCoeffA α β q (2 * M) (i + k) (q ^ i / z) =
            -((α + β + 1) ^ 2 + (-1 : ℂ) ^ k * (α - β) ^ 2) / (1 - q ^ k) *
              (q ^ (i * (0 + 1)) / (q ^ i - z ^ 2) - q ^ (i * (0 + 1)) / (q ^ i - q ^ k * z ^ 2)) -
            (α + β + 1) * (α - β) * (1 + (-1 : ℂ) ^ k) / (1 - q ^ k) *
              (q ^ (i * (M + 1)) / (q ^ i - z ^ 2) -
                q ^ (i * (M + 1)) / (q ^ i - q ^ k * z ^ 2)) := by
        have hqi0 : q ^ i ≠ 0 := pow_ne_zero i hq0
        have hA_refl : sievedDunklCoeffA α β q (2 * M) (i + k) (q ^ i / z) =
            -sievedDunklSigma α β (i + k) * q ^ i / (q ^ i - q ^ k * z ^ 2) := by
          simp only [sievedDunklCoeffA_def, hNe, ↓reduceIte, hden_refl i]
          have h1 : sievedDunklSigma α β (i + k) * (q ^ i / z) ^ 2 =
              -(q ^ i / z ^ 2) * (-sievedDunklSigma α β (i + k) * q ^ i) := by
            rw [div_pow]; field_simp [hz]
          rw [h1, mul_div_mul_left _ _ (neg_ne_zero.mpr (div_ne_zero hqi0 (pow_ne_zero 2 hz)))]
        have hsig : sievedDunklSigma α β i * sievedDunklSigma α β (i + k) =
            ((α + β + 1) ^ 2 + (-1 : ℂ) ^ k * (α - β) ^ 2) +
              (α + β + 1) * (α - β) * (1 + (-1 : ℂ) ^ k) * (-1 : ℂ) ^ i := by
          rw [sievedDunklSigma_def, sievedDunklSigma_def]
          have h1 : (-1 : ℂ) ^ i * (-1 : ℂ) ^ (i + k) = (-1 : ℂ) ^ k := by
            rw [pow_add, ← mul_assoc, ← sq, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq,
              one_pow, one_mul]
          linear_combination (α - β) ^ 2 * h1 + (α + β + 1) * (α - β) * (pow_add (-1 : ℂ) i k)
        have hqiM : q ^ (i * (M + 1)) = (-1 : ℂ) ^ i * q ^ i := by
          rw [mul_add, mul_one, pow_add, mul_comm i M, pow_mul, hqM]
        have hqi1 : q ^ (i * (0 + 1)) = q ^ i := by rw [zero_add, mul_one]
        rw [hA_refl, hqi1, hqiM]; simp only [sievedDunklCoeffA_def, hNe, ↓reduceIte]
        rw [div_mul_div_comm, div_sub_div _ _ (hqiz i) (hqikz i),
          div_sub_div _ _ (hqiz i) (hqikz i), div_mul_div_comm, div_mul_div_comm, ← sub_div,
          div_eq_div_iff (mul_ne_zero (hqiz i) (hqikz i))
            (mul_ne_zero hqk1 (mul_ne_zero (hqiz i) (hqikz i)))]
        linear_combination
          -z ^ 2 * q ^ i * (1 - q ^ k) * (q ^ i - z ^ 2) * (q ^ i - q ^ k * z ^ 2) * hsig
      dsimp only [sievedRealLineCoeffE]; simp_rw [hterm]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
        primRoot_partial_fraction_sum hq (by omega : 0 < 2 * M) hz2N',
        primRoot_partial_fraction_sum hq (by omega : 0 < 2 * M) hqkz2N',
        primRoot_partial_fraction_sum hq (by omega : M < 2 * M) hz2N',
        primRoot_partial_fraction_sum hq (by omega : M < 2 * M) hqkz2N',
        hqkzN, pow_zero, pow_zero, sub_self, mul_zero, zero_sub, neg_eq_zero]
      rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
      · have hq2rM : (q ^ (2 * r) * z ^ 2) ^ M = (z ^ 2) ^ M := by
          rw [mul_pow, ← pow_mul, show 2 * r * M = 2 * M * r by ring,
            pow_mul, hq.pow_eq_one, one_pow, one_mul]
        rw [hq2rM, sub_self, mul_zero]
      · have hodd : (1 : ℂ) + (-1 : ℂ) ^ (2 * r + 1) = 0 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
        rw [hodd, mul_zero, zero_div, zero_mul]
    · have hNo : ¬Even (2 * M + 1) := Nat.not_even_iff_odd.mpr ⟨M, rfl⟩
      let ρk := q ^ (k * (M + 1))
      have hρk2 : ρk ^ 2 = q ^ k := by
        dsimp only [ρk]
        rw [← pow_mul, show k * (M + 1) * 2 = (2 * M + 1) * k + k by ring,
          pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
      have hρk1 : 1 - ρk ≠ 0 := fun h0 ↦ hqk1 (by
        rw [← hρk2, ← sub_eq_zero.mp h0, one_pow, sub_self])
      have hterm (i : ℕ) :
          sievedDunklCoeffA α β q (2 * M + 1) i z *
              sievedDunklCoeffA α β q (2 * M + 1) (i + k) (q ^ i / z) =
            -((α + β + 1) ^ 2 + (α - β) ^ 2 * ρk) / (1 - q ^ k) *
              (q ^ (i * (0 + 1)) / (q ^ i - z ^ 2) - q ^ (i * (0 + 1)) / (q ^ i - q ^ k * z ^ 2)) -
            (α + β + 1) * (α - β) * z / (1 - ρk) *
              (q ^ (i * (M + 1)) / (q ^ i - z ^ 2) -
                ρk * (q ^ (i * (M + 1)) / (q ^ i - q ^ k * z ^ 2))) := by
        have hqi0 : q ^ i ≠ 0 := pow_ne_zero i hq0
        let ρi := q ^ (i * (M + 1))
        have hρi2 : ρi ^ 2 = q ^ i := by
          dsimp only [ρi]
          rw [← pow_mul, show i * (M + 1) * 2 = (2 * M + 1) * i + i by ring,
            pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
        have hA_refl : sievedDunklCoeffA α β q (2 * M + 1) (i + k) (q ^ i / z) =
            -((α + β + 1) * q ^ i + ρi * ρk * (α - β) * z) / (q ^ i - q ^ k * z ^ 2) := by
          simp only [sievedDunklCoeffA_def, hNo, ↓reduceIte, sievedDunklRho_eq_pow hq]
          rw [hden_refl i, show (i + k) * (M + 1) = i * (M + 1) + k * (M + 1) by ring, pow_add]
          dsimp only [ρi, ρk]
          have h1 : (α + β + 1) * (q ^ i / z) ^ 2 + ρi * ρk * (α - β) * (q ^ i / z) =
              -(q ^ i / z ^ 2) * (-((α + β + 1) * q ^ i + ρi * ρk * (α - β) * z)) := by
            rw [div_pow]; field_simp [hz]
          rw [h1, mul_div_mul_left _ _ (neg_ne_zero.mpr (div_ne_zero hqi0 (pow_ne_zero 2 hz)))]
        have hqi1 : q ^ (i * (0 + 1)) = q ^ i := by rw [zero_add, mul_one]
        rw [hA_refl, hqi1, sievedDunklCoeffA_def]
        simp only [hNo, ↓reduceIte, sievedDunklRho_eq_pow hq]
        change (((α + β + 1) * z ^ 2 + ρi * (α - β) * z) / (q ^ i - z ^ 2)) *
            (-((α + β + 1) * q ^ i + ρi * ρk * (α - β) * z) / (q ^ i - q ^ k * z ^ 2)) =
          -((α + β + 1) ^ 2 + (α - β) ^ 2 * ρk) / (1 - q ^ k) *
            (q ^ i / (q ^ i - z ^ 2) - q ^ i / (q ^ i - q ^ k * z ^ 2)) -
          (α + β + 1) * (α - β) * z / (1 - ρk) *
            (ρi / (q ^ i - z ^ 2) - ρk * (ρi / (q ^ i - q ^ k * z ^ 2)))
        have hd : (q ^ i - z ^ 2) * (q ^ i - q ^ k * z ^ 2) ≠ 0 := mul_ne_zero (hqiz i) (hqikz i)
        rw [div_mul_div_comm, mul_div_assoc' ρk,
          div_sub_div _ _ (hqiz i) (hqikz i), div_sub_div _ _ (hqiz i) (hqikz i),
          div_mul_div_comm, div_mul_div_comm,
          div_sub_div _ _ (mul_ne_zero hqk1 hd) (mul_ne_zero hρk1 hd),
          div_eq_div_iff hd (mul_ne_zero (mul_ne_zero hqk1 hd) (mul_ne_zero hρk1 hd)),
          ← hρi2, ← hρk2]; ring
      dsimp only [sievedRealLineCoeffE]; simp_rw [hterm]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
        primRoot_partial_fraction_sum hq (by omega : 0 < 2 * M + 1) hz2N',
        primRoot_partial_fraction_sum hq (by omega : 0 < 2 * M + 1) hqkz2N',
        primRoot_partial_fraction_sum hq (by omega : M < 2 * M + 1) hz2N',
        primRoot_partial_fraction_sum hq (by omega : M < 2 * M + 1) hqkz2N',
        hqkzN, pow_zero, pow_zero, sub_self, mul_zero, zero_sub, neg_eq_zero]
      have hρk_cancel : ρk * (((2 * M + 1 : ℕ) : ℂ) * (q ^ k * z ^ 2) ^ M /
          (1 - (z ^ 2) ^ (2 * M + 1))) =
          ((2 * M + 1 : ℕ) : ℂ) * (z ^ 2) ^ M / (1 - (z ^ 2) ^ (2 * M + 1)) := by
        have h1 : ρk * (q ^ k) ^ M = 1 := by
          dsimp only [ρk]
          rw [← pow_mul, ← pow_add, show k * (M + 1) + k * M = (2 * M + 1) * k by ring,
            pow_mul, hq.pow_eq_one, one_pow]
        rw [mul_pow]
        linear_combination (((2 * M + 1 : ℕ) : ℂ) * (z ^ 2) ^ M / (1 - (z ^ 2) ^ (2 * M + 1))) * h1
      rw [hρk_cancel, sub_self, mul_zero]

/-- The first-derivative coefficient
$C(z) = z \left(1 + N(\alpha+\beta+1) +
\frac{2N(\alpha+\beta+1 + (\alpha-\beta)z^N)}{z^{2N}-1}\right)$
in the expansion of $H(N)$ (`\label{C(z)}`, Eq. (6.18)). -/
def sievedRealLineCoeffC (α β : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  z * (1 + (N : ℂ) * (α + β + 1) +
    2 * (N : ℂ) * (α + β + 1 + (α - β) * z ^ N) / (z ^ (2 * N) - 1))

theorem sievedRealLineCoeffC_def (α β : ℂ) (N : ℕ) (z : ℂ) :
    sievedRealLineCoeffC α β N z =
      z * (1 + (N : ℂ) * (α + β + 1) +
        2 * (N : ℂ) * (α + β + 1 + (α - β) * z ^ N) / (z ^ (2 * N) - 1)) := rfl

/-- Algebraic identity $z(1 + 2 B(z) - N(\alpha+\beta+1)) = C(z)$ relating the first-derivative
coefficient of $H(N)$ to $B(z)$ (proof of Theorem 6.2, Eq. (6.18)). -/
theorem sievedRealLineCoeffC_eq_of_B (α β : ℂ) (N : ℕ) {z : ℂ} (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    z * (1 + 2 * sievedDunklCoeffB α β N z - (N : ℂ) * (α + β + 1)) =
      sievedRealLineCoeffC α β N z := by
  have hden : z ^ (2 * N) - 1 ≠ 0 := fun h ↦ hz2N (by linear_combination -h)
  rw [sievedDunklCoeffB_def, sievedRealLineCoeffC_def]; field_simp [hden]; ring

/-- The intermediate differential-reflection-rotation expansion of $H(N)$ (`\label{H(N)_sum}`,
Eq. (6.10)). -/
def sievedRealLineOpH_sum (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedRealLineCoeffC α β N z * deriv f z +
    (∑ k ∈ range N, sievedRealLineCoeffD α β q N k z * (reflOp q k f z - f z)) +
    ∑ k ∈ Ico 1 N, sievedRealLineCoeffE α β q N k z * (rotOp q (k : ℤ) f z - f z)

/-- First explicit form of $H(N)$ in **Theorem 6.2** (`\label{Prop4}`,
Eq. (6.20a)):
$H_{\mathrm{refl}}(N) f(z) = z^2 f''(z) + C(z) f'(z) +
z \sum_{k=0}^{N-1} A_k'(z; N)(R_k f(z) - f(z))$. -/
def sievedRealLineOpH_refl (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedRealLineCoeffC α β N z * deriv f z +
    z * ∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z)

theorem sievedRealLineOpH_refl_def (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sievedRealLineOpH_refl α β q N f z =
      z ^ 2 * deriv (deriv f) z + sievedRealLineCoeffC α β N z * deriv f z +
        z * ∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) := rfl

/-- Second explicit form of $H(N)$ in **Theorem 6.2** (`\label{Prop4}`,
Eq. (6.20b)):
$H_{\mathrm{rot}}(N) f(z) = z^2 f''(z) + C(z) f'(z) +
z \sum_{k=1}^{N-1} A_k'(z; N)(T_{-k} f(z) - f(z))$. -/
def sievedRealLineOpH_rot (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + sievedRealLineCoeffC α β N z * deriv f z +
    z * ∑ k ∈ Ico 1 N, deriv (sievedDunklCoeffA α β q N k) z * (rotOp q (-(k : ℤ)) f z - f z)

theorem sievedRealLineOpH_rot_def (α β q : ℂ) (N : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sievedRealLineOpH_rot α β q N f z =
      z ^ 2 * deriv (deriv f) z + sievedRealLineCoeffC α β N z * deriv f z +
        z * ∑ k ∈ Ico 1 N,
          deriv (sievedDunklCoeffA α β q N k) z * (rotOp q (-(k : ℤ)) f z - f z) := rfl

/-- By Eqs. (6.15) and (6.17), the intermediate expansion `sievedRealLineOpH_sum` (Eq. (6.10))
reduces to `sievedRealLineOpH_refl` (Eq. (6.20a)). -/
theorem sievedRealLineOpH_sum_eq_refl (α β : ℂ) {N : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q N)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH_sum α β q N f z = sievedRealLineOpH_refl α β q N f z := by
  dsimp only [sievedRealLineOpH_sum, sievedRealLineOpH_refl]
  have hD : ∑ k ∈ range N, sievedRealLineCoeffD α β q N k z * (reflOp q k f z - f z) =
      z * ∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ by
      rw [sievedRealLineCoeffD_eq_z_mul_deriv α β hq k hz hz2N]; ring
  have hE : ∑ k ∈ Ico 1 N, sievedRealLineCoeffE α β q N k z * (rotOp q (k : ℤ) f z - f z) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rcases mem_Ico.mp hk with ⟨hk1, hk2⟩
    rw [sievedRealLineCoeffE_eq_zero α β hq hk1 hk2 hz2N, zero_mul]
  rw [hD, hE, add_zero]

private lemma sum_range_add_of_periodic {N : ℕ} {Φ : ℕ → ℂ} (hper : ∀ m : ℕ, Φ (m + N) = Φ m)
    (i : ℕ) : ∑ k ∈ range N, Φ (i + k) = ∑ j ∈ range N, Φ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs1 := sum_range_succ (fun k ↦ Φ (i + k)) N
    have hs2 := sum_range_succ' (fun k ↦ Φ (i + k)) N
    simp only [Nat.add_zero] at hs2
    have hcongr : ∑ k ∈ range N, Φ (i + (k + 1)) = ∑ k ∈ range N, Φ (i + 1 + k) :=
      sum_congr rfl fun k _ ↦ by rw [show i + (k + 1) = i + 1 + k by omega]
    have h2 : ∑ k ∈ range N, Φ (i + 1 + k) = ∑ k ∈ range N, Φ (i + k) := by
      linear_combination hs1 - hs2 - hcongr + hper i
    exact h2.trans ih

/-- **Theorem 6.2 (Reflection Form)** (`\label{Prop4}`,
Eqs. (6.10)–(6.20)): for any twice-differentiable function $f : \mathbb{C} \to \mathbb{C}$, the
quadratic Dunkl operator $H(N)$ equals both `sievedRealLineOpH_sum` and `sievedRealLineOpH_refl`. -/
theorem sievedRealLineOpH_eq_refl (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hz2N : 1 - z ^ (2 * N) ≠ 0) (hf1 : DifferentiableAt ℂ f z)
    (hf2 : DifferentiableAt ℂ (deriv f) z)
    (hf_refl : ∀ k ∈ range N, DifferentiableAt ℂ f (q ^ k / z)) :
    sievedRealLineOpH α β q N f z = sievedRealLineOpH_refl α β q N f z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hz2N' : 1 - (z ^ 2) ^ N ≠ 0 := by rwa [← pow_mul]
  have hqkz (k : ℕ) : q ^ k - z ^ 2 ≠ 0 := fun h0 ↦ hz2N' (by
    rw [← sub_eq_zero.mp h0, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, sub_self])
  have hd_zdf : HasDerivAt (fun w : ℂ ↦ w * deriv f w)
      (1 * deriv f z + z * deriv (deriv f) z) z := (hasDerivAt_id z).mul hf2.hasDerivAt
  have hd_term : ∀ k ∈ range N,
      HasDerivAt (fun w : ℂ ↦ sievedDunklCoeffA α β q N k w * (reflOp q k f w - f w))
        (deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) +
          sievedDunklCoeffA α β q N k z *
            (deriv f (q ^ k / z) * ((0 * z - q ^ k * 1) / z ^ 2) - deriv f z)) z := by
    intro k hk
    have hd_A := (hasDerivAt_sievedDunklCoeffA α β q N k (hqkz k)).deriv ▸
      hasDerivAt_sievedDunklCoeffA α β q N k (hqkz k)
    have hd_div : HasDerivAt (fun w : ℂ ↦ q ^ k / w) ((0 * z - q ^ k * 1) / z ^ 2) z :=
      (hasDerivAt_const z (q ^ k)).div (hasDerivAt_id z) hz
    exact hd_A.mul (((hf_refl k hk).hasDerivAt.comp z hd_div).sub hf1.hasDerivAt)
  have hsum_hd : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ range N,
      sievedDunklCoeffA α β q N k w * (reflOp q k f w - f w))
      (∑ k ∈ range N,
        (deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) +
          sievedDunklCoeffA α β q N k z *
            (deriv f (q ^ k / z) * ((0 * z - q ^ k * 1) / z ^ 2) - deriv f z))) z :=
    (HasDerivAt.sum hd_term).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])
  have hd_L : HasDerivAt (sievedDunklOpL α β q N f) _ z := hd_zdf.add hsum_hd
  have hsum_A : ∑ k ∈ range N, sievedDunklCoeffA α β q N k z = -sievedDunklCoeffB α β N z := by
    linear_combination -(neg_sum_sievedDunklCoeffA_eq_B α β hN hq hz2N)
  have hderiv_L : z * deriv (sievedDunklOpL α β q N f) z =
      z ^ 2 * deriv (deriv f) z + z * (1 + sievedDunklCoeffB α β N z) * deriv f z +
        (z * ∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z)) -
        ∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (q ^ k / z * deriv f (q ^ k / z)) := by
    rw [hd_L.deriv]
    have hsplit : ∑ k ∈ range N,
        (deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) +
          sievedDunklCoeffA α β q N k z *
            (deriv f (q ^ k / z) * ((0 * z - q ^ k * 1) / z ^ 2) - deriv f z)) =
        (∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z)) +
          (∑ k ∈ range N,
            sievedDunklCoeffA α β q N k z * (deriv f (q ^ k / z) * (-q ^ k / z ^ 2))) -
          (∑ k ∈ range N, sievedDunklCoeffA α β q N k z) * deriv f z := by
      rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun k _ ↦ by ring
    have hqkz_div : z * ∑ k ∈ range N,
        sievedDunklCoeffA α β q N k z * (deriv f (q ^ k / z) * (-q ^ k / z ^ 2)) =
        -∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (q ^ k / z * deriv f (q ^ k / z)) := by
      rw [mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ by rw [sq]; field_simp [hz]
    rw [hsplit, hsum_A]; linear_combination hqkz_div
  have hinner_refl (i : ℕ) :
      (∑ j ∈ range N, sievedDunklCoeffA α β q N j (q ^ i / z) *
        (reflOp q j f (q ^ i / z) - f (q ^ i / z))) =
      (∑ k ∈ range N, sievedDunklCoeffA α β q N (i + k) (q ^ i / z) * (rotOp q (k : ℤ) f z - f z)) +
        sievedDunklCoeffB α β N (q ^ i / z) * (reflOp q i f z - f z) := by
    let Φ : ℕ → ℂ := fun j ↦
      sievedDunklCoeffA α β q N j (q ^ i / z) * (reflOp q j f (q ^ i / z) - f (q ^ i / z))
    have hper (m : ℕ) : Φ (m + N) = Φ m := by
      dsimp only [Φ]; simp only [reflOp_apply]
      rw [sievedDunklCoeffA_add_period α β hq m (q ^ i / z), pow_add, hq.pow_eq_one, mul_one]
    have hreidx := (sum_range_add_of_periodic hper i).symm
    dsimp only [Φ] at hreidx
    have hterm (k : ℕ) :
        sievedDunklCoeffA α β q N (i + k) (q ^ i / z) *
          (reflOp q (i + k) f (q ^ i / z) - f (q ^ i / z)) =
        sievedDunklCoeffA α β q N (i + k) (q ^ i / z) * (rotOp q (k : ℤ) f z - f z) -
          sievedDunklCoeffA α β q N (i + k) (q ^ i / z) * (reflOp q i f z - f z) := by
      rw [reflOp_apply, reflOp_apply, rotOp_apply]
      have hqik : q ^ (i + k) / (q ^ i / z) = q ^ (k : ℤ) * z := by
        rw [pow_add, zpow_natCast]; field_simp [pow_ne_zero i hq0]
      rw [hqik]; ring
    have hperA (m : ℕ) : sievedDunklCoeffA α β q N (m + N) (q ^ i / z) =
        sievedDunklCoeffA α β q N m (q ^ i / z) := sievedDunklCoeffA_add_period α β hq m (q ^ i / z)
    have hsum_Ai : ∑ k ∈ range N, sievedDunklCoeffA α β q N (i + k) (q ^ i / z) =
        -sievedDunklCoeffB α β N (q ^ i / z) := by
      rw [@sum_range_add_of_periodic N (fun m ↦ sievedDunklCoeffA α β q N m (q ^ i / z)) hperA i]
      linear_combination
        -(neg_sum_sievedDunklCoeffA_eq_B α β hN hq (one_sub_refl_pow_two_mul_ne_zero hq i hz2N))
    rw [hreidx]; simp_rw [hterm]; rw [sum_sub_distrib, ← sum_mul, hsum_Ai]; ring
  have hdouble_E :
      ∑ i ∈ range N, sievedDunklCoeffA α β q N i z *
        (∑ k ∈ range N, sievedDunklCoeffA α β q N (i + k) (q ^ i / z) *
          (rotOp q (k : ℤ) f z - f z)) =
      ∑ k ∈ Ico 1 N, sievedRealLineCoeffE α β q N k z * (rotOp q (k : ℤ) f z - f z) := by
    simp_rw [mul_sum]; rw [sum_comm]
    have hinner (k : ℕ) :
        (∑ i ∈ range N, sievedDunklCoeffA α β q N i z *
          (sievedDunklCoeffA α β q N (i + k) (q ^ i / z) * (rotOp q (k : ℤ) f z - f z))) =
        sievedRealLineCoeffE α β q N k z * (rotOp q (k : ℤ) f z - f z) := by
      dsimp only [sievedRealLineCoeffE]; rw [sum_mul]; refine sum_congr rfl fun i _ ↦ by ring
    simp_rw [hinner]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, Nat.cast_zero, rotOp_zero, sub_self,
      mul_zero, zero_add]
  have hH_sum : sievedRealLineOpH α β q N f z = sievedRealLineOpH_sum α β q N f z := by
    dsimp only [sievedRealLineOpH]
    rw [sievedDunklOpL_def, sievedDunklOpL_def α β q N f z, hderiv_L]
    have hrefl_L : ∀ i ∈ range N,
        sievedDunklCoeffA α β q N i z *
          (reflOp q i (sievedDunklOpL α β q N f) z -
          (z * deriv f z +
            ∑ j ∈ range N, sievedDunklCoeffA α β q N j z * (reflOp q j f z - f z))) =
        sievedDunklCoeffA α β q N i z * (q ^ i / z * deriv f (q ^ i / z)) -
          sievedDunklCoeffA α β q N i z * (z * deriv f z) +
          sievedDunklCoeffA α β q N i z *
            (∑ k ∈ range N, sievedDunklCoeffA α β q N (i + k) (q ^ i / z) *
              (rotOp q (k : ℤ) f z - f z)) +
          sievedDunklCoeffA α β q N i z * sievedDunklCoeffB α β N (q ^ i / z) *
            (reflOp q i f z - f z) -
          sievedDunklCoeffA α β q N i z *
            (∑ j ∈ range N, sievedDunklCoeffA α β q N j z * (reflOp q j f z - f z)) := by
      intro i _
      rw [reflOp_apply, sievedDunklOpL_def, hinner_refl i]; ring
    rw [sum_congr rfl hrefl_L]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum_A, hdouble_E]
    dsimp only [sievedRealLineOpH_sum]
    have hD_sum : ∑ k ∈ range N, sievedRealLineCoeffD α β q N k z * (reflOp q k f z - f z) =
        (∑ k ∈ range N, sievedDunklCoeffA α β q N k z * sievedDunklCoeffB α β N (q ^ k / z) *
          (reflOp q k f z - f z)) +
        (sievedDunklCoeffB α β N z - (N : ℂ) * (α + β + 1)) *
          (∑ k ∈ range N, sievedDunklCoeffA α β q N k z * (reflOp q k f z - f z)) +
        z * ∑ k ∈ range N, deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) := by
      dsimp only [sievedRealLineCoeffD]; rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ by ring
    rw [hD_sum, ← sievedRealLineCoeffC_eq_of_B α β N hz2N]; ring
  rw [hH_sum, sievedRealLineOpH_sum_eq_refl α β hq f hz hz2N]

/-- Equivalence of the two explicit operators `sievedRealLineOpH_refl` and `sievedRealLineOpH_rot`
of **Theorem 6.2** (`\label{Prop4}`, Eq. (6.20)) on any inversion-symmetric
function $f(w^{-1}) = f(w)$. -/
theorem sievedRealLineOpH_refl_eq_rot_of_inv_symm (α β q : ℂ) {N : ℕ} (hN : 0 < N) {f : ℂ → ℂ}
    (hsym : ∀ w : ℂ, f w⁻¹ = f w) (z : ℂ) :
    sievedRealLineOpH_refl α β q N f z = sievedRealLineOpH_rot α β q N f z := by
  dsimp only [sievedRealLineOpH_refl, sievedRealLineOpH_rot]; congr 2
  have hterm (k : ℕ) :
      deriv (sievedDunklCoeffA α β q N k) z * (reflOp q k f z - f z) =
        deriv (sievedDunklCoeffA α β q N k) z * (rotOp q (-(k : ℤ)) f z - f z) := by
    rw [reflOp_eq_rotOp_of_inv_symm q k hsym z]
  simp_rw [hterm]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, Nat.cast_zero, neg_zero, rotOp_zero,
    sub_self, mul_zero, zero_add]

/-- Every Laurent polynomial evaluation `laurentEval p` is infinitely differentiable away from $0$,
so its first derivative is differentiable at every $z \ne 0$. -/
theorem differentiableAt_deriv_laurentEval (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (deriv (laurentEval p)) z := by
  have hnhds : deriv (laurentEval p) =ᶠ[nhds z] fun w ↦ w⁻¹ * laurentEval (laurentZDeriv p) w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    rw [← z_mul_deriv_laurentEval p hw, inv_mul_cancel_left₀ hw]
  exact (((hasDerivAt_inv hz).mul
    (hasDerivAt_laurentEval (laurentZDeriv p) hz)).differentiableAt).congr_of_eventuallyEq hnhds

/-- **Theorem 6.2 for Laurent Polynomials** (`\label{Prop4}`, Eq. (6.20a)): for any Laurent
polynomial $p \in \mathbb{C}[z, z^{-1}]$, $H(N)(\mathrm{laurentEval}\ p)(z) =
H_{\mathrm{refl}}(N)(\mathrm{laurentEval}\ p)(z)$. -/
theorem sievedRealLineOpH_laurentEval_eq_refl (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (p : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0)
    (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (laurentEval p) z =
      sievedRealLineOpH_refl α β q N (laurentEval p) z :=
  sievedRealLineOpH_eq_refl α β hN hq hz hz2N
    (hasDerivAt_laurentEval p hz).differentiableAt (differentiableAt_deriv_laurentEval p hz)
    (fun k _ ↦ (hasDerivAt_laurentEval p
      (div_ne_zero (pow_ne_zero k (hq.ne_zero hN.ne')) hz)).differentiableAt)

/-- **Theorem 6.2 for Symmetric Polynomials** (`\label{Prop4}`, Eq. (6.20)):
for any polynomial $P \in \mathbb{C}[x]$ (in particular $P_n(x; N)$ and $Q_n(x; N)$) evaluated at
$x = z + z^{-1}$, $H(N)$ coincides with both `sievedRealLineOpH_refl` and
`sievedRealLineOpH_rot`. -/
theorem sievedRealLineOpH_eval_add_inv_eq_refl_and_rot (α β : ℂ) {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q N) (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0)
    (hz2N : 1 - z ^ (2 * N) ≠ 0) :
    sievedRealLineOpH α β q N (fun w ↦ P.eval (w + w⁻¹)) z =
        sievedRealLineOpH_refl α β q N (fun w ↦ P.eval (w + w⁻¹)) z ∧
      sievedRealLineOpH_refl α β q N (fun w ↦ P.eval (w + w⁻¹)) z =
        sievedRealLineOpH_rot α β q N (fun w ↦ P.eval (w + w⁻¹)) z := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hfun (w : ℂ) (hw : w ≠ 0) : P.eval (w + w⁻¹) = laurentEval (toSymLaurent P) w :=
    (laurentEval_toSymLaurent P hw).symm
  have hnhds : (fun w ↦ P.eval (w + w⁻¹)) =ᶠ[nhds z] laurentEval (toSymLaurent P) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw using hfun w hw
  have hf1 : DifferentiableAt ℂ (fun w ↦ P.eval (w + w⁻¹)) z :=
    ((hasDerivAt_laurentEval (toSymLaurent P) hz).differentiableAt).congr_of_eventuallyEq hnhds
  have hf2 : DifferentiableAt ℂ (deriv (fun w ↦ P.eval (w + w⁻¹))) z :=
    (differentiableAt_deriv_laurentEval (toSymLaurent P) hz).congr_of_eventuallyEq hnhds.deriv
  have hf_refl : ∀ k ∈ range N, DifferentiableAt ℂ (fun w ↦ P.eval (w + w⁻¹)) (q ^ k / z) := by
    intro k _
    have hqkz : q ^ k / z ≠ 0 := div_ne_zero (pow_ne_zero k hq0) hz
    have hnhds_k : (fun w ↦ P.eval (w + w⁻¹)) =ᶠ[nhds (q ^ k / z)]
        laurentEval (toSymLaurent P) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hqkz] with w hw using hfun w hw
    exact ((hasDerivAt_laurentEval (toSymLaurent P) hqkz).differentiableAt).congr_of_eventuallyEq
      hnhds_k
  exact ⟨sievedRealLineOpH_eq_refl α β hN hq hz hz2N hf1 hf2 hf_refl,
    sievedRealLineOpH_refl_eq_rot_of_inv_symm α β q hN (fun w ↦ by rw [inv_inv, add_comm]) z⟩

end Papers.arxiv_2507_03862
