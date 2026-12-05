module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2511_18300.LatticeCKP

/-!
# Elliptic Direct Linearisation Scheme and Lax Triplet for the Lattice CKP Equation

This module formalizes the elliptic direct linearisation (DL) scheme for the lattice CKP
equation, the dynamical shift relations for $\tau$, $u$, $v_\alpha$, $w_\alpha$, and
$s_{\alpha,\beta}$, the derivation of the elliptically parametrized and parameter-free lattice CKP
equations, the coupled $(u, v, s)$ lattice system, and the Lax triplet (Sections 2 and 3 of
`arXiv:2511.18300v1`, `Ell-CKP.tex`).

## Main definitions

* `Papers.arxiv_2511_18300.spectralVec`, `Papers.arxiv_2511_18300.indexRaise`: the infinite
  spectral power vector $\boldsymbol{c}_\kappa = (\kappa^i)_{i \in \mathbb{Z}}$ and index-raising
  shift operator $\boldsymbol{\Lambda}$ (`\eqref{c:operator}`).
* `Papers.arxiv_2511_18300.ckpLeftFactor`, `Papers.arxiv_2511_18300.ckpRightFactor`: the
  CKP plane-wave shift multipliers $\mathcal{L}_{\mathsf{p}}(\kappa) = \Phi_{\mathsf{p}}(\kappa) /
  \Phi_{\mathsf{p}}(-\kappa)$ and $\mathcal{R}_{\mathsf{p}}(\kappa') =
  \Phi_{\mathsf{p}}(-\kappa') / \Phi_{\mathsf{p}}(\kappa')$ (`\eqref{eq:rhoa-CKP}`).
* `Papers.arxiv_2511_18300.ckpParam`: the linear lattice trajectory
  $\xi_{n,m,l} = \xi_0 - 2n\delta - 2m\varepsilon - 2l\nu$ (`\eqref{eq:xi}`).

## Main results

* `Papers.arxiv_2511_18300.cauchyKernel_ckp_shift_id`: pointwise CKP elliptic Cauchy-kernel
  shift relation (`\eqref{eq:Omega-CKP-dd}`).
* `Papers.arxiv_2511_18300.dlMatrix_wave_compact`: algebraic matrix DL identity expressing the
  linear integral equation solution via $\boldsymbol{U}_\xi$ (`\eqref{eq:uk}`, `\eqref{eq:U}`).
* `Papers.arxiv_2511_18300.vShift_diag_eq_tau_ratio`: derivation of `\eqref{eq:V-dyna-a}` from
  `\eqref{eq:ua-dyna-a}` and `\eqref{shift-tau-CKP}`.
* `Papers.arxiv_2511_18300.sShift_spec_delta`,
  `Papers.arxiv_2511_18300.sShift_involution_delta`, `Papers.arxiv_2511_18300.sShift_ratio_eps`,
  `Papers.arxiv_2511_18300.sShift_ratio_nu`, `Papers.arxiv_2511_18300.sShift_spec_neg_delta`,
  `Papers.arxiv_2511_18300.sShift_sq_eps`, `Papers.arxiv_2511_18300.sShift_three_param_eps_nu`:
  all seven parameter specializations of `\eqref{eq:S-dyna-abp}`
  (`\eqref{eq:S-dyn-bp}`–`\eqref{eq:S-dyna-pqr-2}`).
* `Papers.arxiv_2511_18300.one_sub_hKernel_mul_s_sq_of_tau`: representation of
  $(1 - \boldsymbol{h}(\xi,\delta,\varepsilon)s_{\delta,\varepsilon})^2$ in terms of
  $f = \sigma(\xi)\tau$ (`\eqref{rel:CKP-f}`, `\eqref{eq:S-dyna-dv-3}`).
* `Papers.arxiv_2511_18300.isEllipticLatticeCKPPhi_of_sShift_and_tau`,
  `Papers.arxiv_2511_18300.isEllipticLatticeCKP_of_sShift_and_tau`,
  `Papers.arxiv_2511_18300.isLatticeCKP_of_sShift_and_tau`: derivation of `\eqref{eq:CKP-tau-ff}`,
  `\eqref{eq:CKP-tau-f}`, and `\eqref{eq:CKP}`.
* `Papers.arxiv_2511_18300.coupledUVSSystem_first_dir`: derivation of the coupled
  $(u, v_\alpha, v_\beta, s_{\alpha,\beta})$ lattice equation (`\eqref{eq:uvssyst-t}`).
* `Papers.arxiv_2511_18300.laxTriplet_first_eq`: derivation of the Lax triplet equation
  (Section 3.3, line 839).

## Source correspondence

* `Ell-CKP.tex`:
  - Section 2.1, `\eqref{c:operator}`, `\eqref{eq:uk}`, `\eqref{eq:U}`:
    `spectralVec`, `indexRaise`, `dlMatrix_wave_compact`.
  - Section 3.1, `\eqref{eq:Omega-CKP-dd}`, `\eqref{eq:xi}`: `ckpLeftFactor`, `ckpRightFactor`,
    `cauchyKernel_ckp_shift_id`, `ckpParam`.
  - Section 3.1, `\eqref{eq:V-dyna-a}`, `\eqref{eq:S-dyn-bp}`–`\eqref{eq:S-dyna-pqr-2}`:
    `vShift_diag_eq_tau_ratio` and `sShift_*` theorems.
  - Section 3.2, `\eqref{rel:CKP-f}`, `\eqref{eq:CKP-tau-ff}`, `\eqref{eq:CKP-tau-f}`,
    `\eqref{eq:CKP}`, `\eqref{eq:uvssyst}`: `one_sub_hKernel_mul_s_sq_of_tau`,
    `isEllipticLatticeCKPPhi_of_sShift_and_tau`, `isEllipticLatticeCKP_of_sShift_and_tau`,
    `isLatticeCKP_of_sShift_and_tau`, `coupledUVSSystem_first_dir`.
  - Section 3.3, `\eqref{eq:psi-d}`–`\eqref{eq:psi}` and Lax triplet: `laxTriplet_first_eq`.

## Formalization Notes

* In `Ell-CKP.tex`, Section 3.1, `\eqref{eq:S-dyna-pqr-1}` and
  `\eqref{eq:S-dyna-pqr-2}` (lines 729–737): the fraction in `\eqref{eq:S-dyna-pqr-1}` has an
  inverted sign (the two terms inside the numerator are reversed relative to
  `\eqref{eq:S-dyna-abp}`), and the second term in `\eqref{eq:S-dyna-pqr-2}` prints `+` instead
  of `-`. Theorem `sShift_three_param_eps_nu` formalizes the exact `-` form following from
  `\eqref{eq:S-dyna-abp}`, `\eqref{eq:S-dyna-dn-1}`, and `\eqref{re-kai-2}` (while
  `\eqref{eq:CKP-tau-ff}` is unaffected upon squaring).
* In `Ell-CKP.tex`, Section 3.2, `\eqref{eq:uvssyst}` (lines
  789–796), the second term on the left-hand side of each of the three equations is printed with
  a `+` sign instead of `-`. Theorem `coupledUVSSystem_first_dir` proves the exact equation
  following from `\eqref{eq:uvrel}`, `\eqref{eq:ua-dyna-a}`, and `\eqref{eq:S-dyna-abp}` (with
  `-`); see `README.md#formalization-notes`.
* In `Ell-CKP.tex`, Section 3.3, line 839 (Lax triplet), the
  third-term denominator prints `\widetilde{v_\varepsilon}` instead of `\widetilde{v_\delta}`.
  Theorem `laxTriplet_first_eq` (and cyclic counterparts) prove the exact Lax equation with
  `v_d_shift`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### Spectral vectors, index-raising operators, and elliptic Cauchy kernel
(`\eqref{c:operator}`) -/

/-- Infinite spectral power vector $\boldsymbol{c}_\kappa = (\kappa^i)_{i \in \mathbb{Z}}$
(`\eqref{c:operator}`). -/
@[expose] def spectralVec (κ : ℂ) (i : ℤ) : ℂ := κ ^ i

/-- Pointwise formula for `spectralVec`. -/
@[simp, grind =]
theorem spectralVec_apply (κ : ℂ) (i : ℤ) : spectralVec κ i = κ ^ i := rfl

/-- Index-raising shift operator $(\boldsymbol{\Lambda} v)_i = v_{i+1}$ on bilateral sequences
(`\eqref{c:operator}`). -/
@[expose] def indexRaise (v : ℤ → ℂ) (i : ℤ) : ℂ := v (i + 1)

/-- Eigenvector property
$(\boldsymbol{\Lambda}\boldsymbol{c}_\kappa)_i = \kappa (\boldsymbol{c}_\kappa)_i$
for $\kappa \neq 0$ (`\eqref{c:operator}`). -/
theorem indexRaise_spectralVec {κ : ℂ} (hκ : κ ≠ 0) (i : ℤ) :
    indexRaise (spectralVec κ) i = κ * spectralVec κ i := by
  simp only [indexRaise, spectralVec, zpow_add₀ hκ, zpow_one]
  ring

/-- Left CKP plane-wave shift multiplier
$\mathcal{L}_{\mathsf{p}}(\kappa) = \frac{\Phi_{\mathsf{p}}(\kappa)}{\Phi_{\mathsf{p}}(-\kappa)}$
(`\eqref{eq:rhoa-CKP}`). -/
@[expose] def ckpLeftFactor (L : PeriodPair) (p κ : ℂ) : ℂ :=
  lamePhi L p κ / lamePhi L p (-κ)

/-- Definitional unfolding of `ckpLeftFactor`. -/
theorem ckpLeftFactor_def (L : PeriodPair) (p κ : ℂ) :
    ckpLeftFactor L p κ = lamePhi L p κ / lamePhi L p (-κ) := rfl

/-- Right CKP plane-wave shift multiplier
$\mathcal{R}_{\mathsf{p}}(\kappa') = \frac{\Phi_{\mathsf{p}}(-\kappa')}{\Phi_{\mathsf{p}}(\kappa')}$
(`\eqref{eq:PWFshifts}`). -/
@[expose] def ckpRightFactor (L : PeriodPair) (p κ' : ℂ) : ℂ :=
  lamePhi L p (-κ') / lamePhi L p κ'

/-- Reciprocal relation
$\mathcal{R}_{\mathsf{p}}(\kappa) = \mathcal{L}_{\mathsf{p}}(\kappa)^{-1}$. -/
theorem ckpRightFactor_eq_inv_ckpLeftFactor (L : PeriodPair) (p κ : ℂ) :
    ckpRightFactor L p κ = (ckpLeftFactor L p κ)⁻¹ := by
  simp only [ckpRightFactor, ckpLeftFactor, inv_div]

/-- Pointwise CKP elliptic Cauchy-kernel shift identity (`\eqref{eq:Omega-CKP-dd}`):
$\Phi_{\xi - 2\delta}(\kappa' + \kappa)\,\mathcal{L}_\delta(\kappa) -
\mathcal{R}_\delta(\kappa')\,\Phi_\xi(\kappa' + \kappa) =
\sigma(2\delta)\,\Phi_{\xi - 2\delta}(\kappa' + \delta)\,\Phi_\xi(\kappa - \delta)$. -/
theorem cauchyKernel_ckp_shift_id (L : PeriodPair) {δ ξ κ κ' : ℂ}
    (hδ : δ ∉ L.lattice) (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice)
    (hξ2δ : ξ - 2 * δ ∉ L.lattice) (hκ : κ ∉ L.lattice) (hκ' : κ' ∉ L.lattice)
    (hκδ : κ - δ ∉ L.lattice) (hκ'nδ : κ' + δ ∉ L.lattice)
    (hκ'κ : κ' + κ ∉ L.lattice) :
    lamePhi L (ξ - 2 * δ) (κ' + κ) * ckpLeftFactor L δ κ -
        ckpRightFactor L δ κ' * lamePhi L ξ (κ' + κ) =
      L.weierstrassSigma (2 * δ) *
        lamePhi L (ξ - 2 * δ) (κ' + δ) * lamePhi L ξ (κ - δ) := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnκ : -κ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hκ
  have hp1 : lamePhi L δ (-κ) ≠ 0 :=
    lamePhi_ne_zero L hδ hnκ (by rwa [show δ + -κ = -(κ - δ) by ring, L.lattice.neg_mem_iff])
  have hp2 : lamePhi L δ κ' ≠ 0 := lamePhi_ne_zero L hδ hκ' (by rwa [add_comm] at hκ'nδ)
  have hneg : lamePhi L (-δ) κ = -lamePhi L δ (-κ) := by
    simpa [neg_neg] using lamePhi_neg_neg L δ (-κ)
  have hid := lamePhi_ckp_cauchy_identity L hδ hξ hξδ hξ2δ hκ hκ' hκδ hκ'nδ
    (by rwa [add_comm] at hκ'κ)
  have hcomb : lamePhi L δ κ' * lamePhi L δ κ * lamePhi L (ξ - 2 * δ) (κ' + κ) -
      lamePhi L δ (-κ') * lamePhi L δ (-κ) * lamePhi L ξ (κ' + κ) =
    -L.weierstrassSigma (2 * δ) * lamePhi L (-δ) κ * lamePhi L δ κ' *
      lamePhi L (ξ - 2 * δ) (κ' + δ) * lamePhi L ξ (κ - δ) := by
    have h1 := hid.1.trans hid.2
    rwa [add_comm κ κ'] at h1
  rw [hneg] at hcomb
  simp only [ckpLeftFactor, ckpRightFactor]
  field_simp [hp1, hp2]
  linear_combination hcomb

/-- Algebraic matrix DL identity (`\eqref{eq:uk}`, `\eqref{eq:U}`): when
$\boldsymbol{U} = \boldsymbol{\Phi}_L \boldsymbol{C}
(\boldsymbol{1} + \boldsymbol{\Omega}\boldsymbol{C})^{-1} \boldsymbol{\Phi}_R$
and $(\boldsymbol{1} + \boldsymbol{\Omega}\boldsymbol{C}) W = \boldsymbol{1}$,
$(\boldsymbol{\Phi}_L - \boldsymbol{U}\boldsymbol{\Phi}_R^{-1}\boldsymbol{\Omega}) \boldsymbol{C} =
\boldsymbol{U}\boldsymbol{\Phi}_R^{-1}$. -/
theorem dlMatrix_wave_compact {N : ℕ}
    (ΦL ΦR ΦRInv C Ω W : Matrix (Fin N) (Fin N) ℂ)
    (hΦR : ΦR * ΦRInv = 1)
    (hW : (1 + Ω * C) * W = 1) :
    let U := ΦL * C * W * ΦR
    (ΦL - U * ΦRInv * Ω) * C = U * ΦRInv := by
  intro U
  have hdet : IsUnit (1 + Ω * C).det := Matrix.isUnit_det_of_right_inverse hW
  have hW' : W * (1 + Ω * C) = 1 := by
    calc W * (1 + Ω * C) = ((1 + Ω * C)⁻¹ * (1 + Ω * C)) * (W * (1 + Ω * C)) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 + Ω * C)⁻¹ * (((1 + Ω * C) * W) * (1 + Ω * C)) := by
          simp only [Matrix.mul_assoc]
      _ = (1 + Ω * C)⁻¹ * (1 + Ω * C) := by rw [hW, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul _ hdet
  have hU : U * ΦRInv = ΦL * C * W := by
    dsimp [U]
    calc ΦL * C * W * ΦR * ΦRInv = ΦL * C * W * (ΦR * ΦRInv) := by simp [Matrix.mul_assoc]
      _ = ΦL * C * W := by rw [hΦR, Matrix.mul_one]
  rw [hU]
  calc (ΦL - ΦL * C * W * Ω) * C = ΦL * C - ΦL * C * W * (Ω * C) := by
        simp [Matrix.sub_mul, Matrix.mul_assoc]
    _ = ΦL * C * (1 - W * (Ω * C)) := by
        simp [Matrix.mul_sub, Matrix.mul_assoc]
    _ = ΦL * C * (W * (1 + Ω * C) - W * (Ω * C)) := by rw [hW']
    _ = ΦL * C * W := by
        have hdiff : W * (1 + Ω * C) - W * (Ω * C) = W := by
          rw [Matrix.mul_add, Matrix.mul_one, add_sub_cancel_right]
        rw [hdiff]

/-- Adjoint algebraic matrix DL identity (`\eqref{eq:tuk}`, `\eqref{eq:U}`): when
$\boldsymbol{U} = \boldsymbol{\Phi}_L \boldsymbol{C}
(\boldsymbol{1} + \boldsymbol{\Omega}\boldsymbol{C})^{-1} \boldsymbol{\Phi}_R$
and $(\boldsymbol{1} + \boldsymbol{\Omega}\boldsymbol{C}) W = \boldsymbol{1}$,
$\boldsymbol{C}(\boldsymbol{\Phi}_R - \boldsymbol{\Omega}\boldsymbol{\Phi}_L^{-1}\boldsymbol{U})
= \boldsymbol{\Phi}_L^{-1}\boldsymbol{U}$. -/
theorem dlMatrix_adjoint_wave_compact {N : ℕ}
    (ΦL ΦLInv ΦR C Ω W : Matrix (Fin N) (Fin N) ℂ)
    (hΦL : ΦLInv * ΦL = 1)
    (hW : (1 + Ω * C) * W = 1) :
    let U := ΦL * C * W * ΦR
    C * (ΦR - Ω * ΦLInv * U) = ΦLInv * U := by
  intro U
  have hU : ΦLInv * U = C * W * ΦR := by
    dsimp [U]
    calc ΦLInv * (ΦL * C * W * ΦR) = (ΦLInv * ΦL) * C * W * ΦR := by
          simp only [Matrix.mul_assoc]
      _ = C * W * ΦR := by rw [hΦL, Matrix.one_mul]
  rw [Matrix.mul_assoc Ω ΦLInv U, hU]
  calc C * (ΦR - Ω * (C * W * ΦR))
      = C * ((1 - Ω * (C * W)) * ΦR) := by
          simp [Matrix.sub_mul, Matrix.mul_assoc]
    _ = C * (((1 + Ω * C) * W - Ω * (C * W)) * ΦR) := by rw [hW]
    _ = C * W * ΦR := by
          have hdiff : (1 + Ω * C) * W - Ω * (C * W) = W := by
            rw [Matrix.add_mul, Matrix.one_mul, ← Matrix.mul_assoc Ω C W, add_sub_cancel_right]
          rw [hdiff, Matrix.mul_assoc]

/-! ### Lattice parameter trajectory and fundamental $\boldsymbol{h}$-kernel symmetries -/

/-- The discrete lattice spectral parameter trajectory
$\xi_{n,m,l} = \xi_0 - 2n\delta - 2m\varepsilon - 2l\nu$ (`\eqref{eq:xi}`). -/
@[expose] def ckpParam (ξ₀ δ ε ν : ℂ) (n m l : ℤ) : ℂ :=
  ξ₀ - 2 * n * δ - 2 * m * ε - 2 * l * ν

/-- Definitional unfolding of `ckpParam`. -/
theorem ckpParam_def (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν n m l = ξ₀ - 2 * n * δ - 2 * m * ε - 2 * l * ν := rfl

@[simp, grind =]
theorem ckpParam_shiftN (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν (n + 1) m l = ckpParam ξ₀ δ ε ν n m l - 2 * δ := by
  simp only [ckpParam]; push_cast; ring

@[simp, grind =]
theorem ckpParam_shiftM (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν n (m + 1) l = ckpParam ξ₀ δ ε ν n m l - 2 * ε := by
  simp only [ckpParam]; push_cast; ring

@[simp, grind =]
theorem ckpParam_shiftL (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν n m (l + 1) = ckpParam ξ₀ δ ε ν n m l - 2 * ν := by
  simp only [ckpParam]; push_cast; ring

@[simp, grind =]
theorem ckpParam_unshiftN (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν (n - 1) m l = ckpParam ξ₀ δ ε ν n m l + 2 * δ := by
  simp only [ckpParam]; push_cast; ring

@[simp, grind =]
theorem ckpParam_unshiftM (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν n (m - 1) l = ckpParam ξ₀ δ ε ν n m l + 2 * ε := by
  simp only [ckpParam]; push_cast; ring

@[simp, grind =]
theorem ckpParam_unshiftL (ξ₀ δ ε ν : ℂ) (n m l : ℤ) :
    ckpParam ξ₀ δ ε ν n m (l - 1) = ckpParam ξ₀ δ ε ν n m l + 2 * ν := by
  simp only [ckpParam]; push_cast; ring

/-- Vanishing $\boldsymbol{h}(\xi, -\delta, \delta) = 0$. -/
@[simp, grind =]
theorem hKernel_self_neg (L : PeriodPair) (ξ δ : ℂ) :
    hKernel L ξ (-δ) δ = 0 := by
  simp only [hKernel_def, L.weierstrassZeta_neg, show ξ + -δ + δ = ξ by ring]
  ring

/-- Vanishing $\boldsymbol{h}(\xi, \delta, -\delta) = 0$. -/
@[simp, grind =]
theorem hKernel_neg_self (L : PeriodPair) (ξ δ : ℂ) :
    hKernel L ξ δ (-δ) = 0 := by
  simp only [hKernel_def, L.weierstrassZeta_neg, show ξ + δ + -δ = ξ by ring]
  ring

/-- Skew antisymmetry
$\boldsymbol{h}(\xi - 2\delta, \delta, \delta) = -\boldsymbol{h}(\xi, -\delta, -\delta)$. -/
theorem hKernel_shift_neg_symm (L : PeriodPair) (ξ δ : ℂ) :
    hKernel L (ξ - 2 * δ) δ δ = -hKernel L ξ (-δ) (-δ) := by
  simp only [hKernel_def, L.weierstrassZeta_neg,
    show ξ - 2 * δ + δ + δ = ξ by ring, show ξ + -δ + -δ = ξ - 2 * δ by ring]
  ring

/-! ### Dynamical shift relations for $v_\alpha$, $s_{\alpha,\beta}$, and $\tau$ (Section 3.1) -/

/-- Derivation of `\eqref{eq:V-dyna-a}`:
$\frac{\widetilde{v_\delta}}{v_{-\delta}} =
1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \delta)\,\widetilde{s_{\delta,\delta}} =
\frac{\tau}{\widetilde{\tau}}$. -/
theorem vShift_diag_eq_tau_ratio (L : PeriodPair)
    (ξ δ v_d v_d_shift v_nd s_dd_shift tau tau_shift : ℂ)
    (hv_nd : v_nd ≠ 0) (htau_shift : tau_shift ≠ 0)
    (hh_dd : hKernel L (ξ - 2 * δ) δ δ ≠ 0)
    (h_ua : v_d_shift - (hKernel L ξ (-δ) δ / hKernel L (ξ - 2 * δ) δ δ) * v_d =
      hKernel L ξ (-δ) (-δ) * (s_dd_shift - 1 / hKernel L (ξ - 2 * δ) δ δ) * v_nd)
    (h_tau : tau = (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) * tau_shift) :
    v_d_shift / v_nd = 1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift ∧
      1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift = tau / tau_shift := by
  have hneg : hKernel L ξ (-δ) (-δ) = -hKernel L (ξ - 2 * δ) δ δ := by
    rw [hKernel_shift_neg_symm, neg_neg]
  rw [hKernel_self_neg, zero_div, zero_mul, sub_zero, hneg] at h_ua
  constructor
  · rw [div_eq_iff hv_nd]
    calc v_d_shift = -hKernel L (ξ - 2 * δ) δ δ *
          (s_dd_shift - 1 / hKernel L (ξ - 2 * δ) δ δ) * v_nd := h_ua
      _ = (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) * v_nd := by
          field_simp [hh_dd]
          ring
  · rw [eq_div_iff htau_shift]
    exact h_tau.symm

/-- Specialization $\alpha = \delta$ of `\eqref{eq:S-dyna-abp}` (`\eqref{eq:S-dyn-bp}`):
$\boldsymbol{h}(\widetilde{\xi}, \delta, \beta)\,\widetilde{s_{\delta,\beta}} +
(1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \delta)\,\widetilde{s_{\delta,\delta}})
(1 - \boldsymbol{h}(\xi, -\delta, \beta)\,s_{-\delta,\beta}) = 1$. -/
theorem sShift_spec_delta (L : PeriodPair) (ξ δ β s_db s_db_shift s_dd_shift s_ndb : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hS : (hKernel L ξ δ (-δ) * hKernel L ξ (-δ) β * s_db -
        hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) δ β * s_db_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) *
          (1 - hKernel L ξ (-δ) β * s_ndb) = 1) :
    hKernel L (ξ - 2 * δ) δ β * s_db_shift +
      (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) *
        (1 - hKernel L ξ (-δ) β * s_ndb) = 1 := by
  rw [hKernel_neg_self, zero_mul, zero_mul, zero_sub, hKernel_shift_neg_symm] at hS
  rw [hKernel_shift_neg_symm]
  field_simp [hh_ndnd] at hS ⊢
  linear_combination hS

/-- Specialization $\alpha = \delta, \beta = -\delta$ of `\eqref{eq:S-dyna-abp}`:
$(1 - \boldsymbol{h}(\xi, -\delta, -\delta)\,s_{-\delta,-\delta})
(1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \delta)\,\widetilde{s_{\delta,\delta}}) = 1$. -/
theorem sShift_involution_delta (L : PeriodPair) (ξ δ s_dnd s_dnd_shift s_dd_shift s_ndnd : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hS : (hKernel L ξ δ (-δ) * hKernel L ξ (-δ) (-δ) * s_dnd -
        hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) δ (-δ) * s_dnd_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) *
          (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) = 1) :
    (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) *
      (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) = 1 := by
  have h1 := sShift_spec_delta L ξ δ (-δ) s_dnd s_dnd_shift s_dd_shift s_ndnd hh_ndnd hS
  rw [hKernel_neg_self, zero_mul, zero_add, mul_comm] at h1
  exact h1

/-- Specialization $\alpha = \delta, \beta = \varepsilon$ (`\eqref{eq:S-dyna-dv-1}`):
$\frac{1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \varepsilon)\,\widetilde{s_{\delta,\varepsilon}}}
{1 - \boldsymbol{h}(\xi, -\delta, \varepsilon)\,s_{-\delta,\varepsilon}} =
\frac{\tau}{\widetilde{\tau}}$. -/
theorem sShift_ratio_eps (L : PeriodPair) (ξ δ ε s_de s_de_shift s_dd_shift s_nde tau tau_shift : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hden : 1 - hKernel L ξ (-δ) ε * s_nde ≠ 0)
    (htau_shift : tau_shift ≠ 0)
    (hS : (hKernel L ξ δ (-δ) * hKernel L ξ (-δ) ε * s_de -
        hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) δ ε * s_de_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) *
          (1 - hKernel L ξ (-δ) ε * s_nde) = 1)
    (h_tau : tau = (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) * tau_shift) :
    (1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) / (1 - hKernel L ξ (-δ) ε * s_nde) =
      tau / tau_shift := by
  have h1 := sShift_spec_delta L ξ δ ε s_de s_de_shift s_dd_shift s_nde hh_ndnd hS
  have h2 : 1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift =
      (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) * (1 - hKernel L ξ (-δ) ε * s_nde) := by
    linear_combination -h1
  rw [h2, mul_div_cancel_right₀ _ hden, eq_div_iff htau_shift]
  exact h_tau.symm

/-- Specialization $\alpha = \delta, \beta = \nu$ (`\eqref{eq:S-dyna-dn-1}`):
$\frac{1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \nu)\,\widetilde{s_{\delta,\nu}}}
{1 - \boldsymbol{h}(\xi, -\delta, \nu)\,s_{-\delta,\nu}} =
\frac{\tau}{\widetilde{\tau}}$. -/
theorem sShift_ratio_nu (L : PeriodPair) (ξ δ ν s_dn s_dn_shift s_dd_shift s_ndn tau tau_shift : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hden : 1 - hKernel L ξ (-δ) ν * s_ndn ≠ 0)
    (htau_shift : tau_shift ≠ 0)
    (hS : (hKernel L ξ δ (-δ) * hKernel L ξ (-δ) ν * s_dn -
        hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) *
          (1 - hKernel L ξ (-δ) ν * s_ndn) = 1)
    (h_tau : tau = (1 - hKernel L (ξ - 2 * δ) δ δ * s_dd_shift) * tau_shift) :
    (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) / (1 - hKernel L ξ (-δ) ν * s_ndn) =
      tau / tau_shift :=
  sShift_ratio_eps L ξ δ ν s_dn s_dn_shift s_dd_shift s_ndn tau tau_shift hh_ndnd hden htau_shift
    hS h_tau

/-- Specialization $\beta = -\delta$ (`\eqref{eq:S-dyna-ap-}` and `\eqref{eq:S-dyna-ap}`):
$(1 - \boldsymbol{h}(\widetilde{\xi}, \alpha, \delta)\,\widetilde{s_{\alpha,\delta}})
(1 - \boldsymbol{h}(\xi, -\delta, -\delta)\,s_{-\delta,-\delta}) +
\boldsymbol{h}(\xi, \alpha, -\delta)\,s_{\alpha,-\delta} = 1$, and its ratio form. -/
theorem sShift_spec_neg_delta (L : PeriodPair)
    (ξ δ α s_and s_and_shift s_ad_shift s_ndnd tau tau_shift : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hden : 1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift ≠ 0)
    (htau : tau ≠ 0)
    (hS : (hKernel L ξ α (-δ) * hKernel L ξ (-δ) (-δ) * s_and -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ (-δ) * s_and_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
          (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) = 1)
    (h_tau_fwd : tau_shift = (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) * tau) :
    (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
        (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) +
      hKernel L ξ α (-δ) * s_and = 1 ∧
    (1 - hKernel L ξ α (-δ) * s_and) / (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) =
      tau_shift / tau := by
  rw [hKernel_neg_self, mul_zero, zero_mul, sub_zero] at hS
  have hS' : (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
      (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) + hKernel L ξ α (-δ) * s_and = 1 := by
    field_simp [hh_ndnd] at hS
    ring_nf at hS ⊢
    linear_combination hS
  refine ⟨hS', ?_⟩
  have h1 : 1 - hKernel L ξ α (-δ) * s_and =
      (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) * (1 - hKernel L ξ (-δ) (-δ) * s_ndnd) := by
    linear_combination -hS'
  rw [h1, mul_div_cancel_left₀ _ hden, eq_div_iff htau]
  exact h_tau_fwd.symm

/-- Specialization $\alpha = \beta = \varepsilon$ (`\eqref{eq:S-dyn-pq2}`):
$(1 - \boldsymbol{h}(\widetilde{\xi}, \delta, \varepsilon)\,\widetilde{s_{\delta,\varepsilon}})^2
\frac{\widetilde{\tau}}{\tau} = 1 + \frac{1}{\boldsymbol{h}(\xi, -\delta, -\delta)}
\big(\boldsymbol{h}^2(\widetilde{\xi}, \delta, \varepsilon)\,
\widetilde{s_{\varepsilon,\varepsilon}} -
\boldsymbol{h}^2(\xi, -\delta, \varepsilon)\,s_{\varepsilon,\varepsilon}\big)$. -/
theorem sShift_sq_eps (L : PeriodPair)
    (ξ δ ε s_ee s_ee_shift s_de_shift s_nde tau tau_shift : ℂ)
    (htau : tau ≠ 0) (htau_shift : tau_shift ≠ 0)
    (h_ratio : (1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) / (1 - hKernel L ξ (-δ) ε * s_nde) =
      tau / tau_shift)
    (hS : (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ε * s_ee -
        hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ε * s_ee_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) ε δ * s_de_shift) *
          (1 - hKernel L ξ (-δ) ε * s_nde) = 1) :
    (1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) ^ 2 * (tau_shift / tau) =
      1 + (1 / hKernel L ξ (-δ) (-δ)) *
        (hKernel L (ξ - 2 * δ) δ ε ^ 2 * s_ee_shift -
          hKernel L ξ (-δ) ε ^ 2 * s_ee) := by
  have hc1 : hKernel L ξ ε (-δ) = hKernel L ξ (-δ) ε := hKernel_comm_right L ξ ε (-δ)
  have hc2 : hKernel L (ξ - 2 * δ) ε δ = hKernel L (ξ - 2 * δ) δ ε :=
    hKernel_comm_right L (ξ - 2 * δ) ε δ
  rw [hc1, hc2] at hS
  have hnde_eq : tau * (1 - hKernel L ξ (-δ) ε * s_nde) =
      (1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) * tau_shift := by
    by_cases h0 : 1 - hKernel L ξ (-δ) ε * s_nde = 0
    · rw [h0, div_zero] at h_ratio
      have ht0 : tau = 0 := (div_eq_zero_iff.mp h_ratio.symm).resolve_right htau_shift
      exact absurd ht0 htau
    · rw [div_eq_div_iff h0 htau_shift] at h_ratio
      exact h_ratio.symm
  simp only [div_eq_mul_inv] at hS ⊢
  have hprod : (1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) *
      (1 - hKernel L ξ (-δ) ε * s_nde) =
    1 + 1 * (hKernel L ξ (-δ) (-δ))⁻¹ *
      (hKernel L (ξ - 2 * δ) δ ε ^ 2 * s_ee_shift -
        hKernel L ξ (-δ) ε ^ 2 * s_ee) := by
    linear_combination hS
  rw [← hprod, ← div_eq_mul_inv]
  field_simp [htau]
  linear_combination -(1 - hKernel L (ξ - 2 * δ) δ ε * s_de_shift) * hnde_eq

/-- Specialization $\alpha = \varepsilon, \beta = \nu$ (`\eqref{eq:S-dyna-pqr-1}` and
`\eqref{eq:S-dyna-pqr-2}`): derives the three-parameter bilinear relation using
`hKernel_three_param_id` (`\eqref{re-kai-2}`). -/
theorem sShift_three_param_eps_nu (L : PeriodPair)
    {ξ δ ε ν s_en s_en_shift s_ed_shift s_dn_shift s_ndn tau tau_shift : ℂ}
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hξε : ξ + ε ∉ L.lattice) (hξν : ξ + ν ∉ L.lattice)
    (hξδε : ξ - δ + ε ∉ L.lattice) (hξ2δε : ξ - 2 * δ + ε ∉ L.lattice)
    (hξδν : ξ - δ + ν ∉ L.lattice) (hξ2δν : ξ - 2 * δ + ν ∉ L.lattice)
    (hξεν : ξ + ε + ν ∉ L.lattice) (hξ2δεν : ξ - 2 * δ + ε + ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (htau : tau ≠ 0) (htau_shift : tau_shift ≠ 0)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hh_en : hKernel L ξ ε ν ≠ 0)
    (hh_en_shift : hKernel L (ξ - 2 * δ) ε ν ≠ 0)
    (h_ratio_nu : (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) /
      (1 - hKernel L ξ (-δ) ν * s_ndn) = tau / tau_shift)
    (hS : (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν * s_en -
        hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν * s_en_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
          (1 - hKernel L ξ (-δ) ν * s_ndn) = 1) :
    (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
        (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) * (tau_shift / tau) -
      (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
        (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
          (1 - hKernel L (ξ - 2 * δ) ε ν * s_en_shift) -
      (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
        (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
          (1 - hKernel L ξ ε ν * s_en) = 0 := by
  have hid := hKernel_three_param_id L hξ hξδ hξ2δ hδ h2δ hε hν hεν hξε hξν hξδε hξ2δε
    hξδν hξ2δν hξεν hξ2δεν hεδ hενδ hνδ hνnδ
  have hndn_eq : tau * (1 - hKernel L ξ (-δ) ν * s_ndn) =
      (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) * tau_shift := by
    by_cases h0 : 1 - hKernel L ξ (-δ) ν * s_ndn = 0
    · rw [h0, div_zero] at h_ratio_nu
      have ht0 : tau = 0 := (div_eq_zero_iff.mp h_ratio_nu.symm).resolve_right htau_shift
      exact absurd ht0 htau
    · rw [div_eq_div_iff h0 htau_shift] at h_ratio_nu
      exact h_ratio_nu.symm
  have hprod : (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
      (1 - hKernel L ξ (-δ) ν * s_ndn) =
    1 - (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν * s_en -
      hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν * s_en_shift) /
        hKernel L ξ (-δ) (-δ) := by
    linear_combination hS
  have hterm1 : (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
      (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) * (tau_shift / tau) =
    (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
      (1 - hKernel L ξ (-δ) ν * s_ndn) := by
    field_simp [htau]
    linear_combination -(1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) * hndn_eq
  rw [hterm1, hprod]
  rw [hKernel_shift_neg_symm] at hid ⊢
  field_simp [hh_ndnd, hh_en, hh_en_shift] at hid ⊢
  simp only [mul_zero] at hid
  linear_combination hid

/-! ### Derivation of `\eqref{rel:CKP-f}`, `\eqref{eq:CKP-tau-ff}`, `\eqref{eq:CKP-tau-f}`,
`\eqref{eq:CKP}`, and `\eqref{eq:uvssyst}` -/

/-- Expression of $(1 - \boldsymbol{h}(\xi, \delta, \varepsilon) s_{\delta,\varepsilon})^2$ in terms
of $f = \sigma(\xi)\tau$ (`\eqref{rel:CKP-f}`, `\eqref{eq:S-dyna-dv-3}`). -/
theorem one_sub_hKernel_mul_s_sq_of_tau (L : PeriodPair)
    {ξ δ ε s_de tau tau_unN tau_unM tau_unNM : ℂ}
    (hξ : ξ ∉ L.lattice) (hξ2δ : ξ + 2 * δ ∉ L.lattice)
    (hξ2ε : ξ + 2 * ε ∉ L.lattice) (hξ2δ2ε : ξ + 2 * δ + 2 * ε ∉ L.lattice)
    (hξδ : ξ + δ ∉ L.lattice) (hξε : ξ + ε ∉ L.lattice)
    (hξδε : ξ + δ + ε ∉ L.lattice) (hξ2δε : ξ + 2 * δ + ε ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice)
    (hε : ε ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice)
    (hδε : δ + ε ∉ L.lattice) (hεnδ : ε - δ ∉ L.lattice)
    (htau : tau ≠ 0) (htau_unN : tau_unN ≠ 0)
    (hh_dd : hKernel L ξ δ δ ≠ 0) (hh_ee : hKernel L ξ ε ε ≠ 0)
    (hh_2dnd : hKernel L (ξ + 2 * δ) (-δ) (-δ) ≠ 0)
    (hh_2dee : hKernel L (ξ + 2 * δ) ε ε ≠ 0)
    (h_sq : (1 - hKernel L ξ δ ε * s_de) ^ 2 * (tau / tau_unN) =
      1 - (hKernel L ξ δ ε ^ 2 / (hKernel L ξ δ δ * hKernel L ξ ε ε)) * (1 - tau_unM / tau) -
        (hKernel L (ξ + 2 * δ) (-δ) ε ^ 2 /
          (hKernel L (ξ + 2 * δ) (-δ) (-δ) * hKernel L (ξ + 2 * δ) ε ε)) *
          (1 - tau_unNM / tau_unN)) :
    let f := L.weierstrassSigma ξ * tau
    let f_unN := L.weierstrassSigma (ξ + 2 * δ) * tau_unN
    let f_unM := L.weierstrassSigma (ξ + 2 * ε) * tau_unM
    let f_unNM := L.weierstrassSigma (ξ + 2 * δ + 2 * ε) * tau_unNM
    (1 - hKernel L ξ δ ε * s_de) ^ 2 =
      L.weierstrassSigma ξ ^ 2 *
        (L.weierstrassSigma (-δ - ε) ^ 2 * (f_unN * f_unM) -
          L.weierstrassSigma (-δ + ε) ^ 2 * (f_unNM * f)) /
        (L.weierstrassSigma (ξ + δ + ε) ^ 2 *
          L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ε) * f ^ 2) := by
  intro f f_unN f_unM f_unNM
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : -2 * δ ∉ L.lattice := by
    rw [show -2 * δ = -(2 * δ) by ring]
    exact mt L.lattice.neg_mem_iff.mp h2δ
  have hn2ε : -2 * ε ∉ L.lattice := by
    rw [show -2 * ε = -(2 * ε) by ring]
    exact mt L.lattice.neg_mem_iff.mp h2ε
  have hid := hKernel_two_param_sq_id L (ξ := ξ + 2 * δ) (δ := δ) (ε := ε)
    hξ2δ (by rwa [show ξ + 2 * δ - δ = ξ + δ by ring])
    (by rwa [show ξ + 2 * δ - 2 * δ = ξ by ring])
    hδ h2δ hε h2ε hξ2δε
    (by rwa [show ξ + 2 * δ - δ + ε = ξ + δ + ε by ring])
    (by rwa [show ξ + 2 * δ - 2 * δ + ε = ξ + ε by ring])
    hξ2δ2ε
    (by rwa [show ξ + 2 * δ - 2 * δ + 2 * ε = ξ + 2 * ε by ring])
    (by rwa [add_comm] at hδε) hεnδ
  rw [show ξ + 2 * δ - 2 * δ = ξ by ring] at hid
  have htau_form : (1 - hKernel L ξ δ ε * s_de) ^ 2 =
      (hKernel L ξ δ ε ^ 2 / (hKernel L ξ δ δ * hKernel L ξ ε ε)) *
        (tau_unN * tau_unM / tau ^ 2) +
      (hKernel L (ξ + 2 * δ) (-δ) ε ^ 2 /
        (hKernel L (ξ + 2 * δ) (-δ) (-δ) * hKernel L (ξ + 2 * δ) ε ε)) *
        (tau_unNM / tau) := by
    field_simp [htau, htau_unN, hh_dd, hh_ee, hh_2dnd, hh_2dee] at h_sq hid ⊢
    simp only [mul_zero] at hid
    linear_combination h_sq + tau_unN * tau * hid
  have hk1 := hKernel_eq_lamePhi_div L hξ hδ hξδ hε hξδε
  have hk2 := hKernel_eq_lamePhi_div L hξ hδ hξδ hδ (by rwa [show ξ + δ + δ = ξ + 2 * δ by ring])
  have hk3 := hKernel_eq_lamePhi_div L hξ hε hξε hε (by rwa [show ξ + ε + ε = ξ + 2 * ε by ring])
  have hk4 := hKernel_eq_lamePhi_div L hξ2δ hnδ (by rwa [show ξ + 2 * δ + -δ = ξ + δ by ring])
    hε (by rwa [show ξ + 2 * δ + -δ + ε = ξ + δ + ε by ring])
  have hk5 := hKernel_eq_lamePhi_div L hξ2δ hnδ (by rwa [show ξ + 2 * δ + -δ = ξ + δ by ring])
    hnδ (by rwa [show ξ + 2 * δ + -δ + -δ = ξ by ring])
  have hk6 := hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε hε
    (by rwa [show ξ + 2 * δ + ε + ε = ξ + 2 * δ + 2 * ε by ring])
  rw [htau_form, hk1, hk2, hk3, hk4, hk5, hk6]
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξ2δ : L.weierstrassSigma (ξ + 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσξ2ε : L.weierstrassSigma (ξ + 2 * ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2ε
  have hσξ2δ2ε : L.weierstrassSigma (ξ + 2 * δ + 2 * ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ2ε
  have hσξδ : L.weierstrassSigma (ξ + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξε : L.weierstrassSigma (ξ + ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξε
  have hσξδε : L.weierstrassSigma (ξ + δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδε
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  have hσ2ε : L.weierstrassSigma (2 * ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2ε
  have hσδε : L.weierstrassSigma (δ + ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδε
  have hσεnδ : L.weierstrassSigma (ε - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hεnδ
  dsimp only [f, f_unN, f_unM, f_unNM]
  have hσξ2δε : L.weierstrassSigma (ξ + 2 * δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δε
  have h1a : ξ + 2 * δ + -δ = ξ + δ := by ring
  have h2a : ξ + δ + δ = ξ + 2 * δ := by ring
  have h3a : ξ + ε + ε = ξ + 2 * ε := by ring
  have h4a : ξ + 2 * δ + ε + ε = ξ + 2 * δ + 2 * ε := by ring
  have h5a : ξ + δ + -δ = ξ := by ring
  simp only [lamePhi_def, h1a, h2a, h3a, h4a, h5a,
    show -δ + -δ = -(2 * δ) by ring, show -2 * δ = -(2 * δ) by ring,
    show -2 * ε = -(2 * ε) by ring, show -δ - ε = -(δ + ε) by ring,
    show δ + δ = 2 * δ by ring, show ε + ε = 2 * ε by ring, L.weierstrassSigma_neg]
  have hσ_ed' : L.weierstrassSigma (-δ + ε) ≠ 0 := by
    rwa [show -δ + ε = ε - δ by ring]
  have hσξ2δ' : L.weierstrassSigma (ξ + δ * 2) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δ
  have hσξ2ε' : L.weierstrassSigma (ξ + ε * 2) ≠ 0 := by rwa [mul_comm 2 ε] at hσξ2ε
  have hσξ2δ2ε' : L.weierstrassSigma (ξ + δ * 2 + ε * 2) ≠ 0 := by
    rwa [mul_comm 2 δ, mul_comm 2 ε] at hσξ2δ2ε
  have hσξ2δε' : L.weierstrassSigma (ξ + δ * 2 + ε) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δε
  have hσ2δ' : L.weierstrassSigma (δ * 2) ≠ 0 := by rwa [mul_comm 2 δ] at hσ2δ
  have hσ2ε' : L.weierstrassSigma (ε * 2) ≠ 0 := by rwa [mul_comm 2 ε] at hσ2ε
  field_simp [htau, hσξ, hσξ2δ, hσξ2δ', hσξ2ε, hσξ2ε', hσξ2δ2ε, hσξ2δ2ε',
    hσξδ, hσξε, hσξδε, hσξ2δε, hσξ2δε', hσδ, hσ2δ, hσ2δ', hσε, hσ2ε, hσ2ε',
    hσδε, hσεnδ, hσ_ed']
  rw [show L.weierstrassSigma (-δ + ε) = L.weierstrassSigma (ε - δ) by
    rw [show -δ + ε = ε - δ by ring]]
  ring

/-- Derivation of the Lamé $\Phi$-form elliptic lattice CKP equation (`\eqref{eq:CKP-tau-ff}`)
from `\eqref{eq:S-dyna-pqr-2}` and `\eqref{rel:CKP-f}` at `(n, m - 1, l - 1)` (evaluated from
the shift equations at `(n, m, l)`). -/
theorem ellipticLatticeCKPPhiResidual_eq_zero_of_sShift (L : PeriodPair) (δ ε ν : ℂ)
    (f : ℤ → ℤ → ℤ → ℂ) (n m l : ℤ)
    (s_ed_shift s_dn_shift s_en_shift s_en tau tau_shift : ℂ)
    (ξ : ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hξδε : ξ - δ + ε ∉ L.lattice) (hξ2δε : ξ - 2 * δ + ε ∉ L.lattice)
    (hξδν : ξ - δ + ν ∉ L.lattice) (hξ2δν : ξ - 2 * δ + ν ∉ L.lattice)
    (hξ2δεν : ξ - 2 * δ + ε + ν ∉ L.lattice) (hξεν : ξ + ε + ν ∉ L.lattice)
    (hξε : ξ + ε ∉ L.lattice) (hξν : ξ + ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hf000 : f n m l ≠ 0) (hf100 : shiftN f n m l ≠ 0)
    (h_pqr : (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
        (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) * (tau_shift / tau) -
      (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
        (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
          (1 - hKernel L (ξ - 2 * δ) ε ν * s_en_shift) -
      (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
        (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
          (1 - hKernel L ξ ε ν * s_en) = 0)
    (h_tau_ratio : tau_shift / tau =
      (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) * (shiftN f n m l / f n m l))
    (h_sq_ed : (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) ^ 2 =
      L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
        (L.weierstrassSigma (-ε - δ) ^ 2 * (f n m l * shiftN (unshiftM f) n m l) -
          L.weierstrassSigma (-ε + δ) ^ 2 * (unshiftM f n m l * shiftN f n m l)) /
        (L.weierstrassSigma (ξ - δ + ε) ^ 2 *
          L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * δ) * shiftN f n m l ^ 2))
    (h_sq_dn : (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) ^ 2 =
      L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
        (L.weierstrassSigma (-δ - ν) ^ 2 * (f n m l * shiftN (unshiftL f) n m l) -
          L.weierstrassSigma (-δ + ν) ^ 2 * (unshiftL f n m l * shiftN f n m l)) /
        (L.weierstrassSigma (ξ - δ + ν) ^ 2 *
          L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ν) * shiftN f n m l ^ 2))
    (h_sq_en_shift : (1 - hKernel L (ξ - 2 * δ) ε ν * s_en_shift) ^ 2 =
      L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
        (L.weierstrassSigma (-ε - ν) ^ 2 *
            (shiftN (unshiftM f) n m l * shiftN (unshiftL f) n m l) -
          L.weierstrassSigma (-ε + ν) ^ 2 *
            (shiftN (unshiftL (unshiftM f)) n m l * shiftN f n m l)) /
        (L.weierstrassSigma (ξ - 2 * δ + ε + ν) ^ 2 *
          L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) * shiftN f n m l ^ 2))
    (h_sq_en : (1 - hKernel L ξ ε ν * s_en) ^ 2 =
      L.weierstrassSigma ξ ^ 2 *
        (L.weierstrassSigma (-ε - ν) ^ 2 * (unshiftM f n m l * unshiftL f n m l) -
          L.weierstrassSigma (-ε + ν) ^ 2 * (unshiftL (unshiftM f) n m l * f n m l)) /
        (L.weierstrassSigma (ξ + ε + ν) ^ 2 *
          L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) * f n m l ^ 2)) :
    ellipticLatticeCKPPhiResidual L δ ε ν f n (m - 1) (l - 1) = 0 := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have h1 := hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε
    hδ (by rwa [show ξ - 2 * δ + ε + δ = ξ - δ + ε by ring])
  have h2 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hν (by rwa [show ξ - 2 * δ + δ + ν = ξ - δ + ν by ring])
  have h3 := hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε
    hν hξ2δεν
  have h4 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hδ (by rwa [show ξ - 2 * δ + δ + δ = ξ by ring])
  have h5 := hKernel_eq_lamePhi_div L hξ hε hξε
    hnδ (by rwa [show ξ + ε + -δ = ξ - δ + ε by ring])
  have h6 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hν (by rwa [show ξ + -δ + ν = ξ - δ + ν by ring])
  have h7 := hKernel_eq_lamePhi_div L hξ hε hξε
    hν hξεν
  have h8 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hnδ (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])
  set X := (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) *
    (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) * (tau_shift / tau)
  set Y := (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
    (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
      (1 - hKernel L (ξ - 2 * δ) ε ν * s_en_shift)
  set Z := (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
    (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
      (1 - hKernel L ξ ε ν * s_en)
  have hquart : (Y ^ 2 + Z ^ 2 - X ^ 2) ^ 2 - 4 * Y ^ 2 * Z ^ 2 = 0 := by
    have hYZ : Y + Z = X := by linear_combination -h_pqr
    have hsq : (Y + Z) ^ 2 = X ^ 2 := by rw [hYZ]
    linear_combination (Y ^ 2 + Z ^ 2 - X ^ 2 - 2 * Y * Z) * hsq
  have hX2 : X ^ 2 = (1 - hKernel L (ξ - 2 * δ) ε δ * s_ed_shift) ^ 2 *
      (1 - hKernel L (ξ - 2 * δ) δ ν * s_dn_shift) ^ 2 * (tau_shift / tau) ^ 2 := by
    dsimp [X]; ring
  have hY2 : Y ^ 2 = ((hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
      (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ)) ^ 2 *
        (1 - hKernel L (ξ - 2 * δ) ε ν * s_en_shift) ^ 2 := by
    dsimp [Y]; ring
  have hZ2 : Z ^ 2 = ((hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
      (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ))) ^ 2 *
        (1 - hKernel L ξ ε ν * s_en) ^ 2 := by
    dsimp [Z]; ring
  rw [hX2, hY2, hZ2, h_tau_ratio, h_sq_ed, h_sq_dn, h_sq_en_shift, h_sq_en,
    h1, h2, h3, h4, h5, h6, h7, h8] at hquart
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  have hσν : L.weierstrassSigma ν ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hν
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσ2ε : L.weierstrassSigma (2 * ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2ε
  have hσ2ν : L.weierstrassSigma (2 * ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2ν
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσξ2δε : L.weierstrassSigma (ξ - 2 * δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δε
  have hσξ2δν : L.weierstrassSigma (ξ - 2 * δ + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δν
  have hσξδε : L.weierstrassSigma (ξ - δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδε
  have hσξδν : L.weierstrassSigma (ξ - δ + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδν
  have hσξ2δεν : L.weierstrassSigma (ξ - 2 * δ + ε + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δεν
  have hσξεν : L.weierstrassSigma (ξ + ε + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξεν
  have hσξε : L.weierstrassSigma (ξ + ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξε
  have hσξν : L.weierstrassSigma (ξ + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξν
  have hσεδ : L.weierstrassSigma (ε + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hεδ
  have hσενδ : L.weierstrassSigma (ε - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hενδ
  have hσνδ : L.weierstrassSigma (ν + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hνδ
  have hσνnδ : L.weierstrassSigma (ν - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hνnδ
  have hσεν : L.weierstrassSigma (ε + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hεν
  have hσνε : L.weierstrassSigma (ν - ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hνε
  have h_sub1 : (m - 1) + 1 = m := sub_add_cancel m 1
  have h_sub2 : (l - 1) + 1 = l := sub_add_cancel l 1
  rw [ellipticLatticeCKPPhiResidual_def]
  simp only [shiftN_apply, shiftM_apply, shiftL_apply, unshiftM_apply, unshiftL_apply,
    h_sub1, h_sub2] at hquart ⊢
  rw [show ξ - 2 * δ + δ = ξ - δ by ring, show ξ + -δ = ξ - δ by ring] at hquart
  rw [show -ε - δ = -(ε + δ) by ring, show -ε + δ = -(ε - δ) by ring,
    show -δ - ν = -(ν + δ) by ring, show -δ + ν = ν - δ by ring,
    show -ε - ν = -(ε + ν) by ring, show -ε + ν = ν - ε by ring,
    show -2 * ε = -(2 * ε) by ring, show -2 * δ = -(2 * δ) by ring,
    show -2 * ν = -(2 * ν) by ring, show ε + δ = δ + ε by ring] at hquart
  simp only [lamePhi_def, show -δ + ε = ε - δ by ring, show -δ + ν = ν - δ by ring,
    show -ε + ν = ν - ε by ring, show -δ + -δ = -(2 * δ) by ring,
    show δ + δ = 2 * δ by ring, show -ν + δ = -(ν - δ) by ring,
    show ν + ε = ε + ν by ring, show ν + δ = δ + ν by ring,
    show ξ - δ + ν = ξ + ν - δ by ring, L.weierstrassSigma_neg] at hquart ⊢
  have h1a : ξ - δ + δ = ξ := by ring
  have h2a : ξ - δ + -δ = ξ - 2 * δ := by ring
  have h3a : ξ + ε + -δ = ξ - δ + ε := by ring
  have h4a : ξ + ν - δ = ξ - δ + ν := by ring
  have h5a : ξ - 2 * δ + δ = ξ - δ := by ring
  have h6a : ξ - 2 * δ + ε + δ = ξ - δ + ε := by ring
  have h7a : ξ + -δ = ξ - δ := by ring
  have h8a : ε + -δ = ε - δ := by ring
  rw [h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a] at hquart
  have hσ_de : L.weierstrassSigma (δ + ε) = L.weierstrassSigma (ε + δ) :=
    congrArg L.weierstrassSigma (add_comm δ ε)
  have hσ_nd : L.weierstrassSigma (δ + ν) = L.weierstrassSigma (ν + δ) :=
    congrArg L.weierstrassSigma (add_comm δ ν)
  have hσ_ne : L.weierstrassSigma (ε + ν) = L.weierstrassSigma (ν + ε) :=
    congrArg L.weierstrassSigma (add_comm ε ν)
  rw [hσ_de, hσ_nd, hσ_ne] at hquart ⊢
  have hσ_ne' : L.weierstrassSigma (ν + ε) ≠ 0 := by rwa [add_comm] at hσεν
  have hσ2δ' : L.weierstrassSigma (δ * 2) ≠ 0 := by rwa [mul_comm 2 δ] at hσ2δ
  have hσξ2δ' : L.weierstrassSigma (ξ - δ * 2) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δ
  have hσξ2δε' : L.weierstrassSigma (ξ - δ * 2 + ε) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δε
  have hσξ2δν' : L.weierstrassSigma (ξ - δ * 2 + ν) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δν
  have hσξ2δεν' : L.weierstrassSigma (ξ - δ * 2 + ε + ν) ≠ 0 := by rwa [mul_comm 2 δ] at hσξ2δεν
  rw [shiftN_apply] at hf100
  field_simp [hf000, hf100, hσδ, hσε, hσν, hσ2δ, hσ2δ', hσ2ε, hσ2ν, hσξ, hσξδ,
    hσξ2δ, hσξ2δ', hσξ2δε, hσξ2δε', hσξ2δν, hσξ2δν', hσξδε, hσξδν, hσξ2δεν, hσξ2δεν', hσξεν,
    hσξε, hσξν, hσεδ, hσενδ, hσνδ, hσνnδ, hσ_ne', hσνε] at hquart ⊢
  rw [mul_zero] at hquart
  have hquart0 :
      L.weierstrassSigma (ξ - δ * 2) ^ 4 * L.weierstrassSigma ξ ^ 4 *
        ((L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
              (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
                L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
              f n m l ^ 2 +
            L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
              (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
                L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l) *
              f (n + 1) m l ^ 2 -
            L.weierstrassSigma (ν + ε) ^ 2 *
              (L.weierstrassSigma (ε + δ) ^ 2 * f (n + 1) (m - 1) l * f n m l -
                f (n + 1) m l * L.weierstrassSigma (ε - δ) ^ 2 * f n (m - 1) l) *
              (L.weierstrassSigma (ν + δ) ^ 2 * f (n + 1) m (l - 1) * f n m l -
                f (n + 1) m l * L.weierstrassSigma (ν - δ) ^ 2 * f n m (l - 1))) ^ 2 -
          4 * (L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
              L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
              f n m l ^ 2 * f (n + 1) m l ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
            (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l))) = 0 := by
    rw [← hquart]
    ring
  have hnum0 :
      ((L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
            f n m l ^ 2 +
          L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l) *
            f (n + 1) m l ^ 2 -
          L.weierstrassSigma (ν + ε) ^ 2 *
            (L.weierstrassSigma (ε + δ) ^ 2 * f (n + 1) (m - 1) l * f n m l -
              f (n + 1) m l * L.weierstrassSigma (ε - δ) ^ 2 * f n (m - 1) l) *
            (L.weierstrassSigma (ν + δ) ^ 2 * f (n + 1) m (l - 1) * f n m l -
              f (n + 1) m l * L.weierstrassSigma (ν - δ) ^ 2 * f n m (l - 1))) ^ 2 -
        4 * (L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
            L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
            f n m l ^ 2 * f (n + 1) m l ^ 2 *
          (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
          (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l))) = 0 := by
    have hpre : L.weierstrassSigma (ξ - δ * 2) ^ 4 * L.weierstrassSigma ξ ^ 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 hσξ2δ') (pow_ne_zero 4 hσξ)
    exact (mul_eq_zero.mp hquart0).resolve_left hpre
  have hgoal_eq :
      f (n + 1) m l ^ 2 * f n m l ^ 2 *
        ((L.weierstrassSigma (ν - ε) ^ 2 *
              (f (n + 1) m l * L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
                  f n (m - 1) (l - 1) +
                L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
                  f (n + 1) (m - 1) (l - 1) * f n m l) -
            L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l *
              L.weierstrassSigma (ν - δ) ^ 2 * f n m (l - 1) -
            L.weierstrassSigma (ν + δ) ^ 2 * L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) m (l - 1) *
              L.weierstrassSigma (ε - δ) ^ 2 * f n (m - 1) l) ^ 2 -
          L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
            L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l) * 4) =
      ((L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
            f n m l ^ 2 +
          L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
            (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
              L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l) *
            f (n + 1) m l ^ 2 -
          L.weierstrassSigma (ν + ε) ^ 2 *
            (L.weierstrassSigma (ε + δ) ^ 2 * f (n + 1) (m - 1) l * f n m l -
              f (n + 1) m l * L.weierstrassSigma (ε - δ) ^ 2 * f n (m - 1) l) *
            (L.weierstrassSigma (ν + δ) ^ 2 * f (n + 1) m (l - 1) * f n m l -
              f (n + 1) m l * L.weierstrassSigma (ν - δ) ^ 2 * f n m (l - 1))) ^ 2 -
        4 * (L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
            L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
            f n m l ^ 2 * f (n + 1) m l ^ 2 *
          (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
          (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l))) := by
    ring
  have hgoal_zero :
      (L.weierstrassSigma (ν - ε) ^ 2 *
            (f (n + 1) m l * L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
                f n (m - 1) (l - 1) +
              L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
                f (n + 1) (m - 1) (l - 1) * f n m l) -
          L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l *
            L.weierstrassSigma (ν - δ) ^ 2 * f n m (l - 1) -
          L.weierstrassSigma (ν + δ) ^ 2 * L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) m (l - 1) *
            L.weierstrassSigma (ε - δ) ^ 2 * f n (m - 1) l) ^ 2 -
        L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν + δ) ^ 2 *
          (L.weierstrassSigma (ν + ε) ^ 2 * f (n + 1) (m - 1) l * f (n + 1) m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f (n + 1) (m - 1) (l - 1) * f (n + 1) m l) *
          L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - δ) ^ 2 *
          (L.weierstrassSigma (ν + ε) ^ 2 * f n (m - 1) l * f n m (l - 1) -
            L.weierstrassSigma (ν - ε) ^ 2 * f n (m - 1) (l - 1) * f n m l) * 4 = 0 := by
    rw [hnum0] at hgoal_eq
    exact (mul_eq_zero.mp hgoal_eq).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hf100) (pow_ne_zero 2 hf000))
  rw [hgoal_zero, mul_zero]

/-- Global derivation of the Lamé $\Phi$-form elliptic lattice CKP equation
(`IsEllipticLatticeCKPPhi`, `\eqref{eq:CKP-tau-ff}`) across $\mathbb{Z}^3$. -/
theorem isEllipticLatticeCKPPhi_of_sShift_and_tau (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (f tau s_ed s_dn s_en : ℤ → ℤ → ℤ → ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hf : ∀ n m l : ℤ, f n m l ≠ 0)
    (h_pqr : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) *
          (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) *
          (shiftN tau n m l / tau n m l) -
        (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
          (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
          (1 - hKernel L (ξ - 2 * δ) ε ν * shiftN s_en n m l) -
        (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
          (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
          (1 - hKernel L ξ ε ν * s_en n m l) = 0)
    (h_tau_ratio : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      shiftN tau n m l / tau n m l =
        (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) * (shiftN f n m l / f n m l))
    (h_sq_ed : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-ε - δ) ^ 2 * (f n m l * shiftN (unshiftM f) n m l) -
            L.weierstrassSigma (-ε + δ) ^ 2 * (unshiftM f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ε) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * δ) * shiftN f n m l ^ 2))
    (h_sq_dn : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-δ - ν) ^ 2 * (f n m l * shiftN (unshiftL f) n m l) -
            L.weierstrassSigma (-δ + ν) ^ 2 * (unshiftL f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ν) ^ 2 *
            L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ν) * shiftN f n m l ^ 2))
    (h_sq_en : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L ξ ε ν * s_en n m l) ^ 2 =
        L.weierstrassSigma ξ ^ 2 *
          (L.weierstrassSigma (-ε - ν) ^ 2 * (unshiftM f n m l * unshiftL f n m l) -
            L.weierstrassSigma (-ε + ν) ^ 2 * (unshiftL (unshiftM f) n m l * f n m l)) /
          (L.weierstrassSigma (ξ + ε + ν) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) * f n m l ^ 2)) :
    IsEllipticLatticeCKPPhi L δ ε ν f := by
  intro n m l
  have hξ2δ : ckpParam ξ₀ δ ε ν n (m + 1) (l + 1) - 2 * δ ∉ L.lattice := by
    rw [← ckpParam_shiftN]
    exact hξ (n + 1) (m + 1) (l + 1)
  have hξ2δε : ckpParam ξ₀ δ ε ν n (m + 1) (l + 1) - 2 * δ + ε ∉ L.lattice := by
    rw [← ckpParam_shiftN]
    exact hξε (n + 1) (m + 1) (l + 1)
  have hξ2δν : ckpParam ξ₀ δ ε ν n (m + 1) (l + 1) - 2 * δ + ν ∉ L.lattice := by
    rw [← ckpParam_shiftN]
    exact hξν (n + 1) (m + 1) (l + 1)
  have hξ2δεν : ckpParam ξ₀ δ ε ν n (m + 1) (l + 1) - 2 * δ + ε + ν ∉ L.lattice := by
    rw [← ckpParam_shiftN]
    exact hξεν (n + 1) (m + 1) (l + 1)
  have h_sq_en_shift := h_sq_en (n + 1) (m + 1) (l + 1)
  simp only [ckpParam_shiftN] at h_sq_en_shift
  have hres := ellipticLatticeCKPPhiResidual_eq_zero_of_sShift L δ ε ν f n (m + 1) (l + 1)
    (shiftN s_ed n (m + 1) (l + 1)) (shiftN s_dn n (m + 1) (l + 1))
    (shiftN s_en n (m + 1) (l + 1)) (s_en n (m + 1) (l + 1))
    (tau n (m + 1) (l + 1)) (shiftN tau n (m + 1) (l + 1)) (ckpParam ξ₀ δ ε ν n (m + 1) (l + 1))
    hδ hε hν (hξ n (m + 1) (l + 1)) (hξδ n (m + 1) (l + 1)) hξ2δ
    (hξδε n (m + 1) (l + 1)) hξ2δε (hξδν n (m + 1) (l + 1)) hξ2δν hξ2δεν
    (hξεν n (m + 1) (l + 1)) (hξε n (m + 1) (l + 1)) (hξν n (m + 1) (l + 1))
    hεδ hενδ hνδ hνnδ h2δ h2ε h2ν hεν hνε
    (hf n (m + 1) (l + 1)) (shiftN_apply f n (m + 1) (l + 1) ▸ hf (n + 1) (m + 1) (l + 1))
    (h_pqr n (m + 1) (l + 1)) (h_tau_ratio n (m + 1) (l + 1))
    (h_sq_ed n (m + 1) (l + 1)) (h_sq_dn n (m + 1) (l + 1))
    h_sq_en_shift (h_sq_en n (m + 1) (l + 1))
  simpa using hres

/-- Global derivation of the Weierstrass $\sigma$-form elliptic lattice CKP equation
(`IsEllipticLatticeCKP`, `\eqref{eq:CKP-tau-f}`) across $\mathbb{Z}^3$. -/
theorem isEllipticLatticeCKP_of_sShift_and_tau (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (f tau s_ed s_dn s_en : ℤ → ℤ → ℤ → ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hf : ∀ n m l : ℤ, f n m l ≠ 0)
    (h_pqr : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) *
          (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) *
          (shiftN tau n m l / tau n m l) -
        (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
          (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
          (1 - hKernel L (ξ - 2 * δ) ε ν * shiftN s_en n m l) -
        (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
          (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
          (1 - hKernel L ξ ε ν * s_en n m l) = 0)
    (h_tau_ratio : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      shiftN tau n m l / tau n m l =
        (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) * (shiftN f n m l / f n m l))
    (h_sq_ed : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-ε - δ) ^ 2 * (f n m l * shiftN (unshiftM f) n m l) -
            L.weierstrassSigma (-ε + δ) ^ 2 * (unshiftM f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ε) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * δ) * shiftN f n m l ^ 2))
    (h_sq_dn : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-δ - ν) ^ 2 * (f n m l * shiftN (unshiftL f) n m l) -
            L.weierstrassSigma (-δ + ν) ^ 2 * (unshiftL f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ν) ^ 2 *
            L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ν) * shiftN f n m l ^ 2))
    (h_sq_en : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L ξ ε ν * s_en n m l) ^ 2 =
        L.weierstrassSigma ξ ^ 2 *
          (L.weierstrassSigma (-ε - ν) ^ 2 * (unshiftM f n m l * unshiftL f n m l) -
            L.weierstrassSigma (-ε + ν) ^ 2 * (unshiftL (unshiftM f) n m l * f n m l)) /
          (L.weierstrassSigma (ξ + ε + ν) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) * f n m l ^ 2)) :
    IsEllipticLatticeCKP L δ ε ν f :=
  (isEllipticLatticeCKPPhi_iff_isEllipticLatticeCKP L hδ hε hν f).mp
    (isEllipticLatticeCKPPhi_of_sShift_and_tau L ξ₀ δ ε ν f tau s_ed s_dn s_en
      hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
      hξ hξδ hξδε hξδν hξεν hξε hξν hf h_pqr h_tau_ratio h_sq_ed h_sq_dn h_sq_en)

/-- Global derivation of the parameter-free lattice CKP equation (`IsLatticeCKP`,
`\eqref{eq:CKP}`) for $F_{n,m,l} = G_{n,m,l}^{-1} f_{n,m,l}$ from the DL shift equations. -/
theorem isLatticeCKP_of_sShift_and_tau (L : PeriodPair) (ξ₀ δ ε ν : ℂ)
    (f tau s_ed s_dn s_en : ℤ → ℤ → ℤ → ℂ)
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (h2δ : 2 * δ ∉ L.lattice) (h2ε : 2 * ε ∉ L.lattice) (h2ν : 2 * ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hνε : ν - ε ∉ L.lattice)
    (hδν : δ + ν ∉ L.lattice) (hδnν : δ - ν ∉ L.lattice)
    (hξ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l ∉ L.lattice)
    (hξδ : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ ∉ L.lattice)
    (hξδε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ε ∉ L.lattice)
    (hξδν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l - δ + ν ∉ L.lattice)
    (hξεν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε + ν ∉ L.lattice)
    (hξε : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ε ∉ L.lattice)
    (hξν : ∀ n m l : ℤ, ckpParam ξ₀ δ ε ν n m l + ν ∉ L.lattice)
    (hf : ∀ n m l : ℤ, f n m l ≠ 0)
    (h_pqr : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) *
          (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) *
          (shiftN tau n m l / tau n m l) -
        (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
          (hKernel L (ξ - 2 * δ) ε ν * hKernel L (ξ - 2 * δ) δ δ) *
          (1 - hKernel L (ξ - 2 * δ) ε ν * shiftN s_en n m l) -
        (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
          (hKernel L ξ ε ν * hKernel L ξ (-δ) (-δ)) *
          (1 - hKernel L ξ ε ν * s_en n m l) = 0)
    (h_tau_ratio : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      shiftN tau n m l / tau n m l =
        (L.weierstrassSigma ξ / L.weierstrassSigma (ξ - 2 * δ)) * (shiftN f n m l / f n m l))
    (h_sq_ed : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) ε δ * shiftN s_ed n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-ε - δ) ^ 2 * (f n m l * shiftN (unshiftM f) n m l) -
            L.weierstrassSigma (-ε + δ) ^ 2 * (unshiftM f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ε) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * δ) * shiftN f n m l ^ 2))
    (h_sq_dn : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L (ξ - 2 * δ) δ ν * shiftN s_dn n m l) ^ 2 =
        L.weierstrassSigma (ξ - 2 * δ) ^ 2 *
          (L.weierstrassSigma (-δ - ν) ^ 2 * (f n m l * shiftN (unshiftL f) n m l) -
            L.weierstrassSigma (-δ + ν) ^ 2 * (unshiftL f n m l * shiftN f n m l)) /
          (L.weierstrassSigma (ξ - δ + ν) ^ 2 *
            L.weierstrassSigma (-2 * δ) * L.weierstrassSigma (-2 * ν) * shiftN f n m l ^ 2))
    (h_sq_en : ∀ n m l : ℤ,
      let ξ := ckpParam ξ₀ δ ε ν n m l
      (1 - hKernel L ξ ε ν * s_en n m l) ^ 2 =
        L.weierstrassSigma ξ ^ 2 *
          (L.weierstrassSigma (-ε - ν) ^ 2 * (unshiftM f n m l * unshiftL f n m l) -
            L.weierstrassSigma (-ε + ν) ^ 2 * (unshiftL (unshiftM f) n m l * f n m l)) /
          (L.weierstrassSigma (ξ + ε + ν) ^ 2 *
            L.weierstrassSigma (-2 * ε) * L.weierstrassSigma (-2 * ν) * f n m l ^ 2)) :
    IsLatticeCKP (fun n m l ↦ (ellipticCKPGaugeFactor L δ ε ν n m l)⁻¹ * f n m l) := by
  have hf_ell := isEllipticLatticeCKP_of_sShift_and_tau L ξ₀ δ ε ν f tau s_ed s_dn s_en
    hδ hε hν h2δ h2ε h2ν hεδ hενδ hνδ hνnδ hεν hνε
    hξ hξδ hξδε hξδν hξεν hξε hξν hf h_pqr h_tau_ratio h_sq_ed h_sq_dn h_sq_en
  have hδε : δ + ε ∉ L.lattice := by rwa [add_comm] at hεδ
  have hG := ellipticCKPGaugeFactor_ne_zero L hδε hενδ hεν hνε hδν hδnν
  have heq : (fun n' m' l' ↦ ellipticCKPGaugeFactor L δ ε ν n' m' l' *
      ((ellipticCKPGaugeFactor L δ ε ν n' m' l')⁻¹ * f n' m' l')) = f := by
    ext n' m' l'
    exact mul_inv_cancel_left₀ (hG n' m' l') (f n' m' l')
  have hres : IsEllipticLatticeCKP L δ ε ν (fun n' m' l' ↦
      ellipticCKPGaugeFactor L δ ε ν n' m' l' *
        ((ellipticCKPGaugeFactor L δ ε ν n' m' l')⁻¹ * f n' m' l')) := by
    rw [heq]
    exact hf_ell
  exact (isEllipticLatticeCKP_gauge_iff L hδε hενδ hεν hνε hδν hδnν _).mp hres

/-- Coupled $(u, v_\alpha, v_\beta, s_{\alpha,\beta})$ lattice equation in the first lattice
direction (`\eqref{eq:uvssyst-t}`), derived by eliminating $v_\delta, v_{-\delta},
s_{\alpha,\delta}, s_{-\delta,\beta}$ from `\eqref{eq:uvrel}`, `\eqref{eq:ua-dyna-a}`, and
`\eqref{eq:S-dyna-abp}`. -/
theorem coupledUVSSystem_first_dir (L : PeriodPair) (ξ δ α β : ℂ)
    (u u_shift v_a v_a_shift v_b v_b_shift v_d_shift v_nd s_ab s_ab_shift s_ad_shift s_ndb : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hh_dd : hKernel L (ξ - 2 * δ) δ δ ≠ 0)
    (hh_da : hKernel L (ξ - 2 * δ) δ α ≠ 0)
    (hh_ndb : hKernel L ξ (-δ) β ≠ 0)
    (hv_nd : v_nd ≠ 0) (hv_d_shift : v_d_shift ≠ 0)
    (h_uv : hKernel L (ξ - 2 * δ) δ δ + u - u_shift =
      hKernel L (ξ - 2 * δ) δ δ * v_d_shift * v_nd)
    (h_va : v_a_shift - (hKernel L ξ (-δ) α / hKernel L (ξ - 2 * δ) δ α) * v_a =
      hKernel L ξ (-δ) (-δ) * (s_ad_shift - 1 / hKernel L (ξ - 2 * δ) δ α) * v_nd)
    (h_vb : v_b - (hKernel L (ξ - 2 * δ) δ β / hKernel L ξ (-δ) β) * v_b_shift =
      hKernel L (ξ - 2 * δ) δ δ * (s_ndb - 1 / hKernel L ξ (-δ) β) * v_d_shift)
    (h_S : (hKernel L ξ α (-δ) * hKernel L ξ (-δ) β * s_ab -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β * s_ab_shift) /
          hKernel L ξ (-δ) (-δ) +
        (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
          (1 - hKernel L ξ (-δ) β * s_ndb) = 1) :
    hKernel L ξ α (-δ) * hKernel L ξ (-δ) β * s_ab -
        hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β * s_ab_shift -
      ((hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift) *
        (hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift)) /
        (u - u_shift + hKernel L (ξ - 2 * δ) δ δ) =
      hKernel L ξ (-δ) (-δ) := by
  have h1 : (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
      (hKernel L ξ (-δ) (-δ) * v_nd) =
    hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift := by
    rw [hKernel_comm_right L (ξ - 2 * δ) α δ, hKernel_comm_right L ξ α (-δ)]
    have h_va' := congrArg (· * hKernel L (ξ - 2 * δ) δ α) h_va
    have h1a : (v_a_shift - hKernel L ξ (-δ) α / hKernel L (ξ - 2 * δ) δ α * v_a) *
        hKernel L (ξ - 2 * δ) δ α =
        hKernel L (ξ - 2 * δ) δ α * v_a_shift - hKernel L ξ (-δ) α * v_a := by
      have ha1 : hKernel L ξ (-δ) α / hKernel L (ξ - 2 * δ) δ α * v_a *
          hKernel L (ξ - 2 * δ) δ α = hKernel L ξ (-δ) α * v_a := by
        rw [mul_right_comm, div_mul_cancel₀ _ hh_da]
      rw [sub_mul, ha1]
      ring
    have h1b : hKernel L ξ (-δ) (-δ) * (s_ad_shift - 1 / hKernel L (ξ - 2 * δ) δ α) * v_nd *
        hKernel L (ξ - 2 * δ) δ α =
        -(1 - hKernel L (ξ - 2 * δ) δ α * s_ad_shift) * (hKernel L ξ (-δ) (-δ) * v_nd) := by
      have ha2 : 1 / hKernel L (ξ - 2 * δ) δ α * hKernel L (ξ - 2 * δ) δ α = 1 :=
        div_mul_cancel₀ 1 hh_da
      calc
        hKernel L ξ (-δ) (-δ) * (s_ad_shift - 1 / hKernel L (ξ - 2 * δ) δ α) * v_nd *
            hKernel L (ξ - 2 * δ) δ α
          = hKernel L ξ (-δ) (-δ) * v_nd *
              ((s_ad_shift - 1 / hKernel L (ξ - 2 * δ) δ α) * hKernel L (ξ - 2 * δ) δ α) := by
              ring
        _ = hKernel L ξ (-δ) (-δ) * v_nd *
              (s_ad_shift * hKernel L (ξ - 2 * δ) δ α -
                1 / hKernel L (ξ - 2 * δ) δ α * hKernel L (ξ - 2 * δ) δ α) := by rw [sub_mul]
        _ = hKernel L ξ (-δ) (-δ) * v_nd * (s_ad_shift * hKernel L (ξ - 2 * δ) δ α - 1) := by
              rw [ha2]
        _ = -(1 - hKernel L (ξ - 2 * δ) δ α * s_ad_shift) * (hKernel L ξ (-δ) (-δ) * v_nd) := by
              ring
    rw [h1a, h1b] at h_va'
    linear_combination h_va'
  have h2 : (1 - hKernel L ξ (-δ) β * s_ndb) *
      (hKernel L (ξ - 2 * δ) δ δ * v_d_shift) =
    -(hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift) := by
    rw [hKernel_comm_right L (ξ - 2 * δ) δ β] at h_vb
    rw [hKernel_comm_right L ξ β (-δ)]
    have h_vb' := congrArg (· * hKernel L ξ (-δ) β) h_vb
    have h2a : (v_b - hKernel L (ξ - 2 * δ) β δ / hKernel L ξ (-δ) β * v_b_shift) *
        hKernel L ξ (-δ) β =
        hKernel L ξ (-δ) β * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift := by
      have hb1 : hKernel L (ξ - 2 * δ) β δ / hKernel L ξ (-δ) β * v_b_shift *
          hKernel L ξ (-δ) β = hKernel L (ξ - 2 * δ) β δ * v_b_shift := by
        rw [mul_right_comm, div_mul_cancel₀ _ hh_ndb]
      rw [sub_mul, hb1]
      ring
    have h2b : hKernel L (ξ - 2 * δ) δ δ * (s_ndb - 1 / hKernel L ξ (-δ) β) * v_d_shift *
        hKernel L ξ (-δ) β =
        -(1 - hKernel L ξ (-δ) β * s_ndb) * (hKernel L (ξ - 2 * δ) δ δ * v_d_shift) := by
      have hb2 : 1 / hKernel L ξ (-δ) β * hKernel L ξ (-δ) β = 1 :=
        div_mul_cancel₀ 1 hh_ndb
      calc
        hKernel L (ξ - 2 * δ) δ δ * (s_ndb - 1 / hKernel L ξ (-δ) β) * v_d_shift *
            hKernel L ξ (-δ) β
          = hKernel L (ξ - 2 * δ) δ δ * v_d_shift *
              ((s_ndb - 1 / hKernel L ξ (-δ) β) * hKernel L ξ (-δ) β) := by ring
        _ = hKernel L (ξ - 2 * δ) δ δ * v_d_shift *
              (s_ndb * hKernel L ξ (-δ) β - 1 / hKernel L ξ (-δ) β * hKernel L ξ (-δ) β) := by
              rw [sub_mul]
        _ = hKernel L (ξ - 2 * δ) δ δ * v_d_shift * (s_ndb * hKernel L ξ (-δ) β - 1) := by
              rw [hb2]
        _ = -(1 - hKernel L ξ (-δ) β * s_ndb) * (hKernel L (ξ - 2 * δ) δ δ * v_d_shift) := by
              ring
    rw [h2a, h2b] at h_vb'
    linear_combination h_vb'
  have hden_eq : u - u_shift + hKernel L (ξ - 2 * δ) δ δ =
      hKernel L (ξ - 2 * δ) δ δ * v_d_shift * v_nd := by
    linear_combination h_uv
  have h12 : (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
        (hKernel L ξ (-δ) (-δ) * v_nd) *
      ((1 - hKernel L ξ (-δ) β * s_ndb) *
        (hKernel L (ξ - 2 * δ) δ δ * v_d_shift)) =
    (hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift) *
      -(hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift) := by
    rw [h1, h2]
  have h_S' : hKernel L ξ α (-δ) * hKernel L ξ (-δ) β * s_ab -
      hKernel L (ξ - 2 * δ) α δ * hKernel L (ξ - 2 * δ) δ β * s_ab_shift +
      hKernel L ξ (-δ) (-δ) * (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
        (1 - hKernel L ξ (-δ) β * s_ndb) = hKernel L ξ (-δ) (-δ) := by
    have hmul := congrArg (· * hKernel L ξ (-δ) (-δ)) h_S
    rw [add_mul, div_mul_cancel₀ _ hh_ndnd, one_mul] at hmul
    linear_combination hmul
  rw [hden_eq]
  have hden_ne : hKernel L (ξ - 2 * δ) δ δ * v_d_shift * v_nd ≠ 0 :=
    mul_ne_zero (mul_ne_zero hh_dd hv_d_shift) hv_nd
  rw [sub_eq_iff_eq_add]
  have hdiv : ((hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift) *
        (hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift)) /
      (hKernel L (ξ - 2 * δ) δ δ * v_d_shift * v_nd) =
    -hKernel L ξ (-δ) (-δ) * (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
      (1 - hKernel L ξ (-δ) β * s_ndb) := by
    rw [div_eq_iff hden_ne]
    calc
      (hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift) *
          (hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift)
        = -((hKernel L ξ α (-δ) * v_a - hKernel L (ξ - 2 * δ) α δ * v_a_shift) *
            -(hKernel L ξ β (-δ) * v_b - hKernel L (ξ - 2 * δ) β δ * v_b_shift)) := by ring
      _ = -((1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) * (hKernel L ξ (-δ) (-δ) * v_nd) *
            ((1 - hKernel L ξ (-δ) β * s_ndb) * (hKernel L (ξ - 2 * δ) δ δ * v_d_shift))) := by
          rw [← h12]
      _ = (-hKernel L ξ (-δ) (-δ) * (1 - hKernel L (ξ - 2 * δ) α δ * s_ad_shift) *
            (1 - hKernel L ξ (-δ) β * s_ndb)) *
          (hKernel L (ξ - 2 * δ) δ δ * v_d_shift * v_nd) := by ring
  rw [hdiv]
  linear_combination h_S'

/-! ### Lax triplet for the lattice CKP equation (Section 3.3) -/

/-- Derivation of the first equation of the lattice CKP Lax triplet (Section 3.3, line 839)
from `\eqref{eq:psi-d}`, `\eqref{eq:psi-v}`, and `\eqref{eq:psi}` at $\alpha = -\varepsilon$. -/
theorem laxTriplet_first_eq (L : PeriodPair) (ξ δ ε : ℂ)
    (phi phi_N phi_M phi_NM v_d_shift v_e_shift v_e_NM s_ned_shift : ℂ)
    (psi_nd psi_ne psi_ne_shift : ℂ)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hh_nene : hKernel L ξ (-ε) (-ε) ≠ 0)
    (hh_nene_shift : hKernel L (ξ - 2 * δ) (-ε) (-ε) ≠ 0)
    (hv_d_shift : v_d_shift ≠ 0)
    (hv_e_shift : v_e_shift ≠ 0)
    (hv_e_NM : v_e_NM ≠ 0)
    (h_psi_nd : psi_nd = (1 / (hKernel L ξ (-δ) (-δ) * v_d_shift)) * (phi_N + phi))
    (h_psi_ne : psi_ne = (1 / (hKernel L ξ (-ε) (-ε) * v_e_shift)) * (phi_M + phi))
    (h_psi_ne_shift : psi_ne_shift =
      (1 / (hKernel L (ξ - 2 * δ) (-ε) (-ε) * v_e_NM)) * (phi_NM + phi_N))
    (h_psi_step : hKernel L (ξ - 2 * δ) (-ε) δ * psi_ne_shift =
      -hKernel L ξ (-ε) (-δ) * psi_ne +
        hKernel L ξ (-δ) (-δ) * (1 - hKernel L (ξ - 2 * δ) (-ε) δ * s_ned_shift) * psi_nd) :
    (hKernel L (ξ - 2 * δ) δ (-ε) / hKernel L (ξ - 2 * δ) (-ε) (-ε)) * (phi_N + phi_NM) =
      -(hKernel L ξ (-δ) (-ε) / hKernel L ξ (-ε) (-ε)) * (v_e_NM / v_e_shift) * (phi + phi_M) +
        (1 - hKernel L (ξ - 2 * δ) δ (-ε) * s_ned_shift) *
          (v_e_NM / v_d_shift) * (phi + phi_N) := by
  rw [h_psi_ne_shift, h_psi_ne, h_psi_nd] at h_psi_step
  rw [hKernel_comm_right L (ξ - 2 * δ) δ (-ε), hKernel_comm_right L ξ (-δ) (-ε)]
  field_simp [hh_ndnd, hh_nene, hh_nene_shift, hv_d_shift, hv_e_shift, hv_e_NM] at h_psi_step ⊢
  linear_combination h_psi_step

/-- Second equation of the lattice CKP Lax triplet (Section 3.3, line 841), obtained by the
cyclic interchange $(\widetilde{\cdot}, \delta) \mapsto (\widehat{\cdot}, \varepsilon)
\mapsto (\overline{\cdot}, \nu)$. -/
theorem laxTriplet_second_eq (L : PeriodPair) (ξ ε ν : ℂ)
    (phi phi_M phi_L phi_ML v_e_shift v_n_shift v_n_ML s_nne_shift : ℂ)
    (psi_ne psi_nn psi_nn_shift : ℂ)
    (hh_nene : hKernel L ξ (-ε) (-ε) ≠ 0)
    (hh_nnnn : hKernel L ξ (-ν) (-ν) ≠ 0)
    (hh_nnnn_shift : hKernel L (ξ - 2 * ε) (-ν) (-ν) ≠ 0)
    (hv_e_shift : v_e_shift ≠ 0)
    (hv_n_shift : v_n_shift ≠ 0)
    (hv_n_ML : v_n_ML ≠ 0)
    (h_psi_ne : psi_ne = (1 / (hKernel L ξ (-ε) (-ε) * v_e_shift)) * (phi_M + phi))
    (h_psi_nn : psi_nn = (1 / (hKernel L ξ (-ν) (-ν) * v_n_shift)) * (phi_L + phi))
    (h_psi_nn_shift : psi_nn_shift =
      (1 / (hKernel L (ξ - 2 * ε) (-ν) (-ν) * v_n_ML)) * (phi_ML + phi_M))
    (h_psi_step : hKernel L (ξ - 2 * ε) (-ν) ε * psi_nn_shift =
      -hKernel L ξ (-ν) (-ε) * psi_nn +
        hKernel L ξ (-ε) (-ε) * (1 - hKernel L (ξ - 2 * ε) (-ν) ε * s_nne_shift) * psi_ne) :
    (hKernel L (ξ - 2 * ε) ε (-ν) / hKernel L (ξ - 2 * ε) (-ν) (-ν)) * (phi_M + phi_ML) =
      -(hKernel L ξ (-ε) (-ν) / hKernel L ξ (-ν) (-ν)) * (v_n_ML / v_n_shift) * (phi + phi_L) +
        (1 - hKernel L (ξ - 2 * ε) ε (-ν) * s_nne_shift) * (v_n_ML / v_e_shift) * (phi + phi_M) :=
  laxTriplet_first_eq L ξ ε ν phi phi_M phi_L phi_ML v_e_shift v_n_shift v_n_ML s_nne_shift
    psi_ne psi_nn psi_nn_shift hh_nene hh_nnnn hh_nnnn_shift
    hv_e_shift hv_n_shift hv_n_ML h_psi_ne h_psi_nn h_psi_nn_shift h_psi_step

/-- Third equation of the lattice CKP Lax triplet (Section 3.3, line 841), obtained by the
cyclic interchange $(\overline{\cdot}, \nu), (\widetilde{\cdot}, \delta)$. -/
theorem laxTriplet_third_eq (L : PeriodPair) (ξ ν δ : ℂ)
    (phi phi_L phi_N phi_LN v_n_shift v_d_shift v_d_LN s_ndn_shift : ℂ)
    (psi_nn psi_nd psi_nd_shift : ℂ)
    (hh_nnnn : hKernel L ξ (-ν) (-ν) ≠ 0)
    (hh_ndnd : hKernel L ξ (-δ) (-δ) ≠ 0)
    (hh_ndnd_shift : hKernel L (ξ - 2 * ν) (-δ) (-δ) ≠ 0)
    (hv_n_shift : v_n_shift ≠ 0)
    (hv_d_shift : v_d_shift ≠ 0)
    (hv_d_LN : v_d_LN ≠ 0)
    (h_psi_nn : psi_nn = (1 / (hKernel L ξ (-ν) (-ν) * v_n_shift)) * (phi_L + phi))
    (h_psi_nd : psi_nd = (1 / (hKernel L ξ (-δ) (-δ) * v_d_shift)) * (phi_N + phi))
    (h_psi_nd_shift : psi_nd_shift =
      (1 / (hKernel L (ξ - 2 * ν) (-δ) (-δ) * v_d_LN)) * (phi_LN + phi_L))
    (h_psi_step : hKernel L (ξ - 2 * ν) (-δ) ν * psi_nd_shift =
      -hKernel L ξ (-δ) (-ν) * psi_nd +
        hKernel L ξ (-ν) (-ν) * (1 - hKernel L (ξ - 2 * ν) (-δ) ν * s_ndn_shift) * psi_nn) :
    (hKernel L (ξ - 2 * ν) ν (-δ) / hKernel L (ξ - 2 * ν) (-δ) (-δ)) * (phi_L + phi_LN) =
      -(hKernel L ξ (-ν) (-δ) / hKernel L ξ (-δ) (-δ)) * (v_d_LN / v_d_shift) * (phi + phi_N) +
        (1 - hKernel L (ξ - 2 * ν) ν (-δ) * s_ndn_shift) * (v_d_LN / v_n_shift) * (phi + phi_L) :=
  laxTriplet_first_eq L ξ ν δ phi phi_L phi_N phi_LN v_n_shift v_d_shift v_d_LN s_ndn_shift
    psi_nn psi_nd psi_nd_shift hh_nnnn hh_ndnd hh_ndnd_shift
    hv_n_shift hv_d_shift hv_d_LN h_psi_nn h_psi_nd h_psi_nd_shift h_psi_step

/-- Coupled $(u, v_\alpha, v_\beta, s_{\alpha,\beta})$ lattice equation in the second lattice
direction (`\eqref{eq:uvssyst}`, line 792). -/
theorem coupledUVSSystem_second_dir (L : PeriodPair) (ξ ε α β : ℂ)
    (u u_M v_a v_a_M v_b v_b_M v_e_M v_ne s_ab s_ab_M s_ae_M s_neb : ℂ)
    (hh_nene : hKernel L ξ (-ε) (-ε) ≠ 0)
    (hh_ee : hKernel L (ξ - 2 * ε) ε ε ≠ 0)
    (hh_ea : hKernel L (ξ - 2 * ε) ε α ≠ 0)
    (hh_neb : hKernel L ξ (-ε) β ≠ 0)
    (hv_ne : v_ne ≠ 0) (hv_e_M : v_e_M ≠ 0)
    (h_uv : hKernel L (ξ - 2 * ε) ε ε + u - u_M = hKernel L (ξ - 2 * ε) ε ε * v_e_M * v_ne)
    (h_va : v_a_M - (hKernel L ξ (-ε) α / hKernel L (ξ - 2 * ε) ε α) * v_a =
      hKernel L ξ (-ε) (-ε) * (s_ae_M - 1 / hKernel L (ξ - 2 * ε) ε α) * v_ne)
    (h_vb : v_b - (hKernel L (ξ - 2 * ε) ε β / hKernel L ξ (-ε) β) * v_b_M =
      hKernel L (ξ - 2 * ε) ε ε * (s_neb - 1 / hKernel L ξ (-ε) β) * v_e_M)
    (h_S : (hKernel L ξ α (-ε) * hKernel L ξ (-ε) β * s_ab -
        hKernel L (ξ - 2 * ε) α ε * hKernel L (ξ - 2 * ε) ε β * s_ab_M) /
          hKernel L ξ (-ε) (-ε) +
        (1 - hKernel L (ξ - 2 * ε) α ε * s_ae_M) *
          (1 - hKernel L ξ (-ε) β * s_neb) = 1) :
    hKernel L ξ α (-ε) * hKernel L ξ (-ε) β * s_ab -
        hKernel L (ξ - 2 * ε) α ε * hKernel L (ξ - 2 * ε) ε β * s_ab_M -
      ((hKernel L ξ α (-ε) * v_a - hKernel L (ξ - 2 * ε) α ε * v_a_M) *
        (hKernel L ξ β (-ε) * v_b - hKernel L (ξ - 2 * ε) β ε * v_b_M)) /
        (u - u_M + hKernel L (ξ - 2 * ε) ε ε) =
      hKernel L ξ (-ε) (-ε) :=
  coupledUVSSystem_first_dir L ξ ε α β u u_M v_a v_a_M v_b v_b_M v_e_M v_ne
    s_ab s_ab_M s_ae_M s_neb hh_nene hh_ee hh_ea hh_neb hv_ne hv_e_M h_uv h_va h_vb h_S

/-- Coupled $(u, v_\alpha, v_\beta, s_{\alpha,\beta})$ lattice equation in the third lattice
direction (`\eqref{eq:uvssyst}`, line 794). -/
theorem coupledUVSSystem_third_dir (L : PeriodPair) (ξ ν α β : ℂ)
    (u u_L v_a v_a_L v_b v_b_L v_n_L v_nn s_ab s_ab_L s_an_L s_nnb : ℂ)
    (hh_nnnn : hKernel L ξ (-ν) (-ν) ≠ 0)
    (hh_nn : hKernel L (ξ - 2 * ν) ν ν ≠ 0)
    (hh_na : hKernel L (ξ - 2 * ν) ν α ≠ 0)
    (hh_nnb : hKernel L ξ (-ν) β ≠ 0)
    (hv_nn : v_nn ≠ 0) (hv_n_L : v_n_L ≠ 0)
    (h_uv : hKernel L (ξ - 2 * ν) ν ν + u - u_L = hKernel L (ξ - 2 * ν) ν ν * v_n_L * v_nn)
    (h_va : v_a_L - (hKernel L ξ (-ν) α / hKernel L (ξ - 2 * ν) ν α) * v_a =
      hKernel L ξ (-ν) (-ν) * (s_an_L - 1 / hKernel L (ξ - 2 * ν) ν α) * v_nn)
    (h_vb : v_b - (hKernel L (ξ - 2 * ν) ν β / hKernel L ξ (-ν) β) * v_b_L =
      hKernel L (ξ - 2 * ν) ν ν * (s_nnb - 1 / hKernel L ξ (-ν) β) * v_n_L)
    (h_S : (hKernel L ξ α (-ν) * hKernel L ξ (-ν) β * s_ab -
        hKernel L (ξ - 2 * ν) α ν * hKernel L (ξ - 2 * ν) ν β * s_ab_L) /
          hKernel L ξ (-ν) (-ν) +
        (1 - hKernel L (ξ - 2 * ν) α ν * s_an_L) *
          (1 - hKernel L ξ (-ν) β * s_nnb) = 1) :
    hKernel L ξ α (-ν) * hKernel L ξ (-ν) β * s_ab -
        hKernel L (ξ - 2 * ν) α ν * hKernel L (ξ - 2 * ν) ν β * s_ab_L -
      ((hKernel L ξ α (-ν) * v_a - hKernel L (ξ - 2 * ν) α ν * v_a_L) *
        (hKernel L ξ β (-ν) * v_b - hKernel L (ξ - 2 * ν) β ν * v_b_L)) /
        (u - u_L + hKernel L (ξ - 2 * ν) ν ν) =
      hKernel L ξ (-ν) (-ν) :=
  coupledUVSSystem_first_dir L ξ ν α β u u_L v_a v_a_L v_b v_b_L v_n_L v_nn
    s_ab s_ab_L s_an_L s_nnb hh_nnnn hh_nn hh_na hh_nnb hv_nn hv_n_L h_uv h_va h_vb h_S

end Papers.arxiv_2511_18300
