module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, Ronojoy Adhikari,
   "Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid", arXiv:2510.18125
   (v2), https://arxiv.org/abs/2510.18125, DOI: https://doi.org/10.1103/c914-x8r2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SpecialEuclidean2
public import Papers.arxiv_2510_18125.EulerBernoulliLimit
public import Papers.arxiv_2510_18125.Kinematics
public import Papers.arxiv_2510_18125.Linearization
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Linear Stability Spectrum, Transcendental Eigenvalue Equation, and Closed-Form Modes

Formalization of Section VI (Eqs. (30)--(35), Tables I--II), Section VII (Eq. (37)), and
Appendix C (Eqs. (63)--(71)) of Mohamed Warda and Ronojoy Adhikari, *Elastohydrodynamic
instabilities of a soft robotic arm in a viscous fluid*, `arXiv:2510.18125v2`
(`DOI: 10.1103/c914-x8r2`).

## Main declarations

* Longitudinal/transverse block decoupling (Section VI): `linOpLC_longitudinal`,
  `linOpLC_transverse`, `longitudinal_eigenvalue_real_neg`, `longitudinalMode`,
  `longitudinalEigenvalue`, `longitudinalMode_solves_eigenproblem`.
* Non-dimensionalization & Table II regimes (Eqs. (31)--(34), Tables I--II): `shortTimeScale`,
  `longTimeScale`, `dimlessStiff1`, `dimlessStiff2`, `dimlessFric1`, `dimlessFric3`,
  `dimlessFollowerForce`, `IsDimlessTransverseEigenmode`,
  `dim_iff_dimless_transverse_eigenproblem`, `DimlessTransverseParams`,
  `table1InextensibleUnshearable`, `table1Shearable`, `table1ExtensibleModerate`,
  `table1ExtensibleSoft`.
* Quartic spatial dispersion, $4 \times 4$ boundary matrix, transcendental equation, and
  closed-form eigenmodes (Appendix C, Eqs. (63)--(71)): `transverseCouplingMu`,
  `spatialQuarticPoly`, `paperLiteralSpatialQuarticPoly`,
  `erratum_appendixC_eq55_counterexample`, `spatialQuarticPoly_eq_det`,
  `spatialQuarticPoly_four_roots`, `spatialQuarticPoly_zero_force_real_roots`,
  `transverseGainG1`, `transverseGainG2`, `transverseBasisMode1`, `transverseBasisMode2`,
  `transverseBasisMode3`, `transverseBasisMode4`, `boundaryMatrixDelta`, `charCoeffB1`,
  `charCoeffB2`, `charCoeffB3`, `transcendentalCharExpr`, `det_boundaryMatrixDelta_eq`,
  `eigenmodeFactorG`, `closedFormEigenmode`, `closedFormEigenmode_solves_ode_and_bc`,
  `closedFormEigenmode_tip_normalized`.
* Perturbed initial configuration for nonlinear simulation (Section VII, Eq. (37)):
  `perturbedInitFrame`, `perturbedInitDeformation`, `perturbedInitFrame_clamped_zero`,
  `perturbedInitDeformation_first_order`.

## Source correspondence

* `manuscript.tex` (`arXiv:2510.18125v2`): Section VI (Eqs. (30)--(35), Tables I--II),
  Section VII (Eq. (37)), and Appendix C (Eqs. (63)--(71)).

## Formalization notes

* Appendix C, Eq. (64) of `arXiv:2510.18125v2` (Eq. (55) in `v1`) omits the
  $1/\tilde{\gamma}_3$ factors on the $\tilde{\mathcal{F}}\mu$ and $\nu\mu$ terms when dividing
  the $2 \times 2$ transverse characteristic determinant by $\tilde{\gamma}_3$.
  `paperLiteralSpatialQuarticPoly` captures the verbatim Eq. (64),
  `erratum_appendixC_eq55_counterexample` proves that its roots fail the transverse exponential
  ansatz determinant whenever $\tilde{\gamma}_3 \neq 1$, and `spatialQuarticPoly` provides the
  repaired quartic equation.
-/

public section

namespace Papers.arxiv_2510_18125

open Complex PaperLib.SpecialEuclidean2

/-! ### Section 1: Longitudinal/Transverse Decoupling and Longitudinal Spectrum -/

/-- Action of $\mathcal{L}$ on a purely longitudinal perturbation $\Xi = (X, 0, 0)$:
$\mathcal{L}(X, 0, 0) = ((k_1/\gamma_1) X'', 0, 0)$ (Section VI). -/
theorem linOpLC_longitudinal (P : RodConstitutiveParams) (F : ℝ) (x dx d2x : ℂ) :
    linOpLC P F ![x, 0, 0] ![dx, 0, 0] ![d2x, 0, 0] =
      ![((P.k₁ : ℂ) * d2x) / (P.γ₁ : ℂ), 0, 0] := by
  ext i; fin_cases i <;> simp

/-- Action of $\mathcal{L}$ on a purely transverse perturbation $\Xi = (0, Y, \Theta)$:
the longitudinal component vanishes identically (Section VI). -/
theorem linOpLC_transverse (P : RodConstitutiveParams) (F : ℝ) (y dy d2y θ dθ d2θ : ℂ) :
    linOpLC P F ![0, y, θ] ![0, dy, dθ] ![0, d2y, d2θ] =
      ![0,
        ((P.k₂ : ℂ) * d2y - ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dθ) / (P.γ₂ : ℂ),
        (((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dy + (P.k₃ : ℂ) * d2θ -
          ((compressionRatio P F * (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ) * θ) /
          (P.γ₃ : ℂ)] := by
  ext i; fin_cases i <;> simp

/-- For any follower force $\mathcal{F} \in \mathbb{R}$, every nontrivial $C^2$ longitudinal
eigenmode $(X, 0, 0)$ satisfying the clamped-free boundary conditions $X(0) = 0$ and $X'(L) = 0$
has a real, strictly negative eigenvalue $\lambda^{\parallel} < 0$ (Section VI). -/
theorem longitudinal_eigenvalue_real_neg (P : RodConstitutiveParams) (_F : ℝ) (lam : ℂ)
    {X dX d2X : ℝ → ℂ}
    (hX : ∀ u ∈ Set.Icc 0 P.L, HasDerivAt X (dX u) u)
    (hdX : ∀ u ∈ Set.Icc 0 P.L, HasDerivAt dX (d2X u) u)
    (hbc0 : X 0 = 0) (hbcL : dX P.L = 0)
    (hnz : ∃ u ∈ Set.Icc 0 P.L, X u ≠ 0)
    (heig : ∀ u ∈ Set.Icc 0 P.L, ((P.k₁ : ℂ) * d2X u) / (P.γ₁ : ℂ) = lam * X u) :
    lam.im = 0 ∧ lam.re < 0 := by
  let ξ : ℝ → Fin 3 → ℂ := fun u ↦ ![X u, 0, 0]
  let dξ : ℝ → Fin 3 → ℂ := fun u ↦ ![dX u, 0, 0]
  let d2ξ : ℝ → Fin 3 → ℂ := fun u ↦ ![d2X u, 0, 0]
  have hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u := fun u hu i ↦ by
    fin_cases i <;> dsimp [ξ, dξ]
    · exact hX u hu
    · exact hasDerivAt_const u 0
    · exact hasDerivAt_const u 0
  have hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u := fun u hu i ↦ by
    fin_cases i <;> dsimp [dξ, d2ξ]
    · exact hdX u hu
    · exact hasDerivAt_const u 0
    · exact hasDerivAt_const u 0
  have hξbc : SatisfiesPrimalBCC P 0 ξ dξ := by
    rw [satisfiesPrimalBCC_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [ξ, hbc0]
    · ext i; fin_cases i <;> simp [ξ, dξ, hbcL]
  have hnz' : ∃ u ∈ Set.Icc 0 P.L, ξ u ≠ 0 := by
    obtain ⟨u, hu, hu_ne⟩ := hnz
    refine ⟨u, hu, fun h0 ↦ hu_ne ?_⟩
    simpa [ξ] using congrFun h0 0
  have heig' : ∀ u ∈ Set.Icc 0 P.L, linOpLC P 0 (ξ u) (dξ u) (d2ξ u) = lam • ξ u := by
    intro u hu
    dsimp [ξ, dξ, d2ξ]
    rw [linOpLC_longitudinal]
    ext i; fin_cases i <;> simp [heig u hu]
  exact linOpLC_eigenvalue_real_neg_zero_force P lam hξ hdξ hξbc hnz' heig'

/-- Explicit $n$-th longitudinal quarter-wave eigenmode
$X_n(u) = \sin\bigl(\frac{(2n+1)\pi u}{2L}\bigr)$ ($n \in \mathbb{N}$). -/
@[expose] noncomputable def longitudinalMode (L : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.sin (((2 * (n : ℝ) + 1) * Real.pi * u) / (2 * L))

/-- Explicit $n$-th longitudinal eigenvalue
$\lambda_n^{\parallel} = -\frac{k_1}{\gamma_1}\bigl(\frac{(2n+1)\pi}{2L}\bigr)^2 < 0$. -/
@[expose] noncomputable def longitudinalEigenvalue (P : RodConstitutiveParams) (n : ℕ) : ℝ :=
  -(P.k₁ / P.γ₁) * (((2 * (n : ℝ) + 1) * Real.pi) / (2 * P.L)) ^ 2

/-- Strict negativity $\lambda_n^{\parallel} < 0$ of every longitudinal mode eigenvalue. -/
theorem longitudinalEigenvalue_neg (P : RodConstitutiveParams) (n : ℕ) :
    longitudinalEigenvalue P n < 0 := by
  have hkγ : 0 < P.k₁ / P.γ₁ := div_pos P.hk₁ P.hγ₁
  have hnum : 0 < (2 * (n : ℝ) + 1) * Real.pi := by positivity [Real.pi_pos]
  have hq : 0 < ((2 * (n : ℝ) + 1) * Real.pi) / (2 * P.L) := div_pos hnum (by linarith [P.hL])
  have hsq : 0 < (((2 * (n : ℝ) + 1) * Real.pi) / (2 * P.L)) ^ 2 := sq_pos_of_pos hq
  dsimp [longitudinalEigenvalue]
  nlinarith

/-- Each longitudinal mode $X_n(u) = \sin\bigl(\frac{(2n+1)\pi u}{2L}\bigr)$ satisfies
$(k_1/\gamma_1) X_n''(u) = \lambda_n^{\parallel} X_n(u)$ and the boundary conditions
$X_n(0) = 0$ and $X_n'(L) = 0$. -/
theorem longitudinalMode_solves_eigenproblem (P : RodConstitutiveParams) (n : ℕ) :
    let q : ℝ := ((2 * (n : ℝ) + 1) * Real.pi) / (2 * P.L)
    let dX : ℝ → ℝ := fun u ↦ q * Real.cos (q * u)
    let d2X : ℝ → ℝ := fun u ↦ -(q ^ 2) * Real.sin (q * u)
    (∀ u, HasDerivAt (longitudinalMode P.L n) (dX u) u) ∧
      (∀ u, HasDerivAt dX (d2X u) u) ∧
      longitudinalMode P.L n 0 = 0 ∧
      dX P.L = 0 ∧
      ∀ u, (P.k₁ * d2X u) / P.γ₁ = longitudinalEigenvalue P n * longitudinalMode P.L n u := by
  intro q dX d2X
  have hmode : longitudinalMode P.L n = fun u ↦ Real.sin (q * u) := by
    ext u; dsimp [longitudinalMode, q]; congr 1; ring
  have hL_ne : P.L ≠ 0 := ne_of_gt P.hL
  have hγ₁_ne : P.γ₁ ≠ 0 := ne_of_gt P.hγ₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hmode]
    have hlin : HasDerivAt (fun s ↦ q * s) q u := by
      simpa using (hasDerivAt_id u).const_mul q
    exact ((Real.hasDerivAt_sin (q * u)).comp u hlin).congr_deriv (by dsimp [dX]; ring)
  · intro u
    have hlin : HasDerivAt (fun s ↦ q * s) q u := by
      simpa using (hasDerivAt_id u).const_mul q
    have hcos : HasDerivAt (fun s ↦ Real.cos (q * s)) (-Real.sin (q * u) * q) u :=
      (Real.hasDerivAt_cos (q * u)).comp u hlin
    exact (hcos.const_mul q).congr_deriv (by dsimp [d2X]; ring)
  · simp [longitudinalMode]
  · dsimp [dX, q]
    have harg : ((2 * (n : ℝ) + 1) * Real.pi) / (2 * P.L) * P.L =
        (n : ℝ) * Real.pi + Real.pi / 2 := by
      field_simp [hL_ne]
    rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
    ring
  · intro u
    rw [hmode]
    dsimp [d2X, longitudinalEigenvalue, q]
    field_simp [hγ₁_ne]

/-! ### Section 2: Non-Dimensionalization and Table II Parameter Regimes -/

/-- Short relaxation time scale $\tau_1 = \gamma_3 / k_2$ (Eq. (31)). -/
@[expose] noncomputable def shortTimeScale (P : RodConstitutiveParams) : ℝ := P.γ₃ / P.k₂

/-- Long bending time scale $\tau_2 = \gamma_2 L^4 / k_3$ (Eq. (31)). -/
@[expose] noncomputable def longTimeScale (P : RodConstitutiveParams) : ℝ := P.γ₂ * P.L ^ 4 / P.k₃

theorem shortTimeScale_pos (P : RodConstitutiveParams) : 0 < shortTimeScale P :=
  div_pos P.hγ₃ P.hk₂

theorem longTimeScale_pos (P : RodConstitutiveParams) : 0 < longTimeScale P :=
  div_pos (mul_pos P.hγ₂ (pow_pos P.hL 4)) P.hk₃

/-- Dimensionless extensional stiffness $\tilde{k}_1 = k_1 L^2 / k_3$ (Eq. (32)). -/
@[expose] noncomputable def dimlessStiff1 (P : RodConstitutiveParams) : ℝ := P.k₁ * P.L ^ 2 / P.k₃

/-- Dimensionless shear stiffness $\tilde{k}_2 = k_2 L^2 / k_3$ (Eq. (32)). -/
@[expose] noncomputable def dimlessStiff2 (P : RodConstitutiveParams) : ℝ := P.k₂ * P.L ^ 2 / P.k₃

/-- Dimensionless tangential friction $\tilde{\gamma}_1 = \gamma_1 / \gamma_2$ (Eq. (33)). -/
@[expose] noncomputable def dimlessFric1 (P : RodConstitutiveParams) : ℝ := P.γ₁ / P.γ₂

/-- Dimensionless rotational friction $\tilde{\gamma}_3 = \gamma_3 / (\gamma_2 L^2)$ (Eq. (33)). -/
@[expose] noncomputable def dimlessFric3 (P : RodConstitutiveParams) : ℝ :=
  P.γ₃ / (P.γ₂ * P.L ^ 2)

/-- Dimensionless follower force $\tilde{\mathcal{F}} = \mathcal{F} L^2 / k_3$ (Eq. (34)). -/
@[expose] noncomputable def dimlessFollowerForce (P : RodConstitutiveParams) (F : ℝ) : ℝ :=
  F * P.L ^ 2 / P.k₃

theorem dimlessStiff1_pos (P : RodConstitutiveParams) : 0 < dimlessStiff1 P :=
  div_pos (mul_pos P.hk₁ (sq_pos_of_pos P.hL)) P.hk₃

theorem dimlessStiff2_pos (P : RodConstitutiveParams) : 0 < dimlessStiff2 P :=
  div_pos (mul_pos P.hk₂ (sq_pos_of_pos P.hL)) P.hk₃

theorem dimlessFric3_pos (P : RodConstitutiveParams) : 0 < dimlessFric3 P :=
  div_pos P.hγ₃ (mul_pos P.hγ₂ (sq_pos_of_pos P.hL))

/-- Invariance of the compression factor $\nu = 1 - \mathcal{F}/k_1 =
1 - \tilde{\mathcal{F}}/\tilde{k}_1$ under non-dimensionalization. -/
theorem compressionRatio_eq_dimless (P : RodConstitutiveParams) (F : ℝ) :
    compressionRatio P F = 1 - dimlessFollowerForce P F / dimlessStiff1 P := by
  have hk₁ : P.k₁ ≠ 0 := ne_of_gt P.hk₁
  have hk₃ : P.k₃ ≠ 0 := ne_of_gt P.hk₃
  have hL : P.L ≠ 0 := ne_of_gt P.hL
  rw [compressionRatio_apply, dimlessFollowerForce, dimlessStiff1]
  field_simp [hk₁, hk₃, hL]

/-- Non-dimensional transverse eigenvalue problem on $[0, 1]$:
$\tilde{k}_2 \tilde{Y}'' - \mu \tilde{\Theta}' = \omega \tilde{Y}$ and
$\mu \tilde{Y}' + \tilde{\Theta}'' - \nu \mu \tilde{\Theta} =
\tilde{\gamma}_3 \omega \tilde{\Theta}$
with $\mu = \tilde{k}_2 \nu + \tilde{\mathcal{F}}$ and clamped-free BCs
$\tilde{Y}(0) = \tilde{\Theta}(0) = 0$,
$\tilde{Y}'(1) - \nu \tilde{\Theta}(1) = \tilde{\Theta}'(1) = 0$ (Section VI & Appendix C). -/
@[expose] def IsDimlessTransverseEigenmode (k₂Tilde γ₃Tilde FTilde ν : ℝ) (ω : ℂ)
    (Y dY d2Y Θ dΘ d2Θ : ℝ → ℂ) : Prop :=
  let μ : ℝ := k₂Tilde * ν + FTilde
  Y 0 = 0 ∧ Θ 0 = 0 ∧
  dY 1 - (ν : ℂ) * Θ 1 = 0 ∧ dΘ 1 = 0 ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (k₂Tilde : ℂ) * d2Y s - (μ : ℂ) * dΘ s = ω * Y s ∧
    (μ : ℂ) * dY s + d2Θ s - ((ν * μ : ℝ) : ℂ) * Θ s = (γ₃Tilde : ℂ) * ω * Θ s

/-- Exact equivalence between the dimensional transverse eigenvalue problem on $[0, L]$ and the
non-dimensional transverse eigenvalue problem on $[0, 1]$ under $\tilde{u} = u/L$,
$\tilde{Y}(s) = Y(Ls)/L$, $\tilde{\Theta}(s) = \Theta(Ls)$, and
$\omega = \tau_2 \omega_{\mathrm{dim}}$ (Section VI, Eqs. (31)--(34)). -/
theorem dim_iff_dimless_transverse_eigenproblem (P : RodConstitutiveParams) (F : ℝ)
    (ωDim : ℂ) (Y dY d2Y Θ dΘ d2Θ : ℝ → ℂ) :
    let ν : ℝ := compressionRatio P F
    let Yt : ℝ → ℂ := fun s ↦ Y (P.L * s) / (P.L : ℂ)
    let dYt : ℝ → ℂ := fun s ↦ dY (P.L * s)
    let d2Yt : ℝ → ℂ := fun s ↦ (P.L : ℂ) * d2Y (P.L * s)
    let Θt : ℝ → ℂ := fun s ↦ Θ (P.L * s)
    let dΘt : ℝ → ℂ := fun s ↦ (P.L : ℂ) * dΘ (P.L * s)
    let d2Θt : ℝ → ℂ := fun s ↦ ((P.L ^ 2 : ℝ) : ℂ) * d2Θ (P.L * s)
    (SatisfiesPrimalBCC P F (fun u ↦ ![0, Y u, Θ u]) (fun u ↦ ![0, dY u, dΘ u]) ∧
      ∀ u ∈ Set.Icc 0 P.L,
        linOpLC P F ![0, Y u, Θ u] ![0, dY u, dΘ u] ![0, d2Y u, d2Θ u] =
          ωDim • ![0, Y u, Θ u]) ↔
    IsDimlessTransverseEigenmode (dimlessStiff2 P) (dimlessFric3 P)
      (dimlessFollowerForce P F) ν ((longTimeScale P : ℂ) * ωDim)
      Yt dYt d2Yt Θt dΘt d2Θt := by
  intro ν Yt dYt d2Yt Θt dΘt d2Θt
  have hk₃ : (P.k₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hk₃)
  have hγ₂ : (P.γ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₂)
  have hγ₃ : (P.γ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₃)
  have hL : (P.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hL)
  have hL_pos : 0 < P.L := P.hL
  have hbc_iff :
      SatisfiesPrimalBCC P F (fun u ↦ ![0, Y u, Θ u]) (fun u ↦ ![0, dY u, dΘ u]) ↔
      Yt 0 = 0 ∧ Θt 0 = 0 ∧ dYt 1 - (ν : ℂ) * Θt 1 = 0 ∧ dΘt 1 = 0 := by
    rw [satisfiesPrimalBCC_iff]
    constructor
    · rintro ⟨h0, hLbc⟩
      have hY0 : Y 0 = 0 := by simpa using congrFun h0 1
      have hΘ0 : Θ 0 = 0 := by simpa using congrFun h0 2
      have h1 : dY P.L - (ν : ℂ) * Θ P.L = 0 := by
        simpa [ν] using congrFun hLbc 1
      have h2 : dΘ P.L = 0 := by simpa using congrFun hLbc 2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Yt, hY0]
      · simp [Θt, hΘ0]
      · simp [dYt, Θt, h1]
      · simp [dΘt, h2]
    · rintro ⟨hYt0, hΘt0, hYt1, hΘt1⟩
      have hY0 : Y 0 = 0 := by
        have h' : Y 0 / (P.L : ℂ) = 0 := by simpa [Yt] using hYt0
        exact (div_eq_zero_iff.mp h').resolve_right hL
      have hΘ0 : Θ 0 = 0 := by simpa [Θt] using hΘt0
      have h1 : dY P.L - (ν : ℂ) * Θ P.L = 0 := by simpa [dYt, Θt] using hYt1
      have h2 : dΘ P.L = 0 := by
        have h' : (P.L : ℂ) * dΘ P.L = 0 := by simpa [dΘt] using hΘt1
        exact (mul_eq_zero.mp h').resolve_left hL
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i <;> simp [hY0, hΘ0]
      · ext i; fin_cases i <;> simp [ν, h1, h2]
  constructor
  · rintro ⟨hbc, hpde⟩
    obtain ⟨hYt0, hΘt0, hYt1, hΘt1⟩ := hbc_iff.mp hbc
    refine ⟨hYt0, hΘt0, hYt1, hΘt1, fun s hs ↦ ?_⟩
    have hu : P.L * s ∈ Set.Icc 0 P.L :=
      ⟨mul_nonneg (le_of_lt hL_pos) hs.1, by nlinarith [hs.2]⟩
    have hpu := hpde (P.L * s) hu
    rw [linOpLC_transverse] at hpu
    have hpu1 := congrFun hpu 1
    have hpu2 := congrFun hpu 2
    dsimp at hpu1 hpu2
    rw [div_eq_iff hγ₂] at hpu1
    rw [div_eq_iff hγ₃] at hpu2
    push_cast at hpu1 hpu2
    dsimp [Yt, dYt, d2Yt, Θt, dΘt, d2Θt, dimlessStiff2, dimlessFric3, dimlessFollowerForce,
      longTimeScale, ν]
    push_cast
    refine ⟨?_, ?_⟩
    · field_simp [hk₃, hL]
      linear_combination hpu1
    · field_simp [hk₃, hγ₂, hL]
      linear_combination hpu2
  · rintro ⟨hYt0, hΘt0, hYt1, hΘt1, hpde_t⟩
    refine ⟨hbc_iff.mpr ⟨hYt0, hΘt0, hYt1, hΘt1⟩, fun u hu ↦ ?_⟩
    have hs : u / P.L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 (le_of_lt hL_pos), (div_le_one hL_pos).mpr hu.2⟩
    have hLs : P.L * (u / P.L) = u := mul_div_cancel₀ u (ne_of_gt hL_pos)
    obtain ⟨h1t, h2t⟩ := hpde_t (u / P.L) hs
    dsimp [Yt, dYt, d2Yt, Θt, dΘt, d2Θt, dimlessStiff2, dimlessFric3, dimlessFollowerForce,
      longTimeScale, ν] at h1t h2t
    rw [hLs] at h1t h2t
    push_cast at h1t h2t
    field_simp [hk₃, hL] at h1t
    field_simp [hk₃, hγ₂, hL] at h2t
    rw [linOpLC_transverse]
    ext i; fin_cases i <;> dsimp
    · simp
    · rw [div_eq_iff hγ₂]
      push_cast
      linear_combination h1t
    · rw [div_eq_iff hγ₃]
      push_cast
      linear_combination h2t

/-- Non-dimensional transverse parameter triple $P = (\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3)$
(Section VI, Eqs. (32)--(34) & Tables I--II). -/
@[ext]
structure DimlessTransverseParams where
  /-- Dimensionless extensional stiffness $\tilde{k}_1 > 0$. -/
  k₁Tilde : ℝ
  /-- Dimensionless shear stiffness $\tilde{k}_2 > 0$. -/
  k₂Tilde : ℝ
  /-- Dimensionless rotational friction $\tilde{\gamma}_3 > 0$. -/
  γ₃Tilde : ℝ
  /-- Positivity of $\tilde{k}_1$. -/
  hk₁ : 0 < k₁Tilde
  /-- Positivity of $\tilde{k}_2$. -/
  hk₂ : 0 < k₂Tilde
  /-- Positivity of $\tilde{\gamma}_3$. -/
  hγ₃ : 0 < γ₃Tilde

/-- Table II (Table I in `v1`), Row 1: inextensible, unshearable regime
$(\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3) = (10^4, 10^4, 10^{-4})$. -/
noncomputable def table1InextensibleUnshearable : DimlessTransverseParams where
  k₁Tilde := 10000
  k₂Tilde := 10000
  γ₃Tilde := 1 / 10000
  hk₁ := by norm_num
  hk₂ := by norm_num
  hγ₃ := by norm_num

/-- Table II (Table I in `v1`), Row 2: shearable regime
$(\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3) = (10^4, 10^2, 10^{-2})$. -/
noncomputable def table1Shearable : DimlessTransverseParams where
  k₁Tilde := 10000
  k₂Tilde := 100
  γ₃Tilde := 1 / 100
  hk₁ := by norm_num
  hk₂ := by norm_num
  hγ₃ := by norm_num

/-- Table II (Table I in `v1`), Row 3: extensible regime with finite flutter window
$(\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3) = (2 \times 10^2, 10^4, 10^{-4})$. -/
noncomputable def table1ExtensibleModerate : DimlessTransverseParams where
  k₁Tilde := 200
  k₂Tilde := 10000
  γ₃Tilde := 1 / 10000
  hk₁ := by norm_num
  hk₂ := by norm_num
  hγ₃ := by norm_num

/-- Table II (Table I in `v1`), Row 4: strongly extensible regime where flutter is eliminated
$(\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3) = (10^2, 10^4, 10^{-4})$. -/
noncomputable def table1ExtensibleSoft : DimlessTransverseParams where
  k₁Tilde := 100
  k₂Tilde := 10000
  γ₃Tilde := 1 / 10000
  hk₁ := by norm_num
  hk₂ := by norm_num
  hγ₃ := by norm_num

/-- Verification of positive compression factors $\nu = 1 - \tilde{\mathcal{F}}/\tilde{k}_1 > 0$
across the Table II (Table I in `v1`) parameter regimes (e.g. $\tilde{\mathcal{F}} = 50$ in
Rows 1--4 and $\tilde{\mathcal{F}} = 160$ in the restabilized regime of Row 3). -/
theorem table1_compression_witnesses :
    0 < compressionFactor table1InextensibleUnshearable.k₁Tilde 50 ∧
      0 < compressionFactor table1Shearable.k₁Tilde 50 ∧
      0 < compressionFactor table1ExtensibleModerate.k₁Tilde 50 ∧
      0 < compressionFactor table1ExtensibleModerate.k₁Tilde 160 ∧
      0 < compressionFactor table1ExtensibleSoft.k₁Tilde 50 := by
  simp [table1InextensibleUnshearable, table1Shearable, table1ExtensibleModerate,
    table1ExtensibleSoft, compressionFactor_apply]
  norm_num

/-! ### Section 3: Quartic Spatial Wavenumber Equation and Root Structure (Appendix C) -/

/-- Auxiliary transverse coupling parameter $\mu = \tilde{k}_2 \nu + \tilde{\mathcal{F}}$
(Appendix C, preceding Eq. (63)). -/
@[expose] def transverseCouplingMu (k₂Tilde FTilde ν : ℝ) : ℝ :=
  k₂Tilde * ν + FTilde

@[simp]
theorem transverseCouplingMu_apply (k₂Tilde FTilde ν : ℝ) :
    transverseCouplingMu k₂Tilde FTilde ν = k₂Tilde * ν + FTilde := by
  unfold transverseCouplingMu; rfl

/-- Repaired quartic spatial wavenumber polynomial in $q \in \mathbb{C}$
(Appendix C, Eq. (64) in `v2`; Eq. (55) in `v1`):
$\frac{\tilde{k}_2}{\tilde{\gamma}_3} q^4 +
\left(\frac{\tilde{\mathcal{F}}\mu}{\tilde{\gamma}_3} -
\left(\tilde{k}_2 + \frac{1}{\tilde{\gamma}_3}\right)\omega\right) q^2 +
\omega\left(\omega + \frac{\nu\mu}{\tilde{\gamma}_3}\right)$. -/
@[expose] noncomputable def spatialQuarticPoly (k₂Tilde γ₃Tilde FTilde ν : ℝ) (ω q : ℂ) : ℂ :=
  let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
  ((k₂Tilde / γ₃Tilde : ℝ) : ℂ) * q ^ 4 +
    (((FTilde * μ / γ₃Tilde : ℝ) : ℂ) - ((k₂Tilde + 1 / γ₃Tilde : ℝ) : ℂ) * ω) * q ^ 2 +
    ω * (ω + ((ν * μ / γ₃Tilde : ℝ) : ℂ))

/-- Verbatim quartic spatial wavenumber polynomial printed in Appendix C, Eq. (64) of
`arXiv:2510.18125v2` (Eq. (55) in `v1`), which omits the $1/\tilde{\gamma}_3$ factors on
$\tilde{\mathcal{F}}\mu$ and $\nu\mu$. -/
@[expose] noncomputable def paperLiteralSpatialQuarticPoly (k₂Tilde γ₃Tilde FTilde ν : ℝ)
    (ω q : ℂ) : ℂ :=
  let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
  ((k₂Tilde / γ₃Tilde : ℝ) : ℂ) * q ^ 4 +
    (((FTilde * μ : ℝ) : ℂ) - ((k₂Tilde + 1 / γ₃Tilde : ℝ) : ℂ) * ω) * q ^ 2 +
    ω * (ω + ((ν * μ : ℝ) : ℂ))

/-- Counterexample demonstrating that the verbatim Eq. (64) in Appendix C of `arXiv:2510.18125v2`
(Eq. (55) in `v1`; `paperLiteralSpatialQuarticPoly`) is inconsistent with the $2 \times 2$
transverse exponential ansatz determinant
$(\tilde{k}_2 q^2 - \omega)(q^2 - \nu\mu - \tilde{\gamma}_3\omega) + \mu^2 q^2$
whenever $\tilde{\gamma}_3 \neq 1$: for $(\tilde{k}_2, \tilde{\gamma}_3, \tilde{\mathcal{F}},
\nu, \omega) = (1, 1/2, 1, 1, 1)$ (satisfying $\tilde{k}_2 > 0, \tilde{\gamma}_3 > 0,
\tilde{\mathcal{F}} > 0, \nu > 0$), no $q \in \mathbb{C}$ is a common zero of
`paperLiteralSpatialQuarticPoly` and the transverse characteristic determinant, and at $q = 1$
they evaluate to $4 \neq 0$ and $4 \neq 0$ (rescaled by $\tilde{\gamma}_3^{-1}$ to $8 \neq 0$). -/
theorem erratum_appendixC_eq55_counterexample :
    let μ : ℝ := transverseCouplingMu 1 1 1
    (∀ q : ℂ,
      ¬ (paperLiteralSpatialQuarticPoly 1 (1 / 2) 1 1 1 q = 0 ∧
        ((1 : ℂ) * q ^ 2 - 1) * (q ^ 2 - ((1 * μ : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * 1) +
          ((μ : ℂ) * q) ^ 2 = 0)) ∧
    paperLiteralSpatialQuarticPoly 1 (1 / 2) 1 1 1 1 = 4 ∧
    ((1 : ℂ) * (1 : ℂ) ^ 2 - 1) * ((1 : ℂ) ^ 2 - ((1 * μ : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * 1) +
      ((μ : ℂ) * 1) ^ 2 = 4 := by
  intro μ
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨hlit, hdet⟩
    dsimp [paperLiteralSpatialQuarticPoly, μ, transverseCouplingMu] at hlit hdet
    push_cast at hlit hdet
    have hq2 : q ^ 2 + 1 = 0 := by
      linear_combination (1 : ℂ) * hdet - ((1 : ℂ) / 2) * hlit
    have hq2_eq : q ^ 2 = -1 := by linear_combination hq2
    have hq4_eq : q ^ 4 = 1 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hq2_eq]
        _ = 1 := by ring
    rw [hq4_eq, hq2_eq] at hlit
    norm_num at hlit
  · dsimp [paperLiteralSpatialQuarticPoly, μ, transverseCouplingMu]
    push_cast
    norm_num
  · dsimp [μ, transverseCouplingMu]
    push_cast
    norm_num

/-- Multiplying the repaired spatial quartic polynomial Eq. (64) by $\tilde{\gamma}_3$ recovers
the $2 \times 2$ exponential ansatz determinant
$(\tilde{k}_2 q^2 - \omega)(q^2 - \nu\mu - \tilde{\gamma}_3 \omega) + \mu^2 q^2$. -/
theorem spatialQuarticPoly_eq_det (k₂Tilde γ₃Tilde FTilde ν : ℝ) (hγ₃ : γ₃Tilde ≠ 0)
    (ω q : ℂ) :
    let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
    (γ₃Tilde : ℂ) * spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω q =
      ((k₂Tilde : ℂ) * q ^ 2 - ω) * (q ^ 2 - ((ν * μ : ℝ) : ℂ) - (γ₃Tilde : ℂ) * ω) +
        ((μ : ℂ) * q) ^ 2 := by
  intro μ
  have hγ₃C : (γ₃Tilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₃
  dsimp [spatialQuarticPoly, μ, transverseCouplingMu]
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one]
  push_cast
  field_simp [hγ₃C]
  ring

/-- Because `spatialQuarticPoly` depends on $q$ only through $q^2$, if $\chi_1^2$ and $-\chi_2^2$
are roots of the associated quadratic in $q^2$, then all four spatial wavenumbers
$q \in \{\pm \chi_1, \pm i\chi_2\}$ satisfy `spatialQuarticPoly = 0` (Appendix C). -/
theorem spatialQuarticPoly_four_roots (k₂Tilde γ₃Tilde FTilde ν : ℝ) (ω χ₁ χ₂ : ℂ)
    (h1 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω χ₁ = 0)
    (h2 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (Complex.I * χ₂) = 0) :
    spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω χ₁ = 0 ∧
      spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (-χ₁) = 0 ∧
      spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (Complex.I * χ₂) = 0 ∧
      spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (-(Complex.I * χ₂)) = 0 := by
  have heven : ∀ z : ℂ,
      spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (-z) =
        spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω z := fun z ↦ by
    dsimp [spatialQuarticPoly]; ring
  exact ⟨h1, by rw [heven]; exact h1, h2, by rw [heven]; exact h2⟩

/-- At zero follower force ($\tilde{\mathcal{F}} = 0$, $\nu = 1$) and negative real bending-branch
decay rate $-\tilde{k}_2 / \tilde{\gamma}_3 < \omega < 0$ ($\tilde{k}_2, \tilde{\gamma}_3 > 0$),
the quadratic in $q^2$ has strictly positive discriminant and two real roots $q_1^2 > 0 > q_2^2$,
explaining why $\chi_1, \chi_2 \in \mathbb{R}$ in the convention $q \in \{\pm\chi_1, \pm i\chi_2\}$
(Appendix C). -/
theorem spatialQuarticPoly_zero_force_real_roots {k₂Tilde γ₃Tilde ω : ℝ}
    (hk₂ : 0 < k₂Tilde) (hγ₃ : 0 < γ₃Tilde) (hω_lo : -(k₂Tilde / γ₃Tilde) < ω) (hω : ω < 0) :
    let a : ℝ := k₂Tilde / γ₃Tilde
    let b : ℝ := -(k₂Tilde + 1 / γ₃Tilde) * ω
    let c : ℝ := ω * (ω + k₂Tilde / γ₃Tilde)
    0 < b ^ 2 - 4 * a * c ∧
      ∃ (χ₁ χ₂ : ℝ),
        0 < χ₁ ∧ 0 < χ₂ ∧
        spatialQuarticPoly k₂Tilde γ₃Tilde 0 1 (ω : ℂ) (χ₁ : ℂ) = 0 ∧
        spatialQuarticPoly k₂Tilde γ₃Tilde 0 1 (ω : ℂ) (Complex.I * (χ₂ : ℂ)) = 0 := by
  intro a b c
  have hdisc_id : b ^ 2 - 4 * a * c =
      ((k₂Tilde - 1 / γ₃Tilde) * ω) ^ 2 + 4 * (k₂Tilde ^ 2 / γ₃Tilde ^ 2) * (-ω) := by
    dsimp [a, b, c]; field_simp [ne_of_gt hγ₃]; ring
  have hterm2 : 0 < 4 * (k₂Tilde ^ 2 / γ₃Tilde ^ 2) * (-ω) :=
    mul_pos (mul_pos (by norm_num) (div_pos (sq_pos_of_pos hk₂) (sq_pos_of_pos hγ₃)))
      (neg_pos.mpr hω)
  have hdisc : 0 < b ^ 2 - 4 * a * c := by
    have : 0 ≤ ((k₂Tilde - 1 / γ₃Tilde) * ω) ^ 2 := sq_nonneg _
    linarith
  refine ⟨hdisc, ?_⟩
  let D : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc
  have hD_sq : D ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (le_of_lt hdisc)
  have ha_pos : 0 < a := div_pos hk₂ hγ₃
  have hb_pos : 0 < b := by
    have : 0 < k₂Tilde + 1 / γ₃Tilde := by positivity
    dsimp [b]; nlinarith
  let r₁ : ℝ := (-b + D) / (2 * a)
  let r₂ : ℝ := (b + D) / (2 * a)
  have hD_gt_b : b < D := by
    have hneg_c : 0 < -c := by
      dsimp [c]
      nlinarith [show 0 < ω + k₂Tilde / γ₃Tilde by linarith]
    have hac : 0 < 4 * a * (-c) := mul_pos (mul_pos (by norm_num) ha_pos) hneg_c
    have hsq_lt : b ^ 2 < D ^ 2 := by linarith
    nlinarith
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by linarith)
  have hr₂_pos : 0 < r₂ := div_pos (by linarith) (by linarith)
  refine ⟨Real.sqrt r₁, Real.sqrt r₂, Real.sqrt_pos.mpr hr₁_pos, Real.sqrt_pos.mpr hr₂_pos, ?_, ?_⟩
  · have hχ₁_sq : ((Real.sqrt r₁ : ℝ) : ℂ) ^ 2 = (r₁ : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hr₁_pos)
    have hq4 : ((Real.sqrt r₁ : ℝ) : ℂ) ^ 4 = (r₁ : ℂ) ^ 2 := by
      calc ((Real.sqrt r₁ : ℝ) : ℂ) ^ 4 = (((Real.sqrt r₁ : ℝ) : ℂ) ^ 2) ^ 2 := by ring
        _ = (r₁ : ℂ) ^ 2 := by rw [hχ₁_sq]
    dsimp [spatialQuarticPoly, transverseCouplingMu]
    rw [hq4, hχ₁_sq]
    have hreal : a * r₁ ^ 2 + b * r₁ + c = 0 := by
      dsimp [r₁]
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      calc a * ((-b + D) / (2 * a)) ^ 2 + b * ((-b + D) / (2 * a)) + c
          = (D ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by field_simp [ha_ne]; ring
        _ = 0 := by rw [hD_sq]; ring
    have hcast : ((a * r₁ ^ 2 + b * r₁ + c : ℝ) : ℂ) = 0 := by rw [hreal, Complex.ofReal_zero]
    dsimp [a, b, c] at hcast
    push_cast at hcast ⊢
    linear_combination hcast
  · have hχ₂_sq : (Complex.I * ((Real.sqrt r₂ : ℝ) : ℂ)) ^ 2 = -(r₂ : ℂ) := by
      have hs : ((Real.sqrt r₂ : ℝ) : ℂ) ^ 2 = (r₂ : ℂ) := by
        exact_mod_cast Real.sq_sqrt (le_of_lt hr₂_pos)
      calc (Complex.I * ((Real.sqrt r₂ : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * ((Real.sqrt r₂ : ℝ) : ℂ) ^ 2 := by ring
        _ = (-1) * (r₂ : ℂ) := by rw [Complex.I_sq, hs]
        _ = -(r₂ : ℂ) := by ring
    have hq4 : (Complex.I * ((Real.sqrt r₂ : ℝ) : ℂ)) ^ 4 = (r₂ : ℂ) ^ 2 := by
      calc (Complex.I * ((Real.sqrt r₂ : ℝ) : ℂ)) ^ 4
          = ((Complex.I * ((Real.sqrt r₂ : ℝ) : ℂ)) ^ 2) ^ 2 := by ring
        _ = (-(r₂ : ℂ)) ^ 2 := by rw [hχ₂_sq]
        _ = (r₂ : ℂ) ^ 2 := by ring
    dsimp [spatialQuarticPoly, transverseCouplingMu]
    rw [hq4, hχ₂_sq]
    have hreal : a * r₂ ^ 2 - b * r₂ + c = 0 := by
      dsimp [r₂]
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      calc a * ((b + D) / (2 * a)) ^ 2 - b * ((b + D) / (2 * a)) + c
          = (D ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by field_simp [ha_ne]; ring
        _ = 0 := by rw [hD_sq]; ring
    have hcast : ((a * r₂ ^ 2 - b * r₂ + c : ℝ) : ℂ) = 0 := by rw [hreal, Complex.ofReal_zero]
    dsimp [a, b, c] at hcast
    push_cast at hcast ⊢
    linear_combination hcast

/-! ### Section 4: Fundamental Basis Modes, $4 \times 4$ Boundary Matrix, and Characteristic
Equation -/

/-- Auxiliary polarization ratio $g_1 = \frac{\tilde{k}_2 \chi_1^2 - \omega}{\mu \chi_1}$
(Appendix C, Eq. (66)). -/
@[expose] noncomputable def transverseGainG1 (k₂Tilde FTilde ν : ℝ) (ω χ₁ : ℂ) : ℂ :=
  ((k₂Tilde : ℂ) * χ₁ ^ 2 - ω) / ((transverseCouplingMu k₂Tilde FTilde ν : ℂ) * χ₁)

/-- Auxiliary polarization ratio $g_2 = \frac{\tilde{k}_2 \chi_2^2 + \omega}{\mu \chi_2}$
(Appendix C, Eq. (66)). -/
@[expose] noncomputable def transverseGainG2 (k₂Tilde FTilde ν : ℝ) (ω χ₂ : ℂ) : ℂ :=
  ((k₂Tilde : ℂ) * χ₂ ^ 2 + ω) / ((transverseCouplingMu k₂Tilde FTilde ν : ℂ) * χ₂)

/-- First transverse basis mode $\Phi_1(u) = (0, \cosh(\chi_1 u), g_1 \sinh(\chi_1 u))$
(Appendix C, Eq. (65)). -/
@[expose] noncomputable def transverseBasisMode1 (g₁ χ₁ u : ℂ) : Fin 3 → ℂ :=
  ![0, Complex.cosh (χ₁ * u), g₁ * Complex.sinh (χ₁ * u)]

/-- Second transverse basis mode $\Phi_2(u) = (0, \sinh(\chi_1 u), g_1 \cosh(\chi_1 u))$
(Appendix C, Eq. (65)). -/
@[expose] noncomputable def transverseBasisMode2 (g₁ χ₁ u : ℂ) : Fin 3 → ℂ :=
  ![0, Complex.sinh (χ₁ * u), g₁ * Complex.cosh (χ₁ * u)]

/-- Third transverse basis mode $\Phi_3(u) = (0, \cos(\chi_2 u), -g_2 \sin(\chi_2 u))$
(Appendix C, Eq. (65)). -/
@[expose] noncomputable def transverseBasisMode3 (g₂ χ₂ u : ℂ) : Fin 3 → ℂ :=
  ![0, Complex.cos (χ₂ * u), -g₂ * Complex.sin (χ₂ * u)]

/-- Fourth transverse basis mode $\Phi_4(u) = (0, -\sin(\chi_2 u), -g_2 \cos(\chi_2 u))$
(Appendix C, Eq. (65)). -/
@[expose] noncomputable def transverseBasisMode4 (g₂ χ₂ u : ℂ) : Fin 3 → ℂ :=
  ![0, -Complex.sin (χ₂ * u), -g₂ * Complex.cos (χ₂ * u)]

private lemma algebraic_ode_hyperbolic {k₂Tilde γ₃Tilde FTilde ν : ℝ} {ω χ₁ : ℂ}
    (hγ₃ : γ₃Tilde ≠ 0) (hμ : transverseCouplingMu k₂Tilde FTilde ν ≠ 0) (hχ₁ : χ₁ ≠ 0)
    (hq : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω χ₁ = 0) :
    let g₁ : ℂ := transverseGainG1 k₂Tilde FTilde ν ω χ₁
    let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
    ((k₂Tilde : ℂ) * χ₁ ^ 2 - (μ : ℂ) * (g₁ * χ₁) = ω ∧
      (μ : ℂ) * χ₁ + g₁ * χ₁ ^ 2 - ((ν * μ : ℝ) : ℂ) * g₁ = (γ₃Tilde : ℂ) * ω * g₁) := by
  intro g₁ μ
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hdet := spatialQuarticPoly_eq_det k₂Tilde γ₃Tilde FTilde ν hγ₃ ω χ₁
  rw [hq, mul_zero] at hdet
  have hg₁ : (μ : ℂ) * χ₁ * g₁ = (k₂Tilde : ℂ) * χ₁ ^ 2 - ω := by
    dsimp [g₁, transverseGainG1, μ]
    exact mul_div_cancel₀ _ (mul_ne_zero hμC hχ₁)
  refine ⟨?_, ?_⟩
  · linear_combination -hg₁
  · apply mul_left_cancel₀ (mul_ne_zero hμC hχ₁)
    calc (μ : ℂ) * χ₁ * ((μ : ℂ) * χ₁ + g₁ * χ₁ ^ 2 - ((ν * μ : ℝ) : ℂ) * g₁)
        = ((μ : ℂ) * χ₁) ^ 2 + ((μ : ℂ) * χ₁ * g₁) * (χ₁ ^ 2 - ((ν * μ : ℝ) : ℂ)) := by ring
      _ = ((μ : ℂ) * χ₁) ^ 2 + ((k₂Tilde : ℂ) * χ₁ ^ 2 - ω) * (χ₁ ^ 2 - ((ν * μ : ℝ) : ℂ)) := by
          rw [hg₁]
      _ = (((k₂Tilde : ℂ) * χ₁ ^ 2 - ω) * (χ₁ ^ 2 - ((ν * μ : ℝ) : ℂ) - (γ₃Tilde : ℂ) * ω) +
            ((μ : ℂ) * χ₁) ^ 2) + (γ₃Tilde : ℂ) * ω * ((k₂Tilde : ℂ) * χ₁ ^ 2 - ω) := by ring
      _ = 0 + (γ₃Tilde : ℂ) * ω * ((μ : ℂ) * χ₁ * g₁) := by rw [← hdet, hg₁]
      _ = (μ : ℂ) * χ₁ * ((γ₃Tilde : ℂ) * ω * g₁) := by ring

private lemma algebraic_ode_trig {k₂Tilde γ₃Tilde FTilde ν : ℝ} {ω χ₂ : ℂ}
    (hγ₃ : γ₃Tilde ≠ 0) (hμ : transverseCouplingMu k₂Tilde FTilde ν ≠ 0) (hχ₂ : χ₂ ≠ 0)
    (hq : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (Complex.I * χ₂) = 0) :
    let g₂ : ℂ := transverseGainG2 k₂Tilde FTilde ν ω χ₂
    let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
    (-(k₂Tilde : ℂ) * χ₂ ^ 2 - (μ : ℂ) * (-g₂ * χ₂) = ω ∧
      (μ : ℂ) * (-χ₂) + g₂ * χ₂ ^ 2 + ((ν * μ : ℝ) : ℂ) * g₂ = -(γ₃Tilde : ℂ) * ω * g₂) := by
  intro g₂ μ
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hdet := spatialQuarticPoly_eq_det k₂Tilde γ₃Tilde FTilde ν hγ₃ ω (Complex.I * χ₂)
  dsimp only at hdet
  rw [hq, mul_zero] at hdet
  have hI2 : (Complex.I * χ₂) ^ 2 = -χ₂ ^ 2 := by
    calc (Complex.I * χ₂) ^ 2 = Complex.I ^ 2 * χ₂ ^ 2 := by ring
      _ = (-1) * χ₂ ^ 2 := by rw [Complex.I_sq]
      _ = -χ₂ ^ 2 := by ring
  have hIμ : ((μ : ℂ) * (Complex.I * χ₂)) ^ 2 = -((μ : ℂ) * χ₂) ^ 2 := by
    calc ((μ : ℂ) * (Complex.I * χ₂)) ^ 2 = Complex.I ^ 2 * ((μ : ℂ) * χ₂) ^ 2 := by ring
      _ = (-1) * ((μ : ℂ) * χ₂) ^ 2 := by rw [Complex.I_sq]
      _ = -((μ : ℂ) * χ₂) ^ 2 := by ring
  rw [hI2, hIμ] at hdet
  change 0 = ((k₂Tilde : ℂ) * (-χ₂ ^ 2) - ω) *
      (-χ₂ ^ 2 - ((ν * μ : ℝ) : ℂ) - (γ₃Tilde : ℂ) * ω) + -((μ : ℂ) * χ₂) ^ 2 at hdet
  have hg₂ : (μ : ℂ) * χ₂ * g₂ = (k₂Tilde : ℂ) * χ₂ ^ 2 + ω := by
    dsimp [g₂, transverseGainG2, μ]
    exact mul_div_cancel₀ _ (mul_ne_zero hμC hχ₂)
  refine ⟨?_, ?_⟩
  · linear_combination hg₂
  · apply mul_left_cancel₀ (mul_ne_zero hμC hχ₂)
    calc (μ : ℂ) * χ₂ * ((μ : ℂ) * (-χ₂) + g₂ * χ₂ ^ 2 + ((ν * μ : ℝ) : ℂ) * g₂)
        = -((μ : ℂ) * χ₂) ^ 2 + ((μ : ℂ) * χ₂ * g₂) * (χ₂ ^ 2 + ((ν * μ : ℝ) : ℂ)) := by ring
      _ = -((μ : ℂ) * χ₂) ^ 2 + ((k₂Tilde : ℂ) * χ₂ ^ 2 + ω) * (χ₂ ^ 2 + ((ν * μ : ℝ) : ℂ)) := by
          rw [hg₂]
      _ = (((k₂Tilde : ℂ) * (-χ₂ ^ 2) - ω) * (-χ₂ ^ 2 - ((ν * μ : ℝ) : ℂ) - (γ₃Tilde : ℂ) * ω) +
            -((μ : ℂ) * χ₂) ^ 2) - (γ₃Tilde : ℂ) * ω * ((k₂Tilde : ℂ) * χ₂ ^ 2 + ω) := by ring
      _ = 0 - (γ₃Tilde : ℂ) * ω * ((μ : ℂ) * χ₂ * g₂) := by rw [← hdet, hg₂]
      _ = (μ : ℂ) * χ₂ * (-(γ₃Tilde : ℂ) * ω * g₂) := by ring

/-- Every basis mode $\Phi_1, \Phi_2, \Phi_3, \Phi_4$ (Eq. (65)) is an exact solution of the
non-dimensional transverse eigenvalue ODE system on $\mathbb{C}$ whenever $\pm\chi_1, \pm i\chi_2$
solve the spatial quartic Eq. (64). -/
theorem transverseBasisModes_solve_ode {k₂Tilde γ₃Tilde FTilde ν : ℝ} {ω χ₁ χ₂ : ℂ}
    (hγ₃ : γ₃Tilde ≠ 0) (hμ : transverseCouplingMu k₂Tilde FTilde ν ≠ 0)
    (hχ₁ : χ₁ ≠ 0) (hχ₂ : χ₂ ≠ 0)
    (hq1 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω χ₁ = 0)
    (hq2 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (Complex.I * χ₂) = 0) (u : ℂ) :
    let μ : ℝ := transverseCouplingMu k₂Tilde FTilde ν
    let g₁ : ℂ := transverseGainG1 k₂Tilde FTilde ν ω χ₁
    let g₂ : ℂ := transverseGainG2 k₂Tilde FTilde ν ω χ₂
    ((k₂Tilde : ℂ) * (χ₁ ^ 2 * Complex.cosh (χ₁ * u)) -
        (μ : ℂ) * (g₁ * χ₁ * Complex.cosh (χ₁ * u)) = ω * Complex.cosh (χ₁ * u) ∧
      (μ : ℂ) * (χ₁ * Complex.sinh (χ₁ * u)) + g₁ * χ₁ ^ 2 * Complex.sinh (χ₁ * u) -
        ((ν * μ : ℝ) : ℂ) * (g₁ * Complex.sinh (χ₁ * u)) =
        (γ₃Tilde : ℂ) * ω * (g₁ * Complex.sinh (χ₁ * u))) ∧
    ((k₂Tilde : ℂ) * (χ₁ ^ 2 * Complex.sinh (χ₁ * u)) -
        (μ : ℂ) * (g₁ * χ₁ * Complex.sinh (χ₁ * u)) = ω * Complex.sinh (χ₁ * u) ∧
      (μ : ℂ) * (χ₁ * Complex.cosh (χ₁ * u)) + g₁ * χ₁ ^ 2 * Complex.cosh (χ₁ * u) -
        ((ν * μ : ℝ) : ℂ) * (g₁ * Complex.cosh (χ₁ * u)) =
        (γ₃Tilde : ℂ) * ω * (g₁ * Complex.cosh (χ₁ * u))) ∧
    ((k₂Tilde : ℂ) * (-(χ₂ ^ 2) * Complex.cos (χ₂ * u)) -
        (μ : ℂ) * (-g₂ * χ₂ * Complex.cos (χ₂ * u)) = ω * Complex.cos (χ₂ * u) ∧
      (μ : ℂ) * (-χ₂ * Complex.sin (χ₂ * u)) + g₂ * χ₂ ^ 2 * Complex.sin (χ₂ * u) -
        ((ν * μ : ℝ) : ℂ) * (-g₂ * Complex.sin (χ₂ * u)) =
        (γ₃Tilde : ℂ) * ω * (-g₂ * Complex.sin (χ₂ * u))) ∧
    ((k₂Tilde : ℂ) * (χ₂ ^ 2 * Complex.sin (χ₂ * u)) -
        (μ : ℂ) * (g₂ * χ₂ * Complex.sin (χ₂ * u)) = ω * (-Complex.sin (χ₂ * u)) ∧
      (μ : ℂ) * (-χ₂ * Complex.cos (χ₂ * u)) + g₂ * χ₂ ^ 2 * Complex.cos (χ₂ * u) -
        ((ν * μ : ℝ) : ℂ) * (-g₂ * Complex.cos (χ₂ * u)) =
        (γ₃Tilde : ℂ) * ω * (-g₂ * Complex.cos (χ₂ * u))) := by
  intro μ g₁ g₂
  obtain ⟨ha1, hb1⟩ := algebraic_ode_hyperbolic hγ₃ hμ hχ₁ hq1
  obtain ⟨ha2, hb2⟩ := algebraic_ode_trig hγ₃ hμ hχ₂ hq2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linear_combination Complex.cosh (χ₁ * u) * ha1
  · linear_combination Complex.sinh (χ₁ * u) * hb1
  · linear_combination Complex.sinh (χ₁ * u) * ha1
  · linear_combination Complex.cosh (χ₁ * u) * hb1
  · linear_combination Complex.cos (χ₂ * u) * ha2
  · linear_combination Complex.sin (χ₂ * u) * hb2
  · linear_combination -Complex.sin (χ₂ * u) * ha2
  · linear_combination Complex.cos (χ₂ * u) * hb2

/-- The $4 \times 4$ boundary-condition matrix $\Delta$ acting on $(C_1, C_2, C_3, C_4)$
representing $Y(0) = 0$, $\Theta(0) = 0$, $Y'(1) - \nu\Theta(1) = 0$, and $\Theta'(1) = 0$
(Appendix C, Eq. (67)). -/
@[expose] noncomputable def boundaryMatrixDelta (ν : ℝ) (g₁ g₂ χ₁ χ₂ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let a₁ : ℂ := χ₁ - (ν : ℂ) * g₁
  let a₂ : ℂ := χ₂ - (ν : ℂ) * g₂
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 1 => g₁
    | 1, 3 => -g₂
    | 2, 0 => a₁ * Complex.sinh χ₁
    | 2, 1 => a₁ * Complex.cosh χ₁
    | 2, 2 => -a₂ * Complex.sin χ₂
    | 2, 3 => -a₂ * Complex.cos χ₂
    | 3, 0 => g₁ * χ₁ * Complex.cosh χ₁
    | 3, 1 => g₁ * χ₁ * Complex.sinh χ₁
    | 3, 2 => -g₂ * χ₂ * Complex.cos χ₂
    | 3, 3 => g₂ * χ₂ * Complex.sin χ₂
    | _, _ => 0

/-- First coefficient $B_1 = (\chi_1(\chi_1 - \nu g_1) - \chi_2(\chi_2 - \nu g_2)) g_1$ of the
transcendental characteristic equation (Appendix C, Eq. (69)). -/
@[expose] def charCoeffB1 (ν : ℝ) (g₁ g₂ χ₁ χ₂ : ℂ) : ℂ :=
  (χ₁ * (χ₁ - (ν : ℂ) * g₁) - χ₂ * (χ₂ - (ν : ℂ) * g₂)) * g₁

/-- Second coefficient $B_2 = -(\chi_2(\chi_1 - \nu g_1) + \chi_1(\chi_2 - \nu g_2)) g_1$ of the
transcendental characteristic equation (Appendix C, Eq. (69)). -/
@[expose] def charCoeffB2 (ν : ℝ) (g₁ g₂ χ₁ χ₂ : ℂ) : ℂ :=
  -(χ₂ * (χ₁ - (ν : ℂ) * g₁) + χ₁ * (χ₂ - (ν : ℂ) * g₂)) * g₁

/-- Third coefficient $B_3 = \frac{\chi_2 g_2^2 (\chi_1 - \nu g_1) -
\chi_1 g_1^2 (\chi_2 - \nu g_2)}{g_2}$ of the transcendental characteristic equation
(Appendix C, Eq. (69)). -/
@[expose] noncomputable def charCoeffB3 (ν : ℝ) (g₁ g₂ χ₁ χ₂ : ℂ) : ℂ :=
  (χ₂ * g₂ ^ 2 * (χ₁ - (ν : ℂ) * g₁) - χ₁ * g₁ ^ 2 * (χ₂ - (ν : ℂ) * g₂)) / g₂

/-- Left-hand side $B_1 + B_2 \sinh\chi_1 \sin\chi_2 + B_3 \cosh\chi_1 \cos\chi_2$ of the
transcendental characteristic equation (Eqs. (35) and (68)). -/
@[expose] noncomputable def transcendentalCharExpr (ν : ℝ) (g₁ g₂ χ₁ χ₂ : ℂ) : ℂ :=
  charCoeffB1 ν g₁ g₂ χ₁ χ₂ +
    charCoeffB2 ν g₁ g₂ χ₁ χ₂ * Complex.sinh χ₁ * Complex.sin χ₂ +
    charCoeffB3 ν g₁ g₂ χ₁ χ₂ * Complex.cosh χ₁ * Complex.cos χ₂

/-- Exact evaluation of $\det \Delta = g_2 (B_1 + B_2 \sinh\chi_1 \sin\chi_2 +
B_3 \cosh\chi_1 \cos\chi_2)$ (Appendix C, Eqs. (67)--(69)). -/
theorem det_boundaryMatrixDelta_eq (ν : ℝ) (g₁ : ℂ) {g₂ : ℂ} (hg₂ : g₂ ≠ 0) (χ₁ χ₂ : ℂ) :
    (boundaryMatrixDelta ν g₁ g₂ χ₁ χ₂).det =
      g₂ * transcendentalCharExpr ν g₁ g₂ χ₁ χ₂ := by
  rw [Matrix.det_fin_four]
  have hh := Complex.cosh_sq_sub_sinh_sq χ₁
  have ht := Complex.cos_sq_add_sin_sq χ₂
  have hb3 : g₂ * (charCoeffB3 ν g₁ g₂ χ₁ χ₂ * Complex.cosh χ₁ * Complex.cos χ₂) =
      (χ₂ * g₂ ^ 2 * (χ₁ - (ν : ℂ) * g₁) - χ₁ * g₁ ^ 2 * (χ₂ - (ν : ℂ) * g₂)) *
        Complex.cosh χ₁ * Complex.cos χ₂ := by
    dsimp [charCoeffB3]
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hg₂]
  simp only [boundaryMatrixDelta, Matrix.of_apply, charCoeffB1, charCoeffB2,
    transcendentalCharExpr]
  conv_rhs => rw [mul_add, mul_add, hb3]
  linear_combination
    g₁ * g₂ * (χ₁ * (χ₁ - (ν : ℂ) * g₁)) * hh -
    g₁ * g₂ * (χ₂ * (χ₂ - (ν : ℂ) * g₂)) * ht

/-- Equivalence $\det \Delta = 0 \iff B_1 + B_2 \sinh\chi_1 \sin\chi_2 +
B_3 \cosh\chi_1 \cos\chi_2 = 0$ for $g_2 \neq 0$ (Appendix C, Eq. (68)). -/
theorem det_boundaryMatrixDelta_eq_zero_iff (ν : ℝ) (g₁ : ℂ) {g₂ : ℂ} (hg₂ : g₂ ≠ 0)
    (χ₁ χ₂ : ℂ) :
    (boundaryMatrixDelta ν g₁ g₂ χ₁ χ₂).det = 0 ↔
      transcendentalCharExpr ν g₁ g₂ χ₁ χ₂ = 0 := by
  rw [det_boundaryMatrixDelta_eq ν g₁ hg₂ χ₁ χ₂, mul_eq_zero]
  exact or_iff_right hg₂

/-! ### Section 5: Closed-Form Eigenmodes and Section VII Perturbed Initial Data -/

/-- Auxiliary ratio $G = \frac{\chi_1 g_1 \cosh\chi_1 + \chi_2 g_2 \cos\chi_2}
{\chi_1 \sinh\chi_1 + \chi_2 \sin\chi_2}$ (Appendix C, Eq. (71)). -/
@[expose] noncomputable def eigenmodeFactorG (g₁ g₂ χ₁ χ₂ : ℂ) : ℂ :=
  (χ₁ * g₁ * Complex.cosh χ₁ + χ₂ * g₂ * Complex.cos χ₂) /
    (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂)

/-- Closed-form transverse deflection eigenfunction $Y(u)$ (Appendix C, Eq. (70)). -/
@[expose] noncomputable def closedFormEigenmodeY (normC g₁ g₂ χ₁ χ₂ u : ℂ) : ℂ :=
  let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
  normC * (Complex.cosh (χ₁ * u) - Complex.cos (χ₂ * u) -
    G * ((1 / g₁) * Complex.sinh (χ₁ * u) - (1 / g₂) * Complex.sin (χ₂ * u)))

/-- Closed-form director angle eigenfunction $\Theta(u)$ (Appendix C, Eq. (70)). -/
@[expose] noncomputable def closedFormEigenmodeTheta (normC g₁ g₂ χ₁ χ₂ u : ℂ) : ℂ :=
  let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
  normC * (g₁ * Complex.sinh (χ₁ * u) + g₂ * Complex.sin (χ₂ * u) -
    G * (Complex.cosh (χ₁ * u) - Complex.cos (χ₂ * u)))

/-- Closed-form transverse eigenmode $\Xi(u) = (0, Y(u), \Theta(u))$ (Appendix C, Eq. (70)). -/
@[expose] noncomputable def closedFormEigenmode (normC g₁ g₂ χ₁ χ₂ u : ℂ) : Fin 3 → ℂ :=
  ![0, closedFormEigenmodeY normC g₁ g₂ χ₁ χ₂ u, closedFormEigenmodeTheta normC g₁ g₂ χ₁ χ₂ u]

/-- Expansion of the closed-form eigenmode as a linear combination of the four basis modes
$\Phi_1, \Phi_2, \Phi_3, \Phi_4$ with weights
$(C_1, C_2, C_3, C_4) = (\mathcal{N}, -\mathcal{N} G / g_1, -\mathcal{N}, -\mathcal{N} G / g_2)$. -/
theorem closedFormEigenmode_eq_linComb (normC : ℂ) {g₁ g₂ : ℂ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (χ₁ χ₂ u : ℂ) :
    let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
    closedFormEigenmode normC g₁ g₂ χ₁ χ₂ u =
      normC • transverseBasisMode1 g₁ χ₁ u +
      (-(normC * G / g₁)) • transverseBasisMode2 g₁ χ₁ u +
      (-normC) • transverseBasisMode3 g₂ χ₂ u +
      (-(normC * G / g₂)) • transverseBasisMode4 g₂ χ₂ u := by
  intro G
  ext i; fin_cases i <;>
    simp [closedFormEigenmode, closedFormEigenmodeY, closedFormEigenmodeTheta,
      transverseBasisMode1, transverseBasisMode2, transverseBasisMode3, transverseBasisMode4, G]
  · ring
  · field_simp [hg₁, hg₂]; ring

private lemma deriv_closedFormEigenmodeY {normC g₁ g₂ χ₁ χ₂ : ℂ} (u : ℂ) :
    let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
    HasDerivAt (closedFormEigenmodeY normC g₁ g₂ χ₁ χ₂)
      (normC * (χ₁ * Complex.sinh (χ₁ * u) + χ₂ * Complex.sin (χ₂ * u) -
        G * ((χ₁ / g₁) * Complex.cosh (χ₁ * u) - (χ₂ / g₂) * Complex.cos (χ₂ * u)))) u := by
  intro G
  have h1 : HasDerivAt (fun z ↦ χ₁ * z) χ₁ u := by
    simpa using (hasDerivAt_id u).const_mul χ₁
  have h2 : HasDerivAt (fun z ↦ χ₂ * z) χ₂ u := by
    simpa using (hasDerivAt_id u).const_mul χ₂
  have hcosh1 := (Complex.hasDerivAt_cosh (χ₁ * u)).comp u h1
  have hsinh1 := (Complex.hasDerivAt_sinh (χ₁ * u)).comp u h1
  have hcos2 := (Complex.hasDerivAt_cos (χ₂ * u)).comp u h2
  have hsin2 := (Complex.hasDerivAt_sin (χ₂ * u)).comp u h2
  have hcomb := ((hcosh1.sub hcos2).sub
    ((hsinh1.const_mul (1 / g₁)).sub (hsin2.const_mul (1 / g₂)) |>.const_mul G)).const_mul normC
  refine hcomb.congr_deriv ?_
  dsimp [G]; ring

private lemma deriv_closedFormEigenmodeTheta {normC g₁ g₂ χ₁ χ₂ : ℂ} (u : ℂ) :
    let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
    HasDerivAt (closedFormEigenmodeTheta normC g₁ g₂ χ₁ χ₂)
      (normC * (g₁ * χ₁ * Complex.cosh (χ₁ * u) + g₂ * χ₂ * Complex.cos (χ₂ * u) -
        G * (χ₁ * Complex.sinh (χ₁ * u) + χ₂ * Complex.sin (χ₂ * u)))) u := by
  intro G
  have h1 : HasDerivAt (fun z ↦ χ₁ * z) χ₁ u := by
    simpa using (hasDerivAt_id u).const_mul χ₁
  have h2 : HasDerivAt (fun z ↦ χ₂ * z) χ₂ u := by
    simpa using (hasDerivAt_id u).const_mul χ₂
  have hcosh1 := (Complex.hasDerivAt_cosh (χ₁ * u)).comp u h1
  have hsinh1 := (Complex.hasDerivAt_sinh (χ₁ * u)).comp u h1
  have hcos2 := (Complex.hasDerivAt_cos (χ₂ * u)).comp u h2
  have hsin2 := (Complex.hasDerivAt_sin (χ₂ * u)).comp u h2
  have hcomb := (((hsinh1.const_mul g₁).add (hsin2.const_mul g₂)).sub
    ((hcosh1.sub hcos2).const_mul G)).const_mul normC
  refine hcomb.congr_deriv ?_
  dsimp [G]; ring

/-- Whenever $\pm\chi_1, \pm i\chi_2$ solve the spatial quartic Eq. (64) and $\omega$ satisfies
the transcendental characteristic equation Eq. (68), the closed-form eigenmode
$\Xi(u) = (0, Y(u), \Theta(u))$ in Eqs. (70)--(71) satisfies all four clamped-free boundary
conditions $Y(0) = \Theta(0) = 0$ and $Y'(1) - \nu\Theta(1) = \Theta'(1) = 0$ as well as the
non-dimensional transverse eigenvalue ODE system on $[0, 1]$ (Appendix C). -/
theorem closedFormEigenmode_solves_ode_and_bc {k₂Tilde γ₃Tilde FTilde ν : ℝ}
    {ω χ₁ χ₂ : ℂ} (normC : ℂ)
    (hγ₃ : γ₃Tilde ≠ 0) (hμ : transverseCouplingMu k₂Tilde FTilde ν ≠ 0)
    (hχ₁ : χ₁ ≠ 0) (hχ₂ : χ₂ ≠ 0)
    (hq1 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω χ₁ = 0)
    (hq2 : spatialQuarticPoly k₂Tilde γ₃Tilde FTilde ν ω (Complex.I * χ₂) = 0)
    (hchar : transcendentalCharExpr ν
      (transverseGainG1 k₂Tilde FTilde ν ω χ₁)
      (transverseGainG2 k₂Tilde FTilde ν ω χ₂) χ₁ χ₂ = 0)
    (hg₁ : transverseGainG1 k₂Tilde FTilde ν ω χ₁ ≠ 0)
    (hg₂ : transverseGainG2 k₂Tilde FTilde ν ω χ₂ ≠ 0)
    (hden : χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂ ≠ 0) :
    let g₁ : ℂ := transverseGainG1 k₂Tilde FTilde ν ω χ₁
    let g₂ : ℂ := transverseGainG2 k₂Tilde FTilde ν ω χ₂
    let G : ℂ := eigenmodeFactorG g₁ g₂ χ₁ χ₂
    let Y : ℝ → ℂ := fun s ↦ closedFormEigenmodeY normC g₁ g₂ χ₁ χ₂ (s : ℂ)
    let dY : ℝ → ℂ := fun s ↦
      normC * (χ₁ * Complex.sinh (χ₁ * (s : ℂ)) + χ₂ * Complex.sin (χ₂ * (s : ℂ)) -
        G * ((χ₁ / g₁) * Complex.cosh (χ₁ * (s : ℂ)) - (χ₂ / g₂) * Complex.cos (χ₂ * (s : ℂ))))
    let d2Y : ℝ → ℂ := fun s ↦
      normC * (χ₁ ^ 2 * Complex.cosh (χ₁ * (s : ℂ)) + χ₂ ^ 2 * Complex.cos (χ₂ * (s : ℂ)) -
        G * ((χ₁ ^ 2 / g₁) * Complex.sinh (χ₁ * (s : ℂ)) +
          (χ₂ ^ 2 / g₂) * Complex.sin (χ₂ * (s : ℂ))))
    let Θ : ℝ → ℂ := fun s ↦ closedFormEigenmodeTheta normC g₁ g₂ χ₁ χ₂ (s : ℂ)
    let dΘ : ℝ → ℂ := fun s ↦
      normC * (g₁ * χ₁ * Complex.cosh (χ₁ * (s : ℂ)) + g₂ * χ₂ * Complex.cos (χ₂ * (s : ℂ)) -
        G * (χ₁ * Complex.sinh (χ₁ * (s : ℂ)) + χ₂ * Complex.sin (χ₂ * (s : ℂ))))
    let d2Θ : ℝ → ℂ := fun s ↦
      normC * (g₁ * χ₁ ^ 2 * Complex.sinh (χ₁ * (s : ℂ)) -
        g₂ * χ₂ ^ 2 * Complex.sin (χ₂ * (s : ℂ)) -
        G * (χ₁ ^ 2 * Complex.cosh (χ₁ * (s : ℂ)) + χ₂ ^ 2 * Complex.cos (χ₂ * (s : ℂ))))
    (∀ s, HasDerivAt Y (dY s) s) ∧ (∀ s, HasDerivAt dY (d2Y s) s) ∧
      (∀ s, HasDerivAt Θ (dΘ s) s) ∧ (∀ s, HasDerivAt dΘ (d2Θ s) s) ∧
      IsDimlessTransverseEigenmode k₂Tilde γ₃Tilde FTilde ν ω Y dY d2Y Θ dΘ d2Θ := by
  intro g₁ g₂ G Y dY d2Y Θ dΘ d2Θ
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ χ₁ * (t : ℂ)) χ₁ s := fun s ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul χ₁
  have h2 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ χ₂ * (t : ℂ)) χ₂ s := fun s ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul χ₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact (deriv_closedFormEigenmodeY (s : ℂ)).comp_ofReal
  · intro s
    have hsinh1 := (Complex.hasDerivAt_sinh (χ₁ * (s : ℂ))).comp s (h1 s)
    have hcosh1 := (Complex.hasDerivAt_cosh (χ₁ * (s : ℂ))).comp s (h1 s)
    have hsin2 := (Complex.hasDerivAt_sin (χ₂ * (s : ℂ))).comp s (h2 s)
    have hcos2 := (Complex.hasDerivAt_cos (χ₂ * (s : ℂ))).comp s (h2 s)
    have hcomb := (((hsinh1.const_mul χ₁).add (hsin2.const_mul χ₂)).sub
      (((hcosh1.const_mul (χ₁ / g₁)).sub (hcos2.const_mul (χ₂ / g₂))).const_mul G)).const_mul
        normC
    refine hcomb.congr_deriv ?_; dsimp [d2Y]; ring
  · intro s
    exact (deriv_closedFormEigenmodeTheta (s : ℂ)).comp_ofReal
  · intro s
    have hsinh1 := (Complex.hasDerivAt_sinh (χ₁ * (s : ℂ))).comp s (h1 s)
    have hcosh1 := (Complex.hasDerivAt_cosh (χ₁ * (s : ℂ))).comp s (h1 s)
    have hsin2 := (Complex.hasDerivAt_sin (χ₂ * (s : ℂ))).comp s (h2 s)
    have hcos2 := (Complex.hasDerivAt_cos (χ₂ * (s : ℂ))).comp s (h2 s)
    have hcomb := (((hcosh1.const_mul (g₁ * χ₁)).add (hcos2.const_mul (g₂ * χ₂))).sub
      (((hsinh1.const_mul χ₁).add (hsin2.const_mul χ₂)).const_mul G)).const_mul normC
    refine hcomb.congr_deriv ?_; dsimp [d2Θ]; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Y, closedFormEigenmodeY]
    · simp [Θ, closedFormEigenmodeTheta]
    · dsimp [dY, Θ, closedFormEigenmodeTheta]
      simp only [mul_one]
      have hG : G * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) =
          χ₁ * g₁ * Complex.cosh χ₁ + χ₂ * g₂ * Complex.cos χ₂ := by
        dsimp [G, eigenmodeFactorG]; exact div_mul_cancel₀ _ hden
      have hb3 : g₂ * (charCoeffB3 ν g₁ g₂ χ₁ χ₂ * Complex.cosh χ₁ * Complex.cos χ₂) =
          (χ₂ * g₂ ^ 2 * (χ₁ - (ν : ℂ) * g₁) - χ₁ * g₁ ^ 2 * (χ₂ - (ν : ℂ) * g₂)) *
            Complex.cosh χ₁ * Complex.cos χ₂ := by
        dsimp [charCoeffB3]
        rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hg₂]
      have hchar' : g₂ * transcendentalCharExpr ν g₁ g₂ χ₁ χ₂ = 0 := by rw [hchar, mul_zero]
      dsimp [transcendentalCharExpr] at hchar'
      rw [mul_add, mul_add, hb3] at hchar'
      dsimp [charCoeffB1, charCoeffB2] at hchar'
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg₁ hg₂) hden) ?_
      rw [mul_zero]
      have hinv1 : g₁ * g₁⁻¹ = 1 := mul_inv_cancel₀ hg₁
      have hinv2 : g₂ * g₂⁻¹ = 1 := mul_inv_cancel₀ hg₂
      have hh := Complex.cosh_sq_sub_sinh_sq χ₁
      have ht := Complex.cos_sq_add_sin_sq χ₂
      have hsub : (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) *
          (g₁ * g₂ * (G * ((χ₁ / g₁) * Complex.cosh χ₁ - (χ₂ / g₂) * Complex.cos χ₂))) =
          (G * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂)) *
            (g₂ * χ₁ * Complex.cosh χ₁ - g₁ * χ₂ * Complex.cos χ₂) := by
        field_simp [hg₁, hg₂]
        linear_combination (g₂ * G * χ₁ * Complex.cosh χ₁) * hinv1 -
          (g₁ * G * χ₂ * Complex.cos χ₂) * hinv2
      calc g₁ * g₂ * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) *
            (normC * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂ -
              G * ((χ₁ / g₁) * Complex.cosh χ₁ - (χ₂ / g₂) * Complex.cos χ₂)) -
            (ν : ℂ) * (normC * (g₁ * Complex.sinh χ₁ + g₂ * Complex.sin χ₂ -
              G * (Complex.cosh χ₁ - Complex.cos χ₂))))
          = normC * ((χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) *
              (g₁ * g₂ * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂ -
                (ν : ℂ) * (g₁ * Complex.sinh χ₁ + g₂ * Complex.sin χ₂))) -
              (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) *
                (g₁ * g₂ * (G * ((χ₁ / g₁) * Complex.cosh χ₁ - (χ₂ / g₂) * Complex.cos χ₂))) +
              (ν : ℂ) * g₁ * g₂ * (G * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂)) *
                (Complex.cosh χ₁ - Complex.cos χ₂)) := by ring
        _ = 0 := by
          rw [hsub, hG]
          linear_combination -normC * hchar' +
            (normC * χ₁ * g₁ ^ 2 * g₂ * (ν : ℂ) - normC * χ₁ ^ 2 * g₁ * g₂) * hh -
            (normC * χ₂ * g₁ * g₂ ^ 2 * (ν : ℂ) - normC * χ₂ ^ 2 * g₁ * g₂) * ht
    · dsimp [dΘ]
      simp only [mul_one]
      have hG : G * (χ₁ * Complex.sinh χ₁ + χ₂ * Complex.sin χ₂) =
          χ₁ * g₁ * Complex.cosh χ₁ + χ₂ * g₂ * Complex.cos χ₂ := by
        dsimp [G, eigenmodeFactorG]; exact div_mul_cancel₀ _ hden
      linear_combination -normC * hG
    · intro s _
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ :=
        transverseBasisModes_solve_ode hγ₃ hμ hχ₁ hχ₂ hq1 hq2 (s : ℂ)
      dsimp [Y, dY, d2Y, Θ, dΘ, d2Θ, closedFormEigenmodeY, closedFormEigenmodeTheta,
        g₁, g₂, transverseCouplingMu] at *
      set g₁' : ℂ := transverseGainG1 k₂Tilde FTilde ν ω χ₁
      set g₂' : ℂ := transverseGainG2 k₂Tilde FTilde ν ω χ₂
      have hinv1 : g₁' * g₁'⁻¹ = 1 := mul_inv_cancel₀ hg₁
      have hinv2 : g₂' * g₂'⁻¹ = 1 := mul_inv_cancel₀ hg₂
      refine ⟨?_, ?_⟩
      · have hg₁_c1 : (G / g₁') * (g₁' * χ₁ * Complex.cosh (χ₁ * (s : ℂ))) =
            G * (χ₁ * Complex.cosh (χ₁ * (s : ℂ))) := by field_simp [hg₁]
        have hg₁_c2 : (G / g₁') * (χ₁ ^ 2 * Complex.sinh (χ₁ * (s : ℂ))) =
            G * ((χ₁ ^ 2 / g₁') * Complex.sinh (χ₁ * (s : ℂ))) := by field_simp [hg₁]
        have hg₁_c3 : (G / g₁') * Complex.sinh (χ₁ * (s : ℂ)) =
            G * ((1 / g₁') * Complex.sinh (χ₁ * (s : ℂ))) := by field_simp [hg₁]
        have hg₂_c1 : (G / g₂') * (g₂' * χ₂ * Complex.cos (χ₂ * (s : ℂ))) =
            G * (χ₂ * Complex.cos (χ₂ * (s : ℂ))) := by field_simp [hg₂]
        have hg₂_c2 : (G / g₂') * (χ₂ ^ 2 * Complex.sin (χ₂ * (s : ℂ))) =
            G * ((χ₂ ^ 2 / g₂') * Complex.sin (χ₂ * (s : ℂ))) := by field_simp [hg₂]
        have hg₂_c3 : (G / g₂') * Complex.sin (χ₂ * (s : ℂ)) =
            G * ((1 / g₂') * Complex.sin (χ₂ * (s : ℂ))) := by field_simp [hg₂]
        linear_combination normC * h1a - (normC * (G / g₁')) * h2a - normC * h3a -
          (normC * (G / g₂')) * h4a +
          (normC * ((k₂Tilde * ν + FTilde : ℝ) : ℂ)) * (hg₁_c1 - hg₂_c1) -
          (normC * (k₂Tilde : ℂ)) * (hg₁_c2 + hg₂_c2) +
          (normC * ω) * (hg₁_c3 - hg₂_c3) -
          (normC * χ₁ * Complex.cosh (χ₁ * (s : ℂ)) * G *
            ((k₂Tilde * ν + FTilde : ℝ) : ℂ)) * hinv1 -
          (normC * χ₁ * G * Complex.sinh (χ₁ * (s : ℂ)) *
            ((k₂Tilde * ν + FTilde : ℝ) : ℂ)) * hinv1 +
          (normC * χ₂ * Complex.cos (χ₂ * (s : ℂ)) * G *
            ((k₂Tilde * ν + FTilde : ℝ) : ℂ)) * hinv2 -
          (normC * χ₂ * G * Complex.sin (χ₂ * (s : ℂ)) *
            ((k₂Tilde * ν + FTilde : ℝ) : ℂ)) * hinv2
      · have hg₁_c1 : (G / g₁') * (g₁' * χ₁ ^ 2 * Complex.cosh (χ₁ * (s : ℂ))) =
            G * (χ₁ ^ 2 * Complex.cosh (χ₁ * (s : ℂ))) := by field_simp [hg₁]
        have hg₁_c2 : (G / g₁') * (g₁' * Complex.cosh (χ₁ * (s : ℂ))) =
            G * Complex.cosh (χ₁ * (s : ℂ)) := by field_simp [hg₁]
        have hg₂_c1 : (G / g₂') * (g₂' * χ₂ ^ 2 * Complex.cos (χ₂ * (s : ℂ))) =
            G * (χ₂ ^ 2 * Complex.cos (χ₂ * (s : ℂ))) := by field_simp [hg₂]
        have hg₂_c2 : (G / g₂') * (g₂' * Complex.cos (χ₂ * (s : ℂ))) =
            G * Complex.cos (χ₂ * (s : ℂ)) := by field_simp [hg₂]
        linear_combination normC * h1b - (normC * (G / g₁')) * h2b - normC * h3b -
          (normC * (G / g₂')) * h4b -
          normC * (hg₁_c1 + hg₂_c1) +
          (normC * (((ν * (k₂Tilde * ν + FTilde) : ℝ) : ℂ) +
            (γ₃Tilde : ℂ) * ω)) * (hg₁_c2 - hg₂_c2) +
          (2 * normC * χ₁ ^ 2 * G * Complex.cosh (χ₁ * (s : ℂ))) * hinv1 +
          (2 * normC * χ₂ ^ 2 * G * Complex.cos (χ₂ * (s : ℂ))) * hinv2 -
          (2 * normC * G * Complex.cosh (χ₁ * (s : ℂ)) *
            ((ν * (k₂Tilde * ν + FTilde) : ℝ) : ℂ)) * hinv1 -
          (2 * normC * G * Complex.cosh (χ₁ * (s : ℂ)) * (γ₃Tilde : ℂ) * ω) * hinv1 +
          (2 * normC * G * Complex.cos (χ₂ * (s : ℂ)) *
            ((ν * (k₂Tilde * ν + FTilde) : ℝ) : ℂ)) * hinv2 +
          (2 * normC * G * Complex.cos (χ₂ * (s : ℂ)) * (γ₃Tilde : ℂ) * ω) * hinv2

/-- Tip normalization $Y(1) = 1$ achieved by setting $\mathcal{N} = 1 / Y_{\mathrm{unnorm}}(1)$
whenever $Y_{\mathrm{unnorm}}(1) \neq 0$ (Appendix C). -/
theorem closedFormEigenmode_tip_normalized {g₁ g₂ χ₁ χ₂ : ℂ}
    (hunnorm : closedFormEigenmodeY 1 g₁ g₂ χ₁ χ₂ 1 ≠ 0) :
    closedFormEigenmodeY (1 / closedFormEigenmodeY 1 g₁ g₂ χ₁ χ₂ 1) g₁ g₂ χ₁ χ₂ 1 = 1 := by
  dsimp [closedFormEigenmodeY] at hunnorm ⊢
  rw [one_mul] at hunnorm ⊢
  exact one_div_mul_cancel hunnorm

/-- Perturbed nonlinear initial configuration $\varphi_{\mathrm{init}}(u)$ constructed from the
first eigenmode $(0, Y_1, \Theta_1)$ with small amplitude $\epsilon \in \mathbb{R}$
(Section VII, Eq. (37)). -/
@[expose] noncomputable def perturbedInitFrame (ν ε : ℝ) (Y₁ Θ₁ : ℝ → ℂ) (u : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  se2Frame (fun s ↦ ν * s) (fun s ↦ ε * (Y₁ s).re) (fun s ↦ ε * (Θ₁ s).re) u

/-- Exact body-frame deformation $E_{\mathrm{init}}(u) = \varphi_{\mathrm{init}}(u)^{-1}
\partial_u \varphi_{\mathrm{init}}(u)$ associated with Eq. (37). -/
@[expose] noncomputable def perturbedInitDeformation (ν ε : ℝ) (dY₁ Θ₁ dΘ₁ : ℝ → ℂ) (u : ℝ) :
    Fin 3 → ℝ :=
  let θu : ℝ := ε * (Θ₁ u).re
  ![ν * Real.cos θu + ε * (dY₁ u).re * Real.sin θu,
    -ν * Real.sin θu + ε * (dY₁ u).re * Real.cos θu,
    ε * (dΘ₁ u).re]

/-- When $Y_1(0) = \Theta_1(0) = 0$, the perturbed initial frame satisfies the clamped boundary
condition $\varphi_{\mathrm{init}}(0) = I_3$ identically for all $\epsilon \in \mathbb{R}$
(Section VII, Eq. (37)). -/
theorem perturbedInitFrame_clamped_zero (ν ε : ℝ) {Y₁ Θ₁ : ℝ → ℂ}
    (hY0 : Y₁ 0 = 0) (hΘ0 : Θ₁ 0 = 0) :
    perturbedInitFrame ν ε Y₁ Θ₁ 0 = 1 := by
  have h : (⟨ν * 0, ε * (Y₁ 0).re, ε * (Θ₁ 0).re⟩ : SE2Elem) = 1 := by
    ext <;> simp [hY0, hΘ0]
  rw [perturbedInitFrame, se2Frame_apply, h, SE2Elem.toMatrix_one]

private lemma hasDerivAt_re_of_hasDerivAt {f : ℝ → ℂ} {df : ℂ} {u : ℝ}
    (hf : HasDerivAt f df u) : HasDerivAt (fun s ↦ (f s).re) df.re u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_) hf
  have h : (f s).re - (f u).re - (s - u) • df.re = (f s - f u - (s - u) • df).re := by
    rw [Complex.real_smul]; simp
  rw [Real.norm_eq_abs, h]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr (abs_nonneg _))

private lemma abs_sin_le_abs_real (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
    (convex_segment 0 x) (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simpa [Real.norm_eq_abs] using hmvt

private lemma hasDerivAt_one_sub_cos (t : ℝ) :
    HasDerivAt (fun s ↦ (1 : ℝ) - Real.cos s) (Real.sin t) t := by
  have h : HasDerivAt (fun s ↦ (1 : ℝ) - Real.cos s) (0 - -Real.sin t) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
  exact h.congr_deriv (by ring)

private lemma abs_one_sub_cos_le_abs (x : ℝ) : |1 - Real.cos x| ≤ |x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_one_sub_cos t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one t)
    (convex_segment 0 x) (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_mem_segment_zero_le {x θ : ℝ} (hx : x ∈ segment ℝ 0 θ) : |x| ≤ |θ| := by
  rw [segment_eq_image'] at hx
  rcases hx with ⟨t, ht, rfl⟩
  change |0 + t • (θ - 0)| ≤ |θ|
  rw [zero_add, sub_zero, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg θ) ht.2

/-- The perturbed initial configuration $\varphi_{\mathrm{init}}(u)$ satisfies
$\partial_u \varphi_{\mathrm{init}} = \varphi_{\mathrm{init}} \widehat{E_{\mathrm{init}}}$, and at
the tip $u = 1$ (under eigenmode BCs $Y_1'(1) - \nu\Theta_1(1) = 0$, $\Theta_1'(1) = 0$) the
deformation $E_{\mathrm{init}}(1)$ agrees with the compressed equilibrium $E^{(0)} = (\nu, 0, 0)$
to first order in $\epsilon$, with $O(\epsilon^2)$ residual (Section VII, Eq. (37)). -/
theorem perturbedInitDeformation_first_order (ν ε : ℝ) {Y₁ dY₁ Θ₁ dΘ₁ : ℝ → ℂ}
    (hY : ∀ u, HasDerivAt Y₁ (dY₁ u) u) (hΘ : ∀ u, HasDerivAt Θ₁ (dΘ₁ u) u)
    (hbc1 : dY₁ 1 - (ν : ℂ) * Θ₁ 1 = 0) (hbc2 : dΘ₁ 1 = 0) :
    (∀ u i j,
      HasDerivAt (fun s ↦ perturbedInitFrame ν ε Y₁ Θ₁ s i j)
        ((perturbedInitFrame ν ε Y₁ Θ₁ u *
          hat (perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ u)) i j) u) ∧
      perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ 1 2 = 0 ∧
      |perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ 1 0 - ν| ≤
        (|ν| * |(Θ₁ 1).re| ^ 2 + |(dY₁ 1).re| * |(Θ₁ 1).re|) * ε ^ 2 ∧
      |perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ 1 1| ≤
        (|ν| * |(Θ₁ 1).re| ^ 2 + |(dY₁ 1).re| * |(Θ₁ 1).re|) * ε ^ 2 := by
  have hdY_re : ∀ u, HasDerivAt (fun s ↦ ε * (Y₁ s).re) (ε * (dY₁ u).re) u := fun u ↦
    (hasDerivAt_re_of_hasDerivAt (hY u)).const_mul ε
  have hdΘ_re : ∀ u, HasDerivAt (fun s ↦ ε * (Θ₁ s).re) (ε * (dΘ₁ u).re) u := fun u ↦
    (hasDerivAt_re_of_hasDerivAt (hΘ u)).const_mul ε
  have hre1 : (dY₁ 1).re = ν * (Θ₁ 1).re := by
    have h := congr_arg Complex.re hbc1
    simp at h
    linarith
  set θ₁ : ℝ := ε * (Θ₁ 1).re
  have hsin_le : |Real.sin θ₁| ≤ |θ₁| := abs_sin_le_abs_real θ₁
  have hcos_le : |1 - Real.cos θ₁| ≤ θ₁ ^ 2 := by
    have hbound : ∀ t ∈ segment ℝ 0 θ₁, ‖Real.sin t‖ ≤ |θ₁| := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact le_trans (abs_sin_le_abs_real t) (abs_mem_segment_zero_le ht)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_one_sub_cos t).hasDerivWithinAt) hbound (convex_segment 0 θ₁)
      (left_mem_segment ℝ 0 θ₁) (right_mem_segment ℝ 0 θ₁)
    simpa [Real.norm_eq_abs, sq] using hmvt
  have hθ_sq : θ₁ ^ 2 = |(Θ₁ 1).re| ^ 2 * ε ^ 2 := by
    dsimp [θ₁]; rw [sq_abs]; ring
  have hε_θ : |ε| * |θ₁| = |(Θ₁ 1).re| * ε ^ 2 := by
    dsimp [θ₁]
    calc |ε| * |ε * (Θ₁ 1).re| = |ε| * (|ε| * |(Θ₁ 1).re|) := by rw [abs_mul]
      _ = |(Θ₁ 1).re| * (|ε| ^ 2) := by ring
      _ = |(Θ₁ 1).re| * ε ^ 2 := by rw [sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u i j
    have hx : HasDerivAt (fun s ↦ ν * s)
        (perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ u 0 * Real.cos (ε * (Θ₁ u).re) -
          perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ u 1 * Real.sin (ε * (Θ₁ u).re)) u := by
      refine ((hasDerivAt_id u).const_mul ν).congr_deriv ?_
      dsimp [perturbedInitDeformation]
      have hcs := Real.cos_sq_add_sin_sq (ε * (Θ₁ u).re)
      linear_combination -ν * hcs
    have hy : HasDerivAt (fun s ↦ ε * (Y₁ s).re)
        (perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ u 0 * Real.sin (ε * (Θ₁ u).re) +
          perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ u 1 * Real.cos (ε * (Θ₁ u).re)) u := by
      refine (hdY_re u).congr_deriv ?_
      dsimp [perturbedInitDeformation]
      have hcs := Real.cos_sq_add_sin_sq (ε * (Θ₁ u).re)
      linear_combination -(ε * (dY₁ u).re) * hcs
    exact hasDerivAt_se2Frame hx hy (hdΘ_re u) i j
  · dsimp [perturbedInitDeformation]
    simp [hbc2]
  · have hid : perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ 1 0 - ν =
        -ν * (1 - Real.cos θ₁) + (dY₁ 1).re * (ε * Real.sin θ₁) := by
      dsimp [perturbedInitDeformation, θ₁]; ring
    rw [hid]
    calc |-ν * (1 - Real.cos θ₁) + (dY₁ 1).re * (ε * Real.sin θ₁)|
        ≤ |-ν * (1 - Real.cos θ₁)| + |(dY₁ 1).re * (ε * Real.sin θ₁)| := abs_add_le _ _
      _ = |ν| * |1 - Real.cos θ₁| + |(dY₁ 1).re| * (|ε| * |Real.sin θ₁|) := by
          rw [abs_mul, abs_neg, abs_mul, abs_mul]
      _ ≤ |ν| * θ₁ ^ 2 + |(dY₁ 1).re| * (|ε| * |θ₁|) := by
          gcongr
      _ = (|ν| * |(Θ₁ 1).re| ^ 2 + |(dY₁ 1).re| * |(Θ₁ 1).re|) * ε ^ 2 := by
          rw [hθ_sq, hε_θ]; ring
  · have hid : perturbedInitDeformation ν ε dY₁ Θ₁ dΘ₁ 1 1 =
        ν * (θ₁ - Real.sin θ₁) - (dY₁ 1).re * (ε * (1 - Real.cos θ₁)) := by
      dsimp [perturbedInitDeformation, θ₁]
      rw [hre1]; ring
    have hsub_sin : |θ₁ - Real.sin θ₁| ≤ θ₁ ^ 2 := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ t - Real.sin t) (1 - Real.cos x) x := fun x ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      have hbound : ∀ x ∈ segment ℝ 0 θ₁, ‖1 - Real.cos x‖ ≤ |θ₁| := fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact le_trans (abs_one_sub_cos_le_abs x) (abs_mem_segment_zero_le hx)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hderiv x).hasDerivWithinAt) hbound (convex_segment 0 θ₁)
        (left_mem_segment ℝ 0 θ₁) (right_mem_segment ℝ 0 θ₁)
      simpa [Real.norm_eq_abs, sq] using hmvt
    rw [hid]
    calc |ν * (θ₁ - Real.sin θ₁) - (dY₁ 1).re * (ε * (1 - Real.cos θ₁))|
        ≤ |ν * (θ₁ - Real.sin θ₁)| + |(dY₁ 1).re * (ε * (1 - Real.cos θ₁))| := abs_sub _ _
      _ = |ν| * |θ₁ - Real.sin θ₁| + |(dY₁ 1).re| * (|ε| * |1 - Real.cos θ₁|) := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |ν| * θ₁ ^ 2 + |(dY₁ 1).re| * (|ε| * |θ₁|) :=
          add_le_add (mul_le_mul_of_nonneg_left hsub_sin (abs_nonneg ν))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_one_sub_cos_le_abs θ₁) (abs_nonneg ε))
              (abs_nonneg _))
      _ = (|ν| * |(Θ₁ 1).re| ^ 2 + |(dY₁ 1).re| * |(Θ₁ 1).re|) * ε ^ 2 := by
          rw [hθ_sq, hε_θ]; ring

end Papers.arxiv_2510_18125
