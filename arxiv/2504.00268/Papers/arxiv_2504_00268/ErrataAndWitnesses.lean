module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00268.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Nonlinear Hopf Witness and Errata Counterexamples

Provides:
1. `witness_nonlinear_hopf_polynomial_system`: a joint intended-domain witness instantiating all
   hypotheses of `proposition_3rdLC`, `final_proposition`, `intro_theorem`, and
   `intro_theorem_limit_const` on a genuinely nonlinear cubic planar system (`n = 3`, `δ = 4 ≠ 1`)
   with a genuinely nonlinear concordant quadratic coordinate transformation (`m = 2`, `Θ₂ ≠ 0`,
   `Γ = diag(1, 2) ≠ I`, nonzero `G₂` and `G₃`).
2. Compiling ODE-level counterexamples on genuine planar polynomial systems for Errata 2–5 of
   `arXiv:2504.00268` (Erratum 1 is proved in
   `InverseExpansion.counterexample_corommin_exact_degree`):
   - `counterexample_erratum2_radius_delta_factor`: missing `1 / √δ_α` factor in `A₁(r)` and `r₀`,
   - `counterexample_erratum3_frequency_formula`: inverted `p₃ / q₃` ratio and missing `1 / √δ_α`
     factor in `ω₀`,
   - `counterexample_erratum4_quadratic_bautin_sign_flip`: second-order Bautin interaction from
     nonzero `G₂` flips the bifurcation sign and destroys the limit cycle on every fixed annulus,
   - `counterexample_erratum5_intro_time_scale`: missing `√δ_α` time scale in the Introduction
     Theorem's `z̄(t) = √|τ_α| r₀ sin(ω₀ t)` causes an $\Omega(\sqrt{|\tau_\alpha|})$ error.

All proofs use standard Lean axioms only.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Introduction Theorem (`Template.tex:200-222`),
  - Proposition `\ref{3rdLC}` (`Template.tex:633-666`),
  - Final Proposition (`Template.tex:689-693`).
-/

public section

open scoped Topology Real
open Filter Real Set Matrix

namespace Papers.arxiv_2504_00268

/-! ### 1. Companion-System and Witness Definitions -/

/-- Companion linear matrix $\begin{pmatrix} 0 & 1 \\ -\delta & \tau \end{pmatrix}$ with trace
$\tau$ and determinant $\delta$. -/
def compJ (δ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-δ, τ]]

/-- Polynomial nonlinearity coefficients concentrated in the second row at degrees 2 and 3. -/
def secondRowPoly (g₂ : Fin 3 → ℝ) (g₃ : Fin 4 → ℝ) :
    (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ
  | 2 => Matrix.of ![0, g₂]
  | 3 => Matrix.of ![0, g₃]
  | _ => 0

/-- Linear part $J(\tau) = \begin{pmatrix} 0 & 2 \\ -2 & \tau \end{pmatrix}$ of the nonlinear
Hopf witness ($\mathrm{tr}\,J = \tau$, $\det J = 4$). -/
def witnessJ (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 2], ![-2, τ]]

/-- Linear part $\Gamma = \mathrm{diag}(1, 2)$ of the degree-2 concordant coordinate change in
the nonlinear Hopf witness ($\Gamma \neq I$, $\det \Gamma = 2$). -/
def witnessΓ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 2]]

/-- Cubic Rayleigh nonlinearity $\Psi(U, V) = (0, -V^3)^T$ of the nonlinear Hopf witness. -/
def witnessφ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ
  | 3 => Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, -1]]
  | _ => 0

/-- Quadratic nonlinear part $\Theta_2 \Lambda_2(U, V) = (U^2, 4 U V)^T$ of the degree-2
concordant coordinate change $\mathcal{H}(U, V) = (U + U^2, 2 V + 4 U V)^T$. -/
def witnessΘ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ
  | 2 => Matrix.of ![![1, 0, 0], ![0, 4, 0]]
  | _ => 0

private lemma compJ_trace (δ τ : ℝ) : (compJ δ τ).trace = τ := by
  simp [compJ, Matrix.trace, Matrix.diag]

private lemma compJ_det (δ τ : ℝ) : (compJ δ τ).det = δ := by
  simp [compJ, Matrix.det_fin_two]

private lemma isConcordant_compJ_one (δ τ : ℝ) :
    IsConcordant (compJ δ τ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isConcordant_iff]
  ext j; fin_cases j <;>
    simp [compJ, Matrix.one_apply, mulVec, dotProduct]

private lemma satisfiesSecondOrderCond_compJ_id (δ τ : ℝ) (g₂ : Fin 3 → ℝ) (g₃ : Fin 4 → ℝ) :
    SatisfiesSecondOrderCond (polyVectorField (compJ δ τ) 3 (secondRowPoly g₂ g₃))
      (polyCoordMap (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 0)) := by
  rw [satisfiesSecondOrderCond_iff]
  intro X
  have hH0 : (fun p : Fin 2 → ℝ ↦
      polyCoordMap (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 0) p 0) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
    ext Z; simp [polyCoordMap_apply]
  rw [hH0, ContinuousLinearMap.fderiv]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  simp [polyCoordMap_apply, polyVectorField_apply, polyNonlinearity_apply, hIcc, compJ,
    secondRowPoly, Matrix.vecHead, Matrix.vecTail]

private lemma linMonomialMat_two_diag (a b : ℝ) :
    linMonomialMat 2 (Matrix.of ![![a, 0], ![0, b]]) = Matrix.diagonal ![a ^ 2, a * b, b ^ 2] := by
  have hev : ∀ u v : ℝ, ∀ r : Fin 3,
      ((linMonomialMat 2 (Matrix.of ![![a, 0], ![0, b]])).mulVec (monomialVec 2 u v)) r =
        monomialVec 2 (a * u) (b * v) r := fun u v r ↦ by
    have h := congrFun
      (linMonomialMat_mulVec_monomialVec 2 (Matrix.of ![![a, 0], ![0, b]]) ![u, v]) r
    simpa [mulVec, dotProduct] using h
  ext r c
  have h10 := hev 1 0 r
  have h01 := hev 0 1 r
  have h11 := hev 1 1 r
  simp only [mulVec, dotProduct, monomialVec_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    at h10 h01 h11
  fin_cases r <;> fin_cases c <;> simp at h10 h01 h11 ⊢ <;> linarith

private lemma linMonomialMat_three_diag (a b : ℝ) :
    linMonomialMat 3 (Matrix.of ![![a, 0], ![0, b]]) =
      Matrix.diagonal ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3] := by
  have hev : ∀ u v : ℝ, ∀ r : Fin 4,
      ((linMonomialMat 3 (Matrix.of ![![a, 0], ![0, b]])).mulVec (monomialVec 3 u v)) r =
        monomialVec 3 (a * u) (b * v) r := fun u v r ↦ by
    have h := congrFun
      (linMonomialMat_mulVec_monomialVec 3 (Matrix.of ![![a, 0], ![0, b]]) ![u, v]) r
    simpa [mulVec, dotProduct] using h
  ext r c
  have h10 := hev 1 0 r
  have h01 := hev 0 1 r
  have h11 := hev 1 1 r
  have h1m := hev 1 (-1) r
  simp only [mulVec, dotProduct, monomialVec_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    at h10 h01 h11 h1m
  fin_cases r <;> fin_cases c <;>
    (simp at h10 h01 h11 h1m ⊢; ring_nf at h1m; linarith)

private lemma one_eq_diag_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma linMonomialMat_two_one :
    linMonomialMat 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [one_eq_diag_one, linMonomialMat_two_diag]
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma linMonomialMat_three_one :
    linMonomialMat 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [one_eq_diag_one, linMonomialMat_three_diag]
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma reducedQuadCoeff_compJ_id (δ τ : ℝ) (g₂ : Fin 3 → ℝ) (g₃ : Fin 4 → ℝ) :
    reducedQuadCoeff (compJ δ τ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 1
      (secondRowPoly g₂ g₃) (fun _ ↦ 0) = g₂ := by
  ext r
  simp [reducedQuadCoeff_apply, invCoeff2_def, linMonomialMat_two_one,
    secondRowPoly, Matrix.mulVec, dotProduct]

private lemma reducedCubicCoeff_compJ_id (δ τ : ℝ) (g₂ : Fin 3 → ℝ) (g₃ : Fin 4 → ℝ) :
    reducedCubicCoeff (compJ δ τ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 1
      (secondRowPoly g₂ g₃) (fun _ ↦ 0) = g₃ := by
  ext r
  simp [reducedCubicCoeff_apply, invCoeff2_def, invCoeff3_def, derivOpS_def,
    quadCrossOpT_def, quadCrossMat_def, linMonomialMat_three_one, secondRowPoly,
    Matrix.mulVec, dotProduct]

private lemma reducedNonlinearity_compJ_id (δ τ : ℝ) (g₂ : Fin 3 → ℝ) (g₃ : Fin 4 → ℝ)
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Y : Fin 2 → ℝ) (hY : Hinv Y = Y) :
    reducedNonlinearity (compJ δ τ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 1
      (secondRowPoly g₂ g₃) (fun _ ↦ 0) Hinv Y =
      g₂ ⬝ᵥ monomialVec 2 (Y 0) (Y 1) + g₃ ⬝ᵥ monomialVec 3 (Y 0) (Y 1) := by
  have hnl : polyNonlinearPart 1 (fun _ ↦ 0) = 0 := by
    ext Z i; simp [polyNonlinearPart_apply]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  simp [reducedNonlinearity_apply, hY, hnl, polyNonlinearity_apply, hIcc, secondRowPoly,
    mulVec, dotProduct]

/-! ### 2. Joint Intended-Domain Nonlinear Hopf Witness (`n = 3, m = 2, Θ₂ ≠ 0, Γ ≠ I`) -/

private lemma witnessΓ_inv : witnessΓ⁻¹ = Matrix.of ![![1, 0], ![0, (1 / 2 : ℝ)]] := by
  have hdet : witnessΓ.det = 2 := by simp [witnessΓ, Matrix.det_fin_two]
  rw [Matrix.inv_def, hdet]
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessΓ, Matrix.adjugate_fin_two]

private lemma witness_quad_coeff (τ : ℝ) :
    reducedQuadCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ = ![-4, 0, 2] := by
  have hP2 : linMonomialMat 2 witnessΓ⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 4] := by
    rw [witnessΓ_inv, linMonomialMat_two_diag]
    ext r c; fin_cases r <;> fin_cases c <;> simp; norm_num
  ext r
  rw [reducedQuadCoeff_apply]
  simp only [Nat.reduceLeDiff, ↓reduceIte, invCoeff2_def, derivOpS_def]
  rw [hP2, witnessΓ_inv]
  fin_cases r <;>
    simp [diffMatU_apply, diffMatV_apply, shiftUp_apply, shiftDown_apply,
      witnessJ, witnessΓ, witnessφ, witnessΘ,
      Matrix.mul_apply, mulVec, vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

private lemma witness_cubic_coeff (τ : ℝ) :
    reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ = ![8, 0, -8, -1 / 4] := by
  have hP2 : linMonomialMat 2 witnessΓ⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 4] := by
    rw [witnessΓ_inv, linMonomialMat_two_diag]
    ext r c; fin_cases r <;> fin_cases c <;> simp; norm_num
  have hP3 : linMonomialMat 3 witnessΓ⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 4, 1 / 8] := by
    rw [witnessΓ_inv, linMonomialMat_three_diag]
    ext r c; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  ext r
  rw [reducedCubicCoeff_apply]
  simp only [Nat.reduceLeDiff, ↓reduceIte, show ¬ (3 ≤ 2) by omega, invCoeff2_def, invCoeff3_def,
    derivOpS_def, quadCrossOpT_def, quadCrossMat_def]
  rw [hP2, hP3, witnessΓ_inv]
  fin_cases r <;>
    simp [diffMatU_apply, diffMatV_apply, shiftUp_apply, shiftDown_apply,
      witnessJ, witnessΓ, witnessφ, witnessΘ,
      Matrix.mul_apply, mulVec, vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.sum_univ_four] <;>
    ring

/-- Joint intended-domain witness: the cubic planar Rayleigh system
$\dot U = 2 V$, $\dot V = -2 U + \tau V - V^3$ (`n = 3`, $\delta = 4 \neq 1$) together with the
genuinely nonlinear quadratic concordant coordinate change
$\mathcal{H}(U, V) = (U + U^2, 2V + 4UV)^T$ (`m = 2`, $\Theta_2 \neq 0$,
$\Gamma = \mathrm{diag}(1,2) \neq I$, $\det \Gamma = 2 \neq 0$) has nonzero quadratic and cubic
reduced coefficients $\mathcal{G}_2(\tau) = (-4, 0, 2)$ and
$\mathcal{G}_3(\tau) = (8, 0, -8, -1/4)$, effective Bautin coefficient
$p_{3,\mathrm{eff}}(\tau) = 3/4 > 0$ and $q_3(\tau) = -1$, satisfies all hypotheses of
`proposition_3rdLC`, `final_proposition`, `intro_theorem`, and `intro_theorem_limit_const`
jointly as $\tau \to 0^+$, and produces an isolated supercritical limit cycle with limit amplitude
$r_0 = \sqrt{4/3}$. -/
theorem witness_nonlinear_hopf_polynomial_system :
    witnessΓ ≠ 1 ∧ witnessΓ.det = 2 ∧ witnessΘ 2 ≠ 0 ∧
    (∀ τ : ℝ, IsConcordant (witnessJ τ) witnessΓ) ∧
    (∀ τ : ℝ, SatisfiesSecondOrderCond (polyVectorField (witnessJ τ) 3 witnessφ)
      (polyCoordMap witnessΓ 2 witnessΘ)) ∧
    ∃ C_X > 0, ∃ C_z0 > 0,
      ∀ᶠ τ : ℝ in 𝓝[>] 0,
        ∃ T_X > 0, ∃ X : ℝ → Fin 2 → ℝ,
          (∀ t, HasDerivAt X (polyVectorField (witnessJ τ) 3 witnessφ (X t)) t) ∧
          Function.Periodic X T_X ∧
          (∃ t₁ t₂, X t₁ ≠ X t₂) ∧
          (∀ t ∈ Icc 0 1,
            ‖X t - witnessΓ⁻¹.mulVec
              ![Real.sqrt |τ| * kbmSteadyRadius 4 (3 / 4) *
                  sin (2 * kbmPhaseFreq τ 4 (3 / 4) (-1) * t),
                Real.sqrt |τ| * 2 * kbmSteadyRadius 4 (3 / 4) *
                  kbmPhaseFreq τ 4 (3 / 4) (-1) *
                  cos (2 * kbmPhaseFreq τ 4 (3 / 4) (-1) * t)]‖ ≤
              C_X * |τ|) ∧
          ∃ Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ), ∃ T_z > 0, ∃ z z' : ℝ → ℝ,
            (∀ t, HasDerivAt z (z' t) t) ∧
            (∀ t, HasDerivAt z' (τ * z' t - 4 * z t +
              reducedNonlinearity (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ Hinv ![z t, z' t])
              t) ∧
            Function.Periodic z T_z ∧
            (∃ t₁ t₂, z t₁ ≠ z t₂) ∧
            (∀ t ∈ Icc 0 1,
              |z t - Real.sqrt |τ| * kbmSteadyRadius 4 (3 / 4) *
                sin (2 * kbmPhaseFreq τ 4 (3 / 4) (-1) * t)| ≤
                C_z0 * |τ|) := by
  have hΓ_ne1 : witnessΓ ≠ 1 := by
    intro h; have := congrFun (congrFun h 1) 1; norm_num [witnessΓ] at this
  have hΓ_det : witnessΓ.det = 2 := by simp [witnessΓ, Matrix.det_fin_two]
  have hΘ2_ne : witnessΘ 2 ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; norm_num [witnessΘ] at this
  have hconc : ∀ τ : ℝ, IsConcordant (witnessJ τ) witnessΓ := fun τ ↦ by
    rw [isConcordant_iff]
    ext j; fin_cases j <;> simp [witnessJ, witnessΓ, mulVec, dotProduct, Fin.sum_univ_two]
  have hcond : ∀ τ : ℝ, SatisfiesSecondOrderCond (polyVectorField (witnessJ τ) 3 witnessφ)
      (polyCoordMap witnessΓ 2 witnessΘ) := fun τ ↦ by
    rw [satisfiesSecondOrderCond_iff]
    intro X
    have hIcc22 : Finset.Icc 2 2 = {2} := by decide
    have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
    have hIco12 : Finset.Ico 1 2 = {1} := by decide
    have hproj : HasFDerivAt (fun p ↦ polyCoordMap witnessΓ 2 witnessΘ p 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (fderiv ℝ (polyCoordMap witnessΓ 2 witnessΘ) X)) X :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp X
        ((contDiff_polyCoordMap witnessΓ 2 witnessΘ).differentiable (by simp) X).hasFDerivAt
    rw [hproj.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      fderiv_polyCoordMap_apply, fderiv_polyNonlinearPart_apply, polyCoordMap_apply,
      polyNonlinearPart_apply, polyVectorField_apply, polyNonlinearity_apply, hIcc22, hIcc23,
      hIco12]
    simp [witnessJ, witnessΓ, witnessφ, witnessΘ, monomialVec_apply, diffMatU_apply,
      diffMatV_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have htr : ∀ τ : ℝ, (witnessJ τ).trace = τ := fun τ ↦ by
    simp [witnessJ, Matrix.trace, Matrix.diag]
  have hdetJ : ∀ τ : ℝ, (witnessJ τ).det = 4 := fun τ ↦ by
    simp [witnessJ, Matrix.det_fin_two]; norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp3_eq : ∀ τ : ℝ,
      p3EffIntegral (reducedQuadCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ)
        (reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ) (witnessJ τ).det =
        3 / 4 := fun τ ↦ by
    rw [hdetJ, witness_quad_coeff, witness_cubic_coeff, p3EffIntegral_apply,
      p3Integral_eq _ (by norm_num), hs4]
    norm_num
  have hq3_eq : ∀ τ : ℝ,
      q3Integral (reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ)
        (witnessJ τ).det = -1 := fun τ ↦ by
    rw [hdetJ, witness_cubic_coeff, q3Integral_eq _ (by norm_num)]
    norm_num
  have hτ_lim : Tendsto (fun τ : ℝ ↦ (witnessJ τ).trace) (𝓝[>] 0) (𝓝 0) := by
    simp only [htr]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hδ_lim : Tendsto (fun τ : ℝ ↦ (witnessJ τ).det) (𝓝[>] 0) (𝓝 4) := by
    simp only [hdetJ]; exact tendsto_const_nhds
  have hp3_lim : Tendsto (fun τ : ℝ ↦ p3EffIntegral
      (reducedQuadCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ)
      (reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ) (witnessJ τ).det)
      (𝓝[>] 0) (𝓝 (3 / 4)) := by
    simp only [hp3_eq]; exact tendsto_const_nhds
  have hq3_lim : Tendsto (fun τ : ℝ ↦ q3Integral
      (reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ) (witnessJ τ).det)
      (𝓝[>] 0) (𝓝 (-1)) := by
    simp only [hq3_eq]; exact tendsto_const_nhds
  have hr_lim : Tendsto (fun τ : ℝ ↦ Real.sqrt |(witnessJ τ).trace| / (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simp only [div_one]
    have h1 := (continuous_sqrt.comp continuous_abs).continuousAt.tendsto.comp hτ_lim
    simpa only [Function.comp_def, abs_zero, Real.sqrt_zero] using h1
  have hJM : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i j, |witnessJ τ i j| ≤ 3 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1))] with τ hτ i j
    fin_cases i <;> fin_cases j
    · simp [witnessJ]
    · simp [witnessJ]; norm_num
    · simp [witnessJ]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, witnessJ, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hφM : ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Icc 2 3, ∀ i j, |witnessφ k i j| ≤ 1 :=
    Eventually.of_forall fun _ k hk i j ↦ by
      have hk' : k = 2 ∨ k = 3 := by have := Finset.mem_Icc.mp hk; omega
      rcases hk' with rfl | rfl
      · simp [witnessφ]
      · fin_cases i <;> fin_cases j <;> simp [witnessφ]
  have hΓM : ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ i j, |witnessΓ i j| ≤ 2 :=
    Eventually.of_forall fun _ i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [witnessΓ]
  have hΘM : ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Icc 2 2, ∀ i j, |witnessΘ k i j| ≤ 4 :=
    Eventually.of_forall fun _ k hk i j ↦ by
      have hk' : k = 2 := by have := Finset.mem_Icc.mp hk; omega
      subst hk'; fin_cases i <;> fin_cases j <;> simp [witnessΘ]
  have hp3_rate : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      |p3EffIntegral (reducedQuadCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ)
        (reducedCubicCoeff (witnessJ τ) witnessΓ 3 2 witnessφ witnessΘ) (witnessJ τ).det -
        3 / 4| ≤ 1 * Real.sqrt |(witnessJ τ).trace| :=
    Eventually.of_forall fun _ ↦ by rw [hp3_eq]; simp
  obtain ⟨_, _, C_X, hCX, hfin⟩ :=
    final_proposition (ι := ℝ) (F := 𝓝[>] 0) (n := 3) (m := 2)
      (J := witnessJ) (Γ := fun _ ↦ witnessΓ) (φ := fun _ ↦ witnessφ) (Θ := fun _ ↦ witnessΘ)
      (r_star := fun _ ↦ 1) (δ₀ := 4) (p₃₀ := 3 / 4) (q₃₀ := -1)
      (c₀ := 2) (M_J := 3) (M_φ := 1) (M_Γ := 2) (M_Θ := 4) (T_max := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hτ_lim hδ_lim hp3_lim hq3_lim
      (Eventually.of_forall fun _ ↦ zero_lt_one) hr_lim
      (Eventually.of_forall hconc) (Eventually.of_forall hcond)
      (Eventually.of_forall fun _ ↦ by rw [hΓ_det]; norm_num) hJM hφM hΓM hΘM
  obtain ⟨C_z0, hCz0, hlim⟩ :=
    intro_theorem_limit_const (ι := ℝ) (F := 𝓝[>] 0) (n := 3) (m := 2)
      (J := witnessJ) (Γ := fun _ ↦ witnessΓ) (φ := fun _ ↦ witnessφ) (Θ := fun _ ↦ witnessΘ)
      (r_star := fun _ ↦ 1) (δ₀ := 4) (p₃₀ := 3 / 4) (q₃₀ := -1)
      (c₀ := 2) (M_J := 3) (M_φ := 1) (M_Γ := 2) (M_Θ := 4) (T_max := 1) (L_δ := 0) (L_p := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl zero_le_one hτ_lim hδ_lim hp3_lim hq3_lim
      (Eventually.of_forall fun τ ↦ by rw [hdetJ]; simp) hp3_rate
      (Eventually.of_forall fun _ ↦ zero_lt_one) hr_lim
      (Eventually.of_forall hconc) (Eventually.of_forall hcond)
      (Eventually.of_forall fun _ ↦ by rw [hΓ_det]; norm_num) hJM hφM hΓM hΘM
  refine ⟨hΓ_ne1, hΓ_det, hΘ2_ne, hconc, hcond, C_X, hCX, C_z0, hCz0, ?_⟩
  filter_upwards [hfin, hlim, self_mem_nhdsWithin] with τ hτ_fin hτ_lim (hτ_pos : 0 < τ)
  have hτ_ne : (witnessJ τ).trace ≠ 0 := by rw [htr]; exact hτ_pos.ne'
  have hsign : Real.sign (witnessJ τ).trace = Real.sign (3 / 4 : ℝ) := by
    rw [htr, Real.sign_of_pos hτ_pos, Real.sign_of_pos (by norm_num)]
  obtain ⟨T_X, hTX, X, hX_ode, hX_per, hX_nc, hX_ap, _⟩ := hτ_fin hτ_ne hsign
  obtain ⟨Hinv, T_z, hTz, z, z', hz_d, hz'_d, hz_per, hz_nc, hz_ap⟩ := hτ_lim hτ_ne hsign
  refine ⟨T_X, hTX, X, hX_ode, hX_per, hX_nc, ?_, Hinv, T_z, hTz, z, z', hz_d, ?_, hz_per, hz_nc,
    ?_⟩
  · intro t ht
    have h := hX_ap t ht
    rwa [hp3_eq, hq3_eq, htr, hdetJ, hs4] at h
  · intro t
    have h := hz'_d t
    rwa [htr, hdetJ] at h
  · intro t ht
    have h := hz_ap t ht
    rwa [hp3_eq, hq3_eq, htr, hdetJ, hs4] at h

/-! ### 3. Counterexample for Erratum 2 (Missing `1 / √δ_α` Factor in `r₀`) -/

private lemma periodic_radius_bounds {T r₀ δ_ap : ℝ} {ς ς' : ℝ → ℝ}
    (hT_pos : 0 < T) (hT_le : T ≤ 3 * π) (hr₀ : 0 < r₀) (hδ_nn : 0 ≤ δ_ap)
    (hς_per : Function.Periodic ς T) (hς'_per : Function.Periodic ς' T)
    (hsin : ∀ t ∈ Icc 0 (3 * π),
      |ς t - r₀ * sin t| ≤ δ_ap ∧ |ς' t - r₀ * cos t| ≤ δ_ap) :
    ∀ s : ℝ, r₀ - 2 * δ_ap ≤ Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∧
      Real.sqrt (ς s ^ 2 + ς' s ^ 2) ≤ r₀ + 2 * δ_ap := by
  intro s
  set k : ℤ := ⌊s / T⌋
  set t : ℝ := s - (k : ℝ) * T
  have ht_mem : t ∈ Icc 0 (3 * π) := by
    have hfl := Int.floor_le (s / T)
    have hlt := Int.lt_floor_add_one (s / T)
    have h1 : (k : ℝ) * T ≤ s := (le_div_iff₀ hT_pos).mp hfl
    have h2 : s < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp hlt
    exact ⟨by linarith, by linarith⟩
  have hς_eq : ς s = ς t := by
    have hs : s = t + (k : ℝ) * T := by dsimp only [t]; ring
    rw [hs, hς_per.int_mul k]
  have hς'_eq : ς' s = ς' t := by
    have hs : s = t + (k : ℝ) * T := by dsimp only [t]; ring
    rw [hs, hς'_per.int_mul k]
  rw [hς_eq, hς'_eq]
  obtain ⟨h1, h2⟩ := hsin t ht_mem
  have hsc : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  have hsin1 : |sin t| ≤ 1 := abs_sin_le_one t
  have hcos1 : |cos t| ≤ 1 := abs_cos_le_one t
  have habs1 : |ς t| ≤ r₀ * |sin t| + δ_ap := by
    have := abs_sub_le (ς t) (r₀ * sin t) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos hr₀] at this; linarith
  have habs2 : |ς' t| ≤ r₀ * |cos t| + δ_ap := by
    have := abs_sub_le (ς' t) (r₀ * cos t) 0
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos hr₀] at this; linarith
  have hup_sq : ς t ^ 2 + ς' t ^ 2 ≤ (r₀ + 2 * δ_ap) ^ 2 := by
    have hsq1 : ς t ^ 2 ≤ (r₀ * |sin t| + δ_ap) ^ 2 := by
      rw [← sq_abs (ς t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs1 2
    have hsq2 : ς' t ^ 2 ≤ (r₀ * |cos t| + δ_ap) ^ 2 := by
      rw [← sq_abs (ς' t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs2 2
    have hsc' : |sin t| ^ 2 + |cos t| ^ 2 = 1 := by simp [hsc]
    have hrm : 0 ≤ r₀ * δ_ap := by positivity
    nlinarith [hsq1, hsq2, hsc', hsin1, hcos1, hrm, sq_nonneg δ_ap]
  have hup : Real.sqrt (ς t ^ 2 + ς' t ^ 2) ≤ r₀ + 2 * δ_ap :=
    (Real.sqrt_le_sqrt hup_sq).trans_eq (Real.sqrt_sq (by linarith))
  have hlo : r₀ - 2 * δ_ap ≤ Real.sqrt (ς t ^ 2 + ς' t ^ 2) := by
    by_cases hneg : r₀ - 2 * δ_ap ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      have habs1' : r₀ * |sin t| ≤ |ς t| + δ_ap := by
        have := abs_sub_le (r₀ * sin t) (ς t) 0
        rw [sub_zero, sub_zero, abs_mul, abs_of_pos hr₀, abs_sub_comm] at this; linarith
      have habs2' : r₀ * |cos t| ≤ |ς' t| + δ_ap := by
        have := abs_sub_le (r₀ * cos t) (ς' t) 0
        rw [sub_zero, sub_zero, abs_mul, abs_of_pos hr₀, abs_sub_comm] at this; linarith
      set R := Real.sqrt (ς t ^ 2 + ς' t ^ 2)
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = ς t ^ 2 + ς' t ^ 2 := Real.sq_sqrt (by positivity)
      have hς_le_R : |ς t| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ς' t)])
      have hς'_le_R : |ς' t| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ς t)])
      have hsq1' : r₀ ^ 2 * sin t ^ 2 ≤ (|ς t| + δ_ap) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) habs1' 2
        simpa [mul_pow, sq_abs] using this
      have hsq2' : r₀ ^ 2 * cos t ^ 2 ≤ (|ς' t| + δ_ap) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) habs2' 2
        simpa [mul_pow, sq_abs] using this
      have hsum : r₀ ^ 2 ≤ (R + 2 * δ_ap) ^ 2 := by
        have h1 : ς t ^ 2 = |ς t| ^ 2 := (sq_abs _).symm
        have h2 : ς' t ^ 2 = |ς' t| ^ 2 := (sq_abs _).symm
        nlinarith [hR_sq, hς_le_R, hς'_le_R, hδ_nn, hR_nn, hsc]
      have hle : r₀ ≤ R + 2 * δ_ap := by
        have := Real.sqrt_le_sqrt hsum
        rwa [Real.sqrt_sq hr₀.le, Real.sqrt_sq (by linarith)] at this
      linarith
  exact ⟨hlo, hup⟩

private lemma minimal_period_of_sin_approx {T r₀ δ_ap : ℝ} {ς ς' : ℝ → ℝ}
    (hT_pos : 0 < T) (hT_le : T ≤ 5 * π / 2) (hr₀ : 0 < r₀) (hδ_small : 4 * δ_ap < r₀)
    (hς_d : ∀ t, HasDerivAt ς (ς' t) t) (hς_per : Function.Periodic ς T)
    (hsin : ∀ t ∈ Icc 0 (3 * π),
      |ς t - r₀ * sin t| ≤ δ_ap ∧ |ς' t - r₀ * cos t| ≤ δ_ap) :
    (∀ S, 0 < S → S < T → ¬ Function.Periodic ς S) ∧
    (∀ {T' : ℝ} {ς₁ : ℝ → ℝ} {s₀ : ℝ},
      0 < T' → (∀ t, ς₁ t = ς (t + s₀)) →
      Function.Periodic ς₁ T' → (∀ S, 0 < S → S < T' → ¬ Function.Periodic ς₁ S) →
      T' = T) := by
  have hmin : ∀ S, 0 < S → S < T → ¬ Function.Periodic ς S := by
    intro S hS_pos hS_lt hS_per
    have hS0_ex : ∃ S₀, 0 < S₀ ∧ S₀ ≤ T / 2 ∧ Function.Periodic ς S₀ := by
      by_cases hhalf : S ≤ T / 2
      · exact ⟨S, hS_pos, hhalf, hS_per⟩
      · refine ⟨T - S, by linarith, by linarith, fun t ↦ ?_⟩
        have h1 := hς_per (t - S)
        rw [show t - S + T = t + (T - S) by ring] at h1
        rw [h1, ← hS_per (t - S), sub_add_cancel]
    obtain ⟨S₀, hS0_pos, hS0_half, hS0_per⟩ := hS0_ex
    have hS1_ex : ∃ S₁, π / 3 ≤ S₁ ∧ S₁ ≤ 5 * π / 4 ∧ Function.Periodic ς S₁ := by
      by_cases hge : π / 3 ≤ S₀
      · exact ⟨S₀, hge, by linarith, hS0_per⟩
      · push Not at hge
        set k : ℕ := ⌊(π / 2) / S₀⌋₊ + 1
        refine ⟨(k : ℝ) * S₀, ?_, ?_, hS0_per.nat_mul k⟩
        · have hk : (π / 2) / S₀ < (k : ℝ) := by
            dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
          have hmul : π / 2 < (k : ℝ) * S₀ := (div_lt_iff₀ hS0_pos).mp hk
          linarith [pi_pos]
        · have hk_le : (⌊(π / 2) / S₀⌋₊ : ℝ) ≤ (π / 2) / S₀ := Nat.floor_le (by positivity)
          have hmul : (⌊(π / 2) / S₀⌋₊ : ℝ) * S₀ ≤ π / 2 := (le_div_iff₀ hS0_pos).mp hk_le
          have hk_cast : (k : ℝ) * S₀ = (⌊(π / 2) / S₀⌋₊ : ℝ) * S₀ + S₀ := by
            dsimp only [k]; push_cast; ring
          linarith [pi_pos]
    obtain ⟨S₁, hS1_lo, hS1_hi, hS1_per⟩ := hS1_ex
    have hderiv_eq : ς' S₁ = ς' 0 := by
      have hd1 : HasDerivAt (fun t ↦ ς (t + S₁)) (ς' S₁) 0 := by
        have h := (hς_d (0 + S₁)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const S₁)
        simpa [Function.comp_def] using h
      have hfun : (fun t ↦ ς (t + S₁)) = ς := funext hS1_per
      rw [hfun] at hd1
      exact hd1.unique (hς_d 0)
    have h0 := (hsin 0 ⟨le_rfl, by linarith [pi_pos]⟩).2
    have h1 := (hsin S₁ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
    rw [cos_zero, mul_one] at h0
    rw [hderiv_eq] at h1
    have hcos_gt : 1 / 2 < cos S₁ := by
      have htri : |r₀ - r₀ * cos S₁| ≤ |ς' 0 - r₀| + |ς' 0 - r₀ * cos S₁| := by
        have := abs_sub_le r₀ (ς' 0) (r₀ * cos S₁)
        rw [abs_sub_comm r₀ (ς' 0)] at this; exact this
      have hsub : r₀ * (1 - cos S₁) ≤ 2 * δ_ap := by
        have hle := (le_abs_self (r₀ - r₀ * cos S₁)).trans htri
        linarith
      nlinarith
    have hcos_le : cos S₁ ≤ 1 / 2 := by
      by_cases hpi : S₁ ≤ π
      · have h := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], hpi⟩ hS1_lo
        rwa [cos_pi_div_three] at h
      · push Not at hpi
        have hsub : cos S₁ = -cos (S₁ - π) := by
          have := cos_sub_pi S₁; linarith
        have hnn : 0 ≤ cos (S₁ - π) := cos_nonneg_of_mem_Icc
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        linarith
    linarith
  refine ⟨hmin, fun {T' ς₁ s₀} hT'_pos hshift hT'_per hT'_min ↦ ?_⟩
  have hς₁_T : Function.Periodic ς₁ T := fun t ↦ by
    rw [hshift, hshift, show t + T + s₀ = (t + s₀) + T by ring, hς_per]
  have hς_T' : Function.Periodic ς T' := fun t ↦ by
    have h1 := hshift (t - s₀ + T')
    have h2 := hshift (t - s₀)
    have h3 := hT'_per (t - s₀)
    rw [show t - s₀ + T' + s₀ = t + T' by ring] at h1
    rw [show t - s₀ + s₀ = t by ring] at h2
    linarith
  have hle1 : T' ≤ T := by
    by_contra hlt; push Not at hlt
    exact hT'_min T hT_pos hlt hς₁_T
  have hle2 : T ≤ T' := by
    by_contra hlt; push Not at hlt
    exact hmin T' hT'_pos hlt hς_T'
  linarith

private lemma sin_double_freq_mismatch (s₀ φ₀ ω : ℝ) (hω : |ω - 1| ≤ 1 / 4) :
    ∃ t ∈ Icc 0 (2 * π), 11 / 20 ≤ |sin (2 * t + s₀) - sin (ω * t + φ₀)| := by
  set u : ℝ := (π / 2 - s₀) / 2
  set k : ℤ := ⌊u / π⌋
  set t₁ : ℝ := u - (k : ℝ) * π
  have ht₁_mem : t₁ ∈ Icc 0 π := by
    have hfl := Int.floor_le (u / π)
    have hlt := Int.lt_floor_add_one (u / π)
    exact ⟨by linarith [(le_div_iff₀ pi_pos).mp hfl],
      by linarith [(div_lt_iff₀ pi_pos).mp hlt]⟩
  have hsin_t1 : sin (2 * t₁ + s₀) = 1 := by
    have harg : 2 * t₁ + s₀ = π / 2 + (-(k : ℤ) : ℤ) * (2 * π) := by
      dsimp only [t₁, u]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, sin_pi_div_two]
  have hsin_t2 : sin (2 * (t₁ + π) + s₀) = 1 := by
    rw [show 2 * (t₁ + π) + s₀ = (2 * t₁ + s₀) + 2 * π by ring, Real.sin_add_two_pi, hsin_t1]
  by_contra hnot
  push Not at hnot
  have h1 := hnot t₁ ⟨ht₁_mem.1, by linarith [ht₁_mem.2, pi_pos]⟩
  have h2 := hnot (t₁ + π) ⟨by linarith [ht₁_mem.1, pi_pos], by linarith [ht₁_mem.2]⟩
  rw [hsin_t1] at h1
  rw [hsin_t2] at h2
  have hs1 : 9 / 20 < sin (ω * t₁ + φ₀) := by linarith [(abs_lt.mp h1).2]
  have hs2 : 9 / 20 < sin (ω * (t₁ + π) + φ₀) := by linarith [(abs_lt.mp h2).2]
  have hsum_gt : 9 / 10 < sin (ω * t₁ + φ₀) + sin (ω * (t₁ + π) + φ₀) := by linarith
  have hsum_eq : sin (ω * t₁ + φ₀) + sin (ω * (t₁ + π) + φ₀) =
      2 * sin (ω * t₁ + φ₀ + ω * π / 2) * cos (ω * π / 2) := by
    rw [Real.sin_add_sin,
      show (ω * t₁ + φ₀ + (ω * (t₁ + π) + φ₀)) / 2 = ω * t₁ + φ₀ + ω * π / 2 by ring,
      show (ω * t₁ + φ₀ - (ω * (t₁ + π) + φ₀)) / 2 = -(ω * π / 2) by ring, cos_neg]
  have hcos_bd : |cos (ω * π / 2)| ≤ 2 / 5 := by
    have hcs : |cos (ω * π / 2)| = sin (|ω - 1| * π / 2) := by
      have h1 : cos (ω * π / 2) = sin ((1 - ω) * π / 2) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      rw [h1]
      rcases le_total 1 ω with hle | hle
      · rw [show (1 - ω) * π / 2 = -((ω - 1) * π / 2) by ring, sin_neg, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_of_nonneg (sin_nonneg_of_mem_Icc
          ⟨by nlinarith [pi_pos], by nlinarith [(abs_le.mp hω).2, pi_pos]⟩)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_of_nonneg (sin_nonneg_of_mem_Icc
          ⟨by nlinarith [pi_pos], by nlinarith [(abs_le.mp hω).1, pi_pos]⟩)
    have hmono : sin (|ω - 1| * π / 2) ≤ sin (π / 8) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [abs_nonneg (ω - 1), pi_pos], by nlinarith [hω, pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        (by nlinarith [hω, pi_pos])
    have hsin8_nn : 0 ≤ sin (π / 8) := sin_nonneg_of_mem_Icc
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hsq8 : 2 * sin (π / 8) ^ 2 = 1 - Real.sqrt 2 / 2 := by
      have hc := Real.cos_two_mul (π / 8)
      rw [show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four] at hc
      have hsc := sin_sq_add_cos_sq (π / 8)
      linarith
    have hrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      have h := Real.sqrt_le_sqrt (show (7 / 5 : ℝ) ^ 2 ≤ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsin8_le : sin (π / 8) ≤ 2 / 5 := by
      have hsq : sin (π / 8) ^ 2 ≤ (2 / 5) ^ 2 := by linarith
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hsin8_nn, Real.sqrt_sq (by norm_num)] at h
    linarith
  have hprod_le : |sin (ω * t₁ + φ₀) + sin (ω * (t₁ + π) + φ₀)| ≤ 4 / 5 := by
    rw [hsum_eq, abs_mul, abs_mul, abs_of_pos two_pos]
    have hsin_le : |sin (ω * t₁ + φ₀ + ω * π / 2)| ≤ 1 := abs_sin_le_one _
    nlinarith [hcos_bd, hsin_le, abs_nonneg (cos (ω * π / 2))]
  linarith [(le_abs_self _).trans hprod_le]

/-- Counterexample for Erratum 2 (`Template.tex:217, 650, 659, 661`): for the cubic planar system
$\dot U = V$, $\dot V = -4 U + \tau V - V^3$ ($\delta = 4$, $\mathcal{G}_2 = 0$, $p_3 = 3$,
$q_3 = 0$), the true KBM amplitude is $r_0 = \sqrt{\sqrt{4}/(2 \cdot 3)} = \sqrt{1/3}$, whereas
the paper's formula gives $r_{\mathrm{paper}} = \sqrt{4/(2 \cdot 3)} = \sqrt{2/3} = \sqrt{2}\,r_0$.
For all sufficiently small $\tau > 0$:
1. A nontrivial periodic orbit of `\eqref{varsigma2}` exists inside the annulus $[r_0/4, 4r_0]$.
2. Universally, EVERY periodic orbit $(\varsigma, \varsigma')$ of `\eqref{varsigma2}` staying in
   $[r_0/4, 4r_0]$ satisfies
   $\sqrt{\varsigma(s)^2 + \varsigma'(s)^2} \le (r_0 + r_{\mathrm{paper}})/2$
   for all $s \in \mathbb{R}$, hence differs from $r_{\mathrm{paper}} \sin(\omega s + \phi_0)$ by
   at least $(r_{\mathrm{paper}} - r_0)/2 > 0$ for every $\omega \neq 0$ and phase $\phi_0$. -/
theorem counterexample_erratum2_radius_delta_factor :
    let g₃ : Fin 4 → ℝ := ![0, 0, 0, -1]
    let r₀ := kbmSteadyRadius 4 (p3Integral g₃ 4)
    let r_paper := Real.sqrt (4 / (2 * |p3Integral g₃ 4|))
    p3Integral g₃ 4 = 3 ∧ r₀ = Real.sqrt (1 / 3) ∧ r_paper = Real.sqrt (2 / 3) ∧
    0 < r_paper - r₀ ∧
    ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀,
      (∃ T > 0, ∃ ς ς' : ℝ → ℝ,
        (∀ s, HasDerivAt ς (ς' s) s) ∧
        (∀ s, HasDerivAt ς' (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 4 (ς s) (ς' s)) s) ∧
        Function.Periodic ς T ∧
        (∃ s₁ s₂, ς s₁ ≠ ς s₂) ∧
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₀ / 4) (4 * r₀))) ∧
      (∀ {T : ℝ} {ς ς' : ℝ → ℝ}, 0 < T → Function.Periodic ς T →
        (∀ s, HasDerivAt ς (ς' s) s) →
        (∀ s, HasDerivAt ς' (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 4 (ς s) (ς' s)) s) →
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₀ / 4) (4 * r₀)) →
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ≤ (r₀ + r_paper) / 2) ∧
        (∀ ω ≠ 0, ∀ φ₀ : ℝ, ∃ s, (r_paper - r₀) / 2 ≤ |ς s - r_paper * sin (ω * s + φ₀)|)) := by
  intro g₃ r₀ r_paper
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp3 : p3Integral g₃ 4 = 3 := by
    rw [p3Integral_eq g₃ (by norm_num), hs4]; norm_num [g₃]
  have hr₀_eq : r₀ = Real.sqrt (1 / 3) := by
    dsimp only [r₀]; rw [kbmSteadyRadius_apply, hp3, hs4]; norm_num
  have hrp_eq : r_paper = Real.sqrt (2 / 3) := by
    dsimp only [r_paper]; rw [hp3]; norm_num
  have hgap : 0 < r_paper - r₀ := by
    rw [hrp_eq, hr₀_eq, sub_pos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨ε₀, hε₀, _, _, C_T, hCT, _, _, _, _, C_ap, hCap, _, _, hosc⟩ :=
    oscillator_limit_cycle_exists (l := r₀ / 4) (u := 4 * r₀) (η := r₀ / 4)
      (δ_min := 4) (δ_max := 4) (M₂ := 0) (M₃ := ‖g₃‖) (C_E := 0) (C_E' := 0)
      (m_p := 3) (M_p := 3) (T_max := 3 * π) (M_ω := 0)
      (by positivity) (by linarith) (by positivity) (by norm_num) le_rfl
      le_rfl (norm_nonneg _) le_rfl le_rfl (by norm_num) le_rfl (by positivity) le_rfl
  set ε₁ := min (min ε₀ 1) (min (π / C_T) (min ((r_paper - r₀) / (4 * C_ap)) (r₀ / (4 * C_ap))))
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε₀ zero_lt_one)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨hp3, hr₀_eq, hrp_eq, hgap, ε₁ ^ 2, sq_pos_of_pos hε₁, fun τ hτ ↦ ?_⟩
  set ε := Real.sqrt |τ|
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ.1.ne')
  have hε_le1 : ε ≤ ε₁ := by
    dsimp only [ε]; rw [abs_of_pos hτ.1]
    exact (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq hε₁.le)
  have hε_osc : ε ≤ ε₀ := (hε_le1.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε_one : ε ≤ 1 := (hε_le1.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hCT_le : C_T * ε ^ 2 ≤ π := by
    have h1 := (hε_le1.trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hCT).mp h1
    have hsq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_one]
    nlinarith [h2, hCT, hsq]
  have hCap_gap : 2 * (C_ap * ε) ≤ (r_paper - r₀) / 2 := by
    have h1 := ((hε_le1.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * C_ap)).mp h1
    linarith [show C_ap * ε * 4 = ε * (4 * C_ap) by ring]
  have hCap_r0 : 2 * (C_ap * ε) ≤ r₀ / 2 := by
    have h1 := ((hε_le1.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * C_ap)).mp h1
    linarith [show C_ap * ε * 4 = ε * (4 * C_ap) by ring]
  obtain ⟨_, _, T, hT, ς, ς', _, _, _, _, _, _, _, hς_d, hς'_d, hς_per, hς'_per, hς_nc, _,
      hT_ap, hsin, _, huniq⟩ :=
    hosc (τ := τ) (δ := 4) (G₂ := 0) (G₃ := g₃) (E := fun _ _ ↦ 0)
      hε_pos hε_osc ⟨le_rfl, le_rfl⟩ (by simp) le_rfl
      (by rw [p3EffIntegral_zero_quad, hp3]; norm_num)
      (by
        rw [p3EffIntegral_zero_quad, hp3, Real.sign_of_pos hτ.1, Real.sign_of_pos (by norm_num)])
      (by rw [p3EffIntegral_zero_quad]; constructor <;> linarith)
      (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp⟩)
  have hsin1 : ∀ t ∈ Icc 0 (3 * π),
      |ς t - r₀ * sin t| ≤ C_ap * ε ∧ |ς' t - r₀ * cos t| ≤ C_ap * ε := fun t ht ↦ by
    simpa only [p3EffIntegral_zero_quad, one_mul, mul_one] using hsin 1 (by simp) t ht
  have hT_le : T ≤ 3 * π := by linarith [(abs_le.mp hT_ap).2, hCT_le]
  have hrad := periodic_radius_bounds hT hT_le hr₀_pos (by positivity) hς_per hς'_per hsin1
  refine ⟨⟨T, hT, ς, ς', hς_d, hς'_d, hς_per, hς_nc, fun s ↦
    ⟨by linarith [(hrad s).1, hCap_r0], by linarith [(hrad s).2, hCap_r0]⟩⟩, ?_⟩
  intro T₁ ς₁ ς₁' hT₁ hper₁ hd₁ hd₁' hrad₁
  obtain ⟨s₀, hshift⟩ := huniq hT₁ hper₁ hd₁ hd₁' hrad₁
  have hbound : ∀ s, Real.sqrt (ς₁ s ^ 2 + ς₁' s ^ 2) ≤ (r₀ + r_paper) / 2 := fun s ↦ by
    rw [(hshift s).1, (hshift s).2]
    linarith [(hrad (s + s₀)).2, hCap_gap]
  refine ⟨hbound, fun ω hω φ₀ ↦ ?_⟩
  refine ⟨(π / 2 - φ₀) / ω, ?_⟩
  have harg : ω * ((π / 2 - φ₀) / ω) + φ₀ = π / 2 := by field_simp [hω]; ring
  rw [harg, sin_pi_div_two, mul_one]
  have habs_le : |ς₁ ((π / 2 - φ₀) / ω)| ≤ Real.sqrt (ς₁ ((π / 2 - φ₀) / ω) ^ 2 +
      ς₁' ((π / 2 - φ₀) / ω) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ς₁' ((π / 2 - φ₀) / ω))])
  have hbd := hbound ((π / 2 - φ₀) / ω)
  have htri : r_paper - |ς₁ ((π / 2 - φ₀) / ω)| ≤ |ς₁ ((π / 2 - φ₀) / ω) - r_paper| := by
    have := abs_sub_le r_paper (ς₁ ((π / 2 - φ₀) / ω)) 0
    rw [sub_zero, sub_zero, abs_sub_comm r_paper, abs_of_pos (by linarith)] at this; linarith
  linarith

/-! ### 4. Counterexample for Erratum 3 (Inverted `p₃ / q₃` and Missing `1 / √δ_α` in `ω₀`) -/

/-- Counterexample for Erratum 3 (`Template.tex:217, 650, 663`):
1. For $\delta = 1$, $\mathcal{G}_2 = 0$, $\mathcal{G}_3 = (1, -1, 0, 0)$
   ($p_3 = 1/8$, $q_3 = 3/8$), a nontrivial periodic orbit exists in $[r_1/4, 4r_1]$ with minimal
   positive period $T$, and universally for EVERY periodic orbit staying in $[r_1/4, 4r_1]$ with
   minimal positive period $T$, the angular frequency satisfies
   $|2\pi / T - (1 - \frac{\tau}{2}\frac{p_3}{q_3})| \ge \tau$ for all sufficiently small
   $\tau > 0$.
2. For $\delta = 4$, $\mathcal{G}_2 = 0$, $\mathcal{G}_3 = (1, -1, 0, 0)$
   ($p_3 = 1/4$, $q_3 = 3/8$), a nontrivial periodic orbit exists in $[r_4/4, 4r_4]$ with minimal
   positive period $T$, and universally for EVERY periodic orbit staying in $[r_4/4, 4r_4]$ with
   minimal positive period $T$, even the proof's non-inverted formula errs by at least
   $\frac{1}{4}\tau$ for all sufficiently small $\tau > 0$ due to the missing $1/\sqrt{\delta}$
   factor. -/
theorem counterexample_erratum3_frequency_formula :
    let g₃ : Fin 4 → ℝ := ![1, -1, 0, 0]
    let r₁ := kbmSteadyRadius 1 (p3Integral g₃ 1)
    let r₄ := kbmSteadyRadius 4 (p3Integral g₃ 4)
    p3Integral g₃ 1 = 1 / 8 ∧ q3Integral g₃ 1 = 3 / 8 ∧
    (∃ τ₁ > 0, ∀ τ ∈ Ioc 0 τ₁,
      (∃ T > 0, ∃ ς ς' : ℝ → ℝ,
        (∀ s, HasDerivAt ς (ς' s) s) ∧
        (∀ s, HasDerivAt ς'
          (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 1 (ς s) (ς' s)) s) ∧
        Function.Periodic ς T ∧
        (∀ S, 0 < S → S < T → ¬ Function.Periodic ς S) ∧
        (∃ s₁ s₂, ς s₁ ≠ ς s₂) ∧
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₁ / 4) (4 * r₁))) ∧
      (∀ {T : ℝ} {ς ς' : ℝ → ℝ}, 0 < T → Function.Periodic ς T →
        (∀ S, 0 < S → S < T → ¬ Function.Periodic ς S) →
        (∀ s, HasDerivAt ς (ς' s) s) →
        (∀ s, HasDerivAt ς'
          (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 1 (ς s) (ς' s)) s) →
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₁ / 4) (4 * r₁)) →
        τ ≤ |2 * π / T - (1 - (τ / 2) * (p3Integral g₃ 1 / q3Integral g₃ 1))|)) ∧
    p3Integral g₃ 4 = 1 / 4 ∧ q3Integral g₃ 4 = 3 / 8 ∧
    (∃ τ₂ > 0, ∀ τ ∈ Ioc 0 τ₂,
      (∃ T > 0, ∃ ς ς' : ℝ → ℝ,
        (∀ s, HasDerivAt ς (ς' s) s) ∧
        (∀ s, HasDerivAt ς'
          (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 4 (ς s) (ς' s)) s) ∧
        Function.Periodic ς T ∧
        (∀ S, 0 < S → S < T → ¬ Function.Periodic ς S) ∧
        (∃ s₁ s₂, ς s₁ ≠ ς s₂) ∧
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₄ / 4) (4 * r₄))) ∧
      (∀ {T : ℝ} {ς ς' : ℝ → ℝ}, 0 < T → Function.Periodic ς T →
        (∀ S, 0 < S → S < T → ¬ Function.Periodic ς S) →
        (∀ s, HasDerivAt ς (ς' s) s) →
        (∀ s, HasDerivAt ς'
          (-ς s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 4 (ς s) (ς' s)) s) →
        (∀ s, Real.sqrt (ς s ^ 2 + ς' s ^ 2) ∈ Icc (r₄ / 4) (4 * r₄)) →
        (1 / 4) * τ ≤ |2 * π / T - (1 - (τ / 2) * (q3Integral g₃ 4 / p3Integral g₃ 4))|)) := by
  intro g₃ r₁ r₄
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp1 : p3Integral g₃ 1 = 1 / 8 := by
    rw [p3Integral_eq g₃ (by norm_num), Real.sqrt_one]; norm_num [g₃]
  have hq1 : q3Integral g₃ 1 = 3 / 8 := by
    rw [q3Integral_eq g₃ (by norm_num)]; norm_num [g₃]
  have hp4 : p3Integral g₃ 4 = 1 / 4 := by
    rw [p3Integral_eq g₃ (by norm_num), hs4]; norm_num [g₃]
  have hq4 : q3Integral g₃ 4 = 3 / 8 := by
    rw [q3Integral_eq g₃ (by norm_num)]; norm_num [g₃]
  refine ⟨hp1, hq1, ?_, hp4, hq4, ?_⟩
  · have hr₁_pos : 0 < r₁ := by
      dsimp only [r₁]; rw [kbmSteadyRadius_apply, hp1]; exact Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨ε₀, hε₀, _, _, C_T, hCT, _, _, C_ω, hCω, C_ap, hCap, _, _, hosc⟩ :=
      oscillator_limit_cycle_exists (l := r₁ / 4) (u := 4 * r₁) (η := r₁ / 4)
        (δ_min := 1) (δ_max := 1) (M₂ := 0) (M₃ := ‖g₃‖) (C_E := 0) (C_E' := 0)
        (m_p := 1 / 8) (M_p := 1 / 8) (T_max := 3 * π) (M_ω := 0)
        (by positivity) (by linarith) (by positivity) (by norm_num) le_rfl
        le_rfl (norm_nonneg _) le_rfl le_rfl (by norm_num) le_rfl (by positivity) le_rfl
    set ε₁ := min (min ε₀ 1) (min (1 / (3 * C_ω)) (min ((π / 2) / C_T) (r₁ / (5 * C_ap))))
    have hε₁ : 0 < ε₁ := lt_min (lt_min hε₀ zero_lt_one)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    refine ⟨ε₁ ^ 2, sq_pos_of_pos hε₁, fun τ hτ ↦ ?_⟩
    set ε := Real.sqrt |τ|
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ.1.ne')
    have hε_le : ε ≤ ε₁ := by
      dsimp only [ε]; rw [abs_of_pos hτ.1]
      exact (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq hε₁.le)
    have hε_one : ε ≤ 1 := (hε_le.trans (min_le_left _ _)).trans (min_le_right _ _)
    obtain ⟨_, _, T, hT, ς, ς', _, _, _, _, _, _, _, hς_d, hς'_d, hς_per, hς'_per, hς_nc, _,
        hT_ap, hsin, hfreq, huniq⟩ :=
      hosc (τ := τ) (δ := 1) (G₂ := 0) (G₃ := g₃) (E := fun _ _ ↦ 0)
        hε_pos ((hε_le.trans (min_le_left _ _)).trans (min_le_left _ _))
        ⟨le_rfl, le_rfl⟩ (by simp) le_rfl
        (by rw [p3EffIntegral_zero_quad, hp1]; norm_num)
        (by
          rw [p3EffIntegral_zero_quad, hp1, Real.sign_of_pos hτ.1, Real.sign_of_pos (by norm_num)])
        (by rw [p3EffIntegral_zero_quad]; constructor <;> linarith)
        (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp⟩)
    have hCT_le : C_T * ε ^ 2 ≤ π / 2 := by
      have h1 := ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ hCT).mp h1
      have hsq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_one]
      nlinarith [h2, hCT, hsq]
    have hCap_le : 4 * (C_ap * ε) < r₁ := by
      have h1 := ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 5 * C_ap)).mp h1
      linarith [show C_ap * ε * 5 = ε * (5 * C_ap) by ring]
    have hT_le : T ≤ 5 * π / 2 := by linarith [(abs_le.mp hT_ap).2, hCT_le]
    have hsin1 : ∀ t ∈ Icc 0 (3 * π),
        |ς t - r₁ * sin t| ≤ C_ap * ε ∧ |ς' t - r₁ * cos t| ≤ C_ap * ε := fun t ht ↦ by
      simpa only [p3EffIntegral_zero_quad, one_mul, mul_one] using hsin 1 (by simp) t ht
    have hrad := periodic_radius_bounds hT (by linarith [pi_pos]) hr₁_pos (by positivity)
      hς_per hς'_per hsin1
    obtain ⟨hT_min, hT_uniq⟩ := minimal_period_of_sin_approx hT hT_le hr₁_pos hCap_le hς_d
      hς_per hsin1
    have hf := (hfreq rfl).2
    rw [kbmPhaseFreq_apply, hp1, hq1, Real.sqrt_one] at hf
    have hCω_le : C_ω * ε ^ 3 ≤ (1 / 3) * τ := by
      have h1 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 3 * C_ω)).mp h1
      have hsq : ε ^ 2 = τ := by rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hτ.1]
      have h3 : C_ω * ε ≤ 1 / 3 := by linarith
      calc C_ω * ε ^ 3 = (C_ω * ε) * ε ^ 2 := by ring
        _ ≤ (1 / 3) * τ := by rw [hsq]; exact mul_le_mul_of_nonneg_right h3 hτ.1.le
    refine ⟨⟨T, hT, ς, ς', hς_d, hς'_d, hς_per, hT_min, hς_nc, fun s ↦
      ⟨by linarith [(hrad s).1, hCap_le], by linarith [(hrad s).2, hCap_le]⟩⟩, ?_⟩
    intro T₁ ς₁ ς₁' hT₁ hper₁ hmin₁ hd₁ hd₁' hrad₁
    obtain ⟨s₀, hshift⟩ := huniq hT₁ hper₁ hd₁ hd₁' hrad₁
    have hTeq : T₁ = T := hT_uniq hT₁ (fun t ↦ (hshift t).1) hper₁ hmin₁
    rw [hTeq, hp1, hq1]
    have htrue : 1 - τ / (2 * 1) * (3 / 8 / (1 / 8)) = 1 - (3 / 2) * τ := by ring
    have hpap : 1 - τ / 2 * (1 / 8 / (3 / 8)) = 1 - (1 / 6) * τ := by ring
    rw [htrue] at hf; rw [hpap]
    have htri := abs_sub_le (1 - (1 / 6) * τ) (2 * π / T) (1 - (3 / 2) * τ)
    rw [abs_sub_comm (1 - (1 / 6) * τ) (2 * π / T),
      show (1 - (1 / 6) * τ) - (1 - (3 / 2) * τ) = (4 / 3) * τ by ring,
      abs_of_pos (by linarith [hτ.1])] at htri
    linarith [htri, hf, hCω_le]
  · have hr₄_pos : 0 < r₄ := by
      dsimp only [r₄]; rw [kbmSteadyRadius_apply, hp4]; exact Real.sqrt_pos.mpr (by positivity)
    obtain ⟨ε₀, hε₀, _, _, C_T, hCT, _, _, C_ω, hCω, C_ap, hCap, _, _, hosc⟩ :=
      oscillator_limit_cycle_exists (l := r₄ / 4) (u := 4 * r₄) (η := r₄ / 4)
        (δ_min := 4) (δ_max := 4) (M₂ := 0) (M₃ := ‖g₃‖) (C_E := 0) (C_E' := 0)
        (m_p := 1 / 4) (M_p := 1 / 4) (T_max := 3 * π) (M_ω := 0)
        (by positivity) (by linarith) (by positivity) (by norm_num) le_rfl
        le_rfl (norm_nonneg _) le_rfl le_rfl (by norm_num) le_rfl (by positivity) le_rfl
    set ε₂ := min (min ε₀ 1) (min (1 / (8 * C_ω)) (min ((π / 2) / C_T) (r₄ / (5 * C_ap))))
    have hε₂ : 0 < ε₂ := lt_min (lt_min hε₀ zero_lt_one)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    refine ⟨ε₂ ^ 2, sq_pos_of_pos hε₂, fun τ hτ ↦ ?_⟩
    set ε := Real.sqrt |τ|
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ.1.ne')
    have hε_le : ε ≤ ε₂ := by
      dsimp only [ε]; rw [abs_of_pos hτ.1]
      exact (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq hε₂.le)
    have hε_one : ε ≤ 1 := (hε_le.trans (min_le_left _ _)).trans (min_le_right _ _)
    obtain ⟨_, _, T, hT, ς, ς', _, _, _, _, _, _, _, hς_d, hς'_d, hς_per, hς'_per, hς_nc, _,
        hT_ap, hsin, hfreq, huniq⟩ :=
      hosc (τ := τ) (δ := 4) (G₂ := 0) (G₃ := g₃) (E := fun _ _ ↦ 0)
        hε_pos ((hε_le.trans (min_le_left _ _)).trans (min_le_left _ _))
        ⟨le_rfl, le_rfl⟩ (by simp) le_rfl
        (by rw [p3EffIntegral_zero_quad, hp4]; norm_num)
        (by
          rw [p3EffIntegral_zero_quad, hp4, Real.sign_of_pos hτ.1, Real.sign_of_pos (by norm_num)])
        (by rw [p3EffIntegral_zero_quad]; constructor <;> linarith)
        (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp⟩)
    have hCT_le : C_T * ε ^ 2 ≤ π / 2 := by
      have h1 := ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ hCT).mp h1
      have hsq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_one]
      nlinarith [h2, hCT, hsq]
    have hCap_le : 4 * (C_ap * ε) < r₄ := by
      have h1 := ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 5 * C_ap)).mp h1
      linarith [show C_ap * ε * 5 = ε * (5 * C_ap) by ring]
    have hT_le : T ≤ 5 * π / 2 := by linarith [(abs_le.mp hT_ap).2, hCT_le]
    have hsin1 : ∀ t ∈ Icc 0 (3 * π),
        |ς t - r₄ * sin t| ≤ C_ap * ε ∧ |ς' t - r₄ * cos t| ≤ C_ap * ε := fun t ht ↦ by
      simpa only [p3EffIntegral_zero_quad, one_mul, mul_one] using hsin 1 (by simp) t ht
    have hrad := periodic_radius_bounds hT (by linarith [pi_pos]) hr₄_pos (by positivity)
      hς_per hς'_per hsin1
    obtain ⟨hT_min, hT_uniq⟩ := minimal_period_of_sin_approx hT hT_le hr₄_pos hCap_le hς_d
      hς_per hsin1
    have hf := (hfreq rfl).2
    rw [kbmPhaseFreq_apply, hp4, hq4, hs4] at hf
    have hCω_le : C_ω * ε ^ 3 ≤ (1 / 8) * τ := by
      have h1 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * C_ω)).mp h1
      have hsq : ε ^ 2 = τ := by rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hτ.1]
      have h3 : C_ω * ε ≤ 1 / 8 := by linarith
      calc C_ω * ε ^ 3 = (C_ω * ε) * ε ^ 2 := by ring
        _ ≤ (1 / 8) * τ := by rw [hsq]; exact mul_le_mul_of_nonneg_right h3 hτ.1.le
    refine ⟨⟨T, hT, ς, ς', hς_d, hς'_d, hς_per, hT_min, hς_nc, fun s ↦
      ⟨by linarith [(hrad s).1, hCap_le], by linarith [(hrad s).2, hCap_le]⟩⟩, ?_⟩
    intro T₁ ς₁ ς₁' hT₁ hper₁ hmin₁ hd₁ hd₁' hrad₁
    obtain ⟨s₀, hshift⟩ := huniq hT₁ hper₁ hd₁ hd₁' hrad₁
    have hTeq : T₁ = T := hT_uniq hT₁ (fun t ↦ (hshift t).1) hper₁ hmin₁
    rw [hTeq, hp4, hq4]
    have htrue : 1 - τ / (2 * 2) * (3 / 8 / (1 / 4)) = 1 - (3 / 8) * τ := by ring
    have hprf : 1 - τ / 2 * (3 / 8 / (1 / 4)) = 1 - (3 / 4) * τ := by ring
    rw [htrue] at hf; rw [hprf]
    have htri := abs_sub_le (1 - (3 / 8) * τ) (2 * π / T) (1 - (3 / 4) * τ)
    rw [abs_sub_comm (1 - (3 / 8) * τ) (2 * π / T),
      show (1 - (3 / 8) * τ) - (1 - (3 / 4) * τ) = (3 / 8) * τ by ring,
      abs_of_pos (by linarith [hτ.1])] at htri
    linarith [htri, hf, hCω_le]

/-! ### 5. Counterexample for Erratum 4 (Quadratic Bautin Sign Flip Destroying the Limit Cycle) -/

/-- Counterexample for Erratum 4 (`Template.tex:206, 639, 659`): for the planar polynomial system
$\dot U = V$, $\dot V = -U + \tau V + 2 U^2 + 2 U V - U^2 V$ ($\delta = 1$, $\Gamma = I$,
$\Theta = 0$, $\mathcal{G}_2 = (2, 2, 0)$, $\mathcal{G}_3 = (0, -1, 0, 0)$), all literal
hypotheses (i)–(iii) of Proposition `\ref{3rdLC}` and the Introduction Theorem hold with
$p_3(0) = 1/8 > 0$. However, the second-order quadratic Bautin interaction yields
$p_{3,\mathrm{eff}} = 1/8 - (2/8)(2 + 0) = -3/8 < 0$, so for EVERY fixed annulus $0 < l < u$
and all sufficiently small $\tau > 0$ (which satisfies $\mathrm{sign}(\tau) = \mathrm{sign}(p_3)$),
equation `\eqref{varsigma2}` has NO periodic $C^2$ solution staying in $[l, u]$. -/
theorem counterexample_erratum4_quadratic_bautin_sign_flip :
    let g₂ : Fin 3 → ℝ := ![2, 2, 0]
    let g₃ : Fin 4 → ℝ := ![0, -1, 0, 0]
    (∀ τ : ℝ, IsConcordant (compJ 1 τ) 1 ∧
      SatisfiesSecondOrderCond (polyVectorField (compJ 1 τ) 3 (secondRowPoly g₂ g₃))
        (polyCoordMap 1 1 (fun _ ↦ 0))) ∧
    p3Integral g₃ 1 = 1 / 8 ∧
    p3EffIntegral g₂ g₃ 1 = -3 / 8 ∧
    ∀ {l u : ℝ}, 0 < l → l < u →
      ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀,
        Real.sign τ = Real.sign (p3Integral g₃ 1) ∧
        ∀ {T' : ℝ} {ς ς' : ℝ → ℝ}, 0 < T' → Function.Periodic ς T' →
          (∀ t, HasDerivAt ς (ς' t) t) →
          (∀ t, HasDerivAt ς' (-ς t + oscillatorPert g₂ g₃ (fun _ _ ↦ 0) τ 1 (ς t) (ς' t)) t) →
          ¬ (∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) ∈ Icc l u) := by
  intro g₂ g₃
  have hp3 : p3Integral g₃ 1 = 1 / 8 := by
    rw [p3Integral_eq g₃ (by norm_num), Real.sqrt_one]; norm_num [g₃]
  have hp3_eff : p3EffIntegral g₂ g₃ 1 = -3 / 8 := by
    rw [p3EffIntegral_apply, hp3, Real.sqrt_one]; norm_num [g₂]
  refine ⟨fun τ ↦ ⟨isConcordant_compJ_one 1 τ, satisfiesSecondOrderCond_compJ_id 1 τ g₂ g₃⟩,
    hp3, hp3_eff, fun {l u} hl hlu ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hno⟩ :=
    oscillator_no_limit_cycle_opposite_sign (l := l) (u := u) (δ_min := 1) (δ_max := 1)
      (M₂ := ‖g₂‖) (M₃ := ‖g₃‖) (C_E := 0) (C_E' := 0)
      hl hlu zero_lt_one le_rfl (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  refine ⟨ε₀ ^ 2, sq_pos_of_pos hε₀, fun τ hτ ↦ ?_⟩
  have hε_pos : 0 < Real.sqrt |τ| := Real.sqrt_pos.mpr (abs_pos.mpr hτ.1.ne')
  have hε_le : Real.sqrt |τ| ≤ ε₀ := by
    rw [abs_of_pos hτ.1]
    exact (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq hε₀.le)
  have hsign_lit : Real.sign τ = Real.sign (p3Integral g₃ 1) := by
    rw [hp3, Real.sign_of_pos hτ.1, Real.sign_of_pos (by norm_num)]
  have hsign_opp : Real.sign τ = -Real.sign (p3EffIntegral g₂ g₃ 1) := by
    rw [hp3_eff, Real.sign_of_pos hτ.1, Real.sign_of_neg (by norm_num)]; norm_num
  refine ⟨hsign_lit, (hno hε_pos hε_le ⟨le_rfl, le_rfl⟩ le_rfl le_rfl hsign_opp
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp⟩)).2⟩

/-! ### 6. Counterexample for Erratum 5 (Missing `√δ_α` Time Scale in Introduction Theorem) -/

/-- Counterexample for Erratum 5 (`Template.tex:213`): for the cubic planar system
$\dot U = V$, $\dot V = -4 U + \tau V - V^3$ ($\delta = 4$, $\mathcal{G}_2 = 0$, $p_3 = 3$,
$q_3 = 0$, $r_0 = \sqrt{1/3}$, $\omega_0 = 1$), for all sufficiently small $\tau > 0$:
1. A nontrivial periodic solution $(z, z')$ of `\eqref{varsigma10}` exists in the
   $\sqrt{|\tau|}$-scaled annulus $[r_0/4, 4r_0]$.
2. Universally, for EVERY periodic solution $(z, z')$ of `\eqref{varsigma10}` staying in the
   $\sqrt{|\tau|}$-scaled annulus $[r_0/4, 4r_0]$, EVERY frequency $\omega$ with
   $|\omega - 1| \le 1/4$ (covering the Introduction Theorem's unscaled $\omega_0 = 1 + O(\tau)$),
   and EVERY phase shift $\phi_0 \in \mathbb{R}$, there exists $t \in [0, 2\pi]$ such that
   $|z(t) - \sqrt{|\tau|} r_0 \sin(\omega t + \phi_0)| \ge \frac{r_0}{2}\sqrt{|\tau|}$. -/
theorem counterexample_erratum5_intro_time_scale :
    let g₃ : Fin 4 → ℝ := ![0, 0, 0, -1]
    let r₀ := kbmSteadyRadius 4 (p3Integral g₃ 4)
    0 < r₀ ∧
    ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀,
      (∃ T_z > 0, ∃ z z' : ℝ → ℝ,
        (∀ t, HasDerivAt z (z' t) t) ∧
        (∀ t, HasDerivAt z' (τ * z' t - 4 * z t +
          g₃ ⬝ᵥ monomialVec 3 (z t) (z' t)) t) ∧
        Function.Periodic z T_z ∧
        (∃ t₁ t₂, z t₁ ≠ z t₂) ∧
        (∀ t, Real.sqrt ((z t / Real.sqrt |τ|) ^ 2 + (z' t / (2 * Real.sqrt |τ|)) ^ 2) ∈
          Icc (r₀ / 4) (4 * r₀))) ∧
      (∀ {T_z : ℝ} {z z' : ℝ → ℝ}, 0 < T_z → Function.Periodic z T_z →
        (∀ t, HasDerivAt z (z' t) t) →
        (∀ t, HasDerivAt z' (τ * z' t - 4 * z t +
          g₃ ⬝ᵥ monomialVec 3 (z t) (z' t)) t) →
        (∀ t, Real.sqrt ((z t / Real.sqrt |τ|) ^ 2 + (z' t / (2 * Real.sqrt |τ|)) ^ 2) ∈
          Icc (r₀ / 4) (4 * r₀)) →
        ∀ ω : ℝ, |ω - 1| ≤ 1 / 4 → ∀ φ₀ : ℝ,
          ∃ t ∈ Icc 0 (2 * π),
            (r₀ / 2) * Real.sqrt |τ| ≤ |z t - Real.sqrt |τ| * r₀ * sin (ω * t + φ₀)|) := by
  intro g₃ r₀
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp3 : p3Integral g₃ 4 = 3 := by
    rw [p3Integral_eq g₃ (by norm_num), hs4]; norm_num [g₃]
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; rw [kbmSteadyRadius_apply, hp3, hs4]; exact Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨ε₀, hε₀, _, _, C_T, hCT, _, _, _, _, C_ap, hCap, _, _, hosc⟩ :=
    oscillator_limit_cycle_exists (l := r₀ / 4) (u := 4 * r₀) (η := r₀ / 4)
      (δ_min := 4) (δ_max := 4) (M₂ := 0) (M₃ := ‖g₃‖) (C_E := 0) (C_E' := 0)
      (m_p := 3) (M_p := 3) (T_max := 8 * π) (M_ω := 0)
      (by positivity) (by linarith) (by positivity) (by norm_num) le_rfl
      le_rfl (norm_nonneg _) le_rfl le_rfl (by norm_num) le_rfl (by positivity) le_rfl
  set ε₁ := min (min ε₀ 1) (min (π / C_T) (r₀ / (20 * C_ap)))
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε₀ zero_lt_one) (lt_min (by positivity) (by positivity))
  refine ⟨hr₀_pos, ε₁ ^ 2, sq_pos_of_pos hε₁, fun τ hτ ↦ ?_⟩
  set ε := Real.sqrt |τ|
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (abs_pos.mpr hτ.1.ne')
  have hε_le : ε ≤ ε₁ := by
    dsimp only [ε]; rw [abs_of_pos hτ.1]
    exact (Real.sqrt_le_sqrt hτ.2).trans_eq (Real.sqrt_sq hε₁.le)
  have hε_one : ε ≤ 1 := (hε_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hCT_le : C_T * ε ^ 2 ≤ π := by
    have h1 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hCT).mp h1
    have hsq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_one]
    nlinarith [h2, hCT, hsq]
  have hCap_le : C_ap * ε ≤ r₀ / 20 := by
    have h1 := (hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 20 * C_ap)).mp h1
    linarith [show C_ap * ε * 20 = ε * (20 * C_ap) by ring]
  obtain ⟨_, _, T, hT, ς, ς', _, _, _, _, _, _, _, hς_d, hς'_d, hς_per, hς'_per, hς_nc, _,
      hT_ap, hsin, _, huniq⟩ :=
    hosc (τ := τ) (δ := 4) (G₂ := 0) (G₃ := g₃) (E := fun _ _ ↦ 0)
      hε_pos ((hε_le.trans (min_le_left _ _)).trans (min_le_left _ _))
      ⟨le_rfl, le_rfl⟩ (by simp) le_rfl
      (by rw [p3EffIntegral_zero_quad, hp3]; norm_num)
      (by
        rw [p3EffIntegral_zero_quad, hp3, Real.sign_of_pos hτ.1, Real.sign_of_pos (by norm_num)])
      (by rw [p3EffIntegral_zero_quad]; constructor <;> linarith)
      (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp⟩)
  have hT_le : T ≤ 3 * π := by linarith [(abs_le.mp hT_ap).2, hCT_le]
  have hsin8 : ∀ s ∈ Icc 0 (8 * π),
      |ς s - r₀ * sin s| ≤ C_ap * ε ∧ |ς' s - r₀ * cos s| ≤ C_ap * ε := fun s hs ↦ by
    simpa only [p3EffIntegral_zero_quad, one_mul, mul_one] using hsin 1 (by simp) s hs
  have hrad := periodic_radius_bounds hT hT_le hr₀_pos (by positivity) hς_per hς'_per
    (fun t ht ↦ hsin8 t ⟨ht.1, by linarith [ht.2, pi_pos]⟩)
  have hrem0 : rescaledRemainder (compJ 4 τ) 1 3 1 (secondRowPoly 0 g₃) (fun _ ↦ 0) id =
      fun _ _ ↦ 0 := by
    ext u v
    rw [rescaledRemainder_apply, reducedRemainder_apply,
      reducedNonlinearity_compJ_id 4 τ 0 g₃ _ rfl,
      reducedQuadCoeff_compJ_id, reducedCubicCoeff_compJ_id]
    simp
  have hz_ode := (rescaled_ode_iff (J := compJ 4 τ) (Γ := 1) (n := 3) (m := 1)
    (φ := secondRowPoly 0 g₃) (Θ := fun _ ↦ 0) (Hinv := id)
    (by rw [compJ_trace]; exact hτ.1.ne') (by rw [compJ_det]; norm_num) ς ς').mp
    (fun s ↦ ⟨hς_d s, by
      simpa only [compJ_trace, compJ_det, reducedQuadCoeff_compJ_id, reducedCubicCoeff_compJ_id,
        hrem0] using hς'_d s⟩)
  set z : ℝ → ℝ := fun t ↦ ε * ς (2 * t)
  set z' : ℝ → ℝ := fun t ↦ ε * 2 * ς' (2 * t)
  have hz_d : ∀ t, HasDerivAt z (z' t) t := fun t ↦ by
    simpa only [compJ_trace, compJ_det, hs4] using (hz_ode t).1
  have hz'_d : ∀ t, HasDerivAt z' (τ * z' t - 4 * z t + g₃ ⬝ᵥ monomialVec 3 (z t) (z' t)) t :=
    fun t ↦ by
      have h := (hz_ode t).2
      rw [compJ_trace, compJ_det, hs4, reducedNonlinearity_compJ_id 4 τ 0 g₃ _ rfl] at h
      simpa [z, z'] using h
  have hz_per : Function.Periodic z (T / 2) := fun t ↦ by
    change ε * ς (2 * (t + T / 2)) = ε * ς (2 * t)
    rw [show 2 * (t + T / 2) = 2 * t + T by ring, hς_per]
  have hz_nc : ∃ t₁ t₂, z t₁ ≠ z t₂ := by
    obtain ⟨s₁, s₂, hne⟩ := hς_nc
    refine ⟨s₁ / 2, s₂ / 2, fun heq ↦ hne ?_⟩
    dsimp only [z] at heq
    rw [show 2 * (s₁ / 2) = s₁ by ring, show 2 * (s₂ / 2) = s₂ by ring] at heq
    exact mul_left_cancel₀ hε_pos.ne' heq
  have hz_ann : ∀ t, Real.sqrt ((z t / ε) ^ 2 + (z' t / (2 * ε)) ^ 2) ∈ Icc (r₀ / 4) (4 * r₀) :=
    fun t ↦ by
      have h1 : z t / ε = ς (2 * t) := by
        dsimp only [z]; field_simp [hε_pos.ne']
      have h2 : z' t / (2 * ε) = ς' (2 * t) := by
        dsimp only [z']; field_simp [hε_pos.ne']
      rw [h1, h2]
      exact ⟨by linarith [(hrad (2 * t)).1, hCap_le], by linarith [(hrad (2 * t)).2, hCap_le]⟩
  refine ⟨⟨T / 2, by positivity, z, z', hz_d, hz'_d, hz_per, hz_nc, hz_ann⟩, ?_⟩
  intro T₁ z₁ z₁' hT₁ hz₁_per hz₁_d hz₁'_d hz₁_ann ω hω φ₀
  set ς₁ : ℝ → ℝ := fun s ↦ z₁ (s / 2) / ε
  set ς₁' : ℝ → ℝ := fun s ↦ z₁' (s / 2) / (2 * ε)
  have hς₁_ode := (rescaled_ode_iff (J := compJ 4 τ) (Γ := 1) (n := 3) (m := 1)
    (φ := secondRowPoly 0 g₃) (Θ := fun _ ↦ 0) (Hinv := id)
    (by rw [compJ_trace]; exact hτ.1.ne') (by rw [compJ_det]; norm_num) ς₁ ς₁').mpr
    (fun t ↦ by
      have hε_ne : Real.sqrt |τ| ≠ 0 := hε_pos.ne'
      have h1 : (fun u ↦ Real.sqrt |τ| * ς₁ (2 * u)) = z₁ := funext fun u ↦ by
        dsimp only [ς₁, ε]; rw [show 2 * u / 2 = u by ring]; field_simp [hε_ne]
      have h2 : (fun u ↦ Real.sqrt |τ| * 2 * ς₁' (2 * u)) = z₁' := funext fun u ↦ by
        dsimp only [ς₁', ε]; rw [show 2 * u / 2 = u by ring]; field_simp [hε_ne]
      refine ⟨?_, ?_⟩
      · rw [compJ_trace, compJ_det, hs4, h1, h2]; exact hz₁_d t
      · rw [compJ_trace, compJ_det, hs4, h1, h2,
          reducedNonlinearity_compJ_id 4 τ 0 g₃ ![z₁ t, z₁' t] rfl]
        simpa only [zero_dotProduct, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] using hz₁'_d t)
  have hς₁_d : ∀ s, HasDerivAt ς₁ (ς₁' s) s := fun s ↦ (hς₁_ode s).1
  have hς₁'_d : ∀ s, HasDerivAt ς₁'
      (-ς₁ s + oscillatorPert 0 g₃ (fun _ _ ↦ 0) τ 4 (ς₁ s) (ς₁' s)) s := fun s ↦ by
    simpa only [compJ_trace, compJ_det, reducedQuadCoeff_compJ_id, reducedCubicCoeff_compJ_id,
      hrem0] using (hς₁_ode s).2
  have hς₁_per : Function.Periodic ς₁ (2 * T₁) := fun s ↦ by
    dsimp only [ς₁]
    rw [show (s + 2 * T₁) / 2 = s / 2 + T₁ by ring, hz₁_per]
  have hς₁_rad : ∀ s, Real.sqrt (ς₁ s ^ 2 + ς₁' s ^ 2) ∈ Icc (r₀ / 4) (4 * r₀) := fun s ↦
    hz₁_ann (s / 2)
  obtain ⟨s₀, hshift⟩ := huniq (by positivity) hς₁_per hς₁_d hς₁'_d hς₁_rad
  set k : ℤ := ⌊s₀ / T⌋
  set s₀' : ℝ := s₀ - (k : ℝ) * T
  have hs₀'_mem : s₀' ∈ Icc 0 (3 * π) := by
    have hfl := Int.floor_le (s₀ / T)
    have hlt := Int.lt_floor_add_one (s₀ / T)
    exact ⟨by linarith [(le_div_iff₀ hT).mp hfl],
      by linarith [(div_lt_iff₀ hT).mp hlt, hT_le]⟩
  obtain ⟨t, ht_mem, hmismatch⟩ := sin_double_freq_mismatch s₀' φ₀ ω hω
  refine ⟨t, ht_mem, ?_⟩
  have hz₁_eq : z₁ t = ε * ς (2 * t + s₀') := by
    have h1 := (hshift (2 * t)).1
    dsimp only [ς₁] at h1
    rw [show 2 * t / 2 = t by ring] at h1
    have h2 : ς (2 * t + s₀) = ς (2 * t + s₀') := by
      have : 2 * t + s₀ = (2 * t + s₀') + (k : ℝ) * T := by dsimp only [s₀']; ring
      rw [this, hς_per.int_mul k]
    rw [h2] at h1
    exact (div_eq_iff hε_pos.ne').mp h1 |>.trans (mul_comm _ _)
  have harg_mem : 2 * t + s₀' ∈ Icc 0 (8 * π) :=
    ⟨by linarith [ht_mem.1, hs₀'_mem.1], by linarith [ht_mem.2, hs₀'_mem.2, pi_pos]⟩
  have hap := (hsin8 (2 * t + s₀') harg_mem).1
  have htri : |r₀ * sin (2 * t + s₀') - r₀ * sin (ω * t + φ₀)| ≤
      |ς (2 * t + s₀') - r₀ * sin (2 * t + s₀')| +
      |ς (2 * t + s₀') - r₀ * sin (ω * t + φ₀)| := by
    have := abs_sub_le (r₀ * sin (2 * t + s₀')) (ς (2 * t + s₀')) (r₀ * sin (ω * t + φ₀))
    rw [abs_sub_comm (r₀ * sin (2 * t + s₀')) (ς (2 * t + s₀'))] at this; exact this
  have hgap_ς : r₀ / 2 ≤ |ς (2 * t + s₀') - r₀ * sin (ω * t + φ₀)| := by
    have hfac : |r₀ * sin (2 * t + s₀') - r₀ * sin (ω * t + φ₀)| =
        r₀ * |sin (2 * t + s₀') - sin (ω * t + φ₀)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hr₀_pos]
    rw [hfac] at htri
    nlinarith [hmismatch, hap, hCap_le, hr₀_pos]
  rw [hz₁_eq, show ε * ς (2 * t + s₀') - ε * r₀ * sin (ω * t + φ₀) =
    ε * (ς (2 * t + s₀') - r₀ * sin (ω * t + φ₀)) by ring, abs_mul, abs_of_pos hε_pos]
  calc (r₀ / 2) * ε = ε * (r₀ / 2) := by ring
    _ ≤ ε * |ς (2 * t + s₀') - r₀ * sin (ω * t + φ₀)| :=
      mul_le_mul_of_nonneg_left hgap_ς hε_pos.le

end Papers.arxiv_2504_00268
