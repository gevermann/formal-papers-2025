module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtremumDemodulation
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Multivariable Extremum Seeking Unit-Vector Control: Problem Formulation

Problem formulation for multivariable extremum seeking with unit-vector control
(`arXiv:2504.07251v1`) under standard Lean axioms: quadratic static map, unit-vector nonlinearity,
multivariable dither and demodulation signals, exact algebraic decompositions of the gradient
estimate and its derivative, non-resonant periodic averaging, and polytopic Hessian embedding.

## Main declarations

- Static map & UVC: `quadMap`, `quadMap_eq_dotProduct`, `quadMap_ge_of_posSemidef`,
  `quadMap_gt_of_posDef`, `quadMap_sub_quadMap_of_isSymm`, `unitVectorPhi`,
  `norm_unitVectorPhi_of_ne_zero`, `unitVectorPhi_smul_pos`, `unitVectorPhi_neg`.
- Dither & demodulation: `ditherS`, `ditherSDeriv`, `hasDerivAt_ditherS`, `demodM`, `demodMDeriv`,
  `hasDerivAt_demodM`.
- Gradient decomposition: `thetaTilde`, `gradEst`, `omegaMat`, `deltaMat`, `deltaMatDeriv`,
  `vecMulVec_demodM_ditherS`, `omegaMat_eq_add_deltaMat_mul`, `gradEst_eq_expand`,
  `gradEst_eq_omegaMat`, `gradEst_eq_deltaMat`, `gradEstRemainder`, `hasDerivAt_gradEst`.
- Averaging: `IsNonResonantFreqs`, `isNonResonantFreqs_pow_three`, `isNonResonantFreqs_one_seven`,
  `periodic_ditherS`, `periodic_demodM`, `periodic_gradEst`, `periodAverage_ditherS`,
  `periodAverage_ditherSDeriv`, `periodAverage_demodM`, `periodAverage_demodMDeriv`,
  `periodAverage_deltaMat`, `periodAverage_deltaMatDeriv`, `periodAverage_omegaMat`,
  `periodAverage_omegaMatDeriv`, `periodAverage_omegaMat_mulVec_ditherS`, `periodAverage_gradEst`,
  `periodAverage_gradEstRemainder`.
- Polytopic Hessian: `unitSimplex`, `unitSimplex_nonempty_iff`, `polytopicHessian`,
  `polytopicHessian_isSymm`, `polytopicHessian_posSemidef`, `polytopicHessian_posDef`.

## Source correspondence & errata

Section `\label{sec:problem}` (Subsections 2.1–2.2) of `root.tex`:
`\label{eq:map_static}` (`quadMap`), `\label{eq:vetor_S}`–`\label{eq:error_map}` (`ditherS`,
`demodM`, `thetaTilde`, `gradEst`, `unitVectorPhi`), `\label{eq:grad_simp}`–`\label{eq:grad_simp_2}`
(`omegaMat`, `deltaMat`, `gradEst_eq_expand`), `\label{eq:grad_derivado}`–
`\label{eq:resto_grad_derivado}` (`gradEstRemainder`, `hasDerivAt_gradEst`),
`\label{eq:relacao_sinais_omega_pert}`–`\label{eq:grad_medio}` (`IsNonResonantFreqs`,
`periodic_gradEst`, `periodAverage_*`), `\label{eq:polytpoic_H}` (`unitSimplex`,
`polytopicHessian`). Errata:
`\label{eq:delta_final}` states $\Delta_{ii} = 1 - \cos(2\omega_i t)$ and omits $t$ in
$\cos((\omega_i \pm \omega_j)t)$ (`deltaMat` uses $-\cos(2\omega_i t)$ and
$(a_j / a_i)(\cos((\omega_i - \omega_j)t) - \cos((\omega_i + \omega_j)t))$);
`\label{eq:resto_grad_derivado}` omits the time derivative of
$\frac{1}{2}M(t)\tilde{\theta}^\top H\tilde{\theta}$ (explicitly included in `gradEstRemainder`);
$Q^*, y \in \mathbb{R}$, count $N$, and $a_i = 0$ / $g = 0$ are totalized (with `∀ i, a i ≠ 0`
explicitly required for all Hessian-recovery identities).
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_07251

/-! ### 1. Quadratic Static Map and Unit-Vector Nonlinearity -/

section StaticMapAndUVC

/-- Quadratic static map $Q(\theta) = Q^* + \frac{1}{2}(\theta - \theta^*)^\top H
(\theta - \theta^*)$ on $\mathbb{R}^n$. -/
noncomputable def quadMap {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (theta : EuclideanSpace ℝ (Fin n)) : ℝ :=
  qStar + (1 / 2 : ℝ) * ⟪theta - thetaStar, H.toEuclideanLin (theta - thetaStar)⟫_ℝ
theorem quadMap_def {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : quadMap qStar thetaStar H = fun theta ↦
      qStar + (1 / 2 : ℝ) * ⟪theta - thetaStar, H.toEuclideanLin (theta - thetaStar)⟫_ℝ := rfl
@[simp, grind =] theorem quadMap_apply {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (theta : EuclideanSpace ℝ (Fin n)) :
    quadMap qStar thetaStar H theta =
      qStar + (1 / 2 : ℝ) * ⟪theta - thetaStar, H.toEuclideanLin (theta - thetaStar)⟫_ℝ := rfl

/-- Evaluating the quadratic static map at the optimizer $\theta^*$ returns $Q^*$. -/
theorem quadMap_self {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : quadMap qStar thetaStar H thetaStar = qStar := by simp

/-- Coordinate dot-product representation of `quadMap`. -/
theorem quadMap_eq_dotProduct {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (theta : EuclideanSpace ℝ (Fin n)) :
    quadMap qStar thetaStar H theta = qStar + (1 / 2 : ℝ) *
        ((theta.ofLp - thetaStar.ofLp) ⬝ᵥ (H *ᵥ (theta.ofLp - thetaStar.ofLp))) := by
  rw [quadMap_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm, WithLp.ofLp_sub]

/-- A positive semidefinite Hessian implies $Q^* \le Q(\theta)$ for all $\theta$. -/
theorem quadMap_ge_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (qStar : ℝ) (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    qStar ≤ quadMap qStar thetaStar H theta := by
  rw [quadMap_eq_dotProduct]
  linarith [show 0 ≤ (theta.ofLp - thetaStar.ofLp) ⬝ᵥ (H *ᵥ (theta.ofLp - thetaStar.ofLp)) by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (theta.ofLp - thetaStar.ofLp)]

/-- A positive definite Hessian implies $Q^* < Q(\theta)$ whenever $\theta \neq \theta^*$. -/
theorem quadMap_gt_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (qStar : ℝ) {thetaStar theta : EuclideanSpace ℝ (Fin n)} (hne : theta ≠ thetaStar) :
    qStar < quadMap qStar thetaStar H theta := by
  rw [quadMap_eq_dotProduct]
  linarith [show 0 < (theta.ofLp - thetaStar.ofLp) ⬝ᵥ (H *ᵥ (theta.ofLp - thetaStar.ofLp)) by
    simpa only [star_trivial] using
      hH.dotProduct_mulVec_pos (fun h ↦ hne (WithLp.ofLp_injective 2 (sub_eq_zero.mp h)))]

/-- For a positive definite Hessian, $Q(\theta) = Q^*$ if and only if $\theta = \theta^*$. -/
theorem quadMap_eq_self_iff_of_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (qStar : ℝ) (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    quadMap qStar thetaStar H theta = qStar ↔ theta = thetaStar :=
  ⟨fun h ↦ by by_contra hne; exact (quadMap_gt_of_posDef hH qStar hne).ne' h,
   fun h ↦ by rw [h, quadMap_self]⟩

/-- Exact difference identity for symmetric Hessians:
$Q(\theta_1) - Q(\theta_2) = \frac{1}{2} \langle \theta_1 - \theta_2,
H((\theta_1 - \theta^*) + (\theta_2 - \theta^*)) \rangle$. -/
theorem quadMap_sub_quadMap_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (qStar : ℝ) (thetaStar θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    quadMap qStar thetaStar H θ₁ - quadMap qStar thetaStar H θ₂ =
      (1 / 2 : ℝ) * ⟪θ₁ - θ₂, H.toEuclideanLin ((θ₁ - thetaStar) + (θ₂ - thetaStar))⟫_ℝ := by
  set u₁ := θ₁ - thetaStar
  set u₂ := θ₂ - thetaStar
  have hsymm : ⟪u₁, H.toEuclideanLin u₂⟫_ℝ = ⟪u₂, H.toEuclideanLin u₁⟫_ℝ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hH) _ _).symm.trans (real_inner_comm _ _)
  have hsub : u₁ - u₂ = θ₁ - θ₂ := by simp only [u₁, u₂]; abel
  have h1 : ⟪u₁ - u₂, H.toEuclideanLin (u₁ + u₂)⟫_ℝ =
      ⟪u₁, H.toEuclideanLin u₁⟫_ℝ - ⟪u₂, H.toEuclideanLin u₂⟫_ℝ := by
    rw [map_add, inner_add_right, inner_sub_left u₁ u₂ (H.toEuclideanLin u₁),
      inner_sub_left u₁ u₂ (H.toEuclideanLin u₂), hsymm]
    ring
  rw [quadMap_apply, quadMap_apply, ← hsub, h1]
  ring

/-- Unit-vector nonlinearity $\phi(g) = g / \|g\|$ on $\mathbb{R}^n$, realized as `‖g‖⁻¹ • g` so
that totalized inversion yields `unitVectorPhi 0 = 0`. -/
noncomputable def unitVectorPhi {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
theorem unitVectorPhi_def {n : ℕ} : (unitVectorPhi : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) = fun g ↦ ‖g‖⁻¹ • g := rfl
@[simp, grind =] theorem unitVectorPhi_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    unitVectorPhi g = ‖g‖⁻¹ • g := rfl

/-- At the origin, totalized scalar inversion gives `unitVectorPhi 0 = 0`. -/
theorem unitVectorPhi_zero {n : ℕ} : unitVectorPhi (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp

/-- Every nonzero vector is mapped to unit Euclidean norm by `unitVectorPhi`. -/
theorem norm_unitVectorPhi_of_ne_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ‖unitVectorPhi g‖ = 1 := by
  rw [unitVectorPhi_apply, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)

/-- The Euclidean norm of `unitVectorPhi g` never exceeds `1`. -/
theorem norm_unitVectorPhi_le_one {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    ‖unitVectorPhi g‖ ≤ 1 :=
  if hg : g = 0 then by simp [hg] else (norm_unitVectorPhi_of_ne_zero hg).le

/-- Positive scalar homogeneity: `unitVectorPhi (c • g) = unitVectorPhi g` for every `c > 0`. -/
theorem unitVectorPhi_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (g : EuclideanSpace ℝ (Fin n)) :
    unitVectorPhi (c • g) = unitVectorPhi g := by
  rw [unitVectorPhi_apply, unitVectorPhi_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- Odd symmetry of the unit-vector nonlinearity. -/
theorem unitVectorPhi_neg {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    unitVectorPhi (-g) = -unitVectorPhi g := by simp

/-- Inner product identity $\langle g, \phi(g) \rangle = \|g\|$ for all $g \in \mathbb{R}^n$. -/
theorem inner_unitVectorPhi_self {n : ℕ} (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, unitVectorPhi g⟫_ℝ = ‖g‖ := by
  if hg : g = 0 then simp [hg] else
    rw [unitVectorPhi_apply, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]

end StaticMapAndUVC

/-! ### 2. Multivariable Perturbation and Demodulation Signals -/

section PerturbationSignals

private lemma hasDerivAt_toLp_euclidean {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt).congr_deriv (by ext i; simp)

private lemma hasDerivAt_toEuclideanLin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ H.toEuclideanLin (v s)) (H.toEuclideanLin v') t :=
  (H.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv).congr_deriv rfl

private lemma hasDerivAt_proj_euclidean {n : ℕ} (j : Fin n) {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ v s j) (v' j) t :=
  ((EuclideanSpace.proj j (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t hv).congr_deriv rfl

/-- Multivariable sinusoidal dither vector $S(t)$ with $i$-th coordinate $a_i \sin(\omega_i t)$. -/
noncomputable def ditherS {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ a i * Real.sin (omega i * t)
theorem ditherS_def {n : ℕ} (a omega : Fin n → ℝ) :
    ditherS a omega = fun t ↦ WithLp.toLp 2 fun i ↦ a i * Real.sin (omega i * t) := rfl
@[simp, grind =] theorem ditherS_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ditherS a omega t i = a i * Real.sin (omega i * t) := rfl
theorem ditherS_ofLp {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    (ditherS a omega t).ofLp = fun i ↦ a i * Real.sin (omega i * t) := rfl
/-- Coordinate bridge connecting `ditherS` to `ODE.sinusoidalDither`. -/
theorem ditherS_apply_eq_sinusoidalDither {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ditherS a omega t i = ODE.sinusoidalDither (a i) (omega i) t := rfl

/-- Time derivative $\dot{S}(t)$ with $i$-th coordinate $a_i \omega_i \cos(\omega_i t)$. -/
noncomputable def ditherSDeriv {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ a i * omega i * Real.cos (omega i * t)
theorem ditherSDeriv_def {n : ℕ} (a omega : Fin n → ℝ) : ditherSDeriv a omega =
    fun t ↦ WithLp.toLp 2 fun i ↦ a i * omega i * Real.cos (omega i * t) := rfl
@[simp, grind =] theorem ditherSDeriv_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ditherSDeriv a omega t i = a i * omega i * Real.cos (omega i * t) := rfl
theorem ditherSDeriv_ofLp {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    (ditherSDeriv a omega t).ofLp = fun i ↦ a i * omega i * Real.cos (omega i * t) := rfl

/-- Exact time derivative of the multivariable dither signal `ditherS`. -/
theorem hasDerivAt_ditherS {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (ditherS a omega) (ditherSDeriv a omega t) t :=
  hasDerivAt_toLp_euclidean fun i ↦ (((Real.hasDerivAt_sin (omega i * t)).comp t
    ((hasDerivAt_id t).const_mul (omega i))).const_mul (a i)).congr_deriv (by ring)

/-- Continuity of `ditherS`. -/
theorem continuous_ditherS {n : ℕ} (a omega : Fin n → ℝ) : Continuous (ditherS a omega) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ditherS a omega t).continuousAt

/-- Continuity of `ditherSDeriv`. -/
theorem continuous_ditherSDeriv {n : ℕ} (a omega : Fin n → ℝ) : Continuous (ditherSDeriv a omega) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ by fun_prop)

/-- Multivariable gradient demodulator $M(t)$ with $i$-th coordinate
$(2 / a_i) \sin(\omega_i t)$. -/
noncomputable def demodM {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (2 / a i) * Real.sin (omega i * t)
theorem demodM_def {n : ℕ} (a omega : Fin n → ℝ) :
    demodM a omega = fun t ↦ WithLp.toLp 2 fun i ↦ (2 / a i) * Real.sin (omega i * t) := rfl
@[simp, grind =] theorem demodM_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    demodM a omega t i = (2 / a i) * Real.sin (omega i * t) := rfl
theorem demodM_ofLp {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    (demodM a omega t).ofLp = fun i ↦ (2 / a i) * Real.sin (omega i * t) := rfl
/-- Coordinate bridge connecting `demodM` to `ODE.gradientDemodulator`. -/
theorem demodM_apply_eq_gradientDemodulator {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    demodM a omega t i = ODE.gradientDemodulator (a i) (omega i) t := rfl

/-- Time derivative $\dot{M}(t)$ with $i$-th coordinate $(2 / a_i)\omega_i \cos(\omega_i t)$. -/
noncomputable def demodMDeriv {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (2 / a i) * omega i * Real.cos (omega i * t)
theorem demodMDeriv_def {n : ℕ} (a omega : Fin n → ℝ) : demodMDeriv a omega =
    fun t ↦ WithLp.toLp 2 fun i ↦ (2 / a i) * omega i * Real.cos (omega i * t) := rfl
@[simp, grind =] theorem demodMDeriv_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    demodMDeriv a omega t i = (2 / a i) * omega i * Real.cos (omega i * t) := rfl
theorem demodMDeriv_ofLp {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    (demodMDeriv a omega t).ofLp = fun i ↦ (2 / a i) * omega i * Real.cos (omega i * t) := rfl

/-- Exact time derivative of the multivariable demodulator `demodM`. -/
theorem hasDerivAt_demodM {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (demodM a omega) (demodMDeriv a omega t) t :=
  hasDerivAt_toLp_euclidean fun i ↦ (((Real.hasDerivAt_sin (omega i * t)).comp t
    ((hasDerivAt_id t).const_mul (omega i))).const_mul (2 / a i)).congr_deriv (by ring)

/-- Continuity of `demodM`. -/
theorem continuous_demodM {n : ℕ} (a omega : Fin n → ℝ) : Continuous (demodM a omega) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_demodM a omega t).continuousAt

/-- Continuity of `demodMDeriv`. -/
theorem continuous_demodMDeriv {n : ℕ} (a omega : Fin n → ℝ) : Continuous (demodMDeriv a omega) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ by fun_prop)

end PerturbationSignals

/-! ### 3. Gradient Estimate, Estimation Error, and Algebraic Decomposition -/

section GradientEstimateDecomposition

/-- Parameter estimation error $\tilde{\theta} = \hat{\theta} - \theta^*$. -/
def thetaTilde {n : ℕ} (thetaHat thetaStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := thetaHat - thetaStar
theorem thetaTilde_def {n : ℕ} : (thetaTilde : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun thetaHat thetaStar ↦ thetaHat - thetaStar := rfl
@[simp, grind =] theorem thetaTilde_apply {n : ℕ} (thetaHat thetaStar : EuclideanSpace ℝ (Fin n)) :
    thetaTilde thetaHat thetaStar = thetaHat - thetaStar := rfl

/-- Demodulated gradient estimate $\hat{G}(t) = Q(\hat{\theta} + S(t)) M(t)$. -/
noncomputable def gradEst {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  quadMap qStar thetaStar H (thetaHat + ditherS a omega t) • demodM a omega t
theorem gradEst_def {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) :
    gradEst qStar thetaStar H thetaHat a omega = fun t ↦
      quadMap qStar thetaStar H (thetaHat + ditherS a omega t) • demodM a omega t := rfl
@[simp, grind =] theorem gradEst_apply {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) (t : ℝ) : gradEst qStar thetaStar H thetaHat a omega t =
      quadMap qStar thetaStar H (thetaHat + ditherS a omega t) • demodM a omega t := rfl

/-- Whenever the dithered map output $Q(\hat{\theta} + S(t))$ is strictly positive, the
unit-vector control direction $\phi(\hat{G}(t))$ collapses to $\phi(M(t))$. -/
theorem unitVectorPhi_gradEst_of_quadMap_pos {n : ℕ} {qStar : ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ}
    {thetaHat : EuclideanSpace ℝ (Fin n)} {a omega : Fin n → ℝ} {t : ℝ}
    (hy : 0 < quadMap qStar thetaStar H (thetaHat + ditherS a omega t)) :
    unitVectorPhi (gradEst qStar thetaStar H thetaHat a omega t) =
      unitVectorPhi (demodM a omega t) := unitVectorPhi_smul_pos hy (demodM a omega t)

/-- Matrix $\Omega(t) = M(t) S(t)^\top H$ multiplying the estimation error in the gradient
estimate expansion. -/
noncomputable def omegaMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (a omega : Fin n → ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (demodM a omega t).ofLp (ditherS a omega t).ofLp * H
theorem omegaMat_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (a omega : Fin n → ℝ) :
    omegaMat H a omega = fun t ↦
      Matrix.vecMulVec (demodM a omega t).ofLp (ditherS a omega t).ofLp * H := rfl
@[simp, grind =] theorem omegaMat_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (a omega : Fin n → ℝ) (t : ℝ) : omegaMat H a omega t =
      Matrix.vecMulVec (demodM a omega t).ofLp (ditherS a omega t).ofLp * H := rfl

/-- Action of `omegaMat` on a Euclidean vector $v \in \mathbb{R}^n$:
$\Omega(t) v = \langle S(t), H v \rangle \, M(t)$. -/
theorem omegaMat_toEuclideanLin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (a omega : Fin n → ℝ)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) : (omegaMat H a omega t).toEuclideanLin v =
      ⟪ditherS a omega t, H.toEuclideanLin v⟫_ℝ • demodM a omega t := by
  ext i; rw [omegaMat_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial,
    dotProduct_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Corrected zero-mean oscillation matrix $\Delta(t)$ satisfying $M(t) S(t)^\top = I + \Delta(t)$
when all $a_i \neq 0$, with diagonal $-\cos(2\omega_i t)$ and off-diagonal
$(a_j / a_i)(\cos((\omega_i - \omega_j)t) - \cos((\omega_i + \omega_j)t))$. -/
noncomputable def deltaMat {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -Real.cos (2 * omega i * t) else (a j / a i) *
    (Real.cos ((omega i - omega j) * t) - Real.cos ((omega i + omega j) * t))
theorem deltaMat_def {n : ℕ} (a omega : Fin n → ℝ) :
    deltaMat a omega = fun t ↦ Matrix.of fun i j ↦ if i = j then -Real.cos (2 * omega i * t)
      else (a j / a i) *
        (Real.cos ((omega i - omega j) * t) - Real.cos ((omega i + omega j) * t)) := rfl
@[simp, grind =] theorem deltaMat_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    deltaMat a omega t i j = if i = j then -Real.cos (2 * omega i * t) else (a j / a i) *
      (Real.cos ((omega i - omega j) * t) - Real.cos ((omega i + omega j) * t)) := rfl
theorem deltaMat_apply_self {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    deltaMat a omega t i i = -Real.cos (2 * omega i * t) := by simp
theorem deltaMat_apply_of_ne {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) {i j : Fin n} (hij : i ≠ j) :
    deltaMat a omega t i j = (a j / a i) *
      (Real.cos ((omega i - omega j) * t) - Real.cos ((omega i + omega j) * t)) := by simp [hij]

/-- Time derivative $\dot{\Delta}(t)$ of the zero-mean oscillation matrix `deltaMat`. -/
noncomputable def deltaMatDeriv {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then (2 * omega i) * Real.sin (2 * omega i * t) else
    (a j / a i) * ((omega i + omega j) * Real.sin ((omega i + omega j) * t) -
      (omega i - omega j) * Real.sin ((omega i - omega j) * t))
theorem deltaMatDeriv_def {n : ℕ} (a omega : Fin n → ℝ) : deltaMatDeriv a omega = fun t ↦
    Matrix.of fun i j ↦ if i = j then (2 * omega i) * Real.sin (2 * omega i * t) else
      (a j / a i) * ((omega i + omega j) * Real.sin ((omega i + omega j) * t) -
        (omega i - omega j) * Real.sin ((omega i - omega j) * t)) := rfl
@[simp, grind =] theorem deltaMatDeriv_apply {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    deltaMatDeriv a omega t i j = if i = j then (2 * omega i) * Real.sin (2 * omega i * t) else
      (a j / a i) * ((omega i + omega j) * Real.sin ((omega i + omega j) * t) -
        (omega i - omega j) * Real.sin ((omega i - omega j) * t)) := rfl
theorem deltaMatDeriv_apply_self {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    deltaMatDeriv a omega t i i = (2 * omega i) * Real.sin (2 * omega i * t) := by simp
theorem deltaMatDeriv_apply_of_ne {n : ℕ} (a omega : Fin n → ℝ) (t : ℝ) {i j : Fin n}
    (hij : i ≠ j) : deltaMatDeriv a omega t i j = (a j / a i) *
      ((omega i + omega j) * Real.sin ((omega i + omega j) * t) -
        (omega i - omega j) * Real.sin ((omega i - omega j) * t)) := by simp [hij]

/-- Entrywise time derivative of `deltaMat`. -/
theorem hasDerivAt_deltaMat_apply {n : ℕ} (a omega : Fin n → ℝ) (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ deltaMat a omega s i j) (deltaMatDeriv a omega t i j) t := by
  by_cases hij : i = j
  · subst hij; simp only [deltaMat_apply, ↓reduceIte, deltaMatDeriv_apply]
    exact (((Real.hasDerivAt_cos (2 * omega i * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * omega i))).neg).congr_deriv (by ring)
  · simp only [deltaMat_apply, hij, ↓reduceIte, deltaMatDeriv_apply]
    exact ((((Real.hasDerivAt_cos ((omega i - omega j) * t)).comp t ((hasDerivAt_id t).const_mul
      (omega i - omega j))).sub ((Real.hasDerivAt_cos ((omega i + omega j) * t)).comp t
      ((hasDerivAt_id t).const_mul (omega i + omega j)))).const_mul (a j / a i)).congr_deriv
      (by ring)

private lemma hasDerivAt_deltaMat_mul_toEuclideanLin_app {n : ℕ} (a omega : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (deltaMat a omega s * H).toEuclideanLin (v s))
      ((deltaMatDeriv a omega t * H).toEuclideanLin (v t) +
        (deltaMat a omega t * H).toEuclideanLin v') t := by
  rw [show (fun s ↦ (deltaMat a omega s * H).toEuclideanLin (v s)) = fun s ↦ WithLp.toLp 2
      fun i ↦ ∑ j, (∑ l, deltaMat a omega s i l * H l j) * v s j by ext s i; simp
      [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply], show (deltaMatDeriv a
      omega t * H).toEuclideanLin (v t) + (deltaMat a omega t * H).toEuclideanLin v' = WithLp.toLp 2
      fun i ↦ ∑ j, ((∑ l, deltaMatDeriv a omega t i l * H l j) * v t j + (∑ l, deltaMat a omega t
      i l * H l j) * v' j) by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_add_distrib]]
  exact hasDerivAt_toLp_euclidean fun i ↦ HasDerivAt.fun_sum fun j _ ↦
    (HasDerivAt.fun_sum fun l _ ↦ (hasDerivAt_deltaMat_apply a omega i l t).mul_const
      (H l j)).mul (hasDerivAt_proj_euclidean j hv)

/-- Time derivative of `s ↦ (deltaMat a omega s * H).toEuclideanLin v` for a constant vector `v`. -/
theorem hasDerivAt_deltaMat_mul_toEuclideanLin {n : ℕ} (a omega : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ (deltaMat a omega s * H).toEuclideanLin v)
      ((deltaMatDeriv a omega t * H).toEuclideanLin v) t := by
  simpa only [map_zero, add_zero] using
    hasDerivAt_deltaMat_mul_toEuclideanLin_app a omega H (hasDerivAt_const t v)

private lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Exact outer-product decomposition $M(t) S(t)^\top = I + \Delta(t)$ when all dither
amplitudes $a_i$ are nonzero. -/
theorem vecMulVec_demodM_ditherS {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (omega : Fin n → ℝ) (t : ℝ) :
    Matrix.vecMulVec (demodM a omega t).ofLp (ditherS a omega t).ofLp = 1 + deltaMat a omega t := by
  ext i j; rw [Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.one_apply, deltaMat_apply,
    demodM_apply, ditherS_apply]
  by_cases hij : i = j
  · subst hij; have hsin := two_mul_sin_mul_sin (omega i * t) (omega i * t)
    rw [sub_self, Real.cos_zero, show omega i * t + omega i * t = 2 * omega i * t by ring] at hsin
    simp only [↓reduceIte]; rw [show 2 / a i * Real.sin (omega i * t) * (a i * Real.sin (omega i *
      t)) = (2 * Real.sin (omega i * t) * Real.sin (omega i * t)) * (a i / a i) by ring, hsin,
      div_self (ha i)]; ring
  · have hsin := two_mul_sin_mul_sin (omega i * t) (omega j * t)
    simp only [hij, ↓reduceIte, zero_add, ← sub_mul, ← add_mul] at hsin ⊢; rw [← hsin]; ring

/-- Exact decomposition $\Omega(t) = H + \Delta(t) H$ when all $a_i \neq 0$. -/
theorem omegaMat_eq_add_deltaMat_mul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (omega : Fin n → ℝ) (t : ℝ) :
    omegaMat H a omega t = H + deltaMat a omega t * H := by
  rw [omegaMat_apply, vecMulVec_demodM_ditherS ha omega t, add_mul, one_mul]

private lemma inner_toEuclideanLin_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪x, H.toEuclideanLin y⟫_ℝ = ⟪y, H.toEuclideanLin x⟫_ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hH) x y).symm.trans (real_inner_comm _ _)

private lemma quadMap_add_ditherS {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (qStar : ℝ) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) (t : ℝ) :
    quadMap qStar thetaStar H (thetaHat + ditherS a omega t) = qStar + (1 / 2 : ℝ) *
        ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ +
      ⟪ditherS a omega t, H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪ditherS a omega t, H.toEuclideanLin (ditherS a omega t)⟫_ℝ := by
  rw [quadMap_apply, show thetaHat + ditherS a omega t - thetaStar =
      thetaTilde thetaHat thetaStar + ditherS a omega t by rw [thetaTilde_apply]; abel,
    map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanLin_symm hH (thetaTilde thetaHat thetaStar) (ditherS a omega t)]; ring

/-- Exact expansion of the gradient estimate $\hat{G}(t)$ when the Hessian $H$ is symmetric. -/
theorem gradEst_eq_expand {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (qStar : ℝ) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) (t : ℝ) :
    gradEst qStar thetaStar H thetaHat a omega t = qStar • demodM a omega t +
      ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin (thetaTilde thetaHat
        thetaStar)⟫_ℝ) • demodM a omega t + (Matrix.vecMulVec (demodM a omega t).ofLp
        (ditherS a omega t).ofLp * H).toEuclideanLin (thetaTilde thetaHat thetaStar) + (1 / 2 : ℝ) •
        (Matrix.vecMulVec (demodM a omega t).ofLp (ditherS a omega t).ofLp * H).toEuclideanLin
          (ditherS a omega t) := by
  rw [gradEst_apply, quadMap_add_ditherS hH, add_smul, add_smul, add_smul,
    ← omegaMat_apply H a omega t, omegaMat_toEuclideanLin, show ((1 / 2 : ℝ) * ⟪ditherS a omega t,
      H.toEuclideanLin (ditherS a omega t)⟫_ℝ) • demodM a omega t = (1 / 2 : ℝ) •
      (omegaMat H a omega t).toEuclideanLin (ditherS a omega t) by rw [omegaMat_toEuclideanLin,
      smul_smul], omegaMat_apply]

/-- Gradient estimate expansion expressed in terms of `omegaMat`. -/
theorem gradEst_eq_omegaMat {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (qStar : ℝ) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) (t : ℝ) :
    gradEst qStar thetaStar H thetaHat a omega t = qStar • demodM a omega t +
      ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin (thetaTilde thetaHat
        thetaStar)⟫_ℝ) • demodM a omega t + (omegaMat H a omega t).toEuclideanLin
        (thetaTilde thetaHat thetaStar) + (1 / 2 : ℝ) • (omegaMat H a omega t).toEuclideanLin
        (ditherS a omega t) := by
  simpa only [omegaMat_apply] using gradEst_eq_expand hH qStar thetaStar thetaHat a omega t

/-- Gradient estimate decomposition using $\Omega(t) = H + \Delta(t) H$ for $a_i \neq 0$. -/
theorem gradEst_eq_deltaMat {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (qStar : ℝ) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n))
    (omega : Fin n → ℝ) (t : ℝ) :
    gradEst qStar thetaStar H thetaHat a omega t = qStar • demodM a omega t +
      ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin (thetaTilde thetaHat
        thetaStar)⟫_ℝ) • demodM a omega t + H.toEuclideanLin (thetaTilde thetaHat thetaStar) +
      (deltaMat a omega t * H).toEuclideanLin (thetaTilde thetaHat thetaStar) +
      (1 / 2 : ℝ) • H.toEuclideanLin (ditherS a omega t) +
      (1 / 2 : ℝ) • (deltaMat a omega t * H).toEuclideanLin (ditherS a omega t) := by
  rw [gradEst_eq_omegaMat hH, omegaMat_eq_add_deltaMat_mul H ha, map_add]
  simp only [LinearMap.add_apply, smul_add]; abel

/-- Remainder signal $\varsigma(t)$ in the time-derivative expansion
$\dot{\hat{G}}(t) = H u(t) + \Delta(t) H u(t) + \varsigma(t)$. -/
noncomputable def gradEstRemainder {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat u : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  qStar • demodMDeriv a omega t + (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde thetaHat
    thetaStar) + (1 / 2 : ℝ) • H.toEuclideanLin (ditherSDeriv a omega t) + (1 / 2 : ℝ) •
    (deltaMatDeriv a omega t * H).toEuclideanLin (ditherS a omega t) + (1 / 2 : ℝ) • (deltaMat a
    omega t * H).toEuclideanLin (ditherSDeriv a omega t) + ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat
    thetaStar, H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ) • demodMDeriv a omega t +
    ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin u⟫_ℝ • demodM a omega t
theorem gradEstRemainder_def {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat u : EuclideanSpace ℝ (Fin n))
    (a omega : Fin n → ℝ) : gradEstRemainder qStar thetaStar H thetaHat u a omega = fun t ↦
      qStar • demodMDeriv a omega t + (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde
        thetaHat thetaStar) + (1 / 2 : ℝ) • H.toEuclideanLin (ditherSDeriv a omega t) +
        (1 / 2 : ℝ) • (deltaMatDeriv a omega t * H).toEuclideanLin (ditherS a omega t) +
        (1 / 2 : ℝ) • (deltaMat a omega t * H).toEuclideanLin (ditherSDeriv a omega t) +
        ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin (thetaTilde thetaHat
          thetaStar)⟫_ℝ) • demodMDeriv a omega t +
        ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin u⟫_ℝ • demodM a omega t := rfl
@[simp, grind =] theorem gradEstRemainder_apply {n : ℕ} (qStar : ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (thetaHat u : EuclideanSpace ℝ (Fin n)) (a omega : Fin n → ℝ) (t : ℝ) :
    gradEstRemainder qStar thetaStar H thetaHat u a omega t = qStar • demodMDeriv a omega t +
      (deltaMatDeriv a omega t * H).toEuclideanLin (thetaTilde thetaHat thetaStar) + (1 / 2 : ℝ) •
      H.toEuclideanLin (ditherSDeriv a omega t) + (1 / 2 : ℝ) • (deltaMatDeriv a omega t *
      H).toEuclideanLin (ditherS a omega t) + (1 / 2 : ℝ) • (deltaMat a omega t *
      H).toEuclideanLin (ditherSDeriv a omega t) + ((1 / 2 : ℝ) * ⟪thetaTilde thetaHat thetaStar,
      H.toEuclideanLin (thetaTilde thetaHat thetaStar)⟫_ℝ) • demodMDeriv a omega t +
      ⟪thetaTilde thetaHat thetaStar, H.toEuclideanLin u⟫_ℝ • demodM a omega t := rfl

/-- Exact time-derivative identity for `gradEst` along any differentiable estimate trajectory
`thetaHat` with `HasDerivAt thetaHat u t`. -/
theorem hasDerivAt_gradEst {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n)}
    (omega : Fin n → ℝ) {t : ℝ} (htheta : HasDerivAt thetaHat u t) :
    HasDerivAt (fun s ↦ gradEst qStar thetaStar H (thetaHat s) a omega s) (H.toEuclideanLin u +
      (deltaMat a omega t * H).toEuclideanLin u +
      gradEstRemainder qStar thetaStar H (thetaHat t) u a omega t) t := by
  simp_rw [gradEst_eq_deltaMat hH ha]
  have htilde : HasDerivAt (fun s ↦ thetaTilde (thetaHat s) thetaStar) u t := by
    simpa only [thetaTilde_apply] using htheta.sub_const thetaStar
  have hM := hasDerivAt_demodM a omega t; have hS := hasDerivAt_ditherS a omega t
  have hHtilde := hasDerivAt_toEuclideanLin H htilde
  have hquad : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪thetaTilde (thetaHat s) thetaStar,
      H.toEuclideanLin (thetaTilde (thetaHat s) thetaStar)⟫_ℝ)
      ⟪thetaTilde (thetaHat t) thetaStar, H.toEuclideanLin u⟫_ℝ t :=
    ((htilde.inner ℝ hHtilde).const_mul (1 / 2 : ℝ)).congr_deriv
      (by rw [inner_toEuclideanLin_symm hH u (thetaTilde (thetaHat t) thetaStar)]; ring)
  exact (((((hM.const_smul qStar).add (hquad.smul hM)).add hHtilde).add
    (hasDerivAt_deltaMat_mul_toEuclideanLin_app a omega H htilde)).add
    ((hasDerivAt_toEuclideanLin H hS).const_smul (1 / 2 : ℝ)) |>.add
    ((hasDerivAt_deltaMat_mul_toEuclideanLin_app a omega H hS).const_smul (1 / 2 : ℝ))).congr_deriv
    (by simp only [gradEstRemainder_apply, smul_add]; abel)

end GradientEstimateDecomposition

/-! ### 4. Non-Resonant Integer Frequencies and Periodic Averaging -/

section PeriodicAveraging

/-- Non-resonant integer frequency condition for $\omega_i = k_i \omega$: every $k_i > 0$,
distinct indices have distinct multipliers, no multiplier equals the sum of two multipliers, and
no multiplier equals the difference of two multipliers. -/
def IsNonResonantFreqs {n : ℕ} (k : Fin n → ℕ) : Prop := (∀ i, 0 < k i) ∧
  (∀ i j, i ≠ j → k i ≠ k j) ∧ (∀ i j l, k i ≠ k j + k l) ∧
  (∀ i j l, (k i : ℤ) ≠ (k j : ℤ) - (k l : ℤ))
theorem isNonResonantFreqs_def {n : ℕ} : (IsNonResonantFreqs : (Fin n → ℕ) → Prop) = fun k ↦
    (∀ i, 0 < k i) ∧ (∀ i j, i ≠ j → k i ≠ k j) ∧ (∀ i j l, k i ≠ k j + k l) ∧
    (∀ i j l, (k i : ℤ) ≠ (k j : ℤ) - (k l : ℤ)) := rfl
@[simp, grind =] theorem isNonResonantFreqs_iff {n : ℕ} (k : Fin n → ℕ) : IsNonResonantFreqs k ↔
    (∀ i, 0 < k i) ∧ (∀ i j, i ≠ j → k i ≠ k j) ∧ (∀ i j l, k i ≠ k j + k l) ∧
    (∀ i j l, (k i : ℤ) ≠ (k j : ℤ) - (k l : ℤ)) := Iff.rfl

private lemma three_pow_mod_two (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with | zero => norm_num | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

/-- General non-vacuity witness for every dimension $n$: odd powers of three $k_i = 3^i$ satisfy
`IsNonResonantFreqs`. -/
theorem isNonResonantFreqs_pow_three (n : ℕ) :
    IsNonResonantFreqs (fun i : Fin n ↦ 3 ^ (i : ℕ)) := by
  refine ⟨fun i ↦ pow_pos (by norm_num) i, fun i j hij h ↦ hij
    (Fin.ext (Nat.pow_right_injective (by norm_num : 1 < 3) h)), fun i j l h ↦ ?_,
    fun i j l h ↦ ?_⟩
  · have hm := congrArg (· % 2) h; dsimp only at hm
    rw [three_pow_mod_two, Nat.add_mod, three_pow_mod_two, three_pow_mod_two] at hm; omega
  · have hm := congrArg (· % 2)
      (show 3 ^ (i : ℕ) + 3 ^ (l : ℕ) = 3 ^ (j : ℕ) by dsimp only at h; omega)
    rw [Nat.add_mod, three_pow_mod_two, three_pow_mod_two, three_pow_mod_two] at hm; omega

/-- Concrete non-resonant frequency witness `![1, 7]` corresponding to $\omega_1 = 10$ rad/s and
$\omega_2 = 70$ rad/s with base frequency $\omega = 10$ rad/s. -/
theorem isNonResonantFreqs_one_seven : IsNonResonantFreqs ![1, 7] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma periodAverage_sin_int {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {m : ℤ} (hm : m ≠ 0) :
    Dynamics.periodAverage T (fun t ↦ Real.sin ((m : ℝ) * omega * t)) = 0 := by
  rw [show (fun t ↦ Real.sin ((m : ℝ) * omega * t)) = fun t ↦ Real.sin ((m : ℝ) * (omega * t))
      from funext fun _ ↦ by ring_nf, Dynamics.periodAverage_comp_mul_eq_phaseAverage hω hT
      (fun θ ↦ Real.sin ((m : ℝ) * θ)), ODE.phaseAverage_sin_int_mul hm]

private lemma periodAverage_cos_int {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {m : ℤ} (hm : m ≠ 0) :
    Dynamics.periodAverage T (fun t ↦ Real.cos ((m : ℝ) * omega * t)) = 0 := by
  rw [show (fun t ↦ Real.cos ((m : ℝ) * omega * t)) = fun t ↦ Real.cos ((m : ℝ) * (omega * t))
      from funext fun _ ↦ by ring_nf, Dynamics.periodAverage_comp_mul_eq_phaseAverage hω hT
      (fun θ ↦ Real.cos ((m : ℝ) * θ)), ODE.phaseAverage_cos_int_mul hm]

private lemma periodAverage_const_mul_eq_zero {T : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : Dynamics.periodAverage T f = 0) : Dynamics.periodAverage T (fun t ↦ c * f t) = 0 := by
  rw [Dynamics.periodAverage_smul, hf, mul_zero]

private lemma periodAverage_add_eq_zero {T : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : Dynamics.periodAverage T f = 0)
    (hg0 : Dynamics.periodAverage T g = 0) :
    Dynamics.periodAverage T (fun t ↦ f t + g t) = 0 := by
  rw [Dynamics.periodAverage_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), hf0, hg0,
    add_zero]

private lemma periodAverage_sum_eq_zero {ι : Type*} {T : ℝ} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hc : ∀ l ∈ s, Continuous (f l)) (h0 : ∀ l ∈ s, Dynamics.periodAverage T (f l) = 0) :
    Dynamics.periodAverage T (fun t ↦ ∑ l ∈ s, f l t) = 0 :=
  (Dynamics.periodAverage_sum fun l hl ↦ (hc l hl).intervalIntegrable _ _).trans
    (Finset.sum_eq_zero h0)

/-- Periodicity of `ditherS a (fun r ↦ (k r : ℝ) * omega)` with period $2\pi / \omega$ for
integer frequency multipliers `k` and nonzero $\omega$. -/
theorem periodic_ditherS {n : ℕ} (a : Fin n → ℝ) (k : Fin n → ℕ) {omega : ℝ}
    (hω : omega ≠ 0) :
    Function.Periodic (ditherS a (fun r ↦ (k r : ℝ) * omega)) (2 * Real.pi / omega) := by
  intro t; ext j
  simp only [ditherS_apply]
  have harg : (k j : ℝ) * omega * (t + 2 * Real.pi / omega) =
      (k j : ℝ) * omega * t + ((k j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_natCast]; field_simp [hω]
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Periodicity of `demodM a (fun r ↦ (k r : ℝ) * omega)` with period $2\pi / \omega$ for
integer frequency multipliers `k` and nonzero $\omega$. -/
theorem periodic_demodM {n : ℕ} (a : Fin n → ℝ) (k : Fin n → ℕ) {omega : ℝ} (hω : omega ≠ 0) :
    Function.Periodic (demodM a (fun r ↦ (k r : ℝ) * omega)) (2 * Real.pi / omega) := by
  intro t; ext j
  simp only [demodM_apply]
  have harg : (k j : ℝ) * omega * (t + 2 * Real.pi / omega) =
      (k j : ℝ) * omega * t + ((k j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_natCast]; field_simp [hω]
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Periodicity of `gradEst` at fixed $\hat{\theta}$ with period $2\pi / \omega$ for integer
frequency multipliers `k` and nonzero $\omega$. -/
theorem periodic_gradEst {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ)
    (k : Fin n → ℕ) {omega : ℝ} (hω : omega ≠ 0) :
    Function.Periodic (gradEst qStar thetaStar H thetaHat a (fun r ↦ (k r : ℝ) * omega))
      (2 * Real.pi / omega) := fun t ↦ by
  simp only [gradEst_apply, periodic_ditherS a k hω t, periodic_demodM a k hω t]

/-- The period average of every coordinate of `ditherS` over $[0, T]$ vanishes. -/
theorem periodAverage_ditherS {n : ℕ} {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k : Fin n → ℕ} (hk : IsNonResonantFreqs k) (a : Fin n → ℝ) (i : Fin n) :
    Dynamics.periodAverage T (fun t ↦ ditherS a (fun r ↦ (k r : ℝ) * omega) t i) = 0 := by
  simpa only [ditherS_apply, Int.cast_natCast] using periodAverage_const_mul_eq_zero (a i)
    (periodAverage_sin_int hω hT (Int.natCast_ne_zero.mpr (hk.1 i).ne'))

/-- The period average of every coordinate of `ditherSDeriv` over $[0, T]$ vanishes. -/
theorem periodAverage_ditherSDeriv {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (a : Fin n → ℝ) (i : Fin n) : Dynamics.periodAverage T
      (fun t ↦ ditherSDeriv a (fun r ↦ (k r : ℝ) * omega) t i) = 0 := by
  simpa only [ditherSDeriv_apply, Int.cast_natCast] using periodAverage_const_mul_eq_zero _
    (periodAverage_cos_int hω hT (Int.natCast_ne_zero.mpr (hk.1 i).ne'))

/-- The period average of every coordinate of `demodM` over $[0, T]$ vanishes. -/
theorem periodAverage_demodM {n : ℕ} {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k : Fin n → ℕ} (hk : IsNonResonantFreqs k) (a : Fin n → ℝ) (i : Fin n) :
    Dynamics.periodAverage T (fun t ↦ demodM a (fun r ↦ (k r : ℝ) * omega) t i) = 0 := by
  simpa only [demodM_apply, Int.cast_natCast] using periodAverage_const_mul_eq_zero (2 / a i)
    (periodAverage_sin_int hω hT (Int.natCast_ne_zero.mpr (hk.1 i).ne'))

/-- The period average of every coordinate of `demodMDeriv` over $[0, T]$ vanishes. -/
theorem periodAverage_demodMDeriv {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (a : Fin n → ℝ) (i : Fin n) : Dynamics.periodAverage T
      (fun t ↦ demodMDeriv a (fun r ↦ (k r : ℝ) * omega) t i) = 0 := by
  simpa only [demodMDeriv_apply, Int.cast_natCast] using periodAverage_const_mul_eq_zero _
    (periodAverage_cos_int hω hT (Int.natCast_ne_zero.mpr (hk.1 i).ne'))

/-- Every entry of the oscillation matrix `deltaMat` has zero period average over $[0, T]$. -/
theorem periodAverage_deltaMat {n : ℕ} {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k : Fin n → ℕ} (hk : IsNonResonantFreqs k) (a : Fin n → ℝ) (i j : Fin n) :
    Dynamics.periodAverage T (fun t ↦ deltaMat a (fun r ↦ (k r : ℝ) * omega) t i j) = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [show (fun t ↦ deltaMat a (fun r ↦ (k r : ℝ) * omega) t i i) = fun t ↦ (-1 : ℝ) *
        Real.cos (((2 * (k i : ℤ) : ℤ) : ℝ) * omega * t) from funext fun t ↦ by
        rw [deltaMat_apply_self, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, neg_one_mul]
        congr 2; ring]
    exact periodAverage_const_mul_eq_zero (-1) (periodAverage_cos_int hω hT
      (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr (hk.1 i).ne')))
  · have hne : (k i : ℤ) - k j ≠ 0 := fun h ↦ hk.2.1 i j hij (Int.ofNat.inj (sub_eq_zero.mp h))
    have hpos : (k i : ℤ) + k j ≠ 0 := by have := hk.1 i; have := hk.1 j; omega
    rw [show (fun t ↦ deltaMat a (fun r ↦ (k r : ℝ) * omega) t i j) = fun t ↦ (a j / a i) *
        (Real.cos ((((k i : ℤ) - k j : ℤ) : ℝ) * omega * t) - Real.cos ((((k i : ℤ) + k j : ℤ) :
          ℝ) * omega * t)) from funext fun t ↦ by
          rw [deltaMat_apply_of_ne _ _ _ hij, Int.cast_sub, Int.cast_add, Int.cast_natCast,
            Int.cast_natCast]; congr 2 <;> congr 1 <;> ring]
    exact periodAverage_const_mul_eq_zero _ <| by
      rw [Dynamics.periodAverage_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), periodAverage_cos_int hω hT hne,
        periodAverage_cos_int hω hT hpos, sub_zero]

/-- Every entry of `deltaMatDeriv` has zero period average over $[0, T]$. -/
theorem periodAverage_deltaMatDeriv {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (a : Fin n → ℝ) (i j : Fin n) :
    Dynamics.periodAverage T (fun t ↦ deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t i j) = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [show (fun t ↦ deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t i i) = fun t ↦ (2 *
        ((k i : ℝ) * omega)) * Real.sin (((2 * (k i : ℤ) : ℤ) : ℝ) * omega * t) from funext fun
        t ↦ by rw [deltaMatDeriv_apply_self, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
               congr 2; ring]
    exact periodAverage_const_mul_eq_zero _ (periodAverage_sin_int hω hT
      (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr (hk.1 i).ne')))
  · have hne : (k i : ℤ) - k j ≠ 0 := fun h ↦ hk.2.1 i j hij (Int.ofNat.inj (sub_eq_zero.mp h))
    have hpos : (k i : ℤ) + k j ≠ 0 := by have := hk.1 i; have := hk.1 j; omega
    rw [show (fun t ↦ deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t i j) = fun t ↦ (a j / a i) *
        (((k i : ℝ) * omega + k j * omega) * Real.sin ((((k i : ℤ) + k j : ℤ) : ℝ) * omega * t) -
          ((k i : ℝ) * omega - k j * omega) * Real.sin ((((k i : ℤ) - k j : ℤ) : ℝ) * omega * t))
        from funext fun t ↦ by rw [deltaMatDeriv_apply_of_ne _ _ _ hij, Int.cast_sub, Int.cast_add,
          Int.cast_natCast, Int.cast_natCast]; congr 2 <;> congr 1 <;> congr 1 <;> ring]
    exact periodAverage_const_mul_eq_zero _ <| by
      rw [Dynamics.periodAverage_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        periodAverage_const_mul_eq_zero _ (periodAverage_sin_int hω hT hpos),
        periodAverage_const_mul_eq_zero _ (periodAverage_sin_int hω hT hne), sub_zero]

private lemma continuous_deltaMatDeriv_mul_entry {n : ℕ} (a omega : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Continuous (fun t ↦ (deltaMatDeriv a omega t * H) i j) :=
  continuous_finsetSum Finset.univ fun l _ ↦ (by simp only [deltaMatDeriv_apply]; split_ifs <;>
    fun_prop : Continuous fun t ↦ deltaMatDeriv a omega t i l).mul continuous_const

/-- The period average of $\Omega(t)$ over $[0, T]$ equals the Hessian matrix $H$ entrywise. -/
theorem periodAverage_omegaMat {n : ℕ} {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k : Fin n → ℕ} (hk : IsNonResonantFreqs k) (H : Matrix (Fin n) (Fin n) ℝ) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (i j : Fin n) :
    Dynamics.periodAverage T (fun t ↦ omegaMat H a (fun r ↦ (k r : ℝ) * omega) t i j) = H i j := by
  have hT_ne : T ≠ 0 := (hT ▸ div_pos Real.two_pi_pos hω).ne'
  have hcm : Continuous (fun t ↦ (deltaMat a (fun r ↦ (k r : ℝ) * omega) t * H) i j) :=
    continuous_finsetSum Finset.univ fun l _ ↦ (by simp only [deltaMat_apply]; split_ifs <;>
      fun_prop : Continuous (fun t ↦ deltaMat a (fun r ↦ (k r : ℝ) * omega) t i l)).mul
      continuous_const
  have hdm : Dynamics.periodAverage T
      (fun t ↦ (deltaMat a (fun r ↦ (k r : ℝ) * omega) t * H) i j) = 0 := by
    rw [show (fun t ↦ (deltaMat a (fun r ↦ (k r : ℝ) * omega) t * H) i j) = fun t ↦ ∑ l,
        H l j * deltaMat a (fun r ↦ (k r : ℝ) * omega) t i l from funext fun t ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _]
    exact periodAverage_sum_eq_zero (fun l _ ↦ continuous_const.mul
        (by simp only [deltaMat_apply]; split_ifs <;> fun_prop))
      fun l _ ↦ periodAverage_const_mul_eq_zero _ (periodAverage_deltaMat hω hT hk a i l)
  rw [show (fun t ↦ omegaMat H a (fun r ↦ (k r : ℝ) * omega) t i j) = fun t ↦ H i j +
      (deltaMat a (fun r ↦ (k r : ℝ) * omega) t * H) i j from funext fun t ↦ by
      rw [omegaMat_eq_add_deltaMat_mul H ha, Matrix.add_apply], Dynamics.periodAverage_add
      (continuous_const.intervalIntegrable 0 T) (hcm.intervalIntegrable 0 T),
    Dynamics.periodAverage_const hT_ne, hdm, add_zero]

/-- The period average of $\dot{\Omega}(t) = \dot{\Delta}(t) H$ vanishes entrywise. -/
theorem periodAverage_omegaMatDeriv {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (H : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (i j : Fin n) : Dynamics.periodAverage T
      (fun t ↦ (deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H) i j) = 0 := by
  rw [show (fun t ↦ (deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H) i j) = fun t ↦ ∑ l,
      H l j * deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t i l from funext fun t ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _]
  exact periodAverage_sum_eq_zero (fun l _ ↦ continuous_const.mul
      (by simp only [deltaMatDeriv_apply]; split_ifs <;> fun_prop))
    fun l _ ↦ periodAverage_const_mul_eq_zero _ (periodAverage_deltaMatDeriv hω hT hk a i l)

private lemma four_mul_sin_mul_sin_mul_sin (x y z : ℝ) :
    4 * Real.sin x * Real.sin y * Real.sin z = Real.sin (x + y - z) + Real.sin (y + z - x) +
      Real.sin (z + x - y) - Real.sin (x + y + z) := by
  rw [show 4 * Real.sin x * Real.sin y * Real.sin z = 2 * (Real.cos (x - y) - Real.cos (x + y)) *
      Real.sin z by rw [← two_mul_sin_mul_sin x y]; ring,
    show z + x - y = (x - y) + z by ring, show y + z - x = -((x - y) - z) by ring,
    Real.sin_add (x - y) z, Real.sin_neg, Real.sin_sub (x - y) z, Real.sin_add (x + y) z,
    Real.sin_sub (x + y) z]; ring

private lemma periodAverage_triple_sin {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k₁ k₂ k₃ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (h₁ : k₁ ≠ k₂ + k₃)
    (h₂ : k₂ ≠ k₃ + k₁) (h₃ : k₃ ≠ k₁ + k₂) : Dynamics.periodAverage T (fun t ↦
      Real.sin ((k₁ : ℝ) * omega * t) * Real.sin ((k₂ : ℝ) * omega * t) *
        Real.sin ((k₃ : ℝ) * omega * t)) = 0 := by
  let m₁ : ℤ := k₁ + k₂ - k₃; let m₂ : ℤ := k₂ + k₃ - k₁
  let m₃ : ℤ := k₃ + k₁ - k₂; let m₄ : ℤ := k₁ + k₂ + k₃
  have hm₁ : m₁ ≠ 0 := fun h ↦ h₃ (by omega); have hm₂ : m₂ ≠ 0 := fun h ↦ h₁ (by omega)
  have hm₃ : m₃ ≠ 0 := fun h ↦ h₂ (by omega); have hm₄ : m₄ ≠ 0 := by omega
  rw [show (fun t ↦ Real.sin ((k₁ : ℝ) * omega * t) * Real.sin ((k₂ : ℝ) * omega * t) *
      Real.sin ((k₃ : ℝ) * omega * t)) = fun t ↦ (1 / 4 : ℝ) * ((Real.sin ((m₁ : ℝ) * omega * t) +
        Real.sin ((m₂ : ℝ) * omega * t) + Real.sin ((m₃ : ℝ) * omega * t)) -
        Real.sin ((m₄ : ℝ) * omega * t)) from funext fun t ↦ by
      have ht := four_mul_sin_mul_sin_mul_sin ((k₁ : ℝ) * omega * t) ((k₂ : ℝ) * omega * t)
        ((k₃ : ℝ) * omega * t)
      simp only [m₁, m₂, m₃, m₄, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul,
        sub_mul] at ht ⊢; linarith]
  exact periodAverage_const_mul_eq_zero _ <| by
    rw [Dynamics.periodAverage_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      periodAverage_add_eq_zero (by fun_prop) (by fun_prop) (periodAverage_add_eq_zero
        (by fun_prop) (by fun_prop) (periodAverage_sin_int hω hT hm₁)
        (periodAverage_sin_int hω hT hm₂)) (periodAverage_sin_int hω hT hm₃),
      periodAverage_sin_int hω hT hm₄, sub_zero]

/-- Non-resonance cancels every triple-sine product in $\Omega(t) S(t)$, giving zero period
average over $[0, T]$. -/
theorem periodAverage_omegaMat_mulVec_ditherS {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (H : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (i : Fin n) : Dynamics.periodAverage T
      (fun t ↦ (omegaMat H a (fun r ↦ (k r : ℝ) * omega) t *ᵥ
        (ditherS a (fun r ↦ (k r : ℝ) * omega) t).ofLp) i) = 0 := by
  rw [show (fun t ↦ (omegaMat H a (fun r ↦ (k r : ℝ) * omega) t *ᵥ (ditherS a (fun r ↦
      (k r : ℝ) * omega) t).ofLp) i) = fun t ↦ ∑ l, ∑ j, ((2 / a i) * a j * a l * H j l) *
      (Real.sin ((k i : ℝ) * omega * t) * Real.sin ((k j : ℝ) * omega * t) *
        Real.sin ((k l : ℝ) * omega * t)) from funext fun t ↦ by
      simp only [omegaMat_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.vecMulVec_apply, demodM_apply, ditherS_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  exact periodAverage_sum_eq_zero (fun l _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop)
    fun l _ ↦ periodAverage_sum_eq_zero (fun j _ ↦ by fun_prop) fun j _ ↦
      periodAverage_const_mul_eq_zero _ (periodAverage_triple_sin hω hT (hk.1 i) (hk.1 j) (hk.1 l)
        (hk.2.2.1 i j l) (hk.2.2.1 j l i) (hk.2.2.1 l i j))

/-- Euclidean linear-map version of `periodAverage_omegaMat_mulVec_ditherS`. -/
theorem periodAverage_omegaMat_toEuclideanLin_ditherS {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (H : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (i : Fin n) :
    Dynamics.periodAverage T (fun t ↦ ((omegaMat H a (fun r ↦ (k r : ℝ) * omega) t).toEuclideanLin
        (ditherS a (fun r ↦ (k r : ℝ) * omega) t)) i) = 0 :=
  periodAverage_omegaMat_mulVec_ditherS hω hT hk H a i

private lemma continuous_omegaMat_entry {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (a omega : Fin n → ℝ) (i j : Fin n) : Continuous (fun t ↦ omegaMat H a omega t i j) := by
  simp only [omegaMat_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, demodM_apply, ditherS_apply]
  exact continuous_finsetSum Finset.univ fun l _ ↦ by fun_prop

/-- Exact single-period average of the gradient estimate $\hat{G}(t)$ at constant $\hat{\theta}$:
$(1/T) \int_0^T \hat{G}(t)\,dt = H(\hat{\theta} - \theta^*)$. -/
theorem periodAverage_gradEst {n : ℕ} {omega T : ℝ} (hω : 0 < omega) (hT : T = 2 * Real.pi / omega)
    {k : Fin n → ℕ} (hk : IsNonResonantFreqs k) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (qStar : ℝ) (thetaStar thetaHat : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (i : Fin n) : Dynamics.periodAverage T
      (fun t ↦ gradEst qStar thetaStar H thetaHat a (fun r ↦ (k r : ℝ) * omega) t i) =
      (H.toEuclideanLin (thetaHat - thetaStar)) i := by
  let omega' : Fin n → ℝ := fun r ↦ (k r : ℝ) * omega; let ϑ := thetaTilde thetaHat thetaStar
  let c : ℝ := (1 / 2 : ℝ) * ⟪ϑ, H.toEuclideanLin ϑ⟫_ℝ
  let t1 : ℝ → ℝ := fun t ↦ ((omegaMat H a omega' t).toEuclideanLin ϑ) i
  let t2 : ℝ → ℝ := fun t ↦ (qStar + c) * demodM a omega' t i
  let t3 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (omegaMat H a omega' t *ᵥ (ditherS a omega' t).ofLp) i
  have hc1 : Continuous t1 := by
    simp only [t1, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_omegaMat_entry H a omega' i j).mul continuous_const
  have hc2 : Continuous t2 := by simp only [t2, demodM_apply]; fun_prop
  have hc3 : Continuous t3 := by
    simp only [t3, Matrix.mulVec, dotProduct]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_omegaMat_entry H a omega' i j).mul (by simp only [ditherS_apply]; fun_prop))
  rw [show (fun t ↦ gradEst qStar thetaStar H thetaHat a omega' t i) = fun t ↦ (t1 t + t2 t) + t3 t
      from funext fun t ↦ by rw [gradEst_eq_omegaMat hH]; simp only [t1, t2, t3, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ϑ, c]; ring,
    Dynamics.periodAverage_add (f := fun t ↦ t1 t + t2 t) ((hc1.add hc2).intervalIntegrable 0 T)
      (hc3.intervalIntegrable 0 T),
    periodAverage_const_mul_eq_zero _ (periodAverage_omegaMat_mulVec_ditherS hω hT hk H a i),
    add_zero, Dynamics.periodAverage_add (f := t1) (hc1.intervalIntegrable 0 T)
      (hc2.intervalIntegrable 0 T),
    periodAverage_const_mul_eq_zero _ (periodAverage_demodM hω hT hk a i), add_zero, show t1 = fun
      t ↦ ∑ j, ϑ j * omegaMat H a omega' t i j from funext fun t ↦ by
      simp only [t1, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  refine (Dynamics.periodAverage_sum (f := fun j t ↦ ϑ j * omegaMat H a omega' t i j) fun j _ ↦
    (continuous_const.mul (continuous_omegaMat_entry H a omega' i j)).intervalIntegrable _ _).trans
    ?_
  simp only [Dynamics.periodAverage_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, ϑ, thetaTilde_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [periodAverage_omegaMat hω hT hk H ha, mul_comm]

private lemma periodAverage_deltaMatDeriv_mul_const {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (H : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Continuous (fun t ↦ ((deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H).toEuclideanLin v) i)
      ∧ Dynamics.periodAverage T (fun t ↦
        ((deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H).toEuclideanLin v) i) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_deltaMatDeriv_mul_entry a _ H i j).mul continuous_const
  · rw [show (fun t ↦ ((deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H).toEuclideanLin v) i) =
        fun t ↦ ∑ j, v j * (deltaMatDeriv a (fun r ↦ (k r : ℝ) * omega) t * H) i j from funext
        fun t ↦ by
          simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    exact periodAverage_sum_eq_zero (fun j _ ↦ continuous_const.mul
      (continuous_deltaMatDeriv_mul_entry a _ H i j)) fun j _ ↦
        periodAverage_const_mul_eq_zero _ (periodAverage_omegaMatDeriv hω hT hk H a i j)

/-- The remainder $\varsigma(t)$ in $\dot{\hat{G}}(t)$ has zero period average over $[0, T]$ for
every fixed $(\hat{\theta}, u)$. -/
theorem periodAverage_gradEstRemainder {n : ℕ} {omega T : ℝ} (hω : 0 < omega)
    (hT : T = 2 * Real.pi / omega) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    (qStar : ℝ) (thetaStar thetaHat u : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (i : Fin n) : Dynamics.periodAverage T (fun t ↦
      gradEstRemainder qStar thetaStar H thetaHat u a (fun r ↦ (k r : ℝ) * omega) t i) = 0 := by
  let omega' : Fin n → ℝ := fun r ↦ (k r : ℝ) * omega; let ϑ := thetaTilde thetaHat thetaStar
  let c₁ : ℝ := (1 / 2 : ℝ) * ⟪ϑ, H.toEuclideanLin ϑ⟫_ℝ; let c₂ : ℝ := ⟪ϑ, H.toEuclideanLin u⟫_ℝ
  let cross : ℝ → ℝ := fun t ↦ ((deltaMat a omega' t * H).toEuclideanLin (ditherS a omega' t)) i
  let dcross : ℝ → ℝ := fun t ↦ ((deltaMatDeriv a omega' t * H).toEuclideanLin (ditherS a omega'
    t)) i + ((deltaMat a omega' t * H).toEuclideanLin (ditherSDeriv a omega' t)) i
  have hc_dcross : Continuous dcross := by
    simp only [dcross, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_deltaMatDeriv_mul_entry a omega' H
      i j).mul (by simp only [ditherS_apply]; fun_prop)).add (continuous_finsetSum Finset.univ
      fun j _ ↦ (continuous_finsetSum Finset.univ fun l _ ↦
        (by simp only [deltaMat_apply]; split_ifs <;> fun_prop :
          Continuous fun t ↦ deltaMat a omega' t i l).mul continuous_const).mul
        (by simp only [ditherSDeriv_apply]; fun_prop))
  have hcross_avg : Dynamics.periodAverage T (fun t ↦ (1 / 2 : ℝ) * dcross t) = 0 := by
    have hint : ∫ t in (0 : ℝ)..T, dcross t = cross T - cross 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_proj_euclidean i
        (hasDerivAt_deltaMat_mul_toEuclideanLin_app a omega' H (hasDerivAt_ditherS a omega' t)))
        (hc_dcross.intervalIntegrable 0 T)
    have hST : ditherS a omega' T = 0 := by
      ext j; simp only [ditherS_apply, PiLp.zero_apply, omega', hT]
      rw [show (k j : ℝ) * omega * (2 * Real.pi / omega) = 0 + (k j : ℤ) * (2 * Real.pi) by
          rw [zero_add, Int.cast_natCast, mul_assoc, mul_div_cancel₀ _ hω.ne'],
        Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]
    exact periodAverage_const_mul_eq_zero _ <| by rw [Dynamics.periodAverage_def, hint, show cross
      T = 0 by simp [cross, hST], show cross 0 = 0 by simp [cross, show ditherS a omega' 0 = 0 by
      ext j; simp], sub_self, mul_zero]
  have hdmH := periodAverage_deltaMatDeriv_mul_const hω hT hk H a ϑ i
  have hHS : Continuous (fun t ↦ (1 / 2 : ℝ) * (H.toEuclideanLin (ditherSDeriv a omega' t)) i) ∧
      Dynamics.periodAverage T
        (fun t ↦ (1 / 2 : ℝ) * (H.toEuclideanLin (ditherSDeriv a omega' t)) i) = 0 := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        ditherSDeriv_apply]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ by fun_prop)
    · rw [show (fun t ↦ (1 / 2 : ℝ) * (H.toEuclideanLin (ditherSDeriv a omega' t)) i) = fun t ↦
          (1 / 2 : ℝ) * ∑ j, H i j * ditherSDeriv a omega' t j from funext fun t ↦ by
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact periodAverage_const_mul_eq_zero _ (periodAverage_sum_eq_zero (f := fun j t ↦ H i j *
        ditherSDeriv a omega' t j) (fun j _ ↦ continuous_const.mul
        (by simp only [ditherSDeriv_apply]; fun_prop)) fun j _ ↦ periodAverage_const_mul_eq_zero _
        (periodAverage_ditherSDeriv hω hT hk a j))
  have hc_md : Continuous (fun t ↦ demodMDeriv a omega' t i) := by
    simp only [demodMDeriv_apply]; fun_prop
  have hc_m : Continuous (fun t ↦ demodM a omega' t i) := by simp only [demodM_apply]; fun_prop
  rw [show (fun t ↦ gradEstRemainder qStar thetaStar H thetaHat u a omega' t i) = fun t ↦
      ((((qStar + c₁) * demodMDeriv a omega' t i + ((deltaMatDeriv a omega' t * H).toEuclideanLin ϑ)
        i) + (1 / 2 : ℝ) * (H.toEuclideanLin (ditherSDeriv a omega' t)) i) +
        (1 / 2 : ℝ) * dcross t) + c₂ * demodM a omega' t i from funext fun t ↦ by
      rw [gradEstRemainder_apply]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dcross,
        ϑ, c₁, c₂]; ring]
  exact periodAverage_add_eq_zero ((((continuous_const.mul hc_md).add hdmH.1).add hHS.1).add
    (continuous_const.mul hc_dcross)) (continuous_const.mul hc_m) (periodAverage_add_eq_zero
    (((continuous_const.mul hc_md).add hdmH.1).add hHS.1) (continuous_const.mul hc_dcross)
    (periodAverage_add_eq_zero ((continuous_const.mul hc_md).add hdmH.1) hHS.1
      (periodAverage_add_eq_zero (continuous_const.mul hc_md) hdmH.1
        (periodAverage_const_mul_eq_zero _ (periodAverage_demodMDeriv hω hT hk a i)) hdmH.2)
      hHS.2) hcross_avg) (periodAverage_const_mul_eq_zero _ (periodAverage_demodM hω hT hk a i))

end PeriodicAveraging

/-! ### 5. Polytopic Hessian Embedding -/

section PolytopicEmbedding

/-- Standard unit simplex $\Lambda = \{\alpha \in \mathbb{R}^N : \alpha_i \ge 0,\;
\sum_{i=1}^N \alpha_i = 1\}$. -/
def unitSimplex (N : ℕ) : Set (Fin N → ℝ) := {alpha | (∀ i, 0 ≤ alpha i) ∧ ∑ i, alpha i = 1}
theorem unitSimplex_def (N : ℕ) :
    unitSimplex N = {alpha : Fin N → ℝ | (∀ i, 0 ≤ alpha i) ∧ ∑ i, alpha i = 1} := rfl
@[simp, grind =] theorem mem_unitSimplex_iff (N : ℕ) (alpha : Fin N → ℝ) :
    alpha ∈ unitSimplex N ↔ (∀ i, 0 ≤ alpha i) ∧ ∑ i, alpha i = 1 := Iff.rfl

/-- The unit simplex in $\mathbb{R}^N$ is nonempty if and only if $N > 0$. -/
theorem unitSimplex_nonempty_iff (N : ℕ) : (unitSimplex N).Nonempty ↔ 0 < N := by
  refine ⟨fun ⟨_, _, hsum⟩ ↦ Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hsum,
    fun hN ↦ ⟨fun i ↦ if i = ⟨0, hN⟩ then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

/-- Polytopic Hessian embedding $H(\alpha) = \sum_{i=1}^N \alpha_i H_i$ parameterized by
$\alpha \in \mathbb{R}^N$. -/
def polytopicHessian {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) (alpha : Fin N → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ∑ i, alpha i • H i
theorem polytopicHessian_def {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    polytopicHessian H = fun alpha ↦ ∑ i, alpha i • H i := rfl
@[simp, grind =] theorem polytopicHessian_apply {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (alpha : Fin N → ℝ) : polytopicHessian H alpha = ∑ i, alpha i • H i := rfl

/-- Entrywise expansion of `polytopicHessian`. -/
theorem polytopicHessian_entry {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (alpha : Fin N → ℝ) (j k : Fin n) : polytopicHessian H alpha j k = ∑ i, alpha i * H i j k := by
  simp only [polytopicHessian_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Any real linear combination of symmetric matrices is symmetric. -/
theorem polytopicHessian_isSymm {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).IsSymm) (alpha : Fin N → ℝ) : (polytopicHessian H alpha).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, polytopicHessian_entry, (hH _).apply]

/-- Convex combinations over the unit simplex preserve positive semidefiniteness. -/
theorem polytopicHessian_posSemidef {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosSemidef) {alpha : Fin N → ℝ} (halpha : alpha ∈ unitSimplex N) :
    (polytopicHessian H alpha).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (polytopicHessian_isSymm H (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hH i).1) alpha))
    fun x ↦ ?_
  simp only [star_trivial, polytopicHessian_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (halpha.1 i) <| by
    simpa only [star_trivial] using (hH i).dotProduct_mulVec_nonneg x

/-- Convex combinations of positive definite vertices over the unit simplex remain positive
definite. -/
theorem polytopicHessian_posDef {N n : ℕ} (H : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) {alpha : Fin N → ℝ} (halpha : alpha ∈ unitSimplex N) :
    (polytopicHessian H alpha).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (polytopicHessian_isSymm H (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hH i).1) alpha))
    fun x hx ↦ ?_
  have hex : ∃ i₀ : Fin N, 0 < alpha i₀ := by
    by_contra hall; push Not at hall
    linarith [halpha.2,
      Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (hall i) (halpha.1 i)]
  rcases hex with ⟨i₀, hi₀⟩
  simp only [star_trivial, polytopicHessian_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (halpha.1 i) <| by
    simpa only [star_trivial] using (hH i).posSemidef.dotProduct_mulVec_nonneg x) ⟨i₀,
      Finset.mem_univ i₀, mul_pos hi₀ <| by
        simpa only [star_trivial] using (hH i₀).dotProduct_mulVec_pos hx⟩

end PolytopicEmbedding

end Papers.arxiv_2504_07251
