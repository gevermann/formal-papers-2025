module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_19177.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Radial Power Lyapunov Functions, Generator Splitting, and Growth Constants

Radial smoothed power Lyapunov functions $V(x) = 1 + \varphi(x)^p$, directional angle cosines,
generator component decompositions, jump-growth comparison functions, and asymptotic ratios for
Lévy-type operators on $\mathbb{R}^d$.

## Main declarations

- **Radial cutoffs and power Lyapunov functions**: `IsRadialCutoff`, `canonicalRadialCutoff`,
  `isRadialCutoff_canonicalRadialCutoff`, `radialPowerLyapunov`, `one_le_radialPowerLyapunov`,
  `radialPowerLyapunov_eq_of_one_lt_norm`, `radialPowerLyapunov_le_one_add_norm_rpow`,
  `tendsto_radialPowerLyapunov_cobounded`, and `eucGrad_radialPowerLyapunov`.
- **Unit vectors and directional angle cosines**: `unitVec`, `angleCos`,
  `norm_unitVec_of_ne_zero`, `norm_unitVec_le_one`, `abs_angleCos_le_one`, `angleCos_sq_le_one`,
  `angleCos_neg_right`, `inner_unitVec_eq_norm_mul_angleCos`,
  `inner_eq_norm_mul_norm_mul_angleCos`, and `angleCos_sq_eq_one_of_dim_one`.
- **Balls, annuli, generator components, and growth functions**: `openBall0`, `complBall0`,
  `annulus0`, `driftGen`, `kerGen`, `ballGen`, `tailGen`, `bigGen`, `largeGen`, `phiDrift`,
  `phiBallPos`, `phiBallNeg`, `phiBig`, and `phiLarge`.
- **Automatic integrability and exact generator splitting**: `integrableOn_annulus_norm`,
  `integrableOn_annulus_id`, `integrableOn_openBall_norm_sq`,
  `integrableOn_openBall_norm_sq_mul_angleCos_sq`,
  `integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain`,
  `mem_levyTypeDomain_radialPowerLyapunov_iff`, `levyTypeOp_eq_driftGen_add_kerGen`,
  `kerGen_eq_ballGen_add_tailGen`, `tailGen_eq_bigGen_add_largeGen`,
  `levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen`,
  `integrableOn_ballGen_integrand`, `integrableOn_bigGen_integrand`,
  `integrableOn_largeGen_integrand`, `driftGen_radialPowerLyapunov_eq`,
  `abs_driftGen_radialPowerLyapunov_le`, and `exists_zeta_driftGen_le`.
- **Asymptotic constants and power-law lower bounds**: `cBall`, `cBig`, `cLarge`, `cTail`,
  `cTildeDriftPos`, `cTildeDriftNeg`, `HasDriftLowerBound`, `HasBallNegLowerBound`,
  `phiBallNeg_le_phiBallPos`, `cTildeDriftNeg_le_cTildeDriftPos`, `one_le_cBall`, and
  `HasBallNegLowerBound.one_le_cBall`.

## Source correspondence

Formalizes the Section 2 setting, radial Lyapunov function $V(x) = 1 + \varphi(x)^p$, generator
splitting $\mathcal{L} = \mathcal{L}^{\mathrm{drift}} + \mathcal{L}^{\mathrm{ball}} +
\mathcal{L}^{\mathrm{big}} + \mathcal{L}^{\mathrm{large}}$, growth functions, asymptotic
constants, and power-law lower bounds from Yana Mokanu, *On ergodic property of some Lévy-type
processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### 1. Radial Cutoffs and Radial Power Lyapunov Functions -/

section RadialLyapunov

variable {d : ℕ}

/-- A radial cutoff function $\varphi : \mathbb{R}^d \to [0, \infty)$ with exponent $p$
satisfying $0 \le \varphi(x)$, $\varphi(x) \le \|x\|$ for $\|x\| \le 1$, $\varphi(x) = \|x\|$
for $\|x\| > 1$, and $x \mapsto \varphi(x)^p \in C^2(\mathbb{R}^d)$. -/
def IsRadialCutoff (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ 1 → φ x ≤ ‖x‖) ∧
  (∀ x, 1 < ‖x‖ → φ x = ‖x‖) ∧ ContDiff ℝ 2 (fun x ↦ (φ x) ^ p)

/-- Definitional unfolding of `IsRadialCutoff`. -/
theorem isRadialCutoff_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRadialCutoff p φ = ((∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ 1 → φ x ≤ ‖x‖) ∧
      (∀ x, 1 < ‖x‖ → φ x = ‖x‖) ∧ ContDiff ℝ 2 (fun x ↦ (φ x) ^ p)) := rfl

/-- Characterization of `IsRadialCutoff`. -/
@[simp, grind =]
theorem isRadialCutoff_iff {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsRadialCutoff p φ ↔ (∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ 1 → φ x ≤ ‖x‖) ∧
      (∀ x, 1 < ‖x‖ → φ x = ‖x‖) ∧ ContDiff ℝ 2 (fun x ↦ (φ x) ^ p) := Iff.rfl

/-- Global norm domination $\varphi(x) \le \|x\|$ for any radial cutoff $\varphi$. -/
theorem IsRadialCutoff.le_norm {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsRadialCutoff p φ) (x : EuclideanSpace ℝ (Fin d)) : φ x ≤ ‖x‖ := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact hφ.2.1 x hx
  · exact (hφ.2.2.1 x hx).le

/-- Canonical smooth radial cutoff
$\varphi(x) = \bigl(\eta(2\|x\| - 1)\bigr)^{p^{-1}} \|x\|$ built from `Real.smoothTransition`. -/
def canonicalRadialCutoff (d : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.smoothTransition (2 * ‖x‖ - 1)) ^ p⁻¹ * ‖x‖

/-- Definitional unfolding of `canonicalRadialCutoff`. -/
theorem canonicalRadialCutoff_def (d : ℕ) (p : ℝ) :
    canonicalRadialCutoff d p =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.smoothTransition (2 * ‖x‖ - 1)) ^ p⁻¹ * ‖x‖ :=
  rfl

/-- Pointwise evaluation of `canonicalRadialCutoff`. -/
@[simp, grind =]
theorem canonicalRadialCutoff_apply (d : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    canonicalRadialCutoff d p x = (Real.smoothTransition (2 * ‖x‖ - 1)) ^ p⁻¹ * ‖x‖ := rfl

/-- For every $p > 0$, `canonicalRadialCutoff d p` is a valid radial cutoff in the sense of
`IsRadialCutoff p`. -/
theorem isRadialCutoff_canonicalRadialCutoff {d : ℕ} {p : ℝ} (hp0 : 0 < p) :
    IsRadialCutoff p (canonicalRadialCutoff d p) := by
  refine ⟨fun x ↦ ?_, fun x _ ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · exact mul_nonneg (Real.rpow_nonneg (Real.smoothTransition.nonneg _) _) (norm_nonneg x)
  · have hle : (Real.smoothTransition (2 * ‖x‖ - 1)) ^ p⁻¹ ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
          (inv_nonneg.mpr hp0.le)
    calc
      canonicalRadialCutoff d p x
          = (Real.smoothTransition (2 * ‖x‖ - 1)) ^ p⁻¹ * ‖x‖ := rfl
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  · have hge : 1 ≤ 2 * ‖x‖ - 1 := by linarith
    rw [canonicalRadialCutoff_apply, Real.smoothTransition.one_of_one_le hge, Real.one_rpow,
      one_mul]
  · let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Real.smoothTransition (2 * ‖x‖ - 1) * ‖x‖ ^ p
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (canonicalRadialCutoff d p x) ^ p) = g := by
      ext x
      rw [canonicalRadialCutoff_apply,
        Real.mul_rpow (Real.rpow_nonneg (Real.smoothTransition.nonneg _) _) (norm_nonneg x),
        Real.rpow_inv_rpow (Real.smoothTransition.nonneg _) hp0.ne']
    rw [heq, contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge ‖x‖ (1 / 2 : ℝ) with hx | hx
    · have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by simpa [dist_zero_right] using hx)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hle0 : 2 * ‖y‖ - 1 ≤ 0 := by linarith
      simp [g, Real.smoothTransition.zero_of_nonpos hle0]
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hnorm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
        contDiffAt_norm ℝ hx0
      have htrans : ContDiffAt ℝ 2
          (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.smoothTransition (2 * ‖y‖ - 1)) x :=
        Real.smoothTransition.contDiff.contDiffAt.comp x
          ((contDiffAt_const.mul hnorm).sub contDiffAt_const)
      have hrpow : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) x :=
        hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)
      exact htrans.mul hrpow

/-- Radial power Lyapunov function $V(x) = 1 + \varphi(x)^p$ associated with exponent $p$ and
radial cutoff $\varphi$. -/
def radialPowerLyapunov (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 + (φ x) ^ p

/-- Definitional unfolding of `radialPowerLyapunov`. -/
theorem radialPowerLyapunov_def (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    radialPowerLyapunov p φ = fun x ↦ 1 + (φ x) ^ p := rfl

/-- Pointwise evaluation of `radialPowerLyapunov`. -/
@[simp, grind =]
theorem radialPowerLyapunov_apply (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : radialPowerLyapunov p φ x = 1 + (φ x) ^ p := rfl

/-- Lower bound $1 \le V(x)$ for `radialPowerLyapunov p φ` whenever $\varphi \ge 0$. -/
theorem one_le_radialPowerLyapunov {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ radialPowerLyapunov p φ x := by
  rw [radialPowerLyapunov_apply]
  linarith [Real.rpow_nonneg (hφ x) p]

/-- Exact formula $V(x) = 1 + \|x\|^p$ outside the unit ball ($\|x\| > 1$). -/
theorem radialPowerLyapunov_eq_of_one_lt_norm {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ y, 1 < ‖y‖ → φ y = ‖y‖) {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) :
    radialPowerLyapunov p φ x = 1 + ‖x‖ ^ p := by
  rw [radialPowerLyapunov_apply, hφ x hx]

/-- Global polynomial growth bound $V(x) \le 1 + \|x\|^p$ for all $x \in \mathbb{R}^d$. -/
theorem radialPowerLyapunov_le_one_add_norm_rpow {p : ℝ} (hp : 0 ≤ p)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (x : EuclideanSpace ℝ (Fin d)) : radialPowerLyapunov p φ x ≤ 1 + ‖x‖ ^ p := by
  rw [radialPowerLyapunov_apply]
  linarith [Real.rpow_le_rpow (hφ.1 x) (hφ.le_norm x) hp]

/-- Twice continuous differentiability of `radialPowerLyapunov p φ` for a cutoff $\varphi$. -/
theorem contDiff_radialPowerLyapunov {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsRadialCutoff p φ) : ContDiff ℝ 2 (radialPowerLyapunov p φ) :=
  contDiff_const.add hφ.2.2.2

/-- Norm-like coercivity $V(x) \to \infty$ as $\|x\| \to \infty$ for $p > 0$. -/
theorem tendsto_radialPowerLyapunov_cobounded {p : ℝ} (hp : 0 < p)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ y, 1 < ‖y‖ → φ y = ‖y‖) :
    Tendsto (radialPowerLyapunov p φ) (cobounded (EuclideanSpace ℝ (Fin d))) atTop := by
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ p)
      (cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
    Filter.tendsto_atTop_add_const_left _ 1
      ((tendsto_rpow_atTop hp).comp tendsto_norm_cobounded_atTop)
  refine hlim.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with y hy
  exact (radialPowerLyapunov_eq_of_one_lt_norm hφ hy).symm

/-- Euclidean gradient $\nabla V(x) = p \|x\|^{p - 2} x$ for $\|x\| > 1$. -/
theorem eucGrad_radialPowerLyapunov {p : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖) (hφ : ∀ y, 1 < ‖y‖ → φ y = ‖y‖) :
    eucGrad (radialPowerLyapunov p φ) x = (p * ‖x‖ ^ (p - 2)) • x := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2) ^ (p / 2))
      (((p / 2) * (‖x‖ ^ 2) ^ (p / 2 - 1)) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (Or.inl hx_sq_ne)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ p)
      (((p / 2) * (‖x‖ ^ 2) ^ (p / 2 - 1)) • (2 • innerSL ℝ x)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ p) =
        fun y ↦ 1 + (‖y‖ ^ 2) ^ (p / 2) := by
      ext y
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
        Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero]
    rw [heq]
    exact hpow.const_add 1
  have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ p) =ᶠ[𝓝 x]
      radialPowerLyapunov p φ := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | (1 : ℝ) < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (radialPowerLyapunov_eq_of_one_lt_norm hφ hy).symm
  have hV : HasFDerivAt (radialPowerLyapunov p φ)
      (((p / 2) * (‖x‖ ^ 2) ^ (p / 2 - 1)) • (2 • innerSL ℝ x)) x :=
    h1.congr_of_eventuallyEq hev.symm
  apply ext_inner_right ℝ
  intro v
  rw [inner_eucGrad, hV.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real]
  have hsq_pow : (‖x‖ ^ 2) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
    ring_nf
  rw [hsq_pow]
  ring

end RadialLyapunov

/-! ### 2. Unit Vectors and Directional Angle Cosines -/

section UnitVectorAngle

variable {d : ℕ}

/-- Normalized unit vector $e_x = \|x\|^{-1} x$ in $\mathbb{R}^d$ (vanishing at $x = 0$). -/
def unitVec (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def :
    (unitVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ ‖x‖⁻¹ • x := rfl

/-- Pointwise evaluation of `unitVec`. -/
@[simp, grind =]
theorem unitVec_apply (x : EuclideanSpace ℝ (Fin d)) : unitVec x = ‖x‖⁻¹ • x := rfl

/-- Cosine $\gamma_{x, u} = \langle e_x, e_u \rangle$ of the angle between $x$ and $u$. -/
def angleCos (x u : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪unitVec x, unitVec u⟫

/-- Definitional unfolding of `angleCos`. -/
theorem angleCos_def :
    (angleCos : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x u ↦ ⟪unitVec x, unitVec u⟫ := rfl

/-- Pointwise evaluation of `angleCos`. -/
@[simp, grind =]
theorem angleCos_apply (x u : EuclideanSpace ℝ (Fin d)) :
    angleCos x u = ⟪unitVec x, unitVec u⟫ := rfl

/-- Unit norm $\|e_x\| = 1$ for every nonzero $x \in \mathbb{R}^d$. -/
theorem norm_unitVec_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖unitVec x‖ = 1 := by
  rw [unitVec_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Global norm bound $\|e_x\| \le 1$ for all $x \in \mathbb{R}^d$. -/
theorem norm_unitVec_le_one (x : EuclideanSpace ℝ (Fin d)) : ‖unitVec x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [unitVec]
  · exact (norm_unitVec_of_ne_zero hx).le

/-- Cauchy–Schwarz bound $|\gamma_{x, u}| \le 1$ for all $x, u \in \mathbb{R}^d$. -/
theorem abs_angleCos_le_one (x u : EuclideanSpace ℝ (Fin d)) : |angleCos x u| ≤ 1 := by
  rw [angleCos_apply]
  calc
    |⟪unitVec x, unitVec u⟫| ≤ ‖unitVec x‖ * ‖unitVec u‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_unitVec_le_one x) (norm_unitVec_le_one u) (norm_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

/-- Quadratic bound $\gamma_{x, u}^2 \le 1$ for all $x, u \in \mathbb{R}^d$. -/
theorem angleCos_sq_le_one (x u : EuclideanSpace ℝ (Fin d)) : angleCos x u ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_angleCos_le_one x u, abs_nonneg (angleCos x u)]

/-- Reflection antisymmetry $\gamma_{x, -u} = -\gamma_{x, u}$. -/
theorem angleCos_neg_right (x u : EuclideanSpace ℝ (Fin d)) :
    angleCos x (-u) = -angleCos x u := by
  simp only [angleCos_apply, unitVec_apply, norm_neg, smul_neg, inner_neg_right]

/-- Decomposition $\langle e_x, u \rangle = \|u\| \gamma_{x, u}$. -/
theorem inner_unitVec_eq_norm_mul_angleCos (x u : EuclideanSpace ℝ (Fin d)) :
    ⟪unitVec x, u⟫ = ‖u‖ * angleCos x u := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_eq : u = ‖u‖ • unitVec u := by
      rw [unitVec_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    conv_lhs => rw [hu_eq]
    rw [inner_smul_right, angleCos_apply]

/-- Decomposition $\langle x, u \rangle = \|x\| \|u\| \gamma_{x, u}$. -/
theorem inner_eq_norm_mul_norm_mul_angleCos (x u : EuclideanSpace ℝ (Fin d)) :
    ⟪x, u⟫ = ‖x‖ * ‖u‖ * angleCos x u := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx_eq : x = ‖x‖ • unitVec x := by
      rw [unitVec_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    conv_lhs => rw [hx_eq]
    rw [inner_smul_left, RCLike.conj_to_real, inner_unitVec_eq_norm_mul_angleCos, mul_assoc]

/-- In dimension $d = 1$, $\gamma_{x, u}^2 = 1$ for all nonzero $x, u \in \mathbb{R}^1$. -/
theorem angleCos_sq_eq_one_of_dim_one {x u : EuclideanSpace ℝ (Fin 1)}
    (hx : x ≠ 0) (hu : u ≠ 0) : angleCos x u ^ 2 = 1 := by
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  have hu0 : u 0 ≠ 0 := fun h ↦ hu (by ext i; fin_cases i; exact h)
  have hnx : ‖x‖ = |x 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hnu : ‖u‖ = |u 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hinner : ⟪x, u⟫ = x 0 * u 0 := by simp [PiLp.inner_apply, mul_comm]
  have hmul : ‖x‖ * ‖u‖ * angleCos x u = x 0 * u 0 :=
    (inner_eq_norm_mul_norm_mul_angleCos x u).symm.trans hinner
  have hsq : (‖x‖ * ‖u‖) ^ 2 * angleCos x u ^ 2 = (x 0 * u 0) ^ 2 := by
    calc
      (‖x‖ * ‖u‖) ^ 2 * angleCos x u ^ 2 = (‖x‖ * ‖u‖ * angleCos x u) ^ 2 := by ring
      _ = (x 0 * u 0) ^ 2 := by rw [hmul]
  have hnorm_sq : (‖x‖ * ‖u‖) ^ 2 = (x 0 * u 0) ^ 2 := by
    rw [hnx, hnu, mul_pow, sq_abs, sq_abs, mul_pow]
  have hne : (x 0 * u 0) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hx0 hu0)
  rw [hnorm_sq] at hsq
  exact mul_left_cancel₀ hne (hsq.trans (mul_one _).symm)

end UnitVectorAngle

/-! ### 3. Balls, Annuli, Generator Components, and Growth Functions -/

section GeneratorComponents

variable {d : ℕ}

/-- Open ball $\mathcal{B}(r) = \{u \in \mathbb{R}^d \mid \|u\| < r\}$ centered at the origin. -/
def openBall0 (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r

/-- Definitional unfolding of `openBall0`. -/
theorem openBall0_def (r : ℝ) :
    (openBall0 r : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 r := rfl

/-- Membership characterization for `openBall0`. -/
@[simp, grind =]
theorem mem_openBall0_iff {r : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ openBall0 r ↔ ‖u‖ < r := by simp [openBall0, dist_zero_right]

/-- Measurability of `openBall0 r`. -/
@[measurability]
theorem measurableSet_openBall0 (r : ℝ) : MeasurableSet (openBall0 (d := d) r) :=
  measurableSet_ball

/-- Complement $\mathcal{B}^c(r) = \{u \in \mathbb{R}^d \mid r \le \|u\|\}$ of `openBall0 r`. -/
def complBall0 (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball 0 r)ᶜ

/-- Definitional unfolding of `complBall0`. -/
theorem complBall0_def (r : ℝ) :
    (complBall0 r : Set (EuclideanSpace ℝ (Fin d))) = (Metric.ball 0 r)ᶜ := rfl

/-- Membership characterization for `complBall0`. -/
@[simp, grind =]
theorem mem_complBall0_iff {r : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ complBall0 r ↔ r ≤ ‖u‖ := by simp [complBall0, dist_zero_right]

/-- Measurability of `complBall0 r`. -/
@[measurability]
theorem measurableSet_complBall0 (r : ℝ) : MeasurableSet (complBall0 (d := d) r) :=
  measurableSet_ball.compl

/-- Half-open annulus $\mathcal{A}(r, R) = \{u \in \mathbb{R}^d \mid r \le \|u\| < R\}$ centered at
the origin. -/
def annulus0 (r R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {u | r ≤ ‖u‖ ∧ ‖u‖ < R}

/-- Definitional unfolding of `annulus0`. -/
theorem annulus0_def (r R : ℝ) :
    (annulus0 r R : Set (EuclideanSpace ℝ (Fin d))) = {u | r ≤ ‖u‖ ∧ ‖u‖ < R} := rfl

/-- Membership characterization for `annulus0`. -/
@[simp, grind =]
theorem mem_annulus0_iff {r R : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ annulus0 r R ↔ r ≤ ‖u‖ ∧ ‖u‖ < R := Iff.rfl

/-- Measurability of `annulus0 r R`. -/
@[measurability]
theorem measurableSet_annulus0 (r R : ℝ) : MeasurableSet (annulus0 (d := d) r R) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

/-- Drift component
$\mathcal{L}^{\mathrm{drift}} V(x) =
\langle \nabla V(x), \ell(x) + \int_{\mathcal{A}(1, \|x\|)} u\,\nu(x, \mathrm{d}u) \rangle$
of the Lévy-type generator. -/
def driftGen (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪eucGrad V x, ℓ x + ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫

/-- Definitional unfolding of `driftGen`. -/
theorem driftGen_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    driftGen ℓ ν V = fun x ↦ ⟪eucGrad V x, ℓ x + ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫ := rfl

/-- Pointwise evaluation of `driftGen`. -/
@[simp, grind =]
theorem driftGen_apply (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    driftGen ℓ ν V x = ⟪eucGrad V x, ℓ x + ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫ := rfl

/-- Kernel component
$\mathcal{L}^{\mathrm{ker}} V(x) =
\int_{\mathbb{R}^d} \bigl(V(x + u) - V(x) -
\langle \nabla V(x), u \rangle \mathbb{I}_{\|u\| < \|x\|}\bigr)\,\nu(x, \mathrm{d}u)$
of the Lévy-type generator. -/
def kerGen (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u, (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)

/-- Definitional unfolding of `kerGen`. -/
theorem kerGen_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    kerGen ν V = fun x ↦
      ∫ u, (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x) := rfl

/-- Pointwise evaluation of `kerGen`. -/
@[simp, grind =]
theorem kerGen_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kerGen ν V x =
      ∫ u, (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x) := rfl

/-- Small-jump ball component
$\mathcal{L}^{\mathrm{ball}} V(x) =
\int_{\mathcal{B}(\|x\|^\lambda)} \bigl(V(x + u) - V(x) -
\langle \nabla V(x), u \rangle\bigr)\,\nu(x, \mathrm{d}u)$
of the Lévy-type generator. -/
def ballGen (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in openBall0 (‖x‖ ^ lam), (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x)

/-- Definitional unfolding of `ballGen`. -/
theorem ballGen_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    ballGen ν lam V = fun x ↦
      ∫ u in openBall0 (‖x‖ ^ lam), (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x) := rfl

/-- Pointwise evaluation of `ballGen`. -/
@[simp, grind =]
theorem ballGen_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballGen ν lam V x =
      ∫ u in openBall0 (‖x‖ ^ lam), (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x) := rfl

/-- Tail jump component
$\mathcal{L}^{\mathrm{tail}} V(x) =
\int_{\mathcal{B}^c(\|x\|^\lambda)} \bigl(V(x + u) - V(x) -
\langle \nabla V(x), u \rangle \mathbb{I}_{\mathcal{A}(\|x\|^\lambda, \|x\|)}(u)\bigr)\,
\nu(x, \mathrm{d}u)$
of the Lévy-type generator. -/
def tailGen (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in complBall0 (‖x‖ ^ lam),
    (V (x + u) - V x -
      if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)

/-- Definitional unfolding of `tailGen`. -/
theorem tailGen_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    tailGen ν lam V = fun x ↦ ∫ u in complBall0 (‖x‖ ^ lam),
      (V (x + u) - V x -
        if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x) := rfl

/-- Pointwise evaluation of `tailGen`. -/
@[simp, grind =]
theorem tailGen_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tailGen ν lam V x = ∫ u in complBall0 (‖x‖ ^ lam),
      (V (x + u) - V x -
        if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x) := rfl

/-- Intermediate big-jump component
$\mathcal{L}^{\mathrm{big}} V(x) =
\int_{\mathcal{A}(\|x\|^\lambda, \|x\|)} \bigl(V(x + u) - V(x) -
\langle \nabla V(x), u \rangle\bigr)\,\nu(x, \mathrm{d}u)$
of the Lévy-type generator. -/
def bigGen (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x)

/-- Definitional unfolding of `bigGen`. -/
theorem bigGen_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    bigGen ν lam V = fun x ↦
      ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x) := rfl

/-- Pointwise evaluation of `bigGen`. -/
@[simp, grind =]
theorem bigGen_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (lam : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bigGen ν lam V x =
      ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, (V (x + u) - V x - ⟪eucGrad V x, u⟫) ∂(ν x) := rfl

/-- Large-jump component
$\mathcal{L}^{\mathrm{large}} V(x) =
\int_{\mathcal{B}^c(\|x\|)} \bigl(V(x + u) - V(x)\bigr)\,\nu(x, \mathrm{d}u)$
of the Lévy-type generator. -/
def largeGen (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in complBall0 ‖x‖, (V (x + u) - V x) ∂(ν x)

/-- Definitional unfolding of `largeGen`. -/
theorem largeGen_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    largeGen ν V = fun x ↦ ∫ u in complBall0 ‖x‖, (V (x + u) - V x) ∂(ν x) := rfl

/-- Pointwise evaluation of `largeGen`. -/
@[simp, grind =]
theorem largeGen_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    largeGen ν V x = ∫ u in complBall0 ‖x‖, (V (x + u) - V x) ∂(ν x) := rfl

/-- Drift growth function
$\phi^{\mathrm{drift}}(x) = \|x\|^{p - 1} \max\bigl(\|\ell(x)\|,
\int_{\mathcal{A}(1, \|x\|)} \|u\|\,\nu(x, \mathrm{d}u)\bigr)$. -/
def phiDrift (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (∫ u in annulus0 1 ‖x‖, ‖u‖ ∂(ν x))

/-- Definitional unfolding of `phiDrift`. -/
theorem phiDrift_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p : ℝ) :
    phiDrift ℓ ν p = fun x ↦
      ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (∫ u in annulus0 1 ‖x‖, ‖u‖ ∂(ν x)) := rfl

/-- Pointwise evaluation of `phiDrift`. -/
@[simp, grind =]
theorem phiDrift_apply (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiDrift ℓ ν p x =
      ‖x‖ ^ (p - 1) * max ‖ℓ x‖ (∫ u in annulus0 1 ‖x‖, ‖u‖ ∂(ν x)) := rfl

/-- Non-negativity of `phiDrift`. -/
theorem phiDrift_nonneg (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ phiDrift ℓ ν p x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
    (le_trans (norm_nonneg (ℓ x)) (le_max_left _ _))

/-- Positive small-jump growth function
$\phi^{\mathrm{ball}}_+(x) = \|x\|^{p - 2}
\int_{\mathcal{B}(\|x\|^\lambda)} \|u\|^2\,\nu(x, \mathrm{d}u)$. -/
def phiBallPos (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 ∂(ν x)

/-- Definitional unfolding of `phiBallPos`. -/
theorem phiBallPos_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) :
    phiBallPos ν p lam = fun x ↦
      ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 ∂(ν x) := rfl

/-- Pointwise evaluation of `phiBallPos`. -/
@[simp, grind =]
theorem phiBallPos_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiBallPos ν p lam x =
      ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 ∂(ν x) := rfl

/-- Non-negativity of `phiBallPos`. -/
theorem phiBallPos_nonneg (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ phiBallPos ν p lam x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Negative small-jump directional growth function
$\phi^{\mathrm{ball}}_-(x) = \|x\|^{p - 2}
\int_{\mathcal{B}(\|x\|^\lambda)} \|u\|^2 \gamma_{x, u}^2\,\nu(x, \mathrm{d}u)$. -/
def phiBallNeg (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 * angleCos x u ^ 2 ∂(ν x)

/-- Definitional unfolding of `phiBallNeg`. -/
theorem phiBallNeg_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) :
    phiBallNeg ν p lam = fun x ↦
      ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 * angleCos x u ^ 2 ∂(ν x) := rfl

/-- Pointwise evaluation of `phiBallNeg`. -/
@[simp, grind =]
theorem phiBallNeg_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiBallNeg ν p lam x =
      ‖x‖ ^ (p - 2) * ∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 * angleCos x u ^ 2 ∂(ν x) := rfl

/-- Non-negativity of `phiBallNeg`. -/
theorem phiBallNeg_nonneg (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ phiBallNeg ν p lam x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
    (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Intermediate big-jump growth function
$\phi^{\mathrm{big}}(x) = \frac{p}{2} \|x\|^{p - 1}
\int_{\mathcal{A}(\|x\|^\lambda, \|x\|)} \|u\|\,\nu(x, \mathrm{d}u)$. -/
def phiBig (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (p / 2) * ‖x‖ ^ (p - 1) * ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, ‖u‖ ∂(ν x)

/-- Definitional unfolding of `phiBig`. -/
theorem phiBig_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) :
    phiBig ν p lam = fun x ↦
      (p / 2) * ‖x‖ ^ (p - 1) * ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, ‖u‖ ∂(ν x) := rfl

/-- Pointwise evaluation of `phiBig`. -/
@[simp, grind =]
theorem phiBig_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiBig ν p lam x =
      (p / 2) * ‖x‖ ^ (p - 1) * ∫ u in annulus0 (‖x‖ ^ lam) ‖x‖, ‖u‖ ∂(ν x) := rfl

/-- Non-negativity of `phiBig` when $0 \le p$. -/
theorem phiBig_nonneg (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p : ℝ} (hp : 0 ≤ p) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ phiBig ν p lam x :=
  mul_nonneg (mul_nonneg (div_nonneg hp zero_le_two) (Real.rpow_nonneg (norm_nonneg x) _))
    (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Large-jump growth function
$\phi^{\mathrm{large}}(x) = \int_{\mathcal{B}^c(\|x\|)} \|u\|^p\,\nu(x, \mathrm{d}u)$. -/
def phiLarge (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u in complBall0 ‖x‖, ‖u‖ ^ p ∂(ν x)

/-- Definitional unfolding of `phiLarge`. -/
theorem phiLarge_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) :
    phiLarge ν p = fun x ↦ ∫ u in complBall0 ‖x‖, ‖u‖ ^ p ∂(ν x) := rfl

/-- Pointwise evaluation of `phiLarge`. -/
@[simp, grind =]
theorem phiLarge_apply (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phiLarge ν p x = ∫ u in complBall0 ‖x‖, ‖u‖ ^ p ∂(ν x) := rfl

/-- Non-negativity of `phiLarge`. -/
theorem phiLarge_nonneg (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ phiLarge ν p x :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

end GeneratorComponents

/-! ### 4. Automatic Integrability and Exact Generator Splitting -/

section IntegrabilityAndSplitting

variable {d : ℕ}

private lemma isFiniteMeasure_restrict_annulus0
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsFiniteMeasure (ν.restrict (annulus0 r R)) := by
  have hfin : IsFiniteMeasure (ν.restrict {u : EuclideanSpace ℝ (Fin d) | r ≤ ‖u‖}) :=
    hν.isFiniteMeasure_restrict_norm_ge hr
  have hsub : annulus0 (d := d) r R ⊆ {u : EuclideanSpace ℝ (Fin d) | r ≤ ‖u‖} :=
    fun _ hu ↦ hu.1
  exact ⟨lt_of_le_of_lt ((Measure.restrict_mono hsub le_rfl) Set.univ) hfin.measure_univ_lt_top⟩

private lemma integrableOn_annulus_norm_rpow
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    {r : ℝ} (hr : 0 < r) (R : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ q) (annulus0 r R) ν := by
  have : IsFiniteMeasure (ν.restrict (annulus0 r R)) :=
    isFiniteMeasure_restrict_annulus0 hν hr R
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ q :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hq
  refine Integrable.of_bound hcont.aestronglyMeasurable ((max R 0) ^ q) ?_
  filter_upwards [ae_restrict_mem (measurableSet_annulus0 r R)] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) q)]
  exact Real.rpow_le_rpow (norm_nonneg u) (hu.2.le.trans (le_max_left R 0)) hq

/-- For a Lévy measure $\nu(x, \cdot)$ and $r > 0$, $u \mapsto \|u\|$ is integrable on any
annulus $\mathcal{A}(r, R)$. -/
theorem integrableOn_annulus_norm
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x))
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IntegrableOn (fun u ↦ ‖u‖) (annulus0 r R) (ν x) := by
  simpa only [Real.rpow_one] using integrableOn_annulus_norm_rpow hν hr R zero_le_one

/-- For a Lévy measure $\nu(x, \cdot)$ and $r > 0$, the identity $u \mapsto u$ is Bochner
integrable on any annulus $\mathcal{A}(r, R)$. -/
theorem integrableOn_annulus_id
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x))
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (annulus0 r R) (ν x) :=
  (integrableOn_annulus_norm hν hr R).mono' continuous_id.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_rfl)

/-- For a Lévy measure $\nu(x, \cdot)$, $u \mapsto \|u\|^2$ is integrable on every open ball
$\mathcal{B}(r)$. -/
theorem integrableOn_openBall_norm_sq
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (r : ℝ) :
    IntegrableOn (fun u ↦ ‖u‖ ^ 2) (openBall0 r) (ν x) := by
  have h1 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) (openBall0 1) (ν x) := by
    refine hν.integrable_min_one_norm_sq.integrableOn.congr_fun (fun u hu ↦ ?_)
      (measurableSet_openBall0 1)
    rw [mem_openBall0_iff] at hu
    exact min_eq_right (by nlinarith [norm_nonneg u])
  rcases le_or_gt r 1 with hr | hr
  · exact h1.mono_set fun u hu ↦ mem_openBall0_iff.mpr ((mem_openBall0_iff.mp hu).trans_le hr)
  · have h2 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) (annulus0 1 r) (ν x) := by
      simpa only [Real.rpow_two] using
        integrableOn_annulus_norm_rpow hν zero_lt_one r (by norm_num : (0 : ℝ) ≤ 2)
    have hunion : openBall0 (d := d) r = openBall0 1 ∪ annulus0 1 r := by
      ext u
      simp only [mem_openBall0_iff, mem_union, mem_annulus0_iff]
      exact ⟨fun hu ↦ (lt_or_ge ‖u‖ 1).imp_right fun hge ↦ ⟨hge, hu⟩,
        fun h ↦ h.elim (fun hu ↦ hu.trans hr) fun hu ↦ hu.2⟩
    rw [hunion]
    exact h1.union h2

/-- For a Lévy measure $\nu(x, \cdot)$, $u \mapsto \|u\|^2 \gamma_{x, u}^2$ is integrable on every
open ball $\mathcal{B}(r)$. -/
theorem integrableOn_openBall_norm_sq_mul_angleCos_sq
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (r : ℝ) :
    IntegrableOn (fun u ↦ ‖u‖ ^ 2 * angleCos x u ^ 2) (openBall0 r) (ν x) := by
  have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * angleCos x u ^ 2 := by
    have hcos : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ angleCos x u := by
      have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ angleCos x u) =
          fun u ↦ ‖u‖⁻¹ * ⟪unitVec x, u⟫ := by
        ext u
        conv_lhs => rw [angleCos_apply, unitVec_apply u, inner_smul_right]
      rw [heq]
      exact continuous_norm.measurable.inv.mul (continuous_const.inner continuous_id).measurable
    exact (continuous_norm.pow 2).measurable.mul (hcos.pow_const 2)
  refine (integrableOn_openBall_norm_sq hν r).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    ‖u‖ ^ 2 * angleCos x u ^ 2 ≤ ‖u‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (angleCos_sq_le_one x u) (sq_nonneg _)
    _ = ‖u‖ ^ 2 := mul_one _

/-- If $V(x) = 1 + \varphi(x)^p$ belongs to `levyTypeDomain ν` with $0 < p$, then
$u \mapsto \|u\|^p$ is $\nu(x, \cdot)$-integrable on $\mathcal{B}^c(r)$ for every $r \ge 1$. -/
theorem integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain {p : ℝ}
    (hp0 : 0 < p)
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hmem : radialPowerLyapunov p φ ∈ levyTypeDomain ν)
    {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (fun u ↦ ‖u‖ ^ p) (complBall0 r) (ν x) := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  have hset1 : (complBall0 (d := d) 1) = {u | 1 ≤ ‖u‖} := by
    ext u
    simp
  have hintV : IntegrableOn (fun u ↦ V (x + u) - V x) (complBall0 1) (ν x) := by
    rw [hset1]
    exact hmem.2 x
  set R : ℝ := 2 * ‖x‖ + 3
  have hR1 : 1 ≤ R := by linarith [norm_nonneg x]
  have h1 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p) (annulus0 1 R) (ν x) :=
    integrableOn_annulus_norm_rpow hν zero_lt_one R hp0.le
  have h2 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p) (complBall0 R) (ν x) := by
    have hsub : complBall0 (d := d) R ⊆ complBall0 1 :=
      fun u hu ↦ mem_complBall0_iff.mpr (hR1.trans (mem_complBall0_iff.mp hu))
    have hfin1 : IsFiniteMeasure ((ν x).restrict (complBall0 1)) := by
      rw [hset1]
      exact hν.isFiniteMeasure_restrict_norm_ge zero_lt_one
    have : IsFiniteMeasure ((ν x).restrict (complBall0 R)) :=
      ⟨lt_of_le_of_lt ((Measure.restrict_mono hsub le_rfl) Set.univ) hfin1.measure_univ_lt_top⟩
    have hdom : IntegrableOn
        (fun u : EuclideanSpace ℝ (Fin d) ↦ 2 ^ p * ‖V (x + u) - V x‖ + 2 ^ p * (V x - 1))
        (complBall0 R) (ν x) :=
      ((hintV.mono_set hsub).norm.const_mul (2 ^ p)).add (integrable_const (2 ^ p * (V x - 1)))
    refine hdom.mono'
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_complBall0 R)] with u hu
    rw [mem_complBall0_iff] at hu
    dsimp only [R] at hu
    have hxu_ge : ‖u‖ / 2 ≤ ‖x + u‖ := by
      have htri : ‖u‖ ≤ ‖x + u‖ + ‖x‖ := by
        simpa only [add_sub_cancel_left] using norm_sub_le (x + u) x
      linarith
    have hxu_gt : 1 < ‖x + u‖ := by linarith [norm_nonneg x]
    have hVxu : V (x + u) = 1 + ‖x + u‖ ^ p :=
      radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hxu_gt
    have hpow_le : (‖u‖ / 2) ^ p ≤ ‖V (x + u) - V x‖ + (V x - 1) := by
      calc
        (‖u‖ / 2) ^ p ≤ ‖x + u‖ ^ p :=
          Real.rpow_le_rpow (by positivity) hxu_ge hp0.le
        _ = V (x + u) - 1 := by rw [hVxu]; ring
        _ = (V (x + u) - V x) + (V x - 1) := by ring
        _ ≤ ‖V (x + u) - V x‖ + (V x - 1) := by gcongr; exact Real.le_norm_self _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) p)]
    calc
      ‖u‖ ^ p = (2 * (‖u‖ / 2)) ^ p := by ring_nf
      _ = 2 ^ p * (‖u‖ / 2) ^ p := Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 ^ p * (‖V (x + u) - V x‖ + (V x - 1)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg zero_le_two p)
      _ = 2 ^ p * ‖V (x + u) - V x‖ + 2 ^ p * (V x - 1) := by ring
  have hunion : complBall0 (d := d) 1 = annulus0 1 R ∪ complBall0 R := by
    ext u
    simp only [mem_complBall0_iff, mem_union, mem_annulus0_iff]
    exact ⟨fun hu ↦ (lt_or_ge ‖u‖ R).imp (fun hlt ↦ ⟨hu, hlt⟩) id,
      fun h ↦ h.elim (fun hu ↦ hu.1) (fun hu ↦ hR1.trans hu)⟩
  have hcompl1 :
      IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p) (complBall0 1) (ν x) := by
    rw [hunion]
    exact h1.union h2
  exact hcompl1.mono_set fun u hu ↦ mem_complBall0_iff.mpr (hr.trans (mem_complBall0_iff.mp hu))

/-- Characterization of membership of $V(x) = 1 + \varphi(x)^p$ in `levyTypeDomain ν` by
exterior $p$-th moment integrability $\int_{\|u\| \ge 1} \|u\|^p\,\nu(x, \mathrm{d}u) < \infty$. -/
theorem mem_levyTypeDomain_radialPowerLyapunov_iff {p : ℝ}
    (hp0 : 0 < p)
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ x, IsLevyMeasure (ν x))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    radialPowerLyapunov p φ ∈ levyTypeDomain ν ↔
      ∀ x, IntegrableOn (fun u ↦ ‖u‖ ^ p) (complBall0 1) (ν x) := by
  refine ⟨fun hmem x ↦
    integrableOn_complBall_norm_rpow_of_mem_levyTypeDomain hp0 (hν x) hφ hmem le_rfl,
    fun hint ↦ ?_⟩
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  have hV_contDiff : ContDiff ℝ 2 V := contDiff_radialPowerLyapunov hφ
  refine (mem_levyTypeDomain_iff).mpr ⟨hV_contDiff, fun x ↦ ?_⟩
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ V (x + u) - V x :=
    (hV_contDiff.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  set C : ℝ := max ((‖x‖ + 1) ^ p) ((φ x) ^ p)
  have hset1 : (complBall0 (d := d) 1) = {u | 1 ≤ ‖u‖} := by
    ext u
    simp
  have hdom : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ C * ‖u‖ ^ p)
      {u : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖u‖} (ν x) := by
    rw [← hset1]
    exact (hint x).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_const continuous_norm.measurable)]
    with u hu
  change 1 ≤ ‖u‖ at hu
  have hV1 : 1 ≤ V x := one_le_radialPowerLyapunov hφ.1 x
  have hVxu1 : 1 ≤ V (x + u) := one_le_radialPowerLyapunov hφ.1 (x + u)
  have hupper : V (x + u) - V x ≤ C * ‖u‖ ^ p := by
    have hadd : ‖x + u‖ ≤ (‖x‖ + 1) * ‖u‖ := by
      have h1 : ‖x + u‖ ≤ ‖x‖ + ‖u‖ := norm_add_le x u
      have h2 : ‖x‖ ≤ ‖x‖ * ‖u‖ := le_mul_of_one_le_right (norm_nonneg x) hu
      linarith
    calc
      V (x + u) - V x ≤ V (x + u) - 1 := by linarith
      _ = (φ (x + u)) ^ p := by dsimp only [V]; rw [radialPowerLyapunov_apply]; ring
      _ ≤ ‖x + u‖ ^ p := Real.rpow_le_rpow (hφ.1 (x + u)) (hφ.le_norm (x + u)) hp0.le
      _ ≤ ((‖x‖ + 1) * ‖u‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hadd hp0.le
      _ = (‖x‖ + 1) ^ p * ‖u‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg u)
      _ ≤ C * ‖u‖ ^ p :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg u) p)
  have hlower : -(C * ‖u‖ ^ p) ≤ V (x + u) - V x := by
    have h1u : 1 ≤ ‖u‖ ^ p := Real.one_le_rpow hu hp0.le
    have hVx_le : V x - 1 ≤ C * ‖u‖ ^ p := by
      calc
        V x - 1 = (φ x) ^ p * 1 := by dsimp only [V]; rw [radialPowerLyapunov_apply]; ring
        _ ≤ (φ x) ^ p * ‖u‖ ^ p :=
          mul_le_mul_of_nonneg_left h1u (Real.rpow_nonneg (hφ.1 x) p)
        _ ≤ C * ‖u‖ ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg u) p)
    linarith
  exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨hlower, hupper⟩

private lemma integrable_kerGenIntegrand
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 ≤ ‖x‖) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) (ν x) := by
  have h1 : Integrable (levyTypeIntegrand V x) (ν x) := integrable_levyTypeIntegrand hV hν
  have h2 : Integrable
      ((annulus0 (d := d) 1 ‖x‖).indicator (fun u ↦ ⟪eucGrad V x, u⟫)) (ν x) := by
    rw [integrable_indicator_iff (measurableSet_annulus0 1 ‖x‖)]
    exact (innerSL ℝ (eucGrad V x)).integrable_comp (integrableOn_annulus_id hν zero_lt_one ‖x‖)
  refine (h1.sub h2).congr (ae_of_all _ fun u ↦ ?_)
  simp only [Pi.sub_apply, levyTypeIntegrand_apply]
  by_cases hu1 : ‖u‖ < 1
  · have hux : ‖u‖ < ‖x‖ := hu1.trans_le hx
    simp [hu1, hux]
  · have hu1' : 1 ≤ ‖u‖ := not_lt.mp hu1
    by_cases hux : ‖u‖ < ‖x‖
    · simp [hu1, hu1', hux]
    · simp [hu1, hux]

/-- Exact splitting of the Lévy-type operator into drift and kernel parts:
$L V(x) = \mathcal{L}^{\mathrm{drift}} V(x) + \mathcal{L}^{\mathrm{ker}} V(x)$ for
$V \in \mathcal{D}_0$ and $\|x\| > 1$. -/
theorem levyTypeOp_eq_driftGen_add_kerGen
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    levyTypeOp ℓ ν V x = driftGen ℓ ν V x + kerGen ν V x := by
  have hint_id : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (annulus0 1 ‖x‖) (ν x) :=
    integrableOn_annulus_id hν zero_lt_one ‖x‖
  have hcomm : ⟪eucGrad V x, ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫ =
      ∫ u in annulus0 1 ‖x‖, ⟪eucGrad V x, u⟫ ∂(ν x) :=
    ((innerSL ℝ (eucGrad V x)).integral_comp_comm hint_id).symm
  have hint_ker : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) (ν x) :=
    integrable_kerGenIntegrand hV hν hx.le
  have hint_ann : Integrable
      ((annulus0 (d := d) 1 ‖x‖).indicator (fun u ↦ ⟪eucGrad V x, u⟫)) (ν x) := by
    rw [integrable_indicator_iff (measurableSet_annulus0 1 ‖x‖)]
    exact (innerSL ℝ (eucGrad V x)).integrable_comp hint_id
  have hsum_int :
      (∫ u in annulus0 1 ‖x‖, ⟪eucGrad V x, u⟫ ∂(ν x)) + kerGen ν V x =
        ∫ u, levyTypeIntegrand V x u ∂(ν x) := by
    rw [kerGen_apply, ← integral_indicator (measurableSet_annulus0 1 ‖x‖),
      ← integral_add hint_ann hint_ker]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [levyTypeIntegrand_apply]
    by_cases hu1 : ‖u‖ < 1
    · have hux : ‖u‖ < ‖x‖ := hu1.trans hx
      simp [hu1, hux]
    · have hu1' : 1 ≤ ‖u‖ := not_lt.mp hu1
      by_cases hux : ‖u‖ < ‖x‖
      · simp [hu1, hu1', hux]
      · simp [hu1, hux]
  rw [levyTypeOp_apply, driftGen_apply, inner_add_right,
    real_inner_comm (eucGrad V x) (ℓ x), hcomm, add_assoc, hsum_int]

/-- Exact splitting of the kernel part into small-jump ball and tail parts:
$\mathcal{L}^{\mathrm{ker}} V(x) =
\mathcal{L}^{\mathrm{ball}} V(x) + \mathcal{L}^{\mathrm{tail}} V(x)$. -/
theorem kerGen_eq_ballGen_add_tailGen
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam1 : lam < 1)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    kerGen ν V x = ballGen ν lam V x + tailGen ν lam V x := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) (ν x) :=
    integrable_kerGenIntegrand hV hν hx.le
  have hrx : ‖x‖ ^ lam < ‖x‖ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx hlam1
  have hsplit : kerGen ν V x =
      (∫ u in openBall0 (‖x‖ ^ lam),
        (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) +
      (∫ u in complBall0 (‖x‖ ^ lam),
        (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) :=
    (integral_add_compl (measurableSet_openBall0 (‖x‖ ^ lam)) hint).symm
  have hball :
      (∫ u in openBall0 (‖x‖ ^ lam),
        (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) =
      ballGen ν lam V x := by
    rw [ballGen_apply]
    refine setIntegral_congr_fun (measurableSet_openBall0 (‖x‖ ^ lam)) fun u hu ↦ ?_
    rw [mem_openBall0_iff] at hu
    split_ifs with h
    · rfl
    · exact absurd (hu.trans hrx) h
  have htail :
      (∫ u in complBall0 (‖x‖ ^ lam),
        (V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) =
      tailGen ν lam V x := by
    rw [tailGen_apply]
    refine setIntegral_congr_fun (measurableSet_complBall0 (‖x‖ ^ lam)) fun u hu ↦ ?_
    rw [mem_complBall0_iff] at hu
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hu, h1⟩ h2
    · exact absurd h2.2 h1
    · rfl
  rw [hsplit, hball, htail]

/-- Exact splitting of the tail part into intermediate big jumps and large jumps:
$\mathcal{L}^{\mathrm{tail}} V(x) =
\mathcal{L}^{\mathrm{big}} V(x) + \mathcal{L}^{\mathrm{large}} V(x)$. -/
theorem tailGen_eq_bigGen_add_largeGen
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam1 : lam < 1)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    tailGen ν lam V x = bigGen ν lam V x + largeGen ν V x := by
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) (ν x) :=
    integrable_kerGenIntegrand hV hν hx.le
  have hrx : ‖x‖ ^ lam < ‖x‖ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx hlam1
  have hunion :
      complBall0 (d := d) (‖x‖ ^ lam) = annulus0 (‖x‖ ^ lam) ‖x‖ ∪ complBall0 ‖x‖ := by
    ext u
    simp only [mem_complBall0_iff, mem_union, mem_annulus0_iff]
    exact ⟨fun hu ↦ (lt_or_ge ‖u‖ ‖x‖).imp (fun hlt ↦ ⟨hu, hlt⟩) id,
      fun h ↦ h.elim (fun hu ↦ hu.1) (fun hu ↦ hrx.le.trans hu)⟩
  have hdisj : Disjoint (annulus0 (d := d) (‖x‖ ^ lam) ‖x‖) (complBall0 ‖x‖) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact absurd (mem_annulus0_iff.mp hu1).2 (not_lt.mpr (mem_complBall0_iff.mp hu2))
  have hint_big : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0)
      (annulus0 (‖x‖ ^ lam) ‖x‖) (ν x) := by
    refine hint.integrableOn.congr_fun (fun u hu ↦ ?_) (measurableSet_annulus0 _ _)
    rw [mem_annulus0_iff] at hu
    simp [hu.1, hu.2]
  have hint_large : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0)
      (complBall0 ‖x‖) (ν x) := by
    refine hint.integrableOn.congr_fun (fun u hu ↦ ?_) (measurableSet_complBall0 _)
    have hnot : ¬(‖u‖ < ‖x‖) := not_lt.mpr (mem_complBall0_iff.mp hu)
    simp [hnot]
  rw [tailGen_apply, hunion,
    setIntegral_union hdisj (measurableSet_complBall0 ‖x‖) hint_big hint_large]
  have h1 :
      (∫ u in annulus0 (‖x‖ ^ lam) ‖x‖,
        (V (x + u) - V x -
          if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) =
      bigGen ν lam V x := by
    rw [bigGen_apply]
    refine setIntegral_congr_fun (measurableSet_annulus0 _ _) fun u hu ↦ ?_
    rw [mem_annulus0_iff] at hu
    simp [hu.1, hu.2]
  have h2 :
      (∫ u in complBall0 ‖x‖,
        (V (x + u) - V x -
          if ‖x‖ ^ lam ≤ ‖u‖ ∧ ‖u‖ < ‖x‖ then ⟪eucGrad V x, u⟫ else 0) ∂(ν x)) =
      largeGen ν V x := by
    rw [largeGen_apply]
    refine setIntegral_congr_fun (measurableSet_complBall0 ‖x‖) fun u hu ↦ ?_
    have hnot : ¬(‖u‖ < ‖x‖) := not_lt.mpr (mem_complBall0_iff.mp hu)
    simp [hnot]
  rw [h1, h2]

/-- Full four-part splitting of the Lévy-type generator:
$L V(x) = \mathcal{L}^{\mathrm{drift}} V(x) + \mathcal{L}^{\mathrm{ball}} V(x) +
\mathcal{L}^{\mathrm{big}} V(x) + \mathcal{L}^{\mathrm{large}} V(x)$. -/
theorem levyTypeOp_eq_driftGen_add_ballGen_add_bigGen_add_largeGen
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam1 : lam < 1)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    levyTypeOp ℓ ν V x =
      driftGen ℓ ν V x + ballGen ν lam V x + bigGen ν lam V x + largeGen ν V x := by
  rw [levyTypeOp_eq_driftGen_add_kerGen ℓ hV hν hx,
    kerGen_eq_ballGen_add_tailGen hlam1 hV hν hx,
    tailGen_eq_bigGen_add_largeGen hlam1 hV hν hx]
  ring

/-- Integrability of the small-jump ball integrand on $\mathcal{B}(\|x\|^\lambda)$. -/
theorem integrableOn_ballGen_integrand
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ} (hlam1 : lam < 1)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    IntegrableOn (fun u ↦ V (x + u) - V x - ⟪eucGrad V x, u⟫)
      (openBall0 (‖x‖ ^ lam)) (ν x) := by
  have hrx : ‖x‖ ^ lam < ‖x‖ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx hlam1
  refine (integrable_kerGenIntegrand hV hν hx.le).integrableOn.congr_fun
    (fun u hu ↦ ?_) (measurableSet_openBall0 (‖x‖ ^ lam))
  simp [(mem_openBall0_iff.mp hu).trans hrx]

/-- Integrability of the intermediate big-jump integrand on
$\mathcal{A}(\|x\|^\lambda, \|x\|)$. -/
theorem integrableOn_bigGen_integrand
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    IntegrableOn (fun u ↦ V (x + u) - V x - ⟪eucGrad V x, u⟫)
      (annulus0 (‖x‖ ^ lam) ‖x‖) (ν x) := by
  refine (integrable_kerGenIntegrand hV hν hx.le).integrableOn.congr_fun
    (fun u hu ↦ ?_) (measurableSet_annulus0 (‖x‖ ^ lam) ‖x‖)
  simp [(mem_annulus0_iff.mp hu).2]

/-- Integrability of the large-jump integrand on $\mathcal{B}^c(\|x\|)$. -/
theorem integrableOn_largeGen_integrand
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : V ∈ levyTypeDomain ν)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    IntegrableOn (fun u ↦ V (x + u) - V x) (complBall0 ‖x‖) (ν x) := by
  refine (integrable_kerGenIntegrand hV hν hx.le).integrableOn.congr_fun
    (fun u hu ↦ ?_) (measurableSet_complBall0 ‖x‖)
  have hnot : ¬(‖u‖ < ‖x‖) := not_lt.mpr (mem_complBall0_iff.mp hu)
  simp [hnot]

/-- Polar-angle formula for the drift component of $V(x) = 1 + \varphi(x)^p$:
$\mathcal{L}^{\mathrm{drift}} V(x) = p \|x\|^{p - 1} \bigl(\|\ell(x)\| \gamma_{x, \ell(x)} +
\int_{\mathcal{A}(1, \|x\|)} \|u\| \gamma_{x, u}\,\nu(x, \mathrm{d}u)\bigr)$ for $\|x\| > 1$. -/
theorem driftGen_radialPowerLyapunov_eq
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (p : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    driftGen ℓ ν (radialPowerLyapunov p φ) x =
      p * ‖x‖ ^ (p - 1) *
        (‖ℓ x‖ * angleCos x (ℓ x) + ∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x)) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hgrad : eucGrad (radialPowerLyapunov p φ) x = (p * ‖x‖ ^ (p - 1)) • unitVec x := by
    rw [eucGrad_radialPowerLyapunov hx hφ.2.2.1, unitVec_apply, smul_smul]
    congr 1
    have hrp : ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 2) := by
      calc
        ‖x‖ ^ (p - 1) * ‖x‖⁻¹ = ‖x‖ ^ (p - 1) * ‖x‖ ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
        _ = ‖x‖ ^ (p - 1 + (-1 : ℝ)) := (Real.rpow_add hx_pos (p - 1) (-1)).symm
        _ = ‖x‖ ^ (p - 2) := by ring_nf
    rw [mul_assoc, hrp]
  have hint_id : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (annulus0 1 ‖x‖) (ν x) :=
    integrableOn_annulus_id hν zero_lt_one ‖x‖
  have hcomm : ⟪unitVec x, ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫ =
      ∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x) := by
    have hlin : ⟪unitVec x, ∫ u in annulus0 1 ‖x‖, u ∂(ν x)⟫ =
        (innerSL ℝ (unitVec x)) (∫ u in annulus0 1 ‖x‖, u ∂(ν x)) := rfl
    rw [hlin, ← (innerSL ℝ (unitVec x)).integral_comp_comm hint_id]
    refine setIntegral_congr_fun (measurableSet_annulus0 1 ‖x‖) fun u _ ↦ ?_
    exact inner_unitVec_eq_norm_mul_angleCos x u
  rw [driftGen_apply, hgrad, inner_smul_left, RCLike.conj_to_real, inner_add_right,
    inner_unitVec_eq_norm_mul_angleCos x (ℓ x), hcomm]

/-- Upper bound $|\mathcal{L}^{\mathrm{drift}} V(x)| \le 2 p \phi^{\mathrm{drift}}(x)$ for
$V(x) = 1 + \varphi(x)^p$ with $p > 0$ and $\|x\| > 1$. -/
theorem abs_driftGen_radialPowerLyapunov_le
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {p : ℝ} (hp0 : 0 < p) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    |driftGen ℓ ν (radialPowerLyapunov p φ) x| ≤ 2 * p * phiDrift ℓ ν p x := by
  rw [driftGen_radialPowerLyapunov_eq ℓ p hφ hν hx]
  have hpre_nn : 0 ≤ p * ‖x‖ ^ (p - 1) :=
    mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg x) _)
  set M : ℝ := max ‖ℓ x‖ (∫ u in annulus0 1 ‖x‖, ‖u‖ ∂(ν x))
  have h1 : |‖ℓ x‖ * angleCos x (ℓ x)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg (ℓ x))]
    calc
      ‖ℓ x‖ * |angleCos x (ℓ x)| ≤ ‖ℓ x‖ * 1 :=
        mul_le_mul_of_nonneg_left (abs_angleCos_le_one x (ℓ x)) (norm_nonneg _)
      _ = ‖ℓ x‖ := mul_one _
      _ ≤ M := le_max_left _ _
  have hint_norm : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖) (annulus0 1 ‖x‖) (ν x) :=
    integrableOn_annulus_norm hν zero_lt_one ‖x‖
  have hint_prod : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * angleCos x u)
      (annulus0 1 ‖x‖) (ν x) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * angleCos x u) =
        fun u ↦ ⟪unitVec x, u⟫ := by
      ext u
      exact (inner_unitVec_eq_norm_mul_angleCos x u).symm
    rw [heq]
    exact (innerSL ℝ (unitVec x)).integrable_comp (integrableOn_annulus_id hν zero_lt_one ‖x‖)
  have h2 : |∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x)| ≤ M := by
    calc
      |∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x)|
          ≤ ∫ u in annulus0 1 ‖x‖, |‖u‖ * angleCos x u| ∂(ν x) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * angleCos x u)
      _ ≤ ∫ u in annulus0 1 ‖x‖, ‖u‖ ∂(ν x) := by
        refine integral_mono hint_prod.norm hint_norm fun u ↦ ?_
        rw [abs_mul, abs_of_nonneg (norm_nonneg u)]
        exact mul_le_of_le_one_right (norm_nonneg u) (abs_angleCos_le_one x u)
      _ ≤ M := le_max_right _ _
  calc
    |p * ‖x‖ ^ (p - 1) *
        (‖ℓ x‖ * angleCos x (ℓ x) + ∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x))|
        = p * ‖x‖ ^ (p - 1) *
            |‖ℓ x‖ * angleCos x (ℓ x) + ∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(ν x)| := by
          rw [abs_mul, abs_of_nonneg hpre_nn]
    _ ≤ p * ‖x‖ ^ (p - 1) * (M + M) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hpre_nn
    _ = 2 * p * (‖x‖ ^ (p - 1) * M) := by ring
    _ = 2 * p * phiDrift ℓ ν p x := rfl

/-- Existence of a directional factor $\zeta \in [-2, 2]$ such that
$\mathcal{L}^{\mathrm{drift}} V(x) \le -p \zeta \phi^{\mathrm{drift}}(x)$ for
$V(x) = 1 + \varphi(x)^p$ with $p > 0$ and $\|x\| > 1$. -/
theorem exists_zeta_driftGen_le
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {p : ℝ} (hp0 : 0 < p) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖) :
    ∃ ζ ∈ Set.Icc (-2 : ℝ) 2,
      driftGen ℓ ν (radialPowerLyapunov p φ) x ≤ -p * ζ * phiDrift ℓ ν p x := by
  have habs := abs_driftGen_radialPowerLyapunov_le ℓ hp0 hφ hν hx
  rcases eq_or_lt_of_le (phiDrift_nonneg ℓ ν p x) with hzero | hpos
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [← hzero, mul_zero]
    rw [← hzero, mul_zero] at habs
    exact le_of_abs_le habs
  · have hden : 0 < p * phiDrift ℓ ν p x := mul_pos hp0 hpos
    have hbounds := abs_le.mp habs
    refine ⟨-(driftGen ℓ ν (radialPowerLyapunov p φ) x) / (p * phiDrift ℓ ν p x), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hden]
      linarith [hbounds.2]
    · rw [div_le_iff₀ hden]
      linarith [hbounds.1]
    · have hmul : -p * (-(driftGen ℓ ν (radialPowerLyapunov p φ) x) / (p * phiDrift ℓ ν p x)) *
          phiDrift ℓ ν p x = driftGen ℓ ν (radialPowerLyapunov p φ) x := by
        field_simp [hp0.ne', hpos.ne']
      exact hmul.ge

end IntegrabilityAndSplitting

/-! ### 5. Asymptotic Constants in `ℝ≥0∞` and Power-Law Lower Bounds -/

section AsymptoticConstants

variable {d : ℕ}

/-- Asymptotic small-jump anisotropy ratio
$C^{\mathrm{ball}} = \limsup_{\|x\| \to \infty}
\frac{\phi^{\mathrm{ball}}_+(x)}{\phi^{\mathrm{ball}}_-(x)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def cBall (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (phiBallPos ν p lam x) / ENNReal.ofReal (phiBallNeg ν p lam x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cBall`. -/
theorem cBall_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) :
    cBall ν p lam = Filter.limsup
      (fun x ↦ ENNReal.ofReal (phiBallPos ν p lam x) / ENNReal.ofReal (phiBallNeg ν p lam x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Asymptotic big-jump-to-drift ratio
$C^{\mathrm{big}} = \limsup_{\|x\| \to \infty}
\frac{\phi^{\mathrm{big}}(x)}{\phi^{\mathrm{drift}}(x)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def cBig (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (phiBig ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cBig`. -/
theorem cBig_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p lam : ℝ) :
    cBig ℓ ν p lam = Filter.limsup
      (fun x ↦ ENNReal.ofReal (phiBig ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Asymptotic large-jump-to-drift ratio
$C^{\mathrm{large}} = \limsup_{\|x\| \to \infty}
\frac{\phi^{\mathrm{large}}(x)}{\phi^{\mathrm{drift}}(x)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def cLarge (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (phiLarge ν p x) / ENNReal.ofReal (phiDrift ℓ ν p x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cLarge`. -/
theorem cLarge_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p : ℝ) :
    cLarge ℓ ν p = Filter.limsup
      (fun x ↦ ENNReal.ofReal (phiLarge ν p x) / ENNReal.ofReal (phiDrift ℓ ν p x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Asymptotic tail-to-ball ratio
$C^{\mathrm{tail}} = \limsup_{\|x\| \to \infty}
\frac{\max(\phi^{\mathrm{big}}(x), \phi^{\mathrm{large}}(x))}{\phi^{\mathrm{ball}}_-(x)}$
in $\mathbb{R}_{\ge 0}^\infty$. -/
def cTail (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (max (phiBig ν p lam x) (phiLarge ν p x)) /
      ENNReal.ofReal (phiBallNeg ν p lam x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cTail`. -/
theorem cTail_def (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) :
    cTail ν p lam = Filter.limsup
      (fun x ↦ ENNReal.ofReal (max (phiBig ν p lam x) (phiLarge ν p x)) /
        ENNReal.ofReal (phiBallNeg ν p lam x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Upper asymptotic ball-to-drift ratio
$\tilde{C}^{\mathrm{drift}}_+ = \limsup_{\|x\| \to \infty}
\frac{\phi^{\mathrm{ball}}_+(x)}{\phi^{\mathrm{drift}}(x)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def cTildeDriftPos (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun x ↦ ENNReal.ofReal (phiBallPos ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cTildeDriftPos`. -/
theorem cTildeDriftPos_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p lam : ℝ) :
    cTildeDriftPos ℓ ν p lam = Filter.limsup
      (fun x ↦ ENNReal.ofReal (phiBallPos ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Lower asymptotic ball-to-drift ratio
$\tilde{C}^{\mathrm{drift}}_- = \liminf_{\|x\| \to \infty}
\frac{\phi^{\mathrm{ball}}_-(x)}{\phi^{\mathrm{drift}}(x)}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def cTildeDriftNeg (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) : ℝ≥0∞ :=
  Filter.liminf
    (fun x ↦ ENNReal.ofReal (phiBallNeg ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
    (cobounded (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `cTildeDriftNeg`. -/
theorem cTildeDriftNeg_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p lam : ℝ) :
    cTildeDriftNeg ℓ ν p lam = Filter.liminf
      (fun x ↦ ENNReal.ofReal (phiBallNeg ν p lam x) / ENNReal.ofReal (phiDrift ℓ ν p x))
      (cobounded (EuclideanSpace ℝ (Fin d))) := rfl

/-- Polynomial lower bound $\phi^{\mathrm{drift}}(x) \ge K \|x\|^\gamma$ for $\|x\|$ large enough
with $K > 0$ and $\gamma > 0$. -/
def HasDriftLowerBound (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p K γ : ℝ) : Prop :=
  0 < K ∧ 0 < γ ∧
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiDrift ℓ ν p x

/-- Definitional unfolding of `HasDriftLowerBound`. -/
theorem hasDriftLowerBound_def (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p K γ : ℝ) :
    HasDriftLowerBound ℓ ν p K γ = (0 < K ∧ 0 < γ ∧
      ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiDrift ℓ ν p x) := rfl

/-- Characterization of `HasDriftLowerBound`. -/
@[simp, grind =]
theorem hasDriftLowerBound_iff {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {p K γ : ℝ} :
    HasDriftLowerBound ℓ ν p K γ ↔ (0 < K ∧ 0 < γ ∧
      ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiDrift ℓ ν p x) :=
  Iff.rfl

/-- Polynomial lower bound $\phi^{\mathrm{ball}}_-(x) \ge K \|x\|^\gamma$ for $\|x\|$ large enough
with $K > 0$ and $\gamma > 0$. -/
def HasBallNegLowerBound (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam K γ : ℝ) : Prop :=
  0 < K ∧ 0 < γ ∧
    ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiBallNeg ν p lam x

/-- Definitional unfolding of `HasBallNegLowerBound`. -/
theorem hasBallNegLowerBound_def
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p lam K γ : ℝ) :
    HasBallNegLowerBound ν p lam K γ = (0 < K ∧ 0 < γ ∧
      ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiBallNeg ν p lam x) := rfl

/-- Characterization of `HasBallNegLowerBound`. -/
@[simp, grind =]
theorem hasBallNegLowerBound_iff
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {p lam K γ : ℝ} :
    HasBallNegLowerBound ν p lam K γ ↔ (0 < K ∧ 0 < γ ∧
      ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), K * ‖x‖ ^ γ ≤ phiBallNeg ν p lam x) :=
  Iff.rfl

/-- Pointwise dominance $\phi^{\mathrm{ball}}_-(x) \le \phi^{\mathrm{ball}}_+(x)$ for any Lévy
measure $\nu(x, \cdot)$. -/
theorem phiBallNeg_le_phiBallPos
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) :
    phiBallNeg ν p lam x ≤ phiBallPos ν p lam x := by
  rw [phiBallNeg_apply, phiBallPos_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg x) _)
  refine integral_mono
    (integrableOn_openBall_norm_sq_mul_angleCos_sq hν (‖x‖ ^ lam))
    (integrableOn_openBall_norm_sq hν (‖x‖ ^ lam))
    fun u ↦ ?_
  calc
    ‖u‖ ^ 2 * angleCos x u ^ 2 ≤ ‖u‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (angleCos_sq_le_one x u) (sq_nonneg _)
    _ = ‖u‖ ^ 2 := mul_one _

private lemma cobounded_neBot_of_pos (hd : 0 < d) :
    (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := by
  rw [Filter.hasBasis_cobounded_norm.neBot_iff]
  intro R _
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨(max R 0) • e, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (le_max_right R 0), he, mul_one]
  exact le_max_left R 0

/-- Ordering $\tilde{C}^{\mathrm{drift}}_- \le \tilde{C}^{\mathrm{drift}}_+$ for $d > 0$ and
every Lévy kernel $\nu$. -/
theorem cTildeDriftNeg_le_cTildeDriftPos (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (hν : ∀ x, IsLevyMeasure (ν x)) :
    cTildeDriftNeg ℓ ν p lam ≤ cTildeDriftPos ℓ ν p lam := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_of_pos hd
  rw [cTildeDriftNeg_def, cTildeDriftPos_def]
  refine le_trans Filter.liminf_le_limsup
    (Filter.limsup_le_limsup (Eventually.of_forall fun x ↦ ?_))
  exact ENNReal.div_le_div_right
    (ENNReal.ofReal_le_ofReal (phiBallNeg_le_phiBallPos ν p lam (hν x))) _

/-- Lower bound $1 \le C^{\mathrm{ball}}$ whenever $\nu(x, \cdot)$ is a Lévy measure for all $x$
and $\phi^{\mathrm{ball}}_-(x) > 0$ frequently as $\|x\| \to \infty$. -/
theorem one_le_cBall
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (p lam : ℝ) (hν : ∀ x, IsLevyMeasure (ν x))
    (hpos : ∃ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), 0 < phiBallNeg ν p lam x) :
    1 ≤ cBall ν p lam := by
  rw [cBall_def, Filter.limsup_eq]
  refine le_sInf fun a ha ↦ ?_
  obtain ⟨x, hxle, hxpos⟩ := (ha.and_frequently hpos).exists
  have hle : phiBallNeg ν p lam x ≤ phiBallPos ν p lam x :=
    phiBallNeg_le_phiBallPos ν p lam (hν x)
  have h1 : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (phiBallPos ν p lam x) / ENNReal.ofReal (phiBallNeg ν p lam x) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hxpos).ne')
      (Or.inr ENNReal.ofReal_ne_top)).mpr (by rw [one_mul]; exact ENNReal.ofReal_le_ofReal hle)
  exact h1.trans hxle

/-- Lower bound $1 \le C^{\mathrm{ball}}$ under `HasBallNegLowerBound` for $d > 0$. -/
theorem HasBallNegLowerBound.one_le_cBall (hd : 0 < d)
    {ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {p lam K γ : ℝ} (hν : ∀ x, IsLevyMeasure (ν x))
    (hlow : HasBallNegLowerBound ν p lam K γ) :
    1 ≤ cBall ν p lam := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_of_pos hd
  refine Papers.arxiv_2509_19177.one_le_cBall ν p lam hν ?_
  refine (hlow.2.2.and (tendsto_norm_cobounded_atTop.eventually
    (eventually_ge_atTop (1 : ℝ)))).frequently.mono fun x ⟨hx_low, hx1⟩ ↦ ?_
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  exact lt_of_lt_of_le (mul_pos hlow.1 (Real.rpow_pos_of_pos hx_pos γ)) hx_low

end AsymptoticConstants

end Papers.arxiv_2509_19177
