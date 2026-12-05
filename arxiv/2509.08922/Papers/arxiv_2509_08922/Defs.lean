module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nikitin, "On planar harmonic functions
   with identical Jacobians", arXiv:2509.08922, https://arxiv.org/abs/2509.08922. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Lewy
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Definitions and Algebraic Identities for Planar Harmonic Functions with Identical Jacobians

This module defines the paper-specific differential operators, Jacobian type predicates, Möbius
automorphism parametrization, and the four-parameter family $\mathcal{J}$ from Ivan Nikitin,
*On planar harmonic functions with identical Jacobians* (`arXiv:2509.08922`, `Nikitin.tex`),
built directly on canonical `Mathlib` and `PaperLib` carriers:
`InnerProductSpace.HarmonicOnNhd`, `Complex.planarWirtingerDeriv`,
`Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`, `Complex.IsSensePreservingOn`,
`Complex.harmonicDilatation`, and `Complex.planarRealLinear`.

## Main definitions

* `Papers.arxiv_2509_08922.wirtingerMixedDeriv`: the mixed Wirtinger derivative
  $u_{z\bar z}$ of a real-valued function $u : \mathbb{C} \to \mathbb{R}$.
* `Papers.arxiv_2509_08922.negLogDerivZZBar`, `Papers.arxiv_2509_08922.negLogMixedReal`,
  `Papers.arxiv_2509_08922.auxHarmonicR`, `Papers.arxiv_2509_08922.auxSchwarzianQ`:
  the differential expressions $(-\ln J)_{z\bar z}$, $R = \ln(-J^2 (\ln J)_{z\bar z})$, and
  $Q = 2(\ln(-\ln J)_{z\bar z})_{zz} - (\ln(-\ln J)_{z\bar z})_z^2$ from Theorem A.
* `Papers.arxiv_2509_08922.IsFirstTypeJacobian`,
  `Papers.arxiv_2509_08922.IsSecondTypeJacobian`,
  `Papers.arxiv_2509_08922.HasFirstTypeJacobian`,
  `Papers.arxiv_2509_08922.HasSecondTypeJacobian`:
  Jacobians of the first and second type on the open unit disk `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2509_08922.discMobiusAut`: Möbius automorphisms
  $T(w) = e^{i\gamma}(w + z_0)/(1 + \overline{z_0} w)$ of the unit disk.
* `Papers.arxiv_2509_08922.phaseRotate`, `Papers.arxiv_2509_08922.affineShear`,
  `Papers.arxiv_2509_08922.jacobianFamilyMember`, `Papers.arxiv_2509_08922.jacobianFamily`:
  the operators $R_{\alpha,\beta}$, $A_{\alpha,\beta,z_0}$, and family $\mathcal{J}$ of
  equations (2) and (3) in `Nikitin.tex`.
* `Papers.arxiv_2509_08922.specialFamilyMember`: the special-case family
  $f_{\alpha,\beta,z_0,C}$ for $J = 1 - |v|^2$ in Section 2 of `Nikitin.tex`.
-/

public section

namespace Papers.arxiv_2509_08922

open Complex InnerProductSpace Metric Real Set
open scoped ComplexConjugate

/-! ### Wirtinger differential expressions from Theorem A -/

/-- The mixed Wirtinger derivative $u_{z\bar z} = \partial_{\bar z} \partial_z u$ of a
real-valued function `u : ℂ → ℝ` viewed as a complex-valued function. -/
noncomputable def wirtingerMixedDeriv (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  planarWirtingerDerivBar (planarWirtingerDeriv (fun w ↦ (u w : ℂ))) z

/-- Function-level unfolding of `wirtingerMixedDeriv`. -/
lemma wirtingerMixedDeriv_def (u : ℂ → ℝ) :
    wirtingerMixedDeriv u =
      fun z ↦ planarWirtingerDerivBar (planarWirtingerDeriv (fun w ↦ (u w : ℂ))) z := by rfl

/-- Pointwise evaluation of `wirtingerMixedDeriv`. -/
@[simp]
lemma wirtingerMixedDeriv_apply (u : ℂ → ℝ) (z : ℂ) :
    wirtingerMixedDeriv u z =
      planarWirtingerDerivBar (planarWirtingerDeriv (fun w ↦ (u w : ℂ))) z := by rfl

/-- The expression $(-\ln J)_{z\bar z}$ from equation (1) of `Nikitin.tex`. -/
noncomputable def negLogDerivZZBar (J : ℂ → ℝ) (z : ℂ) : ℂ :=
  wirtingerMixedDeriv (fun w ↦ -Real.log (J w)) z

/-- Function-level unfolding of `negLogDerivZZBar`. -/
lemma negLogDerivZZBar_def (J : ℂ → ℝ) :
    negLogDerivZZBar J = fun z ↦ wirtingerMixedDeriv (fun w ↦ -Real.log (J w)) z := by rfl

/-- Pointwise evaluation of `negLogDerivZZBar`. -/
@[simp]
lemma negLogDerivZZBar_apply (J : ℂ → ℝ) (z : ℂ) :
    negLogDerivZZBar J z = wirtingerMixedDeriv (fun w ↦ -Real.log (J w)) z := by rfl

/-- Real part of $(-\ln J)_{z\bar z}$ (which equals $(-\ln J)_{z\bar z}$ whenever `J` is
positive and $C^2$). -/
noncomputable def negLogMixedReal (J : ℂ → ℝ) (z : ℂ) : ℝ :=
  (negLogDerivZZBar J z).re

/-- Function-level unfolding of `negLogMixedReal`. -/
lemma negLogMixedReal_def (J : ℂ → ℝ) :
    negLogMixedReal J = fun z ↦ (negLogDerivZZBar J z).re := by rfl

/-- Pointwise evaluation of `negLogMixedReal`. -/
@[simp]
lemma negLogMixedReal_apply (J : ℂ → ℝ) (z : ℂ) :
    negLogMixedReal J z = (negLogDerivZZBar J z).re := by rfl

/-- The auxiliary function $R = \ln(-J^2 (\ln J)_{z\bar z}) = \ln(J^2 (-\ln J)_{z\bar z})$
from Theorem A, part 2 of `Nikitin.tex`. -/
noncomputable def auxHarmonicR (J : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.log (J z ^ 2 * negLogMixedReal J z)

/-- Function-level unfolding of `auxHarmonicR`. -/
lemma auxHarmonicR_def (J : ℂ → ℝ) :
    auxHarmonicR J = fun z ↦ Real.log (J z ^ 2 * negLogMixedReal J z) := by rfl

/-- Pointwise evaluation of `auxHarmonicR`. -/
@[simp]
lemma auxHarmonicR_apply (J : ℂ → ℝ) (z : ℂ) :
    auxHarmonicR J z = Real.log (J z ^ 2 * negLogMixedReal J z) := by rfl

/-- The auxiliary holomorphic expression
$Q = 2(\ln(-\ln J)_{z\bar z})_{zz} - (\ln(-\ln J)_{z\bar z})_z^2$ from Theorem A, part 2 of
`Nikitin.tex`. -/
noncomputable def auxSchwarzianQ (J : ℂ → ℝ) (z : ℂ) : ℂ :=
  2 * planarWirtingerDeriv
        (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ))) z -
      (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ)) z) ^ 2

/-- Function-level unfolding of `auxSchwarzianQ`. -/
lemma auxSchwarzianQ_def (J : ℂ → ℝ) :
    auxSchwarzianQ J = fun z ↦
      2 * planarWirtingerDeriv
            (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ))) z -
          (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ)) z) ^ 2 := by rfl

/-- Pointwise evaluation of `auxSchwarzianQ`. -/
@[simp]
lemma auxSchwarzianQ_apply (J : ℂ → ℝ) (z : ℂ) :
    auxSchwarzianQ J z =
      2 * planarWirtingerDeriv
            (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ))) z -
          (planarWirtingerDeriv (fun w ↦ (Real.log (negLogMixedReal J w) : ℂ)) z) ^ 2 := by rfl

/-! ### First-type and second-type Jacobians -/

/-- A function `J : ℂ → ℝ` is a Jacobian of a sense-preserving harmonic function on the open
unit disk `ball (0 : ℂ) 1`. -/
def IsSensePreservingHarmonicJacobian (J : ℂ → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    EqOn (complexJacobian f) J (ball (0 : ℂ) 1)

/-- Predicate-level unfolding of `IsSensePreservingHarmonicJacobian`. -/
lemma isSensePreservingHarmonicJacobian_def (J : ℂ → ℝ) :
    IsSensePreservingHarmonicJacobian J =
      (∃ f : ℂ → ℂ, HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        EqOn (complexJacobian f) J (ball (0 : ℂ) 1)) := by rfl

/-- Characterization of `IsSensePreservingHarmonicJacobian`. -/
@[simp]
lemma isSensePreservingHarmonicJacobian_iff {J : ℂ → ℝ} :
    IsSensePreservingHarmonicJacobian J ↔
      ∃ f : ℂ → ℂ, HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        EqOn (complexJacobian f) J (ball (0 : ℂ) 1) := by exact Iff.rfl

/-- A Jacobian of a sense-preserving harmonic function on $\mathbb{D}$ is of the *first type*
(`Nikitin.tex`, Section 1) if $\ln J$ is harmonic on $\mathbb{D}$. -/
def IsFirstTypeJacobian (J : ℂ → ℝ) : Prop :=
  IsSensePreservingHarmonicJacobian J ∧
    HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1)

/-- Predicate-level unfolding of `IsFirstTypeJacobian`. -/
lemma isFirstTypeJacobian_def (J : ℂ → ℝ) :
    IsFirstTypeJacobian J =
      (IsSensePreservingHarmonicJacobian J ∧
        HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1)) := by rfl

/-- Characterization of `IsFirstTypeJacobian`. -/
@[simp]
lemma isFirstTypeJacobian_iff {J : ℂ → ℝ} :
    IsFirstTypeJacobian J ↔
      IsSensePreservingHarmonicJacobian J ∧
        HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1) := by exact Iff.rfl

/-- A Jacobian of a sense-preserving harmonic function on $\mathbb{D}$ is of the *second type*
(`Nikitin.tex`, Section 1) if it is not of the first type, i.e., $\ln J$ is not harmonic on
$\mathbb{D}$. -/
def IsSecondTypeJacobian (J : ℂ → ℝ) : Prop :=
  IsSensePreservingHarmonicJacobian J ∧
    ¬ HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1)

/-- Predicate-level unfolding of `IsSecondTypeJacobian`. -/
lemma isSecondTypeJacobian_def (J : ℂ → ℝ) :
    IsSecondTypeJacobian J =
      (IsSensePreservingHarmonicJacobian J ∧
        ¬ HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1)) := by rfl

/-- Characterization of `IsSecondTypeJacobian`. -/
@[simp]
lemma isSecondTypeJacobian_iff {J : ℂ → ℝ} :
    IsSecondTypeJacobian J ↔
      IsSensePreservingHarmonicJacobian J ∧
        ¬ HarmonicOnNhd (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1) := by exact Iff.rfl

/-- A function `f : ℂ → ℂ` is sense-preserving harmonic on $\mathbb{D}$ with Jacobian of the
first type. -/
def HasFirstTypeJacobian (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1)

/-- Predicate-level unfolding of `HasFirstTypeJacobian`. -/
lemma hasFirstTypeJacobian_def (f : ℂ → ℂ) :
    HasFirstTypeJacobian f =
      (HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1)) := by rfl

/-- Characterization of `HasFirstTypeJacobian`. -/
@[simp]
lemma hasFirstTypeJacobian_iff {f : ℂ → ℂ} :
    HasFirstTypeJacobian f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1) := by exact Iff.rfl

/-- A function `f : ℂ → ℂ` is sense-preserving harmonic on $\mathbb{D}$ with Jacobian of the
second type. -/
def HasSecondTypeJacobian (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    ¬ HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1)

/-- Predicate-level unfolding of `HasSecondTypeJacobian`. -/
lemma hasSecondTypeJacobian_def (f : ℂ → ℂ) :
    HasSecondTypeJacobian f =
      (HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ¬ HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1)) := by rfl

/-- Characterization of `HasSecondTypeJacobian`. -/
@[simp]
lemma hasSecondTypeJacobian_iff {f : ℂ → ℂ} :
    HasSecondTypeJacobian f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ¬ HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1) := by
  exact Iff.rfl

/-! ### Möbius automorphisms of the unit disk -/

/-- Möbius automorphism of the open unit disk parametrized as
$T_{\gamma, z_0}(w) = e^{i\gamma} \frac{w + z_0}{1 + \overline{z_0} w}$ for $\gamma \in \mathbb{R}$
and $z_0 \in \mathbb{D}$ (as in `Nikitin.tex`, Section 2). -/
noncomputable def discMobiusAut (γ : ℝ) (z₀ w : ℂ) : ℂ :=
  Complex.exp (I * (γ : ℂ)) * ((w + z₀) / (1 + conj z₀ * w))

/-- Function-level unfolding of `discMobiusAut`. -/
lemma discMobiusAut_def (γ : ℝ) (z₀ : ℂ) :
    discMobiusAut γ z₀ = fun w ↦
      Complex.exp (I * (γ : ℂ)) * ((w + z₀) / (1 + conj z₀ * w)) := by rfl

/-- Pointwise evaluation of `discMobiusAut`. -/
@[simp]
lemma discMobiusAut_apply (γ : ℝ) (z₀ w : ℂ) :
    discMobiusAut γ z₀ w =
      Complex.exp (I * (γ : ℂ)) * ((w + z₀) / (1 + conj z₀ * w)) := by rfl

/-- At `γ = 0` and `z₀ = 0`, `discMobiusAut` is the identity. -/
lemma discMobiusAut_zero (w : ℂ) : discMobiusAut 0 0 w = w := by
  simp [discMobiusAut_apply]

/-- For `‖z₀‖ < 1` and `‖w‖ < 1`, the denominator `1 + conj z₀ * w` is nonzero. -/
lemma one_add_conj_mul_ne_zero {z₀ w : ℂ} (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    1 + conj z₀ * w ≠ 0 := by
  intro h
  have h1 : ‖conj z₀ * w‖ = 1 := by
    have : conj z₀ * w = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one]
  have h2 : ‖conj z₀ * w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    calc ‖z₀‖ * ‖w‖ ≤ ‖z₀‖ * 1 := by gcongr
      _ = ‖z₀‖ := mul_one _
      _ < 1 := hz₀
  linarith

/-- Key norm identity `‖1 + conj z₀ * w‖ ^ 2 - ‖w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2)`. -/
lemma norm_sq_one_add_conj_mul_sub_norm_sq_add (z₀ w : ℂ) :
    ‖1 + conj z₀ * w‖ ^ 2 - ‖w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  have h1 : ‖1 + conj z₀ * w‖ ^ 2 =
      1 + 2 * (conj z₀ * w).re + ‖z₀‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_mul,
      Complex.normSq_conj, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, one_mul]
    ring
  have h2 : ‖w + z₀‖ ^ 2 =
      ‖w‖ ^ 2 + 2 * (w * conj z₀).re + ‖z₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.sq_norm, Complex.sq_norm]
    ring
  have hre : (conj z₀ * w).re = (w * conj z₀).re := by rw [mul_comm]
  rw [h1, h2, hre]
  ring

/-- `discMobiusAut γ z₀` maps the open unit disk into itself for `z₀ ∈ ball 0 1`. -/
lemma discMobiusAut_mem_ball {γ : ℝ} {z₀ w : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    discMobiusAut γ z₀ w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz₀ hw ⊢
  have hden : 1 + conj z₀ * w ≠ 0 := one_add_conj_mul_ne_zero hz₀ hw
  have hpos : 0 < ‖1 + conj z₀ * w‖ := norm_pos_iff.mpr hden
  have hnorm_exp : ‖Complex.exp (I * (γ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I γ
  rw [discMobiusAut_apply, norm_mul, hnorm_exp, one_mul, norm_div, div_lt_one hpos]
  have hdiff : ‖1 + conj z₀ * w‖ ^ 2 - ‖w + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    norm_sq_one_add_conj_mul_sub_norm_sq_add z₀ w
  have hz₀_sq : ‖z₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg z₀]
  have hw_sq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hsq : ‖w + z₀‖ ^ 2 < ‖1 + conj z₀ * w‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (w + z₀), norm_nonneg (1 + conj z₀ * w)]

/-- Derivative of `discMobiusAut γ z₀`. -/
lemma hasDerivAt_discMobiusAut (γ : ℝ) {z₀ w : ℂ} (hden : 1 + conj z₀ * w ≠ 0) :
    HasDerivAt (discMobiusAut γ z₀)
      (Complex.exp (I * (γ : ℂ)) * (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / (1 + conj z₀ * w) ^ 2)) w := by
  have hnum : HasDerivAt (fun ζ : ℂ ↦ ζ + z₀) 1 w := (hasDerivAt_id w).add_const z₀
  have hden' : HasDerivAt (fun ζ : ℂ ↦ 1 + conj z₀ * ζ) (conj z₀) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj z₀)).const_add 1
  have hdiv := hnum.div hden' hden
  have hmul := hdiv.const_mul (Complex.exp (I * (γ : ℂ)))
  rw [discMobiusAut_def]
  convert hmul using 1
  have hmul_conj : conj z₀ * z₀ = (‖z₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  push_cast
  rw [← hmul_conj]
  ring

/-- `discMobiusAut γ z₀` is complex-analytic on `ball (0 : ℂ) 1` whenever `z₀ ∈ ball (0 : ℂ) 1`. -/
lemma analyticOnNhd_discMobiusAut {γ : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (discMobiusAut γ z₀) (Metric.ball (0 : ℂ) 1) := by
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  have hdiff : DifferentiableOn ℂ (discMobiusAut γ z₀) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (hasDerivAt_discMobiusAut γ (one_add_conj_mul_ne_zero hz₀ hw)).differentiableAt
      |>.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_ball

/-! ### The family $\mathcal{J}$ and operators $R_{\alpha,\beta}$, $A_{\alpha,\beta,z_0}$ -/

/-- The phase-rotation operator $R_{\alpha,\beta}[h + \bar g](z) = e^{i\alpha} h(z) +
e^{i\beta} \overline{g(z)}$ from equation (3) of `Nikitin.tex`. -/
noncomputable def phaseRotate (α β : ℝ) (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (I * (α : ℂ)) * h z + Complex.exp (I * (β : ℂ)) * conj (g z)

/-- Function-level unfolding of `phaseRotate`. -/
lemma phaseRotate_def (α β : ℝ) (h g : ℂ → ℂ) :
    phaseRotate α β h g =
      fun z ↦ Complex.exp (I * (α : ℂ)) * h z + Complex.exp (I * (β : ℂ)) * conj (g z) := by rfl

/-- Pointwise evaluation of `phaseRotate`. -/
@[simp]
lemma phaseRotate_apply (α β : ℝ) (h g : ℂ → ℂ) (z : ℂ) :
    phaseRotate α β h g z =
      Complex.exp (I * (α : ℂ)) * h z + Complex.exp (I * (β : ℂ)) * conj (g z) := by rfl

/-- At `α = 0, β = 0`, `phaseRotate` recovers `h + conj g`. -/
lemma phaseRotate_zero (h g : ℂ → ℂ) (z : ℂ) :
    phaseRotate 0 0 h g z = h z + conj (g z) := by
  simp [phaseRotate_apply]

/-- The area-preserving real-affine map
$A_{\alpha,\beta,z_0}(z) = (1 - |z_0|^2)^{-1/2}(z + e^{i(\alpha+\beta)} \overline{z_0 z}) + C$
from equation (3) of `Nikitin.tex`. -/
noncomputable def affineShear (α β : ℝ) (z₀ C z : ℂ) : ℂ :=
  ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
      (z + Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj (z₀ * z)) + C

/-- Function-level unfolding of `affineShear`. -/
lemma affineShear_def (α β : ℝ) (z₀ C : ℂ) :
    affineShear α β z₀ C = fun z ↦
      ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
        (z + Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj (z₀ * z)) + C := by rfl

/-- Pointwise evaluation of `affineShear`. -/
@[simp]
lemma affineShear_apply (α β : ℝ) (z₀ C z : ℂ) :
    affineShear α β z₀ C z =
      ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
        (z + Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj (z₀ * z)) + C := by rfl

/-- At `z₀ = 0, C = 0`, `affineShear` is the identity. -/
lemma affineShear_zero (α β : ℝ) (z : ℂ) :
    affineShear α β 0 0 z = z := by
  simp [affineShear_apply]

/-- Expression of `affineShear` via the canonical `Complex.planarRealLinear` map plus a
translation. -/
lemma affineShear_eq_planarRealLinear_add (α β : ℝ) (z₀ C z : ℂ) :
    affineShear α β z₀ C z =
      planarRealLinear
        ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)
        (((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
          Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj z₀) z + C := by
  rw [affineShear_apply, planarRealLinear_apply, map_mul]
  ring

/-- The explicit four-parameter member of the family $\mathcal{J}$ from equation (2) of
`Nikitin.tex`:
$$F(z) = \frac{e^{i\alpha}}{\sqrt{1-|z_0|^2}}(h(z) + \overline{z_0} g(z))
  + \frac{e^{i\beta}}{\sqrt{1-|z_0|^2}}\overline{g(z) + z_0 h(z)} + C.$$ -/
noncomputable def jacobianFamilyMember (h g : ℂ → ℂ) (α β : ℝ) (z₀ C z : ℂ) : ℂ :=
  (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h z + conj z₀ * g z) +
    (Complex.exp (I * (β : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (g z + z₀ * h z) + C

/-- Function-level unfolding of `jacobianFamilyMember`. -/
lemma jacobianFamilyMember_def (h g : ℂ → ℂ) (α β : ℝ) (z₀ C : ℂ) :
    jacobianFamilyMember h g α β z₀ C = fun z ↦
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h z + conj z₀ * g z) +
        (Complex.exp (I * (β : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (g z + z₀ * h z) +
        C := by rfl

/-- Pointwise evaluation of `jacobianFamilyMember`. -/
@[simp]
lemma jacobianFamilyMember_apply (h g : ℂ → ℂ) (α β : ℝ) (z₀ C z : ℂ) :
    jacobianFamilyMember h g α β z₀ C z =
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h z + conj z₀ * g z) +
        (Complex.exp (I * (β : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * conj (g z + z₀ * h z) +
        C := by rfl

/-- Algebraic equivalence between equations (2) and (3) of `Nikitin.tex`:
`jacobianFamilyMember h g α β z₀ C z = affineShear α β z₀ C (phaseRotate α β h g z)`. -/
theorem jacobianFamilyMember_eq_affineShear_comp_phaseRotate
    (h g : ℂ → ℂ) (α β : ℝ) (z₀ C z : ℂ) :
    jacobianFamilyMember h g α β z₀ C z =
      affineShear α β z₀ C (phaseRotate α β h g z) := by
  have hconj_exp : ∀ t : ℝ, conj (Complex.exp (I * (t : ℂ))) = Complex.exp (-(I * (t : ℂ))) := by
    intro t
    rw [← Complex.exp_conj]
    simp [mul_comm]
  have hexp_add : Complex.exp (I * ((α + β : ℝ) : ℂ)) =
      Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcancel1 : Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
      Complex.exp (-(I * (α : ℂ))) = Complex.exp (I * (β : ℂ)) := by
    rw [mul_assoc, mul_comm (Complex.exp (I * (β : ℂ))), ← mul_assoc, ← Complex.exp_add]
    simp
  have hcancel2 : Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
      Complex.exp (-(I * (β : ℂ))) = Complex.exp (I * (α : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add]
    simp
  simp only [jacobianFamilyMember_apply, affineShear_apply, phaseRotate_apply,
    map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hconj_exp, hexp_add]
  have h1 : Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
      (conj z₀ * (Complex.exp (-(I * (α : ℂ))) * conj (h z) +
        Complex.exp (-(I * (β : ℂ))) * g z)) =
      Complex.exp (I * (β : ℂ)) * (conj z₀ * conj (h z)) +
        Complex.exp (I * (α : ℂ)) * (conj z₀ * g z) := by
    calc Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
            (conj z₀ * (Complex.exp (-(I * (α : ℂ))) * conj (h z) +
              Complex.exp (-(I * (β : ℂ))) * g z))
        = (Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
            Complex.exp (-(I * (α : ℂ)))) * (conj z₀ * conj (h z)) +
          (Complex.exp (I * (α : ℂ)) * Complex.exp (I * (β : ℂ)) *
            Complex.exp (-(I * (β : ℂ)))) * (conj z₀ * g z) := by ring
      _ = Complex.exp (I * (β : ℂ)) * (conj z₀ * conj (h z)) +
          Complex.exp (I * (α : ℂ)) * (conj z₀ * g z) := by rw [hcancel1, hcancel2]
  rw [h1]
  ring

/-- Setting `α = β = 0`, `z₀ = 0`, `C = 0` in `jacobianFamilyMember` recovers `h + conj g`. -/
lemma jacobianFamilyMember_zero (h g : ℂ → ℂ) (z : ℂ) :
    jacobianFamilyMember h g 0 0 0 0 z = h z + conj (g z) := by
  rw [jacobianFamilyMember_eq_affineShear_comp_phaseRotate, phaseRotate_zero, affineShear_zero]

/-- The family $\mathcal{J}$ generated by a harmonic function `f : ℂ → ℂ` on `ball (0 : ℂ) 1`
(equations (2)–(3) of `Nikitin.tex`): functions `F : ℂ → ℂ` agreeing on `ball (0 : ℂ) 1` with
`jacobianFamilyMember h g α β z₀ C` for some canonical decomposition `f = h + conj g` on
`ball (0 : ℂ) 1` and parameters `α β : ℝ`, `z₀ ∈ ball (0 : ℂ) 1`, `C : ℂ`. -/
def jacobianFamily (f : ℂ → ℂ) : Set (ℂ → ℂ) :=
  { F : ℂ → ℂ | ∃ h g : ℂ → ℂ,
      AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      ∃ (α β : ℝ) (z₀ : ℂ) (C : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn F (jacobianFamilyMember h g α β z₀ C) (ball (0 : ℂ) 1) }

/-- Membership characterization of `jacobianFamily`. -/
@[simp]
lemma mem_jacobianFamily_iff {f F : ℂ → ℂ} :
    F ∈ jacobianFamily f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        ∃ (α β : ℝ) (z₀ : ℂ) (C : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
          EqOn F (jacobianFamilyMember h g α β z₀ C) (ball (0 : ℂ) 1) := by exact Iff.rfl

/-- The special-case four-parameter family $f_{\alpha,\beta,z_0,C}$ from Section 2 of
`Nikitin.tex` for the Jacobian $J = 1 - |v|^2$, using the canonical primitive
`Complex.wedgeIntegral 0 z v` on the unit disk. -/
noncomputable def specialFamilyMember (v : ℂ → ℂ) (α β : ℝ) (z₀ C z : ℂ) : ℂ :=
  jacobianFamilyMember id (fun w ↦ Complex.wedgeIntegral 0 w v) α β z₀ C z

/-- Function-level unfolding of `specialFamilyMember`. -/
lemma specialFamilyMember_def (v : ℂ → ℂ) (α β : ℝ) (z₀ C : ℂ) :
    specialFamilyMember v α β z₀ C =
      jacobianFamilyMember id (fun w ↦ Complex.wedgeIntegral 0 w v) α β z₀ C := by rfl

/-- Pointwise evaluation of `specialFamilyMember`. -/
@[simp]
lemma specialFamilyMember_apply (v : ℂ → ℂ) (α β : ℝ) (z₀ C z : ℂ) :
    specialFamilyMember v α β z₀ C z =
      (Complex.exp (I * (α : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
        (z + conj z₀ * Complex.wedgeIntegral 0 z v) +
      (Complex.exp (I * (β : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
        conj (Complex.wedgeIntegral 0 z v + z₀ * z) + C := by rfl

/-! ### Jacobians of $R_{\alpha,\beta}$ and $A_{\alpha,\beta,z_0}$ -/

/-- `phaseRotate α β h g` is harmonic on `ball (0 : ℂ) 1` when `h` and `g` are analytic. -/
theorem harmonicOnNhd_phaseRotate {h g : ℂ → ℂ} {U : Set ℂ}
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U) (α β : ℝ) :
    HarmonicOnNhd (phaseRotate α β h g) U := by
  have h1 : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (I * (α : ℂ)) * h z) U :=
    analyticOnNhd_const.mul hh
  have h2 : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (-(I * (β : ℂ))) * g z) U :=
    analyticOnNhd_const.mul hg
  have heq : phaseRotate α β h g =
      fun z ↦ (Complex.exp (I * (α : ℂ)) * h z) +
        conj (Complex.exp (-(I * (β : ℂ))) * g z) := by
    ext z
    simp only [phaseRotate_apply, map_mul, ← Complex.exp_conj]
    congr 2
    simp [mul_comm]
  rw [heq]
  exact harmonicOnNhd_add_conj_of_analyticOnNhd h1 h2

/-- The phase-rotation operator $R_{\alpha,\beta}$ preserves the complex Jacobian pointwise. -/
theorem complexJacobian_phaseRotate {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) (α β : ℝ) :
    complexJacobian (phaseRotate α β h g) z =
      complexJacobian (fun w ↦ h w + conj (g w)) z := by
  have h1 : DifferentiableAt ℂ (fun w ↦ Complex.exp (I * (α : ℂ)) * h w) z :=
    hh.const_mul _
  have h2 : DifferentiableAt ℂ (fun w ↦ Complex.exp (-(I * (β : ℂ))) * g w) z :=
    hg.const_mul _
  have heq : phaseRotate α β h g =
      fun w ↦ (Complex.exp (I * (α : ℂ)) * h w) +
        conj (Complex.exp (-(I * (β : ℂ))) * g w) := by
    ext w
    simp only [phaseRotate_apply, map_mul, ← Complex.exp_conj]
    congr 2
    simp [mul_comm]
  rw [heq, complexJacobian_add_conj h1 h2, complexJacobian_add_conj hh hg]
  have hd1 : deriv (fun w ↦ Complex.exp (I * (α : ℂ)) * h w) z =
      Complex.exp (I * (α : ℂ)) * deriv h z := deriv_const_mul _ hh
  have hd2 : deriv (fun w ↦ Complex.exp (-(I * (β : ℂ))) * g w) z =
      Complex.exp (-(I * (β : ℂ))) * deriv g z := deriv_const_mul _ hg
  have hn1 : ‖Complex.exp (I * (α : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
  have hn2 : ‖Complex.exp (-(I * (β : ℂ)))‖ = 1 := by
    have : -(I * (β : ℂ)) = ((-β : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (-β)
  rw [hd1, hd2, norm_mul, norm_mul, hn1, hn2, one_mul, one_mul]

/-- The real-affine map $A_{\alpha,\beta,z_0}$ has constant Jacobian equal to $1$ whenever
`z₀ ∈ ball (0 : ℂ) 1` (Section 2, proof of part 2 of the Main Theorem in `Nikitin.tex`). -/
theorem complexJacobian_affineShear (α β : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (C z : ℂ) :
    complexJacobian (affineShear α β z₀ C) z = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  have h1 : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have heq : affineShear α β z₀ C =
      fun w ↦ planarRealLinear
        ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)
        (((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
          Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj z₀) w - (-C) := by
    ext w
    rw [affineShear_eq_planarRealLinear_add, sub_neg_eq_add]
  rw [heq, complexJacobian_sub_const, complexJacobian_planarRealLinear]
  have hne : ‖Complex.exp (I * ((α + β : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (α + β)
  have hns : ‖((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)‖ = (Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, norm_mul, hns, hne, mul_one, RCLike.norm_conj]
  have hsq : ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 = (1 - ‖z₀‖ ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h1.le]
  calc ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 -
        ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ * ‖z₀‖) ^ 2
      = ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 * (1 - ‖z₀‖ ^ 2) := by ring
    _ = (1 - ‖z₀‖ ^ 2)⁻¹ * (1 - ‖z₀‖ ^ 2) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ h1.ne'

/-- Composition with $A_{\alpha,\beta,z_0}$ preserves the complex Jacobian pointwise whenever
`z₀ ∈ ball (0 : ℂ) 1`. -/
theorem complexJacobian_affineShear_comp (α β : ℝ) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (C : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian (fun w ↦ affineShear α β z₀ C (f w)) z = complexJacobian f z := by
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  have h1 : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have heq : (fun w ↦ affineShear α β z₀ C (f w)) =
      fun w ↦ planarRealLinear
        ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)
        (((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
          Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj z₀) (f w) - (-C) := by
    ext w
    rw [affineShear_eq_planarRealLinear_add, sub_neg_eq_add]
  rw [heq, complexJacobian_sub_const, complexJacobian_planarRealLinear_comp]
  have hne : ‖Complex.exp (I * ((α + β : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (α + β)
  have hns : ‖((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)‖ = (Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hfactor :
      ‖((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)‖ ^ 2 -
        ‖((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
          Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj z₀‖ ^ 2 = 1 := by
    rw [norm_mul, norm_mul, hns, hne, mul_one, RCLike.norm_conj]
    have hsq : ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 = (1 - ‖z₀‖ ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt h1.le]
    calc ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 -
          ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ * ‖z₀‖) ^ 2
        = ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹) ^ 2 * (1 - ‖z₀‖ ^ 2) := by ring
      _ = (1 - ‖z₀‖ ^ 2)⁻¹ * (1 - ‖z₀‖ ^ 2) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ h1.ne'
  rw [hfactor, one_mul]

/-- Composition with $A_{\alpha,\beta,z_0}$ preserves harmonicity on any open set. -/
theorem harmonicOnNhd_affineShear_comp (α β : ℝ) (z₀ C : ℂ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd (fun w ↦ affineShear α β z₀ C (f w)) U := by
  have heq : (fun w ↦ affineShear α β z₀ C (f w)) =
      (fun w ↦ planarRealLinear
        ((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ)
        (((Real.sqrt (1 - ‖z₀‖ ^ 2))⁻¹ : ℂ) *
          Complex.exp (I * ((α + β : ℝ) : ℂ)) * conj z₀) (f w)) + fun _ ↦ C := by
    ext w
    exact affineShear_eq_planarRealLinear_add α β z₀ C (f w)
  rw [heq]
  exact (harmonicOnNhd_planarRealLinear_comp _ _ hf).add (harmonicOnNhd_const C)

end Papers.arxiv_2509_08922
