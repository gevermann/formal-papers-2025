module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sumudu Transform, Table 1 Operational Identities, and Fractional Calculus Operators

Formalizes Section 1 (`Basic Definitions and Preliminaries`) of Maryam Jalili,
*A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications
and Comparative Analysis*, `arXiv:2506.20457v2`:
- **Definition 1**: `IsSumuduClass`, `SumuduIntegrableOn`, `sumuduTransform`,
  Laplace/scale bridges, and Bromwich inversion `invSumuduTransform`.
- **Table 1**: all 12 operational rows (constants, powers, exponentials,
  circular/hyperbolic trig, derivatives, primitives, $n$-th derivatives, linearity, convolution).
- **Definitions 2–5**: weighted spaces $C_\mu, C_\mu^m$, all 5 properties of $J^\alpha$
  (`riemannLiouville_linear`, `riemannLiouville_comp`, `riemannLiouville_comm`,
  `riemannLiouville_tendsto_zero`, `riemannLiouville_rpow`), both inversion laws for $D^\alpha$,
  and Sumudu transform rules for $J^\alpha$ and $D_t^\alpha$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_20457

/-! ### Definition 1: Exponential-Type Class, Sumudu Transform, and Bromwich Inversion -/

/-- Exponential-type growth class $A$ of Definition 1. -/
def IsSumuduClass (f : ℝ → ℝ) (t₁ t₂ : ℝ) : Prop :=
  ∃ M > 0, (∀ t ≥ 0, |f t| ≤ M * Real.exp (t / t₂)) ∧ (∀ t ≤ 0, |f t| ≤ M * Real.exp (-t / t₁))

/-- Half-line Lebesgue integrability predicate for the forward Sumudu transform. -/
def SumuduIntegrableOn (f : ℝ → ℝ) (u : ℝ) : Prop :=
  IntegrableOn (fun t ↦ Real.exp (-t / u) * f t) (Ioi 0)

@[simp] theorem sumuduIntegrableOn_iff (f : ℝ → ℝ) (u : ℝ) :
    SumuduIntegrableOn f u ↔ IntegrableOn (fun t ↦ Real.exp (-t / u) * f t) (Ioi 0) := Iff.rfl

theorem sumuduIntegrableOn_zero (u : ℝ) : SumuduIntegrableOn 0 u := by simp [SumuduIntegrableOn]

theorem SumuduIntegrableOn.add {f g : ℝ → ℝ} {u : ℝ} (hf : SumuduIntegrableOn f u)
    (hg : SumuduIntegrableOn g u) : SumuduIntegrableOn (f + g) u :=
  (Integrable.add hf hg).congr (Eventually.of_forall fun t ↦ by simp [mul_add])

theorem SumuduIntegrableOn.sub {f g : ℝ → ℝ} {u : ℝ} (hf : SumuduIntegrableOn f u)
    (hg : SumuduIntegrableOn g u) : SumuduIntegrableOn (f - g) u :=
  (Integrable.sub hf hg).congr (Eventually.of_forall fun t ↦ by simp [mul_sub])

theorem SumuduIntegrableOn.smul (c : ℝ) {f : ℝ → ℝ} {u : ℝ} (hf : SumuduIntegrableOn f u) :
    SumuduIntegrableOn (c • f) u :=
  (hf.const_mul c).congr (Eventually.of_forall fun t ↦ by simp [smul_eq_mul]; ring)

/-- Any measurable function in `IsSumuduClass f t₁ t₂` is Sumudu-integrable for $0 < u < t_2$. -/
theorem IsSumuduClass.sumuduIntegrableOn {f : ℝ → ℝ} {t₁ t₂ u : ℝ}
    (hf : IsSumuduClass f t₁ t₂) (hmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hu0 : 0 < u) (hut2 : u < t₂) : SumuduIntegrableOn f u := by
  obtain ⟨M, _, hpos, -⟩ := hf
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr (inv_strictAnti₀ hu0 hut2)) 0).const_mul M).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-t / u) * |f t| ≤ Real.exp (-t / u) * (M * Real.exp (t / t₂)) :=
        mul_le_mul_of_nonneg_left (hpos t ht.le) (Real.exp_pos _).le
    _ = M * Real.exp ((t₂⁻¹ - u⁻¹) * t) := by
        rw [← mul_assoc, mul_comm (Real.exp (-t / u)) M, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Forward Sumudu transform (Definition 1):
$S[f(t)](u) = \frac{1}{u} \int_{(0, \infty)} e^{-t / u} f(t)\,\mathrm{d}t$. -/
noncomputable def sumuduTransform (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  u⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * f t

lemma sumuduTransform_def (f : ℝ → ℝ) (u : ℝ) :
    sumuduTransform f u = u⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * f t := rfl

@[simp] lemma sumuduTransform_zero (u : ℝ) : sumuduTransform 0 u = 0 := by
  simp [sumuduTransform_def]

/-- Bridge to `LaplaceTransform.realLaplaceTransform`:
$S[f](u) = u^{-1}\mathcal{L}\{f\}(u^{-1})$. -/
theorem sumuduTransform_eq_inv_mul_realLaplaceTransform (f : ℝ → ℝ) (u : ℝ) :
    sumuduTransform f u = u⁻¹ * LaplaceTransform.realLaplaceTransform f u⁻¹ := by
  rw [sumuduTransform_def, LaplaceTransform.realLaplaceTransform_def]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; ring

/-- Scale-change form $S[f](u) = \int_{(0, \infty)} e^{-s} f(u s)\,\mathrm{d}s$ for $u > 0$. -/
theorem sumuduTransform_eq_integral_mul {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    sumuduTransform f u = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f (u * s) := by
  have hmul := MeasureTheory.integral_comp_mul_left_Ioi (fun t ↦ Real.exp (-t / u) * f t) (0 : ℝ) hu
  rw [mul_zero, smul_eq_mul] at hmul; rw [sumuduTransform_def, ← hmul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [neg_div, mul_div_cancel_left₀ _ hu.ne']

/-- Bromwich complex contour inverse Sumudu transform (Definition 1) along $\mathrm{Re}(w) = c$. -/
noncomputable def invSumuduTransform (F : ℂ → ℂ) (c t : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ y : ℝ, ((1 / ((c : ℂ) + Complex.I * (y : ℂ))) *
    F ((c : ℂ) + Complex.I * (y : ℂ)) *
    Complex.exp ((t : ℂ) / ((c : ℂ) + Complex.I * (y : ℂ)))) * Complex.I

lemma invSumuduTransform_def (F : ℂ → ℂ) (c t : ℝ) : invSumuduTransform F c t =
    (1 / (2 * Real.pi * Complex.I)) * ∫ y : ℝ, ((1 / ((c : ℂ) + Complex.I * (y : ℂ))) *
      F ((c : ℂ) + Complex.I * (y : ℂ)) *
      Complex.exp ((t : ℂ) / ((c : ℂ) + Complex.I * (y : ℂ)))) * Complex.I := rfl

/-! ### Table 1: Operational Transform Pairs -/

/-- **Table 1, Row 1**: $S[1](u) = 1$ for $u > 0$. -/
theorem sumuduTransform_one {u : ℝ} (hu : 0 < u) : sumuduTransform (fun _ ↦ 1) u = 1 := by
  rw [sumuduTransform_eq_integral_mul hu]; simp only [mul_one, integral_exp_neg_Ioi_zero]

/-- **Table 1, Row 2 (real power)**: $S[t^a](u) = \Gamma(a + 1) u^a$ for $a > -1$ and $u > 0$. -/
theorem sumuduTransform_rpow {a u : ℝ} (ha : -1 < a) (hu : 0 < u) :
    sumuduTransform (fun t ↦ t ^ a) u = Real.Gamma (a + 1) * u ^ a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 1) (inv_pos.mpr hu)
  rw [add_sub_cancel_right] at h
  rw [sumuduTransform_def, show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * t ^ a) =
        (1 / u⁻¹) ^ (a + 1) * Real.Gamma (a + 1) by
      rw [← h]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [mul_comm, div_eq_mul_inv]; congr 2; ring,
    one_div, inv_inv, Real.rpow_add hu, Real.rpow_one, ← mul_assoc, ← mul_assoc,
    mul_right_comm u⁻¹ (u ^ a) u, inv_mul_cancel₀ hu.ne', one_mul, mul_comm]

/-- **Table 1, Row 2 (natural power)**: $S[t^n](u) = n! \, u^n$ for $n \in \mathbb{N}, u > 0$. -/
theorem sumuduTransform_pow (n : ℕ) {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ t ^ n) u = (n.factorial : ℝ) * u ^ n := by
  rw [sumuduTransform_def,
    show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * t ^ n) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * t ^ (n : ℝ) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_natCast],
    ← sumuduTransform_def, sumuduTransform_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hu,
    Real.Gamma_nat_eq_factorial, Real.rpow_natCast]

private lemma sub_inv_neg_of_mul_lt_one {a u : ℝ} (hu : 0 < u) (hau : a * u < 1) : a - u⁻¹ < 0 := by
  have hmul : (a - u⁻¹) * u < 0 := by rw [sub_mul, inv_mul_cancel₀ hu.ne']; linarith
  by_contra h; push Not at h; nlinarith

private lemma sumuduIntegrableOn_exp {a u : ℝ} (hu : 0 < u) (hau : a * u < 1) :
    SumuduIntegrableOn (fun t ↦ Real.exp (a * t)) u := by
  rw [sumuduIntegrableOn_iff]
  exact (integrableOn_exp_mul_Ioi (sub_inv_neg_of_mul_lt_one hu hau) 0).congr_fun
    (fun t _ ↦ by rw [← Real.exp_add]; ring) measurableSet_Ioi

/-- **Table 1, Row 3**: $S[e^{a t}](u) = (1 - a u)^{-1}$ for $u > 0$ and $a u < 1$. -/
theorem sumuduTransform_exp {a u : ℝ} (hu : 0 < u) (hau : a * u < 1) :
    sumuduTransform (fun t ↦ Real.exp (a * t)) u = (1 - a * u)⁻¹ := by
  have h1 : (-1 : ℝ) / (a - u⁻¹) = (u⁻¹ - a)⁻¹ := by rw [neg_div, one_div, neg_inv, neg_sub]
  rw [sumuduTransform_def,
    show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * Real.exp (a * t)) =
      ∫ t in Ioi (0 : ℝ), Real.exp ((a - u⁻¹) * t) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← Real.exp_add]; congr 1; ring,
    integral_exp_mul_Ioi (sub_inv_neg_of_mul_lt_one hu hau) 0,
    mul_zero, Real.exp_zero, h1, ← mul_inv, mul_sub, mul_inv_cancel₀ hu.ne', mul_comm u a]

private lemma exp_neg_div_mul_cexp_eq (a u t : ℝ) :
    Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) + (a : ℂ) * Complex.I * (t : ℂ)) =
      ((Real.exp (-t / u) * Real.cos (a * t) : ℝ) : ℂ) +
        ((Real.exp (-t / u) * Real.sin (a * t) : ℝ) : ℂ) * Complex.I := by
  rw [show ((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) + (a : ℂ) * Complex.I * (t : ℂ) =
      ((-t / u : ℝ) : ℂ) + ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; simp only [Complex.ofReal_mul]; ring

private lemma integrableOn_exp_neg_div_mul_cexp {a u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) +
      (a : ℂ) * Complex.I * (t : ℂ))) (Ioi 0) := by
  let z : ℂ := ((-u⁻¹ : ℝ) : ℂ) + (a : ℂ) * Complex.I
  exact (integrableOn_exp_mul_complex_Ioi (by simp [z, inv_pos.mpr hu] : z.re < 0) 0).congr_fun
    (fun t _ ↦ by dsimp only [z]; ring_nf) measurableSet_Ioi

private lemma integral_exp_neg_div_mul_cexp_eq {a u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) +
      (a : ℂ) * Complex.I * (t : ℂ))) = ((u / (1 + a ^ 2 * u ^ 2) : ℝ) : ℂ) +
          ((a * u ^ 2 / (1 + a ^ 2 * u ^ 2) : ℝ) : ℂ) * Complex.I := by
  let z : ℂ := ((-u⁻¹ : ℝ) : ℂ) + (a : ℂ) * Complex.I
  have hz : z.re < 0 := by simp [z, inv_pos.mpr hu]
  have hden : (-u⁻¹) * (-u⁻¹) + a * a ≠ 0 := by nlinarith [inv_pos.mpr hu]
  have hden2 : 1 + a ^ 2 * u ^ 2 ≠ 0 := by positivity
  have hden3 : 1 + u ^ 2 * a ^ 2 ≠ 0 := by positivity
  rw [show (∫ t in Ioi (0 : ℝ), Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) +
        (a : ℂ) * Complex.I * (t : ℂ))) = ∫ t in Ioi (0 : ℝ), Complex.exp (z * (t : ℂ)) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [z]; ring_nf,
    integral_exp_mul_complex_Ioi hz 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  apply Complex.ext <;>
    (simp only [z, Complex.div_re, Complex.div_im, Complex.neg_re, Complex.one_re, Complex.neg_im,
      Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply];
     field_simp [hu.ne', hden, hden2, hden3]; ring)

/-- **Table 1, Row 4**: $S[\sin(a t)](u) = \frac{a u}{1 + a^2 u^2}$ for $u > 0$. -/
theorem sumuduTransform_sin (a : ℝ) {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t ↦ Real.sin (a * t)) u = a * u / (1 + a ^ 2 * u ^ 2) := by
  rw [sumuduTransform_def, show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * Real.sin (a * t)) =
        (∫ t in Ioi (0 : ℝ), Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) +
          (a : ℂ) * Complex.I * (t : ℂ))).im by
      rw [← RCLike.im_eq_complex_im, ← integral_im (integrableOn_exp_neg_div_mul_cexp hu)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [RCLike.im_eq_complex_im, exp_neg_div_mul_cexp_eq]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring,
    integral_exp_neg_div_mul_cexp_eq hu]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; field_simp [hu.ne']; ring

/-- **Table 1, Row 5**: $S[\cos(a t)](u) = \frac{1}{1 + a^2 u^2}$ for $u > 0$. -/
theorem sumuduTransform_cos (a : ℝ) {u : ℝ} (hu : 0 < u) :
    sumuduTransform (fun t ↦ Real.cos (a * t)) u = 1 / (1 + a ^ 2 * u ^ 2) := by
  rw [sumuduTransform_def, show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * Real.cos (a * t)) =
        (∫ t in Ioi (0 : ℝ), Complex.exp (((-u⁻¹ : ℝ) : ℂ) * (t : ℂ) +
          (a : ℂ) * Complex.I * (t : ℂ))).re by
      rw [← RCLike.re_eq_complex_re, ← integral_re (integrableOn_exp_neg_div_mul_cexp hu)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [RCLike.re_eq_complex_re, exp_neg_div_mul_cexp_eq]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring,
    integral_exp_neg_div_mul_cexp_eq hu]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; field_simp [hu.ne']; ring

/-- **Table 1, Row 11 (additivity)**: $S[f + g](u) = S[f](u) + S[g](u)$. -/
theorem sumuduTransform_add {f g : ℝ → ℝ} {u : ℝ}
    (hf : SumuduIntegrableOn f u) (hg : SumuduIntegrableOn g u) :
    sumuduTransform (f + g) u = sumuduTransform f u + sumuduTransform g u := by
  simp only [sumuduTransform_def, Pi.add_apply, mul_add]; rw [integral_add hf hg, mul_add]

/-- **Table 1, Row 11 (subtractivity)**: $S[f - g](u) = S[f](u) - S[g](u)$. -/
theorem sumuduTransform_sub {f g : ℝ → ℝ} {u : ℝ}
    (hf : SumuduIntegrableOn f u) (hg : SumuduIntegrableOn g u) :
    sumuduTransform (f - g) u = sumuduTransform f u - sumuduTransform g u := by
  simp only [sumuduTransform_def, Pi.sub_apply, mul_sub]; rw [integral_sub hf hg, mul_sub]

/-- **Table 1, Row 11 (homogeneity)**: $S[c \cdot f](u) = c \, S[f](u)$. -/
theorem sumuduTransform_smul (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    sumuduTransform (c • f) u = c * sumuduTransform f u := by
  simp only [sumuduTransform_def, Pi.smul_apply, smul_eq_mul]
  rw [show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * (c * f t)) =
      c * ∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * f t by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring]; ring

/-- **Table 1, Row 11 (linearity)**: $S[\alpha f + \beta g](u) = \alpha S[f](u) + \beta S[g](u)$. -/
theorem sumuduTransform_linear_comb (α β : ℝ) {f g : ℝ → ℝ} {u : ℝ}
    (hf : SumuduIntegrableOn f u) (hg : SumuduIntegrableOn g u) :
    sumuduTransform (fun t ↦ α * f t + β * g t) u =
      α * sumuduTransform f u + β * sumuduTransform g u := by
  change sumuduTransform (α • f + β • g) u = _
  rw [sumuduTransform_add (hf.smul α) (hg.smul β), sumuduTransform_smul, sumuduTransform_smul]

private lemma sumuduTransform_exp_comb (c₁ c₂ : ℝ) {a u : ℝ} (hu : 0 < u) (hau : |a| * u < 1) :
    sumuduTransform (fun t ↦ c₁ * Real.exp (a * t) + c₂ * Real.exp (-a * t)) u =
      c₁ * (1 - a * u)⁻¹ + c₂ * (1 + a * u)⁻¹ := by
  have hau1 : a * u < 1 := (mul_le_mul_of_nonneg_right (le_abs_self a) hu.le).trans_lt hau
  have hau2 : -a * u < 1 := (mul_le_mul_of_nonneg_right (neg_le_abs a) hu.le).trans_lt hau
  rw [sumuduTransform_linear_comb c₁ c₂ (sumuduIntegrableOn_exp hu hau1)
      (sumuduIntegrableOn_exp hu hau2), sumuduTransform_exp hu hau1, sumuduTransform_exp hu hau2]
  simp only [neg_mul, sub_neg_eq_add]

private lemma one_sub_sq_mul_sq_ne_zero {a u : ℝ} (hu : 0 < u) (hau : |a| * u < 1) :
    (1 - a * u ≠ 0) ∧ (1 + a * u ≠ 0) ∧ (1 - a ^ 2 * u ^ 2 ≠ 0) := by
  have h1 : 1 - a * u ≠ 0 := by
    linarith [(mul_le_mul_of_nonneg_right (le_abs_self a) hu.le).trans_lt hau]
  have h2 : 1 + a * u ≠ 0 := by
    linarith [(mul_le_mul_of_nonneg_right (neg_le_abs a) hu.le).trans_lt hau]
  refine ⟨h1, h2, ?_⟩
  rw [show 1 - a ^ 2 * u ^ 2 = (1 - a * u) * (1 + a * u) by ring]; exact mul_ne_zero h1 h2

/-- **Table 1, Row 6**: $S[\sinh(a t)](u) = \frac{a u}{1 - a^2 u^2}$ for $u > 0, |a| u < 1$. -/
theorem sumuduTransform_sinh {a u : ℝ} (hu : 0 < u) (hau : |a| * u < 1) :
    sumuduTransform (fun t ↦ Real.sinh (a * t)) u = a * u / (1 - a ^ 2 * u ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := one_sub_sq_mul_sq_ne_zero hu hau
  rw [show (fun t ↦ Real.sinh (a * t)) =
        fun t ↦ 2⁻¹ * Real.exp (a * t) + (-2⁻¹) * Real.exp (-a * t) by
      ext t; simp [Real.sinh_eq, sub_div]; ring,
    sumuduTransform_exp_comb 2⁻¹ (-2⁻¹) hu hau]; field_simp [h1, h2, h3]; ring

/-- **Table 1, Row 7**: $S[\cosh(a t)](u) = \frac{1}{1 - a^2 u^2}$ for $u > 0, |a| u < 1$. -/
theorem sumuduTransform_cosh {a u : ℝ} (hu : 0 < u) (hau : |a| * u < 1) :
    sumuduTransform (fun t ↦ Real.cosh (a * t)) u = 1 / (1 - a ^ 2 * u ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := one_sub_sq_mul_sq_ne_zero hu hau
  rw [show (fun t ↦ Real.cosh (a * t)) =
        fun t ↦ 2⁻¹ * Real.exp (a * t) + 2⁻¹ * Real.exp (-a * t) by
      ext t; simp [Real.cosh_eq, add_div]; ring,
    sumuduTransform_exp_comb 2⁻¹ 2⁻¹ hu hau]; field_simp [h1, h2, h3]; ring

/-- **Table 1, Row 8**: $S[f'](u) = \frac{S[f](u)}{u} - \frac{f(0)}{u}$ for $u > 0$. -/
theorem sumuduTransform_deriv {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousWithinAt f (Ici 0) 0) (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf : SumuduIntegrableOn f u) (hf' : SumuduIntegrableOn (deriv f) u)
    (htendsto : Tendsto (fun t ↦ Real.exp (-t / u) * f t) atTop (𝓝 0)) :
    sumuduTransform (deriv f) u = sumuduTransform f u / u - f 0 / u := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-t / u) * f t
  let F' : ℝ → ℝ := fun t ↦ Real.exp (-t / u) * deriv f t - u⁻¹ * (Real.exp (-t / u) * f t)
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / u)) (Real.exp (-t / u) * (-u⁻¹)) t := by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id' t).neg.div_const u).exp)
    refine (he.mul (hdiff t ht).hasDerivAt).congr_deriv ?_; dsimp only [F']; ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t / u)).continuousWithinAt.mul hcont)
    hF_deriv (((sumuduIntegrableOn_iff _ u).mp hf').sub
      (((sumuduIntegrableOn_iff f u).mp hf).const_mul u⁻¹)) htendsto
  rw [integral_sub hf' (((sumuduIntegrableOn_iff f u).mp hf).const_mul u⁻¹),
    integral_const_mul] at hftc
  simp only [Pi.mul_apply, Real.exp_zero, neg_zero, zero_div, one_mul, zero_sub] at hftc
  rw [sumuduTransform_def, sumuduTransform_def,
    show (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * deriv f t) =
      u⁻¹ * (∫ t in Ioi (0 : ℝ), Real.exp (-t / u) * f t) - f 0 by linarith]
  field_simp [hu.ne']

/-- **Table 1, Row 9**: $S[\int_0^t f(\tau)\,\mathrm{d}\tau](u) = u \, S[f](u)$ for $u > 0$. -/
theorem sumuduTransform_primitive {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hf_cont : Continuous f)
    (hF_int : SumuduIntegrableOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) u)
    (hf_int : SumuduIntegrableOn f u)
    (hF_tendsto : Tendsto (fun t ↦ Real.exp (-t / u) * ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 0)) :
    sumuduTransform (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) u = u * sumuduTransform f u := by
  let F : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hF_hasDeriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hF_diff : Differentiable ℝ F := fun t ↦ (hF_hasDeriv t).differentiableAt
  have hderiv_eq : deriv F = f := funext fun t ↦ (hF_hasDeriv t).deriv
  have hstep := sumuduTransform_deriv hu hF_diff.continuous.continuousWithinAt
    (fun t _ ↦ hF_diff t) hF_int (by rwa [hderiv_eq]) hF_tendsto
  rw [hderiv_eq, show F 0 = 0 from intervalIntegral.integral_same, zero_div, sub_zero] at hstep
  rw [hstep, mul_div_cancel₀ _ hu.ne']

/-- **Table 1, Row 10**: $S[f^{(n)}](u) = S[f](u)/u^n - \sum_{k=0}^{n-1} f^{(k)}(0)/u^{n-k}$. -/
theorem sumuduTransform_iteratedDeriv (n : ℕ) {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hcd : ContDiff ℝ n f) (hint : ∀ k ≤ n, SumuduIntegrableOn (iteratedDeriv k f) u)
    (htendsto : ∀ k < n, Tendsto (fun t ↦ Real.exp (-t / u) * iteratedDeriv k f t) atTop (𝓝 0)) :
    sumuduTransform (iteratedDeriv n f) u = sumuduTransform f u / u ^ n -
        ∑ k ∈ Finset.range n, iteratedDeriv k f 0 / u ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiff_n : Differentiable ℝ (iteratedDeriv n f) :=
      hcd.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
    rw [show sumuduTransform (iteratedDeriv (n + 1) f) u =
          sumuduTransform (iteratedDeriv n f) u / u - iteratedDeriv n f 0 / u by
        rw [iteratedDeriv_succ]
        exact sumuduTransform_deriv hu hdiff_n.continuous.continuousWithinAt (fun t _ ↦ hdiff_n t)
          (hint n (Nat.le_succ n)) (by rw [← iteratedDeriv_succ]; exact hint (n + 1) le_rfl)
          (htendsto n (Nat.lt_succ_self n)),
      ih (hcd.of_le (by exact_mod_cast Nat.le_succ n))
        (fun k hk ↦ hint k (hk.trans (Nat.le_succ n)))
        (fun k hk ↦ htendsto k (hk.trans (Nat.lt_succ_self n))), sub_div, div_div, ← pow_succ,
      Finset.sum_div, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, sub_sub]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [div_div, ← pow_succ, show n - k + 1 = n + 1 - k by omega]

/-- Causal convolution $(f * g)(t) = \int_{(0, t)} f(\tau) g(t - \tau)\,\mathrm{d}\tau$. -/
noncomputable def causalConvolution (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo (0 : ℝ) t, f τ * g (t - τ)

lemma causalConvolution_def (f g : ℝ → ℝ) (t : ℝ) :
    causalConvolution f g t = ∫ τ in Ioo (0 : ℝ) t, f τ * g (t - τ) := rfl

private lemma indicator_Ioi_comp_sub_real (g : ℝ → ℝ) (τ : ℝ) :
    (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator g (t + -τ)) = (Ioi τ).indicator (fun t ↦ g (t - τ)) := by
  ext t; by_cases h : τ < t
  · rw [indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < t + -τ)),
      indicator_of_mem (mem_Ioi.mpr h), sub_eq_add_neg]
  · rw [indicator_of_notMem (fun hm ↦ h (by linarith [mem_Ioi.mp hm])), indicator_of_notMem h]

private lemma integral_Ioi_indicator_comp_sub_mul_real (g : ℝ → ℝ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Ioi (0 : ℝ), (Ioi τ).indicator (fun t ↦ g (t - τ) * c) t) =
      (∫ s in Ioi (0 : ℝ), g s) * c := by
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hτ.le), integral_mul_const,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_comp_sub_real, integral_add_right_eq_self]

/-- **Table 1, Row 12**: $S[f * g](u) = u \, S[f](u) \, S[g](u)$ for $u > 0$. -/
theorem sumuduTransform_causalConvolution {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : SumuduIntegrableOn f u) (hg : SumuduIntegrableOn g u) :
    sumuduTransform (causalConvolution f g) u =
      u * sumuduTransform f u * sumuduTransform g u := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let e : ℝ → ℝ := fun t ↦ Real.exp (-t / u)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ e p.2 * (f p.1 * g (p.2 - p.1))
  have hexp_sub : ∀ τ t : ℝ, e t = e (t - τ) * e τ := fun τ t ↦ by
    dsimp only [e]; rw [← Real.exp_add]; congr 1; ring
  have hK_slice : ∀ τ t : ℝ,
      K (τ, t) = (Ioi τ).indicator (fun t ↦ (e (t - τ) * g (t - τ)) * (e τ * f τ)) t := fun τ t ↦ by
    dsimp only [K]; by_cases h : τ < t
    · rw [indicator_of_mem (show (τ, t) ∈ S from h), indicator_of_mem (mem_Ioi.mpr h), hexp_sub]
      ring
    · rw [indicator_of_notMem (show (τ, t) ∉ S from h), indicator_of_notMem (show t ∉ Ioi τ from h)]
  have hK_meas : AEStronglyMeasurable K (ν.prod ν) := by
    let g₀ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun s ↦ e s * g s
    have hg₀ : AEStronglyMeasurable g₀ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hg.1
    obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hg₀.ae_eq_mk)
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ N} :=
      (measurable_snd.sub measurable_fst) hN_meas
    have hprod_null : (volume.prod volume) {p : ℝ × ℝ | p.2 - p.1 ∈ N} = 0 := by
      rw [Measure.measure_prod_null hset_meas]; exact Eventually.of_forall fun x ↦ by
        change volume ((fun y ↦ y - x) ⁻¹' N) = 0
        rw [(measurePreserving_sub_right volume x).measure_preimage
          hN_meas.nullMeasurableSet, hN_null]
    have hae : (fun p : ℝ × ℝ ↦ g₀ (p.2 - p.1)) =ᵐ[volume.prod volume]
        fun p : ℝ × ℝ ↦ hg₀.mk g₀ (p.2 - p.1) := by
      rw [Filter.EventuallyEq, ae_iff]; exact measure_mono_null (fun p hp ↦ hN_sub hp) hprod_null
    have hcomp : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₀ (p.2 - p.1)) (ν.prod ν) := by
      rw [Measure.prod_restrict]
      exact ((hg₀.stronglyMeasurable_mk.comp_measurable
        (measurable_snd.sub measurable_fst)).aestronglyMeasurable.congr hae.symm).mono_measure
        Measure.restrict_le_self
    rw [show K = fun p : ℝ × ℝ ↦
          (S.indicator fun _ ↦ (1 : ℝ)) p * ((e p.1 * f p.1) * g₀ (p.2 - p.1)) by
        ext p; by_cases hp : p ∈ S
        · have hlt : p.1 < p.2 := hp
          simp only [K, g₀, hp, indicator_of_mem, mem_Ioi.mpr (sub_pos.mpr hlt), one_mul,
            hexp_sub p.1 p.2]; ring
        · simp [K, hp]]
    exact (((aestronglyMeasurable_indicator_iff hS).mpr aestronglyMeasurable_const).mul
      (hf.1.comp_fst.mul hcomp))
  have hK_int : Integrable K (ν.prod ν) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, (hf.norm.mul_const (∫ s, ‖e s * g s‖ ∂ν)).mono'
      hK_meas.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hg).comp_add_right (-τ)
      rw [indicator_Ioi_comp_sub_real, integrable_indicator_iff measurableSet_Ioi] at h1
      refine ((integrable_indicator_iff measurableSet_Ioi).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (mem_Ioi.mp hτ).le)]
        exact h1.mul_const (e τ * f τ))).congr (Eventually.of_forall fun t ↦ (hK_slice τ t).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact le_of_eq (by
        dsimp only [ν]
        rw [integral_congr_ae
            (g := (Ioi τ).indicator fun t ↦ ‖e (t - τ) * g (t - τ)‖ * ‖e τ * f τ‖)
            (Eventually.of_forall fun t ↦ by rw [hK_slice, norm_indicator_eq_indicator_norm]; simp),
          integral_Ioi_indicator_comp_sub_mul_real (fun s ↦ ‖e s * g s‖) ‖e τ * f τ‖ hτ, mul_comm])
  rw [sumuduTransform_def, sumuduTransform_def, sumuduTransform_def,
    ← show (∫ t in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), K (τ, t)) =
        ∫ t in Ioi (0 : ℝ), e t * causalConvolution f g t by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [causalConvolution_def, ← integral_const_mul,
        ← Measure.restrict_restrict_of_subset (fun _ hx ↦ mem_Ioi.mpr hx.1 : Ioo 0 t ⊆ Ioi 0),
        ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      dsimp only [K]; by_cases hlt : τ < t
      · rw [indicator_of_mem (show (τ, t) ∈ S from hlt),
          indicator_of_mem (show τ ∈ Ioo (0 : ℝ) t from ⟨mem_Ioi.mp hτ, hlt⟩)]
      · rw [indicator_of_notMem (show (τ, t) ∉ S from hlt),
          indicator_of_notMem (show τ ∉ Ioo (0 : ℝ) t from fun hx ↦ hlt hx.2)],
    ← integral_prod_symm K hK_int, integral_prod K hK_int,
    show (∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K (τ, t)) =
        (∫ τ in Ioi (0 : ℝ), e τ * f τ) * (∫ s in Ioi (0 : ℝ), e s * g s) by
      rw [mul_comm, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        rw [integral_congr_ae (Eventually.of_forall (hK_slice τ)),
          integral_Ioi_indicator_comp_sub_mul_real (fun s ↦ e s * g s) (e τ * f τ) hτ]]
  dsimp only [e]; field_simp [hu.ne']

/-! ### Definitions 2–5: Weighted Power Spaces, Fractional Operators, and Transform Rules -/

/-- Weighted power-continuous function space $C_\mu$ (Definition 3): $f(t) = t^p g(t)$ on
$(0, \infty)$ for some $p > \mu$ and $g$ continuous on $[0, \infty)$. -/
def InWeightedPowerContSpace (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p > μ, ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ ∀ t > 0, f t = t ^ p * g t

/-- Weighted power-$C^m$ function space $C_\mu^m$ (Definition 3). -/
def InWeightedPowerContDiffSpace (m : ℕ) (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ m f (Ioi 0) ∧ InWeightedPowerContSpace μ (iteratedDeriv m f)

private lemma integrableOn_sub_rpow_mul_rpow {α p t : ℝ} (hα : 0 < α) (hp : -1 < p) (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ p) (Ioo 0 t) := by
  let m : ℝ := t / 2; have hm0 : 0 < m := half_pos ht; have hmt : m < t := half_lt_self ht
  rw [← Ioo_union_Ico_eq_Ioo hm0 hmt.le, integrableOn_union]
  refine ⟨((intervalIntegral.intervalIntegrable_rpow' hp).1.mono_set
      Ioo_subset_Ioc_self).continuousOn_mul_of_subset
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun τ hτ ↦ Or.inl (by linarith [hτ.2]))
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self, ?_⟩
  rw [integrableOn_Ico_iff_integrableOn_Ioo]
  have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (t - m) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mp
    (by simpa [sub_self] using (hi.comp_sub_left t).symm)).mul_continuousOn_of_subset
    (ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl (by linarith [hτ.1]))
    measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private lemma riemannLiouvilleIntegrable_rpow_mul_continuous {α p t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hp : -1 < p) (ht : 0 < t) (hg_cont : ContinuousOn g (Icc 0 t)) :
    RiemannLiouvilleIntegrable α 0 (fun τ ↦ τ ^ p * g τ) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hmeas_g : AEStronglyMeasurable
      (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * (τ ^ p * g τ))
      (volume.restrict (Ioo 0 t)) := ContinuousOn.aestronglyMeasurable (((ContinuousOn.rpow_const
      ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
      fun τ hτ ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hτ).2.ne')).div_const _).mul
      ((ContinuousOn.rpow_const continuousOn_id fun τ hτ ↦ Or.inl (mem_Ioo.mp hτ).1.ne').mul
        (hg_cont.mono Ioo_subset_Icc_self))) measurableSet_Ioo
  rw [riemannLiouvilleIntegrable_iff]
  refine ((integrableOn_sub_rpow_mul_rpow hα hp ht).const_mul (M / Real.Gamma α)).mono'
    (hmeas_g.congr (Eventually.of_forall fun τ ↦ by simp [smul_eq_mul])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hsub : 0 < t - τ := sub_pos.mpr hτ.2
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hsub _),
    abs_of_pos (Real.Gamma_pos_of_pos hα), abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ.1 _),
    show M / Real.Gamma α * ((t - τ) ^ (α - 1) * τ ^ p) =
      (t - τ) ^ (α - 1) / Real.Gamma α * (τ ^ p * M) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hM τ (Ioo_subset_Icc_self hτ)) (Real.rpow_nonneg hτ.1.le _))
    (by positivity)

/-- Every $f \in C_\mu$ ($\mu \ge -1$) is RL-integrable of order $\alpha > 0$ on $(0, t)$. -/
theorem InWeightedPowerContSpace.riemannLiouvilleIntegrable {μ α t : ℝ} {f : ℝ → ℝ}
    (hμ : -1 ≤ μ) (hα : 0 < α) (ht : 0 < t) (hf : InWeightedPowerContSpace μ f) :
    RiemannLiouvilleIntegrable α 0 f t := by
  obtain ⟨p, hp, g, hg_cont, hfg⟩ := hf
  exact (riemannLiouvilleIntegrable_rpow_mul_continuous (p := p) hα (by linarith) ht
    (hg_cont.mono fun _ h ↦ h.1)).congr_fun
    (fun τ hτ ↦ by simp [smul_eq_mul, hfg τ hτ.1]) measurableSet_Ioo

/-- **Definition 4, Property 1**: $J^\alpha(a f + b g) = a J^\alpha f + b J^\alpha g$. -/
theorem riemannLiouville_linear {α t : ℝ} {f g : ℝ → ℝ} (a b : ℝ)
    (hf : RiemannLiouvilleIntegrable α 0 f t) (hg : RiemannLiouvilleIntegrable α 0 g t) :
    riemannLiouvilleIntegral α 0 (fun τ ↦ a * f τ + b * g τ) t =
      a * riemannLiouvilleIntegral α 0 f t + b * riemannLiouvilleIntegral α 0 g t := by
  change riemannLiouvilleIntegral α 0 (a • f + b • g) t = _
  rw [riemannLiouvilleIntegral_add (hf.smul a) (hg.smul b), riemannLiouvilleIntegral_const_smul,
    riemannLiouvilleIntegral_const_smul, smul_eq_mul, smul_eq_mul]

/-- **Definition 4, Property 2**: $J^\alpha J^\beta f = J^{\alpha + \beta} f$. -/
theorem riemannLiouville_comp {α β t : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) t =
      riemannLiouvilleIntegral (α + β) 0 f t :=
  riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hf ⟨ht, le_rfl⟩

/-- **Definition 4, Property 3**: $J^\alpha J^\beta f = J^\beta J^\alpha f$. -/
theorem riemannLiouville_comm {α β t : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 f) t =
      riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral α 0 f) t := by
  rw [riemannLiouville_comp hα hβ ht hf, add_comm, riemannLiouville_comp hβ hα ht hf]

/-- **Definition 4, Property 4**: $\lim_{\alpha \to 0^+} J^\alpha f(t) = f(t)$. -/
theorem riemannLiouville_tendsto_zero {t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : ContinuousOn f (Icc 0 t)) :
    Tendsto (fun α ↦ riemannLiouvilleIntegral α 0 f t) (𝓝[>] (0 : ℝ)) (𝓝 (f t)) :=
  tendsto_riemannLiouvilleIntegral_nhdsGT_zero ht hf

/-- **Definition 4, Property 5**:
$J^\alpha t^\gamma = \frac{\Gamma(\gamma+1)}{\Gamma(\gamma+\alpha+1)} t^{\gamma+\alpha}$. -/
theorem riemannLiouville_rpow {α γ t : ℝ} (hα : 0 < α) (hγ : -1 < γ) (ht : 0 < t) :
    riemannLiouvilleIntegral α 0 (fun τ ↦ τ ^ γ) t =
      Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1) * t ^ (γ + α) := by
  simpa [sub_zero, add_comm α γ] using riemannLiouvilleIntegral_sub_rpow (a := 0) hα hγ ht

/-- **Definition 5, Property 1**: $D^\alpha J^\alpha f(t) = f(t)$ for $0 < \alpha < 1$. -/
theorem caputoDeriv_riemannLiouvilleIntegral {α b t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    caputoDeriv α 0 (riemannLiouvilleIntegral α 0 f) t = f t := by
  have hb : 0 < b := ht.1.trans ht.2
  let g : ℝ → ℝ := derivWithin f (Icc 0 b)
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl
  have hg_int : ∀ y ∈ Icc 0 b, ∫ s in Ioo 0 y, g s = f y - f 0 := fun y hy ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le hy.2))),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf.mono (Icc_subset_Icc_right hy.2)) hy.1
  have hderiv : ∀ x ∈ Ioo 0 b, deriv (riemannLiouvilleIntegral α 0 f) x =
      (x ^ (α - 1) / Real.Gamma α) * f 0 + riemannLiouvilleIntegral α 0 g x := by
    intro x hx
    have hev : riemannLiouvilleIntegral α 0 f =ᶠ[𝓝 x] fun y ↦ (y ^ α / Real.Gamma (α + 1)) * f 0 +
          ∫ s in Ioo 0 y, riemannLiouvilleIntegral α 0 g s := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hsplit : riemannLiouvilleIntegral α 0 f y =
          riemannLiouvilleIntegral α 0 ((fun _ ↦ f 0) + riemannLiouvilleIntegral 1 0 g) y :=
        riemannLiouvilleIntegral_congr fun τ hτ ↦ by
          dsimp only [Pi.add_apply]; rw [riemannLiouvilleIntegral_one,
            hg_int τ ⟨hτ.1.le, hτ.2.le.trans hy.2.le⟩, add_sub_cancel]
      rw [hsplit, riemannLiouvilleIntegral_add
          (ContinuousOn.riemannLiouvilleIntegrable hα0 continuousOn_const)
          (ContinuousOn.riemannLiouvilleIntegrable hα0
            ((continuousOn_riemannLiouvilleIntegral one_pos hb.le hg_cont).mono
              (Icc_subset_Icc_right hy.2.le))), riemannLiouvilleIntegral_const hα0 hy.1.le (f 0),
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 one_pos hg_cont
          (Ioo_subset_Icc_self hy), add_comm α 1,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα0 hg_cont
          (Ioo_subset_Icc_self hy), riemannLiouvilleIntegral_one]; simp [sub_zero]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y ^ α / Real.Gamma (α + 1)) * f 0)
        ((x ^ (α - 1) / Real.Gamma α) * f 0) x := by
      refine (((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.1.ne')).div_const
        (Real.Gamma (α + 1))).mul_const (f 0)).congr_deriv ?_
      rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
    have hd2 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, riemannLiouvilleIntegral α 0 g s)
        (riemannLiouvilleIntegral α 0 g x) x := by
      have hc := continuousOn_riemannLiouvilleIntegral hα0 hb.le hg_cont
      refine (intervalIntegral.integral_hasDerivAt_right (hc.mono (by
          rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) x hx)
        (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    exact ((hd1.add hd2).congr_of_eventuallyEq hev).deriv
  have hint_pow : RiemannLiouvilleIntegrable (1 - α) 0
      (fun x : ℝ ↦ (x ^ (α - 1) / Real.Gamma α) * f 0) t :=
    (riemannLiouvilleIntegrable_rpow_mul_continuous (p := α - 1) (sub_pos.mpr hα1) (by linarith)
      ht.1 (continuousOn_const (c := f 0 / Real.Gamma α))).congr_fun
      (fun x _ ↦ by simp only [smul_eq_mul, div_eq_mul_inv]; ring) measurableSet_Ioo
  have hpow_eval : riemannLiouvilleIntegral (1 - α) 0
      (fun x : ℝ ↦ (x ^ (α - 1) / Real.Gamma α) * f 0) t = f 0 := by
    rw [show riemannLiouvilleIntegral (1 - α) 0 (fun x ↦ (x ^ (α - 1) / Real.Gamma α) * f 0) t =
          riemannLiouvilleIntegral (1 - α) 0 ((f 0 / Real.Gamma α) • fun x : ℝ ↦ x ^ (α - 1)) t from
        riemannLiouvilleIntegral_congr fun x _ ↦ by
          dsimp only [Pi.smul_apply]; simp only [smul_eq_mul, div_eq_mul_inv]; ring,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouville_rpow (sub_pos.mpr hα1) (by linarith : (-1 : ℝ) < α - 1) ht.1,
      show α - 1 + 1 = α by ring, show α - 1 + (1 - α) + 1 = 1 by ring,
      show α - 1 + (1 - α) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
    field_simp [(Real.Gamma_pos_of_pos hα0).ne']
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv (riemannLiouvilleIntegral α 0 f)) t =
      riemannLiouvilleIntegral (1 - α) 0
        ((fun x ↦ (x ^ (α - 1) / Real.Gamma α) * f 0) + riemannLiouvilleIntegral α 0 g) t :=
    riemannLiouvilleIntegral_congr fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans ht.2⟩
  rw [caputoDeriv_def, hcongr, riemannLiouvilleIntegral_add hint_pow
      (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
        ((continuousOn_riemannLiouvilleIntegral hα0 hb.le hg_cont).mono
          (Icc_subset_Icc_right ht.2.le))),
    riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hα1) hα0 hg_cont
      (Ioo_subset_Icc_self ht), sub_add_cancel, riemannLiouvilleIntegral_one,
    hg_int t (Ioo_subset_Icc_self ht), hpow_eval]; ring

/-- **Definition 5, Property 2**:
$J^\alpha D^\alpha f(t) = f(t) - \sum_{k=0}^{m-1} f^{(k)}(0) t^k / \Gamma(k+1)$. -/
theorem riemannLiouvilleIntegral_caputoDerivOrder {m : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hαm : α < (m : ℝ)) (ht : 0 ≤ t) (hcd : ContDiff ℝ m f) :
    riemannLiouvilleIntegral α 0 (caputoDerivOrder m α 0 f) t =
      f t - ∑ k ∈ Finset.range m, iteratedDeriv k f 0 * (t ^ k / Real.Gamma ((k : ℝ) + 1)) := by
  rcases m with _ | n
  · simp at hαm; linarith
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [Finset.sum_range_succ']
    · have htay := taylor_integral_remainder (f := f) (x₀ := 0) (x := t) (n := n)
        (by rw [uIcc_of_le ht]; exact hcd.contDiffOn)
      rw [uIcc_of_le ht, taylor_within_apply] at htay
      have hsum : (∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k f (Icc 0 t) 0) =
          ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * (t ^ k / Real.Gamma ((k : ℝ) + 1)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht0)
              (hcd.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)) ⟨le_rfl, ht⟩,
            sub_zero, smul_eq_mul, Real.Gamma_nat_eq_factorial]; ring
      have hrem : (∫ s in (0 : ℝ)..t, ((t - s) ^ n / (n.factorial : ℝ)) •
            iteratedDerivWithin (n + 1) f (Icc 0 t) s) =
          riemannLiouvilleIntegral ((n + 1 : ℕ) : ℝ) 0 (iteratedDeriv (n + 1) f) t := by
        rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
          riemannLiouvilleIntegral_def]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht0) hcd.contDiffAt
              (Ioo_subset_Icc_self hs), Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            Real.rpow_natCast, Real.Gamma_nat_eq_factorial, smul_eq_mul]
      rw [show caputoDerivOrder (n + 1) α 0 f =
            riemannLiouvilleIntegral (((n + 1 : ℕ) : ℝ) - α) 0 (iteratedDeriv (n + 1) f) from
          funext fun s ↦ caputoDerivOrder_def (n + 1) α 0 f s,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα (sub_pos.mpr hαm)
          (hcd.continuous_iteratedDeriv (n + 1) le_rfl).continuousOn ⟨ht, le_rfl⟩,
        add_sub_cancel, ← hrem, ← hsum, htay]

/-- **Sumudu transform of the RL fractional integral**: $S[J^\alpha f](u) = u^\alpha S[f](u)$. -/
theorem sumuduTransform_riemannLiouvilleIntegral {α u : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u) (hf : SumuduIntegrableOn f u) :
    sumuduTransform (riemannLiouvilleIntegral α 0 f) u = u ^ α * sumuduTransform f u := by
  let g : ℝ → ℝ := fun s ↦ s ^ (α - 1) / Real.Gamma α
  have hconv : riemannLiouvilleIntegral α 0 f = causalConvolution f g := by
    ext t; rw [riemannLiouvilleIntegral_def, causalConvolution_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      dsimp only [g]; rw [smul_eq_mul]; ring
  have hg_int : SumuduIntegrableOn g u := by
    rw [sumuduIntegrableOn_iff]
    have hpos_int : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-(u⁻¹ * s))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα (inv_pos.mpr hu)]
        have hG := Real.Gamma_pos_of_pos hα; positivity)
    exact (hpos_int.const_mul (Real.Gamma α)⁻¹).congr
      (Eventually.of_forall fun s ↦ by dsimp only [g]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring)
  rw [hconv, sumuduTransform_causalConvolution hu hf hg_int,
    show sumuduTransform g u = u ^ (α - 1) by
      rw [show g = (Real.Gamma α)⁻¹ • fun s : ℝ ↦ s ^ (α - 1) from
            funext fun s ↦ by simp [g, div_eq_mul_inv, mul_comm],
        sumuduTransform_smul, sumuduTransform_rpow (by linarith) hu, sub_add_cancel,
        inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hα).ne'],
    mul_right_comm u (sumuduTransform f u), Real.rpow_sub_one hu.ne', mul_div_cancel₀ _ hu.ne']

private lemma rpow_sub_mul_div_pow {u α : ℝ} (hu : 0 < u) (m j : ℕ) (hjm : j ≤ m) (c : ℝ) :
    u ^ ((m : ℝ) - α) * (c / u ^ j) = u ^ (-α + ((m - j : ℕ) : ℝ)) * c := by
  rw [div_eq_mul_inv, ← Real.rpow_natCast u j, ← Real.rpow_neg hu.le, ← mul_assoc,
    mul_right_comm, ← Real.rpow_add hu, Nat.cast_sub hjm]; congr 2; ring

/-- **Definition 2**:
$S[D_t^\alpha f](u) = u^{-\alpha} S[f](u) - \sum_{k=0}^{m-1} u^{-\alpha + k} f^{(k)}(0)$. -/
theorem sumuduTransform_caputoDerivOrder {m : ℕ} {α u : ℝ} {f : ℝ → ℝ}
    (hαm : α < (m : ℝ)) (hu : 0 < u) (hcd : ContDiff ℝ m f)
    (hint : ∀ k ≤ m, SumuduIntegrableOn (iteratedDeriv k f) u) (htendsto : ∀ k < m,
      Tendsto (fun t ↦ Real.exp (-t / u) * iteratedDeriv k f t) atTop (𝓝 0)) :
    sumuduTransform (caputoDerivOrder m α 0 f) u = u ^ (-α) * sumuduTransform f u -
        ∑ k ∈ Finset.range m, u ^ (-α + (k : ℝ)) * iteratedDeriv k f 0 := by
  rw [show caputoDerivOrder m α 0 f = riemannLiouvilleIntegral ((m : ℝ) - α) 0 (iteratedDeriv m f)
        from funext fun t ↦ caputoDerivOrder_def m α 0 f t,
    sumuduTransform_riemannLiouvilleIntegral (sub_pos.mpr hαm) hu (hint m le_rfl),
    sumuduTransform_iteratedDeriv m hu hcd hint htendsto, mul_sub, Finset.mul_sum,
    rpow_sub_mul_div_pow hu m m le_rfl, Nat.sub_self, Nat.cast_zero, add_zero]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [rpow_sub_mul_div_pow hu m (m - k) (Nat.sub_le m k),
      Nat.sub_sub_self (Finset.mem_range.mp hk).le]

/-- Specialization of Definition 2 to $0 < \alpha < 1$ ($m = 1$):
$S[D_t^\alpha f](u) = u^{-\alpha}(S[f](u) - f(0))$. -/
theorem sumuduTransform_caputoDeriv {α u : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hu : 0 < u) (hcd : ContDiff ℝ 1 f)
    (hf_int : SumuduIntegrableOn f u) (hf'_int : SumuduIntegrableOn (deriv f) u)
    (htendsto : Tendsto (fun t ↦ Real.exp (-t / u) * f t) atTop (𝓝 0)) :
    sumuduTransform (caputoDeriv α 0 f) u = u ^ (-α) * sumuduTransform f u - u ^ (-α) * f 0 := by
  rw [show caputoDeriv α 0 f = caputoDerivOrder 1 α 0 f from
      funext fun t ↦ (caputoDerivOrder_one α 0 f t).symm,
    sumuduTransform_caputoDerivOrder (m := 1) (by simpa using hα1) hu hcd
      (fun k hk ↦ by interval_cases k <;> [simpa using hf_int;
        simpa [iteratedDeriv_one] using hf'_int])
      (fun k hk ↦ by interval_cases k; simpa using htendsto)]; simp

end Papers.arxiv_2506_20457
