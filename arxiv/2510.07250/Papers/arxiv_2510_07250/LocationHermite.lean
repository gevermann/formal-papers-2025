module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.LocationBounds

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Papers.arxiv_2510_07250.FaaDiBruno
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Hermite Integration by Parts and Projection Decay (`arXiv:2510.07250`)

Supporting Hermite analytical lemmas for Section 2.2:
- `hasDerivAt_normHermite`, `integral_ibp_normHermite_rec`: normalized physicist's Hermite
  derivative identity and `r`-fold integration by parts.
- `hermite_proj_locationTarget_le`: `L¹`-Hermite projection bound for `locationTargetDensity`.
-/

@[expose] public section

noncomputable section

open Filter PaperLib MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma physHermite_eq (n : ℕ) (x : ℝ) : physHermite n x =
    (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := rfl

private lemma normHermite_eq (n : ℕ) (x : ℝ) : normHermite n x =
    physHermite n x / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)) := rfl

/-! ### Normalized Hermite derivative, integration by parts, and projection decay -/

/-- Derivative identity for normalized physicist's Hermite polynomials:
$\frac{d}{dx} \overline{H}_{n+1}(x) = \sqrt{2(n+1)}\, \overline{H}_n(x)$. -/
theorem hasDerivAt_normHermite (n : ℕ) (x : ℝ) :
    HasDerivAt (normHermite (n + 1)) (Real.sqrt (2 * ((n : ℝ) + 1)) * normHermite n x) x := by
  have hp : HasDerivAt
      (fun t : ℝ ↦ Polynomial.aeval (t * Real.sqrt 2) (Polynomial.hermite (n + 1)))
      (((n : ℝ) + 1) * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) *
        Real.sqrt 2) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt 2) (Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sqrt 2)
    have hcomp :=
      ((Polynomial.hermite (n + 1)).hasDerivAt_aeval (x * Real.sqrt 2)).comp x hmul
    rw [Polynomial.derivative_hermite_succ, map_nsmul, nsmul_eq_mul] at hcomp
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have hphys : HasDerivAt (physHermite (n + 1)) (2 * ((n : ℝ) + 1) * physHermite n x) x := by
    simp_rw [funext (physHermite_eq (n + 1))]
    convert hp.const_mul ((Real.sqrt 2) ^ (n + 1)) using 1
    rw [physHermite_eq, pow_succ]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_lt_two.le
    calc 2 * ((n : ℝ) + 1) * ((Real.sqrt 2) ^ n *
          Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n))
        = (Real.sqrt 2 * Real.sqrt 2) * ((n : ℝ) + 1) * ((Real.sqrt 2) ^ n *
            Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)) := by rw [h2]
      _ = (Real.sqrt 2) ^ n * Real.sqrt 2 * (((n : ℝ) + 1) *
            Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) * Real.sqrt 2) := by ring
  let d0 : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ))
  let d1 : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ (n + 1) * ((n + 1)! : ℝ))
  have hd0 : 0 < d0 := by positivity
  have hc : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) := by positivity
  have hd1_eq : d1 = Real.sqrt (2 * ((n : ℝ) + 1)) * d0 := by
    dsimp [d1, d0]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; rw [pow_succ, Nat.factorial_succ]; push_cast; ring
  simp_rw [funext (normHermite_eq (n + 1))]
  convert hphys.div_const d1 using 1
  rw [normHermite_eq, hd1_eq]
  have hsq : Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (2 * ((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  calc Real.sqrt (2 * ((n : ℝ) + 1)) * (physHermite n x / d0)
      = (Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt (2 * ((n : ℝ) + 1))) * physHermite n x /
          (Real.sqrt (2 * ((n : ℝ) + 1)) * d0) := by field_simp [hc.ne', hd0.ne']
    _ = 2 * ((n : ℝ) + 1) * physHermite n x / (Real.sqrt (2 * ((n : ℝ) + 1)) * d0) := by
        rw [hsq]

private lemma normHermite_contDiff (n : ℕ) : ContDiff ℝ ⊤ (normHermite n) := by
  have hev : normHermite n = fun x : ℝ ↦ ((Real.sqrt 2) ^ n /
      Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ))) *
        Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := funext fun x ↦ by
    rw [normHermite_eq, physHermite_eq]; ring
  rw [hev]
  exact contDiff_const.mul
    (((Polynomial.hermite n).contDiff_aeval ⊤).comp (contDiff_id.mul contDiff_const))

/-- `r`-fold integration by parts against normalized physicist's Hermite polynomials on `ℝ`. -/
theorem integral_ibp_normHermite_rec (r : ℕ) : ∀ (n : ℕ) (F : ℝ → ℝ), ContDiff ℝ ⊤ F →
    (∀ l < r, Integrable (fun x : ℝ ↦ iteratedDeriv l F x * normHermite (n + l) x) volume) →
    (∀ l < r, Integrable (fun x : ℝ ↦ iteratedDeriv (l + 1) F x *
      normHermite (n + 1 + l) x) volume) →
    (∀ l < r, Tendsto (fun x : ℝ ↦ iteratedDeriv l F x * normHermite (n + 1 + l) x)
      atTop (𝓝 0)) →
    (∀ l < r, Tendsto (fun x : ℝ ↦ iteratedDeriv l F x * normHermite (n + 1 + l) x)
      atBot (𝓝 0)) →
    ∫ x : ℝ, F x * normHermite n x =
      ((-1 : ℝ) ^ r / ∏ j ∈ Finset.range r, Real.sqrt (2 * ((n + j : ℕ) + 1))) *
        ∫ x : ℝ, iteratedDeriv r F x * normHermite (n + r) x := by
  induction r with
  | zero => intro n F _ _ _ _ _; simp
  | succ r ih =>
    intro n F hF hint0 hint1 htop hbot
    let c : ℝ := Real.sqrt (2 * ((n : ℝ) + 1))
    have hc : 0 < c := by positivity
    have h0_c : Integrable (F * fun x ↦ c * normHermite n x) volume :=
      ((hint0 0 (Nat.succ_pos r)).const_mul c).congr (ae_of_all _ fun x ↦ by
        dsimp [c]; simp only [iteratedDeriv_zero]; ring)
    have h1_c : Integrable (deriv F * normHermite (n + 1)) volume :=
      (hint1 0 (Nat.succ_pos r)).congr (ae_of_all _ fun x ↦ by
        simp only [Pi.mul_apply, zero_add, add_zero, iteratedDeriv_one])
    have hstep := integral_mul_deriv_eq_deriv_mul
      (u := F) (u' := deriv F) (v := normHermite (n + 1))
      (v' := fun x ↦ c * normHermite n x)
      (fun x _ ↦ (hF.differentiable (by simp) x).hasDerivAt)
      (fun x _ ↦ hasDerivAt_normHermite n x)
      h0_c h1_c (hbot 0 (Nat.succ_pos r)) (htop 0 (Nat.succ_pos r))
    have hmul : ∫ x : ℝ, F x * normHermite n x =
        (-c⁻¹) * ∫ x : ℝ, deriv F x * normHermite (n + 1) x := by
      have h1 : c * ∫ x : ℝ, F x * normHermite n x =
          -∫ x : ℝ, deriv F x * normHermite (n + 1) x := by
        have hstep' : ∫ x : ℝ, F x * (c * normHermite n x) =
            -∫ x : ℝ, deriv F x * normHermite (n + 1) x := by linarith [hstep]
        rw [← integral_const_mul, ← hstep']
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      calc ∫ x : ℝ, F x * normHermite n x = c⁻¹ * (c * ∫ x : ℝ, F x * normHermite n x) := by
            field_simp [hc.ne']
        _ = (-c⁻¹) * ∫ x : ℝ, deriv F x * normHermite (n + 1) x := by rw [h1]; ring
    have hcd_d : ContDiff ℝ ⊤ (deriv F) := (contDiff_succ_iff_deriv (n := ⊤)).mp hF |>.2.2
    have hih := ih (n + 1) (deriv F) hcd_d
      (fun l hl ↦ by
        simpa [iteratedDeriv_succ', Nat.add_assoc, Nat.add_comm 1 l] using
          hint1 l (Nat.lt_succ_of_lt hl))
      (fun l hl ↦ by
        simpa [iteratedDeriv_succ', Nat.add_assoc, show 1 + (l + 1) = 1 + 1 + l by omega] using
          hint1 (l + 1) (Nat.succ_lt_succ hl))
      (fun l hl ↦ by
        simpa [iteratedDeriv_succ', Nat.add_assoc, show 1 + (l + 1) = 1 + 1 + l by omega] using
          htop (l + 1) (Nat.succ_lt_succ hl))
      (fun l hl ↦ by
        simpa [iteratedDeriv_succ', Nat.add_assoc, show 1 + (l + 1) = 1 + 1 + l by omega] using
          hbot (l + 1) (Nat.succ_lt_succ hl))
    rw [hmul, hih]
    have hprod : (∏ j ∈ Finset.range (r + 1), Real.sqrt (2 * ((n + j : ℕ) + 1))) =
        c * ∏ j ∈ Finset.range r, Real.sqrt (2 * ((n + 1 + j : ℕ) + 1)) := by
      rw [Finset.prod_range_succ']; dsimp [c]
      rw [mul_comm]; congr 2; ext j; simp [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hprod, show iteratedDeriv r (deriv F) = iteratedDeriv (r + 1) F from
      (iteratedDeriv_succ' (f := F) (n := r)).symm,
      show n + 1 + r = n + (r + 1) by omega, pow_succ]
    have hp0 : (∏ j ∈ Finset.range r, Real.sqrt (2 * ((n + 1 + j : ℕ) + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    field_simp [hc.ne', hp0]

private lemma iteratedDeriv_exp_neg_sq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t ^ 2)) x =
      (-1 : ℝ) ^ k * physHermite k x * Real.exp (-x ^ 2) := by
  have hexp1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t ^ 2)) x
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
          iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t ^ 2)) x := by
        rw [hsign, hexp1, one_mul, one_mul]
    _ = (-1 : ℝ) ^ k * physHermite k x * Real.exp (-x ^ 2) := by
        rw [physHermite_eq_rodrigues]; ring

private lemma locationTarget_shift_deriv_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (τ σ θ y : ℝ)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x =
      (Real.sqrt 2 * σ) ^ k * (-τ⁻¹) ^ k * τ⁻¹ *
        iteratedDeriv k (fun u ↦ Real.exp (-ψ u)) ((y - (θ + Real.sqrt 2 * σ * x)) / τ) := by
  have heq : (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) =
      fun t ↦ τ⁻¹ * Real.exp (-ψ ((-(Real.sqrt 2 * σ / τ)) * t + (y - θ) / τ)) := funext fun t ↦ by
    rw [locationTargetDensity_eq, show (y - (θ + Real.sqrt 2 * σ * t)) / τ =
      (-(Real.sqrt 2 * σ / τ)) * t + (y - θ) / τ by ring]
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine hψ.neg.exp k]
  rw [show (-(Real.sqrt 2 * σ / τ)) * x + (y - θ) / τ = (y - (θ + Real.sqrt 2 * σ * x)) / τ by
    ring, show -(Real.sqrt 2 * σ / τ) = (Real.sqrt 2 * σ) * (-τ⁻¹) by ring, mul_pow]
  ring

private lemma contDiff_top_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ k : ℕ, ContDiff ℝ ⊤ (iteratedDeriv k f)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ']
    exact contDiff_top_iteratedDeriv ((contDiff_succ_iff_deriv (n := ⊤)).mp hf).2.2 k

private lemma integrable_and_vanish_locationTarget_shift {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (θ y : ℝ) (k : ℕ) :
    Integrable (fun x ↦ iteratedDeriv k (fun t ↦
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x) volume ∧
    Tendsto (fun x ↦ iteratedDeriv k (fun t ↦
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ iteratedDeriv k (fun t ↦
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x) atBot (𝓝 0) := by
  let a : ℝ := -(Real.sqrt 2 * σ / τ); let b : ℝ := (y - θ) / τ
  have ha : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne'
    hτ.ne')
  have heq : (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) =
      fun t ↦ τ⁻¹ * Real.exp (-ψ (a * t + b)) := funext fun t ↦ by
    rw [locationTargetDensity_eq]; dsimp [a, b]
    rw [show (y - (θ + Real.sqrt 2 * σ * t)) / τ =
      (-(Real.sqrt 2 * σ / τ)) * t + (y - θ) / τ by ring]
  have h0 := heq ▸ (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine hLog hτ ha b k).1
  have h1 := heq ▸ (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine hLog hτ ha b (k + 1)).1
  have hcd : ContDiff ℝ ⊤ (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) :=
    heq ▸ contDiff_const.mul ((hLog.smooth.comp ((contDiff_const.mul contDiff_id).add
      contDiff_const)).neg.exp)
  obtain ⟨htop, hbot, _⟩ := tendsto_atTop_atBot_zero_of_integrable_deriv
    ((contDiff_top_iteratedDeriv hcd k).of_le le_top) h0 (by simpa [iteratedDeriv_succ] using h1)
  exact ⟨h0, htop, hbot⟩

private lemma locationTarget_gauss_mul_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (τ σ θ y : ℝ)
    (k m : ℕ) (x : ℝ) :
    |iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2) *
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x * normHermite m x| ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
        |iteratedDeriv (k - i) (fun t ↦
          locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x| := by
  let g : ℝ → ℝ := fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)
  have hg : ContDiff ℝ ⊤ g := contDiff_const.mul ((hψ.comp ((contDiff_const.sub
    (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const τ)).neg.exp)
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  rw [iteratedDeriv_fun_mul (hexp.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top),
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hhm : |physHermite i x * Real.exp (-x ^ 2) * normHermite m x| ≤
      Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) := by
    let ci : ℝ := Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ))
    have hsplit : physHermite i x * Real.exp (-x ^ 2) * normHermite m x =
        ci * (normHermite i x * Real.exp (-(x ^ 2 / 2))) *
          (normHermite m x * Real.exp (-(x ^ 2 / 2))) := by
      have hci : ci ≠ 0 := by dsimp [ci]; positivity
      rw [normHermite_eq i x,
        show Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) by
          rw [← Real.exp_add]; congr 1; ring]
      field_simp [hci]; ring
    rw [hsplit, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (abs_normHermite_mul_exp_le_one m x)).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_normHermite_mul_exp_le_one i x))
  have hgroup : ((k.choose i : ℝ) * iteratedDeriv i (fun t ↦ Real.exp (-t ^ 2)) x *
        iteratedDeriv (k - i) g x) * normHermite m x =
      ((k.choose i : ℝ) * (-1 : ℝ) ^ i) *
        (physHermite i x * Real.exp (-x ^ 2) * normHermite m x) *
        iteratedDeriv (k - i) g x := by rw [iteratedDeriv_exp_neg_sq]; ring
  rw [hgroup, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhm (Nat.cast_nonneg _))
    (abs_nonneg _)

private lemma abs_hermite_prod_integrable_and_integral_le (k m : ℕ) :
    Integrable (fun x : ℝ ↦ |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x|) volume ∧
    ∫ x : ℝ, |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x| ≤ 1 := by
  have hk_sq : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction k x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (TauCeti.continuous_hermiteFunction k).aestronglyMeasurable).mp
      (TauCeti.memLp_two_hermiteFunction k)
  have hm_sq : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction m x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (TauCeti.continuous_hermiteFunction m).aestronglyMeasurable).mp
      (TauCeti.memLp_two_hermiteFunction m)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x|) volume :=
    ((TauCeti.continuous_hermiteFunction k).mul
      (TauCeti.continuous_hermiteFunction m)).abs.aestronglyMeasurable
  have ham : ∀ x : ℝ, ‖|TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x|‖ ≤
      (TauCeti.hermiteFunction k x ^ 2 + TauCeti.hermiteFunction m x ^ 2) / 2 := fun x ↦ by
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|TauCeti.hermiteFunction k x| - |TauCeti.hermiteFunction m x|),
      abs_mul (TauCeti.hermiteFunction k x) (TauCeti.hermiteFunction m x),
      sq_abs (TauCeti.hermiteFunction k x), sq_abs (TauCeti.hermiteFunction m x)]
  have hint : Integrable
      (fun x : ℝ ↦ |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x|) volume :=
    ((hk_sq.add hm_sq).div_const 2).mono' hmeas (ae_of_all _ ham)
  have hik : ∫ x : ℝ, TauCeti.hermiteFunction k x ^ 2 = 1 := by
    simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction k k
  have him : ∫ x : ℝ, TauCeti.hermiteFunction m x ^ 2 = 1 := by
    simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction m m
  refine ⟨hint, (integral_mono hint ((hk_sq.add hm_sq).div_const 2) fun x ↦ by
    simpa [Real.norm_eq_abs] using ham x).trans_eq ?_⟩
  rw [integral_div, show (∫ x : ℝ, ((fun x ↦ TauCeti.hermiteFunction k x ^ 2) +
    fun x ↦ TauCeti.hermiteFunction m x ^ 2) x) =
      (∫ x, TauCeti.hermiteFunction k x ^ 2) + (∫ x, TauCeti.hermiteFunction m x ^ 2) from
    integral_add hk_sq hm_sq, hik, him]
  norm_num

private lemma locationTarget_shift_y_integral_le {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hτ_ge : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ) (θ : ℝ) (m : ℕ) :
    (∀ x : ℝ, Integrable (fun y : ℝ ↦ |iteratedDeriv m (fun t ↦
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x|) volume) ∧
    (∀ x : ℝ, ∫ y : ℝ, |iteratedDeriv m (fun t ↦
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x| ≤
      (m ! : ℝ) * (1 / 4 : ℝ) ^ m * ((cPsi * m)! : ℝ)) := by
  have heq : ∀ x y : ℝ, |iteratedDeriv m (fun t ↦
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x| =
      (Real.sqrt 2 * σ / τ) ^ m * |τ⁻¹ * iteratedDeriv m (fun u ↦ Real.exp (-ψ u))
        ((y - (θ + Real.sqrt 2 * σ * x)) / τ)| := fun x y ↦ by
    rw [locationTarget_shift_deriv_eq hLog.smooth]
    simp only [abs_mul, abs_pow, abs_neg, abs_of_pos hσ, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
      abs_of_pos (inv_pos.mpr hτ), div_eq_mul_inv, mul_pow]
    ring
  have hfun : (fun t : ℝ ↦ (1 : ℝ)⁻¹ * Real.exp (-ψ (1 * t + 0))) =
      fun u : ℝ ↦ Real.exp (-ψ u) := funext fun u ↦ by simp
  have h1_int : Integrable (fun t : ℝ ↦ iteratedDeriv m (fun u ↦ Real.exp (-ψ u)) t) volume ∧
      ∫ t : ℝ, |iteratedDeriv m (fun u ↦ Real.exp (-ψ u)) t| ≤
        (m ! : ℝ) * cTildePsi ^ m * Real.exp 1 * ((cPsi * m)! : ℝ) := by
    have h0 := integrable_and_integral_abs_iteratedDeriv_exp_neg_affine hLog one_pos one_ne_zero 0 m
    rw [hfun] at h0; simpa using h0
  have hint_y : ∀ x : ℝ, Integrable (fun y : ℝ ↦ |iteratedDeriv m (fun t ↦
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x|) volume := fun x ↦ by
    simp_rw [heq x]
    have hcov : Integrable (fun y : ℝ ↦ τ⁻¹ * |iteratedDeriv m (fun u ↦ Real.exp (-ψ u))
        ((y - (θ + Real.sqrt 2 * σ * x)) / τ)|) volume :=
      (((integrable_comp_div_iff (fun t ↦ |iteratedDeriv m (fun u ↦ Real.exp (-ψ u)) t|)
        hτ.ne').mpr h1_int.1.abs).const_mul τ⁻¹).comp_sub_right (θ + Real.sqrt 2 * σ * x)
    exact (hcov.congr (ae_of_all _ fun y ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hτ)])).const_mul _
  refine ⟨hint_y, fun x ↦ ?_⟩
  simp_rw [heq x, integral_const_mul]
  have hval : ∫ y : ℝ, |τ⁻¹ * iteratedDeriv m (fun u ↦ Real.exp (-ψ u))
      ((y - (θ + Real.sqrt 2 * σ * x)) / τ)| =
      ∫ t : ℝ, |iteratedDeriv m (fun u ↦ Real.exp (-ψ u)) t| := by
    simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hτ), integral_const_mul]
    rw [integral_sub_right_eq_self (fun u ↦ |iteratedDeriv m (fun z ↦ Real.exp (-ψ z)) (u / τ)|)
      (θ + Real.sqrt 2 * σ * x),
      Measure.integral_comp_div (fun z ↦ |iteratedDeriv m (fun u ↦ Real.exp (-ψ u)) z|) τ,
      abs_of_pos hτ, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
  rw [hval]
  cases m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.mul_zero,
      iteratedDeriv_zero]
    simp_rw [abs_of_pos (Real.exp_pos _)]
    exact hLog.integralExpEqOne.le
  | succ m =>
    have hcT := hLog.cTildePos
    have hrat : Real.sqrt 2 * σ * cTildePsi / τ ≤ (4 * Real.exp 1)⁻¹ := (div_le_iff₀ hτ).mpr <| by
      have hmul : Real.sqrt 2 * σ * cTildePsi =
          (4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi) * (4 * Real.exp 1)⁻¹ := by
        field_simp [(Real.exp_pos 1).ne']
      calc Real.sqrt 2 * σ * cTildePsi = _ := hmul
        _ ≤ τ * (4 * Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_right hτ_ge (by positivity)
        _ = (4 * Real.exp 1)⁻¹ * τ := mul_comm _ _
    have he_pow : ((Real.exp 1) ^ (m + 1))⁻¹ * Real.exp 1 ≤ 1 := by
      have hle : Real.exp 1 ≤ (Real.exp 1) ^ (m + 1) :=
        le_self_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Nat.succ_ne_zero m)
      rw [inv_mul_le_iff₀ (pow_pos (Real.exp_pos 1) _), mul_one]; exact hle
    have hrw : (Real.sqrt 2 * σ / τ) ^ (m + 1) * cTildePsi ^ (m + 1) =
        (Real.sqrt 2 * σ * cTildePsi / τ) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hpow_le : (Real.sqrt 2 * σ * cTildePsi / τ) ^ (m + 1) ≤ (4 * Real.exp 1)⁻¹ ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hrat (m + 1)
    calc (Real.sqrt 2 * σ / τ) ^ (m + 1) *
          ∫ t : ℝ, |iteratedDeriv (m + 1) (fun u ↦ Real.exp (-ψ u)) t|
        ≤ (Real.sqrt 2 * σ / τ) ^ (m + 1) *
            (((m + 1)! : ℝ) * cTildePsi ^ (m + 1) * Real.exp 1 * ((cPsi * (m + 1))! : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_int.2 (by positivity)
      _ = ((Real.sqrt 2 * σ / τ) ^ (m + 1) * cTildePsi ^ (m + 1)) * Real.exp 1 *
            ((m + 1)! : ℝ) * ((cPsi * (m + 1))! : ℝ) := by ring
      _ = (Real.sqrt 2 * σ * cTildePsi / τ) ^ (m + 1) * Real.exp 1 *
            ((m + 1)! : ℝ) * ((cPsi * (m + 1))! : ℝ) := by rw [hrw]
      _ ≤ (4 * Real.exp 1)⁻¹ ^ (m + 1) * Real.exp 1 *
            ((m + 1)! : ℝ) * ((cPsi * (m + 1))! : ℝ) := by gcongr
      _ = ((1 / 4 : ℝ) ^ (m + 1) * (((Real.exp 1) ^ (m + 1))⁻¹ * Real.exp 1)) *
            ((m + 1)! : ℝ) * ((cPsi * (m + 1))! : ℝ) := by
          rw [mul_inv, mul_pow, show ((4 : ℝ)⁻¹) = 1 / 4 by norm_num]; ring
      _ ≤ (1 / 4 : ℝ) ^ (m + 1) * 1 * ((m + 1)! : ℝ) * ((cPsi * (m + 1))! : ℝ) := by gcongr
      _ = ((m + 1)! : ℝ) * (1 / 4 : ℝ) ^ (m + 1) * ((cPsi * (m + 1))! : ℝ) := by ring

private lemma geom_range_four_inv_le_two (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ (r - k) ≤ 2 := by
  have hsub : ∑ k ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ (r - k) =
      ∑ k ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ (r + 1 - 1 - k) := rfl
  rw [hsub, Finset.sum_range_reflect (fun k ↦ (1 / 4 : ℝ) ^ k) (r + 1)]
  have hm := mul_geom_sum (1 / 4 : ℝ) (r + 1)
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (r + 1)]

private lemma locationTarget_gauss_mul_prop {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (θ y : ℝ) (k m : ℕ) :
    Integrable (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2) *
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x * normHermite m x) volume ∧
    Tendsto (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2) *
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x * normHermite m x)
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2) *
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x * normHermite m x)
      atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)
  have hcd : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2) * g t) :=
    (Real.contDiff_exp.comp (contDiff_id.pow 2).neg).mul
      (contDiff_const.mul ((hLog.smooth.comp ((contDiff_const.sub (contDiff_const.add
        (contDiff_const.mul contDiff_id))).div_const τ)).neg.exp))
  have hcont : Continuous (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2) * g t) x *
      normHermite m x) :=
    (hcd.continuous_iteratedDeriv k (by simp)).mul (normHermite_contDiff m).continuous
  have hi_prop : ∀ i ∈ Finset.range (k + 1),
      Integrable (fun x : ℝ ↦ (k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
        |iteratedDeriv (k - i) g x|) volume ∧
      Tendsto (fun x : ℝ ↦ (k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
        |iteratedDeriv (k - i) g x|) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
        |iteratedDeriv (k - i) g x|) atBot (𝓝 0) := fun i _ ↦ by
    obtain ⟨hi0, hitop, hibot⟩ := integrable_and_vanish_locationTarget_shift hLog hσ hτ θ y (k - i)
    refine ⟨hi0.abs.const_mul _, ?_, ?_⟩
    · simpa using hitop.abs.const_mul ((k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)))
    · simpa using hibot.abs.const_mul ((k.choose i : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)))
  have hsum_int : Integrable (fun x : ℝ ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
      |iteratedDeriv (k - i) g x|) volume :=
    integrable_finsetSum _ fun i hi ↦ (hi_prop i hi).1
  have hpt := fun x ↦ locationTarget_gauss_mul_bound hLog.smooth τ σ θ y k m x
  have hsum_top : Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
      |iteratedDeriv (k - i) g x|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (k + 1)) fun i hi ↦ (hi_prop i hi).2.1
  have hsum_bot : Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ i * (i ! : ℝ)) *
      |iteratedDeriv (k - i) g x|) atBot (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (k + 1)) fun i hi ↦ (hi_prop i hi).2.2
  refine ⟨hsum_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using hpt x),
    squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hpt x) hsum_top,
    squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hpt x) hsum_bot⟩

private lemma fidi_fubini_bound {A : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck)
    (hA_nn : ∀ y x : ℝ, 0 ≤ A y x) (hA_meas : Measurable (Function.uncurry A))
    (hA_y_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ A y x) volume)
    (hA_y : ∀ x : ℝ, ∫ y : ℝ, A y x ≤ Ck)
    (hH_nn : ∀ x : ℝ, 0 ≤ H x) (hH_meas : Measurable H)
    (hH_int : Integrable H volume) (hH_one : ∫ x : ℝ, H x ≤ 1) :
    Integrable (fun y : ℝ ↦ ∫ x : ℝ, A y x * H x) volume ∧
    ∫ y : ℝ, (∫ x : ℝ, A y x * H x) ≤ Ck := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ A p.1 p.2 * H p.2) :=
    hA_meas.mul (hH_meas.comp measurable_snd)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 p.2 * H p.2) (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x ↦ (hA_y_int x).mul_const (H x),
      (hH_int.const_mul Ck).mono'
        hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hA_nn _ x) (hH_nn x)), integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hA_y x) (hH_nn x)
  have hint_r : Integrable (fun x : ℝ ↦ (∫ y : ℝ, A y x) * H x) volume :=
    hprod_int.integral_prod_right.congr (ae_of_all _ fun x ↦ by
      dsimp only; exact integral_mul_const _ _)
  refine ⟨hprod_int.integral_prod_left, ?_⟩
  calc ∫ y : ℝ, ∫ x : ℝ, A y x * H x
      = ∫ x : ℝ, (∫ y : ℝ, A y x) * H x := by
        rw [integral_integral_swap hprod_int]
        exact integral_congr_ae (ae_of_all _ fun x ↦ integral_mul_const _ _)
    _ ≤ ∫ x : ℝ, Ck * H x := integral_mono hint_r
          (hH_int.const_mul Ck) fun x ↦ mul_le_mul_of_nonneg_right (hA_y x) (hH_nn x)
    _ ≤ Ck := by rw [integral_const_mul]; exact mul_le_of_le_one_right hCk hH_one

private lemma locationTarget_hermite_B_le {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hτ_ge : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ) (θ : ℝ) (n r k : ℕ) :
    Integrable (fun y : ℝ ↦ ∫ x : ℝ, |iteratedDeriv (r - k)
      (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x| *
      |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x|) volume ∧
    ∫ y : ℝ, (∫ x : ℝ, |iteratedDeriv (r - k)
      (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x| *
      |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x|) ≤
      ((r - k)! : ℝ) * (1 / 4 : ℝ) ^ (r - k) * ((cPsi * (r - k))! : ℝ) := by
  have hA_meas : Measurable (Function.uncurry fun y x : ℝ ↦
      |iteratedDeriv (r - k)
        (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x|) := by
    have heqA : (Function.uncurry fun y x : ℝ ↦ |iteratedDeriv (r - k)
        (fun t ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * t)) x|) = fun p : ℝ × ℝ ↦
        |(Real.sqrt 2 * σ) ^ (r - k) * (-τ⁻¹) ^ (r - k) * τ⁻¹ *
          iteratedDeriv (r - k) (fun u ↦ Real.exp (-ψ u))
            ((p.1 - (θ + Real.sqrt 2 * σ * p.2)) / τ)| := by
      ext ⟨y, x⟩; exact congrArg abs (locationTarget_shift_deriv_eq hLog.smooth τ σ θ y (r - k) x)
    rw [heqA]
    exact (((hLog.smooth.neg.exp.continuous_iteratedDeriv (r - k) (by simp)).comp
      (((continuous_fst.sub (continuous_const.add
        (continuous_const.mul continuous_snd))).div_const τ))).const_mul _).abs.measurable
  have hH_meas : Measurable (fun x : ℝ ↦
      |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x|) :=
    ((TauCeti.continuous_hermiteFunction k).mul
      (TauCeti.continuous_hermiteFunction (n + r))).abs.measurable
  obtain ⟨hy_int, hy_bd⟩ := locationTarget_shift_y_integral_le hLog hσ hτ hτ_ge θ (r - k)
  obtain ⟨hH_int, hH_bd⟩ := abs_hermite_prod_integrable_and_integral_le k (n + r)
  exact fidi_fubini_bound (by positivity) (fun _ _ ↦ abs_nonneg _) hA_meas hy_int hy_bd
    (fun _ ↦ abs_nonneg _) hH_meas hH_int hH_bd

/-- `L¹`-Hermite projection bound for `locationTargetDensity ψ τ` at order `n ≥ 1` and IBP depth
`r : ℕ`, proved via `TauCeti.integral_hermiteFunction_mul_hermiteFunction` and AM–GM. -/
theorem hermite_proj_locationTarget_le {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hτ_ge : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    Integrable (fun y : ℝ ↦ |∫ x : ℝ, locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
      normHermite n x * Real.exp (-x ^ 2)|) volume ∧
    ∫ y : ℝ, |∫ x : ℝ, locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
        normHermite n x * Real.exp (-x ^ 2)| ≤
      4 * (r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r := by
  let g : ℝ → ℝ → ℝ := fun y x ↦ locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x)
  let B : ℕ → ℝ → ℝ := fun k y ↦ ∫ x : ℝ, |iteratedDeriv (r - k) (g y) x| *
    |TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x|
  have hB_prop : ∀ k, Integrable (B k) volume ∧
      ∫ y : ℝ, B k y ≤ ((r - k)! : ℝ) * (1 / 4 : ℝ) ^ (r - k) * ((cPsi * (r - k))! : ℝ) :=
    fun k ↦ locationTarget_hermite_B_le hLog hσ hτ hτ_ge θ n r k
  let P : ℝ := ∏ j ∈ Finset.range r, Real.sqrt (2 * ((n + j : ℕ) + 1))
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by positivity
  have hpt_y : ∀ y : ℝ, |∫ x : ℝ, g y x * normHermite n x * Real.exp (-x ^ 2)| ≤
      P⁻¹ * ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * B k y := fun y ↦ by
    have hcd_prod : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2) * g y t) :=
      (Real.contDiff_exp.comp (contDiff_id.pow 2).neg).mul
        (contDiff_const.mul ((hLog.smooth.comp ((contDiff_const.sub (contDiff_const.add
          (contDiff_const.mul contDiff_id))).div_const τ)).neg.exp))
    have hibp := integral_ibp_normHermite_rec r n (fun t ↦ Real.exp (-t ^ 2) * g y t) hcd_prod
      (fun l _ ↦ (locationTarget_gauss_mul_prop hLog hσ hτ θ y l (n + l)).1)
      (fun l _ ↦ (locationTarget_gauss_mul_prop hLog hσ hτ θ y (l + 1) (n + 1 + l)).1)
      (fun l _ ↦ (locationTarget_gauss_mul_prop hLog hσ hτ θ y l (n + 1 + l)).2.1)
      (fun l _ ↦ (locationTarget_gauss_mul_prop hLog hσ hτ θ y l (n + 1 + l)).2.2)
    have hmul_eq : (fun x : ℝ ↦ g y x * normHermite n x * Real.exp (-x ^ 2)) =
        fun x ↦ (Real.exp (-x ^ 2) * g y x) * normHermite n x := funext fun x ↦ by ring
    rw [hmul_eq, hibp, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hP_pos, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
      Real.contDiff_exp.comp (contDiff_id.pow 2).neg
    have hgd : ContDiff ℝ ⊤ (g y) := contDiff_const.mul ((hLog.smooth.comp ((contDiff_const.sub
      (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const τ)).neg.exp)
    have hterm_eq : ∀ k : ℕ, (fun x : ℝ ↦ (r.choose k : ℝ) *
          iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2)) x *
          iteratedDeriv (r - k) (g y) x * normHermite (n + r) x) =
        fun x ↦ ((r.choose k : ℝ) * (-1 : ℝ) ^ k *
          Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ))) *
          (iteratedDeriv (r - k) (g y) x *
            (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x)) := fun k ↦
      funext fun x ↦ by
        rw [iteratedDeriv_exp_neg_sq,
          show Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) by
            rw [← Real.exp_add]; congr 1; ring,
          ← normHermite_mul_exp_eq_hermiteFunction k x,
          ← normHermite_mul_exp_eq_hermiteFunction (n + r) x, normHermite_eq k x]
        have hck : Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) ≠ 0 := by positivity
        field_simp [hck]
    have hint_term : ∀ k ∈ Finset.range (r + 1), Integrable (fun x : ℝ ↦
        (r.choose k : ℝ) * iteratedDeriv k (fun t ↦ Real.exp (-t ^ 2)) x *
          iteratedDeriv (r - k) (g y) x * normHermite (n + r) x) volume := fun k _ ↦ by
      rw [hterm_eq k]
      refine Integrable.const_mul ?_ _
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ iteratedDeriv (r - k) (g y) x *
          (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (n + r) x)) volume :=
        ((hgd.continuous_iteratedDeriv (r - k) (by simp)).mul
          ((TauCeti.continuous_hermiteFunction k).mul
            (TauCeti.continuous_hermiteFunction (n + r)))).aestronglyMeasurable
      refine (integrable_and_vanish_locationTarget_shift hLog hσ hτ θ y (r - k)).1.abs.mono' hm
        (ae_of_all _ fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_hermiteFunction_le_one k x)).trans
          (Real.abs_hermiteFunction_le_one (n + r) x))
    simp_rw [iteratedDeriv_fun_mul (hexp.contDiffAt.of_le le_top) (hgd.contDiffAt.of_le le_top),
      Finset.sum_mul]
    rw [integral_finsetSum _ hint_term]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [hterm_eq k, integral_const_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans_eq
      (integral_congr_ae (ae_of_all _ fun x ↦ abs_mul _ _))) (by positivity)
  let RHS : ℝ → ℝ := fun y ↦ P⁻¹ * ∑ k ∈ Finset.range (r + 1),
    (r.choose k : ℝ) * Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * B k y
  have hint_rhs : Integrable RHS volume :=
    (integrable_finsetSum _ fun k _ ↦ (hB_prop k).1.const_mul _).const_mul P⁻¹
  have hm_prod : Measurable (Function.uncurry fun y x : ℝ ↦
      g y x * normHermite n x * Real.exp (-x ^ 2)) :=
    (((measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ).comp
      (measurable_fst.prodMk (measurable_const.add
        (measurable_const.mul measurable_snd)))).mul
      ((normHermite_contDiff n).continuous.measurable.comp measurable_snd)).mul
      ((Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable.comp measurable_snd)
  have hint_lhs : Integrable (fun y : ℝ ↦
      |∫ x : ℝ, g y x * normHermite n x * Real.exp (-x ^ 2)|) volume :=
    hint_rhs.mono' hm_prod.stronglyMeasurable.integral_prod_right.norm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt_y y)
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hpt_y).trans ?_⟩
  dsimp only [RHS]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ (hB_prop k).1.const_mul _]
  simp_rw [integral_const_mul]
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≤ 2 :=
    (Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩)).trans
      (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
  have hsum_le : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * (∫ y : ℝ, B k y) ≤
      4 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
          Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * (∫ y : ℝ, B k y) ≤
        (2 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ)) * (1 / 4 : ℝ) ^ (r - k) := by
      intro k hk
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsq2 : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) k), ← pow_mul, mul_comm k 2, pow_mul,
          Real.sq_sqrt zero_lt_two.le]
      have hrt : Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) =
          Real.sqrt (Real.sqrt Real.pi) * (Real.sqrt 2) ^ k * Real.sqrt (k ! : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsq2]
      have hk_fac_le : Real.sqrt (k ! : ℝ) ≤ (k ! : ℝ) := Real.sqrt_le_iff.mpr
        ⟨Nat.cast_nonneg _, by
          nlinarith [show (1 : ℝ) ≤ (k ! : ℝ) from by exact_mod_cast Nat.factorial_pos k]⟩
      have h2k_le : (Real.sqrt 2) ^ k ≤ (Real.sqrt 2) ^ r :=
        pow_le_pow_right₀ (Real.one_le_sqrt.mpr one_le_two) hkr
      have hc_le : ((cPsi * (r - k))! : ℝ) ≤ ((cPsi * r)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.mul_le_mul_left cPsi (by omega))
      have hcomb : (r.choose k : ℝ) * ((r - k)! : ℝ) * Real.sqrt (k ! : ℝ) ≤ (r ! : ℝ) :=
        (mul_le_mul_of_nonneg_left hk_fac_le (by positivity)).trans_eq (by
          exact_mod_cast (by
            rw [mul_assoc, mul_comm ((r - k)!), ← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hkr))
      calc (r.choose k : ℝ) * Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) *
            (∫ y : ℝ, B k y)
          ≤ (r.choose k : ℝ) * (Real.sqrt (Real.sqrt Real.pi) * (Real.sqrt 2) ^ k *
              Real.sqrt (k ! : ℝ)) *
              (((r - k)! : ℝ) * (1 / 4 : ℝ) ^ (r - k) * ((cPsi * (r - k))! : ℝ)) := by
            rw [hrt]; exact mul_le_mul_of_nonneg_left (hB_prop k).2 (by positivity)
        _ = Real.sqrt (Real.sqrt Real.pi) * (Real.sqrt 2) ^ k *
              ((r.choose k : ℝ) * ((r - k)! : ℝ) * Real.sqrt (k ! : ℝ)) *
              ((cPsi * (r - k))! : ℝ) * (1 / 4 : ℝ) ^ (r - k) := by ring
        _ ≤ 2 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ) * (1 / 4 : ℝ) ^ (r - k) := by
            gcongr
    calc ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
          Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * (∫ y : ℝ, B k y)
        ≤ ∑ k ∈ Finset.range (r + 1),
            (2 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ)) * (1 / 4 : ℝ) ^ (r - k) :=
          Finset.sum_le_sum hterm
      _ = (2 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ)) *
            ∑ k ∈ Finset.range (r + 1), (1 / 4 : ℝ) ^ (r - k) := by rw [← Finset.mul_sum]
      _ ≤ (2 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_range_four_inv_le_two r) (by positivity)
      _ = 4 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ) := by ring
  have hP_lb : (Real.sqrt 2) ^ r * (Real.sqrt n) ^ r ≤ P := by
    suffices h : ∀ m : ℕ, (Real.sqrt 2) ^ m * (Real.sqrt n) ^ m ≤
        ∏ j ∈ Finset.range m, Real.sqrt (2 * ((n + j : ℕ) + 1)) from h r
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Finset.prod_range_succ]
      have hstep : Real.sqrt 2 * Real.sqrt n ≤ Real.sqrt (2 * ((n + m : ℕ) + 1)) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 2 * n ≤ 2 * (n + m + 1)))
      calc (Real.sqrt 2 ^ m * Real.sqrt 2) * (Real.sqrt n ^ m * Real.sqrt n)
          = (Real.sqrt 2 ^ m * Real.sqrt n ^ m) * (Real.sqrt 2 * Real.sqrt n) := by ring
        _ ≤ (∏ j ∈ Finset.range m, Real.sqrt (2 * ((n + j : ℕ) + 1))) *
              Real.sqrt (2 * ((n + m : ℕ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hdiv : (Real.sqrt 2) ^ r / P ≤ ((Real.sqrt n) ^ r)⁻¹ := by
    have hsn : 0 < (Real.sqrt n) ^ r := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) r
    rw [div_le_iff₀ hP_pos]
    calc (Real.sqrt 2) ^ r
        = ((Real.sqrt 2) ^ r * (Real.sqrt n) ^ r) * ((Real.sqrt n) ^ r)⁻¹ := by
          field_simp [hsn.ne']
      _ ≤ P * ((Real.sqrt n) ^ r)⁻¹ := mul_le_mul_of_nonneg_right hP_lb (by positivity)
      _ = ((Real.sqrt n) ^ r)⁻¹ * P := mul_comm _ _
  calc P⁻¹ * ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ k * (k ! : ℝ)) * (∫ y : ℝ, B k y)
      ≤ P⁻¹ * (4 * (Real.sqrt 2) ^ r * (r ! : ℝ) * ((cPsi * r)! : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (r ! : ℝ) * ((cPsi * r)! : ℝ) * ((Real.sqrt 2) ^ r / P) := by ring
    _ ≤ 4 * (r ! : ℝ) * ((cPsi * r)! : ℝ) * ((Real.sqrt n) ^ r)⁻¹ :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 4 * (r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r := by rw [div_eq_mul_inv]

end Papers.arxiv_2510_07250
