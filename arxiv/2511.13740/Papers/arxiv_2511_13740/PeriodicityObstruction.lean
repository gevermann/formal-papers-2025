module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Integrability in a
   Time-Dependent Nonlinear Oscillator", arXiv:2511.13740, https://arxiv.org/abs/2511.13740.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13740.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import PaperLib.Analysis.ODE.HarmonicOscillator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Section 4: Rescaling, Positivity, and Periodicity Obstruction for `α₂(t)`

Formalizes Section 4 of `arXiv:2511.13740v1` under standard Lean axioms: time rescaling,
positivity, phase reduction, `ker (D³ + 4 D)`, Fredholm orthogonality, Parseval and `L^∞`
coercivity, Proposition 4.1 (`prop:no-periodic-alpha2`), the Remark 4.1 (`rem:alpha2-aperiodic`)
`C₁ = 0, C₂ ≠ 0` constant-solution counterexample, and Subsection 4.5 Fourier analysis.
-/

public section

namespace Papers.arxiv_2511_13740

open Filter MeasureTheory Set
open scoped Topology

/-! ### Elementary Calculus and Integral Helpers -/

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (k * t)) (-k * Real.sin (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (k * t)) (k * Real.cos (k * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
private lemma hasDerivAt_mul_fn {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := hf.mul hg
private lemma hasDerivAt_add_fn {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t + g t) (f' + g') x := hf.add hg
private lemma hasDerivAt_sub_fn {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun t ↦ f t - g t) (f' - g') x := hf.sub hg
private lemma hasDerivAt_const_mul_fn (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t ↦ c * f t) (c * f') x := hf.const_mul c
private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun t ↦ c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma linearizedOpL_of_derivs {u u' u'' u''' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt u (u' t) t)
    (h2 : ∀ t, HasDerivAt u' (u'' t) t) (h3 : ∀ t, HasDerivAt u'' (u''' t) t) (τ : ℝ) :
    linearizedOpL u τ = u''' τ + 4 * u' τ := by
  have hd1 : deriv u = u' := funext fun t ↦ (h1 t).deriv
  have hd2 : deriv (deriv u) = u'' := by rw [hd1]; exact funext fun t ↦ (h2 t).deriv
  rw [linearizedOpL_apply, hd2, (h3 τ).deriv, hd1]

private lemma linearizedOpL_const_add_mul_sin (c₀ a τ : ℝ) :
    linearizedOpL (fun s ↦ c₀ + a * Real.sin s) τ = 3 * a * Real.cos τ := by
  rw [linearizedOpL_of_derivs (u' := fun s ↦ a * Real.cos s)
    (u'' := fun s ↦ -a * Real.sin s) (u''' := fun s ↦ -a * Real.cos s)
    (fun s ↦ (hasDerivAt_add_fn (hasDerivAt_const s c₀)
      ((Real.hasDerivAt_sin s).const_mul a)).congr_deriv (by ring))
    (fun s ↦ by convert (Real.hasDerivAt_cos s).const_mul a using 1; ring)
    (fun s ↦ by convert (Real.hasDerivAt_sin s).const_mul (-a) using 1)]; ring

private lemma deriv3_comp_div {f : ℝ → ℝ} {ω τ : ℝ} (hf : ContDiffAt ℝ 3 f (τ / ω)) :
    deriv (fun s ↦ f (s / ω)) τ = (1 / ω) * deriv f (τ / ω) ∧
    deriv (deriv (deriv (fun s ↦ f (s / ω)))) τ =
      (1 / ω ^ 3) * deriv (deriv (deriv f)) (τ / ω) := by
  have hloc := (continuousAt_id.div_const ω).tendsto.eventually (hf.eventually (by simp))
  have h1 : ∀ᶠ s in 𝓝 τ, deriv (fun u ↦ f (u / ω)) s = (1 / ω) * deriv f (s / ω) :=
    hloc.mono fun s hs ↦ by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      ((hs.differentiableAt (by simp)).hasDerivAt.comp s ((hasDerivAt_id s).div_const ω)).deriv
  have h2 : ∀ᶠ s in 𝓝 τ,
      deriv (deriv (fun u ↦ f (u / ω))) s = (1 / ω ^ 2) * deriv (deriv f) (s / ω) := by
    filter_upwards [hloc, h1.eventually_nhds] with s hs h1s
    have hd1 := ((hs.derivWithin (m := 2) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have h' := ((hd1.comp s ((hasDerivAt_id s).div_const ω)).const_mul (1 / ω)).deriv
    dsimp only [Function.comp_def, id_eq] at h'; rw [EventuallyEq.deriv_eq h1s, h']; ring
  have hd2 := (((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have h'' := ((hd2.comp τ ((hasDerivAt_id τ).div_const ω)).const_mul (1 / ω ^ 2)).deriv
  dsimp only [Function.comp_def, id_eq] at h''
  exact ⟨h1.self_of_nhds, by rw [EventuallyEq.deriv_eq h2, h'']; ring⟩

private lemma deriv_periodic {f : ℝ → ℝ} {T : ℝ} (hd : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun t ↦ by
  have h1 : deriv (fun s ↦ f (s + T)) t = deriv f t := by
    rw [show (fun s ↦ f (s + T)) = f from funext hper]
  simpa [Function.comp_def, h1] using
    ((hd (t + T)).hasDerivAt.comp t ((hasDerivAt_id t).add_const T)).deriv.symm

private lemma deriv3_comp_add_const {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c τ : ℝ) :
    deriv (fun s ↦ f (s + c)) τ = deriv f (τ + c) ∧
    deriv (deriv (deriv (fun s ↦ f (s + c)))) τ = deriv (deriv (deriv f)) (τ + c) := by
  have da {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
      deriv (fun s ↦ g (s + c)) = fun s ↦ deriv g (s + c) := funext fun s ↦ by
    simpa [Function.comp_def] using
      ((hg (s + c)).hasDerivAt.comp s ((hasDerivAt_id s).add_const c)).deriv
  have h1 := da (hf.differentiable (by simp))
  have h2 : deriv (deriv (fun s ↦ f (s + c))) = fun s ↦ deriv (deriv f) (s + c) := by
    rw [h1]; exact da ((hf.iterate_deriv' 2 1).differentiable (by simp))
  have h3 : deriv (deriv (deriv (fun s ↦ f (s + c)))) =
      fun s ↦ deriv (deriv (deriv f)) (s + c) := by
    rw [h2]; exact da ((hf.iterate_deriv' 1 2).differentiable (by simp))
  exact ⟨congrFun h1 τ, congrFun h3 τ⟩

private lemma twoPi_ic {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable g volume 0 (2 * Real.pi) := hg.intervalIntegrable _ _
private lemma twoPi_integral_le {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g τ ≤ M) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ ≤ 2 * Real.pi * M :=
  (intervalIntegral.integral_mono_on Real.two_pi_pos.le (twoPi_ic hg)
    (twoPi_ic continuous_const) hM).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm])
private lemma twoPi_abs_integral_le {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |g τ| ≤ M) :
    |∫ τ in (0 : ℝ)..(2 * Real.pi), g τ| ≤ 2 * Real.pi * M :=
  (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
    (twoPi_integral_le hg.abs hM)

private lemma twoPi_integral_cos_mul (k : ℤ) (hk : k ≠ 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * τ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.sin ((k : ℝ) * t) / k)
    (fun τ _ ↦ by convert (hasDerivAt_sin_mul k τ).div_const (k : ℝ) using 1; field_simp)
    (twoPi_ic (by fun_prop))]
  simp [show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 by
    simpa [mul_comm] using Real.sin_add_int_mul_two_pi 0 k]
private lemma twoPi_integral_sin_mul (k : ℤ) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * τ) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos ((k : ℝ) * t) / k)
    (fun τ _ ↦ by convert ((hasDerivAt_cos_mul k τ).neg).div_const (k : ℝ) using 1; field_simp)
    (twoPi_ic (by fun_prop))]
  simp [show Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 by
    simpa [mul_comm] using Real.cos_add_int_mul_two_pi 0 k]
private lemma twoPi_integral_cos_two_sq :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * τ) * Real.cos (2 * τ) = Real.pi := by
  rw [show (fun τ ↦ Real.cos (2 * τ) * Real.cos (2 * τ)) =
      fun τ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((4 : ℤ) * τ) from funext fun τ ↦ by
        have h := Real.cos_two_mul (2 * τ)
        rw [show 2 * (2 * τ) = ((4 : ℤ) : ℝ) * τ by norm_num; ring, sq] at h; rw [h]; ring,
    intervalIntegral.integral_add (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    twoPi_integral_cos_mul 4 (by norm_num)]; simp; ring
private lemma twoPi_integral_sin_two_sq :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * τ) * Real.sin (2 * τ) = Real.pi := by
  rw [show (fun τ ↦ Real.sin (2 * τ) * Real.sin (2 * τ)) =
      fun τ ↦ 1 - Real.cos (2 * τ) * Real.cos (2 * τ) from funext fun τ ↦ by
        have h := Real.sin_sq_add_cos_sq (2 * τ); rw [sq, sq] at h; linarith,
    intervalIntegral.integral_sub (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
    twoPi_integral_cos_two_sq]; simp; ring
private lemma twoPi_integral_sin_two_cos_two :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * τ) * Real.cos (2 * τ) = 0 := by
  rw [show (fun τ ↦ Real.sin (2 * τ) * Real.cos (2 * τ)) =
      fun τ ↦ (1 / 2 : ℝ) * Real.sin ((4 : ℤ) * τ) from funext fun τ ↦ by
        have h := Real.sin_two_mul (2 * τ)
        rw [show 2 * (2 * τ) = ((4 : ℤ) : ℝ) * τ by norm_num; ring] at h; rw [h]; ring,
    intervalIntegral.integral_const_mul, twoPi_integral_sin_mul 4, mul_zero]
private lemma twoPi_integral_antiperiodic {g : ℝ → ℝ} (hg : Continuous g)
    (hanti : Function.Antiperiodic g Real.pi) : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0 := by
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2 * Real.pi))
  have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
  rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring,
    show (fun τ ↦ g (τ + Real.pi)) = fun τ ↦ -g τ from funext hanti,
    intervalIntegral.integral_neg] at hc; linarith

/-! ### Subsection 4.1: Time Rescaling (`τ = ω t`, `eq:tau`, `eq:y_red`) -/

/-- Rescaling time by `τ = ω t` (`ω ≠ 0`) transforms `IsAlpha2SolOn U` into
`IsRescaledYSolOn ((fun t ↦ ω * t) '' U)`. -/
theorem isAlpha2SolOn_iff_isRescaledYSolOn {U : Set ℝ} {ω C₁ C₂ : ℝ} (hω : ω ≠ 0)
    (α₂ : ℝ → ℝ) :
    IsAlpha2SolOn U ω C₁ C₂ α₂ ↔
      IsRescaledYSolOn ((fun t ↦ ω * t) '' U) ω C₁ C₂ (fun τ ↦ α₂ (τ / ω)) := by
  rw [isAlpha2SolOn_iff, isRescaledYSolOn_iff]; have hpow : ω ^ 3 ≠ 0 := pow_ne_zero 3 hω
  constructor
  · rintro h τ ⟨t, ht, rfl⟩; obtain ⟨hc, hpos, heq⟩ := h t ht
    have hdiv : (ω * t) / ω = t := by field_simp
    have hc' : ContDiffAt ℝ 3 α₂ ((ω * t) / ω) := by rwa [hdiv]
    obtain ⟨hd1, hd3⟩ := deriv3_comp_div hc'
    refine ⟨hc'.comp (ω * t) (contDiffAt_id.div_const ω), by rwa [hdiv], ?_⟩
    rw [hd1, hd3, hdiv]; convert congrArg ((1 / ω ^ 3) * ·) heq using 1 <;> [simp; rw [mul_zero]]
    field_simp
  · intro h t ht; obtain ⟨hc, hpos, heq⟩ := h (ω * t) ⟨t, ht, rfl⟩
    have hc0 : ContDiffAt ℝ 3 α₂ t := (hc.comp t (contDiffAt_const.mul
      contDiffAt_id)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by dsimp; field_simp)
    have hdiv : (ω * t) / ω = t := by field_simp
    obtain ⟨hd1, hd3⟩ := deriv3_comp_div (by rwa [hdiv] : ContDiffAt ℝ 3 α₂ ((ω * t) / ω))
    rw [hd1, hd3, hdiv] at heq; refine ⟨hc0, by rwa [hdiv] at hpos, ?_⟩
    have hm : (1 / ω ^ 3) * (deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t -
        (C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t)) * α₂ t ^ (-5 / 2 : ℝ)) = 0 := by
      convert heq using 1; field_simp
    exact (mul_eq_zero.mp hm).resolve_left (one_div_ne_zero hpow)

/-- Global equivalence between `IsAlpha2Sol` and `IsRescaledYSol` under `τ = ω t` (`ω ≠ 0`). -/
theorem isAlpha2Sol_iff_isRescaledYSol {ω C₁ C₂ : ℝ} (hω : ω ≠ 0) (α₂ : ℝ → ℝ) :
    IsAlpha2Sol ω C₁ C₂ α₂ ↔ IsRescaledYSol ω C₁ C₂ (fun τ ↦ α₂ (τ / ω)) := by
  have hon := isAlpha2SolOn_iff_isRescaledYSolOn (U := Set.univ) (C₁ := C₁) (C₂ := C₂) hω α₂
  rw [show (fun t ↦ ω * t) '' Set.univ = Set.univ from Set.ext fun τ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨τ / ω, trivial, by field_simp⟩⟩] at hon
  simp only [isAlpha2Sol_iff, isRescaledYSol_iff, contDiff_iff_contDiffAt, isAlpha2SolOn_iff,
    isRescaledYSolOn_iff, Set.mem_univ, forall_const, forall_and] at hon ⊢; exact hon

/-! ### Subsection 4.2: Positivity of `y(τ)` -/

/-- All solutions of the complexified rescaled equation on any nonempty open interval `(τ₁, τ₂)`
are strictly positive when `ω ≠ 0` and `(C₁, C₂) ≠ (0, 0)` (Subsection 4.2). -/
theorem pos_of_isComplexifiedRescaledYSolOn {ω C₁ C₂ τ₁ τ₂ : ℝ} (hω : ω ≠ 0)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) (hτ : τ₁ < τ₂) {y : ℝ → ℝ}
    (hy : IsComplexifiedRescaledYSolOn (Set.Ioo τ₁ τ₂) ω C₁ C₂ y) :
    ∀ τ ∈ Set.Ioo τ₁ τ₂, 0 < y τ := by
  rw [isComplexifiedRescaledYSolOn_iff] at hy
  have hex : ∃ τ₀ ∈ Set.Ioo τ₁ τ₂, C₁ * Real.cos τ₀ + C₂ * Real.sin τ₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; let m := (τ₁ + τ₂) / 2
    have hm : m ∈ Set.Ioo τ₁ τ₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hev : (fun τ ↦ C₁ * Real.cos τ + C₂ * Real.sin τ) =ᶠ[𝓝 m] 0 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hm) hnone
    have hf' : HasDerivAt (fun τ ↦ C₁ * Real.cos τ + C₂ * Real.sin τ)
        (-C₁ * Real.sin m + C₂ * Real.cos m) m :=
      (hasDerivAt_add_fn (hasDerivAt_const_mul_fn C₁ (Real.hasDerivAt_cos m))
        (hasDerivAt_const_mul_fn C₂ (Real.hasDerivAt_sin m))).congr_deriv (by ring)
    have h1 := hnone m hm
    have h2 : -C₁ * Real.sin m + C₂ * Real.cos m = 0 := by rw [← hf'.deriv, hev.deriv_eq]; simp
    have hcs := Real.cos_sq_add_sin_sq m
    exact hC.elim (fun h ↦ h (by linear_combination Real.cos m * h1 - Real.sin m * h2 - C₁ * hcs))
      (fun h ↦ h (by linear_combination Real.sin m * h1 + Real.cos m * h2 - C₂ * hcs))
  obtain ⟨τ₀, hτ₀, hforc⟩ := hex
  have hyτ₀_pos : 0 < y τ₀ := by
    obtain ⟨_, hne, heq⟩ := hy τ₀ hτ₀
    rcases lt_trichotomy (y τ₀) 0 with hlt | heq0 | hgt
    · exfalso; have him := congrArg Complex.im heq
      rw [Complex.ofReal_im, Complex.im_ofReal_mul,
        show (-5 / 2 : ℂ) = ((-5 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.cpow_ofReal_im, Complex.arg_ofReal_of_neg hlt, Complex.norm_real,
        show Real.pi * (-5 / 2) = -(Real.pi / 2 + 2 * Real.pi) by ring, Real.sin_neg,
        Real.sin_add_two_pi, Real.sin_pi_div_two, mul_neg_one] at him
      exact mul_ne_zero (mul_ne_zero (one_div_ne_zero (pow_ne_zero 3 hω)) hforc)
        (neg_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) _).ne') him.symm
    · exact absurd heq0 hne
    · exact hgt
  intro τ hτmem; rcases lt_or_gt_of_ne (hy τ hτmem).2.1 with hlt | hgt; swap; · exact hgt
  exfalso; have hcont : ContinuousOn y (Set.Ioo τ₁ τ₂) :=
    fun s hs ↦ (hy s hs).1.continuousAt.continuousWithinAt
  rcases le_total τ τ₀ with hle | hle
  · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hle
      (hcont.mono (Set.Icc_subset_Ioo hτmem.1 hτ₀.2)) ⟨hlt.le, hyτ₀_pos.le⟩
    exact (hy ξ (Set.Icc_subset_Ioo hτmem.1 hτ₀.2 hξ)).2.1 hξ0
  · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hle
      (hcont.mono (Set.Icc_subset_Ioo hτ₀.1 hτmem.2)) ⟨hlt.le, hyτ₀_pos.le⟩
    exact (hy ξ (Set.Icc_subset_Ioo hτ₀.1 hτmem.2 hξ)).2.1 hξ0

/-- Sharpness witness for Subsection 4.2: when `C₁ = 0` and `C₂ = 0`, `y ≡ -1` solves the
complexified rescaled equation on `ℝ`. -/
theorem isComplexifiedRescaledYSolOn_neg_one_of_zero {ω : ℝ} :
    IsComplexifiedRescaledYSolOn Set.univ ω 0 0 (fun _ ↦ -1) := by
  rw [isComplexifiedRescaledYSolOn_iff]; intro τ _; exact ⟨contDiffAt_const, by norm_num, by simp⟩

/-! ### Subsection 4.3: Phase-Amplitude Reduction (`eq:y_simp`) -/

/-- Phase-amplitude representation `C₁ cos τ + C₂ sin τ = √(C₁² + C₂²) cos (τ - Φ)`. -/
theorem exists_phase_shift_cos (C₁ C₂ : ℝ) :
    ∃ Φ : ℝ, ∀ τ : ℝ,
      C₁ * Real.cos τ + C₂ * Real.sin τ = Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.cos (τ - Φ) := by
  let z : ℂ := (C₁ : ℂ) + (C₂ : ℂ) * Complex.I; refine ⟨Complex.arg z, fun τ ↦ ?_⟩
  have hnorm : ‖z‖ = Real.sqrt (C₁ ^ 2 + C₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, pow_two]
  have hre : ‖z‖ * Real.cos (Complex.arg z) = C₁ := by rw [Complex.norm_mul_cos_arg]; simp [z]
  have him : ‖z‖ * Real.sin (Complex.arg z) = C₂ := by rw [Complex.norm_mul_sin_arg]; simp [z]
  rw [Real.cos_sub, mul_add, ← hnorm]; linear_combination -(Real.cos τ * hre) - Real.sin τ * him

/-- Shifting `τ ↦ τ + Φ` turns `IsRescaledYSol ω C₁ C₂ y` into `IsSimplifiedYSol (C / ω^3)`
and conversely. -/
theorem isRescaledYSol_iff_isSimplifiedYSol_shift {ω C₁ C₂ Φ : ℝ}
    (hΦ : ∀ τ : ℝ,
      C₁ * Real.cos τ + C₂ * Real.sin τ = Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.cos (τ - Φ))
    (y : ℝ → ℝ) :
    IsRescaledYSol ω C₁ C₂ y ↔
      IsSimplifiedYSol (Real.sqrt (C₁ ^ 2 + C₂ ^ 2) / ω ^ 3) (fun τ ↦ y (τ + Φ)) := by
  rw [isRescaledYSol_iff, isSimplifiedYSol_iff]; constructor
  · rintro ⟨hc, hy⟩; refine ⟨hc.comp (contDiff_id.add contDiff_const), fun τ ↦ ?_⟩
    obtain ⟨hpos, heq⟩ := hy (τ + Φ); obtain ⟨hd1, hd3⟩ := deriv3_comp_add_const hc Φ τ
    have htrig := hΦ (τ + Φ); rw [add_sub_cancel_right] at htrig; rw [hd1, hd3]
    refine ⟨hpos, ?_⟩; rw [htrig] at heq; convert show _ = _ from sub_eq_zero.mp heq using 1; ring
  · rintro ⟨hc', hy'⟩
    have hc : ContDiff ℝ 3 y := by
      convert hc'.comp (contDiff_id.sub (contDiff_const (c := Φ))) using 1; ext τ; simp
    refine ⟨hc, fun τ ↦ ?_⟩; obtain ⟨hpos, heq⟩ := hy' (τ - Φ)
    obtain ⟨hd1, hd3⟩ := deriv3_comp_add_const hc Φ (τ - Φ)
    rw [sub_add_cancel] at hpos heq hd1 hd3; rw [hd1, hd3] at heq
    refine ⟨hpos, ?_⟩; rw [hΦ τ, heq]; ring

/-- Forward phase-shift reduction from `IsRescaledYSol` to `IsSimplifiedYSol`. -/
theorem isSimplifiedYSol_shift_of_isRescaledYSol {ω C₁ C₂ Φ : ℝ}
    (hΦ : ∀ τ : ℝ,
      C₁ * Real.cos τ + C₂ * Real.sin τ = Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.cos (τ - Φ))
    {y : ℝ → ℝ} (hy : IsRescaledYSol ω C₁ C₂ y) :
    IsSimplifiedYSol (Real.sqrt (C₁ ^ 2 + C₂ ^ 2) / ω ^ 3) (fun τ ↦ y (τ + Φ)) :=
  (isRescaledYSol_iff_isSimplifiedYSol_shift hΦ y).mp hy

/-- Sign convention equivalence between `(4.6)` (`IsSimplifiedYSol`) and `(4.7)`
(`IsPeriodicSectionYSol`). -/
theorem isPeriodicSectionYSol_iff_isSimplifiedYSol_neg (ε : ℝ) (y : ℝ → ℝ) :
    IsPeriodicSectionYSol ε y ↔ IsSimplifiedYSol (-ε) y := by
  rw [isPeriodicSectionYSol_iff, isSimplifiedYSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-! ### Subsection 4.4: Kernel of `L`, Fredholm Orthogonality, Coercivity, and Proposition 4.1 -/

/-- Exact kernel characterization `ker (D³ + 4 D) = span {1, cos (2τ), sin (2τ)}` for `C³`
functions, proved using `ODE.IsForcedHarmonicSol.eq_of_isForcedHarmonicSol`. -/
theorem linearizedOpL_eq_zero_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    (∀ τ : ℝ, linearizedOpL u τ = 0) ↔
      ∃ c₀ a b : ℝ, ∀ τ : ℝ, u τ = c₀ + a * Real.cos (2 * τ) + b * Real.sin (2 * τ) := by
  constructor
  · intro hL; let v := deriv u; have hc1 : ContDiff ℝ 2 (deriv u) := hu.iterate_deriv' 2 1
    have hd1 := hc1.differentiable (by simp)
    have hd2 := (hc1.iterate_deriv' 1 1).differentiable (by simp)
    have hv_sol : PaperLib.ODE.IsForcedHarmonicSol 2 0 (v 0) (deriv v 0) v :=
      (PaperLib.ODE.isForcedHarmonicSol_iff _ _ _ _ _).mpr
        ⟨deriv v, fun t ↦ (hd1 t).hasDerivAt, fun t ↦ by
          have hLt := hL t; rw [linearizedOpL_apply] at hLt
          rw [show -(2 : ℝ) ^ 2 * v t - (0 : ℝ → ℝ) t = deriv (deriv v) t by dsimp; linarith]
          exact (hd2 t).hasDerivAt, rfl, rfl⟩
    let w : ℝ → ℝ := fun t ↦ v 0 * Real.cos (2 * t) + (deriv v 0 / 2) * Real.sin (2 * t)
    let w' : ℝ → ℝ := fun t ↦ -2 * v 0 * Real.sin (2 * t) + deriv v 0 * Real.cos (2 * t)
    have hw_sol : PaperLib.ODE.IsForcedHarmonicSol 2 0 (v 0) (deriv v 0) w :=
      (PaperLib.ODE.isForcedHarmonicSol_iff _ _ _ _ _).mpr
        ⟨w', fun t ↦ (hasDerivAt_add_fn (hasDerivAt_const_mul_fn (v 0) (hasDerivAt_cos_mul 2 t))
        (hasDerivAt_const_mul_fn (deriv v 0 / 2) (hasDerivAt_sin_mul 2 t))).congr_deriv
        (by dsimp [w']; ring), fun t ↦ (hasDerivAt_add_fn (hasDerivAt_const_mul_fn (-2 * v 0)
        (hasDerivAt_sin_mul 2 t)) (hasDerivAt_const_mul_fn (deriv v 0)
        (hasDerivAt_cos_mul 2 t))).congr_deriv (by dsimp [w]; ring), by simp [w], by simp [w']⟩
    have hvw := hv_sol.eq_of_isForcedHarmonicSol hw_sol
    let a := -(deriv v 0 / 4); let b := v 0 / 2
    have hdu (τ : ℝ) : HasDerivAt u (w τ) τ := by
      rw [← hvw]; exact ((hu.differentiable (by simp)) τ).hasDerivAt
    have hdg : ∀ τ : ℝ, HasDerivAt (fun s ↦ u s - (a * Real.cos (2 * s) + b * Real.sin (2 * s)))
        0 τ := fun τ ↦ (hasDerivAt_sub_fn (hdu τ) (hasDerivAt_add_fn
      (hasDerivAt_const_mul_fn a (hasDerivAt_cos_mul 2 τ))
      (hasDerivAt_const_mul_fn b (hasDerivAt_sin_mul 2 τ)))).congr_deriv
        (by dsimp [w, a, b]; ring)
    refine ⟨u 0 - a, a, b, fun τ ↦ ?_⟩
    have := is_const_of_deriv_eq_zero (fun s ↦ (hdg s).differentiableAt)
      (fun s ↦ (hdg s).deriv) τ 0
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at this; linarith
  · rintro ⟨c₀, a, b, hu_eq⟩ τ; rw [funext hu_eq, linearizedOpL_of_derivs
      (u' := fun t ↦ -2 * a * Real.sin (2 * t) + 2 * b * Real.cos (2 * t))
      (u'' := fun t ↦ -4 * a * Real.cos (2 * t) - 4 * b * Real.sin (2 * t))
      (u''' := fun t ↦ 8 * a * Real.sin (2 * t) - 8 * b * Real.cos (2 * t))
      (fun t ↦ (hasDerivAt_add_fn (hasDerivAt_add_fn (hasDerivAt_const t c₀)
        (hasDerivAt_const_mul_fn a (hasDerivAt_cos_mul 2 t)))
        (hasDerivAt_const_mul_fn b (hasDerivAt_sin_mul 2 t))).congr_deriv (by ring))
      (fun t ↦ (hasDerivAt_add_fn (hasDerivAt_const_mul_fn (-2 * a) (hasDerivAt_sin_mul 2 t))
        (hasDerivAt_const_mul_fn (2 * b) (hasDerivAt_cos_mul 2 t))).congr_deriv (by ring))
      (fun t ↦ (hasDerivAt_sub_fn (hasDerivAt_const_mul_fn (-4 * a) (hasDerivAt_cos_mul 2 t))
        (hasDerivAt_const_mul_fn (4 * b) (hasDerivAt_sin_mul 2 t))).congr_deriv (by ring))]; ring

private lemma continuous_linearizedOpL {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    Continuous (linearizedOpL u) := by
  have hc1 : ContDiff ℝ 2 (deriv u) := hu.iterate_deriv' 2 1; simp only [linearizedOpL_def]
  exact ((hc1.iterate_deriv' 1 1).continuous_deriv (by simp)).add
    (continuous_const.mul hc1.continuous)

private lemma linearizedOpL_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (τ : ℝ) : linearizedOpL (f - g) τ = linearizedOpL f τ - linearizedOpL g τ := by
  have hd1 : deriv (f - g) = deriv f - deriv g := funext fun s ↦
    deriv_sub (hf.differentiable (by simp) s) (hg.differentiable (by simp) s)
  have hd2 : deriv (deriv (f - g)) = deriv (deriv f) - deriv (deriv g) := funext fun s ↦ by
    rw [hd1]; exact deriv_sub ((hf.iterate_deriv' 2 1).differentiable (by simp) s)
      ((hg.iterate_deriv' 2 1).differentiable (by simp) s)
  have hd3 : deriv (deriv (deriv (f - g))) τ =
      deriv (deriv (deriv f)) τ - deriv (deriv (deriv g)) τ := by
    rw [hd2]; exact deriv_sub ((hf.iterate_deriv' 1 2).differentiable (by simp) τ)
      ((hg.iterate_deriv' 1 2).differentiable (by simp) τ)
  rw [linearizedOpL_apply, linearizedOpL_apply, linearizedOpL_apply, hd3, hd1]; simp; ring

/-- Fredholm orthogonality of `L(u)` against `1`, `cos(2τ)`, and `sin(2τ)` for every
`2π`-periodic `C³` function `u`. -/
theorem twoPi_integral_linearizedOpL_mul_kernel_eq_zero {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hper : Function.Periodic u (2 * Real.pi)) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), linearizedOpL u τ = 0) ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), linearizedOpL u τ * Real.cos (2 * τ) = 0) ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), linearizedOpL u τ * Real.sin (2 * τ) = 0) := by
  have hc1 : ContDiff ℝ 2 (deriv u) := hu.iterate_deriv' 2 1
  have hc2 : ContDiff ℝ 1 (deriv (deriv u)) := hc1.iterate_deriv' 1 1
  have hd0 := hu.differentiable (by simp); have hd1 := hc1.differentiable (by simp)
  have hd2 := hc2.differentiable (by simp); have hcL := continuous_linearizedOpL hu
  have hp0 : u (2 * Real.pi) = u 0 := by simpa using hper 0
  have hp1 : deriv u (2 * Real.pi) = deriv u 0 := by simpa using deriv_periodic hd0 hper 0
  have hp2 : deriv (deriv u) (2 * Real.pi) = deriv (deriv u) 0 := by
    simpa using deriv_periodic hd1 (deriv_periodic hd0 hper) 0
  have h2c : Real.cos (2 * (2 * Real.pi)) = Real.cos (2 * 0) := by
    simpa using Real.cos_add_int_mul_two_pi 0 2
  have h2s : Real.sin (2 * (2 * Real.pi)) = Real.sin (2 * 0) := by
    simpa using Real.sin_add_int_mul_two_pi 0 2
  have ftc {F G : ℝ → ℝ} (hG : Continuous G) (hF : ∀ τ, HasDerivAt F (G τ) τ)
      (hp : F (2 * Real.pi) = F 0) : ∫ τ in (0 : ℝ)..(2 * Real.pi), G τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) (twoPi_ic hG), hp,
      sub_self]
  refine ⟨ftc hcL (fun τ ↦ by
      rw [linearizedOpL_apply]
      exact hasDerivAt_add_fn (hd2 τ).hasDerivAt (hasDerivAt_const_mul_fn 4 (hd0 τ).hasDerivAt))
      (by rw [hp2, hp0]),
    ftc (hcL.mul (by fun_prop)) (fun τ ↦ (hasDerivAt_add_fn (hasDerivAt_mul_fn
      (hd2 τ).hasDerivAt (hasDerivAt_cos_mul 2 τ)) (hasDerivAt_mul_fn (hasDerivAt_const_mul_fn 2
        (hd1 τ).hasDerivAt) (hasDerivAt_sin_mul 2 τ))).congr_deriv
      (by rw [linearizedOpL_apply]; ring)) (by rw [hp2, hp1, h2c, h2s]),
    ftc (hcL.mul (by fun_prop)) (fun τ ↦ (hasDerivAt_sub_fn (hasDerivAt_mul_fn
      (hd2 τ).hasDerivAt (hasDerivAt_sin_mul 2 τ)) (hasDerivAt_mul_fn (hasDerivAt_const_mul_fn 2
        (hd1 τ).hasDerivAt) (hasDerivAt_cos_mul 2 τ))).congr_deriv
      (by rw [linearizedOpL_apply]; ring)) (by rw [hp2, hp1, h2c, h2s])⟩

/-- Fredholm solvability conditions for any `2π`-periodic solution of `(4.7)`. -/
theorem periodicSectionYSol_fredholm_orthog {ε : ℝ} {y : ℝ → ℝ}
    (hy : IsPeriodicSectionYSol ε y) (hper : Function.Periodic y (2 * Real.pi)) :
    (ε * ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ = 0) ∧
    (ε * ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ * Real.cos (2 * τ) =
      0) ∧
    (ε * ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ) ^ (-5 / 2 : ℝ) * Real.cos τ * Real.sin (2 * τ) =
      0) := by
  obtain ⟨hc, hsol⟩ := (isPeriodicSectionYSol_iff ε y).mp hy
  obtain ⟨h0, hc2, hs2⟩ := twoPi_integral_linearizedOpL_mul_kernel_eq_zero hc hper
  have mul_int (g : ℝ → ℝ) (hg : ∫ τ in (0 : ℝ)..(2 * Real.pi), linearizedOpL y τ * g τ = 0) :
      ε * ∫ τ in (0 : ℝ)..(2 * Real.pi), y τ ^ (-5 / 2 : ℝ) * Real.cos τ * g τ = 0 := by
    have heq : ∀ τ, ε * (y τ ^ (-5 / 2 : ℝ) * Real.cos τ) = -linearizedOpL y τ := fun τ ↦ by
      rw [linearizedOpL_apply]; linarith [(hsol τ).2]
    rw [← intervalIntegral.integral_const_mul,
      show (fun τ ↦ ε * (y τ ^ (-5 / 2 : ℝ) * Real.cos τ * g τ)) =
        fun τ ↦ -(linearizedOpL y τ * g τ) from funext fun τ ↦ by rw [← mul_assoc, heq τ]; ring,
      intervalIntegral.integral_neg, hg, neg_zero]
  exact ⟨by simpa using mul_int 1 (by simpa using h0), mul_int _ hc2, mul_int _ hs2⟩

/-- Uniform norm of `f : ℝ → ℝ` on `[0, 2π]`. -/
noncomputable def supNormOn2Pi (f : ℝ → ℝ) : ℝ :=
  sSup ((fun τ ↦ |f τ|) '' Set.Icc 0 (2 * Real.pi))

/-- Defining equality for `supNormOn2Pi`. -/
theorem supNormOn2Pi_def :
    supNormOn2Pi = fun f : ℝ → ℝ ↦ sSup ((fun τ ↦ |f τ|) '' Set.Icc 0 (2 * Real.pi)) := by rfl

@[simp]
theorem supNormOn2Pi_apply (f : ℝ → ℝ) :
    supNormOn2Pi f = sSup ((fun τ ↦ |f τ|) '' Set.Icc 0 (2 * Real.pi)) := by rfl

private lemma abs_le_supNormOn2Pi_of_mem {f : ℝ → ℝ} (hf : Continuous f) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 (2 * Real.pi)) : |f τ| ≤ supNormOn2Pi f := by
  rw [supNormOn2Pi_apply]
  exact le_csSup ((isCompact_Icc.image (continuous_abs.comp hf)).bddAbove) ⟨τ, hτ, rfl⟩

private lemma supNormOn2Pi_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |f τ| ≤ M) : supNormOn2Pi f ≤ M := by
  rw [supNormOn2Pi_apply]
  exact csSup_le ⟨|f 0|, 0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hf τ hτ)

private lemma memLp_continuous_twoPi {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx))

private lemma fourierCoeffOn_deriv_twoPi {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun τ ↦ ((deriv f τ : ℝ) : ℂ)) n =
      Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos (fun τ ↦ (f τ : ℂ)) n := by
  have hc1 := Complex.continuous_ofReal.comp (hf.continuous_deriv (by simp))
  have hd : ∀ τ, HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) ((deriv f τ : ℝ) : ℂ) τ := fun τ ↦ by
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ ((hf.differentiable (by simp) τ).hasDerivAt)
  have hp : f (2 * Real.pi) = f 0 := by simpa using hper 0
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [fourierCoeffOn_eq_integral, neg_zero, fourier_zero, one_smul, Int.cast_zero,
      mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (hc1.intervalIntegrable _ _)]; simp [hp]
  · have h := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn (fun τ _ ↦ hd τ)
      (hc1.intervalIntegrable _ _)
    rw [sub_zero, hp, sub_self, mul_zero, zero_sub] at h
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [h]; push_cast; field_simp [hpi, hn', Complex.I_ne_zero]; ring

/-- Parseval coercivity in `H^1([0, 2π])`: for any `2π`-periodic `C³` function `w` orthogonal
to `ker L = span {1, cos(2τ), sin(2τ)}`, `∫_0^{2π} (w')² ≤ (1/9) ∫_0^{2π} (L w)²`. -/
theorem twoPi_integral_deriv_sq_le_linearizedOpL {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (hper : Function.Periodic w (2 * Real.pi))
    (h0 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 0 = 0)
    (h2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 2 = 0)
    (hm2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) (-2) = 0) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), (deriv w τ) ^ 2 ≤
      (1 / 9 : ℝ) * ∫ τ in (0 : ℝ)..(2 * Real.pi), (linearizedOpL w τ) ^ 2 := by
  have hc1 : ContDiff ℝ 2 (deriv w) := hw.iterate_deriv' 2 1
  have hc2 : ContDiff ℝ 1 (deriv (deriv w)) := hc1.iterate_deriv' 1 1
  have hper1 := deriv_periodic (hw.differentiable (by simp)) hper
  have hper2 := deriv_periodic (hc1.differentiable (by simp)) hper1
  let wc : ℝ → ℂ := fun τ ↦ (w τ : ℂ); let wc' : ℝ → ℂ := Complex.ofReal ∘ deriv w
  let Lc : ℝ → ℂ := Complex.ofReal ∘ linearizedOpL w
  have hL2_1 := memLp_continuous_twoPi (Complex.continuous_ofReal.comp hc1.continuous)
  have hL2_L := memLp_continuous_twoPi
    (Complex.continuous_ofReal.comp (continuous_linearizedOpL hw))
  have hcoeff1 : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos wc' n =
      Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos wc n :=
    fourierCoeffOn_deriv_twoPi (hw.of_le (by norm_num)) hper
  have hcoeffL (n : ℤ) : fourierCoeffOn Real.two_pi_pos Lc n =
      Complex.I * (n : ℂ) * (4 - (n : ℂ) ^ 2) * fourierCoeffOn Real.two_pi_pos wc n := by
    have hLfun : Lc = fun t ↦ ((deriv (deriv (deriv w)) t : ℝ) : ℂ) + (4 : ℂ) * wc' t :=
      funext fun τ ↦ by simp [Lc, wc', linearizedOpL_apply]
    have hc3 : Continuous fun t ↦ ((deriv (deriv (deriv w)) t : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hc2.continuous_deriv (by simp))
    have hc4 : Continuous fun τ ↦ (4 : ℂ) * wc' τ := by dsimp [wc']; fun_prop
    have hadd := TauCeti.fourierCoeffOn_add Real.two_pi_pos
      (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _) n
    rw [← hLfun, fourierCoeffOn.const_mul] at hadd
    rw [hadd, fourierCoeffOn_deriv_twoPi hc2 hper2 n,
      fourierCoeffOn_deriv_twoPi (hc1.of_le (by norm_num)) hper1 n,
      show (fun τ ↦ ((deriv w τ : ℝ) : ℂ)) = wc' from rfl, hcoeff1 n]
    set c := fourierCoeffOn Real.two_pi_pos wc n
    rw [show Complex.I * ↑n * (Complex.I * ↑n * (Complex.I * ↑n * c)) + 4 * (Complex.I * ↑n * c) =
      (Complex.I * Complex.I) * Complex.I * ↑n ^ 3 * c + 4 * Complex.I * ↑n * c by ring,
      Complex.I_mul_I]; ring
  have hpt (n : ℤ) : ‖fourierCoeffOn Real.two_pi_pos wc' n‖ ^ 2 ≤
      (1 / 9 : ℝ) * ‖fourierCoeffOn Real.two_pi_pos Lc n‖ ^ 2 := by
    rw [hcoeff1 n, hcoeffL n]; simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      show ‖(4 : ℂ) - (n : ℂ) ^ 2‖ = |(4 : ℝ) - (n : ℝ) ^ 2| by
        rw [show (4 : ℂ) - (n : ℂ) ^ 2 = (((4 : ℝ) - (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]]
    by_cases hk : n = 0 ∨ n = 2 ∨ n = -2
    · rcases hk with rfl | rfl | rfl <;> simp [wc, h0, h2, hm2]
    · have hge3 : (3 : ℝ) ≤ |(4 : ℝ) - (n : ℝ) ^ 2| := by exact_mod_cast (by
        rcases (by omega : n = 1 ∨ n = -1 ∨ 3 ≤ n ∨ n ≤ -3) with rfl | rfl | h | h <;>
          [norm_num; norm_num; (rw [abs_of_nonpos (by nlinarith)]; nlinarith);
            (rw [abs_of_nonpos (by nlinarith)]; nlinarith)] : (3 : ℤ) ≤ |4 - n ^ 2|)
      have h9 : (9 : ℝ) ≤ |(4 : ℝ) - (n : ℝ) ^ 2| ^ 2 := by
        nlinarith [abs_nonneg ((4 : ℝ) - (n : ℝ) ^ 2)]
      nlinarith [sq_nonneg |(n : ℝ)|, sq_nonneg ‖fourierCoeffOn Real.two_pi_pos wc n‖]
  have htsum := (hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2_1).summable.tsum_le_tsum hpt
    ((hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2_L).summable.mul_left (1 / 9 : ℝ))
  rw [tsum_mul_left, tsum_sq_fourierCoeffOn Real.two_pi_pos hL2_1,
    tsum_sq_fourierCoeffOn Real.two_pi_pos hL2_L] at htsum
  simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero,
    smul_eq_mul] at htsum
  have hinv : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos; nlinarith

/-- Quantitative `L^∞` coercivity bound on `(ker L)⊥`:
`∀ τ, |w τ| ≤ (2π / 3) * supNormOn2Pi (linearizedOpL w)`. -/
theorem abs_le_supNormOn2Pi_linearizedOpL {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (hper : Function.Periodic w (2 * Real.pi))
    (h0 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 0 = 0)
    (h2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 2 = 0)
    (hm2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) (-2) = 0) :
    ∀ τ : ℝ, |w τ| ≤ (2 * Real.pi / 3) * supNormOn2Pi (linearizedOpL w) := by
  have hc0 := hw.continuous; have hc1 := (hw.iterate_deriv' 2 1).continuous
  have hcL := continuous_linearizedOpL hw
  have hint_w0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), w τ = 0 := by
    rw [fourierCoeffOn_eq_integral] at h0
    simp only [sub_zero, neg_zero, fourier_zero, one_smul, one_div, Complex.real_smul,
      intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hzero : ∃ τ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), w τ₀ = 0 := by
    by_contra hnone; push Not at hnone
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have hsign {g : ℝ → ℝ} (hg : Continuous g) (hne : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), g τ ≠ 0)
        (hg0 : 0 < g 0) (hi : ∫ τ in (0 : ℝ)..(2 * Real.pi), g τ = 0) : False := by
      have hp : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < g τ := fun τ hτ ↦ by
        by_contra hle; push Not at hle
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hτ.1 hg.continuousOn ⟨hle, hg0.le⟩
        exact hne ξ (Set.Icc_subset_Icc le_rfl hτ.2 hξ) hξ0
      linarith [intervalIntegral.integral_pos Real.two_pi_pos hg.continuousOn
        (fun τ hτ ↦ (hp τ (Set.Ioc_subset_Icc_self hτ)).le) ⟨0, h0m, hp 0 h0m⟩]
    rcases lt_or_gt_of_ne (hnone 0 h0m) with hlt | hgt
    · exact hsign hc0.neg (fun τ hτ ↦ neg_ne_zero.mpr (hnone τ hτ)) (neg_pos.mpr hlt)
        (by rw [show (fun τ ↦ (-w) τ) = fun τ ↦ -w τ from rfl,
          intervalIntegral.integral_neg, hint_w0, neg_zero])
    · exact hsign hc0 hnone hgt hint_w0
  obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := hzero
  have hL2 : ∫ τ in (0 : ℝ)..(2 * Real.pi), (linearizedOpL w τ) ^ 2 ≤
      (2 * Real.pi) * (supNormOn2Pi (linearizedOpL w)) ^ 2 :=
    twoPi_integral_le (by fun_prop) fun τ hτ ↦ by
      rw [← sq_abs (linearizedOpL w τ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNormOn2Pi_of_mem hcL hτ) 2
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_continuous_twoPi hc1.abs) (memLp_continuous_twoPi (continuous_const (y := (1 : ℝ))))
  simp only [mul_one, one_pow, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, sq_abs] at hcs
  have hcs_bd : (∫ τ in (0 : ℝ)..(2 * Real.pi), |deriv w τ|) ^ 2 ≤
      ((2 * Real.pi / 3) * supNormOn2Pi (linearizedOpL w)) ^ 2 :=
    calc _ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), (deriv w τ) ^ 2) * (2 * Real.pi) := hcs
      _ ≤ ((1 / 9 : ℝ) * (2 * Real.pi * supNormOn2Pi (linearizedOpL w) ^ 2)) *
            (2 * Real.pi) := mul_le_mul_of_nonneg_right
          ((twoPi_integral_deriv_sq_le_linearizedOpL hw hper h0 h2 hm2).trans
            (mul_le_mul_of_nonneg_left hL2 (by norm_num))) Real.two_pi_pos.le
      _ = _ := by ring
  have hsup_nn : 0 ≤ supNormOn2Pi (linearizedOpL w) :=
    (abs_nonneg _).trans (abs_le_supNormOn2Pi_of_mem hcL ⟨le_rfl, Real.two_pi_pos.le⟩)
  have hint_abs : ∫ τ in (0 : ℝ)..(2 * Real.pi), |deriv w τ| ≤
      (2 * Real.pi / 3) * supNormOn2Pi (linearizedOpL w) := by
    nlinarith [abs_le_of_sq_le_sq' hcs_bd (mul_nonneg (by positivity) hsup_nn)]
  have mono_ab {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
      |∫ s in a..b, deriv w s| ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), |deriv w s| :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_interval ha hab hb
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (twoPi_ic hc1.abs))
  intro τ; obtain ⟨τ', hτ'mem, hper_eq⟩ := hper.exists_mem_Ico Real.two_pi_pos τ 0
  have hτ'Icc : τ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    simpa [zero_add] using Set.Ico_subset_Icc_self hτ'mem
  rw [hper_eq, show w τ' = w τ' - w τ₀ by rw [hτ₀_eq, sub_zero],
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((hw.differentiable (by simp)) s).hasDerivAt) (hc1.intervalIntegrable _ _)]
  rcases le_total τ₀ τ' with hle | hle
  · exact (mono_ab hτ₀.1 hle hτ'Icc.2).trans hint_abs
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact (mono_ab hτ'Icc.1 hle hτ₀.2).trans hint_abs

private lemma abs_le_of_orthog_L_bound {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w)
    (hper : Function.Periodic w (2 * Real.pi))
    (h0 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 0 = 0)
    (h2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) 2 = 0)
    (hm2 : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (w τ : ℂ)) (-2) = 0)
    (B : ℝ) (hB : ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |linearizedOpL w τ| ≤ B) :
    ∀ τ : ℝ, |w τ| ≤ (2 * Real.pi / 3) * B := fun τ ↦
  (abs_le_supNormOn2Pi_linearizedOpL hw hper h0 h2 hm2 τ).trans
    (mul_le_mul_of_nonneg_left (supNormOn2Pi_le hB) (by positivity))

private lemma rpow_lip_lower {p m a b : ℝ} (hp : p < 0) (hm : 0 < m)
    (ha : m / 2 ≤ a) (hb : m / 2 ≤ b) :
    |a ^ p - b ^ p| ≤ (-p) * (m / 2) ^ (p - 1) * |a - b| := by
  have hm2 : 0 < m / 2 := half_pos hm
  have hbd : ∀ t ∈ Set.Ici (m / 2), ‖p * t ^ (p - 1)‖ ≤ (-p) * (m / 2) ^ (p - 1) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hm2 ht) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm2 ht (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (m / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le hm2 ht).ne')).hasDerivWithinAt) hbd hb ha

private lemma rpow_neg52_taylor2 {x h m : ℝ} (hm : 0 < m) (hx : m / 2 ≤ x) (hxh : m / 2 ≤ x + h) :
    |(x + h) ^ (-5 / 2 : ℝ) - x ^ (-5 / 2 : ℝ) - (-5 / 2 : ℝ) * x ^ (-7 / 2 : ℝ) * h| ≤
      (35 / 4 : ℝ) * (m / 2) ^ (-9 / 2 : ℝ) * h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-5 / 2 : ℝ) - (-5 / 2 : ℝ) * x ^ (-7 / 2 : ℝ) * t
  have hsub : Set.uIcc x (x + h) ⊆ Set.Ici (m / 2) := fun t ht ↦ (le_min hx hxh).trans ht.1
  have hd : ∀ t ∈ Set.uIcc x (x + h), HasDerivWithinAt g
      ((-5 / 2 : ℝ) * t ^ (-7 / 2 : ℝ) - (-5 / 2 : ℝ) * x ^ (-7 / 2 : ℝ))
      (Set.uIcc x (x + h)) t := fun t ht ↦ by
    convert ((Real.hasDerivAt_rpow_const (p := (-5 / 2 : ℝ))
      (Or.inl (lt_of_lt_of_le (half_pos hm) (hsub ht)).ne')).sub
      ((hasDerivAt_id t).const_mul ((-5 / 2 : ℝ) * x ^ (-7 / 2 : ℝ)))).hasDerivWithinAt using 1
    · ext s; simp [g]
    · rw [show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num]; ring
  have hbd : ∀ t ∈ Set.uIcc x (x + h),
      ‖(-5 / 2 : ℝ) * t ^ (-7 / 2 : ℝ) - (-5 / 2 : ℝ) * x ^ (-7 / 2 : ℝ)‖ ≤
        (35 / 4 : ℝ) * (m / 2) ^ (-9 / 2 : ℝ) * |h| := fun t ht ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, show |(-5 / 2 : ℝ)| = 5 / 2 by norm_num]
    have hlip := rpow_lip_lower (p := -7 / 2) (by norm_num) hm (hsub ht) hx
    rw [show -(-7 / 2 : ℝ) = 7 / 2 by norm_num, show (-7 / 2 - 1 : ℝ) = -9 / 2 by norm_num] at hlip
    have htx : |t - x| ≤ |h| := by
      rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self h, neg_abs_le h]
    exact (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left htx (by positivity)))
      (by norm_num)).trans_eq (by ring)
  have hmv := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.norm_eq_abs, g, add_sub_cancel_left] at hmv
  exact (hmv.trans_eq' (by congr 1; ring)).trans_eq (by rw [← sq_abs h]; ring)

private lemma fourierCoeffOn_twoPi_eq_zero_of_orthog {f : ℝ → ℝ} (hcf : Continuous f)
    (hf0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ = 0)
    (hfc : ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * Real.cos (2 * τ) = 0)
    (hfs : ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * Real.sin (2 * τ) = 0) :
    fourierCoeffOn Real.two_pi_pos (fun τ ↦ (f τ : ℂ)) 0 = 0 ∧
    fourierCoeffOn Real.two_pi_pos (fun τ ↦ (f τ : ℂ)) 2 = 0 ∧
    fourierCoeffOn Real.two_pi_pos (fun τ ↦ (f τ : ℂ)) (-2) = 0 := by
  have hint (k : ℤ) : fourierCoeffOn Real.two_pi_pos (fun τ ↦ (f τ : ℂ)) k =
      (1 / (2 * Real.pi : ℂ)) * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((k : ℝ) * τ) : ℝ) * Complex.I) * (f τ : ℂ) := by
    rw [fourierCoeffOn_eq_integral]; simp only [sub_zero, one_div, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [fourier_coe_apply]; have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    congr 2; push_cast; field_simp [hpi]; ring
  have hpm (k : ℤ) (hk : k = 2 ∨ k = -2) : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((k : ℝ) * τ) : ℝ) * Complex.I) * (f τ : ℂ) = 0 := by
    rw [show (fun τ ↦ Complex.exp (-(((k : ℝ) * τ) : ℝ) * Complex.I) * (f τ : ℂ)) = fun τ ↦
          ((f τ * Real.cos ((k : ℝ) * τ) : ℝ) : ℂ) -
            Complex.I * ((f τ * Real.sin ((k : ℝ) * τ) : ℝ) : ℂ) from funext fun τ ↦ by
          rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]; push_cast; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    rcases hk with rfl | rfl
    · simp [hfc, hfs]
    · simp_rw [show ((-2 : ℤ) : ℝ) * _ = -(2 * _) by push_cast; ring, Real.cos_neg,
        Real.sin_neg, mul_neg, intervalIntegral.integral_neg, hfc, hfs]; simp
  exact ⟨by rw [hint 0]; simp [intervalIntegral.integral_ofReal, hf0],
    by rw [hint 2, hpm 2 (Or.inl rfl), mul_zero],
    by rw [hint (-2), hpm (-2) (Or.inr rfl), mul_zero]⟩

private lemma twoPi_abs_integral_mul_trig_le {f trig : ℝ → ℝ} (hf : Continuous f)
    (htrig : Continuous trig) (h1 : ∀ τ, |trig τ| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfbd : ∀ τ, |f τ| ≤ δ) :
    |(1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * trig τ| ≤ 2 * δ := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  refine (mul_le_mul_of_nonneg_left (twoPi_abs_integral_le (M := δ)
    (show Continuous fun τ ↦ f τ * trig τ from hf.mul htrig) fun τ _ ↦ by
      rw [abs_mul]; exact (mul_le_mul (hfbd τ) (h1 τ) (abs_nonneg _) hδ).trans_eq
        (mul_one _)) (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])

private lemma twoPi_trig_proj_orthog {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfbd : ∀ τ, |f τ| ≤ δ) :
    let a : ℝ := (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * Real.cos (2 * τ)
    let b : ℝ := (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ * Real.sin (2 * τ)
    let v : ℝ → ℝ := fun τ ↦ a * Real.cos (2 * τ) + b * Real.sin (2 * τ)
    let w : ℝ → ℝ := fun τ ↦ f τ - v τ
    (∫ τ in (0 : ℝ)..(2 * Real.pi), w τ = 0) ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), w τ * Real.cos (2 * τ) = 0) ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), w τ * Real.sin (2 * τ) = 0) ∧
    (∀ τ, |v τ| ≤ 4 * δ) := by
  intro a b v w
  have hv0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), v τ = 0 := by
    rw [show v = fun τ ↦ a * Real.cos ((2 : ℤ) * τ) + b * Real.sin ((2 : ℤ) * τ) from
        funext fun τ ↦ by norm_num [v],
      intervalIntegral.integral_add (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      twoPi_integral_cos_mul 2 (by norm_num), twoPi_integral_sin_mul 2]; ring
  have hw0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), w τ = 0 := by
    rw [show w = fun τ ↦ f τ - v τ from rfl,
      intervalIntegral.integral_sub (twoPi_ic hf) (twoPi_ic (by dsimp [v]; fun_prop)),
      hf0, hv0, sub_zero]
  have hwc : ∫ τ in (0 : ℝ)..(2 * Real.pi), w τ * Real.cos (2 * τ) = 0 := by
    rw [show (fun τ ↦ w τ * Real.cos (2 * τ)) = fun τ ↦ f τ * Real.cos (2 * τ) -
          (a * (Real.cos (2 * τ) * Real.cos (2 * τ)) + b * (Real.sin (2 * τ) * Real.cos (2 * τ)))
        from funext fun τ ↦ by dsimp [w, v]; ring,
      intervalIntegral.integral_sub (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
      intervalIntegral.integral_add (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      twoPi_integral_cos_two_sq, twoPi_integral_sin_two_cos_two]
    dsimp [a]; field_simp [Real.pi_ne_zero]; ring
  have hws : ∫ τ in (0 : ℝ)..(2 * Real.pi), w τ * Real.sin (2 * τ) = 0 := by
    rw [show (fun τ ↦ w τ * Real.sin (2 * τ)) = fun τ ↦ f τ * Real.sin (2 * τ) -
          (a * (Real.sin (2 * τ) * Real.cos (2 * τ)) + b * (Real.sin (2 * τ) * Real.sin (2 * τ)))
        from funext fun τ ↦ by dsimp [w, v]; ring,
      intervalIntegral.integral_sub (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
      intervalIntegral.integral_add (twoPi_ic (by fun_prop)) (twoPi_ic (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      twoPi_integral_sin_two_cos_two, twoPi_integral_sin_two_sq]
    dsimp [b]; field_simp [Real.pi_ne_zero]; ring
  have ha := twoPi_abs_integral_mul_trig_le hf (by fun_prop)
    (fun τ ↦ Real.abs_cos_le_one (2 * τ)) hδ hfbd
  have hb := twoPi_abs_integral_mul_trig_le hf (by fun_prop)
    (fun τ ↦ Real.abs_sin_le_one (2 * τ)) hδ hfbd
  refine ⟨hw0, hwc, hws, fun τ ↦ (abs_add_le _ _).trans ?_⟩; rw [abs_mul a, abs_mul b]
  linarith [mul_le_mul ha (Real.abs_cos_le_one (2 * τ)) (abs_nonneg _) (by positivity),
    mul_le_mul hb (Real.abs_sin_le_one (2 * τ)) (abs_nonneg _) (by positivity)]

private lemma rpow_neg52_rem_bound {m δ ε Cw0 Cwu v w u₁ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (hmv : m / 2 ≤ m + v) (hmvw : m / 2 ≤ m + v + w) (hv : |v| ≤ 4 * δ)
    (hw : |w| ≤ Cw0 * |ε|) (hwu : |w - u₁| ≤ Cwu * |ε| * δ) :
    let L₂ : ℝ := (35 / 4 : ℝ) * (m / 2) ^ (-9 / 2 : ℝ)
    let A₁ : ℝ := L₂ * Cw0 ^ 2
    let A₂ : ℝ := 4 * L₂ * Cw0 + (5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * Cwu
    |((m + v + w) ^ (-5 / 2 : ℝ) - (m + v) ^ (-5 / 2 : ℝ)) -
      (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * u₁| ≤ (A₁ * |ε| + A₂ * δ) * |ε| := by
  intro L₂ A₁ A₂
  have hp1 : |(m + v + w) ^ (-5 / 2 : ℝ) - (m + v) ^ (-5 / 2 : ℝ) -
      (-5 / 2 : ℝ) * (m + v) ^ (-7 / 2 : ℝ) * w| ≤ A₁ * |ε| ^ 2 := by
    have hsq : w ^ 2 ≤ (Cw0 * |ε|) ^ 2 := by
      rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    exact (rpow_neg52_taylor2 hm hmv hmvw).trans
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [A₁]; ring))
  have hp2 : |((-5 / 2 : ℝ) * (m + v) ^ (-7 / 2 : ℝ) - (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ)) * w| ≤
      4 * L₂ * Cw0 * δ * |ε| := by
    rw [abs_mul, ← mul_sub, abs_mul, show |(-5 / 2 : ℝ)| = 5 / 2 by norm_num]
    have h72 : (5 / 2 : ℝ) * |(m + v) ^ (-7 / 2 : ℝ) - m ^ (-7 / 2 : ℝ)| ≤ L₂ * (4 * δ) := by
      have hlip := rpow_lip_lower (p := -7 / 2) (by norm_num) hm hmv (b := m) (by linarith)
      rw [show -(-7 / 2 : ℝ) = 7 / 2 by norm_num,
        show (-7 / 2 - 1 : ℝ) = -9 / 2 by norm_num, add_sub_cancel_left] at hlip
      exact (mul_le_mul_of_nonneg_left
        (hlip.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
        (by norm_num)).trans_eq (by dsimp [L₂]; ring)
    exact (mul_le_mul h72 hw (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hp3 : |(-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * (w - u₁)| ≤
      (5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * Cwu * δ * |ε| := by
    rw [abs_mul, abs_mul, show |(-5 / 2 : ℝ)| = 5 / 2 by norm_num,
      abs_of_pos (Real.rpow_pos_of_pos hm _)]
    exact (mul_le_mul_of_nonneg_left hwu (by positivity)).trans_eq (by ring)
  rw [show ((m + v + w) ^ (-5 / 2 : ℝ) - (m + v) ^ (-5 / 2 : ℝ)) -
        (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * u₁ =
      ((m + v + w) ^ (-5 / 2 : ℝ) - (m + v) ^ (-5 / 2 : ℝ) -
        (-5 / 2 : ℝ) * (m + v) ^ (-7 / 2 : ℝ) * w) +
      ((-5 / 2 : ℝ) * (m + v) ^ (-7 / 2 : ℝ) - (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ)) * w +
      (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * (w - u₁) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2))
    hp3).trans_eq (by dsimp [A₁, A₂]; ring))

private lemma firstOrderU1_prop (m ε : ℝ) :
    let u₁ : ℝ → ℝ := fun τ ↦ -(ε / 3) * m ^ (-5 / 2 : ℝ) * Real.sin τ
    ContDiff ℝ 3 u₁ ∧ Function.Periodic u₁ (2 * Real.pi) ∧
    (fourierCoeffOn Real.two_pi_pos (fun τ ↦ (u₁ τ : ℂ)) 0 = 0 ∧
      fourierCoeffOn Real.two_pi_pos (fun τ ↦ (u₁ τ : ℂ)) 2 = 0 ∧
      fourierCoeffOn Real.two_pi_pos (fun τ ↦ (u₁ τ : ℂ)) (-2) = 0) ∧
    (∀ τ, linearizedOpL u₁ τ = -ε * m ^ (-5 / 2 : ℝ) * Real.cos τ) := by
  intro u₁; have hc : ContDiff ℝ 3 u₁ := contDiff_const.mul Real.contDiff_sin
  refine ⟨hc, fun τ ↦ by dsimp [u₁]; rw [Real.sin_add_two_pi], ?_, fun τ ↦ ?_⟩
  · refine fourierCoeffOn_twoPi_eq_zero_of_orthog hc.continuous
      (by rw [show u₁ = fun τ ↦ (-(ε / 3) * m ^ (-5 / 2 : ℝ)) * Real.sin ((1 : ℤ) * τ) by
            ext τ; simp [u₁],
          intervalIntegral.integral_const_mul, twoPi_integral_sin_mul 1, mul_zero])
      (twoPi_integral_antiperiodic (hc.continuous.mul (by fun_prop)) fun τ ↦ by
        dsimp [u₁]; rw [Real.sin_add_pi, show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring,
          Real.cos_add_two_pi]; ring)
      (twoPi_integral_antiperiodic (hc.continuous.mul (by fun_prop)) fun τ ↦ by
        dsimp [u₁]; rw [Real.sin_add_pi, show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring,
          Real.sin_add_two_pi]; ring)
  · have hL := linearizedOpL_const_add_mul_sin 0 (-(ε / 3) * m ^ (-5 / 2 : ℝ)) τ
    simpa only [u₁, zero_add] using hL.trans (by ring)

/-- **Proposition 4.1 (`prop:no-periodic-alpha2`)**: for every `m > 0`, there exist `δ > 0` and
`ε₀ > 0` such that no `2π`-periodic solution `y` of `(4.7)` with mean `m` lies within uniform
distance `δ` of the constant state `m` when `0 < |ε| < ε₀`. -/
theorem no_small_periodic_isPeriodicSectionYSol {m : ℝ} (hm : 0 < m) :
    ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
      ∀ y : ℝ → ℝ, Function.Periodic y (2 * Real.pi) → twoPiMean y = m →
        (∀ τ : ℝ, |y τ - m| < δ) → ¬ IsPeriodicSectionYSol ε y := by
  let L₁ := (5 / 2 : ℝ) * (m / 2) ^ (-7 / 2 : ℝ); let L₂ := (35 / 4 : ℝ) * (m / 2) ^ (-9 / 2 : ℝ)
  let Cw0 := (2 * Real.pi / 3) * (m / 2) ^ (-5 / 2 : ℝ); let Cwu := (2 * Real.pi / 3) * L₁
  let A₁ := L₂ * Cw0 ^ 2; let A₂ := 4 * L₂ * Cw0 + (5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * Cwu
  let target := (5 / 24 : ℝ) * m ^ (-6 : ℝ)
  let δ := min (m / 8) (target / (2 * (A₂ + 1))); let ε₀ := target / (2 * (A₁ + 1))
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, ε₀, by positivity, fun ε hε hε0 y hper hmean hclose hy ↦ ?_⟩
  have hδm : δ ≤ m / 8 := min_le_left _ _
  have hδA : δ ≤ target / (2 * (A₂ + 1)) := min_le_right _ _
  obtain ⟨hc_y, hy_eq⟩ := (isPeriodicSectionYSol_iff ε y).mp hy
  have hc_ym : Continuous fun τ ↦ y τ - m := hc_y.continuous.sub continuous_const
  let a := (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ - m) * Real.cos (2 * τ)
  let b := (1 / Real.pi) * ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ - m) * Real.sin (2 * τ)
  let v : ℝ → ℝ := fun τ ↦ a * Real.cos (2 * τ) + b * Real.sin (2 * τ)
  let w : ℝ → ℝ := fun τ ↦ y τ - m - v τ
  have hper_v : Function.Periodic v Real.pi := fun τ ↦ by
    dsimp [v]; rw [show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hper_w : Function.Periodic w (2 * Real.pi) := fun τ ↦ by
    dsimp [w]; rw [hper τ, show τ + 2 * Real.pi = (τ + Real.pi) + Real.pi by ring, hper_v, hper_v]
  have hc_v : ContDiff ℝ 3 v := (contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id))).add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hc_w : ContDiff ℝ 3 w := (hc_y.sub contDiff_const).sub hc_v
  have hint_ym : ∫ τ in (0 : ℝ)..(2 * Real.pi), (y τ - m) = 0 := by
    rw [intervalIntegral.integral_sub (twoPi_ic hc_y.continuous) (twoPi_ic continuous_const),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, twoPiMean_apply] at *
    field_simp [Real.two_pi_pos.ne'] at hmean ⊢; linarith
  obtain ⟨hw0', hwc2, hws2, hv_bd⟩ :=
    twoPi_trig_proj_orthog hc_ym hint_ym hδ0.le fun τ ↦ (hclose τ).le
  obtain ⟨hw0, hw2, hwm2⟩ :=
    fourierCoeffOn_twoPi_eq_zero_of_orthog hc_w.continuous hw0' hwc2 hws2
  let u₁ : ℝ → ℝ := fun τ ↦ -(ε / 3) * m ^ (-5 / 2 : ℝ) * Real.sin τ
  obtain ⟨hc_u1, hper_u1, hu1_orth, hL_u1⟩ := firstOrderU1_prop m ε
  have hL_w (τ : ℝ) : linearizedOpL w τ = -ε * y τ ^ (-5 / 2 : ℝ) * Real.cos τ := by
    have hLy : linearizedOpL y τ = -ε * y τ ^ (-5 / 2 : ℝ) * Real.cos τ := by
      rw [linearizedOpL_apply]; linarith [(hy_eq τ).2]
    rw [show w = (fun s ↦ y s - m) - v from rfl,
      linearizedOpL_sub (hc_y.sub contDiff_const) hc_v τ,
      show (fun s ↦ y s - m) = y - fun _ ↦ m from rfl,
      linearizedOpL_sub hc_y (contDiff_const (c := m)) τ,
      (linearizedOpL_eq_zero_iff (contDiff_const (c := m))).mpr ⟨m, 0, 0, fun _ ↦ by ring⟩ τ,
      (linearizedOpL_eq_zero_iff hc_v).mpr ⟨0, a, b, fun _ ↦ by simp [v]⟩ τ,
      sub_zero, sub_zero, hLy]
  have hy_low : ∀ τ, m / 2 ≤ y τ := fun τ ↦ by linarith [(abs_lt.mp (hclose τ)).1]
  have hmv_low : ∀ τ, m / 2 ≤ m + v τ := fun τ ↦ by linarith [(abs_le.mp (hv_bd τ)).1]
  have hw_bd (τ : ℝ) : |w τ| ≤ Cw0 * |ε| := by
    refine (abs_le_of_orthog_L_bound hc_w hper_w hw0 hw2 hwm2
      (|ε| * (m / 2) ^ (-5 / 2 : ℝ)) (fun s _ ↦ ?_) τ).trans_eq (by dsimp [Cw0]; ring)
    rw [hL_w s, abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le (half_pos hm) (hy_low s)) _)]
    have hrp := Real.rpow_le_rpow_of_nonpos (half_pos hm) (hy_low s)
      (by norm_num : (-5 / 2 : ℝ) ≤ 0)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp (abs_nonneg _)) (Real.abs_cos_le_one s)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hwu1_bd (τ : ℝ) : |w τ - u₁ τ| ≤ Cwu * |ε| * δ := by
    have hsk (k : ℤ) (h1 : fourierCoeffOn Real.two_pi_pos (fun s ↦ (w s : ℂ)) k = 0)
        (h2 : fourierCoeffOn Real.two_pi_pos (fun s ↦ (u₁ s : ℂ)) k = 0) :
        fourierCoeffOn Real.two_pi_pos (fun s ↦ ((w - u₁) s : ℂ)) k = 0 := by
      simp only [Pi.sub_apply, Complex.ofReal_sub]
      rw [TauCeti.fourierCoeffOn_sub Real.two_pi_pos (Continuous.intervalIntegrable (by fun_prop)
        _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2, sub_zero]
    refine (abs_le_of_orthog_L_bound (hc_w.sub hc_u1) (hper_w.sub hper_u1)
      (hsk 0 hw0 hu1_orth.1) (hsk 2 hw2 hu1_orth.2.1) (hsk (-2) hwm2 hu1_orth.2.2)
      (|ε| * L₁ * δ) (fun s _ ↦ ?_) τ).trans_eq (by dsimp [Cwu]; ring)
    change |linearizedOpL (w - u₁) s| ≤ |ε| * L₁ * δ
    rw [linearizedOpL_sub hc_w hc_u1 s, hL_w s, hL_u1 s,
      show -ε * y s ^ (-5 / 2 : ℝ) * Real.cos s - -ε * m ^ (-5 / 2 : ℝ) * Real.cos s =
        -ε * (y s ^ (-5 / 2 : ℝ) - m ^ (-5 / 2 : ℝ)) * Real.cos s by ring,
      abs_mul, abs_mul, abs_neg]
    have hlip := rpow_lip_lower (p := -5 / 2) (by norm_num) hm (hy_low s) (b := m) (by linarith)
    rw [show -(-5 / 2 : ℝ) = 5 / 2 by norm_num,
      show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num] at hlip
    have h1 := hlip.trans (mul_le_mul_of_nonneg_left (hclose s).le (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (Real.abs_cos_le_one s)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hfred := (mul_eq_zero.mp (periodicSectionYSol_fredholm_orthog hy hper).2.2).resolve_left hε
  have hc_mv0 : Continuous fun τ ↦ (m + v τ) ^ (-5 / 2 : ℝ) := Continuous.rpow_const
    (continuous_const.add hc_v.continuous) fun τ ↦ Or.inl (lt_of_lt_of_le (half_pos hm)
      (hmv_low τ)).ne'
  have hc_mv : Continuous fun τ ↦ (m + v τ) ^ (-5 / 2 : ℝ) * Real.cos τ * Real.sin (2 * τ) :=
    (hc_mv0.mul Real.continuous_cos).mul (by fun_prop)
  have hanti : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (m + v τ) ^ (-5 / 2 : ℝ) * Real.cos τ * Real.sin (2 * τ) = 0 :=
    twoPi_integral_antiperiodic hc_mv fun τ ↦ by
      rw [hper_v τ, Real.cos_add_pi, show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring,
        Real.sin_add_two_pi]; ring
  have hc_yr : Continuous fun τ ↦ y τ ^ (-5 / 2 : ℝ) :=
    Continuous.rpow_const hc_y.continuous fun τ ↦ Or.inl (hy_eq τ).1.ne'
  have hdiff0 : ∫ τ in (0 : ℝ)..(2 * Real.pi),
      (y τ ^ (-5 / 2 : ℝ) - (m + v τ) ^ (-5 / 2 : ℝ)) * Real.cos τ * Real.sin (2 * τ) = 0 := by
    rw [show (fun τ ↦ (y τ ^ (-5 / 2 : ℝ) - (m + v τ) ^ (-5 / 2 : ℝ)) * Real.cos τ *
          Real.sin (2 * τ)) = fun τ ↦ y τ ^ (-5 / 2 : ℝ) * Real.cos τ * Real.sin (2 * τ) -
          (m + v τ) ^ (-5 / 2 : ℝ) * Real.cos τ * Real.sin (2 * τ) from
        funext fun τ ↦ by simp only [sub_mul],
      intervalIntegral.integral_sub (twoPi_ic (by fun_prop)) (twoPi_ic hc_mv),
      hfred, hanti, sub_zero]
  let main : ℝ → ℝ :=
    fun τ ↦ (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * u₁ τ * Real.cos τ * Real.sin (2 * τ)
  let rem : ℝ → ℝ := fun τ ↦ ((y τ ^ (-5 / 2 : ℝ) - (m + v τ) ^ (-5 / 2 : ℝ)) -
    (-5 / 2 : ℝ) * m ^ (-7 / 2 : ℝ) * u₁ τ) * Real.cos τ * Real.sin (2 * τ)
  have hmain_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), main τ =
      (5 * Real.pi / 12 : ℝ) * ε * m ^ (-6 : ℝ) := by
    have hpow : m ^ (-7 / 2 : ℝ) * m ^ (-5 / 2 : ℝ) = m ^ (-6 : ℝ) := by
      rw [← Real.rpow_add hm]; norm_num
    rw [show main = fun τ ↦ ((5 / 12 : ℝ) * ε * m ^ (-6 : ℝ)) * (Real.sin (2 * τ) *
          Real.sin (2 * τ)) from funext fun τ ↦ by
        dsimp [main, u₁]; rw [← hpow, Real.sin_two_mul]; ring,
      intervalIntegral.integral_const_mul, twoPi_integral_sin_two_sq]; ring
  have hc_rem : Continuous rem := (((hc_yr.sub hc_mv0).sub
    (continuous_const.mul hc_u1.continuous)).mul Real.continuous_cos).mul (by fun_prop)
  have hc_main : Continuous main := by dsimp [main]; fun_prop
  have hsum0 : ∫ τ in (0 : ℝ)..(2 * Real.pi), rem τ =
      -(∫ τ in (0 : ℝ)..(2 * Real.pi), main τ) := by
    have heq := intervalIntegral.integral_add (twoPi_ic hc_main) (twoPi_ic hc_rem)
    rw [show (fun τ ↦ main τ + rem τ) = fun τ ↦ (y τ ^ (-5 / 2 : ℝ) -
      (m + v τ) ^ (-5 / 2 : ℝ)) * Real.cos τ * Real.sin (2 * τ) from
      funext fun τ ↦ by dsimp [main, rem]; ring, hdiff0] at heq; linarith
  have hrem_bd (τ : ℝ) : |rem τ| ≤ (A₁ * |ε| + A₂ * δ) * |ε| := by
    have hy_mvw : y τ = m + v τ + w τ := by dsimp [w]; ring
    have htri := rpow_neg52_rem_bound hm hδ0.le (hmv_low τ) (hy_mvw ▸ hy_low τ)
      (hv_bd τ) (hw_bd τ) (hwu1_bd τ)
    dsimp [rem]; rw [hy_mvw, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul htri (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h1 : (2 * Real.pi * target) * |ε| = |∫ τ in (0 : ℝ)..(2 * Real.pi), main τ| := by
    rw [hmain_int, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 5 * Real.pi / 12),
      abs_of_pos (Real.rpow_pos_of_pos hm _)]; dsimp [target]; ring
  have h2 := twoPi_abs_integral_le hc_rem fun τ _ ↦ hrem_bd τ
  rw [hsum0, abs_neg, ← h1] at h2
  have hle_target : target ≤ A₁ * |ε| + A₂ * δ :=
    le_of_mul_le_mul_right (by linarith) (mul_pos Real.two_pi_pos (abs_pos.mpr hε))
  have hε0' : (A₁ + 1) * ε₀ = target / 2 := by dsimp [ε₀]; field_simp
  have hδ' : (A₂ + 1) * δ ≤ target / 2 :=
    (mul_le_mul_of_nonneg_left hδA (by linarith)).trans_eq (by field_simp)
  linarith [mul_le_mul_of_nonneg_left hε0.le hA₁, lt_of_le_of_lt (abs_nonneg ε) hε0]

/-- Bifurcation-obstruction corollary of Proposition 4.1: no continuous `2π`-periodic family
`ε ↦ y ε` with mean `m > 0` and `y 0 ≡ m` solves `(4.7)` for small nonzero `ε`. -/
theorem no_continuous_periodic_branch_isPeriodicSectionYSol {m : ℝ} (hm : 0 < m)
    (y : ℝ → ℝ → ℝ) (hper : ∀ ε, Function.Periodic (y ε) (2 * Real.pi))
    (hmean : ∀ ε, twoPiMean (y ε) = m) (hy0 : y 0 = fun _ ↦ m)
    (hcont : ∀ δ > 0, ∃ η > 0, ∀ ε, |ε| < η →
      ∀ τ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |y ε τ - y 0 τ| < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → ¬ IsPeriodicSectionYSol ε (y ε) := by
  obtain ⟨δ, hδ, ε₁, hε₁, hno⟩ := no_small_periodic_isPeriodicSectionYSol hm
  obtain ⟨η, hη, hnear⟩ := hcont δ hδ
  refine ⟨min ε₁ η, lt_min hε₁ hη, fun ε hε hε_lt ↦
    hno ε hε (lt_of_lt_of_le hε_lt (min_le_left _ _)) (y ε) (hper ε) (hmean ε) fun τ ↦ ?_⟩
  obtain ⟨τ', hτ'mem, hper_eq⟩ := (hper ε).exists_mem_Ico Real.two_pi_pos τ 0
  rw [hper_eq]; simpa [hy0] using hnear ε (lt_of_lt_of_le hε_lt (min_le_right _ _)) τ'
    (by simpa [zero_add] using Set.Ico_subset_Icc_self hτ'mem)

/-- Non-existence of small `2π`-periodic solutions of the rescaled equation `eq:y_red`
near a positive constant mean `m > 0` whenever `(C₁, C₂) ≠ (0, 0)` (in particular `C₁ ≠ 0`). -/
theorem no_periodic_rescaledYSol_near_const {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) :
    ∃ δ > 0, ∃ c₀ > 0, ∀ C₁ C₂ : ℝ, (C₁ ≠ 0 ∨ C₂ ≠ 0) →
      Real.sqrt (C₁ ^ 2 + C₂ ^ 2) / |ω| ^ 3 < c₀ →
      ∀ y : ℝ → ℝ, Function.Periodic y (2 * Real.pi) → twoPiMean y = m →
        (∀ τ : ℝ, |y τ - m| < δ) → ¬ IsRescaledYSol ω C₁ C₂ y := by
  obtain ⟨δ, hδ, ε₀, hε₀, hno⟩ := no_small_periodic_isPeriodicSectionYSol hm
  refine ⟨δ, hδ, ε₀, hε₀, fun C₁ C₂ hC hsmall y hper hmean hclose hy ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_phase_shift_cos C₁ C₂
  let ε : ℝ := -(Real.sqrt (C₁ ^ 2 + C₂ ^ 2) / ω ^ 3)
  have hsec : IsPeriodicSectionYSol ε (fun τ ↦ y (τ + Φ)) :=
    (isPeriodicSectionYSol_iff_isSimplifiedYSol_neg ε (fun τ ↦ y (τ + Φ))).mpr
      (by simpa [ε, neg_neg] using isSimplifiedYSol_shift_of_isRescaledYSol hΦ hy)
  have hCpos : 0 < Real.sqrt (C₁ ^ 2 + C₂ ^ 2) :=
    Real.sqrt_pos.mpr (by rcases hC with h | h <;> positivity)
  have hper_shift : Function.Periodic (fun τ ↦ y (τ + Φ)) (2 * Real.pi) := fun τ ↦ by
    change y (τ + 2 * Real.pi + Φ) = y (τ + Φ)
    rw [show τ + 2 * Real.pi + Φ = (τ + Φ) + 2 * Real.pi by ring, hper (τ + Φ)]
  have hmean_shift : twoPiMean (fun τ ↦ y (τ + Φ)) = m := by
    rw [twoPiMean_apply] at hmean ⊢
    rw [intervalIntegral.integral_comp_add_right y Φ, zero_add, add_comm (2 * Real.pi) Φ,
      hper.intervalIntegral_add_eq Φ 0, zero_add]; exact hmean
  exact hno ε (neg_ne_zero.mpr (div_ne_zero hCpos.ne' (pow_ne_zero 3 hω)))
    (by simpa [ε, abs_neg, abs_div, abs_of_pos hCpos, abs_pow] using hsmall)
    (fun τ ↦ y (τ + Φ)) hper_shift hmean_shift (fun τ ↦ hclose (τ + Φ)) hsec

/-! ### Remark `rem:alpha2-aperiodic` and Subsection 4.5: Fourier Resonance & Secular Analysis -/

/-- First-order `2π`-periodic approximation `y₁(τ) = c₀ - (ε/3) c₀^(-5/2) sin τ` solving
the linearized equation `L(y₁) + ε c₀^(-5/2) cos τ = 0`. -/
theorem firstOrderApprox_isPeriodic_and_solves (ε c₀ : ℝ) :
    let y₁ : ℝ → ℝ := fun τ ↦ c₀ - (ε / 3) * c₀ ^ (-5 / 2 : ℝ) * Real.sin τ
    Function.Periodic y₁ (2 * Real.pi) ∧
      ∀ τ : ℝ, linearizedOpL y₁ τ + ε * c₀ ^ (-5 / 2 : ℝ) * Real.cos τ = 0 := by
  intro y₁; refine ⟨fun τ ↦ by dsimp [y₁]; rw [Real.sin_add_two_pi], fun τ ↦ ?_⟩
  have hL := linearizedOpL_const_add_mul_sin c₀ (-(ε / 3) * c₀ ^ (-5 / 2 : ℝ)) τ
  rw [show (fun s ↦ c₀ + -(ε / 3) * c₀ ^ (-5 / 2 : ℝ) * Real.sin s) = y₁ from
    funext fun s ↦ by dsimp [y₁]; ring] at hL; rw [hL]; ring

/-- When `C₁ = 0` and `C₂ = 0`, every positive constant `y ≡ m` solves `eq:y_red`. -/
theorem const_isRescaledYSol_of_zero {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    IsRescaledYSol ω 0 0 (fun _ ↦ m) := by
  rw [isRescaledYSol_iff]; exact ⟨contDiff_const, fun _ ↦ ⟨hm, by simp [deriv_const]⟩⟩

/-- Counterexample for Remark 4.1 (`paper.tex:399`): requiring only `C₁ = 0` (while leaving
`C₂ ≠ 0`) does not admit a constant solution `y ≡ 1` of either `(4.3)` (`IsRescaledYSol`) or `(S3)`
(`IsAlpha2Sol`). -/
theorem const_one_not_sol_of_c1_zero_c2_nonzero :
    ¬ IsRescaledYSol 1 0 1 (fun _ ↦ 1) ∧ ¬ IsAlpha2Sol 1 0 1 (fun _ ↦ 1) := by
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpi := (((isRescaledYSol_iff _ _ _ _).mp h).2 (Real.pi / 2)).2
    simp [hd1, Real.sin_pi_div_two] at hpi
  · have hpi := (((isAlpha2Sol_iff _ _ _ _).mp h).2 (Real.pi / 2)).2
    simp [hd1, Real.sin_pi_div_two] at hpi

/-- When `ε = 0`, every positive constant `y ≡ m` solves `eq:alpha2-eq`. -/
theorem const_isPeriodicSectionYSol_zero {m : ℝ} (hm : 0 < m) :
    IsPeriodicSectionYSol 0 (fun _ ↦ m) := by
  rw [isPeriodicSectionYSol_iff]; exact ⟨contDiff_const, fun _ ↦ ⟨hm, by simp [deriv_const]⟩⟩

/-- Third-order Fourier harmonic matching in Subsection 4.5.3:
`L(s₃ sin(3τ)) = (35/288) ε³ c₀^(-19/2) cos(3τ)` for `s₃ = -(7/864) ε³ c₀^(-19/2)`. -/
theorem thirdOrder_fourier_coeff_match (ε c₀ τ : ℝ) :
    let s₃ : ℝ := -(7 / 864 : ℝ) * ε ^ 3 * c₀ ^ (-19 / 2 : ℝ)
    linearizedOpL (fun t ↦ s₃ * Real.sin (3 * t)) τ -
      (35 / 288 : ℝ) * ε ^ 3 * c₀ ^ (-19 / 2 : ℝ) * Real.cos (3 * τ) = 0 := by
  intro s₃; rw [linearizedOpL_of_derivs
    (u' := fun t ↦ 3 * s₃ * Real.cos (3 * t)) (u'' := fun t ↦ -9 * s₃ * Real.sin (3 * t))
    (u''' := fun t ↦ -27 * s₃ * Real.cos (3 * t))
    (fun t ↦ by convert (hasDerivAt_sin_mul 3 t).const_mul s₃ using 1; ring)
    (fun t ↦ by convert (hasDerivAt_cos_mul 3 t).const_mul (3 * s₃) using 1; ring)
    (fun t ↦ by convert (hasDerivAt_sin_mul 3 t).const_mul (-9 * s₃) using 1; ring)]
  dsimp [s₃]; ring

/-- Secular response identity: `(D³ + 4 D)(B τ sin(2τ)) = -8 B sin(2τ)`. -/
theorem secular_sin2_response_identity (B τ : ℝ) :
    linearizedOpL (fun t ↦ B * t * Real.sin (2 * t)) τ = -8 * B * Real.sin (2 * τ) := by
  rw [linearizedOpL_of_derivs
    (u' := fun t ↦ B * Real.sin (2 * t) + 2 * B * t * Real.cos (2 * t))
    (u'' := fun t ↦ 4 * B * Real.cos (2 * t) - 4 * B * t * Real.sin (2 * t))
    (u''' := fun t ↦ -12 * B * Real.sin (2 * t) - 8 * B * t * Real.cos (2 * t))
    (fun t ↦ (hasDerivAt_mul_fn (hasDerivAt_const_mul_id B t)
      (hasDerivAt_sin_mul 2 t)).congr_deriv (by ring))
    (fun t ↦ (hasDerivAt_add_fn (hasDerivAt_const_mul_fn B (hasDerivAt_sin_mul 2 t))
      (hasDerivAt_mul_fn (hasDerivAt_const_mul_id (2 * B) t)
        (hasDerivAt_cos_mul 2 t))).congr_deriv (by ring))
    (fun t ↦ (hasDerivAt_sub_fn (hasDerivAt_const_mul_fn (4 * B) (hasDerivAt_cos_mul 2 t))
      (hasDerivAt_mul_fn (hasDerivAt_const_mul_id (4 * B) t)
        (hasDerivAt_sin_mul 2 t))).congr_deriv (by ring))]; ring

/-- Verification of the Subsection 4.5.2 prose discrepancy:
(1) `(35/8) (s₁/c₀)² sin² τ cos τ` decomposes into `(cos τ - cos(3τ))/4` and has zero `sin(2τ)`
integral;
(2) the actual `O(ε²)` resonant forcing comes from `-(5/2)(s₁/c₀) sin τ cos τ`, equalling
`(5/12) ε² c₀^(-6) sin(2τ)` and cancelled by `B τ sin(2τ)` with `B = +(5/96) ε² c₀^(-6)`
(rather than `-(5/96)` as printed in Subsection 4.5.2). -/
theorem fourier_second_order_prose_discrepancy (ε c₀ : ℝ) (hc₀ : 0 < c₀) :
    let s₁ : ℝ := -(ε / 3) * c₀ ^ (-5 / 2 : ℝ)
    let B : ℝ := (5 / 96 : ℝ) * ε ^ 2 * c₀ ^ (-6 : ℝ)
    (∀ τ : ℝ, Real.sin τ ^ 2 * Real.cos τ =
        (1 / 4 : ℝ) * Real.cos τ - (1 / 4 : ℝ) * Real.cos (3 * τ)) ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi),
        (ε * c₀ ^ (-5 / 2 : ℝ) * ((35 / 8 : ℝ) * (s₁ / c₀) ^ 2 * Real.sin τ ^ 2) *
          Real.cos τ) * Real.sin (2 * τ) = 0) ∧
    (∀ τ : ℝ, ε * c₀ ^ (-5 / 2 : ℝ) * (-(5 / 2 : ℝ) * (s₁ / c₀) * Real.sin τ) * Real.cos τ =
        (5 / 12 : ℝ) * ε ^ 2 * c₀ ^ (-6 : ℝ) * Real.sin (2 * τ)) ∧
    (∀ τ : ℝ, linearizedOpL (fun t ↦ B * t * Real.sin (2 * t)) τ +
        ε * c₀ ^ (-5 / 2 : ℝ) * (-(5 / 2 : ℝ) * (s₁ / c₀) * Real.sin τ) * Real.cos τ = 0) := by
  intro s₁ B
  have htrig : ∀ τ : ℝ, Real.sin τ ^ 2 * Real.cos τ =
      (1 / 4 : ℝ) * Real.cos τ - (1 / 4 : ℝ) * Real.cos (3 * τ) := fun τ ↦ by
    have h3 := Real.cos_three_mul τ; have hpy := Real.sin_sq_add_cos_sq τ
    rw [show Real.sin τ ^ 2 = 1 - Real.cos τ ^ 2 by linarith, h3]; ring
  have hpow6 : c₀ ^ (-5 / 2 : ℝ) * (c₀ ^ (-5 / 2 : ℝ) / c₀) = c₀ ^ (-6 : ℝ) := by
    rw [div_eq_mul_inv _ c₀, ← Real.rpow_neg_one c₀, ← mul_assoc, ← Real.rpow_add hc₀,
      ← Real.rpow_add hc₀]; norm_num
  have hlin : ∀ τ : ℝ,
      ε * c₀ ^ (-5 / 2 : ℝ) * (-(5 / 2 : ℝ) * (s₁ / c₀) * Real.sin τ) * Real.cos τ =
        (5 / 12 : ℝ) * ε ^ 2 * c₀ ^ (-6 : ℝ) * Real.sin (2 * τ) := fun τ ↦ by
    dsimp [s₁]; have hs2 := Real.sin_two_mul τ
    calc _ = (5 / 6 : ℝ) * ε ^ 2 * (c₀ ^ (-5 / 2 : ℝ) * (c₀ ^ (-5 / 2 : ℝ) / c₀)) *
              (Real.sin τ * Real.cos τ) := by ring
      _ = (5 / 6 : ℝ) * ε ^ 2 * c₀ ^ (-6 : ℝ) * ((1 / 2 : ℝ) * Real.sin (2 * τ)) := by
          rw [hpow6, hs2]; ring
      _ = _ := by ring
  refine ⟨htrig, ?_, hlin, fun τ ↦ ?_⟩
  · have hanti : ∫ τ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos τ - Real.cos (3 * τ)) * Real.sin (2 * τ) = 0 :=
      twoPi_integral_antiperiodic (by fun_prop) fun τ ↦ by
        rw [Real.cos_add_pi, show 3 * (τ + Real.pi) = 3 * τ + 2 * Real.pi + Real.pi by ring,
          Real.cos_add_pi, Real.cos_add_two_pi,
          show 2 * (τ + Real.pi) = 2 * τ + 2 * Real.pi by ring, Real.sin_add_two_pi]; ring
    rw [show (fun τ ↦ (ε * c₀ ^ (-5 / 2 : ℝ) *
          ((35 / 8 : ℝ) * (s₁ / c₀) ^ 2 * Real.sin τ ^ 2) * Real.cos τ) * Real.sin (2 * τ)) =
        fun τ ↦ (ε * c₀ ^ (-5 / 2 : ℝ) * ((35 / 8 : ℝ) * (s₁ / c₀) ^ 2) * (1 / 4 : ℝ)) *
          ((Real.cos τ - Real.cos (3 * τ)) * Real.sin (2 * τ)) from funext fun τ ↦ by
        linear_combination (ε * c₀ ^ (-5 / 2 : ℝ) * ((35 / 8 : ℝ) * (s₁ / c₀) ^ 2) *
          Real.sin (2 * τ)) * htrig τ,
      intervalIntegral.integral_const_mul, hanti, mul_zero]
  · rw [secular_sin2_response_identity B τ, hlin τ]; dsimp [B]; ring

end Papers.arxiv_2511_13740
