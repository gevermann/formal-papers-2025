module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination
public import Papers.arxiv_2506_02982.PeriodicWalks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour Definitions, Cauchy Circle Integral, and Positive Bounds (Lemmas 2(i) & 6(ii))

This module formalizes the exact contour definitions and positive analytic integral bounds for the
aperiodic contour of Section 4 (Lemma 2, `lem:contourrho`) and the `p`-periodic contour of
Section 5 (Lemma 6, `lem:gammaper`) of Pierre Nicodème, *Bounded Discrete Bridges*
(`arXiv:2506.02982v3`):

1. Exact definitions of the four contour components `γ^+`, `γ^⊥`, `γ^-`, `Γ_r` and the closed
   contour `C_r` (and their `p`-periodic rotated counterparts `γ_ℓ^+`, `γ_ℓ^⊥`, `γ_ℓ^-`, `Γ_{r,ℓ}`,
   `\widehat{C}_r`).
2. Exact Cauchy coefficient circle integral `∮_{|z|=r} (B_h(z) / z^{n+1}) dz = 2πi b_n^{>h}` for
   every directed walk `W` and `0 < r < ρ`.
3. Positive proofs of Lemma 2(i) (`I_⊥ = O(s)`) and Lemma 6(ii) (`∑_ℓ I_{⊥,ℓ} = O(s)`), together
   with Cauchy's rectangle cancellation for `γ^+ + γ^⊥ + γ^-` and the exact circular-arc limit
   bounds `Γ_r → -2πi b_n^{>h}` and `∑_ℓ Γ_{r,ℓ} → -2πi b_{pn}^{>h}`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory

/-! ### 1. Exact Contour Integral Definitions -/

/-- Upper horizontal segment `γ^+` from `R^+ = √(r² - s²) + is` to `S^+ = y + is`. -/
noncomputable def gammaPlusIntegral (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  ∫ t in Real.sqrt (r ^ 2 - s ^ 2)..y, f ((t : ℂ) + (s : ℂ) * Complex.I)

/-- Vertical segment `γ^⊥` from `S^+ = y + is` to `S^- = y - is`. -/
noncomputable def gammaPerpIntegral (f : ℂ → ℂ) (s y : ℝ) : ℂ :=
  ∫ t in s..(-s), f ((y : ℂ) + (t : ℂ) * Complex.I) * Complex.I

/-- Lower horizontal segment `γ^-` from `S^- = y - is` to `R^- = √(r² - s²) - is`. -/
noncomputable def gammaMinusIntegral (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  ∫ t in y..Real.sqrt (r ^ 2 - s ^ 2), f ((t : ℂ) - (s : ℂ) * Complex.I)

/-- Circular arc `Γ_r` of radius `r` traversed clockwise from `R^-` (angle `2π - arcsin(s/r)`)
to `R^+` (angle `arcsin(s/r)`). -/
noncomputable def gammaArcIntegral (f : ℂ → ℂ) (r s : ℝ) : ℂ :=
  ∫ ν in (2 * Real.pi - Real.arcsin (s / r))..Real.arcsin (s / r),
    f ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))

/-- Full closed contour `C_r = γ^+ + γ^⊥ + γ^- + Γ_r`. -/
noncomputable def contourCrIntegral (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  gammaPlusIntegral f r s y + gammaPerpIntegral f s y +
    gammaMinusIntegral f r s y + gammaArcIntegral f r s

/-- Rotated upper horizontal segment `γ_ℓ^+ = κ_ℓ · γ^+` for the `p`-periodic contour. -/
noncomputable def periodicGammaPlusIntegral (p ℓ : ℕ) (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  gammaPlusIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) r s y

/-- Rotated vertical segment `γ_ℓ^⊥ = κ_ℓ · γ^⊥` for the `p`-periodic contour. -/
noncomputable def periodicGammaPerpIntegral (p ℓ : ℕ) (f : ℂ → ℂ) (s y : ℝ) : ℂ :=
  gammaPerpIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) s y

/-- Rotated lower horizontal segment `γ_ℓ^- = κ_ℓ · γ^-` for the `p`-periodic contour. -/
noncomputable def periodicGammaMinusIntegral (p ℓ : ℕ) (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  gammaMinusIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) r s y

/-- Circular arc `Γ_{r,ℓ}` of radius `r` traversed clockwise from `R^-_{ℓ+1}`
(angle `2π(ℓ+1)/p - arcsin(s/r)`) to `R^+_ℓ` (angle `2πℓ/p + arcsin(s/r)`). -/
noncomputable def periodicArcIntegral (p ℓ : ℕ) (f : ℂ → ℂ) (r s : ℝ) : ℂ :=
  ∫ ν in (2 * Real.pi * ((ℓ + 1 : ℕ) : ℝ) / (p : ℝ) - Real.arcsin (s / r))..
      (2 * Real.pi * (ℓ : ℝ) / (p : ℝ) + Real.arcsin (s / r)),
    f ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))

/-- Full closed `p`-periodic contour
`\widehat{C}_r = ∑_{ℓ=0}^{p-1} (γ_ℓ^+ + γ_ℓ^⊥ + γ_ℓ^- + Γ_{r,ℓ})`. -/
noncomputable def periodicContourCrIntegral (p : ℕ) (f : ℂ → ℂ) (r s y : ℝ) : ℂ :=
  ∑ ℓ ∈ Finset.range p,
    (periodicGammaPlusIntegral p ℓ f r s y + periodicGammaPerpIntegral p ℓ f s y +
      periodicGammaMinusIntegral p ℓ f r s y + periodicArcIntegral p ℓ f r s)

lemma gammaPlusIntegral_def (f : ℂ → ℂ) (r s y : ℝ) :
    gammaPlusIntegral f r s y =
      ∫ t in Real.sqrt (r ^ 2 - s ^ 2)..y, f ((t : ℂ) + (s : ℂ) * Complex.I) := by
  unfold gammaPlusIntegral; rfl

lemma gammaPerpIntegral_def (f : ℂ → ℂ) (s y : ℝ) :
    gammaPerpIntegral f s y =
      ∫ t in s..(-s), f ((y : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by
  unfold gammaPerpIntegral; rfl

lemma gammaMinusIntegral_def (f : ℂ → ℂ) (r s y : ℝ) :
    gammaMinusIntegral f r s y =
      ∫ t in y..Real.sqrt (r ^ 2 - s ^ 2), f ((t : ℂ) - (s : ℂ) * Complex.I) := by
  unfold gammaMinusIntegral; rfl

lemma gammaArcIntegral_def (f : ℂ → ℂ) (r s : ℝ) :
    gammaArcIntegral f r s =
      ∫ ν in (2 * Real.pi - Real.arcsin (s / r))..Real.arcsin (s / r),
        f ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) *
          (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) := by
  unfold gammaArcIntegral; rfl

lemma contourCrIntegral_def (f : ℂ → ℂ) (r s y : ℝ) :
    contourCrIntegral f r s y =
      gammaPlusIntegral f r s y + gammaPerpIntegral f s y +
        gammaMinusIntegral f r s y + gammaArcIntegral f r s := by
  unfold contourCrIntegral; rfl

lemma periodicGammaPlusIntegral_def (p ℓ : ℕ) (f : ℂ → ℂ) (r s y : ℝ) :
    periodicGammaPlusIntegral p ℓ f r s y =
      gammaPlusIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) r s y := by
  unfold periodicGammaPlusIntegral; rfl

lemma periodicGammaPerpIntegral_def (p ℓ : ℕ) (f : ℂ → ℂ) (s y : ℝ) :
    periodicGammaPerpIntegral p ℓ f s y =
      gammaPerpIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) s y := by
  unfold periodicGammaPerpIntegral; rfl

lemma periodicGammaMinusIntegral_def (p ℓ : ℕ) (f : ℂ → ℂ) (r s y : ℝ) :
    periodicGammaMinusIntegral p ℓ f r s y =
      gammaMinusIntegral (fun z => f (periodRoot p ℓ * z) * periodRoot p ℓ) r s y := by
  unfold periodicGammaMinusIntegral; rfl

lemma periodicArcIntegral_def (p ℓ : ℕ) (f : ℂ → ℂ) (r s : ℝ) :
    periodicArcIntegral p ℓ f r s =
      ∫ ν in (2 * Real.pi * ((ℓ + 1 : ℕ) : ℝ) / (p : ℝ) - Real.arcsin (s / r))..
          (2 * Real.pi * (ℓ : ℝ) / (p : ℝ) + Real.arcsin (s / r)),
        f ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) *
          (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) := by
  unfold periodicArcIntegral; rfl

lemma periodicContourCrIntegral_def (p : ℕ) (f : ℂ → ℂ) (r s y : ℝ) :
    periodicContourCrIntegral p f r s y =
      ∑ ℓ ∈ Finset.range p,
        (periodicGammaPlusIntegral p ℓ f r s y + periodicGammaPerpIntegral p ℓ f s y +
          periodicGammaMinusIntegral p ℓ f r s y + periodicArcIntegral p ℓ f r s) := by
  unfold periodicContourCrIntegral; rfl

/-! ### 2. Analytic Helpers and Exact Cauchy Circle Integral -/

private lemma norm_ofReal_mul_exp_I (r ν : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show Complex.I * (ν : ℂ) = (ν : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_add_mul_I_sq (x t : ℝ) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

/-- Uniform modulus bound for `B_h(z)` on any closed disk `‖z‖ ≤ R < ρ`. -/
lemma exists_bound_bridgeExceedingGF (W : DirectedWalk) (h : ℝ)
    {R : ℝ} (hR : R < W.domSingularity) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖W.bridgeExceedingGF h z‖ ≤ M := by
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) W.domSingularity := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR
  have hcont : ContinuousOn (W.bridgeExceedingGF h) (Metric.closedBall 0 R) :=
    ((W.differentiableOn_bridgeExceedingGF h).mono hsub).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  exact (hM z (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left _ _)

private lemma integral_exp_I_int_mul (m : ℤ) (hm : m ≠ 0) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (m : ℂ) * (ν : ℂ)) = 0 := by
  have hcm : Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  have hderiv : ∀ ν ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (ν : ℂ))) ν := by
    intro ν _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) ν := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ν)).const_mul (Complex.I * (m : ℂ))
    have h2 := (Complex.hasDerivAt_exp _).comp ν h1
    exact (h2.div_const (Complex.I * (m : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hcm)
  have hint : IntervalIntegrable
      (fun ν : ℝ => Complex.exp (Complex.I * (m : ℂ) * (ν : ℂ))) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h2pi]
  simp

private lemma arcsin_le_pi_div_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.arcsin u ≤ (Real.pi / 2) * u := by
  have ha0 : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr hu0
  have ha1 : Real.arcsin u ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two u
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin := Real.mul_le_sin ha0 ha1
  rw [Real.sin_arcsin (by linarith) hu1] at hsin
  calc Real.arcsin u = (Real.pi / 2) * ((2 / Real.pi) * Real.arcsin u) := by
        field_simp [ne_of_gt hpi]
    _ ≤ (Real.pi / 2) * u := mul_le_mul_of_nonneg_left hsin (by positivity)

/-- Exact Cauchy coefficient integral on the circle `|z| = r < ρ`:
`∫_0^{2π} (B_h(r e^{iν}) / (r e^{iν})^{n+1}) (i r e^{iν}) dν = 2πi b_n^{>h}`. -/
theorem circleIntegral_bridgeExceedingGF_div_pow (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr : r < W.domSingularity) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (W.bridgeExceedingGF h ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) /
        ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ (n + 1)) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) =
    2 * Real.pi * Complex.I * (W.bridgeExceedingCount h n : ℂ) := by
  have hps := W.hasFPowerSeriesOnBall_bridgeExceedingGF h
  set g : ℕ → ℝ → ℂ := fun k ν =>
    Complex.I * (W.bridgeExceedingCount h k : ℂ) *
      (((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ k /
        ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ n)
  have hterm_eq : ∀ ν : ℝ,
      (W.bridgeExceedingGF h ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) /
        ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ (n + 1)) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) =
      ∑' k : ℕ, g k ν := by
    intro ν
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))
    have hz0 : z ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)) (Complex.exp_ne_zero _)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) W.domSingularity := by
      rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_exp_I r ν (le_of_lt hr0)]
      exact hr
    have hsum : HasSum (fun k : ℕ => (W.bridgeExceedingCount h k : ℂ) * z ^ k)
        (W.bridgeExceedingGF h z) := by
      have h1 := hps.hasSum (y := z) (by rwa [Metric.eball_ofReal])
      rw [zero_add] at h1
      exact h1.congr_fun fun k => by simp [mul_comm]
    have hsimp : (W.bridgeExceedingGF h z / z ^ (n + 1)) * (Complex.I * z) =
        W.bridgeExceedingGF h z * (Complex.I / z ^ n) := by
      rw [pow_succ]; field_simp [hz0]
    rw [show Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) = Complex.I * z by
      simp only [z]; ring, hsimp]
    have hsum2 := hsum.mul_right (Complex.I / z ^ n)
    rw [← hsum2.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [g, z]; ring
  have hnorm_g : ∀ k ν, ‖g k ν‖ = (W.bridgeExceedingCount h k : ℝ) * r ^ k / r ^ n := by
    intro k ν
    have hnn : (0 : ℝ) ≤ (W.bridgeExceedingCount h k : ℝ) :=
      Rat.cast_nonneg.mpr (W.bridgeExceedingCount_nonneg h k)
    simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
      norm_ofReal_mul_exp_I r ν (le_of_lt hr0), Complex.norm_ratCast, abs_of_nonneg hnn]
    ring
  have hsumm_norm : Summable (fun k : ℕ => (W.bridgeExceedingCount h k : ℝ) * r ^ k / r ^ n) := by
    have hP_pos : 0 < W.evalPReal W.structuralConst := W.evalPReal_pos W.structuralConst_pos
    have hPr_lt : W.evalPReal W.structuralConst * r < 1 := by
      rw [W.domSingularity_def] at hr
      calc W.evalPReal W.structuralConst * r
          < W.evalPReal W.structuralConst * (W.evalPReal W.structuralConst)⁻¹ :=
            mul_lt_mul_of_pos_left hr hP_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hP_pos)
    have hgeom : Summable (fun k : ℕ => (W.evalPReal W.structuralConst * r) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hPr_lt
    have h1 : Summable (fun k : ℕ => (W.bridgeExceedingCount h k : ℝ) * r ^ k) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg
        (Rat.cast_nonneg.mpr (W.bridgeExceedingCount_nonneg h k)) (pow_nonneg (le_of_lt hr0) k))
        (fun k => ?_) hgeom
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (W.bridgeExceedingCount_le_pow_evalP_tau h k)
        (pow_nonneg (le_of_lt hr0) k)
    exact h1.div_const (r ^ n)
  have hswap : ∫ ν in (0 : ℝ)..(2 * Real.pi), (∑' k : ℕ, g k ν) =
      ∑' k : ℕ, ∫ ν in (0 : ℝ)..(2 * Real.pi), g k ν := by
    have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegral.integral_of_le hle]
    have heq_rhs : ∀ k : ℕ, ∫ ν in (0 : ℝ)..(2 * Real.pi), g k ν =
        ∫ ν in Set.Ioc (0 : ℝ) (2 * Real.pi), g k ν :=
      fun k => intervalIntegral.integral_of_le hle
    simp_rw [heq_rhs]
    have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k => by
      have hbase : Continuous (fun ν : ℝ => (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
      exact continuous_const.mul ((hbase.pow k).div (hbase.pow n)
        (fun ν => pow_ne_zero _ (mul_ne_zero hr0' (Complex.exp_ne_zero _))))
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun k => (hg_cont k).integrableOn_Ioc) ?_).symm
    have hint_norm : ∀ k : ℕ, ∫ ν in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g k ν‖ =
        (2 * Real.pi) * ((W.bridgeExceedingCount h k : ℝ) * r ^ k / r ^ n) := by
      intro k
      simp_rw [hnorm_g k]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle, sub_zero]
    simp_rw [hint_norm]
    exact hsumm_norm.mul_left (2 * Real.pi)
  have hcongr : ∫ ν in (0 : ℝ)..(2 * Real.pi),
      (W.bridgeExceedingGF h ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) /
        ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ (n + 1)) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) =
      ∫ ν in (0 : ℝ)..(2 * Real.pi), (∑' k : ℕ, g k ν) :=
    intervalIntegral.integral_congr fun ν _ => hterm_eq ν
  rw [hcongr, hswap, tsum_eq_single n]
  · have hgn : ∀ ν : ℝ, g n ν = Complex.I * (W.bridgeExceedingCount h n : ℂ) := by
      intro ν
      have hz0 : ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ n ≠ 0 :=
        pow_ne_zero _
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)) (Complex.exp_ne_zero _))
      simp only [g, div_self hz0, mul_one]
    simp_rw [hgn]
    rw [intervalIntegral.integral_const, Complex.real_smul, sub_zero]
    push_cast; ring
  · intro k hkn
    have hgk : ∀ ν : ℝ, g k ν =
        (Complex.I * (W.bridgeExceedingCount h k : ℂ) * ((r : ℂ) ^ k / (r : ℂ) ^ n)) *
          Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (ν : ℂ)) := by
      intro ν
      simp only [g, mul_pow, ← Complex.exp_nat_mul]
      rw [show (Complex.I * (W.bridgeExceedingCount h k : ℂ) *
            ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (ν : ℂ))) /
              ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (Complex.I * (ν : ℂ)))))) =
          (Complex.I * (W.bridgeExceedingCount h k : ℂ) * ((r : ℂ) ^ k / (r : ℂ) ^ n)) *
            (Complex.exp ((k : ℂ) * (Complex.I * (ν : ℂ))) /
              Complex.exp ((n : ℂ) * (Complex.I * (ν : ℂ)))) by ring]
      rw [← Complex.exp_sub]
      congr 2; push_cast; ring
    simp_rw [hgk]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_I_int_mul ((k : ℤ) - (n : ℤ))
        (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hkn)),
      mul_zero]

/-! ### 3. Lemmas 2(i) and 6(ii), Cauchy Rectangle Cancellation, and Arc Estimates -/

/-- Lemma 2(i) (`lem:contourrho` part (i), TRUE): for any `W`, `h`, `n`, and `0 < y < ρ`,
the vertical segment integral `I_⊥` satisfies `‖I_⊥‖ ≤ C * s` for small `s > 0`. -/
theorem lemma_contourrho_part_i (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {y : ℝ} (hy0 : 0 < y) (hy : y < W.domSingularity) :
    ∃ C > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ‖gammaPerpIntegral (fun z => W.bridgeExceedingGF h z / z ^ (n + 1)) s y‖ ≤ C * s := by
  set R : ℝ := (y + W.domSingularity) / 2
  have hyR : y < R := by simp only [R]; linarith
  have hRρ : R < W.domSingularity := by simp only [R]; linarith
  have hR2 : 0 < R ^ 2 - y ^ 2 := by nlinarith
  set s₀ : ℝ := Real.sqrt (R ^ 2 - y ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hR2
  obtain ⟨M, hM0, hM⟩ := exists_bound_bridgeExceedingGF W h hRρ
  refine ⟨2 * (M + 1) / y ^ (n + 1), by positivity, s₀, hs₀_pos, fun s hs0 hss₀ => ?_⟩
  rw [gammaPerpIntegral_def, intervalIntegral.integral_symm, norm_neg]
  have hbound : ∀ t ∈ Set.uIoc (-s) s,
      ‖(W.bridgeExceedingGF h ((y : ℂ) + (t : ℂ) * Complex.I) /
        ((y : ℂ) + (t : ℂ) * Complex.I) ^ (n + 1)) * Complex.I‖ ≤ (M + 1) / y ^ (n + 1) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : -s ≤ s)] at ht
    have ht_abs : |t| ≤ s := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
    have hz_sq : ‖(y : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = y ^ 2 + t ^ 2 := norm_add_mul_I_sq y t
    have hz_le_R : ‖(y : ℂ) + (t : ℂ) * Complex.I‖ ≤ R := by
      have hsq : t ^ 2 ≤ R ^ 2 - y ^ 2 := by
        calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ ≤ s ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) ht_abs
          _ ≤ s₀ ^ 2 := sq_le_sq' (by linarith) hss₀
          _ = R ^ 2 - y ^ 2 := Real.sq_sqrt (le_of_lt hR2)
      nlinarith [norm_nonneg ((y : ℂ) + (t : ℂ) * Complex.I)]
    have hy_le_z : y ≤ ‖(y : ℂ) + (t : ℂ) * Complex.I‖ := by
      nlinarith [sq_nonneg t, norm_nonneg ((y : ℂ) + (t : ℂ) * Complex.I)]
    rw [norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow]
    have hnum : ‖W.bridgeExceedingGF h ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M + 1 :=
      (hM _ hz_le_R).trans (by linarith)
    have hden : y ^ (n + 1) ≤ ‖(y : ℂ) + (t : ℂ) * Complex.I‖ ^ (n + 1) :=
      pow_le_pow_left₀ (le_of_lt hy0) hy_le_z (n + 1)
    exact div_le_div₀ (by positivity) hnum (pow_pos hy0 (n + 1)) hden
  calc ‖∫ t in (-s)..s, (W.bridgeExceedingGF h ((y : ℂ) + (t : ℂ) * Complex.I) /
          ((y : ℂ) + (t : ℂ) * Complex.I) ^ (n + 1)) * Complex.I‖
      ≤ ((M + 1) / y ^ (n + 1)) * |s - (-s)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 * (M + 1) / y ^ (n + 1) * s := by
        rw [show s - (-s) = 2 * s by ring, abs_of_pos (by linarith)]; ring

/-- Lemma 6(ii) (`lem:gammaper` part (ii), TRUE): for any `W`, `h`, `n`, and `0 < y < ρ`,
the sum of the `p` rotated vertical integrals satisfies `‖∑_ℓ I_{⊥,ℓ}‖ ≤ C * s` for small `s > 0`
(and hence is `o(r^{2n})` whenever `s = o(r^{3n})`). -/
theorem lemma_gammaper_part_ii (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {y : ℝ} (hy0 : 0 < y) (hy : y < W.domSingularity) :
    ∃ C > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ‖∑ ℓ ∈ Finset.range W.fundamentalPeriod,
        periodicGammaPerpIntegral W.fundamentalPeriod ℓ
          (fun z => W.bridgeExceedingGF h z / z ^ (W.fundamentalPeriod * n + 1)) s y‖ ≤ C * s := by
  set p : ℕ := W.fundamentalPeriod
  set R : ℝ := (y + W.domSingularity) / 2
  have hyR : y < R := by simp only [R]; linarith
  have hRρ : R < W.domSingularity := by simp only [R]; linarith
  have hR2 : 0 < R ^ 2 - y ^ 2 := by nlinarith
  set s₀ : ℝ := Real.sqrt (R ^ 2 - y ^ 2)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hR2
  obtain ⟨M, hM0, hM⟩ := exists_bound_bridgeExceedingGF W h hRρ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr W.fundamentalPeriod_pos
  refine ⟨(p : ℝ) * (2 * (M + 1) / y ^ (p * n + 1)), by positivity, s₀, hs₀_pos,
    fun s hs0 hss₀ => ?_⟩
  calc ‖∑ ℓ ∈ Finset.range p,
          periodicGammaPerpIntegral p ℓ
            (fun z => W.bridgeExceedingGF h z / z ^ (p * n + 1)) s y‖
      ≤ ∑ ℓ ∈ Finset.range p,
          ‖periodicGammaPerpIntegral p ℓ
            (fun z => W.bridgeExceedingGF h z / z ^ (p * n + 1)) s y‖ := norm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ Finset.range p, (2 * (M + 1) / y ^ (p * n + 1) * s) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [periodicGammaPerpIntegral_def, gammaPerpIntegral_def,
          intervalIntegral.integral_symm, norm_neg]
        have hbound : ∀ t ∈ Set.uIoc (-s) s,
            ‖W.bridgeExceedingGF h (periodRoot p ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) /
              (periodRoot p ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) ^ (p * n + 1) *
              periodRoot p ℓ * Complex.I‖ ≤ (M + 1) / y ^ (p * n + 1) := by
          intro t ht
          rw [Set.uIoc_of_le (by linarith : -s ≤ s)] at ht
          have ht_abs : |t| ≤ s := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
          have hz_sq : ‖(y : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = y ^ 2 + t ^ 2 := norm_add_mul_I_sq y t
          have hz_le_R : ‖(y : ℂ) + (t : ℂ) * Complex.I‖ ≤ R := by
            have hsq : t ^ 2 ≤ R ^ 2 - y ^ 2 := by
              calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                _ ≤ s ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) ht_abs
                _ ≤ s₀ ^ 2 := sq_le_sq' (by linarith) hss₀
                _ = R ^ 2 - y ^ 2 := Real.sq_sqrt (le_of_lt hR2)
            nlinarith [norm_nonneg ((y : ℂ) + (t : ℂ) * Complex.I)]
          have hy_le_z : y ≤ ‖(y : ℂ) + (t : ℂ) * Complex.I‖ := by
            nlinarith [sq_nonneg t, norm_nonneg ((y : ℂ) + (t : ℂ) * Complex.I)]
          have hrot : ‖periodRoot p ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)‖ =
              ‖(y : ℂ) + (t : ℂ) * Complex.I‖ := by
            rw [norm_mul, norm_periodRoot, one_mul]
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_periodRoot, mul_one,
            norm_div, norm_pow, hrot]
          exact div_le_div₀ (by positivity)
            ((hM _ (by rw [hrot]; exact hz_le_R)).trans (by linarith))
            (pow_pos hy0 (p * n + 1)) (pow_le_pow_left₀ (le_of_lt hy0) hy_le_z (p * n + 1))
        calc ‖∫ t in (-s)..s,
                W.bridgeExceedingGF h (periodRoot p ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) /
                  (periodRoot p ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) ^ (p * n + 1) *
                  periodRoot p ℓ * Complex.I‖
            ≤ ((M + 1) / y ^ (p * n + 1)) * |s - (-s)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbound
          _ = 2 * (M + 1) / y ^ (p * n + 1) * s := by
              rw [show s - (-s) = 2 * s by ring, abs_of_pos (by linarith)]; ring
    _ = (p : ℝ) * (2 * (M + 1) / y ^ (p * n + 1)) * s := by simp [mul_assoc]

/-- Exact Cauchy rectangle identity for the non-arc portion `γ^+ + γ^⊥ + γ^-`:
when `0 < s < r < y` and `y² + s² < ρ²`, the three segments sum to the negative of the vertical
segment at `Re z = √(r² - s²)`. -/
theorem horizontal_perp_eq_neg_left_edge (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {r s y : ℝ} (hs0 : 0 < s) (hsr : s < r) (hry : r < y)
    (hys : y ^ 2 + s ^ 2 < W.domSingularity ^ 2) :
    let F : ℂ → ℂ := fun z => W.bridgeExceedingGF h z / z ^ (n + 1)
    gammaPlusIntegral F r s y + gammaPerpIntegral F s y + gammaMinusIntegral F r s y =
      -∫ t in (-s)..s, F ((Real.sqrt (r ^ 2 - s ^ 2) : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by
  intro F
  set x : ℝ := Real.sqrt (r ^ 2 - s ^ 2)
  have hr2s2 : 0 < r ^ 2 - s ^ 2 := by nlinarith
  have hx0 : 0 < x := Real.sqrt_pos.mpr hr2s2
  have hxr : x < r := by
    have : x ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (le_of_lt hr2s2)
    nlinarith
  have hxy : x ≤ y := le_of_lt (lt_trans hxr hry)
  set z : ℂ := (x : ℂ) + (-s : ℂ) * Complex.I
  set w : ℂ := (y : ℂ) + (s : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hw_re : w.re = y := by simp [w]
  have hz_im : z.im = -s := by simp [z]
  have hw_im : w.im = s := by simp [w]
  have hdiff : DifferentiableOn ℂ F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro u hu
    have hu_re : x ≤ u.re ∧ u.re ≤ y := by
      have h1 := hu.1
      rw [hz_re, hw_re, Set.uIcc_of_le hxy] at h1
      exact h1
    have hu_im : -s ≤ u.im ∧ u.im ≤ s := by
      have h2 := hu.2
      rw [hz_im, hw_im, Set.uIcc_of_le (by linarith : -s ≤ s)] at h2
      exact h2
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0] at hu_re; simp at hu_re; linarith
    have hu_ball : u ∈ Metric.ball (0 : ℂ) W.domSingularity := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hre2 : u.re ^ 2 ≤ y ^ 2 := by nlinarith
      have him2 : u.im ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [W.domSingularity_pos, norm_nonneg u]
    have hB : DifferentiableAt ℂ (W.bridgeExceedingGF h) u :=
      (W.differentiableOn_bridgeExceedingGF h).differentiableAt
        (Metric.isOpen_ball.mem_nhds hu_ball)
    exact hB.differentiableWithinAt.div ((differentiableAt_id.pow (n + 1)).differentiableWithinAt)
      (pow_ne_zero _ hu_ne)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hdiff
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  have hbot : (∫ t in x..y, F ((t : ℂ) + ((-s : ℝ) : ℂ) * Complex.I)) =
      -gammaMinusIntegral F r s y := by
    rw [gammaMinusIntegral_def, intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [sub_eq_add_neg]
  have htop : (∫ t in x..y, F ((t : ℂ) + (s : ℂ) * Complex.I)) = gammaPlusIntegral F r s y := by
    rw [gammaPlusIntegral_def]
  have hright : Complex.I • (∫ t in (-s)..s, F ((y : ℂ) + (t : ℂ) * Complex.I)) =
      -gammaPerpIntegral F s y := by
    rw [smul_eq_mul, gammaPerpIntegral_def, intervalIntegral.integral_symm,
      mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hleft : Complex.I • (∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  rw [hbot, htop, hright, hleft] at hrect
  linear_combination -hrect

/-- Horizontal-pair cancellation bound: for `0 < s ≤ r / 2`, `r < y`, and `y² + s² < ρ²`,
`‖γ^+ + γ^-‖ ≤ 2 M s / (r / 2)^{n+1} + ‖γ^⊥‖`. -/
theorem norm_gammaPlus_add_gammaMinus_le (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {r s y : ℝ} (hs0 : 0 < s) (hsr : s ≤ r / 2) (hry : r < y)
    (hys : y ^ 2 + s ^ 2 < W.domSingularity ^ 2) :
    let F : ℂ → ℂ := fun z => W.bridgeExceedingGF h z / z ^ (n + 1)
    ∃ M : ℝ, 0 ≤ M ∧
      ‖gammaPlusIntegral F r s y + gammaMinusIntegral F r s y‖ ≤
        2 * M * s / (r / 2) ^ (n + 1) + ‖gammaPerpIntegral F s y‖ := by
  intro F
  have hr0 : 0 < r := by linarith
  have hy0 : 0 < y := by linarith
  have hyρ : y < W.domSingularity := by nlinarith [W.domSingularity_pos, sq_nonneg s]
  have hrρ : r < W.domSingularity := lt_trans hry hyρ
  obtain ⟨M, hM0, hM⟩ := exists_bound_bridgeExceedingGF W h hrρ
  refine ⟨M, hM0, ?_⟩
  have hid := horizontal_perp_eq_neg_left_edge W h n hs0 (by linarith) hry hys
  set x : ℝ := Real.sqrt (r ^ 2 - s ^ 2)
  have hgp : gammaPlusIntegral F r s y + gammaMinusIntegral F r s y =
      (-∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
        gammaPerpIntegral F s y := by
    linear_combination hid
  rw [hgp]
  have hx_lb : r / 2 ≤ x := by
    have h1 : (r / 2) ^ 2 ≤ r ^ 2 - s ^ 2 := by nlinarith
    calc r / 2 = Real.sqrt ((r / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (r ^ 2 - s ^ 2) := Real.sqrt_le_sqrt h1
  have hleft_le :
      ‖∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ ≤
        2 * M * s / (r / 2) ^ (n + 1) := by
    have hbound : ∀ t ∈ Set.uIoc (-s) s,
        ‖F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ ≤ M / (r / 2) ^ (n + 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith : -s ≤ s)] at ht
      have ht2 : t ^ 2 ≤ s ^ 2 := by nlinarith [ht.1, ht.2]
      have hz_sq : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := norm_add_mul_I_sq x t
      have hx_sq : x ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
      have hz_le_r : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ≤ r := by
        nlinarith [norm_nonneg ((x : ℂ) + (t : ℂ) * Complex.I)]
      have hz_ge : r / 2 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
        have : x ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
          nlinarith [sq_nonneg t, norm_nonneg ((x : ℂ) + (t : ℂ) * Complex.I),
            Real.sqrt_nonneg (r ^ 2 - s ^ 2)]
        exact le_trans hx_lb this
      simp only [F, norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow]
      exact div_le_div₀ hM0 (hM _ hz_le_r) (pow_pos (by linarith) (n + 1))
        (pow_le_pow_left₀ (by linarith) hz_ge (n + 1))
    calc ‖∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖
        ≤ (M / (r / 2) ^ (n + 1)) * |s - (-s)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = 2 * M * s / (r / 2) ^ (n + 1) := by
          rw [show s - (-s) = 2 * s by ring, abs_of_pos (by linarith)]; ring
  calc ‖(-∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I) -
          gammaPerpIntegral F s y‖
      ≤ ‖-∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ +
          ‖gammaPerpIntegral F s y‖ := norm_sub_le _ _
    _ = ‖∫ t in (-s)..s, F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ +
          ‖gammaPerpIntegral F s y‖ := by rw [norm_neg]
    _ ≤ 2 * M * s / (r / 2) ^ (n + 1) + ‖gammaPerpIntegral F s y‖ := by linarith

/-- General `p`-periodic circular-arc limit bound: for any `W`, `h`, `m`, `p ≥ 1`, and
`0 < s < r ≤ R < ρ`, the sum of the `p` clockwise arcs `∑_{ℓ<p} Γ_{r,ℓ}` differs from
`-2πi b_m^{>h}` by at most `p * π * M * s / r^{m+1}`. -/
theorem norm_sum_periodicArcIntegral_sub_le (W : DirectedWalk) (h : ℝ) (m : ℕ)
    {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : R < W.domSingularity) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r s : ℝ, 0 < s → s < r → r ≤ R →
      ‖(∑ ℓ ∈ Finset.range p,
          periodicArcIntegral p ℓ (fun z => W.bridgeExceedingGF h z / z ^ (m + 1)) r s) -
        (-2 * Real.pi * Complex.I * (W.bridgeExceedingCount h m : ℂ))‖ ≤
        (p : ℝ) * Real.pi * M * s / r ^ (m + 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_bridgeExceedingGF W h hR
  refine ⟨M, hM0, fun r s hs0 hsr hrR => ?_⟩
  have hr0 : 0 < r := lt_trans hs0 hsr
  have hrρ : r < W.domSingularity := lt_of_le_of_lt hrR hR
  set F : ℂ → ℂ := fun z => W.bridgeExceedingGF h z / z ^ (m + 1)
  set g : ℝ → ℂ := fun ν =>
    F ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) *
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))
  set α : ℝ := Real.arcsin (s / r)
  set a : ℕ → ℝ := fun ℓ => 2 * Real.pi * (ℓ : ℝ) / (p : ℝ)
  have hg_cont : Continuous g := by
    have hB_cont : Continuous (fun ν : ℝ =>
        W.bridgeExceedingGF h ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))) := by
      refine ContinuousOn.comp_continuous (W.differentiableOn_bridgeExceedingGF h).continuousOn
        (by fun_prop) fun ν => ?_
      rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul_exp_I r ν (le_of_lt hr0)]
      exact hrρ
    have hpow_ne : ∀ ν : ℝ, ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) ^ (m + 1) ≠ 0 :=
      fun ν => pow_ne_zero _
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)) (Complex.exp_ne_zero _))
    exact (hB_cont.div (by fun_prop) hpow_ne).mul (by fun_prop)
  have hpiece : ∀ ℓ : ℕ,
      periodicArcIntegral p ℓ F r s + ∫ ν in a ℓ..a (ℓ + 1), g ν =
        (∫ ν in a ℓ..(a ℓ + α), g ν) + (∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν) := by
    intro ℓ
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (a ℓ) (a ℓ + α))
      (hg_cont.intervalIntegrable (μ := volume) (a ℓ + α) (a (ℓ + 1)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (a ℓ + α) (a (ℓ + 1) - α))
      (hg_cont.intervalIntegrable (μ := volume) (a (ℓ + 1) - α) (a (ℓ + 1)))
    have harc : periodicArcIntegral p ℓ F r s = -∫ ν in (a ℓ + α)..(a (ℓ + 1) - α), g ν := by
      rw [periodicArcIntegral_def, intervalIntegral.integral_symm]
    linear_combination harc - hsplit1 - hsplit2
  have htele_gen : ∀ k : ℕ, ∑ ℓ ∈ Finset.range k, ∫ ν in a ℓ..a (ℓ + 1), g ν =
      ∫ ν in a 0..a k, g ν := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) _ _)
        (hg_cont.intervalIntegrable (μ := volume) _ _)
  have htele : ∑ ℓ ∈ Finset.range p, ∫ ν in a ℓ..a (ℓ + 1), g ν =
      ∫ ν in a 0..a p, g ν := htele_gen p
  have ha0 : a 0 = 0 := by simp [a]
  have hap : a p = 2 * Real.pi := by
    simp only [a]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    field_simp [hp0]
  have hcirc : ∑ ℓ ∈ Finset.range p, ∫ ν in a ℓ..a (ℓ + 1), g ν =
      2 * Real.pi * Complex.I * (W.bridgeExceedingCount h m : ℂ) := by
    rw [htele, ha0, hap]
    exact circleIntegral_bridgeExceedingGF_div_pow W h m hr0 hrρ
  have hdiff : (∑ ℓ ∈ Finset.range p, periodicArcIntegral p ℓ F r s) -
        (-2 * Real.pi * Complex.I * (W.bridgeExceedingCount h m : ℂ)) =
      ∑ ℓ ∈ Finset.range p,
        ((∫ ν in a ℓ..(a ℓ + α), g ν) + (∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν)) := by
    calc (∑ ℓ ∈ Finset.range p, periodicArcIntegral p ℓ F r s) -
            (-2 * Real.pi * Complex.I * (W.bridgeExceedingCount h m : ℂ))
        = (∑ ℓ ∈ Finset.range p, periodicArcIntegral p ℓ F r s) +
            ∑ ℓ ∈ Finset.range p, ∫ ν in a ℓ..a (ℓ + 1), g ν := by rw [hcirc]; ring
      _ = ∑ ℓ ∈ Finset.range p, (periodicArcIntegral p ℓ F r s + ∫ ν in a ℓ..a (ℓ + 1), g ν) :=
          (Finset.sum_add_distrib).symm
      _ = _ := Finset.sum_congr rfl fun ℓ _ => hpiece ℓ
  rw [hdiff]
  have hg_bound : ∀ ν : ℝ, ‖g ν‖ ≤ M / r ^ m := by
    intro ν
    have hz_norm : ‖(r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))‖ = r :=
      norm_ofReal_mul_exp_I r ν (le_of_lt hr0)
    have hgn : ‖g ν‖ = ‖W.bridgeExceedingGF h ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))‖ /
        r ^ m := by
      simp only [g, F, norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
        show Complex.I * (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) =
          Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) by ring, hz_norm]
      rw [pow_succ]; field_simp [ne_of_gt hr0]
    rw [hgn]
    exact div_le_div_of_nonneg_right
      (hM _ (by rw [hz_norm]; exact hrR)) (pow_nonneg (le_of_lt hr0) m)
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr (div_nonneg (le_of_lt hs0) (le_of_lt hr0))
  have hα_le : α ≤ (Real.pi / 2) * (s / r) :=
    arcsin_le_pi_div_two_mul (div_nonneg (le_of_lt hs0) (le_of_lt hr0))
      (div_le_one_of_le₀ (le_of_lt hsr) (le_of_lt hr0))
  calc ‖∑ ℓ ∈ Finset.range p,
          ((∫ ν in a ℓ..(a ℓ + α), g ν) + (∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν))‖
      ≤ ∑ ℓ ∈ Finset.range p,
          ‖(∫ ν in a ℓ..(a ℓ + α), g ν) + (∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ℓ ∈ Finset.range p, (2 * (M / r ^ m) * α) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have h1 : ‖∫ ν in a ℓ..(a ℓ + α), g ν‖ ≤ (M / r ^ m) * α := by
          simpa [abs_of_nonneg hα0] using
            intervalIntegral.norm_integral_le_of_norm_le_const (fun ν _ => hg_bound ν)
              (a := a ℓ) (b := a ℓ + α)
        have h2 : ‖∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν‖ ≤ (M / r ^ m) * α := by
          simpa [abs_of_nonneg hα0] using
            intervalIntegral.norm_integral_le_of_norm_le_const (fun ν _ => hg_bound ν)
              (a := a (ℓ + 1) - α) (b := a (ℓ + 1))
        calc ‖(∫ ν in a ℓ..(a ℓ + α), g ν) + (∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν)‖
            ≤ ‖∫ ν in a ℓ..(a ℓ + α), g ν‖ + ‖∫ ν in (a (ℓ + 1) - α)..a (ℓ + 1), g ν‖ :=
              norm_add_le _ _
          _ ≤ 2 * (M / r ^ m) * α := by linarith
    _ = (p : ℝ) * (2 * (M / r ^ m) * α) := by simp
    _ ≤ (p : ℝ) * (2 * (M / r ^ m) * ((Real.pi / 2) * (s / r))) := by
        gcongr
    _ = (p : ℝ) * Real.pi * M * s / r ^ (m + 1) := by
        rw [pow_succ]; field_simp [ne_of_gt hr0]

/-- Aperiodic (`p = 1`) specialization of `norm_sum_periodicArcIntegral_sub_le`:
`‖Γ_r - (-2πi b_n^{>h})‖ ≤ π M s / r^{n+1}`. -/
theorem norm_gammaArcIntegral_sub_le (W : DirectedWalk) (h : ℝ) (n : ℕ)
    {R : ℝ} (hR : R < W.domSingularity) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r s : ℝ, 0 < s → s < r → r ≤ R →
      ‖gammaArcIntegral (fun z => W.bridgeExceedingGF h z / z ^ (n + 1)) r s -
        (-2 * Real.pi * Complex.I * (W.bridgeExceedingCount h n : ℂ))‖ ≤
        Real.pi * M * s / r ^ (n + 1) := by
  obtain ⟨M, hM0, hM⟩ := norm_sum_periodicArcIntegral_sub_le W h n (p := 1) Nat.one_pos hR
  refine ⟨M, hM0, fun r s hs0 hsr hrR => ?_⟩
  have h1 := hM r s hs0 hsr hrR
  have hpeq : periodicArcIntegral 1 0 (fun z => W.bridgeExceedingGF h z / z ^ (n + 1)) r s =
      gammaArcIntegral (fun z => W.bridgeExceedingGF h z / z ^ (n + 1)) r s := by
    rw [periodicArcIntegral_def, gammaArcIntegral_def]
    simp
  simpa [hpeq] using h1

end

end Papers.arxiv_2506_02982
