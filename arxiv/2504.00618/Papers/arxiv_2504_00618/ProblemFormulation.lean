module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Steffen and Mark Cannon, "Deep Learning Model Predictive Control for Deep Brain
Stimulation in Parkinson's Disease", arXiv:2504.00618v2 (2025-09-07),
https://arxiv.org/abs/2504.00618v2. Original paper copyright (c) 2025 Sebastian Steffen and Mark
Cannon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2504.00618/README.md.
-/

public import Papers.arxiv_2504_00618.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Problem Formulation: Continuous-Time CLDBS Dynamics, DC Representation, and Cost Index

Lean 4 formalization of Section II (`\label{sec:problem}`) of Sebastian Steffen and Mark Cannon,
*Deep Learning Model Predictive Control for Deep Brain Stimulation in Parkinson's Disease*
(`arXiv:2504.00618v2`), covering:

1. **Continuous-time biomarker system and clinician-constrained stimulation input**
   (`\label{eq:cont_time_system}`): positive biomarker envelope `y(t)`, input parameterization
   `stimInputProduct` (amplitude times pulse width times frequency), ODE solution predicate
   `IsContSystemSol`, box-and-slew admissibility `IsContAdmissibleControl`, and the implied
   Lipschitz continuity `abs_sub_le_of_isContAdmissibleControl`.
2. **Difference-of-convex (`DC`) representation and `IcnnPair` approximation of `C²` dynamics**:
   exact DC decomposition of any `C²` function on a compact convex subset of a real inner product
   space (`exists_dc_decomp_of_contDiffOn_isCompact`) and on `Fin d → ℝ`
   (`exists_dc_decomp_pi_of_contDiffOn_isCompact`), explicit construction of a convex depth-0
   `IcnnPair` realizing any shallow ReLU ridge network (`icnnPairOfRidgeNet`), and
   arbitrary-accuracy uniform approximation of continuous and `C²` functions on compact sets by
   convex `IcnnPair` models (`exists_icnnPair_approx_of_isCompact`,
   `exists_icnnPair_approx_of_contDiffOn_isCompact`).
3. **Continuous-time optimal control cost index** (`\label{eqn:cost_fn}`,
   `\label{eqn:positive_cost}`): hinge exceedance `excessActivity`, stage cost `contStageCost`,
   integral cost index `contCostIndex`, nonnegativity, monotonicity, and joint convexity.
4. **Concrete non-degenerate intended-domain witnesses** (`exists_cont_system_and_dc_icnn_witness`).

## Main declarations

- `Dynamics.stimInputProduct`, `Dynamics.stimInputProduct_def`, `Dynamics.IsContSystemSol`,
  `Dynamics.isContSystemSol_def`, `Dynamics.isContSystemSol_iff`,
  `Dynamics.IsContAdmissibleControl`, `Dynamics.isContAdmissibleControl_def`,
  `Dynamics.isContAdmissibleControl_iff`, `Dynamics.abs_sub_le_of_isContAdmissibleControl`.
- `Dynamics.exists_dc_decomp_of_contDiffOn_isCompact`,
  `Dynamics.exists_dc_decomp_pi_of_contDiffOn_isCompact`, `Dynamics.icnnPairOfRidgeNet`,
  `Dynamics.isConvex_icnnPairOfRidgeNet`, `Dynamics.eval_icnnPairOfRidgeNet`,
  `Dynamics.exists_icnnPair_approx_of_isCompact`,
  `Dynamics.exists_icnnPair_approx_of_contDiffOn_isCompact`.
- `Dynamics.excessActivity`, `Dynamics.excessActivity_def`, `Dynamics.excessActivity_nonneg`,
  `Dynamics.excessActivity_eq_sub_of_ge`, `Dynamics.excessActivity_eq_zero_of_le`,
  `Dynamics.monotone_excessActivity`, `Dynamics.convexOn_excessActivity`,
  `Dynamics.contStageCost`, `Dynamics.contStageCost_def`, `Dynamics.contStageCost_nonneg`,
  `Dynamics.contStageCost_mono_y`, `Dynamics.convexOn_contStageCost`,
  `Dynamics.contCostIndex`, `Dynamics.contCostIndex_def`, `Dynamics.contCostIndex_nonneg`,
  `Dynamics.contCostIndex_mono_y`, `Dynamics.contCostIndex_convex_combo_le`.
- `Dynamics.exists_cont_system_and_dc_icnn_witness`.

## Source correspondence

- `\label{eq:cont_time_system}` (Eq. (1)) and Section II (`arXiv:2504.00618v2`):
  - Input product `u = V * w * f`: `stimInputProduct`.
  - Continuous-time ODE `ẏ(t) = f(y(t), u(t), t)` and box/rate constraints: `IsContSystemSol`,
    `IsContAdmissibleControl`, `abs_sub_le_of_isContAdmissibleControl`.
  - `C²` difference-of-convex representation and arbitrary-accuracy approximation:
    `exists_dc_decomp_of_contDiffOn_isCompact`, `exists_dc_decomp_pi_of_contDiffOn_isCompact`,
    `icnnPairOfRidgeNet`, `exists_icnnPair_approx_of_isCompact`,
    `exists_icnnPair_approx_of_contDiffOn_isCompact`.
- `\label{eqn:cost_fn}` (Eq. (2)) and `\label{eqn:positive_cost}` (Eq. (3)):
  `excessActivity`, `contStageCost`, `contCostIndex`, `contCostIndex_nonneg`,
  `contCostIndex_mono_y`, `contCostIndex_convex_combo_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2504_00618

namespace Dynamics

/-! ### 1. Continuous-Time Biomarker Dynamics and Control Admissibility -/

section ContinuousSystem

/-- Stimulation control input `u = amplitude * pulseWidth * frequency`. -/
def stimInputProduct (amp pw freq : ℝ) : ℝ := amp * pw * freq

theorem stimInputProduct_def (amp pw freq : ℝ) :
    stimInputProduct amp pw freq = amp * pw * freq := rfl

/-- Nonnegativity of `stimInputProduct` when amplitude, pulse width, and frequency are
nonnegative. -/
theorem stimInputProduct_nonneg {amp pw freq : ℝ} (hamp : 0 ≤ amp) (hpw : 0 ≤ pw)
    (hfreq : 0 ≤ freq) : 0 ≤ stimInputProduct amp pw freq :=
  mul_nonneg (mul_nonneg hamp hpw) hfreq

/-- Upper bound on `stimInputProduct` from nonnegative component bounds. -/
theorem stimInputProduct_le {amp pw freq ampMax pwMax freqMax : ℝ}
    (hamp0 : 0 ≤ amp) (hpw0 : 0 ≤ pw) (hfreq0 : 0 ≤ freq)
    (hamp : amp ≤ ampMax) (hpw : pw ≤ pwMax) (hfreq : freq ≤ freqMax) :
    stimInputProduct amp pw freq ≤ stimInputProduct ampMax pwMax freqMax :=
  mul_le_mul (mul_le_mul hamp hpw hpw0 (hamp0.trans hamp)) hfreq hfreq0
    (mul_nonneg (hamp0.trans hamp) (hpw0.trans hpw))

/-- Solution predicate for the continuous-time biomarker ODE `ẏ(t) = f(y(t), u(t), t)` on `[0, T]`
with strictly positive beta-band envelope `y(t) > 0`. -/
def IsContSystemSol (f : ℝ → ℝ → ℝ → ℝ) (y u : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    0 < y t ∧ HasDerivWithinAt y (f (y t) (u t) t) (Set.Icc (0 : ℝ) T) t

theorem isContSystemSol_def (f : ℝ → ℝ → ℝ → ℝ) (y u : ℝ → ℝ) (T : ℝ) :
    IsContSystemSol f y u T =
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        0 < y t ∧ HasDerivWithinAt y (f (y t) (u t) t) (Set.Icc (0 : ℝ) T) t) := rfl

@[simp, grind =]
theorem isContSystemSol_iff (f : ℝ → ℝ → ℝ → ℝ) (y u : ℝ → ℝ) (T : ℝ) :
    IsContSystemSol f y u T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        0 < y t ∧ HasDerivWithinAt y (f (y t) (u t) t) (Set.Icc (0 : ℝ) T) t := Iff.rfl

/-- Clinician amplitude and slew-rate admissibility for a continuous-time stimulation trajectory
`u` with derivative `uDot` over `[0, T]`: `u(t) ∈ [0, uMax]` and `uDot(t) ∈ [-duMax, duMax]`. -/
def IsContAdmissibleControl (u uDot : ℝ → ℝ) (uMax duMax T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    u t ∈ Set.Icc 0 uMax ∧
      HasDerivWithinAt u (uDot t) (Set.Icc (0 : ℝ) T) t ∧
      uDot t ∈ Set.Icc (-duMax) duMax

theorem isContAdmissibleControl_def (u uDot : ℝ → ℝ) (uMax duMax T : ℝ) :
    IsContAdmissibleControl u uDot uMax duMax T =
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        u t ∈ Set.Icc 0 uMax ∧
          HasDerivWithinAt u (uDot t) (Set.Icc (0 : ℝ) T) t ∧
          uDot t ∈ Set.Icc (-duMax) duMax) := rfl

@[simp, grind =]
theorem isContAdmissibleControl_iff (u uDot : ℝ → ℝ) (uMax duMax T : ℝ) :
    IsContAdmissibleControl u uDot uMax duMax T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        u t ∈ Set.Icc 0 uMax ∧
          HasDerivWithinAt u (uDot t) (Set.Icc (0 : ℝ) T) t ∧
          uDot t ∈ Set.Icc (-duMax) duMax := Iff.rfl

/-- Any `IsContAdmissibleControl` trajectory is `duMax`-Lipschitz on `[0, T]`. -/
theorem abs_sub_le_of_isContAdmissibleControl {u uDot : ℝ → ℝ} {uMax duMax T : ℝ}
    (hadm : IsContAdmissibleControl u uDot uMax duMax T) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) T) :
    |u t₂ - u t₁| ≤ duMax * |t₂ - t₁| := by
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖uDot t‖ ≤ duMax := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact (hadm t ht).2.2
  have hmv := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hadm t ht).2.1) hbound ht₁ ht₂
  simpa only [Real.norm_eq_abs] using hmv

end ContinuousSystem

/-! ### 2. Exact DC Decomposition of C² Maps and Arbitrary-Accuracy DC-ICNN Approximation -/

section DcRepresentationAndApproximation

private lemma convexOn_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℝ} (hM : 0 ≤ M) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (M / 2) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hquad :
      (M / 2) * ‖a • x + b • y‖ ^ 2 + (M / 2) * (a * b * ‖x - y‖ ^ 2) =
        a * ((M / 2) * ‖x‖ ^ 2) + b * ((M / 2) * ‖y‖ ^ 2) := by
    have hnx : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      ring
    have hnd : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have ha1 : a ^ 2 + a * b = a := by nlinarith [hab]
    have hb1 : b ^ 2 + a * b = b := by nlinarith [hab]
    rw [hnx, hnd]
    calc
      (M / 2) * (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2) +
          (M / 2) * (a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2))
        = (M / 2) * ((a ^ 2 + a * b) * ‖x‖ ^ 2 + (b ^ 2 + a * b) * ‖y‖ ^ 2) := by ring
      _ = a * ((M / 2) * ‖x‖ ^ 2) + b * ((M / 2) * ‖y‖ ^ 2) := by rw [ha1, hb1]; ring
  have hrem : 0 ≤ (M / 2) * (a * b * ‖x - y‖ ^ 2) := by positivity
  simp only [smul_eq_mul]
  linarith

private lemma taylorRemainder_bound_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hKconv : Convex ℝ K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) {M : ℝ}
    (hM : ∀ z ∈ K, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    |f x - f y - fderiv ℝ f y (x - y)| ≤ (M / 2) * ‖x - y‖ ^ 2 := by
  have hseg : segment ℝ y x ⊆ K := hKconv.segment_subset hy hx
  have hcont_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (↑(1 : ℕ) + 1) f (y + t • (x - y)) := fun t ht ↦ by
    have hmem : y + t • (x - y) ∈ segment ℝ y x :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
    exact hf.contDiffAt (hU.mem_nhds (hKU (hseg hmem)))
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hcont_seg
  simp only [add_sub_cancel, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.reduceAdd] at hT
  have hdiff_eq : f x - f y - fderiv ℝ f y (x - y) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) • iteratedFDeriv ℝ 2 f (y + t • (x - y)) (fun _ ↦ x - y) := by
    linear_combination hT
  rw [← Real.norm_eq_abs, hdiff_eq]
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • iteratedFDeriv ℝ 2 f (y + t • (x - y)) (fun _ ↦ x - y)‖ ≤
        (1 - t) * (M * ‖x - y‖ ^ 2) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmem : y + t • (x - y) ∈ segment ℝ y x :=
      ⟨1 - t, t, h1t, ht.1.le, sub_add_cancel 1 t, by module⟩
    have hnorm2 : ‖iteratedFDeriv ℝ 2 f (y + t • (x - y)) (fun _ ↦ x - y)‖ ≤
        ‖iteratedFDeriv ℝ 2 f (y + t • (x - y))‖ * ‖x - y‖ ^ 2 := by
      simpa [Fin.prod_univ_two, pow_two] using
        (iteratedFDeriv ℝ 2 f (y + t • (x - y))).le_opNorm (fun _ : Fin 2 ↦ x - y)
    rw [norm_smul, Real.norm_of_nonneg h1t]
    exact mul_le_mul_of_nonneg_left
      (hnorm2.trans (mul_le_mul_of_nonneg_right (hM _ (hseg hmem)) (sq_nonneg _))) h1t
  have hint_const : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (M * ‖x - y‖ ^ 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖x - y‖ ^ 2) = (M / 2) * ‖x - y‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]
    ring
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
    hint_const).trans_eq hint_val

/-- **Exact difference-of-convex decomposition of `C²` functions on compact convex sets**:
for any open `U` in a real inner product space `E`, any compact convex subset `K ⊆ U`, and any
`f` with `ContDiffOn ℝ 2 f U`, there exist `M ≥ 0` and functions `g h : E → ℝ` with
`h x = (M / 2) * ‖x‖ ^ 2` such that `f = g - h`, `g` is convex on `K` (and `C²` on `U`), and `h`
is globally convex (and `C²`). -/
theorem exists_dc_decomp_of_contDiffOn_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ (M : ℝ), 0 ≤ M ∧ ∃ g h : E → ℝ,
      (∀ x, f x = g x - h x) ∧
      (∀ x, h x = (M / 2) * ‖x‖ ^ 2) ∧
      ConvexOn ℝ K g ∧
      ConvexOn ℝ Set.univ h ∧
      ContDiffOn ℝ 2 g U ∧
      ContDiffOn ℝ 2 h Set.univ := by
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 f) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf hU (le_refl 2)).mono hKU
  obtain ⟨M₀, hM₀⟩ := hKcomp.exists_bound_of_continuousOn hcont2
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left 0 M₀
  have hM_bound : ∀ z ∈ K, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_max_right 0 M₀)
  let h : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
  let g : E → ℝ := fun x ↦ f x + h x
  have hnorm_c2 : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := by
    have hsq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [hsq]
    exact (contDiff_id (n := 2)).inner ℝ (contDiff_id (n := 2))
  have hh_c2 : ContDiff ℝ 2 h := contDiff_const.mul hnorm_c2
  have hg_conv : ConvexOn ℝ K g := by
    refine ⟨hKconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let z : E := a • x + b • y
    have hz : z ∈ K := hKconv hx hy ha hb hab
    have hrem : ∀ w ∈ K, 0 ≤ g w - g z - (fderiv ℝ f z (w - z) + M * ⟪z, w - z⟫) := fun w hw ↦ by
      have htb :=
        (abs_le.mp (taylorRemainder_bound_of_contDiffOn hU hKconv hKU hf hM_bound hw hz)).1
      have hnorm : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, w - z⟫ + ‖w - z‖ ^ 2 := by
        have hsq := norm_add_sq_real z (w - z)
        rw [add_sub_cancel] at hsq
        linarith
      simp only [g, h]
      rw [hnorm]
      linarith
    have hwx := hrem x hx
    have hwy := hrem y hy
    have hlin : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
        _ = z - z := by rw [hab, one_smul]
        _ = 0 := sub_self z
    have hfderiv_zero : a * fderiv ℝ f z (x - z) + b * fderiv ℝ f z (y - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hlin, map_zero]
    have hinner_zero : a * (M * ⟪z, x - z⟫) + b * (M * ⟪z, y - z⟫) = 0 := by
      calc a * (M * ⟪z, x - z⟫) + b * (M * ⟪z, y - z⟫)
          = M * ⟪z, a • (x - z) + b • (y - z)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
        _ = 0 := by rw [hlin, inner_zero_right, mul_zero]
    have hgz : g z = a * g z + b * g z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith
  exact ⟨M, hM_nonneg, g, h, fun x ↦ by simp [g], fun _ ↦ rfl, hg_conv,
    convexOn_half_mul_norm_sq hM_nonneg, hf.add (hh_c2.contDiffOn), hh_c2.contDiffOn⟩

/-- Coordinate-space specialization of `exists_dc_decomp_of_contDiffOn_isCompact` on `Fin d → ℝ`,
expressing any `C²` function on an open neighborhood of compact convex `K ⊆ Fin d → ℝ` as
`f x = g x - (M / 2) * ∑ i, (x i) ^ 2` with `g` convex on `K`. -/
theorem exists_dc_decomp_pi_of_contDiffOn_isCompact {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {U K : Set (Fin d → ℝ)} (hU : IsOpen U) (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ (M : ℝ), 0 ≤ M ∧ ∃ g h : (Fin d → ℝ) → ℝ,
      (∀ x, f x = g x - h x) ∧
      (∀ x, h x = (M / 2) * ∑ i : Fin d, (x i) ^ 2) ∧
      ConvexOn ℝ K g ∧
      ConvexOn ℝ Set.univ h := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let U' : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' U
  let K' : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' K
  have hU' : IsOpen U' := hU.preimage e.continuous
  have hK'comp : IsCompact K' := e.toHomeomorph.isCompact_preimage.mpr hKcomp
  have hK'conv : Convex ℝ K' := hKconv.linear_preimage e.toLinearMap
  have hK'U' : K' ⊆ U' := Set.preimage_mono hKU
  have hf' : ContDiffOn ℝ 2 (fun z ↦ f (e z)) U' :=
    hf.comp e.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  obtain ⟨M, hM, g', h', hdecomp', hh', hg'conv, hh'conv, _, _⟩ :=
    exists_dc_decomp_of_contDiffOn_isCompact hU' hK'comp hK'conv hK'U' hf'
  let g : (Fin d → ℝ) → ℝ := fun x ↦ g' (e.symm x)
  let h : (Fin d → ℝ) → ℝ := fun x ↦ h' (e.symm x)
  have he_sum : ∀ x : Fin d → ℝ, ‖e.symm x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, Real.norm_eq_abs, sq_abs]
  have hg_conv : ConvexOn ℝ K g := by
    refine ⟨hKconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : e.symm x ∈ K' := by simpa [K'] using hx
    have hy' : e.symm y ∈ K' := by simpa [K'] using hy
    simpa [g, map_add, map_smul] using hg'conv.2 hx' hy' ha hb hab
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa [h, map_add, map_smul] using hh'conv.2 (Set.mem_univ (e.symm x))
      (Set.mem_univ (e.symm y)) ha hb hab
  refine ⟨M, hM, g, h, fun x ↦ ?_, fun x ↦ ?_, hg_conv, hh_conv⟩
  · simpa [g, h] using hdecomp' (e.symm x)
  · rw [show h x = h' (e.symm x) from rfl, hh', he_sum]

/-- Explicit depth-0 convex `IcnnPair` realizing a shallow ReLU ridge superposition
`bias + ∑ j, c j * Real.relu (dotProduct (w j) x + b j)` by splitting positive and negative
output weights into `posNet` and `negNet`. -/
def icnnPairOfRidgeNet {M d : ℕ} (c : Fin M → ℝ) (w : Fin M → Fin d → ℝ) (b : Fin M → ℝ)
    (bias : ℝ) : IcnnPair d where
  depth₁ := 0
  depth₂ := 0
  width₁ := fun _ ↦ M
  width₂ := fun _ ↦ M
  posNet :=
    { firstSkip := Matrix.of fun j r ↦ w j r
      firstBias := b
      interWeight := fun l ↦ Fin.elim0 l
      interSkip := fun l ↦ Fin.elim0 l
      interBias := fun l ↦ Fin.elim0 l
      outWeight := Matrix.of fun _ j ↦ max (c j) 0
      outSkip := 0
      outBias := fun _ ↦ bias }
  negNet :=
    { firstSkip := Matrix.of fun j r ↦ w j r
      firstBias := b
      interWeight := fun l ↦ Fin.elim0 l
      interSkip := fun l ↦ Fin.elim0 l
      interBias := fun l ↦ Fin.elim0 l
      outWeight := Matrix.of fun _ j ↦ max (-c j) 0
      outSkip := 0
      outBias := 0 }

/-- Every `icnnPairOfRidgeNet` satisfies `IcnnPair.IsConvex`. -/
theorem isConvex_icnnPairOfRidgeNet {M d : ℕ} (c : Fin M → ℝ) (w : Fin M → Fin d → ℝ)
    (b : Fin M → ℝ) (bias : ℝ) : (icnnPairOfRidgeNet c w b bias).IsConvex := by
  rw [IcnnPair.isConvex_iff]
  refine ⟨⟨fun l ↦ Fin.elim0 l, fun _ j ↦ le_max_right (c j) 0⟩,
    ⟨fun l ↦ Fin.elim0 l, fun _ j ↦ le_max_right (-c j) 0⟩⟩

/-- Exact evaluation identity for `icnnPairOfRidgeNet`: `eval` equals the ReLU ridge
superposition `bias + ∑ j, c j * Real.relu (dotProduct (w j) x + b j)`. -/
theorem eval_icnnPairOfRidgeNet {M d : ℕ} (c : Fin M → ℝ) (w : Fin M → Fin d → ℝ) (b : Fin M → ℝ)
    (bias : ℝ) (x : Fin d → ℝ) :
    (icnnPairOfRidgeNet c w b bias).eval x =
      bias + ∑ j : Fin M, c j * Real.relu (dotProduct (w j) x + b j) := by
  rw [IcnnPair.eval_apply, IcnnPair.evalPos_apply, IcnnPair.evalNeg_apply,
    Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.evalScalar_def,
    Optimization.Ficnn.eval_apply, Optimization.Ficnn.eval_apply]
  dsimp only [icnnPairOfRidgeNet]
  rw [show Fin.last 0 = (0 : Fin 1) from rfl,
    Optimization.Ficnn.evalHidden_zero, Optimization.Ficnn.evalHidden_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hsub : ∀ j : Fin M,
      max (c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j) -
        max (-c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j) =
        c j * Real.relu (∑ r : Fin d, w j r * x r + b j) := fun j ↦ by
    rcases le_total 0 (c j) with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), zero_mul, sub_zero]
    · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc), zero_mul, zero_sub]; ring
  calc
    (∑ j : Fin M, max (c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j) + bias) -
        ∑ j : Fin M, max (-c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j)
      = bias + ∑ j : Fin M,
          (max (c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j) -
            max (-c j) 0 * Real.relu (∑ r : Fin d, w j r * x r + b j)) := by
          rw [Finset.sum_sub_distrib]; ring
    _ = bias + ∑ j : Fin M, c j * Real.relu (∑ r : Fin d, w j r * x r + b j) := by
          simp_rw [hsub]

/-- **Universal DC-ICNN approximation on compact sets**: every continuous function `f` on a
compact subset `K ⊆ Fin d → ℝ` is approximated within any `ε > 0` by a convex `IcnnPair d`. -/
theorem exists_icnnPair_approx_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : IcnnPair d, p.IsConvex ∧ ∀ x ∈ K, |f x - p.eval x| < ε := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let K' : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' K
  have hK' : IsCompact K' := e.toHomeomorph.isCompact_preimage.mpr hK
  have hf' : ContinuousOn (fun z ↦ f (e z)) K' :=
    hf.comp e.continuous.continuousOn (Set.mapsTo_preimage _ _)
  obtain ⟨M, c, w', b, bias, happrox⟩ := Real.exists_reluRidgeNet_abs_sub_lt_of_isCompact hK' hf' hε
  let w : Fin M → Fin d → ℝ := fun j r ↦ (w' j).ofLp r
  let p := icnnPairOfRidgeNet c w b bias
  refine ⟨p, isConvex_icnnPairOfRidgeNet c w b bias, fun x hx ↦ ?_⟩
  have hx' : e.symm x ∈ K' := by simpa [K'] using hx
  have hpt := happrox (e.symm x) hx'
  rw [Real.reluRidgeNet_def] at hpt
  have heq : p.eval x = bias + ∑ j : Fin M, c j * Real.relu (inner ℝ (w' j) (e.symm x) + b j) := by
    have hp := eval_icnnPairOfRidgeNet c w b bias x
    have hinner : ∀ j : Fin M, dotProduct (w j) x = inner ℝ (w' j) (e.symm x) := fun j ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [w, e, mul_comm]
    simpa [hinner] using hp
  have hex : e (e.symm x) = x := e.apply_symm_apply x
  rw [hex] at hpt
  rwa [heq]

/-- Arbitrary-accuracy uniform approximation of any `C²` function on a compact subset `K ⊆ U` by a
convex `IcnnPair d`. -/
theorem exists_icnnPair_approx_of_contDiffOn_isCompact {d : ℕ} {U K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : IcnnPair d, p.IsConvex ∧ ∀ x ∈ K, |f x - p.eval x| < ε :=
  exists_icnnPair_approx_of_isCompact hK (hf.continuousOn.mono hKU) hε

end DcRepresentationAndApproximation

/-! ### 3. Continuous-Time Tracking Cost Functional -/

section ContinuousCostIndex

/-- Pathological beta-band exceedance `[y - y₀]_{≥ 0} = max(y - y₀, 0)`. -/
def excessActivity (y y₀ : ℝ) : ℝ := Real.relu (y - y₀)

theorem excessActivity_def (y y₀ : ℝ) : excessActivity y y₀ = Real.relu (y - y₀) := rfl

@[simp]
theorem excessActivity_nonneg (y y₀ : ℝ) : 0 ≤ excessActivity y y₀ :=
  Real.relu_nonneg (y - y₀)

/-- Closed-form evaluation of `excessActivity y y₀` on the active branch `y₀ ≤ y`. -/
theorem excessActivity_eq_sub_of_ge {y y₀ : ℝ} (hy : y₀ ≤ y) :
    excessActivity y y₀ = y - y₀ :=
  Real.relu_of_nonneg (sub_nonneg.mpr hy)

/-- Vanishing of `excessActivity y y₀` on the inactive branch `y ≤ y₀`. -/
theorem excessActivity_eq_zero_of_le {y y₀ : ℝ} (hy : y ≤ y₀) :
    excessActivity y y₀ = 0 :=
  Real.relu_of_nonpos (sub_nonpos.mpr hy)

/-- Monotonicity of `excessActivity · y₀`. -/
theorem monotone_excessActivity (y₀ : ℝ) : Monotone (fun y ↦ excessActivity y y₀) :=
  fun _ _ h ↦ Real.relu_mono (sub_le_sub_right h y₀)

/-- Global convexity of `excessActivity · y₀` on `ℝ`. -/
theorem convexOn_excessActivity (y₀ : ℝ) : ConvexOn ℝ Set.univ (fun y ↦ excessActivity y y₀) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (a * y₁ + b * y₂) - y₀ = a * (y₁ - y₀) + b * (y₂ - y₀) := by
    calc (a * y₁ + b * y₂) - y₀ = (a * y₁ + b * y₂) - (a + b) * y₀ := by rw [hab, one_mul]
      _ = a * (y₁ - y₀) + b * (y₂ - y₀) := by ring
  simpa only [excessActivity_def, smul_eq_mul, hlin] using
    Optimization.convexOn_relu.2 (Set.mem_univ (y₁ - y₀)) (Set.mem_univ (y₂ - y₀)) ha hb hab

/-- Continuous-time stage cost `φ([y - y₀]_{≥ 0}) + R * u ^ 2`. -/
def contStageCost (φ : ℝ → ℝ) (R y₀ y u : ℝ) : ℝ := φ (excessActivity y y₀) + R * u ^ 2

theorem contStageCost_def (φ : ℝ → ℝ) (R y₀ y u : ℝ) :
    contStageCost φ R y₀ y u = φ (excessActivity y y₀) + R * u ^ 2 := rfl

/-- Nonnegativity of `contStageCost` for nonnegative `φ` on `[0, ∞)` and `0 ≤ R`. -/
theorem contStageCost_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) {R : ℝ} (hR : 0 ≤ R)
    (y₀ y u : ℝ) : 0 ≤ contStageCost φ R y₀ y u :=
  add_nonneg (hφ _ (excessActivity_nonneg y y₀)) (mul_nonneg hR (sq_nonneg u))

/-- Monotonicity of `contStageCost` in biomarker level `y` for nondecreasing `φ` on `[0, ∞)`. -/
theorem contStageCost_mono_y {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Set.Ici 0)) (R y₀ : ℝ)
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (u : ℝ) :
    contStageCost φ R y₀ y₁ u ≤ contStageCost φ R y₀ y₂ u :=
  add_le_add
    (hφ (excessActivity_nonneg y₁ y₀) (excessActivity_nonneg y₂ y₀)
      (monotone_excessActivity y₀ hy))
    le_rfl

/-- Joint convexity of `(y, u) ↦ contStageCost φ R y₀ y u` on `ℝ × ℝ` when `φ` is convex and
monotone nondecreasing on `[0, ∞)` and `0 ≤ R`. -/
theorem convexOn_contStageCost {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) {R : ℝ} (hR : 0 ≤ R) (y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ contStageCost φ R y₀ p.1 p.2) := by
  refine ⟨convex_univ, fun ⟨y₁, u₁⟩ _ ⟨y₂, u₂⟩ _ a b ha hb hab ↦ ?_⟩
  have hex : excessActivity (a * y₁ + b * y₂) y₀ ≤
      a * excessActivity y₁ y₀ + b * excessActivity y₂ y₀ :=
    (convexOn_excessActivity y₀).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
  have hex_mem : a * excessActivity y₁ y₀ + b * excessActivity y₂ y₀ ∈ Set.Ici 0 :=
    add_nonneg (mul_nonneg ha (excessActivity_nonneg y₁ y₀))
      (mul_nonneg hb (excessActivity_nonneg y₂ y₀))
  have hφ_le := (hφ_mono (excessActivity_nonneg (a * y₁ + b * y₂) y₀) hex_mem hex).trans
    (hφ_conv.2 (excessActivity_nonneg y₁ y₀) (excessActivity_nonneg y₂ y₀) ha hb hab)
  have hu_le : R * (a * u₁ + b * u₂) ^ 2 ≤ a * (R * u₁ ^ 2) + b * (R * u₂ ^ 2) := by
    have hdiff : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      calc a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2
          = a * (1 - a) * u₁ ^ 2 - 2 * a * b * (u₁ * u₂) + b * (1 - b) * u₂ ^ 2 := by ring
        _ = a * b * u₁ ^ 2 - 2 * a * b * (u₁ * u₂) + b * a * u₂ ^ 2 := by rw [ha1, hb1]
        _ = a * b * (u₁ - u₂) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁ - u₂))]
  simp only [smul_eq_mul] at hφ_le
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    contStageCost_def]
  linarith

/-- Continuous-time optimal control cost functional
`∫ t in 0..T, (φ([y(t) - y₀]_{≥ 0}) + R * u(t) ^ 2)`. -/
noncomputable def contCostIndex (φ : ℝ → ℝ) (R y₀ : ℝ) (y u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, contStageCost φ R y₀ (y t) (u t)

theorem contCostIndex_def (φ : ℝ → ℝ) (R y₀ : ℝ) (y u : ℝ → ℝ) (T : ℝ) :
    contCostIndex φ R y₀ y u T = ∫ t in (0 : ℝ)..T, contStageCost φ R y₀ (y t) (u t) := rfl

/-- Nonnegativity of `contCostIndex` over `[0, T]` (`0 ≤ T`) when `φ ≥ 0` on `[0, ∞)` and
`0 ≤ R`. -/
theorem contCostIndex_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) {R : ℝ} (hR : 0 ≤ R)
    (y₀ : ℝ) (y u : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ contCostIndex φ R y₀ y u T :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ contStageCost_nonneg hφ hR y₀ (y t) (u t)

/-- Monotonicity of `contCostIndex` in the biomarker trajectory `y` when `φ` is nondecreasing on
`[0, ∞)` and both stage costs are interval-integrable on `[0, T]` (`0 ≤ T`). -/
theorem contCostIndex_mono_y {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Set.Ici 0)) (R y₀ : ℝ)
    {y₁ y₂ u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hi₁ : IntervalIntegrable (fun t ↦ contStageCost φ R y₀ (y₁ t) (u t)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t ↦ contStageCost φ R y₀ (y₂ t) (u t)) volume 0 T)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) T, y₁ t ≤ y₂ t) :
    contCostIndex φ R y₀ y₁ u T ≤ contCostIndex φ R y₀ y₂ u T :=
  intervalIntegral.integral_mono_on hT hi₁ hi₂ fun t ht ↦
    contStageCost_mono_y hφ R y₀ (hy t ht) (u t)

/-- Convexity of the continuous-time integral cost functional `contCostIndex` in `(y, u)` over
`[0, T]` (`0 ≤ T`) when `φ` is convex and nondecreasing on `[0, ∞)` and `0 ≤ R`. -/
theorem contCostIndex_convex_combo_le {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) {R : ℝ} (hR : 0 ≤ R) (y₀ : ℝ)
    {y₁ y₂ u₁ u₂ : ℝ → ℝ} {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hi₁ : IntervalIntegrable (fun t ↦ contStageCost φ R y₀ (y₁ t) (u₁ t)) volume 0 T)
    (hi₂ : IntervalIntegrable (fun t ↦ contStageCost φ R y₀ (y₂ t) (u₂ t)) volume 0 T)
    (hi_mix : IntervalIntegrable
      (fun t ↦ contStageCost φ R y₀ (a * y₁ t + b * y₂ t) (a * u₁ t + b * u₂ t)) volume 0 T) :
    contCostIndex φ R y₀ (fun t ↦ a * y₁ t + b * y₂ t) (fun t ↦ a * u₁ t + b * u₂ t) T ≤
      a * contCostIndex φ R y₀ y₁ u₁ T + b * contCostIndex φ R y₀ y₂ u₂ T := by
  have hmono :
      ∫ t in (0 : ℝ)..T, contStageCost φ R y₀ (a * y₁ t + b * y₂ t) (a * u₁ t + b * u₂ t) ≤
        ∫ t in (0 : ℝ)..T,
          (a * contStageCost φ R y₀ (y₁ t) (u₁ t) + b * contStageCost φ R y₀ (y₂ t) (u₂ t)) := by
    refine intervalIntegral.integral_mono_on hT hi_mix ((hi₁.const_mul a).add (hi₂.const_mul b))
      fun t _ ↦ ?_
    simpa only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] using
      (convexOn_contStageCost hφ_conv hφ_mono hR y₀).2 (Set.mem_univ (y₁ t, u₁ t))
        (Set.mem_univ (y₂ t, u₂ t)) ha hb hab
  have hlin :
      ∫ t in (0 : ℝ)..T,
          (a * contStageCost φ R y₀ (y₁ t) (u₁ t) + b * contStageCost φ R y₀ (y₂ t) (u₂ t)) =
        a * contCostIndex φ R y₀ y₁ u₁ T + b * contCostIndex φ R y₀ y₂ u₂ T := by
    rw [intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  exact hmono.trans_eq hlin

end ContinuousCostIndex

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Non-vacuity witness connecting the continuous-time problem formulation
(`IsContSystemSol`, `IsContAdmissibleControl`, strictly positive `contCostIndex`) and an explicit
non-convex, non-concave bilinear `C²` map `(x 0) * (x 1)` on `[0, 1]^2` with its exact DC
decomposition and convex `IcnnPair` approximation. -/
theorem exists_cont_system_and_dc_icnn_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ 2 * u
    let y : ℝ → ℝ := fun t ↦ 1 + t
    let u : ℝ → ℝ := fun _ ↦ 1 / 2
    let f2d : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let g2d : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 + x 1) ^ 2
    let h2d : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2)
    IsContSystemSol f y u 1 ∧
      IsContAdmissibleControl u (fun _ ↦ 0) 1 1 1 ∧
      0 < contCostIndex (fun r ↦ r ^ 2) 1 (1 / 2) y u 1 ∧
      (∀ x, f2d x = g2d x - h2d x) ∧
      ConvexOn ℝ Set.univ g2d ∧
      ConvexOn ℝ Set.univ h2d ∧
      (∀ ε : ℝ, 0 < ε → ∃ p : IcnnPair 2, p.IsConvex ∧
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1), |f2d x - p.eval x| < ε) := by
  intro f y u f2d g2d h2d
  have hsol : IsContSystemSol f y u 1 := fun t ht ↦ by
    refine ⟨by linarith [ht.1], ?_⟩
    have hd : HasDerivAt y 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    simpa [f, u] using hd.hasDerivWithinAt
  have hadm : IsContAdmissibleControl u (fun _ ↦ 0) 1 1 1 := fun t _ ↦
    ⟨⟨by norm_num, by norm_num⟩, (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt,
      ⟨by norm_num, by norm_num⟩⟩
  have hcost : 0 < contCostIndex (fun r ↦ r ^ 2) 1 (1 / 2) y u 1 := by
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 / 4 : ℝ) ≤ contStageCost (fun r ↦ r ^ 2) 1 (1 / 2) (y t) (u t) := fun t ht ↦ by
      have hyge : (1 / 2 : ℝ) ≤ y t := by simp only [y]; linarith [ht.1]
      rw [contStageCost_def, excessActivity_eq_sub_of_ge hyge]
      have hsq : 0 ≤ (y t - 1 / 2) ^ 2 := sq_nonneg _
      simp only [u]
      linarith
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) volume 0 1 := intervalIntegrable_const
    have hint2 : IntervalIntegrable
        (fun t ↦ contStageCost (fun r ↦ r ^ 2) 1 (1 / 2) (y t) (u t)) volume 0 1 := by
      have hcont : Continuous (fun t ↦ contStageCost (fun r ↦ r ^ 2) 1 (1 / 2) (y t) (u t)) := by
        simp only [contStageCost_def, excessActivity_def, y, u]
        fun_prop
      exact hcont.intervalIntegrable 0 1
    have hle := intervalIntegral.integral_mono_on (zero_le_one) hint1 hint2 hlow
    have hconst : ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) = 1 / 4 := by simp
    rw [contCostIndex_def]
    linarith
  have hg_conv : ConvexOn ℝ Set.univ g2d := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [g2d, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hsq : a * (x₁ 0 + x₁ 1) ^ 2 + b * (x₂ 0 + x₂ 1) ^ 2 -
        (a * (x₁ 0 + x₁ 1) + b * (x₂ 0 + x₂ 1)) ^ 2 =
        a * b * ((x₁ 0 + x₁ 1) - (x₂ 0 + x₂ 1)) ^ 2 := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      calc a * (x₁ 0 + x₁ 1) ^ 2 + b * (x₂ 0 + x₂ 1) ^ 2 -
            (a * (x₁ 0 + x₁ 1) + b * (x₂ 0 + x₂ 1)) ^ 2
          = a * (1 - a) * (x₁ 0 + x₁ 1) ^ 2 - 2 * a * b * ((x₁ 0 + x₁ 1) * (x₂ 0 + x₂ 1)) +
              b * (1 - b) * (x₂ 0 + x₂ 1) ^ 2 := by ring
        _ = a * b * (x₁ 0 + x₁ 1) ^ 2 - 2 * a * b * ((x₁ 0 + x₁ 1) * (x₂ 0 + x₂ 1)) +
              b * a * (x₂ 0 + x₂ 1) ^ 2 := by rw [ha1, hb1]
        _ = a * b * ((x₁ 0 + x₁ 1) - (x₂ 0 + x₂ 1)) ^ 2 := by ring
    have hcalc : a * (x₁ 0) + b * (x₂ 0) + (a * (x₁ 1) + b * (x₂ 1)) =
        a * (x₁ 0 + x₁ 1) + b * (x₂ 0 + x₂ 1) := by ring
    rw [hcalc]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x₁ 0 + x₁ 1) - (x₂ 0 + x₂ 1)))]
  have hh_conv : ConvexOn ℝ Set.univ h2d := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [h2d, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hsq0 : a * (x₁ 0) ^ 2 + b * (x₂ 0) ^ 2 - (a * x₁ 0 + b * x₂ 0) ^ 2 =
        a * b * (x₁ 0 - x₂ 0) ^ 2 := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      calc a * (x₁ 0) ^ 2 + b * (x₂ 0) ^ 2 - (a * x₁ 0 + b * x₂ 0) ^ 2
          = a * (1 - a) * (x₁ 0) ^ 2 - 2 * a * b * (x₁ 0 * x₂ 0) + b * (1 - b) * (x₂ 0) ^ 2 := by
            ring
        _ = a * b * (x₁ 0) ^ 2 - 2 * a * b * (x₁ 0 * x₂ 0) + b * a * (x₂ 0) ^ 2 := by
            rw [ha1, hb1]
        _ = a * b * (x₁ 0 - x₂ 0) ^ 2 := by ring
    have hsq1 : a * (x₁ 1) ^ 2 + b * (x₂ 1) ^ 2 - (a * x₁ 1 + b * x₂ 1) ^ 2 =
        a * b * (x₁ 1 - x₂ 1) ^ 2 := by
      have ha1 : 1 - a = b := by linarith
      have hb1 : 1 - b = a := by linarith
      calc a * (x₁ 1) ^ 2 + b * (x₂ 1) ^ 2 - (a * x₁ 1 + b * x₂ 1) ^ 2
          = a * (1 - a) * (x₁ 1) ^ 2 - 2 * a * b * (x₁ 1 * x₂ 1) + b * (1 - b) * (x₂ 1) ^ 2 := by
            ring
        _ = a * b * (x₁ 1) ^ 2 - 2 * a * b * (x₁ 1 * x₂ 1) + b * a * (x₂ 1) ^ 2 := by
            rw [ha1, hb1]
        _ = a * b * (x₁ 1 - x₂ 1) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ 0 - x₂ 0)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ 1 - x₂ 1))]
  have hcompK : IsCompact (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf2d_cont : Continuous f2d := by simp only [f2d]; fun_prop
  refine ⟨hsol, hadm, hcost, fun x ↦ by simp only [f2d, g2d, h2d]; ring, hg_conv, hh_conv,
    fun ε hε ↦ exists_icnnPair_approx_of_isCompact hcompK hf2d_cont.continuousOn hε⟩

end Witnesses

end Dynamics

end Papers.arxiv_2504_00618
