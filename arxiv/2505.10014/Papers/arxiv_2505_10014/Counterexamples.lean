module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2505_10014.BasicBathtub
public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.FlowCoordModels
public import Papers.arxiv_2505_10014.InverseCoordModels
public import Papers.arxiv_2505_10014.MonotoneSurface
public import Papers.arxiv_2505_10014.NModel
public import Papers.arxiv_2505_10014.VickreyModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intended-Domain Witnesses, FIFO Violation, and Source-Errata Counterexamples

This module provides explicit, closed-form smooth solutions of the generalized bathtub model under
standard Lean axioms that:
1. Jointly satisfy all standing and local hypotheses of Sections 2, 3.1, 3.2, and 4.1 on a
   non-constant-speed NFD-closed solution, including simultaneous non-vanishing of all three
   implicit-function Jacobians in Section 3.2;
2. Establish compiling genuine-carrier counterexamples to the three literal formula discrepancies
   logged in `README.md#formalization-notes` (Section 3.1.1 Eq. (13), Section 3.1.1 Eq. (16),
   and Section 4.2 Eqs. (25b)–(25d) & (27b)–(27d));
3. Demonstrate on an exact NFD-closed generalized bathtub solution that trips can violate the
   first-in-first-out (FIFO) principle and that $K(t, x)$ can fail to be monotone in time $t$ while
   the cumulative flow $N(t, x)$ remains strictly increasing in both $t$ and $x$.

## Main declarations

* `witnessNFD`, `witnessSpeed`, `witnessInflow`, `witnessActive`, `witnessInitDemand`,
  `witnessPhi`, `witness_activeTrips_eq`, `witness_isNFDClosed`, `witness_joint_satisfiability`:
  exact non-constant-speed smooth NFD-closed solution and joint hypothesis witness.
* `counterexample_eq13_zx_integral`: counterexample to literal $v(y)$ in Eq. (13) (line 291).
* `counterexample_eq16_K_zx_pde`: counterexample to the extra $1 / v(\tau(z))$ factor in Eq. (16)
  (`\label{K-z-x-model}`, line 308).
* `counterexample_sec42_basicBathtub_double_lambda0`: counterexample to the duplicated $\lambda(0)$
  term in Section 4.2 Eqs. (25b)–(25d) and Eqs. (27b)–(27d) (lines 433–435, 461–463).
* `fifo_violation_and_remTrips_nonmonotone`: exact NFD-closed solution exhibiting strict FIFO
  violation and temporal non-monotonicity of $K(t, x)$ alongside strict monotonicity of $N(t, x)$.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 1 (line 171) & Section 2.2 (line 276): `fifo_violation_and_remTrips_nonmonotone`.
  * Section 3.1.1, Eq. (13) (line 291) & Eq. (16) (`\label{K-z-x-model}`, line 308):
    `counterexample_eq13_zx_integral`, `counterexample_eq16_K_zx_pde`.
  * Section 3.2 (lines 355–396): `witness_joint_satisfiability`.
  * Section 4.2, Eqs. (25b)–(25d) & Eqs. (27b)–(27d) (lines 433–435, 461–463):
    `counterexample_sec42_basicBathtub_double_lambda0`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of the three compiled-source
discrepancies witnessed in `counterexample_eq13_zx_integral`, `counterexample_eq16_K_zx_pde`, and
`counterexample_sec42_basicBathtub_double_lambda0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2505_10014

section Helpers

private theorem integral_pos_of_pos_on_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ s ∈ Ioo a b, 0 < g s) :
    0 < ∫ s in a..b, g s := by
  have hle : a ≤ b := hab.le
  have hg_uIcc : ContinuousOn g [[a, b]] := by rwa [uIcc_of_le hle]
  have hint : IntervalIntegrable g volume a b := hg_uIcc.intervalIntegrable
  have ha_mem : a ∈ [[a, b]] := by rw [uIcc_of_le hle]; exact left_mem_Icc.mpr hle
  have hprim : ContinuousOn (fun u ↦ ∫ s in a..u, g s) [[a, b]] :=
    intervalIntegral.continuousOn_primitive_interval' hint ha_mem
  rw [uIcc_of_le hle] at hprim
  have hstrict : StrictMonoOn (fun u ↦ ∫ s in a..u, g s) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hprim fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hint_u : IntervalIntegrable g volume a u :=
      hint.mono_set ((uIcc_subset_Icc (left_mem_Icc.mpr hle) (Ioo_subset_Icc_self hu)).trans
        (by rw [uIcc_of_le hle]))
    have hmeas : StronglyMeasurableAtFilter g (𝓝 u) :=
      (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    rw [(intervalIntegral.integral_hasDerivAt_right hint_u hmeas
      (hg.continuousAt (Icc_mem_nhds hu.1 hu.2))).deriv]
    exact hpos u hu
  simpa using hstrict (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hab

private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  (hf.mul hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Pi.mul_apply f g s).symm)

private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  (hf.sub hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Pi.sub_apply f g s).symm)

end Helpers

/-! ### 1. Non-Constant-Speed Smooth NFD-Closed Generalized Bathtub Model Witness -/

section SmoothNFDWitness

/-- Greenshields-type strictly decreasing NFD speed-density function $V(\rho) = 3 - \rho$. -/
def witnessNFD (ρ : ℝ) : ℝ := 3 - ρ

/-- Non-constant network travel speed $v(t) = \frac{5}{2} - \frac{t}{2}$ of the smooth witness. -/
def witnessSpeed (t : ℝ) : ℝ := 5 / 2 - t / 2

/-- Smooth strictly positive entering flow rate $f(t) = \frac{7}{4} + t - \frac{t^2}{4}$. -/
def witnessInflow (t : ℝ) : ℝ := 7 / 4 + t - t ^ 2 / 4

/-- Exact active-trip trajectory $\lambda(t) = \frac{1}{2} + \frac{t}{2}$ of the smooth witness. -/
def witnessActive (t : ℝ) : ℝ := 1 / 2 + t / 2

/-- Initial cumulative travel demand $F_0(x) = \frac{1}{2}(1 - e^{-x})$ with $\lambda_0 = 1/2$ and
$B = 1$. -/
def witnessInitDemand : ℝ → ℝ := vickreyInitDemand (1 / 2) 1

/-- Time-independent exponential trip-distance distribution $\phi(t, x) = 1 - e^{-x}$. -/
def witnessPhi : ℝ → ℝ → ℝ := fun _ ↦ vickreyCDF 1

private theorem witnessInitDemand_def : witnessInitDemand = vickreyInitDemand (1 / 2) 1 := rfl

private theorem witnessPhi_def : witnessPhi = fun _ ↦ vickreyCDF 1 := rfl

private theorem continuous_witnessSpeed : Continuous witnessSpeed := by
  unfold witnessSpeed; fun_prop

private theorem continuous_witnessInflow : Continuous witnessInflow := by
  unfold witnessInflow; fun_prop

private theorem hasDerivAt_witnessQuad (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 5 / 2 * u - u ^ 2 / 4) (witnessSpeed s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 5 / 2 * u) (5 / 2) s := by
    simpa using (hasDerivAt_id' s).const_mul (5 / 2 : ℝ)
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (1 * s + s * 1) s :=
    (hasDerivAt_fun_mul (hasDerivAt_id' s) (hasDerivAt_id' s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ sq u)
  exact (hasDerivAt_fun_sub h1 (hsq.div_const 4)).congr_deriv (by simp [witnessSpeed]; ring)

private theorem contDiff_witnessInitDemand : ContDiff ℝ 1 witnessInitDemand := by
  have heq : witnessInitDemand = fun x : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.exp (-x / 1)) :=
    funext fun x ↦ by simp [witnessInitDemand_def, vickreyInitDemand_apply, vickreyCDF_apply]
  rw [heq]
  exact contDiff_const.mul (contDiff_const.sub (contDiff_id.neg.div_const 1).exp)

private theorem contDiff_witnessPhi : ContDiff ℝ 1 (Function.uncurry witnessPhi) := by
  have heq : Function.uncurry witnessPhi = fun p : ℝ × ℝ ↦ 1 - Real.exp (-p.2 / 1) :=
    funext fun ⟨_, y⟩ ↦ by simp [witnessPhi_def, vickreyCDF_apply]
  rw [heq]
  exact contDiff_const.sub (contDiff_snd.neg.div_const 1).exp

/-- Closed-form cumulative network travel distance $z(t) = \frac{5}{2}t - \frac{1}{4}t^2$ for
`witnessSpeed`. -/
theorem witness_networkTravelDist_eq (t : ℝ) :
    networkTravelDist witnessSpeed t = 5 / 2 * t - t ^ 2 / 4 := by
  rw [networkTravelDist_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_witnessQuad s)
      (continuous_witnessSpeed.intervalIntegrable 0 t)]
  ring

/-- Closed-form active-trip trajectory `activeTrips = witnessActive` for all $t \in \mathbb{R}$. -/
theorem witness_activeTrips_eq (t : ℝ) :
    activeTrips (1 / 2) witnessInitDemand witnessInflow witnessPhi witnessSpeed t =
      witnessActive t := by
  rw [witnessInitDemand_def, witnessPhi_def,
    vickrey_activeTrips_eq continuous_witnessInflow.continuousOn
      continuous_witnessSpeed.continuousOn]
  have hd : ∀ s ∈ [[0, t]],
      HasDerivAt (fun u : ℝ ↦ witnessActive u * Real.exp (5 / 2 * u - u ^ 2 / 4))
        (witnessInflow s * Real.exp (networkTravelDist witnessSpeed s / 1)) s := fun s _ ↦ by
    have hA : HasDerivAt witnessActive (1 / 2) s := by
      unfold witnessActive
      simpa using ((hasDerivAt_id s).div_const (2 : ℝ)).const_add (1 / 2 : ℝ)
    refine (hasDerivAt_fun_mul hA (hasDerivAt_witnessQuad s).exp).congr_deriv ?_
    rw [witness_networkTravelDist_eq, div_one]
    simp only [witnessActive, witnessSpeed, witnessInflow]
    ring
  have hint : IntervalIntegrable
      (fun s ↦ witnessInflow s * Real.exp (networkTravelDist witnessSpeed s / 1)) volume 0 t := by
    refine (continuous_witnessInflow.mul ?_).intervalIntegrable 0 t
    have hz_cont : Continuous (fun s : ℝ ↦ networkTravelDist witnessSpeed s / 1) := by
      simp_rw [witness_networkTravelDist_eq]; fun_prop
    exact Real.continuous_exp.comp hz_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, witness_networkTravelDist_eq]
  have hcancel :
      Real.exp (-(5 / 2 * t - t ^ 2 / 4) / 1) * Real.exp (5 / 2 * t - t ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]
    have h0 : -(5 / 2 * t - t ^ 2 / 4) / 1 + (5 / 2 * t - t ^ 2 / 4) = 0 := by ring
    rw [h0, Real.exp_zero]
  have hzero : witnessActive 0 * Real.exp (5 / 2 * 0 - 0 ^ 2 / 4) = 1 / 2 := by
    simp [witnessActive]
  rw [hzero]
  linear_combination witnessActive t * hcancel

/-- Closed-form cumulative flow $N(t, x) = F(t) - (\frac{1}{2} + \frac{t}{2}) e^{-x}$ for the
smooth NFD-closed witness. -/
theorem witness_cumulFlow_eq (t x : ℝ) :
    cumulFlow witnessInitDemand witnessInflow witnessPhi witnessSpeed t x =
      totalEntering (1 / 2) witnessInflow t - witnessActive t * Real.exp (-x) := by
  rw [witnessInitDemand_def, witnessPhi_def,
    vickrey_cumulFlow_eq continuous_witnessInflow.continuousOn
      continuous_witnessSpeed.continuousOn,
    ← witnessInitDemand_def, ← witnessPhi_def, witness_activeTrips_eq, div_one]

/-- Exact NFD speed-density closure $v(t) = V(\lambda(t) / 1)$ on any time set
$I \subseteq \mathbb{R}$. -/
theorem witness_isNFDClosed (I : Set ℝ) :
    IsNFDClosed witnessNFD 1 (1 / 2) witnessInitDemand witnessInflow witnessPhi witnessSpeed I := by
  intro t _
  rw [witness_activeTrips_eq]
  simp only [witnessSpeed, witnessNFD, witnessActive]
  ring

/-- Joint intended-domain satisfiability for the generalized bathtub model on $[0, 1]$: strictly
decreasing NFD, non-constant strictly positive speed, strictly positive inflow, normalized smooth
trip-distance distributions, exact NFD closure, planar $C^1$ cumulative-flow regularity, and
simultaneous non-vanishing of the spatial, temporal, and characteristic directional derivatives of
$N$ at $(1/2, 1)$. -/
theorem witness_joint_satisfiability :
    let N := cumulFlow witnessInitDemand witnessInflow witnessPhi witnessSpeed
    StrictAnti witnessNFD ∧
      witnessSpeed 0 ≠ witnessSpeed 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < witnessSpeed t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < witnessInflow t) ∧
      witnessInitDemand 0 = 0 ∧
      Tendsto witnessInitDemand atTop (𝓝 (1 / 2)) ∧
      (∀ t : ℝ, StrictMono (witnessPhi t) ∧ Tendsto (witnessPhi t) atTop (𝓝 1)) ∧
      IsNFDClosed witnessNFD 1 (1 / 2) witnessInitDemand witnessInflow witnessPhi
        witnessSpeed (Icc 0 1) ∧
      ContDiffOn ℝ 1 (Function.uncurry N) (Ioo 0 1 ×ˢ univ) ∧
      partialSnd (Function.uncurry N) (1 / 2, 1) ≠ 0 ∧
      partialFst (Function.uncurry N) (1 / 2, 1) ≠ 0 ∧
      partialFst (Function.uncurry N) (1 / 2, 1) -
        witnessSpeed (1 / 2) * partialSnd (Function.uncurry N) (1 / 2, 1) ≠ 0 := by
  intro N
  have hanti : StrictAnti witnessNFD := fun a b hab ↦ by
    simp only [witnessNFD]; linarith
  have hv_ne : witnessSpeed 0 ≠ witnessSpeed 1 := by unfold witnessSpeed; norm_num
  have hv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < witnessSpeed t := fun t ht ↦ by
    simp only [witnessSpeed]; linarith [ht.2]
  have hf_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < witnessInflow t := fun t ht ↦ by
    simp only [witnessInflow]; nlinarith [ht.1, ht.2]
  have hF₀_zero : witnessInitDemand 0 = 0 := by simp [witnessInitDemand_def]
  have hF₀_top : Tendsto witnessInitDemand atTop (𝓝 (1 / 2)) := by
    simpa [witnessInitDemand_def, vickreyInitDemand_def] using
      (tendsto_vickreyCDF_atTop zero_lt_one).const_mul (1 / 2 : ℝ)
  have hφ_props : ∀ t : ℝ, StrictMono (witnessPhi t) ∧ Tendsto (witnessPhi t) atTop (𝓝 1) :=
    fun _ ↦ ⟨strictMono_vickreyCDF zero_lt_one, tendsto_vickreyCDF_atTop zero_lt_one⟩
  have hN_cd : ContDiffOn ℝ 1 (Function.uncurry N) (Ioo 0 1 ×ˢ univ) :=
    contDiffOn_cumulFlow_of_contDiff zero_le_one contDiff_witnessInitDemand
      continuous_witnessInflow.continuousOn contDiff_witnessPhi
      continuous_witnessSpeed.continuousOn
  have hNx_d : HasDerivAt (N (1 / 2)) (witnessActive (1 / 2) * Real.exp (-1)) 1 := by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-1)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).neg.exp
    have hsub := hasDerivAt_fun_sub
      (hasDerivAt_const (1 : ℝ) (totalEntering (1 / 2) witnessInflow (1 / 2)))
      (hexp.const_mul (witnessActive (1 / 2)))
    refine (hsub.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ witness_cumulFlow_eq (1 / 2) y
  have hNt_d : HasDerivAt (fun s ↦ N s 1)
      (witnessInflow (1 / 2) - 1 / 2 * Real.exp (-1)) (1 / 2) := by
    have hdF := hasDerivAt_totalEntering (F₀_inf := 1 / 2) (t := 1 / 2) zero_le_one
      continuous_witnessInflow.continuousOn ⟨by norm_num, by norm_num⟩
    have hA : HasDerivAt witnessActive (1 / 2) (1 / 2) := by
      unfold witnessActive
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).div_const (2 : ℝ)).const_add (1 / 2 : ℝ)
    have hsub := hasDerivAt_fun_sub hdF (hA.mul_const (Real.exp (-1)))
    exact hsub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ witness_cumulFlow_eq s 1)
  have hNx_val : partialSnd (Function.uncurry N) (1 / 2, 1) = 3 / 4 * Real.exp (-1) := by
    rw [partialSnd_def]
    change deriv (N (1 / 2)) 1 = _
    rw [hNx_d.deriv]
    simp only [witnessActive]; ring
  have hNt_val :
      partialFst (Function.uncurry N) (1 / 2, 1) = 35 / 16 - 1 / 2 * Real.exp (-1) := by
    rw [partialFst_def]
    change deriv (fun s ↦ N s 1) (1 / 2) = _
    rw [hNt_d.deriv]
    simp only [witnessInflow]; ring
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hNx_ne : partialSnd (Function.uncurry N) (1 / 2, 1) ≠ 0 := by
    rw [hNx_val]; positivity
  have hNt_ne : partialFst (Function.uncurry N) (1 / 2, 1) ≠ 0 := by
    rw [hNt_val]; linarith
  have hchar_ne : partialFst (Function.uncurry N) (1 / 2, 1) -
      witnessSpeed (1 / 2) * partialSnd (Function.uncurry N) (1 / 2, 1) ≠ 0 := by
    rw [hNt_val, hNx_val]
    have hv12 : witnessSpeed (1 / 2) = 9 / 4 := by simp [witnessSpeed]; ring
    rw [hv12]
    have hpos : 0 < 35 / 16 * (1 - Real.exp (-1)) := mul_pos (by norm_num) (sub_pos.mpr hexp_lt)
    linarith
  exact ⟨hanti, hv_ne, hv_pos, hf_pos, hF₀_zero, hF₀_top, hφ_props,
    witness_isNFDClosed (Icc 0 1), hN_cd, hNx_ne, hNt_ne, hchar_ne⟩

end SmoothNFDWitness

/-! ### 2. Compiling Counterexamples to Source Formula Discrepancies -/

section SourceErrataCounterexamples

/-- On the smooth non-constant-speed NFD-closed generalized bathtub solution at $z_0 = z(1) = 9/4$
and $x = 1$, `witnessSpeed y` is strictly positive on $[0, z_0]$, yet dividing the $(z, x)$
integrand by $v(y)$ instead of $v(\tau(y))$ strictly over-estimates $N(\tau(z_0), 1)$. -/
theorem counterexample_eq13_zx_integral :
    let z₀ := networkTravelDist witnessSpeed 1
    (∀ y ∈ Icc 0 z₀, 0 < witnessSpeed y) ∧
      cumulFlowZX witnessInitDemand witnessInflow witnessPhi witnessSpeed 1 z₀ 1 <
        witnessInitDemand (1 + z₀) +
          ∫ y in (0 : ℝ)..z₀,
            enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y) /
              witnessSpeed y ∧
      cumulFlowZX witnessInitDemand witnessInflow witnessPhi witnessSpeed 1 z₀ 1 ≠
        witnessInitDemand (1 + z₀) +
          ∫ y in (0 : ℝ)..z₀,
            enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y) /
              witnessSpeed y := by
  intro z₀
  have hz₀_val : z₀ = 9 / 4 := by
    change networkTravelDist witnessSpeed 1 = 9 / 4
    rw [witness_networkTravelDist_eq]; ring
  have hv_pos_z : ∀ y ∈ Icc 0 z₀, 0 < witnessSpeed y := fun y hy ↦ by
    rw [hz₀_val] at hy
    simp only [witnessSpeed]; linarith [hy.2]
  have hv_cont : ContinuousOn witnessSpeed (Icc 0 1) := continuous_witnessSpeed.continuousOn
  have hv_pos_1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < witnessSpeed s := fun s hs ↦ by
    simp only [witnessSpeed]; linarith [hs.2]
  have hz₀_mem : z₀ ∈ Icc 0 (networkTravelDist witnessSpeed 1) :=
    ⟨by linarith [hz₀_val], le_rfl⟩
  have htrue := cumulFlowZX_eq_integral witnessInitDemand witnessInflow witnessPhi
    zero_le_one hv_cont hv_pos_1 hz₀_mem (x := 1)
  set g₁ : ℝ → ℝ := fun y ↦
    enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y) /
      witnessSpeed (travelTime witnessSpeed 1 y)
  set g₂ : ℝ → ℝ := fun y ↦
    enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y) /
      witnessSpeed y
  have hτ_cont : ContinuousOn (travelTime witnessSpeed 1) (Icc 0 z₀) :=
    continuousOn_travelTime zero_le_one hv_cont hv_pos_1
  have hnum_cont : ContinuousOn
      (fun y ↦ enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y))
      (Icc 0 z₀) := by
    have heq : (fun y ↦
        enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 y) (1 + z₀ - y)) =
        fun y ↦ witnessInflow (travelTime witnessSpeed 1 y) *
          (1 - Real.exp (-(1 + z₀ - y) / 1)) :=
      funext fun y ↦ by simp [enteringRate_apply, witnessPhi_def, vickreyCDF_apply]
    rw [heq]
    refine (continuous_witnessInflow.comp_continuousOn hτ_cont).mul ?_
    exact (by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.exp (-(1 + z₀ - y) / 1)).continuousOn
  have hg₁_cont : ContinuousOn g₁ (Icc 0 z₀) :=
    hnum_cont.div (continuous_witnessSpeed.comp_continuousOn hτ_cont) fun y hy ↦ by
      have ht := travelTime_mem_Icc zero_le_one hv_cont hv_pos_1 hy
      simp only [witnessSpeed]; linarith [ht.2]
  have hg₂_cont : ContinuousOn g₂ (Icc 0 z₀) :=
    hnum_cont.div continuous_witnessSpeed.continuousOn fun y hy ↦ (hv_pos_z y hy).ne'
  have hdiff_pos : ∀ y ∈ Ioo 0 z₀, 0 < g₂ y - g₁ y := fun y hy ↦ by
    have hs_mem : travelTime witnessSpeed 1 y ∈ Ioo 0 1 :=
      travelTime_mem_Ioo zero_le_one hv_cont hv_pos_1 hy
    have hzy : networkTravelDist witnessSpeed (travelTime witnessSpeed 1 y) = y :=
      networkTravelDist_travelTime_eq zero_le_one hv_cont hv_pos_1 (Ioo_subset_Icc_self hy)
    rw [witness_networkTravelDist_eq] at hzy
    set s := travelTime witnessSpeed 1 y
    have hs_lt_y : s < y := by nlinarith [hs_mem.1, hs_mem.2, hzy]
    have hvy_pos : 0 < witnessSpeed y := hv_pos_z y (Ioo_subset_Icc_self hy)
    have hvy_lt : witnessSpeed y < witnessSpeed s := by
      simp only [witnessSpeed]; linarith
    have hf_pos : 0 < witnessInflow s := by
      simp only [witnessInflow]; nlinarith [hs_mem.1, hs_mem.2]
    have hφ_pos : 0 < witnessPhi s (1 + z₀ - y) := by
      have harg : 0 < 1 + z₀ - y := by linarith [hy.2]
      have h0 : witnessPhi s 0 = 0 := by simp [witnessPhi_def]
      rw [← h0]
      exact strictMono_vickreyCDF zero_lt_one harg
    have hnum_pos : 0 < enteringRate witnessInflow witnessPhi s (1 + z₀ - y) :=
      mul_pos hf_pos hφ_pos
    have hdiv_lt : enteringRate witnessInflow witnessPhi s (1 + z₀ - y) / witnessSpeed s <
        enteringRate witnessInflow witnessPhi s (1 + z₀ - y) / witnessSpeed y :=
      div_lt_div_of_pos_left hnum_pos hvy_pos hvy_lt
    exact sub_pos.mpr hdiv_lt
  have hint_pos : 0 < ∫ y in (0 : ℝ)..z₀, (g₂ y - g₁ y) :=
    integral_pos_of_pos_on_Ioo (g := fun y ↦ g₂ y - g₁ y) (by linarith [hz₀_val])
      (hg₂_cont.sub hg₁_cont) hdiff_pos
  have hle : (0 : ℝ) ≤ z₀ := by linarith [hz₀_val]
  rw [intervalIntegral.integral_sub (hg₂_cont.intervalIntegrable_of_Icc hle)
    (hg₁_cont.intervalIntegrable_of_Icc hle)] at hint_pos
  have hlt : cumulFlowZX witnessInitDemand witnessInflow witnessPhi witnessSpeed 1 z₀ 1 <
      witnessInitDemand (1 + z₀) + ∫ y in (0 : ℝ)..z₀, g₂ y := by
    rw [htrue]; linarith
  exact ⟨hv_pos_z, hlt, hlt.ne⟩

/-- On the smooth non-constant-speed NFD-closed generalized bathtub solution at
$z_0 = z(1/2) \in (0, z(1))$ and $x = 1$, $v(\tau(z_0)) = 9/4 > 0$ and
$\partial_z [F(\tau(z_0)) - F(\tau(z_0), 1)] > 0$, so multiplying the right-hand side of the
$(z, x)$ $K$-model PDE by an extra factor $1 / v(\tau(z_0))$ fails. -/
theorem counterexample_eq16_K_zx_pde :
    let z₀ := networkTravelDist witnessSpeed (1 / 2)
    z₀ ∈ Ioo 0 (networkTravelDist witnessSpeed 1) ∧
      0 < witnessSpeed (travelTime witnessSpeed 1 z₀) ∧
      partialFst
          (Function.uncurry
            (remTripsZX (1 / 2) witnessInitDemand witnessInflow witnessPhi witnessSpeed 1))
          (z₀, 1) -
        partialSnd
          (Function.uncurry
            (remTripsZX (1 / 2) witnessInitDemand witnessInflow witnessPhi witnessSpeed 1))
          (z₀, 1) ≠
        (1 / witnessSpeed (travelTime witnessSpeed 1 z₀)) *
          partialFst
            (Function.uncurry fun y w ↦
              totalEntering (1 / 2) witnessInflow (travelTime witnessSpeed 1 y) -
                cumulDemand witnessInitDemand witnessInflow witnessPhi
                  (travelTime witnessSpeed 1 y) w)
            (z₀, 1) := by
  intro z₀
  have hz₀_val : z₀ = 19 / 16 := by
    change networkTravelDist witnessSpeed (1 / 2) = 19 / 16
    rw [witness_networkTravelDist_eq]; ring
  have hz1_val : networkTravelDist witnessSpeed 1 = 9 / 4 := by
    rw [witness_networkTravelDist_eq]; ring
  have hz₀_mem : z₀ ∈ Ioo 0 (networkTravelDist witnessSpeed 1) := by
    rw [hz₀_val, hz1_val]; constructor <;> norm_num
  have hv_cont : ContinuousOn witnessSpeed (Icc 0 1) := continuous_witnessSpeed.continuousOn
  have hv_pos_1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < witnessSpeed s := fun s hs ↦ by
    simp only [witnessSpeed]; linarith [hs.2]
  have hτ_eq : travelTime witnessSpeed 1 z₀ = 1 / 2 :=
    travelTime_networkTravelDist_eq zero_le_one hv_cont hv_pos_1 ⟨by norm_num, by norm_num⟩
  have hv_z₀ : witnessSpeed (travelTime witnessSpeed 1 z₀) = 9 / 4 := by
    rw [hτ_eq]; simp only [witnessSpeed]; ring
  have hφ_on : ContDiffOn ℝ 1 (Function.uncurry witnessPhi) univ := contDiff_witnessPhi.contDiffOn
  have hφx_cont : ContinuousOn (partialSnd (Function.uncurry witnessPhi)) (Icc 0 1 ×ˢ univ) :=
    (contDiffOn_zero.mp (hφ_on.partialSnd isOpen_univ)).mono (subset_univ _)
  have hpde := pde_K_zx_model (F₀_inf := 1 / 2) zero_le_one hv_cont hv_pos_1 hz₀_mem
    ((contDiff_witnessInitDemand.differentiable one_ne_zero) (1 + z₀))
    continuous_witnessInflow.continuousOn contDiff_witnessPhi.continuous.continuousOn hφx_cont
    (fun s _ y ↦ hφ_on.differentiableAt_snd isOpen_univ le_rfl (p := (s, y)) trivial)
  set rhs := partialFst
    (Function.uncurry fun y w ↦
      totalEntering (1 / 2) witnessInflow (travelTime witnessSpeed 1 y) -
        cumulDemand witnessInitDemand witnessInflow witnessPhi (travelTime witnessSpeed 1 y) w)
    (z₀, 1)
  have ht12 : travelTime witnessSpeed 1 z₀ ∈ Ioo (0 : ℝ) 1 := by
    rw [hτ_eq]; constructor <;> norm_num
  have hd_tot := (hasDerivAt_totalEntering (F₀_inf := 1 / 2) zero_le_one
    continuous_witnessInflow.continuousOn ht12).comp z₀
    (hasDerivAt_travelTime zero_le_one hv_cont hv_pos_1 hz₀_mem)
  have hfφ_cont : ContinuousOn (fun s ↦ enteringRate witnessInflow witnessPhi s 1) (Icc 0 1) := by
    have heq : (fun s ↦ enteringRate witnessInflow witnessPhi s 1) =
        fun s ↦ witnessInflow s * vickreyCDF 1 1 := funext fun _ ↦ rfl
    rw [heq]
    exact continuous_witnessInflow.continuousOn.mul continuousOn_const
  have hd_dem := (hasDerivAt_cumulDemand (F₀ := witnessInitDemand) zero_le_one hfφ_cont ht12).comp
    z₀ (hasDerivAt_travelTime zero_le_one hv_cont hv_pos_1 hz₀_mem)
  have hrhs_d : HasDerivAt (fun y ↦
      totalEntering (1 / 2) witnessInflow (travelTime witnessSpeed 1 y) -
        cumulDemand witnessInitDemand witnessInflow witnessPhi (travelTime witnessSpeed 1 y) 1)
      (witnessInflow (travelTime witnessSpeed 1 z₀) *
          (witnessSpeed (travelTime witnessSpeed 1 z₀))⁻¹ -
        enteringRate witnessInflow witnessPhi (travelTime witnessSpeed 1 z₀) 1 *
          (witnessSpeed (travelTime witnessSpeed 1 z₀))⁻¹) z₀ :=
    hasDerivAt_fun_sub hd_tot hd_dem
  have hrhs_pos : 0 < rhs := by
    have hrhs_eq : rhs = deriv (fun y ↦
        totalEntering (1 / 2) witnessInflow (travelTime witnessSpeed 1 y) -
          cumulDemand witnessInitDemand witnessInflow witnessPhi
            (travelTime witnessSpeed 1 y) 1) z₀ := rfl
    rw [hrhs_eq, hrhs_d.deriv, hτ_eq]
    have hval : witnessInflow (1 / 2) * (witnessSpeed (1 / 2))⁻¹ -
        enteringRate witnessInflow witnessPhi (1 / 2) 1 * (witnessSpeed (1 / 2))⁻¹ =
        35 / 36 * Real.exp (-1) := by
      simp only [witnessInflow, witnessSpeed, enteringRate_apply, witnessPhi_def, vickreyCDF_apply,
        div_one]
      ring
    rw [hval]
    positivity
  refine ⟨hz₀_mem, by rw [hv_z₀]; norm_num, ?_⟩
  rw [hpde, hv_z₀]
  linarith

/-- Initial cumulative travel demand $F_0(y) = \max(0, \min(1, y))$ on $[0, 1]$ for the basic
bathtub counterexample ($\tilde B = 1$, $F_{0,\infty} = 1$). -/
def basicCounterInitDemand (y : ℝ) : ℝ := max 0 (min 1 y)

/-- On an exact NFD-closed basic bathtub solution ($\tilde B = 1$, $L = 1$, $T = 2$,
$V(\rho) = 2 - \rho$, $F_{0,\infty} = \lambda(0) = 1$, $f = 1$, $v = 1$),
$F(t) = F(0) + \int_0^t f(s)\,\mathrm{d}s$ already includes $\lambda(0) = F(0) = 1$, so adding an
extra $\lambda(0)$ term to $F(\tau(\cdot))$ or to $F(\cdot) - G(\cdot)$ fails in both $(t, x)$ and
$(z, x)$ coordinates at $t = z_0 = 3/2 > \tilde B$, $x = 1/2 \in [0, \tilde B]$ (and also at
$t = 1/2 \le \tilde B$ for active trips). -/
theorem counterexample_sec42_basicBathtub_double_lambda0 :
    let F₀ := basicCounterInitDemand
    let f : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ → ℝ := fun _ ↦ basicBathtubPct 1
    let v : ℝ → ℝ := fun _ ↦ 1
    let V : ℝ → ℝ := fun ρ ↦ 2 - ρ
    StrictAnti V ∧
      F₀ 0 = 0 ∧
      Monotone F₀ ∧
      ContDiffOn ℝ 1 F₀ (Ioo 0 1) ∧
      (∀ y, 1 ≤ y → F₀ y = 1) ∧
      IsNFDClosed V 1 1 F₀ f φ v (Icc 0 2) ∧
      (1 : ℝ) < 1 / 2 + networkTravelDist v (3 / 2) ∧
      cumulFlow F₀ f φ v (3 / 2) (1 / 2) ≠
        activeTrips 1 F₀ f φ v 0 +
          totalEntering 1 f (travelTime v 2 (1 / 2 + networkTravelDist v (3 / 2) - 1)) ∧
      completedTrips F₀ f φ v (3 / 2) ≠
        activeTrips 1 F₀ f φ v 0 +
          totalEntering 1 f (travelTime v 2 (networkTravelDist v (3 / 2) - 1)) ∧
      activeTrips 1 F₀ f φ v (3 / 2) ≠
        activeTrips 1 F₀ f φ v 0 + totalEntering 1 f (3 / 2) - completedTrips F₀ f φ v (3 / 2) ∧
      activeTrips 1 F₀ f φ v (1 / 2) ≠
        activeTrips 1 F₀ f φ v 0 + totalEntering 1 f (1 / 2) - completedTrips F₀ f φ v (1 / 2) ∧
      cumulFlow F₀ f φ v (travelTime v 2 (3 / 2)) (1 / 2) ≠
        activeTrips 1 F₀ f φ v 0 + totalEntering 1 f (travelTime v 2 (1 / 2 + 3 / 2 - 1)) ∧
      completedTrips F₀ f φ v (travelTime v 2 (3 / 2)) ≠
        activeTrips 1 F₀ f φ v 0 + totalEntering 1 f (travelTime v 2 (3 / 2 - 1)) := by
  intro F₀ f φ v V
  have hanti : StrictAnti V := fun a b hab ↦ by simp only [V]; linarith
  have hF₀_zero : F₀ 0 = 0 := by simp [F₀, basicCounterInitDemand]
  have hF₀_mono : Monotone F₀ := fun a b hab ↦
    max_le_max le_rfl (min_le_min le_rfl hab)
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ioo 0 1) := by
    refine contDiffOn_id.congr fun y hy ↦ ?_
    simp [F₀, basicCounterInitDemand, min_eq_right hy.2.le, max_eq_right hy.1.le]
  have hF₀_ge : ∀ y, 1 ≤ y → F₀ y = 1 := fun y hy ↦ by
    simp [F₀, basicCounterInitDemand, min_eq_left hy]
  have hz_eq : ∀ t : ℝ, networkTravelDist v t = t := fun t ↦ by
    simp [networkTravelDist_apply, v]
  have htot_eq : ∀ t : ℝ, totalEntering 1 f t = 1 + t := fun t ↦ by
    simp [totalEntering_apply, f]
  have hv_cont : ContinuousOn v (Icc 0 2) := continuousOn_const
  have hf_cont : ContinuousOn f (Icc 0 2) := continuousOn_const
  have hv_pos : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < v s := fun _ _ ↦ zero_lt_one
  have hτ_eq : ∀ y ∈ Icc (0 : ℝ) 2, travelTime v 2 y = y := fun y hy ↦ by
    simpa [hz_eq] using travelTime_networkTravelDist_eq (by norm_num : (0 : ℝ) ≤ 2) hv_cont
      hv_pos hy
  have hact_eq : ∀ t ∈ Icc (0 : ℝ) 2, activeTrips 1 F₀ f φ v t = 1 := fun t ht ↦ by
    rw [basicBathtub_activeTrips_eq zero_lt_one hf_cont hv_cont hv_pos hF₀_ge ht,
      htot_eq t, hz_eq t]
    split_ifs with hle
    · have hF₀_t : F₀ t = t := by
        simp [F₀, basicCounterInitDemand, min_eq_right hle, max_eq_right ht.1]
      linarith
    · push Not at hle
      rw [hτ_eq (t - 1) ⟨by linarith, by linarith [ht.2]⟩, htot_eq (t - 1)]
      ring
  have hnfd : IsNFDClosed V 1 1 F₀ f φ v (Icc 0 2) := fun t ht ↦ by
    rw [hact_eq t ht]; norm_num [v, V]
  have hlam0 : activeTrips 1 F₀ f φ v 0 = 1 := by simp [hF₀_zero]
  have hN32 : cumulFlow F₀ f φ v (3 / 2) (1 / 2) = 2 := by
    rw [basicBathtub_cumulFlow_eq hf_cont hv_cont hv_pos hF₀_ge ⟨by norm_num, by norm_num⟩
      (by norm_num), hz_eq]
    have hnot : ¬ ((1 / 2 : ℝ) + 3 / 2 ≤ 1) := by norm_num
    simp only [hnot, ↓reduceIte]
    rw [show (1 / 2 : ℝ) + 3 / 2 - 1 = 1 by ring, hτ_eq 1 ⟨by norm_num, by norm_num⟩, htot_eq 1]
    norm_num
  have hG32 : completedTrips F₀ f φ v (3 / 2) = 3 / 2 := by
    rw [basicBathtub_completedTrips_eq zero_lt_one hf_cont hv_cont hv_pos hF₀_ge
      ⟨by norm_num, by norm_num⟩, hz_eq]
    have hnot : ¬ ((3 / 2 : ℝ) ≤ 1) := by norm_num
    simp only [hnot, ↓reduceIte]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, hτ_eq (1 / 2) ⟨by norm_num, by norm_num⟩,
      htot_eq (1 / 2)]
    norm_num
  have hG12 : completedTrips F₀ f φ v (1 / 2) = 1 / 2 := by
    rw [basicBathtub_completedTrips_eq zero_lt_one hf_cont hv_cont hv_pos hF₀_ge
      ⟨by norm_num, by norm_num⟩, hz_eq]
    have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
    simp only [hle, ↓reduceIte, F₀, basicCounterInitDemand]
    norm_num
  refine ⟨hanti, hF₀_zero, hF₀_mono, hF₀_c1, hF₀_ge, hnfd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz_eq]; norm_num
  · rw [hN32, hlam0, hz_eq, show (1 / 2 : ℝ) + 3 / 2 - 1 = 1 by ring,
      hτ_eq 1 ⟨by norm_num, by norm_num⟩, htot_eq 1]; norm_num
  · rw [hG32, hlam0, hz_eq, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
      hτ_eq (1 / 2) ⟨by norm_num, by norm_num⟩, htot_eq (1 / 2)]; norm_num
  · rw [hact_eq (3 / 2) ⟨by norm_num, by norm_num⟩, hlam0, htot_eq (3 / 2), hG32]; norm_num
  · rw [hact_eq (1 / 2) ⟨by norm_num, by norm_num⟩, hlam0, htot_eq (1 / 2), hG12]; norm_num
  · rw [hτ_eq (3 / 2) ⟨by norm_num, by norm_num⟩, hN32, hlam0,
      show (1 / 2 : ℝ) + 3 / 2 - 1 = 1 by ring, hτ_eq 1 ⟨by norm_num, by norm_num⟩, htot_eq 1]
    norm_num
  · rw [hτ_eq (3 / 2) ⟨by norm_num, by norm_num⟩, hG32, hlam0,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, hτ_eq (1 / 2) ⟨by norm_num, by norm_num⟩,
      htot_eq (1 / 2)]
    norm_num

end SourceErrataCounterexamples

/-! ### 3. FIFO Violation and Non-Monotonicity of $K(t, x)$ vs. Monotonicity of $N(t, x)$ -/

section FIFOViolationAndNonMonotonicity

/-- Active-trip profile $\lambda(t) = t e^{-2t}$ rising from $0$ to a peak at $t = 1/2$ and then
decaying on $[1/2, 2]$. -/
def humpActive (t : ℝ) : ℝ := t * Real.exp (-2 * t)

/-- Network travel speed $v(t) = 2 - t e^{-2t}$ under NFD $V(\rho) = 2 - \rho$ ($L = 1$). -/
def humpSpeed (t : ℝ) : ℝ := 2 - humpActive t

/-- Entering flow rate $f(t) = (1 + 2t - 2t^2 e^{-2t}) e^{-2t}$ realizing `humpActive` on $[0, 2]$
in Vickrey's bathtub model with $B = 1/2$. -/
def humpInflow (t : ℝ) : ℝ := (1 + 2 * t - 2 * t ^ 2 * Real.exp (-2 * t)) * Real.exp (-2 * t)

private theorem continuous_humpActive : Continuous humpActive := by
  unfold humpActive; fun_prop

private theorem continuous_humpSpeed : Continuous humpSpeed := by
  unfold humpSpeed; exact continuous_const.sub continuous_humpActive

private theorem continuous_humpInflow : Continuous humpInflow := by
  unfold humpInflow; fun_prop

private theorem humpActive_lt_half (t : ℝ) : humpActive t < 1 / 2 := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : (2 * t) * Real.exp (-2 * t) < Real.exp (2 * t) * Real.exp (-2 * t) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-2 * t))
  have hcancel : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add]
    have hz : 2 * t + -2 * t = 0 := by ring
    rw [hz, Real.exp_zero]
  rw [hcancel] at h2
  simp only [humpActive]; linarith

/-- Closed-form active trips `activeTrips = humpActive` on $\mathbb{R}$ for $B = 1/2$,
$\lambda_0 = 0$. -/
theorem hump_activeTrips_eq (t : ℝ) :
    activeTrips 0 (vickreyInitDemand 0 (1 / 2)) humpInflow (fun _ ↦ vickreyCDF (1 / 2))
      humpSpeed t = humpActive t := by
  rw [vickrey_activeTrips_eq continuous_humpInflow.continuousOn continuous_humpSpeed.continuousOn]
  have hd : ∀ s ∈ [[0, t]],
      HasDerivAt (fun u : ℝ ↦ humpActive u * Real.exp (networkTravelDist humpSpeed u / (1 / 2)))
        (humpInflow s * Real.exp (networkTravelDist humpSpeed s / (1 / 2))) s := fun s _ ↦ by
    have hA : HasDerivAt humpActive ((1 - 2 * s) * Real.exp (-2 * s)) s := by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (Real.exp (-2 * s) * (-2)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
      exact (hasDerivAt_fun_mul (hasDerivAt_id s) hexp).congr_deriv (by simp only [id_eq]; ring)
    have hz_d : HasDerivAt (networkTravelDist humpSpeed) (humpSpeed s) s := by
      simpa [networkTravelDist_def] using
        intervalIntegral.integral_hasDerivAt_right
          (continuous_humpSpeed.intervalIntegrable 0 s)
          (continuous_humpSpeed.stronglyMeasurableAtFilter volume (𝓝 s))
          continuous_humpSpeed.continuousAt
    have hE := (hz_d.div_const (1 / 2 : ℝ)).exp
    refine (hasDerivAt_fun_mul hA hE).congr_deriv ?_
    simp only [humpInflow, humpSpeed, humpActive]
    ring
  have hz_cont : Continuous (networkTravelDist humpSpeed) := by
    rw [networkTravelDist_def]
    exact intervalIntegral.continuous_primitive
      (fun a b ↦ continuous_humpSpeed.intervalIntegrable a b) 0
  have hint : IntervalIntegrable
      (fun s ↦ humpInflow s * Real.exp (networkTravelDist humpSpeed s / (1 / 2))) volume 0 t :=
    (continuous_humpInflow.mul
      (Real.continuous_exp.comp (hz_cont.div_const (1 / 2)))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h0 : humpActive 0 * Real.exp (networkTravelDist humpSpeed 0 / (1 / 2)) = 0 := by
    simp [humpActive]
  have hcancel :
      Real.exp (-networkTravelDist humpSpeed t / (1 / 2)) *
        Real.exp (networkTravelDist humpSpeed t / (1 / 2)) = 1 := by
    rw [← Real.exp_add]
    have hz0 : -networkTravelDist humpSpeed t / (1 / 2) +
        networkTravelDist humpSpeed t / (1 / 2) = 0 := by ring
    rw [hz0, Real.exp_zero]
  rw [h0, zero_mul, zero_add, sub_zero]
  linear_combination humpActive t * hcancel

/-- On the exact smooth NFD-closed generalized bathtub solution (`B = 1/2`, `L = 1`, `T = 2`,
`V(ρ) = 2 - ρ`, `lam₀ = 0`), inflow and speed are strictly positive on $[0, 2]$, yet:
1. **FIFO is violated**: Trip B entering at $t_2 = 1/2 > 0 = t_1$ with length $x_2 = 1/2 > 0$
   completes strictly earlier (`pointExitTime`) than Trip A entering at $t_1 = 0$ with length
   $x_1 = 2 > 0$;
2. **$K(t, x)$ is neither monotone nor antitone in time**: for every $x \in \mathbb{R}$,
   $K(0, x) < K(1/2, x)$ and $K(2, x) < K(1/2, x)$;
3. **$N(t, x)$ is strictly monotone**: strictly increasing in $x$ on $\mathbb{R}$ for every
   $t \in (0, 2]$ and strictly increasing in $t$ on $[0, 2]$ for every $x > 0$. -/
theorem fifo_violation_and_remTrips_nonmonotone :
    let F₀ := vickreyInitDemand 0 (1 / 2)
    let φ : ℝ → ℝ → ℝ := fun _ ↦ vickreyCDF (1 / 2)
    let V : ℝ → ℝ := fun ρ ↦ 2 - ρ
    IsNFDClosed V 1 0 F₀ humpInflow φ humpSpeed (Icc 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, 0 < humpInflow t ∧ 3 / 2 < humpSpeed t) ∧
      charDist humpSpeed 0 2 ∈ Icc 0 (networkTravelDist humpSpeed 2) ∧
      charDist humpSpeed (1 / 2) (1 / 2) ∈ Icc 0 (networkTravelDist humpSpeed 2) ∧
      pointExitTime humpSpeed 2 (1 / 2) (1 / 2) < pointExitTime humpSpeed 2 0 2 ∧
      (∀ x : ℝ,
        ¬ MonotoneOn (fun t ↦ remTrips 0 F₀ humpInflow φ humpSpeed t x) (Icc 0 2) ∧
          ¬ AntitoneOn (fun t ↦ remTrips 0 F₀ humpInflow φ humpSpeed t x) (Icc 0 2)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 2, StrictMono (cumulFlow F₀ humpInflow φ humpSpeed t)) ∧
      (∀ x > 0, StrictMonoOn (fun t ↦ cumulFlow F₀ humpInflow φ humpSpeed t x) (Icc 0 2)) := by
  intro F₀ φ V
  have hbounds : ∀ t ∈ Icc (0 : ℝ) 2, 0 < humpInflow t ∧ 3 / 2 < humpSpeed t := fun t ht ↦ by
    have hlt := humpActive_lt_half t
    have hv : 3 / 2 < humpSpeed t := by simp only [humpSpeed]; linarith
    have hf : 0 < humpInflow t := by
      have ht_mul : t * humpActive t ≤ t * (1 / 2) :=
        mul_le_mul_of_nonneg_left hlt.le ht.1
      have hfactor : 1 ≤ 1 + 2 * t - 2 * t ^ 2 * Real.exp (-2 * t) := by
        simp only [humpActive] at ht_mul; nlinarith [ht.1]
      exact mul_pos (lt_of_lt_of_le zero_lt_one hfactor) (Real.exp_pos (-2 * t))
    exact ⟨hf, hv⟩
  have hnfd : IsNFDClosed V 1 0 F₀ humpInflow φ humpSpeed (Icc 0 2) := fun t _ ↦ by
    rw [hump_activeTrips_eq, div_one]; rfl
  have hv_cont : ContinuousOn humpSpeed (Icc 0 2) := continuous_humpSpeed.continuousOn
  have hv_pos : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < humpSpeed s := fun s hs ↦
    by linarith [(hbounds s (Ioo_subset_Icc_self hs)).2]
  have hz2_gt : 3 < networkTravelDist humpSpeed 2 := by
    have hd_pos : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < humpSpeed s - 3 / 2 := fun s hs ↦
      sub_pos.mpr (hbounds s (Ioo_subset_Icc_self hs)).2
    have hint := integral_pos_of_pos_on_Ioo (a := 0) (b := 2) (g := fun s ↦ humpSpeed s - 3 / 2)
      (by norm_num) (hv_cont.sub continuousOn_const) hd_pos
    rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const] at hint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [networkTravelDist_apply]; linarith
  have hz12_lt : networkTravelDist humpSpeed (1 / 2) < 1 := by
    have hd_pos : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < 2 - humpSpeed s := fun s hs ↦ by
      simp only [humpSpeed, humpActive]
      have hp : 0 < s * Real.exp (-2 * s) := mul_pos hs.1 (Real.exp_pos _)
      linarith
    have hv_cont_half : ContinuousOn humpSpeed (Icc 0 (1 / 2)) :=
      hv_cont.mono (Icc_subset_Icc_right (by norm_num))
    have hint := integral_pos_of_pos_on_Ioo (a := 0) (b := 1 / 2) (g := fun s ↦ 2 - humpSpeed s)
      (by norm_num) (continuousOn_const.sub hv_cont_half) hd_pos
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hv_cont_half.intervalIntegrable_of_Icc (by norm_num))] at hint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    rw [networkTravelDist_apply]; linarith
  have hz12_nonneg : 0 ≤ networkTravelDist humpSpeed (1 / 2) := by
    simpa using (strictMonoOn_networkTravelDist (by norm_num : (0 : ℝ) ≤ 2) hv_cont
      hv_pos).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hθA_mem : charDist humpSpeed 0 2 ∈ Icc 0 (networkTravelDist humpSpeed 2) := by
    rw [charDist_zero_time]; exact ⟨by norm_num, by linarith⟩
  have hθB_mem : charDist humpSpeed (1 / 2) (1 / 2) ∈ Icc 0 (networkTravelDist humpSpeed 2) := by
    rw [charDist_apply]; exact ⟨by linarith, by linarith⟩
  have hexit_lt : pointExitTime humpSpeed 2 (1 / 2) (1 / 2) < pointExitTime humpSpeed 2 0 2 := by
    rw [pointExitTime_apply, pointExitTime_apply]
    refine strictMonoOn_travelTime (by norm_num : (0 : ℝ) ≤ 2) hv_cont hv_pos hθB_mem hθA_mem ?_
    rw [charDist_apply, charDist_zero_time]; linarith
  have hK_nonmono : ∀ x : ℝ,
      ¬ MonotoneOn (fun t ↦ remTrips 0 F₀ humpInflow φ humpSpeed t x) (Icc 0 2) ∧
        ¬ AntitoneOn (fun t ↦ remTrips 0 F₀ humpInflow φ humpSpeed t x) (Icc 0 2) := fun x ↦ by
    have hK_eq : ∀ t : ℝ, remTrips 0 F₀ humpInflow φ humpSpeed t x =
        humpActive t * Real.exp (-x / (1 / 2)) := fun t ↦ by
      rw [vickrey_remTrips_eq continuous_humpInflow.continuousOn
        continuous_humpSpeed.continuousOn, hump_activeTrips_eq]
    have hexp_pos : 0 < Real.exp (-x / (1 / 2)) := Real.exp_pos _
    have h0_lt : remTrips 0 F₀ humpInflow φ humpSpeed 0 x <
        remTrips 0 F₀ humpInflow φ humpSpeed (1 / 2) x := by
      rw [hK_eq 0, hK_eq (1 / 2)]
      have hA0 : humpActive 0 = 0 := by simp [humpActive]
      have hA12 : 0 < humpActive (1 / 2) := mul_pos (by norm_num) (Real.exp_pos _)
      rw [hA0, zero_mul]
      exact mul_pos hA12 hexp_pos
    have h2_lt : remTrips 0 F₀ humpInflow φ humpSpeed 2 x <
        remTrips 0 F₀ humpInflow φ humpSpeed (1 / 2) x := by
      rw [hK_eq 2, hK_eq (1 / 2)]
      refine mul_lt_mul_of_pos_right ?_ hexp_pos
      simp only [humpActive]
      have h2_le_e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8_le_e3 : (8 : ℝ) ≤ Real.exp 3 := by
        have hp : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_e1 3
        have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      have he4 : Real.exp (-2 * (2 : ℝ)) = Real.exp (-1) * (Real.exp 3)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      have he1 : Real.exp (-2 * (1 / 2 : ℝ)) = Real.exp (-1) := by congr 1; ring
      rw [he4, he1]
      have hinv_lt : 2 * (Real.exp 3)⁻¹ < 1 / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 3)]
        linarith
      nlinarith [Real.exp_pos (-1), hinv_lt]
    refine ⟨fun hmono ↦ h2_lt.not_ge (hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by norm_num)), fun hanti ↦ h0_lt.not_ge (hanti ⟨le_rfl, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num))⟩
  have hF₀_mono : Monotone F₀ := fun a b hab ↦ by
    simp [F₀, vickreyInitDemand_apply]
  have hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 2 ×ˢ univ) := by
    have heq : Function.uncurry φ = fun p : ℝ × ℝ ↦ 1 - Real.exp (-p.2 / (1 / 2)) :=
      funext fun ⟨_, y⟩ ↦ by simp [φ, vickreyCDF_apply]
    rw [heq]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 1 - Real.exp (-p.2 / (1 / 2))).continuousOn
  have hN_space : ∀ t ∈ Ioc (0 : ℝ) 2, StrictMono (cumulFlow F₀ humpInflow φ humpSpeed t) :=
    fun t ht x₁ x₂ hx ↦ cumulFlow_strictMono_space ht.1 ht.2 hF₀_mono
      continuous_humpInflow.continuousOn (fun s hs ↦ (hbounds s ⟨hs.1.le, hs.2.le.trans ht.2⟩).1)
      hφ_cont (fun _ _ ↦ strictMono_vickreyCDF (by norm_num)) hv_cont hx
  have hN_time : ∀ x > 0, StrictMonoOn (fun t ↦ cumulFlow F₀ humpInflow φ humpSpeed t x)
      (Icc 0 2) := fun x hx t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    cumulFlow_strictMono_time (by norm_num) ht₁ ht₂ ht₁₂ hv_cont
      (fun s hs ↦ by linarith [(hbounds s hs).2]) hF₀_mono continuous_humpInflow.continuousOn
      (fun s hs ↦ (hbounds s (Ioo_subset_Icc_self hs)).1) hφ_cont
      (fun _ _ ↦ (strictMono_vickreyCDF (by norm_num)).monotone) fun s _ ↦ by
        have h0 : φ s 0 = 0 := by simp [φ]
        rw [← h0]; exact strictMono_vickreyCDF (by norm_num) hx
  exact ⟨hnfd, hbounds, hθA_mem, hθB_mem, hexit_lt, hK_nonmono, hN_space, hN_time⟩

end FIFOViolationAndNonMonotonicity

end Papers.arxiv_2505_10014

end
