module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2511_20824.HistoryTruncation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Parameter Selection, Non-Vacuity Witness, and Benchmark Geometry

This module formalizes the TK-WFP algorithmic parameter-selection formulas (blending step count,
practical wavenumber cut-off, trapezoidal grid spacing, mode count per dimension, and periodic FFT
step ratio), the joint intended-domain eight-corner non-vacuity witness, the grid error metrics,
and the cruller surface parametrization and containment theorem, proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2511_20824.blendingSteps`, `Papers.arxiv_2511_20824.practicalCutoff`,
  `Papers.arxiv_2511_20824.nyquistFreqStep`, `Papers.arxiv_2511_20824.modesPerDim`,
  `Papers.arxiv_2511_20824.practicalCutoff_le_of_blendingSteps`,
  `Papers.arxiv_2511_20824.cutoff_at_half_nyquist`,
  `Papers.arxiv_2511_20824.periodic_to_freeSpace_step_ratio`: parameter selection formulas and
  periodic FFT step ratio.
* `Papers.arxiv_2511_20824.eightCorners`, `Papers.arxiv_2511_20824.causalBumpSpec`,
  `Papers.arxiv_2511_20824.causalBumpSignal`,
  `Papers.arxiv_2511_20824.nonvacuous_eightCorner_tkwfp_witness`: concrete joint eight-corner
  benchmark witness verifying causality, the wave PDE, potential splitting, and Theorem 1 decay.
* `Papers.arxiv_2511_20824.maxAbsError`, `Papers.arxiv_2511_20824.relMaxError`: discrete
  maximum-norm absolute and relative error metrics on finite target grids (eq. `(40)`).
* `Papers.arxiv_2511_20824.crullerRadius`, `Papers.arxiv_2511_20824.crullerPoint`,
  `Papers.arxiv_2511_20824.crullerPoint_mem_compBox`: modulated torus ("cruller") surface
  parametrization and proof that the benchmark parameters $r_1 = 0.3$, $r_2 = 0.6$ map into
  $B = [-1, 1]^3$.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - Section 3.1, Section 3.2, Section 3.3,
    Section 4.1, Remark 6.1: `blendingSteps`, `practicalCutoff`,
    `nyquistFreqStep`, `modesPerDim`, `practicalCutoff_le_of_blendingSteps`,
    `cutoff_at_half_nyquist`, `periodic_to_freeSpace_step_ratio`.
  - Section 6 (`\label{sec:results}`, eq. `(40)`): `maxAbsError`, `relMaxError`.
  - Section 6.1: `eightCorners`, `causalBumpSpec`,
    `causalBumpSignal`, `nonvacuous_eightCorner_tkwfp_witness`.
  - Section 6.2: `crullerRadius`, `crullerPoint`,
    `crullerPoint_mem_compBox`.

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2511_20824

/-! ### 1. Parameter selection formulas (Sections 3.1, 3.2, 3.3, 4.1, and Remark 6.1) -/

/-- Number of blending time steps $W = \lceil 2b / (\pi \gamma) \rceil$. -/
def blendingSteps (b γ : ℝ) : ℕ := ⌈2 * b / (Real.pi * γ)⌉₊

/-- Definitional unfolding of `blendingSteps`. -/
@[simp, grind =]
theorem blendingSteps_def (b γ : ℝ) : blendingSteps b γ = ⌈2 * b / (Real.pi * γ)⌉₊ := rfl

/-- Practical wavenumber cut-off $K = K_0 + 2b / \delta$. -/
def practicalCutoff (K₀ b δ : ℝ) : ℝ := K₀ + 2 * b / δ

/-- Definitional unfolding of `practicalCutoff`. -/
@[simp, grind =]
theorem practicalCutoff_def (K₀ b δ : ℝ) : practicalCutoff K₀ b δ = K₀ + 2 * b / δ := rfl

/-- Exact trapezoidal grid wavenumber step $\Delta k = 2\pi / (A + 2)$. -/
def nyquistFreqStep (A : ℝ) : ℝ := 2 * Real.pi / (A + 2)

/-- Definitional unfolding of `nyquistFreqStep`. -/
@[simp, grind =]
theorem nyquistFreqStep_def (A : ℝ) : nyquistFreqStep A = 2 * Real.pi / (A + 2) := rfl

/-- Maximum number of wavevector modes per dimension $N = \lceil 2K / \Delta k \rceil$
(Section 4.1). -/
def modesPerDim (K dk : ℝ) : ℕ := ⌈2 * K / dk⌉₊

/-- Definitional unfolding of `modesPerDim`. -/
@[simp, grind =]
theorem modesPerDim_def (K dk : ℝ) : modesPerDim K dk = ⌈2 * K / dk⌉₊ := rfl

/-- For $b > 0$ and $\gamma > 0$, the blending step count `blendingSteps b γ` is positive. -/
theorem blendingSteps_pos {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) : 0 < blendingSteps b γ := by
  rw [blendingSteps_def, Nat.ceil_pos]
  positivity

/-- When $\delta = W \Delta t$ with $W = \lceil 2b / (\pi \gamma) \rceil$, we have
$0 < \delta$, $2b / \delta \le \pi \gamma / \Delta t$, and
$K_0 + 2b / \delta \le K_0 + \pi \gamma / \Delta t$. -/
theorem practicalCutoff_le_of_blendingSteps {K₀ b γ dt : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hdt : 0 < dt) :
    let δ := (blendingSteps b γ : ℝ) * dt
    0 < blendingSteps b γ ∧ 0 < δ ∧
      2 * b / δ ≤ Real.pi * γ / dt ∧
      practicalCutoff K₀ b δ ≤ K₀ + Real.pi * γ / dt := by
  intro δ
  have hW_pos : 0 < blendingSteps b γ := blendingSteps_pos hb hγ
  have hW_real : (0 : ℝ) < (blendingSteps b γ : ℝ) := Nat.cast_pos.mpr hW_pos
  have hδ_pos : 0 < δ := mul_pos hW_real hdt
  have hceil : 2 * b / (Real.pi * γ) ≤ (blendingSteps b γ : ℝ) := Nat.le_ceil _
  have hmul : 2 * b ≤ (blendingSteps b γ : ℝ) * (Real.pi * γ) :=
    (div_le_iff₀ (mul_pos Real.pi_pos hγ)).mp hceil
  have hdiv : 2 * b / δ ≤ Real.pi * γ / dt := by
    rw [div_le_div_iff₀ hδ_pos hdt]
    calc (2 * b) * dt
        ≤ ((blendingSteps b γ : ℝ) * (Real.pi * γ)) * dt :=
          mul_le_mul_of_nonneg_right hmul hdt.le
      _ = Real.pi * γ * δ := by simp only [δ]; ring
  refine ⟨hW_pos, hδ_pos, hdiv, ?_⟩
  rw [practicalCutoff_def]
  linarith

/-- With the Nyquist time step $\Delta t = \pi / (2 K_0)$ and blending fraction $\gamma = 1/2$,
the practical cut-off bound simplifies to $K_0 + \pi \gamma / \Delta t = 2 K_0$. -/
theorem cutoff_at_half_nyquist {K₀ : ℝ} (hK₀ : K₀ ≠ 0) :
    K₀ + Real.pi * (1 / 2) / (Real.pi / (2 * K₀)) = 2 * K₀ := by
  field_simp [Real.pi_ne_zero, hK₀]; ring

/-- Positivity and identity for `nyquistFreqStep A`. -/
theorem nyquistFreqStep_pos {A : ℝ} (hA : 0 < A) : 0 < nyquistFreqStep A := by
  rw [nyquistFreqStep_def]; positivity

/-- `nyquistFreqStep A ≤ 2 * Real.pi / (A + 2)` (equality by definition). -/
theorem nyquistFreqStep_le (A : ℝ) : nyquistFreqStep A ≤ 2 * Real.pi / (A + 2) :=
  le_rfl

/-- Remark 6.1: ratio of the periodic box frequency step $\pi$ on $[-1, 1]^3$
to the free-space step `nyquistFreqStep (truncationHorizon δ)`. -/
theorem periodic_to_freeSpace_step_ratio {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.pi / nyquistFreqStep (truncationHorizon δ) = Real.sqrt 3 + 1 + δ / 2 := by
  rw [nyquistFreqStep_def, truncationHorizon_def]
  have hden : (2 * Real.sqrt 3 + δ + 2 : ℝ) ≠ 0 := by
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  field_simp [Real.pi_ne_zero, hden]; ring

/-! ### 2. Joint intended-domain non-vacuity witness (Section 6.1) -/

/-- The eight corners $(\pm 1, \pm 1, \pm 1)$ of the computational cube $B = [-1, 1]^3$. -/
def eightCorners : Fin 8 → Space3 := fun j ↦
  WithLp.toLp 2 fun i : Fin 3 ↦ if (j.val / 2 ^ i.val) % 2 = 0 then (-1 : ℝ) else 1

/-- Definitional unfolding of `eightCorners`. -/
theorem eightCorners_def (j : Fin 8) :
    eightCorners j = WithLp.toLp 2 fun i : Fin 3 ↦
      if (j.val / 2 ^ i.val) % 2 = 0 then (-1 : ℝ) else 1 := rfl

/-- All eight corner points lie inside `compBox = [-1, 1]^3`. -/
theorem eightCorners_mem_compBox (j : Fin 8) : eightCorners j ∈ compBox := by
  rw [mem_compBox_iff, eightCorners_def]
  intro i
  change (if (j.val / 2 ^ i.val) % 2 = 0 then (-1 : ℝ) else 1) ∈ Set.Icc (-1 : ℝ) 1
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Every corner of `compBox` is nonzero (at Euclidean distance $\sqrt{3}$ from the origin). -/
theorem zero_ne_eightCorners (j : Fin 8) : (0 : Space3) ≠ eightCorners j := by
  intro h
  have hc := congrArg (fun v : Space3 ↦ v 0) h
  rw [eightCorners_def] at hc
  simp only [PiLp.zero_apply] at hc
  change (0 : ℝ) = if (j.val / 2 ^ 0) % 2 = 0 then (-1 : ℝ) else 1 at hc
  split_ifs at hc <;> norm_num at hc

/-- The eight corners are pairwise distinct (`Function.Injective eightCorners`). -/
theorem injective_eightCorners : Function.Injective eightCorners := by
  intro a b hab
  have h012 : ∀ i : Fin 3, (a.val / 2 ^ i.val) % 2 = (b.val / 2 ^ i.val) % 2 := fun i ↦ by
    have hc := congrArg (fun v : Space3 ↦ v i) hab
    rw [eightCorners_def, eightCorners_def] at hc
    change (if (a.val / 2 ^ i.val) % 2 = 0 then (-1 : ℝ) else 1) =
        (if (b.val / 2 ^ i.val) % 2 = 0 then (-1 : ℝ) else 1) at hc
    by_cases ha : (a.val / 2 ^ i.val) % 2 = 0 <;> by_cases hb : (b.val / 2 ^ i.val) % 2 = 0
    · rw [ha, hb]
    · simp only [ha, hb, ↓reduceIte] at hc; norm_num at hc
    · simp only [ha, hb, ↓reduceIte] at hc; norm_num at hc
    · have ha1 : (a.val / 2 ^ i.val) % 2 = 1 := by omega
      have hb1 : (b.val / 2 ^ i.val) % 2 = 1 := by omega
      rw [ha1, hb1]
  have h0 := h012 0
  have h1 := h012 1
  have h2 := h012 2
  norm_num at h0 h1 h2
  ext; omega

/-- Canonical causal $C^\infty$ compactly supported source signature $\sigma_0 : \mathbb{R} \to
\mathbb{R}$ centered at $t = 1$ with inner radius $1/4$ and outer radius $1/2$, supported inside
$(1/2, 3/2) \subset (0, \infty)$. -/
def causalBumpSpec : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Pointwise causal $C^\infty$ source signature $\sigma_0(t) = \mathrm{causalBumpSpec}(t)$. -/
def causalBumpSignal (t : ℝ) : ℝ := causalBumpSpec t

/-- Definitional unfolding of `causalBumpSignal`. -/
theorem causalBumpSignal_def (t : ℝ) : causalBumpSignal t = causalBumpSpec t := rfl

/-- The bump signature satisfies $\sigma_0(1) = 1$. -/
theorem causalBumpSignal_one : causalBumpSignal 1 = 1 :=
  causalBumpSpec.one_of_mem_closedBall (Metric.mem_closedBall_self causalBumpSpec.rIn_pos.le)

/-- The bump signature is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_causalBumpSignal : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) causalBumpSignal :=
  causalBumpSpec.contDiff

/-- The bump signature vanishes outside $(1/2, 3/2)$. -/
theorem causalBumpSignal_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 2 : ℝ) (3 / 2)) :
    causalBumpSignal t = 0 := by
  rw [causalBumpSignal_def]
  refine causalBumpSpec.zero_of_le_dist ?_
  rw [Real.dist_eq, show (causalBumpSpec.rOut : ℝ) = 1 / 2 by rfl]
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with hle | hge
  · exact le_trans (by linarith) (neg_le_abs (t - 1) |>.trans_eq (by ring_nf))
  · exact le_trans (by linarith) (le_abs_self (t - 1))

/-- Causality of `causalBumpSignal`: $\sigma_0(s) = 0$ for all $s \le 0$. -/
theorem causalBumpSignal_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : causalBumpSignal s = 0 :=
  causalBumpSignal_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]

/-- Quadratic Fourier decay of `causalBumpSignal` obtained by two integrations by parts on
$[0, 2]$. -/
theorem norm_angularFourier_causalBumpSignal_le {ω : ℝ} (hω : ω ≠ 0) :
    ‖angularFourier (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) ω‖ ≤
      (∫ t in (0 : ℝ)..2, ‖iteratedDeriv 2 causalBumpSignal t‖) / ω ^ 2 := by
  have hint : Integrable (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) volume :=
    (Complex.continuous_ofReal.comp causalBumpSpec.continuous).integrable_of_hasCompactSupport
      (causalBumpSpec.hasCompactSupport.comp_left Complex.ofReal_zero)
  rw [angularFourier_of_integrable hint]
  have hIcc : (∫ t : ℝ, (causalBumpSignal t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ∫ t in (0 : ℝ)..2, (causalBumpSignal t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have hnot : t ∉ Set.Ioo (1 / 2 : ℝ) (3 / 2) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [causalBumpSignal_eq_zero_of_notMem_Ioo hnot]
  rw [hIcc]
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  let σc : ℝ → ℂ := fun t ↦ (causalBumpSignal t : ℂ)
  let σc' : ℝ → ℂ := fun t ↦ ((deriv causalBumpSignal t : ℝ) : ℂ)
  let σc'' : ℝ → ℂ := fun t ↦ ((iteratedDeriv 2 causalBumpSignal t : ℝ) : ℂ)
  let e1 : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) / (Complex.I * (ω : ℂ))
  let e0 : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hσ_diff : Differentiable ℝ causalBumpSignal :=
    contDiff_causalBumpSignal.differentiable (by simp)
  have hσ'_contdiff : ContDiff ℝ 1 (deriv causalBumpSignal) :=
    (contDiff_causalBumpSignal.of_le
      (WithTop.coe_le_coe.mpr (by decide : (2 : ℕ∞) ≤ ⊤))).deriv'
  have hσ'_diff : Differentiable ℝ (deriv causalBumpSignal) :=
    hσ'_contdiff.differentiable one_ne_zero
  have hσc_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt σc (σc' t) t := fun t _ ↦
    (hσ_diff t).hasDerivAt.ofReal_comp
  have hσc'_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt σc' (σc'' t) t := fun t _ ↦ by
    have hd := (hσ'_diff t).hasDerivAt.ofReal_comp
    simpa [σc'', iteratedDeriv_succ, iteratedDeriv_one] using hd
  have he1_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt e1 (e0 t) t := fun t _ ↦ by
    have hid : HasDerivAt (fun x : ℝ ↦ Complex.I * (ω : ℂ) * (x : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
    have hexp := (Complex.hasDerivAt_exp (Complex.I * (ω : ℂ) * (t : ℂ))).comp t hid
    exact (hexp.div_const (Complex.I * (ω : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hIω)
  have hzero0 : causalBumpSignal 0 = 0 :=
    causalBumpSignal_eq_zero_of_notMem_Ioo (fun h ↦ by linarith [h.1])
  have hzero2 : causalBumpSignal 2 = 0 :=
    causalBumpSignal_eq_zero_of_notMem_Ioo (fun h ↦ by linarith [h.2])
  have hd0 : deriv causalBumpSignal 0 = 0 := by
    have hev : causalBumpSignal =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht' : t < 1 / 2 := Set.mem_Iio.mp ht
      exact causalBumpSignal_eq_zero_of_notMem_Ioo (fun h ↦ by linarith [h.1])
    simpa using hev.deriv_eq
  have hd2 : deriv causalBumpSignal 2 = 0 := by
    have hev : causalBumpSignal =ᶠ[𝓝 (2 : ℝ)] 0 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)] with t ht
      have ht' : 3 / 2 < t := Set.mem_Ioi.mp ht
      exact causalBumpSignal_eq_zero_of_notMem_Ioo (fun h ↦ by linarith [h.2])
    simpa using hev.deriv_eq
  have hσc'_cont : Continuous σc' :=
    Complex.continuous_ofReal.comp (contDiff_causalBumpSignal.continuous_deriv (by simp))
  have hσc''_cont : Continuous σc'' :=
    Complex.continuous_ofReal.comp (contDiff_causalBumpSignal.continuous_iteratedDeriv 2 (by simp))
  have he0_cont : Continuous e0 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hσc_deriv he1_deriv
    (hσc'_cont.intervalIntegrable 0 2) (he0_cont.intervalIntegrable 0 2)
  have hend1 : σc 2 * e1 2 - σc 0 * e1 0 = 0 := by simp [σc, hzero0, hzero2]
  rw [show (∫ t in (0 : ℝ)..2, (causalBumpSignal t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ∫ t in (0 : ℝ)..2, σc t * e0 t from rfl,
    hibp1, hend1, zero_sub]
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hσc'_deriv he1_deriv
    (hσc''_cont.intervalIntegrable 0 2) (he0_cont.intervalIntegrable 0 2)
  have hend2 : σc' 2 * e1 2 - σc' 0 * e1 0 = 0 := by simp [σc', hd0, hd2]
  have hpull1 : (∫ t in (0 : ℝ)..2, σc' t * e1 t) =
      (∫ t in (0 : ℝ)..2, σc' t * e0 t) / (Complex.I * (ω : ℂ)) := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [e1, e0]; ring
  have hpull2 : (∫ t in (0 : ℝ)..2, σc'' t * e1 t) =
      (∫ t in (0 : ℝ)..2, σc'' t * e0 t) / (Complex.I * (ω : ℂ)) := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [e1, e0]; ring
  rw [hpull1, hibp2, hend2, zero_sub, hpull2, norm_neg, norm_div, norm_neg, norm_div]
  have hden : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hden, div_div, ← sq, sq_abs]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ω)
  have hle := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t : ℝ ↦ σc'' t * e0 t) (a := (0 : ℝ)) (b := 2) (μ := volume) (by norm_num)
  refine hle.trans_eq ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he0_norm : ‖e0 t‖ = 1 := by
    dsimp only [e0]
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, he0_norm, mul_one, Complex.norm_real]

/-- **Joint intended-domain non-vacuity witness for TK-WFP (Section 6.1).**
With $M = 8$ point sources placed at the corners `eightCorners` of `compBox = [-1, 1]^3`,
scaled causal $C^\infty$ signature $\sigma_j(t) = \frac{\varepsilon}{I_2 + 1}\,\sigma_0(t)$,
tolerance $\varepsilon = 1/10$, blending width $\delta = 1$, $\theta = 2$, and target point
$x = 0 \in \mathrm{compBox}$, there exist $K_0 > 0$ and $P \ge 0$ verifying causality, the wave
PDE away from sources, exact local/history splitting $u_l + u_h = u$ at $x = 0$, and the
Theorem 1 bound on $\alpha(k, t)$. -/
theorem nonvacuous_eightCorner_tkwfp_witness :
    let ε : ℝ := 1 / 10
    let δ : ℝ := 1
    let θ : ℝ := 2
    let y := eightCorners
    let I₂ : ℝ := ∫ t in (0 : ℝ)..2, ‖iteratedDeriv 2 causalBumpSignal t‖
    let σ : Fin 8 → ℝ → ℝ := fun _ t ↦ (ε / (I₂ + 1)) * causalBumpSignal t
    ∃ K₀ P : ℝ, 0 < K₀ ∧ 0 ≤ P ∧
      causalBumpSignal 1 = 1 ∧
      (∀ j : Fin 8, ∀ s ≤ 0, σ j s = 0) ∧
      (∀ j : Fin 8, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (σ j)) ∧
      (∀ j : Fin 8, y j ∈ compBox) ∧
      Function.Injective y ∧
      (0 : Space3) ∈ compBox ∧
      TauCeti.SatisfiesClassicalWaveEq 1 (retardedPotential 8 y σ)
        {x : Space3 | ∀ j : Fin 8, x ≠ y j} ∧
      (retardedPotential 8 y σ 0 0 = 0 ∧ deriv (retardedPotential 8 y σ 0) 0 = 0) ∧
      (∀ t : ℝ,
        localPotential (kbWindow (kbShape ε) δ) δ 8 y σ 0 t +
          historyPotential (kbWindow (kbShape ε) δ) (truncationHorizon δ) 8 y σ 0 t =
            retardedPotential 8 y σ 0 t) ∧
      (∀ k : Space3, totalBandlimit K₀ ε δ θ < ‖k‖ → ∀ t : ℝ,
        ‖historyFourierCoeff (kbWindow (kbShape ε) δ) (truncationHorizon δ) 8 y σ k t‖ <
          alphaDecayConst K₀ P (kbShape ε) δ (truncationHorizon δ) θ * (8 : ℝ) * ε / ‖k‖ ^ 3) := by
  intro ε δ θ y I₂ σ
  have hI₂_nonneg : 0 ≤ I₂ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  let c : ℝ := ε / (I₂ + 1)
  have hc_pos : 0 < c := div_pos hε0 (by linarith)
  let K₀ : ℝ := 1
  let P : ℝ := ∫ t : ℝ, |c * causalBumpSignal t|
  have hK₀ : 0 < K₀ := by norm_num
  have hP : 0 ≤ P := integral_nonneg fun _ ↦ abs_nonneg _
  have hδ0 : 0 < δ := by norm_num
  have hδle : δ ≤ 2 * Real.sqrt 3 := by
    have hs : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hθ : 1 < θ := by norm_num
  have hb : 0 < kbShape ε := kbShape_pos hε0 hε1
  have hσ_cd : ∀ j : Fin 8, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (σ j) := fun _ ↦
    contDiff_const.mul contDiff_causalBumpSignal
  have hσ_causal : ∀ j : Fin 8, ∀ s ≤ 0, σ j s = 0 := fun _ s hs ↦ by
    dsimp only [σ]; rw [causalBumpSignal_eq_zero_of_nonpos hs, mul_zero]
  have hσ_l1 : ∀ j : Fin 8, Integrable (σ j) volume := fun _ ↦
    (causalBumpSpec.continuous.integrable_of_hasCompactSupport
      causalBumpSpec.hasCompactSupport).const_mul c
  have hσ_l2 : ∀ j : Fin 8, MemLp (σ j) 2 volume := fun _ ↦
    (causalBumpSpec.continuous.memLp_of_hasCompactSupport
      causalBumpSpec.hasCompactSupport).const_mul c
  have hσ_norm : ∀ j : Fin 8, (∫ t : ℝ, |σ j t|) ≤ P := fun _ ↦ le_rfl
  have hσ_decay : ∀ j : Fin 8, ∀ ω : ℝ, K₀ < |ω| →
      ‖angularFourier (fun t : ℝ ↦ (σ j t : ℂ)) ω‖ ≤ ε / ω ^ 2 := fun _ ω hω ↦ by
    have hω_pos : 0 < |ω| := hK₀.trans hω
    have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    have hint0 : Integrable (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) volume :=
      (Complex.continuous_ofReal.comp causalBumpSpec.continuous).integrable_of_hasCompactSupport
        (causalBumpSpec.hasCompactSupport.comp_left Complex.ofReal_zero)
    have hintc : Integrable (fun t : ℝ ↦ (σ 0 t : ℂ)) volume := by
      simpa [σ, c, Complex.ofReal_mul] using hint0.const_mul (c : ℂ)
    have hft_scale : angularFourier (fun t : ℝ ↦ (σ 0 t : ℂ)) ω =
        (c : ℂ) * angularFourier (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) ω := by
      rw [angularFourier_of_integrable hintc, angularFourier_of_integrable hint0,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [σ, c]; push_cast; ring
    rw [hft_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hbase := norm_angularFourier_causalBumpSignal_le hω_ne
    have hmul : c * ‖angularFourier (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) ω‖ ≤
        c * (I₂ / ω ^ 2) :=
      mul_le_mul_of_nonneg_left hbase hc_pos.le
    have hcI₂ : c * I₂ ≤ ε := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc
      c * ‖angularFourier (fun t : ℝ ↦ (causalBumpSignal t : ℂ)) ω‖
          ≤ c * (I₂ / ω ^ 2) := hmul
      _ = (c * I₂) / ω ^ 2 := by ring
      _ ≤ ε / ω ^ 2 := div_le_div_of_nonneg_right hcI₂ (sq_nonneg ω)
  have hivp := retardedPotential_causal_ivp y
    (fun j ↦ (hσ_cd j).of_le (WithTop.coe_le_coe.mpr le_top)) hσ_causal
  refine ⟨K₀, P, hK₀, hP, causalBumpSignal_one, hσ_causal, hσ_cd,
    eightCorners_mem_compBox, injective_eightCorners,
    zero_mem_compBox, hivp.1, hivp.2.2 0 zero_ne_eightCorners, fun t ↦ ?_,
    fun k hk t ↦ ?_⟩
  · exact kbLocalPotential_add_kbHistoryPotential_eq_retardedPotential hb hδ0 le_rfl
      eightCorners_mem_compBox σ zero_mem_compBox zero_ne_eightCorners t
  · exact norm_kbHistoryFourierCoeff_lt_weak hδ0 hδle hε0 hε1 hK₀ hP hθ
      (by norm_num : 0 < 8) y σ hσ_l2 hσ_l1 hσ_norm hσ_decay hk t

/-! ### 3. Numerical error metrics and cruller surface geometry (Section 6, eq. (40),
and Section 6.2) -/

/-- Discrete maximum-norm absolute error $\mathcal{E}_{\Delta t} = \|\tilde{u} - u\|_\infty$
estimated over a finite grid of target points $\{x_i\}_{i=1}^{N_x}$ (`\label{sec:results}`,
eq. `(40)`). -/
def maxAbsError {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) : ℝ :=
  ⨆ i : Fin Nx, |uApprox (xTarget i) - uExact (xTarget i)|

/-- Definitional unfolding of `maxAbsError`. -/
theorem maxAbsError_def {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) :
    maxAbsError xTarget uApprox uExact =
      ⨆ i : Fin Nx, |uApprox (xTarget i) - uExact (xTarget i)| := rfl

/-- `maxAbsError` is always nonnegative. -/
theorem maxAbsError_nonneg {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) :
    0 ≤ maxAbsError xTarget uApprox uExact :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Exact agreement `uApprox = uExact` yields zero `maxAbsError`. -/
@[simp, grind =]
theorem maxAbsError_self {Nx : ℕ} (xTarget : Fin Nx → Space3) (u : Space3 → ℝ) :
    maxAbsError xTarget u u = 0 := by
  simp [maxAbsError_def]

/-- Symmetry of `maxAbsError` in its two field arguments. -/
theorem maxAbsError_symm {Nx : ℕ} (xTarget : Fin Nx → Space3) (u v : Space3 → ℝ) :
    maxAbsError xTarget u v = maxAbsError xTarget v u := by
  rw [maxAbsError_def, maxAbsError_def]
  congr 1; ext i; exact abs_sub_comm _ _

/-- Every grid-point absolute discrepancy is bounded by `maxAbsError`. -/
theorem abs_sub_le_maxAbsError {Nx : ℕ} (xTarget : Fin Nx → Space3)
    (uApprox uExact : Space3 → ℝ) (i : Fin Nx) :
    |uApprox (xTarget i) - uExact (xTarget i)| ≤ maxAbsError xTarget uApprox uExact := by
  rw [maxAbsError_def]
  exact le_ciSup (Finite.bddAbove_range
    (fun j : Fin Nx ↦ |uApprox (xTarget j) - uExact (xTarget j)|)) i

/-- Uniform grid-point error bound on a nonempty target grid (`0 < Nx`). -/
theorem maxAbsError_le_of_forall {Nx : ℕ} (hNx : 0 < Nx) (xTarget : Fin Nx → Space3)
    {uApprox uExact : Space3 → ℝ} {ε : ℝ}
    (h : ∀ i : Fin Nx, |uApprox (xTarget i) - uExact (xTarget i)| ≤ ε) :
    maxAbsError xTarget uApprox uExact ≤ ε := by
  have : Nonempty (Fin Nx) := ⟨⟨0, hNx⟩⟩
  rw [maxAbsError_def]
  exact ciSup_le h

/-- Discrete maximum-norm relative error
$\tilde{\mathcal{E}}_{\Delta t} = \mathcal{E}_{\Delta t} / \|u\|_\infty$ estimated over a
finite grid of target points $\{x_i\}_{i=1}^{N_x}$ (`\label{sec:results}`, eq. `(40)`). -/
def relMaxError {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) : ℝ :=
  maxAbsError xTarget uApprox uExact / maxAbsError xTarget uExact (fun _ ↦ 0)

/-- Definitional unfolding of `relMaxError`. -/
theorem relMaxError_def {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) :
    relMaxError xTarget uApprox uExact =
      maxAbsError xTarget uApprox uExact / maxAbsError xTarget uExact (fun _ ↦ 0) := rfl

/-- `relMaxError` is always nonnegative. -/
theorem relMaxError_nonneg {Nx : ℕ} (xTarget : Fin Nx → Space3) (uApprox uExact : Space3 → ℝ) :
    0 ≤ relMaxError xTarget uApprox uExact :=
  div_nonneg (maxAbsError_nonneg xTarget uApprox uExact)
    (maxAbsError_nonneg xTarget uExact (fun _ ↦ 0))

/-- Exact agreement `uApprox = uExact` yields zero `relMaxError`. -/
@[simp, grind =]
theorem relMaxError_self {Nx : ℕ} (xTarget : Fin Nx → Space3) (u : Space3 → ℝ) :
    relMaxError xTarget u u = 0 := by
  simp [relMaxError_def]

/-- Clearing the reference supremum norm denominator when $\|u\|_\infty > 0$. -/
theorem relMaxError_mul_refNorm {Nx : ℕ} {xTarget : Fin Nx → Space3}
    {uApprox uExact : Space3 → ℝ}
    (hpos : 0 < maxAbsError xTarget uExact (fun _ ↦ 0)) :
    relMaxError xTarget uApprox uExact * maxAbsError xTarget uExact (fun _ ↦ 0) =
      maxAbsError xTarget uApprox uExact :=
  div_mul_cancel₀ _ hpos.ne'

/-- Modulated minor radius $H(\theta, \psi) = r_1 + 0.1 \cos(5\theta + 3\psi)$ of the cruller
surface. -/
def crullerRadius (r₁ θ ψ : ℝ) : ℝ :=
  r₁ + (1 / 10 : ℝ) * Real.cos (5 * θ + 3 * ψ)

/-- Definitional unfolding of `crullerRadius`. -/
@[simp, grind =]
theorem crullerRadius_def (r₁ θ ψ : ℝ) :
    crullerRadius r₁ θ ψ = r₁ + (1 / 10 : ℝ) * Real.cos (5 * θ + 3 * ψ) := rfl

/-- Two-sided interval bound $r_1 - 1/10 \le H(\theta, \psi) \le r_1 + 1/10$. -/
theorem crullerRadius_mem_Icc (r₁ θ ψ : ℝ) :
    r₁ - 1 / 10 ≤ crullerRadius r₁ θ ψ ∧ crullerRadius r₁ θ ψ ≤ r₁ + 1 / 10 := by
  rw [crullerRadius_def]
  have hlo : -1 ≤ Real.cos (5 * θ + 3 * ψ) := Real.neg_one_le_cos _
  have hhi : Real.cos (5 * θ + 3 * ψ) ≤ 1 := Real.cos_le_one _
  constructor <;> linarith

/-- For the benchmark parameter $r_1 = 3/10$, $H(\theta, \psi) \in [1/5, 2/5]$ everywhere. -/
theorem crullerRadius_default_bounds (θ ψ : ℝ) :
    1 / 5 ≤ crullerRadius (3 / 10) θ ψ ∧ crullerRadius (3 / 10) θ ψ ≤ 2 / 5 := by
  have ⟨hlo, hhi⟩ := crullerRadius_mem_Icc (3 / 10) θ ψ
  constructor <;> linarith

/-- $2\pi$-periodicity of `crullerRadius` in the toroidal angle $\theta$. -/
theorem crullerRadius_periodic_theta (r₁ θ ψ : ℝ) :
    crullerRadius r₁ (θ + 2 * Real.pi) ψ = crullerRadius r₁ θ ψ := by
  rw [crullerRadius_def, crullerRadius_def]
  have harg : 5 * (θ + 2 * Real.pi) + 3 * ψ = (5 * θ + 3 * ψ) + (5 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, (Real.cos_periodic.nat_mul 5) (5 * θ + 3 * ψ)]

/-- $2\pi$-periodicity of `crullerRadius` in the poloidal angle $\psi$. -/
theorem crullerRadius_periodic_psi (r₁ θ ψ : ℝ) :
    crullerRadius r₁ θ (ψ + 2 * Real.pi) = crullerRadius r₁ θ ψ := by
  rw [crullerRadius_def, crullerRadius_def]
  have harg : 5 * θ + 3 * (ψ + 2 * Real.pi) = (5 * θ + 3 * ψ) + (3 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, (Real.cos_periodic.nat_mul 3) (5 * θ + 3 * ψ)]

/-- Parametrization $x(\theta, \psi) = [(r_2 + H(\theta, \psi)\cos\psi)\cos\theta,
(r_2 + H(\theta, \psi)\cos\psi)\sin\theta, H(\theta, \psi)\sin\psi]$ of the cruller surface in
$\mathbb{R}^3$. -/
def crullerPoint (r₁ r₂ θ ψ : ℝ) : Space3 :=
  let H := crullerRadius r₁ θ ψ
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | 0 => (r₂ + H * Real.cos ψ) * Real.cos θ
    | 1 => (r₂ + H * Real.cos ψ) * Real.sin θ
    | 2 => H * Real.sin ψ

/-- First ($x$) Cartesian coordinate of `crullerPoint`. -/
@[simp, grind =]
theorem crullerPoint_apply_zero (r₁ r₂ θ ψ : ℝ) :
    crullerPoint r₁ r₂ θ ψ 0 = (r₂ + crullerRadius r₁ θ ψ * Real.cos ψ) * Real.cos θ := rfl

/-- Second ($y$) Cartesian coordinate of `crullerPoint`. -/
@[simp, grind =]
theorem crullerPoint_apply_one (r₁ r₂ θ ψ : ℝ) :
    crullerPoint r₁ r₂ θ ψ 1 = (r₂ + crullerRadius r₁ θ ψ * Real.cos ψ) * Real.sin θ := rfl

/-- Third ($z$) Cartesian coordinate of `crullerPoint`. -/
@[simp, grind =]
theorem crullerPoint_apply_two (r₁ r₂ θ ψ : ℝ) :
    crullerPoint r₁ r₂ θ ψ 2 = crullerRadius r₁ θ ψ * Real.sin ψ := rfl

/-- $2\pi$-periodicity of `crullerPoint` in the toroidal angle $\theta$. -/
theorem crullerPoint_periodic_theta (r₁ r₂ θ ψ : ℝ) :
    crullerPoint r₁ r₂ (θ + 2 * Real.pi) ψ = crullerPoint r₁ r₂ θ ψ := by
  ext i
  fin_cases i
  · change crullerPoint r₁ r₂ (θ + 2 * Real.pi) ψ 0 = crullerPoint r₁ r₂ θ ψ 0
    rw [crullerPoint_apply_zero, crullerPoint_apply_zero,
      crullerRadius_periodic_theta, Real.cos_add_two_pi]
  · change crullerPoint r₁ r₂ (θ + 2 * Real.pi) ψ 1 = crullerPoint r₁ r₂ θ ψ 1
    rw [crullerPoint_apply_one, crullerPoint_apply_one,
      crullerRadius_periodic_theta, Real.sin_add_two_pi]
  · change crullerPoint r₁ r₂ (θ + 2 * Real.pi) ψ 2 = crullerPoint r₁ r₂ θ ψ 2
    rw [crullerPoint_apply_two, crullerPoint_apply_two, crullerRadius_periodic_theta]

/-- $2\pi$-periodicity of `crullerPoint` in the poloidal angle $\psi$. -/
theorem crullerPoint_periodic_psi (r₁ r₂ θ ψ : ℝ) :
    crullerPoint r₁ r₂ θ (ψ + 2 * Real.pi) = crullerPoint r₁ r₂ θ ψ := by
  ext i
  fin_cases i
  · change crullerPoint r₁ r₂ θ (ψ + 2 * Real.pi) 0 = crullerPoint r₁ r₂ θ ψ 0
    rw [crullerPoint_apply_zero, crullerPoint_apply_zero,
      crullerRadius_periodic_psi, Real.cos_add_two_pi]
  · change crullerPoint r₁ r₂ θ (ψ + 2 * Real.pi) 1 = crullerPoint r₁ r₂ θ ψ 1
    rw [crullerPoint_apply_one, crullerPoint_apply_one,
      crullerRadius_periodic_psi, Real.cos_add_two_pi]
  · change crullerPoint r₁ r₂ θ (ψ + 2 * Real.pi) 2 = crullerPoint r₁ r₂ θ ψ 2
    rw [crullerPoint_apply_two, crullerPoint_apply_two,
      crullerRadius_periodic_psi, Real.sin_add_two_pi]

/-- At $(\theta, \psi) = (0, 0)$ with $r_1 = 3/10$ and $r_2 = 3/5$, the cruller surface touches
the boundary face $x = 1$ of `compBox` at $(1, 0, 0)$. -/
theorem crullerPoint_zero_zero :
    crullerPoint (3 / 10) (3 / 5) 0 0 =
      WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0 := by
  ext i
  fin_cases i <;> simp [crullerRadius_def]; norm_num

/-- **Cruller containment in the computational box (Section 6.2).**
For the paper's benchmark radii $r_1 = 0.3 = 3/10$ and $r_2 = 0.6 = 3/5$, every point
$x(\theta, \psi)$ on the cruller surface lies inside $B = [-1, 1]^3$ (`compBox`). -/
theorem crullerPoint_mem_compBox (θ ψ : ℝ) :
    crullerPoint (3 / 10) (3 / 5) θ ψ ∈ compBox := by
  rw [mem_compBox_iff]
  have ⟨hH_lo, hH_hi⟩ := crullerRadius_default_bounds θ ψ
  have hH_nonneg : 0 ≤ crullerRadius (3 / 10) θ ψ := by linarith
  have hcos_ψ : |Real.cos ψ| ≤ 1 := Real.abs_cos_le_one ψ
  have hsin_ψ : |Real.sin ψ| ≤ 1 := Real.abs_sin_le_one ψ
  have hcos_θ : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin_θ : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hrad_abs : |3 / 5 + crullerRadius (3 / 10) θ ψ * Real.cos ψ| ≤ 1 := by
    have hmul_abs : |crullerRadius (3 / 10) θ ψ * Real.cos ψ| ≤ 2 / 5 := by
      rw [abs_mul, abs_of_nonneg hH_nonneg]
      nlinarith [abs_nonneg (Real.cos ψ)]
    have h1 := abs_add_le (3 / 5 : ℝ) (crullerRadius (3 / 10) θ ψ * Real.cos ψ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] at h1
    linarith
  intro i
  rw [Set.mem_Icc, ← abs_le]
  fin_cases i
  · change |crullerPoint (3 / 10) (3 / 5) θ ψ 0| ≤ 1
    rw [crullerPoint_apply_zero, abs_mul]
    nlinarith [abs_nonneg (3 / 5 + crullerRadius (3 / 10) θ ψ * Real.cos ψ),
      abs_nonneg (Real.cos θ)]
  · change |crullerPoint (3 / 10) (3 / 5) θ ψ 1| ≤ 1
    rw [crullerPoint_apply_one, abs_mul]
    nlinarith [abs_nonneg (3 / 5 + crullerRadius (3 / 10) θ ψ * Real.cos ψ),
      abs_nonneg (Real.sin θ)]
  · change |crullerPoint (3 / 10) (3 / 5) θ ψ 2| ≤ 1
    rw [crullerPoint_apply_two, abs_mul, abs_of_nonneg hH_nonneg]
    nlinarith [abs_nonneg (Real.sin ψ)]

end Papers.arxiv_2511_20824
