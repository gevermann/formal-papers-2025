module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OscillatoryPhase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Oscillatory-Region Deformed Contour, Boundary Limits, and Pointwise Bounds

Develops the upper-half-plane deformed contour `Γ_0^+` for the oscillatory regime `x = cos γ`
(`0 < γ ≤ π / 2`) of Jacobi polynomials under standard Lean axioms: real-axis boundary limits
(`oscUpperLimit`, `oscWUpper`, `oscAmplitudeUpper`), admissible radius `oscEpsBound` and semicircle
parameterizations (`oscOuterArcParam`, `oscPlusOneArcParam`, `oscCenterArcParam`,
`oscMinusOneArcParam`), logarithmic real-part ratios (`oscLogRatioPos`, `oscLogRatioNeg`), and
pointwise modulus, imaginary-part, and amplitude bounds along all horizontal slits and semicircles.

## Source correspondence & errata

`arXiv:2508.04520v1` (`Jacobi-polynomials-leading-term.tex`): `\label{Eq:12singa}`,
`\label{No:Gam0+}`, `\label{Eq:var2}`, `\label{Le:wcir}`, `\label{rem:Gapsli}`, `\label{rem:log}`,
`\label{Lem:imw1}`, `\label{Le:imw}`, `\label{Le:g2}`, and Appendix A.6–A.9.
* In `\label{Le:wcir}` on `Γ_1^+`, the bounds require a quadratic constraint such as
  `ε ≤ (1 - cos γ) ^ 2 / 8` for small `γ`; see `exists_oscPlusOneArcParam_oscW_sub_eq_zero`.
* In `\label{Le:g2}`, `|z - cos γ|` on `Γ_{±1}^+` satisfies `1 ∓ cos γ - ε ≤ |z - cos γ|` (as in
  `\label{APP:L9}`); see `exists_norm_oscMinusOneArcParam_sub_cos_lt` and
  `exists_norm_oscPlusOneArcParam_sub_cos_lt`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Upper-Half-Plane Boundary Limits along `ℝ \ {-1, cos γ, 1}` -/

private theorem eq_one_of_sq_eq_one_uIcc_osc {q : ℝ → ℂ} {a b : ℝ}
    (hq_cont : ContinuousOn q (Set.uIcc a b))
    (hq_sq : ∀ t ∈ Set.uIcc a b, q t ^ 2 = 1) (hqa : q a = 1) : q b = 1 := by
  by_contra hqb
  have hd : ∀ t ∈ Set.uIcc a b, ‖q t - 1‖ = 0 ∨ ‖q t - 1‖ = 2 := fun t ht ↦
    (mul_eq_zero.mp (show (q t - 1) * (q t + 1) = 0 by linear_combination hq_sq t ht)).imp
      (fun h ↦ by rw [h, norm_zero]) (fun h ↦ by
        rw [show q t - 1 = -2 by linear_combination h, norm_neg, Complex.norm_ofNat])
  have hivt := intermediate_value_uIcc (f := fun t ↦ ‖q t - 1‖)
    (hq_cont.sub continuousOn_const).norm
  rw [show ‖q a - 1‖ = 0 by rw [hqa, sub_self, norm_zero],
    (hd b right_mem_uIcc).resolve_left (sub_ne_zero.mpr hqb ∘ norm_eq_zero.mp),
    Set.uIcc_of_le zero_le_two] at hivt
  obtain ⟨t, ht, ht1⟩ := hivt ⟨zero_le_one, one_le_two⟩; rcases hd t ht with h0 | h2 <;> linarith

/-- Boundary limit from the open upper half-plane `oscUpperHalf` at `(t : ℂ)`. -/
def oscUpperLimit (F : ℂ → ℂ) (t : ℝ) : ℂ := limUnder (𝓝[oscUpperHalf] (t : ℂ)) F
theorem oscUpperLimit_def (F : ℂ → ℂ) (t : ℝ) :
    oscUpperLimit F t = limUnder (𝓝[oscUpperHalf] (t : ℂ)) F := by rfl
/-- Upper-half-plane boundary limit `w_+(t)` of `oscW γ` along `ℝ`. -/
def oscWUpper (γ t : ℝ) : ℂ := oscUpperLimit (oscW γ) t
theorem oscWUpper_def (γ t : ℝ) : oscWUpper γ t = oscUpperLimit (oscW γ) t := by rfl
/-- Upper-half-plane boundary limit `g_+(t)` of `oscAmplitude α β γ` along `ℝ`. -/
def oscAmplitudeUpper (α β γ t : ℝ) : ℂ := oscUpperLimit (oscAmplitude α β γ) t
theorem oscAmplitudeUpper_def (α β γ t : ℝ) :
    oscAmplitudeUpper α β γ t = oscUpperLimit (oscAmplitude α β γ) t := by rfl

private theorem nhdsWithin_oscUpperHalf_neBot (t : ℝ) : (𝓝[oscUpperHalf] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
  refine ⟨(t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by rw [mem_oscUpperHalf_iff]; simp [hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
    -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]; linarith
private theorem compl_three_mem_nhds {γ t : ℝ} (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ({-1, Real.cos γ, 1} : Set ℝ)ᶜ ∈ 𝓝 t :=
  (Set.Finite.isClosed (by simp)).isOpen_compl.mem_nhds (by simp [ht1, htc, ht2])
/-- Pointwise modulus `‖oscAmplitude α β γ z‖ = ‖1 - z‖ ^ α * ‖z + 1‖ ^ β / ‖z - cos γ‖`. -/
theorem norm_oscAmplitude (α β γ : ℝ) (z : ℂ) :
    ‖oscAmplitude α β γ z‖ = ‖1 - z‖ ^ α * ‖z + 1‖ ^ β / ‖z - Real.cos γ‖ := by
  rw [oscAmplitude_def, norm_div, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real]

private def oscSignedDiff (c t : ℝ) (z : ℂ) : ℂ := if t < c then (c : ℂ) - z else z - (c : ℂ)
private theorem oscSignedDiff_ofReal (c t : ℝ) :
    oscSignedDiff c t (t : ℂ) = ((|t - c| : ℝ) : ℂ) := by
  dsimp [oscSignedDiff]; split_ifs with h
  · rw [abs_of_neg (by linarith)]; push_cast; ring
  · rw [abs_of_nonneg (by linarith)]; push_cast; ring
private theorem clog_oscSignedDiff_eq (c t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Complex.log (z - c) =
        Complex.log (oscSignedDiff c t z) + (if t < c then Complex.I * Real.pi else 0) ∧
      Complex.log ((c : ℂ) - z) =
        Complex.log (oscSignedDiff c t z) - (if t < c then 0 else Complex.I * Real.pi) := by
  have hlog : Complex.log (z - c) = Complex.log ((c : ℂ) - z) + Complex.I * Real.pi := by
    set w : ℂ := (c : ℂ) - z; rw [show z - (c : ℂ) = -w by simp [w], Complex.log, Complex.log,
      norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [w, hz] : w.im < 0)]
    push_cast; ring
  dsimp [oscSignedDiff]; split_ifs
  · exact ⟨hlog, by simp⟩
  · exact ⟨by simp, by linear_combination -hlog⟩
private def localOscAmpUpper (α β γ t : ℝ) (z : ℂ) : ℂ :=
  (oscSignedDiff 1 t z) ^ (α : ℂ) * (oscSignedDiff (-1) t z) ^ (β : ℂ) *
    (Complex.exp (-((if t < 1 then 0 else Complex.I * Real.pi) * (α : ℂ))) *
      Complex.exp ((if t < -1 then Complex.I * Real.pi else 0) * (β : ℂ))) / (z - Real.cos γ)
private theorem continuousAt_localOscAmpUpper (α β : ℝ) {γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ContinuousAt (localOscAmpUpper α β γ t) (t : ℂ) := by
  have hc (c : ℝ) : Continuous (oscSignedDiff c t) := by
    unfold oscSignedDiff; split_ifs <;> fun_prop
  have hr (c : ℝ) (hne : t ≠ c) : oscSignedDiff c t (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [oscSignedDiff_ofReal, Complex.ofReal_re]; exact abs_pos.mpr (sub_ne_zero.mpr hne)))
  exact ((((hc 1).continuousAt.cpow continuousAt_const (hr 1 ht2)).mul
    ((hc (-1)).continuousAt.cpow continuousAt_const (hr (-1) ht1))).mul continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (by exact_mod_cast htc))

private theorem tendsto_oscAmplitude_local (α β : ℝ) {γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    Tendsto (oscAmplitude α β γ) (𝓝[oscUpperHalf] (t : ℂ))
      (𝓝 (localOscAmpUpper α β γ t (t : ℂ))) := by
  refine ((continuousAt_localOscAmpUpper α β ht1 htc ht2).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzim : 0 < z.im := mem_oscUpperHalf_iff.mp hz
  have hne (c : ℝ) : oscSignedDiff c t z ≠ 0 := fun h0 ↦ by
    dsimp [oscSignedDiff] at h0
    split_ifs at h0 <;> exact hzim.ne' (by simpa using congrArg Complex.im h0)
  rw [oscAmplitude_def, show (1 : ℂ) - z = ((1 : ℝ) : ℂ) - z by simp,
    show z + (1 : ℂ) = z - ((-1 : ℝ) : ℂ) by push_cast; ring,
    Complex.cpow_def_of_ne_zero (fun h ↦ hzim.ne' (by simpa using congrArg Complex.im h)),
    Complex.cpow_def_of_ne_zero (fun h ↦ hzim.ne' (by simpa using congrArg Complex.im h)),
    (clog_oscSignedDiff_eq 1 t hzim).2, (clog_oscSignedDiff_eq (-1) t hzim).1, sub_eq_add_neg,
    add_mul, neg_mul, add_mul, Complex.exp_add, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero (hne 1), ← Complex.cpow_def_of_ne_zero (hne (-1)),
    localOscAmpUpper]; ring
/-- Upper-half-plane limit of `oscAmplitude α β γ` at `t ∈ ℝ \ {-1, cos γ, 1}`. -/
theorem tendsto_oscAmplitude_nhdsWithin_oscUpperHalf (α β : ℝ) {γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    Tendsto (oscAmplitude α β γ) (𝓝[oscUpperHalf] (t : ℂ)) (𝓝 (oscAmplitudeUpper α β γ t)) := by
  have hlim := tendsto_oscAmplitude_local α β ht1 htc ht2
  have := nhdsWithin_oscUpperHalf_neBot t
  rwa [oscAmplitudeUpper_def, oscUpperLimit_def, hlim.limUnder_eq]
/-- Continuity of `oscAmplitudeUpper α β γ` at `t ∈ ℝ \ {-1, cos γ, 1}`. -/
theorem continuousAt_oscAmplitudeUpper (α β : ℝ) {γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ContinuousAt (oscAmplitudeUpper α β γ) t := by
  have hev : ∀ c : ℝ, t ≠ c → ∀ᶠ s in 𝓝 t, (s < c) = (t < c) := fun c hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [gt_mem_nhds h] with s hs; simp [hs, h]
    · filter_upwards [lt_mem_nhds h] with s hs; simp [not_lt.mpr hs.le, not_lt.mpr h.le]
  refine ((continuousAt_localOscAmpUpper α β ht1 htc ht2).comp
    Complex.continuous_ofReal.continuousAt).congr ?_
  filter_upwards [compl_three_mem_nhds ht1 htc ht2, hev (-1) ht1, hev 1 ht2] with s hs he1 he2
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  have := nhdsWithin_oscUpperHalf_neBot s
  rw [tendsto_nhds_unique (tendsto_oscAmplitude_nhdsWithin_oscUpperHalf α β hs.1 hs.2.1 hs.2.2)
    (tendsto_oscAmplitude_local α β hs.1 hs.2.1 hs.2.2)]
  simp only [Function.comp_apply, localOscAmpUpper, oscSignedDiff, he1, he2]
/-- Exact modulus `‖oscAmplitudeUpper α β γ t‖ = |1 - t| ^ α * |t + 1| ^ β / |t - cos γ|`. -/
theorem norm_oscAmplitudeUpper (α β : ℝ) {γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ‖oscAmplitudeUpper α β γ t‖ = |1 - t| ^ α * |t + 1| ^ β / |t - Real.cos γ| := by
  have := nhdsWithin_oscUpperHalf_neBot t
  rw [tendsto_nhds_unique (tendsto_oscAmplitude_nhdsWithin_oscUpperHalf α β ht1 htc ht2)
    (tendsto_oscAmplitude_local α β ht1 htc ht2)]
  have hexp (r : ℝ) : ‖Complex.exp (Complex.I * Real.pi * (r : ℂ))‖ = 1 := by
    rw [show Complex.I * Real.pi * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖Complex.exp (-((if t < 1 then 0 else Complex.I * Real.pi) * (α : ℂ)))‖ = 1 := by
    split_ifs; · simp
    · simpa [Complex.ofReal_neg, mul_neg] using hexp (-α)
  have h2 : ‖Complex.exp ((if t < -1 then Complex.I * Real.pi else 0) * (β : ℂ))‖ = 1 := by
    split_ifs; · exact hexp β
    · simp
  simp only [localOscAmpUpper, oscSignedDiff_ofReal, norm_div, norm_mul, h1, h2, mul_one,
    Complex.norm_cpow_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_abs,
    abs_sub_comm t 1, sub_neg_eq_add]

private theorem cos_mem_Ioo_of_pos_of_lt_pi {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    Real.cos γ ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hγ0.le, hγπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hγπ,
    by simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hγ0.le, hγπ.le⟩ hγ0⟩
private theorem osc_cos_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) : 0 ≤ Real.cos γ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩
private theorem osc_cos_half_gt_half {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    1 / 2 < Real.cos (γ / 2) := by
  simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith : γ / 2 < Real.pi / 3)
private def localOscPhaseIm (γ t : ℝ) : ℝ :=
  (if t < Real.cos γ then Real.pi else 0) + (if t < 1 then 0 else Real.pi) -
    (if t < -1 then Real.pi else 0) - (Real.pi - γ)
private def localOscPhaseUpper (γ t : ℝ) (z : ℂ) : ℂ :=
  Complex.log (oscSignedDiff (Real.cos γ) t z) - Complex.log (oscSignedDiff 1 t z) -
    Complex.log (oscSignedDiff (-1) t z) + (Real.log 2 : ℂ) + Complex.I * (localOscPhaseIm γ t : ℂ)
private theorem localOscPhaseUpper_ofReal (γ : ℝ) {t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    localOscPhaseUpper γ t (t : ℂ) = (Real.log (2 * |t - Real.cos γ| / |t ^ 2 - 1|) : ℂ) +
      Complex.I * (localOscPhaseIm γ t : ℂ) := by
  have hac : 0 < |t - Real.cos γ| := abs_pos.mpr (sub_ne_zero.mpr htc)
  have ha1 : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht2)
  have ha2 : 0 < |t - -1| := abs_pos.mpr (sub_ne_zero.mpr ht1)
  rw [localOscPhaseUpper, oscSignedDiff_ofReal, oscSignedDiff_ofReal, oscSignedDiff_ofReal,
    ← Complex.ofReal_log hac.le, ← Complex.ofReal_log ha1.le, ← Complex.ofReal_log ha2.le,
    show Real.log (2 * |t - Real.cos γ| / |t ^ 2 - 1|) =
      Real.log |t - Real.cos γ| - Real.log |t - 1| - Real.log |t - -1| + Real.log 2 by
      rw [show |t ^ 2 - 1| = |t - 1| * |t - -1| by rw [show t ^ 2 - 1 = (t - 1) * (t - -1) by ring,
        abs_mul], Real.log_div (by positivity) (mul_pos ha1 ha2).ne',
        Real.log_mul two_ne_zero hac.ne', Real.log_mul ha1.ne' ha2.ne']; ring]; push_cast; ring

private theorem exists_local_oscW_extension {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    ∃ (δ₀ : ℝ) (s : ℂ), 0 < δ₀ ∧ s ^ 2 = 1 ∧
      ContinuousOn (fun z ↦ s * localOscPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹))
        (Metric.ball (t : ℂ) δ₀) ∧ ∀ z ∈ Metric.ball (t : ℂ) δ₀, 0 < z.im →
        oscW γ z = s * localOscPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹) := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  have hphase_eq : ∀ {z : ℂ}, 0 < z.im →
      localOscPhaseUpper γ t z = oscPhase γ z - oscPhase γ (oscSaddlePlus γ) := fun {z} hz ↦ by
    rw [oscPhase_def, oscPhase_saddlePlus hγ0 hγπ, show (1 : ℂ) - z = ((1 : ℝ) : ℂ) - z by simp,
      show z + (1 : ℂ) = z - ((-1 : ℝ) : ℂ) by push_cast; ring,
      (clog_oscSignedDiff_eq (Real.cos γ) t hz).1, (clog_oscSignedDiff_eq 1 t hz).2,
      (clog_oscSignedDiff_eq (-1) t hz).1, localOscPhaseUpper, localOscPhaseIm]
    split_ifs <;> push_cast <;> ring
  have hslit : localOscPhaseUpper γ t (t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, localOscPhaseUpper_ofReal γ ht1 htc ht2]; right
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, localOscPhaseIm]; split_ifs <;> linarith
  have hclog (c : ℝ) (hc : t ≠ c) :
      ∀ᶠ z in 𝓝 (t : ℂ), ContinuousAt (fun w ↦ Complex.log (oscSignedDiff c t w)) z := by
    have hcont : Continuous (oscSignedDiff c t) := by unfold oscSignedDiff; split_ifs <;> fun_prop
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ))
      (Complex.continuous_re.comp hcont)).mem_nhds (by
        change (0 : ℝ) < (oscSignedDiff c t (t : ℂ)).re
        rw [oscSignedDiff_ofReal, Complex.ofReal_re]; exact abs_pos.mpr (sub_ne_zero.mpr hc))]
      with z hz using hcont.continuousAt.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  have hev_cont : ∀ᶠ z in 𝓝 (t : ℂ), ContinuousAt (localOscPhaseUpper γ t) z := by
    filter_upwards [hclog (Real.cos γ) htc, hclog 1 ht2, hclog (-1) ht1] with z hc1 hc2 hc3 using
      (((hc1.sub hc2).sub hc3).add continuousAt_const).add continuousAt_const
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev_cont.and (hev_cont.self_of_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)))
  let R : ℂ → ℂ := fun z ↦ localOscPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹)
  have hR_cont : ContinuousOn R (Metric.ball (t : ℂ) δ₀) := fun z hz ↦
    ((hball z hz).1.cpow continuousAt_const (hball z hz).2).continuousWithinAt
  have hR_sq (z : ℂ) : (R z) ^ 2 = localOscPhaseUpper γ t z :=
    Complex.cpow_nat_inv_pow _ two_ne_zero
  have hR_ne (z : ℂ) (hz : z ∈ Metric.ball (t : ℂ) δ₀) : R z ≠ 0 := fun h0 ↦
    Complex.slitPlane_ne_zero (hball z hz).2 (by simpa [h0] using (hR_sq z).symm)
  let m : ℝ := min (δ₀ / 2) (Real.sin γ / 2); let z₀ : ℂ := (t : ℂ) + (m : ℂ) * Complex.I
  have hm_pos : 0 < m := lt_min (half_pos hδ₀) (half_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ))
  have hz₀_im : 0 < z₀.im := by simp [z₀, hm_pos]
  have hz₀_ball : z₀ ∈ Metric.ball (t : ℂ) δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; simp only [z₀, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hm_pos.le]
    linarith [min_le_left (δ₀ / 2) (Real.sin γ / 2)]
  let s : ℂ := oscW γ z₀ / R z₀; have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]; rw [div_pow, oscW_sq hγ0 hγπ (mem_oscUpperHalf_iff.mpr hz₀_im),
      ← hphase_eq hz₀_im, ← hR_sq, div_self (pow_ne_zero 2 (hR_ne z₀ hz₀_ball))]
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_sq
  refine ⟨δ₀, s, hδ₀, hs_sq, continuousOn_const.mul hR_cont, fun z hz hzim ↦ ?_⟩
  let seg : ℝ → ℂ := fun u ↦ (1 - u) • z₀ + u • z
  have hseg_ball (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) : seg u ∈ Metric.ball (t : ℂ) δ₀ := by
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact convex_ball (t : ℂ) δ₀ hz₀_ball hz (by linarith [hu.2]) hu.1 (by ring)
  have hseg_im (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) : 0 < (seg u).im := by
    rw [Set.uIcc_of_le zero_le_one] at hu; simp only [seg, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · simpa using hz₀_im
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hz₀_im.le)
        (mul_pos hupos hzim)
  have hq0 : oscW γ (seg 0) / (s * R (seg 0)) = 1 := by
    simp only [seg, sub_zero, one_smul, zero_smul, add_zero]
    have hw0 : oscW γ z₀ ≠ 0 := (oscW_eq_zero_iff γ z₀).not.mpr fun h ↦ by
      have him := congrArg Complex.im h; rw [oscSaddlePlus_im] at him; simp [z₀] at him
      linarith [min_le_right (δ₀ / 2) (Real.sin γ / 2)]
    dsimp only [s]; field_simp [hR_ne z₀ hz₀_ball, hw0]
  have hq1 := eq_one_of_sq_eq_one_uIcc_osc (q := fun u ↦ oscW γ (seg u) / (s * R (seg u)))
    (((differentiableOn_oscW hγ0 hγπ).continuousOn.comp (by fun_prop : Continuous seg).continuousOn
      fun u hu ↦ mem_oscUpperHalf_iff.mpr (hseg_im u hu)).div
      (continuousOn_const.mul (hR_cont.comp (by fun_prop : Continuous seg).continuousOn hseg_ball))
      fun u hu ↦ mul_ne_zero hs_ne (hR_ne _ (hseg_ball u hu)))
    (fun u hu ↦ by
      rw [div_pow, mul_pow, hs_sq, one_mul,
        oscW_sq hγ0 hγπ (mem_oscUpperHalf_iff.mpr (hseg_im u hu)), ← hphase_eq (hseg_im u hu),
        ← hR_sq, div_self (pow_ne_zero 2 (hR_ne _ (hseg_ball u hu)))]) hq0
  rwa [show seg 1 = z by simp [seg], div_eq_one_iff_eq (mul_ne_zero hs_ne (hR_ne z hz))] at hq1
private theorem oscW_tendsto_local {γ : ℝ} {F : ℂ → ℂ} {t : ℂ} {δ₀ : ℝ}
    (hcont : ContinuousOn F (Metric.ball t δ₀)) {u : ℝ} (hu : (u : ℂ) ∈ Metric.ball t δ₀)
    (heq : ∀ z ∈ Metric.ball t δ₀, 0 < z.im → oscW γ z = F z) :
    Tendsto (oscW γ) (𝓝[oscUpperHalf] (u : ℂ)) (𝓝 (F (u : ℂ))) :=
  ((hcont.continuousAt (Metric.isOpen_ball.mem_nhds hu)).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hu), self_mem_nhdsWithin]
        with z hz hzim using (heq z hz (mem_oscUpperHalf_iff.mp hzim)).symm)
/-- Upper-half-plane limit of `oscW γ` at `t ∈ ℝ \ {-1, cos γ, 1}` (`0 < γ < π`). -/
theorem tendsto_oscW_nhdsWithin_oscUpperHalf {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    Tendsto (oscW γ) (𝓝[oscUpperHalf] (t : ℂ)) (𝓝 (oscWUpper γ t)) := by
  obtain ⟨δ₀, _, hδ₀, _, hcont, heq⟩ := exists_local_oscW_extension hγ0 hγπ ht1 htc ht2
  have hlim := oscW_tendsto_local hcont (Metric.mem_ball_self hδ₀) heq
  have := nhdsWithin_oscUpperHalf_neBot t; rwa [oscWUpper_def, oscUpperLimit_def, hlim.limUnder_eq]
/-- Continuity of `oscWUpper γ` at `t ∈ ℝ \ {-1, cos γ, 1}` (`0 < γ < π`). -/
theorem continuousAt_oscWUpper {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) : ContinuousAt (oscWUpper γ) t := by
  obtain ⟨δ₀, _, hδ₀, _, hcont, heq⟩ := exists_local_oscW_extension hγ0 hγπ ht1 htc ht2
  refine ((hcont.continuousAt (Metric.ball_mem_nhds (t : ℂ) hδ₀)).comp
    Complex.continuous_ofReal.continuousAt).congr ?_
  filter_upwards [compl_three_mem_nhds ht1 htc ht2, Metric.ball_mem_nhds t hδ₀] with u hu huball
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  have huballC : (u : ℂ) ∈ Metric.ball (t : ℂ) δ₀ := by
    rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← Real.dist_eq, ← Metric.mem_ball]
  have := nhdsWithin_oscUpperHalf_neBot u
  exact (tendsto_nhds_unique (tendsto_oscW_nhdsWithin_oscUpperHalf hγ0 hγπ hu.1 hu.2.1 hu.2.2)
    (oscW_tendsto_local hcont huballC heq)).symm
/-- Unified formula for `(oscWUpper γ t) ^ 2` across `ℝ \ {-1, cos γ, 1}` (`0 < γ < π`). -/
theorem oscWUpper_sq {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) :
    (oscWUpper γ t) ^ 2 = (Real.log (2 * |t - Real.cos γ| / |t ^ 2 - 1|) : ℂ) + Complex.I *
      ((if t < Real.cos γ then Real.pi else 0) + (if t < 1 then 0 else Real.pi) -
        (if t < -1 then Real.pi else 0) - (Real.pi - γ) : ℝ) := by
  obtain ⟨δ₀, s, hδ₀, hs2, hcont, heq⟩ := exists_local_oscW_extension hγ0 hγπ ht1 htc ht2
  have := nhdsWithin_oscUpperHalf_neBot t
  rw [tendsto_nhds_unique (tendsto_oscW_nhdsWithin_oscUpperHalf hγ0 hγπ ht1 htc ht2)
    (oscW_tendsto_local hcont (Metric.mem_ball_self hδ₀) heq), mul_pow, hs2, one_mul,
    Complex.cpow_nat_inv_pow _ two_ne_zero, localOscPhaseUpper_ofReal γ ht1 htc ht2,
    localOscPhaseIm]
/-- Formula `(oscWUpper γ t) ^ 2 = log (2 * (t - cos γ) / (t ^ 2 - 1)) + i * γ` for `1 < t`. -/
theorem oscWUpper_sq_of_gt_one {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (ht : 1 < t) :
    (oscWUpper γ t) ^ 2 =
      (Real.log (2 * (t - Real.cos γ) / (t ^ 2 - 1)) : ℂ) + Complex.I * γ := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  rw [oscWUpper_sq hγ0 hγπ (by linarith) (by linarith [hcos.2]) ht.ne',
    abs_of_pos (by linarith [hcos.2]), abs_of_pos (by nlinarith : 0 < t ^ 2 - 1)]
  split_ifs <;> first | linarith [hcos.2] | (push_cast; ring)
/-- Formula `(oscWUpper γ t) ^ 2 = log (2 * (t - cos γ) / (1 - t ^ 2)) - i * (π - γ)` on
`(cos γ, 1)`. -/
theorem oscWUpper_sq_of_mem_Ioo_cos_one {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht : t ∈ Set.Ioo (Real.cos γ) 1) : (oscWUpper γ t) ^ 2 =
      (Real.log (2 * (t - Real.cos γ) / (1 - t ^ 2)) : ℂ) - Complex.I * (Real.pi - γ) := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  rw [oscWUpper_sq hγ0 hγπ (by linarith [hcos.1, ht.1]) ht.1.ne' ht.2.ne,
    abs_of_pos (by linarith [ht.1]),
    show |t ^ 2 - 1| = 1 - t ^ 2 by rw [abs_of_neg (by nlinarith [hcos.1, ht.1, ht.2])]; ring]
  split_ifs <;> first | linarith [hcos.1, ht.1, ht.2] | (push_cast; ring)
/-- Formula `(oscWUpper γ t) ^ 2 = log (2 * (cos γ - t) / (1 - t ^ 2)) + i * γ` on `(-1, cos γ)`. -/
theorem oscWUpper_sq_of_mem_Ioo_neg_one_cos {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (ht : t ∈ Set.Ioo (-1 : ℝ) (Real.cos γ)) : (oscWUpper γ t) ^ 2 =
      (Real.log (2 * (Real.cos γ - t) / (1 - t ^ 2)) : ℂ) + Complex.I * γ := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  rw [oscWUpper_sq hγ0 hγπ ht.1.ne' ht.2.ne (by linarith [hcos.2, ht.2]),
    show |t - Real.cos γ| = Real.cos γ - t by rw [abs_of_neg (by linarith [ht.2])]; ring,
    show |t ^ 2 - 1| = 1 - t ^ 2 by rw [abs_of_neg (by nlinarith [hcos.2, ht.1, ht.2])]; ring]
  split_ifs <;> first | linarith [hcos.2, ht.1, ht.2] | (push_cast; ring)
/-- Formula `(oscWUpper γ t) ^ 2 = log (2 * (cos γ - t) / (t ^ 2 - 1)) - i * (π - γ)` (`t < -1`). -/
theorem oscWUpper_sq_of_lt_neg_one {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) (ht : t < -1) :
    (oscWUpper γ t) ^ 2 =
      (Real.log (2 * (Real.cos γ - t) / (t ^ 2 - 1)) : ℂ) - Complex.I * (Real.pi - γ) := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  rw [oscWUpper_sq hγ0 hγπ ht.ne (by linarith [hcos.1]) (by linarith),
    show |t - Real.cos γ| = Real.cos γ - t by rw [abs_of_neg (by linarith [hcos.1])]; ring,
    abs_of_pos (by nlinarith : 0 < t ^ 2 - 1)]
  split_ifs <;> first | linarith [hcos.1] | (push_cast; ring)
/-- Algebraic formula for `‖w‖ ^ 2` and `|w.im|` from the real and imaginary parts of `w ^ 2`. -/
theorem norm_sq_and_abs_im_of_sq_eq {w : ℂ} {A B : ℝ}
    (h : w ^ 2 = (A : ℂ) + Complex.I * (B : ℂ)) : ‖w‖ ^ 2 = Real.sqrt (A ^ 2 + B ^ 2) ∧
      |w.im| = Real.sqrt ((Real.sqrt (A ^ 2 + B ^ 2) - A) / 2) := by
  have hre : w.re ^ 2 - w.im ^ 2 = A := by
    have h' := congrArg Complex.re h; simp [sq] at h'; linarith
  have him : 2 * w.re * w.im = B := by have h' := congrArg Complex.im h; simp [sq] at h'; linarith
  have hsum : w.re ^ 2 + w.im ^ 2 = Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [← show (w.re ^ 2 + w.im ^ 2) ^ 2 = A ^ 2 + B ^ 2 by
      linear_combination (w.re ^ 2 - w.im ^ 2 + A) * hre + (2 * w.re * w.im + B) * him,
      Real.sqrt_sq (by positivity)]
  refine ⟨by rw [Complex.sq_norm, Complex.normSq_apply]; linarith, ?_⟩
  rw [← Real.sqrt_sq_eq_abs, show w.im ^ 2 = (Real.sqrt (A ^ 2 + B ^ 2) - A) / 2 by linarith]
/-! ### Section 2: Admissible `ε` Bound and Semicircular Arc Parameterizations -/
private theorem sin_eq_two_sin_cos_half (γ : ℝ) :
    Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
  simpa [mul_div_cancel₀ γ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (γ / 2)
private theorem cos_eq_two_cos_half_sq_sub_one (γ : ℝ) :
    Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
  simpa [mul_div_cancel₀ γ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (γ / 2)
/-- Half-angle sine comparison `sin γ / 2 ≤ sin (γ / 2)` for `0 ≤ γ ≤ π`. -/
theorem sin_div_two_le_sin_half {γ : ℝ} (hγ0 : 0 ≤ γ) (hγπ : γ ≤ Real.pi) :
    Real.sin γ / 2 ≤ Real.sin (γ / 2) := by
  rw [sin_eq_two_sin_cos_half]; nlinarith [Real.cos_le_one (γ / 2),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ γ / 2) (by linarith)]
/-- Strict half-angle sine comparison `sin γ / 2 < sin (γ / 2)` for `0 < γ < π`. -/
theorem sin_div_two_lt_sin_half {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    Real.sin γ / 2 < Real.sin (γ / 2) := by
  rw [sin_eq_two_sin_cos_half]; nlinarith [
    Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < γ / 2) (by linarith),
    (cos_mem_Ioo_of_pos_of_lt_pi (γ := γ / 2) (by linarith) (by linarith)).2]
/-- Linear sine lower bound `γ / 2 ≤ sin γ` for `0 ≤ γ ≤ π / 2`. -/
theorem half_mul_le_sin {γ : ℝ} (hγ0 : 0 ≤ γ) (hγπ : γ ≤ Real.pi / 2) : γ / 2 ≤ Real.sin γ := by
  nlinarith [Real.mul_le_sin hγ0 hγπ,
    (div_le_div_iff₀ two_pos Real.pi_pos).mpr (by linarith [Real.pi_lt_four] : 1 * Real.pi ≤ 2 * 2)]
/-- Admissible upper bound on the small contour-radius parameter `ε`. -/
def oscEpsBound (γ : ℝ) : ℝ :=
  min (2 * Real.sin (γ / 2) ^ 2 - Real.sin γ ^ 2 / 8) (min (Real.exp (-32))
    (min (Real.sqrt (1 - Real.cos γ)) ((1 - Real.cos γ) / (18 * Real.exp (Real.pi - γ)))))
theorem oscEpsBound_def (γ : ℝ) : oscEpsBound γ =
    min (2 * Real.sin (γ / 2) ^ 2 - Real.sin γ ^ 2 / 8) (min (Real.exp (-32))
      (min (Real.sqrt (1 - Real.cos γ))
        ((1 - Real.cos γ) / (18 * Real.exp (Real.pi - γ))))) := by rfl
private theorem one_sub_cos_eq_two_sin_half_sq (γ : ℝ) :
    1 - Real.cos γ = 2 * Real.sin (γ / 2) ^ 2 := by
  linarith [cos_eq_two_cos_half_sq_sub_one γ, Real.sin_sq_add_cos_sq (γ / 2)]
private theorem one_add_cos_eq_two_cos_half_sq (γ : ℝ) :
    Real.cos γ + 1 = 2 * Real.cos (γ / 2) ^ 2 := by linarith [cos_eq_two_cos_half_sq_sub_one γ]
/-- Strict positivity of `oscEpsBound γ` for `0 < γ ≤ π / 2`. -/
theorem oscEpsBound_pos {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) : 0 < oscEpsBound γ := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hs2 : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1c : 0 < 1 - Real.cos γ := by rw [one_sub_cos_eq_two_sin_half_sq]; positivity
  exact lt_min (by nlinarith [sin_div_two_le_sin_half hγ0.le hlt.le,
      Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le, sq_pos_of_pos hs2])
    (lt_min (Real.exp_pos _) (lt_min (Real.sqrt_pos.mpr h1c) (div_pos h1c (by positivity))))
/-- Parameterization `z(θ) = cos γ + 4 e * exp (i θ)` of the outer upper semicircle `Γ_o^+`. -/
def oscOuterArcParam (γ θ : ℝ) : ℂ :=
  (Real.cos γ : ℂ) + ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem oscOuterArcParam_def (γ θ : ℝ) : oscOuterArcParam γ θ =
    (Real.cos γ : ℂ) + ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
/-- Parameterization `z(θ) = 1 + ε * exp (i θ)` of the small upper semicircle `Γ_1^+`. -/
def oscPlusOneArcParam (ε θ : ℝ) : ℂ := 1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem oscPlusOneArcParam_def (ε θ : ℝ) :
    oscPlusOneArcParam ε θ = 1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
/-- Parameterization `z(θ) = cos γ + (sin² γ / 8) * exp (i θ)` of `Γ_x^+`. -/
def oscCenterArcParam (γ θ : ℝ) : ℂ :=
  (Real.cos γ : ℂ) + ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem oscCenterArcParam_def (γ θ : ℝ) : oscCenterArcParam γ θ =
    (Real.cos γ : ℂ) + ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
/-- Parameterization `z(θ) = -1 + ε * exp (i θ)` of the small upper semicircle `Γ_{-1}^+`. -/
def oscMinusOneArcParam (ε θ : ℝ) : ℂ := -1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
theorem oscMinusOneArcParam_def (ε θ : ℝ) :
    oscMinusOneArcParam ε θ = -1 + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl
private theorem deriv_arc_param (c : ℂ) (r θ : ℝ) :
    deriv (fun t : ℝ ↦ c + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) θ =
      Complex.I * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  have h : HasDerivAt (fun t : ℝ ↦ c + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      (((r : ℂ) * (Complex.I * (1 : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) θ := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp).const_mul (r : ℂ)).const_add c
  rw [h.deriv]; ring
/-- Derivative of `oscOuterArcParam γ` with respect to `θ`. -/
theorem deriv_oscOuterArcParam (γ θ : ℝ) : deriv (oscOuterArcParam γ) θ =
    Complex.I * ((4 * Real.exp 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  deriv_arc_param (Real.cos γ) (4 * Real.exp 1) θ
/-- Derivative of `oscPlusOneArcParam ε` with respect to `θ`. -/
theorem deriv_oscPlusOneArcParam (ε θ : ℝ) :
    deriv (oscPlusOneArcParam ε) θ = Complex.I * (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  deriv_arc_param 1 ε θ
/-- Derivative of `oscCenterArcParam γ` with respect to `θ`. -/
theorem deriv_oscCenterArcParam (γ θ : ℝ) : deriv (oscCenterArcParam γ) θ =
    Complex.I * ((Real.sin γ ^ 2 / 8 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  deriv_arc_param (Real.cos γ) (Real.sin γ ^ 2 / 8) θ
/-- Derivative of `oscMinusOneArcParam ε` with respect to `θ`. -/
theorem deriv_oscMinusOneArcParam (ε θ : ℝ) :
    deriv (oscMinusOneArcParam ε) θ = Complex.I * (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  deriv_arc_param (-1) ε θ
private theorem arc_im_pos {c : ℂ} (hc : c.im = 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (c + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ oscUpperHalf := by
  rw [mem_oscUpperHalf_iff, mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_im, hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    add_zero, zero_add]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
/-- Every point of `oscOuterArcParam γ` on `(0, π)` lies in `oscUpperHalf`. -/
theorem oscOuterArcParam_mem_oscUpperHalf {γ θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    oscOuterArcParam γ θ ∈ oscUpperHalf := arc_im_pos (Complex.ofReal_im _) (by positivity) hθ
/-- For `0 < ε`, every point of `oscPlusOneArcParam ε` on `(0, π)` lies in `oscUpperHalf`. -/
theorem oscPlusOneArcParam_mem_oscUpperHalf {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    oscPlusOneArcParam ε θ ∈ oscUpperHalf := arc_im_pos Complex.one_im hε hθ
/-- For `0 < γ < π`, every point of `oscCenterArcParam γ` on `(0, π)` lies in `oscUpperHalf`. -/
theorem oscCenterArcParam_mem_oscUpperHalf {γ θ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) : oscCenterArcParam γ θ ∈ oscUpperHalf :=
  arc_im_pos (Complex.ofReal_im _)
    (div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ)) (by norm_num)) hθ
/-- For `0 < ε`, every point of `oscMinusOneArcParam ε` on `(0, π)` lies in `oscUpperHalf`. -/
theorem oscMinusOneArcParam_mem_oscUpperHalf {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    oscMinusOneArcParam ε θ ∈ oscUpperHalf := arc_im_pos (by simp) hε hθ
/-! ### Section 3: Modulus and Distance Bounds on the Four Semicircles -/
private theorem oscEpsBound_le_terms (γ : ℝ) :
    oscEpsBound γ ≤ 2 * Real.sin (γ / 2) ^ 2 - Real.sin γ ^ 2 / 8 ∧
      oscEpsBound γ ≤ Real.exp (-32) ∧ oscEpsBound γ ≤ Real.sqrt (1 - Real.cos γ) ∧
      oscEpsBound γ ≤ (1 - Real.cos γ) / (18 * Real.exp (Real.pi - γ)) :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
private theorem re_oscW_sq {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) : ((oscW γ z) ^ 2).re =
      Real.log ‖z - Real.cos γ‖ - Real.log ‖1 - z‖ - Real.log ‖z + 1‖ + Real.log 2 := by
  rw [oscW_sq hγ0 hγπ hz, oscPhase_def, oscPhase_saddlePlus hγ0 hγπ]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.log_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.sub_im,
    Complex.ofReal_im, sub_self]; ring
private theorem norm_arc_sub_center (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (c : ℂ)‖ = r := by
  rw [add_sub_cancel_left, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]
private theorem norm_arc_sub_ofReal_bounds (c a : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    abs (|c - a| - r) ≤ ‖(c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ ∧
      ‖(c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ ≤ |c - a| + r := by
  set u : ℂ := ((c - a : ℝ) : ℂ); set v : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hu : ‖u‖ = |c - a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hv : ‖v‖ = r := by rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [show (c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ) = u + v by
    simp only [u, v, Complex.ofReal_sub]; ring]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, (norm_add_le u v).trans_eq (by rw [hu, hv])⟩
  · have h := norm_sub_norm_le v (-u)
    rw [sub_neg_eq_add, norm_neg, hu, hv, add_comm] at h; linarith
  · have h := norm_sub_norm_le u (-v); rw [sub_neg_eq_add, norm_neg, hu, hv] at h; linarith
private theorem dist_arc_ge_sub (c a : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |c - a| - r ≤ ‖(c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ :=
  (le_abs_self _).trans (norm_arc_sub_ofReal_bounds c a hr θ).1
private theorem dist_arc_ge_rsub (c a : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    r - |c - a| ≤ ‖(c : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (a : ℂ)‖ :=
  ((neg_le_abs _).trans_eq' (by ring)).trans (norm_arc_sub_ofReal_bounds c a hr θ).1
private theorem exp_neg_32_lt_quarter : Real.exp (-32) < 1 / 4 := by
  have h2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
  exact (show Real.exp (-32) < (Real.exp 2)⁻¹ by
    rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by norm_num)).trans
      (((inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr h2).trans_eq (by norm_num))
private theorem sqrt_half_neg_log_lt_of_re_gt {w : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < Real.exp (-32)) (hre : -Real.log ε / 2 < (w ^ 2).re) :
    Real.sqrt (-Real.log ε / 2) < ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg w)]; exact Real.sqrt_lt_sqrt
    (by linarith [Real.log_lt_log hε0 hε1, Real.log_exp (-32)])
    (hre.trans_le ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (norm_pow _ 2))))
private theorem one_lt_of_sqrt_half_neg_log_lt {w : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < Real.exp (-32)) (hw : Real.sqrt (-Real.log ε / 2) < ‖w‖) : 1 < ‖w‖ :=
  (Real.lt_sqrt_of_sq_lt (by linarith [Real.log_lt_log hε0 hε1, Real.log_exp (-32)] :
    (1 : ℝ) ^ 2 < -Real.log ε / 2)).trans hw
private theorem quarter_lt_of_sqrt_half_neg_log_lt {w : ℂ} {ε u : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < Real.exp (-32)) (hw : Real.sqrt (-Real.log ε / 2) < ‖w‖)
    (hu : u ∈ Set.Icc (-Real.sqrt (-Real.log ε) / 2) (Real.sqrt (-Real.log ε) / 2)) :
    1 / 4 < ‖w - (u : ℂ)‖ := by
  have hlog : 32 < -Real.log ε := by linarith [Real.log_lt_log hε0 hε1, Real.log_exp (-32)]
  have hs2_lt : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs32 : 4 * Real.sqrt 2 < Real.sqrt (-Real.log ε) := by
    rw [show (4 : ℝ) * Real.sqrt 2 = Real.sqrt 32 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hlog
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hL : Real.sqrt (-Real.log ε / 2) - Real.sqrt (-Real.log ε) / 2 =
      Real.sqrt (-Real.log ε) * (2 - Real.sqrt 2) / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by linarith) 2]; field_simp [hs2_ne]
  have hmul : 2 * (2 - Real.sqrt 2) <
      Real.sqrt (-Real.log ε) * (2 - Real.sqrt 2) / (2 * Real.sqrt 2) := by
    rw [show 2 * (2 - Real.sqrt 2) = (4 * Real.sqrt 2) * (2 - Real.sqrt 2) / (2 * Real.sqrt 2) by
      field_simp [hs2_ne]; ring]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hs32 (by linarith)) (by positivity)
  have hu_abs : ‖(u : ℂ)‖ ≤ Real.sqrt (-Real.log ε) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  linarith [norm_sub_norm_le w (u : ℂ)]
private theorem re_oscW_sq_eq_log_div {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) {z : ℂ}
    (hz : z ∈ oscUpperHalf) (hzc : 0 < ‖z - Real.cos γ‖) (h1z : 0 < ‖1 - z‖) (hz1 : 0 < ‖z + 1‖) :
    ((oscW γ z) ^ 2).re = Real.log (2 * ‖z - Real.cos γ‖ / (‖1 - z‖ * ‖z + 1‖)) := by
  rw [re_oscW_sq hγ0 hγπ hz, Real.log_div (by positivity) (by positivity),
    Real.log_mul two_ne_zero hzc.ne', Real.log_mul h1z.ne' hz1.ne']; ring
private theorem norm_sub_ofReal_pos_of_mem_oscUpperHalf {z : ℂ} (hz : z ∈ oscUpperHalf) (c : ℝ) :
    0 < ‖z - (c : ℂ)‖ :=
  norm_pos_iff.mpr fun h0 ↦ (mem_oscUpperHalf_iff.mp hz).ne' (by simpa using congrArg Complex.im h0)
/-- Stronger modulus lower bound `√(-log ε / 2) < ‖oscW γ (oscMinusOneArcParam ε θ)‖` on `Γ_{-1}^+`
for `0 < γ ≤ π / 2`, `0 < ε < oscEpsBound γ`, and `θ ∈ (0, π)`. -/
theorem sqrt_half_neg_log_lt_norm_oscW_oscMinusOneArcParam {γ ε θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt (-Real.log ε / 2) < ‖oscW γ (oscMinusOneArcParam ε θ)‖ := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hz := oscMinusOneArcParam_mem_oscUpperHalf hε0 hθ; have hc_nn := osc_cos_nonneg hγ0 hγπ
  have heps_e32 : ε < Real.exp (-32) := hε.trans_le (oscEpsBound_le_terms γ).2.1
  have heps_lt : ε < 1 / 4 := heps_e32.trans exp_neg_32_lt_quarter; set z := oscMinusOneArcParam ε θ
  have hz_eq : z = ((-1 : ℝ) : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    simp [z, oscMinusOneArcParam_def]
  have hz1 : ‖z + 1‖ = ε := by simpa [hz_eq, sub_neg_eq_add] using norm_arc_sub_center (-1) hε0.le θ
  have h1z : ‖1 - z‖ ≤ 2 + ε := by
    rw [norm_sub_rev, hz_eq, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp]
    exact (norm_arc_sub_ofReal_bounds (-1) 1 hε0.le θ).2.trans_eq (by norm_num)
  have hzc_ge : 1 + Real.cos γ - ε ≤ ‖z - Real.cos γ‖ := by
    have h := dist_arc_ge_sub (-1) (Real.cos γ) hε0.le θ
    rw [show |-1 - Real.cos γ| = 1 + Real.cos γ by rw [abs_of_neg (by linarith)]; ring] at h
    simpa [hz_eq] using h
  have h1z_pos : 0 < ‖1 - z‖ := by
    rw [norm_sub_rev]; simpa using norm_sub_ofReal_pos_of_mem_oscUpperHalf hz 1
  have hprod : (2 / 3 : ℝ) / ε ≤ 2 * ‖z - Real.cos γ‖ / (‖1 - z‖ * ‖z + 1‖) := by
    rw [hz1, show (2 / 3 : ℝ) / ε = (2 * (3 / 4)) / ((9 / 4) * ε) by field_simp; ring]
    exact div_le_div₀ (by positivity) (by linarith) (mul_pos h1z_pos hε0)
      (mul_le_mul_of_nonneg_right (by linarith) hε0.le)
  refine sqrt_half_neg_log_lt_of_re_gt hε0 heps_e32 ?_
  rw [re_oscW_sq_eq_log_div hγ0 hlt hz (by linarith) h1z_pos (by rw [hz1]; exact hε0)]
  have hlog_ge := Real.log_le_log (by positivity) hprod
  rw [Real.log_div (by norm_num) hε0.ne'] at hlog_ge
  have hlog23 : -1 < Real.log (2 / 3) := by
    rw [show (-1 : ℝ) = Real.log (Real.exp (-1)) by rw [Real.log_exp], Real.exp_neg]
    exact Real.log_lt_log (by positivity)
      ((inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_two]))
  linarith [Real.log_lt_log hε0 heps_e32, Real.log_exp (-32)]
/-- Modulus lower bound `1 < ‖oscW γ (oscMinusOneArcParam ε θ)‖` on `Γ_{-1}^+`. -/
theorem one_lt_norm_oscW_oscMinusOneArcParam {γ ε θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) : 1 < ‖oscW γ (oscMinusOneArcParam ε θ)‖ :=
  one_lt_of_sqrt_half_neg_log_lt hε0 (hε.trans_le (oscEpsBound_le_terms γ).2.1)
    (sqrt_half_neg_log_lt_norm_oscW_oscMinusOneArcParam hγ0 hγπ hε0 hε hθ)
/-- Distance lower bound `1 / 4 < ‖oscW γ (oscMinusOneArcParam ε θ) - u‖` on `Γ_{-1}^+`. -/
theorem quarter_lt_norm_oscW_sub_oscMinusOneArcParam {γ ε θ u : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hu : u ∈ Set.Icc (-Real.sqrt (-Real.log ε) / 2) (Real.sqrt (-Real.log ε) / 2)) :
    1 / 4 < ‖oscW γ (oscMinusOneArcParam ε θ) - (u : ℂ)‖ :=
  quarter_lt_of_sqrt_half_neg_log_lt hε0 (hε.trans_le (oscEpsBound_le_terms γ).2.1)
    (sqrt_half_neg_log_lt_norm_oscW_oscMinusOneArcParam hγ0 hγπ hε0 hε hθ) hu
/-- Stronger modulus lower bound `√(-log ε / 2) < ‖oscW γ (oscPlusOneArcParam ε θ)‖` on `Γ_1^+`
when `ε ≤ (1 - cos γ) ^ 2 / 8` and `ε < oscEpsBound γ` (`\label{APP:L6}`). -/
theorem sqrt_half_neg_log_lt_norm_oscW_oscPlusOneArcParam {γ ε θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hε_quad : ε ≤ (1 - Real.cos γ) ^ 2 / 8) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt (-Real.log ε / 2) < ‖oscW γ (oscPlusOneArcParam ε θ)‖ := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hz := oscPlusOneArcParam_mem_oscUpperHalf hε0 hθ
  have h1c_pos : 0 < 1 - Real.cos γ := by linarith [(cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt).2]
  have heps_e32 : ε < Real.exp (-32) := hε.trans_le (oscEpsBound_le_terms γ).2.1
  have heps_lt : ε < 1 / 4 := heps_e32.trans exp_neg_32_lt_quarter; set z := oscPlusOneArcParam ε θ
  have hz_eq : z = ((1 : ℝ) : ℂ) + (ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    simp [z, oscPlusOneArcParam_def]
  have h1z : ‖1 - z‖ = ε := by rw [norm_sub_rev, hz_eq]; simpa using norm_arc_sub_center 1 hε0.le θ
  have hz1_le : ‖z + 1‖ ≤ 2 + ε := by
    rw [show z + 1 = z - ((-1 : ℝ) : ℂ) by push_cast; ring, hz_eq]
    exact (norm_arc_sub_ofReal_bounds 1 (-1) hε0.le θ).2.trans_eq (by norm_num)
  have hsqrt_eps : (9 / 4 : ℝ) * Real.sqrt ε ≤ 1 - Real.cos γ := by
    have : ((9 / 4 : ℝ) * Real.sqrt ε) ^ 2 ≤ (1 - Real.cos γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0.le]; nlinarith
    nlinarith [Real.sqrt_nonneg ε]
  have hzc_ge : (1 - Real.cos γ) / 2 ≤ ‖z - Real.cos γ‖ := by
    have h := dist_arc_ge_sub 1 (Real.cos γ) hε0.le θ; rw [abs_of_pos h1c_pos] at h
    exact (by nlinarith [osc_cos_nonneg hγ0 hγπ] : (1 - Real.cos γ) / 2 ≤ 1 - Real.cos γ - ε).trans
      (by simpa [hz_eq] using h)
  have hz1_pos : 0 < ‖z + 1‖ := by
    simpa [sub_neg_eq_add] using norm_sub_ofReal_pos_of_mem_oscUpperHalf hz (-1)
  have hquot : 1 / Real.sqrt ε < 2 * ‖z - Real.cos γ‖ / (‖1 - z‖ * ‖z + 1‖) := by
    rw [h1z, show 1 / Real.sqrt ε = ((9 / 4 : ℝ) * Real.sqrt ε) / ((9 / 4) * ε) by
      rw [div_eq_div_iff (Real.sqrt_pos.mpr hε0).ne' (by positivity)]
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le; nlinarith]
    exact (div_lt_div_of_pos_left (by positivity) (mul_pos hε0 hz1_pos) (by nlinarith)).trans_le
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  refine sqrt_half_neg_log_lt_of_re_gt hε0 heps_e32 ?_
  rw [re_oscW_sq_eq_log_div hγ0 hlt hz (by linarith) (by rw [h1z]; exact hε0) hz1_pos]
  have hlog_gt := Real.log_lt_log (by positivity) hquot
  rw [one_div, Real.log_inv, Real.log_sqrt hε0.le] at hlog_gt
  linarith [Real.log_lt_log hε0 heps_e32, Real.log_exp (-32)]
/-- Modulus lower bound `1 < ‖oscW γ (oscPlusOneArcParam ε θ)‖` on `Γ_1^+` when
`ε ≤ (1 - cos γ) ^ 2 / 8` and `ε < oscEpsBound γ`. -/
theorem one_lt_norm_oscW_oscPlusOneArcParam {γ ε θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hε_quad : ε ≤ (1 - Real.cos γ) ^ 2 / 8) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    1 < ‖oscW γ (oscPlusOneArcParam ε θ)‖ :=
  one_lt_of_sqrt_half_neg_log_lt hε0 (hε.trans_le (oscEpsBound_le_terms γ).2.1)
    (sqrt_half_neg_log_lt_norm_oscW_oscPlusOneArcParam hγ0 hγπ hε0 hε hε_quad hθ)
/-- Distance lower bound `1 / 4 < ‖oscW γ (oscPlusOneArcParam ε θ) - u‖` on `Γ_1^+` when
`ε ≤ (1 - cos γ) ^ 2 / 8`. -/
theorem quarter_lt_norm_oscW_sub_oscPlusOneArcParam {γ ε θ u : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    (hε_quad : ε ≤ (1 - Real.cos γ) ^ 2 / 8) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hu : u ∈ Set.Icc (-Real.sqrt (-Real.log ε) / 2) (Real.sqrt (-Real.log ε) / 2)) :
    1 / 4 < ‖oscW γ (oscPlusOneArcParam ε θ) - (u : ℂ)‖ :=
  quarter_lt_of_sqrt_half_neg_log_lt hε0 (hε.trans_le (oscEpsBound_le_terms γ).2.1)
    (sqrt_half_neg_log_lt_norm_oscW_oscPlusOneArcParam hγ0 hγπ hε0 hε hε_quad hθ) hu
/-- Counterexample showing that without a quadratic smallness bound on `ε` relative to `1 - cos γ`,
there exist `γ ∈ (0, π / 2]`, `ε ∈ (0, oscEpsBound γ)`, `θ ∈ (0, π)`, and
`u ∈ [-√(-log ε) / 2, √(-log ε) / 2]` with `‖oscW γ (oscPlusOneArcParam ε θ) - u‖ = 0`. -/
theorem exists_oscPlusOneArcParam_oscW_sub_eq_zero :
    ∃ (γ ε θ u : ℝ), 0 < γ ∧ γ ≤ Real.pi / 2 ∧ 0 < ε ∧ ε < oscEpsBound γ ∧
      θ ∈ Set.Ioo 0 Real.pi ∧
      u ∈ Set.Icc (-Real.sqrt (-Real.log ε) / 2) (Real.sqrt (-Real.log ε) / 2) ∧
      ‖oscW γ (oscPlusOneArcParam ε θ) - (u : ℂ)‖ = 0 := by
  let γ : ℝ := Real.exp (-30); let u : ℝ := -4; let r : ℝ := Real.exp (-16)
  let z : ℂ := oscSteepestZ γ u; let ε : ℝ := ‖z - 1‖; let θ : ℝ := Complex.arg (z - 1)
  have hγ0 : 0 < γ := Real.exp_pos _; have hγπ : γ ≤ Real.pi / 2 :=
    (Real.exp_lt_one_iff.mpr (by norm_num)).le.trans (by linarith [Real.pi_gt_three])
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hz_up : z ∈ oscUpperHalf := oscSteepestZ_mem_oscUpperHalf hγ0 hγπ u
  have hz_im : 0 < (z - 1).im := by simpa using mem_oscUpperHalf_iff.mp hz_up
  have hz1_ne : z - 1 ≠ 0 := fun h0 ↦ hz_im.ne' (by simpa using congrArg Complex.im h0)
  have hε0 : 0 < ε := norm_pos_iff.mpr hz1_ne; have hθ_mem : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz_im.le) fun h0 ↦
        hz_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2,
      (Complex.arg_le_pi (z - 1)).lt_of_ne fun hpi ↦ hz_im.ne' (Complex.arg_eq_pi_iff.mp hpi).2⟩
  have hz_arc : oscPlusOneArcParam ε θ = z := by
    rw [oscPlusOneArcParam_def, mul_comm Complex.I _]
    linear_combination Complex.norm_mul_exp_arg_mul_I (z - 1)
  have hnorm_prod : ε * ‖z + 1‖ = 2 * r * ‖z - Real.cos γ‖ := by
    have hexp := cexp_oscPhase_sub_saddlePlus hγ0 hlt hz_up
    rw [← oscW_sq hγ0 hlt hz_up, oscW_oscSteepestZ hγ0 hγπ u] at hexp
    have h1 := (div_eq_iff (show 1 - z ^ 2 ≠ 0 by
      rw [show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr hz1_ne) (norm_pos_iff.mp (by
        simpa [sub_neg_eq_add] using norm_sub_ofReal_pos_of_mem_oscUpperHalf hz_up (-1))))).mp
      hexp.symm
    have hrexp : (r : ℂ) * Complex.exp ((u : ℂ) ^ 2) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
      norm_num [r, u]
    have h2 := congrArg (fun w : ℂ ↦ ‖(r : ℂ) * w‖) h1.symm
    rw [← mul_assoc, hrexp, one_mul, show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring,
      norm_mul, norm_neg, show ‖z - 1‖ = ε from rfl,
      show (r : ℂ) * (-2 * oscSaddlePlus γ * (z - Real.cos γ)) =
        -((2 : ℂ) * (r : ℂ) * oscSaddlePlus γ * (z - Real.cos γ)) by ring,
      norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_oscSaddlePlus, mul_one] at h2
    exact h2
  have hz1_ge1 : 1 ≤ ‖z + 1‖ := by
    have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    let W : ℂ := ((1 - r : ℝ) : ℂ) * (1 - (r : ℂ) * Complex.exp (2 * Complex.I * γ))
    have hnorm_v : ‖(r : ℂ) * Complex.exp (2 * Complex.I * γ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        show 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    have hW_re : 0 < W.re := by
      have hv_re : ((r : ℂ) * Complex.exp (2 * Complex.I * γ)).re < 1 :=
        (Complex.re_le_norm _).trans_lt hnorm_v
      dsimp [W]; rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
      exact mul_pos (by linarith) (by linarith)
    have hW_cpow : 0 ≤ (W ^ (2 : ℂ)⁻¹).re := by
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW_re))
      rw [Complex.cpow_def_of_ne_zero (fun h0 ↦ hW_re.ne' (by simp [h0])),
        show Complex.log W * (2 : ℂ)⁻¹ = ((Real.log ‖W‖ / 2 : ℝ) : ℂ) +
          ((W.arg / 2 : ℝ) : ℂ) * Complex.I by rw [Complex.log]; push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩)
    have hbr := oscSteepestZ_eq_oscBranchPlus (γ := γ) (u := u) (by norm_num)
    rw [show -u ^ 2 = (-16 : ℝ) by norm_num] at hbr
    have hz_eq : z = (r : ℂ) * oscSaddlePlus γ + W ^ (2 : ℂ)⁻¹ := by
      dsimp [z]; rw [hbr, oscBranchPlus_def, oscSaddlePlus_def]
      norm_num [u]; dsimp [r, W]; simp [Complex.ofReal_sub]
    have hz_re : 0 ≤ z.re := by
      rw [hz_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, oscSaddlePlus_re]
      exact add_nonneg (mul_nonneg hr0.le (osc_cos_nonneg hγ0 hγπ)) hW_cpow
    have h1 := Complex.re_le_norm (z + 1); simp at h1; linarith
  have h1c_pos : 0 < 1 - Real.cos γ := by linarith [(cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt).2]
  have hzc_le : ‖z - Real.cos γ‖ ≤ ε + (1 - Real.cos γ) := by
    have h := norm_add_le (z - 1) ((1 - Real.cos γ : ℝ) : ℂ)
    rwa [show z - 1 + ((1 - Real.cos γ : ℝ) : ℂ) = z - Real.cos γ by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1c_pos.le] at h
  have hr_lt : r < 1 / 4374 := by
    have hp : (2 : ℝ) ^ 16 < Real.exp 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    rw [show r = (Real.exp 16)⁻¹ by dsimp [r]; rw [← Real.exp_neg], one_div]
    exact inv_lt_inv₀ (Real.exp_pos 16) (by norm_num) |>.mpr (by linarith)
  have hε_le_1c : ε ≤ 3 * r * (1 - Real.cos γ) := by
    nlinarith [mul_le_mul_of_nonneg_left hz1_ge1 hε0.le,
      mul_le_mul_of_nonneg_left hzc_le (by positivity : 0 ≤ 2 * r), Real.exp_pos (-16)]
  have hε_lt_e75 : ε < Real.exp (-75) := by
    have h1c_ub : 1 - Real.cos γ ≤ γ ^ 2 / 2 := by
      rw [one_sub_cos_eq_two_sin_half_sq]
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith : γ / 2 ≤ Real.pi),
        Real.sin_le (show 0 ≤ γ / 2 by positivity)]
    have hγ2 : γ ^ 2 = Real.exp (-60) := by dsimp [γ]; rw [← Real.exp_nat_mul]; norm_num
    refine (show ε ≤ (3 / 2) * (r * Real.exp (-60)) by
      rw [← hγ2]; nlinarith [mul_le_mul_of_nonneg_left h1c_ub (by positivity : 0 ≤ 3 * r)]).trans_lt
      (lt_of_lt_of_eq ?_ (by rw [← Real.exp_add]; norm_num :
        Real.exp 1 * Real.exp (-76) = Real.exp (-75)))
    dsimp [r]; rw [← Real.exp_add, show (-16 : ℝ) + -60 = -76 by norm_num]
    exact mul_lt_mul_of_pos_right (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _)
  have hε_lt_bound : ε < oscEpsBound γ := by
    have hepi : Real.exp (Real.pi - γ) < 81 :=
      (Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_four] : Real.pi - γ < 4)).trans (by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
          (by norm_num)).trans_eq (by norm_num))
    have h1e : 1 ≤ Real.exp (Real.pi - γ) := Real.one_le_exp (by linarith [Real.pi_pos])
    have ht4 : ε < (1 - Real.cos γ) / (18 * Real.exp (Real.pi - γ)) := by
      have h1 := hε_le_1c.trans_lt (mul_lt_mul_of_pos_right (show 3 * r < 1 / (18 * 81) by linarith)
        h1c_pos)
      rw [one_div_mul_eq_div] at h1
      exact h1.trans (div_lt_div_of_pos_left h1c_pos (by positivity) (by linarith))
    have ht3 : ε < Real.sqrt (1 - Real.cos γ) := ht4.trans_le ((div_le_self h1c_pos.le
      (by linarith)).trans (Real.le_sqrt_of_sq_le (by nlinarith [osc_cos_nonneg hγ0 hγπ])))
    have ht1 : ε < 2 * Real.sin (γ / 2) ^ 2 - Real.sin γ ^ 2 / 8 := ht4.trans_le
      ((div_le_div_of_nonneg_left h1c_pos.le two_pos (by linarith)).trans (by
        rw [one_sub_cos_eq_two_sin_half_sq]; nlinarith [sin_div_two_le_sin_half hγ0.le hlt.le,
          Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le]))
    exact lt_min ht1 (lt_min (hε_lt_e75.trans (Real.exp_lt_exp.mpr (by norm_num))) (lt_min ht3 ht4))
  have hs : 8 ≤ Real.sqrt (-Real.log ε) := Real.le_sqrt_of_sq_le (by
    linarith [Real.log_lt_log hε0 hε_lt_e75, Real.log_exp (-75)])
  exact ⟨γ, ε, θ, u, hγ0, hγπ, hε0, hε_lt_bound, hθ_mem, ⟨by dsimp [u]; linarith,
    by dsimp [u]; linarith⟩, by rw [hz_arc, oscW_oscSteepestZ hγ0 hγπ u, sub_self, norm_zero]⟩
private theorem one_lt_norm_and_sub_of_re_sq_lt_neg_one {w : ℂ} (h : (w ^ 2).re < -1) :
    1 < ‖w‖ ∧ ∀ u : ℝ, 1 < ‖w - (u : ℂ)‖ := by
  have him : 1 < |w.im| := by
    have hre : w.re ^ 2 - w.im ^ 2 = (w ^ 2).re := by simp [sq]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg w.re])
  exact ⟨him.trans_le (Complex.abs_im_le_norm w), fun u ↦
    him.trans_le (by simpa using Complex.abs_im_le_norm (w - (u : ℂ)))⟩
private theorem re_oscW_sq_lt_neg_one_of_prod {γ r : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    {z : ℂ} (hz : z ∈ oscUpperHalf) (hr : 0 < r) (hzc : ‖z - Real.cos γ‖ = r)
    (h1z : 0 < ‖1 - z‖) (hz1 : 0 < ‖z + 1‖) (hprod : 2 * r * Real.exp 1 < ‖1 - z‖ * ‖z + 1‖) :
    ((oscW γ z) ^ 2).re < -1 := by
  rw [re_oscW_sq hγ0 hγπ hz, hzc,
    show Real.log r - Real.log ‖1 - z‖ - Real.log ‖z + 1‖ + Real.log 2 =
      -Real.log (‖1 - z‖ * ‖z + 1‖ / (2 * r)) by
      rw [Real.log_div (mul_pos h1z hz1).ne' (by positivity), Real.log_mul h1z.ne' hz1.ne',
        Real.log_mul two_ne_zero hr.ne']; ring]
  have hlt : Real.exp 1 < ‖1 - z‖ * ‖z + 1‖ / (2 * r) :=
    (lt_div_iff₀ (mul_pos two_pos hr)).mpr (by linarith [mul_comm (Real.exp 1) (2 * r)])
  have hlog := Real.log_lt_log (Real.exp_pos 1) hlt; rw [Real.log_exp] at hlog; linarith
private theorem re_oscW_sq_oscOuterArcParam_lt_neg_one {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((oscW γ (oscOuterArcParam γ θ)) ^ 2).re < -1 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt
  set r : ℝ := 4 * Real.exp 1; set z := oscOuterArcParam γ θ
  have hr_pos : 0 < r := by positivity
  have hr_gt : 8 < r := by dsimp [r]; linarith [Real.exp_one_gt_two]
  have h1z : r - 2 ≤ ‖1 - z‖ := by
    rw [norm_sub_rev, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp]
    have : |Real.cos γ - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hcos.1], by linarith [hcos.2]⟩
    simpa [z, oscOuterArcParam_def, r] using (by linarith : r - 2 ≤ r - |Real.cos γ - 1|).trans
      (dist_arc_ge_rsub (Real.cos γ) 1 hr_pos.le θ)
  have hz1 : r - 2 ≤ ‖z + 1‖ := by
    rw [show z + 1 = z - ((-1 : ℝ) : ℂ) by push_cast; ring]
    have : |Real.cos γ - (-1 : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith [hcos.1], by linarith [hcos.2]⟩
    simpa [z, oscOuterArcParam_def, r] using (by linarith : r - 2 ≤ r - |Real.cos γ - (-1 : ℝ)|
      ).trans (dist_arc_ge_rsub (Real.cos γ) (-1) hr_pos.le θ)
  refine re_oscW_sq_lt_neg_one_of_prod hγ0 hlt (oscOuterArcParam_mem_oscUpperHalf hθ) hr_pos
    (by simpa [z, oscOuterArcParam_def, r] using norm_arc_sub_center (Real.cos γ) hr_pos.le θ)
    (by linarith) (by linarith) ?_
  have hmul : (r - 2) ^ 2 ≤ ‖1 - z‖ * ‖z + 1‖ := by
    rw [sq]; exact mul_le_mul h1z hz1 (by linarith) (by linarith)
  nlinarith [show 4 * Real.exp 1 = r from rfl, sq_pos_of_pos (show 0 < r - 8 by linarith)]
private theorem re_oscW_sq_oscCenterArcParam_lt_neg_one {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ((oscW γ (oscCenterArcParam γ θ)) ^ 2).re < -1 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hs_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hlt
  have hc_nn := osc_cos_nonneg hγ0 hγπ; set r : ℝ := Real.sin γ ^ 2 / 8
  set z := oscCenterArcParam γ θ; have hr_pos : 0 < r := by positivity
  have hsc : (1 - Real.cos γ) * (1 + Real.cos γ) = Real.sin γ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq γ]
  have h1z_lb : 0 < 1 - Real.cos γ - r := by
    dsimp [r]; nlinarith [Real.cos_le_one γ, sq_pos_of_pos hs_pos]
  have hz1_lb : 0 < 1 + Real.cos γ - r := by dsimp [r]; linarith [Real.sin_sq_le_one γ]
  have h1z : 1 - Real.cos γ - r ≤ ‖1 - z‖ := by
    rw [norm_sub_rev, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp]
    have h := dist_arc_ge_sub (Real.cos γ) 1 hr_pos.le θ
    rw [show |Real.cos γ - 1| = 1 - Real.cos γ by
      rw [abs_of_neg (by linarith [Real.cos_le_one γ])]; ring] at h
    simpa [z, oscCenterArcParam_def, r] using h
  have hz1 : 1 + Real.cos γ - r ≤ ‖z + 1‖ := by
    rw [show z + 1 = z - ((-1 : ℝ) : ℂ) by push_cast; ring]
    have h := dist_arc_ge_sub (Real.cos γ) (-1) hr_pos.le θ
    rw [show |Real.cos γ - (-1 : ℝ)| = 1 + Real.cos γ by rw [abs_of_pos (by linarith)]; ring] at h
    simpa [z, oscCenterArcParam_def, r] using h
  have hzc : ‖z - Real.cos γ‖ = r := by
    simpa [z, oscCenterArcParam_def, r] using norm_arc_sub_center (Real.cos γ) hr_pos.le θ
  refine re_oscW_sq_lt_neg_one_of_prod hγ0 hlt (oscCenterArcParam_mem_oscUpperHalf hγ0 hlt hθ)
    hr_pos hzc (by linarith) (by linarith) ?_
  have hmul := mul_le_mul h1z hz1 hz1_lb.le (by linarith)
  have hprod_lb : (1 - Real.cos γ - r) * (1 + Real.cos γ - r) = Real.sin γ ^ 2 - 2 * r + r ^ 2 := by
    linear_combination hsc
  nlinarith [mul_lt_mul_of_pos_left Real.exp_one_lt_three (by positivity : 0 < 2 * r),
    show Real.sin γ ^ 2 = 8 * r by dsimp [r]; ring, sq_pos_of_pos hr_pos]
/-- Modulus lower bound `1 < ‖oscW γ (oscOuterArcParam γ θ)‖` on `Γ_o^+` (`\label{Eq:rew2}`). -/
theorem one_lt_norm_oscW_oscOuterArcParam {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    1 < ‖oscW γ (oscOuterArcParam γ θ)‖ :=
  (one_lt_norm_and_sub_of_re_sq_lt_neg_one (re_oscW_sq_oscOuterArcParam_lt_neg_one hγ0 hγπ hθ)).1
/-- Distance lower bound `1 < ‖oscW γ (oscOuterArcParam γ θ) - u‖` on `Γ_o^+`. -/
theorem one_lt_norm_oscW_sub_oscOuterArcParam {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) (u : ℝ) :
    1 < ‖oscW γ (oscOuterArcParam γ θ) - (u : ℂ)‖ :=
  (one_lt_norm_and_sub_of_re_sq_lt_neg_one (re_oscW_sq_oscOuterArcParam_lt_neg_one hγ0 hγπ hθ)).2 u
/-- Modulus lower bound `1 < ‖oscW γ (oscCenterArcParam γ θ)‖` on `Γ_x^+` (`\label{Eq:rew2}`). -/
theorem one_lt_norm_oscW_oscCenterArcParam {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    1 < ‖oscW γ (oscCenterArcParam γ θ)‖ :=
  (one_lt_norm_and_sub_of_re_sq_lt_neg_one (re_oscW_sq_oscCenterArcParam_lt_neg_one hγ0 hγπ hθ)).1
/-- Distance lower bound `1 < ‖oscW γ (oscCenterArcParam γ θ) - u‖` on `Γ_x^+`. -/
theorem one_lt_norm_oscW_sub_oscCenterArcParam {γ θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hθ : θ ∈ Set.Ioo 0 Real.pi) (u : ℝ) :
    1 < ‖oscW γ (oscCenterArcParam γ θ) - (u : ℂ)‖ :=
  (one_lt_norm_and_sub_of_re_sq_lt_neg_one
    (re_oscW_sq_oscCenterArcParam_lt_neg_one hγ0 hγπ hθ)).2 u
/-! ### Section 4: Slit Endpoint Orderings & Log Monotonicity (`\label{rem:Gapsli}`) -/
/-- Endpoint ordering `1 + ε < 1 + √(1 - cos γ) < cos γ + 4 e` (`\label{rem:Gapsli}`, part 1). -/
theorem oscSlit_outer_one_ordering {γ ε : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε : ε < oscEpsBound γ) : 1 + ε < 1 + Real.sqrt (1 - Real.cos γ) ∧
      1 + Real.sqrt (1 - Real.cos γ) < Real.cos γ + 4 * Real.exp 1 := by
  have hc_nn := osc_cos_nonneg hγ0 hγπ; have hsq : Real.sqrt (1 - Real.cos γ) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith)
  exact ⟨by linarith [hε.trans_le (oscEpsBound_le_terms γ).2.2.1],
    by linarith [Real.exp_one_gt_two]⟩
/-- Endpoint ordering `cos γ + sin² γ / 8 < cos (γ / 2) < 1 - ε` (`\label{rem:Gapsli}`, part 2). -/
theorem oscSlit_one_center_ordering {γ ε : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε : ε < oscEpsBound γ) :
    Real.cos γ + Real.sin γ ^ 2 / 8 < Real.cos (γ / 2) ∧ Real.cos (γ / 2) < 1 - ε := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hc2_ge := osc_cos_half_gt_half hγ0 hγπ; have hs2_eq := Real.sin_sq_add_cos_sq (γ / 2)
  have hlhs : Real.cos γ + Real.sin γ ^ 2 / 8 < Real.cos (γ / 2) := by
    have hs := sin_div_two_le_sin_half hγ0.le hlt.le
    have hsin : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le
    have h2 : Real.sin γ ^ 2 ≤ 4 * Real.sin (γ / 2) ^ 2 := by nlinarith
    have hc2_lt := (cos_mem_Ioo_of_pos_of_lt_pi (γ := γ / 2) (by linarith) (by linarith)).2
    have hcos := cos_eq_two_cos_half_sq_sub_one γ
    nlinarith [sq_pos_of_pos (show 0 < 1 - Real.cos (γ / 2) by linarith)]
  have h1c_le : 1 - Real.cos γ ≤ 4 * (1 - Real.cos (γ / 2)) := by
    rw [one_sub_cos_eq_two_sin_half_sq]; nlinarith [Real.cos_le_one (γ / 2)]
  have h1c_pos : 0 < 1 - Real.cos γ := by linarith [(cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt).2]
  have hden : (4 : ℝ) ≤ 18 * Real.exp (Real.pi - γ) := by
    linarith [Real.one_le_exp (show 0 ≤ Real.pi - γ by linarith)]
  have hrhs : ε < 1 - Real.cos (γ / 2) := (hε.trans_le (oscEpsBound_le_terms γ).2.2.2).trans_le
    ((div_le_div_of_nonneg_left h1c_pos.le (by norm_num) hden).trans (by linarith))
  exact ⟨hlhs, by linarith⟩
/-- Endpoint ordering `-1 + ε < 1 - √3 < cos γ - sin² γ / 8` (`\label{rem:Gapsli}`, part 3). -/
theorem oscSlit_center_neg_one_ordering {γ ε : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε : ε < oscEpsBound γ) :
    -1 + ε < 1 - Real.sqrt 3 ∧ 1 - Real.sqrt 3 < Real.cos γ - Real.sin γ ^ 2 / 8 := by
  have hc_nn := osc_cos_nonneg hγ0 hγπ
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact ⟨by linarith [(hε.trans_le (oscEpsBound_le_terms γ).2.1).trans exp_neg_32_lt_quarter],
    by linarith [Real.sin_sq_le_one γ]⟩
/-- Endpoint ordering `-4 e + cos γ < -1 - √(cos γ + 1) < -1 - ε` (`\label{rem:Gapsli}`, part 4). -/
theorem oscSlit_neg_one_outer_ordering {γ ε : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε : ε < oscEpsBound γ) : -4 * Real.exp 1 + Real.cos γ < -1 - Real.sqrt (Real.cos γ + 1) ∧
      -1 - Real.sqrt (Real.cos γ + 1) < -1 - ε := by
  have hc_nn := osc_cos_nonneg hγ0 hγπ
  have hsq_ge1 : 1 ≤ Real.sqrt (Real.cos γ + 1) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_le2 : Real.sqrt (Real.cos γ + 1) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.cos_le_one γ]⟩
  have heps1 : ε < 1 := (hε.trans_le (oscEpsBound_le_terms γ).2.1).trans
    (Real.exp_lt_one_iff.mpr (by norm_num))
  exact ⟨by linarith [Real.exp_one_gt_two, Real.cos_le_one γ], by linarith⟩
/-- Logarithmic real-part function `log ((t ^ 2 - 1) / (2 * (t - cos γ)))` (`\label{rem:log}`). -/
def oscLogRatioPos (γ t : ℝ) : ℝ := Real.log ((t ^ 2 - 1) / (2 * (t - Real.cos γ)))
theorem oscLogRatioPos_def (γ t : ℝ) :
    oscLogRatioPos γ t = Real.log ((t ^ 2 - 1) / (2 * (t - Real.cos γ))) := by rfl
/-- Logarithmic real-part function `log ((t ^ 2 - 1) / (2 * (cos γ - t)))` (`\label{rem:log}`). -/
def oscLogRatioNeg (γ t : ℝ) : ℝ := Real.log ((t ^ 2 - 1) / (2 * (Real.cos γ - t)))
theorem oscLogRatioNeg_def (γ t : ℝ) :
    oscLogRatioNeg γ t = Real.log ((t ^ 2 - 1) / (2 * (Real.cos γ - t))) := by rfl
private theorem quad_diff_pos {γ s t : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hst : s < t) (hsign : 0 < (s - Real.cos γ) * (t - Real.cos γ)) :
    0 < (t ^ 2 - 1) * (s - Real.cos γ) - (s ^ 2 - 1) * (t - Real.cos γ) := by
  have hs_pos : 0 < Real.sin γ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ)
  rw [show (t ^ 2 - 1) * (s - Real.cos γ) - (s ^ 2 - 1) * (t - Real.cos γ) =
    (t - s) * ((s - Real.cos γ) * (t - Real.cos γ) + Real.sin γ ^ 2) by
      linear_combination (t - s) * (Real.sin_sq_add_cos_sq γ).symm]
  exact mul_pos (sub_pos.mpr hst) (by linarith)
/-- Strict monotonicity of `oscLogRatioPos γ` on `(1, +∞)` and `(-1, cos γ)` (`\label{rem:log}`). -/
theorem strictMonoOn_oscLogRatioPos {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    StrictMonoOn (oscLogRatioPos γ) (Set.Ioi 1) ∧
      StrictMonoOn (oscLogRatioPos γ) (Set.Ioo (-1) (Real.cos γ)) := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · rw [oscLogRatioPos_def, oscLogRatioPos_def]
    have hs_d : 0 < 2 * (s - Real.cos γ) := by linarith [Set.mem_Ioi.mp hs, hcos.2]
    have ht_d : 0 < 2 * (t - Real.cos γ) := by linarith [Set.mem_Ioi.mp ht, hcos.2]
    exact Real.log_lt_log (div_pos (by nlinarith [Set.mem_Ioi.mp hs]) hs_d)
      ((div_lt_div_iff₀ hs_d ht_d).mpr (by
        linarith [quad_diff_pos hγ0 hγπ hst (mul_pos (by linarith) (by linarith))]))
  · rw [oscLogRatioPos_def, oscLogRatioPos_def, ← neg_div_neg_eq (s ^ 2 - 1),
      ← neg_div_neg_eq (t ^ 2 - 1)]
    have hs_d : 0 < -(2 * (s - Real.cos γ)) := by linarith [hs.2]
    have ht_d : 0 < -(2 * (t - Real.cos γ)) := by linarith [ht.2]
    have hq := quad_diff_pos hγ0 hγπ hst
      (mul_pos_of_neg_of_neg (sub_neg.mpr hs.2) (sub_neg.mpr ht.2))
    exact Real.log_lt_log (div_pos (by nlinarith [hs.1, hs.2, hcos.2]) hs_d)
      ((div_lt_div_iff₀ hs_d ht_d).mpr (by linarith))
/-- Strict antitone property of `oscLogRatioNeg γ` on `(cos γ, 1)` and `(-∞, -1)`
(`\label{rem:log}`). -/
theorem strictAntiOn_oscLogRatioNeg {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi) :
    StrictAntiOn (oscLogRatioNeg γ) (Set.Ioo (Real.cos γ) 1) ∧
      StrictAntiOn (oscLogRatioNeg γ) (Set.Iio (-1)) := by
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hγπ
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · rw [oscLogRatioNeg_def, oscLogRatioNeg_def, ← neg_div_neg_eq (t ^ 2 - 1),
      ← neg_div_neg_eq (s ^ 2 - 1)]
    have hs_d : 0 < -(2 * (Real.cos γ - s)) := by linarith [hs.1]
    have ht_d : 0 < -(2 * (Real.cos γ - t)) := by linarith [ht.1]
    exact Real.log_lt_log (div_pos (by nlinarith [ht.1, ht.2, hcos.1]) ht_d)
      ((div_lt_div_iff₀ ht_d hs_d).mpr (by
        linarith [quad_diff_pos hγ0 hγπ hst (mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr ht.1))]))
  · rw [oscLogRatioNeg_def, oscLogRatioNeg_def]
    have hs_d : 0 < 2 * (Real.cos γ - s) := by linarith [Set.mem_Iio.mp hs, hcos.1]
    have ht_d : 0 < 2 * (Real.cos γ - t) := by linarith [Set.mem_Iio.mp ht, hcos.1]
    have hq := quad_diff_pos hγ0 hγπ hst (mul_pos_of_neg_of_neg
      (by linarith [Set.mem_Iio.mp hs, hcos.1]) (by linarith [Set.mem_Iio.mp ht, hcos.1]))
    exact Real.log_lt_log (div_pos (by nlinarith [Set.mem_Iio.mp ht]) ht_d)
      ((div_lt_div_iff₀ ht_d hs_d).mpr (by linarith))
private theorem log_div_eq_zero_iff_eq {p q : ℝ} (hq : q ≠ 0) (hpq : 0 < p / q) :
    Real.log (p / q) = 0 ↔ p = q :=
  Real.log_eq_zero.trans ⟨fun h ↦ h.elim (absurd · hpq.ne') fun h' ↦
    h'.elim (div_eq_one_iff_eq hq).mp fun _ ↦ by linarith,
    fun h ↦ Or.inr (Or.inl ((div_eq_one_iff_eq hq).mpr h))⟩
/-- Unique zeros of `oscLogRatioPos γ` at `1 + 2 sin (γ / 2) ∈ Γ_{(o, 1)}^{+, r}` and
`1 - 2 sin (γ / 2) ∈ Γ_{(x, -1)}^{+, r}` (`\label{rem:log}`, part 1). -/
theorem oscLogRatioPos_eq_zero_iff {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    (1 + 2 * Real.sin (γ / 2) ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ))
        (Real.cos γ + 4 * Real.exp 1) ∧
      ∀ t ∈ Set.Ioi (1 : ℝ), oscLogRatioPos γ t = 0 ↔ t = 1 + 2 * Real.sin (γ / 2)) ∧
    (1 - 2 * Real.sin (γ / 2) ∈ Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∧
      ∀ t ∈ Set.Ioo (-1 : ℝ) (Real.cos γ),
        oscLogRatioPos γ t = 0 ↔ t = 1 - 2 * Real.sin (γ / 2)) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt; have hc_nn := osc_cos_nonneg hγ0 hγπ
  have hs2_pos : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2_le : Real.sin (γ / 2) ≤ Real.sqrt 2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h1c := one_sub_cos_eq_two_sin_half_sq γ
  have hsqrt_1c : Real.sqrt (1 - Real.cos γ) = Real.sqrt 2 * Real.sin (γ / 2) := by
    rw [h1c, Real.sqrt_mul zero_le_two, Real.sqrt_sq hs2_pos.le]
  have hs2_lt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨⟨⟨by rw [hsqrt_1c]; nlinarith, by linarith [Real.exp_one_gt_two]⟩, fun t ht ↦ ?_⟩,
    ⟨⟨?_, ?_⟩, fun t ht ↦ ?_⟩⟩
  · have ht1 : 1 < t := ht; have hden : 0 < 2 * (t - Real.cos γ) := by linarith [hcos.2]
    rw [oscLogRatioPos_def, log_div_eq_zero_iff_eq hden.ne' (div_pos (by nlinarith) hden)]
    exact ⟨fun h ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (t - 1) ^ 2 = (2 * Real.sin (γ / 2)) ^ 2 by
        linear_combination h + 2 * h1c) with hp | hm <;> linarith,
      fun h ↦ by subst h; linear_combination -2 * h1c⟩
  · have h := pow_le_pow_left₀ hs2_pos.le hs2_le 2; rw [div_pow, Real.sq_sqrt zero_le_two] at h
    have hs3 : (2 : ℝ) < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  · nlinarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < (8 / 5) ^ 2),
      sin_div_two_le_sin_half hγ0.le hlt.le, Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le]
  · have hden : 2 * (t - Real.cos γ) < 0 := by linarith [ht.2]
    rw [oscLogRatioPos_def, log_div_eq_zero_iff_eq hden.ne
      (div_pos_of_neg_of_neg (by nlinarith [ht.1, ht.2, hcos.2]) hden)]
    exact ⟨fun h ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (1 - t) ^ 2 = (2 * Real.sin (γ / 2)) ^ 2 by
        linear_combination h + 2 * h1c) with hp | hm <;> linarith [ht.2, hcos.2],
      fun h ↦ by subst h; linear_combination -2 * h1c⟩
/-- Unique zeros of `oscLogRatioNeg γ` at `-1 + 2 cos (γ / 2) ∈ Γ_{(1, x)}^{+, l}` and
`-1 - 2 cos (γ / 2) ∈ Γ_{(-1, o)}^{+, l}` (`\label{rem:log}`, part 2). -/
theorem oscLogRatioNeg_eq_zero_iff {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    (-1 + 2 * Real.cos (γ / 2) ∈ Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2)) ∧
      ∀ t ∈ Set.Ioo (Real.cos γ) 1, oscLogRatioNeg γ t = 0 ↔ t = -1 + 2 * Real.cos (γ / 2)) ∧
    (-1 - 2 * Real.cos (γ / 2) ∈ Set.Icc (-4 * Real.exp 1 + Real.cos γ)
        (-1 - Real.sqrt (Real.cos γ + 1)) ∧
      ∀ t ∈ Set.Iio (-1 : ℝ), oscLogRatioNeg γ t = 0 ↔ t = -1 - 2 * Real.cos (γ / 2)) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt; have hc2_ge := osc_cos_half_gt_half hγ0 hγπ
  have hc2_lt1 := (cos_mem_Ioo_of_pos_of_lt_pi (γ := γ / 2) (by linarith) (by linarith)).2
  have h1pc := one_add_cos_eq_two_cos_half_sq γ
  refine ⟨⟨⟨?_, by linarith⟩, fun t ht ↦ ?_⟩,
    ⟨⟨by linarith [Real.exp_one_gt_two, Real.cos_le_one γ], ?_⟩, fun t ht ↦ ?_⟩⟩
  · nlinarith [sin_div_two_le_sin_half hγ0.le hlt.le,
      Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le, Real.sin_sq_add_cos_sq (γ / 2)]
  · have hden : 2 * (Real.cos γ - t) < 0 := by linarith [ht.1]
    rw [oscLogRatioNeg_def, log_div_eq_zero_iff_eq hden.ne
      (div_pos_of_neg_of_neg (by nlinarith [ht.1, ht.2, hcos.1]) hden)]
    exact ⟨fun h ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (t + 1) ^ 2 = (2 * Real.cos (γ / 2)) ^ 2 by
        linear_combination h + 2 * h1pc) with hp | hm <;> linarith [ht.1, hcos.1],
      fun h ↦ by subst h; linear_combination -2 * h1pc⟩
  · rw [h1pc, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by linarith)]
    nlinarith [Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  · have ht1 : t < -1 := ht; have hden : 0 < 2 * (Real.cos γ - t) := by linarith [hcos.1]
    rw [oscLogRatioNeg_def, log_div_eq_zero_iff_eq hden.ne' (div_pos (by nlinarith) hden)]
    exact ⟨fun h ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (-1 - t) ^ 2 = (2 * Real.cos (γ / 2)) ^ 2 by
        linear_combination h + 2 * h1pc) with hp | hm <;> linarith,
      fun h ↦ by subst h; linear_combination -2 * h1pc⟩
/-! ### Section 5: Modulus and Imaginary-Part Bounds along the Four Horizontal Slits
(`\label{Lem:imw1}`, `\label{Le:imw}`, `\label{APP:L7}`, `\label{APP:L8}`) -/

private theorem abs_im_ge_of_sq_eq_neg_log {w : ℂ} {s B M τ : ℝ}
    (hsq : w ^ 2 = ((-Real.log s : ℝ) : ℂ) + Complex.I * (B : ℂ))
    (hs0 : 0 < s) (hs1 : s < 1) (hM0 : 0 < M) (hBM : |B| ≤ M * (-Real.log s)) (hτ : 0 < τ) :
    |B| / Real.sqrt (2 * (2 + M)) * Real.sqrt τ * s ^ (τ / 2) ≤ |w.im| := by
  have hlog_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs0 hs1)
  have hrad_ge : -Real.log s ≤ Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg B])
  have hrad_le : Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) ≤ (1 + M) * (-Real.log s) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have : B ^ 2 ≤ (M * (-Real.log s)) ^ 2 := by
        rw [← sq_abs B]; exact pow_le_pow_left₀ (abs_nonneg B) hBM 2
      nlinarith [sq_pos_of_pos hlog_pos]⟩
  have hdiff : B ^ 2 / (2 * (2 + M) * (-Real.log s)) ≤
      (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) - (-Real.log s)) / 2 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ (-Real.log s) ^ 2 + B ^ 2)
    rw [show (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) - (-Real.log s)) / 2 =
      B ^ 2 / (2 * (Real.sqrt ((-Real.log s) ^ 2 + B ^ 2) + (-Real.log s))) by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; nlinarith]
    exact div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
  have hlog_exp : τ * (-Real.log s) * s ^ τ ≤ 1 := by
    rw [Real.rpow_def_of_pos hs0, show Real.log s * τ = -(τ * (-Real.log s)) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; linarith [Real.add_one_le_exp (τ * (-Real.log s))]
  rw [(norm_sq_and_abs_im_of_sq_eq hsq).2]; refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity), Real.sq_sqrt hτ.le,
    ← Real.rpow_natCast (s ^ (τ / 2)) 2, ← Real.rpow_mul hs0.le,
    show τ / 2 * ((2 : ℕ) : ℝ) = τ by norm_num]
  refine le_trans ?_ hdiff
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
    show B ^ 2 * τ * s ^ τ * (2 * (2 + M) * (-Real.log s)) =
      (B ^ 2 * (2 * (2 + M))) * (τ * (-Real.log s) * s ^ τ) by ring]
  exact mul_le_of_le_one_right (by positivity) hlog_exp
private theorem abs_im_gt_of_sq_eq {w : ℂ} {A B C : ℝ}
    (hsq : w ^ 2 = (A : ℂ) + Complex.I * (B : ℂ)) (hC : 0 < C)
    (hA : A < B ^ 2 / (4 * C ^ 2) - C ^ 2) : C < |w.im| := by
  have h1 : 2 * C ^ 2 + A < Real.sqrt (A ^ 2 + B ^ 2) := by
    by_cases hsign : 0 ≤ 2 * C ^ 2 + A
    · have h' := mul_lt_mul_of_pos_left hA (by positivity : 0 < 4 * C ^ 2)
      rw [mul_sub, mul_div_cancel₀ _ (by positivity)] at h'
      exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    · exact (lt_of_not_ge hsign).trans_le (Real.sqrt_nonneg _)
  rw [(norm_sq_and_abs_im_of_sq_eq hsq).2]; exact Real.lt_sqrt_of_sq_lt (by linarith)
/-- Lower bound `√γ ≤ ‖oscWUpper γ t‖` along all four horizontal slits (`\label{Eq:wz2o-1}`). -/
theorem sqrt_le_norm_oscWUpper {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht : t ∈ Set.Ioc 1 (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Ico (Real.cos γ + Real.sin γ ^ 2 / 8) 1 ∪
      Set.Ioc (-1) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Ico (-4 * Real.exp 1 + Real.cos γ) (-1)) : Real.sqrt γ ≤ ‖oscWUpper γ t‖ := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hs_pos : 0 < Real.sin γ ^ 2 / 8 := by positivity [Real.sin_pos_of_pos_of_lt_pi hγ0 hlt]
  have hfrom (A B : ℝ) (hsq : (oscWUpper γ t) ^ 2 = (A : ℂ) + Complex.I * (B : ℂ)) (hB : γ ≤ |B|) :
      Real.sqrt γ ≤ ‖oscWUpper γ t‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), (norm_sq_and_abs_im_of_sq_eq hsq).1]
    exact Real.sqrt_le_sqrt
      (hB.trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg A])))
  rcases ht with ((ht1 | ht2) | ht3) | ht4
  · exact hfrom _ γ (oscWUpper_sq_of_gt_one hγ0 hlt ht1.1) (by rw [abs_of_pos hγ0])
  · exact hfrom _ (-(Real.pi - γ)) (by
      rw [oscWUpper_sq_of_mem_Ioo_cos_one hγ0 hlt ⟨by linarith [ht2.1], ht2.2⟩]; push_cast; ring)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  · exact hfrom _ γ (oscWUpper_sq_of_mem_Ioo_neg_one_cos hγ0 hlt ⟨ht3.1, by linarith [ht3.2]⟩)
      (by rw [abs_of_pos hγ0])
  · exact hfrom _ (-(Real.pi - γ))
      (by rw [oscWUpper_sq_of_lt_neg_one hγ0 hlt ht4.2]; push_cast; ring)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
private theorem scale_im_bound {a b c d f g h : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (h1 : a / b * f * (c * d) ≤ h) (h2 : g ≤ a / b) : g * f * c * d ≤ h := by
  have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ f * (c * d)); linarith
private theorem scale_im_bound_pi {γ M K c d f h : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) (hM0 : 0 < 2 * (2 + M))
    (hsqrt : Real.sqrt (2 * (2 + M)) ≤ K)
    (h1 : (Real.pi - γ) / Real.sqrt (2 * (2 + M)) * f * (c * d) ≤ h) :
    γ / K * f * c * d ≤ h :=
  scale_im_bound hc hd hf h1
    ((div_le_div_of_nonneg_left hγ0.le (Real.sqrt_pos.mpr hM0) hsqrt).trans
      (div_le_div_of_nonneg_right (by linarith : γ ≤ Real.pi - γ) (Real.sqrt_nonneg _)))
/-- Imaginary-part lower bound on `oscWUpper γ t` near `t = 1` (`\label{Eq:imwz1o1}`). -/
theorem abs_im_oscWUpper_ge_near_one {γ α t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hα0 : -1 < α)
    (ht : t ∈ Set.Ioc 1 (1 + Real.sqrt (1 - Real.cos γ)) ∪ Set.Ico (Real.cos (γ / 2)) 1) :
    γ * Real.sqrt (α + 1) / 580 * |(t + 1) / (2 * (t - Real.cos γ))| ^ ((α + 1) / 2) *
        |t - 1| ^ ((α + 1) / 2) ≤ |(oscWUpper γ t).im| := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt; have hc_nn := osc_cos_nonneg hγ0 hγπ
  have hτ : 0 < α + 1 := by linarith
  rw [show γ * Real.sqrt (α + 1) / 580 = (γ / 580) * Real.sqrt (α + 1) by ring]
  rcases ht with ht1 | ht2
  · set δ := Real.sqrt (1 - Real.cos γ); set s := (t ^ 2 - 1) / (2 * (t - Real.cos γ))
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by linarith [hcos.2])
    have hδ1 : δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hden : 0 < 2 * (t - Real.cos γ) := by linarith [ht1.1, hcos.2]
    have hs0 : 0 < s := div_pos (by nlinarith [ht1.1]) hden
    have hs_eq : s = |(t + 1) / (2 * (t - Real.cos γ))| * |t - 1| := by
      rw [abs_of_pos (div_pos (by linarith [ht1.1]) hden), abs_of_pos (by linarith [ht1.1])]
      dsimp [s]; ring
    have hs_le : s ≤ 1 - δ / (2 + 2 * δ) := by
      have hδ2 : δ ^ 2 = 1 - Real.cos γ := Real.sq_sqrt (by linarith [hcos.2])
      rw [show 1 - δ / (2 + 2 * δ) = (2 + δ) / (2 + 2 * δ) by field_simp; ring,
        div_le_div_iff₀ hden (by positivity)]
      have : 0 ≤ (δ - (t - 1)) * (2 * (1 + δ) * (t - 1) + 2 * δ * (2 + δ)) :=
        mul_nonneg (by linarith [ht1.2]) (by nlinarith [ht1.1])
      linear_combination this + (4 + 2 * δ) * hδ2
    have hlog_ge : δ / 4 ≤ -Real.log s := by
      have h2 : δ / 4 ≤ δ / (2 + 2 * δ) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
      linarith [Real.log_le_sub_one_of_pos hs0]
    have hδ_ge : γ / 3 ≤ δ := by
      have hsin := half_mul_le_sin (show 0 ≤ γ / 2 by linarith) (by linarith : γ / 2 ≤ Real.pi / 2)
      refine Real.le_sqrt_of_sq_le ?_; rw [one_sub_cos_eq_two_sin_half_sq]; nlinarith
    have hsq : (oscWUpper γ t) ^ 2 = ((-Real.log s : ℝ) : ℂ) + Complex.I * (γ : ℂ) := by
      rw [oscWUpper_sq_of_gt_one hγ0 hlt ht1.1,
        show 2 * (t - Real.cos γ) / (t ^ 2 - 1) = s⁻¹ by dsimp [s]; field_simp, Real.log_inv]
    have hmain := abs_im_ge_of_sq_eq_neg_log hsq hs0
      (hs_le.trans_lt (by linarith [div_pos hδ0 (by positivity : 0 < 2 + 2 * δ)]))
      (by norm_num : (0 : ℝ) < 12) (by rw [abs_of_pos hγ0]; linarith) hτ
    rw [abs_of_pos hγ0, hs_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hmain
    exact scale_im_bound (by positivity) (by positivity) (by positivity) hmain
      (div_le_div_of_nonneg_left hγ0.le (by positivity)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩))
  · set s := (1 - t ^ 2) / (2 * (t - Real.cos γ)); have hc2_ge := osc_cos_half_gt_half hγ0 hγπ
    have hc2_gt : Real.cos γ < Real.cos (γ / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hγ0.le, hlt.le⟩ (by linarith)
    have hden : 0 < 2 * (t - Real.cos γ) := by linarith [ht2.1, hc2_gt]
    have hs0 : 0 < s := div_pos (by nlinarith [ht2.1, ht2.2, hc2_ge]) hden
    have hs_eq : s = |(t + 1) / (2 * (t - Real.cos γ))| * |t - 1| := by
      rw [abs_of_pos (div_pos (by linarith [ht2.1, hc2_ge]) hden),
        show |t - 1| = 1 - t by rw [abs_of_neg (by linarith [ht2.2])]; ring]; dsimp [s]; ring
    have hs_le : s ≤ 1 / 2 := (div_le_div_iff₀ hden two_pos).mpr
      (by nlinarith [ht2.1, ht2.2, cos_eq_two_cos_half_sq_sub_one γ, hc2_ge])
    have hlog_ge : 1 / 2 ≤ -Real.log s := by linarith [Real.log_le_sub_one_of_pos hs0]
    have hsq : (oscWUpper γ t) ^ 2 =
        ((-Real.log s : ℝ) : ℂ) + Complex.I * (-(Real.pi - γ) : ℝ) := by
      rw [oscWUpper_sq_of_mem_Ioo_cos_one hγ0 hlt ⟨by linarith [ht2.1], ht2.2⟩,
        show 2 * (t - Real.cos γ) / (1 - t ^ 2) = s⁻¹ by dsimp [s]; field_simp, Real.log_inv]
      push_cast; ring
    have hmain := abs_im_ge_of_sq_eq_neg_log hsq hs0 (by linarith) (by norm_num : (0 : ℝ) < 8)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith [Real.pi_lt_four]) hτ
    rw [abs_neg, abs_of_pos (by linarith), hs_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      at hmain
    exact scale_im_bound_pi hγ0 hγπ (by positivity) (by positivity) (by positivity) (by norm_num)
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hmain
/-- Imaginary-part lower bound on `oscWUpper γ t` near `t = -1` (`\label{Eq:imwz2-1}`). -/
theorem abs_im_oscWUpper_ge_near_neg_one {γ β t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hβ0 : -1 < β)
    (ht : t ∈ Set.Ico (-1 - Real.sqrt (Real.cos γ + 1)) (-1) ∪ Set.Ioc (-1) (1 - Real.sqrt 3)) :
    γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) *
        |(t - 1) / (2 * (t - Real.cos γ))| ^ ((β + 1) / 2) * |t + 1| ^ ((β + 1) / 2) ≤
      |(oscWUpper γ t).im| := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hc_nn := osc_cos_nonneg hγ0 hγπ; have hτ : 0 < β + 1 := by linarith
  have hdenom_big : (8 : ℝ) ≤ 74 * Real.pi * (Real.pi - γ) := by nlinarith [Real.pi_gt_three]
  rw [show γ * Real.sqrt (β + 1) / (74 * Real.pi * (Real.pi - γ)) =
    (γ / (74 * Real.pi * (Real.pi - γ))) * Real.sqrt (β + 1) by ring]
  rcases ht with ht1 | ht2
  · set δ := Real.sqrt (Real.cos γ + 1); set s := (t ^ 2 - 1) / (2 * (Real.cos γ - t))
    have hδ_ge1 : 1 ≤ δ := Real.le_sqrt_of_sq_le (by linarith)
    have hδ_le2 : δ ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith [Real.cos_le_one γ]⟩
    have hden : 0 < 2 * (Real.cos γ - t) := by linarith [ht1.2, hc_nn]
    have hs0 : 0 < s := div_pos (by nlinarith [ht1.2]) hden
    have hs_eq : s = |(t - 1) / (2 * (t - Real.cos γ))| * |t + 1| := by
      rw [show (t - 1) / (2 * (t - Real.cos γ)) = (1 - t) / (2 * (Real.cos γ - t)) by
        rw [← neg_div_neg_eq]; ring_nf, abs_of_pos (div_pos (by linarith [ht1.2]) hden),
        show |t + 1| = -1 - t by rw [abs_of_neg (by linarith [ht1.2])]; ring]; dsimp [s]; ring
    have hs_le : s ≤ 5 / 6 := by
      have hδ2 : δ ^ 2 = Real.cos γ + 1 := Real.sq_sqrt (by linarith)
      rw [div_le_div_iff₀ hden (by norm_num)]
      linear_combination (by nlinarith [ht1.1, ht1.2, Real.cos_le_one γ] :
        0 ≤ 10 * δ ^ 2 - 2 * (-1 - t) - 6 * (-1 - t) ^ 2) + 10 * hδ2
    have hlog_ge : 1 / 6 ≤ -Real.log s := by linarith [Real.log_le_sub_one_of_pos hs0]
    have hsq : (oscWUpper γ t) ^ 2 =
        ((-Real.log s : ℝ) : ℂ) + Complex.I * (-(Real.pi - γ) : ℝ) := by
      rw [oscWUpper_sq_of_lt_neg_one hγ0 hlt ht1.2,
        show 2 * (Real.cos γ - t) / (t ^ 2 - 1) = s⁻¹ by dsimp [s]; field_simp, Real.log_inv]
      push_cast; ring
    have hmain := abs_im_ge_of_sq_eq_neg_log hsq hs0 (by linarith) (by norm_num : (0 : ℝ) < 24)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith [Real.pi_lt_four]) hτ
    rw [abs_neg, abs_of_pos (by linarith), hs_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      at hmain
    exact scale_im_bound_pi hγ0 hγπ (by positivity) (by positivity) (by positivity) (by norm_num)
      ((Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans hdenom_big) hmain
  · set s := (1 - t ^ 2) / (2 * (Real.cos γ - t))
    have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hden : 0 < 2 * (Real.cos γ - t) := by linarith [ht2.2, hc_nn]
    have hs0 : 0 < s := div_pos (by nlinarith [ht2.1, ht2.2, hs3_gt]) hden
    have hs_eq : s = |(t - 1) / (2 * (t - Real.cos γ))| * |t + 1| := by
      rw [show (t - 1) / (2 * (t - Real.cos γ)) = (1 - t) / (2 * (Real.cos γ - t)) by
        rw [← neg_div_neg_eq]; ring_nf, abs_of_pos (div_pos (by linarith [ht2.2, hs3_gt]) hden),
        abs_of_pos (by linarith [ht2.1])]; dsimp [s]; ring
    have hs_le : s ≤ 1 / 2 := (div_le_div_iff₀ hden two_pos).mpr
      (by nlinarith [ht2.1, ht2.2, hs3_gt, hc_nn])
    have hlog_ge : 1 / 2 ≤ -Real.log s := by linarith [Real.log_le_sub_one_of_pos hs0]
    have hsq : (oscWUpper γ t) ^ 2 = ((-Real.log s : ℝ) : ℂ) + Complex.I * (γ : ℂ) := by
      rw [oscWUpper_sq_of_mem_Ioo_neg_one_cos hγ0 hlt ⟨ht2.1, by linarith [ht2.2, hc_nn, hs3_gt]⟩,
        show 2 * (Real.cos γ - t) / (1 - t ^ 2) = s⁻¹ by dsimp [s]; field_simp, Real.log_inv]
    have hmain := abs_im_ge_of_sq_eq_neg_log hsq hs0 (by linarith) (by norm_num : (0 : ℝ) < 4)
      (by rw [abs_of_pos hγ0]; linarith [Real.pi_lt_four]) hτ
    rw [abs_of_pos hγ0, hs_eq, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hmain
    exact scale_im_bound (by positivity) (by positivity) (by positivity) hmain
      (div_le_div_of_nonneg_left hγ0.le (by positivity)
        ((Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans hdenom_big))
/-- Uniform imaginary-part lower bound `γ / (2 √(3 π)) < |(oscWUpper γ t).im|` on the four
away-from-endpoint slit subintervals (`\label{Le:imw}`, `\label{Eq:imwz-1o2}`). -/
theorem abs_im_oscWUpper_gt_away_from_endpoints {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht : t ∈ Set.Ioc (1 + Real.sqrt (1 - Real.cos γ)) (Real.cos γ + 4 * Real.exp 1) ∪
      Set.Icc (1 - Real.sqrt 3) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
      Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - Real.sqrt (Real.cos γ + 1)) ∪
      Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (Real.cos (γ / 2))) :
    γ / (2 * Real.sqrt (3 * Real.pi)) < |(oscWUpper γ t).im| := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hcos := cos_mem_Ioo_of_pos_of_lt_pi hγ0 hlt; have hc_nn := osc_cos_nonneg hγ0 hγπ
  set C : ℝ := γ / (2 * Real.sqrt (3 * Real.pi)); have hC_pos : 0 < C := by positivity
  have hC_sq : C ^ 2 = γ ^ 2 / (12 * Real.pi) := by
    dsimp [C]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hγ_rhs : 2 * Real.pi < γ ^ 2 / (4 * C ^ 2) - C ^ 2 := by
    rw [hC_sq, show γ ^ 2 / (4 * (γ ^ 2 / (12 * Real.pi))) = 3 * Real.pi by
      field_simp [hγ0.ne']; ring]
    linarith [(div_lt_iff₀ (by positivity : 0 < 12 * Real.pi)).mpr (by nlinarith [Real.pi_pos] :
      γ ^ 2 < Real.pi * (12 * Real.pi))]
  have hB_ge (q B : ℝ) (hsq : (oscWUpper γ t) ^ 2 = (Real.log q : ℂ) + Complex.I * (B : ℂ))
      (hq0 : 0 < q) (hq64 : q ≤ 64) (hB : γ ≤ |B|) : C < |(oscWUpper γ t).im| := by
    have h64 : (64 : ℝ) ≤ Real.exp (2 * Real.pi) := by
      have h1 : (2 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num)
        Real.exp_one_gt_two.le 6
      rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at h1
      exact (by norm_num : (64 : ℝ) = 2 ^ 6).le.trans
        (h1.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])))
    have hlog := (Real.log_le_log hq0 (hq64.trans h64)).trans_eq (Real.log_exp _)
    have hB2 : γ ^ 2 ≤ B ^ 2 := by rw [← sq_abs B]; exact pow_le_pow_left₀ hγ0.le hB 2
    exact abs_im_gt_of_sq_eq hsq hC_pos (lt_of_le_of_lt hlog (hγ_rhs.trans_le (sub_le_sub_right
      (div_le_div_of_nonneg_right hB2 (by positivity)) _)))
  have hsin_pos : 0 < Real.sin γ ^ 2 / 8 := by positivity [Real.sin_pos_of_pos_of_lt_pi hγ0 hlt]
  rcases ht with ((ht1 | ht2) | ht3) | ht4
  · set δ := Real.sqrt (1 - Real.cos γ)
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by linarith [hcos.2])
    have ht_gt1 : 1 < t := by linarith [ht1.1, hδ0]
    refine hB_ge _ γ (oscWUpper_sq_of_gt_one hγ0 hlt ht_gt1)
      (div_pos (by linarith [hcos.2]) (by nlinarith)) ?_ (by rw [abs_of_pos hγ0])
    have hδ2 : δ ^ 2 = 1 - Real.cos γ := Real.sq_sqrt (by linarith [hcos.2])
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [ht1.1, sq_nonneg (t - 1 - δ), show 2 * (t - Real.cos γ) = 2 * (t - 1) + 2 * δ ^ 2 by
      linear_combination -2 * hδ2, show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
  · have hs3_lt : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have ht_in : t ∈ Set.Ioo (-1 : ℝ) (Real.cos γ) := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
    refine hB_ge _ γ (oscWUpper_sq_of_mem_Ioo_neg_one_cos hγ0 hlt ht_in)
      (div_pos (by linarith [ht_in.2]) (by nlinarith [ht_in.1, ht_in.2, hcos.2])) ?_
      (by rw [abs_of_pos hγ0])
    rw [div_le_iff₀ (by nlinarith [ht_in.1, ht_in.2, hcos.2])]
    nlinarith [ht_in.2, hcos.2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring,
      show 1 / 4 < 1 + t by linarith [ht2.1], Real.cos_le_one γ]
  · have hδ_ge1 : 1 ≤ Real.sqrt (Real.cos γ + 1) := Real.le_sqrt_of_sq_le (by linarith)
    have ht_lt : t < -1 := by linarith [ht3.2]
    refine hB_ge _ (-(Real.pi - γ))
      (by rw [oscWUpper_sq_of_lt_neg_one hγ0 hlt ht_lt]; push_cast; ring)
      (div_pos (by linarith) (by nlinarith)) ?_
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [ht3.2, Real.sq_sqrt (show 0 ≤ Real.cos γ + 1 by linarith)]
  · have hc2_lt1 := (cos_mem_Ioo_of_pos_of_lt_pi (γ := γ / 2) (by linarith) (by linarith)).2
    have ht_in : t ∈ Set.Ioo (Real.cos γ) 1 := ⟨by linarith [ht4.1], by linarith [ht4.2]⟩
    refine hB_ge _ (-(Real.pi - γ))
      (by rw [oscWUpper_sq_of_mem_Ioo_cos_one hγ0 hlt ht_in]; push_cast; ring)
      (div_pos (by linarith [ht_in.1]) (by nlinarith [ht_in.1, ht_in.2, hcos.1])) ?_
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have ht2_le : t ^ 2 ≤ Real.cos (γ / 2) ^ 2 := by nlinarith [ht4.2, ht_in.1, hc_nn]
    have h3 : Real.sin (γ / 2) ^ 2 ≤ 1 - t ^ 2 := by linarith [Real.sin_sq_add_cos_sq (γ / 2)]
    rw [div_le_iff₀ (by nlinarith [ht_in.1, ht_in.2, hcos.1])]
    nlinarith [ht_in.2, one_sub_cos_eq_two_sin_half_sq γ, sq_nonneg (Real.sin (γ / 2))]
/-! ### Section 6: Amplitude Bounds on Semicircles (`\label{Le:g2}`, `\label{APP:L9}`) -/
private theorem rpow_le_one_and_lt_of_gt_one {x p : ℝ} (hx : 1 < x) (hp : p ≤ 0) :
    x ^ p ≤ 1 ∧ (p < 0 → x ^ p < 1) :=
  ⟨Real.rpow_le_one_of_one_le_of_nonpos hx.le hp, fun hp0 ↦ by
    simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hx hp0⟩
private theorem eps_lt_one_of_lt_oscEpsBound {γ ε : ℝ} (hε : ε < oscEpsBound γ) : ε < 1 :=
  (hε.trans_le (oscEpsBound_le_terms γ).2.1).trans (Real.exp_lt_one_iff.mpr (by norm_num))
/-- Distance lower bound `1 + cos γ - ε ≤ ‖oscMinusOneArcParam ε θ - cos γ‖` on `Γ_{-1}^+`. -/
theorem norm_oscMinusOneArcParam_sub_cos_ge {γ ε θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) :
    1 + Real.cos γ - ε ≤ ‖oscMinusOneArcParam ε θ - Real.cos γ‖ := by
  have hc_nn := osc_cos_nonneg hγ0 hγπ; have h := dist_arc_ge_sub (-1) (Real.cos γ) hε0.le θ
  rw [show |-1 - Real.cos γ| = 1 + Real.cos γ by rw [abs_of_neg (by linarith)]; ring] at h
  simpa [oscMinusOneArcParam_def] using h
/-- Amplitude factor bound `‖oscMinusOneArcParam ε θ - 1‖ ^ α ≤ 1` (`< 1` for `α < 0`) on
`Γ_{-1}^+`. -/
theorem norm_oscMinusOneArcParam_sub_one_rpow_le {γ ε α θ : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound γ) (hα : α ≤ 0) :
    ‖oscMinusOneArcParam ε θ - 1‖ ^ α ≤ 1 ∧ (α < 0 → ‖oscMinusOneArcParam ε θ - 1‖ ^ α < 1) := by
  have h := dist_arc_ge_sub (-1) 1 hε0.le θ; norm_num at h
  exact rpow_le_one_and_lt_of_gt_one ((by linarith [eps_lt_one_of_lt_oscEpsBound hε] :
    (1 : ℝ) < 2 - ε).trans_le (by simpa [oscMinusOneArcParam_def] using h)) hα
/-- Distance lower bound `1 - cos γ - ε ≤ ‖oscPlusOneArcParam ε θ - cos γ‖` on `Γ_1^+`. -/
theorem norm_oscPlusOneArcParam_sub_cos_ge {γ ε θ : ℝ} (hε0 : 0 < ε) :
    1 - Real.cos γ - ε ≤ ‖oscPlusOneArcParam ε θ - Real.cos γ‖ := by
  have h := dist_arc_ge_sub 1 (Real.cos γ) hε0.le θ
  rw [abs_of_nonneg (by linarith [Real.cos_le_one γ])] at h; simpa [oscPlusOneArcParam_def] using h
/-- Amplitude factor bound `‖oscPlusOneArcParam ε θ + 1‖ ^ β ≤ 1` (`< 1` for `β < 0`) on `Γ_1^+`. -/
theorem norm_oscPlusOneArcParam_add_one_rpow_le {γ ε β θ : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound γ) (hβ : β ≤ 0) :
    ‖oscPlusOneArcParam ε θ + 1‖ ^ β ≤ 1 ∧ (β < 0 → ‖oscPlusOneArcParam ε θ + 1‖ ^ β < 1) := by
  have h := dist_arc_ge_sub 1 (-1) hε0.le θ; norm_num at h
  refine rpow_le_one_and_lt_of_gt_one ?_ hβ
  rw [show oscPlusOneArcParam ε θ + 1 = oscPlusOneArcParam ε θ - ((-1 : ℝ) : ℂ) by push_cast; ring]
  exact (by linarith [eps_lt_one_of_lt_oscEpsBound hε] : (1 : ℝ) < 2 - ε).trans_le
    (by simpa [oscPlusOneArcParam_def] using h)
/-- Exact radius `‖oscOuterArcParam γ θ - cos γ‖ = 4 * exp 1` on `Γ_o^+` (`\label{Le:g2}`). -/
theorem norm_oscOuterArcParam_sub_cos (γ θ : ℝ) :
    ‖oscOuterArcParam γ θ - Real.cos γ‖ = 4 * Real.exp 1 :=
  norm_arc_sub_center (Real.cos γ) (by positivity) θ
/-- Amplitude factor bound `‖oscOuterArcParam γ θ - 1‖ ^ α ≤ 1` (`< 1` for `α < 0`) on `Γ_o^+`. -/
theorem norm_oscOuterArcParam_sub_one_rpow_le {γ α θ : ℝ} (hα : α ≤ 0) :
    ‖oscOuterArcParam γ θ - 1‖ ^ α ≤ 1 ∧ (α < 0 → ‖oscOuterArcParam γ θ - 1‖ ^ α < 1) := by
  have habs : |Real.cos γ - 1| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos γ], by linarith [Real.cos_le_one γ]⟩
  exact rpow_le_one_and_lt_of_gt_one
    ((by linarith [Real.exp_one_gt_two] : (1 : ℝ) < 4 * Real.exp 1 - |Real.cos γ - 1|).trans_le
      (by simpa [oscOuterArcParam_def] using
        dist_arc_ge_rsub (Real.cos γ) 1 (r := 4 * Real.exp 1) (by positivity) θ)) hα
/-- Amplitude factor bound `‖oscOuterArcParam γ θ + 1‖ ^ β ≤ 1` (`< 1` for `β < 0`) on `Γ_o^+`. -/
theorem norm_oscOuterArcParam_add_one_rpow_le {γ β θ : ℝ} (hβ : β ≤ 0) :
    ‖oscOuterArcParam γ θ + 1‖ ^ β ≤ 1 ∧ (β < 0 → ‖oscOuterArcParam γ θ + 1‖ ^ β < 1) := by
  have habs : |Real.cos γ - (-1 : ℝ)| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos γ], by linarith [Real.cos_le_one γ]⟩
  refine rpow_le_one_and_lt_of_gt_one ?_ hβ
  rw [show oscOuterArcParam γ θ + 1 = oscOuterArcParam γ θ - ((-1 : ℝ) : ℂ) by push_cast; ring]
  have hdist := dist_arc_ge_rsub (Real.cos γ) (-1) (r := 4 * Real.exp 1) (by positivity) θ
  exact (by linarith [Real.exp_one_gt_two] :
    (1 : ℝ) < 4 * Real.exp 1 - |Real.cos γ - (-1 : ℝ)|).trans_le
      (by simpa [oscOuterArcParam_def] using hdist)
/-- Exact radius `‖oscCenterArcParam γ θ - cos γ‖ = sin² γ / 8` on `Γ_x^+` (`\label{Le:g2}`). -/
theorem norm_oscCenterArcParam_sub_cos (γ θ : ℝ) :
    ‖oscCenterArcParam γ θ - Real.cos γ‖ = Real.sin γ ^ 2 / 8 :=
  norm_arc_sub_center (Real.cos γ) (by positivity) θ
/-- Amplitude factor bound `‖oscCenterArcParam γ θ - 1‖ ^ α ≤ 12 * γ ^ (2 * α)` on `Γ_x^+`. -/
theorem norm_oscCenterArcParam_sub_one_rpow_le {γ α θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hα0 : -1 < α) (hα1 : α ≤ 0) :
    ‖oscCenterArcParam γ θ - 1‖ ^ α ≤ 12 * γ ^ (2 * α) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have h1c_ge : γ ^ 2 / 12 ≤ 1 - Real.cos γ - Real.sin γ ^ 2 / 8 := by
    have hsin_ge := half_mul_le_sin (show 0 ≤ γ / 2 by linarith) (by linarith : γ / 2 ≤ Real.pi / 2)
    rw [one_sub_cos_eq_two_sin_half_sq]; nlinarith [sin_div_two_le_sin_half hγ0.le hlt.le,
      Real.sin_nonneg_of_nonneg_of_le_pi hγ0.le hlt.le]
  have hnorm_ge : γ ^ 2 / 12 ≤ ‖oscCenterArcParam γ θ - 1‖ := by
    have h := dist_arc_ge_sub (Real.cos γ) 1 (r := Real.sin γ ^ 2 / 8) (by positivity) θ
    rw [show |Real.cos γ - 1| = 1 - Real.cos γ by
      rw [abs_of_nonpos (by linarith [Real.cos_le_one γ])]; ring] at h
    exact h1c_ge.trans (by simpa [oscCenterArcParam_def] using h)
  have h2 : (γ ^ 2 / 12) ^ α = (12 : ℝ) ^ (-α) * γ ^ (2 * α) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast γ 2,
      ← Real.rpow_mul hγ0.le, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]; norm_num; ring
  have h3 : (12 : ℝ) ^ (-α) ≤ 12 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12)
      (by linarith : -α ≤ 1)
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge hα1).trans
    (h2.le.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hγ0.le _)))
/-- Amplitude factor bound `‖oscCenterArcParam γ θ + 1‖ ^ β ≤ 2` on `Γ_x^+` (`\label{Le:g2}`). -/
theorem norm_oscCenterArcParam_add_one_rpow_le {γ β θ : ℝ}
    (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) (hβ0 : -1 < β) (hβ1 : β ≤ 0) :
    ‖oscCenterArcParam γ θ + 1‖ ^ β ≤ 2 := by
  have hc_nn := osc_cos_nonneg hγ0 hγπ
  have hnorm_ge : 1 / 2 ≤ ‖oscCenterArcParam γ θ + 1‖ := by
    rw [show oscCenterArcParam γ θ + 1 = oscCenterArcParam γ θ - ((-1 : ℝ) : ℂ) by push_cast; ring]
    have h := dist_arc_ge_sub (Real.cos γ) (-1) (r := Real.sin γ ^ 2 / 8) (by positivity) θ
    rw [show |Real.cos γ - (-1 : ℝ)| = 1 + Real.cos γ by rw [abs_of_pos (by linarith)]; ring] at h
    exact (by linarith [Real.sin_sq_le_one γ] : 1 / 2 ≤ 1 + Real.cos γ - Real.sin γ ^ 2 / 8).trans
      (by simpa [oscCenterArcParam_def] using h)
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hnorm_ge hβ1).trans ?_
  rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -β ≤ 1)
private theorem norm_pm_one_add_eps_lt_one {s ε : ℝ} (hs : s ^ 2 = 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖(s : ℂ) + (ε : ℂ) * (((-s * (Real.sqrt 2 / 2) : ℝ) : ℂ) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)‖ < 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  refine Real.sqrt_lt' one_pos |>.mpr ?_
  have hs2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add]
  have hid : (s + ε * (-s * (Real.sqrt 2 / 2))) * (s + ε * (-s * (Real.sqrt 2 / 2))) +
      ε * (Real.sqrt 2 / 2) * (ε * (Real.sqrt 2 / 2)) = 1 - ε * (Real.sqrt 2 - ε) := by
    linear_combination (1 - ε * Real.sqrt 2 + ε ^ 2 / 2) * hs +
      (ε ^ 2 / 4 * (s ^ 2 + 1)) * Real.sq_sqrt zero_le_two
  rw [hid]; nlinarith
/-- Counterexample showing that for `ε ∈ (0, oscEpsBound (π / 2))`, `‖z - cos γ‖` on `Γ_{-1}^+`
drops strictly below `1 + cos γ` (`\label{APP:L9}`). -/
theorem exists_norm_oscMinusOneArcParam_sub_cos_lt {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound (Real.pi / 2)) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, ‖oscMinusOneArcParam ε θ - Real.cos (Real.pi / 2)‖ <
      1 + Real.cos (Real.pi / 2) := by
  refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have h := norm_pm_one_add_eps_lt_one (s := -1) (by norm_num) hε0 (eps_lt_one_of_lt_oscEpsBound hε)
  rw [Real.cos_pi_div_two, oscMinusOneArcParam_def, Complex.ofReal_zero, sub_zero, add_zero,
    mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; simpa using h
/-- Counterexample showing that for `ε ∈ (0, oscEpsBound (π / 2))`, `‖z - cos γ‖` on `Γ_1^+`
drops strictly below `1 - cos γ` (`\label{APP:L9}`). -/
theorem exists_norm_oscPlusOneArcParam_sub_cos_lt {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound (Real.pi / 2)) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, ‖oscPlusOneArcParam ε θ - Real.cos (Real.pi / 2)‖ <
      1 - Real.cos (Real.pi / 2) := by
  refine ⟨3 * Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  have hc34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h := norm_pm_one_add_eps_lt_one (s := 1) (by norm_num) hε0 (eps_lt_one_of_lt_oscEpsBound hε)
  rw [Real.cos_pi_div_two, oscPlusOneArcParam_def, Complex.ofReal_zero, sub_zero, sub_zero,
    mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc34, hs34]
  simpa using h
end Papers.arxiv_2508_04520
end
end
