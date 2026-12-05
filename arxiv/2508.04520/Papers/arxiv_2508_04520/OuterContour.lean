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

public import Papers.arxiv_2508_04520.OuterPhase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Outer-Region Keyhole Contour, Slit Boundary Limits, and Pointwise Bounds

Develops the keyhole contour `Γ^0`, upper and lower slit boundary limits of `outerW` and
`outerAmplitude`, lower bounds on `‖outerW γ z‖` and `‖outerW γ z - u‖` (Lemma 1), and pointwise
upper bounds on `‖outerAmplitude α β γ z‖` (Lemma 2) for `x = Real.cosh γ` (`0 < γ`) under
standard Lean axioms.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520`):
  `\label{Eq:ginu}`, Notation 1, `\label{Le:|w||w-u|1}`, `\label{Le:g1}` (lines 445–670), and
  Appendix A.1–A.2 (`\label{APP:L1}`, `\label{APP:L2}`, lines 1806–1938).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Keyhole Radii, Slit Boundary Limits, and Contour Integrals -/

private theorem hasDerivAt_congr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : 𝕜 → F} {d d' : F} {x : 𝕜}
    (h : HasDerivAt f d x) (hf : ∀ y, g y = f y) (hd : d = d') : HasDerivAt g d' x :=
  hd ▸ h.congr_of_eventuallyEq (Eventually.of_forall hf)

private theorem eq_one_of_sq_eq_one_uIcc {q : ℝ → ℂ} {a b : ℝ}
    (hq_cont : ContinuousOn q (Set.uIcc a b))
    (hq_sq : ∀ t ∈ Set.uIcc a b, q t ^ 2 = 1) (hqa : q a = 1) : q b = 1 := by
  by_contra hqb
  have hd : ∀ t ∈ Set.uIcc a b, ‖q t - 1‖ = 0 ∨ ‖q t - 1‖ = 2 := fun t ht ↦ by
    rcases mul_eq_zero.mp (show (q t - 1) * (q t + 1) = 0 by linear_combination hq_sq t ht) with
      h1 | h2
    · exact Or.inl (by rw [h1, norm_zero])
    · exact Or.inr (by rw [show q t = -1 by linear_combination h2,
        show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_ofNat])
  have hnb := (hd b right_mem_uIcc).resolve_left (sub_ne_zero.mpr hqb ∘ norm_eq_zero.mp)
  have hivt := intermediate_value_uIcc (f := fun t ↦ ‖q t - 1‖)
    ((hq_cont.sub continuousOn_const).norm)
  rw [show ‖q a - 1‖ = 0 by rw [hqa, sub_self, norm_zero], hnb,
    Set.uIcc_of_le zero_le_two] at hivt
  obtain ⟨t, ht, ht1⟩ := hivt ⟨zero_le_one, one_le_two⟩
  rcases hd t ht with h0 | h2 <;> linarith

/-- Inner keyhole circle radius `(cosh γ - 1) / (4 * (cosh γ + 2) ^ 4)`. -/
def outerInnerRadius (γ : ℝ) : ℝ :=
  (Real.cosh γ - 1) / (4 * (Real.cosh γ + 2) ^ 4)

theorem outerInnerRadius_def (γ : ℝ) :
    outerInnerRadius γ = (Real.cosh γ - 1) / (4 * (Real.cosh γ + 2) ^ 4) := by rfl

/-- Outer keyhole circle radius `10 * (cosh γ + 1)`. -/
def outerOuterRadius (γ : ℝ) : ℝ :=
  10 * (Real.cosh γ + 1)

theorem outerOuterRadius_def (γ : ℝ) :
    outerOuterRadius γ = 10 * (Real.cosh γ + 1) := by rfl

/-- Strict positivity of `outerInnerRadius γ` for `0 < γ`. -/
theorem outerInnerRadius_pos {γ : ℝ} (hγ : 0 < γ) : 0 < outerInnerRadius γ := by
  rw [outerInnerRadius_def]
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  exact div_pos (by linarith) (by positivity)

/-- Strict positivity of `outerOuterRadius γ`. -/
theorem outerOuterRadius_pos (γ : ℝ) : 0 < outerOuterRadius γ := by
  rw [outerOuterRadius_def]; linarith [Real.one_le_cosh γ]

/-- Upper bounds `outerInnerRadius γ < (cosh γ - 1) / 4` and `outerInnerRadius γ < 1 / 4`. -/
theorem outerInnerRadius_lt_quarter {γ : ℝ} (hγ : 0 < γ) :
    outerInnerRadius γ < (Real.cosh γ - 1) / 4 ∧ outerInnerRadius γ < 1 / 4 := by
  rw [outerInnerRadius_def]
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hp2 : 9 < (Real.cosh γ + 2) ^ 2 := by nlinarith
  have hsq : (Real.cosh γ + 2) ^ 4 = ((Real.cosh γ + 2) ^ 2) ^ 2 := by ring
  have hp4 : 81 < (Real.cosh γ + 2) ^ 4 := by rw [hsq]; nlinarith
  have hp4' : Real.cosh γ - 1 < (Real.cosh γ + 2) ^ 4 := by
    have : Real.cosh γ + 2 < (Real.cosh γ + 2) ^ 2 := by nlinarith
    rw [hsq]; nlinarith
  exact ⟨by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith,
    by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩

/-- Separation `1 < cosh γ - outerInnerRadius γ` for `0 < γ`. -/
theorem one_lt_cosh_sub_outerInnerRadius {γ : ℝ} (hγ : 0 < γ) :
    1 < Real.cosh γ - outerInnerRadius γ := by
  linarith [Real.one_lt_cosh.mpr hγ.ne', (outerInnerRadius_lt_quarter hγ).1]

/-- Strict inequality `outerInnerRadius γ < sinh γ` for `0 < γ`. -/
theorem outerInnerRadius_lt_sinh {γ : ℝ} (hγ : 0 < γ) :
    outerInnerRadius γ < Real.sinh γ := by
  have h1 : Real.sinh γ - (Real.cosh γ - 1) = 1 - Real.exp (-γ) := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hexp : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [outerInnerRadius_pos hγ, (outerInnerRadius_lt_quarter hγ).1]

/-- Strict inequality `sinh γ < outerOuterRadius γ`. -/
theorem sinh_lt_outerOuterRadius (γ : ℝ) : Real.sinh γ < outerOuterRadius γ := by
  rw [outerOuterRadius_def]
  have : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-γ), Real.one_le_cosh γ]

/-- Strict inequality `exp γ < outerOuterRadius γ`. -/
theorem exp_lt_outerOuterRadius (γ : ℝ) : Real.exp γ < outerOuterRadius γ := by
  rw [outerOuterRadius_def]
  have h1 : Real.exp γ = Real.cosh γ + Real.sinh γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-γ), Real.one_le_cosh γ]

/-- Separation `cosh γ - outerOuterRadius γ < -1`. -/
theorem cosh_sub_outerOuterRadius_lt_neg_one (γ : ℝ) :
    Real.cosh γ - outerOuterRadius γ < -1 := by
  rw [outerOuterRadius_def]; linarith [Real.one_le_cosh γ]

/-- Boundary limit from the open upper half-plane `{z : ℂ | 0 < z.im}` at `(t : ℂ)`. -/
def outerUpperLimit (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  limUnder (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) F

theorem outerUpperLimit_def (F : ℂ → ℂ) (t : ℝ) :
    outerUpperLimit F t = limUnder (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) F := by rfl

/-- Boundary limit from the open lower half-plane `{z : ℂ | z.im < 0}` at `(t : ℂ)`. -/
def outerLowerLimit (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  limUnder (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) F

theorem outerLowerLimit_def (F : ℂ → ℂ) (t : ℝ) :
    outerLowerLimit F t = limUnder (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) F := by rfl

/-- Upper slit boundary limit `w_+(t)` of `outerW γ` along `ℝ`. -/
def outerWUpper (γ t : ℝ) : ℂ := outerUpperLimit (outerW γ) t

theorem outerWUpper_def (γ t : ℝ) : outerWUpper γ t = outerUpperLimit (outerW γ) t := by rfl

/-- Lower slit boundary limit `w_-(t)` of `outerW γ` along `ℝ`. -/
def outerWLower (γ t : ℝ) : ℂ := outerLowerLimit (outerW γ) t

theorem outerWLower_def (γ t : ℝ) : outerWLower γ t = outerLowerLimit (outerW γ) t := by rfl

/-- Upper slit boundary limit `g_+(t)` of `outerAmplitude α β γ` along `ℝ`. -/
def outerAmplitudeUpper (α β γ t : ℝ) : ℂ := outerUpperLimit (outerAmplitude α β γ) t

theorem outerAmplitudeUpper_def (α β γ t : ℝ) :
    outerAmplitudeUpper α β γ t = outerUpperLimit (outerAmplitude α β γ) t := by rfl

/-- Lower slit boundary limit `g_-(t)` of `outerAmplitude α β γ` along `ℝ`. -/
def outerAmplitudeLower (α β γ t : ℝ) : ℂ := outerLowerLimit (outerAmplitude α β γ) t

theorem outerAmplitudeLower_def (α β γ t : ℝ) :
    outerAmplitudeLower α β γ t = outerLowerLimit (outerAmplitude α β γ) t := by rfl

private theorem nhdsWithin_im_pos_neBot (t : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change 0 < ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I).im; simp [half_pos hε]
  · rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
    linarith

private theorem nhdsWithin_im_neg_neBot (t : ℝ) : (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change ((t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I).im < 0; simp [half_pos hε]
  · rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      ((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (half_pos hε).le]
    linarith

private theorem tendsto_conj_nhdsWithin_im_neg (t : ℝ) :
    Tendsto (starRingEnd ℂ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_conj.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds |>.trans_eq
      (by rw [Complex.conj_ofReal])
  · filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz

/-- Conjugate symmetry of `outerAmplitude α β γ` on `outerSlitDomain γ`. -/
theorem outerAmplitude_conj {α β γ : ℝ} {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    outerAmplitude α β γ (starRingEnd ℂ z) = starRingEnd ℂ (outerAmplitude α β γ z) := by
  have hz' := conj_mem_outerSlitDomain hz
  have h1 := Complex.cpow_conj (starRingEnd ℂ (z - 1)) (α : ℂ)
    (Complex.slitPlane_arg_ne_pi (by simpa using sub_one_mem_slitPlane hz'))
  have h2 := Complex.cpow_conj (starRingEnd ℂ (z + 1)) (β : ℂ)
    (Complex.slitPlane_arg_ne_pi (by simpa using add_one_mem_slitPlane hz'))
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal] at h1 h2
  rw [outerAmplitude_def, outerAmplitude_def,
    show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by rw [map_sub, map_one],
    show starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) by rw [map_add, map_one],
    show starRingEnd ℂ z - (Real.cosh γ : ℂ) = starRingEnd ℂ (z - Real.cosh γ) by
      rw [map_sub, Complex.conj_ofReal], h1, h2, map_div₀, map_mul]

/-- Norm identity `‖outerAmplitude α β γ z‖ = ‖z - 1‖ ^ α * ‖z + 1‖ ^ β / ‖z - cosh γ‖`. -/
theorem norm_outerAmplitude (α β γ : ℝ) (z : ℂ) :
    ‖outerAmplitude α β γ z‖ = ‖z - 1‖ ^ α * ‖z + 1‖ ^ β / ‖z - Real.cosh γ‖ := by
  rw [outerAmplitude_def, norm_div, norm_mul, Complex.norm_cpow_real, Complex.norm_cpow_real]

private theorem log_sub_ofReal_of_im_pos {z : ℂ} (hz : 0 < z.im) (c : ℝ) :
    Complex.log (z - c) = Complex.log ((c : ℂ) - z) + Complex.I * Real.pi := by
  set w : ℂ := (c : ℂ) - z
  have hw_im : w.im < 0 := by simp [w, hz]
  rw [show z - (c : ℂ) = -w by simp [w], Complex.log, Complex.log, norm_neg,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hw_im]
  push_cast; ring

private theorem cpow_sub_ofReal_of_im_pos {z : ℂ} (hz : 0 < z.im) (c α : ℝ) :
    (z - c) ^ (α : ℂ) =
      ((c : ℂ) - z) ^ (α : ℂ) * Complex.exp (Complex.I * Real.pi * (α : ℂ)) := by
  have h1 : z - (c : ℂ) ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have h2 : (c : ℂ) - z ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    log_sub_ofReal_of_im_pos hz c, add_mul, Complex.exp_add]

private def localPhaseUpper (γ t : ℝ) (z : ℂ) : ℂ :=
  (if t < -1 then
    Complex.log (Real.cosh γ - z) - Complex.log (1 - z) - Complex.log (-1 - z) -
      Complex.I * Real.pi
  else if t < 1 then
    Complex.log (Real.cosh γ - z) - Complex.log (1 - z) - Complex.log (z + 1)
  else
    Complex.log (Real.cosh γ - z) - Complex.log (z - 1) - Complex.log (z + 1) +
      Complex.I * Real.pi) - outerPhase γ (Real.exp γ)

private def localAmpUpper (α β γ t : ℝ) (z : ℂ) : ℂ :=
  if t < -1 then
    (1 - z) ^ (α : ℂ) * (-1 - z) ^ (β : ℂ) *
      Complex.exp (Complex.I * Real.pi * ((α : ℂ) + β)) / (z - Real.cosh γ)
  else if t < 1 then
    (1 - z) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) *
      Complex.exp (Complex.I * Real.pi * (α : ℂ)) / (z - Real.cosh γ)
  else outerAmplitude α β γ z

private theorem localPhaseUpper_eq_on_im_pos {γ t : ℝ} {z : ℂ} (hz : 0 < z.im) :
    localPhaseUpper γ t z = outerPhase γ z - outerPhase γ (Real.exp γ) := by
  rw [localPhaseUpper, outerPhase_def γ z]
  have h1c : z - (1 : ℂ) = z - ((1 : ℝ) : ℂ) := by simp
  have h2c : z + (1 : ℂ) = z - ((-1 : ℝ) : ℂ) := by push_cast; ring
  split_ifs with h1 h2
  · rw [log_sub_ofReal_of_im_pos hz (Real.cosh γ), h1c, log_sub_ofReal_of_im_pos hz 1, h2c,
      log_sub_ofReal_of_im_pos hz (-1), show ((1 : ℝ) : ℂ) - z = 1 - z by simp,
      show ((-1 : ℝ) : ℂ) - z = -1 - z by push_cast; ring]; ring
  · rw [log_sub_ofReal_of_im_pos hz (Real.cosh γ), h1c, log_sub_ofReal_of_im_pos hz 1,
      show ((1 : ℝ) : ℂ) - z = 1 - z by simp]; ring
  · rw [log_sub_ofReal_of_im_pos hz (Real.cosh γ)]; ring

private theorem localAmpUpper_eq_on_im_pos (α β γ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    localAmpUpper α β γ t z = outerAmplitude α β γ z := by
  rw [localAmpUpper]
  have h1c : z - (1 : ℂ) = z - ((1 : ℝ) : ℂ) := by simp
  have h2c : z + (1 : ℂ) = z - ((-1 : ℝ) : ℂ) := by push_cast; ring
  split_ifs with h1 h2
  · rw [outerAmplitude_def, h1c, cpow_sub_ofReal_of_im_pos hz 1 α, h2c,
      cpow_sub_ofReal_of_im_pos hz (-1) β, show ((1 : ℝ) : ℂ) - z = 1 - z by simp,
      show ((-1 : ℝ) : ℂ) - z = -1 - z by push_cast; ring, mul_add, Complex.exp_add]; ring
  · rw [outerAmplitude_def, h1c, cpow_sub_ofReal_of_im_pos hz 1 α,
      show ((1 : ℝ) : ℂ) - z = 1 - z by simp]; ring
  · rfl

private theorem continuousAt_localAmpUpper (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (localAmpUpper α β γ t) (t : ℂ) := by
  have hcne : (t : ℂ) - Real.cosh γ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne)
  by_cases h1 : t < -1
  · have heq : localAmpUpper α β γ t = fun z ↦ (1 - z) ^ (α : ℂ) * (-1 - z) ^ (β : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((α : ℂ) + β)) / (z - Real.cosh γ) := by
      funext z; dsimp only [localAmpUpper]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
    rw [heq]
    have hm1 : (1 : ℂ) - (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hm2 : (-1 : ℂ) - (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    exact ((((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const hm1).mul
      (((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).cpow_const hm2)).mul
      (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) hcne).continuousAt
  · by_cases h2 : t < 1
    · have hgt : -1 < t := lt_of_le_of_ne (not_lt.mp h1) ht1.symm
      have heq : localAmpUpper α β γ t = fun z ↦ (1 - z) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) *
          Complex.exp (Complex.I * Real.pi * (α : ℂ)) / (z - Real.cosh γ) := by
        funext z; dsimp only [localAmpUpper]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
      rw [heq]
      have hm1 : (1 : ℂ) - (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hm2 : (t : ℂ) + 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      exact ((((((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const hm1).mul
        ((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const hm2)).mul
        (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hcne).continuousAt
    · have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp h2) ht2.symm
      have heq : localAmpUpper α β γ t = fun z : ℂ ↦
          (z - 1) ^ (α : ℂ) * (z + 1) ^ (β : ℂ) / (z - Real.cosh γ) := by
        funext z; dsimp only [localAmpUpper]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          outerAmplitude_def]
      rw [heq]
      have hm1 : (t : ℂ) - 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hm2 : (t : ℂ) + 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      exact ((((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cpow_const hm1).mul
        ((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const hm2)).div
        (differentiableAt_id.sub (differentiableAt_const _)) hcne).continuousAt

private theorem two_mul_exp_mul_cosh_sub_ge {γ t : ℝ} :
    Real.exp (2 * γ) * (1 - t ^ 2) ≤ 2 * Real.exp γ * (Real.cosh γ - t) := by
  have he2 : Real.exp (2 * γ) = Real.exp γ ^ 2 := by
    rw [show 2 * γ = γ + γ by ring, Real.exp_add, sq]
  have h1 : 2 * Real.exp γ * Real.cosh γ = Real.exp γ ^ 2 + 1 := by
    rw [Real.cosh_eq]
    have : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination this
  rw [he2]; nlinarith [sq_nonneg (Real.exp γ * t - 1)]

private theorem localPhaseUpper_ofReal_mem_slitPlane {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    localPhaseUpper γ t (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, localPhaseUpper, outerPhase_exp hγ]
  have hct : 0 < Real.cosh γ - t := by linarith
  split_ifs with h1 h2
  · right
    have ha : 0 < 1 - t := by linarith
    have hb : 0 < -1 - t := by linarith
    rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      show (-1 : ℂ) - (t : ℂ) = ((-1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
    simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, sub_zero, neg_zero]
    linarith [Real.pi_pos]
  · left
    have hgt : -1 < t := lt_of_le_of_ne (not_lt.mp h1) ht1.symm
    have ha : 0 < 1 - t := by linarith
    have hb : 0 < t + 1 := by linarith
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    have hlog : Real.log (Real.cosh γ - t) - Real.log (1 - t) - Real.log (t + 1) -
        (-γ - Real.log 2) = Real.log (2 * Real.exp γ * (Real.cosh γ - t) / (1 - t ^ 2)) := by
      rw [Real.log_div (by positivity) h1t2.ne', Real.log_mul (by positivity) hct.ne',
        Real.log_mul two_ne_zero (Real.exp_pos γ).ne', Real.log_exp,
        show 1 - t ^ 2 = (1 - t) * (t + 1) by ring, Real.log_mul ha.ne' hb.ne']; ring
    rw [hlog]
    have hge : Real.exp (2 * γ) ≤ 2 * Real.exp γ * (Real.cosh γ - t) / (1 - t ^ 2) :=
      (le_div_iff₀ h1t2).mpr two_mul_exp_mul_cosh_sub_ge
    linarith [Real.log_le_log (Real.exp_pos (2 * γ)) hge, Real.log_exp (2 * γ)]
  · right
    have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp h2) ht2.symm
    have ha : 0 < t - 1 := by linarith
    have hb : 0 < t + 1 := by linarith
    rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
    simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add,
      sub_zero, neg_zero]
    exact Real.pi_ne_zero

/-- Upper half-plane limit of `outerAmplitude α β γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem tendsto_outerAmplitude_nhdsWithin_im_pos (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerAmplitude α β γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (outerAmplitudeUpper α β γ t)) := by
  have hlim : Tendsto (outerAmplitude α β γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (localAmpUpper α β γ t (t : ℂ))) := by
    refine ((continuousAt_localAmpUpper α β ht ht1 ht2).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact localAmpUpper_eq_on_im_pos α β γ t hz
  have _ := nhdsWithin_im_pos_neBot t
  rw [outerAmplitudeUpper_def, outerUpperLimit_def, hlim.limUnder_eq]; exact hlim

private theorem outerAmplitudeUpper_eq_local (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerAmplitudeUpper α β γ t = localAmpUpper α β γ t (t : ℂ) := by
  have _ := nhdsWithin_im_pos_neBot t
  exact tendsto_nhds_unique (tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2)
    (((continuousAt_localAmpUpper α β ht ht1 ht2).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact localAmpUpper_eq_on_im_pos α β γ t hz))

/-- Lower half-plane limit of `outerAmplitude α β γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem tendsto_outerAmplitude_nhdsWithin_im_neg (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerAmplitude α β γ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (outerAmplitudeLower α β γ t)) := by
  have hlim : Tendsto (outerAmplitude α β γ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (starRingEnd ℂ (outerAmplitudeUpper α β γ t))) := by
    refine ((Complex.continuous_conj.tendsto _).comp
      ((tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2).comp
        (tendsto_conj_nhdsWithin_im_neg t))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change starRingEnd ℂ (outerAmplitude α β γ (starRingEnd ℂ z)) = outerAmplitude α β γ z
    rw [outerAmplitude_conj (mem_outerSlitDomain_iff.mpr (Or.inl hz.ne)), Complex.conj_conj]
  have _ := nhdsWithin_im_neg_neBot t
  rw [outerAmplitudeLower_def, outerLowerLimit_def, hlim.limUnder_eq]; exact hlim

/-- Conjugate relation `outerAmplitudeLower α β γ t = conj (outerAmplitudeUpper α β γ t)`. -/
theorem outerAmplitudeLower_eq_conj (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerAmplitudeLower α β γ t = starRingEnd ℂ (outerAmplitudeUpper α β γ t) := by
  have _ := nhdsWithin_im_neg_neBot t
  rw [outerAmplitudeLower_def, outerLowerLimit_def]
  refine Tendsto.limUnder_eq (((Complex.continuous_conj.tendsto _).comp
    ((tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2).comp
      (tendsto_conj_nhdsWithin_im_neg t))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change starRingEnd ℂ (outerAmplitude α β γ (starRingEnd ℂ z)) = outerAmplitude α β γ z
  rw [outerAmplitude_conj (mem_outerSlitDomain_iff.mpr (Or.inl hz.ne)), Complex.conj_conj]

/-- Exact norm of `outerAmplitudeUpper α β γ t` for `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem norm_outerAmplitudeUpper (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ‖outerAmplitudeUpper α β γ t‖ = |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ| := by
  have _ := nhdsWithin_im_pos_neBot t
  have h1 := (continuous_norm.tendsto _).comp
    (tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2)
  have h2 : Tendsto (fun z : ℂ ↦ ‖outerAmplitude α β γ z‖) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (|t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ|)) := by
    simp only [norm_outerAmplitude]
    have ha : ‖(t : ℂ) - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast ht2))
    have hb : ‖(t : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.mpr
      (fun h ↦ ht1 (by exact_mod_cast eq_neg_of_add_eq_zero_left h))
    have hc : ‖(t : ℂ) - Real.cosh γ‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast ht.ne))
    have hcont : ContinuousAt (fun z : ℂ ↦ ‖z - 1‖ ^ α * ‖z + 1‖ ^ β / ‖z - Real.cosh γ‖)
        (t : ℂ) :=
      ((((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
        (Or.inl ha)).mul
        ((continuous_norm.comp (continuous_id.add continuous_const)).continuousAt.rpow_const
          (Or.inl hb))).div
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt hc)
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq ?_
    rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (t : ℂ) - Real.cosh γ = ((t - Real.cosh γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
  exact tendsto_nhds_unique h1 h2

/-- Exact norm of `outerAmplitudeLower α β γ t` for `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem norm_outerAmplitudeLower (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ‖outerAmplitudeLower α β γ t‖ = |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ| := by
  rw [outerAmplitudeLower_eq_conj α β ht ht1 ht2, Complex.norm_conj,
    norm_outerAmplitudeUpper α β ht ht1 ht2]

/-- Continuity of `outerAmplitudeUpper α β γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem continuousAt_outerAmplitudeUpper (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerAmplitudeUpper α β γ) t := by
  refine ((continuousAt_localAmpUpper α β ht ht1 ht2).comp
    Complex.continuous_ofReal.continuousAt).congr ?_
  by_cases hlt1 : t < -1
  · filter_upwards [gt_mem_nhds hlt1] with s hs
    rw [outerAmplitudeUpper_eq_local α β (hs.trans (by linarith [Real.one_le_cosh γ]))
      hs.ne (by linarith)]
    simp [localAmpUpper, hs, hlt1]
  · by_cases hlt2 : t < 1
    · have hgt : -1 < t := lt_of_le_of_ne (not_lt.mp hlt1) ht1.symm
      filter_upwards [lt_mem_nhds hgt, gt_mem_nhds hlt2] with s hs1 hs2
      rw [outerAmplitudeUpper_eq_local α β (hs2.trans_le (Real.one_le_cosh γ)) hs1.ne' hs2.ne]
      simp [localAmpUpper, not_lt.mpr hs1.le, not_lt.mpr hgt.le, hs2, hlt2]
    · have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp hlt2) ht2.symm
      filter_upwards [lt_mem_nhds hgt, gt_mem_nhds ht] with s hs1 hs2
      rw [outerAmplitudeUpper_eq_local α β hs2 (by linarith) hs1.ne']
      simp [localAmpUpper, not_lt.mpr (show -1 ≤ s by linarith), not_lt.mpr hs1.le,
        not_lt.mpr (show -1 ≤ t by linarith), not_lt.mpr hgt.le]

private theorem exists_local_outerW_extension {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ∃ (δ₀ : ℝ) (s : ℂ), 0 < δ₀ ∧ (s = 1 ∨ s = -1) ∧
      ContinuousOn (fun z ↦ s * localPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹))
        (Metric.ball (t : ℂ) δ₀) ∧
      ∀ z ∈ Metric.ball (t : ℂ) δ₀, 0 < z.im →
        outerW γ z = s * localPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹) := by
  have hslit := localPhaseUpper_ofReal_mem_slitPlane hγ ht ht1 ht2
  have hopen_dom : ∃ U : Set ℂ, IsOpen U ∧ (t : ℂ) ∈ U ∧
      ContinuousOn (localPhaseUpper γ t) U ∧
      ∀ z ∈ U, localPhaseUpper γ t z ∈ Complex.slitPlane := by
    by_cases h1 : t < -1
    · let U := {z : ℂ | z.re < -1}
      have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
      have heq : localPhaseUpper γ t = fun z ↦
          Complex.log (Real.cosh γ - z) - Complex.log (1 - z) - Complex.log (-1 - z) -
            Complex.I * Real.pi - outerPhase γ (Real.exp γ) := by
        funext z; dsimp only [localPhaseUpper]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      have hcU : ContinuousOn (localPhaseUpper γ t) U := fun z hz ↦ by
        have hre : z.re < -1 := hz
        have hmc : (Real.cosh γ : ℂ) - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [Real.one_le_cosh γ]))
        have hm1 : (1 : ℂ) - z ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
        have hm2 : (-1 : ℂ) - z ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
        rw [heq]
        exact ((((((continuousAt_const.sub continuousAt_id).clog hmc).sub
          ((continuousAt_const.sub continuousAt_id).clog hm1)).sub
          ((continuousAt_const.sub continuousAt_id).clog hm2)).sub continuousAt_const).sub
          continuousAt_const).continuousWithinAt
      exact ⟨U ∩ localPhaseUpper γ t ⁻¹' Complex.slitPlane,
        hcU.isOpen_inter_preimage hU Complex.isOpen_slitPlane, ⟨by simp [U, h1], hslit⟩,
        hcU.mono Set.inter_subset_left, fun _ hz ↦ hz.2⟩
    · by_cases h2 : t < 1
      · have hgt : -1 < t := lt_of_le_of_ne (not_lt.mp h1) ht1.symm
        let U := {z : ℂ | -1 < z.re ∧ z.re < 1}
        have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
        have heq : localPhaseUpper γ t = fun z ↦
            Complex.log (Real.cosh γ - z) - Complex.log (1 - z) - Complex.log (z + 1) -
              outerPhase γ (Real.exp γ) := by
          funext z; dsimp only [localPhaseUpper]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hcU : ContinuousOn (localPhaseUpper γ t) U := fun z hz ↦ by
          have hre : -1 < z.re ∧ z.re < 1 := hz
          have hmc : (Real.cosh γ : ℂ) - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
            (Or.inl (by
              simp only [Complex.sub_re, Complex.ofReal_re]
              linarith [Real.one_le_cosh γ, hre.2]))
          have hm1 : (1 : ℂ) - z ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre.2]))
          have hm2 : z + 1 ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hre.1]))
          rw [heq]
          exact (((((continuousAt_const.sub continuousAt_id).clog hmc).sub
            ((continuousAt_const.sub continuousAt_id).clog hm1)).sub
            ((continuousAt_id.add continuousAt_const).clog hm2)).sub
            continuousAt_const).continuousWithinAt
        exact ⟨U ∩ localPhaseUpper γ t ⁻¹' Complex.slitPlane,
          hcU.isOpen_inter_preimage hU Complex.isOpen_slitPlane, ⟨by simp [U, hgt, h2], hslit⟩,
          hcU.mono Set.inter_subset_left, fun _ hz ↦ hz.2⟩
      · have hgt : 1 < t := lt_of_le_of_ne (not_lt.mp h2) ht2.symm
        let U := {z : ℂ | 1 < z.re ∧ z.re < Real.cosh γ}
        have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
        have heq : localPhaseUpper γ t = fun z ↦
            Complex.log (Real.cosh γ - z) - Complex.log (z - 1) - Complex.log (z + 1) +
              Complex.I * Real.pi - outerPhase γ (Real.exp γ) := by
          funext z; dsimp only [localPhaseUpper]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hcU : ContinuousOn (localPhaseUpper γ t) U := fun z hz ↦ by
          have hre : 1 < z.re ∧ z.re < Real.cosh γ := hz
          have hmc : (Real.cosh γ : ℂ) - z ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre.2]))
          have hm1 : z - 1 ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre.1]))
          have hm2 : z + 1 ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hre.1]))
          rw [heq]
          exact ((((((continuousAt_const.sub continuousAt_id).clog hmc).sub
            ((continuousAt_id.sub continuousAt_const).clog hm1)).sub
            ((continuousAt_id.add continuousAt_const).clog hm2)).add continuousAt_const).sub
            continuousAt_const).continuousWithinAt
        exact ⟨U ∩ localPhaseUpper γ t ⁻¹' Complex.slitPlane,
          hcU.isOpen_inter_preimage hU Complex.isOpen_slitPlane, ⟨by simp [U, hgt, ht], hslit⟩,
          hcU.mono Set.inter_subset_left, fun _ hz ↦ hz.2⟩
  obtain ⟨V, hV_open, htV, hP_cont, hP_slit⟩ := hopen_dom
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hV_open (t : ℂ) htV
  let R : ℂ → ℂ := fun z ↦ localPhaseUpper γ t z ^ (((2 : ℕ) : ℂ)⁻¹)
  have hR_cont : ContinuousOn R (Metric.ball (t : ℂ) δ₀) := fun z hz ↦
    ((hP_cont.continuousAt (hV_open.mem_nhds (hball hz))).cpow continuousAt_const
      (hP_slit z (hball hz))).continuousWithinAt
  have hR_sq : ∀ z, (R z) ^ 2 = localPhaseUpper γ t z := fun z ↦
    Complex.cpow_nat_inv_pow (localPhaseUpper γ t z) two_ne_zero
  have hR_ne : ∀ z ∈ Metric.ball (t : ℂ) δ₀, R z ≠ 0 := fun z hz h0 ↦ by
    have hsq := hR_sq z; rw [h0, zero_pow two_ne_zero] at hsq
    exact Complex.slitPlane_ne_zero (hP_slit z (hball hz)) hsq.symm
  let z₀ : ℂ := (t : ℂ) + ((δ₀ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_ball : z₀ ∈ Metric.ball (t : ℂ) δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z₀, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (half_pos hδ₀).le]; linarith
  have hz₀_im : 0 < z₀.im := by simp [z₀, hδ₀]
  have hz₀_dom : z₀ ∈ outerSlitDomain γ := mem_outerSlitDomain_iff.mpr (Or.inl hz₀_im.ne')
  let s : ℂ := outerW γ z₀ / R z₀
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]
    rw [div_pow, outerW_sq hγ hz₀_dom, ← localPhaseUpper_eq_on_im_pos (t := t) hz₀_im, ← hR_sq,
      div_self (pow_ne_zero 2 (hR_ne z₀ hz₀_ball))]
  have hs_cases : s = 1 ∨ s = -1 := by
    rcases mul_eq_zero.mp (show (s - 1) * (s + 1) = 0 by linear_combination hs_sq) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have hs_ne : s ≠ 0 :=
    hs_cases.elim (fun h ↦ h ▸ one_ne_zero) (fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
  refine ⟨δ₀, s, hδ₀, hs_cases, continuousOn_const.mul hR_cont, fun z hz hzim ↦ ?_⟩
  let seg : ℝ → ℂ := fun u ↦ (1 - u) • z₀ + u • z
  have hseg_ball : ∀ u ∈ Set.uIcc (0 : ℝ) 1, seg u ∈ Metric.ball (t : ℂ) δ₀ := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact convex_ball (t : ℂ) δ₀ hz₀_ball hz (by linarith [hu.2]) hu.1 (by ring)
  have hseg_im : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (seg u).im := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [seg, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · simpa using hz₀_im
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hz₀_im.le)
        (mul_pos hupos hzim)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let q : ℝ → ℂ := fun u ↦ outerW γ (seg u) / (s * R (seg u))
  have hq_cont : ContinuousOn q (Set.uIcc 0 1) :=
    ((differentiableOn_outerW hγ).continuousOn.comp hseg_cont.continuousOn
      fun u hu ↦ mem_outerSlitDomain_iff.mpr (Or.inl (hseg_im u hu).ne')).div
      (continuousOn_const.mul (hR_cont.comp hseg_cont.continuousOn hseg_ball))
      fun u hu ↦ mul_ne_zero hs_ne (hR_ne _ (hseg_ball u hu))
  have hq_sq : ∀ u ∈ Set.uIcc 0 1, q u ^ 2 = 1 := fun u hu ↦ by
    have him := hseg_im u hu; dsimp only [q]
    rw [div_pow, mul_pow, hs_sq, one_mul,
      outerW_sq hγ (mem_outerSlitDomain_iff.mpr (Or.inl him.ne')),
      ← localPhaseUpper_eq_on_im_pos (t := t) him, ← hR_sq,
      div_self (pow_ne_zero 2 (hR_ne _ (hseg_ball u hu)))]
  have hq0 : q 0 = 1 := by
    dsimp only [q, seg]; simp only [sub_zero, one_smul, zero_smul, add_zero]
    have hR0 := hR_ne z₀ hz₀_ball
    have hw0 : outerW γ z₀ ≠ 0 := (outerW_eq_zero_iff hγ hz₀_dom).not.mpr fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    dsimp only [s]; field_simp [hR0, hw0]
  have hq1 := eq_one_of_sq_eq_one_uIcc hq_cont hq_sq hq0
  dsimp only [q] at hq1
  rw [show seg 1 = z by simp [seg], div_eq_one_iff_eq (mul_ne_zero hs_ne (hR_ne z hz))] at hq1
  exact hq1

/-- Upper half-plane limit of `outerW γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}` (`0 < γ`). -/
theorem tendsto_outerW_nhdsWithin_im_pos {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerW γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (outerWUpper γ t)) := by
  obtain ⟨δ₀, s, hδ₀, _, hcont, heq⟩ := exists_local_outerW_extension hγ ht ht1 ht2
  have hlim : Tendsto (outerW γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (s * localPhaseUpper γ t (t : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹))) := by
    refine ((hcont.continuousAt (Metric.ball_mem_nhds (t : ℂ) hδ₀)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) hδ₀),
      self_mem_nhdsWithin] with z hz hzim
    exact (heq z hz hzim).symm
  have _ := nhdsWithin_im_pos_neBot t
  rw [outerWUpper_def, outerUpperLimit_def, hlim.limUnder_eq]; exact hlim

private theorem outerWUpper_sq_eq_localPhaseUpper {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    (outerWUpper γ t) ^ 2 = localPhaseUpper γ t (t : ℂ) := by
  obtain ⟨δ₀, s, hδ₀, hs, hcont, heq⟩ := exists_local_outerW_extension hγ ht ht1 ht2
  have hlim : Tendsto (outerW γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (s * localPhaseUpper γ t (t : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹))) := by
    refine ((hcont.continuousAt (Metric.ball_mem_nhds (t : ℂ) hδ₀)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (t : ℂ) hδ₀),
      self_mem_nhdsWithin] with z hz hzim
    exact (heq z hz hzim).symm
  have _ := nhdsWithin_im_pos_neBot t
  have hw := tendsto_nhds_unique (tendsto_outerW_nhdsWithin_im_pos hγ ht ht1 ht2) hlim
  have hs2 : s ^ 2 = 1 := hs.elim (fun h ↦ by rw [h, one_pow]) (fun h ↦ by rw [h, neg_one_sq])
  rw [hw, mul_pow, hs2, one_mul, Complex.cpow_nat_inv_pow _ two_ne_zero]

/-- Square formula for `outerWUpper γ t` on `(-∞, -1)` (`0 < γ`). -/
theorem outerWUpper_sq_of_lt_neg_one {γ t : ℝ} (hγ : 0 < γ) (ht : t < -1) :
    (outerWUpper γ t) ^ 2 =
      ((Real.log (Real.cosh γ - t) - Real.log (1 - t) - Real.log (-1 - t) +
        γ + Real.log 2 : ℝ) : ℂ) - Complex.I * Real.pi := by
  have htc : t < Real.cosh γ := ht.trans (by linarith [Real.one_le_cosh γ])
  rw [outerWUpper_sq_eq_localPhaseUpper hγ htc ht.ne (by linarith), localPhaseUpper,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h, outerPhase_exp hγ]
  have hct : 0 < Real.cosh γ - t := by linarith
  have ha : 0 < 1 - t := by linarith
  have hb : 0 < -1 - t := by linarith
  rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    show (-1 : ℂ) - (t : ℂ) = ((-1 - t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
  simp only [Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- Square formula for `outerWUpper γ t` on `(-1, 1)` (`0 < γ`). -/
theorem outerWUpper_sq_of_mem_Ioo {γ t : ℝ} (hγ : 0 < γ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (outerWUpper γ t) ^ 2 =
      ((Real.log (Real.cosh γ - t) - Real.log (1 - t) - Real.log (t + 1) +
        γ + Real.log 2 : ℝ) : ℂ) := by
  have htc : t < Real.cosh γ := ht.2.trans_le (Real.one_le_cosh γ)
  rw [outerWUpper_sq_eq_localPhaseUpper hγ htc ht.1.ne' ht.2.ne, localPhaseUpper,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1.le),
    ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, outerPhase_exp hγ]
  have hct : 0 < Real.cosh γ - t := by linarith
  have ha : 0 < 1 - t := by linarith [ht.2]
  have hb : 0 < t + 1 := by linarith [ht.1]
  rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
  simp only [Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- Square formula for `outerWUpper γ t` on `(1, cosh γ)` (`0 < γ`). -/
theorem outerWUpper_sq_of_gt_one {γ t : ℝ} (hγ : 0 < γ) (ht1 : 1 < t) (htc : t < Real.cosh γ) :
    (outerWUpper γ t) ^ 2 =
      ((Real.log (Real.cosh γ - t) - Real.log (t - 1) - Real.log (t + 1) +
        γ + Real.log 2 : ℝ) : ℂ) + Complex.I * Real.pi := by
  rw [outerWUpper_sq_eq_localPhaseUpper hγ htc (by linarith) ht1.ne', localPhaseUpper,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), outerPhase_exp hγ]
  have hct : 0 < Real.cosh γ - t := by linarith
  have ha : 0 < t - 1 := by linarith
  have hb : 0 < t + 1 := by linarith
  rw [show (Real.cosh γ : ℂ) - (t : ℂ) = ((Real.cosh γ - t : ℝ) : ℂ) by push_cast; rfl,
    show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
    show (t : ℂ) + 1 = ((t + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hct.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
  simp only [Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- Continuity of `outerWUpper γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}` (`0 < γ`). -/
theorem continuousAt_outerWUpper {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerWUpper γ) t := by
  obtain ⟨δ₀, s, hδ₀, _, hcont, heq⟩ := exists_local_outerW_extension hγ ht ht1 ht2
  have hc := (hcont.continuousAt (Metric.ball_mem_nhds (t : ℂ) hδ₀)).comp
    Complex.continuous_ofReal.continuousAt
  have hopen : IsOpen ({u : ℝ | u < Real.cosh γ} \ {-1, 1}) :=
    (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))
  refine hc.congr ?_
  filter_upwards [hopen.mem_nhds ⟨ht, by simp [ht1, ht2]⟩, Metric.ball_mem_nhds t hδ₀] with
    u ⟨huc, hu12⟩ huball
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu12
  have huballC : (u : ℂ) ∈ Metric.ball (t : ℂ) δ₀ := by
    rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← Real.dist_eq, ← Metric.mem_ball]
  have _ := nhdsWithin_im_pos_neBot u
  have hlim : Tendsto (outerW γ) (𝓝[{z : ℂ | 0 < z.im}] (u : ℂ))
      (𝓝 (s * localPhaseUpper γ t (u : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹))) := by
    refine ((hcont.continuousAt (Metric.isOpen_ball.mem_nhds huballC)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds huballC),
      self_mem_nhdsWithin] with z hz hzim
    exact (heq z hz hzim).symm
  exact (tendsto_nhds_unique (tendsto_outerW_nhdsWithin_im_pos hγ huc hu12.1 hu12.2) hlim).symm

/-- Lower half-plane limit of `outerW γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}` (`0 < γ`). -/
theorem tendsto_outerW_nhdsWithin_im_neg {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerW γ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (outerWLower γ t)) := by
  have hlim : Tendsto (outerW γ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (-starRingEnd ℂ (outerWUpper γ t))) := by
    refine ((continuous_neg.comp Complex.continuous_conj |>.tendsto _).comp
      ((tendsto_outerW_nhdsWithin_im_pos hγ ht ht1 ht2).comp
        (tendsto_conj_nhdsWithin_im_neg t))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change -starRingEnd ℂ (outerW γ (starRingEnd ℂ z)) = outerW γ z
    rw [outerW_conj hγ (mem_outerSlitDomain_iff.mpr (Or.inl hz.ne)), map_neg, Complex.conj_conj,
      neg_neg]
  have _ := nhdsWithin_im_neg_neBot t
  rw [outerWLower_def, outerLowerLimit_def, hlim.limUnder_eq]; exact hlim

/-- Conjugate anti-symmetry `outerWLower γ t = -conj (outerWUpper γ t)`. -/
theorem outerWLower_eq_neg_conj {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerWLower γ t = -starRingEnd ℂ (outerWUpper γ t) := by
  have _ := nhdsWithin_im_neg_neBot t
  rw [outerWLower_def, outerLowerLimit_def]
  refine Tendsto.limUnder_eq (((continuous_neg.comp Complex.continuous_conj |>.tendsto _).comp
    ((tendsto_outerW_nhdsWithin_im_pos hγ ht ht1 ht2).comp
      (tendsto_conj_nhdsWithin_im_neg t))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change -starRingEnd ℂ (outerW γ (starRingEnd ℂ z)) = outerW γ z
  rw [outerW_conj hγ (mem_outerSlitDomain_iff.mpr (Or.inl hz.ne)), map_neg, Complex.conj_conj,
    neg_neg]

/-- Continuity of `outerWLower γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}` (`0 < γ`). -/
theorem continuousAt_outerWLower {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerWLower γ) t := by
  have hc := (continuous_neg.comp Complex.continuous_conj).continuousAt.comp
    (continuousAt_outerWUpper hγ ht ht1 ht2)
  refine hc.congr ?_
  have hopen : IsOpen ({u : ℝ | u < Real.cosh γ} \ {-1, 1}) :=
    (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))
  filter_upwards [hopen.mem_nhds ⟨ht, by simp [ht1, ht2]⟩] with u ⟨huc, hu12⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu12
  exact (outerWLower_eq_neg_conj hγ huc hu12.1 hu12.2).symm

/-- Continuity of `outerAmplitudeLower α β γ` at `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem continuousAt_outerAmplitudeLower (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerAmplitudeLower α β γ) t := by
  have hc := Complex.continuous_conj.continuousAt.comp
    (continuousAt_outerAmplitudeUpper α β ht ht1 ht2)
  refine hc.congr ?_
  have hopen : IsOpen ({u : ℝ | u < Real.cosh γ} \ {-1, 1}) :=
    (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))
  filter_upwards [hopen.mem_nhds ⟨ht, by simp [ht1, ht2]⟩] with u ⟨huc, hu12⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu12
  exact (outerAmplitudeLower_eq_conj α β huc hu12.1 hu12.2).symm

/-- Circular arc parameterization `z(θ) = cosh γ + r * exp (I * θ)`. -/
def outerArcParam (γ r θ : ℝ) : ℂ :=
  (Real.cosh γ : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

theorem outerArcParam_def (γ r θ : ℝ) :
    outerArcParam γ r θ =
      (Real.cosh γ : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

/-- Derivative of `outerArcParam γ r` with respect to `θ`. -/
theorem deriv_outerArcParam (γ r θ : ℝ) :
    deriv (outerArcParam γ r) θ =
      Complex.I * (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  refine (hasDerivAt_congr
    (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp.const_mul (r : ℂ)
      |>.const_add (Real.cosh γ : ℂ))
    (fun _ ↦ rfl) ?_).deriv
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring

private theorem norm_outerArcParam_sub_cosh {γ r θ : ℝ} (hr : 0 ≤ r) :
    ‖outerArcParam γ r θ - Real.cosh γ‖ = r := by
  rw [show outerArcParam γ r θ - (Real.cosh γ : ℂ) =
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [outerArcParam_def, mul_comm],
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Membership `outerArcParam γ r θ ∈ outerSlitDomain γ` for `0 < r` and `θ ∈ (-π, π)`. -/
theorem outerArcParam_mem_outerSlitDomain {γ r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    outerArcParam γ r θ ∈ outerSlitDomain γ := by
  rw [mem_outerSlitDomain_iff, outerArcParam_def]
  by_cases hθ0 : θ = 0
  · subst hθ0; right; simp [hr]
  · left
    have him : ((Real.cosh γ : ℂ) + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im =
        r * Real.sin θ := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    rw [him]
    exact mul_ne_zero hr.ne' ((lt_or_gt_of_ne hθ0).elim
      (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h hθ.1).ne)
      (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi h hθ.2).ne'))

/-- Counterclockwise outer circle integral along `‖z - cosh γ‖ = outerOuterRadius γ`. -/
def outerOuterArcIntegral (γ : ℝ) (F : ℂ → ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi,
    deriv (outerArcParam γ (outerOuterRadius γ)) θ * F (outerArcParam γ (outerOuterRadius γ) θ)

theorem outerOuterArcIntegral_def (γ : ℝ) (F : ℂ → ℂ) :
    outerOuterArcIntegral γ F =
      ∫ θ in (-Real.pi)..Real.pi,
        deriv (outerArcParam γ (outerOuterRadius γ)) θ *
          F (outerArcParam γ (outerOuterRadius γ) θ) := by rfl

/-- Clockwise inner circle integral along `‖z - cosh γ‖ = outerInnerRadius γ`. -/
def outerInnerArcIntegral (γ : ℝ) (F : ℂ → ℂ) : ℂ :=
  -∫ θ in (-Real.pi)..Real.pi,
    deriv (outerArcParam γ (outerInnerRadius γ)) θ * F (outerArcParam γ (outerInnerRadius γ) θ)

theorem outerInnerArcIntegral_def (γ : ℝ) (F : ℂ → ℂ) :
    outerInnerArcIntegral γ F =
      -∫ θ in (-Real.pi)..Real.pi,
        deriv (outerArcParam γ (outerInnerRadius γ)) θ *
          F (outerArcParam γ (outerInnerRadius γ) θ) := by rfl

/-- Left-to-right upper slit integral along `[cosh γ - R_o, cosh γ - r_x]`. -/
def outerUpperSlitIntegral (γ : ℝ) (F_upper : ℝ → ℂ) : ℂ :=
  ∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ), F_upper t

theorem outerUpperSlitIntegral_def (γ : ℝ) (F_upper : ℝ → ℂ) :
    outerUpperSlitIntegral γ F_upper =
      ∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ),
        F_upper t := by rfl

/-- Right-to-left lower slit integral along `[cosh γ - R_o, cosh γ - r_x]`. -/
def outerLowerSlitIntegral (γ : ℝ) (F_lower : ℝ → ℂ) : ℂ :=
  -∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ), F_lower t

theorem outerLowerSlitIntegral_def (γ : ℝ) (F_lower : ℝ → ℂ) :
    outerLowerSlitIntegral γ F_lower =
      -∫ t in (Real.cosh γ - outerOuterRadius γ)..(Real.cosh γ - outerInnerRadius γ),
        F_lower t := by rfl

/-- First upper-slit subinterval integral along `[cosh γ - R_o, -1]`. -/
def outerUpperSlitIntegral1 (γ : ℝ) (F_upper : ℝ → ℂ) : ℂ :=
  ∫ t in (Real.cosh γ - outerOuterRadius γ)..(-1 : ℝ), F_upper t

theorem outerUpperSlitIntegral1_def (γ : ℝ) (F_upper : ℝ → ℂ) :
    outerUpperSlitIntegral1 γ F_upper =
      ∫ t in (Real.cosh γ - outerOuterRadius γ)..(-1 : ℝ), F_upper t := by rfl

/-- Second upper-slit subinterval integral along `[-1, 1]`. -/
def outerUpperSlitIntegral2 (F_upper : ℝ → ℂ) : ℂ :=
  ∫ t in (-1 : ℝ)..1, F_upper t

theorem outerUpperSlitIntegral2_def (F_upper : ℝ → ℂ) :
    outerUpperSlitIntegral2 F_upper = ∫ t in (-1 : ℝ)..1, F_upper t := by rfl

/-- Third upper-slit subinterval integral along `[1, cosh γ - r_x]`. -/
def outerUpperSlitIntegral3 (γ : ℝ) (F_upper : ℝ → ℂ) : ℂ :=
  ∫ t in (1 : ℝ)..(Real.cosh γ - outerInnerRadius γ), F_upper t

theorem outerUpperSlitIntegral3_def (γ : ℝ) (F_upper : ℝ → ℂ) :
    outerUpperSlitIntegral3 γ F_upper =
      ∫ t in (1 : ℝ)..(Real.cosh γ - outerInnerRadius γ), F_upper t := by rfl

/-- Partition of `outerUpperSlitIntegral` into its three canonical subintervals. -/
theorem outerUpperSlitIntegral_eq_add_subintervals {γ : ℝ} {F_upper : ℝ → ℂ}
    (h1 : IntervalIntegrable F_upper volume (Real.cosh γ - outerOuterRadius γ) (-1))
    (h2 : IntervalIntegrable F_upper volume (-1) 1)
    (h3 : IntervalIntegrable F_upper volume 1 (Real.cosh γ - outerInnerRadius γ)) :
    outerUpperSlitIntegral γ F_upper =
      outerUpperSlitIntegral1 γ F_upper + outerUpperSlitIntegral2 F_upper +
        outerUpperSlitIntegral3 γ F_upper := by
  rw [outerUpperSlitIntegral_def, outerUpperSlitIntegral1_def, outerUpperSlitIntegral2_def,
    outerUpperSlitIntegral3_def,
    ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Positively oriented keyhole contour integral `∮_{Γ^0} F(z) dz` around `Real.exp γ`. -/
def outerKeyholeIntegral (γ : ℝ) (F : ℂ → ℂ) : ℂ :=
  outerInnerArcIntegral γ F + outerUpperSlitIntegral γ (outerUpperLimit F) +
    outerLowerSlitIntegral γ (outerLowerLimit F) + outerOuterArcIntegral γ F

theorem outerKeyholeIntegral_def (γ : ℝ) (F : ℂ → ℂ) :
    outerKeyholeIntegral γ F =
      outerInnerArcIntegral γ F + outerUpperSlitIntegral γ (outerUpperLimit F) +
        outerLowerSlitIntegral γ (outerLowerLimit F) + outerOuterArcIntegral γ F := by rfl

/-! ### Section 2: Lower Bounds on `outerW` and Upper Bounds on `outerAmplitude` -/

private theorem norm_ge_of_sq_norm_ge {w : ℂ} {b : ℝ} (_hb : 0 ≤ b) (h : b ^ 2 ≤ ‖w ^ 2‖) :
    b ≤ ‖w‖ := by
  rw [norm_pow] at h; nlinarith [norm_nonneg w]

private theorem norm_sub_ofReal_ge_outerDelta {w : ℂ} {γ u : ℝ}
    (hw : 2 * outerDelta γ ≤ ‖w‖) (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerDelta γ ≤ ‖w - (u : ℂ)‖ := by
  have htri : ‖w‖ - ‖(u : ℂ)‖ ≤ ‖w - (u : ℂ)‖ := norm_sub_norm_le w (u : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at htri
  linarith [abs_le.mpr hu]

private theorem norm_outerArcParam_sub_ofReal_ge_abs {γ r θ c : ℝ}
    (hc : c ≤ Real.cosh γ) (hr : 0 ≤ r) :
    |Real.cosh γ - c - r| ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
  have hre_nonneg : 0 ≤ Real.cosh γ - c := by linarith
  have hr_norm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have h1 : Real.cosh γ - c - r ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
    have h := norm_sub_norm_le ((Real.cosh γ - c : ℝ) : ℂ)
      (-(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    rw [show ((Real.cosh γ - c : ℝ) : ℂ) - -(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      outerArcParam γ r θ - (c : ℂ) by simp [outerArcParam_def]; ring,
      Complex.norm_real, Real.norm_of_nonneg hre_nonneg,
      show -(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        -((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by ring, norm_neg, hr_norm] at h
    exact h
  have h2 : r - (Real.cosh γ - c) ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
    have h := norm_sub_norm_le ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      ((c - Real.cosh γ : ℝ) : ℂ)
    rw [show (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((c - Real.cosh γ : ℝ) : ℂ) =
      outerArcParam γ r θ - (c : ℂ) by simp [outerArcParam_def]; ring,
      hr_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem re_outerW_sq {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ∈ outerSlitDomain γ) :
    ((outerW γ z) ^ 2).re =
      Real.log ‖z - Real.cosh γ‖ - Real.log ‖z - 1‖ - Real.log ‖z + 1‖ + γ + Real.log 2 := by
  rw [outerW_sq hγ hz, outerPhase_def, outerPhase_exp hγ]
  simp only [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.ofReal_re]; ring

/-- Lower bound `2 * outerDelta γ ≤ ‖outerW γ z‖` on the outer keyhole arc `Γ_o^0`
(`\label{Le:|w||w-u|1}`). -/
theorem norm_outerW_ge_two_mul_outerDelta_outerArc {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    2 * outerDelta γ ≤ ‖outerW γ (outerArcParam γ (outerOuterRadius γ) θ)‖ := by
  set r := outerOuterRadius γ
  set z := outerArcParam γ r θ
  have hr_pos : 0 < r := outerOuterRadius_pos γ
  have hz : z ∈ outerSlitDomain γ := outerArcParam_mem_outerSlitDomain hr_pos hθ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hr_eq : r = 10 * (Real.cosh γ + 1) := outerOuterRadius_def γ
  have hzc : ‖z - Real.cosh γ‖ = r := norm_outerArcParam_sub_cosh hr_pos.le
  have hz1 : r - (Real.cosh γ - 1) ≤ ‖z - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := 1) (by linarith) hr_pos.le (θ := θ)
    rw [abs_of_neg (by linarith)] at h; simpa [z] using h
  have hz2 : r - (Real.cosh γ + 1) ≤ ‖z + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := -1) (by linarith) hr_pos.le (θ := θ)
    rw [show Real.cosh γ - -1 - r = Real.cosh γ + 1 - r by ring, abs_of_neg (by linarith),
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = z + 1 by push_cast; ring] at h
    linarith
  have hprod :
      (4 * (Real.cosh γ + 1) / Real.exp γ) * (2 * Real.exp γ * r) ≤ ‖z - 1‖ * ‖z + 1‖ := by
    have hmul := mul_le_mul hz1 hz2 (by linarith : 0 ≤ r - (Real.cosh γ + 1)) (by linarith)
    have hsimp : (4 * (Real.cosh γ + 1) / Real.exp γ) * (2 * Real.exp γ * r) =
        8 * r * (Real.cosh γ + 1) := by field_simp [(Real.exp_pos γ).ne']; ring
    rw [hsimp]; rw [hr_eq] at hmul ⊢; nlinarith
  have hn1 : 0 < ‖z - 1‖ := by linarith
  have hn2 : 0 < ‖z + 1‖ := by linarith
  have hlog : Real.log (4 * (Real.cosh γ + 1)) - γ ≤ -((outerW γ z) ^ 2).re := by
    rw [re_outerW_sq hγ hz, hzc]
    have h1 : Real.log ‖z - 1‖ + Real.log ‖z + 1‖ - Real.log r - γ - Real.log 2 =
        Real.log (‖z - 1‖ * ‖z + 1‖ / (2 * Real.exp γ * r)) := by
      rw [Real.log_div (mul_pos hn1 hn2).ne' (by positivity), Real.log_mul hn1.ne' hn2.ne',
        Real.log_mul (by positivity) hr_pos.ne', Real.log_mul two_ne_zero (Real.exp_pos γ).ne',
        Real.log_exp]; ring
    have h2 : Real.log (4 * (Real.cosh γ + 1) / Real.exp γ) =
        Real.log (4 * (Real.cosh γ + 1)) - γ := by
      rw [Real.log_div (by positivity) (Real.exp_pos γ).ne', Real.log_exp]
    have hle := Real.log_le_log (by positivity)
      ((le_div_iff₀ (by positivity : 0 < 2 * Real.exp γ * r)).mpr hprod)
    linarith
  refine norm_ge_of_sq_norm_ge (by linarith [outerDelta_pos hγ]) ?_
  calc (2 * outerDelta γ) ^ 2 = 4 * outerDelta γ ^ 2 := by ring
    _ ≤ Real.log (4 * (Real.cosh γ + 1)) - γ := four_mul_outerDelta_sq_le_log_outer hγ
    _ ≤ -((outerW γ z) ^ 2).re := hlog
    _ ≤ |((outerW γ z) ^ 2).re| := neg_le_abs _
    _ ≤ ‖(outerW γ z) ^ 2‖ := Complex.abs_re_le_norm _

/-- Lower bound `outerDelta γ ≤ ‖outerW γ z - u‖` on the outer keyhole arc `Γ_o^0`. -/
theorem norm_outerW_sub_ge_outerDelta_outerArc {γ θ u : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerDelta γ ≤ ‖outerW γ (outerArcParam γ (outerOuterRadius γ) θ) - (u : ℂ)‖ :=
  norm_sub_ofReal_ge_outerDelta (norm_outerW_ge_two_mul_outerDelta_outerArc hγ hθ) hu

/-- Lower bound `2 * outerDelta γ ≤ ‖outerW γ z‖` on the inner keyhole arc `Γ_x^0`
(`\label{Le:|w||w-u|1}`). -/
theorem norm_outerW_ge_two_mul_outerDelta_innerArc {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    2 * outerDelta γ ≤ ‖outerW γ (outerArcParam γ (outerInnerRadius γ) θ)‖ := by
  set r := outerInnerRadius γ
  set z := outerArcParam γ r θ
  have hr_pos : 0 < r := outerInnerRadius_pos hγ
  have hz : z ∈ outerSlitDomain γ := outerArcParam_mem_outerSlitDomain hr_pos hθ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hqr := outerInnerRadius_lt_quarter hγ
  have hzc : ‖z - Real.cosh γ‖ = r := norm_outerArcParam_sub_cosh hr_pos.le
  have hz1 : (Real.cosh γ - 1) / 2 ≤ ‖z - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := 1) (by linarith) hr_pos.le (θ := θ)
    rw [abs_of_pos (by linarith [hqr.1])] at h; simpa [z] using le_trans (by linarith [hqr.1]) h
  have hz2 : Real.cosh γ ≤ ‖z + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := -1) (by linarith) hr_pos.le (θ := θ)
    rw [show Real.cosh γ - -1 - r = Real.cosh γ + 1 - r by ring, abs_of_pos (by linarith [hqr.2]),
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = z + 1 by push_cast; ring] at h
    linarith [hqr.2]
  have hexp_lt : Real.exp γ < 2 * Real.cosh γ := by
    have h1 : Real.exp γ = Real.cosh γ + Real.sinh γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h2 : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    linarith [Real.exp_pos (-γ)]
  have hprod : Real.exp 1 * (2 * Real.exp γ * r) ≤ ‖z - 1‖ * ‖z + 1‖ := by
    have hmul := mul_le_mul hz1 hz2 (by positivity) (by linarith)
    have h2er : 2 * Real.exp γ * r ≤ Real.cosh γ * (Real.cosh γ - 1) / (Real.cosh γ + 2) ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (by linarith : 2 * Real.exp γ ≤ 2 * (2 * Real.cosh γ))
        hr_pos.le).trans_eq ?_
      change 2 * (2 * Real.cosh γ) * ((Real.cosh γ - 1) / (4 * (Real.cosh γ + 2) ^ 4)) = _
      field_simp; ring
    have he3 : Real.exp 1 ≤ (Real.cosh γ + 2) ^ 4 / 2 := by
      have hp2 : 9 < (Real.cosh γ + 2) ^ 2 := by nlinarith
      have hsq : (Real.cosh γ + 2) ^ 4 = ((Real.cosh γ + 2) ^ 2) ^ 2 := by ring
      have hp4 : 81 < (Real.cosh γ + 2) ^ 4 := by rw [hsq]; nlinarith
      linarith [Real.exp_one_lt_three]
    calc Real.exp 1 * (2 * Real.exp γ * r)
        ≤ ((Real.cosh γ + 2) ^ 4 / 2) *
            (Real.cosh γ * (Real.cosh γ - 1) / (Real.cosh γ + 2) ^ 4) :=
          mul_le_mul he3 h2er (by positivity) (by positivity)
      _ = (Real.cosh γ - 1) / 2 * Real.cosh γ := by field_simp
      _ ≤ ‖z - 1‖ * ‖z + 1‖ := hmul
  have hn1 : 0 < ‖z - 1‖ := by linarith
  have hn2 : 0 < ‖z + 1‖ := by linarith
  have hlog : 1 ≤ -((outerW γ z) ^ 2).re := by
    rw [re_outerW_sq hγ hz, hzc]
    have h1 : Real.log ‖z - 1‖ + Real.log ‖z + 1‖ - Real.log r - γ - Real.log 2 =
        Real.log (‖z - 1‖ * ‖z + 1‖ / (2 * Real.exp γ * r)) := by
      rw [Real.log_div (mul_pos hn1 hn2).ne' (by positivity), Real.log_mul hn1.ne' hn2.ne',
        Real.log_mul (by positivity) hr_pos.ne', Real.log_mul two_ne_zero (Real.exp_pos γ).ne',
        Real.log_exp]; ring
    have hle := Real.log_le_log (Real.exp_pos 1)
      ((le_div_iff₀ (by positivity : 0 < 2 * Real.exp γ * r)).mpr hprod)
    rw [Real.log_exp] at hle; linarith
  refine norm_ge_of_sq_norm_ge (by linarith [outerDelta_pos hγ]) ?_
  calc (2 * outerDelta γ) ^ 2 = 4 * outerDelta γ ^ 2 := by ring
    _ ≤ 1 := four_mul_outerDelta_sq_le_one hγ
    _ ≤ -((outerW γ z) ^ 2).re := hlog
    _ ≤ |((outerW γ z) ^ 2).re| := neg_le_abs _
    _ ≤ ‖(outerW γ z) ^ 2‖ := Complex.abs_re_le_norm _

/-- Lower bound `outerDelta γ ≤ ‖outerW γ z - u‖` on the inner keyhole arc `Γ_x^0`. -/
theorem norm_outerW_sub_ge_outerDelta_innerArc {γ θ u : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerDelta γ ≤ ‖outerW γ (outerArcParam γ (outerInnerRadius γ) θ) - (u : ℂ)‖ :=
  norm_sub_ofReal_ge_outerDelta (norm_outerW_ge_two_mul_outerDelta_innerArc hγ hθ) hu

/-- Lower bound `2 * outerDelta γ ≤ ‖outerWUpper γ t‖` along the upper slit
`t ∈ (-∞, cosh γ) \ {-1, 1}` (`\label{Le:|w||w-u|1}`). -/
theorem norm_outerWUpper_ge_two_mul_outerDelta {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    2 * outerDelta γ ≤ ‖outerWUpper γ t‖ := by
  refine norm_ge_of_sq_norm_ge (by linarith [outerDelta_pos hγ]) ?_
  by_cases hlt1 : t < -1
  · have him : ((outerWUpper γ t) ^ 2).im = -Real.pi := by
      rw [outerWUpper_sq_of_lt_neg_one hγ hlt1]
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add, zero_sub]
    calc (2 * outerDelta γ) ^ 2 = 4 * outerDelta γ ^ 2 := by ring
      _ ≤ 1 := four_mul_outerDelta_sq_le_one hγ
      _ ≤ Real.pi := by linarith [Real.two_le_pi]
      _ = |((outerWUpper γ t) ^ 2).im| := by rw [him, abs_neg, abs_of_pos Real.pi_pos]
      _ ≤ ‖(outerWUpper γ t) ^ 2‖ := Complex.abs_im_le_norm _
  · by_cases hlt2 : t < 1
    · have hgt1 : -1 < t := lt_of_le_of_ne (not_lt.mp hlt1) ht1.symm
      have hre : 2 * γ ≤ ((outerWUpper γ t) ^ 2).re := by
        rw [outerWUpper_sq_of_mem_Ioo hγ ⟨hgt1, hlt2⟩, Complex.ofReal_re]
        have hct : 0 < Real.cosh γ - t := by linarith
        have ha : 0 < 1 - t := by linarith
        have hb : 0 < t + 1 := by linarith
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
        have hlog : Real.log (Real.cosh γ - t) - Real.log (1 - t) - Real.log (t + 1) +
            γ + Real.log 2 = Real.log (2 * Real.exp γ * (Real.cosh γ - t) / (1 - t ^ 2)) := by
          rw [Real.log_div (by positivity) h1t2.ne', Real.log_mul (by positivity) hct.ne',
            Real.log_mul two_ne_zero (Real.exp_pos γ).ne', Real.log_exp,
            show 1 - t ^ 2 = (1 - t) * (t + 1) by ring, Real.log_mul ha.ne' hb.ne']; ring
        rw [hlog]
        have hge : Real.exp (2 * γ) ≤ 2 * Real.exp γ * (Real.cosh γ - t) / (1 - t ^ 2) :=
          (le_div_iff₀ h1t2).mpr two_mul_exp_mul_cosh_sub_ge
        linarith [Real.log_le_log (Real.exp_pos (2 * γ)) hge, Real.log_exp (2 * γ)]
      calc (2 * outerDelta γ) ^ 2 = 4 * outerDelta γ ^ 2 := by ring
        _ ≤ 2 * γ := four_mul_outerDelta_sq_le_two_mul hγ
        _ ≤ ((outerWUpper γ t) ^ 2).re := hre
        _ ≤ |((outerWUpper γ t) ^ 2).re| := le_abs_self _
        _ ≤ ‖(outerWUpper γ t) ^ 2‖ := Complex.abs_re_le_norm _
    · have hgt2 : 1 < t := lt_of_le_of_ne (not_lt.mp hlt2) ht2.symm
      have him : ((outerWUpper γ t) ^ 2).im = Real.pi := by
        rw [outerWUpper_sq_of_gt_one hγ hgt2 ht]
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]
      calc (2 * outerDelta γ) ^ 2 = 4 * outerDelta γ ^ 2 := by ring
        _ ≤ 1 := four_mul_outerDelta_sq_le_one hγ
        _ ≤ Real.pi := by linarith [Real.two_le_pi]
        _ = |((outerWUpper γ t) ^ 2).im| := by rw [him, abs_of_pos Real.pi_pos]
        _ ≤ ‖(outerWUpper γ t) ^ 2‖ := Complex.abs_im_le_norm _

/-- Lower bound `outerDelta γ ≤ ‖outerWUpper γ t - u‖` along the upper slit. -/
theorem norm_outerWUpper_sub_ge_outerDelta {γ t u : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerDelta γ ≤ ‖outerWUpper γ t - (u : ℂ)‖ :=
  norm_sub_ofReal_ge_outerDelta (norm_outerWUpper_ge_two_mul_outerDelta hγ ht ht1 ht2) hu

/-- Norm equality `‖outerWLower γ t‖ = ‖outerWUpper γ t‖` for `t ∈ (-∞, cosh γ) \ {-1, 1}`. -/
theorem norm_outerWLower {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ‖outerWLower γ t‖ = ‖outerWUpper γ t‖ := by
  rw [outerWLower_eq_neg_conj hγ ht ht1 ht2, norm_neg, Complex.norm_conj]

/-- Lower bound `2 * outerDelta γ ≤ ‖outerWLower γ t‖` along the lower slit. -/
theorem norm_outerWLower_ge_two_mul_outerDelta {γ t : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    2 * outerDelta γ ≤ ‖outerWLower γ t‖ := by
  rw [norm_outerWLower hγ ht ht1 ht2]
  exact norm_outerWUpper_ge_two_mul_outerDelta hγ ht ht1 ht2

/-- Lower bound `outerDelta γ ≤ ‖outerWLower γ t - u‖` along the lower slit. -/
theorem norm_outerWLower_sub_ge_outerDelta {γ t u : ℝ} (hγ : 0 < γ)
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1)
    (hu : u ∈ Set.Icc (-outerDelta γ) (outerDelta γ)) :
    outerDelta γ ≤ ‖outerWLower γ t - (u : ℂ)‖ :=
  norm_sub_ofReal_ge_outerDelta (norm_outerWLower_ge_two_mul_outerDelta hγ ht ht1 ht2) hu

/-- Lemma 2(1) (`\label{Eq:Gax0g}`): amplitude bound on the inner keyhole arc `Γ_x^0`. -/
theorem norm_outerAmplitude_innerArc_le {α β γ θ : ℝ} (hγ : 0 < γ)
    (hα : -1 < α) (hα0 : α ≤ 0) (hβα : β ≤ α) :
    ‖outerAmplitude α β γ (outerArcParam γ (outerInnerRadius γ) θ)‖ ≤
      2 * (Real.cosh γ - 1) ^ α /
        ‖outerArcParam γ (outerInnerRadius γ) θ - Real.cosh γ‖ := by
  set r := outerInnerRadius γ
  have hr_pos : 0 < r := outerInnerRadius_pos hγ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hqr := outerInnerRadius_lt_quarter hγ
  have hβ0 : β ≤ 0 := hβα.trans hα0
  rw [norm_outerAmplitude, norm_outerArcParam_sub_cosh hr_pos.le]
  have hz1 : (Real.cosh γ - 1) / 2 ≤ ‖outerArcParam γ r θ - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := 1) (by linarith) hr_pos.le (θ := θ)
    rw [abs_of_pos (by linarith [hqr.1])] at h; simpa using le_trans (by linarith [hqr.1]) h
  have hz2 : 1 ≤ ‖outerArcParam γ r θ + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := -1) (by linarith) hr_pos.le (θ := θ)
    rw [show Real.cosh γ - -1 - r = Real.cosh γ + 1 - r by ring, abs_of_pos (by linarith [hqr.2]),
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = outerArcParam γ r θ + 1 by push_cast; ring] at h
    linarith [hqr.2]
  have ha : ‖outerArcParam γ r θ - 1‖ ^ α ≤ 2 * (Real.cosh γ - 1) ^ α := by
    calc ‖outerArcParam γ r θ - 1‖ ^ α
        ≤ ((Real.cosh γ - 1) / 2) ^ α := Real.rpow_le_rpow_of_nonpos (by linarith) hz1 hα0
      _ = (Real.cosh γ - 1) ^ α / 2 ^ α := Real.div_rpow (by linarith) zero_le_two α
      _ ≤ (Real.cosh γ - 1) ^ α / 2 ^ (-1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow_of_exponent_le one_le_two hα.le)
      _ = 2 * (Real.cosh γ - 1) ^ α := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_one, div_inv_eq_mul, mul_comm]
  have hb : ‖outerArcParam γ r θ + 1‖ ^ β ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz2 hβ0
  refine div_le_div_of_nonneg_right ?_ hr_pos.le
  calc ‖outerArcParam γ r θ - 1‖ ^ α * ‖outerArcParam γ r θ + 1‖ ^ β
      ≤ 2 * (Real.cosh γ - 1) ^ α * 1 := mul_le_mul ha hb (by positivity) (by positivity)
    _ = 2 * (Real.cosh γ - 1) ^ α := mul_one _

/-- Lemma 2(2a) (`\label{Eq:Gaxo1g}`): upper-slit amplitude bound on `Γ_{(x,o)^+}^1`. -/
theorem norm_outerAmplitudeUpper_slit1_le {α β γ t : ℝ} (hγ : 0 < γ)
    (hα0 : α ≤ 0) (ht : t ∈ Set.Ico (Real.cosh γ - outerOuterRadius γ) (-1)) :
    ‖outerAmplitudeUpper α β γ t‖ ≤ |t + 1| ^ β / (Real.cosh γ + 1) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have htc : t < Real.cosh γ := by linarith [ht.2]
  rw [norm_outerAmplitudeUpper α β htc ht.2.ne (by linarith [ht.2])]
  have ha : |t - 1| ^ α ≤ 1 := by
    have h1 : 1 ≤ |t - 1| := by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1 hα0
  have hd : Real.cosh γ + 1 ≤ |t - Real.cosh γ| := by
    rw [abs_of_neg (by linarith)]; linarith [ht.2]
  calc |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ|
      ≤ 1 * |t + 1| ^ β / |t - Real.cosh γ| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (abs_nonneg _)
    _ = |t + 1| ^ β / |t - Real.cosh γ| := by rw [one_mul]
    _ ≤ |t + 1| ^ β / (Real.cosh γ + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hd

/-- Lemma 2(2b) (`\label{Eq:Gaxo2g}`): upper-slit amplitude bound on `Γ_{(x,o)^+}^2`. -/
theorem norm_outerAmplitudeUpper_slit2_le {α β γ t : ℝ} (hγ : 0 < γ)
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖outerAmplitudeUpper α β γ t‖ ≤ |t - 1| ^ α * |t + 1| ^ β / (Real.cosh γ - 1) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  rw [norm_outerAmplitudeUpper α β (by linarith [ht.2]) ht.1.ne' ht.2.ne]
  have hd : Real.cosh γ - 1 ≤ |t - Real.cosh γ| := by
    rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hd

/-- Lemma 2(2c) (`\label{Eq:Gaxo3g}`): upper-slit amplitude bound on `Γ_{(x,o)^+}^3`. -/
theorem norm_outerAmplitudeUpper_slit3_le {α β γ t : ℝ} (hγ : 0 < γ)
    (hβ0 : β ≤ 0) (ht : t ∈ Set.Ioc 1 (Real.cosh γ - outerInnerRadius γ)) :
    ‖outerAmplitudeUpper α β γ t‖ ≤
      4 * (Real.cosh γ + 2) ^ 4 / (Real.cosh γ - 1) * |t - 1| ^ α := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hr_pos : 0 < outerInnerRadius γ := outerInnerRadius_pos hγ
  have htc : t < Real.cosh γ := by linarith [ht.2]
  rw [norm_outerAmplitudeUpper α β htc (by linarith [ht.1]) ht.1.ne']
  have hb : |t + 1| ^ β ≤ 1 := by
    have h2 : 1 ≤ |t + 1| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h2 hβ0
  have hd : outerInnerRadius γ ≤ |t - Real.cosh γ| := by
    rw [abs_of_neg (by linarith)]; linarith [ht.2]
  calc |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ|
      ≤ |t - 1| ^ α * 1 / |t - Real.cosh γ| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (abs_nonneg _)
    _ = |t - 1| ^ α / |t - Real.cosh γ| := by rw [mul_one]
    _ ≤ |t - 1| ^ α / outerInnerRadius γ := div_le_div_of_nonneg_left (by positivity) hr_pos hd
    _ = 4 * (Real.cosh γ + 2) ^ 4 / (Real.cosh γ - 1) * |t - 1| ^ α := by
        rw [outerInnerRadius_def]; field_simp

/-- Lemma 2(3) (`\label{Eq:Gao0g}`): amplitude bound on the outer keyhole arc `Γ_o^0`. -/
theorem norm_outerAmplitude_outerArc_le {α β γ θ : ℝ} (hγ : 0 < γ)
    (hα0 : α ≤ 0) (hβα : β ≤ α) :
    ‖outerAmplitude α β γ (outerArcParam γ (outerOuterRadius γ) θ)‖ ≤
      1 / (10 * (Real.cosh γ + 1)) := by
  set r := outerOuterRadius γ
  have hr_pos : 0 < r := outerOuterRadius_pos γ
  have hr_eq : r = 10 * (Real.cosh γ + 1) := outerOuterRadius_def γ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hβ0 : β ≤ 0 := hβα.trans hα0
  rw [norm_outerAmplitude, norm_outerArcParam_sub_cosh hr_pos.le, ← hr_eq]
  have hz1 : 1 ≤ ‖outerArcParam γ r θ - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := 1) (by linarith) hr_pos.le (θ := θ)
    rw [abs_of_neg (by linarith)] at h; simpa using le_trans (by linarith) h
  have hz2 : 1 ≤ ‖outerArcParam γ r θ + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := -1) (by linarith) hr_pos.le (θ := θ)
    rw [show Real.cosh γ - -1 - r = Real.cosh γ + 1 - r by ring, abs_of_neg (by linarith),
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = outerArcParam γ r θ + 1 by push_cast; ring] at h
    linarith
  have ha : ‖outerArcParam γ r θ - 1‖ ^ α ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz1 hα0
  have hb : ‖outerArcParam γ r θ + 1‖ ^ β ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz2 hβ0
  have hab : ‖outerArcParam γ r θ - 1‖ ^ α * ‖outerArcParam γ r θ + 1‖ ^ β ≤ 1 := by
    nlinarith [Real.rpow_nonneg (norm_nonneg (outerArcParam γ r θ - 1)) α,
      Real.rpow_nonneg (norm_nonneg (outerArcParam γ r θ + 1)) β]
  exact div_le_div_of_nonneg_right hab hr_pos.le

/-- Lemma 2(4a) (`\label{Eq:Ga11g}`): amplitude bound on the steepest-descent circle `Γ_{11}`. -/
theorem norm_outerAmplitude_outerCircleZ_le {α β γ θ : ℝ} (hγ : 0 < γ)
    (hα0 : α ≤ 0) (hβα : β ≤ α) :
    ‖outerAmplitude α β γ (outerCircleZ γ θ)‖ ≤
      ((Real.exp γ - 1) / Real.exp γ) ^ α / Real.sinh γ := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hs : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr hγ
  have hβ0 : β ≤ 0 := hβα.trans hα0
  have hcirc : outerCircleZ γ θ = outerArcParam γ (Real.sinh γ) θ := by
    rw [outerCircleZ_def, outerArcParam_def]
  rw [hcirc, norm_outerAmplitude, norm_outerArcParam_sub_cosh hs.le]
  have hsub1 : Real.sinh γ - (Real.cosh γ - 1) = (Real.exp γ - 1) / Real.exp γ := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]; field_simp [(Real.exp_pos γ).ne']; ring
  have hadd1 : Real.cosh γ + 1 - Real.sinh γ = 1 + Real.exp (-γ) := by
    rw [Real.sinh_eq, Real.cosh_eq]; ring
  have hexp_gt : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  have hpos : 0 < (Real.exp γ - 1) / Real.exp γ := div_pos (by linarith) (Real.exp_pos γ)
  have hz1 : (Real.exp γ - 1) / Real.exp γ ≤ ‖outerArcParam γ (Real.sinh γ) θ - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := 1) (by linarith) hs.le (θ := θ)
    rw [abs_of_neg (by linarith)] at h; simpa [hsub1] using le_trans (by linarith) h
  have hz2 : 1 ≤ ‖outerArcParam γ (Real.sinh γ) θ + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (c := -1) (by linarith) hs.le (θ := θ)
    rw [show Real.cosh γ - -1 - Real.sinh γ = 1 + Real.exp (-γ) by linarith,
      abs_of_pos (by positivity),
      show outerArcParam γ (Real.sinh γ) θ - ((-1 : ℝ) : ℂ) =
        outerArcParam γ (Real.sinh γ) θ + 1 by push_cast; ring] at h
    linarith [Real.exp_pos (-γ)]
  have ha : ‖outerArcParam γ (Real.sinh γ) θ - 1‖ ^ α ≤ ((Real.exp γ - 1) / Real.exp γ) ^ α :=
    Real.rpow_le_rpow_of_nonpos hpos hz1 hα0
  have hb : ‖outerArcParam γ (Real.sinh γ) θ + 1‖ ^ β ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz2 hβ0
  refine div_le_div_of_nonneg_right ?_ hs.le
  calc ‖outerArcParam γ (Real.sinh γ) θ - 1‖ ^ α * ‖outerArcParam γ (Real.sinh γ) θ + 1‖ ^ β
      ≤ ((Real.exp γ - 1) / Real.exp γ) ^ α * 1 := mul_le_mul ha hb (by positivity) (by positivity)
    _ = ((Real.exp γ - 1) / Real.exp γ) ^ α := mul_one _

/-- Lemma 2(4b) (`\label{Eq:e-ga1g}`): upper-slit amplitude bound on `[exp (-γ), 1)`. -/
theorem norm_outerAmplitudeUpper_steepestSlit_le {α β γ t : ℝ} (hγ : 0 < γ)
    (hβ0 : β ≤ 0) (ht : t ∈ Set.Ico (Real.exp (-γ)) 1) :
    ‖outerAmplitudeUpper α β γ t‖ ≤ |t - 1| ^ α / (Real.cosh γ - 1) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le ht.1
  rw [norm_outerAmplitudeUpper α β (by linarith [ht.2]) (by linarith) ht.2.ne]
  have hb : |t + 1| ^ β ≤ 1 := by
    have h2 : 1 ≤ |t + 1| := by rw [abs_of_pos (by linarith)]; linarith
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h2 hβ0
  have hd : Real.cosh γ - 1 ≤ |t - Real.cosh γ| := by
    rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
  calc |t - 1| ^ α * |t + 1| ^ β / |t - Real.cosh γ|
      ≤ |t - 1| ^ α * 1 / |t - Real.cosh γ| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (abs_nonneg _)
    _ = |t - 1| ^ α / |t - Real.cosh γ| := by rw [mul_one]
    _ ≤ |t - 1| ^ α / (Real.cosh γ - 1) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hd

/-- Lemma 2(4b) (`\label{Eq:e-ga1g}`): lower-slit amplitude bound on `[exp (-γ), 1)`. -/
theorem norm_outerAmplitudeLower_steepestSlit_le {α β γ t : ℝ} (hγ : 0 < γ)
    (hβ0 : β ≤ 0) (ht : t ∈ Set.Ico (Real.exp (-γ)) 1) :
    ‖outerAmplitudeLower α β γ t‖ ≤ |t - 1| ^ α / (Real.cosh γ - 1) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le ht.1
  rw [norm_outerAmplitudeLower α β (by linarith [ht.2]) (by linarith) ht.2.ne,
    ← norm_outerAmplitudeUpper α β (by linarith [ht.2]) (by linarith) ht.2.ne]
  exact norm_outerAmplitudeUpper_steepestSlit_le hγ hβ0 ht

end Papers.arxiv_2508_04520

end

end
