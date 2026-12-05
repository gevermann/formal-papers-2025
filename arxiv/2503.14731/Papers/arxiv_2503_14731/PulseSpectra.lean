module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chiaro, Yaxing Zhang, "Active Leakage
   Cancellation in Single Qubit Gates", arXiv:2503.14731, https://arxiv.org/abs/2503.14731, DOI:
   https://doi.org/10.1103/4kz9-w97h. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_14731.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raised-Cosine Pulse Envelope and Drive Fourier Spectra (Section 2)

Formalizes the analytic properties of the full raised-cosine pulse envelope `F(t)`
(`eq:raised_cosine`, `main.tex:71-73`) and the exact Fourier spectra and spectral notches of the
primary DRAG drive `Ω_main` and active leakage cancellation (ALC) drive `Ω_alc`
(`eq:main_drive`, `eq:AL_drive`, `eq:spectrum_alc`, `main.tex:65, 77, 88-95`).

## Main definitions

* `raisedCosineDeriv`: exact global derivative of `raisedCosine t_gate` on `ℝ`.

## Main results

* `hasDerivAt_raisedCosine`, `contDiff_one_raisedCosine`, `integral_raisedCosine`: global `C¹`
  regularity, vanishing endpoints, symmetry, integrability, and normalization
  `∫_{-t_gate/2}^{t_gate/2} F(t) dt = t_gate` of the raised-cosine envelope (`main.tex:71-73`).
* `fourier_mainDrive`, `fourier_mainDrive_notch`: exact Fourier spectrum of the primary DRAG
  drive and its spectral notch at `f = -η` when `α = 1`, `Δ = -(η + δ_main)` (`main.tex:89, 94`).
* `fourier_alcDrive`, `fourier_alcDrive_zero_phase`, `fourier_alcDrive_notch`: exact Fourier
  spectrum (`eq:spectrum_alc`) of the ALC drive and its spectral notch at `f = δ_alc`
  (`main.tex:90, 94`).
* `fourier_mainDrive_raisedCosine`, `fourier_alcDrive_raisedCosine`: concrete instantiations on
  the raised-cosine envelope (`eq:raised_cosine`).
-/

public section

namespace Papers.arxiv_2503_14731

open Complex MeasureTheory Real
open scoped FourierTransform Real

/-! ### Raised-cosine pulse envelope regularity and normalization -/

/-- Exact derivative of the compactly supported raised-cosine envelope `raisedCosine t_gate`
(`main.tex:71-73`). -/
noncomputable def raisedCosineDeriv (t_gate t : ℝ) : ℝ :=
  if |t| ≤ t_gate / 2 then -(2 * π / t_gate) * Real.sin (2 * π * t / t_gate) else 0

/-- Simplified cosine form `1 + cos(2π t / t_gate)` of `raisedCosine t_gate` inside its support. -/
theorem raisedCosine_eq_one_add_cos {t_gate t : ℝ} (ht_pos : 0 < t_gate)
    (ht : |t| ≤ t_gate / 2) :
    raisedCosine t_gate t = 1 + Real.cos (2 * π * t / t_gate) := by
  rw [raisedCosine_of_abs_le ht]
  have harg : 2 * π * (t + t_gate / 2) / t_gate = 2 * π * t / t_gate + π := by
    field_simp [ht_pos.ne']
  rw [harg, Real.cos_add_pi]
  ring

/-- The raised-cosine envelope is symmetric (even) about the pulse center `t = 0`
(`main.tex:172`). -/
theorem raisedCosine_even {t_gate : ℝ} (ht_pos : 0 < t_gate) (t : ℝ) :
    raisedCosine t_gate (-t) = raisedCosine t_gate t := by
  by_cases ht : |t| ≤ t_gate / 2
  · have hnt : |-t| ≤ t_gate / 2 := by simpa [abs_neg] using ht
    rw [raisedCosine_eq_one_add_cos ht_pos hnt, raisedCosine_eq_one_add_cos ht_pos ht]
    rw [show 2 * π * (-t) / t_gate = -(2 * π * t / t_gate) by ring, Real.cos_neg]
  · have hgt : t_gate / 2 < |t| := lt_of_not_ge ht
    have hngt : t_gate / 2 < |-t| := by simpa [abs_neg] using hgt
    rw [raisedCosine_of_abs_gt hngt, raisedCosine_of_abs_gt hgt]

/-- The raised-cosine envelope vanishes at the start `t = -t_gate / 2` (`main.tex:73`). -/
theorem raisedCosine_neg_half {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    raisedCosine t_gate (-t_gate / 2) = 0 := by
  have ht : |-t_gate / 2| ≤ t_gate / 2 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [raisedCosine_eq_one_add_cos ht_pos ht]
  have harg : 2 * π * (-t_gate / 2) / t_gate = -π := by
    field_simp [ht_pos.ne']
  rw [harg, Real.cos_neg, Real.cos_pi]
  ring

/-- The raised-cosine envelope vanishes at the end `t = t_gate / 2` (`main.tex:73`). -/
theorem raisedCosine_pos_half {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    raisedCosine t_gate (t_gate / 2) = 0 := by
  have h := raisedCosine_even ht_pos (t_gate / 2)
  rw [show -(t_gate / 2) = -t_gate / 2 by ring] at h
  rw [← h, raisedCosine_neg_half ht_pos]

/-- The raised-cosine envelope is nonnegative everywhere. -/
theorem raisedCosine_nonneg {t_gate : ℝ} (ht_pos : 0 < t_gate) (t : ℝ) :
    0 ≤ raisedCosine t_gate t := by
  by_cases ht : |t| ≤ t_gate / 2
  · rw [raisedCosine_eq_one_add_cos ht_pos ht]
    linarith [Real.neg_one_le_cos (2 * π * t / t_gate)]
  · rw [raisedCosine_of_abs_gt (lt_of_not_ge ht)]

/-- The raised-cosine envelope is strictly positive on the open pulse interior
`(-t_gate / 2, t_gate / 2)`. -/
theorem raisedCosine_pos_of_abs_lt {t_gate t : ℝ} (ht_pos : 0 < t_gate) (ht : |t| < t_gate / 2) :
    0 < raisedCosine t_gate t := by
  rw [raisedCosine_eq_one_add_cos ht_pos ht.le]
  have hlt : -π < 2 * π * t / t_gate ∧ 2 * π * t / t_gate < π := by
    rw [abs_lt] at ht
    constructor
    · rw [lt_div_iff₀ ht_pos]
      nlinarith [Real.pi_pos]
    · rw [div_lt_iff₀ ht_pos]
      nlinarith [Real.pi_pos]
  have hcos : -1 < Real.cos (2 * π * t / t_gate) := by
    by_cases hnonneg : 0 ≤ 2 * π * t / t_gate
    · have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hnonneg, hlt.2.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt.2
      simpa [Real.cos_pi] using this
    · have hneg : 0 < -(2 * π * t / t_gate) := by linarith
      have hlt' : -(2 * π * t / t_gate) < π := by linarith
      have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hneg.le, hlt'.le⟩)
        (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt'
      simpa [Real.cos_neg, Real.cos_pi] using this
  linarith

/-- Global derivative of `raisedCosine t_gate` at every point `t ∈ ℝ`, including the pulse
endpoints `t = ±t_gate / 2` (`main.tex:73`). -/
theorem hasDerivAt_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) (t : ℝ) :
    HasDerivAt (raisedCosine t_gate) (raisedCosineDeriv t_gate t) t := by
  let g : ℝ → ℝ := fun s ↦ 1 + Real.cos (2 * π * s / t_gate)
  have hg : ∀ s : ℝ, HasDerivAt g (-(2 * π / t_gate) * Real.sin (2 * π * s / t_gate)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * x / t_gate) (2 * π / t_gate) s := by
      have h1 : (fun x : ℝ ↦ 2 * π * x / t_gate) = fun x ↦ (2 * π / t_gate) * x := by
        funext x; ring
      rw [h1]
      simpa using (hasDerivAt_id s).const_mul (2 * π / t_gate)
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * π * x / t_gate))
        (-Real.sin (2 * π * s / t_gate) * (2 * π / t_gate)) s :=
      hlin.cos
    have hadd : HasDerivAt g (0 + -Real.sin (2 * π * s / t_gate) * (2 * π / t_gate)) s :=
      (hasDerivAt_const s (1 : ℝ)).add hcos
    have hval : 0 + -Real.sin (2 * π * s / t_gate) * (2 * π / t_gate) =
        -(2 * π / t_gate) * Real.sin (2 * π * s / t_gate) := by ring
    rwa [hval] at hadd
  by_cases hlt : |t| < t_gate / 2
  · have hmem : Set.Ioo (-t_gate / 2) (t_gate / 2) ∈ nhds t :=
      Ioo_mem_nhds (by linarith [neg_abs_le t, abs_lt.mp hlt]) (abs_lt.mp hlt).2
    have heq : raisedCosine t_gate =ᶠ[nhds t] g := by
      filter_upwards [hmem] with s hs
      exact raisedCosine_eq_one_add_cos ht_pos (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    simp only [raisedCosineDeriv, hlt.le, ↓reduceIte]
    exact (hg t).congr_of_eventuallyEq heq
  · by_cases hgt : t_gate / 2 < |t|
    · have hmem : {s : ℝ | t_gate / 2 < |s|} ∈ nhds t :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have heq : raisedCosine t_gate =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with s hs
        exact raisedCosine_of_abs_gt hs
      simp only [raisedCosineDeriv, not_le.mpr hgt, ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · have habs : |t| = t_gate / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have harg_pos : 2 * π * (t_gate / 2) / t_gate = π := by field_simp [ht_pos.ne']
      have harg_neg : 2 * π * (-(t_gate / 2)) / t_gate = -π := by field_simp [ht_pos.ne']
      have hderiv_zero : raisedCosineDeriv t_gate t = 0 := by
        simp only [raisedCosineDeriv, habs.le, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
        · rw [harg_pos, Real.sin_pi, mul_zero]
        · rw [harg_neg, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
      rw [hderiv_zero]
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · -- Right endpoint `t = t_gate / 2`
        have hright : HasDerivWithinAt (raisedCosine t_gate) 0 (Set.Ici (t_gate / 2))
            (t_gate / 2) := by
          refine (hasDerivWithinAt_const (t_gate / 2) (Set.Ici (t_gate / 2)) (0 : ℝ)).congr
            (fun s hs ↦ ?_) (raisedCosine_pos_half ht_pos)
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hlt_s
          · exact raisedCosine_pos_half ht_pos
          · exact raisedCosine_of_abs_gt (lt_of_lt_of_le hlt_s (le_abs_self s))
        have hleft : HasDerivWithinAt (raisedCosine t_gate) 0 (Set.Iic (t_gate / 2))
            (t_gate / 2) := by
          have hg0 : HasDerivWithinAt g 0 (Set.Iic (t_gate / 2)) (t_gate / 2) := by
            have h1 := (hg (t_gate / 2)).hasDerivWithinAt (s := Set.Iic (t_gate / 2))
            simpa [harg_pos, Real.sin_pi] using h1
          have hmem : Set.Ioi (-t_gate / 2) ∈ nhds (t_gate / 2) :=
            Ioi_mem_nhds (by linarith)
          refine hg0.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs1 hs2
            exact raisedCosine_eq_one_add_cos ht_pos
              (abs_le.mpr ⟨by linarith [Set.mem_Ioi.mp hs1], Set.mem_Iic.mp hs2⟩)
          · exact raisedCosine_eq_one_add_cos ht_pos (by rw [abs_of_pos (by linarith)])
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · -- Left endpoint `t = -(t_gate / 2)`
        have hleft : HasDerivWithinAt (raisedCosine t_gate) 0 (Set.Iic (-(t_gate / 2)))
            (-(t_gate / 2)) := by
          refine (hasDerivWithinAt_const (-(t_gate / 2)) (Set.Iic (-(t_gate / 2))) (0 : ℝ)).congr
            (fun s hs ↦ ?_) (by simpa [neg_div] using raisedCosine_neg_half ht_pos)
          rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hlt_s
          · simpa [neg_div] using raisedCosine_neg_half ht_pos
          · exact raisedCosine_of_abs_gt (lt_of_lt_of_le (by linarith) (neg_le_abs s))
        have hright : HasDerivWithinAt (raisedCosine t_gate) 0 (Set.Ici (-(t_gate / 2)))
            (-(t_gate / 2)) := by
          have hg0 : HasDerivWithinAt g 0 (Set.Ici (-(t_gate / 2))) (-(t_gate / 2)) := by
            have h1 := (hg (-(t_gate / 2))).hasDerivWithinAt (s := Set.Ici (-(t_gate / 2)))
            rw [harg_neg, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero] at h1
            exact h1
          have hmem : Set.Iio (t_gate / 2) ∈ nhds (-(t_gate / 2)) :=
            Iio_mem_nhds (by linarith)
          refine hg0.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs1 hs2
            exact raisedCosine_eq_one_add_cos ht_pos
              (abs_le.mpr ⟨Set.mem_Ici.mp hs2, (Set.mem_Iio.mp hs1).le⟩)
          · exact raisedCosine_eq_one_add_cos ht_pos
              (by rw [abs_neg, abs_of_pos (by linarith)])
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion

/-- Exact formula for `deriv (raisedCosine t_gate)`. -/
theorem deriv_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) (t : ℝ) :
    deriv (raisedCosine t_gate) t = raisedCosineDeriv t_gate t :=
  (hasDerivAt_raisedCosine ht_pos t).deriv

/-- `raisedCosine t_gate` is everywhere differentiable on `ℝ`. -/
theorem differentiable_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    Differentiable ℝ (raisedCosine t_gate) :=
  fun t ↦ (hasDerivAt_raisedCosine ht_pos t).differentiableAt

/-- `raisedCosine t_gate` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    Continuous (raisedCosine t_gate) :=
  (differentiable_raisedCosine ht_pos).continuous

/-- The derivative `deriv (raisedCosine t_gate)` is continuous everywhere on `ℝ`
(`main.tex:73`). -/
@[fun_prop]
theorem continuous_deriv_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    Continuous (deriv (raisedCosine t_gate)) := by
  have heq : deriv (raisedCosine t_gate) = raisedCosineDeriv t_gate :=
    funext (deriv_raisedCosine ht_pos)
  rw [heq]
  refine continuous_if ?_ (by fun_prop) continuous_const.continuousOn
  intro t ht
  have habs : |t| = t_gate / 2 :=
    frontier_le_subset_eq continuous_abs continuous_const ht
  rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
  · have harg : 2 * π * (t_gate / 2) / t_gate = π := by field_simp [ht_pos.ne']
    rw [harg, Real.sin_pi, mul_zero]
  · have harg : 2 * π * (-(t_gate / 2)) / t_gate = -π := by field_simp [ht_pos.ne']
    rw [harg, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]

/-- `raisedCosine t_gate` is `C¹` on `ℝ` (`main.tex:73`). -/
theorem contDiff_one_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    ContDiff ℝ 1 (raisedCosine t_gate) :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_raisedCosine ht_pos,
    continuous_deriv_raisedCosine ht_pos⟩

/-- The derivative of `raisedCosine t_gate` is strictly negative on `(0, t_gate / 2)`. -/
theorem deriv_raisedCosine_neg_of_mem_Ioo {t_gate t : ℝ} (ht_pos : 0 < t_gate)
    (ht : t ∈ Set.Ioo 0 (t_gate / 2)) :
    deriv (raisedCosine t_gate) t < 0 := by
  have habs : |t| ≤ t_gate / 2 := by rw [abs_of_pos ht.1]; exact ht.2.le
  simp only [deriv_raisedCosine ht_pos, raisedCosineDeriv, habs, ↓reduceIte]
  have harg_pos : 0 < 2 * π * t / t_gate := by
    have := ht.1
    positivity
  have harg_lt : 2 * π * t / t_gate < π := by
    rw [div_lt_iff₀ ht_pos]
    nlinarith [ht.2, Real.pi_pos]
  have hsin : 0 < Real.sin (2 * π * t / t_gate) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hcoeff : 0 < 2 * π / t_gate := by positivity
  nlinarith

/-- The derivative of `raisedCosine t_gate` vanishes at the right endpoint `t = t_gate / 2`
(`main.tex:73`). -/
theorem deriv_raisedCosine_pos_half {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    deriv (raisedCosine t_gate) (t_gate / 2) = 0 := by
  have habs : |t_gate / 2| ≤ t_gate / 2 := by rw [abs_of_pos (by linarith)]
  have harg : 2 * π * (t_gate / 2) / t_gate = π := by field_simp [ht_pos.ne']
  rw [deriv_raisedCosine ht_pos]
  simp only [raisedCosineDeriv, habs, ↓reduceIte, harg, Real.sin_pi, mul_zero]

/-- The derivative of `raisedCosine t_gate` vanishes at the left endpoint `t = -t_gate / 2`
(`main.tex:73`). -/
theorem deriv_raisedCosine_neg_half {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    deriv (raisedCosine t_gate) (-t_gate / 2) = 0 := by
  have habs : |-t_gate / 2| ≤ t_gate / 2 := by rw [abs_of_nonpos (by linarith)]; linarith
  have harg : 2 * π * (-t_gate / 2) / t_gate = -π := by field_simp [ht_pos.ne']
  rw [deriv_raisedCosine ht_pos]
  simp only [raisedCosineDeriv, habs, ↓reduceIte, harg, Real.sin_neg, Real.sin_pi, neg_zero,
    mul_zero]

/-- `raisedCosine t_gate` has compact support contained in `[-t_gate / 2, t_gate / 2]`. -/
theorem hasCompactSupport_raisedCosine (t_gate : ℝ) :
    HasCompactSupport (fun t ↦ (raisedCosine t_gate t : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -t_gate / 2)
    (b := t_gate / 2)) ?_
  intro t ht
  simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at ht
  have habs : |t| ≤ t_gate / 2 := by
    by_contra h
    exact ht (raisedCosine_of_abs_gt (lt_of_not_ge h))
  exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩

/-- `deriv (raisedCosine t_gate)` has compact support contained in `[-t_gate / 2, t_gate / 2]`. -/
theorem hasCompactSupport_deriv_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    HasCompactSupport (fun t ↦ ((deriv (raisedCosine t_gate) t : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -t_gate / 2)
    (b := t_gate / 2)) ?_
  intro t ht
  simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero,
    deriv_raisedCosine ht_pos, raisedCosineDeriv] at ht
  have habs : |t| ≤ t_gate / 2 := by
    by_contra h
    simp [h] at ht
  exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩

/-- The complex-valued raised-cosine pulse is Lebesgue integrable on `ℝ`. -/
theorem integrable_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    Integrable (fun t ↦ (raisedCosine t_gate t : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_raisedCosine ht_pos)).integrable_of_hasCompactSupport
    (hasCompactSupport_raisedCosine t_gate)

/-- The complex-valued derivative of the raised-cosine pulse is Lebesgue integrable on `ℝ`. -/
theorem integrable_deriv_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    Integrable (fun t ↦ ((deriv (raisedCosine t_gate) t : ℝ) : ℂ)) :=
  (Complex.continuous_ofReal.comp
    (continuous_deriv_raisedCosine ht_pos)).integrable_of_hasCompactSupport
    (hasCompactSupport_deriv_raisedCosine ht_pos)

/-- Area normalization of the raised-cosine pulse: `∫_{-t_gate/2}^{t_gate/2} F(t) dt = t_gate`
(dimensionless mean value `1` on `[-t_gate / 2, t_gate / 2]`, `main.tex:71, 189, 193`). -/
theorem integral_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate) :
    ∫ t in (-t_gate / 2)..(t_gate / 2), raisedCosine t_gate t = t_gate := by
  have hcongr : ∫ t in (-t_gate / 2)..(t_gate / 2), raisedCosine t_gate t =
      ∫ t in (-t_gate / 2)..(t_gate / 2), (1 + Real.cos (2 * π * t / t_gate)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -t_gate / 2 ≤ t_gate / 2)] at ht
    exact raisedCosine_eq_one_add_cos ht_pos (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  rw [hcongr]
  let G : ℝ → ℝ := fun t ↦ t + (t_gate / (2 * π)) * Real.sin (2 * π * t / t_gate)
  have hG : ∀ t ∈ Set.uIcc (-t_gate / 2) (t_gate / 2),
      HasDerivAt G (1 + Real.cos (2 * π * t / t_gate)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * x / t_gate) (2 * π / t_gate) t := by
      have h1 : (fun x : ℝ ↦ 2 * π * x / t_gate) = fun x ↦ (2 * π / t_gate) * x := by
        funext x; ring
      rw [h1]
      simpa using (hasDerivAt_id t).const_mul (2 * π / t_gate)
    have hsin : HasDerivAt (fun y : ℝ ↦ (t_gate / (2 * π)) * Real.sin (2 * π * y / t_gate))
        ((t_gate / (2 * π)) * (Real.cos (2 * π * t / t_gate) * (2 * π / t_gate))) t :=
      ((Real.hasDerivAt_sin (2 * π * t / t_gate)).comp t hlin).const_mul (t_gate / (2 * π))
    have hsum : HasDerivAt G
        (1 + (t_gate / (2 * π)) * (Real.cos (2 * π * t / t_gate) * (2 * π / t_gate))) t :=
      (hasDerivAt_id t).add hsin
    have hval : 1 + (t_gate / (2 * π)) * (Real.cos (2 * π * t / t_gate) * (2 * π / t_gate)) =
        1 + Real.cos (2 * π * t / t_gate) := by
      field_simp [ht_pos.ne', Real.pi_pos.ne']
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 + Real.cos (2 * π * t / t_gate)) volume
      (-t_gate / 2) (t_gate / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + Real.cos (2 * π * t / t_gate)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  have h1 : 2 * π * (t_gate / 2) / t_gate = π := by field_simp [ht_pos.ne']
  have h2 : 2 * π * (-t_gate / 2) / t_gate = -π := by field_simp [ht_pos.ne']
  simp only [G, h1, h2, Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, add_zero]
  ring

/-! ### Fourier spectra and spectral notches (Section 2, Eqs. (5)-(6)) -/

private lemma fourier_mul_exp_shift (g : ℝ → ℂ) (δ f : ℝ) :
    𝓕 (fun t ↦ g t * Complex.exp ((2 * π * δ * t : ℝ) * I)) f = 𝓕 g (f - δ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (((-2 * π * (f * t) : ℝ) : ℂ) * I) *
      (g t * Complex.exp ((2 * π * δ * t : ℝ) * I)) =
      Complex.exp (((-2 * π * ((f - δ) * t) : ℝ) : ℂ) * I) * g t := by
    rw [← mul_assoc, mul_comm (Complex.exp _) (g t), mul_assoc, ← Complex.exp_add, mul_comm (g t)]
    congr 2
    push_cast
    ring
  exact hexp

private lemma deriv_ofReal_comp {F : ℝ → ℝ} (hF : Differentiable ℝ F) (t : ℝ) :
    deriv (fun s : ℝ ↦ (F s : ℂ)) t = ((deriv F t : ℝ) : ℂ) :=
  (hF t).hasDerivAt.ofReal_comp.deriv

/-- **Section 2, Eq. (5) (`main.tex:89`)**:
Exact Fourier spectrum of the primary DRAG drive `Ω_main(t)`:
`Ω_main[f] = A_main * (1 - (α / Δ) * (f - δ_main)) * F[f - δ_main]`. -/
theorem fourier_mainDrive {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_int : Integrable (fun t ↦ (F t : ℂ)))
    (hF'_int : Integrable (fun t ↦ ((deriv F t : ℝ) : ℂ)))
    (A_main α Δ δ_main f : ℝ) (hΔ : Δ ≠ 0) :
    𝓕 (mainDrive F A_main α Δ δ_main) f =
      (A_main : ℂ) * (1 - ((α / Δ * (f - δ_main) : ℝ) : ℂ)) *
        𝓕 (fun t ↦ (F t : ℂ)) (f - δ_main) := by
  let g : ℝ → ℂ := fun t ↦
    (A_main : ℂ) * ((F t : ℂ) + I * ((α / (2 * π * Δ) : ℝ) : ℂ) * ((deriv F t : ℝ) : ℂ))
  have hmain : mainDrive F A_main α Δ δ_main =
      fun t ↦ g t * Complex.exp ((2 * π * δ_main * t : ℝ) * I) := by
    funext t
    exact mainDrive_eq F A_main α Δ δ_main t
  rw [hmain, fourier_mul_exp_shift]
  have hFℂ_diff : Differentiable ℝ (fun t : ℝ ↦ (F t : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hF_diff
  have hderiv_eq : deriv (fun t : ℝ ↦ (F t : ℂ)) = fun t ↦ ((deriv F t : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp hF_diff)
  have hFℂ'_int : Integrable (deriv (fun t : ℝ ↦ (F t : ℂ))) := by
    rw [hderiv_eq]
    exact hF'_int
  have hfour_deriv := congrFun (Real.fourier_deriv hF_int hFℂ_diff hFℂ'_int) (f - δ_main)
  rw [hderiv_eq] at hfour_deriv
  have hg_split : 𝓕 g (f - δ_main) =
      (A_main : ℂ) * 𝓕 (fun t ↦ (F t : ℂ)) (f - δ_main) +
        ((A_main : ℂ) * (I * ((α / (2 * π * Δ) : ℝ) : ℂ))) *
          𝓕 (fun t ↦ ((deriv F t : ℝ) : ℂ)) (f - δ_main) := by
    have h1 : g = ((A_main : ℂ) • (fun t ↦ (F t : ℂ))) +
        (((A_main : ℂ) * (I * ((α / (2 * π * Δ) : ℝ) : ℂ))) •
          (fun t ↦ ((deriv F t : ℝ) : ℂ))) := by
      funext t
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) _ (f - δ_main) = _
    rw [VectorFourier.fourierIntegral_add Real.continuous_fourierChar continuous_inner
      (hF_int.smul _) (hF'_int.smul _),
      VectorFourier.fourierIntegral_const_smul, VectorFourier.fourierIntegral_const_smul]
    rfl
  rw [hg_split, hfour_deriv]
  simp only [smul_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hpi, hΔc]
  linear_combination
    (A_main : ℂ) * (α : ℂ) * ((f : ℂ) - δ_main) * 𝓕 (fun t ↦ (F t : ℂ)) (f - δ_main) * hI2

/-- **Section 2 (`main.tex:94`)**:
With `α = 1` and `Δ = -(η + δ_main)`, the primary DRAG drive spectrum has an exact spectral notch
at the leakage transition frequency `f = -η`. -/
theorem fourier_mainDrive_notch {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_int : Integrable (fun t ↦ (F t : ℂ)))
    (hF'_int : Integrable (fun t ↦ ((deriv F t : ℝ) : ℂ)))
    (A_main η δ_main : ℝ) (hΔ : η + δ_main ≠ 0) :
    𝓕 (mainDrive F A_main 1 (-(η + δ_main)) δ_main) (-η) = 0 := by
  rw [fourier_mainDrive hF_diff hF_int hF'_int A_main 1 (-(η + δ_main)) δ_main (-η)
    (neg_ne_zero.mpr hΔ)]
  have hzero : 1 / -(η + δ_main) * (-η - δ_main) = 1 := by
    field_simp [hΔ]
    ring
  rw [hzero]
  simp

/-- **Section 2, Eq. (6) (`eq:spectrum_alc`, `main.tex:90`)**:
Exact Fourier spectrum of the ALC drive `Ω_alc(t)` (with arbitrary phase `φ_alc`):
`Ω_alc[f] = exp(i φ_alc) * A_alc * (1 - f / δ_alc) * F[f - δ_alc]`. -/
theorem fourier_alcDrive {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_int : Integrable (fun t ↦ (F t : ℂ)))
    (hF'_int : Integrable (fun t ↦ ((deriv F t : ℝ) : ℂ)))
    (A_alc δ_alc φ_alc f : ℝ) (hδ : δ_alc ≠ 0) :
    𝓕 (alcDrive F A_alc δ_alc φ_alc) f =
      Complex.exp ((φ_alc : ℂ) * I) * (A_alc : ℂ) * (1 - ((1 / δ_alc * f : ℝ) : ℂ)) *
        𝓕 (fun t ↦ (F t : ℂ)) (f - δ_alc) := by
  let c : ℂ := Complex.exp ((φ_alc : ℂ) * I) * I * (A_alc : ℂ) * ((1 / (2 * π * δ_alc) : ℝ) : ℂ)
  have halc : alcDrive F A_alc δ_alc φ_alc =
      fun t ↦ (c * ((deriv F t : ℝ) : ℂ)) * Complex.exp ((2 * π * δ_alc * t : ℝ) * I) := by
    funext t
    rw [alcDrive_eq]
    have hexp : Complex.exp ((2 * π * δ_alc * t + φ_alc : ℝ) * I) =
        Complex.exp ((φ_alc : ℂ) * I) * Complex.exp ((2 * π * δ_alc * t : ℝ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    simp only [c]
    ring
  rw [halc, fourier_mul_exp_shift]
  have hFℂ_diff : Differentiable ℝ (fun t : ℝ ↦ (F t : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hF_diff
  have hderiv_eq : deriv (fun t : ℝ ↦ (F t : ℂ)) = fun t ↦ ((deriv F t : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp hF_diff)
  have hFℂ'_int : Integrable (deriv (fun t : ℝ ↦ (F t : ℂ))) := by
    rw [hderiv_eq]
    exact hF'_int
  have hfour_deriv := congrFun (Real.fourier_deriv hF_int hFℂ_diff hFℂ'_int) (f - δ_alc)
  rw [hderiv_eq] at hfour_deriv
  have hpull : 𝓕 (fun t ↦ c * ((deriv F t : ℝ) : ℂ)) (f - δ_alc) =
      c * 𝓕 (fun t ↦ ((deriv F t : ℝ) : ℂ)) (f - δ_alc) := by
    change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
      (c • fun t ↦ ((deriv F t : ℝ) : ℂ)) (f - δ_alc) = _
    rw [VectorFourier.fourierIntegral_const_smul]
    rfl
  rw [hpull, hfour_deriv]
  simp only [c, smul_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hδc : (δ_alc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hpi, hδc]
  linear_combination
    (A_alc : ℂ) * ((f : ℂ) - δ_alc) * 𝓕 (fun t ↦ (F t : ℂ)) (f - δ_alc) * hI2

/-- **Section 2, Eq. (6) (`eq:spectrum_alc`, `main.tex:90`)** with `φ_alc = 0`:
`Ω_alc[f] = A_alc * (1 - f / δ_alc) * F[f - δ_alc]`. -/
theorem fourier_alcDrive_zero_phase {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_int : Integrable (fun t ↦ (F t : ℂ)))
    (hF'_int : Integrable (fun t ↦ ((deriv F t : ℝ) : ℂ)))
    (A_alc δ_alc f : ℝ) (hδ : δ_alc ≠ 0) :
    𝓕 (alcDrive F A_alc δ_alc 0) f =
      (A_alc : ℂ) * (1 - ((1 / δ_alc * f : ℝ) : ℂ)) *
        𝓕 (fun t ↦ (F t : ℂ)) (f - δ_alc) := by
  simpa using fourier_alcDrive hF_diff hF_int hF'_int A_alc δ_alc 0 f hδ

/-- **Section 2 (`main.tex:94`)**:
The ALC drive spectrum has an exact spectral notch at `f = δ_alc`. -/
theorem fourier_alcDrive_notch {F : ℝ → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_int : Integrable (fun t ↦ (F t : ℂ)))
    (hF'_int : Integrable (fun t ↦ ((deriv F t : ℝ) : ℂ)))
    (A_alc δ_alc φ_alc : ℝ) (hδ : δ_alc ≠ 0) :
    𝓕 (alcDrive F A_alc δ_alc φ_alc) δ_alc = 0 := by
  rw [fourier_alcDrive hF_diff hF_int hF'_int A_alc δ_alc φ_alc δ_alc hδ]
  have h1 : 1 / δ_alc * δ_alc = 1 := by field_simp [hδ]
  rw [h1]
  simp

/-- Concrete instantiation of the primary DRAG drive Fourier spectrum on the raised-cosine
envelope (`eq:raised_cosine`, `main.tex:71, 89`). -/
theorem fourier_mainDrive_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (A_main α Δ δ_main f : ℝ) (hΔ : Δ ≠ 0) :
    𝓕 (mainDrive (raisedCosine t_gate) A_main α Δ δ_main) f =
      (A_main : ℂ) * (1 - ((α / Δ * (f - δ_main) : ℝ) : ℂ)) *
        𝓕 (fun t ↦ (raisedCosine t_gate t : ℂ)) (f - δ_main) :=
  fourier_mainDrive (differentiable_raisedCosine ht_pos) (integrable_raisedCosine ht_pos)
    (integrable_deriv_raisedCosine ht_pos) A_main α Δ δ_main f hΔ

/-- Concrete instantiation of the ALC drive Fourier spectrum on the raised-cosine envelope
(`eq:raised_cosine`, `eq:spectrum_alc`, `main.tex:71, 90`). -/
theorem fourier_alcDrive_raisedCosine {t_gate : ℝ} (ht_pos : 0 < t_gate)
    (A_alc δ_alc φ_alc f : ℝ) (hδ : δ_alc ≠ 0) :
    𝓕 (alcDrive (raisedCosine t_gate) A_alc δ_alc φ_alc) f =
      Complex.exp ((φ_alc : ℂ) * I) * (A_alc : ℂ) * (1 - ((1 / δ_alc * f : ℝ) : ℂ)) *
        𝓕 (fun t ↦ (raisedCosine t_gate t : ℂ)) (f - δ_alc) :=
  fourier_alcDrive (differentiable_raisedCosine ht_pos) (integrable_raisedCosine ht_pos)
    (integrable_deriv_raisedCosine ht_pos) A_alc δ_alc φ_alc f hδ

end Papers.arxiv_2503_14731
