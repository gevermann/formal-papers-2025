module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Pant, Hem Lal Dhungana, Sudip
   Rokaya, "An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of
   Type I and II", arXiv:2508.07939, https://arxiv.org/abs/2508.07939, DOI:
   https://doi.org/10.3126/jnms.v7i2.73105. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_07939/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import PaperLib.Analysis.SpecialFunctions.ComplexErfi

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Error Function Identities and Shifted Gaussian Integrals

This module formalizes the error-function integral definitions, functional relations, reflection
symmetries, boundary values and limits at infinity, and King's reflection property from Section 3
("Gaussian Like Integral of Type-I") of Prakash Pant, Hem Lal Dhungana, and Sudip Rokaya,
*An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of Type I and II*
(`arXiv:2508.07939v1`), under standard Lean axioms, together with shifted and scaled Gaussian
segment and half-line integral lemmas for downstream sections.

## Main declarations

* `integral_segment_exp_neg_sq_eq_erf`, `real_integral_exp_neg_sq_eq_erf`,
  `integral_Ioi_exp_neg_sq_eq_erfc`, `real_integral_Ioi_exp_neg_sq_eq_erfc`,
  `integral_segment_exp_sq_eq_erfi`, `real_integral_exp_sq_eq_erfi`: complex segment, real
  interval, and improper half-line integral representations of `erf`, `erfc`, and `erfi`.
* `erf_I_mul_eq_I_mul_erfi`, `erf_add_erfc_eq_one`: imaginary-axis rotation
  $\mathrm{erf}(ix) = i\,\mathrm{erfi}(x)$ and complement identity
  $\mathrm{erf}(x) + \mathrm{erfc}(x) = 1$.
* `erf_neg_eq`, `erfi_neg_eq`, `erfc_neg_eq`: oddness of `erf` and `erfi` and reflection
  $\mathrm{erfc}(-x) = 2 - \mathrm{erfc}(x)$.
* `tendsto_erf_atTop`, `tendsto_complex_erf_add_atTop`, `erf_zero_eq`, `real_erf_zero_eq`,
  `tendsto_erf_atBot`, `tendsto_complex_erf_add_atBot`, `erfc_zero_eq`, `real_erfc_zero_eq`,
  `tendsto_erfc_atTop`, `tendsto_complex_erfc_add_atTop`, `tendsto_erfc_atBot`,
  `tendsto_complex_erfc_add_atBot`, `erfi_zero_eq`, `real_erfi_zero_eq`: origin values and limits
  at $\pm\infty$ on $\mathbb{R}$ and along horizontal rays $z + t$ in $\mathbb{C}$.
* `king_property_integral`: King's reflection identity
  $\int_a^b f(x)\,dx = \int_a^b f(a + b - x)\,dx$.
* `integral_Ioi_exp_neg_sq_add_const`, `integral_Ioi_exp_neg_mul_sq_add`,
  `integral_interval_exp_neg_sq_add_const`, `integral_interval_exp_sq_add_const`: shifted and
  scaled Gaussian half-line and interval integrals in terms of `Complex.erfc`, `Complex.erf`,
  and `Complex.erfi`.

## Source correspondence

* `main.tex` (Section 3, "Gaussian Like Integral of Type-I"):
  - Definition 2:
    `integral_segment_exp_neg_sq_eq_erf`, `real_integral_exp_neg_sq_eq_erf`,
    `integral_Ioi_exp_neg_sq_eq_erfc`, `real_integral_Ioi_exp_neg_sq_eq_erfc`,
    `integral_segment_exp_sq_eq_erfi`, `real_integral_exp_sq_eq_erfi`.
  - Lemma 3.0.1:
    `erf_I_mul_eq_I_mul_erfi`, `erf_add_erfc_eq_one`.
  - Lemma 3.0.2:
    `erf_neg_eq`, `erfi_neg_eq`, `erfc_neg_eq`.
  - Lemma 3.0.3:
    `tendsto_erf_atTop`, `tendsto_complex_erf_add_atTop`, `erf_zero_eq`, `real_erf_zero_eq`,
    `tendsto_erf_atBot`, `tendsto_complex_erf_add_atBot`, `erfc_zero_eq`, `real_erfc_zero_eq`,
    `tendsto_erfc_atTop`, `tendsto_complex_erfc_add_atTop`, `tendsto_erfc_atBot`,
    `tendsto_complex_erfc_add_atBot`, `erfi_zero_eq`, `real_erfi_zero_eq`.
  - Lemma 3.4.1: `king_property_integral`.
  - Shifted Gaussian integral helpers for downstream sections:
    `integral_Ioi_exp_neg_sq_add_const`, `integral_Ioi_exp_neg_mul_sq_add`,
    `integral_interval_exp_neg_sq_add_const`, `integral_interval_exp_sq_add_const`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2508_07939

private lemma sqrt_pi_ne_zero_real : Real.sqrt Real.pi ≠ 0 :=
  (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma sqrt_pi_ne_zero_complex : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr sqrt_pi_ne_zero_real

/-! ### Integral definitions of `erf`, `erfc`, and `erfi` -/

/-- Complex segment integral representation of `Complex.erf`:
`∫ t in 0..1, x * exp (-(t * x) ^ 2) = (√π / 2) * erf x`. -/
theorem integral_segment_exp_neg_sq_eq_erf (x : ℂ) :
    ∫ t in (0 : ℝ)..1, x * Complex.exp (-((t : ℂ) * x) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.erf x := by
  have hpi := sqrt_pi_ne_zero_complex
  rw [Complex.erf_eq_integral_segment x]
  field_simp [hpi]

/-- Real interval integral representation of `TauCeti.Real.erf`:
`∫ t in 0..x, exp (-t ^ 2) = (√π / 2) * erf x`. -/
theorem real_integral_exp_neg_sq_eq_erf (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) = (Real.sqrt Real.pi / 2) * TauCeti.Real.erf x := by
  have hpi := sqrt_pi_ne_zero_real
  rw [TauCeti.Real.erf_def x]
  field_simp [hpi]

/-- Complex improper half-line integral representation of `Complex.erfc`:
`∫ t in Set.Ioi 0, exp (-(x + t) ^ 2) = (√π / 2) * erfc x`. -/
theorem integral_Ioi_exp_neg_sq_eq_erfc (x : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(x + (t : ℂ)) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc x := by
  have hpi := sqrt_pi_ne_zero_complex
  rw [Complex.erfc_eq_integral_Ioi x]
  field_simp [hpi]

/-- Real improper half-line integral representation of `TauCeti.Real.erfc`:
`∫ t in Set.Ioi x, exp (-t ^ 2) = (√π / 2) * erfc x`. -/
theorem real_integral_Ioi_exp_neg_sq_eq_erfc (x : ℝ) :
    ∫ t in Set.Ioi x, Real.exp (-t ^ 2) = (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc x :=
  TauCeti.Real.integral_Ioi_exp_neg_sq x

/-- Complex segment integral representation of `Complex.erfi`:
`∫ t in 0..1, x * exp ((t * x) ^ 2) = (√π / 2) * erfi x`. -/
theorem integral_segment_exp_sq_eq_erfi (x : ℂ) :
    ∫ t in (0 : ℝ)..1, x * Complex.exp (((t : ℂ) * x) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfi x := by
  have hpi := sqrt_pi_ne_zero_complex
  rw [Complex.erfi_eq_integral_segment x]
  field_simp [hpi]

/-- Real interval integral representation of `Real.erfi`:
`∫ t in 0..x, exp (t ^ 2) = (√π / 2) * erfi x`. -/
theorem real_integral_exp_sq_eq_erfi (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) = (Real.sqrt Real.pi / 2) * Real.erfi x := by
  have hpi := sqrt_pi_ne_zero_real
  rw [Real.erfi_def x]
  field_simp [hpi]

/-! ### Imaginary-axis rotation, complement identity, and reflection symmetries -/

/-- Imaginary-axis relation between `Complex.erf` and `Complex.erfi`:
`erf (I * x) = I * erfi x`. -/
theorem erf_I_mul_eq_I_mul_erfi (x : ℂ) :
    Complex.erf (Complex.I * x) = Complex.I * Complex.erfi x :=
  Complex.erf_I_mul x

/-- Complement relation between `Complex.erf` and `Complex.erfc`:
`erf x + erfc x = 1`. -/
theorem erf_add_erfc_eq_one (x : ℂ) : Complex.erf x + Complex.erfc x = 1 := by
  rw [Complex.erfc_def]
  ring

/-- Oddness of `Complex.erf`: `erf (-x) = -erf x`. -/
theorem erf_neg_eq (x : ℂ) : Complex.erf (-x) = -Complex.erf x :=
  Complex.erf_neg x

/-- Oddness of `Complex.erfi`: `erfi (-x) = -erfi x`. -/
theorem erfi_neg_eq (x : ℂ) : Complex.erfi (-x) = -Complex.erfi x :=
  Complex.erfi_neg x

/-- Reflection identity for `Complex.erfc`: `erfc (-x) = 2 - erfc x`. -/
theorem erfc_neg_eq (x : ℂ) : Complex.erfc (-x) = 2 - Complex.erfc x :=
  Complex.erfc_neg x

/-! ### Origin values and limits at infinity -/

/-- Limit of `TauCeti.Real.erf` at `+∞`: `erf x → 1` as `x → +∞`. -/
theorem tendsto_erf_atTop : Tendsto TauCeti.Real.erf atTop (𝓝 1) :=
  TauCeti.Real.tendsto_erf_atTop

/-- Horizontal-ray limit of `Complex.erf` at `+∞`: `erf (z + t) → 1` as `t → +∞`. -/
theorem tendsto_complex_erf_add_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.erf (z + (t : ℂ))) atTop (𝓝 1) :=
  Complex.tendsto_erf_add_ofReal_atTop z

/-- Value of `Complex.erf` at `0`: `erf 0 = 0`. -/
theorem erf_zero_eq : Complex.erf 0 = 0 :=
  Complex.erf_zero

/-- Value of `TauCeti.Real.erf` at `0`: `erf 0 = 0`. -/
theorem real_erf_zero_eq : TauCeti.Real.erf 0 = 0 :=
  TauCeti.Real.erf_zero

/-- Limit of `TauCeti.Real.erf` at `-∞`: `erf x → -1` as `x → -∞`. -/
theorem tendsto_erf_atBot : Tendsto TauCeti.Real.erf atBot (𝓝 (-1)) :=
  TauCeti.Real.tendsto_erf_atBot

/-- Horizontal-ray limit of `Complex.erf` at `-∞`: `erf (z + t) → -1` as `t → -∞`. -/
theorem tendsto_complex_erf_add_atBot (z : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.erf (z + (t : ℂ))) atBot (𝓝 (-1)) := by
  have h := (Complex.tendsto_erf_add_ofReal_atTop (-z)).comp tendsto_neg_atBot_atTop
  have hneg := h.neg
  refine hneg.congr fun t ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_neg, ← Complex.erf_neg]
  ring_nf

/-- Value of `Complex.erfc` at `0`: `erfc 0 = 1`. -/
theorem erfc_zero_eq : Complex.erfc 0 = 1 :=
  Complex.erfc_zero

/-- Value of `TauCeti.Real.erfc` at `0`: `erfc 0 = 1`. -/
theorem real_erfc_zero_eq : TauCeti.Real.erfc 0 = 1 :=
  TauCeti.Real.erfc_zero

/-- Limit of `TauCeti.Real.erfc` at `+∞`: `erfc x → 0` as `x → +∞`. -/
theorem tendsto_erfc_atTop : Tendsto TauCeti.Real.erfc atTop (𝓝 0) :=
  TauCeti.Real.tendsto_erfc_atTop

/-- Horizontal-ray limit of `Complex.erfc` at `+∞`: `erfc (z + t) → 0` as `t → +∞`. -/
theorem tendsto_complex_erfc_add_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.erfc (z + (t : ℂ))) atTop (𝓝 0) :=
  Complex.tendsto_erfc_add_ofReal_atTop z

/-- Limit of `TauCeti.Real.erfc` at `-∞`: `erfc x → 2` as `x → -∞`. -/
theorem tendsto_erfc_atBot : Tendsto TauCeti.Real.erfc atBot (𝓝 2) :=
  TauCeti.Real.tendsto_erfc_atBot

/-- Horizontal-ray limit of `Complex.erfc` at `-∞`: `erfc (z + t) → 2` as `t → -∞`. -/
theorem tendsto_complex_erfc_add_atBot (z : ℂ) :
    Tendsto (fun t : ℝ ↦ Complex.erfc (z + (t : ℂ))) atBot (𝓝 2) := by
  have h : Tendsto (fun t : ℝ ↦ (1 : ℂ) - Complex.erf (z + (t : ℂ))) atBot (𝓝 ((1 : ℂ) - (-1))) :=
    tendsto_const_nhds.sub (tendsto_complex_erf_add_atBot z)
  rw [sub_neg_eq_add, one_add_one_eq_two] at h
  exact h.congr fun t ↦ (Complex.erfc_def _).symm

/-- Value of `Complex.erfi` at `0`: `erfi 0 = 0`. -/
theorem erfi_zero_eq : Complex.erfi 0 = 0 :=
  Complex.erfi_zero

/-- Value of `Real.erfi` at `0`: `erfi 0 = 0`. -/
theorem real_erfi_zero_eq : Real.erfi 0 = 0 :=
  Real.erfi_zero

/-! ### King's property and shifted Gaussian integrals -/

/-- **King's reflection property** for interval integrals:
`∫ x in a..b, f x = ∫ x in a..b, f (a + b - x)`. -/
theorem king_property_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    ∫ x in a..b, f x = ∫ x in a..b, f (a + b - x) := by
  rw [intervalIntegral.integral_comp_sub_left f (a + b), add_sub_cancel_right, add_sub_cancel_left]

/-- Shifted Gaussian improper half-line integral in terms of `Complex.erfc`:
`∫ t in Set.Ioi 0, exp (-(t + z) ^ 2) = (√π / 2) * erfc z`. -/
theorem integral_Ioi_exp_neg_sq_add_const (z : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((t : ℂ) + z) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc z := by
  simpa [add_comm] using integral_Ioi_exp_neg_sq_eq_erfc z

/-- Scaled and shifted Gaussian improper half-line integral for `0 < a` and `z : ℂ`:
`∫ t in Set.Ioi 0, exp (-a * (t + z) ^ 2) = (√π / (2 * √a)) * erfc (√a * z)`. -/
theorem integral_Ioi_exp_neg_mul_sq_add {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(a : ℂ) * ((t : ℂ) + z) ^ 2) =
      (Real.sqrt Real.pi / (2 * Real.sqrt a) : ℂ) * Complex.erfc ((Real.sqrt a : ℂ) * z) := by
  set s : ℝ := Real.sqrt a
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let e := Homeomorph.mulLeft₀ s hs_ne
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) + (s : ℂ) * z) ^ 2)
  have hpre : e ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp [e, mul_pos_iff_of_pos_left hs_pos]
  have hmap : Measure.map e volume = ENNReal.ofReal s⁻¹ • volume := by
    change Measure.map (fun x : ℝ ↦ s * x) volume = ENNReal.ofReal s⁻¹ • volume
    rw [Real.map_volume_mul_left hs_ne, abs_of_pos (inv_pos.mpr hs_pos)]
  have hint_map : ∫ u in Set.Ioi (0 : ℝ), g u ∂(Measure.map e volume) =
      ∫ t in Set.Ioi (0 : ℝ), g (e t) := by
    rw [e.measurableEmbedding.setIntegral_map, hpre]
  rw [hmap, Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hs_pos).le, Complex.real_smul] at hint_map
  have hpt : ∀ t : ℝ, g (e t) = Complex.exp (-(a : ℂ) * ((t : ℂ) + z) ^ 2) := by
    intro t
    change Complex.exp (-(((s * t : ℝ) : ℂ) + (s : ℂ) * z) ^ 2) =
      Complex.exp (-(a : ℂ) * ((t : ℂ) + z) ^ 2)
    congr 1
    have hsa : (s : ℂ) ^ 2 = (a : ℂ) := by
      exact_mod_cast Real.sq_sqrt ha.le
    calc
      -((((s * t : ℝ) : ℂ) + (s : ℂ) * z) ^ 2)
          = -(((s : ℂ) * ((t : ℂ) + z)) ^ 2) := by push_cast; ring
      _ = -(s : ℂ) ^ 2 * ((t : ℂ) + z) ^ 2 := by ring
      _ = -(a : ℂ) * ((t : ℂ) + z) ^ 2 := by rw [hsa]
  simp_rw [hpt] at hint_map
  rw [← hint_map, integral_Ioi_exp_neg_sq_add_const ((s : ℂ) * z)]
  have hsc_ne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  push_cast
  field_simp [hsc_ne]

/-- Shifted Gaussian interval integral in terms of `Complex.erf`:
`∫ t in a..b, exp (-(t + z) ^ 2) = (√π / 2) * (erf (b + z) - erf (a + z))`. -/
theorem integral_interval_exp_neg_sq_add_const (a b : ℝ) (z : ℂ) :
    ∫ t in a..b, Complex.exp (-((t : ℂ) + z) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) * (Complex.erf ((b : ℂ) + z) - Complex.erf ((a : ℂ) + z)) := by
  have hpi := sqrt_pi_ne_zero_complex
  let F : ℝ → ℂ := fun t ↦ (Real.sqrt Real.pi / 2 : ℂ) * Complex.erf ((t : ℂ) + z)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (-((t : ℂ) + z) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + z) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const z
    have herf : HasDerivAt (fun u : ℝ ↦ Complex.erf ((u : ℂ) + z))
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-((t : ℂ) + z) ^ 2)) t := by
      simpa [Function.comp_def, smul_eq_mul] using
        (Complex.hasDerivAt_erf ((t : ℂ) + z)).scomp t hlin
    refine (herf.const_mul (Real.sqrt Real.pi / 2 : ℂ)).congr_deriv ?_
    field_simp [hpi]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) + z) ^ 2)) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) + z) ^ 2)).intervalIntegrable
      a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

/-- Shifted imaginary-Gaussian interval integral in terms of `Complex.erfi`:
`∫ t in a..b, exp ((t + z) ^ 2) = (√π / 2) * (erfi (b + z) - erfi (a + z))`. -/
theorem integral_interval_exp_sq_add_const (a b : ℝ) (z : ℂ) :
    ∫ t in a..b, Complex.exp (((t : ℂ) + z) ^ 2) =
      (Real.sqrt Real.pi / 2 : ℂ) *
        (Complex.erfi ((b : ℂ) + z) - Complex.erfi ((a : ℂ) + z)) := by
  have hpi := sqrt_pi_ne_zero_complex
  let F : ℝ → ℂ := fun t ↦ (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfi ((t : ℂ) + z)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (((t : ℂ) + z) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + z) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const z
    have herfi : HasDerivAt (fun u : ℝ ↦ Complex.erfi ((u : ℂ) + z))
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (((t : ℂ) + z) ^ 2)) t := by
      simpa [Function.comp_def, smul_eq_mul] using
        (Complex.hasDerivAt_erfi ((t : ℂ) + z)).scomp t hlin
    refine (herfi.const_mul (Real.sqrt Real.pi / 2 : ℂ)).congr_deriv ?_
    field_simp [hpi]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (((t : ℂ) + z) ^ 2)) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (((t : ℂ) + z) ^ 2)).intervalIntegrable
      a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

end Papers.arxiv_2508_07939

end
