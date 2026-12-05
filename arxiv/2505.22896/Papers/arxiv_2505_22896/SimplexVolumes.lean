module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_22896.RamanujanIntegral
public import TauCeti.Geometry.Convex.FullSimplex
public import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Simplex Laplace Transforms and Simplex Volumes

Formalizes Sections 6.1–6.3 of R. D. George and C. Vignat, "Exploring Integration by
Differentiation" (`arXiv:2505.22896`, `paper2.tex:561-689`):

1. **Simplex indicator Laplace transform** `I_{S_n}(a) = ∫_{S_n} e^{-a·x} dx` on the canonical
   simplex carrier `TauCeti.fullSimplex n`, and the 1D evaluation `I_{S_1}(a) = (1 - e^{-a})/a`.
2. **Fourier–Heaviside representation `\eqref{H}`** (`paper2.tex:635-664`), Cauchy characteristic
   evaluation of the 1D Heaviside-Fourier integral `∫_ℝ (a sin y - y cos y)/(y(a^2 + y^2)) dy`,
   and connection to `pseudoDiffOp` / `e^{iy ∂_a} (a⁻¹)`.
3. **Arbitrary dimension `\eqref{ISn(a)}` and reciprocal-factor repair (`paper2.tex:592, 679,
681`)**:
   - Partial fraction decomposition of `(∏ i, (z + a_i))⁻¹` and derivative `φ'(-a_k)`.
   - Erratum counterexample (`paper2.tex:679, 681`): `Im(e^{iy} / φ(iy)) ≠ Im(e^{iy} φ(iy))`
     at `n = 1, a = ![1], y = 1`, together with the repaired reciprocal identity.
   - Exact evaluation `I_{S_n}(a) = ∑ k, (e^{-a_k} - 1) / (-a_k φ'(-a_k))` via Fubini slicing
     and via the Fourier–Heaviside partial-fraction expansion.
4. **Simplex volume (`paper2.tex:587`)**: `volume.real (TauCeti.fullSimplex n) = 1 / n!`,
   `TauCeti.simplexVolume n 1 = 1 / n!`, and the `a → 0` limit of `I_{S_n}(a)`.

(Section 6.4, Prudnikov Entry 3.2.2.3, is formalized in `SimplexReduction.lean`.)

## Main declarations

* `Papers.«arxiv-2505.22896».simplexLaplace`,
  `Papers.«arxiv-2505.22896».simplexLaplace_eq_indicator`,
  `Papers.«arxiv-2505.22896».simplexLaplace_zero`,
  `Papers.«arxiv-2505.22896».simplexLaplace_one`
* `Papers.«arxiv-2505.22896».balancedHeaviside_eq_Fourier`,
  `Papers.«arxiv-2505.22896».im_cexp_div_add_I_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_cexp_shift_inv_im`,
  `Papers.«arxiv-2505.22896».integral_cauchy_cos`,
  `Papers.«arxiv-2505.22896».integral_oneD_heaviside_fourier`,
  `Papers.«arxiv-2505.22896».simplexLaplace_one_eq_fourier`
* `Papers.«arxiv-2505.22896».simplexDenom`,
  `Papers.«arxiv-2505.22896».simplexDenomC`,
  `Papers.«arxiv-2505.22896».not_im_cexp_div_simplexDenomC_eq_im_cexp_mul`,
  `Papers.«arxiv-2505.22896».im_cexp_div_simplexDenomC_eq_im_cexp_inv`,
  `Papers.«arxiv-2505.22896».deriv_simplexDenom_neg`,
  `Papers.«arxiv-2505.22896».inv_prod_add_eq_sum_erase`,
  `Papers.«arxiv-2505.22896».simplexLaplace_eq_sum`,
  `Papers.«arxiv-2505.22896».simplexLaplace_eq_fourier_sum`
* `Papers.«arxiv-2505.22896».volume_real_fullSimplex`,
  `Papers.«arxiv-2505.22896».simplexVolume_one_eq_inv_factorial`,
  `Papers.«arxiv-2505.22896».tendsto_simplexLaplace_nhds_zero`
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Nat Pointwise

/-! ### Simplex indicator Laplace transform and slicing helpers -/

section SimplexLaplace

/-- Laplace transform `I_{S_n}(a) = ∫_{S_n} exp (-∑ i, a i * x i) dx` over `TauCeti.fullSimplex n`
(`paper2.tex:580-586`). -/
noncomputable def simplexLaplace (n : ℕ) (a : Fin n → ℝ) : ℝ :=
  ∫ x in TauCeti.fullSimplex n, Real.exp (-(∑ i : Fin n, a i * x i))

theorem simplexLaplace_def (n : ℕ) (a : Fin n → ℝ) :
    simplexLaplace n a =
      ∫ x in TauCeti.fullSimplex n, Real.exp (-(∑ i : Fin n, a i * x i)) := by rfl

@[simp]
theorem simplexLaplace_apply (n : ℕ) (a : Fin n → ℝ) :
    simplexLaplace n a =
      ∫ x in TauCeti.fullSimplex n, Real.exp (-(∑ i : Fin n, a i * x i)) := by rfl

private lemma measurableSet_coordinateSimplex (n : ℕ) :
    MeasurableSet (TauCeti.coordinateSimplex (Fin n)) :=
  (TauCeti.isCompact_coordinateSimplex (Fin n)).measurableSet

private lemma integrableOn_coordinateSimplex_continuous {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) : IntegrableOn g (TauCeti.coordinateSimplex (Fin n)) :=
  hg.continuousOn.integrableOn_compact (TauCeti.isCompact_coordinateSimplex (Fin n))

private lemma preimage_toLp_fullSimplex (n : ℕ) :
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' TauCeti.fullSimplex n =
      TauCeti.coordinateSimplex (Fin n) := by
  ext y
  simp [TauCeti.mem_fullSimplex_iff, TauCeti.mem_coordinateSimplex]

private lemma volume_coordinateSimplex_eq (n : ℕ) :
    volume (TauCeti.coordinateSimplex (Fin n)) = volume (TauCeti.fullSimplex n) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← preimage_toLp_fullSimplex n,
    hmp.measure_preimage (TauCeti.isCompact_fullSimplex n).measurableSet.nullMeasurableSet]

private lemma integral_fullSimplex_eq_coordinateSimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ x in TauCeti.fullSimplex n, g x =
      ∫ y in TauCeti.coordinateSimplex (Fin n), g (WithLp.toLp 2 y) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← integral_indicator (TauCeti.isCompact_fullSimplex n).measurableSet,
    ← hmp.integral_comp' ((TauCeti.fullSimplex n).indicator g),
    ← integral_indicator (measurableSet_coordinateSimplex n)]
  congr 1; ext y
  have hy_iff : WithLp.toLp 2 y ∈ TauCeti.fullSimplex n ↔
      y ∈ TauCeti.coordinateSimplex (Fin n) := by
    rw [← preimage_toLp_fullSimplex n]; rfl
  by_cases hy : y ∈ TauCeti.coordinateSimplex (Fin n)
  · simp [MeasurableEquiv.toLp_apply, hy, hy_iff.mpr hy]
  · simp [MeasurableEquiv.toLp_apply, hy, show WithLp.toLp 2 y ∉ TauCeti.fullSimplex n from
      fun hc ↦ hy (hy_iff.mp hc)]

private lemma finCons_mem_coordinateSimplex_iff (n : ℕ) (t : ℝ) (w : Fin n → ℝ) :
    (Fin.cons t w : Fin (n + 1) → ℝ) ∈ TauCeti.coordinateSimplex (Fin (n + 1)) ↔
      w ∈ TauCeti.coordinateSimplex (Fin n) ∧ t ∈ Icc (0 : ℝ) (1 - ∑ k : Fin n, w k) := by
  have hiff := TauCeti.toLp_insertNth_mem_fullSimplex_iff (0 : Fin (n + 1)) t w
  have heq : WithLp.toLp 2 (Fin.insertNth 0 t w) ∈ TauCeti.fullSimplex (n + 1) ↔
      (Fin.cons t w : Fin (n + 1) → ℝ) ∈ TauCeti.coordinateSimplex (Fin (n + 1)) := by
    simp [TauCeti.mem_fullSimplex_iff, TauCeti.mem_coordinateSimplex]
  rwa [heq] at hiff

private lemma integral_coordinateSimplex_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : (Fin (n + 1) → ℝ) → E)
    (hf : IntegrableOn f (TauCeti.coordinateSimplex (Fin (n + 1)))) :
    ∫ x in TauCeti.coordinateSimplex (Fin (n + 1)), f x =
      ∫ w in TauCeti.coordinateSimplex (Fin n),
        ∫ t in (0 : ℝ)..(1 - ∑ k : Fin n, w k), f (Fin.cons t w : Fin (n + 1) → ℝ) := by
  let F : (Fin (n + 1) → ℝ) → E := (TauCeti.coordinateSimplex (Fin (n + 1))).indicator f
  have hF_int : Integrable F (Measure.pi fun _ : Fin (n + 1) ↦ volume) := by
    rw [← MeasureTheory.volume_pi]
    exact (integrable_indicator_iff (measurableSet_coordinateSimplex (n + 1))).mpr hf
  have hF_prod := TauCeti.integrable_pi_succ (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) hF_int
  have hF_cons : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.cons p.1 p.2))
      (volume.prod (Measure.pi fun _ : Fin n ↦ volume)) := by
    refine hF_prod.congr (.of_forall fun p ↦ ?_)
    dsimp only
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2]
  rw [← integral_indicator (measurableSet_coordinateSimplex (n + 1)), MeasureTheory.volume_pi,
    MeasureTheory.Measure.integral_pi_fin_succ_eq_integral_integral_finCons volume F hF_cons,
    ← MeasureTheory.volume_pi, ← integral_indicator (measurableSet_coordinateSimplex n)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ TauCeti.coordinateSimplex (Fin n)
  · rw [indicator_of_mem hw]
    have hw' := (TauCeti.mem_coordinateSimplex (Fin n) w).mp hw
    have hw_sum : 0 ≤ 1 - ∑ k : Fin n, w k := sub_nonneg.mpr hw'.2
    rw [intervalIntegral.integral_of_le hw_sum,
      ← integral_indicator (measurableSet_Ioc)]
    refine integral_congr_ae ?_
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0] with t ht0
    have hmem : (Fin.cons t w : Fin (n + 1) → ℝ) ∈ TauCeti.coordinateSimplex (Fin (n + 1)) ↔
        t ∈ Ioc (0 : ℝ) (1 - ∑ k : Fin n, w k) := by
      rw [finCons_mem_coordinateSimplex_iff, and_iff_right hw, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 ht0.symm, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩
    by_cases ht : t ∈ Ioc (0 : ℝ) (1 - ∑ k : Fin n, w k)
    · have hmem' : (Fin.cons t w : Fin (n + 1) → ℝ) ∈
          TauCeti.coordinateSimplex (Fin (n + 1)) := hmem.mpr ht
      simp [F, ht, hmem']
    · have hmem' : (Fin.cons t w : Fin (n + 1) → ℝ) ∉
          TauCeti.coordinateSimplex (Fin (n + 1)) := by
        rw [hmem]; exact ht
      simp [F, ht, hmem']
  · rw [indicator_of_notMem hw]
    have hzero : ∀ t : ℝ, F (Fin.cons t w) = 0 := fun t ↦ by
      have hnot : (Fin.cons t w : Fin (n + 1) → ℝ) ∉
          TauCeti.coordinateSimplex (Fin (n + 1)) := fun hc ↦
        hw ((finCons_mem_coordinateSimplex_iff n t w).mp hc).1
      simp [F, hnot]
    simp [hzero]

/-- Indicator-function formulation of the simplex Laplace transform (`paper2.tex:580, 584`). -/
theorem simplexLaplace_eq_indicator (n : ℕ) (a : Fin n → ℝ) :
    simplexLaplace n a =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (TauCeti.fullSimplex n).indicator (fun _ ↦ (1 : ℝ)) x *
          Real.exp (-(∑ i : Fin n, a i * x i)) := by
  rw [simplexLaplace_apply, ← integral_indicator (TauCeti.isCompact_fullSimplex n).measurableSet]
  congr 1; ext x
  by_cases hx : x ∈ TauCeti.fullSimplex n <;> simp [hx]

/-- Value at `a = 0` is the volume of `S_n` (`paper2.tex:587`). -/
theorem simplexLaplace_zero (n : ℕ) :
    simplexLaplace n 0 = volume.real (TauCeti.fullSimplex n) := by
  simp [simplexLaplace_apply, smul_eq_mul]

/-- One-dimensional simplex Laplace transform (`paper2.tex:611`):
`I_{S_1}(a) = (1 - exp (-a)) / a` for `a ≠ 0` and `1` at `a = 0`. -/
theorem simplexLaplace_one (a : ℝ) :
    simplexLaplace 1 ![a] = if a = 0 then 1 else (1 - Real.exp (-a)) / a := by
  rw [simplexLaplace_apply, integral_fullSimplex_eq_coordinateSimplex]
  have hint : IntegrableOn (fun y : Fin 1 → ℝ ↦ Real.exp (-(∑ i : Fin 1, ![a] i * y i)))
      (TauCeti.coordinateSimplex (Fin 1)) :=
    integrableOn_coordinateSimplex_continuous (by fun_prop)
  rw [integral_coordinateSimplex_succ 0 _ hint]
  have hzero : TauCeti.coordinateSimplex (Fin 0) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun w ↦ by simp
  have hev : (fun w : Fin 0 → ℝ ↦
      ∫ t in (0 : ℝ)..(1 - ∑ k : Fin 0, w k),
        Real.exp (-(∑ i : Fin 1, ![a] i * (Fin.cons t w : Fin 1 → ℝ) i))) =
      fun _ ↦ ∫ t in (0 : ℝ)..1, Real.exp (-(a * t)) := by
    ext w
    simp
  rw [hzero, setIntegral_univ, hev]
  have huniv : ∫ _ : Fin 0 → ℝ, (∫ t in (0 : ℝ)..1, Real.exp (-(a * t))) =
      ∫ t in (0 : ℝ)..1, Real.exp (-(a * t)) := by
    have hdirac : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 :=
      Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)
    rw [hdirac, integral_dirac]
  rw [huniv]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right ha]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(Real.exp (-(a * s)) / a)) (Real.exp (-(a * t))) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s)))
          (Real.exp (-(a * t)) * (-a)) t := by
        simpa [neg_mul] using ((hasDerivAt_id t).const_mul a).neg.exp
      convert (hexp.div_const a).neg using 1
      field_simp [ha]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(a * t))).intervalIntegrable 0 1)]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring

end SimplexLaplace

/-! ### Fourier–Heaviside representation and the one-dimensional case -/

section OneDimFourier

private lemma tendsto_integral_sin_mul_div_atTop_all (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, Real.sin (x * y) / y) atTop
      (𝓝 (Real.pi * (Real.balancedHeaviside x - 1 / 2))) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.balancedHeaviside_of_neg hx]
    have hlim := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop (neg_pos.mpr hx)).neg
    rw [show -(Real.pi / 2) = Real.pi * (0 - 1 / 2) by ring] at hlim
    refine hlim.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      simp [neg_mul, Real.sin_neg, neg_div]
  · simp
  · rw [Real.balancedHeaviside_of_pos hx]
    have hlim := TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hx
    rwa [show Real.pi / 2 = Real.pi * (1 - 1 / 2) by ring] at hlim

private lemma intervalIntegrable_sin_mul_div (x a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ Real.sin (x * y) / y) volume a b := by
  refine (intervalIntegrable_const (c := |x|) (a := a) (b := b)).mono_fun
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  by_cases hy : y = 0
  · simp [hy]
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)]
    exact Real.abs_sin_le_abs.trans_eq (abs_mul x y)

/-- Fourier integral representation `\eqref{H}` (`paper2.tex:635-638`):
for all `x : ℝ`, `(1/2) (1 + π⁻¹ ∫_{-R}^R sin(x y) / y dy) → Real.balancedHeaviside x`
as `R → ∞`. -/
theorem balancedHeaviside_eq_Fourier (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        (1 / 2 : ℝ) * (1 + Real.pi⁻¹ * ∫ y in (-R)..R, Real.sin (x * y) / y))
      atTop (𝓝 (Real.balancedHeaviside x)) := by
  have hev : (fun R : ℝ ↦
      (1 / 2 : ℝ) * (1 + Real.pi⁻¹ * ∫ y in (-R)..R, Real.sin (x * y) / y)) =
      fun R : ℝ ↦ (1 / 2 : ℝ) *
        (1 + Real.pi⁻¹ * (2 * ∫ y in (0 : ℝ)..R, Real.sin (x * y) / y)) := by
    ext R
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_mul_div x (-R) 0)
      (intervalIntegrable_sin_mul_div x 0 R)).symm
    have hneg : ∫ y in (-R)..(0 : ℝ), Real.sin (x * y) / y =
        ∫ y in (0 : ℝ)..R, Real.sin (x * y) / y := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ Real.sin (x * y) / y) (a := (0 : ℝ)) (b := R)
      simp only [neg_zero, mul_neg, Real.sin_neg, neg_div_neg_eq] at hcomp
      exact hcomp.symm
    rw [hsplit, hneg, two_mul]
  rw [hev]
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (((tendsto_integral_sin_mul_div_atTop_all x).const_mul 2).const_mul Real.pi⁻¹)).const_mul
    (1 / 2 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rwa [show (1 / 2 : ℝ) * (1 + Real.pi⁻¹ * (2 * (Real.pi * (Real.balancedHeaviside x - 1 / 2)))) =
      Real.balancedHeaviside x by field_simp [hpi]; ring] at hlim

/-- Imaginary part identity (`paper2.tex:654`):
`Im (e^{iy} / (a + i y)) = (a sin y - y cos y) / (a^2 + y^2)`. -/
theorem im_cexp_div_add_I_mul (a y : ℝ) :
    (Complex.exp ((y : ℂ) * Complex.I) / ((a : ℂ) + (y : ℂ) * Complex.I)).im =
      (a * Real.sin y - y * Real.cos y) / (a ^ 2 + y ^ 2) := by
  have hexp : Complex.exp ((y : ℂ) * Complex.I) =
      (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have hns : Complex.normSq ((a : ℂ) + (y : ℂ) * Complex.I) = a ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hns]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, zero_add, Complex.mul_im, neg_div]
  ring

/-- Symbolic operator shift action (`paper2.tex:647-654`): on the radius `|y| < a`,
`e^{iy} e^{iy ∂_a} (a⁻¹) = e^{iy} / (a + i y)`, whose imaginary part is
`(a sin y - y cos y) / (a^2 + y^2)`. -/
theorem pseudoDiffOp_cexp_shift_inv_im {a y : ℝ} (ha : 0 < a) (hy : |y| < a) :
    (Complex.exp ((y : ℂ) * Complex.I) *
        pseudoDiffOp (fun n : ℕ ↦ (-Complex.I * (y : ℂ)) ^ n / (n ! : ℂ))
          (fun z : ℂ ↦ z⁻¹) (a : ℂ)).im =
      (a * Real.sin y - y * Real.cos y) / (a ^ 2 + y ^ 2) := by
  let R : ℝ≥0 := ⟨(|y| + a) / 2, by positivity⟩
  have hRy : |y| < (R : ℝ) := by change |y| < (|y| + a) / 2; linarith
  have hRa : (R : ℝ) < a := by change (|y| + a) / 2 < a; linarith
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (abs_nonneg y) hRy
  have hpow : HasFPowerSeriesOnBall (fun z : ℂ ↦ z⁻¹)
      (cauchyPowerSeries (fun z : ℂ ↦ z⁻¹) (a : ℂ) R) (a : ℂ) R := by
    refine DifferentiableOn.hasFPowerSeriesOnBall (fun z hz ↦ ?_) hRpos
    have hz0 : z ≠ 0 := by
      intro h0
      have hdist : ‖z - (a : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hdist
      linarith
    exact (differentiableAt_inv hz0).differentiableWithinAt
  have ha_mem : -(-Complex.I * (y : ℂ)) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    change ‖-(-Complex.I * (y : ℂ))‖ < (R : ℝ)
    simpa [abs_mul] using hRy
  have hshift := pseudoDiffOp_cexp_shift hpow ha_mem
  rw [hshift]
  have hsub : (a : ℂ) - (-Complex.I * (y : ℂ)) = (a : ℂ) + (y : ℂ) * Complex.I := by ring
  rw [hsub, ← div_eq_mul_inv, im_cexp_div_add_I_mul]

/-- Cosine transform of the Cauchy kernel from `TauCeti` (`paper2.tex:658-660` building block):
for `a > 0`, `∫_ℝ cos(t y) / (a^2 + y^2) dy = (π / a) * exp (-a |t|)`. -/
theorem integral_cauchy_cos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ y : ℝ, Real.cos (t * y) / (a ^ 2 + y ^ 2) = (Real.pi / a) * Real.exp (-(a * |t|)) := by
  let γ : ℝ≥0 := ⟨a, ha.le⟩
  have hγ_val : (γ : ℝ) = a := rfl
  have hγ : γ ≠ 0 := ne_of_apply_ne Subtype.val ha.ne'
  have hτ := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ t
  have hint_c : Integrable (fun y : ℝ ↦
      Complex.exp ((t : ℂ) * y * Complex.I) * (ProbabilityTheory.cauchyPDFReal 0 γ y : ℂ)) := by
    refine (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := γ)).ofReal.mono'
      (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [norm_mul, show (t : ℂ) * y * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine le_of_eq (abs_of_nonneg ?_)
    rw [ProbabilityTheory.cauchyPDFReal_def]
    positivity
  have hre := congrArg RCLike.re hτ
  rw [← integral_re hint_c] at hre
  have hrew : (fun y : ℝ ↦
      RCLike.re (Complex.exp ((t : ℂ) * y * Complex.I) *
        (ProbabilityTheory.cauchyPDFReal 0 γ y : ℂ))) =
      fun y : ℝ ↦ (a / Real.pi) * (Real.cos (t * y) / (a ^ 2 + y ^ 2)) := by
    ext y
    have hexp : Complex.exp ((t : ℂ) * y * Complex.I) =
        (Real.cos (t * y) : ℂ) + (Real.sin (t * y) : ℂ) * Complex.I := by
      rw [show (t : ℂ) * y * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [RCLike.re_to_complex, hexp, Complex.mul_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
      Complex.mul_im, ProbabilityTheory.cauchyPDFReal_def, hγ_val]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hrew, integral_const_mul, RCLike.re_to_complex, Complex.ofReal_re, hγ_val] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc ∫ y : ℝ, Real.cos (t * y) / (a ^ 2 + y ^ 2)
      = (Real.pi / a) * ((a / Real.pi) * ∫ y : ℝ, Real.cos (t * y) / (a ^ 2 + y ^ 2)) := by
        field_simp [ha.ne', hpi]
    _ = (Real.pi / a) * Real.exp (-(a * |t|)) := by rw [hre]

private lemma integrable_cauchy_inv {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹ := by
  let γ : ℝ≥0 := ⟨a, ha.le⟩
  have hγ_val : (γ : ℝ) = a := rfl
  have heq : (fun y : ℝ ↦ (a ^ 2 + y ^ 2)⁻¹) =
      fun y : ℝ ↦ (Real.pi / a) * ProbabilityTheory.cauchyPDFReal 0 γ y := by
    ext y
    simp only [ProbabilityTheory.cauchyPDFReal_def, hγ_val, sub_zero]
    field_simp [ha.ne', Real.pi_ne_zero]
    ring
  rw [heq]
  exact (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := γ)).const_mul _

private lemma integrable_sin_div_cauchy {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ ↦ (Real.sin y / y) / (a ^ 2 + y ^ 2) := by
  refine (integrable_cauchy_inv ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + y ^ 2), div_eq_mul_inv]
  refine mul_le_of_le_one_left (by positivity) ?_
  by_cases hy : y = 0
  · simp [hy]
  · rw [abs_div, div_le_one (abs_pos.mpr hy)]
    exact Real.abs_sin_le_abs

private lemma integrable_cos_cauchy {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ ↦ Real.cos y / (a ^ 2 + y ^ 2) := by
  refine (integrable_cauchy_inv ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + y ^ 2), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one y)

/-- Evaluation of the 1D Heaviside-Fourier integral (`paper2.tex:658-660`):
for `a > 0`, `∫_ℝ (a sin y - y cos y) / (y (a^2 + y^2)) dy = π (1 - 2 e^{-a}) / a`. -/
theorem integral_oneD_heaviside_fourier {a : ℝ} (ha : 0 < a) :
    ∫ y : ℝ, (a * Real.sin y - y * Real.cos y) / (y * (a ^ 2 + y ^ 2)) =
      Real.pi * (1 - 2 * Real.exp (-a)) / a := by
  have hint_prod : Integrable
      (Function.uncurry fun t y : ℝ ↦ Real.cos (t * y) / (a ^ 2 + y ^ 2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun t y : ℝ ↦ Real.cos (t * y) / (a ^ 2 + y ^ 2))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
      Continuous.aestronglyMeasurable
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards with t
      refine (integrable_cauchy_inv ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (.of_forall fun y ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + y ^ 2), div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
    · refine Integrable.mono' (integrableOn_const (C := Real.pi / a)
          (hs := measure_Ioc_lt_top.ne)) hmeas.norm.integral_prod_right' ?_
      filter_upwards with t
      have hint_y : Integrable (fun y : ℝ ↦ ‖Real.cos (t * y) / (a ^ 2 + y ^ 2)‖) := by
        refine (integrable_cauchy_inv ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
          (.of_forall fun y ↦ ?_)
        rw [norm_norm, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < a ^ 2 + y ^ 2), div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
      have hle : ∫ y : ℝ, ‖Real.cos (t * y) / (a ^ 2 + y ^ 2)‖ ≤
          ∫ y : ℝ, (a ^ 2 + y ^ 2)⁻¹ := by
        refine integral_mono hint_y (integrable_cauchy_inv ha) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < a ^ 2 + y ^ 2),
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
      have h0 : ∫ y : ℝ, (a ^ 2 + y ^ 2)⁻¹ = Real.pi / a := by
        simpa [mul_zero, Real.cos_zero, one_div] using integral_cauchy_cos ha 0
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hle.trans_eq h0
  have hswap := integral_integral_swap hint_prod
  have hlhs : (∫ t in Ioc (0 : ℝ) 1, ∫ y : ℝ, Real.cos (t * y) / (a ^ 2 + y ^ 2)) =
      (Real.pi / a) * (1 - Real.exp (-a)) / a := by
    have hcongr : ∫ t in Ioc (0 : ℝ) 1, ∫ y : ℝ, Real.cos (t * y) / (a ^ 2 + y ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, (Real.pi / a) * Real.exp (-(a * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [integral_cauchy_cos ha t, abs_of_pos ht.1]
    rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(Real.exp (-(a * s)) / a)) (Real.exp (-(a * t))) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a * s)))
          (Real.exp (-(a * t)) * (-a)) t := by
        simpa [neg_mul] using ((hasDerivAt_id t).const_mul a).neg.exp
      convert (hexp.div_const a).neg using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(a * t))).intervalIntegrable 0 1)]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  have hae0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hrhs : (∫ y : ℝ, ∫ t in Ioc (0 : ℝ) 1, Real.cos (t * y) / (a ^ 2 + y ^ 2)) =
      ∫ y : ℝ, (Real.sin y / y) / (a ^ 2 + y ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [hae0] with y hy
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (s * y) / y) (Real.cos (t * y)) t := by
      intro t _
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * y)) (Real.cos (t * y) * y) t := by
        simpa using ((hasDerivAt_id t).mul_const y).sin
      convert hsin.div_const y using 1
      field_simp [hy]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t * y)).intervalIntegrable 0 1)]
    simp
  have hsin_div : ∫ y : ℝ, (Real.sin y / y) / (a ^ 2 + y ^ 2) =
      (Real.pi / a) * (1 - Real.exp (-a)) / a :=
    hrhs.symm.trans (hswap.symm.trans hlhs)
  have hcos_eval : ∫ y : ℝ, Real.cos y / (a ^ 2 + y ^ 2) = (Real.pi / a) * Real.exp (-a) := by
    simpa [one_mul, abs_one] using integral_cauchy_cos ha 1
  have hae : (fun y : ℝ ↦ (a * Real.sin y - y * Real.cos y) / (y * (a ^ 2 + y ^ 2))) =ᵐ[volume]
      fun y : ℝ ↦ a * ((Real.sin y / y) / (a ^ 2 + y ^ 2)) - Real.cos y / (a ^ 2 + y ^ 2) := by
    filter_upwards [hae0] with y hy
    have hden : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hy, hden]
  rw [integral_congr_ae hae, integral_sub ((integrable_sin_div_cauchy ha).const_mul a)
      (integrable_cos_cauchy ha), integral_const_mul, hsin_div, hcos_eval]
  field_simp [ha.ne']
  ring

/-- Complete 1D Fourier–Heaviside evaluation (`paper2.tex:662`):
`(2 * a)⁻¹ + (2 * π)⁻¹ ∫_ℝ (a sin y - y cos y)/(y(a^2 + y^2)) dy = simplexLaplace 1 ![a]`. -/
theorem simplexLaplace_one_eq_fourier {a : ℝ} (ha : 0 < a) :
    (2 * a)⁻¹ + (2 * Real.pi)⁻¹ *
        ∫ y : ℝ, (a * Real.sin y - y * Real.cos y) / (y * (a ^ 2 + y ^ 2)) =
      simplexLaplace 1 ![a] := by
  rw [integral_oneD_heaviside_fourier ha, simplexLaplace_one, ite_eq_right ha.ne']
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

end OneDimFourier

/-! ### Arbitrary dimension, partial fractions, reciprocal-factor repair, and `Vol(S_n) = 1/n!` -/

section ArbitraryDim

/-- Denominator polynomial `φ(x) = ∏ i, (x + a i)` (`\eqref{varphi}`, `paper2.tex:598`). -/
def simplexDenom {n : ℕ} (a : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, (x + a i)

theorem simplexDenom_def {n : ℕ} (a : Fin n → ℝ) :
    simplexDenom a = fun x ↦ ∏ i : Fin n, (x + a i) := by rfl

@[simp]
theorem simplexDenom_apply {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    simplexDenom a x = ∏ i : Fin n, (x + a i) := by rfl

/-- Complexified denominator polynomial `φ(z) = ∏ i, (z + a i)` (`\eqref{varphi}`). -/
def simplexDenomC {n : ℕ} (a : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, (z + (a i : ℂ))

theorem simplexDenomC_def {n : ℕ} (a : Fin n → ℝ) :
    simplexDenomC a = fun z ↦ ∏ i : Fin n, (z + (a i : ℂ)) := by rfl

@[simp]
theorem simplexDenomC_apply {n : ℕ} (a : Fin n → ℝ) (z : ℂ) :
    simplexDenomC a z = ∏ i : Fin n, (z + (a i : ℂ)) := by rfl

/-- Counterexample (`paper2.tex:679, 681`):
the paper writes `Im(e^{iy} / ∏ (a_j + iy)) = Im(e^{iy} φ(iy))`, placing `φ(iy)` in the numerator
rather than its reciprocal `(φ(iy))⁻¹`. At `n = 1, a = ![1], y = 1`, the two differ strictly. -/
theorem not_im_cexp_div_simplexDenomC_eq_im_cexp_mul :
    (Complex.exp Complex.I / simplexDenomC ![1] Complex.I).im ≠
      (Complex.exp Complex.I * simplexDenomC ![1] Complex.I).im := by
  have hlhs : (Complex.exp Complex.I / simplexDenomC ![1] Complex.I).im =
      (Real.sin 1 - Real.cos 1) / 2 := by
    have h := im_cexp_div_add_I_mul 1 1
    simpa [simplexDenomC_apply, Fin.prod_univ_one, add_comm, one_add_one_eq_two] using h
  have hrhs : (Complex.exp Complex.I * simplexDenomC ![1] Complex.I).im =
      Real.sin 1 + Real.cos 1 := by
    simp only [simplexDenomC_apply, Fin.prod_univ_one, Matrix.cons_val_zero, Complex.ofReal_one]
    have hexp : Complex.exp Complex.I =
        (Real.cos 1 : ℂ) + (Real.sin 1 : ℂ) * Complex.I := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (1 : ℂ)
    rw [hexp, Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  rw [hlhs, hrhs]
  intro h
  have hcos : Real.cos 1 = -(Real.sin 1) / 3 := by linarith
  have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

/-- Repaired identity (`paper2.tex:679`): `Im(e^{iy} / ∏ (a_j + iy)) = Im(e^{iy} (φ(iy))⁻¹)`. -/
theorem im_cexp_div_simplexDenomC_eq_im_cexp_inv {n : ℕ} (a : Fin n → ℝ) (y : ℝ) :
    (Complex.exp ((y : ℂ) * Complex.I) /
        ∏ i : Fin n, ((a i : ℂ) + (y : ℂ) * Complex.I)).im =
      (Complex.exp ((y : ℂ) * Complex.I) *
        (simplexDenomC a ((y : ℂ) * Complex.I))⁻¹).im := by
  rw [div_eq_mul_inv, simplexDenomC_apply]
  congr 3
  exact Finset.prod_congr rfl fun i _ ↦ add_comm _ _

/-- Derivative of `φ(x) = ∏ i, (x + a i)` at any `x : ℝ`. -/
theorem deriv_simplexDenom {n : ℕ} (a : Fin n → ℝ) (x : ℝ) :
    deriv (simplexDenom a) x = ∑ k : Fin n, ∏ i ∈ Finset.univ.erase k, (x + a i) := by
  have hd : HasDerivAt (fun t : ℝ ↦ ∏ i : Fin n, (t + a i))
      (∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, (x + a i)) • (1 : ℝ)) x :=
    HasDerivAt.fun_finsetProd fun i _ ↦ (hasDerivAt_id x).add_const (a i)
  simpa [simplexDenom_def, smul_eq_mul] using hd.deriv

/-- Evaluation of `φ'(-a_k) = ∏_{i ≠ k} (a_i - a_k)` (`\eqref{ISn(a)}`, `paper2.tex:592`). -/
theorem deriv_simplexDenom_neg {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    deriv (simplexDenom a) (-a k) = ∏ i ∈ Finset.univ.erase k, (a i - a k) := by
  rw [deriv_simplexDenom, Finset.sum_eq_single k]
  · refine Finset.prod_congr rfl fun i _ ↦ by ring
  · intro b _ hbk
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbk.symm, Finset.mem_univ k⟩) (by ring)
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- General partial fraction decomposition over any field `𝕜`: for a nonempty finite set `s` and
pairwise distinct `a` on `s`,
`(∏ i ∈ s, (z + a i))⁻¹ = ∑ k ∈ s, (∏ i ∈ s.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹`. -/
theorem inv_prod_add_eq_sum_erase {ι 𝕜 : Type*} [Field 𝕜] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (a : ι → 𝕜) (ha : Set.InjOn a s) {z : 𝕜}
    (hz : ∀ i ∈ s, z + a i ≠ 0) :
    (∏ i ∈ s, (z + a i))⁻¹ =
      ∑ k ∈ s, (∏ i ∈ s.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹ := by
  revert z
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => intro z hz; simp
  | cons j s hjs hs_ne ih =>
    intro z hz
    have ha_s : Set.InjOn a s := ha.mono (Finset.subset_cons _)
    have hz_s : ∀ i ∈ s, z + a i ≠ 0 := fun i hi ↦ hz i (Finset.mem_cons_of_mem hi)
    have hzj : z + a j ≠ 0 := hz j (Finset.mem_cons_self _ _)
    have hne : ∀ i ∈ s, a i - a j ≠ 0 := fun i hi ↦ sub_ne_zero.mpr fun h ↦ hjs <|
      (ha (Finset.mem_cons_of_mem hi) (Finset.mem_cons_self _ _) h) ▸ hi
    rw [Finset.prod_cons, mul_inv, ih ha_s hz_s, Finset.mul_sum, Finset.sum_cons]
    have hsplit : ∑ k ∈ s, (z + a j)⁻¹ * ((∏ i ∈ s.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹) =
        (∑ k ∈ s, (∏ i ∈ s.erase k, (a i - a k))⁻¹ * (-a j + a k)⁻¹) * (z + a j)⁻¹ +
          ∑ k ∈ s, (∏ i ∈ (s.cons j hjs).erase k, (a i - a k))⁻¹ * (z + a k)⁻¹ := by
      have hterm : ∀ k ∈ s,
          (z + a j)⁻¹ * ((∏ i ∈ s.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹) =
            ((∏ i ∈ s.erase k, (a i - a k))⁻¹ * (-a j + a k)⁻¹) * (z + a j)⁻¹ +
              (∏ i ∈ (s.cons j hjs).erase k, (a i - a k))⁻¹ * (z + a k)⁻¹ := by
        intro k hk
        have hkj : k ≠ j := fun h ↦ hjs (h ▸ hk)
        have herase : (s.cons j hjs).erase k = (s.erase k).cons j (by simp [hjs]) := by
          ext i; simp only [Finset.mem_erase, Finset.mem_cons]
          exact ⟨fun ⟨hi, h⟩ ↦ h.imp id (And.intro hi),
            fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hkj.symm, Or.inl h1⟩) fun ⟨hi, h2⟩ ↦ ⟨hi, Or.inr h2⟩⟩
        rw [herase, Finset.prod_cons, mul_inv]
        have h1 : (z + a j)⁻¹ * (z + a k)⁻¹ =
            (-a j + a k)⁻¹ * (z + a j)⁻¹ + (a j - a k)⁻¹ * (z + a k)⁻¹ := by
          have hjk' : -a j + a k ≠ 0 := by rw [neg_add_eq_sub]; exact hne k hk
          have hkj' : a j - a k ≠ 0 := by
            intro h; exact hne k hk (by rw [← neg_sub (a j) (a k), h, neg_zero])
          have hzk : z + a k ≠ 0 := hz_s k hk
          field_simp [hzj, hzk, hjk', hkj']
          ring
        calc (z + a j)⁻¹ * ((∏ i ∈ s.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹)
            = (∏ i ∈ s.erase k, (a i - a k))⁻¹ * ((z + a j)⁻¹ * (z + a k)⁻¹) := by ring
          _ = (∏ i ∈ s.erase k, (a i - a k))⁻¹ *
                ((-a j + a k)⁻¹ * (z + a j)⁻¹ + (a j - a k)⁻¹ * (z + a k)⁻¹) := by rw [h1]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsplit, ← ih ha_s (z := -a j) (fun i hi ↦ by rw [neg_add_eq_sub]; exact hne i hi)]
    congr 1
    rw [Finset.cons_eq_insert, Finset.erase_insert hjs]
    simp only [neg_add_eq_sub]

/-- Partial fraction decomposition for `simplexDenomC` (`paper2.tex:681` repair). -/
theorem inv_simplexDenomC_eq_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : Function.Injective a)
    {z : ℂ} (hz : ∀ k : Fin n, z + (a k : ℂ) ≠ 0) :
    (simplexDenomC a z)⁻¹ =
      ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, ((a i : ℂ) - (a k : ℂ)))⁻¹ *
        (z + (a k : ℂ))⁻¹ := by
  have hinj : Set.InjOn (fun k : Fin n ↦ (a k : ℂ)) (Finset.univ : Finset (Fin n)) :=
    fun _ _ _ _ h ↦ ha (Complex.ofReal_injective h)
  simpa [simplexDenomC_apply] using
    inv_prod_add_eq_sum_erase Finset.univ Finset.univ_nonempty (fun k : Fin n ↦ (a k : ℂ)) hinj
      fun k _ ↦ hz k

private lemma inv_fin_prod_eq_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : Function.Injective a)
    {z : ℝ} (hz : ∀ k : Fin n, z + a k ≠ 0) :
    (∏ i : Fin n, (z + a i))⁻¹ =
      ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, (a i - a k))⁻¹ * (z + a k)⁻¹ :=
  inv_prod_add_eq_sum_erase Finset.univ Finset.univ_nonempty a (fun _ _ _ _ h ↦ ha h)
    fun k _ ↦ hz k

private lemma simplexLaplace_succ (n : ℕ) {a : Fin (n + 1) → ℝ} (ha0 : a 0 ≠ 0) :
    simplexLaplace (n + 1) a =
      (a 0)⁻¹ * simplexLaplace n (a ∘ Fin.succ) -
        (a 0)⁻¹ * Real.exp (-a 0) * simplexLaplace n (fun j : Fin n ↦ a j.succ - a 0) := by
  rw [simplexLaplace_apply, integral_fullSimplex_eq_coordinateSimplex]
  have hint : IntegrableOn
      (fun y : Fin (n + 1) → ℝ ↦ Real.exp (-(∑ i : Fin (n + 1), a i * y i)))
      (TauCeti.coordinateSimplex (Fin (n + 1))) :=
    integrableOn_coordinateSimplex_continuous (by fun_prop)
  rw [integral_coordinateSimplex_succ n _ hint]
  have hinner : ∀ w : Fin n → ℝ,
      ∫ t in (0 : ℝ)..(1 - ∑ k : Fin n, w k),
          Real.exp (-(∑ i : Fin (n + 1), a i * (Fin.cons t w : Fin (n + 1) → ℝ) i)) =
        (a 0)⁻¹ * Real.exp (-(∑ k : Fin n, a k.succ * w k)) -
          (a 0)⁻¹ * Real.exp (-a 0) *
            Real.exp (-(∑ k : Fin n, (a k.succ - a 0) * w k)) := by
    intro w
    set S : ℝ := ∑ k : Fin n, w k
    set R : ℝ := ∑ k : Fin n, a k.succ * w k
    have heq_t :
        (fun t : ℝ ↦ Real.exp (-(∑ i : Fin (n + 1), a i * (Fin.cons t w : Fin (n + 1) → ℝ) i))) =
          fun t : ℝ ↦ Real.exp (-R) * Real.exp (-(a 0 * t)) := by
      ext t; rw [Fin.sum_univ_succ, ← Real.exp_add]; congr 1
      simp only [Fin.cons_zero, Fin.cons_succ, R]; ring
    rw [heq_t, intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 - S),
        HasDerivAt (fun s : ℝ ↦ -(Real.exp (-(a 0 * s)) / a 0)) (Real.exp (-(a 0 * t))) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a 0 * s)))
          (Real.exp (-(a 0 * t)) * (-a 0)) t := by
        simpa [neg_mul] using ((hasDerivAt_id t).const_mul (a 0)).neg.exp
      convert (hexp.div_const (a 0)).neg using 1
      field_simp [ha0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(a 0 * t))).intervalIntegrable _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    have hexp_comb : Real.exp (-R) * Real.exp (-(a 0 * (1 - S))) =
        Real.exp (-a 0) * Real.exp (-(∑ k : Fin n, (a k.succ - a 0) * w k)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [S, R, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; ring
    calc Real.exp (-R) * (-(Real.exp (-(a 0 * (1 - S))) / a 0) - -(1 / a 0))
        = (a 0)⁻¹ * Real.exp (-R) - (a 0)⁻¹ * (Real.exp (-R) * Real.exp (-(a 0 * (1 - S)))) := by
          ring
      _ = _ := by rw [hexp_comb]; ring
  simp_rw [hinner]
  have hint1 : IntegrableOn
      (fun w : Fin n → ℝ ↦ (a 0)⁻¹ * Real.exp (-(∑ k : Fin n, a k.succ * w k)))
      (TauCeti.coordinateSimplex (Fin n)) :=
    integrableOn_coordinateSimplex_continuous (by fun_prop)
  have hint2 : IntegrableOn (fun w : Fin n → ℝ ↦ (a 0)⁻¹ * Real.exp (-a 0) *
      Real.exp (-(∑ k : Fin n, (a k.succ - a 0) * w k)))
      (TauCeti.coordinateSimplex (Fin n)) :=
    integrableOn_coordinateSimplex_continuous (by fun_prop)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    simplexLaplace_apply, simplexLaplace_apply, integral_fullSimplex_eq_coordinateSimplex,
    integral_fullSimplex_eq_coordinateSimplex]
  rfl

private lemma simplexLaplace_eq_sum_aux : ∀ (n : ℕ) [NeZero n] (a : Fin n → ℝ),
    Function.Injective a → (∀ i : Fin n, a i ≠ 0) →
    simplexLaplace n a =
      ∑ k : Fin n, (Real.exp (-a k) - 1) / ((-a k) * deriv (simplexDenom a) (-a k))
  | 0, h0, _, _, _ => absurd rfl h0.ne
  | 1, _, a, _, ha0 => by
    rw [Fin.sum_univ_one, deriv_simplexDenom_neg]
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by ext i; fin_cases i; simp
    rw [herase, Finset.prod_empty, mul_one]
    have h1 := simplexLaplace_one (a 0)
    have hvec : ![a 0] = a := by ext i; fin_cases i; rfl
    rw [hvec, ite_eq_right (ha0 0)] at h1
    rw [h1]
    have ha0' : a 0 ≠ 0 := ha0 0
    field_simp [ha0']; ring
  | N + 2, _, a, ha, ha0 => by
    have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
    let a' : Fin (N + 1) → ℝ := a ∘ Fin.succ
    let b : Fin (N + 1) → ℝ := fun j ↦ a j.succ - a 0
    have ha' : Function.Injective a' := ha.comp (Fin.succ_injective (N + 1))
    have ha'0 : ∀ j : Fin (N + 1), a' j ≠ 0 := fun j ↦ ha0 j.succ
    have hb : Function.Injective b := fun i j hij ↦
      Fin.succ_injective (N + 1) (ha (sub_left_inj.mp hij))
    have hb0 : ∀ j : Fin (N + 1), b j ≠ 0 := fun j hij ↦
      Fin.succ_ne_zero j (ha (sub_eq_zero.mp hij))
    have hrec := simplexLaplace_succ (N + 1) (ha0 0)
    rw [simplexLaplace_eq_sum_aux (N + 1) a' ha' ha'0,
      simplexLaplace_eq_sum_aux (N + 1) b hb hb0] at hrec
    rw [hrec]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp_rw [deriv_simplexDenom_neg]
    let P : Fin (N + 1) → ℝ := fun k ↦ ∏ i ∈ Finset.univ.erase k, (a i.succ - a k.succ)
    have hP_ne : ∀ k : Fin (N + 1), P k ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (ha' h)
    have hb_simp : ∀ k : Fin (N + 1),
        (Real.exp (-b k) - 1) / ((-b k) * ∏ i ∈ Finset.univ.erase k, (b i - b k)) =
          (Real.exp (a 0) * Real.exp (-a k.succ) - 1) / (-(a k.succ - a 0) * P k) := by
      intro k
      have hdiff : ∀ i : Fin (N + 1), b i - b k = a i.succ - a k.succ := fun i ↦ by
        dsimp [b]; ring
      simp_rw [hdiff]
      have hexp : Real.exp (-b k) = Real.exp (a 0) * Real.exp (-a k.succ) := by
        rw [show -b k = a 0 + -a k.succ by dsimp [b]; ring, Real.exp_add]
      dsimp [b] at hexp ⊢
      rw [hexp]
    simp_rw [hb_simp]
    have hP_succ : ∀ k : Fin (N + 1),
        ∏ i ∈ Finset.univ.erase k.succ, (a i - a k.succ) = (a 0 - a k.succ) * P k := by
      intro k
      have heq : Finset.univ.erase k.succ =
          insert (0 : Fin (N + 2)) ((Finset.univ.erase k).image Fin.succ) := by
        ext i; cases i using Fin.cases with
        | zero => simp [eq_comm, Fin.succ_ne_zero]
        | succ j => simp [Fin.succ_inj]
      rw [heq, Finset.prod_insert (by simp),
        Finset.prod_image (fun x _ y _ h ↦ Fin.succ_injective (N + 1) h)]
    have hP0 : ∏ i ∈ Finset.univ.erase (0 : Fin (N + 2)), (a i - a 0) =
        ∏ j : Fin (N + 1), (a j.succ - a 0) := by
      have heq : Finset.univ.erase (0 : Fin (N + 2)) = Finset.univ.image Fin.succ := by
        ext i; cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      rw [heq, Finset.prod_image (fun x _ y _ h ↦ Fin.succ_injective (N + 1) h)]
    have hsum_succ : ∑ k : Fin (N + 1), (Real.exp (-a k.succ) - 1) /
          (-a k.succ * ∏ i ∈ Finset.univ.erase k.succ, (a i - a k.succ)) =
        ∑ k : Fin (N + 1), (Real.exp (-a k.succ) - 1) /
          (-a k.succ * ((a 0 - a k.succ) * P k)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hP_succ k]
    rw [hsum_succ, hP0]
    have hpf_neg : ∑ k : Fin (N + 1), (P k)⁻¹ * (a 0 - a k.succ)⁻¹ =
        -(∏ j : Fin (N + 1), (a j.succ - a 0))⁻¹ := by
      have h := inv_fin_prod_eq_sum ha' (z := -a 0) fun k ↦ by
        rw [neg_add_eq_sub]; exact hb0 k
      have heq1 : (∏ j : Fin (N + 1), (-a 0 + a' j)) = ∏ j : Fin (N + 1), (a j.succ - a 0) :=
        Finset.prod_congr rfl fun j _ ↦ by dsimp [a']; ring
      rw [heq1] at h
      rw [h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hP_eq : ∏ i ∈ Finset.univ.erase k, (a' i - a' k) = P k := rfl
      have hneg_term : -a 0 + a' k = -(a 0 - a k.succ) := by dsimp [a']; ring
      rw [hP_eq, hneg_term, inv_neg, mul_neg, neg_neg]
    have hlhs_split : (a 0)⁻¹ * (∑ k : Fin (N + 1), (Real.exp (-a' k) - 1) / (-a' k * P k)) -
          (a 0)⁻¹ * Real.exp (-a 0) *
            (∑ k : Fin (N + 1), (Real.exp (a 0) * Real.exp (-a k.succ) - 1) /
              (-(a k.succ - a 0) * P k)) =
        ∑ k : Fin (N + 1),
          ((Real.exp (-a k.succ) - 1) / (-a k.succ * ((a 0 - a k.succ) * P k)) -
            ((a 0)⁻¹ - (a 0)⁻¹ * Real.exp (-a 0)) * ((P k)⁻¹ * (a 0 - a k.succ)⁻¹)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne0 : a 0 ≠ 0 := ha0 0
      have hnek : a k.succ ≠ 0 := ha0 k.succ
      have hne_diff : a 0 - a k.succ ≠ 0 := fun h0 ↦ hb0 k (by dsimp [b]; linarith)
      have hP : P k ≠ 0 := hP_ne k
      have hexp0 : Real.exp (-a 0) * Real.exp (a 0) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hterm2 : (a 0)⁻¹ * Real.exp (-a 0) *
            ((Real.exp (a 0) * Real.exp (-a k.succ) - 1) / (-(a k.succ - a 0) * P k)) =
          (Real.exp (-a k.succ) - Real.exp (-a 0)) / (a 0 * (a 0 - a k.succ) * P k) := by
        rw [show -(a k.succ - a 0) = a 0 - a k.succ by ring]
        have hexp_mul : Real.exp (-a 0) * (Real.exp (a 0) * Real.exp (-a k.succ) - 1) =
            Real.exp (-a k.succ) - Real.exp (-a 0) := by
          rw [mul_sub, mul_one, ← mul_assoc, hexp0, one_mul]
        calc (a 0)⁻¹ * Real.exp (-a 0) *
              ((Real.exp (a 0) * Real.exp (-a k.succ) - 1) / ((a 0 - a k.succ) * P k))
            = (a 0)⁻¹ * (Real.exp (-a 0) * (Real.exp (a 0) * Real.exp (-a k.succ) - 1)) /
                ((a 0 - a k.succ) * P k) := by ring
          _ = (a 0)⁻¹ * (Real.exp (-a k.succ) - Real.exp (-a 0)) /
                ((a 0 - a k.succ) * P k) := by rw [hexp_mul]
          _ = (Real.exp (-a k.succ) - Real.exp (-a 0)) / (a 0 * (a 0 - a k.succ) * P k) := by
              field_simp [hne0, hne_diff, hP]
      dsimp [a']
      calc (a 0)⁻¹ * ((Real.exp (-a k.succ) - 1) / (-a k.succ * P k)) -
            (a 0)⁻¹ * Real.exp (-a 0) *
              ((Real.exp (a 0) * Real.exp (-a k.succ) - 1) / (-(a k.succ - a 0) * P k))
          = (Real.exp (-a k.succ) - 1) / (-(a 0 * a k.succ) * P k) -
              (Real.exp (-a k.succ) - Real.exp (-a 0)) / (a 0 * (a 0 - a k.succ) * P k) := by
            rw [hterm2]
            field_simp [hne0, hnek, hP]
        _ = _ := by
            field_simp [hne0, hnek, hne_diff, hP]; ring
    have hP_def : ∀ k : Fin (N + 1), ∏ i ∈ Finset.univ.erase k, (a' i - a' k) = P k := fun _ ↦ rfl
    simp_rw [hP_def]
    rw [hlhs_split, Finset.sum_sub_distrib, ← Finset.mul_sum, hpf_neg]
    have hne0 : a 0 ≠ 0 := ha0 0
    have hprod_ne : ∏ j : Fin (N + 1), (a j.succ - a 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb0 j
    field_simp [hne0, hprod_ne]; ring

/-- Prudnikov (3.3.4.17) evaluation `\eqref{ISn(a)}` (`paper2.tex:592`):
for `n ≥ 1`, distinct nonzero `a : Fin n → ℝ`,
`I_{S_n}(a) = ∑ k : Fin n, (exp (-a k) - 1) / ((-a k) * φ'(-a k))`. -/
theorem simplexLaplace_eq_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : Function.Injective a) (ha0 : ∀ i : Fin n, a i ≠ 0) :
    simplexLaplace n a =
      ∑ k : Fin n, (Real.exp (-a k) - 1) / ((-a k) * deriv (simplexDenom a) (-a k)) :=
  simplexLaplace_eq_sum_aux n a ha ha0

/-- Arbitrary-dimensional Fourier–Heaviside evaluation (`paper2.tex:676-682`):
for `n ≥ 1`, distinct positive `a : Fin n → ℝ`,
`(2 ∏ a_i)⁻¹ + (2 π)⁻¹ ∫_ℝ Im(e^{iy} / (y φ(i y))) dy = I_{S_n}(a)`. -/
theorem simplexLaplace_eq_fourier_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : Function.Injective a) (ha_pos : ∀ i : Fin n, 0 < a i) :
    (2 * ∏ i : Fin n, a i)⁻¹ + (2 * Real.pi)⁻¹ *
        ∫ y : ℝ, (Complex.exp ((y : ℂ) * Complex.I) /
          ((y : ℂ) * simplexDenomC a ((y : ℂ) * Complex.I))).im =
      simplexLaplace n a := by
  let P : Fin n → ℝ := fun k ↦ ∏ i ∈ Finset.univ.erase k, (a i - a k)
  let Φ : Fin n → ℝ → ℝ := fun k y ↦
    (a k * Real.sin y - y * Real.cos y) / (y * (a k ^ 2 + y ^ 2))
  have ha0 : ∀ i : Fin n, a i ≠ 0 := fun i ↦ (ha_pos i).ne'
  have hint_Φ : ∀ k : Fin n, Integrable (Φ k) := fun k ↦ by
    have hae0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hae : Φ k =ᵐ[volume] fun y : ℝ ↦
        a k * ((Real.sin y / y) / (a k ^ 2 + y ^ 2)) - Real.cos y / (a k ^ 2 + y ^ 2) := by
      filter_upwards [hae0] with y hy
      have hden : a k ^ 2 + y ^ 2 ≠ 0 := by positivity
      dsimp [Φ]; field_simp [hy, hden]
    exact (((integrable_sin_div_cauchy (ha_pos k)).const_mul (a k)).sub
      (integrable_cos_cauchy (ha_pos k))).congr hae.symm
  have hsum_eq : (fun y : ℝ ↦ (Complex.exp ((y : ℂ) * Complex.I) /
        ((y : ℂ) * simplexDenomC a ((y : ℂ) * Complex.I))).im) =
      fun y : ℝ ↦ ∑ k : Fin n, (P k)⁻¹ * Φ k y := by
    ext y
    by_cases hy : y = 0
    · subst hy; simp [Φ]
    · have hz : ∀ k : Fin n, (y : ℂ) * Complex.I + (a k : ℂ) ≠ 0 := fun k h ↦ by
        have hre : a k = 0 := by simpa using congrArg Complex.re h
        exact (ha_pos k).ne' hre
      have hinv := inv_simplexDenomC_eq_sum ha (z := (y : ℂ) * Complex.I) hz
      have hdiv : Complex.exp ((y : ℂ) * Complex.I) /
            ((y : ℂ) * simplexDenomC a ((y : ℂ) * Complex.I)) =
          ∑ k : Fin n, (((P k)⁻¹ : ℝ) : ℂ) *
            ((Complex.exp ((y : ℂ) * Complex.I) / ((a k : ℂ) + (y : ℂ) * Complex.I)) /
              (y : ℂ)) := by
        rw [div_eq_mul_inv, mul_inv, hinv, mul_comm (y : ℂ)⁻¹ _, ← mul_assoc,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcast : (∏ i ∈ Finset.univ.erase k, ((a i : ℂ) - (a k : ℂ))) = ((P k : ℝ) : ℂ) := by
          dsimp [P]; push_cast; rfl
        rw [hcast]
        push_cast
        rw [add_comm ((y : ℂ) * Complex.I) (a k : ℂ)]
        ring
      rw [hdiv, Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, im_cexp_div_add_I_mul (a k) y]
      have hyc : y ≠ 0 := hy
      have hden : a k ^ 2 + y ^ 2 ≠ 0 := by positivity
      dsimp [Φ]
      field_simp [hyc, hden]
  rw [hsum_eq, MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ (hint_Φ k).const_mul _)]
  have hprod_pf : (∏ i : Fin n, a i)⁻¹ = ∑ k : Fin n, (P k)⁻¹ * (a k)⁻¹ := by
    simpa [zero_add, P] using inv_fin_prod_eq_sum ha (z := 0) fun k ↦ by simpa using ha0 k
  simp_rw [integral_const_mul]
  rw [show (2 * ∏ i : Fin n, a i)⁻¹ = 2⁻¹ * (∏ i : Fin n, a i)⁻¹ by ring,
    hprod_pf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    simplexLaplace_eq_sum ha ha0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_oneD_heaviside_fourier (ha_pos k), deriv_simplexDenom_neg]
  change _ = (Real.exp (-a k) - 1) / (-a k * P k)
  field_simp [ha0 k, Real.pi_ne_zero]
  ring

/-- Volume of the standard `n`-simplex (`paper2.tex:587`):
`volume.real (TauCeti.fullSimplex n) = (n ! : ℝ)⁻¹` for all `n : ℕ`. -/
theorem volume_real_fullSimplex (n : ℕ) :
    volume.real (TauCeti.fullSimplex n) = (n ! : ℝ)⁻¹ := by
  rw [← simplexLaplace_zero]
  induction n with
  | zero =>
    rw [simplexLaplace_apply, Nat.factorial_zero, Nat.cast_one, inv_one]
    have huniv : TauCeti.fullSimplex 0 = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ i.elim0, by simp⟩
    rw [huniv, setIntegral_univ]
    have hsum : ∀ x : EuclideanSpace ℝ (Fin 0),
        Real.exp (-(∑ i : Fin 0, (0 : Fin 0 → ℝ) i * x i)) = 1 := fun x ↦ by simp
    simp_rw [hsum, integral_const, smul_eq_mul, mul_one, volume_euclideanSpace_eq_dirac]
    simp
  | succ n ih =>
    rw [simplexLaplace_apply, integral_fullSimplex_eq_coordinateSimplex]
    have hint : IntegrableOn (fun y : Fin (n + 1) → ℝ ↦
        Real.exp (-(∑ i : Fin (n + 1), (0 : Fin (n + 1) → ℝ) i * y i)))
        (TauCeti.coordinateSimplex (Fin (n + 1))) :=
      integrableOn_coordinateSimplex_continuous (by fun_prop)
    have hsimp : (∫ y in TauCeti.coordinateSimplex (Fin (n + 1)),
        Real.exp (-(∑ i : Fin (n + 1), (0 : Fin (n + 1) → ℝ) i * y i))) =
        ∫ y in TauCeti.coordinateSimplex (Fin (n + 1)), (1 : ℝ) :=
      setIntegral_congr_fun (measurableSet_coordinateSimplex (n + 1)) fun _ _ ↦ by simp
    have hint1 : IntegrableOn (fun _ : Fin (n + 1) → ℝ ↦ (1 : ℝ))
        (TauCeti.coordinateSimplex (Fin (n + 1))) :=
      hint.congr_fun (fun _ _ ↦ by simp) (measurableSet_coordinateSimplex (n + 1))
    rw [hsimp, integral_coordinateSimplex_succ n _ hint1]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hfubini : (∫ w in TauCeti.coordinateSimplex (Fin n), 1 - ∑ k : Fin n, w k) =
        (∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ n) *
          (volume.real (TauCeti.coordinateSimplex (Fin n))) := by
      have hS_fin : volume (TauCeti.coordinateSimplex (Fin n)) < ⊤ := by
        rw [volume_coordinateSimplex_eq]
        exact (TauCeti.isCompact_fullSimplex n).measure_lt_top
      have : IsFiniteMeasure (volume.restrict (TauCeti.coordinateSimplex (Fin n))) :=
        ⟨by simp [hS_fin]⟩
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      let ind : (Fin n → ℝ) → ℝ → ℝ := fun w t ↦
        if ∑ k : Fin n, w k + t ≤ 1 then 1 else 0
      have hind_int : Integrable (Function.uncurry ind)
          ((volume.restrict (TauCeti.coordinateSimplex (Fin n))).prod
            (volume.restrict (Ioo (0 : ℝ) 1))) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun p ↦ ?_)
        · exact Measurable.aestronglyMeasurable
            (measurable_const.ite (measurableSet_le (by fun_prop) measurable_const)
              measurable_const)
        · dsimp only [Function.uncurry, ind]; split_ifs <;> norm_num
      have hswap := integral_integral_swap hind_int
      have hL : ∫ w in TauCeti.coordinateSimplex (Fin n), ∫ t in Ioo (0 : ℝ) 1, ind w t =
          ∫ w in TauCeti.coordinateSimplex (Fin n), 1 - ∑ k : Fin n, w k := by
        refine setIntegral_congr_fun (measurableSet_coordinateSimplex n) fun w hw ↦ ?_
        have hw' := (TauCeti.mem_coordinateSimplex (Fin n) w).mp hw
        have hw0 : 0 ≤ 1 - ∑ k : Fin n, w k := sub_nonneg.mpr hw'.2
        have hle1 : 1 - ∑ k : Fin n, w k ≤ 1 := by
          have hs : 0 ≤ ∑ k : Fin n, w k := Finset.sum_nonneg fun k _ ↦ hw'.1 k
          linarith
        have heq_t : EqOn (ind w) ((Iic (1 - ∑ k : Fin n, w k)).indicator (fun _ ↦ (1 : ℝ)))
            (Ioc (0 : ℝ) 1) := fun t _ ↦ by
          dsimp [ind, indicator, mem_Iic]
          by_cases ht : t ≤ 1 - ∑ k : Fin n, w k
          · simp [ht, show ∑ k : Fin n, w k + t ≤ 1 by linarith]
          · simp [ht, show ¬ (∑ k : Fin n, w k + t ≤ 1) by linarith]
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioc heq_t,
          setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hle1,
          setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hw0, sub_zero]
      have hR : ∫ t in Ioo (0 : ℝ) 1, ∫ w in TauCeti.coordinateSimplex (Fin n), ind w t =
          (∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ n) *
            volume.real (TauCeti.coordinateSimplex (Fin n)) := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
        have hslice : EqOn (fun w ↦ ind w t)
            (((1 - t) • TauCeti.coordinateSimplex (Fin n)).indicator (fun _ ↦ (1 : ℝ)))
            (TauCeti.coordinateSimplex (Fin n)) := fun w hw ↦ by
          have hw' := (TauCeti.mem_coordinateSimplex (Fin n) w).mp hw
          dsimp [ind, indicator]
          have hmem : w ∈ (1 - t) • TauCeti.coordinateSimplex (Fin n) ↔
              ∑ k : Fin n, w k + t ≤ 1 := by
            rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht1.ne']
            simp only [TauCeti.mem_coordinateSimplex, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]
            constructor
            · rintro ⟨_, hs⟩
              have hle : ∑ k : Fin n, w k ≤ 1 - t := by
                rwa [inv_mul_le_one₀ ht1] at hs
              linarith
            · intro hs
              refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr ht1.le) (hw'.1 k), ?_⟩
              rw [inv_mul_le_one₀ ht1]
              linarith
          by_cases hs : ∑ k : Fin n, w k + t ≤ 1
          · simp [hs, hmem.mpr hs]
          · have hnot : w ∉ (1 - t) • TauCeti.coordinateSimplex (Fin n) := fun hc ↦
              hs (hmem.mp hc)
            simp [hs, hnot]
        have hsub_set : (1 - t) • TauCeti.coordinateSimplex (Fin n) ⊆
            TauCeti.coordinateSimplex (Fin n) := by
          rintro _ ⟨z, hz, rfl⟩
          have hz' := (TauCeti.mem_coordinateSimplex (Fin n) z).mp hz
          rw [TauCeti.mem_coordinateSimplex]
          refine ⟨fun k ↦ mul_nonneg ht1.le (hz'.1 k), ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          calc (1 - t) * ∑ k : Fin n, z k ≤ (1 - t) * 1 :=
                mul_le_mul_of_nonneg_left hz'.2 ht1.le
            _ ≤ 1 := by linarith [ht.1]
        rw [setIntegral_congr_fun (measurableSet_coordinateSimplex n) hslice,
          setIntegral_indicator ((measurableSet_coordinateSimplex n).const_smul₀ (1 - t)),
          inter_eq_self_of_subset_right hsub_set, setIntegral_const, smul_eq_mul, mul_one]
        have hvol_smul : volume ((1 - t) • TauCeti.coordinateSimplex (Fin n)) =
            ENNReal.ofReal ((1 - t) ^ n) * volume (TauCeti.coordinateSimplex (Fin n)) := by
          simpa [Module.finrank_pi, Fintype.card_fin] using
            MeasureTheory.Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ)) ht1.le
              (TauCeti.coordinateSimplex (Fin n))
        rw [Measure.real, hvol_smul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg ht1.le n)]
        rfl
      rw [← hL, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← hR, hswap]
    have hbeta : ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) ((1 - t) ^ n) t := by
        intro t _
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        have hpow := hd1.pow (n + 1)
        convert (hpow.div_const ((n + 1 : ℕ) : ℝ)).neg using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hn]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).intervalIntegrable 0 1)]
      simp [one_div]
    have hvol_eq : volume.real (TauCeti.coordinateSimplex (Fin n)) =
        volume.real (TauCeti.fullSimplex n) := by
      rw [Measure.real, Measure.real, volume_coordinateSimplex_eq]
    have hih : volume.real (TauCeti.fullSimplex n) = (n ! : ℝ)⁻¹ := by
      rw [← ih, simplexLaplace_zero]
    rw [hfubini, hbeta, hvol_eq, hih, Nat.factorial_succ, Nat.cast_mul, mul_inv]

/-- Equivalence with `TauCeti.simplexVolume n 1 = (n ! : ℝ)⁻¹` (`paper2.tex:587`). -/
theorem simplexVolume_one_eq_inv_factorial (n : ℕ) :
    TauCeti.simplexVolume n 1 = (n ! : ℝ)⁻¹ := by
  rw [TauCeti.simplexVolume_def]
  have hset : Icc (0 : Fin n → ℝ) 1 ∩ {x | ∑ j : Fin n, x j ≤ 1} =
      TauCeti.coordinateSimplex (Fin n) := by
    ext x
    simp only [mem_inter_iff, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Set.mem_ofPred_eq,
      TauCeti.mem_coordinateSimplex]
    constructor
    · rintro ⟨⟨h0, _⟩, hs⟩; exact ⟨h0, hs⟩
    · rintro ⟨h0, hs⟩
      refine ⟨⟨h0, fun i ↦ ?_⟩, hs⟩
      exact (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hs
  rw [hset, Measure.real, volume_coordinateSimplex_eq, ← Measure.real, volume_real_fullSimplex]

/-- `a → 0` limit recovers the simplex volume `1 / n!` (`paper2.tex:587, 688`). -/
theorem tendsto_simplexLaplace_nhds_zero (n : ℕ) :
    Tendsto (simplexLaplace n) (𝓝 0) (𝓝 ((n ! : ℝ)⁻¹)) := by
  rw [← volume_real_fullSimplex n, ← simplexLaplace_zero n]
  have hcont : Continuous (simplexLaplace n) := by
    rw [continuous_iff_continuousAt]
    intro a₀
    let R : ℝ := ‖a₀‖ + 1
    have hbd : ∀ x ∈ TauCeti.fullSimplex n, ∀ i : Fin n, |x i| ≤ 1 := fun x hx i ↦ by
      have hx' := TauCeti.mem_fullSimplex_iff.mp hx
      rw [abs_of_nonneg (hx'.1 i)]
      exact (Finset.single_le_sum (fun j _ ↦ hx'.1 j) (Finset.mem_univ i)).trans hx'.2
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp ((n : ℝ) * R)) ?_ ?_
      (integrableOn_const (hs := (TauCeti.isCompact_fullSimplex n).measure_lt_top.ne)) ?_
    · filter_upwards with a
      exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(∑ i : Fin n, a i * x i))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
      filter_upwards [ae_restrict_mem (TauCeti.isCompact_fullSimplex n).measurableSet] with x hx
      have ha_norm : ‖a‖ ≤ R := by
        have hdist : ‖a - a₀‖ < 1 := by simpa [dist_eq_norm] using ha
        calc ‖a‖ = ‖(a - a₀) + a₀‖ := by simp
          _ ≤ ‖a - a₀‖ + ‖a₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖a₀‖ := by linarith
          _ = R := add_comm _ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
      calc |∑ i : Fin n, a i * x i|
          ≤ ∑ i : Fin n, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, R := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            have hai : |a i| ≤ R := (norm_le_pi_norm a i).trans ha_norm
            exact mul_le_mul hai (hbd x hx i) (abs_nonneg _) (by positivity) |>.trans_eq (mul_one _)
        _ = (n : ℝ) * R := by simp
    · filter_upwards with x
      exact (by fun_prop : Continuous fun a : Fin n → ℝ ↦
        Real.exp (-(∑ i : Fin n, a i * x i))).tendsto a₀
  exact hcont.tendsto 0

end ArbitraryDim

end Papers.arxiv_2505_22896
