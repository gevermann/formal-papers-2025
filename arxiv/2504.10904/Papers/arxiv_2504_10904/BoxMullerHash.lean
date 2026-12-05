module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.Defs
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
import Papers.arxiv_2504_10904.HermitePolynomials
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Density
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box–Muller Transform and Bounded-Independence Trinomial Hash Gaussian Generator

Formalizes the Box–Muller transform (`discrete.tex:225-232`) and its explicit discrete
approximation via `Cslib.Probability.trinomialPolyHash` (`discrete.tex:256-286`), coupled to
exact `m`-moment-matching standard Gaussian vectors:

* `unitUniform`: Lebesgue measure restricted to `(0, 1)`.
* `boxMuller`, `boxMuller2`: Box–Muller transform `(u, v) ↦ √(-2 log u) cos(2π v)` and its
  2D pair, with `boxMuller_map_unitUniform` proving exact standard Gaussian law via polar
  coordinates (`lintegral_comp_polarCoord_symm`) and 1D change of variables.
* `abs_boxMuller_sub_le`: explicit discretization error `|BM(u, v) - BM(u', v')| ≤ 2^{-M/4}`
  whenever `|u - u'|, |v - v'| ≤ 2^{-M}/2` and `u ≥ 2^{-⌊M/3⌋}` (`M ≥ 24`).
* `BlockSeed`, `discBlock`, `contBlock`: explicit discrete Gaussian block generator backed by
  `Cslib.Probability.trinomialPolyHash` and its jittered continuous coupling.
* `isMomentMatchingGaussian_contBlock`: the jittered Box–Muller vector is an exact
  `m`-moment-matching standard Gaussian vector (`IsMomentMatchingGaussian n m`).
* `contBlock_discBlock_close`: coordinatewise `2^{-⌊M/4⌋}`-closeness with probability
  `≥ 1 - 2^{-⌊M/4⌋}`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Uniform Measure on `(0, 1)` and Box–Muller Transform -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
@[expose] noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := ⟨by
  rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num⟩

/-- 1D Box–Muller transform `√(-2 log u) cos(2π v)` (`discrete.tex:229`). -/
@[expose] noncomputable def boxMuller (u v : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log u) * Real.cos (2 * Real.pi * v)

/-- 2D Box–Muller transform `(√(-2 log u) cos(2π v), √(-2 log u) sin(2π v))`. -/
@[expose] noncomputable def boxMuller2 (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (-2 * Real.log p.1) * Real.cos (2 * Real.pi * p.2),
   Real.sqrt (-2 * Real.log p.1) * Real.sin (2 * Real.pi * p.2))

theorem measurable_boxMuller : Measurable (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) := by
  unfold boxMuller
  fun_prop

theorem measurable_boxMuller2 : Measurable boxMuller2 := by
  unfold boxMuller2
  fun_prop

/-- Angular periodicity + rescaling lemma: for any `2π`-periodic `g : ℝ → ℝ≥0∞`,
`(2π)⁻¹ ∫_{-π}^{π} g(θ) dθ = ∫_0^1 g(2π v) dv`. -/
private theorem lintegral_Ioo_neg_pi_pi_eq_unit {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) :
    ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1, g (2 * Real.pi * v) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Step 1: Split `(-π, π)` at `0` (up to `{0}` of measure 0).
  have hsplit1 : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ) =
      (∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ) + ∫⁻ θ in Set.Ioo 0 Real.pi, g θ := by
    have hae : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
        (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) := by
      have hdiff : Set.Ioo (-Real.pi) Real.pi \ (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) ⊆
          ({0} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hx
        have h1 : x ≤ 0 := by rcases hx.2.2 with h | h <;> linarith [hx.1.2]
        have h2 : 0 ≤ x := by rcases hx.2.1 with h | h <;> linarith [hx.1.1]
        exact Set.mem_singleton_iff.mpr (le_antisymm h1 h2)
      have hsub : Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi := by
        intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null hdiff (volume_singleton (a := (0 : ℝ)))
      · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1])]
  -- Step 2: Translate `(-π, 0)` by `+ 2π` to `(π, 2π)`.
  have hshift : (∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ) =
      ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), g θ := by
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun θ ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator g θ) (2 * Real.pi)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← h1]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) 0
    · have hθ' : θ + 2 * Real.pi ∈ Set.Ioo Real.pi (2 * Real.pi) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ', hper θ]
    · have hθ' : θ + 2 * Real.pi ∉ Set.Ioo Real.pi (2 * Real.pi) := fun h ↦
        hθ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']
  -- Step 3: Recombine `(0, π) ∪ (π, 2π)` as `(0, 2π)` (up to `{π}`).
  have hcombine : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ) =
      ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), g θ := by
    rw [hsplit1, hshift, add_comm]
    have hae : Set.Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume]
        (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) := by
      have hdiff : Set.Ioo (0 : ℝ) (2 * Real.pi) \
          (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) ⊆ ({Real.pi} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hx
        have h1 : x ≤ Real.pi := by rcases hx.2.2 with h | h <;> linarith [hx.1.2]
        have h2 : Real.pi ≤ x := by rcases hx.2.1 with h | h <;> linarith [hx.1.1]
        exact Set.mem_singleton_iff.mpr (le_antisymm h1 h2)
      have hsub : Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) ⊆
          Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null hdiff (volume_singleton (a := Real.pi))
      · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1])]
  rw [hcombine]
  -- Step 4: Scale `θ = (2π) * v` via `Real.map_volume_mul_left`.
  have hmap := Real.map_volume_mul_left h2pi_pos.ne'
  have hlin := lintegral_map (μ := volume)
    (f := (Set.Ioo (0 : ℝ) (2 * Real.pi)).indicator g)
    (g := fun v : ℝ ↦ 2 * Real.pi * v)
    (hg.indicator measurableSet_Ioo) (measurable_const_mul (2 * Real.pi))
  rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr h2pi_pos),
    lintegral_indicator measurableSet_Ioo] at hlin
  rw [hlin, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · have hv' : 2 * Real.pi * v ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_pos h2pi_pos hv.1, by nlinarith [hv.2]⟩
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
  · have hv' : 2 * Real.pi * v ∉ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun h ↦ by
      have h1 : 0 < v := by nlinarith [h.1]
      have h2 : v < 1 := by nlinarith [h.2]
      exact hv ⟨h1, h2⟩
    rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']

/-- Radial substitution `u = exp(-r²/2)` for the Box–Muller transform:
`∫_{r > 0} r exp(-r²/2) h(r) dr = ∫_{u ∈ (0,1)} h(√(-2 log u)) du`. -/
private theorem lintegral_radial_boxMuller (h : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * h r =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, h (Real.sqrt (-2 * Real.log u)) := by
  let phi : ℝ → ℝ := fun r ↦ Real.exp (-(r ^ 2) / 2)
  have hphi_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt phi (-r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi 0) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa [neg_div] using (hsq.neg.div_const 2)
    have h2 := (Real.hasDerivAt_exp (-(r ^ 2) / 2)).comp r h1
    rw [mul_comm (-r)]
    exact h2.hasDerivWithinAt
  have hphi_inj : Set.InjOn phi (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      have h1 := Real.exp_injective heq
      linarith
    have hr1 : 0 < r₁ := hr₁
    have hr2 : 0 < r₂ := hr₂
    nlinarith
  have hphi_img : phi '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
      have : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    · rintro ⟨hu0, hu1⟩
      have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu1
      refine ⟨Real.sqrt (-2 * Real.log u), Real.sqrt_pos.mpr (by linarith), ?_⟩
      dsimp only [phi]
      rw [Real.sq_sqrt (by linarith)]
      have heq : -(-2 * Real.log u) / 2 = Real.log u := by ring
      rw [heq, Real.exp_log hu0]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hphi_deriv hphi_inj (fun u ↦ h (Real.sqrt (-2 * Real.log u)))
  rw [hphi_img] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have habs : |-r * Real.exp (-(r ^ 2) / 2)| = r * Real.exp (-(r ^ 2) / 2) := by
    rw [abs_mul, abs_neg, abs_of_pos hr_pos, abs_of_pos (Real.exp_pos _)]
  have hinv : Real.sqrt (-2 * Real.log (phi r)) = r := by
    dsimp only [phi]
    rw [Real.log_exp]
    have heq : -2 * (-(r ^ 2) / 2) = r ^ 2 := by ring
    rw [heq, Real.sqrt_sq hr_pos.le]
  rw [habs, hinv]

/-- **2D Box–Muller theorem**: pushing `Uniform(0,1) × Uniform(0,1)` through `boxMuller2`
produces `𝒩(0, 1) × 𝒩(0, 1)`. -/
theorem boxMuller2_map_unitUniform :
    (unitUniform.prod unitUniform).map boxMuller2 =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_boxMuller2 hs]
  -- Evaluate LHS as iterated Lebesgue integral on `(0,1) × (0,1)`.
  have hlhs : (unitUniform.prod unitUniform) (boxMuller2 ⁻¹' s) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ∫⁻ v in Set.Ioo (0 : ℝ) 1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (boxMuller2 (u, v)) := by
    rw [← lintegral_indicator_one (measurable_boxMuller2 hs)]
    change ∫⁻ a : ℝ × ℝ, (boxMuller2 ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
      ∂(unitUniform.prod unitUniform) = _
    rw [lintegral_prod _ ((measurable_const.indicator (measurable_boxMuller2 hs)).aemeasurable)]
    refine lintegral_congr fun u ↦ lintegral_congr fun v ↦ ?_
    by_cases h : boxMuller2 (u, v) ∈ s <;> simp [h]
  -- Evaluate RHS via `gaussianPDF` and polar coordinates.
  have hrhs : ((gaussianReal 0 1).prod (gaussianReal 0 1)) s =
      ∫⁻ q : ℝ × ℝ, s.indicator
        (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q := by
    rw [Measure.prod_apply hs]
    have hinner : ∀ x : ℝ, (gaussianReal 0 1) (Prod.mk x ⁻¹' s) =
        ∫⁻ y : ℝ, s.indicator (fun q ↦ gaussianPDF 0 1 q.2) (x, y) := fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_indicator (measurable_prodMk_left hs)]
      refine lintegral_congr fun y ↦ ?_
      by_cases h : (x, y) ∈ s <;> simp [h]
    simp_rw [hinner]
    have hmeas_y : Measurable (fun x : ℝ ↦
        ∫⁻ y : ℝ, s.indicator (fun q : ℝ × ℝ ↦ gaussianPDF 0 1 q.2) (x, y)) :=
      (((measurable_gaussianPDF 0 1).comp measurable_snd).indicator hs).lintegral_prod_right'
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas_y]
    have hpdf_mul : ∀ x y : ℝ, gaussianPDF 0 1 x * gaussianPDF 0 1 y =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := fun x y ↦ by
      rw [gaussianPDF_def]
      dsimp only
      rw [gaussianPDFReal_def]
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)) := by ring
        _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
            rw [hsq, ← Real.exp_add]; congr 2; ring
    have hmeas_ind : Measurable (fun q : ℝ × ℝ ↦
        s.indicator (fun q ↦ ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hs
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    have hmeas_gx : Measurable (fun y : ℝ ↦
        s.indicator (fun q : ℝ × ℝ ↦ gaussianPDF 0 1 q.2) (x, y)) :=
      (((measurable_gaussianPDF 0 1).comp measurable_snd).indicator hs).comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hmeas_gx]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : (x, y) ∈ s
    · simp only [Set.indicator_of_mem h]; exact hpdf_mul x y
    · simp [h]
  rw [hlhs, hrhs, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      from Measure.prod_restrict _ _ |>.symm]
  have hmeas_pol : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • s.indicator
        (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
        (polarCoord.symm p)) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦
        s.indicator (fun q ↦ ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hs
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (h1.comp continuous_polarCoord_symm.measurable)
  rw [lintegral_prod _ hmeas_pol.aemeasurable]
  have hstep1 : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r • s.indicator
          (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
          (polarCoord.symm (r, θ))) =
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hpt : ∀ θ : ℝ,
        ENNReal.ofReal r • s.indicator
          (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
          (polarCoord.symm (r, θ)) =
        (ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ) := fun θ ↦ by
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      change ENNReal.ofReal r * s.indicator _ (r * Real.cos θ, r * Real.sin θ) = _
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ s
      · simp only [Set.indicator_of_mem hmem, mul_one, hsq]
        rw [← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · simp [hmem]
    simp_rw [hpt]
    have hmeas_g : Measurable (fun θ : ℝ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) :=
      (measurable_const.indicator hs).comp
        ((measurable_const.mul Real.continuous_cos.measurable).prodMk
          (measurable_const.mul Real.continuous_sin.measurable))
    rw [lintegral_const_mul _ hmeas_g, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  have hstep2 : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ) =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (r * Real.cos (2 * Real.pi * v), r * Real.sin (2 * Real.pi * v)) := by
    intro r _
    refine lintegral_Ioo_neg_pi_pi_eq_unit ?_ ?_
    · exact (measurable_const.indicator hs).comp
        ((measurable_const.mul Real.continuous_cos.measurable).prodMk
          (measurable_const.mul Real.continuous_sin.measurable))
    · intro θ; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hstep3 : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
          (∫⁻ v in Set.Ioo (0 : ℝ) 1,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (r * Real.cos (2 * Real.pi * v), r * Real.sin (2 * Real.pi * v))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hstep2 r hr]
  rw [hstep3, lintegral_radial_boxMuller]
  rfl

/-- **1D Box–Muller theorem**: for independent `u, v ~ Uniform(0, 1)`,
`boxMuller u v = √(-2 log u) cos(2π v)` has exact law `𝒩(0, 1)`. -/
theorem boxMuller_map_unitUniform :
    (unitUniform.prod unitUniform).map (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) =
      gaussianReal 0 1 := by
  have hcomp : (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) = Prod.fst ∘ boxMuller2 := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_boxMuller2, boxMuller2_map_unitUniform,
    Measure.map_fst_prod, measure_univ, one_smul]

/-! ### 2. Grid Rounding, Uniform Jitter Coupling, and Discretization Error -/

/-- Continuous uniform point in `(0, 1)` reconstructed from an `M`-bit grid index `k` and
jitter `η ∈ (0, 1)`. -/
@[expose] noncomputable def unifOfGrid (M : ℕ) (k : Fin (2 ^ M)) (η : ℝ) : ℝ :=
  ((k.val : ℝ) + η) / (2 : ℝ) ^ M

/-- Discrete midpoint representative of bucket `k : Fin (2 ^ M)` in `(0, 1)`. -/
@[expose] noncomputable def gridPoint (M : ℕ) (k : Fin (2 ^ M)) : ℝ :=
  ((k.val : ℝ) + 1 / 2) / (2 : ℝ) ^ M

/-- Uniform probability measure on any finite discrete measurable space `α`. -/
@[expose] noncomputable def unifFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

/-- Expansion of `unifFinMeasure α` as normalized counting measure. -/
theorem unifFinMeasure_eq_smul (α : Type*) [Fintype α] [MeasurableSpace α] :
    unifFinMeasure α = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := rfl

instance instIsProbabilityMeasureUnifFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (unifFinMeasure α) := ⟨by
  rw [unifFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  have hne0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)⟩

theorem unifOfGrid_mem_Ioo {M : ℕ} (k : Fin (2 ^ M)) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    unifOfGrid M k η ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold unifOfGrid
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  refine ⟨div_pos (by linarith [hη.1, Nat.cast_nonneg (α := ℝ) k.val]) h2pos, ?_⟩
  rw [div_lt_one h2pos]
  have hk : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ M := by
    have : k.val + 1 ≤ 2 ^ M := k.isLt
    exact_mod_cast this
  linarith [hη.2]

theorem gridPoint_mem_Ioo {M : ℕ} (k : Fin (2 ^ M)) :
    gridPoint M k ∈ Set.Ioo (0 : ℝ) 1 :=
  unifOfGrid_mem_Ioo k ⟨by norm_num, by norm_num⟩

theorem abs_gridPoint_sub_unifOfGrid {M : ℕ} (k : Fin (2 ^ M)) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    |gridPoint M k - unifOfGrid M k η| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
  unfold gridPoint unifOfGrid
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), div_eq_mul_inv]
  have hsub : ((k.val : ℝ) + 1 / 2) - ((k.val : ℝ) + η) = 1 / 2 - η := by ring
  rw [hsub]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_le]; constructor <;> linarith [hη.1, hη.2]

/-- A uniformly random `M`-bit grid index plus independent `Uniform(0, 1)` jitter produces an
exact `Uniform(0, 1)` random variable. -/
theorem unifOfGrid_map_eq_unitUniform (M : ℕ) :
    ((unifFinMeasure (Fin (2 ^ M))).prod unitUniform).map
        (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) = unitUniform := by
  have hmeas : Measurable (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) := by
    unfold unifOfGrid
    refine Measurable.div_const ?_ _
    exact (measurable_of_finite (fun k : Fin (2 ^ M) ↦ (k.val : ℝ)) |>.comp measurable_fst).add
      measurable_snd
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  -- Sum over `k : Fin (2 ^ M)` via `unifFinMeasure`.
  have hsum : ∀ f : Fin (2 ^ M) → ℝ≥0∞,
      ∫⁻ k, f k ∂unifFinMeasure (Fin (2 ^ M)) =
        ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin (2 ^ M), f k := fun f ↦ by
    rw [unifFinMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype,
      Fintype.card_fin]
  rw [hsum]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  -- Each bucket `k` contributes `2^M * volume (s ∩ Ioo (k/2^M) ((k+1)/2^M))`.
  have hbucket : ∀ k : Fin (2 ^ M),
      ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ *
        unitUniform (Prod.mk k ⁻¹' ((fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) ⁻¹' s)) =
      volume (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) := by
    intro k
    let phi : ℝ → ℝ := fun η ↦ ((2 : ℝ) ^ M)⁻¹ * (η + (k.val : ℝ))
    have hpre : Prod.mk k ⁻¹' ((fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) ⁻¹' s) =
        phi ⁻¹' s := by
      ext η; simp [phi, unifOfGrid, div_eq_inv_mul, add_comm]
    rw [hpre, unitUniform, Measure.restrict_apply (by
      have hm : Measurable phi := measurable_const.mul (measurable_id.add measurable_const)
      exact hm hs)]
    have hmap_add : Measure.map (fun η : ℝ ↦ η + (k.val : ℝ)) volume = volume :=
      (measurePreserving_add_right volume (k.val : ℝ)).map_eq
    have hmap_phi : Measure.map phi volume = ENNReal.ofReal ((2 : ℝ) ^ M) • volume := by
      have hcomp : phi = (fun x : ℝ ↦ ((2 : ℝ) ^ M)⁻¹ * x) ∘ (fun η : ℝ ↦ η + (k.val : ℝ)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
        hmap_add, Real.map_volume_mul_left (inv_ne_zero h2pos.ne'), inv_inv, abs_of_pos h2pos]
    have himg : phi ⁻¹' (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M)
        (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) = phi ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 := by
      ext η
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, phi]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · rw [div_eq_inv_mul] at h2
          have := (mul_lt_mul_iff_right₀ (inv_pos.mpr h2pos)).mp h2
          linarith
        · rw [div_eq_inv_mul] at h3
          have := (mul_lt_mul_iff_right₀ (inv_pos.mpr h2pos)).mp h3
          linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
        · rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
    have hmphi : Measurable phi := measurable_const.mul (measurable_id.add measurable_const)
    have h1 := congrArg (fun m : Measure ℝ ↦ m (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M)
      (((k.val : ℝ) + 1) / (2 : ℝ) ^ M))) hmap_phi
    rw [Measure.map_apply hmphi (hs.inter measurableSet_Ioo), himg,
      smul_apply, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, show ((2 ^ M : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ M) by
      rw [ENNReal.ofReal_pow zero_le_two]; norm_cast,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  rw [Finset.mul_sum]
  simp_rw [hbucket]
  -- Disjoint union of the `2^M` open subintervals equals `(0, 1)` up to finite grid points!
  have hdisj : ∀ k₁ k₂ : Fin (2 ^ M), k₁ ≠ k₂ →
      Disjoint (s ∩ Set.Ioo ((k₁.val : ℝ) / (2 : ℝ) ^ M) (((k₁.val : ℝ) + 1) / (2 : ℝ) ^ M))
        (s ∩ Set.Ioo ((k₂.val : ℝ) / (2 : ℝ) ^ M) (((k₂.val : ℝ) + 1) / (2 : ℝ) ^ M)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hne' : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hk : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
      have hdiv : ((k₁.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ (k₂.val : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk h2pos.le
      linarith [hx1.2.2, hx2.2.1]
    · have hk : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
      have hdiv : ((k₂.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ (k₁.val : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk h2pos.le
      linarith [hx2.2.2, hx1.2.1]
  rw [← measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)
    (fun k _ ↦ hs.inter measurableSet_Ioo)]
  rw [unitUniform, Measure.restrict_apply hs]
  refine measure_congr ?_
  have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ M))),
      s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) ⊆
      s ∩ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff,
      Set.mem_Ioo] at hx ⊢
    rcases hx with ⟨k, hxs, h1, h2⟩
    refine ⟨hxs, lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) h2pos.le) h1, ?_⟩
    have hk : ((k.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ 1 := by
      rw [div_le_one h2pos]
      have : k.val + 1 ≤ 2 ^ M := k.isLt
      exact_mod_cast this
    linarith
  have hdiff_sub : (s ∩ Set.Ioo (0 : ℝ) 1) \
      (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ M))),
        s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) ⊆
      (Finset.univ.image fun k : Fin (2 ^ M) ↦ (k.val : ℝ) / (2 : ℝ) ^ M : Set ℝ) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, not_exists, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hx ⊢
    set m : ℕ := Nat.floor (x * (2 : ℝ) ^ M)
    have hx0 : 0 ≤ x := hx.1.2.1.le
    have hm_lt : m < 2 ^ M := by
      have h1 : x * (2 : ℝ) ^ M < (2 : ℝ) ^ M := by
        simpa using mul_lt_mul_of_pos_right hx.1.2.2 h2pos
      have h2 : (m : ℝ) ≤ x * (2 : ℝ) ^ M := Nat.floor_le (by positivity)
      have h3 : (m : ℝ) < ((2 ^ M : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hm_le : (m : ℝ) / (2 : ℝ) ^ M ≤ x := by
      rw [div_le_iff₀ h2pos]; exact Nat.floor_le (by positivity)
    have hm_gt : x < ((m : ℝ) + 1) / (2 : ℝ) ^ M := by
      rw [lt_div_iff₀ h2pos]; exact Nat.lt_floor_add_one _
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    by_contra hne
    have hlt : (m : ℝ) / (2 : ℝ) ^ M < x := lt_of_le_of_ne hm_le hne
    exact hx.2 ⟨m, hm_lt⟩ ⟨hx.1.1, hlt, hm_gt⟩
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  · exact measure_mono_null hdiff_sub ((Finset.finite_toSet _).measure_zero volume)

/-- Elementary `√`-Lipschitz inequality: `|√a - √b| ≤ √|a - b|` for all `a, b ≥ 0`. -/
private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    rw [sq_abs]
    have h1 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have h2 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
      rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    calc (Real.sqrt a - Real.sqrt b) ^ 2
        = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by rw [← sq_abs, sq]
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      _ = |a - b| := by rw [h1]
  calc |Real.sqrt a - Real.sqrt b| = Real.sqrt (|Real.sqrt a - Real.sqrt b| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt |a - b| := Real.sqrt_le_sqrt hsq

/-- Elementary bound `|log x - log y| ≤ |x - y| / min x y` for `x, y > 0`. -/
private theorem abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy)), neg_sub,
        ← Real.log_div hy.ne' hx.ne']
    calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
      _ = (y - x) / x := by field_simp [hx.ne']
  · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)), ← Real.log_div hx.ne' hy.ne']
    calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      _ = (x - y) / y := by field_simp [hy.ne']

/-- Explicit discretization error for the Box–Muller transform: if `M ≥ 24`,
`u, u' ∈ (0, 1)`, `|u - u'| ≤ (1/2) 2^{-M}`, `|v - v'| ≤ (1/2) 2^{-M}`, and
`u ≥ 2^{-⌊M/3⌋}`, then `|boxMuller u' v' - boxMuller u v| ≤ 2^{-⌊M/4⌋}`. -/
theorem abs_boxMuller_sub_le {M : ℕ} (hM : 24 ≤ M) {u u' v v' : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu' : u' ∈ Set.Ioo (0 : ℝ) 1)
    (hdu : |u' - u| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹)
    (hdv : |v' - v| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹)
    (hu_lo : ((2 : ℝ) ^ (M / 3))⁻¹ ≤ u) :
    |boxMuller u' v' - boxMuller u v| ≤ ((2 : ℝ) ^ (M / 4))⁻¹ := by
  set u_min : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹
  have humin_pos : 0 < u_min := by positivity
  have h2M_ge : (2 : ℝ) ^ (M / 3) ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self M 3)
  have hmin_ge : u_min ≤ min u' u := by
    have hinv_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ (M / 3))⁻¹ := by positivity
    refine le_min ?_ (by dsimp only [u_min]; linarith)
    have hinv_le : ((2 : ℝ) ^ M)⁻¹ ≤ ((2 : ℝ) ^ (M / 3))⁻¹ :=
      inv_anti₀ (by positivity) h2M_ge
    have hdiff := (abs_le.mp hdu).1
    dsimp only [u_min]; linarith
  have hlog_nn : 0 ≤ -2 * Real.log u := by
    have : Real.log u < 0 := Real.log_neg hu.1 hu.2
    linarith
  have hlog'_nn : 0 ≤ -2 * Real.log u' := by
    have : Real.log u' < 0 := Real.log_neg hu'.1 hu'.2
    linarith
  -- Bound 1: `|√(-2 log u') - √(-2 log u)| ≤ √2 * (2^(M/3))⁻¹`
  have hrad_diff : |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| ≤
      Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    have hstep1 := abs_sqrt_sub_sqrt_le hlog'_nn hlog_nn
    have hdiff_eq : |-2 * Real.log u' - -2 * Real.log u| = 2 * |Real.log u' - Real.log u| := by
      rw [show -2 * Real.log u' - -2 * Real.log u = (-2) * (Real.log u' - Real.log u) by ring,
        abs_mul]
      norm_num
    have hlog_bd : 2 * |Real.log u' - Real.log u| ≤ 2 * ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2 := by
      have h1 := abs_log_sub_log_le hu'.1 hu.1
      have h2 : |u' - u| / min u' u ≤ ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) / u_min := by
        exact div_le_div₀ (by positivity) hdu humin_pos hmin_ge
      have h3 : ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) / u_min =
          ((2 : ℝ) ^ (M / 3)) / ((2 : ℝ) ^ M) := by
        dsimp only [u_min]; field_simp
      have h3m : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
      have hpow : (2 : ℝ) ^ (3 * (M / 3)) ≤ (2 : ℝ) ^ M :=
        pow_le_pow_right₀ (by norm_num) h3m
      have hdiv_le : (2 : ℝ) ^ (M / 3) / (2 : ℝ) ^ M ≤ ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2 := by
        rw [inv_pow, div_le_iff₀ (by positivity)]
        have h1 : (2 : ℝ) ^ (M / 3) =
            (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ (3 * (M / 3)) := by
          rw [show 3 * (M / 3) = M / 3 + (M / 3 + M / 3) by omega, pow_add, pow_add]
          field_simp
        calc (2 : ℝ) ^ (M / 3)
            = (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ (3 * (M / 3)) := h1
          _ ≤ (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (sq_nonneg _))
      linarith
    calc |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)|
        ≤ Real.sqrt (2 * |Real.log u' - Real.log u|) := by rw [← hdiff_eq]; exact hstep1
      _ ≤ Real.sqrt (2 * ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2) := Real.sqrt_le_sqrt hlog_bd
      _ = Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
  -- Bound 2: `√(-2 log u') * |cos(2π v') - cos(2π v)| ≤ (1/2) * (2^(M/3))⁻¹`
  have hang_diff : Real.sqrt (-2 * Real.log u') *
      |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    have hcos : |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| ≤
        Real.pi * ((2 : ℝ) ^ M)⁻¹ := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * v') (2 * Real.pi * v)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      have h2pi : |2 * Real.pi * v' - 2 * Real.pi * v| = 2 * Real.pi * |v' - v| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [h2pi] at hlip
      calc |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)|
          ≤ 2 * Real.pi * |v' - v| := hlip
        _ ≤ 2 * Real.pi * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by gcongr
        _ = Real.pi * ((2 : ℝ) ^ M)⁻¹ := by ring
    have hrad_ub : Real.sqrt (-2 * Real.log u') ≤ (M : ℝ) := by
      have hu'_ge : u_min ≤ u' := hmin_ge.trans (min_le_left _ _)
      have hlog_le : -2 * Real.log u' ≤ (M : ℝ) ^ 2 := by
        have h1 : Real.log u_min ≤ Real.log u' := Real.log_le_log humin_pos hu'_ge
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact (Real.log_le_log zero_lt_two this).trans_eq (Real.log_exp 1)
        have humin_log : -Real.log u_min ≤ (1 + (M / 3 : ℕ)) * Real.log 2 := by
          dsimp only [u_min]
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow,
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
          linarith
        have hM_ge : (24 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hM3_le : ((M / 3 : ℕ) : ℝ) ≤ (M : ℝ) / 3 := by
          have : (M / 3) * 3 ≤ M := Nat.div_mul_le_self M 3
          have : ((M / 3 : ℕ) : ℝ) * 3 ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have hprod : (1 + ((M / 3 : ℕ) : ℝ)) * Real.log 2 ≤ 1 + (M : ℝ) / 3 := by
          have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
          calc (1 + ((M / 3 : ℕ) : ℝ)) * Real.log 2
              ≤ (1 + (M : ℝ) / 3) * 1 := by gcongr
            _ = 1 + (M : ℝ) / 3 := mul_one _
        have hM_sq : 2 * (1 + (M : ℝ) / 3) ≤ (M : ℝ) ^ 2 := by
          have hsq1 : (24 : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hM_ge (by positivity)
          linarith
        linarith
      calc Real.sqrt (-2 * Real.log u') ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt hlog_le
        _ = (M : ℝ) := Real.sqrt_sq (Nat.cast_nonneg M)
    -- Show `8 * M ≤ 2^(2 * M / 3)` (so `π * M * 2^(-M) ≤ (1/2) * 2^(-M/3)`).
    have hpow_M : 8 * (M : ℝ) ≤ (2 : ℝ) ^ (M - M / 3) := by
      have hnat : ∀ k : ℕ, 16 ≤ k → 12 * k ≤ 2 ^ k := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [show 16 + (j + 1) = (16 + j) + 1 by omega, pow_succ]
          omega
      have hge16 : 16 ≤ M - M / 3 := by omega
      have h1 := hnat (M - M / 3) hge16
      have h2 : 8 * M ≤ 12 * (M - M / 3) := by omega
      exact_mod_cast (h2.trans h1)
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc Real.sqrt (-2 * Real.log u') *
          |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)|
        ≤ (M : ℝ) * (Real.pi * ((2 : ℝ) ^ M)⁻¹) :=
          mul_le_mul hrad_ub hcos (abs_nonneg _) (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (4 * ((2 : ℝ) ^ M)⁻¹) := by gcongr
      _ = (8 * (M : ℝ)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by ring
      _ ≤ (2 : ℝ) ^ (M - M / 3) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by gcongr
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
          have hadd : (2 : ℝ) ^ (M - M / 3) * (2 : ℝ) ^ (M / 3) = (2 : ℝ) ^ M := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self M 3)]
          rw [← hadd, mul_inv]
          have hrew : (2 : ℝ) ^ (M - M / 3) *
              ((1 / 2 : ℝ) * (((2 : ℝ) ^ (M - M / 3))⁻¹ * ((2 : ℝ) ^ (M / 3))⁻¹)) =
              ((2 : ℝ) ^ (M - M / 3) * ((2 : ℝ) ^ (M - M / 3))⁻¹) *
                ((1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹) := by ring
          rw [hrew, mul_inv_cancel₀ (by positivity), one_mul]
  -- Combine Bound 1 + Bound 2 and note `2 * 2^(-M/3) ≤ 2^(-M/4)` for `M ≥ 24` (`M/3 - M/4 ≥ 2`)!
  have htri : |boxMuller u' v' - boxMuller u v| ≤
      |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| * |Real.cos (2 * Real.pi * v)| +
      Real.sqrt (-2 * Real.log u') *
        |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| := by
    unfold boxMuller
    have hdecomp : Real.sqrt (-2 * Real.log u') * Real.cos (2 * Real.pi * v') -
        Real.sqrt (-2 * Real.log u) * Real.cos (2 * Real.pi * v) =
        (Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)) * Real.cos (2 * Real.pi * v) +
        Real.sqrt (-2 * Real.log u') *
          (Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)) := by ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcomb : |boxMuller u' v' - boxMuller u v| ≤ 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    calc |boxMuller u' v' - boxMuller u v|
        ≤ |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| * 1 +
            Real.sqrt (-2 * Real.log u') *
              |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| :=
            htri.trans (by gcongr; exact Real.abs_cos_le_one _)
      _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ + (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
            rw [mul_one]; exact add_le_add hrad_diff hang_diff
      _ ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ + (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by gcongr
      _ = 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by ring
  refine hcomb.trans ?_
  have hgap : M / 4 + 1 ≤ M / 3 := by omega
  have hpow : (2 : ℝ) ^ (M / 4 + 1) ≤ (2 : ℝ) ^ (M / 3) := pow_le_pow_right₀ (by norm_num) hgap
  rw [pow_succ'] at hpow
  rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### 3. Explicit Trinomial Hash Block Generator & `m`-Moment-Matching Coupling -/

/-- Index of the `u`-coordinate for Gaussian component `j : Fin n` inside `Fin (2 * n)`. -/
@[expose] def uIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩

/-- Index of the `v`-coordinate for Gaussian component `j : Fin n` inside `Fin (2 * n)`. -/
@[expose] def vIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩

theorem uIdx_injective (n : ℕ) : Function.Injective (uIdx (n := n)) := fun j₁ j₂ h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [uIdx] at this; omega

theorem vIdx_injective (n : ℕ) : Function.Injective (vIdx (n := n)) := fun j₁ j₂ h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; dsimp [vIdx] at this; omega

theorem uIdx_ne_vIdx {n : ℕ} (j₁ j₂ : Fin n) : uIdx j₁ ≠ vIdx j₂ := fun h ↦ by
  have := congrArg Fin.val h; dsimp [uIdx, vIdx] at this; omega

/-- Seed type for a single `m`-moment-matching Gaussian block of dimension `n` at precision `M`:
`max (2 * m) 2` coefficients in the explicit trinomial field of degree
`Cslib.Probability.trinomialDeg (2 * n) M`. -/
abbrev BlockSeed (n m M : ℕ) : Type :=
  Fin (max (2 * m) 2) → Fin (2 ^ (Cslib.Probability.trinomialDeg (2 * n) M))

/-- Bit-length of one block seed `BlockSeed n m M`. -/
@[expose] def blockSeedBits (n m M : ℕ) : ℕ :=
  max (2 * m) 2 * Cslib.Probability.trinomialDeg (2 * n) M

/-- Expansion of `blockSeedBits n m M` as the product of hash degree and field dimension. -/
theorem blockSeedBits_eq_mul (n m M : ℕ) :
    blockSeedBits n m M = max (2 * m) 2 * Cslib.Probability.trinomialDeg (2 * n) M := rfl

/-- Explicit bijection between `Fin (blockSeedBits n m M) → Bool` and `BlockSeed n m M`. -/
@[expose] noncomputable def blockSeedEquiv (n m M : ℕ) :
    (Fin (blockSeedBits n m M) → Bool) ≃ BlockSeed n m M :=
  (Equiv.arrowCongr (finProdFinEquiv.symm) (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans
      (Equiv.piCongrRight fun _ ↦ Cslib.BitString.equivFin _))

/-- Explicit `max (2 * m) 2`-wise independent trinomial hash from `Fin (2 * n)` to `Fin (2 ^ M)`. -/
@[expose] noncomputable def bmHash (n m M : ℕ) :
    BlockSeed n m M → Fin (2 * n) → Fin (2 ^ M) :=
  Cslib.Probability.trinomialPolyHash
    (Cslib.Probability.trinomialStep (2 * n) M) (max (2 * m) 2) (2 * n) M

theorem isKWiseIndependentHash_bmHash (n m M : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash (max (2 * m) 2) (bmHash n m M) :=
  Cslib.Probability.isKWiseIndependentHash_trinomialPolyHash
    (Cslib.Probability.le_two_pow_trinomialDeg (2 * n) M)
    (Cslib.Probability.le_trinomialDeg (2 * n) M)

/-- Discrete Box–Muller block `X_i ∈ ℝ^n` generated purely from a finite seed
`c : BlockSeed n m M`. -/
@[expose] noncomputable def discBlock (n m M : ℕ) (c : BlockSeed n m M) : Fin n → ℝ :=
  fun j ↦ boxMuller (gridPoint M (bmHash n m M c (uIdx j)))
    (gridPoint M (bmHash n m M c (vIdx j)))

/-- Coupled continuous Box–Muller block `Y_i ∈ ℝ^n` using independent continuous jitter
`η : Fin (2 * n) → ℝ`. -/
@[expose] noncomputable def contBlock (n m M : ℕ) (c : BlockSeed n m M)
    (η : Fin (2 * n) → ℝ) : Fin n → ℝ :=
  fun j ↦ boxMuller (unifOfGrid M (bmHash n m M c (uIdx j)) (η (uIdx j)))
    (unifOfGrid M (bmHash n m M c (vIdx j)) (η (vIdx j)))

/-- Joint probability measure over `(c, η) : BlockSeed n m M × (Fin (2 * n) → ℝ)`. -/
@[expose] noncomputable def blockJointMeasure (n m M : ℕ) :
    Measure (BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
  (unifFinMeasure (BlockSeed n m M)).prod (Measure.pi fun _ : Fin (2 * n) ↦ unitUniform)

/-- Expansion of `blockJointMeasure n m M` as a product of uniform seed and jitter measures. -/
theorem blockJointMeasure_eq_prod (n m M : ℕ) :
    blockJointMeasure n m M =
      (unifFinMeasure (BlockSeed n m M)).prod (Measure.pi fun _ : Fin (2 * n) ↦ unitUniform) := rfl

instance instIsProbabilityMeasureBlockJoint (n m M : ℕ) :
    IsProbabilityMeasure (blockJointMeasure n m M) := by
  unfold blockJointMeasure; infer_instance

theorem measurable_discBlock (n m M : ℕ) : Measurable (discBlock n m M) :=
  measurable_of_finite _

theorem measurable_contBlock (n m M : ℕ) :
    Measurable (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦ contBlock n m M p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hu : Measurable (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
      unifOfGrid M (bmHash n m M p.1 (uIdx j)) (p.2 (uIdx j))) := by
    unfold unifOfGrid
    refine Measurable.div_const ?_ _
    exact ((measurable_of_finite (fun c : BlockSeed n m M ↦
        ((bmHash n m M c (uIdx j)).val : ℝ))).comp measurable_fst).add
      ((measurable_pi_apply (uIdx j)).comp measurable_snd)
  have hv : Measurable (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
      unifOfGrid M (bmHash n m M p.1 (vIdx j)) (p.2 (vIdx j))) := by
    unfold unifOfGrid
    refine Measurable.div_const ?_ _
    exact ((measurable_of_finite (fun c : BlockSeed n m M ↦
        ((bmHash n m M c (vIdx j)).val : ℝ))).comp measurable_fst).add
      ((measurable_pi_apply (vIdx j)).comp measurable_snd)
  exact measurable_boxMuller.comp (hu.prodMk hv)

/-- Pushing a uniform finite seed through any `k`-wise independent hash restricted to `T` (`#T ≤ k`)
yields the uniform product measure on `T → Y`. -/
private theorem kWise_restrict_map_eq {ι X Y : Type*} [Fintype ι] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {k : ℕ} {h : ι → X → Y} (hh : Cslib.Probability.IsKWiseIndependentHash k h)
    {T : Finset X} (hT : #T ≤ k) :
    (unifFinMeasure ι).map (fun i ↦ T.restrict (h i)) =
      Measure.pi fun _ : T ↦ unifFinMeasure Y := by
  classical
  have : Nonempty ι := hh.nonempty
  have : MeasurableSingletonClass (T → Y) := inferInstance
  -- Both measures live on the finite discrete type `T → Y`, so check on every singleton `{y}`.
  have hsing : ∀ y : T → Y,
      ((unifFinMeasure ι).map (fun i ↦ T.restrict (h i))) {y} =
        (Measure.pi fun _ : T ↦ unifFinMeasure Y) {y} := fun y ↦ by
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton y)]
    have hlhs : (unifFinMeasure ι) ((fun i ↦ T.restrict (h i)) ⁻¹' {y}) =
        ((Fintype.card Y : ℝ≥0∞) ^ #T)⁻¹ := by
      rw [unifFinMeasure, smul_apply, smul_eq_mul]
      have hcnt : Measure.count ((fun i : ι ↦ T.restrict (h i)) ⁻¹' {y}) =
          ((Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y).card : ℝ≥0∞) := by
        have hset : ((fun i : ι ↦ T.restrict (h i)) ⁻¹' {y}) =
            ↑(Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y) := by
          ext i; simp
        rw [hset, Measure.count_apply_finset']
        exact Finset.measurableSet _
      rw [hcnt]
      have hdens := hh.dens_filter_restrict_eq hT y
      rw [Finset.dens] at hdens
      have hι_ne : (Fintype.card ι : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hY0q : (Fintype.card Y : ℚ≥0) ^ #T ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
      have hmul : (#(Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y) : ℚ≥0) *
          (Fintype.card Y : ℚ≥0) ^ #T = (Fintype.card ι : ℚ≥0) := by
        rw [div_eq_iff hι_ne] at hdens
        calc (#(Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y) : ℚ≥0) *
              (Fintype.card Y : ℚ≥0) ^ #T
            = (((Fintype.card Y : ℚ≥0) ^ #T)⁻¹ * (Fintype.card ι : ℚ≥0)) *
                (Fintype.card Y : ℚ≥0) ^ #T := by rw [hdens]
          _ = (Fintype.card ι : ℚ≥0) := by
              rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hY0q, one_mul]
      have hnat : #(Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y) *
          Fintype.card Y ^ #T = Fintype.card ι := by exact_mod_cast hmul
      have henn : ((#(Finset.univ.filter fun i : ι ↦ T.restrict (h i) = y) : ℝ≥0∞) *
          (Fintype.card Y : ℝ≥0∞) ^ #T) = (Fintype.card ι : ℝ≥0∞) := by
        exact_mod_cast hnat
      have hι0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hιT : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hYT : (Fintype.card Y : ℝ≥0∞) ^ #T ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
      have hY0 : (Fintype.card Y : ℝ≥0∞) ^ #T ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at henn
        exact hι0 henn.symm
      rw [← henn, ENNReal.mul_inv (Or.inl (by
        intro h0; rw [h0,
          zero_mul] at henn; exact hι0 henn.symm)) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((#(Finset.univ.filter _) : ℝ≥0∞)⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel (by intro h0; rw [h0, zero_mul] at henn; exact hι0 henn.symm)
          (ENNReal.natCast_ne_top _), mul_one]
    have hrhs : (Measure.pi fun _ : T ↦ unifFinMeasure Y) {y} =
        ((Fintype.card Y : ℝ≥0∞) ^ #T)⁻¹ := by
      have hpi_eq : ({y} : Set (T → Y)) = Set.univ.pi fun t : T ↦ {y t} := by
        ext z; simp [funext_iff]
      rw [hpi_eq, Measure.pi_pi]
      have h1 : ∀ t : T, (unifFinMeasure Y) {y t} = (Fintype.card Y : ℝ≥0∞)⁻¹ := fun t ↦ by
        rw [unifFinMeasure, smul_apply, smul_eq_mul,
          Measure.count_singleton' (measurableSet_singleton _), mul_one]
      simp_rw [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.inv_pow]
    rw [hlhs, hrhs]
  refine Measure.ext fun s _ ↦ ?_
  have hfin : s = ⋃ y ∈ (Finset.univ.filter (· ∈ s)), ({y} : Set (T → Y)) := by
    ext y; simp
  rw [hfin, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun y _ ↦ hsing y

/-- Restricting a finite product measure `Measure.pi μ` on `X → α` to a subset `T : Finset X`
yields `Measure.pi (fun t : T ↦ μ t.1)`. -/
private theorem measure_pi_map_restrict {X α : Type*} [Fintype X]
    [MeasurableSpace α] (μ : X → Measure α) [∀ x, IsProbabilityMeasure (μ x)] (T : Finset X) :
    (Measure.pi μ).map (fun f : X → α ↦ T.restrict f) =
      Measure.pi fun t : T ↦ μ t.1 := by
  classical
  have hmeas : Measurable (fun f : X → α ↦ T.restrict f) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s' : X → Set α := fun x ↦ if hx : x ∈ T then s ⟨x, hx⟩ else Set.univ
  have hpre : (fun f : X → α ↦ T.restrict f) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Finset.restrict, s']
    constructor
    · intro h x; split_ifs with hx
      · exact h ⟨x, hx⟩
      · trivial
    · intro h ⟨x, hx⟩; simpa [hx] using h x
  rw [hpre, Measure.pi_pi]
  calc ∏ x : X, μ x (s' x)
      = (∏ x ∈ T, μ x (s' x)) * ∏ x ∈ Tᶜ, μ x (s' x) :=
        (Finset.prod_mul_prod_compl T _).symm
    _ = (∏ x ∈ T, μ x (s' x)) * 1 := by
        congr 1; refine Finset.prod_eq_one fun x hx ↦ ?_
        have hnot : x ∉ T := Finset.mem_compl.mp hx
        simp [s', hnot, measure_univ]
    _ = ∏ t : T, μ t.1 (s t) := by
        rw [mul_one, ← Finset.prod_coe_sort T]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        simp [s', t.2]

/-- General product-of-pi zipping lemma on `Fin k`: pushing
`(Measure.pi μ).prod (Measure.pi ν)` through coordinatewise pairing yields
`Measure.pi (fun i ↦ (μ i).prod (ν i))`. -/
private theorem prod_pi_map_zip_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (k : ℕ) (μ : Fin k → Measure α) (ν : Fin k → Measure β)
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      ((Measure.pi μ).prod (Measure.pi ν)).map
          (fun p : (Fin k → α) × (Fin k → β) ↦ fun i : Fin k ↦ (p.1 i, p.2 i)) =
        Measure.pi fun i : Fin k ↦ (μ i).prod (ν i)
  | 0, μ, ν, _, _ => by
    have : IsProbabilityMeasure (((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (Fin 0 → α) × (Fin 0 → β) ↦ fun i : Fin 0 ↦ (p.1 i, p.2 i))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext fun s _ ↦ ?_
    by_cases hs : (fun i : Fin 0 ↦ i.elim0) ∈ s
    · have huniv : s = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        have hx : x = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
        rwa [hx]
      rw [huniv, measure_univ, measure_univ]
    · have hemp : s = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hxeq : x = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
        exact hs (hxeq ▸ hx)
      rw [hemp, measure_empty, measure_empty]
  | k + 1, μ, ν, _, _ => by
    let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0
    let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) 0
    let eP := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α × β) 0
    have hmp1 := measurePreserving_piFinSuccAbove μ 0
    have hmp2 := measurePreserving_piFinSuccAbove ν 0
    have hmpP := measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ (μ i).prod (ν i)) 0
    let μ₀ := μ 0; let μ' := Measure.pi fun j : Fin k ↦ μ (Fin.succAbove 0 j)
    let ν₀ := ν 0; let ν' := Measure.pi fun j : Fin k ↦ ν (Fin.succAbove 0 j)
    let shuf : (α × (Fin k → α)) × (β × (Fin k → β)) →
        (α × β) × ((Fin k → α) × (Fin k → β)) :=
      fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
    have hshuf_meas : Measurable shuf := by fun_prop
    have hshuf_map : ((μ₀.prod μ').prod (ν₀.prod ν')).map shuf =
        (μ₀.prod ν₀).prod (μ'.prod ν') := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hshuf_meas (hs.prod ht), Measure.prod_apply (hshuf_meas (hs.prod ht))]
      have hslice : ∀ x : α × (Fin k → α),
          (ν₀.prod ν') (Prod.mk x ⁻¹' (shuf ⁻¹' (s ×ˢ t))) =
            ν₀ (Prod.mk x.1 ⁻¹' s) * ν' (Prod.mk x.2 ⁻¹' t) := fun x ↦ by
        have heq : Prod.mk x ⁻¹' (shuf ⁻¹' (s ×ˢ t)) =
            (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by
          ext ⟨b, g⟩; simp [shuf]
        rw [heq, Measure.prod_prod]
      simp_rw [hslice]
      rw [lintegral_prod _ (by
        have hm1 : Measurable (fun a : α ↦ ν₀ (Prod.mk a ⁻¹' s)) :=
          measurable_measure_prodMk_left hs
        have hm2 : Measurable (fun f : Fin k → α ↦ ν' (Prod.mk f ⁻¹' t)) :=
          measurable_measure_prodMk_left ht
        exact ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable)]
      simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht)]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs)]
      congr 1
      · rw [Measure.prod_apply hs]
      · rw [Measure.prod_apply ht]
    have hzip_k_meas : Measurable (fun p : (Fin k → α) × (Fin k → β) ↦
        fun r : Fin k ↦ (p.1 r, p.2 r)) :=
      measurable_pi_iff.mpr fun r ↦
        ((measurable_pi_apply r).comp measurable_fst).prodMk
          ((measurable_pi_apply r).comp measurable_snd)
    have hcomp_eq : (fun p : (Fin (k + 1) → α) × (Fin (k + 1) → β) ↦
          fun r : Fin (k + 1) ↦ (p.1 r, p.2 r)) =
        eP.symm ∘ (Prod.map id (fun p : (Fin k → α) × (Fin k → β) ↦
          fun r : Fin k ↦ (p.1 r, p.2 r))) ∘ shuf ∘ (Prod.map eA eB) := by
      funext ⟨f, g⟩; funext r
      refine Fin.cases ?_ ?_ r
      · simp [eP, eA, eB, shuf]
      · intro j; simp [eP, eA, eB, shuf, Fin.tail]
    rw [hcomp_eq,
      ← Measure.map_map eP.symm.measurable ((measurable_id.prodMap hzip_k_meas).comp
        (hshuf_meas.comp (eA.measurable.prodMap eB.measurable))),
      ← Measure.map_map (measurable_id.prodMap hzip_k_meas)
        (hshuf_meas.comp (eA.measurable.prodMap eB.measurable)),
      ← Measure.map_map hshuf_meas (eA.measurable.prodMap eB.measurable),
      ← Measure.map_prod_map _ _ eA.measurable eB.measurable,
      hmp1.map_eq, hmp2.map_eq, hshuf_map,
      ← Measure.map_prod_map _ _ measurable_id hzip_k_meas, Measure.map_id,
      prod_pi_map_zip_fin k (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ ν (Fin.succAbove 0 j))]
    exact (hmpP.symm).map_eq

/-- Reindexing a finite product measure along a bijection `e : ι ≃ κ`. -/
private theorem measure_pi_map_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (e : ι ≃ κ) (μ : κ → Measure α) [∀ x, IsProbabilityMeasure (μ x)] :
    (Measure.pi μ).map (fun f : κ → α ↦ fun i : ι ↦ f (e i)) =
      Measure.pi fun i : ι ↦ μ (e i) := by
  have hmeas : Measurable (fun f : κ → α ↦ fun i : ι ↦ f (e i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun f : κ → α ↦ fun i : ι ↦ f (e i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k : κ ↦ s (e.symm k) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h k ↦ by simpa using h (e.symm k), fun h i ↦ by simpa using h (e i)⟩
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv e (fun i ↦ μ (e i) (s i)) (fun k ↦ μ k (s (e.symm k)))
    (fun i ↦ by simp) |>.symm

private theorem prod_pi_map_zip_general {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (ι → α) × (ι → β) ↦ fun i : ι ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i : ι ↦ (μ i).prod (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let rA : (ι → α) → (Fin (Fintype.card ι) → α) := fun f k ↦ f (e k)
  let rB : (ι → β) → (Fin (Fintype.card ι) → β) := fun f k ↦ f (e k)
  let rP : (Fin (Fintype.card ι) → α × β) → (ι → α × β) := fun f i ↦ f (e.symm i)
  have hrA : Measurable rA := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)
  have hrB : Measurable rB := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)
  have hrP : Measurable rP := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e.symm i)
  have hzip_fin : Measurable (fun p : (Fin (Fintype.card ι) → α) × (Fin (Fintype.card ι) → β) ↦
      fun k ↦ (p.1 k, p.2 k)) :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  have hcomp : (fun p : (ι → α) × (ι → β) ↦ fun i : ι ↦ (p.1 i, p.2 i)) =
      rP ∘ (fun p : (Fin (Fintype.card ι) → α) × (Fin (Fintype.card ι) → β) ↦
        fun k ↦ (p.1 k, p.2 k)) ∘ (Prod.map rA rB) := by
    funext ⟨f, g⟩; funext i; simp [rP, rA, rB]
  rw [hcomp, ← Measure.map_map hrP (hzip_fin.comp (hrA.prodMap hrB)),
    ← Measure.map_map hzip_fin (hrA.prodMap hrB),
    ← Measure.map_prod_map _ _ hrA hrB,
    measure_pi_map_equiv e μ, measure_pi_map_equiv e ν,
    prod_pi_map_zip_fin (Fintype.card ι) (fun k ↦ μ (e k)) (fun k ↦ ν (e k))]
  simpa [rP] using measure_pi_map_equiv e.symm (fun k ↦ (μ (e k)).prod (ν (e k)))

/-- Pushing `Measure.pi (fun _ : T ↦ unitUniform)` along `w ↦ (j : S ↦ (w (uIdx j), w (vIdx j)))`
yields `Measure.pi (fun _ : S ↦ unitUniform.prod unitUniform)` when `T =
  S.image uIdx ∪ S.image vIdx`. -/
private theorem pi_unitUniform_pair_map {n : ℕ} (S : Finset (Fin n)) :
    let T : Finset (Fin (2 * n)) := S.image uIdx ∪ S.image vIdx
    (Measure.pi fun _ : T ↦ unitUniform).map
        (fun w : T → ℝ ↦ fun j : S ↦
          (w ⟨uIdx j.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.2)⟩,
           w ⟨vIdx j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)) =
      Measure.pi fun _ : S ↦ unitUniform.prod unitUniform := by
  intro T
  -- Bijection `S ⊕ S ≃ T` via `uIdx` and `vIdx`!
  let fwd : S ⊕ S → T := fun x ↦ match x with
    | Sum.inl j => ⟨uIdx j.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.2)⟩
    | Sum.inr j => ⟨vIdx j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩
  have hfwd_inj : Function.Injective fwd := by
    intro x₁ x₂ heq
    cases x₁ with
    | inl j₁ =>
      cases x₂ with
      | inl j₂ =>
        exact congrArg Sum.inl (Subtype.ext (uIdx_injective n (congrArg Subtype.val heq)))
      | inr j₂ =>
        exact absurd (congrArg Subtype.val heq) (uIdx_ne_vIdx j₁.1 j₂.1)
    | inr j₁ =>
      cases x₂ with
      | inl j₂ =>
        exact absurd (congrArg Subtype.val heq).symm (uIdx_ne_vIdx j₂.1 j₁.1)
      | inr j₂ =>
        exact congrArg Sum.inr (Subtype.ext (vIdx_injective n (congrArg Subtype.val heq)))
  have hfwd_surj : Function.Surjective fwd := by
    intro ⟨a, ha⟩
    rcases Finset.mem_union.mp ha with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  let e : S ⊕ S ≃ T := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  let splitSum : (S ⊕ S → ℝ) → (S → ℝ) × (S → ℝ) :=
    fun f ↦ (fun j ↦ f (Sum.inl j), fun j ↦ f (Sum.inr j))
  have hsplit_meas : Measurable splitSum :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inl j)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
  let joinSum : (S → ℝ) × (S → ℝ) → (S ⊕ S → ℝ) := fun p ↦ Sum.elim p.1 p.2
  have hjoin_meas : Measurable joinSum :=
    measurable_pi_iff.mpr fun x ↦ by
      cases x with
      | inl j => exact (measurable_pi_apply j).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hjoin_map : ((Measure.pi fun _ : S ↦ unitUniform).prod
      (Measure.pi fun _ : S ↦ unitUniform)).map joinSum =
      Measure.pi fun _ : S ⊕ S ↦ unitUniform := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hjoin_meas (MeasurableSet.univ_pi hs)]
    have hpre : joinSum ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : S ↦ s (Sum.inl j)) ×ˢ (Set.univ.pi fun j : S ↦ s (Sum.inr j)) := by
      ext ⟨f, g⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, joinSum]
      constructor
      · intro h; exact ⟨fun j ↦ h (Sum.inl j), fun j ↦ h (Sum.inr j)⟩
      · rintro ⟨h1, h2⟩ x; cases x with | inl j => exact h1 j | inr j => exact h2 j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  have hsplit_map : (Measure.pi fun _ : S ⊕ S ↦ unitUniform).map splitSum =
      (Measure.pi fun _ : S ↦ unitUniform).prod (Measure.pi fun _ : S ↦ unitUniform) := by
    rw [← hjoin_map, Measure.map_map hsplit_meas hjoin_meas]
    have hid : splitSum ∘ joinSum = id := by ext ⟨f, g⟩ <;> rfl
    rw [hid, Measure.map_id]
  let reidx : (T → ℝ) → (S ⊕ S → ℝ) := fun w x ↦ w (e x)
  have hreidx_m : Measurable reidx := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (e x)
  let zipS : (S → ℝ) × (S → ℝ) → (S → ℝ × ℝ) := fun p j ↦ (p.1 j, p.2 j)
  have hzipS_m : Measurable zipS :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  have hcomp : (fun w : T → ℝ ↦ fun j : S ↦
      (w ⟨uIdx j.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.2)⟩,
       w ⟨vIdx j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)) =
      zipS ∘ splitSum ∘ reidx := by
    ext w j <;> rfl
  rw [hcomp, ← Measure.map_map hzipS_m (hsplit_meas.comp hreidx_m),
    ← Measure.map_map hsplit_meas hreidx_m,
    measure_pi_map_equiv e (fun _ : T ↦ unitUniform),
    hsplit_map]
  exact prod_pi_map_zip_general (fun _ : S ↦ unitUniform) (fun _ : S ↦ unitUniform)

/-- Key coordinate-subset marginal theorem: for any subset `S ⊆ Fin n` of size `#S ≤ max m 1`,
the restriction of `contBlock n m M` to `S` has exact law `𝒩(0, 1)^S`. -/
theorem contBlock_restrict_map_eq {n m M : ℕ} {S : Finset (Fin n)} (hS : #S ≤ max m 1) :
    (blockJointMeasure n m M).map (fun p ↦ S.restrict (contBlock n m M p.1 p.2)) =
      Measure.pi fun _ : S ↦ gaussianReal 0 1 := by
  let T : Finset (Fin (2 * n)) := S.image uIdx ∪ S.image vIdx
  have hT_le : #T ≤ max (2 * m) 2 := by
    calc #T ≤ #(S.image uIdx) + #(S.image vIdx) := Finset.card_union_le _ _
      _ ≤ #S + #S := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * #S := by ring
      _ ≤ 2 * max m 1 := Nat.mul_le_mul_left 2 hS
      _ = max (2 * m) 2 := by omega
  -- Step 1: Restrict `(c, η)` to `(T.restrict (bmHash c), T.restrict η)`.
  let proj1 : BlockSeed n m M × (Fin (2 * n) → ℝ) → (T → Fin (2 ^ M)) × (T → ℝ) :=
    fun p ↦ (T.restrict (bmHash n m M p.1), T.restrict p.2)
  have hproj1_m : Measurable proj1 :=
    ((measurable_of_finite (fun c : BlockSeed n m M ↦ T.restrict (bmHash n m M c))).comp
      measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.1).comp measurable_snd)
  have hproj1_map : (blockJointMeasure n m M).map proj1 =
      (Measure.pi fun _ : T ↦ unifFinMeasure (Fin (2 ^ M))).prod
        (Measure.pi fun _ : T ↦ unitUniform) := by
    unfold blockJointMeasure
    have hcomp : proj1 = Prod.map (fun c ↦ T.restrict (bmHash n m M c)) (fun η ↦ T.restrict η) :=
      rfl
    have hm_r : Measurable (fun η : Fin (2 * n) → ℝ ↦ T.restrict η) :=
      measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.1
    rw [hcomp, ← Measure.map_prod_map _ _ (measurable_of_finite _) hm_r,
      kWise_restrict_map_eq (isKWiseIndependentHash_bmHash n m M) hT_le,
      measure_pi_map_restrict _ T]
  -- Step 2: Zip + apply `unifOfGrid M` coordinatewise on `T`.
  let zipT : (T → Fin (2 ^ M)) × (T → ℝ) → (T → Fin (2 ^ M) × ℝ) :=
    fun q t ↦ (q.1 t, q.2 t)
  have hzipT_m : Measurable zipT :=
    measurable_pi_iff.mpr fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd)
  let applyUnif : (T → Fin (2 ^ M) × ℝ) → (T → ℝ) := fun w t ↦ unifOfGrid M (w t).1 (w t).2
  have happlyUnif_m : Measurable applyUnif :=
    measurable_pi_iff.mpr fun t ↦ by
      have hm1 : Measurable (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) := by
        unfold unifOfGrid
        exact ((measurable_of_finite (fun k : Fin (2 ^ M) ↦ (k.val : ℝ)) |>.comp
          measurable_fst).add measurable_snd).div_const _
      exact hm1.comp (measurable_pi_apply t)
  -- Step 3: Pair `(uIdx j, vIdx j)` on `S` and apply `boxMuller` coordinatewise.
  let pairS : (T → ℝ) → (S → ℝ × ℝ) := fun w j ↦
    (w ⟨uIdx j.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ j.2)⟩,
     w ⟨vIdx j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)
  have hpairS_m : Measurable pairS :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let applyBM : (S → ℝ × ℝ) → (S → ℝ) := fun z j ↦ boxMuller (z j).1 (z j).2
  have happlyBM_m : Measurable applyBM :=
    measurable_pi_iff.mpr fun j ↦ measurable_boxMuller.comp (measurable_pi_apply j)
  have hfull : (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
      S.restrict (contBlock n m M p.1 p.2)) =
      applyBM ∘ pairS ∘ applyUnif ∘ zipT ∘ proj1 := by
    ext p j; rfl
  have hm_ug : Measurable (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) := by
    unfold unifOfGrid
    exact ((measurable_of_finite (fun k : Fin (2 ^ M) ↦ (k.val : ℝ)) |>.comp
      measurable_fst).add measurable_snd).div_const _
  have : ∀ _ : T, SigmaFinite (((unifFinMeasure (Fin (2 ^ M))).prod unitUniform).map
      (fun p ↦ unifOfGrid M p.1 p.2)) := fun _ ↦ by
    rw [unifOfGrid_map_eq_unitUniform]; infer_instance
  have : ∀ _ : S, SigmaFinite ((unitUniform.prod unitUniform).map
      (fun p ↦ boxMuller p.1 p.2)) := fun _ ↦ by
    rw [boxMuller_map_unitUniform]; infer_instance
  have hmap_unif : (Measure.pi fun _ : T ↦ (unifFinMeasure (Fin (2 ^ M))).prod unitUniform).map
      applyUnif = Measure.pi fun _ : T ↦ unitUniform := by
    have h1 := Measure.pi_map_pi
      (μ := fun _ : T ↦ (unifFinMeasure (Fin (2 ^ M))).prod unitUniform)
      (f := fun (_ : T) (p : Fin (2 ^ M) × ℝ) ↦ unifOfGrid M p.1 p.2)
      (fun _ ↦ hm_ug.aemeasurable)
    simpa only [unifOfGrid_map_eq_unitUniform] using h1
  have hmap_bm : (Measure.pi fun _ : S ↦ unitUniform.prod unitUniform).map
      applyBM = Measure.pi fun _ : S ↦ gaussianReal 0 1 := by
    have h1 := Measure.pi_map_pi
      (μ := fun _ : S ↦ unitUniform.prod unitUniform)
      (f := fun (_ : S) (p : ℝ × ℝ) ↦ boxMuller p.1 p.2)
      (fun _ ↦ measurable_boxMuller.aemeasurable)
    simpa only [boxMuller_map_unitUniform] using h1
  rw [hfull,
    ← Measure.map_map happlyBM_m (hpairS_m.comp (happlyUnif_m.comp (hzipT_m.comp hproj1_m))),
    ← Measure.map_map hpairS_m (happlyUnif_m.comp (hzipT_m.comp hproj1_m)),
    ← Measure.map_map happlyUnif_m (hzipT_m.comp hproj1_m),
    ← Measure.map_map hzipT_m hproj1_m,
    hproj1_map, prod_pi_map_zip_general, hmap_unif, pi_unitUniform_pair_map S, hmap_bm]

/-- Monomial integrability and exact expectation matching for `contBlock n m M` on any exponent
multi-index `s` with `#s.support ≤ max m 1`. -/
private theorem contBlock_monomial_int_and_eq {n m M : ℕ} (s : Fin n →₀ ℕ)
    (hS_le : #(s.support) ≤ max m 1) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j))
      ((blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2)) ∧
    Integrable (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j)) (stdGaussPi n) ∧
    ∫ x, (∏ j ∈ s.support, (x j) ^ (s j))
        ∂((blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2)) =
      ∫ x, (∏ j ∈ s.support, (x j) ^ (s j)) ∂stdGaussPi n := by
  let monS : (s.support → ℝ) → ℝ := fun w ↦ ∏ j : s.support, (w j) ^ (s j.1)
  have hmonS_meas : Measurable monS :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_pi_apply j).pow_const (s j.1)
  have hfactor : (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j)) =
      monS ∘ s.support.restrict := by
    ext x; exact (Finset.prod_coe_sort s.support fun j ↦ (x j) ^ (s j)).symm
  have hrest_meas : Measurable (s.support.restrict : (Fin n → ℝ) → (s.support → ℝ)) :=
    measurable_pi_iff.mpr fun t : s.support ↦ measurable_pi_apply t.1
  have hrest_map : ((blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2)).map
      s.support.restrict = Measure.pi fun _ : s.support ↦ gaussianReal 0 1 := by
    rw [Measure.map_map hrest_meas (measurable_contBlock n m M)]
    exact contBlock_restrict_map_eq hS_le
  have hstd_map : (stdGaussPi n).map s.support.restrict =
      Measure.pi fun _ : s.support ↦ gaussianReal 0 1 :=
    measure_pi_map_restrict (fun _ : Fin n ↦ gaussianReal 0 1) s.support
  have hstd_int : Integrable (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j))
      (stdGaussPi n) := by
    have heq : (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j)) =
        fun x ↦ MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) := by
      ext x; simp [MvPolynomial.eval_monomial, Finsupp.prod]
    rw [heq]; exact integrable_eval_stdGaussPi _
  have hpi_int : Integrable monS (Measure.pi fun _ : s.support ↦ gaussianReal 0 1) := by
    rw [← hstd_map]
    exact (integrable_map_measure hmonS_meas.aestronglyMeasurable
      hrest_meas.aemeasurable).mpr (hfactor ▸ hstd_int)
  refine ⟨hfactor ▸ (integrable_map_measure hmonS_meas.aestronglyMeasurable
      hrest_meas.aemeasurable).mp (hrest_map.symm ▸ hpi_int), hstd_int, ?_⟩
  rw [hfactor]
  have h1 := integral_map (μ := (blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2))
    hrest_meas.aemeasurable hmonS_meas.aestronglyMeasurable
  have h2 := integral_map (μ := stdGaussPi n)
    hrest_meas.aemeasurable hmonS_meas.aestronglyMeasurable
  rw [hrest_map] at h1; rw [hstd_map] at h2
  exact h1.symm.trans h2

/-- **Moment-matching Gaussian theorem**: the jittered Box–Muller trinomial hash block
`contBlock n m M` is an exact `m`-moment-matching standard Gaussian vector
(`IsMomentMatchingGaussian n m`). -/
theorem isMomentMatchingGaussian_contBlock (n m M : ℕ) :
    IsMomentMatchingGaussian n m
      ((blockJointMeasure n m M).map (fun p ↦ contBlock n m M p.1 p.2)) where
  isProb := ⟨by
    rw [Measure.map_apply (measurable_contBlock n m M) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  marginal_std := fun j ↦ by
    have h1 := contBlock_restrict_map_eq (n := n) (m := m) (M := M) (S := {j}) (by simp)
    have hcomp : (fun x : Fin n → ℝ ↦ x j) ∘ (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
        contBlock n m M p.1 p.2) =
      (fun w : ({j} : Finset (Fin n)) → ℝ ↦ w ⟨j, Finset.mem_singleton_self j⟩) ∘
        (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
          ({j} : Finset (Fin n)).restrict (contBlock n m M p.1 p.2)) := by
      ext p; rfl
    have hm_rest : Measurable (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦
        ({j} : Finset (Fin n)).restrict (contBlock n m M p.1 p.2)) :=
      (measurable_pi_iff.mpr fun t : ({j} : Finset (Fin n)) ↦
        measurable_pi_apply t.1).comp (measurable_contBlock n m M)
    rw [Measure.map_map (measurable_pi_apply j) (measurable_contBlock n m M), hcomp,
      ← Measure.map_map (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩) hm_rest, h1]
    exact (MeasureTheory.measurePreserving_eval (fun _ : ({j} : Finset (Fin n)) ↦ gaussianReal 0 1)
      ⟨j, Finset.mem_singleton_self j⟩).map_eq
  integrable_poly := fun p hp ↦ by
    rw [MvPolynomial.as_sum p]
    have hsum_fn : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x
        (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s))) =
        fun x ↦ ∑ s ∈ p.support, p.coeff s * ∏ j ∈ s.support, (x j) ^ (s j) := by
      ext x; simp only [map_sum, MvPolynomial.eval_monomial]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Finsupp.prod]
    rw [hsum_fn]
    refine MeasureTheory.integrable_finsetSum _ fun s hs ↦ Integrable.const_mul ?_ _
    have hS_le : #(s.support) ≤ max m 1 := by
      have h1 : #(s.support) ≤ s.sum fun _ e ↦ e := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun j hj ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      exact (h1.trans ((MvPolynomial.le_totalDegree hs).trans hp)).trans (le_max_left m 1)
    exact (contBlock_monomial_int_and_eq s hS_le).1
  expect_eq := fun p hp ↦ by
    rw [MvPolynomial.as_sum p]
    have hsum_fn : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x
        (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s))) =
        fun x ↦ ∑ s ∈ p.support, p.coeff s * ∏ j ∈ s.support, (x j) ^ (s j) := by
      ext x; simp only [map_sum, MvPolynomial.eval_monomial]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Finsupp.prod]
    rw [hsum_fn]
    have hmon : ∀ s ∈ p.support,
        Integrable (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j))
          ((blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2)) ∧
        Integrable (fun x : Fin n → ℝ ↦ ∏ j ∈ s.support, (x j) ^ (s j)) (stdGaussPi n) ∧
        ∫ x, (∏ j ∈ s.support, (x j) ^ (s j))
            ∂((blockJointMeasure n m M).map (fun q ↦ contBlock n m M q.1 q.2)) =
          ∫ x, (∏ j ∈ s.support, (x j) ^ (s j)) ∂stdGaussPi n := fun s hs ↦ by
      have hS_le : #(s.support) ≤ max m 1 := by
        have h1 : #(s.support) ≤ s.sum fun _ e ↦ e := by
          rw [Finsupp.sum, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun j hj ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        exact (h1.trans ((MvPolynomial.le_totalDegree hs).trans hp)).trans (le_max_left m 1)
      exact contBlock_monomial_int_and_eq s hS_le
    rw [MeasureTheory.integral_finsetSum _ fun s hs ↦ (hmon s hs).1.const_mul _,
      MeasureTheory.integral_finsetSum _ fun s hs ↦ (hmon s hs).2.1.const_mul _]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [integral_const_mul, integral_const_mul, (hmon s hs).2.2]

/-- Coordinatewise `2^{-⌊M/4⌋}`-closeness between `discBlock` and `contBlock` for `M ≥ 24`:
`Pr[|X_j - Y_j| > 2^{-⌊M/4⌋}] ≤ 2^{-⌊M/4⌋}` for every `j : Fin n`. -/
theorem contBlock_discBlock_close {n m M : ℕ} (hM : 24 ≤ M) (j : Fin n) :
    (blockJointMeasure n m M).real
        {p | ((2 : ℝ) ^ (M / 4))⁻¹ < |discBlock n m M p.1 j - contBlock n m M p.1 p.2 j|} ≤
      ((2 : ℝ) ^ (M / 4))⁻¹ := by
  let Uj : BlockSeed n m M × (Fin (2 * n) → ℝ) → ℝ :=
    fun p ↦ unifOfGrid M (bmHash n m M p.1 (uIdx j)) (p.2 (uIdx j))
  have hUj_m : Measurable Uj := by
    unfold Uj unifOfGrid
    exact (((measurable_of_finite (fun c : BlockSeed n m M ↦
      ((bmHash n m M c (uIdx j)).val : ℝ))).comp measurable_fst).add
      ((measurable_pi_apply (uIdx j)).comp measurable_snd)).div_const _
  -- Law of `Uj` is exact `unitUniform` (taking `T = {uIdx j}`).
  have hUj_law : (blockJointMeasure n m M).map Uj = unitUniform := by
    let T : Finset (Fin (2 * n)) := {uIdx j}
    have hT_le : #T ≤ max (2 * m) 2 := by simp [T]
    let proj : BlockSeed n m M × (Fin (2 * n) → ℝ) → (T → Fin (2 ^ M)) × (T → ℝ) :=
      fun p ↦ (T.restrict (bmHash n m M p.1), T.restrict p.2)
    have hproj_m : Measurable proj :=
      ((measurable_of_finite (fun c : BlockSeed n m M ↦ T.restrict (bmHash n m M c))).comp
        measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.1).comp measurable_snd)
    have hproj_map : (blockJointMeasure n m M).map proj =
        (Measure.pi fun _ : T ↦ unifFinMeasure (Fin (2 ^ M))).prod
          (Measure.pi fun _ : T ↦ unitUniform) := by
      unfold blockJointMeasure
      have hcomp : proj = Prod.map (fun c ↦ T.restrict (bmHash n m M c)) (fun η ↦ T.restrict η) :=
        rfl
      have hm_r : Measurable (fun η : Fin (2 * n) → ℝ ↦ T.restrict η) :=
        measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.1
      rw [hcomp, ← Measure.map_prod_map _ _ (measurable_of_finite _) hm_r,
        kWise_restrict_map_eq (isKWiseIndependentHash_bmHash n m M) hT_le,
        measure_pi_map_restrict _ T]
    let t₀ : T := ⟨uIdx j, Finset.mem_singleton_self _⟩
    let evalPair : (T → Fin (2 ^ M)) × (T → ℝ) → Fin (2 ^ M) × ℝ := fun q ↦ (q.1 t₀, q.2 t₀)
    have hevalPair_m : Measurable evalPair :=
      ((measurable_pi_apply t₀).comp measurable_fst).prodMk
        ((measurable_pi_apply t₀).comp measurable_snd)
    have hevalPair_map : ((Measure.pi fun _ : T ↦ unifFinMeasure (Fin (2 ^ M))).prod
        (Measure.pi fun _ : T ↦ unitUniform)).map evalPair =
        (unifFinMeasure (Fin (2 ^ M))).prod unitUniform := by
      have hcomp : evalPair = Prod.map (fun f : T → Fin (2 ^ M) ↦ f t₀) (fun g : T → ℝ ↦ g t₀) :=
        rfl
      rw [hcomp, ← Measure.map_prod_map _ _ (measurable_pi_apply t₀) (measurable_pi_apply t₀),
        (MeasureTheory.measurePreserving_eval (fun _ : T ↦ unifFinMeasure (Fin (2 ^ M))) t₀).map_eq,
        (MeasureTheory.measurePreserving_eval (fun _ : T ↦ unitUniform) t₀).map_eq]
    have hm_ug : Measurable (fun q : Fin (2 ^ M) × ℝ ↦ unifOfGrid M q.1 q.2) := by
      unfold unifOfGrid
      exact ((measurable_of_finite (fun k : Fin (2 ^ M) ↦ (k.val : ℝ)) |>.comp
        measurable_fst).add measurable_snd).div_const _
    have hcomp_all : Uj = (fun q : Fin (2 ^ M) × ℝ ↦ unifOfGrid M q.1 q.2) ∘ evalPair ∘ proj := rfl
    rw [hcomp_all, ← Measure.map_map hm_ug (hevalPair_m.comp hproj_m),
      ← Measure.map_map hevalPair_m hproj_m, hproj_map, hevalPair_map,
      unifOfGrid_map_eq_unitUniform]
  -- Almost surely `p.2 (uIdx j) ∈ (0, 1)` and `p.2 (vIdx j) ∈ (0, 1)`.
  let Goodη : Set (BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
    {p | p.2 (uIdx j) ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 (vIdx j) ∈ Set.Ioo (0 : ℝ) 1}
  have hGoodη_ae : ∀ᵐ p ∂blockJointMeasure n m M, p ∈ Goodη := by
    have hcoord_ae : ∀ a : Fin (2 * n),
        ∀ᵐ p ∂blockJointMeasure n m M, p.2 a ∈ Set.Ioo (0 : ℝ) 1 := fun a ↦ by
      have hmap_a : (blockJointMeasure n m M).map (fun p ↦ p.2 a) = unitUniform := by
        unfold blockJointMeasure
        rw [show (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦ p.2 a) =
            (fun η : Fin (2 * n) → ℝ ↦ η a) ∘ Prod.snd from rfl,
          ← Measure.map_map (measurable_pi_apply a) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * n) ↦ unitUniform) a).map_eq
      have hm_a : Measurable (fun p : BlockSeed n m M × (Fin (2 * n) → ℝ) ↦ p.2 a) :=
        (measurable_pi_apply a).comp measurable_snd
      have hnull : (blockJointMeasure n m M) ((fun p ↦ p.2 a) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
        rw [← Measure.map_apply hm_a measurableSet_Ioo.compl, hmap_a, unitUniform,
          Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
      rw [Set.preimage_compl] at hnull
      exact mem_ae_iff.mpr hnull
    filter_upwards [hcoord_ae (uIdx j), hcoord_ae (vIdx j)] with p h1 h2
    exact ⟨h1, h2⟩
  let Bad : Set (BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
    {p | ((2 : ℝ) ^ (M / 4))⁻¹ < |discBlock n m M p.1 j - contBlock n m M p.1 p.2 j|}
  let Low : Set (BlockSeed n m M × (Fin (2 * n) → ℝ)) :=
    Uj ⁻¹' Set.Iio (((2 : ℝ) ^ (M / 3))⁻¹)
  have hsub_ae : (Bad : Set _) ≤ᵐ[blockJointMeasure n m M] (Low : Set _) := by
    filter_upwards [hGoodη_ae] with p hp hbad
    by_contra hnotlow
    have hu_lo : ((2 : ℝ) ^ (M / 3))⁻¹ ≤ Uj p := not_lt.mp hnotlow
    have hle := abs_boxMuller_sub_le hM
      (unifOfGrid_mem_Ioo _ hp.1) (gridPoint_mem_Ioo _)
      (abs_gridPoint_sub_unifOfGrid _ hp.1)
      (abs_gridPoint_sub_unifOfGrid (bmHash n m M p.1 (vIdx j)) hp.2) hu_lo
    exact not_lt.mpr hle hbad
  have hle_meas : blockJointMeasure n m M Bad ≤ blockJointMeasure n m M Low :=
    measure_mono_ae hsub_ae
  have hLow_val : (blockJointMeasure n m M).real Low = ((2 : ℝ) ^ (M / 3))⁻¹ := by
    rw [measureReal_def, show Low = Uj ⁻¹' Set.Iio (((2 : ℝ) ^ (M / 3))⁻¹) from rfl,
      ← Measure.map_apply hUj_m measurableSet_Iio, hUj_law, unitUniform,
      Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio (((2 : ℝ) ^ (M / 3))⁻¹) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (0 : ℝ) (((2 : ℝ) ^ (M / 3))⁻¹) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      have hlt1 : ((2 : ℝ) ^ (M / 3))⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right
        have : 1 < (2 : ℝ) ^ (M / 3) := one_lt_pow₀ one_lt_two (by omega)
        exact this
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hlt1⟩⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hBad_le : (blockJointMeasure n m M).real Bad ≤ (blockJointMeasure n m M).real Low := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle_meas
  refine hBad_le.trans (hLow_val.le.trans ?_)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end Papers.arxiv_2504_10904
