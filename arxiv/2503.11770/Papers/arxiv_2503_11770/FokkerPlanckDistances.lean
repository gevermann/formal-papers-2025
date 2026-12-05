module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.BarenblattAsymptotics
public import Papers.arxiv_2503_11770.BarenblattMoments
public import Papers.arxiv_2503_11770.Defs
public import Papers.arxiv_2503_11770.WassersteinAffine

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exact Fokker–Planck Distances, Divergences, and Moment–Asymptotic Bridges

Exact closed-form evaluations of the quadratic Wasserstein distance $W_2^2$, Tsallis–Rényi relative
entropy $\mathrm{H}_m$, and relative Fisher information $\mathrm{I}_m$ along location-scale
Barenblatt solutions `fpSolution` of the nonlinear Fokker–Planck equation (`\eqref{eq:FDEFPv}`,
`\eqref{needed.computations}`, `\eqref{eq:w2_exact_m>1}`, `\eqref{eq:W2_exact_mgeq1}`,
`\eqref{inequality-hm}`), together with exact identities equating Barenblatt moment integrals to
their closed-form asymptotic expressions.

## Main declarations

- Normalized Fokker–Planck measures & location-scale pushforward:
  `fpEquilibriumMeasure`, `fpSolutionConst`, `fpSolutionMeasure`, `fpSolutionMeasure_eq_map`,
  `isProbabilityMeasure_fpEquilibriumMeasure`, `memLp_two_id_fpEquilibriumMeasure`,
  `integral_id_fpEquilibriumMeasure_eq_zero`, `integral_comp_smul_add`.
- Exact moments and distances along `fpSolution`:
  `integral_norm_sq_mul_fpSolution`, `integral_fpSolution_rpow`,
  `wassersteinSq_fpSolution`, `tsallisRelEntropy_fpSolution`, `relFisherInfo_fpSolution`.
- Moment–asymptotic bridges:
  `fullSpaceBarenblatt_secondMoment_eq_formula`, `fullSpaceBarenblatt_rpow_eq_formula`,
  `compactBarenblatt_secondMoment_eq_formula`, `compactBarenblatt_rpow_eq_formula`,
  `compactBarenblatt_secondMoment_fixedExponent_eq`,
  `compactBarenblatt_rpow_fixedExponent_eq`.
-/

@[expose] public section

public noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Normalized Fokker–Planck equilibrium and solution measures -/

/-- Stationary probability measure $v_\infty(x)\,dx$ associated with `fpEquilibrium d m C`. -/
def fpEquilibriumMeasure (d : ℕ) (m C : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (fpEquilibrium d m C x))

/-- Solution profile constant $c = \alpha^{\alpha d(m - 1)} C$ matching `fpEquilibrium d m C`
in `\eqref{eq:vinf}`. -/
def fpSolutionConst (d : ℕ) (m C : ℝ) : ℝ :=
  let α := barenblattAlpha d m
  α ^ (α * (d : ℝ) * (m - 1)) * C

/-- Time-$t$ Fokker–Planck probability measure $v(t, x)\,dx$ with equilibrium constant $C$. -/
def fpSolutionMeasure (d : ℕ) (m C t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (fpSolution d m (fpSolutionConst d m C) t x₀ x))

private lemma fpEquilibrium_eq_fpSolution_const {d : ℕ} {m C : ℝ}
    (hα : 0 < barenblattAlpha d m) :
    let α := barenblattAlpha d m
    α ^ (-α * (d : ℝ) * (m - 1)) * fpSolutionConst d m C = C := by
  intro α
  dsimp only [fpSolutionConst, α]
  rw [← mul_assoc, ← Real.rpow_add hα,
    show -barenblattAlpha d m * (d : ℝ) * (m - 1) +
      barenblattAlpha d m * (d : ℝ) * (m - 1) = 0 by ring,
    Real.rpow_zero, one_mul]

private lemma fpSolution_eq_scaled_fpEquilibrium {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    let a := fpScaleA α t
    fpSolution d m (fpSolutionConst d m C) t x₀ x =
      a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - fpShiftH t x₀)) := by
  intro α a
  have hs := fpSolution_eq_locationScale (c := fpSolutionConst d m C) ht hm0 hm1 hα hden x₀ x
  dsimp only at hs
  rw [fpEquilibrium_eq_fpSolution_const hα] at hs
  exact hs

private lemma measurable_fpEquilibrium' (d : ℕ) (m C : ℝ) :
    Measurable (fpEquilibrium d m C) := by
  have h : fpEquilibrium d m C = fun x : EuclideanSpace ℝ (Fin d) ↦
      if m = 0 ∨ m = 1 then 0
      else (max (C + ((1 - m) / (2 * m)) * ‖x‖ ^ 2) 0) ^ (1 / (m - 1)) :=
    funext (fpEquilibrium_def d m C)
  rw [h]; split_ifs <;> fun_prop

/-- Volume transformation under $y \mapsto a \cdot y + h$ on $\mathbb{R}^d$ ($a > 0$). -/
private lemma map_smul_add_volume {d : ℕ} {a : ℝ} (ha : 0 < a)
    (h : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun y ↦ a • y + h) =
      ENNReal.ofReal (a ^ (-(d : ℝ))) • volume := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ a • y + h) =
      (fun z ↦ z + h) ∘ (fun y ↦ a • y) := rfl
  have hadd_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z + h) :=
    (Homeomorph.addRight h).continuous.measurable
  have hsmul : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun y ↦ a • y) =
      ENNReal.ofReal (a ^ (-(d : ℝ))) • volume := by
    ext s hs
    have hmap := Measure.map_apply (μ := volume) (continuous_const_smul a).measurable hs
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ a • y) ⁻¹' s = a⁻¹ • s := by
      ext y
      constructor
      · intro hy
        exact ⟨a • y, hy, inv_smul_smul₀ ha.ne' y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa [mem_preimage, smul_inv_smul₀ ha.ne'] using hz
    rw [hmap, hpre, Measure.addHaar_smul volume a⁻¹ s, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) d), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg ha.le, smul_apply, smul_eq_mul]
  rw [h1, ← Measure.map_map hadd_meas (continuous_const_smul a).measurable,
    hsmul, Measure.map_smul, (measurePreserving_add_right volume h).map_eq]
  exact hadd_meas.aemeasurable

private lemma integrable_comp_inv_smul_sub {d : ℕ} {a : ℝ} (ha : 0 < a)
    (h : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g (a⁻¹ • (x - h))) volume :=
  (hg.comp_smul (inv_ne_zero ha.ne')).comp_sub_right h

/-- Change-of-variables formula for Lebesgue integrals under $y \mapsto a \cdot y + h$ ($a > 0$). -/
theorem integral_comp_smul_add {d : ℕ} {a : ℝ} (ha : 0 < a)
    (h : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, a ^ (-(d : ℝ)) * g (a⁻¹ • (x - h)) = ∫ y, g y := by
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addRight h)
  have hφ_apply : ∀ y, φ y = a • y + h := fun _ ↦ rfl
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin d))).map φ =
      ENNReal.ofReal (a ^ (-(d : ℝ))) • volume := by
    have hfn : (⇑φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun y ↦ a • y + h := funext hφ_apply
    rw [hfn]
    exact map_smul_add_volume (d := d) ha h
  have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ g (a⁻¹ • (φ y - h))) = g := by
    funext y; simp [hφ_apply, add_sub_cancel_right, inv_smul_smul₀ ha.ne']
  calc
    ∫ x, a ^ (-(d : ℝ)) * g (a⁻¹ • (x - h)) =
        a ^ (-(d : ℝ)) * ∫ x, g (a⁻¹ • (x - h)) := integral_const_mul _ _
    _ = ∫ x, g (a⁻¹ • (x - h)) ∂(ENNReal.ofReal (a ^ (-(d : ℝ))) • volume) := by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    _ = ∫ x, g (a⁻¹ • (x - h)) ∂(volume.map φ) := by rw [hmap]
    _ = ∫ y, g (a⁻¹ • (φ y - h)) := φ.measurableEmbedding.integral_map _
    _ = ∫ y, g y := by rw [hcongr]

/-- Location-scale pushforward identity for `fpSolutionMeasure`: for $t > 0$,
`fpSolutionMeasure d m C t x₀` is the pushforward of `fpEquilibriumMeasure d m C` under
$y \mapsto a(t) y + h(t)$. -/
theorem fpSolutionMeasure_eq_map {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    fpSolutionMeasure d m C t x₀ =
      (fpEquilibriumMeasure d m C).map (fun y ↦ fpScaleA α t • y + fpShiftH t x₀) := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hmeas_v : Measurable (fpEquilibrium d m C) := measurable_fpEquilibrium' d m C
  have hmeas_T : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ a • y + h) :=
    (continuous_const_smul a).add continuous_const |>.measurable
  ext s hs
  rw [fpSolutionMeasure, fpEquilibriumMeasure,
    withDensity_apply _ hs, Measure.map_apply hmeas_T hs,
    withDensity_apply _ (hmeas_T hs)]
  have hpt : ∀ x, ENNReal.ofReal (fpSolution d m (fpSolutionConst d m C) t x₀ x) =
      ENNReal.ofReal (a ^ (-(d : ℝ))) *
        ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (x - h))) := by
    intro x
    have hloc := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0 hm1 hα hden x₀ x
    dsimp only at hloc
    rw [hloc, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpt, ← lintegral_indicator hs, ← lintegral_indicator (hmeas_T hs)]
  have hind_lhs : ∀ x, s.indicator (fun z ↦ ENNReal.ofReal (a ^ (-(d : ℝ))) *
      ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (z - h)))) x =
      ENNReal.ofReal (a ^ (-(d : ℝ))) *
        s.indicator (fun z ↦ ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (z - h)))) x := by
    intro x; by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [hind_lhs]
  have hmeas_ind : Measurable (s.indicator (fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (z - h))))) :=
    ((hmeas_v.comp ((continuous_const_smul a⁻¹).comp
      (continuous_id.sub continuous_const)).measurable).ennreal_ofReal).indicator hs
  rw [lintegral_const_mul _ hmeas_ind]
  have hmap := map_smul_add_volume (d := d) ha h
  have hlint := lintegral_map (μ := volume) (f := fun x ↦ (s.indicator (fun z ↦
      ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (z - h))))) x) hmeas_ind hmeas_T
  rw [hmap, lintegral_smul_measure] at hlint
  rw [smul_eq_mul] at hlint
  have hind : (fun y : EuclideanSpace ℝ (Fin d) ↦
      s.indicator (fun z ↦ ENNReal.ofReal (fpEquilibrium d m C (a⁻¹ • (z - h)))) (a • y + h)) =
      ((fun y ↦ a • y + h) ⁻¹' s).indicator
        (fun y ↦ ENNReal.ofReal (fpEquilibrium d m C y)) := by
    funext y
    by_cases hy : a • y + h ∈ s
    · have hy' : y ∈ (fun y ↦ a • y + h) ⁻¹' s := hy
      rw [indicator_of_mem hy, indicator_of_mem hy']
      simp [add_sub_cancel_right, inv_smul_smul₀ ha.ne']
    · have hy' : y ∉ (fun y ↦ a • y + h) ⁻¹' s := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  rw [hind] at hlint
  exact hlint

/-- `fpEquilibriumMeasure d m C` is a probability measure whenever `fpEquilibrium d m C` has unit
integral. -/
theorem isProbabilityMeasure_fpEquilibriumMeasure {d : ℕ} {m C : ℝ}
    (hint : Integrable (fpEquilibrium d m C) volume)
    (hmass : ∫ x, fpEquilibrium d m C x = 1) :
    IsProbabilityMeasure (fpEquilibriumMeasure d m C) := by
  refine ⟨?_⟩
  rw [fpEquilibriumMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (fpEquilibrium_nonneg d m C)),
    hmass, ENNReal.ofReal_one]

/-- `fpEquilibriumMeasure d m C` belongs to $L^2(\mathrm{id})$ whenever `fpEquilibrium d m C` has
finite second moment. -/
theorem memLp_two_id_fpEquilibriumMeasure {d : ℕ} {m C : ℝ}
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume) :
    MemLp id 2 (fpEquilibriumMeasure d m C) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, fpEquilibriumMeasure,
    integrable_withDensity_iff (measurable_fpEquilibrium' d m C).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hint2.congr (.of_forall fun x ↦ ?_)
  simp only [id_eq, mul_comm, ENNReal.toReal_ofReal (fpEquilibrium_nonneg d m C x)]

/-! ### Exact moments and distances along `fpSolution` -/

/-- Centered first moment vanishes for `fpEquilibrium d m C` by radial evenness. -/
theorem integral_id_fpEquilibriumMeasure_eq_zero {d : ℕ} {m C : ℝ} :
    ∫ x, x ∂(fpEquilibriumMeasure d m C) = 0 := by
  have hmeas : Measurable (fpEquilibrium d m C) := measurable_fpEquilibrium' d m C
  rw [fpEquilibriumMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heven : ∀ x : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (fpEquilibrium d m C (-x))).toReal • (-x) =
        -((ENNReal.ofReal (fpEquilibrium d m C x)).toReal • x) := by
    intro x
    have hv : fpEquilibrium d m C (-x) = fpEquilibrium d m C x := by
      simp [fpEquilibrium_def]
    rw [hv, smul_neg]
  have hneg := (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding.integral_map
    (μ := volume) (fun x : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (fpEquilibrium d m C x)).toReal • x)
  change ∫ y : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (fpEquilibrium d m C y)).toReal • y ∂(volume.map Neg.neg) =
    ∫ x : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal (fpEquilibrium d m C (-x))).toReal • (-x) at hneg
  rw [(Measure.measurePreserving_neg (G := EuclideanSpace ℝ (Fin d)) (μ := volume)).map_eq]
    at hneg
  simp_rw [heven] at hneg
  rw [integral_neg] at hneg
  have h2 : (2 : ℝ) •
      ∫ x : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (fpEquilibrium d m C x)).toReal • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma integrable_and_integral_fpEquilibrium_smul {d : ℕ} {m C : ℝ}
    (hint : Integrable (fpEquilibrium d m C) volume)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ fpEquilibrium d m C y • y) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin d), fpEquilibrium d m C y • y = 0 := by
  have hmeas : Measurable (fpEquilibrium d m C) := measurable_fpEquilibrium' d m C
  have hi : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ fpEquilibrium d m C y • y) volume := by
    refine (hint.add hint2).mono' ((hmeas.aestronglyMeasurable).smul aestronglyMeasurable_id)
      (.of_forall fun y ↦ ?_)
    have hv : 0 ≤ fpEquilibrium d m C y := fpEquilibrium_nonneg d m C y
    rw [norm_smul, Real.norm_of_nonneg hv]
    have hsq : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    calc
      fpEquilibrium d m C y * ‖y‖ ≤ fpEquilibrium d m C y * (1 + ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hv
      _ = fpEquilibrium d m C y + ‖y‖ ^ 2 * fpEquilibrium d m C y := by ring
  refine ⟨hi, ?_⟩
  have h0 := integral_id_fpEquilibriumMeasure_eq_zero (d := d) (m := m) (C := C)
  rw [fpEquilibriumMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h0
  exact Eq.trans (integral_congr_ae (.of_forall fun y ↦ by
    simp [ENNReal.toReal_ofReal (fpEquilibrium_nonneg d m C y)])) h0

private lemma integrable_and_integral_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume) (hmass : ∫ x, fpEquilibrium d m C x = 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fpSolution d m (fpSolutionConst d m C) t x₀) volume ∧
      ∫ x, fpSolution d m (fpSolutionConst d m C) t x₀ x = 1 := by
  set α := barenblattAlpha d m
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hcongr : fpSolution d m (fpSolutionConst d m C) t x₀ =
      fun x ↦ a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - h)) := by
    funext x
    exact fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0 hm1 hα hden x₀ x
  rw [hcongr]
  refine ⟨(integrable_comp_inv_smul_sub ha h hint).const_mul _, ?_⟩
  rw [integral_comp_smul_add ha h (fpEquilibrium d m C), hmass]

private lemma integrable_norm_sq_mul_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x) volume := by
  set α := barenblattAlpha d m
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hcongr : (fun x ↦ ‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x) = fun x ↦
      a ^ (-(d : ℝ)) *
        (‖a • (a⁻¹ • (x - h)) + h‖ ^ 2 * fpEquilibrium d m C (a⁻¹ • (x - h))) := by
    funext x
    have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0 hm1 hα hden x₀ x
    dsimp only at hs
    rw [hs, smul_inv_smul₀ ha.ne', sub_add_cancel]; ring
  rw [hcongr]
  have hy_lin := (integrable_and_integral_fpEquilibrium_smul hint hint2).1
  have hexp : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖a • y + h‖ ^ 2 * fpEquilibrium d m C y) volume := by
    refine (((hint.const_mul (‖h‖ ^ 2)).add (hint2.const_mul (a ^ 2))).add
      ((hy_lin.inner_const h).const_mul (2 * a))).congr (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha.le, mul_pow,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]; ring
  exact (integrable_comp_inv_smul_sub ha h hexp).const_mul _

/-- Exact second moment of `fpSolution` (`\eqref{needed.computations}`, right):
$\int_{\mathbb{R}^d} \|x\|^2 v(t, x)\,dx = \|h(t)\|^2 + a(t)^2 M_2$. -/
theorem integral_norm_sq_mul_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume) (hmass : ∫ x, fpEquilibrium d m C x = 1)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    ∫ x, ‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x =
      ‖fpShiftH t x₀‖ ^ 2 +
        (fpScaleA α t) ^ 2 * ∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hloc : ∀ x, ‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x =
      a ^ (-(d : ℝ)) * (‖a • (a⁻¹ • (x - h)) + h‖ ^ 2 *
        fpEquilibrium d m C (a⁻¹ • (x - h))) := by
    intro x
    have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0 hm1 hα hden x₀ x
    dsimp only at hs
    rw [hs, smul_inv_smul₀ ha.ne', sub_add_cancel]; ring
  simp_rw [hloc]
  rw [integral_comp_smul_add ha h (fun y ↦ ‖a • y + h‖ ^ 2 * fpEquilibrium d m C y)]
  have hexp : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖a • y + h‖ ^ 2 * fpEquilibrium d m C y =
        (‖h‖ ^ 2 * fpEquilibrium d m C y + a ^ 2 * (‖y‖ ^ 2 * fpEquilibrium d m C y)) +
          (2 * a) * ⟪h, fpEquilibrium d m C y • y⟫ := by
    intro y
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha.le, mul_pow,
      real_inner_comm h (a • y), real_inner_smul_right h y a,
      real_inner_smul_right h y (fpEquilibrium d m C y)]
    ring
  simp_rw [hexp]
  obtain ⟨hint_lin, hodd⟩ := integrable_and_integral_fpEquilibrium_smul hint hint2
  have hadd1 := integral_add
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖h‖ ^ 2 * fpEquilibrium d m C y + a ^ 2 * (‖y‖ ^ 2 * fpEquilibrium d m C y))
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ (2 * a) * ⟪h, fpEquilibrium d m C y • y⟫)
    ((hint.const_mul (‖h‖ ^ 2)).add (hint2.const_mul (a ^ 2)))
    ((hint_lin.const_inner h).const_mul (2 * a))
  have hadd2 := integral_add
    (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ 2 * fpEquilibrium d m C y)
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ a ^ 2 * (‖y‖ ^ 2 * fpEquilibrium d m C y))
    (hint.const_mul (‖h‖ ^ 2)) (hint2.const_mul (a ^ 2))
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inner hint_lin h, hodd, inner_zero_right, mul_zero, add_zero, hmass, mul_one]

/-- Exact $L^m$-mass power along `fpSolution` (`\eqref{needed.computations}`, left):
$\int_{\mathbb{R}^d} v(t, x)^m\,dx =
a(t)^{(2\alpha - 1)/\alpha} \int_{\mathbb{R}^d} v_\infty(y)^m\,dy$. -/
theorem integral_fpSolution_rpow {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : 0 < m) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    ∫ x, (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m =
      (fpScaleA α t) ^ ((2 * α - 1) / α) * ∫ y, (fpEquilibrium d m C y) ^ m := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hexp_eq : (d : ℝ) * (1 - m) = (2 * α - 1) / α := by
    dsimp only [α]
    rw [barenblattAlpha_of_ne hden]
    field_simp [hden]; ring
  have hpt : ∀ x, (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m =
      a ^ ((2 * α - 1) / α) *
        (a ^ (-(d : ℝ)) * (fpEquilibrium d m C (a⁻¹ • (x - h))) ^ m) := by
    intro x
    have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ x
    dsimp only [α, a, h] at hs
    rw [hs, Real.mul_rpow (by positivity) (fpEquilibrium_nonneg d m C _),
      ← Real.rpow_mul ha.le,
      show -(d : ℝ) * m = (d : ℝ) * (1 - m) + -(d : ℝ) by ring, hexp_eq,
      Real.rpow_add ha, mul_assoc]
  simp_rw [hpt]
  rw [integral_const_mul, integral_comp_smul_add ha h (fun y ↦ (fpEquilibrium d m C y) ^ m)]

/-- Exact squared quadratic Wasserstein distance along `fpSolution` (`\eqref{eq:w2_exact_m>1}` and
`\eqref{eq:W2_exact_mgeq1}`):
$W_2^2(\mu_t, \mu_\infty) = (a(t) - 1)^2 M_2 + \|x_0\|^2 e^{-2t}$. -/
theorem wassersteinSq_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume) (hmass : ∫ x, fpEquilibrium d m C x = 1)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C t x₀) =
      (fpScaleA α t - 1) ^ 2 * (∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y) +
        ‖x₀‖ ^ 2 * Real.exp (-2 * t) := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have : IsProbabilityMeasure (fpEquilibriumMeasure d m C) :=
    isProbabilityMeasure_fpEquilibriumMeasure hint hmass
  have hmem : MemLp id 2 (fpEquilibriumMeasure d m C) := memLp_two_id_fpEquilibriumMeasure hint2
  rw [fpSolutionMeasure_eq_map ht hm0 hm1 hα hden x₀,
    wassersteinSq_map_smul_add (fpEquilibriumMeasure d m C) hmem ha.le h,
    integral_id_fpEquilibriumMeasure_eq_zero, inner_zero_left, mul_zero, add_zero]
  have hmeas : Measurable (fpEquilibrium d m C) := measurable_fpEquilibrium' d m C
  have hm2 : ∫ x, ‖x‖ ^ 2 ∂(fpEquilibriumMeasure d m C) =
      ∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y := by
    rw [fpEquilibriumMeasure,
      integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (fpEquilibrium_nonneg d m C y), mul_comm]
  have hh2 : ‖h‖ ^ 2 = ‖x₀‖ ^ 2 * Real.exp (-2 * t) := by
    dsimp only [h]
    rw [fpShiftH_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      sq (Real.exp (-t)), ← Real.exp_add, show -t + -t = -2 * t by ring, mul_comm]
  rw [hm2, hh2]

/-- Exact Tsallis–Rényi relative entropy along `fpSolution` (`\eqref{inequality-hm}` setup):
$\mathrm{H}_m(v(t) \mid v_\infty) =
\frac{\alpha d}{2\alpha - 1}(1 - a(t)^{(2\alpha - 1)/\alpha}) N_m
+ \frac{a(t)^2 - 1}{2} M_2 + \frac{e^{-2t}\|x_0\|^2}{2}$. -/
theorem tsallisRelEntropy_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : 0 < m) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0) (h2α : 2 * barenblattAlpha d m - 1 ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume) (hmass : ∫ x, fpEquilibrium d m C x = 1)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume)
    (hintm : Integrable (fun x ↦ (fpEquilibrium d m C x) ^ m) volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) t x₀)
      (fpEquilibrium d m C) =
      (α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
          (∫ y, (fpEquilibrium d m C y) ^ m) +
        (((fpScaleA α t) ^ 2 - 1) / 2) * (∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y) +
        (Real.exp (-2 * t) * ‖x₀‖ ^ 2) / 2 := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hpref : 1 / (m - 1) = -(α * (d : ℝ) / (2 * α - 1)) := by
    have hd_m : (d : ℝ) * (1 - m) ≠ 0 := by
      intro h0
      apply h2α
      rw [barenblattAlpha_of_ne hden, h0]
      norm_num
    dsimp only [α]
    rw [barenblattAlpha_of_ne hden]
    field_simp [hm1_ne, hden, hd_m]; ring
  have hv2_int := integrable_norm_sq_mul_fpSolution (C := C) ht hm0.ne' hm1 hα hden hint hint2 x₀
  have hvm_int : Integrable
      (fun x ↦ (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m) volume := by
    have hcongr : (fun x ↦ (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m) = fun x ↦
        (a ^ (-(d : ℝ))) ^ m * ((fpEquilibrium d m C (a⁻¹ • (x - h))) ^ m) := by
      funext x
      have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ x
      dsimp only at hs
      rw [hs, Real.mul_rpow (by positivity) (fpEquilibrium_nonneg d m C _)]
    rw [hcongr]
    exact (integrable_comp_inv_smul_sub ha h hintm).const_mul _
  rw [tsallisRelEntropy_def]
  have hsub_all := integral_sub
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦
      (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m - (fpEquilibrium d m C x) ^ m)
    (g := fun x : EuclideanSpace ℝ (Fin d) ↦
      ((1 - m) / 2) *
        (‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x -
          ‖x‖ ^ 2 * fpEquilibrium d m C x))
    (hvm_int.sub hintm) ((hv2_int.sub hint2).const_mul ((1 - m) / 2))
  have hintg : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m -
        (fpEquilibrium d m C x) ^ m -
        (1 - m) / 2 * ‖x‖ ^ 2 *
          (fpSolution d m (fpSolutionConst d m C) t x₀ x - fpEquilibrium d m C x)) =
      fun x ↦
        ((fpSolution d m (fpSolutionConst d m C) t x₀ x) ^ m - (fpEquilibrium d m C x) ^ m) -
          ((1 - m) / 2) *
            (‖x‖ ^ 2 * fpSolution d m (fpSolutionConst d m C) t x₀ x -
              ‖x‖ ^ 2 * fpEquilibrium d m C x) := funext fun _ ↦ by ring
  have hfac : 1 / (m - 1) * ((1 - m) / 2) = -(1 / 2) := by
    field_simp [hm1_ne]; ring
  rw [hintg, hsub_all, integral_sub hvm_int hintm, integral_const_mul,
    integral_sub hv2_int hint2,
    integral_fpSolution_rpow ht hm0 hm1 hα hden x₀,
    integral_norm_sq_mul_fpSolution ht hm0.ne' hm1 hα hden hint hmass hint2 x₀,
    mul_sub, ← mul_assoc, hfac, hpref]
  have hh2 : ‖h‖ ^ 2 = Real.exp (-2 * t) * ‖x₀‖ ^ 2 := by
    dsimp only [h]
    rw [fpShiftH_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      sq (Real.exp (-t)), ← Real.exp_add, show -t + -t = -2 * t by ring, mul_comm]
  rw [hh2]
  dsimp only [α, a]
  ring

/-- Exact relative Fisher information along `fpSolution` (lines 538 & 703):
$\mathrm{I}_m(v(t)) = \|x_0\|^2 e^{-2t} + a(t)^2 (1 - a(t)^{-1/\alpha})^2 M_2$. -/
theorem relFisherInfo_fpSolution {d : ℕ} {m C t : ℝ} (ht : 0 < t)
    (hm0 : 0 < m) (hm1 : m ≠ 1) (hα : 0 < barenblattAlpha d m)
    (hden : 2 - (d : ℝ) * (1 - m) ≠ 0)
    (hint : Integrable (fpEquilibrium d m C) volume) (hmass : ∫ x, fpEquilibrium d m C x = 1)
    (hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let α := barenblattAlpha d m
    relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) t x₀) =
      ‖x₀‖ ^ 2 * Real.exp (-2 * t) +
        (fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
          ∫ y, ‖y‖ ^ 2 * fpEquilibrium d m C y := by
  intro α
  set a := fpScaleA α t
  set h := fpShiftH t x₀
  set v := fpSolution d m (fpSolutionConst d m C) t x₀
  have ha : 0 < a := fpScaleA_pos hα ht
  have hm1_ne : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hα_eq : α = 1 / (2 - (d : ℝ) * (1 - m)) := barenblattAlpha_of_ne hden
  have hexp_a : a ^ (-(d : ℝ) * (m - 1)) * (a⁻¹) ^ 2 = a ^ (-1 / α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast (a ^ (-1 : ℝ)),
      ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    congr 1; push_cast; rw [hα_eq]; field_simp [hden]; ring
  have hpt_integrand : ∀ x : EuclideanSpace ℝ (Fin d),
      v x * ‖x + (m / (m - 1)) • gradient (fun y ↦ (v y) ^ (m - 1)) x‖ ^ 2 =
        v x * ‖x - a ^ (-1 / α) • (x - h)‖ ^ 2 := by
    intro x
    set q : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ C + ((1 - m) / (2 * m)) * ‖a⁻¹ • (y - h)‖ ^ 2
    by_cases hq : 0 < q x
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < q y} :=
        isOpen_lt continuous_const (by unfold q; fun_prop)
      have hev : (fun y ↦ (v y) ^ (m - 1)) =ᶠ[𝓝 x]
          (fun y ↦ a ^ (-(d : ℝ) * (m - 1)) * q y) := by
        filter_upwards [hopen.mem_nhds hq] with y hy
        have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ y
        dsimp only at hs
        change v y = a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (y - h)) at hs
        rw [hs, fpEquilibrium_of_ne hm0.ne' hm1,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_max_right _ _) _),
          ← Real.rpow_mul ha.le, max_eq_left hy.le, ← Real.rpow_mul hy.le,
          one_div_mul_cancel hm1_ne, Real.rpow_one]
      have hgrad_norm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - h‖ ^ 2)
          ((2 : ℝ) • (x - h)) x := by
        simpa using TauCeti.hasGradientAt_norm_sq_sub h x
      have hgrad_q : HasGradientAt q (((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2) • (x - h)) x := by
        have hq_eq : q = fun y ↦ C + ((1 - m) / (2 * m) * (a⁻¹) ^ 2) * ‖y - h‖ ^ 2 := by
          funext y; dsimp only [q]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow]; ring
        rw [hq_eq, show ((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2) • (x - h) =
          ((1 - m) / (2 * m) * (a⁻¹) ^ 2) • ((2 : ℝ) • (x - h)) by rw [smul_smul]]
        have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
            ((1 - m) / (2 * m) * (a⁻¹) ^ 2) * ‖y - h‖ ^ 2)
            (((1 - m) / (2 * m) * (a⁻¹) ^ 2) • ((2 : ℝ) • (x - h))) x := by
          have hfd := HasFDerivAt.const_mul hgrad_norm ((1 - m) / (2 * m) * (a⁻¹) ^ 2)
          rw [← map_smul] at hfd
          exact hfd
        exact h1.const_add C
      have hgrad_v : HasGradientAt (fun y ↦ (v y) ^ (m - 1))
          ((a ^ (-(d : ℝ) * (m - 1)) * ((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2)) • (x - h)) x := by
        rw [show (a ^ (-(d : ℝ) * (m - 1)) * ((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2)) • (x - h) =
          (a ^ (-(d : ℝ) * (m - 1))) • (((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2) • (x - h)) by
          rw [smul_smul]]
        have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
            a ^ (-(d : ℝ) * (m - 1)) * q y)
            ((a ^ (-(d : ℝ) * (m - 1))) • (((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2) • (x - h))) x := by
          have hfd := HasFDerivAt.const_mul hgrad_q (a ^ (-(d : ℝ) * (m - 1)))
          rw [← map_smul] at hfd
          exact hfd
        exact h1.congr_of_eventuallyEq hev
      dsimp only [v]
      rw [hgrad_v.gradient, smul_smul]
      have hcoeff : (m / (m - 1)) *
          (a ^ (-(d : ℝ) * (m - 1)) * ((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2)) = -(a ^ (-1 / α)) := by
        calc
          (m / (m - 1)) * (a ^ (-(d : ℝ) * (m - 1)) * ((1 - m) / (2 * m) * (a⁻¹) ^ 2 * 2)) =
              -((m / (m - 1)) * ((m - 1) / (2 * m)) * 2) *
                (a ^ (-(d : ℝ) * (m - 1)) * (a⁻¹) ^ 2) := by ring
          _ = -1 * a ^ (-1 / α) := by
              rw [hexp_a]; field_simp [hm0.ne', hm1_ne]
          _ = -(a ^ (-1 / α)) := by ring
      rw [hcoeff, neg_smul, ← sub_eq_add_neg]
    · have hv0 : v x = 0 := by
        have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ x
        dsimp only at hs
        change v x = a ^ (-(d : ℝ)) * fpEquilibrium d m C (a⁻¹ • (x - h)) at hs
        rw [hs, fpEquilibrium_of_ne hm0.ne' hm1, max_eq_right (not_lt.mp hq),
          Real.zero_rpow (one_div_ne_zero hm1_ne), mul_zero]
      simp [hv0]
  rw [relFisherInfo_def]
  simp_rw [hpt_integrand]
  set r := a ^ (-1 / α)
  have hexp_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      v x * ‖x - r • (x - h)‖ ^ 2 =
        ((1 - r) ^ 2 * (‖x‖ ^ 2 * v x) + (r ^ 2 * ‖h‖ ^ 2) * v x) +
          (2 * (1 - r) * r) * (v x * ⟪x, h⟫) := by
    intro x
    have hvec : x - r • (x - h) = (1 - r) • x + r • h := by module
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hexp_sq]
  obtain ⟨hv_int, hv_mass⟩ :=
    integrable_and_integral_fpSolution (C := C) ht hm0.ne' hm1 hα hden hint hmass x₀
  have hv2_int := integrable_norm_sq_mul_fpSolution (C := C) ht hm0.ne' hm1 hα hden hint hint2 x₀
  obtain ⟨hy_lin, hodd⟩ := integrable_and_integral_fpEquilibrium_smul hint hint2
  have hv_inner_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ v x * ⟪x, h⟫) volume := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ v x * ⟪x, h⟫) = fun x ↦
        a ^ (-(d : ℝ)) *
          (fpEquilibrium d m C (a⁻¹ • (x - h)) * ⟪a • (a⁻¹ • (x - h)) + h, h⟫) := by
      funext x
      have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ x
      dsimp only [v] at hs ⊢
      rw [hs, smul_inv_smul₀ ha.ne', sub_add_cancel]; ring
    rw [hcongr]
    have hexp_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        fpEquilibrium d m C y * ⟪a • y + h, h⟫) volume := by
      refine (((hy_lin.inner_const h).const_mul a).add
        (hint.const_mul (‖h‖ ^ 2))).congr (.of_forall fun y ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      ring
    exact (integrable_comp_inv_smul_sub ha h hexp_y).const_mul _
  have hv_inner_val : ∫ x : EuclideanSpace ℝ (Fin d), v x * ⟪x, h⟫ = ‖h‖ ^ 2 := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ v x * ⟪x, h⟫) = fun x ↦
        a ^ (-(d : ℝ)) *
          (fpEquilibrium d m C (a⁻¹ • (x - h)) * ⟪a • (a⁻¹ • (x - h)) + h, h⟫) := by
      funext x
      have hs := fpSolution_eq_scaled_fpEquilibrium (C := C) ht hm0.ne' hm1 hα hden x₀ x
      dsimp only [v] at hs ⊢
      rw [hs, smul_inv_smul₀ ha.ne', sub_add_cancel]; ring
    rw [hcongr, integral_comp_smul_add ha h (fun y ↦ fpEquilibrium d m C y * ⟪a • y + h, h⟫)]
    have hexp_y : ∀ y : EuclideanSpace ℝ (Fin d),
        fpEquilibrium d m C y * ⟪a • y + h, h⟫ =
          a * ⟪h, fpEquilibrium d m C y • y⟫ + ‖h‖ ^ 2 * fpEquilibrium d m C y := by
      intro y
      rw [inner_add_left, real_inner_comm h (a • y), real_inner_smul_right h y a,
        real_inner_smul_right h y (fpEquilibrium d m C y), real_inner_self_eq_norm_sq]
      ring
    simp_rw [hexp_y]
    have hodd' : ∫ y : EuclideanSpace ℝ (Fin d), ⟪h, fpEquilibrium d m C y • y⟫ = 0 := by
      rw [integral_inner hy_lin h, hodd, inner_zero_right]
    have hadd_in := integral_add
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ a * ⟪h, fpEquilibrium d m C y • y⟫)
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ 2 * fpEquilibrium d m C y)
      ((hy_lin.const_inner h).const_mul a) (hint.const_mul (‖h‖ ^ 2))
    rw [hadd_in, integral_const_mul, hodd', mul_zero, zero_add, integral_const_mul, hmass, mul_one]
  rw [integral_add
      (f := fun x ↦ (1 - r) ^ 2 * (‖x‖ ^ 2 * v x) + (r ^ 2 * ‖h‖ ^ 2) * v x)
      (g := fun x ↦ (2 * (1 - r) * r) * (v x * ⟪x, h⟫))
      ((hv2_int.const_mul _).add (hv_int.const_mul _)) (hv_inner_int.const_mul _),
    integral_add
      (f := fun x ↦ (1 - r) ^ 2 * (‖x‖ ^ 2 * v x))
      (g := fun x ↦ (r ^ 2 * ‖h‖ ^ 2) * v x)
      (hv2_int.const_mul _) (hv_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hv_inner_val, hv_mass, mul_one,
    integral_norm_sq_mul_fpSolution ht hm0.ne' hm1 hα hden hint hmass hint2 x₀]
  have hh2 : ‖h‖ ^ 2 = ‖x₀‖ ^ 2 * Real.exp (-2 * t) := by
    dsimp only [h]
    rw [fpShiftH_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
      sq (Real.exp (-t)), ← Real.exp_add, show -t + -t = -2 * t by ring, mul_comm]
  rw [hh2]
  ring

/-! ### Bridges between exact moment integrals and closed-form asymptotic formulas -/

/-- Exact identification of the fast-diffusion second moment with `fdeSecondMomentFormula`. -/
theorem fullSpaceBarenblatt_secondMoment_eq_formula {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 1 / 2 < α) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    ∫ x, ‖x‖ ^ 2 * fullSpaceBarenblatt d p b x = fdeSecondMomentFormula d α := by
  intro m p b
  rw [integral_fullSpaceBarenblatt_secondMoment_of_alpha hd hα hdα, fdeSecondMomentFormula_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα0 : α ≠ 0 := by linarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hb_eq : (1 - barenblattExponentOfAlpha d α) / (2 * barenblattExponentOfAlpha d α) =
      (2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1)) := by
    rw [barenblattExponentOfAlpha_of_ne (by omega) hα0]
    field_simp [hd0, hα0]
    congr 1; ring
  rw [hb_eq]
  congr 2; congr 1
  field_simp [h2α]

/-- Exact identification of the fast-diffusion $L^m$-mass power with `fdeMassPowFormula`. -/
theorem fullSpaceBarenblatt_rpow_eq_formula {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 1 / 2 < α) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    ∫ x, (fullSpaceBarenblatt d p b x) ^ m = fdeMassPowFormula d α := by
  intro m p b
  rw [integral_fullSpaceBarenblatt_rpow_of_alpha hd hα hdα, fdeMassPowFormula_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα0 : α ≠ 0 := by linarith
  have h2α : 2 * α - 1 ≠ 0 := by linarith
  have hb_eq : (1 - barenblattExponentOfAlpha d α) / (2 * barenblattExponentOfAlpha d α) =
      (2 * α - 1) / (2 * (α * ((d : ℝ) - 2) + 1)) := by
    rw [barenblattExponentOfAlpha_of_ne (by omega) hα0]
    field_simp [hd0, hα0]
    congr 1; ring
  rw [hb_eq]
  congr 2; congr 1
  field_simp [h2α]

/-- Exact identification of the porous-medium fixed-$\alpha$ second moment with
`pmeSecondMomentFormula`. -/
theorem compactBarenblatt_secondMoment_eq_formula {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / 2) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, ‖x‖ ^ 2 * compactBarenblatt d p b x = pmeSecondMomentFormula d α := by
  intro m p b
  rw [integral_compactBarenblatt_secondMoment_of_alpha hd hα0 hα, pmeSecondMomentFormula_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : barenblattExponentOfAlpha d α - 1 = (1 - 2 * α) / ((d : ℝ) * α) := by
    rw [barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne']; ring
  have hb_eq : (barenblattExponentOfAlpha d α - 1) / (2 * barenblattExponentOfAlpha d α) =
      (1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1)) := by
    rw [barenblattExponentOfAlpha_of_ne (by omega) hα0.ne']
    field_simp [hd0, hα0.ne']
    congr 1; ring
  have hexp_pi : -(d : ℝ) * (barenblattExponentOfAlpha d α - 1) * α = -(1 - 2 * α) := by
    rw [hm1]; field_simp [hd0, hα0.ne']
  rw [hexp_pi, hb_eq]

/-- Exact identification of the porous-medium fixed-$\alpha$ $L^m$-mass power with
`pmeMassPowFormula`. -/
theorem compactBarenblatt_rpow_eq_formula {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / 2) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, (compactBarenblatt d p b x) ^ m = pmeMassPowFormula d α := by
  intro m p b
  rw [integral_compactBarenblatt_rpow_of_alpha hd hα0 hα, pmeMassPowFormula_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : barenblattExponentOfAlpha d α - 1 = (1 - 2 * α) / ((d : ℝ) * α) := by
    rw [barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne']; ring
  have hb_eq : (barenblattExponentOfAlpha d α - 1) / (2 * barenblattExponentOfAlpha d α) =
      (1 - 2 * α) / (2 * (α * ((d : ℝ) - 2) + 1)) := by
    rw [barenblattExponentOfAlpha_of_ne (by omega) hα0.ne']
    field_simp [hd0, hα0.ne']
    congr 1; ring
  have hexp_b : (d : ℝ) * (barenblattExponentOfAlpha d α - 1) * α = 1 - 2 * α := by
    rw [hm1]; field_simp [hd0, hα0.ne']
  rw [hexp_b, hb_eq]

/-- Exact identification of the porous-medium fixed-$m$ second moment with
`pmeFixedExpSecondMoment`. -/
theorem compactBarenblatt_secondMoment_fixedExponent_eq {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) :
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, ‖x‖ ^ 2 * compactBarenblatt d p b x = pmeFixedExpSecondMoment d m := by
  intro p b
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hp : 0 < p := one_div_pos.mpr hm1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [integral_compactBarenblatt_secondMoment_fixedExponent hd hm, pmeFixedExpSecondMoment_def]
  dsimp only [p]
  congr 1
  rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
    show 1 / (m - 1) + 1 + ((d : ℝ) / 2 + 1) = (1 / (m - 1) + 1 + (d : ℝ) / 2) + 1 by ring,
    Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0),
    Real.Gamma_add_one (by positivity : 1 / (m - 1) + 1 + (d : ℝ) / 2 ≠ 0)]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < 1 / (m - 1) + 1 + (d : ℝ) / 2)).ne',
    (show 2 * (1 / (m - 1)) + 2 + (d : ℝ) ≠ 0 by positivity)]

/-- Exact identification of the porous-medium fixed-$m$ $L^m$-mass power with
`pmeFixedExpMassPow`. -/
theorem compactBarenblatt_rpow_fixedExponent_eq {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) :
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, (compactBarenblatt d p b x) ^ m = pmeFixedExpMassPow d m := by
  intro p b
  rw [integral_compactBarenblatt_rpow_fixedExponent hd hm, pmeFixedExpMassPow_def]

end Papers.arxiv_2503_11770
end
