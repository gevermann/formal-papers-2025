module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2511_03353.MainResults

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Riesz Power-Law Potentials and Joint Non-Vacuity

Formalization of the power-law (Riesz) application of Theorem 2 in Section 1.2 of
`arXiv:2511.03353v1` (`localopt_with_CM_all.tex`, lines 400–406):
- Explicit Bernstein measure `rieszBernsteinMeasure` with density
  `π^(s/2) α^(s/2 - 1) / Γ(s/2)` (`eq:Ws`, `bernsteinMeasure_rieszPot`).
- Infinite energy for `0 ≤ s ≤ 2` (`configEnergy_rieszPot_eq_top_of_le_two`) and finite
  energy for `s > 2` (`configEnergy_rieszPot_hexSubmodule_ne_top`).
- Local optimality of `A₂` for every Riesz potential `f_s` (`hexagonal_local_optimal_riesz`)
  and uniform local optimality over compact subsets of `(2, ∞)`
  (`hexagonal_local_optimal_riesz_compact`).
- Explicit joint non-vacuity checks for the uniform Theorem 2 hypotheses and for nonzero
  periodic perturbations (`nonvacuity_uniform_cmsd_family`,
  `nonvacuity_nonzero_periodic_perturbation`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

/-! ### Part 1: Riesz Bernstein Measure (`eq:Ws`) -/

section RieszMeasure

/-- Density `α ↦ π^(s/2) α^(s/2 - 1) / Γ(s/2)` of the Bernstein measure `W_s` for the Riesz
potential `f_s(r) = r^(-s)` (`eq:Ws`). -/
noncomputable def rieszDensity (s α : ℝ) : ℝ :=
  Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2)

theorem rieszDensity_def (s α : ℝ) :
    rieszDensity s α = Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2) := by rfl

/-- Explicit Bernstein measure `W_s` on `[0, ∞)` for the Riesz potential `f_s(r) = r^(-s)`
(`eq:Ws`), pushed forward from `(volume.restrict (Set.Ioi 0)).withDensity (rieszDensity s)`
along `Real.toNNReal`. -/
noncomputable def rieszBernsteinMeasure (s : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun α : ℝ ↦ ENNReal.ofReal (rieszDensity s α))).map Real.toNNReal

theorem rieszBernsteinMeasure_def (s : ℝ) :
    rieszBernsteinMeasure s =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun α : ℝ ↦ ENNReal.ofReal (rieszDensity s α))).map Real.toNNReal := by rfl

private lemma rieszDensity_nonneg {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    0 ≤ rieszDensity s α := by
  rw [rieszDensity_def]
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg hα.le _)) hG.le

private lemma measurable_rieszDensity (s : ℝ) : Measurable (rieszDensity s) := by
  unfold rieszDensity
  exact (measurable_const.mul (measurable_id.pow_const _)).div_const _

private lemma measurable_ofReal_rieszDensity (s : ℝ) :
    Measurable (fun α : ℝ ↦ ENNReal.ofReal (rieszDensity s α)) :=
  ENNReal.measurable_ofReal.comp (measurable_rieszDensity s)

private lemma integrableOn_exp_mul_rpow_Ioi {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    IntegrableOn (fun α : ℝ ↦ Real.exp (-c * α) * α ^ (t - 1)) (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (t - 1)) (Set.Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent ht
  have hcomp : IntegrableOn (fun α : ℝ ↦ Real.exp (-(c * α)) * (c * α) ^ (t - 1))
      (Set.Ioi (0 : ℝ)) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun x : ℝ ↦ Real.exp (-x) * x ^ (t - 1)) (c := 0) hc).mpr
      (by simpa [mul_zero] using h1)
  have hscale : IntegrableOn
      (fun α : ℝ ↦ c ^ (-(t - 1)) * (Real.exp (-(c * α)) * (c * α) ^ (t - 1)))
      (Set.Ioi (0 : ℝ)) volume := hcomp.const_mul (c ^ (-(t - 1)))
  refine hscale.congr_fun (fun α hα ↦ ?_) measurableSet_Ioi
  have hαp : 0 < α := Set.mem_Ioi.mp hα
  dsimp only
  rw [Real.mul_rpow hc.le hαp.le]
  have hcancel : c ^ (-(t - 1)) * c ^ (t - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  rw [show -(c * α) = -c * α by ring]
  calc c ^ (-(t - 1)) * (Real.exp (-c * α) * (c ^ (t - 1) * α ^ (t - 1)))
      = (c ^ (-(t - 1)) * c ^ (t - 1)) * (Real.exp (-c * α) * α ^ (t - 1)) := by ring
    _ = Real.exp (-c * α) * α ^ (t - 1) := by rw [hcancel, one_mul]

private lemma integral_exp_mul_rpow_Ioi {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ∫ α in Set.Ioi (0 : ℝ), Real.exp (-c * α) * α ^ (t - 1) =
      c ^ (-t) * Real.Gamma t := by
  have hGamma : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (t - 1) = Real.Gamma t :=
    (Real.Gamma_eq_integral ht).symm
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-x) * x ^ (t - 1)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul, hGamma] at hsub
  have hfac : ∀ α ∈ Set.Ioi (0 : ℝ),
      Real.exp (-c * α) * α ^ (t - 1) =
        c ^ (1 - t) * (Real.exp (-(c * α)) * (c * α) ^ (t - 1)) := fun α hα ↦ by
    have hαp : 0 < α := Set.mem_Ioi.mp hα
    rw [Real.mul_rpow hc.le hαp.le]
    have hcancel : c ^ (1 - t) * c ^ (t - 1) = 1 := by
      rw [← Real.rpow_add hc, show (1 - t) + (t - 1) = 0 by ring, Real.rpow_zero]
    rw [show -(c * α) = -c * α by ring]
    calc Real.exp (-c * α) * α ^ (t - 1)
        = (c ^ (1 - t) * c ^ (t - 1)) * (Real.exp (-c * α) * α ^ (t - 1)) := by
          rw [hcancel, one_mul]
      _ = c ^ (1 - t) * (Real.exp (-c * α) * (c ^ (t - 1) * α ^ (t - 1))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfac, integral_const_mul, hsub]
  rw [← mul_assoc, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
  congr 2; ring

private lemma integrable_rieszBernsteinMeasure_iff {s : ℝ} (hs : 0 < s)
    {g : ℝ≥0 → ℝ} (hg : AEStronglyMeasurable g (rieszBernsteinMeasure s)) :
    Integrable g (rieszBernsteinMeasure s) ↔
      IntegrableOn (fun α : ℝ ↦ rieszDensity s α * g (Real.toNNReal α))
        (Set.Ioi (0 : ℝ)) volume := by
  have hmeas_nn : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
  rw [rieszBernsteinMeasure_def, integrable_map_measure hg hmeas_nn.aemeasurable]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (measurable_ofReal_rieszDensity s).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  rw [ENNReal.toReal_ofReal (rieszDensity_nonneg hs hα), smul_eq_mul, Function.comp_apply]

private lemma integral_rieszBernsteinMeasure {s : ℝ} (hs : 0 < s)
    {g : ℝ≥0 → ℝ} (hg : AEStronglyMeasurable g (rieszBernsteinMeasure s)) :
    ∫ α : ℝ≥0, g α ∂(rieszBernsteinMeasure s) =
      ∫ α in Set.Ioi (0 : ℝ), rieszDensity s α * g (Real.toNNReal α) := by
  have hmeas_nn : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
  rw [rieszBernsteinMeasure_def, integral_map hmeas_nn.aemeasurable hg]
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_rieszDensity s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
  rw [ENNReal.toReal_ofReal (rieszDensity_nonneg hs hα), smul_eq_mul]

private lemma setIntegral_rieszBernsteinMeasure_Ici {s : ℝ} (hs : 0 < s) {a : ℝ≥0} (ha : 0 < a)
    {g : ℝ≥0 → ℝ} (hg : AEStronglyMeasurable g (rieszBernsteinMeasure s)) :
    ∫ α in Set.Ici a, g α ∂(rieszBernsteinMeasure s) =
      ∫ α in Set.Ici (a : ℝ), rieszDensity s α * g (Real.toNNReal α) := by
  rw [← integral_indicator measurableSet_Ici,
    integral_rieszBernsteinMeasure hs (hg.indicator measurableSet_Ici)]
  have hind : ∀ α ∈ Set.Ioi (0 : ℝ),
      rieszDensity s α * (Set.Ici a).indicator g (Real.toNNReal α) =
        (Set.Ici (a : ℝ)).indicator (fun α : ℝ ↦ rieszDensity s α * g (Real.toNNReal α)) α :=
    fun α hα ↦ by
      have hiff : Real.toNNReal α ∈ Set.Ici a ↔ α ∈ Set.Ici (a : ℝ) := by
        simp only [Set.mem_Ici, ← NNReal.coe_le_coe, Real.coe_toNNReal α (Set.mem_Ioi.mp hα).le]
      by_cases hmem : α ∈ Set.Ici (a : ℝ)
      · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici (a : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ici (a : ℝ) :=
    Set.inter_eq_left.mpr fun α hα ↦ (NNReal.coe_pos.mpr ha).trans_le hα
  rw [hinter]

private lemma setIntegral_rieszBernsteinMeasure_Ioo {s : ℝ} (hs : 0 < s) (b : ℝ≥0)
    {g : ℝ≥0 → ℝ} (hg : AEStronglyMeasurable g (rieszBernsteinMeasure s)) :
    ∫ α in Set.Ioo (0 : ℝ≥0) b, g α ∂(rieszBernsteinMeasure s) =
      ∫ α in Set.Ioo (0 : ℝ) (b : ℝ), rieszDensity s α * g (Real.toNNReal α) := by
  rw [← integral_indicator measurableSet_Ioo,
    integral_rieszBernsteinMeasure hs (hg.indicator measurableSet_Ioo)]
  have hind : ∀ α ∈ Set.Ioi (0 : ℝ),
      rieszDensity s α * (Set.Ioo (0 : ℝ≥0) b).indicator g (Real.toNNReal α) =
        (Set.Ioo (0 : ℝ) (b : ℝ)).indicator
          (fun α : ℝ ↦ rieszDensity s α * g (Real.toNNReal α)) α :=
    fun α hα ↦ by
      have hαp : 0 < α := Set.mem_Ioi.mp hα
      have hiff : Real.toNNReal α ∈ Set.Ioo (0 : ℝ≥0) b ↔ α ∈ Set.Ioo (0 : ℝ) (b : ℝ) := by
        simp only [Set.mem_Ioo, ← NNReal.coe_lt_coe, NNReal.coe_zero,
          Real.coe_toNNReal α hαp.le]
      by_cases hmem : α ∈ Set.Ioo (0 : ℝ) (b : ℝ)
      · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo (0 : ℝ) (b : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (b : ℝ) :=
    Set.inter_eq_left.mpr fun α hα ↦ hα.1
  rw [hinter]

/-- Equation `(eq:Ws)`: for every `s > 0`, the Bernstein measure `W_s` of the Riesz potential
`f_s(r) = r^(-s)` has Lebesgue density `π^(s/2) α^(s/2 - 1) / Γ(s/2)` on `(0, ∞)`. -/
theorem bernsteinMeasure_rieszPot {s : ℝ} (hs : 0 < s) :
    bernsteinMeasure (rieszPot s) = rieszBernsteinMeasure s := by
  symm
  refine eq_bernsteinMeasure_of_representsGaussianMixture (isCMSDPotential_rieszPot hs.le) ?_
  rw [representsGaussianMixture_iff]
  have hcont_g : ∀ r : ℝ, Continuous (fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r) := fun r ↦ by
    change Continuous (fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * r ^ 2)); fun_prop
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [integrable_rieszBernsteinMeasure_iff hs (hcont_g r).aestronglyMeasurable]
    have hbase : IntegrableOn
        (fun α : ℝ ↦ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
          (Real.exp (-(Real.pi * r ^ 2) * α) * α ^ (s / 2 - 1)))
        (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_rpow_Ioi (c := Real.pi * r ^ 2) (t := s / 2)
        (by positivity [Real.pi_pos, hr]) (by linarith)).const_mul
        (Real.pi ^ (s / 2) / Real.Gamma (s / 2))
    refine hbase.congr_fun (fun α hα ↦ ?_) measurableSet_Ioi
    have hαp : 0 < α := Set.mem_Ioi.mp hα
    dsimp only
    rw [rieszDensity_def, gaussianPot_def, Real.coe_toNNReal α hαp.le,
      show -(Real.pi * r ^ 2) * α = -Real.pi * α * r ^ 2 by ring]
    ring
  · rw [integral_rieszBernsteinMeasure hs (hcont_g r).aestronglyMeasurable]
    have hcongr : ∀ α ∈ Set.Ioi (0 : ℝ),
        rieszDensity s α * gaussianPot (Real.toNNReal α : ℝ) r =
          (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
            (Real.exp (-(Real.pi * r ^ 2) * α) * α ^ (s / 2 - 1)) := fun α hα ↦ by
      have hαp : 0 < α := Set.mem_Ioi.mp hα
      rw [rieszDensity_def, gaussianPot_def, Real.coe_toNNReal α hαp.le,
        show -(Real.pi * r ^ 2) * α = -Real.pi * α * r ^ 2 by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_rpow_Ioi (c := Real.pi * r ^ 2) (t := s / 2)
        (by positivity [Real.pi_pos, hr]) (by linarith)]
    have hG : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg r), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, show (2 : ℕ) * -(s / 2) = -s by push_cast; ring, rieszPot_def]
    have hpi : Real.pi ^ (s / 2) * Real.pi ^ (-(s / 2)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
    calc r ^ (-s)
        = (Real.pi ^ (s / 2) * Real.pi ^ (-(s / 2))) * (Real.Gamma (s / 2) / Real.Gamma (s / 2)) *
            r ^ (-s) := by rw [hpi, div_self hG, one_mul, one_mul]
      _ = Real.pi ^ (s / 2) / Real.Gamma (s / 2) *
            (Real.pi ^ (-(s / 2)) * r ^ (-s) * Real.Gamma (s / 2)) := by ring

end RieszMeasure

/-! ### Part 2: Integrability Threshold at `s = 2` and Local Optimality -/

section RieszLocalOptimality

/-- For `s > 2`, `r ↦ r * f_s(r)` is integrable on `(1, ∞)`. -/
theorem rieszPot_integrableOn_of_two_lt {s : ℝ} (hs : 2 < s) :
    IntegrableOn (fun r : ℝ ↦ r * rieszPot s r) (Set.Ioi (1 : ℝ)) volume := by
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - s)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  refine h1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hrp : 0 < r := zero_lt_one.trans hr
  dsimp only
  rw [rieszPot_def, ← Real.rpow_one_add' hrp.le (by linarith : 1 + -s ≠ 0),
    show (1 : ℝ) + -s = 1 - s by ring]

/-- For `0 ≤ s ≤ 2`, `r ↦ r * f_s(r)` is not integrable on `(1, ∞)`. -/
theorem rieszPot_not_integrableOn_of_le_two {s : ℝ} (hs2 : s ≤ 2) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * rieszPot s r) (Set.Ioi (1 : ℝ)) volume := by
  intro hint
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - s)) (Set.Ioi (1 : ℝ)) volume := by
    refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hrp : 0 < r := zero_lt_one.trans hr
    dsimp only
    rw [rieszPot_def]
    calc r * r ^ (-s) = r ^ (1 : ℝ) * r ^ (-s) := by rw [Real.rpow_one]
      _ = r ^ (1 + -s) := (Real.rpow_add hrp 1 (-s)).symm
      _ = r ^ (1 - s) := by rw [sub_eq_add_neg]
  have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).mp h1
  linarith

/-- Section 1.2 (`L405`): when `0 ≤ s ≤ 2`, the Riesz interaction energy of `A₂ + p` is `+∞`
for every perturbation `p` with `‖p x‖ ≤ M < r_* / 2` (in particular for `A₂` itself). -/
theorem configEnergy_rieszPot_eq_top_of_le_two {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hM_lt : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    configEnergy (rieszPot s) (perturbedLattice p) = ⊤ :=
  configEnergy_eq_top_of_not_integrableOn (isCMSDPotential_rieszPot hs0)
    (rieszPot_not_integrableOn_of_le_two hs2) hM_lt hp

/-- For `s > 2`, the Riesz interaction energy of `A₂` is finite. -/
theorem configEnergy_rieszPot_hexSubmodule_ne_top {s : ℝ} (hs : 2 < s) :
    configEnergy (rieszPot s) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
  (configEnergy_hexSubmodule_ne_top_iff (isCMSDPotential_rieszPot (by linarith))).mpr
    (rieszPot_integrableOn_of_two_lt hs)

/-- Section 1.2 (`L405`): `A₂` is locally optimal for every Riesz power-law potential
`f_s(r) = r^(-s)` (`s ≥ 0`). -/
theorem hexagonal_local_optimal_riesz {s : ℝ} (hs : 0 ≤ s) :
    ∃ ε > 0, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2), (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
      configEnergy (rieszPot s) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
        configEnergy (rieszPot s) (perturbedLattice p) :=
  hexagonal_local_optimal_cmsd (isCMSDPotential_rieszPot hs)

private lemma cmsdCore_rieszPot_ge {s : ℝ} (hs : 2 < s) :
    (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * Real.exp (-2 * Real.pi * rStar ^ 2) ≤
      cmsdCore (rieszPot s) := by
  have hs0 : 0 < s := by linarith
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hcs_nn : 0 ≤ Real.pi ^ (s / 2) / Real.Gamma (s / 2) := by positivity [Real.pi_pos, hG]
  rw [cmsdCore_def, bernsteinMeasure_rieszPot hs0]
  have h2_nn : 0 ≤ ∫ α in Set.Ioo (0 : ℝ≥0) 1, Real.exp (-(Real.pi / (α : ℝ)) * rStar ^ 2)
      ∂(rieszBernsteinMeasure s) := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hcont : Continuous (fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * rStar ^ 2)) := by
    fun_prop
  rw [setIntegral_rieszBernsteinMeasure_Ici hs0 one_pos hcont.aestronglyMeasurable, NNReal.coe_one]
  have hbase0 : IntegrableOn
      (fun α : ℝ ↦ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        (Real.exp (-(Real.pi * rStar ^ 2) * α) * α ^ (s / 2 - 1)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_rpow_Ioi (c := Real.pi * rStar ^ 2) (t := s / 2)
      (by positivity [Real.pi_pos, rStar_pos]) (by linarith)).const_mul
      (Real.pi ^ (s / 2) / Real.Gamma (s / 2))
  have hint_full : IntegrableOn (fun α : ℝ ↦ rieszDensity s α *
      Real.exp (-Real.pi * (Real.toNNReal α : ℝ) * rStar ^ 2)) (Set.Ici (1 : ℝ)) volume := by
    refine (hbase0.mono_set (s := Set.Ici (1 : ℝ)) fun α hα ↦
      Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp hα))).congr_fun
      (fun α hα ↦ ?_) measurableSet_Ici
    have hα0 : 0 ≤ α := zero_le_one.trans hα
    dsimp only
    rw [rieszDensity_def, Real.coe_toNNReal α hα0,
      show -(Real.pi * rStar ^ 2) * α = -Real.pi * α * rStar ^ 2 by ring]
    ring
  have hIcc : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici (1 : ℝ) := fun _ h ↦ h.1
  have hmono_set := setIntegral_mono_set hint_full
    (ae_restrict_of_forall_mem measurableSet_Ici fun α hα ↦
      mul_nonneg (rieszDensity_nonneg hs0 (zero_lt_one.trans_le hα)) (Real.exp_pos _).le)
    (ae_of_all volume fun _ hx ↦ hIcc hx)
  have hIcc_lb : (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * Real.exp (-2 * Real.pi * rStar ^ 2) ≤
      ∫ α in Set.Icc (1 : ℝ) 2,
        rieszDensity s α * Real.exp (-Real.pi * (Real.toNNReal α : ℝ) * rStar ^ 2) := by
    have hconst : (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * Real.exp (-2 * Real.pi * rStar ^ 2) =
        ∫ _α in Set.Icc (1 : ℝ) 2,
          ((Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * Real.exp (-2 * Real.pi * rStar ^ 2)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1), smul_eq_mul]
      ring
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hint_full.mono_set hIcc) measurableSet_Icc fun α hα ↦ ?_
    have hα0 : 0 ≤ α := zero_le_one.trans hα.1
    rw [rieszDensity_def, Real.coe_toNNReal α hα0]
    have hpow : (1 : ℝ) ≤ α ^ (s / 2 - 1) := Real.one_le_rpow hα.1 (by linarith)
    have hexp : Real.exp (-2 * Real.pi * rStar ^ 2) ≤
        Real.exp (-Real.pi * α * rStar ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hpr : 0 ≤ Real.pi * rStar ^ 2 := by positivity [Real.pi_pos]
      nlinarith [hα.2]
    have hmul : Real.exp (-2 * Real.pi * rStar ^ 2) ≤
        α ^ (s / 2 - 1) * Real.exp (-Real.pi * α * rStar ^ 2) :=
      hexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hpow)
    calc Real.pi ^ (s / 2) / Real.Gamma (s / 2) * Real.exp (-2 * Real.pi * rStar ^ 2)
        ≤ Real.pi ^ (s / 2) / Real.Gamma (s / 2) *
            (α ^ (s / 2 - 1) * Real.exp (-Real.pi * α * rStar ^ 2)) :=
          mul_le_mul_of_nonneg_left hmul hcs_nn
      _ = Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2) *
            Real.exp (-Real.pi * α * rStar ^ 2) := by ring
  linarith

private lemma cmsdTail_rieszPot_le {s s₁ s₂ : ℝ} (hs₁ : 2 < s₁) (hle₁ : s₁ ≤ s) (hle₂ : s ≤ s₂)
    {α₀ α₁ : ℝ≥0} (hα₀_le1 : α₀ ≤ 1) (hα₁_ge1 : 1 ≤ α₁) :
    cmsdTail (rieszPot s) α₀ α₁ ≤
      (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        ((∫ α in Set.Ici (α₁ : ℝ), Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1)) +
         ((α₀ : ℝ) ^ (s₁ / 2 - 1) / (s₁ / 2 - 1))) := by
  have hs0 : 0 < s := by linarith
  have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hcs_nn : 0 ≤ Real.pi ^ (s / 2) / Real.Gamma (s / 2) := by positivity [Real.pi_pos, hG]
  rw [cmsdTail_def, bernsteinMeasure_rieszPot hs0]
  have hcont_hi : Continuous (fun α : ℝ≥0 ↦ Real.exp (-(Real.pi * (α : ℝ) / 2) * rStar ^ 2)) := by
    fun_prop
  have hmeas_lo : AEStronglyMeasurable (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) (rieszBernsteinMeasure s) :=
    (measurable_inv.comp NNReal.continuous_coe.measurable).aestronglyMeasurable
  rw [setIntegral_rieszBernsteinMeasure_Ici hs0 (zero_lt_one.trans_le hα₁_ge1)
        hcont_hi.aestronglyMeasurable,
      setIntegral_rieszBernsteinMeasure_Ioo hs0 α₀ hmeas_lo]
  have hhi_int : IntegrableOn
      (fun α : ℝ ↦ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1))
      (Set.Ici (α₁ : ℝ)) volume :=
    (integrableOn_exp_mul_rpow_Ioi (c := Real.pi * rStar ^ 2 / 2) (t := s₂ / 2)
      (by positivity [Real.pi_pos, rStar_pos]) (by linarith)).mono_set
      (fun α (hα : (α₁ : ℝ) ≤ α) ↦ show (0 : ℝ) < α by
        have : (1 : ℝ) ≤ (α₁ : ℝ) := by exact_mod_cast hα₁_ge1
        linarith)
  have hhi_base : IntegrableOn
      (fun α : ℝ ↦ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        (Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s / 2 - 1)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_rpow_Ioi (c := Real.pi * rStar ^ 2 / 2) (t := s / 2)
      (by positivity [Real.pi_pos, rStar_pos]) (by linarith)).const_mul
      (Real.pi ^ (s / 2) / Real.Gamma (s / 2))
  have hhi_int_s : IntegrableOn
      (fun α : ℝ ↦ rieszDensity s α *
        Real.exp (-(Real.pi * (Real.toNNReal α : ℝ) / 2) * rStar ^ 2))
      (Set.Ici (α₁ : ℝ)) volume := by
    refine (hhi_base.mono_set (s := Set.Ici (α₁ : ℝ)) fun α hα ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (NNReal.coe_pos.mpr (zero_lt_one.trans_le hα₁_ge1))
        (Set.mem_Ici.mp hα))).congr_fun (fun α hα ↦ ?_) measurableSet_Ici
    have hα1 : (1 : ℝ) ≤ α := (by exact_mod_cast hα₁_ge1 : (1 : ℝ) ≤ (α₁ : ℝ)).trans hα
    dsimp only
    rw [rieszDensity_def, Real.coe_toNNReal α (by linarith),
      show -(Real.pi * rStar ^ 2 / 2) * α = -(Real.pi * α / 2) * rStar ^ 2 by ring]
    ring
  have hhi_le :
      ∫ α in Set.Ici (α₁ : ℝ),
        rieszDensity s α * Real.exp (-(Real.pi * (Real.toNNReal α : ℝ) / 2) * rStar ^ 2) ≤
      (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        ∫ α in Set.Ici (α₁ : ℝ), Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hhi_int_s (hhi_int.const_mul _) measurableSet_Ici fun α hα ↦ ?_
    have hα1 : (1 : ℝ) ≤ α := (by exact_mod_cast hα₁_ge1 : (1 : ℝ) ≤ (α₁ : ℝ)).trans hα
    rw [rieszDensity_def, Real.coe_toNNReal α (by linarith),
      show -(Real.pi * rStar ^ 2 / 2) * α = -(Real.pi * α / 2) * rStar ^ 2 by ring]
    have hpow : α ^ (s / 2 - 1) ≤ α ^ (s₂ / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le hα1 (by linarith)
    calc Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2) *
            Real.exp (-(Real.pi * α / 2) * rStar ^ 2)
        = (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
            (Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * α ^ (s / 2 - 1)) := by ring
      _ ≤ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
            (Real.exp (-(Real.pi * α / 2) * rStar ^ 2) * α ^ (s₂ / 2 - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) hcs_nn
  have hlo_int_s₁ : IntegrableOn (fun α : ℝ ↦ α ^ (s₁ / 2 - 2))
      (Set.Ioo (0 : ℝ) (α₀ : ℝ)) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (α₀ : ℝ))
      (r := s₁ / 2 - 2) (by linarith)).1).mono_set Set.Ioo_subset_Ioc_self
  have hlo_int_s : IntegrableOn (fun α : ℝ ↦ rieszDensity s α * ((Real.toNNReal α : ℝ))⁻¹)
      (Set.Ioo (0 : ℝ) (α₀ : ℝ)) volume := by
    have hbase : IntegrableOn
        (fun α : ℝ ↦ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * α ^ (s / 2 - 2))
        (Set.Ioo (0 : ℝ) (α₀ : ℝ)) volume :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (α₀ : ℝ))
        (r := s / 2 - 2) (by linarith)).1).mono_set Set.Ioo_subset_Ioc_self).const_mul _
    refine hbase.congr_fun (fun α hα ↦ ?_) measurableSet_Ioo
    have hαp : 0 < α := hα.1
    dsimp only
    rw [rieszDensity_def, Real.coe_toNNReal α hαp.le, ← Real.rpow_neg_one α]
    have hcomb : α ^ (s / 2 - 1) * α ^ (-1 : ℝ) = α ^ (s / 2 - 2) := by
      rw [← Real.rpow_add hαp]; congr 1; ring
    calc Real.pi ^ (s / 2) / Real.Gamma (s / 2) * α ^ (s / 2 - 2)
        = Real.pi ^ (s / 2) / Real.Gamma (s / 2) * (α ^ (s / 2 - 1) * α ^ (-1 : ℝ)) := by
          rw [hcomb]
      _ = Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2) * α ^ (-1 : ℝ) := by ring
  have hlo_eval : ∫ α in Set.Ioo (0 : ℝ) (α₀ : ℝ), α ^ (s₁ / 2 - 2) =
      (α₀ : ℝ) ^ (s₁ / 2 - 1) / (s₁ / 2 - 1) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg α₀),
      integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (s₁ / 2 - 2 + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero, show s₁ / 2 - 2 + 1 = s₁ / 2 - 1 by ring]
  have hlo_le :
      ∫ α in Set.Ioo (0 : ℝ) (α₀ : ℝ), rieszDensity s α * ((Real.toNNReal α : ℝ))⁻¹ ≤
      (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * ((α₀ : ℝ) ^ (s₁ / 2 - 1) / (s₁ / 2 - 1)) := by
    rw [← hlo_eval, ← integral_const_mul]
    refine setIntegral_mono_on hlo_int_s (hlo_int_s₁.const_mul _) measurableSet_Ioo fun α hα ↦ ?_
    have hαp : 0 < α := hα.1
    have hα1 : α ≤ 1 := hα.2.le.trans (by exact_mod_cast hα₀_le1)
    rw [rieszDensity_def, Real.coe_toNNReal α hαp.le, ← Real.rpow_neg_one α]
    have hcomb : α ^ (s / 2 - 1) * α ^ (-1 : ℝ) = α ^ (s / 2 - 2) := by
      rw [← Real.rpow_add hαp]; congr 1; ring
    have hpow : α ^ (s / 2 - 2) ≤ α ^ (s₁ / 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hαp hα1 (by linarith)
    calc Real.pi ^ (s / 2) * α ^ (s / 2 - 1) / Real.Gamma (s / 2) * α ^ (-1 : ℝ)
        = (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * (α ^ (s / 2 - 1) * α ^ (-1 : ℝ)) := by ring
      _ = (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * α ^ (s / 2 - 2) := by rw [hcomb]
      _ ≤ (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) * α ^ (s₁ / 2 - 2) :=
          mul_le_mul_of_nonneg_left hpow hcs_nn
  linarith

/-- Verification of condition `(condiF)` of Theorem 2 for the family of Riesz potentials
`{f_s : s ∈ K}` on any compact subset `K ⊆ (2, ∞)`. -/
theorem riesz_compact_satisfies_condiF {K : Set ℝ} (hK : IsCompact K)
    (hK_gt : K ⊆ Set.Ioi (2 : ℝ)) :
    (∀ f ∈ rieszPot '' K, IsCMSDPotential f) ∧
    (∀ f ∈ rieszPot '' K, IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume) ∧
    (∀ f ∈ rieszPot '' K, 0 < cmsdCore f) ∧
    (∀ η > 0, ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0,
      ∀ f ∈ rieszPot '' K, cmsdTail f α₀ α₁ / cmsdCore f ≤ η) := by
  refine ⟨fun f ⟨s, hsK, hsf⟩ ↦ hsf ▸ isCMSDPotential_rieszPot (by
      have hs2 : 2 < s := Set.mem_Ioi.mp (hK_gt hsK); linarith),
    fun f ⟨s, hsK, hsf⟩ ↦ hsf ▸ rieszPot_integrableOn_of_two_lt (hK_gt hsK),
    fun f ⟨s, hsK, hsf⟩ ↦ ?_, fun η hη ↦ ?_⟩
  · subst hsf
    have hs : 2 < s := hK_gt hsK
    have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
    exact lt_of_lt_of_le (by positivity [Real.pi_pos, hG]) (cmsdCore_rieszPot_ge hs)
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, 1, fun _ ⟨_, h, _⟩ ↦ absurd h (Set.notMem_empty _)⟩
    obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hK.exists_isMinOn hKne continuousOn_id
    obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := hK.exists_isMaxOn hKne continuousOn_id
    have hs₁ : 2 < s₁ := hK_gt hs₁_mem
    have hs₂ : 2 < s₂ := hK_gt hs₂_mem
    let E0 : ℝ := Real.exp (-2 * Real.pi * rStar ^ 2)
    have hE0_pos : 0 < E0 := Real.exp_pos _
    have hdom : IntegrableOn
        (fun α : ℝ ↦ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1))
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_rpow_Ioi (c := Real.pi * rStar ^ 2 / 2) (t := s₂ / 2)
        (by positivity [Real.pi_pos, rStar_pos]) (by linarith)
    have htend_hi : Tendsto (fun n : ℕ ↦
        ∫ α in Set.Ici ((n + 1 : ℕ) : ℝ),
          Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ∫ α in Set.Ici ((n + 1 : ℕ) : ℝ),
            Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1)) =
          (fun n : ℕ ↦ ∫ α : ℝ, Set.indicator (Set.Ici ((n + 1 : ℕ) : ℝ))
            (fun α : ℝ ↦ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1)) α
            ∂(volume.restrict (Set.Ioi (0 : ℝ)))) := by
        ext n
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Set.Ici ((n + 1 : ℕ) : ℝ) ∩ Set.Ioi (0 : ℝ) =
            Set.Ici ((n + 1 : ℕ) : ℝ) :=
          Set.inter_eq_left.mpr fun α hα ↦ lt_of_lt_of_le (by positivity) hα
        rw [hinter]
      rw [heq]
      have ht := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (F := fun n : ℕ ↦ Set.indicator (Set.Ici ((n + 1 : ℕ) : ℝ))
          (fun α : ℝ ↦ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1)))
        (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun α : ℝ ↦ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1))
        (fun n ↦ hdom.aestronglyMeasurable.indicator measurableSet_Ici) hdom
        (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ by
          have hnn : 0 ≤ Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1) := by
            positivity [Set.mem_Ioi.mp hα]
          by_cases hmem : α ∈ Set.Ici ((n + 1 : ℕ) : ℝ)
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hnn]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hnn)
        (Filter.Eventually.of_forall fun α ↦ tendsto_const_nhds.congr' (by
          obtain ⟨N, hN⟩ := exists_nat_gt α
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have hnot : α ∉ Set.Ici ((n + 1 : ℕ) : ℝ) := by
            simp only [Set.mem_Ici, not_le, Nat.cast_add, Nat.cast_one]
            have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          dsimp only
          rw [Set.indicator_of_notMem hnot]))
      simpa using ht
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp htend_hi (η * E0 / 2) (by positivity))
    have hhi_bd : ∫ α in Set.Ici ((N₁ + 1 : ℕ) : ℝ),
        Real.exp (-(Real.pi * rStar ^ 2 / 2) * α) * α ^ (s₂ / 2 - 1) ≤ η * E0 / 2 := by
      have h1 := hN₁ N₁ le_rfl
      rw [Real.dist_eq, sub_zero, abs_lt] at h1; linarith
    have hexp_pos : 0 < s₁ / 2 - 1 := by linarith
    let δ₀ : ℝ := min 1 ((η * E0 / 2 * (s₁ / 2 - 1)) ^ ((s₁ / 2 - 1)⁻¹))
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
    let α₀ : ℝ≥0 := Real.toNNReal δ₀
    let α₁ : ℝ≥0 := ((N₁ + 1 : ℕ) : ℝ≥0)
    have hα₀_coe : (α₀ : ℝ) = δ₀ := Real.coe_toNNReal δ₀ hδ₀_pos.le
    have hα₀_pos : 0 < α₀ := by rw [← NNReal.coe_pos, hα₀_coe]; exact hδ₀_pos
    have hα₀_le1 : α₀ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hα₀_coe, NNReal.coe_one]; exact min_le_left _ _
    have hα₁_ge1 : (1 : ℝ≥0) ≤ α₁ := by rw [← NNReal.coe_le_coe]; simp [α₁]
    have hlo_bd : (α₀ : ℝ) ^ (s₁ / 2 - 1) / (s₁ / 2 - 1) ≤ η * E0 / 2 := by
      rw [div_le_iff₀ hexp_pos, hα₀_coe]
      have hle : δ₀ ≤ (η * E0 / 2 * (s₁ / 2 - 1)) ^ ((s₁ / 2 - 1)⁻¹) := min_le_right _ _
      calc δ₀ ^ (s₁ / 2 - 1)
          ≤ ((η * E0 / 2 * (s₁ / 2 - 1)) ^ ((s₁ / 2 - 1)⁻¹)) ^ (s₁ / 2 - 1) :=
            Real.rpow_le_rpow hδ₀_pos.le hle hexp_pos.le
        _ = η * E0 / 2 * (s₁ / 2 - 1) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]
    refine ⟨α₀, hα₀_pos, α₁, fun f ⟨s, hsK, hsf⟩ ↦ ?_⟩
    subst hsf
    have hs_ge : s₁ ≤ s := hs₁_min hsK
    have hs_le : s ≤ s₂ := hs₂_max hsK
    have hs : 2 < s := hK_gt hsK
    have hG : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (by linarith)
    let cs : ℝ := Real.pi ^ (s / 2) / Real.Gamma (s / 2)
    have hcs_pos : 0 < cs := by positivity [Real.pi_pos, hG]
    have hcore := cmsdCore_rieszPot_ge hs
    have hcore_pos : 0 < cmsdCore (rieszPot s) := (mul_pos hcs_pos hE0_pos).trans_le hcore
    have htail := cmsdTail_rieszPot_le hs₁ hs_ge hs_le hα₀_le1 hα₁_ge1
    have hα₁_coe : (α₁ : ℝ) = ((N₁ + 1 : ℕ) : ℝ) := by simp [α₁]
    rw [hα₁_coe] at htail
    rw [div_le_iff₀ hcore_pos]
    calc cmsdTail (rieszPot s) α₀ α₁
        ≤ cs * (η * E0 / 2 + η * E0 / 2) :=
          htail.trans (mul_le_mul_of_nonneg_left (add_le_add hhi_bd hlo_bd) hcs_pos.le)
      _ = η * (cs * E0) := by ring
      _ ≤ η * cmsdCore (rieszPot s) := mul_le_mul_of_nonneg_left hcore hη.le

/-- Section 1.2 (`L405`): uniform local optimality of `A₂` for Riesz potentials `f_s` over
any compact subset `K ⊆ (2, ∞)`. -/
theorem hexagonal_local_optimal_riesz_compact {K : Set ℝ} (hK : IsCompact K)
    (hK_gt : K ⊆ Set.Ioi (2 : ℝ)) :
    ∃ ε > 0, ∀ s ∈ K, ∀ p : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      (∀ x : hexSubmodule, ‖p x‖ ≤ ε) →
        configEnergy (rieszPot s) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≤
          configEnergy (rieszPot s) (perturbedLattice p) := by
  obtain ⟨hcmsd, hint, hpos, hcond⟩ := riesz_compact_satisfies_condiF hK hK_gt
  obtain ⟨ε, hε, hopt⟩ := hexagonal_uniform_local_optimal_cmsd hcmsd hint hpos hcond
  exact ⟨ε, hε, fun s hsK p hp ↦ hopt (rieszPot s) ⟨s, hsK, rfl⟩ p hp⟩

end RieszLocalOptimality

/-! ### Part 3: Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity check for Theorem 2 (`hexagonal_uniform_local_optimal_cmsd`): the
non-degenerate family `{f_s : s ∈ [3, 4]}` of Riesz potentials satisfies all hypotheses of
`hexagonal_uniform_local_optimal_cmsd` simultaneously. -/
theorem nonvacuity_uniform_cmsd_family :
    let ℱ : Set (ℝ → ℝ) := rieszPot '' Set.Icc (3 : ℝ) 4
    ℱ.Nonempty ∧
    (∀ f ∈ ℱ, IsCMSDPotential f) ∧
    (∀ f ∈ ℱ, IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume) ∧
    (∀ f ∈ ℱ, 0 < cmsdCore f) ∧
    (∀ η > 0, ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∃ α₁ : ℝ≥0,
      ∀ f ∈ ℱ, cmsdTail f α₀ α₁ / cmsdCore f ≤ η) := by
  refine ⟨⟨rieszPot 3, ⟨3, by norm_num, rfl⟩⟩, ?_⟩
  exact riesz_compact_satisfies_condiF isCompact_Icc (fun s hs ↦ by
    have : (3 : ℝ) ≤ s := hs.1; exact Set.mem_Ioi.mpr (by linarith))

/-- Joint non-vacuity check for quantitative periodic bounds (Proposition 3.1, Lemmas 3.2–3.3):
for every `ε > 0`, there exists a `2 A₂`-periodic perturbation `p` with `‖p x‖ ≤ ε` for all
`x ∈ A₂` whose first-shell size `FS(p)` and spectral size `SM(p)` are both strictly positive. -/
theorem nonvacuity_nonzero_periodic_perturbation {ε : ℝ} (hε : 0 < ε) :
    ∃ p : hexSubmodule → EuclideanSpace ℝ (Fin 2),
      IsLatticePeriodic 2 p ∧
      (∀ x : hexSubmodule, ‖p x‖ ≤ ε) ∧
      0 < firstShellSize 2 p ∧
      0 < spectralSize 2 p := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, 0]
  have he_norm : ‖e‖ = ε := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq hε.le]
  let p : hexSubmodule → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if Even (hexCoord x).1 then 0 else e
  have hp_per : IsLatticePeriodic 2 p := by
    rw [isLatticePeriodic_iff]
    intro x y
    dsimp only [p]
    rw [hexCoord_add, hexCoord_nsmul]
    have hiff : Even ((hexCoord x).1 + 2 * (hexCoord y).1) ↔ Even (hexCoord x).1 := by
      simp [Int.even_add]
    simp [hiff]
  have hp_bd : ∀ x : hexSubmodule, ‖p x‖ ≤ ε := fun x ↦ by
    dsimp only [p]
    split_ifs
    · simp [hε.le]
    · rw [he_norm]
  have hp_not_const : ¬ (∀ x : hexSubmodule, p x = p 0) := by
    intro hconst
    have h1 := hconst (hexPoint 1 0)
    dsimp only [p] at h1
    rw [hexCoord_hexPoint, show (0 : hexSubmodule) = hexPoint 0 0 from hexPoint_zero_zero.symm,
      hexCoord_hexPoint] at h1
    simp only [Int.not_even_one, ↓reduceIte, Even.zero] at h1
    have hne : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he_norm; linarith
    exact hne h1
  have hfs_pos : 0 < firstShellSize 2 p := by
    refine lt_of_le_of_ne (firstShellSize_nonneg 2 p) (fun h0 ↦ ?_)
    exact hp_not_const
      (fun x ↦ (firstShellSize_eq_zero_iff_const (by norm_num) hp_per).mp h0.symm x 0)
  have hsm_pos : 0 < spectralSize 2 p := by
    refine lt_of_le_of_ne (spectralSize_nonneg 2 p) (fun h0 ↦ ?_)
    have hfs0 := firstShellSize_eq_zero_of_spectralSize_eq_zero (by norm_num) hp_per h0.symm
    linarith
  exact ⟨p, hp_per, hp_bd, hfs_pos, hsm_pos⟩

end NonVacuity

end Papers.arxiv_2511_03353
