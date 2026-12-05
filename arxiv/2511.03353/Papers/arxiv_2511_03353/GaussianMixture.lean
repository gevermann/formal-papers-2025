module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.PeriodicEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Integrability Equivalences and Gaussian-Mixture Fubini

Formalizes Remark 1.1 (`rem:integrability`), the corrected Tonelli identity `(TwoInteg)` with a
counterexample to the missing factor `u` in the paper's display, and the Gaussian-mixture Fubini
identity for periodic perturbations (Section 3.3).

## Main declarations

- **Remark 1.1 & `(TwoInteg)`**: `integral_mul_gaussianPot_Ioi`,
  `integral_mul_gaussianPot_Ioi_eq_scaled`, `twoInteg_rhs_counterexample`,
  `lintegral_mul_cmsd_eq`, `integrableOn_mul_iff_bernsteinMeasure`,
  `summable_cmsd_hexSubmodule_iff_integrableOn`, `configEnergy_hexSubmodule_ne_top_iff`,
  `configEnergy_eq_top_of_not_integrableOn`.
- **Gaussian-mixture Fubini**: `integrable_gaussianEnergy_toReal_of_periodic`,
  `configEnergy_perturbedLattice_eq_integral_gaussianEnergy`,
  `configEnergy_sub_hexSubmodule_eq_integral`.

## Source correspondence

Corresponds to `localopt_with_CM_all.tex` (`arXiv:2511.03353v1`):
- Remark 1.1 (`rem:integrability`), `(TwoInteg)`: `integral_mul_gaussianPot_Ioi`,
  `lintegral_mul_cmsd_eq`, `integrableOn_mul_iff_bernsteinMeasure`,
  `summable_cmsd_hexSubmodule_iff_integrableOn`, `configEnergy_hexSubmodule_ne_top_iff`,
  `configEnergy_eq_top_of_not_integrableOn`.
- Section 3.3 (Gaussian-mixture interchange): `integrable_gaussianEnergy_toReal_of_periodic`,
  `configEnergy_perturbedLattice_eq_integral_gaussianEnergy`,
  `configEnergy_sub_hexSubmodule_eq_integral`.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Pointwise

/-! ### Part 1: Remark 1.1 (`rem:integrability`) and `(TwoInteg)` -/

section IntegrabilityAndTwoInteg

private lemma integrable_iff_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hm : AEStronglyMeasurable g μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable g μ ↔ ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤ := by
  have heq : ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
    lintegral_congr_ae (hnn.mono fun _ h ↦ Real.eNorm_eq_ofReal h)
  exact ⟨fun h ↦ heq ▸ h.2, fun h ↦ ⟨hm, by rw [HasFiniteIntegral, heq]; exact h⟩⟩

private lemma integrableOn_and_integral_mul_exp_neg_mul_sq_Ioi {c a : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-c * r ^ 2)) (Set.Ioi a) volume ∧
      ∫ r in Set.Ioi a, r * Real.exp (-c * r ^ 2) = (2 * c)⁻¹ * Real.exp (-c * a ^ 2) := by
  let g : ℝ → ℝ := fun r ↦ -(2 * c)⁻¹ * Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ Set.Ici a, HasDerivAt g (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t ^ 2) (-c * (2 * r)) r := by
      simpa [mul_assoc] using ((hasDerivAt_id r).pow 2).const_mul (-c)
    convert (h1.exp).const_mul (-(2 * c)⁻¹) using 1; field_simp [hc.ne']
  have hnn : ∀ r ∈ Set.Ioi a, 0 ≤ r * Real.exp (-c * r ^ 2) := fun r hr ↦
    mul_nonneg (ha.trans (Set.mem_Ioi.mp hr).le) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    simpa [g, mul_zero] using hexp.const_mul (-(2 * c)⁻¹)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]; simp [g]

/-- Exact radial Gaussian integral `∫_{1}^{∞} r Φ_α(r) dr = (2 π α)⁻¹ e^{-π α}` for `α > 0`. -/
theorem integral_mul_gaussianPot_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ r in Set.Ioi (1 : ℝ), r * gaussianPot α r =
      (2 * Real.pi * α)⁻¹ * Real.exp (-Real.pi * α) := by
  simpa [gaussianPot_def, mul_assoc, neg_mul] using
    (integrableOn_and_integral_mul_exp_neg_mul_sq_Ioi (c := Real.pi * α) (a := 1)
      (mul_pos Real.pi_pos hα) zero_le_one).2

/-- Corrected `(TwoInteg)` substitution identity: for `α > 0`,
`∫_{1}^{∞} r Φ_α(r) dr = α⁻¹ ∫_{√α}^{∞} u e^{-π u²} du`. -/
theorem integral_mul_gaussianPot_Ioi_eq_scaled {α : ℝ} (hα : 0 < α) :
    ∫ r in Set.Ioi (1 : ℝ), r * gaussianPot α r =
      α⁻¹ * ∫ u in Set.Ioi (Real.sqrt α), u * Real.exp (-Real.pi * u ^ 2) := by
  rw [integral_mul_gaussianPot_Ioi hα,
    (integrableOn_and_integral_mul_exp_neg_mul_sq_Ioi Real.pi_pos (Real.sqrt_nonneg α)).2,
    Real.sq_sqrt hα.le]
  field_simp [Real.pi_ne_zero, hα.ne']

/-- Every Gaussian potential `Φ_α` (`α ≥ 0`) is c.m.s.d. -/
theorem isCMSDPotential_gaussianPot {α : ℝ} (hα : 0 ≤ α) :
    IsCMSDPotential (gaussianPot α) := by
  refine ⟨fun t ↦ Real.exp (-Real.pi * α * t), ?_, fun r _ ↦ rfl⟩
  let a : ℝ≥0 := Real.toNNReal (Real.pi * α)
  exact (TauCeti.representsLaplaceOnIoi_iff.mpr
    ⟨fun _ _ ↦ integrable_dirac (by simp), fun t _ ↦ by
      rw [TauCeti.laplaceTransform_apply, integral_dirac]
      congr 1; simp [a, Real.coe_toNNReal _ (mul_nonneg Real.pi_pos.le hα)]; ring⟩ :
    TauCeti.RepresentsLaplaceOnIoi (Measure.dirac a) _).isCompletelyMonotoneOnIoi

/-- The Bernstein measure of the Gaussian potential `Φ_α` (`α ≥ 0`) is
`Measure.dirac (Real.toNNReal α)`. -/
theorem bernsteinMeasure_gaussianPot {α : ℝ} (hα : 0 ≤ α) :
    bernsteinMeasure (gaussianPot α) = Measure.dirac (Real.toNNReal α) := by
  symm
  refine eq_bernsteinMeasure_of_representsGaussianMixture (isCMSDPotential_gaussianPot hα) ?_
  exact representsGaussianMixture_iff.mpr
    ⟨fun _ _ ↦ integrable_dirac (by simp), fun r _ ↦ by
      rw [integral_dirac, Real.coe_toNNReal α hα]⟩

/-- Counterexample to the missing factor `u` in `(TwoInteg)`: for the c.m.s.d. potential
`f = Φ₁` (with `W_f = δ₁`), the paper's right-hand side
`∫₀^∞ α⁻¹ (∫_{√α}^∞ e^{-π u²} du) dW_f(α)` is strictly smaller than `∫₁^∞ r f(r) dr`. -/
theorem twoInteg_rhs_counterexample :
    let f : ℝ → ℝ := gaussianPot 1
    IsCMSDPotential f ∧
      (∫ r in Set.Ioi (1 : ℝ), r * f r) ≠
        ∫ α : ℝ≥0, ((α : ℝ))⁻¹ *
          (∫ u in Set.Ioi (Real.sqrt (α : ℝ)), Real.exp (-Real.pi * u ^ 2))
          ∂(bernsteinMeasure f) := by
  refine ⟨isCMSDPotential_gaussianPot zero_le_one, ?_⟩
  rw [bernsteinMeasure_gaussianPot zero_le_one, integral_dirac]
  simp only [Real.coe_toNNReal 1 zero_le_one, inv_one, Real.sqrt_one, one_mul]
  have hint_mul := (integrableOn_and_integral_mul_exp_neg_mul_sq_Ioi Real.pi_pos zero_le_one).1
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.pi * u ^ 2)) (Set.Ioi 1) volume :=
    hint_mul.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Set.mem_Ioi.mp hu, Real.exp_pos (-Real.pi * u ^ 2)])
  have hsub : Set.Ioo (2 : ℝ) 3 ⊆ Set.Ioi (1 : ℝ) := fun u hu ↦ by
    exact Set.mem_Ioi.mpr (by linarith [hu.1])
  have hdiff_int : IntegrableOn
      (fun u : ℝ ↦ u * Real.exp (-Real.pi * u ^ 2) - Real.exp (-Real.pi * u ^ 2))
      (Set.Ioi (1 : ℝ)) volume := hint_mul.sub hint_exp
  have hdiff_pos :
      0 < ∫ u in Set.Ioi (1 : ℝ), (u * Real.exp (-Real.pi * u ^ 2) -
        Real.exp (-Real.pi * u ^ 2)) := by
    have h1 := setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        show 0 ≤ u * Real.exp (-Real.pi * u ^ 2) - Real.exp (-Real.pi * u ^ 2) by
          nlinarith [Set.mem_Ioi.mp hu, Real.exp_pos (-Real.pi * u ^ 2)])
      (ae_of_all volume fun _ hx ↦ hsub hx)
    have h2 : ∫ _u in Set.Ioo (2 : ℝ) 3, Real.exp (-Real.pi * 9) ≤
        ∫ u in Set.Ioo (2 : ℝ) 3, (u * Real.exp (-Real.pi * u ^ 2) -
          Real.exp (-Real.pi * u ^ 2)) :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hdiff_int.mono_set hsub)
        measurableSet_Ioo fun u hu ↦ by
          have hsq : u ^ 2 ≤ 9 := by nlinarith [hu.1, hu.2]
          have hexp : Real.exp (-Real.pi * 9) ≤ Real.exp (-Real.pi * u ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
          nlinarith [hu.1, Real.exp_pos (-Real.pi * u ^ 2)]
    have h3 : ∫ _u in Set.Ioo (2 : ℝ) 3, Real.exp (-Real.pi * 9) = Real.exp (-Real.pi * 9) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul]; norm_num
    linarith [Real.exp_pos (-Real.pi * 9)]
  rw [integral_sub hint_mul hint_exp] at hdiff_pos
  have hL : ∫ r in Set.Ioi (1 : ℝ), r * gaussianPot 1 r =
      ∫ u in Set.Ioi (1 : ℝ), u * Real.exp (-Real.pi * u ^ 2) := by
    simp [gaussianPot_def]
  linarith

private lemma sigmaFinite_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    SigmaFinite (bernsteinMeasure f) := by
  have hint := (representsGaussianMixture_bernsteinMeasure hf).1 1 one_pos
  refine ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : Set.Iic (n : ℝ≥0) ⊆
        {α : ℝ≥0 | Real.exp (-Real.pi * (n : ℝ)) ≤ gaussianPot (α : ℝ) 1} := fun α hα ↦ by
      rw [Set.mem_ofPred_eq, gaussianPot_def]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, show (α : ℝ) ≤ (n : ℝ) from hα])
    exact (measure_mono hsub).trans_lt (hint.measure_ge_lt_top (Real.exp_pos (-Real.pi * (n : ℝ))))
  · ext α; simp [exists_nat_ge α]

lemma continuousOn_of_isCMSDPotential {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    ContinuousOn f (Set.Ioi (0 : ℝ)) := by
  have hrep := representsGaussianMixture_bernsteinMeasure hf
  intro r hr
  have hr0 : 0 < r := Set.mem_Ioi.mp hr
  have ha : 0 < r / 2 := half_pos hr0
  have hcont_Ioi : ContinuousOn (fun t : ℝ ↦ ∫ α : ℝ≥0, gaussianPot (α : ℝ) t
      ∂(bernsteinMeasure f)) (Set.Ioi (r / 2)) :=
    continuousOn_of_dominated (bound := fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) (r / 2))
      (fun t ht ↦ (hrep.1 t (ha.trans ht)).aestronglyMeasurable)
      (fun t ht ↦ ae_of_all _ fun α ↦ by
        rw [Real.norm_of_nonneg (by rw [gaussianPot_def]; positivity),
          gaussianPot_def, gaussianPot_def]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (pow_le_pow_left₀ ha.le (Set.mem_Ioi.mp ht).le 2)
          (by nlinarith [Real.pi_pos, NNReal.coe_nonneg α])))
      (hrep.1 (r / 2) ha)
      (ae_of_all _ fun α ↦ (by
        change Continuous fun t : ℝ ↦ Real.exp (-Real.pi * (α : ℝ) * t ^ 2); fun_prop :
        Continuous _).continuousOn)
  exact ((hcont_Ioi.continuousAt (Ioi_mem_nhds (by linarith))).congr
    (by filter_upwards [Ioi_mem_nhds hr0] with t ht; exact (hrep.2 t ht).symm)).continuousWithinAt

/-- Exact Tonelli identity for `∫⁻_{1}^{∞} r f(r) dr` for any c.m.s.d. potential `f`
(`rem:integrability`, corrected `(TwoInteg)`). -/
theorem lintegral_mul_cmsd_eq {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r * f r) =
      ∫⁻ α : ℝ≥0,
        (if α = 0 then (⊤ : ENNReal)
         else ENNReal.ofReal ((2 * Real.pi * (α : ℝ))⁻¹ * Real.exp (-Real.pi * (α : ℝ))))
        ∂(bernsteinMeasure f) := by
  have : SigmaFinite (bernsteinMeasure f) := sigmaFinite_bernsteinMeasure hf
  have hrep := representsGaussianMixture_bernsteinMeasure hf
  have hlhs : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r * f r) =
      ∫⁻ r in Set.Ioi (1 : ℝ), ∫⁻ α : ℝ≥0,
        ENNReal.ofReal (r * gaussianPot (α : ℝ) r) ∂(bernsteinMeasure f) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hcont_g : Continuous fun α : ℝ≥0 ↦ gaussianPot (α : ℝ) r := by
        change Continuous fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) * r ^ 2); fun_prop
      have hmeas_g : Measurable fun α : ℝ≥0 ↦ ENNReal.ofReal (gaussianPot (α : ℝ) r) :=
        (ENNReal.continuous_ofReal.comp hcont_g).measurable
      rw [ENNReal.ofReal_mul hr0.le, hrep.2 r hr0,
        ofReal_integral_eq_lintegral_ofReal (hrep.1 r hr0)
          (ae_of_all _ fun α ↦ show 0 ≤ gaussianPot (α : ℝ) r by rw [gaussianPot_def]; positivity),
        ← lintegral_const_mul _ hmeas_g]
      exact lintegral_congr fun α ↦ (ENNReal.ofReal_mul hr0.le).symm
  have hcont_joint : Continuous (Function.uncurry fun r (α : ℝ≥0) ↦
      ENNReal.ofReal (r * gaussianPot (α : ℝ) r)) := by
    refine ENNReal.continuous_ofReal.comp ?_
    change Continuous fun p : ℝ × ℝ≥0 ↦ p.1 * Real.exp (-Real.pi * (p.2 : ℝ) * p.1 ^ 2)
    fun_prop
  rw [hlhs, lintegral_lintegral_swap hcont_joint.measurable.aemeasurable]
  refine lintegral_congr fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte, NNReal.coe_zero, gaussianPot_def, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    refine eq_top_iff.mpr ?_
    calc (⊤ : ENNReal) = ∫⁻ _r in Set.Ioi (1 : ℝ), (1 : ENNReal) := by
          rw [setLIntegral_const, one_mul, Real.volume_Ioi]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun r hr ↦ by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Set.mem_Ioi.mp hr).le
  · simp only [hα, ↓reduceIte]
    have hαpos : 0 < (α : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hα)
    have hint : IntegrableOn (fun r : ℝ ↦ r * gaussianPot (α : ℝ) r) (Set.Ioi 1) volume := by
      simpa [gaussianPot_def, mul_assoc, neg_mul] using
        (integrableOn_and_integral_mul_exp_neg_mul_sq_Ioi (c := Real.pi * (α : ℝ)) (a := 1)
          (mul_pos Real.pi_pos hαpos) zero_le_one).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (zero_le_one.trans (Set.mem_Ioi.mp hr).le)
          (by rw [gaussianPot_def]; positivity)),
      integral_mul_gaussianPot_Ioi hαpos]

/-- Remark 1.1 (`rem:integrability`): for a c.m.s.d. potential `f`, `r ↦ r * f r` is integrable
on `(1, ∞)` iff `W_f {0} = 0` and `α ↦ α⁻¹` is `W_f`-integrable on `(0, 1]`. -/
theorem integrableOn_mul_iff_bernsteinMeasure {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume ↔
      bernsteinMeasure f {0} = 0 ∧
        IntegrableOn (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) (Set.Ioc 0 1) (bernsteinMeasure f) := by
  let W := bernsteinMeasure f
  let Φ : ℝ≥0 → ENNReal := fun α ↦
    if α = 0 then ⊤
    else ENNReal.ofReal ((2 * Real.pi * (α : ℝ))⁻¹ * Real.exp (-Real.pi * (α : ℝ)))
  have hcont_mul : ContinuousOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) :=
    continuousOn_id.mul ((continuousOn_of_isCMSDPotential hf).mono fun _ hr ↦ zero_lt_one.trans hr)
  have hmul_iff : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi 1) volume ↔
      ∫⁻ α : ℝ≥0, Φ α ∂W < ⊤ := by
    rw [IntegrableOn, integrable_iff_lintegral_ofReal_lt_top
      (hcont_mul.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (zero_le_one.trans hr.le) (hf.nonneg (zero_lt_one.trans hr))),
      lintegral_mul_cmsd_eq hf]
  have hpart : (Set.univ : Set ℝ≥0) = ({0} ∪ Set.Ioc (0 : ℝ≥0) 1) ∪ Set.Ioi (1 : ℝ≥0) := by
    ext α; simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Ioi,
      true_iff]
    by_cases h0 : α = 0
    · exact Or.inl (Or.inl h0)
    · rcases le_or_gt α 1 with hle | hgt
      · exact Or.inl (Or.inr ⟨pos_iff_ne_zero.mpr h0, hle⟩)
      · exact Or.inr hgt
  have hsplit : ∫⁻ α : ℝ≥0, Φ α ∂W =
      (⊤ * W {0}) + (∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, Φ α ∂W) +
        (∫⁻ α in Set.Ioi (1 : ℝ≥0), Φ α ∂W) := by
    rw [← setLIntegral_univ, hpart,
      lintegral_union measurableSet_Ioi (Set.disjoint_union_left.mpr
        ⟨by rw [Set.disjoint_singleton_left]; simp, Set.Ioc_disjoint_Ioi_same⟩),
      lintegral_union measurableSet_Ioc (by rw [Set.disjoint_singleton_left]; simp),
      lintegral_singleton]
    simp [Φ]
  have hIoi_lt : ∫⁻ α in Set.Ioi (1 : ℝ≥0), Φ α ∂W < ⊤ := by
    have hint_s := ((representsGaussianMixture_bernsteinMeasure hf).1 1 one_pos).const_mul
      (2 * Real.pi)⁻¹
    refine lt_of_le_of_lt ((setLIntegral_mono' measurableSet_Ioi fun α hα ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)) (by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun α ↦
        mul_nonneg (by positivity [Real.pi_pos]) (by rw [gaussianPot_def]; positivity))]
      exact ENNReal.ofReal_lt_top)
    have hα1 : (1 : ℝ) < (α : ℝ) := hα
    have hne : α ≠ 0 := by intro h; subst h; norm_num at hα1
    simp only [Φ, hne, ↓reduceIte, gaussianPot_def, one_pow, mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])).mpr
        (by nlinarith [Real.pi_pos])) (Real.exp_pos _).le)
  have hinv_meas : AEStronglyMeasurable (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹)
      (W.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    (continuousOn_inv₀.comp NNReal.continuous_coe.continuousOn
      fun α (hα : α ∈ Set.Ioc (0 : ℝ≥0) 1) ↦
      (NNReal.coe_pos.mpr hα.1).ne').aestronglyMeasurable measurableSet_Ioc
  have hIoc_iff : ∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, Φ α ∂W < ⊤ ↔
      IntegrableOn (fun α : ℝ≥0 ↦ ((α : ℝ))⁻¹) (Set.Ioc 0 1) W := by
    rw [IntegrableOn, integrable_iff_lintegral_ofReal_lt_top hinv_meas
      (ae_of_all _ fun α ↦ inv_nonneg.mpr (NNReal.coe_nonneg α))]
    have hm_inv : Measurable fun α : ℝ≥0 ↦ ENNReal.ofReal ((α : ℝ))⁻¹ :=
      ENNReal.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.inv)
    have hup : ∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, Φ α ∂W ≤
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal ((α : ℝ))⁻¹ ∂W := by
      rw [← lintegral_const_mul _ hm_inv]
      refine setLIntegral_mono' measurableSet_Ioc fun α hα ↦ ?_
      simp only [Φ, hα.1.ne', ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
      have hexp : Real.exp (-Real.pi * (α : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, NNReal.coe_nonneg α])
      nlinarith [inv_nonneg.mpr (NNReal.coe_nonneg α)]
    have hlo : ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-Real.pi)) *
          (∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal ((α : ℝ))⁻¹ ∂W) ≤
        ∫⁻ α in Set.Ioc (0 : ℝ≥0) 1, Φ α ∂W := by
      rw [← lintegral_const_mul _ hm_inv]
      refine setLIntegral_mono' measurableSet_Ioc fun α hα ↦ ?_
      simp only [Φ, hα.1.ne', ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * (α : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, show (α : ℝ) ≤ 1 from hα.2])
      have hrew : (2 * Real.pi)⁻¹ * Real.exp (-Real.pi) * ((α : ℝ))⁻¹ =
          (2 * Real.pi * (α : ℝ))⁻¹ * Real.exp (-Real.pi) := by rw [mul_inv]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hexp (by positivity [Real.pi_pos])
    refine ⟨fun hlt ↦ lt_top_iff_ne_top.mpr fun htop ↦ ?_,
      fun hlt ↦ hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)⟩
    have hc0 : ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-Real.pi)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
    have h1 := hlo.trans_lt hlt
    rw [htop, ENNReal.mul_top hc0] at h1
    exact lt_irrefl _ h1
  rw [hmul_iff, hsplit, ENNReal.add_lt_top, ENNReal.add_lt_top, hIoc_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨by_contra fun hne ↦ by
    rw [ENNReal.top_mul hne] at h0; exact lt_irrefl _ h0, h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨⟨by rw [h0, mul_zero]; exact ENNReal.zero_lt_top, h1⟩, hIoi_lt⟩⟩

private lemma integrableOn_mul_iff_summable_nat {f : ℝ → ℝ}
    (hf_nn : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume ↔
      Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * f ((n + 1 : ℕ) : ℝ) := by
  have hIoi_eq : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
    ext r; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun hr ↦ ⟨Nat.ceil r - 2, ?_, ?_⟩,
      fun ⟨n, hn, _⟩ ↦ lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos n) hn⟩
    · have h2 : 2 ≤ Nat.ceil r := Nat.succ_le_of_lt
        (Nat.one_lt_cast.mp (lt_of_lt_of_le hr (Nat.le_ceil r)))
      have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hr.le)
      rw [show Nat.ceil r - 2 + 1 = Nat.ceil r - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    · have h2 : 2 ≤ Nat.ceil r := Nat.succ_le_of_lt
        (Nat.one_lt_cast.mp (lt_of_lt_of_le hr (Nat.le_ceil r)))
      rw [show Nat.ceil r - 2 + 2 = Nat.ceil r by omega]; exact Nat.le_ceil r
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := fun m n hmn ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro r hm hn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : ((m + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
      linarith [hm.2, hn.1]
    · have : ((n + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
      linarith [hn.2, hm.1]
  have hpiece : ∀ n : ℕ,
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * f ((n + 2 : ℕ) : ℝ)) ≤
        ∫⁻ r in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), ENNReal.ofReal (r * f r) ∧
      ∫⁻ r in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ), ENNReal.ofReal (r * f r) ≤
        ENNReal.ofReal (((n + 2 : ℕ) : ℝ) * f ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
    have hvol : volume (Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) = 1 := by
      rw [Real.volume_Ioc]; norm_num
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    constructor
    · rw [← mul_one (ENNReal.ofReal _), ← hvol, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul hr.1.le (hf_anti (h1.trans hr.1) h2 hr.2) (hf_nn _ h2) (h1.trans hr.1).le)
    · rw [← mul_one (ENNReal.ofReal _), ← hvol, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul hr.2 (hf_anti h1 (h1.trans hr.1) hr.1.le) (hf_nn _ (h1.trans hr.1)) h2.le)
  have hcont_mul : ContinuousOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) :=
    continuousOn_id.mul (hf_cont.mono fun _ hr ↦ zero_lt_one.trans hr)
  rw [IntegrableOn, integrable_iff_lintegral_ofReal_lt_top
      (hcont_mul.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (zero_le_one.trans hr.le) (hf_nn r (zero_lt_one.trans hr))),
    hIoi_eq, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
  constructor
  · intro hlt
    have h1 : ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * f ((n + 2 : ℕ) : ℝ)) < ⊤ :=
      (tsum_le_tsum fun n ↦ (hpiece n).1).trans_lt hlt
    have hsum1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * f ((n + 2 : ℕ) : ℝ) :=
      (ENNReal.summable_toReal h1.ne).congr fun n ↦
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _)
          (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _))))
    have hsum2 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * f ((n + 2 : ℕ) : ℝ) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _))))
        (fun n ↦ by
          rw [← mul_assoc]
          have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact mul_le_mul_of_nonneg_right hle (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _))))
        (hsum1.mul_left 2)
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_assoc] using hsum2)
  · intro hsum
    have hsum2 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * f ((n + 1 : ℕ) : ℝ) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _))))
        (fun n ↦ by
          rw [← mul_assoc]
          have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact mul_le_mul_of_nonneg_right hle (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _))))
        (hsum.mul_left 2)
    refine (tsum_le_tsum fun n ↦ (hpiece n).2).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (hf_nn _ (Nat.cast_pos.mpr (Nat.succ_pos _)))) hsum2]
    exact ENNReal.ofReal_lt_top

private lemma integrableOn_mul_scale_iff {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r * f (c * r)) (Set.Ioi (1 : ℝ)) volume ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume := by
  have hbdd_Ioc : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioc u v) volume := fun {u v} hu _ ↦ by
    have hcont : ContinuousOn (fun r : ℝ ↦ r * f r) (Set.Icc u v) :=
      continuousOn_id.mul (hf_cont.mono fun r (hr : r ∈ Set.Icc u v) ↦ lt_of_lt_of_le hu hr.1)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hshift : IntegrableOn (fun u : ℝ ↦ u * f u) (Set.Ioi c) volume ↔
      IntegrableOn (fun u : ℝ ↦ u * f u) (Set.Ioi 1) volume := by
    rcases le_total c 1 with hle | hle
    · rw [← Set.Ioc_union_Ioi_eq_Ioi hle, integrableOn_union]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbdd_Ioc hc hle, h⟩⟩
    · rw [← Set.Ioc_union_Ioi_eq_Ioi hle, integrableOn_union]
      exact ⟨fun h ↦ ⟨hbdd_Ioc zero_lt_one hle, h⟩, fun h ↦ h.2⟩
  rw [← hshift, ← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_comp_mul_left_iff (Set.indicator (Set.Ioi c) fun u : ℝ ↦ u * f u) hc.ne']
  have heq : (fun r : ℝ ↦ Set.indicator (Set.Ioi c) (fun u : ℝ ↦ u * f u) (c * r)) =
      fun r : ℝ ↦ c * Set.indicator (Set.Ioi (1 : ℝ)) (fun r : ℝ ↦ r * f (c * r)) r := by
    ext r; by_cases hr : 1 < r
    · have hcr : c < c * r := by nlinarith
      simp [Set.indicator_of_mem, hr, hcr, mul_assoc]
    · have hcr : ¬ c < c * r := by nlinarith
      simp [Set.indicator_of_notMem, hr, hcr]
  rw [heq]
  exact ⟨fun h ↦ h.const_mul c, fun h ↦ by
    simpa [inv_mul_cancel_left₀ hc.ne'] using h.const_mul c⁻¹⟩

/-- The `k`-th `ℓ∞`-shell `{(a, b) ∈ ℤ² : max |a| |b| = k}`. -/
noncomputable def sqShell (k : ℕ) : Finset (ℤ × ℤ) :=
  let I : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
  (I ×ˢ I).filter (fun q ↦ max q.1.natAbs q.2.natAbs = k)

theorem mem_sqShell {k : ℕ} {q : ℤ × ℤ} :
    q ∈ sqShell k ↔ max q.1.natAbs q.2.natAbs = k := by
  simp only [sqShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hmax; constructor <;> constructor <;> omega

lemma sqShell_card_bounds {k : ℕ} (hk : 1 ≤ k) :
    k ≤ (sqShell k).card ∧ (sqShell k).card ≤ 12 * k := by
  let I : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hI_card : I.card = 2 * k + 1 := by simp [I, Int.card_Icc]; omega
  constructor
  · have hsub : (Finset.range k).image (fun j : ℕ ↦ ((k : ℤ), (j : ℤ))) ⊆ sqShell k := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by simp only [Int.natAbs_natCast]; omega⟩
    calc k = ((Finset.range k).image (fun j : ℕ ↦ ((k : ℤ), (j : ℤ)))).card := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ by simpa using congrArg Prod.snd h,
            Finset.card_range]
      _ ≤ (sqShell k).card := Finset.card_le_card hsub
  · let B : Finset (ℤ × ℤ) :=
      (({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ I) ∪ (I ×ˢ ({(k : ℤ), -(k : ℤ)} : Finset ℤ))
    have hsub : sqShell k ⊆ B := by
      intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqI, hmax⟩
      rcases Finset.mem_product.mp hqI with ⟨hq1, hq2⟩
      rcases (show q.1.natAbs = k ∨ q.2.natAbs = k by omega) with h1 | h2
      · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, hq2⟩)
        rcases Int.natAbs_eq_iff.mp h1 with h | h <;> simp [h]
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hq1, ?_⟩)
        rcases Int.natAbs_eq_iff.mp h2 with h | h <;> simp [h]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product, hI_card]
    have h2 : ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    nlinarith

private lemma norm_hexPoint_bounds (a b : ℤ) :
    (rStar / 2) * ((max a.natAbs b.natAbs : ℕ) : ℝ) ≤
        ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ≤
        (2 * rStar) * ((max a.natAbs b.natAbs : ℕ) : ℝ) := by
  have hsq : ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      rStar ^ 2 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
    rw [hexPoint_def]; dsimp only
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_sq_hex_combo]
  have hmax : ((max a.natAbs b.natAbs : ℕ) : ℝ) = max |(a : ℝ)| |(b : ℝ)| := by
    rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  have hlo : (1 / 4 : ℝ) * (max |(a : ℝ)| |(b : ℝ)|) ^ 2 ≤
      (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
    have hq1 : (3 / 4 : ℝ) * (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((b : ℝ) + (a : ℝ) / 2)]
    have hq2 : (3 / 4 : ℝ) * (b : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) + (b : ℝ) / 2)]
    rcases le_total |(a : ℝ)| |(b : ℝ)| with hle | hle
    · rw [max_eq_right hle, sq_abs]; linarith [sq_nonneg (b : ℝ)]
    · rw [max_eq_left hle, sq_abs]; linarith [sq_nonneg (a : ℝ)]
  have hhi : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 ≤
      4 * (max |(a : ℝ)| |(b : ℝ)|) ^ 2 := by
    have h1 := le_max_left |(a : ℝ)| |(b : ℝ)|
    have h2 := le_max_right |(a : ℝ)| |(b : ℝ)|
    have hab : (a : ℝ) * (b : ℝ) ≤ |(a : ℝ)| * |(b : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
    have ha2 : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := (sq_abs _).symm
    have hb2 : (b : ℝ) ^ 2 = |(b : ℝ)| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  rw [hmax]
  have hm0 : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg (a : ℝ))
  have hsq_lo : ((rStar / 2) * max |(a : ℝ)| |(b : ℝ)|) ^ 2 ≤
      ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg rStar]
  have hsq_hi : ‖(hexPoint a b : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      ((2 * rStar) * max |(a : ℝ)| |(b : ℝ)|) ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg rStar]
  have h2r : 0 ≤ (2 * rStar) * max |(a : ℝ)| |(b : ℝ)| :=
    mul_nonneg (by positivity [rStar_pos]) hm0
  exact ⟨by nlinarith [norm_nonneg (hexPoint a b : EuclideanSpace ℝ (Fin 2)), rStar_pos],
    by nlinarith [norm_nonneg (hexPoint a b : EuclideanSpace ℝ (Fin 2)), rStar_pos, h2r]⟩

lemma hexPoint_zero_zero : hexPoint 0 0 = 0 :=
  Subtype.ext (by rw [hexPoint_def]; simp)

private lemma mem_sqShell_of_max {a b : ℤ} {k : ℕ} (hmax : max a.natAbs b.natAbs = k) :
    (a, b) ∈ sqShell k :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hmax⟩

/-- Integer coordinates `(a, b)` of `x ∈ A₂` in the basis `(hexSigma, hexTau)`. -/
noncomputable def hexCoord (x : hexSubmodule) : ℤ × ℤ :=
  Classical.choose (hexPoint_surjective x)

lemma hexPoint_hexCoord (x : hexSubmodule) :
    hexPoint (hexCoord x).1 (hexCoord x).2 = x :=
  Classical.choose_spec (hexPoint_surjective x)

lemma hexCoord_hexPoint (a b : ℤ) : hexCoord (hexPoint a b) = (a, b) := by
  obtain ⟨h1, h2⟩ := hexPoint_injective (hexPoint_hexCoord (hexPoint a b))
  exact Prod.ext h1 h2

lemma hexCoord_add (x y : hexSubmodule) :
    hexCoord (x + y) = ((hexCoord x).1 + (hexCoord y).1, (hexCoord x).2 + (hexCoord y).2) := by
  conv_lhs => rw [← hexPoint_hexCoord x, ← hexPoint_hexCoord y, hexPoint_add]
  exact hexCoord_hexPoint _ _

lemma hexCoord_nsmul (N : ℕ) (x : hexSubmodule) :
    hexCoord (N • x) = ((N : ℤ) * (hexCoord x).1, (N : ℤ) * (hexCoord x).2) := by
  conv_lhs => rw [← hexPoint_hexCoord x, hexPoint_nsmul]
  exact hexCoord_hexPoint _ _

private lemma sigma_sqShell_ext {n₁ n₂ : ℕ} {q₁ : sqShell (n₁ + 1)} {q₂ : sqShell (n₂ + 1)}
    (hn : n₁ = n₂) (hq : q₁.1 = q₂.1) :
    (⟨n₁, q₁⟩ : Σ n : ℕ, sqShell (n + 1)) = ⟨n₂, q₂⟩ := by
  subst hn; congr 1; exact Subtype.ext hq

/-- Bijection partitioning nonzero points of `A₂` by `ℓ∞`-shells `sqShell (n + 1)`. -/
noncomputable def hexShellEquiv :
    (Σ n : ℕ, sqShell (n + 1)) ≃ {x : hexSubmodule // x ≠ 0} where
  toFun p := ⟨hexPoint p.2.1.1 p.2.1.2, fun h ↦ by
    obtain ⟨h1, h2⟩ := hexPoint_injective (h.trans hexPoint_zero_zero.symm)
    have hmax := (Finset.mem_filter.mp p.2.2).2
    simp [h1, h2] at hmax⟩
  invFun x :=
    let q := hexCoord x.1
    have hpos : 1 ≤ max q.1.natAbs q.2.natAbs := by
      by_contra h; push Not at h
      have h1 : q.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
      have h2 : q.2 = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact x.2 (by rw [← hexPoint_hexCoord x.1, show q.1 = 0 from h1, show q.2 = 0 from h2,
        hexPoint_zero_zero])
    have hmax : max q.1.natAbs q.2.natAbs = (max q.1.natAbs q.2.natAbs - 1) + 1 := by omega
    ⟨max q.1.natAbs q.2.natAbs - 1, ⟨q, mem_sqShell_of_max hmax⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨⟨a, b⟩, hp⟩⟩
    have hmax : max a.natAbs b.natAbs = n + 1 := (Finset.mem_filter.mp hp).2
    have hc : hexCoord (hexPoint a b) = (a, b) := hexCoord_hexPoint a b
    exact sigma_sqShell_ext (by dsimp only; rw [hc]; omega) hc
  right_inv x := Subtype.ext (hexPoint_hexCoord x.1)

theorem hexShellEquiv_coe (p : Σ n : ℕ, sqShell (n + 1)) :
    (hexShellEquiv p).1 = hexPoint p.2.1.1 p.2.1.2 := by rfl

lemma summable_hexSubmodule_iff_shell {φ : {x : hexSubmodule // x ≠ 0} → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) :
    Summable φ ↔ Summable fun n : ℕ ↦
      ∑ q : sqShell (n + 1), φ (hexShellEquiv ⟨n, q⟩) := by
  rw [← hexShellEquiv.summable_iff]
  change Summable (fun p : Σ n : ℕ, sqShell (n + 1) ↦ φ (hexShellEquiv p)) ↔ _
  rw [summable_sigma_of_nonneg (fun p ↦ hφ (hexShellEquiv p))]
  refine ⟨fun ⟨_, hs⟩ ↦ hs.congr fun n ↦ tsum_fintype _,
    fun hs ↦ ⟨fun _ ↦ Summable.of_finite, hs.congr fun n ↦ (tsum_fintype _).symm⟩⟩

lemma summable_scaled_hexSubmodule_iff_integrableOn {f : ℝ → ℝ}
    (hf_nn : ∀ r : ℝ, 0 < r → 0 ≤ f r) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {c : ℝ} (hc : 0 < c) :
    Summable (fun x : {x : hexSubmodule // x ≠ 0} ↦
      f (c * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖)) ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume := by
  rw [summable_hexSubmodule_iff_shell fun x ↦
    hf_nn _ (mul_pos hc (norm_pos_iff.mpr fun h ↦ x.2 (Subtype.ext h)))]
  have hsum_eq : ∀ n : ℕ, ∑ q : sqShell (n + 1),
        f (c * ‖((hexShellEquiv ⟨n, q⟩).1 : EuclideanSpace ℝ (Fin 2))‖) =
      ∑ q ∈ sqShell (n + 1), f (c * ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖) := fun n ↦
    (Finset.sum_coe_sort (sqShell (n + 1)) fun q ↦
      f (c * ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖))
  simp_rw [hsum_eq]
  have hbounds : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) * f ((c * (2 * rStar)) * ((n + 1 : ℕ) : ℝ)) ≤
        ∑ q ∈ sqShell (n + 1), f (c * ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖) ∧
      ∑ q ∈ sqShell (n + 1), f (c * ‖(hexPoint q.1 q.2 : EuclideanSpace ℝ (Fin 2))‖) ≤
        12 * (((n + 1 : ℕ) : ℝ) * f ((c * (rStar / 2)) * ((n + 1 : ℕ) : ℝ))) := fun n ↦ by
    have hcard := sqShell_card_bounds (Nat.succ_pos n)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    constructor
    · calc ((n + 1 : ℕ) : ℝ) * f ((c * (2 * rStar)) * ((n + 1 : ℕ) : ℝ))
          ≤ ((sqShell (n + 1)).card : ℝ) * f ((c * (2 * rStar)) * ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.1)
              (hf_nn _ (by positivity [rStar_pos]))
        _ = ∑ _q ∈ sqShell (n + 1), f ((c * (2 * rStar)) * ((n + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun q hq ↦ by
            have hnb := norm_hexPoint_bounds q.1 q.2; rw [(Finset.mem_filter.mp hq).2] at hnb
            have hlo_pos : 0 < (rStar / 2) * ((n + 1 : ℕ) : ℝ) := by positivity [rStar_pos, hn1]
            have hhi_pos : 0 < (c * (2 * rStar)) * ((n + 1 : ℕ) : ℝ) := by
              positivity [rStar_pos, hn1]
            exact hf_anti (mul_pos hc (lt_of_lt_of_le hlo_pos hnb.1)) hhi_pos (by nlinarith)
    · calc _ ≤ ∑ _q ∈ sqShell (n + 1), f ((c * (rStar / 2)) * ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun q hq ↦ by
              have hnb := norm_hexPoint_bounds q.1 q.2; rw [(Finset.mem_filter.mp hq).2] at hnb
              have hp : 0 < (c * (rStar / 2)) * ((n + 1 : ℕ) : ℝ) := by positivity [rStar_pos, hn1]
              exact hf_anti hp (lt_of_lt_of_le hp (by nlinarith)) (by nlinarith)
        _ = ((sqShell (n + 1)).card : ℝ) * f ((c * (rStar / 2)) * ((n + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 12 * (((n + 1 : ℕ) : ℝ) * f ((c * (rStar / 2)) * ((n + 1 : ℕ) : ℝ))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.2)
              (hf_nn _ (by positivity [rStar_pos]))
  have hscaled_nat : ∀ {d : ℝ}, 0 < d →
      (Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * f (d * ((n + 1 : ℕ) : ℝ))) ↔
        IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume) := fun {d} hd ↦ by
    rw [← integrableOn_mul_iff_summable_nat (fun r hr ↦ hf_nn _ (mul_pos hd hr))
      (fun r₁ hr₁ r₂ hr₂ hle ↦ hf_anti (mul_pos hd hr₁) (mul_pos hd hr₂)
        (mul_le_mul_of_nonneg_left hle hd.le))
      (hf_cont.comp (continuous_const.mul continuous_id).continuousOn fun r hr ↦ mul_pos hd hr),
      integrableOn_mul_scale_iff hf_cont hd]
  refine ⟨fun hsum ↦ (hscaled_nat (by positivity [rStar_pos] : 0 < c * (2 * rStar))).mp
      (Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
        (hf_nn _ (by positivity [rStar_pos]))) (fun n ↦ (hbounds n).1) hsum),
    fun hint ↦ Summable.of_nonneg_of_le (fun n ↦ Finset.sum_nonneg fun q hq ↦ by
        have hnb := norm_hexPoint_bounds q.1 q.2; rw [(Finset.mem_filter.mp hq).2] at hnb
        exact hf_nn _ (mul_pos hc (lt_of_lt_of_le (by positivity [rStar_pos]) hnb.1)))
      (fun n ↦ (hbounds n).2) (((hscaled_nat (by positivity [rStar_pos])).mpr hint).mul_left 12)⟩

/-- Remark 1.1 (`rem:integrability`): for a c.m.s.d. potential `f`, summability over
`A₂ \ {0}` is equivalent to integrability of `r ↦ r * f r` on `(1, ∞)`. -/
theorem summable_cmsd_hexSubmodule_iff_integrableOn {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    Summable (fun x : {x : hexSubmodule // x ≠ 0} ↦
      f ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume := by
  simpa [one_mul] using summable_scaled_hexSubmodule_iff_integrableOn
    (fun r hr ↦ hf.nonneg hr) hf.antitoneOn (continuousOn_of_isCMSDPotential hf) one_pos

private lemma perturbedLattice_inter_ball_finite'
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ} (hp : ∀ x, ‖p x‖ ≤ M) (r : ℝ) :
    (perturbedLattice p ∩ Metric.ball 0 r).Finite := by
  classical
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ if hv : v ∈ hexSubmodule then v + p ⟨v, hv⟩ else v
  refine ((hexSubmodule_inter_ball_finite (r + M)).image ψ).subset ?_
  rintro y ⟨⟨x, rfl⟩, hyb⟩; rw [Metric.mem_ball, dist_zero_right] at hyb
  refine ⟨(x : EuclideanSpace ℝ (Fin 2)), ⟨x.2, ?_⟩, by simp [ψ, x.2]⟩
  rw [Metric.mem_ball, dist_zero_right]
  have htri := norm_sub_le ((x : EuclideanSpace ℝ (Fin 2)) + p x) (p x)
  rw [add_sub_cancel_right] at htri; linarith [hp x]

/-- Finset of lattice points in `A₂` of norm strictly less than `t`. -/
noncomputable def hexBallFinset' (t : ℝ) : Finset hexSubmodule :=
  Finset.map ⟨fun v : {u // u ∈ (hexSubmodule_inter_ball_finite t).toFinset} ↦
      (⟨v.1, ((hexSubmodule_inter_ball_finite t).mem_toFinset.mp v.2).1⟩ : hexSubmodule),
    fun _ _ hEq ↦ Subtype.ext
      (congrArg (fun u : hexSubmodule ↦ (u : EuclideanSpace ℝ (Fin 2))) hEq)⟩
    (hexSubmodule_inter_ball_finite t).toFinset.attach

lemma mem_hexBallFinset' {t : ℝ} {a : hexSubmodule} :
    a ∈ hexBallFinset' t ↔ ‖(a : EuclideanSpace ℝ (Fin 2))‖ < t := by
  simp only [hexBallFinset', Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨v, hv, hEq⟩ ↦ by
      have hv' := ((hexSubmodule_inter_ball_finite t).mem_toFinset.mp hv).2
      rw [Metric.mem_ball, dist_zero_right] at hv'
      rwa [show (a : EuclideanSpace ℝ (Fin 2)) = v from (congrArg Subtype.val hEq).symm],
    fun ha ↦ ⟨a.1, (hexSubmodule_inter_ball_finite t).mem_toFinset.mpr
      ⟨a.2, by rwa [Metric.mem_ball, dist_zero_right]⟩, Subtype.ext rfl⟩⟩

lemma card_hexBallFinset' (t : ℝ) :
    (hexBallFinset' t).card =
      ((hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball 0 t).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (hexSubmodule_inter_ball_finite t),
    hexBallFinset', Finset.card_map, Finset.card_attach]

lemma hexSubmodule_density_one' :
    Tendsto (fun r : ℝ ↦ ((((hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.ball 0 r).ncard : ℝ) / (Real.pi * r ^ 2))) atTop (𝓝 1) := by
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ∃ z : hexSubmodule,
        x = ((0 : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) +
          (((1 : ℕ) • z : hexSubmodule) : EuclideanSpace ℝ (Fin 2))} =
      (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp only [Set.mem_ofPred_eq, Submodule.coe_zero, zero_add, one_smul, SetLike.mem_coe]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  simpa [hset] using hexSubmodule_coset_density 1 one_pos 0

lemma tendsto_add_div_sq' (c : ℝ) :
    Tendsto (fun r : ℝ ↦ ((r + c) / r) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ (1 + c * r⁻¹) ^ 2) atTop (𝓝 ((1 + c * 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).pow 2
  rw [mul_zero, add_zero, one_pow] at h1
  exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp [hr.ne'])

lemma hexBall_div_area_tendsto (c : ℝ) :
    Tendsto (fun r : ℝ ↦ ((hexBallFinset' (r + c)).card : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 1) := by
  have hshift : Tendsto (fun r : ℝ ↦ r + c) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b - c, fun r hr ↦ by linarith⟩
  have hmul := (hexSubmodule_density_one'.comp hshift).mul (tendsto_add_div_sq' c)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hrc : r + c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hr]
  rw [card_hexBallFinset']
  change (((hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball 0 (r + c)).ncard : ℝ) /
      (Real.pi * (r + c) ^ 2) * ((r + c) / r) ^ 2 = _
  field_simp [Real.pi_ne_zero, hr0.ne', hrc]

lemma norm_add_diff_bounds' {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM : M < rStar / 2) (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) (a : hexSubmodule)
    {y : hexSubmodule} (hy : y ≠ 0) :
    0 < (1 - 2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ ∧
    (1 - 2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖(y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)‖ ∧
    ‖(y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)‖ ≤
      (1 + 2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ := by
  have hy_ge := rStar_le_norm_of_mem_hexSubmodule y.2 (fun h ↦ hy (Subtype.ext h))
  have hM0 : 0 ≤ M := (norm_nonneg (p 0)).trans (hp 0)
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hu : ‖p (a + y) - p a‖ ≤ 2 * M := by
    linarith [norm_sub_le (p (a + y)) (p a), hp (a + y), hp a]
  have htri_lo : ‖(y : EuclideanSpace ℝ (Fin 2))‖ - ‖p (a + y) - p a‖ ≤
      ‖(y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)‖ := by
    have h := norm_sub_le ((y : EuclideanSpace ℝ (Fin 2)) + (p (a + y) - p a)) (p (a + y) - p a)
    rw [add_sub_cancel_right] at h; linarith
  have h1 : 2 * M ≤ (2 * M / rStar) * ‖(y : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ rStar_pos]; nlinarith
  exact ⟨mul_pos hc_pos (lt_of_lt_of_le rStar_pos hy_ge), by linarith,
    by linarith [norm_add_le (y : EuclideanSpace ℝ (Fin 2)) (p (a + y) - p a)]⟩

/-- Preimages in `A₂` of perturbed lattice points `a + p a` inside the ball of radius `r`. -/
noncomputable def preBall (p : hexSubmodule → EuclideanSpace ℝ (Fin 2)) (M r : ℝ) :
    Finset hexSubmodule := by
  classical
  exact (hexBallFinset' (r + M)).filter (fun a ↦ ‖(a : EuclideanSpace ℝ (Fin 2)) + p a‖ < r)

lemma mem_preBall {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M r : ℝ}
    (hM : ∀ x : hexSubmodule, ‖p x‖ ≤ M) {a : hexSubmodule} :
    a ∈ preBall p M r ↔ ‖(a : EuclideanSpace ℝ (Fin 2)) + p a‖ < r := by
  classical
  simp only [preBall, Finset.mem_filter, mem_hexBallFinset', and_iff_right_iff_imp]
  intro ha
  have htri := norm_sub_le ((a : EuclideanSpace ℝ (Fin 2)) + p a) (p a)
  rw [add_sub_cancel_right] at htri; linarith [hM a]

lemma ballEnergy_eq_preBall (f : ℝ → ℝ) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    {M r : ℝ} (hM_lt : M < rStar / 2) (hM : ∀ x : hexSubmodule, ‖p x‖ ≤ M) (hr : M < r) :
    (preBall p M r).card = (perturbedLattice p ∩ Metric.ball 0 r).ncard ∧
      0 < (preBall p M r).card ∧
      ballEnergy f (perturbedLattice p) r =
        ((((preBall p M r).card : ℝ)⁻¹ *
          ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a,
            f (dist ((a : EuclideanSpace ℝ (Fin 2)) + p a)
              ((b : EuclideanSpace ℝ (Fin 2)) + p b)) : ℝ) : EReal) := by
  classical
  let φ : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x
  have hinj := injective_add_of_norm_lt fun x ↦ lt_of_le_of_lt (hM x) hM_lt
  have hfin := perturbedLattice_inter_ball_finite' hM r
  have h0_mem : (0 : hexSubmodule) ∈ preBall p M r :=
    (mem_preBall hM).mpr (by simp only [Submodule.coe_zero, zero_add]; linarith [hM 0])
  have hne : (perturbedLattice p ∩ Metric.ball 0 r).Nonempty :=
    ⟨φ 0, ⟨0, rfl⟩, by rw [Metric.mem_ball, dist_zero_right]; exact (mem_preBall hM).mp h0_mem⟩
  have hB_eq : hfin.toFinset = (preBall p M r).image φ := by
    ext v; rw [hfin.mem_toFinset, Finset.mem_image]
    refine ⟨fun ⟨⟨a, ha⟩, hvb⟩ ↦ ⟨a, (mem_preBall hM).mpr ?_, ha⟩,
      fun ⟨a, ha, hEq⟩ ↦ ⟨⟨a, hEq⟩, by rw [Metric.mem_ball, dist_zero_right, ← hEq]
                                       exact (mem_preBall hM).mp ha⟩⟩
    rw [Metric.mem_ball, dist_zero_right, ← ha] at hvb; exact hvb
  have hcard : (preBall p M r).card = (perturbedLattice p ∩ Metric.ball 0 r).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, hB_eq, Finset.card_image_of_injective _ hinj]
  refine ⟨hcard, Finset.card_pos.mpr ⟨0, h0_mem⟩, ?_⟩
  rw [ballEnergy_def, dite_eq_left ⟨hfin, hne⟩, hB_eq, Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]
  congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.image_erase hinj, Finset.sum_image (fun _ _ _ _ hEq ↦ hinj hEq)]

/-- Remark 1.1 (`rem:integrability`): if `r ↦ r * f r` is not integrable on `(1, ∞)`, then
`configEnergy f (A₂ + p) = ⊤` for every bounded perturbation `p` with `‖p x‖ ≤ M < r_* / 2`. -/
theorem configEnergy_eq_top_of_not_integrableOn {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hnot : ¬ IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hM_lt : M < rStar / 2) (hM : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    configEnergy f (perturbedLattice p) = ⊤ := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg (p 0)).trans (hM 0)
  have hc_pos : 0 < 1 + 2 * M / rStar := by positivity [rStar_pos]
  have hnot_sum : ¬ Summable fun y : {y : hexSubmodule // y ≠ 0} ↦
      f ((1 + 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖) :=
    mt (summable_scaled_hexSubmodule_iff_integrableOn (fun r hr ↦ hf.nonneg hr)
      hf.antitoneOn (continuousOn_of_isCMSDPotential hf) hc_pos).mp hnot
  have hle_all : ∀ B : ℝ, (B : EReal) ≤ configEnergy f (perturbedLattice p) := fun B ↦ by
    let T : ℝ := 2 * (max B 0 + 1)
    have hT_pos : 0 < T := by positivity [le_max_right B 0]
    have hex_K : ∃ K : Finset {y : hexSubmodule // y ≠ 0},
        T ≤ ∑ y ∈ K, f ((1 + 2 * M / rStar) * ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖) := by
      by_contra h; push Not at h
      exact hnot_sum (summable_of_sum_le (fun y ↦ hf.nonneg (mul_pos hc_pos
        (norm_pos_iff.mpr fun h0 ↦ y.2 (Subtype.ext h0)))) fun K ↦ (h K).le)
    rcases hex_K with ⟨K, hK⟩
    let R : ℝ := ((K.sup (fun y ↦ ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖₊) : NNReal) : ℝ)
    have hR_nn : 0 ≤ R := NNReal.coe_nonneg _
    have hR_ge : ∀ y ∈ K, ‖(y.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ R := fun y hy ↦ by
      exact_mod_cast (Finset.le_sup (f := fun x : {x : hexSubmodule // x ≠ 0} ↦
        ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖₊) hy)
    let c₀ : ℝ := -(R + 3 * M)
    have hratio : Tendsto (fun r : ℝ ↦
        ((hexBallFinset' (r + c₀)).card : ℝ) /
          ((perturbedLattice p ∩ Metric.ball 0 r).ncard : ℝ)) atTop (𝓝 1) := by
      have hdiv := (hexBall_div_area_tendsto c₀).div (perturbedLattice_density_one hM_lt hM)
        one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
                             exact div_div_div_cancel_right₀
                               (mul_pos Real.pi_pos (sq_pos_of_pos hr)).ne' _ _)
    have hinj := injective_add_of_norm_lt fun x ↦ lt_of_le_of_lt (hM x) hM_lt
    let φ : hexSubmodule → EuclideanSpace ℝ (Fin 2) := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) + p x
    rw [configEnergy_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (R + 3 * M + 1)] with r hrat hr_big
    obtain ⟨hcard, hpos_c, hball⟩ := ballEnergy_eq_preBall f hM_lt hM (by linarith)
    rw [hball]
    have hinner : ∀ a ∈ hexBallFinset' (r + c₀), a ∈ preBall p M r ∧
        T ≤ ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) := fun a ha ↦ by
      have ha_norm := mem_hexBallFinset'.mp ha
      refine ⟨(mem_preBall hM).mpr (lt_of_le_of_lt (norm_add_le _ _) (by linarith [hM a])), ?_⟩
      let emb : {y : hexSubmodule // y ≠ 0} ↪ hexSubmodule :=
        ⟨fun y ↦ a + y.1, fun _ _ hEq ↦ Subtype.ext (add_left_cancel hEq)⟩
      have hsub : K.map emb ⊆ (preBall p M r).erase a := by
        intro b hb; rcases Finset.mem_map.mp hb with ⟨y, hyK, rfl⟩
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ y.2 (add_eq_left.mp hEq),
          (mem_preBall hM).mpr ?_⟩
        change ‖((a + y.1 : hexSubmodule) : EuclideanSpace ℝ (Fin 2)) + p (a + y.1)‖ < r
        rw [Submodule.coe_add]
        have htri1 := norm_add_le ((a : EuclideanSpace ℝ (Fin 2)) +
          (y.1 : EuclideanSpace ℝ (Fin 2))) (p (a + y.1))
        have htri2 := norm_add_le (a : EuclideanSpace ℝ (Fin 2)) (y.1 : EuclideanSpace ℝ (Fin 2))
        linarith [hR_ge y hyK, hM (a + y.1)]
      have hmap_ge : T ≤ ∑ b ∈ K.map emb, f (dist (φ a) (φ b)) := by
        rw [Finset.sum_map]
        refine hK.trans (Finset.sum_le_sum fun y _ ↦ ?_)
        have hdist : dist (φ a) (φ (emb y)) =
            ‖(y.1 : EuclideanSpace ℝ (Fin 2)) + (p (a + y.1) - p a)‖ := by
          change dist (φ a) (φ (a + y.1)) = _
          dsimp only [φ]; rw [dist_comm, dist_eq_norm, Submodule.coe_add]; congr 1; abel
        rw [hdist]
        obtain ⟨h1, h2, h3⟩ := norm_add_diff_bounds' hM_lt hM a y.2
        exact hf.antitoneOn (lt_of_lt_of_le h1 h2) (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3) h3
      exact hmap_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ ↦
        hf.nonneg (dist_pos.mpr fun hEq ↦ (Finset.ne_of_mem_erase hb).symm (hinj hEq)))
    refine EReal.coe_le_coe_iff.mpr ?_
    have hsum_lo : ((hexBallFinset' (r + c₀)).card : ℝ) * T ≤
        ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) := by
      calc ((hexBallFinset' (r + c₀)).card : ℝ) * T
          = ∑ _a ∈ hexBallFinset' (r + c₀), T := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ hexBallFinset' (r + c₀), ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) :=
            Finset.sum_le_sum fun a ha ↦ (hinner a ha).2
        _ ≤ ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ (hinner a ha).1)
              fun a _ _ ↦ Finset.sum_nonneg fun b hb ↦
                hf.nonneg (dist_pos.mpr fun hEq ↦ (Finset.ne_of_mem_erase hb).symm (hinj hEq))
    rw [← hcard] at hrat
    have h1 := mul_le_mul_of_nonneg_left hsum_lo
      (inv_nonneg.mpr (Nat.cast_nonneg (preBall p M r).card))
    rw [← mul_assoc, ← div_eq_inv_mul] at h1
    change B ≤ ((preBall p M r).card : ℝ)⁻¹ *
      ∑ a ∈ preBall p M r, ∑ b ∈ (preBall p M r).erase a, f (dist (φ a) (φ b))
    nlinarith [le_max_left B 0]
  by_contra hne
  rcases EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne) with ⟨r, hr, _⟩
  exact not_le_of_gt hr (hle_all r)

/-- Remark 1.1 (`rem:integrability`): for a c.m.s.d. potential `f`, `E_f(A₂) < ∞` iff
`r ↦ r * f r` is integrable on `(1, ∞)`. -/
theorem configEnergy_hexSubmodule_ne_top_iff {f : ℝ → ℝ} (hf : IsCMSDPotential f) :
    configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne ?_, fun hint ↦ ?_⟩
  · simpa [perturbedLattice_zero] using configEnergy_eq_top_of_not_integrableOn hf hnot
      (p := 0) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
  · have hsum : Summable fun x : {x : hexSubmodule // x ≠ 0} ↦
        f ((1 - 2 * 0 / rStar) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) := by
      simpa using (summable_cmsd_hexSubmodule_iff_integrableOn hf).mpr hint
    have heq := configEnergy_perturbedLattice_of_periodic (N := 1) one_pos (p := 0)
      (fun _ _ ↦ rfl) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
      (fun r hr ↦ hf.nonneg hr) hf.antitoneOn hsum
    rw [perturbedLattice_zero] at heq; rw [heq]; exact EReal.coe_ne_top _

end IntegrabilityAndTwoInteg

/-! ### Part 2: Gaussian-mixture Fubini identity for periodic perturbations (Section 3.3) -/

section GaussianMixtureFubini

private lemma lintegral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ENNReal} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_gaussianEnergy_of_periodic {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    AEStronglyMeasurable
        (fun α : ℝ≥0 ↦ (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal)
        (bernsteinMeasure f) ∧
      (∀ᵐ (α : ℝ≥0) ∂(bernsteinMeasure f),
        0 ≤ (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal) ∧
      ∫⁻ α : ℝ≥0, ENNReal.ofReal ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal)
          ∂(bernsteinMeasure f) =
        ENNReal.ofReal (∑' x : {x : hexSubmodule // x ≠ 0},
          ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1)) := by
  have hae_pos : ∀ᵐ (α : ℝ≥0) ∂(bernsteinMeasure f), (0 : ℝ) < (α : ℝ) := by
    rw [ae_iff]
    refine measure_mono_null (fun α hα ↦ ?_) ((integrableOn_mul_iff_bernsteinMeasure hf).mp hint).1
    exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm (not_lt.mp hα) (NNReal.coe_nonneg α)))
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  let term : {x : hexSubmodule // x ≠ 0} → ℝ≥0 → ENNReal := fun x α ↦
    ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
      gaussianPot (α : ℝ) ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖)
  have hterm_meas : ∀ x : {x : hexSubmodule // x ≠ 0}, Measurable (term x) := fun x ↦ by
    refine ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun x' _ ↦ ?_))
    have hcont : Continuous fun α : ℝ≥0 ↦
        gaussianPot (α : ℝ) ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖ := by
      change Continuous fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) *
        ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖ ^ 2); fun_prop
    exact hcont.measurable
  have hae_eq : ∀ᵐ (α : ℝ≥0) ∂(bernsteinMeasure f),
      (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal =
        (∑' x : {x : hexSubmodule // x ≠ 0}, term x α).toReal ∧
      0 ≤ (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal ∧
      ENNReal.ofReal ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal) =
        ∑' x : {x : hexSubmodule // x ≠ 0}, term x α := by
    filter_upwards [hae_pos] with α hα
    have hE := gaussianEnergy_perturbedLattice_of_periodic hα hN hp_per hM hp
    have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
    have hsum := summable_integral_relDispMeasure_of_periodic hN hM hp
      (fun _ _ ↦ by rw [gaussianPot_def]; positivity)
      (fun r₁ hr₁ r₂ hr₂ hle ↦ by
        rw [gaussianPot_def, gaussianPot_def]
        exact Real.exp_le_exp.mpr (by
          have hsq : r₁ ^ 2 ≤ r₂ ^ 2 :=
            sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
          nlinarith [mul_pos Real.pi_pos hα]))
      ((summable_gaussianPot_hexSubmodule hα hc_pos).subtype (fun x : hexSubmodule ↦ x ≠ 0))
    have hnn_int : ∀ x : {x : hexSubmodule // x ≠ 0},
        0 ≤ ∫ u, gaussianPot (α : ℝ) ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
          ∂(relDispMeasure N p x.1) := fun x ↦ by
      rw [integral_relDispMeasure, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hN2pos.le)
        (Finset.sum_nonneg fun _ _ ↦ by rw [gaussianPot_def]; positivity)
    have htoReal : (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal =
        ∑' x : {x : hexSubmodule // x ≠ 0},
          ∫ u, gaussianPot (α : ℝ) ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
            ∂(relDispMeasure N p x.1) := by rw [hE, EReal.toReal_coe]
    have hofReal : ENNReal.ofReal ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal) =
        ∑' x : {x : hexSubmodule // x ≠ 0}, term x α := by
      rw [htoReal, ENNReal.ofReal_tsum_of_nonneg hnn_int hsum]
      exact tsum_congr fun x ↦ by rw [integral_relDispMeasure, smul_eq_mul]
    have hnn : 0 ≤ (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal :=
      htoReal ▸ tsum_nonneg hnn_int
    exact ⟨by rw [← hofReal, ENNReal.toReal_ofReal hnn], hnn, hofReal⟩
  refine ⟨((Measurable.tsum hterm_meas).ennreal_toReal).aestronglyMeasurable.congr
      (hae_eq.mono fun _ h ↦ h.1.symm),
    hae_eq.mono fun _ h ↦ h.2.1, ?_⟩
  rw [lintegral_congr_ae (hae_eq.mono fun _ h ↦ h.2.2),
    lintegral_tsum (fun x ↦ (hterm_meas x).aemeasurable)]
  have hrep := representsGaussianMixture_bernsteinMeasure hf
  have hterm_int : ∀ x : {x : hexSubmodule // x ≠ 0},
      ∫⁻ α : ℝ≥0, term x α ∂(bernsteinMeasure f) =
        ENNReal.ofReal (∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖
          ∂(relDispMeasure N p x.1)) := fun x ↦ by
    have hrew : ∀ α : ℝ≥0, term x α =
        ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * ∑ x' ∈ periodFundDomain N,
          ENNReal.ofReal (gaussianPot (α : ℝ)
            ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖) := fun α ↦ by
      dsimp only [term]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN2pos.le),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by rw [gaussianPot_def]; positivity]
    simp_rw [hrew]
    have hm1 : ∀ x' ∈ periodFundDomain N, Measurable fun α : ℝ≥0 ↦
        ENNReal.ofReal (gaussianPot (α : ℝ)
          ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖) := fun x' _ ↦ by
      have hcont : Continuous fun α : ℝ≥0 ↦
          gaussianPot (α : ℝ) ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖ := by
        change Continuous fun α : ℝ≥0 ↦ Real.exp (-Real.pi * (α : ℝ) *
          ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖ ^ 2); fun_prop
      exact (ENNReal.continuous_ofReal.comp hcont).measurable
    rw [lintegral_const_mul _ (Finset.measurable_sum _ hm1), lintegral_finset_sum_local _ hm1]
    have hsum_eq : ∑ x' ∈ periodFundDomain N,
          ∫⁻ α : ℝ≥0, ENNReal.ofReal (gaussianPot (α : ℝ)
            ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖) ∂(bernsteinMeasure f) =
        ∑ x' ∈ periodFundDomain N,
          ENNReal.ofReal (f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + (p (x' + x.1) - p x')‖) :=
      Finset.sum_congr rfl fun x' _ ↦ by
        obtain ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM hp x' x.2
        have hd_pos := lt_of_lt_of_le h1 h2
        rw [← ofReal_integral_eq_lintegral_ofReal (hrep.1 _ hd_pos)
          (ae_of_all _ fun α ↦ show 0 ≤ gaussianPot (α : ℝ) _ by rw [gaussianPot_def]; positivity),
          ← hrep.2 _ hd_pos]
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun x' _ ↦
        hf.nonneg (let ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM hp x' x.2; lt_of_lt_of_le h1 h2),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN2pos.le), integral_relDispMeasure, smul_eq_mul]
  simp_rw [hterm_int]
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hsum_f := summable_integral_relDispMeasure_of_periodic hN hM hp (fun r hr ↦ hf.nonneg hr)
    hf.antitoneOn ((summable_scaled_hexSubmodule_iff_integrableOn (fun r hr ↦ hf.nonneg hr)
      hf.antitoneOn (continuousOn_of_isCMSDPotential hf) hc_pos).mpr hint)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by
      rw [integral_relDispMeasure, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hN2pos.le) (Finset.sum_nonneg fun x' _ ↦
        hf.nonneg (let ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM hp x' x.2
                   lt_of_lt_of_le h1 h2))) hsum_f]

/-- Section 3.3: for any integrable c.m.s.d. potential `f` and bounded `N A₂`-periodic
perturbation `p`, `α ↦ (E_α(A₂ + p)).toReal` is `W_f`-integrable. -/
theorem integrable_gaussianEnergy_toReal_of_periodic {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    Integrable (fun α : ℝ≥0 ↦ (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal)
      (bernsteinMeasure f) := by
  obtain ⟨hmeas, hnn, hlint⟩ := lintegral_gaussianEnergy_of_periodic hf hint hN hp_per hM hp
  rw [integrable_iff_lintegral_ofReal_lt_top hmeas hnn, hlint]
  exact ENNReal.ofReal_lt_top

/-- Section 3.3 (Gaussian-mixture Fubini identity): for any integrable c.m.s.d. potential `f`
and bounded `N A₂`-periodic perturbation `p`, `E_f(A₂ + p) = ∫ E_α(A₂ + p) dW_f(α)`. -/
theorem configEnergy_perturbedLattice_eq_integral_gaussianEnergy {f : ℝ → ℝ}
    (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    configEnergy f (perturbedLattice p) =
      ((∫ α : ℝ≥0, (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal
        ∂(bernsteinMeasure f) : ℝ) : EReal) := by
  obtain ⟨_, hnn, hlint⟩ := lintegral_gaussianEnergy_of_periodic hf hint hN hp_per hM hp
  have hint_g := integrable_gaussianEnergy_toReal_of_periodic hf hint hN hp_per hM hp
  have hc_pos : 0 < 1 - 2 * M / rStar := by rw [sub_pos, div_lt_one rStar_pos]; linarith
  have hsum_bd := (summable_scaled_hexSubmodule_iff_integrableOn (fun r hr ↦ hf.nonneg hr)
    hf.antitoneOn (continuousOn_of_isCMSDPotential hf) hc_pos).mpr hint
  rw [configEnergy_perturbedLattice_of_periodic hN hp_per hM hp
    (fun r hr ↦ hf.nonneg hr) hf.antitoneOn hsum_bd]
  congr 1
  have hofReal : ENNReal.ofReal (∫ α : ℝ≥0, (gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal
        ∂(bernsteinMeasure f)) =
      ENNReal.ofReal (∑' x : {x : hexSubmodule // x ≠ 0},
        ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_g hnn, hlint]
  have htsum_nn : 0 ≤ ∑' x : {x : hexSubmodule // x ≠ 0},
      ∫ u, f ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1) :=
    tsum_nonneg fun x ↦ by
      rw [integral_relDispMeasure, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg (N : ℝ))) (Finset.sum_nonneg fun x' _ ↦
        hf.nonneg (let ⟨h1, h2, _⟩ := norm_add_diff_bounds' hM hp x' x.2; lt_of_lt_of_le h1 h2))
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) htsum_nn).mp hofReal).symm

/-- Section 3.3: Gaussian-mixture representation of the energy difference
`E_f(A₂ + p) - E_f(A₂) = ∫ (E_α(A₂ + p) - E_α(A₂)) dW_f(α)` for periodic perturbations. -/
theorem configEnergy_sub_hexSubmodule_eq_integral {f : ℝ → ℝ} (hf : IsCMSDPotential f)
    (hint : IntegrableOn (fun r : ℝ ↦ r * f r) (Set.Ioi (1 : ℝ)) volume)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp_per : IsLatticePeriodic N p) {M : ℝ} (hM : M < rStar / 2)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ M) :
    (configEnergy f (perturbedLattice p)).toReal -
        (configEnergy f (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal =
      ∫ α : ℝ≥0, ((gaussianEnergy (α : ℝ) (perturbedLattice p)).toReal -
        (gaussianEnergy (α : ℝ) (hexSubmodule : Set (EuclideanSpace ℝ (Fin 2)))).toReal)
        ∂(bernsteinMeasure f) := by
  have hp_eq := configEnergy_perturbedLattice_eq_integral_gaussianEnergy hf hint hN hp_per hM hp
  have h0_eq := configEnergy_perturbedLattice_eq_integral_gaussianEnergy hf hint (N := 1) one_pos
    (p := 0) (fun _ _ ↦ rfl) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
  have hint_p := integrable_gaussianEnergy_toReal_of_periodic hf hint hN hp_per hM hp
  have hint_0 := integrable_gaussianEnergy_toReal_of_periodic hf hint (N := 1) one_pos
    (p := 0) (fun _ _ ↦ rfl) (M := 0) (by positivity [rStar_pos]) (fun _ ↦ by simp)
  rw [perturbedLattice_zero] at h0_eq hint_0
  rw [hp_eq, h0_eq, EReal.toReal_coe, EReal.toReal_coe, ← integral_sub hint_p hint_0]

end GaussianMixtureFubini

lemma mem_periodFundDomain_iff' {N : ℕ} {x : hexSubmodule} :
    x ∈ periodFundDomain N ↔ ∃ i < N, ∃ j < N, x = hexPoint (i : ℤ) (j : ℤ) := by
  rw [periodFundDomain_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ ↦ ⟨i, hi, j, hj, by rw [← h, hexPoint_def]⟩,
    fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, ⟨hi, hj⟩, by rw [h, hexPoint_def]⟩⟩

lemma norm_le_of_mem_periodFundDomain {N : ℕ} {x₀ : hexSubmodule}
    (hx₀ : x₀ ∈ periodFundDomain N) :
    ‖(x₀ : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * (N : ℝ) * rStar := by
  rcases mem_periodFundDomain_iff'.mp hx₀ with ⟨i, hi, j, hj, rfl⟩
  rw [hexPoint_def]; dsimp only
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, Int.cast_natCast]
  calc ‖(i : ℝ) • hexSigma + (j : ℝ) • hexTau‖
      ≤ ‖(i : ℝ) • hexSigma‖ + ‖(j : ℝ) • hexTau‖ := norm_add_le _ _
    _ = (i : ℝ) * rStar + (j : ℝ) * rStar := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Nat.cast_nonneg _), norm_hexSigma, norm_hexTau]
    _ ≤ 2 * (N : ℝ) * rStar := by
        have hi' : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
        have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
        nlinarith [rStar_pos]

end Papers.arxiv_2511_03353
