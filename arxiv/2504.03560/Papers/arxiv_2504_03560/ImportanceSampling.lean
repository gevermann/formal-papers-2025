module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.PolyhedralOptimality
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import PaperLib.Probability.GaussianTail.MillsRatio

/-!
# Importance Sampling Families and Variance Reduction

Radon–Nikodym importance sampling, minimum-variance oracle IS characterization and squared-norm
counterexample, parametric IS classes, exponential tilting (including normal quantile estimation),
and exponential tilting including normal quantile estimation (`arXiv:2504.03560`,
Sections 3–3.1) under standard Lean axioms.
-/

public section
open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix
local notation:1024 "EucV" n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat" m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation "covM" => TauCeti.covMatrix
variable {p s r m I : ℕ}

private lemma hasGradientAt_inner_left {n : ℕ} (v x : EucV n) :
    HasGradientAt (fun u ↦ ⟪v, u⟫) v x :=
  hasGradientAt_iff_isLittleO.mpr (by simp [← inner_sub_right])

private lemma hasGradientAt_inner_right {n : ℕ} (v x : EucV n) :
    HasGradientAt (fun u ↦ ⟪u, v⟫) v x := by
  simpa [real_inner_comm v] using hasGradientAt_inner_left v x

private lemma hasGradientAt_add {n : ℕ} {f g : EucV n → ℝ} {f' g' x : EucV n}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun u ↦ f u + g u) (f' + g') x :=
  hasGradientAt_iff_hasFDerivAt.mpr (by rw [map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt)

private lemma hasGradientAt_neg {n : ℕ} {f : EucV n → ℝ} {f' x : EucV n}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun u ↦ -f u) (-f') x :=
  hasGradientAt_iff_hasFDerivAt.mpr (by rw [map_neg]; exact hf.hasFDerivAt.neg)

private lemma hasGradientAt_comp {n : ℕ} {f : ℝ → ℝ} {f' : ℝ} {g : EucV n → ℝ} {g' x : EucV n}
    (hg : HasGradientAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasGradientAt (fun u ↦ f (g u)) (f' • g') x :=
  HasDerivAt.comp_hasGradientAt (g := g) (x := x) hf hg

/-! ### 1. General Radon–Nikodym Importance Sampling and Minimum-Variance Oracle -/
section GeneralRN
variable (G : EucV s → EucV r → EucV s) (ℙ₀ ℙ_IS : Measure (EucV r)) (θ : EucV s) (x : EucV r)
/-- Importance-sampled stochastic gradient `(dℙ₀ / dℙ_IS)(x) • G(θ, x)`. -/
noncomputable def rnISStochGrad : EucV s := (ℙ₀.rnDeriv ℙ_IS x).toReal • G θ x
theorem rnISStochGrad_def :
    rnISStochGrad G ℙ₀ ℙ_IS = fun θ x ↦ (ℙ₀.rnDeriv ℙ_IS x).toReal • G θ x := by rfl
@[local simp] theorem rnISStochGrad_apply :
    rnISStochGrad G ℙ₀ ℙ_IS θ x = (ℙ₀.rnDeriv ℙ_IS x).toReal • G θ x := by rfl
end GeneralRN
attribute [local simp] rnISStochGrad_apply

private lemma integral_rnDeriv_smul_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℙ₀ ℙ_IS : Measure α} [SigmaFinite ℙ₀] [SigmaFinite ℙ_IS]
    (hab : ℙ₀ ≪ ℙ_IS) (g : α → E) :
    ∫ x, (ℙ₀.rnDeriv ℙ_IS x).toReal • g x ∂ℙ_IS = ∫ x, g x ∂ℙ₀ := by
  rw [← integral_withDensity_eq_integral_toReal_smul (ℙ₀.measurable_rnDeriv ℙ_IS)
    (ℙ₀.rnDeriv_lt_top ℙ_IS), Measure.withDensity_rnDeriv_eq ℙ₀ ℙ_IS hab]

/-- Change-of-measure unbiasedness `∫ rnISStochGrad G ℙ₀ ℙ_IS θ x dℙ_IS = ∫ G θ x dℙ₀`. -/
theorem integral_rnISStochGrad_eq {G : EucV s → EucV r → EucV s} {ℙ₀ ℙ_IS : Measure (EucV r)}
    [SigmaFinite ℙ₀] [SigmaFinite ℙ_IS] (hab : ℙ₀ ≪ ℙ_IS) (θ : EucV s) :
    ∫ x, rnISStochGrad G ℙ₀ ℙ_IS θ x ∂ℙ_IS = ∫ x, G θ x ∂ℙ₀ :=
  integral_rnDeriv_smul_eq hab (G θ)

/-- Second-moment change-of-measure identity for `rnISStochGrad`. -/
theorem integral_norm_rnISStochGrad_sq_eq {G : EucV s → EucV r → EucV s}
    {ℙ₀ ℙ_IS : Measure (EucV r)} [SigmaFinite ℙ₀] [SigmaFinite ℙ_IS] (hab : ℙ₀ ≪ ℙ_IS)
    (θ : EucV s) : ∫ x, ‖rnISStochGrad G ℙ₀ ℙ_IS θ x‖ ^ 2 ∂ℙ_IS =
      ∫ x, (ℙ₀.rnDeriv ℙ_IS x).toReal * ‖G θ x‖ ^ 2 ∂ℙ₀ := by
  have hpt (x : EucV r) : ‖rnISStochGrad G ℙ₀ ℙ_IS θ x‖ ^ 2 =
      (ℙ₀.rnDeriv ℙ_IS x).toReal • ((ℙ₀.rnDeriv ℙ_IS x).toReal * ‖G θ x‖ ^ 2) := by
    rw [rnISStochGrad_apply, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
    ring
  simp_rw [hpt]; exact integral_rnDeriv_smul_eq hab _

/-- Trace of the projected IS gradient covariance `tr(Var_{ℙ_IS}(P_{A_a*} G_IS(θ*, X)))`. -/
noncomputable def projISVarTrace (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ ℙ_IS : Measure (EucV r))
    (G : EucV s → EucV r → EucV s) (θStar : EucV s) : ℝ :=
  (covM (ℙ_IS.map (fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)))).trace
theorem projISVarTrace_def (A : Mat p s) (b : Fin p → ℝ) (ℙ₀ ℙ_IS : Measure (EucV r))
    (G : EucV s → EucV r → EucV s) (θStar : EucV s) : projISVarTrace A b ℙ₀ ℙ_IS G θStar =
      (covM (ℙ_IS.map (fun x ↦
        activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)))).trace := by rfl

theorem projISVarTrace_eq_second_moment_sub {A : Mat p s} {b : Fin p → ℝ}
    {ℙ₀ ℙ_IS : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ_IS]
    (hab : ℙ₀ ≪ ℙ_IS) {G : EucV s → EucV r → EucV s} {θStar : EucV s}
    (hY : MemLp (fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)) 2 ℙ_IS) :
    projISVarTrace A b ℙ₀ ℙ_IS G θStar =
      (∫ x, ‖activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)‖ ^ 2 ∂ℙ_IS) -
        ‖∫ x, activeProjector A b θStar (G θStar x) ∂ℙ₀‖ ^ 2 := by
  set Y : EucV r → EucV s := fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)
  have hYm := hY.aestronglyMeasurable.aemeasurable
  have : IsProbabilityMeasure (ℙ_IS.map Y) := (Measure.isProbabilityMeasure_map_iff hYm).mpr ‹_›
  have hμ : MemLp id 2 (ℙ_IS.map Y) := (memLp_map_measure_iff aestronglyMeasurable_id hYm).mpr hY
  have htr := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (ℙ_IS.map Y) hμ 0
  simp only [sub_zero] at htr
  have hid : ∫ x, x ∂(ℙ_IS.map Y) = ∫ x, Y x ∂ℙ_IS :=
    integral_map hYm (aestronglyMeasurable_id (μ := ℙ_IS.map Y))
  rw [integral_map hYm (by fun_prop), hid] at htr
  have hmean : ∫ x, Y x ∂ℙ_IS = ∫ x, activeProjector A b θStar (G θStar x) ∂ℙ₀ := by
    simp_rw [Y, rnISStochGrad_apply, map_smul]; exact integral_rnDeriv_smul_eq hab _
  rw [projISVarTrace_def]; linarith [hmean ▸ htr]

/-- Minimum-variance oracle IS measure proportional to `‖h x‖ dℙ₀(x)`. -/
noncomputable def oracleISMeasure (ℙ₀ : Measure (EucV r)) (h : EucV r → EucV s) :
    Measure (EucV r) :=
  ℙ₀.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, ‖h y‖ ∂ℙ₀)⁻¹ * ‖h x‖))
theorem oracleISMeasure_def (ℙ₀ : Measure (EucV r)) (h : EucV r → EucV s) :
    oracleISMeasure ℙ₀ h =
      ℙ₀.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, ‖h y‖ ∂ℙ₀)⁻¹ * ‖h x‖)) := by rfl

/-- Squared-norm weighted IS measure proportional to `‖h x‖² dℙ₀(x)`. -/
noncomputable def paperSquaredISMeasure (ℙ₀ : Measure (EucV r)) (h : EucV r → EucV s) :
    Measure (EucV r) :=
  ℙ₀.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, ‖h y‖ ^ 2 ∂ℙ₀)⁻¹ * ‖h x‖ ^ 2))
theorem paperSquaredISMeasure_def (ℙ₀ : Measure (EucV r)) (h : EucV r → EucV s) :
    paperSquaredISMeasure ℙ₀ h =
      ℙ₀.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, ‖h y‖ ^ 2 ∂ℙ₀)⁻¹ * ‖h x‖ ^ 2)) := by rfl

private lemma withDensity_norm_props {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {w : EucV r → ℝ} (hw_int : Integrable w ℙ₀) (hw_pos : ∀ᵐ x ∂ℙ₀, 0 < w x) :
    let c := ∫ y, w y ∂ℙ₀; let ν := ℙ₀.withDensity (fun x ↦ ENNReal.ofReal (c⁻¹ * w x))
    0 < c ∧ IsProbabilityMeasure ν ∧ ℙ₀ ≪ ν ∧
      (∀ᵐ x ∂ν, (ℙ₀.rnDeriv ν x).toReal = c / w x) := by
  dsimp only; set c := ∫ y, w y ∂ℙ₀
  set φ : EucV r → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c⁻¹ * w x); set ν := ℙ₀.withDensity φ
  have hw_nn : 0 ≤ᵐ[ℙ₀] w := hw_pos.mono fun _ hx ↦ hx.le
  have hc_pos : 0 < c := by
    rw [integral_pos_iff_support_of_nonneg_ae hw_nn hw_int]
    have h1 : ℙ₀ {x | 0 < w x} = 1 := by
      rw [← measure_univ (μ := ℙ₀)]; exact measure_congr (ae_eq_univ.mpr (ae_iff.mp hw_pos))
    exact (h1 ▸ zero_lt_one).trans_le (measure_mono fun x (hx : 0 < w x) ↦ hx.ne')
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw_int.const_mul c⁻¹)
        (hw_nn.mono fun _ hx ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) hx),
      integral_const_mul, inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]⟩
  have hφ_aem : AEMeasurable φ ℙ₀ := ENNReal.measurable_ofReal.comp_aemeasurable
    (hw_int.aestronglyMeasurable.aemeasurable.const_mul c⁻¹)
  have hφ_ne0 : ∀ᵐ x ∂ℙ₀, φ x ≠ 0 := hw_pos.mono fun x hx ↦
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hc_pos) hx)).ne'
  have hab : ℙ₀ ≪ ν := Measure.AbsolutelyContinuous.mk fun S hSm hS0 ↦ by
    rw [withDensity_apply _ hSm, lintegral_eq_zero_iff' hφ_aem.restrict] at hS0
    have h0 : ∀ᵐ x ∂ℙ₀, x ∉ S := by
      filter_upwards [ae_imp_of_ae_restrict hS0, hφ_ne0] with x hx hne hs using hne (hx hs)
    simpa [Classical.not_not] using ae_iff.mp h0
  have hrn := Measure.rnDeriv_withDensity_right ℙ₀ ℙ₀ hφ_aem hφ_ne0
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hae0 : ∀ᵐ x ∂ℙ₀, (ℙ₀.rnDeriv ν x).toReal = c / w x := by
    filter_upwards [hrn, ℙ₀.rnDeriv_self, hw_pos] with x hx hself hwx
    rw [hx, hself, mul_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (mul_pos (inv_pos.mpr hc_pos) hwx).le]
    field_simp [hc_pos.ne', hwx.ne']
  exact ⟨hc_pos, hprob, hab, (withDensity_absolutelyContinuous ℙ₀ φ).ae_le hae0⟩

/-- Unsquared-norm `oracleISMeasure` minimizes `projISVarTrace` across all dominated IS laws. -/
theorem oracleISMeasure_unsquared_isMin_trace {A : Mat p s} {b : Fin p → ℝ}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {G : EucV s → EucV r → EucV s}
    {θStar : EucV s} (hG_meas : AEStronglyMeasurable (G θStar) ℙ₀)
    (hh_int : Integrable (fun x ↦ ‖activeProjector A b θStar (G θStar x)‖) ℙ₀)
    (hh_ne : ∀ᵐ x ∂ℙ₀, activeProjector A b θStar (G θStar x) ≠ 0) :
    let h := fun x ↦ activeProjector A b θStar (G θStar x); let ℙStar := oracleISMeasure ℙ₀ h
    IsProbabilityMeasure ℙStar ∧ ℙ₀ ≪ ℙStar ∧
      MemLp (fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙStar θStar x)) 2 ℙStar ∧
      projISVarTrace A b ℙ₀ ℙStar G θStar = (∫ x, ‖h x‖ ∂ℙ₀) ^ 2 - ‖∫ x, h x ∂ℙ₀‖ ^ 2 ∧
      ∀ ℙ_IS : Measure (EucV r), IsProbabilityMeasure ℙ_IS → ℙ₀ ≪ ℙ_IS →
        MemLp (fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)) 2 ℙ_IS →
        projISVarTrace A b ℙ₀ ℙStar G θStar ≤ projISVarTrace A b ℙ₀ ℙ_IS G θStar := by
  dsimp only; set h := fun x ↦ activeProjector A b θStar (G θStar x)
  set c := ∫ y, ‖h y‖ ∂ℙ₀; set ℙStar := oracleISMeasure ℙ₀ h
  obtain ⟨hc_pos, hprob, hab, hrn⟩ := withDensity_norm_props hh_int
    (hh_ne.mono fun _ hx ↦ norm_pos_iff.mpr hx)
  rw [← oracleISMeasure_def] at hprob hab hrn
  have : IsProbabilityMeasure ℙStar := hprob
  have h_aem : AEStronglyMeasurable h ℙStar :=
    ((activeProjector A b θStar).toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      hG_meas).mono_ac (withDensity_absolutelyContinuous _ _)
  set YStar : EucV r → EucV s :=
    fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙStar θStar x)
  have hYStar_eq (x) : YStar x = (ℙ₀.rnDeriv ℙStar x).toReal • h x := by
    dsimp only [YStar, h]; rw [rnISStochGrad_apply, map_smul]
  have hYStar_norm : ∀ᵐ x ∂ℙStar, ‖YStar x‖ = c := by
    filter_upwards [hrn, (withDensity_absolutelyContinuous ℙ₀ _).ae_le hh_ne] with x hx hnx
    rw [hYStar_eq, norm_smul, hx, Real.norm_of_nonneg (div_nonneg hc_pos.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hnx)]
  have hYStar_meas : AEStronglyMeasurable YStar ℙStar := by
    rw [show YStar = fun x ↦ (ℙ₀.rnDeriv ℙStar x).toReal • h x from funext hYStar_eq]
    exact (ℙ₀.measurable_rnDeriv ℙStar).ennreal_toReal.aemeasurable.aestronglyMeasurable.smul
      h_aem
  have hYStar_lp : MemLp YStar 2 ℙStar :=
    MemLp.of_bound hYStar_meas c (hYStar_norm.mono fun _ hx ↦ hx.le)
  have htrStar : projISVarTrace A b ℙ₀ ℙStar G θStar = c ^ 2 - ‖∫ x, h x ∂ℙ₀‖ ^ 2 := by
    rw [projISVarTrace_eq_second_moment_sub hab hYStar_lp, integral_congr_ae
      (hYStar_norm.mono fun x hx ↦ show ‖YStar x‖ ^ 2 = c ^ 2 by rw [hx]), integral_const]
    simp; rfl
  refine ⟨hprob, hab, hYStar_lp, htrStar, fun ℙ_IS hP_IS hab_IS hY_IS ↦ ?_⟩
  rw [htrStar, projISVarTrace_eq_second_moment_sub hab_IS hY_IS]
  set Z : EucV r → ℝ := fun x ↦ ‖activeProjector A b θStar (rnISStochGrad G ℙ₀ ℙ_IS θStar x)‖
  have hZ_int : Integrable Z ℙ_IS := hY_IS.norm.integrable one_le_two
  have hZ_sq : Integrable (fun x ↦ Z x ^ 2) ℙ_IS := hY_IS.norm.integrable_sq
  have hZ_mean : ∫ x, Z x ∂ℙ_IS = c := by
    have hpt (x) : Z x = (ℙ₀.rnDeriv ℙ_IS x).toReal • ‖h x‖ := by
      dsimp only [Z, h]
      rw [rnISStochGrad_apply, map_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ← smul_eq_mul]
    simp_rw [hpt]; exact integral_rnDeriv_smul_eq hab_IS _
  have hnn : 0 ≤ ∫ x, (Z x - c) ^ 2 ∂ℙ_IS := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x, (Z x - c) ^ 2 ∂ℙ_IS = (∫ x, Z x ^ 2 ∂ℙ_IS) - c ^ 2 := by
    calc ∫ x, (Z x - c) ^ 2 ∂ℙ_IS
      _ = ∫ x, ((Z x ^ 2 - (2 * c) * Z x) + c ^ 2) ∂ℙ_IS :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ x, (Z x ^ 2 - (2 * c) * Z x) ∂ℙ_IS) + ∫ _, c ^ 2 ∂ℙ_IS :=
        integral_add (hZ_sq.sub (hZ_int.const_mul _)) (integrable_const _)
      _ = ((∫ x, Z x ^ 2 ∂ℙ_IS) - (2 * c) * ∫ x, Z x ∂ℙ_IS) + c ^ 2 := by
        rw [integral_sub hZ_sq (hZ_int.const_mul _), integral_const_mul, integral_const]; simp
      _ = (∫ x, Z x ^ 2 ∂ℙ_IS) - c ^ 2 := by rw [hZ_mean]; ring
  linarith

/-- Concrete counterexample on a bounded polyhedron satisfying `AssumptionSO` where the
squared-norm distribution `paperSquaredISMeasure` has strictly larger `projISVarTrace` (`2`) than
`oracleISMeasure` (`16 / 9`). -/
theorem exists_squaredNorm_oracleIS_not_optimal_counterexample :
    ∃ (A : Mat 2 1) (b : Fin 2 → ℝ) (F : EucV 1 → EucV 1 → ℝ) (ℙ₀ : Measure (EucV 1))
      (θStar : EucV 1), IsProbabilityMeasure ℙ₀ ∧ AssumptionSO A b (expectedObj F ℙ₀) θStar ∧
      let h := fun x ↦ activeProjector A b θStar (stochGrad F θStar x)
      IsProbabilityMeasure (paperSquaredISMeasure ℙ₀ h) ∧ ℙ₀ ≪ paperSquaredISMeasure ℙ₀ h ∧
      projISVarTrace A b ℙ₀ (oracleISMeasure ℙ₀ h) (stochGrad F) θStar <
        projISVarTrace A b ℙ₀ (paperSquaredISMeasure ℙ₀ h) (stochGrad F) θStar := by
  let A : Mat 2 1 := ![![1], ![-1]]; let b : Fin 2 → ℝ := ![4, 4]
  let x₁ : EucV 1 := toLp 2 ![1]; let x₂ : EucV 1 := toLp 2 ![-2]
  let ℙ₀ : Measure (EucV 1) :=
    ENNReal.ofReal (2 / 3) • Measure.dirac x₁ + ENNReal.ofReal (1 / 3) • Measure.dirac x₂
  let F (θ x : EucV 1) : ℝ := (1 / 2 : ℝ) * ‖θ‖ ^ 2 + ⟪θ, x⟫
  have hprob₀ : IsProbabilityMeasure ℙ₀ := ⟨by
    simp only [ℙ₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hint_dirac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (g : EucV 1 → E)
      (hg : Measurable g) : ∫ x, g x ∂ℙ₀ = (2 / 3 : ℝ) • g x₁ + (1 / 3 : ℝ) • g x₂ := by
    have hi1 : Integrable g (ENNReal.ofReal (2 / 3) • Measure.dirac x₁) :=
      (integrable_dirac (a := x₁) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable g (ENNReal.ofReal (1 / 3) • Measure.dirac x₂) :=
      (integrable_dirac (a := x₂) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ x₁ hg.stronglyMeasurable, integral_dirac' _ x₂ hg.stronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hf_eq (θ : EucV 1) : expectedObj F ℙ₀ θ = (1 / 2 : ℝ) * (θ 0) ^ 2 := by
    rw [expectedObj_apply, hint_dirac _ (by fun_prop)]
    simp [F, x₁, x₂, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]; ring
  have hf_fun : expectedObj F ℙ₀ = fun θ : EucV 1 ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
    ext θ; rw [hf_eq, PiLp.norm_sq_eq_of_L2]; simp
  have hG_eq (θ x : EucV 1) : stochGrad F θ x = θ + x := by
    rw [stochGrad_apply]
    have hg1 : HasGradientAt (fun u : EucV 1 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) θ θ := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add 1 0 θ
    exact (hasGradientAt_add hg1 (hasGradientAt_inner_right x θ)).gradient
  have h0_mem : (0 : EucV 1) ∈ polyhedron A b :=
    mem_polyhedron_iff.mpr fun j ↦ by fin_cases j <;> simp [A, b, Matrix.mulVec, dotProduct]
  have hact0 : activeFinset A b (0 : EucV 1) = ∅ := by
    ext j; rw [mem_activeFinset_iff]; fin_cases j <;> simp [A, b, Matrix.mulVec, dotProduct]
  have hP0 (v : EucV 1) : activeProjector A b (0 : EucV 1) v = v :=
    activeProjector_apply_eq_self_iff.mpr (mem_activeNullspace_iff.mpr fun j hj ↦ by
      rw [hact0] at hj; exact absurd hj (Finset.notMem_empty j))
  have hSO : AssumptionSO A b (expectedObj F ℙ₀) 0 := by
    refine ⟨?_, ⟨Set.univ, isOpen_univ, subset_univ _, ?_⟩,
      ⟨Set.univ, isOpen_univ, mem_univ _, ?_⟩, h0_mem, ?_, ?_, ?_⟩
    · refine ⟨convex_polyhedron A b, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
      simp only [hf_eq, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      rw [show c₂ = 1 - c₁ by linarith] at hc₂ ⊢
      nlinarith [mul_nonneg (mul_nonneg hc₁ hc₂) (sq_nonneg (u 0 - v 0))]
    · rw [hf_fun]; exact (contDiff_norm_sq ℝ).const_smul (1 / 2 : ℝ) |>.contDiffOn
    · rw [hf_fun]; exact (contDiff_norm_sq ℝ).const_smul (1 / 2 : ℝ) |>.contDiffOn
    · intro θ _ hne
      have hθ0 : θ 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i; exact h0)
      rw [hf_eq, hf_eq]; simp only [PiLp.zero_apply]; nlinarith [sq_pos_of_ne_zero hθ0]
    · have hgrad : gradient (expectedObj F ℙ₀) = id := by
        ext θ : 1; rw [hf_fun]; simpa using TauCeti.gradient_mul_norm_sq_add (E := EucV 1) 1 0 θ
      have hH : hessianMatrix (expectedObj F ℙ₀) 0 = 1 := by
        apply Matrix.toEuclideanLin.injective; ext v : 1
        rw [toEuclideanLin_hessianMatrix, hessianLin_apply]; simp [hgrad]
      rw [hH]; exact Matrix.PosDef.one
    · rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨4, fun θ hθ ↦ ?_⟩
      have h0 := mem_polyhedron_iff.mp hθ 0; have h1 := mem_polyhedron_iff.mp hθ 1
      simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul] at h0 h1
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith, h0⟩
  set h : EucV 1 → EucV 1 := fun x ↦ activeProjector A b 0 (stochGrad F 0 x)
  have hh_eq (x : EucV 1) : h x = x := by dsimp only [h]; rw [hP0, hG_eq, zero_add]
  have hae_pair : ∀ᵐ x ∂ℙ₀, x = x₁ ∨ x = x₂ := by rw [ae_iff]; simp [ℙ₀, not_or]
  have hh_ne : ∀ᵐ x ∂ℙ₀, h x ≠ 0 := hae_pair.mono fun x hx ↦ by
    rcases hx with rfl | rfl <;> intro hc <;> have hc0 := congr_arg (· 0) (hh_eq _ ▸ hc) <;>
      simp [x₁, x₂] at hc0
  have hx1_norm : ‖x₁‖ = 1 := by simp [x₁, EuclideanSpace.norm_eq]
  have hx2_norm : ‖x₂‖ = 2 := by simp [x₂, EuclideanSpace.norm_eq]
  have hh_int1 : Integrable (fun x ↦ ‖h x‖) ℙ₀ :=
    ((integrable_dirac (a := x₁) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (a := x₂) (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hh_int2 : Integrable (fun x ↦ ‖h x‖ ^ 2) ℙ₀ :=
    ((integrable_dirac (a := x₁) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (a := x₂) (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hc1 : ∫ x, ‖h x‖ ∂ℙ₀ = 4 / 3 := by
    simp_rw [hh_eq]; rw [hint_dirac _ continuous_norm.measurable, hx1_norm, hx2_norm]; norm_num
  have hc2 : ∫ x, ‖h x‖ ^ 2 ∂ℙ₀ = 2 := by
    simp_rw [hh_eq]; rw [hint_dirac _ (by fun_prop), hx1_norm, hx2_norm]; norm_num
  have hmean0 : ∫ x, h x ∂ℙ₀ = 0 := by
    simp_rw [hh_eq]; rw [hint_dirac (fun x ↦ x) measurable_id]; ext i; fin_cases i
    simp [x₁, x₂]; ring
  have hG_meas : AEStronglyMeasurable (stochGrad F 0) ℙ₀ := by
    rw [show stochGrad F 0 = id by ext x; rw [hG_eq, zero_add]; rfl]
    exact aestronglyMeasurable_id
  obtain ⟨_, _, _, htr1, _⟩ :=
    oracleISMeasure_unsquared_isMin_trace (A := A) (b := b) hG_meas hh_int1 hh_ne
  obtain ⟨_, hprob2, hab2, hrn2⟩ := withDensity_norm_props hh_int2
    (hh_ne.mono fun _ hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx))
  set ℙSq := paperSquaredISMeasure ℙ₀ h
  rw [← paperSquaredISMeasure_def] at hprob2 hab2 hrn2
  have : IsProbabilityMeasure ℙSq := hprob2
  set YSq : EucV 1 → EucV 1 :=
    fun x ↦ activeProjector A b 0 (rnISStochGrad (stochGrad F) ℙ₀ ℙSq 0 x)
  have hYSq_eq (x : EucV 1) : YSq x = (ℙ₀.rnDeriv ℙSq x).toReal • x := by
    dsimp only [YSq]; rw [rnISStochGrad_apply, map_smul, hP0, hG_eq, zero_add]
  have hYSq_meas : AEStronglyMeasurable YSq ℙSq := by
    rw [show YSq = fun x ↦ (ℙ₀.rnDeriv ℙSq x).toReal • x from funext hYSq_eq]
    exact (ℙ₀.measurable_rnDeriv ℙSq).ennreal_toReal.aemeasurable.aestronglyMeasurable.smul
      aestronglyMeasurable_id
  have hYSq_lp : MemLp YSq 2 ℙSq := MemLp.of_bound hYSq_meas 2 <| by
    filter_upwards [hrn2, (withDensity_absolutelyContinuous ℙ₀ _).ae_le hae_pair] with x hx hpair
    rw [hYSq_eq, norm_smul, hx, hc2]
    rcases hpair with rfl | rfl <;> simp [hh_eq, hx1_norm, hx2_norm]; norm_num
  have htr2 : projISVarTrace A b ℙ₀ ℙSq (stochGrad F) 0 = 2 := by
    rw [projISVarTrace_eq_second_moment_sub hab2 hYSq_lp]
    have hsm : ∫ x, ‖YSq x‖ ^ 2 ∂ℙSq = ∫ x, (ℙ₀.rnDeriv ℙSq x).toReal * ‖h x‖ ^ 2 ∂ℙ₀ := by
      have hp (x) : ‖YSq x‖ ^ 2 =
          (ℙ₀.rnDeriv ℙSq x).toReal • ((ℙ₀.rnDeriv ℙSq x).toReal * ‖h x‖ ^ 2) := by
        rw [hYSq_eq, hh_eq, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
        ring
      simp_rw [hp]; exact integral_rnDeriv_smul_eq hab2 _
    have hrn2_0 : ∀ᵐ x ∂ℙ₀, (ℙ₀.rnDeriv ℙSq x).toReal * ‖h x‖ ^ 2 = 2 := by
      filter_upwards [hab2.ae_le hrn2, hh_ne] with x hx hnx
      rw [hx, hc2, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnx))]
    rw [hsm, integral_congr_ae hrn2_0, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    change (2 : ℝ) - ‖∫ x, h x ∂ℙ₀‖ ^ 2 = 2; simp [hmean0]
  refine ⟨A, b, F, ℙ₀, 0, hprob₀, hSO, hprob2, hab2, ?_⟩
  change projISVarTrace A b ℙ₀ (oracleISMeasure ℙ₀ h) (stochGrad F) 0 <
    projISVarTrace A b ℙ₀ ℙSq (stochGrad F) 0
  rw [htr1, hc1, hmean0, htr2]; norm_num

/-! ### 2. Parametric Importance Sampling Families and `AssumptionISClass` -/
section ParamIS
variable (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (μ : EucV m) (θ : EucV s)
  (x : EucV r)
/-- Parametrized importance-sampled stochastic gradient `G_μ(θ, x) = ℓ(x, μ) • G(θ, x)`. -/
noncomputable def paramISStochGrad : EucV s := ℓ x μ • G θ x
theorem paramISStochGrad_def : paramISStochGrad G ℓ = fun μ θ x ↦ ℓ x μ • G θ x := by rfl
@[local simp] theorem paramISStochGrad_apply :
    paramISStochGrad G ℓ μ θ x = ℓ x μ • G θ x := by rfl
end ParamIS
attribute [local simp] paramISStochGrad_apply

/-- Parametric family of dominating IS probability distributions with likelihood ratio `ℓ`. -/
structure IsParametricISFamily (ℳ : Set (EucV m)) (ℙ₀ : Measure (EucV r))
    (ℙ_IS : EucV m → Measure (EucV r)) (ℓ : EucV r → EucV m → ℝ) : Prop where
  /-- Each `ℙ_IS μ` for `μ ∈ ℳ` is a probability measure. -/
  isProb : ∀ μ ∈ ℳ, IsProbabilityMeasure (ℙ_IS μ)
  /-- The nominal distribution `ℙ₀` is absolutely continuous with respect to `ℙ_IS μ`. -/
  absCont : ∀ μ ∈ ℳ, ℙ₀ ≪ ℙ_IS μ
  /-- Pointwise nonnegativity of the likelihood ratio `ℓ`. -/
  nonneg_ℓ : ∀ x μ, 0 ≤ ℓ x μ
  /-- Borel measurability of `x ↦ ℓ(x, μ)` for each `μ ∈ ℳ`. -/
  measurable_ℓ : ∀ μ ∈ ℳ, Measurable (fun x ↦ ℓ x μ)
  /-- Almost-everywhere agreement of `(ℙ₀.rnDeriv (ℙ_IS μ) x).toReal` with `ℓ(x, μ)`. -/
  rnDeriv_ae_eq : ∀ μ ∈ ℳ, ∀ᵐ x ∂ℙ_IS μ, (ℙ₀.rnDeriv (ℙ_IS μ) x).toReal = ℓ x μ

theorem isParametricISFamily_iff {ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    {ℙ_IS : EucV m → Measure (EucV r)} {ℓ : EucV r → EucV m → ℝ} :
    IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ ↔ (∀ μ ∈ ℳ, IsProbabilityMeasure (ℙ_IS μ)) ∧
      (∀ μ ∈ ℳ, ℙ₀ ≪ ℙ_IS μ) ∧ (∀ x μ, 0 ≤ ℓ x μ) ∧ (∀ μ ∈ ℳ, Measurable (fun x ↦ ℓ x μ)) ∧
      ∀ μ ∈ ℳ, ∀ᵐ x ∂ℙ_IS μ, (ℙ₀.rnDeriv (ℙ_IS μ) x).toReal = ℓ x μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem IsParametricISFamily.integral_smul_ℓ_eq {ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    [SigmaFinite ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)} {ℓ : EucV r → EucV m → ℝ}
    (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m} (hμ : μ ∈ ℳ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : EucV r → E) :
    ∫ x, ℓ x μ • g x ∂ℙ_IS μ = ∫ x, g x ∂ℙ₀ := by
  have := hF.isProb μ hμ
  rw [integral_congr_ae ((hF.rnDeriv_ae_eq μ hμ).mono fun x hx ↦ by rw [← hx])]
  exact integral_rnDeriv_smul_eq (hF.absCont μ hμ) g

theorem IsParametricISFamily.integral_mul_ℓ_eq {ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)}
    [SigmaFinite ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)} {ℓ : EucV r → EucV m → ℝ}
    (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m} (hμ : μ ∈ ℳ) (g : EucV r → ℝ) :
    ∫ x, g x * ℓ x μ ∂ℙ_IS μ = ∫ x, g x ∂ℙ₀ := by
  simp_rw [mul_comm (g _), ← smul_eq_mul]; exact hF.integral_smul_ℓ_eq hμ g

theorem IsParametricISFamily.integral_paramISStochGrad_eq {ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [SigmaFinite ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {ℓ : EucV r → EucV m → ℝ} (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m}
    (hμ : μ ∈ ℳ) (G : EucV s → EucV r → EucV s) (θ : EucV s) :
    ∫ x, paramISStochGrad G ℓ μ θ x ∂ℙ_IS μ = ∫ x, G θ x ∂ℙ₀ :=
  hF.integral_smul_ℓ_eq hμ (G θ)

theorem IsParametricISFamily.integral_norm_paramISStochGrad_sq_eq {ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [SigmaFinite ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {ℓ : EucV r → EucV m → ℝ} (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m}
    (hμ : μ ∈ ℳ) (G : EucV s → EucV r → EucV s) (θ : EucV s) :
    ∫ x, ‖paramISStochGrad G ℓ μ θ x‖ ^ 2 ∂ℙ_IS μ = ∫ x, ‖G θ x‖ ^ 2 * ℓ x μ ∂ℙ₀ := by
  have hpt (x : EucV r) : ‖paramISStochGrad G ℓ μ θ x‖ ^ 2 = (‖G θ x‖ ^ 2 * ℓ x μ) * ℓ x μ := by
    rw [paramISStochGrad_apply, norm_smul, Real.norm_of_nonneg (hF.nonneg_ℓ x μ)]; ring
  simp_rw [hpt]; exact hF.integral_mul_ℓ_eq hμ _

theorem IsParametricISFamily.covMatrix_trace_paramISStochGrad_eq {ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {ℓ : EucV r → EucV m → ℝ} (hF : IsParametricISFamily ℳ ℙ₀ ℙ_IS ℓ) {μ : EucV m}
    (hμ : μ ∈ ℳ) (A : Mat p s) (b : Fin p → ℝ) {G : EucV s → EucV r → EucV s} {θStar : EucV s}
    (hY : MemLp (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)) 2 (ℙ_IS μ)) :
    (covM ((ℙ_IS μ).map (fun x ↦
        activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)))).trace =
      (∫ x, ‖activeProjector A b θStar (G θStar x)‖ ^ 2 * ℓ x μ ∂ℙ₀) -
        ‖∫ x, activeProjector A b θStar (G θStar x) ∂ℙ₀‖ ^ 2 := by
  have := hF.isProb μ hμ
  have hae : (fun x ↦ activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)) =ᵐ[ℙ_IS μ]
      fun x ↦ activeProjector A b θStar (rnISStochGrad G ℙ₀ (ℙ_IS μ) θStar x) :=
    (hF.rnDeriv_ae_eq μ hμ).mono fun x hx ↦ by
      simp [paramISStochGrad_apply, rnISStochGrad_apply, hx]
  have hnorm_ae : (fun x ↦ ‖activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)‖ ^ 2)
      =ᵐ[ℙ_IS μ] fun x ↦ ‖activeProjector A b θStar (rnISStochGrad G ℙ₀ (ℙ_IS μ) θStar x)‖ ^ 2 :=
    hae.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx
  rw [Measure.map_congr hae, ← projISVarTrace_def,
    projISVarTrace_eq_second_moment_sub (hF.absCont μ hμ) (hY.ae_eq hae),
    ← integral_congr_ae hnorm_ae]
  have hpt (x : EucV r) : ‖activeProjector A b θStar (paramISStochGrad G ℓ μ θStar x)‖ ^ 2 =
      (‖activeProjector A b θStar (G θStar x)‖ ^ 2 * ℓ x μ) * ℓ x μ := by
    rw [paramISStochGrad_apply, map_smul, norm_smul, Real.norm_of_nonneg (hF.nonneg_ℓ x μ)]; ring
  simp_rw [hpt]; rw [hF.integral_mul_ℓ_eq hμ]

/-- Structural regularity assumptions on a parametric likelihood-ratio class `ℓ(x, μ)`. -/
structure AssumptionISClass (U : Set (EucV m)) (ℓ : EucV r → EucV m → ℝ) : Prop where
  /-- Convexity of the parameter domain `U`. -/
  convex_domain : Convex ℝ U
  /-- Strict positivity `0 < ℓ(x, μ)` on `U` ensuring well-defined logarithmic convexity. -/
  pos_ℓ : ∀ x, ∀ μ ∈ U, 0 < ℓ x μ
  /-- Logarithmic convexity of `μ ↦ ℓ(x, μ)` on `U` for every `x`. -/
  log_convexOn : ∀ x, ConvexOn ℝ U (fun μ ↦ Real.log (ℓ x μ))
  /-- Differentiability of `μ ↦ ℓ(x, μ)` at every `μ ∈ U` for every `x`. -/
  differentiableAt : ∀ x, ∀ μ ∈ U, DifferentiableAt ℝ (fun μ' ↦ ℓ x μ') μ

theorem assumptionISClass_iff {U : Set (EucV m)} {ℓ : EucV r → EucV m → ℝ} :
    AssumptionISClass U ℓ ↔ Convex ℝ U ∧ (∀ x, ∀ μ ∈ U, 0 < ℓ x μ) ∧
      (∀ x, ConvexOn ℝ U (fun μ ↦ Real.log (ℓ x μ))) ∧
      ∀ x, ∀ μ ∈ U, DifferentiableAt ℝ (fun μ' ↦ ℓ x μ') μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every log-convex likelihood ratio satisfying `AssumptionISClass` is convex on `U`. -/
theorem AssumptionISClass.convexOn_ℓ {U : Set (EucV m)} {ℓ : EucV r → EucV m → ℝ}
    (h : AssumptionISClass U ℓ) (x : EucV r) : ConvexOn ℝ U (fun μ ↦ ℓ x μ) := by
  refine ⟨h.convex_domain, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  have hlog := (h.log_convexOn x).2 hμ₁ hμ₂ ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (Real.log (ℓ x μ₁))) (mem_univ (Real.log (ℓ x μ₂)))
    ha hb hab
  simp only [smul_eq_mul] at hlog hexp ⊢
  calc ℓ x (a • μ₁ + b • μ₂)
    _ = Real.exp (Real.log (ℓ x (a • μ₁ + b • μ₂))) :=
      (Real.exp_log (h.pos_ℓ x _ (h.convex_domain hμ₁ hμ₂ ha hb hab))).symm
    _ ≤ Real.exp (a * Real.log (ℓ x μ₁) + b * Real.log (ℓ x μ₂)) := Real.exp_le_exp.mpr hlog
    _ ≤ a * Real.exp (Real.log (ℓ x μ₁)) + b * Real.exp (Real.log (ℓ x μ₂)) := hexp
    _ = a * ℓ x μ₁ + b * ℓ x μ₂ := by
      rw [Real.exp_log (h.pos_ℓ x μ₁ hμ₁), Real.exp_log (h.pos_ℓ x μ₂ hμ₂)]

/-! ### 3. Exponential Tilting and Normal Quantile Estimation -/
section ExpTilt
variable (ℙ₀ : Measure (EucV r)) (x μ : EucV r)
/-- Cumulant-generating function `ϕ(μ) = log ∫ exp ⟪μ, x⟫ dℙ₀(x)`. -/
noncomputable def expTiltCgf : ℝ := Real.log (∫ y, Real.exp ⟪μ, y⟫ ∂ℙ₀)
theorem expTiltCgf_def : expTiltCgf ℙ₀ = fun μ ↦ Real.log (∫ y, Real.exp ⟪μ, y⟫ ∂ℙ₀) := by rfl
@[local simp] theorem expTiltCgf_apply :
    expTiltCgf ℙ₀ μ = Real.log (∫ y, Real.exp ⟪μ, y⟫ ∂ℙ₀) := by rfl

/-- Exponential-tilting likelihood ratio `ℓ_ET(x, μ) = exp(-⟪μ, x⟫ + ϕ(μ))`. -/
noncomputable def expTiltRatio : ℝ := Real.exp (-⟪μ, x⟫ + expTiltCgf ℙ₀ μ)
theorem expTiltRatio_def :
    expTiltRatio ℙ₀ = fun x μ ↦ Real.exp (-⟪μ, x⟫ + expTiltCgf ℙ₀ μ) := by rfl
@[local simp] theorem expTiltRatio_apply :
    expTiltRatio ℙ₀ x μ = Real.exp (-⟪μ, x⟫ + expTiltCgf ℙ₀ μ) := by rfl

/-- Exponentially tilted measure `ℙ_μ = ℙ₀.tilted (fun x ↦ ⟪μ, x⟫)`. -/
noncomputable def expTiltMeasure : Measure (EucV r) := ℙ₀.tilted (fun y ↦ ⟪μ, y⟫)
theorem expTiltMeasure_def :
    expTiltMeasure ℙ₀ = fun μ ↦ ℙ₀.tilted (fun y ↦ ⟪μ, y⟫) := by rfl
@[local simp] theorem expTiltMeasure_apply_eq :
    expTiltMeasure ℙ₀ μ = ℙ₀.tilted (fun y ↦ ⟪μ, y⟫) := by rfl
end ExpTilt
attribute [local simp] expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq

private lemma integral_exp_inner_pos {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {μ : EucV r} (hint : Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) :
    0 < ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀ := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint,
    show Function.support (fun x : EucV r ↦ Real.exp ⟪μ, x⟫) = Set.univ from
      eq_univ_of_forall fun _ ↦ Real.exp_ne_zero _, measure_univ]
  exact zero_lt_one

/-- Exponential tilting forms a valid `IsParametricISFamily` whenever the MGF is finite. -/
theorem isParametricISFamily_expTilt {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (ℳ : Set (EucV r)) (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) :
    IsParametricISFamily ℳ ℙ₀ (expTiltMeasure ℙ₀) (expTiltRatio ℙ₀) := by
  refine ⟨fun μ _ ↦ MeasureTheory.isProbabilityMeasure_tilted (hint μ),
    fun μ _ ↦ MeasureTheory.absolutelyContinuous_tilted (hint μ),
    fun _ _ ↦ Real.exp_nonneg _, fun _ _ ↦ by simp_rw [expTiltRatio_apply]; fun_prop,
    fun μ _ ↦ ?_⟩
  have hae0 : ∀ᵐ x ∂ℙ₀, (ℙ₀.rnDeriv (expTiltMeasure ℙ₀ μ) x).toReal = expTiltRatio ℙ₀ x μ := by
    filter_upwards [MeasureTheory.toReal_rnDeriv_tilted_right ℙ₀ ℙ₀ (hint μ), ℙ₀.rnDeriv_self]
      with x hx hself
    rw [expTiltMeasure_apply_eq, hx, hself, ENNReal.toReal_one, mul_one, expTiltRatio_apply,
      expTiltCgf_apply, Real.exp_add, Real.exp_log (integral_exp_inner_pos (hint μ))]
  exact (MeasureTheory.tilted_absolutelyContinuous ℙ₀ _).ae_le hae0

theorem convexOn_expTiltCgf {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) :
    ConvexOn ℝ Set.univ (expTiltCgf ℙ₀) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab ↦ ?_⟩
  set L₁ := expTiltCgf ℙ₀ μ₁; set L₂ := expTiltCgf ℙ₀ μ₂
  have hM₁ := integral_exp_inner_pos (hint μ₁); have hM₂ := integral_exp_inner_pos (hint μ₂)
  have hpt (x : EucV r) : Real.exp (⟪a • μ₁ + b • μ₂, x⟫ - (a * L₁ + b * L₂)) ≤
      a * Real.exp (⟪μ₁, x⟫ - L₁) + b * Real.exp (⟪μ₂, x⟫ - L₂) := by
    rw [show ⟪a • μ₁ + b • μ₂, x⟫ - (a * L₁ + b * L₂) =
        a * (⟪μ₁, x⟫ - L₁) + b * (⟪μ₂, x⟫ - L₂) by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]; ring]
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hintL (μ : EucV r) (L : ℝ) : Integrable (fun x ↦ Real.exp (⟪μ, x⟫ - L)) ℙ₀ := by
    simp_rw [sub_eq_add_neg, Real.exp_add]; exact (hint μ).mul_const _
  have hle := integral_mono (hintL (a • μ₁ + b • μ₂) (a * L₁ + b * L₂))
    (((hintL μ₁ L₁).const_mul a).add ((hintL μ₂ L₂).const_mul b)) hpt
  have hnorm (μ : EucV r) (hM : 0 < ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀) :
      ∫ x, Real.exp (⟪μ, x⟫ - expTiltCgf ℙ₀ μ) ∂ℙ₀ = 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, expTiltCgf_apply, Real.exp_log hM]
    rw [integral_mul_const, mul_inv_cancel₀ hM.ne']
  change ∫ x, _ ∂ℙ₀ ≤ ∫ x, a * Real.exp (⟪μ₁, x⟫ - L₁) + b * Real.exp (⟪μ₂, x⟫ - L₂) ∂ℙ₀ at hle
  rw [integral_add ((hintL μ₁ L₁).const_mul a) ((hintL μ₂ L₂).const_mul b), integral_const_mul,
    integral_const_mul, hnorm μ₁ hM₁, hnorm μ₂ hM₂, mul_one, mul_one, hab] at hle
  have hprod : (∫ x, Real.exp ⟪a • μ₁ + b • μ₂, x⟫ ∂ℙ₀) * Real.exp (-(a * L₁ + b * L₂)) ≤ 1 := by
    simpa [sub_eq_add_neg, Real.exp_add, integral_mul_const] using hle
  have hm := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (a * L₁ + b * L₂))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hm
  simpa only [expTiltCgf_apply, smul_eq_mul] using
    (Real.log_le_iff_le_exp (integral_exp_inner_pos (hint _))).mpr hm

private lemma integrable_norm_mul_exp_ball {ℙ₀ : Measure (EucV r)}
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) (μ : EucV r) :
    ∃ B : EucV r → ℝ, Integrable B ℙ₀ ∧
      ∀ μ' ∈ Metric.ball μ 1, ∀ x, ‖x‖ * Real.exp ⟪μ', x⟫ ≤ B x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, integrable_zero _ _ _, fun _ _ x ↦ by simp [Subsingleton.elim x 0]⟩
  · let e (i : Fin r) : EucV r := EuclideanSpace.single i 1
    let g (i : Fin r) (x : EucV r) : ℝ :=
      Real.exp ⟪μ + (2 * r : ℝ) • e i, x⟫ + Real.exp ⟪μ - (2 * r : ℝ) • e i, x⟫
    have hsum_int : ∀ t : Finset (Fin r), Integrable (fun x ↦ ∑ i ∈ t, g i x) ℙ₀ := fun t ↦
      Finset.induction_on t (by simp) fun i t hi ht ↦ by
        simp_rw [Finset.sum_insert hi]; exact ((hint _).add (hint _)).add ht
    refine ⟨fun x ↦ (r : ℝ)⁻¹ * ∑ i : Fin r, g i x, (hsum_int Finset.univ).const_mul _,
      fun μ' hμ' x ↦ ?_⟩
    have hd : ‖μ' - μ‖ ≤ 1 := (mem_ball_iff_norm.mp hμ').le
    have hcs := real_inner_le_norm (μ' - μ) x
    rw [inner_sub_left] at hcs
    have hinner : ⟪μ', x⟫ ≤ ⟪μ, x⟫ + ‖x‖ :=
      by linarith [mul_le_mul_of_nonneg_right hd (norm_nonneg x)]
    have hx_sum : ‖x‖ ≤ ∑ i : Fin r, |x i| := nonneg_le_nonneg_of_sq_le_sq
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) <| by
        rw [← sq, ← sq, PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : ‖x‖ * Real.exp ⟪μ', x⟫ ≤ Real.exp (⟪μ, x⟫ + ∑ i : Fin r, 2 * |x i|) := by
      calc ‖x‖ * Real.exp ⟪μ', x⟫
        _ ≤ Real.exp ‖x‖ * Real.exp (⟪μ, x⟫ + ‖x‖) :=
          mul_le_mul (by linarith [Real.add_one_le_exp ‖x‖]) (Real.exp_le_exp.mpr hinner)
            (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (⟪μ, x⟫ + 2 * ‖x‖) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (⟪μ, x⟫ + ∑ i : Fin r, 2 * |x i|) := by
          rw [← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by linarith)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have havg : ⟪μ, x⟫ + ∑ i : Fin r, 2 * |x i| =
        ∑ i : Fin r, (r : ℝ)⁻¹ * (⟪μ, x⟫ + (2 * r : ℝ) * |x i|) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hr_pos.ne']
    have hjensen : Real.exp (∑ i : Fin r, (r : ℝ)⁻¹ * (⟪μ, x⟫ + (2 * r : ℝ) * |x i|)) ≤
        ∑ i : Fin r, (r : ℝ)⁻¹ * Real.exp (⟪μ, x⟫ + (2 * r : ℝ) * |x i|) := by
      simpa only [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.univ)
        (w := fun _ ↦ (r : ℝ)⁻¹) (p := fun i : Fin r ↦ ⟪μ, x⟫ + (2 * r : ℝ) * |x i|)
        (fun _ _ ↦ by positivity) (by simp [hr_pos.ne']) (fun _ _ ↦ mem_univ _)
    refine h1.trans (havg ▸ hjensen.trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hr_pos.le)
    have hei : ⟪e i, x⟫ = x i := by simp [e, PiLp.inner_apply]
    rcases le_or_gt 0 (x i) with hxi | hxi
    · rw [show ⟪μ, x⟫ + (2 * r : ℝ) * |x i| = ⟪μ + (2 * r : ℝ) • e i, x⟫ by
        rw [abs_of_nonneg hxi, inner_add_left, inner_smul_left, RCLike.conj_to_real, hei]]
      linarith [Real.exp_pos ⟪μ - (2 * r : ℝ) • e i, x⟫]
    · rw [show ⟪μ, x⟫ + (2 * r : ℝ) * |x i| = ⟪μ - (2 * r : ℝ) • e i, x⟫ by
        rw [abs_of_neg hxi, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hei]; ring]
      linarith [Real.exp_pos ⟪μ + (2 * r : ℝ) • e i, x⟫]

theorem hasGradientAt_expTiltCgf {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) (μ : EucV r) :
    HasGradientAt (expTiltCgf ℙ₀)
      ((∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀)⁻¹ • ∫ x, Real.exp ⟪μ, x⟫ • x ∂ℙ₀) μ ∧
      Integrable (fun x ↦ Real.exp ⟪μ, x⟫ • x) ℙ₀ := by
  obtain ⟨B, hB_int, hB⟩ := integrable_norm_mul_exp_ball hint μ
  let F (μ' x : EucV r) : ℝ := Real.exp ⟪μ', x⟫
  let F' (μ' x : EucV r) : StrongDual ℝ (EucV r) := Real.exp ⟪μ', x⟫ • toDual ℝ (EucV r) x
  have hF_deriv (μ' x : EucV r) : HasFDerivAt (F · x) (F' μ' x) μ' := by
    simpa [F, F', map_smul] using
      (hasGradientAt_comp (hasGradientAt_inner_right x μ')
        (Real.hasDerivAt_exp ⟪μ', x⟫)).hasFDerivAt
  have hF'_norm (μ' x : EucV r) : ‖F' μ' x‖ ≤ ‖x‖ * Real.exp ⟪μ', x⟫ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm,
      LinearIsometryEquiv.norm_map]
  have hM_fderiv : HasFDerivAt (fun μ' ↦ ∫ x, F μ' x ∂ℙ₀) (∫ x, F' μ x ∂ℙ₀) μ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds μ zero_lt_one)
      (Eventually.of_forall fun μ' ↦ (hint μ').aestronglyMeasurable) (hint μ)
      (by fun_prop) (Eventually.of_forall fun x μ' hμ' ↦ (hF'_norm μ' x).trans (hB μ' hμ' x))
      hB_int (Eventually.of_forall fun x μ' _ ↦ hF_deriv μ' x)
  have hvec_int : Integrable (fun x ↦ Real.exp ⟪μ, x⟫ • x) ℙ₀ :=
    hB_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact hB μ (Metric.mem_ball_self zero_lt_one) x)
  have hF'_int : Integrable (F' μ) ℙ₀ := hB_int.mono' (by fun_prop) (Eventually.of_forall fun x ↦
    (hF'_norm μ x).trans (hB μ (Metric.mem_ball_self zero_lt_one) x))
  have hM_grad : HasGradientAt (fun μ' ↦ ∫ x, Real.exp ⟪μ', x⟫ ∂ℙ₀)
      (∫ x, Real.exp ⟪μ, x⟫ • x ∂ℙ₀) μ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hc := (toDual ℝ (EucV r)).symm.toContinuousLinearMap.integral_comp_comm hF'_int
    have hdual : (toDual ℝ (EucV r)).symm (∫ x, F' μ x ∂ℙ₀) = ∫ x, Real.exp ⟪μ, x⟫ • x ∂ℙ₀ := by
      simpa [F', Function.comp_def, map_smul] using hc.symm
    rwa [← hdual, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨hasGradientAt_comp hM_grad (Real.hasDerivAt_log (integral_exp_inner_pos (hint μ)).ne'),
    hvec_int⟩

theorem gradient_expTiltCgf {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) (μ : EucV r) :
    gradient (expTiltCgf ℙ₀) μ =
      (∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀)⁻¹ • ∫ x, Real.exp ⟪μ, x⟫ • x ∂ℙ₀ :=
  (hasGradientAt_expTiltCgf hint μ).1.gradient

/-- Exponential tilting has closed-form likelihood-ratio gradient. -/
theorem hasGradientAt_expTiltRatio {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) (x μ : EucV r) :
    HasGradientAt (fun μ' ↦ expTiltRatio ℙ₀ x μ')
      (expTiltRatio ℙ₀ x μ • (gradient (expTiltCgf ℙ₀) μ - x)) μ := by
  have hcgf := (hasGradientAt_expTiltCgf hint μ).1
  have hsum : HasGradientAt (fun μ' ↦ -⟪μ', x⟫ + expTiltCgf ℙ₀ μ')
      (gradient (expTiltCgf ℙ₀) μ - x) μ := by
    rw [sub_eq_neg_add, hcgf.gradient]
    exact hasGradientAt_add (hasGradientAt_neg (hasGradientAt_inner_right x μ)) hcgf
  simpa [expTiltRatio_apply] using
    hasGradientAt_comp hsum (Real.hasDerivAt_exp (-⟪μ, x⟫ + expTiltCgf ℙ₀ μ))

theorem gradient_expTiltRatio {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) (x μ : EucV r) :
    gradient (fun μ' ↦ expTiltRatio ℙ₀ x μ') μ =
      expTiltRatio ℙ₀ x μ • (gradient (expTiltCgf ℙ₀) μ - x) :=
  (hasGradientAt_expTiltRatio hint x μ).gradient

theorem expTilt_assumptionISClass {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    (hint : ∀ μ : EucV r, Integrable (fun x ↦ Real.exp ⟪μ, x⟫) ℙ₀) :
    AssumptionISClass Set.univ (expTiltRatio ℙ₀) := by
  refine ⟨convex_univ, fun x μ _ ↦ Real.exp_pos _, fun x ↦ ?_,
    fun x μ _ ↦ (hasGradientAt_expTiltRatio hint x μ).differentiableAt⟩
  have hlin : ConvexOn ℝ Set.univ (fun μ : EucV r ↦ -⟪μ, x⟫) :=
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by simp [inner_add_left, inner_smul_left]⟩
  rw [show (fun μ ↦ Real.log (expTiltRatio ℙ₀ x μ)) = fun μ ↦ -⟪μ, x⟫ + expTiltCgf ℙ₀ μ by
    ext μ; rw [expTiltRatio_apply, Real.log_exp]]
  exact hlin.add (convexOn_expTiltCgf hint)

/-- Normal quantile estimation objective `f(θ) = ∫ (α θ + max(x - θ, 0)) d𝒩(0, 1)(x)`. -/
noncomputable def nqeObj (α θ : ℝ) : ℝ := ∫ x : ℝ, (α * θ + max (x - θ) 0) ∂gaussianReal 0 1
theorem nqeObj_def (α : ℝ) :
    nqeObj α = fun θ ↦ ∫ x : ℝ, (α * θ + max (x - θ) 0) ∂gaussianReal 0 1 := by rfl
@[local simp] theorem nqeObj_apply (α θ : ℝ) :
    nqeObj α θ = ∫ x : ℝ, (α * θ + max (x - θ) 0) ∂gaussianReal 0 1 := by rfl

private lemma gaussianReal_Ioi_ae_eq_Ici (θ : ℝ) :
    (Set.Ioi θ : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ici θ := by
  have h0 : (gaussianReal 0 1) {θ} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton θ)
  exact Filter.eventuallyEqSet_iff.mpr <| by
    rw [ae_iff, show {x : ℝ | ¬(x ∈ Set.Ioi θ ↔ x ∈ Set.Ici θ)} = {θ} by
      ext x; simp only [Set.mem_Ioi, Set.mem_Ici, Set.mem_singleton_iff]; grind]
    exact h0

private lemma gaussianReal_real_Ici_eq_gaussianQ (θ : ℝ) :
    (gaussianReal 0 1).real (Set.Ici θ) = gaussianQ θ := by
  rw [gaussianQ_eq_measureReal_Ioi, measureReal_def, measureReal_def]
  exact congr_arg ENNReal.toReal (measure_congr (gaussianReal_Ioi_ae_eq_Ici θ).symm)

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [show gaussianPDFReal 0 1 = fun t : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) by
    ext t; simp [gaussianPDFReal_def]]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
  convert h1.exp.const_mul (√(2 * Real.pi))⁻¹ using 1; ring

/-- Closed-form evaluation `nqeObj α θ = α * θ + φ(θ) - θ * P(X ≥ θ)`. -/
theorem nqeObj_eq_closed_form (α θ : ℝ) :
    nqeObj α θ = α * θ + gaussianPDFReal 0 1 θ - θ * (gaussianReal 0 1).real (Set.Ici θ) := by
  rw [gaussianReal_real_Ici_eq_gaussianQ]
  have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hmax : Integrable (fun x : ℝ ↦ max (x - θ) 0) (gaussianReal 0 1) :=
    ((hid.sub (integrable_const θ)).norm).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  rw [nqeObj_apply, integral_add (integrable_const _) hmax, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have hd : ∫ x, max (x - θ) 0 ∂gaussianReal 0 1 =
      ∫ x in Set.Ioi θ, (x - θ) * gaussianPDFReal 0 1 x := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    have hpt : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • max (x - θ) 0) =
        (Set.Ioi θ).indicator (fun x ↦ (x - θ) * gaussianPDFReal 0 1 x) := by
      ext x; simp only [smul_eq_mul, Set.indicator_apply, Set.mem_Ioi]
      split_ifs with hx
      · rw [max_eq_left (sub_pos.mpr hx).le, mul_comm]
      · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hx)), mul_zero]
    rw [hpt, integral_indicator measurableSet_Ioi]
  have hφ_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi θ) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hxφ_int : IntegrableOn (fun x ↦ x * gaussianPDFReal 0 1 x) (Set.Ioi θ) := by
    have h0 : Integrable id ((gaussianReal 0 1).restrict (Set.Ioi θ)) := hid.integrableOn
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h0
    exact h0.congr (Eventually.of_forall fun x ↦ by
      simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), id_eq,
        smul_eq_mul, mul_comm])
  have hlim : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -0 by norm_num]; refine Tendsto.neg ?_
    have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
      rw [show (fun x : ℝ ↦ -x ^ 2 / 2) = fun x ↦ x ^ 2 * (-1 / 2) by ext x; ring]
      exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_neg
        (by norm_num : (-1 / 2 : ℝ) < 0) tendsto_const_nhds
    simpa [gaussianPDFReal_def] using
      (Real.tendsto_exp_atBot.comp hsq).const_mul (√(2 * Real.pi))⁻¹
  have hIx : ∫ x in Set.Ioi θ, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 θ := by
    have hi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ ((hasDerivAt_gaussianPDFReal_std x).fun_neg).congr_deriv (by ring)) hxφ_int hlim
    linarith
  have hsplit : (fun x : ℝ ↦ (x - θ) * gaussianPDFReal 0 1 x) =
      fun x ↦ x * gaussianPDFReal 0 1 x - θ * gaussianPDFReal 0 1 x := by ext x; ring
  rw [hd, hsplit, integral_sub hxφ_int (hφ_int.const_mul θ), hIx, integral_const_mul,
    ← gaussianQ_eq_integral_gaussianPDFReal]; ring

theorem hasDerivAt_nqeObj (α θ : ℝ) :
    HasDerivAt (nqeObj α) (α - (gaussianReal 0 1).real (Set.Ici θ)) θ := by
  have hcf : nqeObj α = fun t ↦ α * t + gaussianPDFReal 0 1 t - t * gaussianQ t := by
    ext t; rw [nqeObj_eq_closed_form, gaussianReal_real_Ici_eq_gaussianQ]
  rw [hcf, gaussianReal_real_Ici_eq_gaussianQ]
  have hQ : HasDerivAt gaussianQ (-gaussianPDFReal 0 1 θ) θ := by
    rw [← deriv_gaussianQ]
    exact ((contDiff_gaussianQ (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  exact ((((hasDerivAt_id' θ).const_mul α).fun_add (hasDerivAt_gaussianPDFReal_std θ)).fun_sub
    ((hasDerivAt_id' θ).fun_mul hQ)).congr_deriv (by ring)

theorem deriv_deriv_nqeObj (α θ : ℝ) :
    deriv (deriv (nqeObj α)) θ = gaussianPDFReal 0 1 θ := by
  have hd : deriv (nqeObj α) = fun t ↦ α - gaussianQ t := by
    ext t; rw [(hasDerivAt_nqeObj α t).deriv, gaussianReal_real_Ici_eq_gaussianQ]
  have hQ : HasDerivAt gaussianQ (-gaussianPDFReal 0 1 θ) θ := by
    rw [← deriv_gaussianQ]
    exact ((contDiff_gaussianQ (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  rw [hd, ((hasDerivAt_const θ α).fun_sub hQ).deriv]; ring

private lemma strictAnti_gaussianQ : StrictAnti gaussianQ :=
  strictAnti_of_deriv_neg fun t ↦ by
    rw [deriv_gaussianQ]; linarith [gaussianPDFReal_pos 0 1 t one_ne_zero]

theorem nqeObj_isMinOn_iff_tail_eq {α θStar : ℝ} :
    IsMinOn (nqeObj α) Set.univ θStar ↔ (gaussianReal 0 1).real (Set.Ici θStar) = α := by
  rw [gaussianReal_real_Ici_eq_gaussianQ]
  refine ⟨fun hmin ↦ ?_, fun hα θ _ ↦ ?_⟩
  · have hd0 : deriv (nqeObj α) θStar = 0 := (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    rw [(hasDerivAt_nqeObj α θStar).deriv, gaussianReal_real_Ici_eq_gaussianQ] at hd0; linarith
  · rcases lt_trichotomy θ θStar with hlt | rfl | hgt
    · have hanti : StrictAntiOn (nqeObj α) (Set.Iic θStar) :=
        strictAntiOn_of_deriv_neg (convex_Iic θStar)
          (fun t _ ↦ (hasDerivAt_nqeObj α t).continuousAt.continuousWithinAt) fun t ht ↦ by
            rw [interior_Iic] at ht
            rw [(hasDerivAt_nqeObj α t).deriv, gaussianReal_real_Ici_eq_gaussianQ, ← hα]
            linarith [strictAnti_gaussianQ ht]
      exact (hanti hlt.le le_rfl hlt).le
    · exact le_rfl
    · have hmono : StrictMonoOn (nqeObj α) (Set.Ici θStar) :=
        strictMonoOn_of_deriv_pos (convex_Ici θStar)
          (fun t _ ↦ (hasDerivAt_nqeObj α t).continuousAt.continuousWithinAt) fun t ht ↦ by
            rw [interior_Ici] at ht
            rw [(hasDerivAt_nqeObj α t).deriv, gaussianReal_real_Ici_eq_gaussianQ, ← hα]
            linarith [strictAnti_gaussianQ ht]
      exact (hmono le_rfl hgt.le hgt).le

theorem nqe_quantile_pos_and_var_ge {α θStar : ℝ} (hα_lt : α < 1 / 2)
    (hopt : (gaussianReal 0 1).real (Set.Ici θStar) = α) :
    0 < θStar ∧ α / 2 ≤ α * (1 - α) := by
  rw [gaussianReal_real_Ici_eq_gaussianQ] at hopt
  have hpos : 0 < θStar := by
    by_contra! hle; have := antitone_gaussianQ hle; rw [gaussianQ_zero, hopt] at this; linarith
  exact ⟨hpos, by nlinarith [gaussianQ_pos θStar, hopt]⟩

theorem gaussianReal_tail_bounds {θStar : ℝ} (hθ : 0 < θStar) :
    Real.exp (-θStar ^ 2 / 2) / ((θStar + 1 / θStar) * √(2 * Real.pi)) ≤
        (gaussianReal 0 1).real (Set.Ici θStar) ∧
      (gaussianReal 0 1).real (Set.Ici θStar) ≤ Real.exp (-θStar ^ 2 / 2) / 2 := by
  rw [gaussianReal_real_Ici_eq_gaussianQ]
  refine ⟨?_, by linarith [gaussianQ_le_half_mul_exp_neg_sq_div_two hθ.le]⟩
  have hm := mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio θStar)
    (gaussianPDFReal_pos 0 1 θStar one_ne_zero)
  rw [← gaussianQ_eq_millsRatio_mul_gaussianPDFReal] at hm
  refine le_trans (le_of_eq ?_) hm.le
  rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  field_simp [hθ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

theorem nqe_nominal_asymptotic_var_ge {α θStar : ℝ} (hα_lt : α < 1 / 2)
    (hopt : (gaussianReal 0 1).real (Set.Ici θStar) = α) :
    √(2 * Real.pi) * Real.exp (θStar ^ 2 / 2) / (2 * (θStar + 1 / θStar)) ≤
      (α * (1 - α)) / (gaussianPDFReal 0 1 θStar) ^ 2 := by
  obtain ⟨hθ_pos, hvar⟩ := nqe_quantile_pos_and_var_ge hα_lt hopt
  have hlb := hopt ▸ (gaussianReal_tail_bounds hθ_pos).1
  have hhalf : Real.exp (-θStar ^ 2 / 2) / (2 * ((θStar + 1 / θStar) * √(2 * Real.pi))) ≤
      α * (1 - α) := by
    rw [mul_comm (2 : ℝ), ← div_div]; linarith
  have h1 := div_le_div_of_nonneg_right hhalf (sq_nonneg (gaussianPDFReal 0 1 θStar))
  refine le_trans (le_of_eq ?_) h1
  rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  have hs_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hs_pos.ne', Real.exp_ne_zero (-θStar ^ 2 / 2),
    (by positivity : θStar + 1 / θStar ≠ 0)]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Exponentially tilted second-moment and repaired asymptotic variance bound (`≤ π` at
`μ = θ*`). -/
theorem nqe_tilted_second_moment_and_var_le {α θStar μ : ℝ} (hθ : 0 < θStar) (hμ : 0 ≤ μ) :
    ∫ x in Set.Ici θStar, Real.exp (-μ * x + μ ^ 2 / 2) ∂gaussianReal 0 1 ≤
        (1 / 2 : ℝ) * Real.exp (-θStar ^ 2) * Real.exp ((θStar - μ) ^ 2 / 2) ∧
      ((∫ x in Set.Ici θStar, Real.exp (-μ * x + μ ^ 2 / 2) ∂gaussianReal 0 1) - α ^ 2) /
          (gaussianPDFReal 0 1 θStar) ^ 2 ≤ Real.pi * Real.exp ((θStar - μ) ^ 2 / 2) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-μ * x + μ ^ 2 / 2))
      (Set.Ici θStar) (gaussianReal 0 1) := by
    refine Integrable.integrableOn ?_; simp_rw [Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (-μ)).mul_const _
  have hmono : ∫ x in Set.Ici θStar, Real.exp (-μ * x + μ ^ 2 / 2) ∂gaussianReal 0 1 ≤
      ∫ _ in Set.Ici θStar, Real.exp (-μ * θStar + μ ^ 2 / 2) ∂gaussianReal 0 1 :=
    setIntegral_mono_on hint (integrable_const _) measurableSet_Ici fun x hx ↦
      Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hx])
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  have hsm : ∫ x in Set.Ici θStar, Real.exp (-μ * x + μ ^ 2 / 2) ∂gaussianReal 0 1 ≤
      (1 / 2 : ℝ) * Real.exp (-θStar ^ 2) * Real.exp ((θStar - μ) ^ 2 / 2) := by
    refine hmono.trans ((mul_le_mul_of_nonneg_left (gaussianReal_tail_bounds hθ).2
      (Real.exp_nonneg _)).trans_eq ?_)
    have hexp : Real.exp (-μ * θStar + μ ^ 2 / 2) * Real.exp (-θStar ^ 2 / 2) =
        Real.exp (-θStar ^ 2) * Real.exp ((θStar - μ) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have hle1 : ((∫ x in Set.Ici θStar, Real.exp (-μ * x + μ ^ 2 / 2) ∂gaussianReal 0 1) - α ^ 2) /
      (gaussianPDFReal 0 1 θStar) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.exp (-θStar ^ 2) * Real.exp ((θStar - μ) ^ 2 / 2)) /
        (gaussianPDFReal 0 1 θStar) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg α]) (sq_nonneg _)
  refine ⟨hsm, hle1.trans_eq ?_⟩
  rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-θStar ^ 2 / 2) = -θStar ^ 2 by push_cast; ring]
  field_simp [Real.exp_ne_zero (-θStar ^ 2), Real.pi_ne_zero]

/-- Counterexample showing the tilted asymptotic variance at `μ = θ*` exceeds `1 / 2` near
`α = 1 / 2` (approaching `π / 2 > 1 / 2` as `θ* → 0⁺`). -/
theorem nqe_tilted_asymptotic_var_gt_half_counterexample :
    ∃ α θStar : ℝ, 0 < α ∧ α < 1 / 2 ∧ (gaussianReal 0 1).real (Set.Ici θStar) = α ∧ 0 < θStar ∧
      (1 / 2 : ℝ) < ((∫ x in Set.Ici θStar, Real.exp (-θStar * x + θStar ^ 2 / 2)
        ∂gaussianReal 0 1) - α ^ 2) / (gaussianPDFReal 0 1 θStar) ^ 2 := by
  have heval (t : ℝ) : ∫ x in Set.Ici t, Real.exp (-t * x + t ^ 2 / 2) ∂gaussianReal 0 1 =
      Real.exp (t ^ 2) * gaussianQ (2 * t) := by
    rw [← setIntegral_congr_set (gaussianReal_Ioi_ae_eq_Ici t),
      show (gaussianReal 0 1).restrict (Set.Ioi t) =
        (volume.restrict (Set.Ioi t)).withDensity (gaussianPDF 0 1) by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi],
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have hpt (x : ℝ) : (gaussianPDF 0 1 x).toReal • Real.exp (-t * x + t ^ 2 / 2) =
        Real.exp (t ^ 2) * gaussianPDFReal 0 1 (x + t) := by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
        gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_assoc, mul_left_comm (Real.exp (t ^ 2)), ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    simp_rw [hpt, integral_const_mul]; congr 1
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Set.indicator (Set.Ioi (2 * t)) (gaussianPDFReal 0 1) u) t
    rw [integral_indicator measurableSet_Ioi, ← gaussianQ_eq_integral_gaussianPDFReal] at hshift
    rw [← hshift, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs with h1 h2 <;> [rfl; linarith; linarith; rfl]
  let V (t : ℝ) : ℝ :=
    (Real.exp (t ^ 2) * gaussianQ (2 * t) - gaussianQ t ^ 2) / (gaussianPDFReal 0 1 t) ^ 2
  have hV_cont : ContinuousAt V 0 := by
    have hc : Continuous fun t : ℝ ↦ Real.exp (t ^ 2) * gaussianQ (2 * t) - gaussianQ t ^ 2 :=
      ((Real.continuous_exp.comp (continuous_pow 2)).mul
        (continuous_gaussianQ.comp (continuous_const.mul continuous_id))).sub
        (continuous_gaussianQ.pow 2)
    have hd : Continuous fun t : ℝ ↦ (gaussianPDFReal 0 1 t) ^ 2 := by
      rw [show gaussianPDFReal 0 1 = fun t ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) by
        ext t; simp [gaussianPDFReal_def]]; fun_prop
    exact hc.continuousAt.div hd.continuousAt
      (pow_ne_zero 2 (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne')
  have hV0 : (1 / 2 : ℝ) < V 0 := by
    simp only [V, mul_zero, sq (0 : ℝ), neg_zero, zero_div, Real.exp_zero, gaussianQ_zero,
      one_mul, gaussianPDFReal_def, sub_zero, mul_one, NNReal.coe_one, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), div_inv_eq_mul]
    linarith [Real.two_le_pi]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hV_cont ((V 0 - 1 / 2) / 2) (by linarith)
  set θStar := δ / 2; have hθ_pos : 0 < θStar := half_pos hδ_pos
  have hdist : dist θStar 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; dsimp only [θStar]; linarith
  have hVθ : (1 / 2 : ℝ) < V θStar := by
    have := abs_lt.mp (Real.dist_eq (V θStar) (V 0) ▸ hδ hdist); linarith
  exact ⟨gaussianQ θStar, θStar, gaussianQ_pos θStar,
    gaussianQ_zero ▸ strictAnti_gaussianQ hθ_pos,
    gaussianReal_real_Ici_eq_gaussianQ θStar, hθ_pos, heval θStar ▸ hVθ⟩

end Papers.arxiv_2504_03560
