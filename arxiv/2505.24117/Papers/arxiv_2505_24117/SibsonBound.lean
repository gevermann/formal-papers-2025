module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_24117.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Sibson Mutual Information Upper Bounds on Excess Minimum Risk

Formalization of the tilted joint distribution, Sibson–KL variational identity, sub-Gaussian linear
structure counterexample and sharp repair, Sibson decoupling lemma, and Sibson mutual information
upper bounds on excess minimum risk for *"Bounds on the Excess Minimum Risk via Generalized
Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and
Tamás Linder. All declarations use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.sibsonTiltedJoint_eq_withDensity_of_ac`,
  `Papers.arxiv_2505_24117.ennreal_sibson_tilted_kl_identity`,
  `Papers.arxiv_2505_24117.sibson_tilted_kl_identity`,
  `Papers.arxiv_2505_24117.sibson_tilted_kl_identity_of_ac`: dominating-density formula and
  Sibson–KL variational identity.
* `Papers.arxiv_2505_24117.isCenteredSubgaussian_id_gaussianReal`,
  `Papers.arxiv_2505_24117.not_isCenteredSubgaussian_two_mul_gaussianReal`,
  `Papers.arxiv_2505_24117.exists_subgaussian_const_mul_abs_counterexample`,
  `Papers.arxiv_2505_24117.IsCenteredSubgaussian.const_mul`,
  `Papers.arxiv_2505_24117.IsCenteredSubgaussian.neg`,
  `Papers.arxiv_2505_24117.IsCenteredSubgaussian.add`,
  `Papers.arxiv_2505_24117.IsCenteredSubgaussian.sub`: linear structure of centered
  sub-Gaussian laws, counterexample to $|\alpha| \sigma_X^2$ scaling, and sharp
  $\alpha^2 \sigma_X^2$ repair.
* `Papers.arxiv_2505_24117.sibson_decoupling_bound`,
  `Papers.arxiv_2505_24117.sibson_decoupling_bound_of_ac`: Sibson decoupling inequality under
  target-dependent fiberwise sub-Gaussianity.
* `Papers.arxiv_2505_24117.cond_sibsonTiltedFst_ae_eq_withDensity_of_ac`,
  `Papers.arxiv_2505_24117.abs_excessMinRisk_le_sibson`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_sibson`,
  `Papers.arxiv_2505_24117.abs_excessMinRisk_le_sibson_of_bounded`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_sibson_of_bounded`: excess minimum risk bounds via
  conditional Sibson mutual information and bounded-loss specialization.

## Source correspondence

Corresponds to `paper.tex` Subsection 3.3 (`paper.tex:616–837`).

## Formalization Notes

In `\label{SubAdd}` (`paper.tex:645–648`), scaling a centered $\sigma_X^2$-sub-Gaussian random
variable $X$ by $\alpha \in \mathbb{R}$ yields an $\alpha^2 \sigma_X^2$-sub-Gaussian random
variable (`IsCenteredSubgaussian.const_mul`) rather than $|\alpha| \sigma_X^2$-sub-Gaussian
(`not_isCenteredSubgaussian_two_mul_gaussianReal` and
`exists_subgaussian_const_mul_abs_counterexample` witness failure for $X \sim \mathcal{N}(0, 1)$
and $\alpha = 2$). The two expressions agree at $\alpha = -1$ (`IsCenteredSubgaussian.neg`), which
is the sole value invoked in the proof of `\label{DecoupAS}`.
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Tilted Joint Distribution and Sibson–KL Variational Identity -/

section TiltedJointAndIdentity

variable {𝒰 𝒱 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]

private lemma measurable_sibsonJointDensity' (α : ℝ) (P : Measure (𝒰 × 𝒱)) [SFinite P.snd] :
    Measurable (sibsonJointDensity α P) := by
  rw [funext (sibsonJointDensity_def α P)]
  exact ((Measure.measurable_rnDeriv P (P.fst.prod P.snd)).pow_const
    α).lintegral_prod_right'.pow_const α⁻¹

private lemma sibsonTiltedFst_eq_zero_of_partition_eq_zero (P : Measure (𝒰 × 𝒱)) [SFinite P.snd]
    {α : ℝ} (hZ0 : sibsonJointPartition α P = 0) : sibsonTiltedFst α P = 0 := by
  rw [sibsonTiltedFst_def]
  exact (withDensity_eq_zero_iff
    (measurable_const.mul (measurable_sibsonJointDensity' α P)).aemeasurable).2
    (((lintegral_eq_zero_iff (measurable_sibsonJointDensity' α P)).1 <| by
      rw [← sibsonJointPartition_def]; exact hZ0).mono fun _ hy ↦ by simp [hy])

private lemma prod_rnDeriv_eq_withDensity {μ₁ ν₁ : Measure 𝒰} {μ₂ ν₂ : Measure 𝒱}
    [SFinite μ₁] [SFinite μ₂] [SigmaFinite ν₁] [SigmaFinite ν₂] (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂) :
    μ₁.prod μ₂ = (ν₁.prod ν₂).withDensity (fun p ↦ μ₁.rnDeriv ν₁ p.1 * μ₂.rnDeriv ν₂ p.2) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₁ ν₁ h₁,
    ← Measure.withDensity_rnDeriv_eq μ₂ ν₂ h₂]
  exact prod_withDensity (Measure.measurable_rnDeriv μ₁ ν₁) (Measure.measurable_rnDeriv μ₂ ν₂)

/-- Dominating-measure density representation of the $\alpha$-tilted joint distribution
$P_{\hat{U},\hat{V}}$ (`InformationTheory.sibsonTiltedJoint α P`) for $P \ll \mu_U \times \mu_V$
and $\alpha \in (0, 1)$. -/
theorem sibsonTiltedJoint_eq_withDensity_of_ac (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {μU : Measure 𝒰} {μV : Measure 𝒱} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let pUV := P.rnDeriv (μU.prod μV)
    let pUstar := (sibsonTiltedFst α P).rnDeriv μU
    let pV := P.snd.rnDeriv μV
    let w : 𝒰 × 𝒱 → ℝ≥0∞ := fun p ↦ pUV p ^ α * (pUstar p.1 * pV p.2) ^ (1 - α)
    sibsonTiltedJoint α P =
      (μU.prod μV).withDensity (fun p ↦ (∫⁻ p', w p' ∂(μU.prod μV))⁻¹ * w p) := by
  intro pUV pUstar pV w
  have h1α : 0 < 1 - α := sub_pos.2 hα₁; have hP_ac := ac_prod_marginals_of_ac_prod P hP
  have hZ0 := sibsonJointPartition_ne_zero_of_ac P hP_ac hα₀
  have hZtop := sibsonJointPartition_ne_top P hα₀ hα₁
  have := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  let ρ₀ := P.fst.prod P.snd; let ν := μU.prod μV
  let g := sibsonJointDensity α P; let Z := sibsonJointPartition α P
  have hg_meas : Measurable g := measurable_sibsonJointDensity' α P
  have hfst_ac : P.fst ≪ μU := Measure.AbsolutelyContinuous.mk fun _ hA hμA ↦ by
    rw [Measure.fst_apply hA, ← Set.prod_univ]
    exact hP (by rw [Measure.prod_prod, hμA, zero_mul])
  have hsnd_ac : P.snd ≪ μV := Measure.AbsolutelyContinuous.mk fun _ hB hμB ↦ by
    rw [Measure.snd_apply hB, ← Set.univ_prod]
    exact hP (by rw [Measure.prod_prod, hμB, mul_zero])
  let r : 𝒰 × 𝒱 → ℝ≥0∞ := fun p ↦ P.fst.rnDeriv μU p.1 * pV p.2
  have hr_meas : Measurable r := ((Measure.measurable_rnDeriv P.fst μU).comp measurable_fst).mul
    ((Measure.measurable_rnDeriv P.snd μV).comp measurable_snd)
  have hρ₀_wd : ρ₀ = ν.withDensity r := prod_rnDeriv_eq_withDensity hfst_ac hsnd_ac
  have hpUV_ae : pUV =ᵐ[ν] fun p ↦ P.rnDeriv ρ₀ p * r p :=
    (Measure.rnDeriv_mul_rnDeriv hP_ac (κ := ν)).symm.trans <|
      (hρ₀_wd ▸ Measure.rnDeriv_withDensity ν hr_meas).mono fun p hp ↦
        congrArg (P.rnDeriv ρ₀ p * ·) hp
  have hR_ae : (fun p : 𝒰 × 𝒱 ↦ pUstar p.1 * pV p.2) =ᵐ[ν] fun p ↦ (Z⁻¹ * g p.1) * r p := by
    have hQ_ac : sibsonTiltedFst α P ≪ μU :=
      sibsonTiltedFst_def α P ▸ (withDensity_absolutelyContinuous P.fst _).trans hfst_ac
    have hm_fst : Measurable (fun z : 𝒰 × 𝒱 ↦ Z⁻¹ * g z.1) :=
      measurable_const.mul (hg_meas.comp measurable_fst)
    have hR2 : (sibsonTiltedFst α P).prod P.snd =
        ν.withDensity (fun p ↦ r p * (Z⁻¹ * g p.1)) := by
      rw [sibsonTiltedFst_def, prod_withDensity_left (f := fun u ↦ Z⁻¹ * g u)
        (measurable_const.mul hg_meas)]
      change ρ₀.withDensity (fun z : 𝒰 × 𝒱 ↦ Z⁻¹ * g z.1) = _
      rw [hρ₀_wd, ← withDensity_mul ν hr_meas hm_fst]
      rfl
    filter_upwards [(prod_rnDeriv_eq_withDensity hQ_ac hsnd_ac) ▸ Measure.rnDeriv_withDensity ν
        (((Measure.measurable_rnDeriv _ μU).comp measurable_fst).mul
          ((Measure.measurable_rnDeriv P.snd μV).comp measurable_snd)),
      hR2 ▸ Measure.rnDeriv_withDensity ν (hr_meas.mul hm_fst)] with p hp1 hp2
    exact hp1.symm.trans (hp2.trans (mul_comm _ _))
  let d : 𝒰 × 𝒱 → ℝ≥0∞ := fun p ↦ Z⁻¹ * P.rnDeriv ρ₀ p ^ α * g p.1 ^ (1 - α)
  have hd_meas : Measurable d := (measurable_const.mul
    ((Measure.measurable_rnDeriv P ρ₀).pow_const α)).mul
    ((hg_meas.comp measurable_fst).pow_const (1 - α))
  have hw_ae : w =ᵐ[ν] fun p ↦ Z ^ α * (r p * d p) := by
    have hZ_pow : Z⁻¹ ^ (1 - α) = Z ^ α * Z⁻¹ := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_sub 1 α hZ0 hZtop, ENNReal.rpow_one,
        ENNReal.inv_div (Or.inr hZtop) (Or.inr hZ0), div_eq_mul_inv]
    filter_upwards [hpUV_ae, hR_ae] with p hp1 hp2
    have hr_pow : r p ^ α * r p ^ (1 - α) = r p := by
      rcases eq_or_ne (r p) 0 with h0 | hx0; · simp [h0, ENNReal.zero_rpow_of_pos hα₀]
      rcases eq_or_ne (r p) ⊤ with ht | hxt
      · simp [ht, ENNReal.top_rpow_of_pos hα₀, ENNReal.top_rpow_of_pos h1α]
      · rw [← ENNReal.rpow_add _ _ hx0 hxt, add_sub_cancel, ENNReal.rpow_one]
    dsimp only [w, d]
    rw [hp1, hp2, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.mul_rpow_of_nonneg _ _ h1α.le,
      ENNReal.mul_rpow_of_nonneg _ _ h1α.le, hZ_pow, show (P.rnDeriv ρ₀ p ^ α * r p ^ α) *
          ((Z ^ α * Z⁻¹ * g p.1 ^ (1 - α)) * r p ^ (1 - α)) =
        Z ^ α * ((r p ^ α * r p ^ (1 - α)) * (Z⁻¹ * P.rnDeriv ρ₀ p ^ α * g p.1 ^ (1 - α))) by
        ring, hr_pow]
  have hPstar_wd : sibsonTiltedJoint α P = ν.withDensity (fun p ↦ r p * d p) := by
    rw [sibsonTiltedJoint_def]; change ρ₀.withDensity d = _
    rw [hρ₀_wd, ← withDensity_mul ν hr_meas hd_meas]; rfl
  rw [show ∫⁻ p', w p' ∂ν = Z ^ α by
    rw [lintegral_congr_ae hw_ae, lintegral_const_mul (Z ^ α) (f := fun a ↦ r a * d a)
      (hr_meas.mul hd_meas), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← hPstar_wd, measure_univ, mul_one], hPstar_wd]
  refine withDensity_congr_ae (hw_ae.mono fun p hp ↦ ?_)
  dsimp only at hp ⊢
  rw [hp, ← mul_assoc (Z ^ α)⁻¹, ENNReal.inv_mul_cancel
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hZ0) hZtop).ne'
    (ENNReal.rpow_ne_top_of_nonneg hα₀.le hZtop), one_mul]

/-- Extended-nonnegative Sibson–KL variational identity. -/
theorem ennreal_sibson_tilted_kl_identity (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    ENNReal.ofReal α * klDiv (sibsonTiltedJoint α P) P +
        ENNReal.ofReal (1 - α) *
          klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd) =
      ENNReal.ofReal (1 - α) * sibsonJointInfo (ENNReal.ofReal α) P := by
  rw [sibson_kl_variational_identity P hα₀ hα₁ hZ0,
    sibsonJointInfo_eq_renyiDiv_sibsonTiltedFst P hα₀ hα₁ hZ0]

/-- Real-valued Sibson–KL variational identity for $\alpha \in (0, 1)$ and $Z_\alpha(P) \ne 0$. -/
theorem sibson_tilted_kl_identity (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0) :
    α * (klDiv (sibsonTiltedJoint α P) P).toReal +
        (1 - α) * (klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd)).toReal =
      (1 - α) * (sibsonJointInfo (ENNReal.ofReal α) P).toReal := by
  rw [toReal_sibson_kl_variational_identity P hα₀ hα₁ hZ0,
    sibsonJointInfo_eq_renyiDiv_sibsonTiltedFst P hα₀ hα₁ hZ0]

/-- Real-valued Sibson–KL variational identity under $P \ll \mu_U \times \mu_V$. -/
theorem sibson_tilted_kl_identity_of_ac (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {μU : Measure 𝒰} {μV : Measure 𝒱} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α * (klDiv (sibsonTiltedJoint α P) P).toReal +
        (1 - α) * (klDiv (sibsonTiltedJoint α P) ((sibsonTiltedFst α P).prod P.snd)).toReal =
      (1 - α) * (sibsonJointInfo (ENNReal.ofReal α) P).toReal :=
  sibson_tilted_kl_identity P hα₀ hα₁
    (sibsonJointPartition_ne_zero_of_ac P (ac_prod_marginals_of_ac_prod P hP) hα₀)

end TiltedJointAndIdentity

/-! ### 2. Linear Structure of Centered Sub-Gaussian Laws: Counterexample and Sharp Repair -/

section SubGaussianLinearStructure

/-- Standard normal `id` under `gaussianReal 0 1` is centered $1$-sub-Gaussian. -/
theorem isCenteredSubgaussian_id_gaussianReal :
    IsCenteredSubgaussian (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
  rw [isCenteredSubgaussian_iff_log_mgf]
  refine ⟨integrable_exp_mul_gaussianReal, fun t ↦ ?_⟩
  have hmgf : ∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    simpa [ProbabilityTheory.mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp [integral_id_gaussianReal, hmgf]

/-- Under `gaussianReal 0 1`, scaling `id` by $\alpha = 2$ is not centered
$(|2| \cdot 1)$-sub-Gaussian: at $t = 1$ the log-MGF equals $2 > 1$. -/
theorem not_isCenteredSubgaussian_two_mul_gaussianReal :
    ¬ IsCenteredSubgaussian (fun x : ℝ ↦ (2 : ℝ) * x) ⟨|(2 : ℝ)| * 1, by positivity⟩
        (gaussianReal 0 1) := by
  intro h; have h1 := h.log_integral_exp_le 1
  have hmean : ∫ x : ℝ, (2 : ℝ) * x ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hmgf : ∫ x : ℝ, Real.exp ((1 : ℝ) * ((2 : ℝ) * x)) ∂gaussianReal 0 1 = Real.exp 2 := by
    simpa [ProbabilityTheory.mgf, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
      congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (2 : ℝ)
  rw [hmean, hmgf, Real.log_exp] at h1
  change (2 : ℝ) ≤ 1 * 0 + |(2 : ℝ)| * 1 * 1 ^ 2 / 2 at h1; norm_num at h1

/-- Counterexample refuting $|\alpha| \sigma_X^2$ scaling for centered sub-Gaussian laws. -/
theorem exists_subgaussian_const_mul_abs_counterexample :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℝ → ℝ) (σ_X_sq : ℝ≥0) (α : ℝ),
      0 < σ_X_sq ∧ IsCenteredSubgaussian X σ_X_sq μ ∧
        ¬ IsCenteredSubgaussian (fun x ↦ α * X x)
            ⟨|α| * (σ_X_sq : ℝ), by positivity⟩ μ :=
  ⟨gaussianReal 0 1, inferInstance, id, 1, 2, zero_lt_one,
    isCenteredSubgaussian_id_gaussianReal,
    by simpa using not_isCenteredSubgaussian_two_mul_gaussianReal⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Sharp scalar multiplication: $\alpha X$ is centered $(\alpha^2 \sigma_X^2)$-sub-Gaussian. -/
theorem IsCenteredSubgaussian.const_mul {X : Ω → ℝ} {σ_X_sq : ℝ≥0}
    (hX : IsCenteredSubgaussian X σ_X_sq μ) (α : ℝ) :
    IsCenteredSubgaussian (fun ω ↦ α * X ω) (⟨α ^ 2, sq_nonneg α⟩ * σ_X_sq) μ := by
  rw [isCenteredSubgaussian_iff] at hX ⊢
  rw [show (fun ω ↦ α * X ω - ∫ ω', α * X ω' ∂μ) = fun ω ↦ α * (X ω - ∫ ω', X ω' ∂μ) by
    ext ω; rw [integral_const_mul, mul_sub]]
  exact hX.const_mul α

/-- Negation preserves the centered sub-Gaussian variance proxy ($\alpha = -1$). -/
theorem IsCenteredSubgaussian.neg {X : Ω → ℝ} {σ_X_sq : ℝ≥0}
    (hX : IsCenteredSubgaussian X σ_X_sq μ) : IsCenteredSubgaussian (fun ω ↦ -X ω) σ_X_sq μ := by
  rw [isCenteredSubgaussian_iff] at hX ⊢
  refine hX.neg.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.neg_apply]; rw [integral_neg]; ring

/-- Sub-additivity of square-root sub-Gaussian parameters under a finite measure $\mu$. -/
theorem IsCenteredSubgaussian.add [IsFiniteMeasure μ] {X Y : Ω → ℝ} {σ_X_sq σ_Y_sq : ℝ≥0}
    (hX : IsCenteredSubgaussian X σ_X_sq μ) (hY : IsCenteredSubgaussian Y σ_Y_sq μ) :
    IsCenteredSubgaussian (fun ω ↦ X ω + Y ω) ((σ_X_sq.sqrt + σ_Y_sq.sqrt) ^ 2) μ := by
  refine isCenteredSubgaussian_iff.2
    (((isCenteredSubgaussian_iff.1 hX).add (isCenteredSubgaussian_iff.1 hY)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only; rw [integral_add hX.integrable hY.integrable]; ring

/-- Difference of centered sub-Gaussian random variables under a finite measure $\mu$. -/
theorem IsCenteredSubgaussian.sub [IsFiniteMeasure μ] {X Y : Ω → ℝ} {σ_X_sq σ_Y_sq : ℝ≥0}
    (hX : IsCenteredSubgaussian X σ_X_sq μ) (hY : IsCenteredSubgaussian Y σ_Y_sq μ) :
    IsCenteredSubgaussian (fun ω ↦ X ω - Y ω) ((σ_X_sq.sqrt + σ_Y_sq.sqrt) ^ 2) μ := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

end SubGaussianLinearStructure

/-! ### 3. Sibson Mutual Information Decoupling Bound -/

section DecouplingBound

variable {𝒰 𝒱 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]

private lemma nnreal_sqrt_quarter_add_sq (σ_sq : ℝ≥0) :
    ((σ_sq / 4).sqrt + (σ_sq / 4).sqrt) ^ 2 = σ_sq := by
  have h4 : (4 : ℝ≥0).sqrt = 2 := by rw [← NNReal.sqrt_sq (2 : ℝ≥0)]; norm_num
  rw [NNReal.sqrt_div, h4, add_halves, NNReal.sq_sqrt]

private lemma isCenteredSubgaussian_marginal_expectation (P : Measure (𝒰 × 𝒱))
    [IsProbabilityMeasure P] {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h)
    {γ_sq : 𝒰 → ℝ≥0} {σ_sq : ℝ≥0}
    (hh_snd : ∀ u : 𝒰, IsCenteredSubgaussian (fun v ↦ h (u, v)) (γ_sq u) P.snd)
    (hh_prod : IsCenteredSubgaussian h (σ_sq / 4) (P.fst.prod P.snd)) :
    IsCenteredSubgaussian (fun p : 𝒰 × 𝒱 ↦ ∫ v, h (p.1, v) ∂P.snd) (σ_sq / 4) P := by
  let m : 𝒰 → ℝ := fun u ↦ ∫ v, h (u, v) ∂P.snd
  have hm_meas : Measurable m := hh.stronglyMeasurable.integral_prod_right'.measurable
  let μ₀ := ∫ p, h p ∂(P.fst.prod P.snd)
  have hmean_P : ∫ p : 𝒰 × 𝒱, m p.1 ∂P = μ₀ :=
    (integral_map measurable_fst.aemeasurable hm_meas.aestronglyMeasurable
      (f := m)).symm.trans (integral_prod h hh_prod.integrable).symm
  rw [isCenteredSubgaussian_iff, show (fun p : 𝒰 × 𝒱 ↦
      (∫ v, h (p.1, v) ∂P.snd) - ∫ p', ∫ v, h (p'.1, v) ∂P.snd ∂P) = fun p ↦ m p.1 - μ₀ from
    funext fun _ ↦ congrArg _ hmean_P]
  have hjensen : ∀ (t : ℝ) (u : 𝒰),
      Real.exp (t * (m u - μ₀)) ≤ ∫ v, Real.exp (t * (h (u, v) - μ₀)) ∂P.snd := fun t u ↦ by
    rw [show t * (m u - μ₀) = ∫ v, t * (h (u, v) - μ₀) ∂P.snd by
      rw [integral_const_mul, integral_sub (hh_snd u).integrable (integrable_const μ₀),
        integral_const, probReal_univ, one_smul]]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (((hh_snd u).integrable.sub (integrable_const μ₀)).const_mul t)
      ((((hh_snd u).integrable_exp_mul t).mul_const (Real.exp (-t * μ₀))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring))
  have hprod_sub := isCenteredSubgaussian_iff.mp hh_prod
  have hint_fst : ∀ t : ℝ, Integrable (fun u ↦ Real.exp (t * (m u - μ₀))) P.fst := fun t ↦
    (HasSubgaussianMGF.integrable_exp_mul hprod_sub t).integral_prod_left.mono'
      (Real.measurable_exp.comp ((hm_meas.sub measurable_const).const_mul t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hjensen t u)
  refine ⟨fun t ↦ (integrable_map_measure (Real.measurable_exp.comp
      ((hm_meas.sub measurable_const).const_mul t)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hint_fst t), fun t ↦ ?_⟩
  have hψ := HasSubgaussianMGF.integrable_exp_mul hprod_sub t
  change ∫ p : 𝒰 × 𝒱, Real.exp (t * (m p.1 - μ₀)) ∂P ≤ _
  rw [(integral_map measurable_fst.aemeasurable
    (Real.measurable_exp.comp ((hm_meas.sub measurable_const).const_mul t)).aestronglyMeasurable
    (f := fun u ↦ Real.exp (t * (m u - μ₀)))).symm]
  exact ((integral_mono (hint_fst t) hψ.integral_prod_left (hjensen t)).trans_eq
    (integral_prod _ hψ).symm).trans ((Real.log_le_iff_le_exp (mgf_pos hψ)).mp (hprod_sub.cgf_le t))

private lemma integrable_of_klDiv_ne_top_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hkl : klDiv μ ν ≠ ⊤) {g : Ω → ℝ} (hg : Measurable g) {c : ℝ≥0}
    (hsub : IsCenteredSubgaussian g c ν) : Integrable g μ := by
  have hklFun_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    ⟨(measurable_klFun.comp
        (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (∫⁻ x, ‖klFun (μ.rnDeriv ν x).toReal‖ₑ ∂ν) = klDiv μ ν from by
        rw [klDiv_eq_lintegral_klFun_of_ac hμν]
        exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (klFun_nonneg ENNReal.toReal_nonneg)]
      exact hkl.lt_top⟩
  have hexp_abs : Integrable (fun x ↦ Real.exp |g x|) ν :=
    ((hsub.integrable_exp_mul 1).add (hsub.integrable_exp_mul (-1))).mono'
      (Real.measurable_exp.comp hg.norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        change Real.exp |g x| ≤ Real.exp (1 * g x) + Real.exp (-1 * g x)
        rcases le_total 0 (g x) with hx | hx
        · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * g x)]
        · rw [abs_of_nonpos hx, show -g x = -1 * g x by ring]; linarith [Real.exp_pos (1 * g x)])
  rw [← integrable_rnDeriv_smul_iff hμν]
  refine ((hklFun_int.add hexp_abs).sub (integrable_const (1 : ℝ))).mono'
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.smul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hy := TauCeti.mul_sub_exp_sub_one_le_klFun
    (x := (μ.rnDeriv ν x).toReal) ENNReal.toReal_nonneg |g x|
  change (μ.rnDeriv ν x).toReal * |g x| ≤ klFun (μ.rnDeriv ν x).toReal + Real.exp |g x| - 1
  linarith

/-- Sibson mutual information decoupling bound: for $\alpha \in (0, 1)$ with
$Z_\alpha(P) \ne 0$, $|\int h\,dP - \int h\,d(P_U \times P_V)| \le
\sqrt{2 ((1 - \alpha)\sigma^2 + \alpha \Phi_{P_{U^*}}(\gamma^2)) I_\alpha^S(U; V) / \alpha}$. -/
theorem sibson_decoupling_bound (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : sibsonJointPartition α P ≠ 0)
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) {γ_sq : 𝒰 → ℝ≥0} (hγ : Measurable γ_sq) {σ_sq : ℝ≥0}
    (hh_snd : ∀ u : 𝒰, IsCenteredSubgaussian (fun v ↦ h (u, v)) (γ_sq u) P.snd)
    (hh_prod : IsCenteredSubgaussian h (σ_sq / 4) (P.fst.prod P.snd))
    (hh_joint : IsCenteredSubgaussian h (σ_sq / 4) P)
    (hγ_exp : Integrable (fun u ↦ Real.exp (γ_sq u : ℝ)) (sibsonTiltedFst α P)) :
    |∫ p, h p ∂P - ∫ p, h p ∂(P.fst.prod P.snd)| ≤
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * logMgfUnit (sibsonTiltedFst α P) (fun u ↦ (γ_sq u : ℝ))) *
        ((sibsonJointInfo (ENNReal.ofReal α) P).toReal / α)) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let Qstar := sibsonTiltedFst α P; let Pstar := sibsonTiltedJoint α P; let R := Qstar.prod P.snd
  have : IsProbabilityMeasure Qstar := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
  have : IsProbabilityMeasure Pstar := isProbabilityMeasure_sibsonTiltedJoint P hα₀ hα₁ hZ0
  let m : 𝒰 → ℝ := fun u ↦ ∫ v, h (u, v) ∂P.snd; let g : 𝒰 × 𝒱 → ℝ := fun p ↦ h p - m p.1
  have hm_meas : Measurable m := hh.stronglyMeasurable.integral_prod_right'.measurable
  have hg_meas : Measurable g := hh.sub (hm_meas.comp measurable_fst)
  have hγR_meas : Measurable (fun u : 𝒰 ↦ (γ_sq u : ℝ)) := measurable_coe_nnreal_real.comp hγ
  have hm_sub := isCenteredSubgaussian_marginal_expectation P hh hh_snd hh_prod
  have hg_joint : IsCenteredSubgaussian g σ_sq P := by
    simpa [g, nnreal_sqrt_quarter_add_sq σ_sq] using hh_joint.sub hm_sub
  have hg_int_Pstar : Integrable g Pstar :=
    integrable_of_klDiv_ne_top_of_subgaussian (sibsonTiltedJoint_ac_self P hα₀)
      (klDiv_sibsonTiltedJoint_ne_top P hα₀ hα₁ hZ0) hg_meas hg_joint
  have hγ_int_Qstar : Integrable (fun u ↦ (γ_sq u : ℝ)) Qstar :=
    hγ_exp.mono' hγR_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (γ_sq u).coe_nonneg]; linarith [Real.add_one_le_exp (γ_sq u : ℝ)])
  have hγ_int_Pstar : Integrable (fun p : 𝒰 × 𝒱 ↦ (γ_sq p.1 : ℝ)) Pstar := by
    have hmap : Pstar.map Prod.fst = Qstar := fst_sibsonTiltedJoint P hα₀ hα₁
    exact (integrable_map_measure (hmap ▸ hγR_meas.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hmap.symm ▸ hγ_int_Qstar)
  have hg_eval_P : ∫ p, g p ∂P = ∫ p, h p ∂P - ∫ p, h p ∂(P.fst.prod P.snd) := by
    rw [integral_sub hh_joint.integrable hm_sub.integrable,
      (integral_map measurable_fst.aemeasurable hm_meas.aestronglyMeasurable (f := m)).symm,
      show P.map Prod.fst = P.fst from rfl, ← integral_prod h hh_prod.integrable]
  have hpeq1 : ∀ lam : ℝ, lam * (∫ p, g p ∂Pstar - ∫ p, g p ∂P) ≤
      (klDiv Pstar P).toReal + (σ_sq : ℝ) * lam ^ 2 / 2 := fun lam ↦ by
    have hdv := (ENNReal.ofReal_le_iff_le_toReal (klDiv_sibsonTiltedJoint_ne_top P hα₀ hα₁ hZ0)).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
        (hg_int_Pstar.const_mul lam) (hg_joint.integrable_exp_mul lam))
    rw [integral_const_mul] at hdv; linarith [hg_joint.log_integral_exp_le lam]
  let Φ := logMgfUnit Qstar (fun u ↦ (γ_sq u : ℝ))
  have hpeq2 : ∀ lam' : ℝ,
      lam' * ∫ p, g p ∂Pstar ≤ (klDiv Pstar R).toReal + lam' ^ 2 / 2 * Φ := fun lam' ↦ by
    let F : 𝒰 × 𝒱 → ℝ := fun p ↦ lam' * g p - lam' ^ 2 / 2 * (γ_sq p.1 : ℝ)
    have hF_meas : Measurable F :=
      (hg_meas.const_mul lam').sub ((hγR_meas.comp measurable_fst).const_mul (lam' ^ 2 / 2))
    have h_slice : ∀ u : 𝒰, Integrable (fun v ↦ Real.exp (F (u, v))) P.snd ∧
        ∫ v, Real.exp (F (u, v)) ∂P.snd ≤ 1 := fun u ↦ by
      have hint_g := HasSubgaussianMGF.integrable_exp_mul
        (isCenteredSubgaussian_iff.mp (hh_snd u)) lam'
      have hrew : (fun v ↦ Real.exp (F (u, v))) =
          fun v ↦ Real.exp (-(lam' ^ 2 / 2 * (γ_sq u : ℝ))) * Real.exp (lam' * g (u, v)) := by
        ext v; dsimp only [F]; rw [← Real.exp_add]; ring_nf
      refine ⟨hrew ▸ hint_g.const_mul _, ?_⟩
      have hmgf := (Real.log_le_iff_le_exp (mgf_pos hint_g)).mp
        ((hh_snd u).log_integral_exp_sub_le lam')
      rw [hrew, integral_const_mul]
      calc Real.exp (-(lam' ^ 2 / 2 * (γ_sq u : ℝ))) * ∫ v, Real.exp (lam' * g (u, v)) ∂P.snd
          ≤ Real.exp (-(lam' ^ 2 / 2 * (γ_sq u : ℝ))) * Real.exp ((γ_sq u : ℝ) * lam' ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexpF_R : Integrable (fun p ↦ Real.exp (F p)) R := by
      refine ⟨(Real.measurable_exp.comp hF_meas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, show (∫⁻ p, ‖Real.exp (F p)‖ₑ ∂R) =
          ∫⁻ p, ENNReal.ofReal (Real.exp (F p)) ∂R from
        lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        lintegral_prod (f := fun p ↦ ENNReal.ofReal (Real.exp (F p)))
          (Real.measurable_exp.comp hF_meas).ennreal_ofReal.aemeasurable]
      have h_le_one : ∀ u : 𝒰,
          ∫⁻ y, ENNReal.ofReal (Real.exp (F (u, y))) ∂P.snd ≤ (1 : ℝ≥0∞) := fun u ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (h_slice u).1
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_one.2 (h_slice u).2
      refine lt_of_le_of_lt ((lintegral_mono h_le_one).trans_eq ?_) ENNReal.one_lt_top
      rw [lintegral_const, measure_univ, one_mul]
    have hdv_real :
        ∫ p, F p ∂Pstar - Real.log (∫ p, Real.exp (F p) ∂R) ≤ (klDiv Pstar R).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (klDiv_sibsonTiltedJoint_prod_ne_top P hα₀ hα₁ hZ0)).mp
        (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
          ((hg_int_Pstar.const_mul lam').sub (hγ_int_Pstar.const_mul (lam' ^ 2 / 2))) hexpF_R)
    have hlog_nonpos : Real.log (∫ p, Real.exp (F p) ∂R) ≤ 0 :=
      Real.log_nonpos (integral_nonneg fun _ ↦ (Real.exp_pos _).le) <|
        (integral_prod _ hexpF_R).symm ▸ (integral_mono hexpF_R.integral_prod_left
          (integrable_const 1) fun u ↦ (h_slice u).2).trans_eq (by simp)
    have hF_eval : ∫ p, F p ∂Pstar =
        lam' * ∫ p, g p ∂Pstar - lam' ^ 2 / 2 * ∫ u, (γ_sq u : ℝ) ∂Qstar := by
      have hf : Pstar.map Prod.fst = Qstar := fst_sibsonTiltedJoint P hα₀ hα₁; dsimp only [F]
      rw [integral_sub (hg_int_Pstar.const_mul lam') (hγ_int_Pstar.const_mul (lam' ^ 2 / 2)),
        integral_const_mul, integral_const_mul, ← hf,
        integral_map measurable_fst.aemeasurable hγR_meas.aestronglyMeasurable]
    have hΦ_le : ∫ u, (γ_sq u : ℝ) ∂Qstar ≤ Φ := integral_le_logMgfUnit hγ_int_Qstar hγ_exp
    linarith [mul_le_mul_of_nonneg_left hΦ_le (by positivity : 0 ≤ lam' ^ 2 / 2)]
  have hΦ_nonneg : 0 ≤ Φ := by
    rw [show Φ = logMgfUnit Qstar (fun u ↦ (γ_sq u : ℝ)) from rfl, logMgfUnit_def]
    exact Real.log_nonneg <| (by simp : (1 : ℝ) = ∫ _u, (1 : ℝ) ∂Qstar).trans_le
      (integral_mono (integrable_const 1) hγ_exp fun u ↦ Real.one_le_exp (γ_sq u).coe_nonneg)
  let a := ((1 - α) * (σ_sq : ℝ) + α * Φ) / (2 * (1 - α))
  let c := (α * (klDiv Pstar P).toReal + (1 - α) * (klDiv Pstar R).toReal) / α
  have hquad : ∀ lam : ℝ, 0 ≤ a * lam ^ 2 + (∫ p, g p ∂P) * lam + c := fun lam ↦ by
    let lam' := -(α / (1 - α)) * lam
    have hsum := add_le_add (hpeq1 lam)
      (mul_le_mul_of_nonneg_left (hpeq2 lam') (div_nonneg h1α.le hα₀.le))
    have hL : lam * (∫ p, g p ∂Pstar - ∫ p, g p ∂P) +
        (1 - α) / α * (lam' * ∫ p, g p ∂Pstar) = -((∫ p, g p ∂P) * lam) := by
      dsimp only [lam']; field_simp [hα₀.ne', h1α.ne']; ring
    have hR : (klDiv Pstar P).toReal + (σ_sq : ℝ) * lam ^ 2 / 2 +
        (1 - α) / α * ((klDiv Pstar R).toReal + lam' ^ 2 / 2 * Φ) = a * lam ^ 2 + c := by
      dsimp only [lam', a, c, Φ]; field_simp [hα₀.ne', h1α.ne']; ring
    linarith
  have hdisc := abs_le_sqrt_of_forall_quad_nonneg (div_nonneg (by positivity) (by positivity)) hquad
  rw [hg_eval_P] at hdisc; refine hdisc.trans_eq ?_; congr 1
  dsimp only [a, c, Φ, Pstar, R, Qstar]
  rw [sibson_tilted_kl_identity P hα₀ hα₁ hZ0]; field_simp [hα₀.ne', h1α.ne']; ring

/-- Sibson mutual information decoupling bound under $P \ll \mu_U \times \mu_V$. -/
theorem sibson_decoupling_bound_of_ac (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {μU : Measure 𝒰} {μV : Measure 𝒱} [SigmaFinite μU] [SigmaFinite μV]
    (hP : P ≪ μU.prod μV) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) {γ_sq : 𝒰 → ℝ≥0} (hγ : Measurable γ_sq) {σ_sq : ℝ≥0}
    (hh_snd : ∀ u : 𝒰, IsCenteredSubgaussian (fun v ↦ h (u, v)) (γ_sq u) P.snd)
    (hh_prod : IsCenteredSubgaussian h (σ_sq / 4) (P.fst.prod P.snd))
    (hh_joint : IsCenteredSubgaussian h (σ_sq / 4) P)
    (hγ_exp : Integrable (fun u ↦ Real.exp (γ_sq u : ℝ)) (sibsonTiltedFst α P)) :
    |∫ p, h p ∂P - ∫ p, h p ∂(P.fst.prod P.snd)| ≤
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * logMgfUnit (sibsonTiltedFst α P) (fun u ↦ (γ_sq u : ℝ))) *
        ((sibsonJointInfo (ENNReal.ofReal α) P).toReal / α)) :=
  sibson_decoupling_bound P hα₀ hα₁
    (sibsonJointPartition_ne_zero_of_ac P (ac_prod_marginals_of_ac_prod P hP) hα₀)
    hh hγ hh_snd hh_prod hh_joint hγ_exp

end DecouplingBound

/-! ### 4. Excess Minimum Risk Upper Bounds via Sibson Mutual Information -/

section ExcessMinimumRiskBounds

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝓩]

private lemma sibsonJointInfo_eq_top_of_partition_eq_zero
    (P : Measure (𝒴 × 𝒳)) [IsProbabilityMeasure P] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hZ0 : sibsonJointPartition α P = 0) : sibsonJointInfo (ENNReal.ofReal α) P = ⊤ := by
  rw [sibsonJointInfo_def, sInf_eq_top]; rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  have hH0 : hellingerIntegral α P (0 : Measure (𝒴 × 𝒳)) = 0 := by
    simp [hellingerIntegral_def, not_lt.mpr hα₀.le, hα₀.ne', hα₁.le]
  have htop : renyiDiv (ENNReal.ofReal α) P ((sibsonTiltedFst α P).prod P.snd) = ⊤ := by
    rw [sibsonTiltedFst_eq_zero_of_partition_eq_zero P hZ0, Measure.zero_prod,
      renyiDiv_ofReal hα₀ hα₁.ne, hH0, ENNReal.log_zero,
      EReal.coe_mul_bot_of_neg (inv_lt_zero.2 (sub_lt_zero.2 hα₁)), EReal.toENNReal_top]
  exact top_unique (htop ▸ renyiDiv_prod_ge_sibsonTiltedFst P hα₀ hα₁ Q)

private lemma kernel_sibsonDensity_ae_eq [StandardBorelSpace 𝒴] [StandardBorelSpace 𝒳]
    (κ : Kernel 𝓩 (𝒴 × 𝒳)) [IsMarkovKernel κ] (α : ℝ) :
    ∃ H : 𝓩 × 𝒴 → ℝ≥0∞, Measurable H ∧
      ∀ z : 𝓩, ∀ᵐ y ∂(κ z).fst, sibsonJointDensity α (κ z) y = H (z, y) := by
  let η := κ.fst ×ₖ κ.snd
  let F : (𝓩 × 𝒴) × 𝒳 → ℝ≥0∞ := fun p ↦ κ.rnDeriv η p.1.1 (p.1.2, p.2) ^ α
  have hF_meas : Measurable F :=
    ((Kernel.measurable_rnDeriv κ η).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).pow_const α
  refine ⟨fun zy ↦ (∫⁻ x, F (zy, x) ∂(κ.snd zy.1)) ^ α⁻¹,
    (hF_meas.lintegral_kernel_prod_right'
      (κ := κ.snd.comap Prod.fst measurable_fst)).pow_const α⁻¹, fun z ↦ ?_⟩
  have hηz : η z = (κ z).fst.prod (κ z).snd := by rw [Kernel.prod_apply]; rfl
  filter_upwards [Measure.ae_ae_of_ae_prod
    (hηz ▸ Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := z))] with y hy
  rw [sibsonJointDensity_def]; congr 1
  exact lintegral_congr_ae (hy.mono fun x hx ↦ congrArg (· ^ α) hx.symm)

private lemma measurable_sibsonJointInfo_kernel [StandardBorelSpace 𝒴]
    [StandardBorelSpace 𝒳] (κ : Kernel 𝓩 (𝒴 × 𝒳)) [IsMarkovKernel κ]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Measurable (fun z : 𝓩 ↦ sibsonJointInfo (ENNReal.ofReal α) (κ z)) := by
  classical
  obtain ⟨H, hH_meas, hH_ae⟩ := kernel_sibsonDensity_ae_eq κ α
  have hZ_meas : Measurable (fun z : 𝓩 ↦ sibsonJointPartition α (κ z)) := by
    rw [show (fun z : 𝓩 ↦ sibsonJointPartition α (κ z)) = fun z ↦ ∫⁻ y, H (z, y) ∂(κ.fst z) from
      funext fun z ↦ sibsonJointPartition_def α (κ z) ▸ lintegral_congr_ae (hH_ae z)]
    exact hH_meas.lintegral_kernel_prod_right'
  rw [show (fun z : 𝓩 ↦ sibsonJointInfo (ENNReal.ofReal α) (κ z)) = fun z ↦
      if sibsonJointPartition α (κ z) = 0 then ⊤
      else ENNReal.ofReal (α / (α - 1) * Real.log (sibsonJointPartition α (κ z)).toReal) from
    funext fun z ↦ by
      split_ifs with hZ0
      · exact sibsonJointInfo_eq_top_of_partition_eq_zero (κ z) hα₀ hα₁ hZ0
      · rw [sibsonJointInfo_eq_renyiDiv_sibsonTiltedFst (κ z) hα₀ hα₁ hZ0,
          renyiDiv_eq_of_sibsonTiltedFst (κ z) hα₀ hα₁ hZ0]]
  exact Measurable.ite (measurableSet_eq_fun hZ_meas measurable_const) measurable_const
    (((Real.measurable_log.comp hZ_meas.ennreal_toReal).const_mul (α / (α - 1))).ennreal_ofReal)

private lemma measurable_exp_and_logMgf_sibsonTiltedFst_kernel [StandardBorelSpace 𝒴]
    [StandardBorelSpace 𝒳] (κ : Kernel 𝓩 (𝒴 × 𝒳)) [IsMarkovKernel κ] (α : ℝ)
    {W : 𝒴 → ℝ} (hW : Measurable W) :
    Measurable (fun z : 𝓩 ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (W y)) ∂(sibsonTiltedFst α (κ z))) ∧
      Measurable (fun z : 𝓩 ↦ logMgfUnit (sibsonTiltedFst α (κ z)) W) := by
  obtain ⟨H, hH_meas, hH_ae⟩ := kernel_sibsonDensity_ae_eq κ α
  let G : 𝓩 × 𝒴 → ℝ≥0∞ := fun zy ↦ H zy * ENNReal.ofReal (Real.exp (W zy.2))
  have hG_meas : Measurable G :=
    hH_meas.mul ((Real.measurable_exp.comp (hW.comp measurable_snd)).ennreal_ofReal)
  have hZ_meas : Measurable (fun z : 𝓩 ↦ sibsonJointPartition α (κ z)) := by
    rw [show (fun z : 𝓩 ↦ sibsonJointPartition α (κ z)) = fun z ↦ ∫⁻ y, H (z, y) ∂(κ.fst z) from
      funext fun z ↦ sibsonJointPartition_def α (κ z) ▸ lintegral_congr_ae (hH_ae z)]
    exact hH_meas.lintegral_kernel_prod_right'
  have hL : Measurable (fun z : 𝓩 ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (W y)) ∂(sibsonTiltedFst α (κ z))) := by
    rw [show (fun z : 𝓩 ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (W y)) ∂(sibsonTiltedFst α (κ z))) =
        fun z ↦ (sibsonJointPartition α (κ z))⁻¹ * ∫⁻ y, G (z, y) ∂(κ.fst z) from
      funext fun z ↦ by
        have hd := measurable_sibsonJointDensity' α (κ z)
        have hgw : Measurable fun y ↦ ENNReal.ofReal (Real.exp (W y)) :=
          (Real.measurable_exp.comp hW).ennreal_ofReal
        rw [sibsonTiltedFst_def, lintegral_withDensity_eq_lintegral_mul₀
          (f := fun u ↦ (sibsonJointPartition α (κ z))⁻¹ * sibsonJointDensity α (κ z) u)
          (measurable_const.mul hd).aemeasurable hgw.aemeasurable,
          show (∫⁻ a, ((fun u ↦ (sibsonJointPartition α (κ z))⁻¹ *
              sibsonJointDensity α (κ z) u) * fun y ↦ ENNReal.ofReal (Real.exp (W y))) a
              ∂(κ z).fst) =
            ∫⁻ a, (sibsonJointPartition α (κ z))⁻¹ *
              (sibsonJointDensity α (κ z) a * ENNReal.ofReal (Real.exp (W a))) ∂(κ z).fst from
            lintegral_congr fun _ ↦ mul_assoc _ _ _,
          show (κ z).fst = κ.fst z from rfl, lintegral_const_mul _
            (f := fun a ↦ sibsonJointDensity α (κ z) a * ENNReal.ofReal (Real.exp (W a)))
            (hd.mul hgw)]
        exact congrArg ((sibsonJointPartition α (κ z))⁻¹ * ·)
          (lintegral_congr_ae ((hH_ae z).mono fun y hy ↦ by dsimp only [G]; rw [hy]))]
    exact hZ_meas.inv.mul hG_meas.lintegral_kernel_prod_right'
  refine ⟨hL, ?_⟩
  rw [show (fun z : 𝓩 ↦ logMgfUnit (sibsonTiltedFst α (κ z)) W) = fun z ↦
      Real.log (∫⁻ y, ENNReal.ofReal (Real.exp (W y)) ∂(sibsonTiltedFst α (κ z))).toReal from
    funext fun z ↦ by
      rw [logMgfUnit_def, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Real.measurable_exp.comp hW).aestronglyMeasurable]]
  exact Real.measurable_log.comp hL.ennreal_toReal

private lemma logMgfUnit_sibsonTiltedFst_nonneg_and_le (P : Measure (𝒴 × 𝒳))
    [IsProbabilityMeasure P] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {γ_sq : 𝒴 → ℝ≥0} :
    0 ≤ logMgfUnit (sibsonTiltedFst α P) (fun y ↦ (γ_sq y : ℝ)) ∧
      logMgfUnit (sibsonTiltedFst α P) (fun y ↦ (γ_sq y : ℝ)) ≤
        ∫ y, Real.exp (γ_sq y : ℝ) ∂(sibsonTiltedFst α P) := by
  rw [logMgfUnit_def]; set Q := sibsonTiltedFst α P
  by_cases hZ0 : sibsonJointPartition α P = 0
  · simp [Q, sibsonTiltedFst_eq_zero_of_partition_eq_zero P hZ0]
  · have : IsProbabilityMeasure Q := isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
    by_cases hint : Integrable (fun y ↦ Real.exp (γ_sq y : ℝ)) Q
    · have h1_le : 1 ≤ ∫ y, Real.exp (γ_sq y : ℝ) ∂Q :=
        (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂Q).trans_le
          (integral_mono (integrable_const 1) hint fun y ↦ Real.one_le_exp (γ_sq y).coe_nonneg)
      exact ⟨Real.log_nonneg h1_le,
        (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h1_le)).trans (by linarith)⟩
    · simp [integral_undef hint]

private lemma integral_sqrt_mul_le {ν : Measure 𝓩} {U V : 𝓩 → ℝ}
    (hU_nn : ∀ z, 0 ≤ U z) (hV_nn : ∀ z, 0 ≤ V z) (hU : Integrable U ν) (hV : Integrable V ν) :
    Integrable (fun z ↦ √(U z * V z)) ν ∧
      ∫ z, √(U z * V z) ∂ν ≤ √((∫ z, U z ∂ν) * (∫ z, V z ∂ν)) := by
  have hU_mem : MemLp (fun z ↦ √(U z)) 2 ν := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hU.aestronglyMeasurable)).2
    (hU.congr (Filter.Eventually.of_forall fun z ↦ (Real.sq_sqrt (hU_nn z)).symm))
  have hV_mem : MemLp (fun z ↦ √(V z)) 2 ν := (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hV.aestronglyMeasurable)).2
    (hV.congr (Filter.Eventually.of_forall fun z ↦ (Real.sq_sqrt (hV_nn z)).symm))
  have hmul : (fun z ↦ √(U z * V z)) = fun z ↦ √(U z) * √(V z) :=
    funext fun z ↦ Real.sqrt_mul (hU_nn z) (V z)
  refine ⟨hmul ▸ hU_mem.integrable_mul hV_mem, Real.le_sqrt_of_sq_le ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hU_mem hV_mem
  simp_rw [Real.sq_sqrt (hU_nn _), Real.sq_sqrt (hV_nn _)] at hcs
  exact hmul ▸ hcs

/-- Dominating-measure density representation of $P_{Y^* \mid Z = z}$. -/
theorem cond_sibsonTiltedFst_ae_eq_withDensity_of_ac {μ : Measure Ω} [IsFiniteMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    {μY : Measure 𝒴} {μX : Measure 𝒳} [SigmaFinite μY] [SigmaFinite μX]
    (hac : ∀ᵐ z ∂(μ.map Z), condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z ≪ μY.prod μX)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ z ∂(μ.map Z),
      let Pz := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z
      let A : 𝒴 → ℝ≥0∞ := fun y ↦
        (∫⁻ x, Pz.rnDeriv (μY.prod μX) (y, x) ^ α *
          (condDistrib X Z μ z).rnDeriv μX x ^ (1 - α) ∂μX) ^ α⁻¹
      sibsonTiltedFst α Pz = μY.withDensity (fun y ↦ (∫⁻ y', A y' ∂μY)⁻¹ * A y) := by
  filter_upwards [hac, snd_condDistrib_prod_ae_eq (μ := μ) hY hX hZ] with z hz_ac hz_snd
  intro Pz A
  have hPsnd : Pz.snd = condDistrib X Z μ z :=
    (Kernel.snd_apply (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ) z).symm.trans hz_snd
  rw [sibsonTiltedFst_eq_withDensity_of_ac Pz hz_ac hα₀ hα₁,
    sibsonJointPartition_eq_of_ac Pz hz_ac hα₀ hα₁]
  simp only [hPsnd]; rfl

private lemma integral_cond_eq_compProd {α : Type*} [MeasurableSpace α] {μZ : Measure 𝓩}
    [IsProbabilityMeasure μZ] {η : Kernel 𝓩 α} [IsMarkovKernel η] {h : α → ℝ} (hh : Measurable h)
    (hh₀ : ∀ a, 0 ≤ h a) {g : 𝓩 → ℝ} (hg : Integrable g μZ) (hg₀ : ∀ z, 0 ≤ g z)
    (hae : (fun z ↦ ∫⁻ a, ENNReal.ofReal (h a) ∂(η z)) =ᵐ[μZ] fun z ↦ ENNReal.ofReal (g z)) :
    Integrable (fun za : 𝓩 × α ↦ h za.2) (μZ ⊗ₘ η) ∧
      ∫ z, g z ∂μZ = ∫ za, h za.2 ∂(μZ ⊗ₘ η) := by
  have hh_zyx : Measurable (fun za : 𝓩 × α ↦ ENNReal.ofReal (h za.2)) :=
    (hh.comp measurable_snd).ennreal_ofReal
  have hint : Integrable (fun za : 𝓩 × α ↦ h za.2) (μZ ⊗ₘ η) := by
    refine ⟨(hh.comp measurable_snd).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun za : 𝓩 × α ↦ ‖h za.2‖ₑ) =
        fun za ↦ ENNReal.ofReal (h za.2) from funext fun _ ↦ Real.eNorm_eq_ofReal (hh₀ _),
      Measure.lintegral_compProd hh_zyx, lintegral_congr_ae hae]
    exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm g) hg.hasFiniteIntegral
  refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg₀)
    (integral_nonneg fun _ ↦ hh₀ _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ hh₀ _),
    Measure.lintegral_compProd hh_zyx, lintegral_congr_ae hae]

private lemma minExpectedRiskReal_sub_expectedRisk_le_sibson {μ : Measure Ω}
    [IsProbabilityMeasure μ] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    {f : 𝒳 → 𝒴} (hf : Measurable f) (h_int_joint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ)
    {γ_sq : 𝒴 → ℝ≥0} (hγ : Measurable γ_sq) {σ_sq : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h_subG_X : ∀ᵐ z ∂(μ.map Z), ∀ y : 𝒴,
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (γ_sq y) (condDistrib X Z μ z))
    (h_subG_prod : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)))
    (h_subG_joint : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z))
    (hγ_exp : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (Real.exp (γ_sq y : ℝ))
        ∂(sibsonTiltedFst α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)) ∂(μ.map Z) ≠ ⊤)
    (hI_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤) :
    let κ := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
    minExpectedRisk l Y Z μ ≠ ⊤ ∧
      minExpectedRiskReal l Y Z μ - (expectedRisk l Y X f μ).toReal ≤
        √(2 * ((1 - α) * (σ_sq : ℝ) +
            α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)) ∂(μ.map Z)) /
          α * ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂(μ.map Z)) := by
  intro κ; let μZ := μ.map Z
  have : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let h : 𝒴 × 𝒳 → ℝ := fun yx ↦ l yx.1 (f yx.2)
  have hh_meas : Measurable h := hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hh_zyx : Measurable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ ENNReal.ofReal (h zyx.2)) :=
    (hh_meas.comp measurable_snd).ennreal_ofReal
  have hγR_meas : Measurable (fun y : 𝒴 ↦ (γ_sq y : ℝ)) := measurable_coe_nnreal_real.comp hγ
  have hI_meas := measurable_sibsonJointInfo_kernel κ hα₀ hα₁
  obtain ⟨hL_meas, hΦ_meas⟩ := measurable_exp_and_logMgf_sibsonTiltedFst_kernel κ α hγR_meas
  have hΦ_int : Integrable (fun z ↦
      logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ))) μZ := by
    refine (integrable_toReal_of_lintegral_ne_top hL_meas.aemeasurable hγ_exp).mono'
      hΦ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    obtain ⟨h0, hle⟩ := logMgfUnit_sibsonTiltedFst_nonneg_and_le (κ z) hα₀ hα₁ (γ_sq := γ_sq)
    rw [Real.norm_of_nonneg h0, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Real.measurable_exp.comp hγR_meas).aestronglyMeasurable]
    exact hle
  let U : 𝓩 → ℝ := fun z ↦ 2 * ((1 - α) * (σ_sq : ℝ) +
    α * logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)))
  let V : 𝓩 → ℝ := fun z ↦ (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal / α
  have hU_nn : ∀ z, 0 ≤ U z := fun z ↦ by
    have h0 := (logMgfUnit_sibsonTiltedFst_nonneg_and_le (κ z) hα₀ hα₁ (γ_sq := γ_sq)).1
    have h1α : 0 < 1 - α := sub_pos.2 hα₁
    dsimp only [U]; positivity
  obtain ⟨hW_int, hCS⟩ := integral_sqrt_mul_le hU_nn
    (fun _ ↦ div_nonneg ENNReal.toReal_nonneg hα₀.le)
    (((integrable_const ((1 - α) * (σ_sq : ℝ))).add (hΦ_int.const_mul α)).const_mul 2)
    ((integrable_toReal_of_lintegral_ne_top hI_meas.aemeasurable hI_fin).div_const α)
  let a_fn : 𝓩 → ℝ := fun z ↦ ∫ yx, h yx ∂(κ z)
  let b_fn : 𝓩 → ℝ := fun z ↦ ∫ yx, h yx ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
  let Rprod := condDistrib Y Z μ ×ₖ condDistrib X Z μ
  have hb_meas : Measurable b_fn := by
    rw [show b_fn = fun z ↦ (∫⁻ yx, ENNReal.ofReal (h yx) ∂(Rprod z)).toReal from
      funext fun z ↦ by
        rw [show Rprod z = (condDistrib Y Z μ z).prod (condDistrib X Z μ z) from
          Kernel.prod_apply ..]
        exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _)
          hh_meas.aestronglyMeasurable]
    exact hh_zyx.lintegral_kernel_prod_right'.ennreal_toReal
  have h_disint : ∫⁻ z, ∫⁻ yx, ENNReal.ofReal (h yx) ∂(κ z) ∂μZ = expectedRisk l Y X f μ := by
    rw [expectedRisk_def, ← lintegral_map hh_zyx (hZ.prodMk (hY.prodMk hX)),
      ← compProd_map_condDistrib hZ.aemeasurable (hY.prodMk hX).aemeasurable,
      Measure.lintegral_compProd hh_zyx]
  have ha_int : Integrable a_fn μZ :=
    (integrable_toReal_of_lintegral_ne_top hh_zyx.lintegral_kernel_prod_right'.aemeasurable
      (h_disint ▸ expectedRisk_ne_top h_int_joint)).congr (Filter.Eventually.of_forall fun z ↦
        (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _)
          hh_meas.aestronglyMeasurable).symm)
  have hγ_int_ae : ∀ᵐ z ∂μZ,
      Integrable (fun y ↦ Real.exp (γ_sq y : ℝ)) (sibsonTiltedFst α (κ z)) :=
    (ae_lt_top hL_meas hγ_exp).mono fun z hz ↦
      ⟨(Real.measurable_exp.comp hγR_meas).aestronglyMeasurable, by
        change ∫⁻ y, ‖Real.exp (γ_sq y : ℝ)‖ₑ ∂(sibsonTiltedFst α (κ z)) < ⊤
        simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hz⟩
  have h_pt_bound : ∀ᵐ z ∂μZ, |a_fn z - b_fn z| ≤ √(U z * V z) := by
    filter_upwards [fst_condDistrib_prod_ae_eq (μ := μ) hY hX hZ,
      snd_condDistrib_prod_ae_eq (μ := μ) hY hX hZ,
      (ae_lt_top hI_meas hI_fin).mono fun z hz h0 ↦
        hz.ne (sibsonJointInfo_eq_top_of_partition_eq_zero (κ z) hα₀ hα₁ h0),
      h_subG_X, h_subG_prod, h_subG_joint, hγ_int_ae] with
      z hfst hsnd hZ0 hX_z hprod_z hjoint_z hγ_z
    have hfst' : (κ z).fst = condDistrib Y Z μ z := (Kernel.fst_apply κ z).symm.trans hfst
    have hsnd' : (κ z).snd = condDistrib X Z μ z := (Kernel.snd_apply κ z).symm.trans hsnd
    rw [show b_fn z = ∫ yx, h yx ∂((κ z).fst.prod (κ z).snd) by dsimp [b_fn]; rw [hfst', hsnd']]
    exact sibson_decoupling_bound (κ z) hα₀ hα₁ hZ0 hh_meas hγ
      (fun y ↦ hsnd'.symm ▸ hX_z y) (hfst' ▸ hsnd' ▸ hprod_z) hjoint_z hγ_z
  have hb_int : Integrable b_fn μZ :=
    (ha_int.add hW_int).mono' hb_meas.aestronglyMeasurable <| h_pt_bound.mono fun z hz ↦ by
      have hle : b_fn z ≤ a_fn z + √(U z * V z) := by
        linarith [abs_sub_comm (a_fn z) (b_fn z) ▸ le_abs_self (b_fn z - a_fn z)]
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hl₀ _ _)]
  obtain ⟨h_int_condIndep, hb_eval⟩ := integral_cond_eq_compProd hh_meas (fun _ ↦ hl₀ _ _)
    hb_int (fun _ ↦ integral_nonneg fun _ ↦ hl₀ _ _) <| h_subG_prod.mono fun z hz ↦ by
      change ∫⁻ yx, ENNReal.ofReal (h yx) ∂(Rprod z) = _
      rw [Kernel.prod_apply]; exact (ofReal_integral_eq_lintegral_ofReal hz.integrable
        (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _)).symm
  have ha_eval : ∫ z, a_fn z ∂μZ = ∫ ω, l (Y ω) (f (X ω)) ∂μ := by
    have ha_ofReal : ENNReal.ofReal (∫ z, a_fn z ∂μZ) = expectedRisk l Y X f μ := by
      rw [ofReal_integral_eq_lintegral_ofReal ha_int
        (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hl₀ _ _), ← h_disint]
      exact lintegral_congr_ae (h_subG_joint.mono fun _ hz ↦
        ofReal_integral_eq_lintegral_ofReal hz.integrable
          (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _))
    rw [expectedRisk_eq_ofReal_integral hl₀ h_int_joint] at ha_ofReal
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hl₀ _ _)
      (integral_nonneg fun _ ↦ hl₀ _ _)).mp ha_ofReal
  have hRHS_eq : √((∫ z, U z ∂μZ) * (∫ z, V z ∂μZ)) =
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)) ∂μZ) / α *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ) := by
    congr 1; dsimp only [U, V]
    rw [integral_const_mul, integral_add (integrable_const _) (hΦ_int.const_mul α),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_div]; ring
  have hdiff_bound : |∫ ω, l (Y ω) (f (X ω)) ∂μ -
      ∫ zyx, l zyx.2.1 (f zyx.2.2) ∂(μZ ⊗ₘ Rprod)| ≤
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)) ∂μZ) / α *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ) := by
    rw [← ha_eval, ← hb_eval, ← integral_sub ha_int hb_int, ← hRHS_eq]
    have hnorm : |∫ z, (a_fn z - b_fn z) ∂μZ| ≤ ∫ z, |a_fn z - b_fn z| ∂μZ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ a_fn z - b_fn z)
    exact (hnorm.trans (integral_mono_ae (ha_int.sub hb_int).norm hW_int h_pt_bound)).trans hCS
  refine ⟨minExpectedRisk_ne_top_of_integrable_condIndep (X := X) hY hZ hl hf h_int_condIndep, ?_⟩
  have hTI1 := minExpectedRiskReal_le_integral_condIndep (X := X) hY hZ hl hl₀ hf h_int_condIndep
  rw [toReal_expectedRisk_eq_integral hl₀ h_int_joint]
  linarith [abs_sub_comm (∫ ω, l (Y ω) (f (X ω)) ∂μ)
    (∫ zyx, l zyx.2.1 (f zyx.2.2) ∂(μZ ⊗ₘ Rprod)) ▸
    le_abs_self (∫ zyx, l zyx.2.1 (f zyx.2.2) ∂(μZ ⊗ₘ Rprod) - ∫ ω, l (Y ω) (f (X ω)) ∂μ)]

/-- Absolute excess minimum risk bound in terms of conditional Sibson mutual information along a
Markov chain $Y \to X \to Z$. -/
theorem abs_excessMinRisk_le_sibson [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f)
    (h_int_joint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ)
    {γ_sq : 𝒴 → ℝ≥0} (hγ : Measurable γ_sq) {σ_sq : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h_subG_X : ∀ᵐ z ∂(μ.map Z), ∀ y : 𝒴,
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (γ_sq y) (condDistrib X Z μ z))
    (h_subG_prod : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)))
    (h_subG_joint : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z))
    (hγ_exp : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (Real.exp (γ_sq y : ℝ))
        ∂(sibsonTiltedFst α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)) ∂(μ.map Z) ≠ ⊤)
    (hI_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤) :
    let κ := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
    |excessMinRisk l Y X Z μ| ≤
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)) ∂(μ.map Z)) / α *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂(μ.map Z)) := by
  intro κ
  obtain ⟨hZ_fin, hle⟩ := minExpectedRiskReal_sub_expectedRisk_le_sibson
    hY hX hZ hl hl₀ hf.measurable h_int_joint hγ hα₀ hα₁
    h_subG_X h_subG_prod h_subG_joint hγ_exp hI_fin
  rw [abs_of_nonneg (excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin),
    excessMinRisk_def, minExpectedRiskReal_def (X := X), ← hf.expectedRisk_eq]
  exact hle

/-- Sibson mutual information upper bound on $L_l^*(Y \mid Z) - L_l^*(Y \mid X)$ along
$Y \to X \to Z$. -/
theorem excessMinRisk_le_sibson [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f)
    (h_int_joint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ)
    {γ_sq : 𝒴 → ℝ≥0} (hγ : Measurable γ_sq) {σ_sq : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h_subG_X : ∀ᵐ z ∂(μ.map Z), ∀ y : 𝒴,
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (γ_sq y) (condDistrib X Z μ z))
    (h_subG_prod : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)))
    (h_subG_joint : ∀ᵐ z ∂(μ.map Z),
      IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z))
    (hγ_exp : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (Real.exp (γ_sq y : ℝ))
        ∂(sibsonTiltedFst α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)) ∂(μ.map Z) ≠ ⊤)
    (hI_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤) :
    let κ := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
    excessMinRisk l Y X Z μ ≤
      √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun y ↦ (γ_sq y : ℝ)) ∂(μ.map Z)) / α *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂(μ.map Z)) :=
  (le_abs_self _).trans (abs_excessMinRisk_le_sibson hY hX hZ hl hl₀ hmarkov hf h_int_joint hγ
    hα₀ hα₁ h_subG_X h_subG_prod h_subG_joint hγ_exp hI_fin)

/-- Absolute excess minimum risk bound for bounded non-negative loss $0 \le l(y, y') \le M$. -/
theorem abs_excessMinRisk_le_sibson_of_bounded [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {l : 𝒴 → 𝒴 → ℝ} {M : ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hlM : ∀ y y', l y y' ≤ M) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hI_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤) :
    |excessMinRisk l Y X Z μ| ≤
      (M / √2) * √(((4 - 3 * α) / α) *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α)
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)).toReal ∂(μ.map Z)) := by
  have hM : 0 ≤ M := let ⟨y₀⟩ := ‹Nonempty 𝒴›; (hl₀ y₀ y₀).trans (hlM y₀ y₀)
  let κ := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ; let μZ := μ.map Z
  have : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let σ_sq : ℝ≥0 := ⟨M ^ 2, sq_nonneg M⟩; let γ₀ : ℝ≥0 := ⟨M ^ 2 / 4, by positivity⟩
  have hZ0_ae : ∀ᵐ z ∂μZ, sibsonJointPartition α (κ z) ≠ 0 :=
    (ae_lt_top (measurable_sibsonJointInfo_kernel κ hα₀ hα₁) hI_fin).mono fun z hz h0 ↦
      hz.ne (sibsonJointInfo_eq_top_of_partition_eq_zero (κ z) hα₀ hα₁ h0)
  have hγ_exp : ∫⁻ z, ∫⁻ _y, ENNReal.ofReal (Real.exp (γ₀ : ℝ))
      ∂(sibsonTiltedFst α (κ z)) ∂μZ ≠ ⊤ := by
    have hle : ∀ z : 𝓩, ∫⁻ _y, ENNReal.ofReal (Real.exp (γ₀ : ℝ)) ∂(sibsonTiltedFst α (κ z)) ≤
        ENNReal.ofReal (Real.exp (γ₀ : ℝ)) := fun z ↦ by
      by_cases hZ0 : sibsonJointPartition α (κ z) = 0
      · simp [sibsonTiltedFst_eq_zero_of_partition_eq_zero (κ z) hZ0]
      · have := isProbabilityMeasure_sibsonTiltedFst (κ z) hα₀ hα₁ hZ0; simp
    have h_univ : ∫⁻ _z : 𝓩, ENNReal.ofReal (Real.exp (γ₀ : ℝ)) ∂μZ =
        ENNReal.ofReal (Real.exp (γ₀ : ℝ)) := by simp
    exact ne_of_lt (lt_of_le_of_lt ((lintegral_mono hle).trans_eq h_univ) ENNReal.ofReal_lt_top)
  let B := (M / √2) * √(((4 - 3 * α) / α) *
    ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ)
  have hΦ_eval :
      ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun _ ↦ (γ₀ : ℝ)) ∂μZ = M ^ 2 / 4 := by
    rw [integral_congr_ae (hZ0_ae.mono fun z hZ0 ↦ by
      have := isProbabilityMeasure_sibsonTiltedFst (κ z) hα₀ hα₁ hZ0
      exact logMgfUnit_const _ _), integral_const, probReal_univ, one_smul]; rfl
  have h_int_f : ∀ (f : 𝒳 → 𝒴), Measurable f → Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ :=
    fun f hf ↦ (integrable_const M).mono'
      (hl.comp (hY.prodMk (hf.comp hX))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hl₀ _ _)]; exact hlM _ _)
  have h_for_f : ∀ (f : 𝒳 → 𝒴), Measurable f → minExpectedRisk l Y Z μ ≠ ⊤ ∧
      minExpectedRiskReal l Y Z μ - B ≤ (expectedRisk l Y X f μ).toReal := fun f hf ↦ by
    have h_subG_bnd : ∀ (ν : Measure (𝒴 × 𝒳)) [IsProbabilityMeasure ν],
        IsCenteredSubgaussian (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2)) (σ_sq / 4) ν := fun ν _ ↦ by
      rw [show σ_sq / 4 = γ₀ from by ext; rfl]
      exact isCenteredSubgaussian_of_mem_Icc hM
        (hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ⟨hl₀ _ _, hlM _ _⟩)
    obtain ⟨hZ_fin, hle⟩ := minExpectedRiskReal_sub_expectedRisk_le_sibson
      hY hX hZ hl hl₀ hf (h_int_f f hf) measurable_const hα₀ hα₁
      (Filter.Eventually.of_forall fun _ y ↦ isCenteredSubgaussian_of_mem_Icc hM
        (hl.comp (measurable_const.prodMk hf)).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ ⟨hl₀ y (f x), hlM y (f x)⟩))
      (Filter.Eventually.of_forall fun _ ↦ h_subG_bnd _)
      (Filter.Eventually.of_forall fun _ ↦ h_subG_bnd _) hγ_exp hI_fin
    have hRHS_B : √(2 * ((1 - α) * (σ_sq : ℝ) +
          α * ∫ z, logMgfUnit (sibsonTiltedFst α (κ z)) (fun _ ↦ (γ₀ : ℝ)) ∂μZ) / α *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ) = B := by
      rw [hΦ_eval]
      have hinside : 2 * ((1 - α) * (σ_sq : ℝ) + α * (M ^ 2 / 4)) / α *
          ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ =
          (M / √2) ^ 2 * (((4 - 3 * α) / α) *
            ∫ z, (sibsonJointInfo (ENNReal.ofReal α) (κ z)).toReal ∂μZ) := by
        change 2 * ((1 - α) * M ^ 2 + α * (M ^ 2 / 4)) / α * _ = _
        rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hα₀.ne']; ring
      rw [hinside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hRHS_B] at hle; exact ⟨hZ_fin, by linarith⟩
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  have hZ_fin := (h_for_f (fun _ ↦ y₀) measurable_const).1
  rw [abs_of_nonneg (excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin), excessMinRisk_def]
  by_cases hlow : minExpectedRiskReal l Y Z μ - B ≤ 0
  · linarith [minExpectedRiskReal_nonneg l Y X μ]
  · push Not at hlow
    have hX_fin :=
      ne_top_of_le_ne_top hZ_fin (minExpectedRisk_le_of_condIndepFun hY hX hZ hl hmarkov)
    have htoReal := (ENNReal.ofReal_le_iff_le_toReal hX_fin).mp <|
      minExpectedRisk_def l Y X μ ▸ le_iInf₂ fun f hf ↦
        (ENNReal.ofReal_le_iff_le_toReal (expectedRisk_ne_top (h_int_f f hf))).mpr
          (h_for_f f hf).2
    rw [← minExpectedRiskReal_def] at htoReal; linarith

/-- Bounded-loss excess minimum risk inequality via conditional Sibson mutual information. -/
theorem excessMinRisk_le_sibson_of_bounded [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {l : 𝒴 → 𝒴 → ℝ} {M : ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hlM : ∀ y y', l y y' ≤ M) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hI_fin : ∫⁻ z, sibsonJointInfo (ENNReal.ofReal α)
        (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      (M / √2) * √(((4 - 3 * α) / α) *
        ∫ z, (sibsonJointInfo (ENNReal.ofReal α)
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)).toReal ∂(μ.map Z)) :=
  (le_abs_self _).trans
    (abs_excessMinRisk_le_sibson_of_bounded hY hX hZ hl hl₀ hlM hmarkov hα₀ hα₁ hI_fin)

end ExcessMinimumRiskBounds

end Papers.arxiv_2505_24117
