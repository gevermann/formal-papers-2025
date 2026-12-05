module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.HolderDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hölder-Type Inequalities for General Measurable Functions

Extension of `IsHolderDensityConst` from nonnegative functions to general measurable functions
$g : E \to \mathbb{R}$ on probability spaces, via normalized restriction to $\{x : 0 \le g(x)\}$,
including qualitative $L^\beta$-characterizations, repaired quantitative bounds with the
$\mu\{g \ge 0\}^{\alpha - 1}$ scaling factor, and a compiling counterexample to the printed
unscaled lower bound in equation `(6.3)` of `arXiv:2510.26002v1`.

## Main declarations

* `Papers.arxiv_2510_26002.IsHolderDensityConst.nonneg_of_measure_nonneg_ne_zero`:
  nonnegativity of admissible constants when $\mu\{0 \le g\} \ne 0$.
* `Papers.arxiv_2510_26002.exists_isHolderDensityConst_iff_memLp_posPart`,
  `Papers.arxiv_2510_26002.exists_nonneg_isHolderDensityConst_iff_memLp_posPart`:
  qualitative $L^\beta$-characterization for general measurable $g$.
* `Papers.arxiv_2510_26002.sInf_isHolderDensityConst_bounds_posPart`: repaired two-sided
  bounds on $\inf K$ with $\mu\{0 \le g\}^{\alpha - 1}$ factor.
* `Papers.arxiv_2510_26002.counterexample_cor62_printed_lower_bound`: concrete counterexample
  on $([0, 1], \mathrm{Leb}|_{[0, 1]})$ at $\alpha = 2$ to the unscaled lower bound in `(6.3)`.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 6 (Corollary 6.2 and equation `(6.3)`).

## Formalization Notes

* In Corollary 6.2, equation `(6.3)` of `arXiv:2510.26002v1`, rescaling a density supported on
  $A = \{x : g(x) \ge 0\}$ via $h = \mu(A) f$ into a probability density with respect to
  $\mu_A = \mu(A)^{-1} \mu|_A$ introduces $\mu(A)^{1 - \alpha}$ in $\int f^\alpha\,d\mu =
  \mu(A)^{1 - \alpha} \int h^\alpha\,d\mu_A$. Applying Proposition 6.1 to $(g_+, \mu_A)$
  yields the factor $\mu\{g \ge 0\}^{\alpha - 1}$ in the lower bound:
  $(e \alpha)^{-1} \mu(A)^{\alpha - 1} (\mu(A)^{-1} \int_A g^\beta\,d\mu)^{1/\beta} \le
  K_{\mathrm{opt}} \le \|g_+\|_\beta \le (\mu(A)^{-1} \int_A g^\beta\,d\mu)^{1/\beta}$. Both the
  repaired lower bound and a concrete counterexample to the printed unscaled bound are formalized.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

section HolderDensityGeneral

variable {E : Type*} [MeasurableSpace E]

private lemma isProbabilityMeasure_inv_smul_restrict {μ : Measure E} {A : Set E}
    (hA : μ A ≠ 0) (hA_top : μ A ≠ ∞) : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) :=
  ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hA hA_top]⟩

/-- On a probability space, if $\mu\{x : 0 \le g(x)\} \ne 0$, any admissible Hölder-density
constant $K$ for $g$ satisfies $0 \le K$. -/
theorem IsHolderDensityConst.nonneg_of_measure_nonneg_ne_zero {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hA : μ {x | 0 ≤ g x} ≠ 0) {K : ℝ} (hK : IsHolderDensityConst α μ g K) : 0 ≤ K := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let A : Set E := {x | 0 ≤ g x}
  have hA_null : NullMeasurableSet A μ := nullMeasurableSet_le aemeasurable_const hg_meas
  have hA_top : μ A ≠ ∞ := measure_ne_top μ A
  have hm_pos : 0 < μ.real A := ENNReal.toReal_pos hA hA_top
  let fA : E → ℝ := A.indicator fun _ ↦ (μ.real A)⁻¹
  have hfA_meas : AEMeasurable fA μ := aemeasurable_const.indicator₀ hA_null
  have hfA_nn : ∀ x : E, 0 ≤ fA x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) x
  have hfA_prob : IsProbDensity μ fA := isProbDensity_iff.mpr
    ⟨hfA_meas, Filter.Eventually.of_forall hfA_nn,
      (integrable_const (μ.real A)⁻¹).indicator₀ hA_null, by
      rw [integral_indicator₀ hA_null, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hm_pos.ne']⟩
  have hfAg_nn : ∀ x : E, 0 ≤ fA x * g x := fun x ↦ by
    by_cases hx : x ∈ A
    · exact mul_nonneg (hfA_nn x) hx
    · dsimp only [fA]; rw [Set.indicator_of_notMem hx, zero_mul]
  have hineq := (isHolderDensityConst_def α μ g K).mp hK fA hfA_prob
    (hasERealIntegral_of_ae_nonneg (hfA_meas.mul hg_meas) (Filter.Eventually.of_forall hfAg_nn))
  have hlhs : (0 : EReal) ≤ erealIntegral (fun x ↦ fA x * g x) μ := by
    rw [erealIntegral_of_ae_nonneg (Filter.Eventually.of_forall hfAg_nn)]
    exact EReal.coe_ennreal_nonneg _
  have hrhs_pos : (0 : ℝ) < (μ.real A) ^ (1 - α) := Real.rpow_pos_of_pos hm_pos _
  have hae_eq : (fun x ↦ ENNReal.ofReal (fA x ^ α)) =
      A.indicator fun _ ↦ ENNReal.ofReal ((μ.real A)⁻¹ ^ α) := by
    ext x; by_cases hx : x ∈ A <;> simp [fA, hx, Real.zero_rpow hα0.ne']
  have hrhs_eq : (∫⁻ x, ENNReal.ofReal (fA x ^ α) ∂μ) = ENNReal.ofReal ((μ.real A) ^ (1 - α)) := by
    rw [hae_eq, lintegral_indicator_const₀ hA_null, ← ENNReal.ofReal_toReal hA_top,
      ← measureReal_def, ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hm_pos.le) _),
      Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
    congr 1; rw [show 1 - α = 1 + (-α) by ring, Real.rpow_add hm_pos, Real.rpow_one, mul_comm]
  rw [hrhs_eq, EReal.coe_ennreal_ofReal, max_eq_left hrhs_pos.le, ← EReal.coe_mul] at hineq
  exact nonneg_of_mul_nonneg_left (EReal.coe_nonneg.mp (hlhs.trans hineq)) hrhs_pos

private lemma isHolderDensityConst_smul_restrict_nonnegSet {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hA : μ {x | 0 ≤ g x} ≠ 0) {K : ℝ} (hK : IsHolderDensityConst α μ g K) :
    IsHolderDensityConst α ((μ {x | 0 ≤ g x})⁻¹ • μ.restrict {x | 0 ≤ g x})
      (fun x ↦ max (g x) 0) (K * (μ.real {x | 0 ≤ g x}) ^ (1 - α)) := by
  let A : Set E := {x | 0 ≤ g x}
  let μA : Measure E := (μ A)⁻¹ • μ.restrict A
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hK_nn : 0 ≤ K := hK.nonneg_of_measure_nonneg_ne_zero hα hg_meas hA
  have hA_null : NullMeasurableSet A μ := nullMeasurableSet_le aemeasurable_const hg_meas
  have hA_top : μ A ≠ ∞ := measure_ne_top μ A
  have hm_pos : 0 < μ.real A := ENNReal.toReal_pos hA hA_top
  have hm_inv_enn : ENNReal.ofReal (μ.real A)⁻¹ = (μ A)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hm_pos, measureReal_def, ENNReal.ofReal_toReal hA_top]
  rw [isHolderDensityConst_def]
  intro h hh _
  let h0 : E → ℝ := fun x ↦ max (h x) 0
  have hh0_ae : h0 =ᵐ[μA] h := hh.ae_nonneg.mono fun _ hx ↦ max_eq_left hx
  have hh0_meas_r : AEMeasurable h0 (μ.restrict A) := by
    rw [show μ.restrict A = μ A • μA by
      dsimp only [μA]; rw [smul_smul, ENNReal.mul_inv_cancel hA hA_top, one_smul]]
    exact (hh.aemeasurable.max aemeasurable_const).smul_measure _
  let f : E → ℝ := A.indicator fun x ↦ (μ.real A)⁻¹ * h0 x
  have hf_meas : AEMeasurable f μ :=
    (aemeasurable_indicator_iff₀ hA_null).mpr (hh0_meas_r.const_mul _)
  have hf_nn : ∀ x : E, 0 ≤ f x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hm_pos.le) (le_max_right _ _)) x
  have hf_lint : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = 1 := by
    have heq : (fun x ↦ ENNReal.ofReal (f x)) =
        A.indicator fun x ↦ (μ A)⁻¹ * ENNReal.ofReal (h0 x) := by
      ext x; by_cases hx : x ∈ A <;>
        simp [f, hx, ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), hm_inv_enn]
    rw [heq, lintegral_indicator₀ hA_null, lintegral_const_mul'' _ hh0_meas_r.ennreal_ofReal,
      ← smul_eq_mul, ← lintegral_smul_measure,
      lintegral_congr_ae (hh0_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
      ← ofReal_integral_eq_lintegral_ofReal hh.integrable hh.ae_nonneg, hh.integral_eq_one,
      ENNReal.ofReal_one]
  have hf_int : Integrable f μ := ⟨hf_meas.aestronglyMeasurable, by
    have heq : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x)]
    simp_rw [HasFiniteIntegral, heq, hf_lint]; exact ENNReal.one_lt_top⟩
  have hf_prob : IsProbDensity μ f := isProbDensity_iff.mpr
    ⟨hf_meas, Filter.Eventually.of_forall hf_nn, hf_int, by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
        hf_meas.aestronglyMeasurable, hf_lint, ENNReal.toReal_one]⟩
  have hfg_nn : ∀ x : E, 0 ≤ f x * g x := fun x ↦ by
    by_cases hx : x ∈ A
    · exact mul_nonneg (hf_nn x) hx
    · dsimp only [f]; rw [Set.indicator_of_notMem hx, zero_mul]
  have hineq_f := (isHolderDensityConst_def α μ g K).mp hK f hf_prob
    (hasERealIntegral_of_ae_nonneg (hf_meas.mul hg_meas) (Filter.Eventually.of_forall hfg_nn))
  have hlhs_f : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (h x * max (g x) 0) ∂μA := by
    have heq1 : (fun x ↦ ENNReal.ofReal (f x * g x)) =
        A.indicator fun x ↦ (μ A)⁻¹ * ENNReal.ofReal (h0 x * max (g x) 0) := by
      ext x; by_cases hx : x ∈ A
      · have hgx : 0 ≤ g x := hx; dsimp only [f]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, max_eq_left hgx, mul_assoc,
          ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), hm_inv_enn]
      · simp [f, hx]
    have hgpos_r : AEMeasurable (fun x ↦ max (g x) 0) (μ.restrict A) :=
      (hg_meas.max aemeasurable_const).restrict
    rw [heq1, lintegral_indicator₀ hA_null,
      lintegral_const_mul'' _ (f := fun x ↦ ENNReal.ofReal (h0 x * max (g x) 0))
        (hh0_meas_r.mul hgpos_r).ennreal_ofReal, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_congr_ae (hh0_ae.mono fun _ hx ↦ congrArg
      (fun t ↦ ENNReal.ofReal (t * max (g _) 0)) hx)
  have hrhs_f : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) =
      ENNReal.ofReal ((μ.real A) ^ (1 - α)) * ∫⁻ x, ENNReal.ofReal (h x ^ α) ∂μA := by
    have heq2 : (fun x ↦ ENNReal.ofReal (f x ^ α)) =
        A.indicator fun x ↦ ENNReal.ofReal ((μ.real A) ^ (1 - α)) *
          ((μ A)⁻¹ * ENNReal.ofReal (h0 x ^ α)) := by
      ext x; by_cases hx : x ∈ A
      · dsimp only [f]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (le_max_right _ _)]
        have h_pow : (μ.real A)⁻¹ ^ α = (μ.real A) ^ (1 - α) * (μ.real A)⁻¹ := by
          rw [Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg_one,
            ← Real.rpow_add hm_pos]; congr 1; ring
        rw [h_pow, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _),
          ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), hm_inv_enn]
      · simp [f, hx, Real.zero_rpow hα0.ne']
    rw [heq2, lintegral_indicator₀ hA_null,
      lintegral_const_mul'' _ (f := fun x ↦ (μ A)⁻¹ * ENNReal.ofReal (h0 x ^ α))
        ((hh0_meas_r.pow_const α).ennreal_ofReal.const_mul _),
      lintegral_const_mul'' _ (f := fun x ↦ ENNReal.ofReal (h0 x ^ α))
        (hh0_meas_r.pow_const α).ennreal_ofReal]
    congr 1; rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_congr_ae
      (hh0_ae.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (t ^ α)) hx)
  rw [erealIntegral_of_ae_nonneg (hh.ae_nonneg.mono fun _ hhx ↦ mul_nonneg hhx (le_max_right _ _))]
  rw [erealIntegral_of_ae_nonneg (Filter.Eventually.of_forall hfg_nn), hlhs_f, hrhs_f,
    show (K : EReal) = (ENNReal.ofReal K : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hK_nn],
    ← EReal.coe_ennreal_mul, ← mul_assoc] at hineq_f
  rwa [show ((K * (μ.real A) ^ (1 - α) : ℝ) : EReal) =
      ((ENNReal.ofReal K * ENNReal.ofReal ((μ.real A) ^ (1 - α)) : ℝ≥0∞) : EReal) by
    rw [← ENNReal.ofReal_mul hK_nn, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hK_nn (Real.rpow_nonneg hm_pos.le _))], ← EReal.coe_ennreal_mul]

/-- **Qualitative characterization for general measurable $g$ with $\mu\{g \ge 0\} \ne 0$**:
on a probability space, for $1 < \alpha$ and a $\mu$-measurable function $g$ with
$\mu\{x : 0 \le g(x)\} \ne 0$, an admissible Hölder-density constant exists iff
$g_+ \in L^\beta(\mu)$. -/
theorem exists_isHolderDensityConst_iff_memLp_posPart {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hA : μ {x | 0 ≤ g x} ≠ 0) :
    (∃ K : ℝ, IsHolderDensityConst α μ g K) ↔
      MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun hg ↦ ⟨_, isHolderDensityConst_toReal_eLpNorm_posPart hα hg⟩⟩
  let A : Set E := {x | 0 ≤ g x}
  let μA : Measure E := (μ A)⁻¹ • μ.restrict A
  have hprob_μA := isProbabilityMeasure_inv_smul_restrict hA (measure_ne_top μ A)
  have hgpos_meas_μA : AEMeasurable (fun x ↦ max (g x) 0) μA :=
    ((hg_meas.max aemeasurable_const).restrict).smul_measure _
  have hlp_μA := (memLp_and_le_of_isHolderDensityConst_of_ae_nonneg hα hgpos_meas_μA
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    (isHolderDensityConst_smul_restrict_nonnegSet hα hg_meas hA hK)).1
  have heq_μr : μ.restrict A = μ A • μA := by
    dsimp only [μA]; rw [smul_smul, ENNReal.mul_inv_cancel hA (measure_ne_top μ A), one_smul]
  have hind_eq : A.indicator (fun x ↦ max (g x) 0) = fun x ↦ max (g x) 0 := by
    ext x; by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, max_eq_right (not_le.mp hx).le]
  rw [← hind_eq, memLp_indicator_iff_restrict (nullMeasurableSet_le aemeasurable_const hg_meas),
    heq_μr]
  exact hlp_μA.smul_measure (measure_ne_top μ A)

/-- **Unconditional nonnegative-constant characterization**: without assuming
$\mu\{g \ge 0\} \ne 0$, there exists $K \ge 0$ admissible for $g$ iff $g_+ \in L^\beta(\mu)$. -/
theorem exists_nonneg_isHolderDensityConst_iff_memLp_posPart {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    (∃ K : ℝ, 0 ≤ K ∧ IsHolderDensityConst α μ g K) ↔
      MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
  by_cases hA : μ {x | 0 ≤ g x} = 0
  · have hae_zero : (fun x ↦ max (g x) 0) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hA
      dsimp only [Pi.zero_apply] at hx; change 0 ≤ g x
      by_contra hlt; push Not at hlt; exact hx (max_eq_right hlt.le)
    have hlp : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ :=
      (memLp_congr_ae hae_zero).mpr MemLp.zero
    refine ⟨fun _ ↦ hlp, fun _ ↦ ⟨0, le_rfl, ?_⟩⟩
    have hnorm0 : (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal = 0 := by
      rw [eLpNorm_congr_ae hae_zero, eLpNorm_zero, ENNReal.toReal_zero]
    rw [← hnorm0]; exact isHolderDensityConst_toReal_eLpNorm_posPart hα hlp
  · exact ⟨fun ⟨K, _, hK⟩ ↦
        (exists_isHolderDensityConst_iff_memLp_posPart hα hg_meas hA).mp ⟨K, hK⟩,
      fun hg ↦ ⟨_, ENNReal.toReal_nonneg, isHolderDensityConst_toReal_eLpNorm_posPart hα hg⟩⟩

/-- **Sharp quantitative optimal-constant bounds for general measurable $g$**:
when $\mu\{g \ge 0\} \ne 0$ and $g_+ \in L^\beta(\mu)$, the set of admissible constants $K$ is
nonempty and bounded below, and its infimum satisfies the repaired lower bound with factor
$\mu\{g \ge 0\}^{\alpha - 1}$ together with the upper bounds $\|g_+\|_\beta$ and
$(\mu\{g \ge 0\}^{-1} \int_{g \ge 0} g^\beta\,d\mu)^{1/\beta}$. -/
theorem sInf_isHolderDensityConst_bounds_posPart {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hA : μ {x | 0 ≤ g x} ≠ 0)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    {K : ℝ | IsHolderDensityConst α μ g K}.Nonempty ∧
      BddBelow {K : ℝ | IsHolderDensityConst α μ g K} ∧
      (Real.exp 1 * α)⁻¹ * (μ.real {x | 0 ≤ g x}) ^ (α - 1) *
          ((μ.real {x | 0 ≤ g x})⁻¹ * ∫ x in {x | 0 ≤ g x}, g x ^ renyiConj α ∂μ) ^
            (renyiConj α)⁻¹ ≤
        sInf {K : ℝ | IsHolderDensityConst α μ g K} ∧
      sInf {K : ℝ | IsHolderDensityConst α μ g K} ≤
        (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal ∧
      (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal ≤
        ((μ.real {x | 0 ≤ g x})⁻¹ * ∫ x in {x | 0 ≤ g x}, g x ^ renyiConj α ∂μ) ^
          (renyiConj α)⁻¹ := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  let A : Set E := {x | 0 ≤ g x}
  have hA_null : NullMeasurableSet A μ := nullMeasurableSet_le aemeasurable_const hg_meas
  have hA_top : μ A ≠ ∞ := measure_ne_top μ A
  have hm_pos : 0 < μ.real A := ENNReal.toReal_pos hA hA_top
  have hm_le_one : μ.real A ≤ 1 := by
    rw [measureReal_def]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := A))
  have hmem_upper := isHolderDensityConst_toReal_eLpNorm_posPart hα hg
  have hne : {K : ℝ | IsHolderDensityConst α μ g K}.Nonempty := ⟨_, hmem_upper⟩
  have hgpos_rpow_int := integrable_rpow_of_ae_nonneg_memLp hβ
    (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hg
  have h_int_A : ∫ x in A, g x ^ renyiConj α ∂μ = ∫ x, max (g x) 0 ^ renyiConj α ∂μ := by
    rw [← integral_indicator₀ hA_null]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ A
    · have hgx : 0 ≤ g x := hx; rw [Set.indicator_of_mem hx, max_eq_left hgx]
    · rw [Set.indicator_of_notMem hx, max_eq_right (not_le.mp hx).le, Real.zero_rpow hβ.ne']
  have h_int_nn : 0 ≤ ∫ x in A, g x ^ renyiConj α ∂μ :=
    h_int_A ▸ integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have h_norm_eq : (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal =
      (∫ x in A, g x ^ renyiConj α ∂μ) ^ (renyiConj α)⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hβ).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hβ.le, one_div,
      lintegral_enorm_rpow_eq_ofReal_rpow hβ
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgpos_rpow_int
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _),
      ← h_int_A, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h_int_nn]
  let μA : Measure E := (μ A)⁻¹ • μ.restrict A
  have hprob_μA := isProbabilityMeasure_inv_smul_restrict hA hA_top
  have hind_eq : A.indicator (fun x ↦ max (g x) 0) = fun x ↦ max (g x) 0 := by
    ext x; by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, max_eq_right (not_le.mp hx).le]
  have h_norm_μA : (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μA).toReal =
      ((μ.real A)⁻¹ * ∫ x in A, g x ^ renyiConj α ∂μ) ^ (renyiConj α)⁻¹ := by
    have h_restr_eq :
        eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) (μ.restrict A) =
          eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
      simpa [hind_eq] using (eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x ↦ max (g x) 0)
        (p := ENNReal.ofReal (renyiConj α)) (μ := μ) hA_null).symm
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_pos.mpr hβ).ne'
      ENNReal.ofReal_ne_top, smul_eq_mul, h_restr_eq, ENNReal.toReal_mul, h_norm_eq, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hβ.le, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
      ← measureReal_def, ← Real.mul_rpow (inv_nonneg.mpr hm_pos.le) h_int_nn]
  have hlow : ∀ K ∈ {K : ℝ | IsHolderDensityConst α μ g K},
      (Real.exp 1 * α)⁻¹ * (μ.real A) ^ (α - 1) *
          ((μ.real A)⁻¹ * ∫ x in A, g x ^ renyiConj α ∂μ) ^ (renyiConj α)⁻¹ ≤ K :=
    fun K hK ↦ by
      have hlow_μA := (memLp_and_le_of_isHolderDensityConst_of_ae_nonneg hα
        (((hg_meas.max aemeasurable_const).restrict).smul_measure _)
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
        (isHolderDensityConst_smul_restrict_nonnegSet hα hg_meas hA hK)).2
      rw [h_norm_μA] at hlow_μA
      have hmul := mul_le_mul_of_nonneg_right hlow_μA (Real.rpow_nonneg hm_pos.le (α - 1))
      have hrhs_cancel : K * (μ.real {x | 0 ≤ g x}) ^ (1 - α) * (μ.real A) ^ (α - 1) = K := by
        dsimp only [A]
        rw [mul_assoc, ← Real.rpow_add hm_pos, show (1 - α) + (α - 1) = 0 by ring,
          Real.rpow_zero, mul_one]
      rw [hrhs_cancel] at hmul
      linarith [show (Real.exp 1 * α)⁻¹ *
          ((μ.real A)⁻¹ * ∫ x in A, g x ^ renyiConj α ∂μ) ^ (renyiConj α)⁻¹ * (μ.real A) ^ (α - 1) =
        (Real.exp 1 * α)⁻¹ * (μ.real A) ^ (α - 1) *
          ((μ.real A)⁻¹ * ∫ x in A, g x ^ renyiConj α ∂μ) ^ (renyiConj α)⁻¹ by ring]
  refine ⟨hne, ⟨_, hlow⟩, le_csInf hne hlow, csInf_le ⟨_, hlow⟩ hmem_upper, ?_⟩
  rw [h_norm_eq]
  exact Real.rpow_le_rpow h_int_nn (le_mul_of_one_le_left h_int_nn
    ((one_le_inv₀ hm_pos).mpr hm_le_one)) (inv_nonneg.mpr hβ.le)

/-- Concrete counterexample on $([0, 1], \mathrm{Leb}|_{[0, 1]})$ at $\alpha = 2$ with
$A = [0, 1/100]$ and $g = \mathbf{1}_A - \mathbf{1}_{A^c}$, showing that the unscaled lower
bound $(e\alpha)^{-1} (\mu(A)^{-1} \int_A g^\beta\,d\mu)^{1/\beta}$ can strictly exceed
$\inf \{K : \mathrm{IsHolderDensityConst}\ \alpha\ \mu\ g\ K\}$. -/
theorem counterexample_cor62_printed_lower_bound :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 100)
    let g : ℝ → ℝ := Set.indicator A (fun _ ↦ (1 : ℝ)) - Set.indicator Aᶜ (fun _ ↦ (1 : ℝ))
    IsProbabilityMeasure μ ∧ Measurable g ∧ μ {x | 0 ≤ g x} ≠ 0 ∧
      MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj 2)) μ ∧
      sInf {K : ℝ | IsHolderDensityConst 2 μ g K} <
        (Real.exp 1 * 2)⁻¹ *
          ((μ.real {x | 0 ≤ g x})⁻¹ * ∫ x in {x | 0 ≤ g x}, g x ^ renyiConj 2 ∂μ) ^
            (renyiConj 2)⁻¹ := by
  intro μ A g
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hg_meas : Measurable g :=
    (measurable_const.indicator hA_meas).sub (measurable_const.indicator hA_meas.compl)
  have hset_eq : {x : ℝ | 0 ≤ g x} = A := by
    ext x; simp only [Set.mem_ofPred_eq]; by_cases hx : x ∈ A
    · have hxc : x ∉ Aᶜ := not_not.mpr hx; simp [g, hx, hxc]
    · have hxc : x ∈ Aᶜ := hx; simp [g, hx, hxc]
  have hμA : μ A = ENNReal.ofReal (1 / 100) := by
    rw [Measure.restrict_apply hA_meas,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]; norm_num
  have hμA_ne0 : μ {x | 0 ≤ g x} ≠ 0 := by
    rw [hset_eq, hμA]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hconj2 : renyiConj 2 = 2 := by rw [renyiConj_def]; norm_num
  have hg_pos_eq : (fun x : ℝ ↦ max (g x) 0) = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ A
    · have hxc : x ∉ Aᶜ := not_not.mpr hx; simp [g, hx, hxc]
    · have hxc : x ∈ Aᶜ := hx; simp [g, hx, hxc]
  have hg_lp : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj 2)) μ := by
    rw [hg_pos_eq]
    refine MemLp.of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_); by_cases hx : x ∈ A <;> simp [hx]
  have hbounds := sInf_isHolderDensityConst_bounds_posPart (by norm_num : (1 : ℝ) < 2)
    hg_meas.aemeasurable hμA_ne0 hg_lp
  have hnorm_val :
      (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj 2)) μ).toReal = 1 / 10 := by
    rw [hg_pos_eq, hconj2, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top
      (measurable_const.indicator hA_meas).aestronglyMeasurable,
      ENNReal.toReal_ofReal zero_le_two, one_div, show
        (fun x : ℝ ↦ ‖A.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ ^ (2 : ℝ)) =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) by ext x; by_cases hx : x ∈ A <;> simp [hx],
      lintegral_indicator_const hA_meas, one_mul, hμA, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by norm_num),
      show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
  have hμA_real : μ.real {x | 0 ≤ g x} = 1 / 100 := by
    rw [hset_eq, measureReal_def, hμA, ENNReal.toReal_ofReal (by norm_num)]
  have hint_A : ∫ x in {x | 0 ≤ g x}, g x ^ renyiConj 2 ∂μ = 1 / 100 := by
    rw [hset_eq, hconj2, setIntegral_congr_fun hA_meas (fun x hx ↦ by
      have hxc : x ∉ Aᶜ := not_not.mpr hx; simp [g, hx, hxc] :
      Set.EqOn (fun x : ℝ ↦ g x ^ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) A),
      setIntegral_const, smul_eq_mul, mul_one, ← hset_eq, hμA_real]
  refine ⟨hprob, hg_meas, hμA_ne0, hg_lp, ?_⟩
  rw [show (Real.exp 1 * 2)⁻¹ * ((μ.real {x | 0 ≤ g x})⁻¹ *
      ∫ x in {x | 0 ≤ g x}, g x ^ renyiConj 2 ∂μ) ^ (renyiConj 2)⁻¹ = (Real.exp 1 * 2)⁻¹ by
    rw [hμA_real, hint_A, hconj2]; norm_num]
  exact (hbounds.2.2.2.1.trans_eq hnorm_val).trans_lt
    ((lt_inv_comm₀ (by norm_num) (mul_pos (Real.exp_pos 1) zero_lt_two)).mpr
      (by linarith [Real.exp_one_lt_three]))

end HolderDensityGeneral

end Papers.arxiv_2510_26002
