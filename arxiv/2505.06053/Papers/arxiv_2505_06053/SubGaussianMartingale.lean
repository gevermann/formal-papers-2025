module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Conditional Sub-Gaussian Martingale and Exponential Moment Bounds

Conditional product integrability and sub-Gaussian exponential moment bounds supporting the
high-probability analysis of stochastic `Safe-EF` (`arXiv:2505.06053v1`, Section 5 and
Appendix F): tower-integrability (`integrable_mul_of_condExp_le`, `integral_mul_le_of_condExp_le`,
`condExp_mul_le_of_le`), conditional inner-product orthogonality (`condExp_inner_eq_zero`,
`integral_inner_eq_zero_of_memLp`), Liu–Zhou–Orabona (2023) Lemma 2.2 with both $3/2$ and $3$
constants (`condExp_exp_inner_add_sq_le_three_halves`, `condExp_exp_inner_add_sq_le`,
`integral_exp_inner_add_sq_le`), affine conditional comparison (`condExp_le_add_mul_of_condExp_le`),
and scalar sub-Gaussian MGF bridges (`condExp_exp_mul_le_of_condExp_exp_sq_le`,
`condExp_exp_mul_sub_mul_le_of_condExp_exp_sq_le`).

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Tower-integrability and nonnegative conditional product bounds -/

section TowerIntegrability

private theorem exists_simpleFunc_approx_nonneg {Ω : Type*} [m : MeasurableSpace Ω] {f₀ : Ω → ℝ}
    (hf₀ : Measurable[m] f₀) :
    ∃ s : ℕ → Ω → ℝ, (∀ n, StronglyMeasurable[m] (s n)) ∧ (∀ n ω, 0 ≤ s n ω) ∧
      (∀ n ω, 0 ≤ f₀ ω → s n ω ≤ f₀ ω) ∧ (∀ n ω, f₀ ω ≤ 0 → s n ω = 0) ∧
      (∀ n, ∃ C : ℝ, ∀ ω, |s n ω| ≤ C) ∧ (∀ n k ω, n ≤ k → s n ω ≤ s k ω) ∧
      (∀ ω, ⨆ n, ENNReal.ofReal (s n ω) = ENNReal.ofReal (f₀ ω)) := by
  let fPos : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (f₀ ω)
  have hfPos : Measurable fPos := hf₀.ennreal_ofReal
  let s : ℕ → Ω → ℝ := fun n ↦ (SimpleFunc.eapprox fPos n).map ENNReal.toReal
  have hof : ∀ n ω, ENNReal.ofReal (s n ω) = SimpleFunc.eapprox fPos n ω := fun n ω ↦
    ENNReal.ofReal_toReal (SimpleFunc.eapprox_lt_top fPos n ω).ne
  have hle : ∀ n ω, SimpleFunc.eapprox fPos n ω ≤ fPos ω := fun n ω ↦ by
    rw [← SimpleFunc.iSup_eapprox_apply hfPos ω]
    exact le_iSup (fun k ↦ (SimpleFunc.eapprox fPos k : Ω → ℝ≥0∞) ω) n
  refine ⟨s, fun n ↦ ((SimpleFunc.eapprox fPos n).map ENNReal.toReal).stronglyMeasurable,
    fun _ _ ↦ ENNReal.toReal_nonneg, fun n ω hω ↦ ?_, fun n ω hω ↦ ?_, fun n ↦ ?_,
    fun n k ω hnk ↦ ?_, fun ω ↦ ?_⟩
  · have hto := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hle n ω)
    dsimp [fPos] at hto; rwa [ENNReal.toReal_ofReal hω] at hto
  · have hs0 : SimpleFunc.eapprox fPos n ω = 0 :=
      le_antisymm ((ENNReal.ofReal_of_nonpos hω) ▸ hle n ω) zero_le
    simp [s, hs0]
  · obtain ⟨C, hC⟩ := ((SimpleFunc.eapprox fPos n).map ENNReal.toReal).exists_forall_norm_le
    exact ⟨C, fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω⟩
  · exact ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top fPos k ω).ne
      (SimpleFunc.monotone_eapprox fPos hnk ω)
  · simp_rw [hof]; exact SimpleFunc.iSup_eapprox_apply hfPos ω

private theorem integrable_and_integral_mul_le_of_condExp_le {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f g b : Ω → ℝ} (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) (hcond : P[g | m] ≤ᵐ[P] b)
    (hfb_int : Integrable (fun ω ↦ f ω * b ω) P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧ ∫ ω, f ω * g ω ∂P ≤ ∫ ω, f ω * b ω ∂P := by
  let f₀ := hf_meas.mk f; let g₀ := hg_int.aestronglyMeasurable.mk g
  have hf₀_meas : StronglyMeasurable[m] f₀ := hf_meas.stronglyMeasurable_mk
  have hg₀_meas : StronglyMeasurable g₀ := hg_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_eq : f =ᵐ[P] f₀ := hf_meas.ae_eq_mk
  have hg_eq : g =ᵐ[P] g₀ := hg_int.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ P := hg_int.congr hg_eq
  have hf₀_nn : ∀ᵐ ω ∂P, 0 ≤ f₀ ω := hf_nonneg.mp (hf_eq.mono fun _ h1 h2 ↦ h1 ▸ h2)
  have hg₀_nn : ∀ᵐ ω ∂P, 0 ≤ g₀ ω := hg_nonneg.mp (hg_eq.mono fun _ h1 h2 ↦ h1 ▸ h2)
  have hb_nn : ∀ᵐ ω ∂P, 0 ≤ b ω := (condExp_nonneg hg_nonneg).trans hcond
  have hfb_eq : (fun ω ↦ f ω * b ω) =ᵐ[P] fun ω ↦ f₀ ω * b ω := hf_eq.mono fun _ h ↦ by simp [h]
  have hf₀b_int : Integrable (fun ω ↦ f₀ ω * b ω) P := hfb_int.congr hfb_eq
  obtain ⟨s, hs_meas, hs_nn, hs_le, hs_zero, hs_bdd, hs_mono, hs_sup⟩ :=
    @exists_simpleFunc_approx_nonneg Ω m f₀ hf₀_meas.measurable
  have hsng_int : ∀ n, Integrable (fun ω ↦ s n ω * g₀ ω) P := fun n ↦ by
    obtain ⟨C, hC⟩ := hs_bdd n
    exact hg₀_int.bdd_mul ((hs_meas n).mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have hstep : ∀ n, ∫ ω, s n ω * g₀ ω ∂P ≤ ∫ ω, f₀ ω * b ω ∂P := fun n ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hs_meas n) (hsng_int n) hg₀_int
    let q : Ω → ℝ := fun ω ↦ if 0 < f₀ ω then s n ω / f₀ ω else 0
    have hq_meas : StronglyMeasurable q :=
      StronglyMeasurable.ite (measurableSet_lt measurable_const (hf₀_meas.mono hm).measurable)
        ((hs_meas n).mono hm |>.div (hf₀_meas.mono hm)) stronglyMeasurable_const
    have hq_bdd : ∀ᵐ ω ∂P, ‖q ω‖ ≤ 1 := by
      filter_upwards [hf₀_nn] with ω hfω
      rw [Real.norm_eq_abs]; dsimp [q]; split_ifs with hpos
      · rw [abs_of_nonneg (div_nonneg (hs_nn n ω) hpos.le), div_le_one hpos]; exact hs_le n ω hfω
      · norm_num
    have hsnb_eq : (fun ω ↦ s n ω * b ω) =ᵐ[P] fun ω ↦ q ω * (f₀ ω * b ω) := by
      filter_upwards [hf₀_nn] with ω hfω
      dsimp [q]; split_ifs with hpos
      · field_simp [hpos.ne']
      · simp [hs_zero n ω (not_lt.mp hpos)]
    have hsnb_int := (hf₀b_int.bdd_mul hq_meas.aestronglyMeasurable hq_bdd).congr hsnb_eq.symm
    calc ∫ ω, s n ω * g₀ ω ∂P
        = ∫ ω, P[fun ω ↦ s n ω * g₀ ω | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, s n ω * P[g₀ | m] ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, s n ω * b ω ∂P := integral_mono_ae (integrable_condExp.congr hpull) hsnb_int
          (by filter_upwards [condExp_congr_ae (m := m) hg_eq.symm, hcond] with ω h1 h2
              exact mul_le_mul_of_nonneg_left (h1.le.trans h2) (hs_nn n ω))
      _ ≤ ∫ ω, f₀ ω * b ω ∂P := integral_mono_ae hsnb_int hf₀b_int
          (by filter_upwards [hf₀_nn, hb_nn] with ω hfω hbω
              exact mul_le_mul_of_nonneg_right (hs_le n ω hfω) hbω)
  have hlint : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ENNReal.ofReal (g₀ ω) ∂P ≤
      ENNReal.ofReal (∫ ω, f₀ ω * b ω ∂P) := by
    have hseq_meas : ∀ n, Measurable (fun ω ↦ ENNReal.ofReal (s n ω) * ENNReal.ofReal (g₀ ω)) :=
      fun n ↦ ((hs_meas n).mono hm).measurable.ennreal_ofReal.mul
        hg₀_meas.measurable.ennreal_ofReal
    have hsup_eq : (fun ω ↦ ⨆ n, ENNReal.ofReal (s n ω) * ENNReal.ofReal (g₀ ω)) =
        fun ω ↦ ENNReal.ofReal (f₀ ω) * ENNReal.ofReal (g₀ ω) := by
      ext ω; rw [← ENNReal.iSup_mul, hs_sup ω]
    rw [← hsup_eq, lintegral_iSup hseq_meas (fun _ _ hnk ω ↦ mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (hs_mono _ _ ω hnk)) zero_le)]
    refine iSup_le fun n ↦ ?_
    have heq : (fun ω ↦ ENNReal.ofReal (s n ω) * ENNReal.ofReal (g₀ ω)) =
        fun ω ↦ ENNReal.ofReal (s n ω * g₀ ω) := by
      ext ω; exact (ENNReal.ofReal_mul (hs_nn n ω)).symm
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hsng_int n)
      (hg₀_nn.mono fun ω hω ↦ mul_nonneg (hs_nn n ω) hω)]
    exact ENNReal.ofReal_le_ofReal (hstep n)
  have hint_fg : Integrable (fun ω ↦ f ω * g ω) P := by
    refine ⟨(hf_meas.mono hm).mul hg_int.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr_ae (by
      filter_upwards [hf_eq, hg_eq, hf₀_nn, hg₀_nn] with ω h1 h2 hfω hgω
      rw [h1, h2, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hfω hgω),
        ENNReal.ofReal_mul hfω])]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hofReal_le : ENNReal.ofReal (∫ ω, f ω * g ω ∂P) ≤ ENNReal.ofReal (∫ ω, f ω * b ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_fg
        (by filter_upwards [hf_nonneg, hg_nonneg] with ω h1 h2 using mul_nonneg h1 h2),
      lintegral_congr_ae (by
        filter_upwards [hf_eq, hg_eq, hf₀_nn] with ω h1 h2 hfω
        rw [h1, h2, ENNReal.ofReal_mul hfω])]
    exact hlint.trans_eq (congrArg ENNReal.ofReal (integral_congr_ae hfb_eq.symm))
  have hfb_nn : 0 ≤ ∫ ω, f ω * b ω ∂P := by
    rw [integral_congr_ae hfb_eq]
    exact integral_nonneg_of_ae (by
      filter_upwards [hf₀_nn, hb_nn] with ω h1 h2 using mul_nonneg h1 h2)
  exact ⟨hint_fg, (ENNReal.ofReal_le_ofReal_iff hfb_nn).mp hofReal_le⟩

/-- **Tower-integrability for nonnegative conditional products.** -/
theorem integrable_mul_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g b : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) (hcond : P[g | m] ≤ᵐ[P] b)
    (hfb_int : Integrable (fun ω ↦ f ω * b ω) P) : Integrable (fun ω ↦ f ω * g ω) P :=
  (integrable_and_integral_mul_le_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond
    hfb_int).1

/-- **Expectation bound for nonnegative conditional products:**
$\mathbb{E}[f g] \le \mathbb{E}[f b]$. -/
theorem integral_mul_le_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g b : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) (hcond : P[g | m] ≤ᵐ[P] b)
    (hfb_int : Integrable (fun ω ↦ f ω * b ω) P) : ∫ ω, f ω * g ω ∂P ≤ ∫ ω, f ω * b ω ∂P :=
  (integrable_and_integral_mul_le_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond
    hfb_int).2

/-- **Constant-bound specialization of `integrable_mul_of_condExp_le`.** -/
theorem integrable_mul_of_condExp_le_const {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g : Ω → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hf_int : Integrable f P) (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P)
    (hcond : P[g | m] ≤ᵐ[P] fun _ ↦ C) : Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_mul_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond (hf_int.mul_const C)

/-- **Constant-bound specialization of `integral_mul_le_of_condExp_le`:**
$\mathbb{E}[f g] \le C \, \mathbb{E}[f]$. -/
theorem integral_mul_le_of_condExp_le_const {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g : Ω → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hf_int : Integrable f P) (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P)
    (hcond : P[g | m] ≤ᵐ[P] fun _ ↦ C) : ∫ ω, f ω * g ω ∂P ≤ C * ∫ ω, f ω ∂P := by
  have h := integral_mul_le_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond
    (hf_int.mul_const C)
  simpa only [integral_mul_const, mul_comm C] using h

/-- **Conditional product bound at level $m$:** $\mathbb{E}[f g \mid m] \le f b$ a.e. -/
theorem condExp_mul_le_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g b : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) (hcond : P[g | m] ≤ᵐ[P] b)
    (hfb_int : Integrable (fun ω ↦ f ω * b ω) P) :
    P[fun ω ↦ f ω * g ω | m] ≤ᵐ[P] fun ω ↦ f ω * b ω := by
  have hfg_int := integrable_mul_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond hfb_int
  filter_upwards [condExp_mul_of_aestronglyMeasurable_left hf_meas hfg_int hg_int,
    hf_nonneg, hcond] with ω h1 h2 h3
  exact h1.le.trans (mul_le_mul_of_nonneg_left h3 h2)

/-- **Tower conditional product bound:** for $m_0 \le m \le m_\Omega$,
$\mathbb{E}[f g \mid m_0] \le \mathbb{E}[f b \mid m_0]$ a.e. -/
theorem condExp_mul_le_of_le {Ω : Type*} {m₀ m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm₀ : m₀ ≤ m) (hm : m ≤ mΩ) {f g b : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P) (hcond : P[g | m] ≤ᵐ[P] b)
    (hfb_int : Integrable (fun ω ↦ f ω * b ω) P) :
    P[fun ω ↦ f ω * g ω | m₀] ≤ᵐ[P] P[fun ω ↦ f ω * b ω | m₀] :=
  (condExp_condExp_of_le hm₀ hm).symm.trans_le (condExp_mono (m := m₀)
    (integrable_condExp (μ := P) (m := m)) hfb_int
    (condExp_mul_le_of_condExp_le hm hf_meas hf_nonneg hg_nonneg hg_int hcond hfb_int))

/-- **Constant-bound tower conditional product bound:**
$\mathbb{E}[f g \mid m_0] \le C \, \mathbb{E}[f \mid m_0]$ a.e. -/
theorem condExp_mul_le_of_le_const {Ω : Type*} {m₀ m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm₀ : m₀ ≤ m) (hm : m ≤ mΩ) {f g : Ω → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable[m] f P) (hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hf_int : Integrable f P) (hg_nonneg : ∀ᵐ ω ∂P, 0 ≤ g ω) (hg_int : Integrable g P)
    (hcond : P[g | m] ≤ᵐ[P] fun _ ↦ C) :
    P[fun ω ↦ f ω * g ω | m₀] ≤ᵐ[P] fun ω ↦ C * P[f | m₀] ω := by
  have hle := condExp_mul_le_of_le hm₀ hm hf_meas hf_nonneg hg_nonneg hg_int hcond
    (hf_int.mul_const C)
  have hfc : (fun ω ↦ f ω * C) = C • f := by ext ω; simp [mul_comm, smul_eq_mul]
  rw [hfc] at hle; exact hle.trans_eq (condExp_smul C f m₀ (μ := P))

end TowerIntegrability

/-! ### 2. Conditional inner-product vanishing and $L^2$ martingale orthogonality -/

section ConditionalInner

/-- Integrability of $\langle a, X \rangle$ when $a$ is a.e. norm-bounded and $X$ is
integrable. -/
theorem integrable_inner_of_bdd_left {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a X : Ω → E} {A : ℝ}
    (ha_meas : AEStronglyMeasurable a P) (ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ A)
    (hX_int : Integrable X P) : Integrable (fun ω ↦ ⟪a ω, X ω⟫_ℝ) P := by
  refine (hX_int.norm.const_mul A).mono' (ha_meas.inner hX_int.aestronglyMeasurable) ?_
  filter_upwards [ha_bdd] with ω hω
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (a ω) (X ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

/-- **Conditional inner-product vanishing:** $\mathbb{E}[\langle a, X \rangle \mid m] = 0$ a.e.
when $a$ is a.e. $m$-measurable and bounded and $\mathbb{E}[X \mid m] = 0$ a.e. -/
theorem condExp_inner_eq_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a X : Ω → E} {A : ℝ} (ha_meas : AEStronglyMeasurable[m] a P)
    (ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ A) (hX_int : Integrable X P) (hX_cond : P[X | m] =ᵐ[P] 0) :
    P[fun ω ↦ ⟪a ω, X ω⟫_ℝ | m] =ᵐ[P] 0 := by
  refine (condExp_aestronglyMeasurable_bilin_of_bound (innerSL ℝ) hm ha_meas hX_int A
    ha_bdd).trans ?_
  filter_upwards [hX_cond] with ω hω; simp [hω]

/-- **$L^2$ martingale orthogonality in a real Hilbert space.** -/
theorem integral_inner_eq_zero_of_memLp {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a X : Ω → E} (ha_meas : AEStronglyMeasurable[m] a P) (ha_mem : MemLp a 2 P)
    (hX_mem : MemLp X 2 P) (hX_cond : P[X | m] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ⟪a ω, X ω⟫_ℝ) P ∧ ∫ ω, ⟪a ω, X ω⟫_ℝ ∂P = 0 := by
  let a2 := ha_mem.toLp a; let X2 := hX_mem.toLp X
  have haX_eq : (fun ω ↦ ⟪X2 ω, a2 ω⟫_ℝ) =ᵐ[P] fun ω ↦ ⟪a ω, X ω⟫_ℝ := by
    filter_upwards [ha_mem.coeFn_toLp, hX_mem.coeFn_toLp] with ω haω hXω
    rw [haω, hXω, real_inner_comm]
  have hcondL2 : (condExpL2 E ℝ hm X2 : Ω →₂[P] E) = 0 := by
    ext1
    exact (hX_mem.condExpL2_ae_eq_condExp hm).trans (hX_cond.trans (Lp.coeFn_zero E 2 P).symm)
  have hinner0 : ⟪X2, a2⟫_ℝ = 0 := by
    rw [← inner_condExpL2_eq_inner_fun hm X2 a2 (ha_meas.congr ha_mem.coeFn_toLp.symm),
      hcondL2, inner_zero_left]
  rw [L2.inner_def, integral_congr_ae haX_eq] at hinner0
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) X2 a2).congr haX_eq, hinner0⟩

end ConditionalInner

/-! ### 3. Liu–Zhou–Orabona (2023) Lemma 2.2 -/

section LiuZhouOrabona

/-- Integrability of $\exp(\langle a, X \rangle + b^2 \|X\|^2)$ for bounded $a, X$. -/
theorem integrable_exp_inner_add_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a X : Ω → E}
    {A R₀ : ℝ} (b : ℝ) (ha_meas : AEStronglyMeasurable a P) (ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ A)
    (hX_meas : AEStronglyMeasurable X P) (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R₀) :
    Integrable (fun ω ↦ Real.exp (⟪a ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2)) P := by
  refine (integrable_const (Real.exp (A * R₀ + b ^ 2 * R₀ ^ 2))).mono'
    (((ha_meas.inner hX_meas).add (hX_meas.norm.pow 2 |>.const_mul (b ^ 2))).aemeasurable.exp
      |>.aestronglyMeasurable) ?_
  filter_upwards [ha_bdd, hX_bdd] with ω haω hXω
  have hA : 0 ≤ A := (norm_nonneg (a ω)).trans haω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h1 : ⟪a ω, X ω⟫_ℝ ≤ A * R₀ :=
    (real_inner_le_norm _ _).trans (mul_le_mul haω hXω (norm_nonneg _) hA)
  have h2 : b ^ 2 * ‖X ω‖ ^ 2 ≤ b ^ 2 * R₀ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXω 2) (sq_nonneg b)
  linarith

/-- **Tight Liu–Zhou–Orabona (2023) conditional Hilbert-space exponential bound (constant $3/2$):**
under $b^2 R_0^2 \le 1/4$,
$\mathbb{E}[\exp(\langle a, X \rangle + b^2 \|X\|^2) \mid m] \le
  \exp\left(\frac{3}{2} (\|a\|^2 + b^2) R_0^2\right)$ a.e. -/
theorem condExp_exp_inner_add_sq_le_three_halves {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R₀ A b : ℝ} (hb : b ^ 2 * R₀ ^ 2 ≤ 1 / 4)
    {X a : Ω → E} (hX_int : Integrable X P) (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R₀)
    (hX_cond : P[X | m] =ᵐ[P] 0) (ha_meas : AEStronglyMeasurable[m] a P)
    (ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ A) :
    P[fun ω ↦ Real.exp (⟪a ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp ((3 / 2 : ℝ) * (‖a ω‖ ^ 2 + b ^ 2) * R₀ ^ 2) := by
  have hA : 0 ≤ A := by obtain ⟨ω, hω⟩ := ha_bdd.exists; exact (norm_nonneg _).trans hω
  let a₀ : Ω → E := ha_meas.mk a
  have ha₀_meas : StronglyMeasurable[m] a₀ := ha_meas.stronglyMeasurable_mk
  have ha_eq : a =ᵐ[P] a₀ := ha_meas.ae_eq_mk
  have ha₀_bdd : ∀ᵐ ω ∂P, ‖a₀ ω‖ ≤ A :=
    ha_bdd.mp (ha_eq.mono fun _ h1 h2 ↦ by rw [← h1]; exact h2)
  let U : Ω → ℝ := fun ω ↦ ⟪a₀ ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2
  have hU_int := integrable_exp_inner_add_sq b (ha₀_meas.mono hm).aestronglyMeasurable ha₀_bdd
    hX_int.aestronglyMeasurable hX_bdd
  have hcongr : P[fun ω ↦ Real.exp (⟪a ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) | m] =ᵐ[P]
      P[fun ω ↦ Real.exp (U ω) | m] :=
    condExp_congr_ae (ha_eq.mono fun ω hω ↦ by simp only [U, hω])
  let S₁ : Set Ω := {ω | ‖a₀ ω‖ * R₀ ≤ 2 / 3}
  have hS₁ : MeasurableSet[m] S₁ :=
    measurableSet_le (ha₀_meas.norm.measurable.mul_const R₀) measurable_const
  let Rhs : Ω → ℝ := fun ω ↦ Real.exp ((3 / 2 : ℝ) * (‖a₀ ω‖ ^ 2 + b ^ 2) * R₀ ^ 2)
  have hRhs_meas : StronglyMeasurable[m] Rhs := Real.continuous_exp.comp_stronglyMeasurable
    ((((ha₀_meas.norm.pow 2).add_const (b ^ 2)).const_mul (3 / 2)).mul_const (R₀ ^ 2))
  have hRhs_int : Integrable Rhs P :=
    (integrable_const (Real.exp ((3 / 2 : ℝ) * (A ^ 2 + b ^ 2) * R₀ ^ 2))).mono'
    (hRhs_meas.mono hm).aestronglyMeasurable (ha₀_bdd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have : ‖a₀ ω‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
      nlinarith [sq_nonneg R₀])
  have hS₁_bound : P[S₁.indicator (fun ω ↦ Real.exp (U ω)) | m] ≤ᵐ[P] S₁.indicator Rhs := by
    let Q : Ω → ℝ := fun ω ↦ 1 + (3 / 2 : ℝ) * (‖a₀ ω‖ ^ 2 + b ^ 2) * R₀ ^ 2
    have hQ_meas : StronglyMeasurable[m] Q :=
      ((((ha₀_meas.norm.pow 2).add_const (b ^ 2)).const_mul (3 / 2)).mul_const
        (R₀ ^ 2)).const_add 1
    have hQ_int : Integrable (S₁.indicator Q) P :=
      (integrable_const (1 + (3 / 2 : ℝ) * (A ^ 2 + b ^ 2) * R₀ ^ 2)).mono'
        ((hQ_meas.indicator hS₁).mono hm).aestronglyMeasurable (ha₀_bdd.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs]; by_cases hmem : ω ∈ S₁
          · rw [Set.indicator_of_mem hmem, abs_of_nonneg (by positivity)]
            have : ‖a₀ ω‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
            dsimp [Q]; nlinarith [sq_nonneg R₀]
          · rw [Set.indicator_of_notMem hmem, abs_zero]; positivity)
    have haS₁_bdd : ∀ᵐ ω ∂P, ‖S₁.indicator a₀ ω‖ ≤ A :=
      ha₀_bdd.mono fun ω hω ↦ by by_cases hmem : ω ∈ S₁ <;> simp [hmem, hω, hA]
    have hinner_int := integrable_inner_of_bdd_left
      ((ha₀_meas.indicator hS₁).mono hm).aestronglyMeasurable haS₁_bdd hX_int
    have hinner_zero := condExp_inner_eq_zero hm (ha₀_meas.indicator hS₁).aestronglyMeasurable
      haS₁_bdd hX_int hX_cond
    have hpt : S₁.indicator (fun ω ↦ Real.exp (U ω)) ≤ᵐ[P]
        fun ω ↦ S₁.indicator Q ω + ⟪S₁.indicator a₀ ω, X ω⟫_ℝ := hX_bdd.mono fun ω hXω ↦ by
      by_cases hmem : ω ∈ S₁
      · simp only [Set.indicator_of_mem hmem]
        have haX : |⟪a₀ ω, X ω⟫_ℝ| ≤ ‖a₀ ω‖ * R₀ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hXω (norm_nonneg _))
        have hmem' : ‖a₀ ω‖ * R₀ ≤ 2 / 3 := hmem
        have hbX : b ^ 2 * ‖X ω‖ ^ 2 ≤ b ^ 2 * R₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXω 2) (sq_nonneg b)
        have hU_le : U ω ≤ 11 / 12 := by have := (abs_le.mp haX).2; dsimp [U]; linarith
        have hexp := Real.exp_le_one_add_add_sq_div_of_le hU_le (by norm_num) (by norm_num)
        have hdiv : (U ω) ^ 2 / (2 * (1 - (11 / 12 : ℝ) / 3)) = (18 / 25 : ℝ) * (U ω) ^ 2 := by
          ring
        have hU_sq : (U ω) ^ 2 ≤ 2 * ⟪a₀ ω, X ω⟫_ℝ ^ 2 + 2 * (b ^ 2 * ‖X ω‖ ^ 2) ^ 2 := by
          dsimp [U]; nlinarith [sq_nonneg (⟪a₀ ω, X ω⟫_ℝ - b ^ 2 * ‖X ω‖ ^ 2)]
        have h1sq : ⟪a₀ ω, X ω⟫_ℝ ^ 2 ≤ ‖a₀ ω‖ ^ 2 * R₀ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) haX 2; rwa [sq_abs, mul_pow] at this
        have h2sq : (b ^ 2 * ‖X ω‖ ^ 2) ^ 2 ≤ (1 / 4 : ℝ) * (b ^ 2 * R₀ ^ 2) := by
          have h0 : 0 ≤ b ^ 2 * ‖X ω‖ ^ 2 := by positivity
          calc (b ^ 2 * ‖X ω‖ ^ 2) ^ 2 ≤ (b ^ 2 * R₀ ^ 2) * (b ^ 2 * R₀ ^ 2) := by nlinarith
            _ ≤ (1 / 4 : ℝ) * (b ^ 2 * R₀ ^ 2) := mul_le_mul_of_nonneg_right hb (by positivity)
        have ha_nn : 0 ≤ ‖a₀ ω‖ ^ 2 * R₀ ^ 2 := by positivity
        have hb_nn : 0 ≤ b ^ 2 * R₀ ^ 2 := by positivity
        dsimp [U, Q] at hexp hdiv ⊢; linarith
      · simp [hmem]
    have hmono := condExp_mono (m := m) (hU_int.indicator (hm _ hS₁)) (hQ_int.add hinner_int) hpt
    have hadd := condExp_add hQ_int hinner_int m (μ := P)
    have hQ_self : P[S₁.indicator Q | m] = S₁.indicator Q :=
      condExp_of_stronglyMeasurable hm (hQ_meas.indicator hS₁) hQ_int
    filter_upwards [hmono, hadd, hinner_zero] with ω h1 h2 h3
    change P[fun ω ↦ S₁.indicator Q ω + ⟪S₁.indicator a₀ ω, X ω⟫_ℝ | m] ω =
      P[S₁.indicator Q | m] ω + P[fun ω ↦ ⟪S₁.indicator a₀ ω, X ω⟫_ℝ | m] ω at h2
    have h3' : P[fun ω ↦ ⟪S₁.indicator a₀ ω, X ω⟫_ℝ | m] ω = 0 := h3
    rw [hQ_self, h3', add_zero] at h2
    refine (h1.trans_eq h2).trans ?_
    by_cases hmem : ω ∈ S₁
    · simp only [Set.indicator_of_mem hmem]
      dsimp [Q, Rhs]; exact (add_comm 1 _).trans_le (Real.add_one_le_exp _)
    · simp [hmem]
  have hS₁c_bound : P[S₁ᶜ.indicator (fun ω ↦ Real.exp (U ω)) | m] ≤ᵐ[P] S₁ᶜ.indicator Rhs := by
    have hmono := condExp_mono (m := m) (hU_int.indicator (hm _ hS₁.compl))
      (hRhs_int.indicator (hm _ hS₁.compl)) (hX_bdd.mono fun ω hXω ↦ by
        by_cases hmem : ω ∈ S₁ᶜ
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Real.exp_le_exp]
          have hgt : 2 / 3 < ‖a₀ ω‖ * R₀ := not_le.mp hmem
          have haX : ⟪a₀ ω, X ω⟫_ℝ ≤ ‖a₀ ω‖ * R₀ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hXω (norm_nonneg _))
          have hsq_a : ‖a₀ ω‖ * R₀ ≤ (3 / 2 : ℝ) * ‖a₀ ω‖ ^ 2 * R₀ ^ 2 := by nlinarith
          have hbX : b ^ 2 * ‖X ω‖ ^ 2 ≤ b ^ 2 * R₀ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXω 2) (sq_nonneg b)
          linarith [sq_nonneg (b * R₀)]
        · simp [hmem])
    rwa [condExp_of_stronglyMeasurable hm (hRhs_meas.indicator hS₁.compl)
      (hRhs_int.indicator (hm _ hS₁.compl))] at hmono
  have hsplit : (fun ω ↦ Real.exp (U ω)) =
      S₁.indicator (fun ω ↦ Real.exp (U ω)) + S₁ᶜ.indicator (fun ω ↦ Real.exp (U ω)) :=
    (Set.indicator_self_add_compl S₁ (fun ω ↦ Real.exp (U ω))).symm
  have hadd := condExp_add (hU_int.indicator (hm _ hS₁)) (hU_int.indicator (hm _ hS₁.compl)) m
    (μ := P)
  filter_upwards [hcongr, hadd, hS₁_bound, hS₁c_bound, ha_eq] with ω hc ha hs1 hs1c heq
  rw [hc, hsplit]
  have ha' : P[S₁.indicator (fun ω ↦ Real.exp (U ω)) +
      S₁ᶜ.indicator (fun ω ↦ Real.exp (U ω)) | m] ω =
      P[S₁.indicator (fun ω ↦ Real.exp (U ω)) | m] ω +
      P[S₁ᶜ.indicator (fun ω ↦ Real.exp (U ω)) | m] ω := ha
  rw [ha']
  have hRhs_split : S₁.indicator Rhs ω + S₁ᶜ.indicator Rhs ω = Rhs ω := by
    rw [← Pi.add_apply, Set.indicator_self_add_compl]
  simpa only [Rhs, heq] using (add_le_add hs1 hs1c).trans_eq hRhs_split

/-- **Liu–Zhou–Orabona (2023) conditional Hilbert-space exponential bound.** -/
theorem condExp_exp_inner_add_sq_le {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {R₀ A b : ℝ} (hb : b ^ 2 * R₀ ^ 2 ≤ 1 / 4) {X a : Ω → E}
    (hX_int : Integrable X P) (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R₀) (hX_cond : P[X | m] =ᵐ[P] 0)
    (ha_meas : AEStronglyMeasurable[m] a P) (ha_bdd : ∀ᵐ ω ∂P, ‖a ω‖ ≤ A) :
    P[fun ω ↦ Real.exp (⟪a ω, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (3 * (‖a ω‖ ^ 2 + b ^ 2) * R₀ ^ 2) :=
  (condExp_exp_inner_add_sq_le_three_halves hm hb hX_int hX_bdd hX_cond ha_meas ha_bdd).trans
    (Filter.Eventually.of_forall fun ω ↦ Real.exp_le_exp.mpr (by
      have hnn : 0 ≤ (‖a ω‖ ^ 2 + b ^ 2) * R₀ ^ 2 := by positivity
      linarith))

/-- **Fixed-vector conditional Liu–Zhou–Orabona bound.** -/
theorem condExp_exp_inner_const_add_sq_le {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {R₀ b : ℝ} (hb : b ^ 2 * R₀ ^ 2 ≤ 1 / 4) {X : Ω → E} (a : E)
    (hX_int : Integrable X P) (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R₀) (hX_cond : P[X | m] =ᵐ[P] 0) :
    P[fun ω ↦ Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
      fun _ ↦ Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * R₀ ^ 2) :=
  condExp_exp_inner_add_sq_le hm hb hX_int hX_bdd hX_cond
    stronglyMeasurable_const.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- **Unconditional Liu–Zhou–Orabona (2023) exponential moment bound.** -/
theorem integral_exp_inner_add_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R₀ b : ℝ} (hb : b ^ 2 * R₀ ^ 2 ≤ 1 / 4) {X : Ω → E} (a : E) (hX_int : Integrable X P)
    (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R₀) (hX_mean : ∫ ω, X ω ∂P = 0) :
    ∫ ω, Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) ∂P ≤
      Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * R₀ ^ 2) := by
  have hcond : P[X | ⊥] =ᵐ[P] 0 := by rw [condExp_bot (μ := P) X, hX_mean]; rfl
  have hce := condExp_exp_inner_const_add_sq_le bot_le hb a hX_int hX_bdd hcond
  calc ∫ ω, Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) ∂P
      = ∫ ω, P[fun ω ↦ Real.exp (⟪a, X ω⟫_ℝ + b ^ 2 * ‖X ω‖ ^ 2) | ⊥] ω ∂P :=
        (integral_condExp bot_le).symm
    _ ≤ ∫ _ω : Ω, Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * R₀ ^ 2) ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) hce
    _ = Real.exp (3 * (‖a‖ ^ 2 + b ^ 2) * R₀ ^ 2) := by simp

end LiuZhouOrabona

/-! ### 4. Conditional scalar sub-Gaussian MGF bridge -/

section ScalarSubGaussianBridge

private theorem exp_mul_sub_one_sub_mul_le {u y : ℝ} (hu : |u| ≤ 1) :
    Real.exp (u * y) - 1 - u * y ≤ u ^ 2 * Real.exp (y ^ 2 - 1) := by
  have habs_le : Real.exp (u * y) - 1 - u * y ≤ Real.exp |u * y| - 1 - |u * y| := by
    rcases le_total 0 (u * y) with hxy | hxy
    · rw [abs_of_nonneg hxy]
    · rw [abs_of_nonpos hxy]
      linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos hxy,
        Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hxy)]
  refine habs_le.trans ?_
  set z : ℝ := |u * y|
  have hz_sq : z ^ 2 = u ^ 2 * y ^ 2 := by dsimp [z]; rw [abs_mul, mul_pow, sq_abs, sq_abs]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  rcases le_total z 1 with hz1 | hz1
  · have hexp := Real.exp_le_one_add_add_sq_div_of_le hz1 zero_le_one (by norm_num)
    have hdiv : z ^ 2 / (2 * (1 - 1 / 3 : ℝ)) = (3 / 4 : ℝ) * z ^ 2 := by ring
    have hy_exp : y ^ 2 ≤ Real.exp (y ^ 2 - 1) := by linarith [Real.add_one_le_exp (y ^ 2 - 1)]
    have hrem : Real.exp z - 1 - z ≤ u ^ 2 * y ^ 2 := by rw [← hz_sq]; nlinarith [sq_nonneg z]
    exact hrem.trans (mul_le_mul_of_nonneg_left hy_exp (sq_nonneg u))
  · have hz_exp : Real.exp z - 1 - z ≤ Real.exp (z ^ 2 - 1) := by
      rcases le_total z 2 with hz2 | hz2
      · set h : ℝ := z - 1
        have hexp_h := Real.exp_le_one_add_add_sq_div_of_le (by linarith : h ≤ 1)
          zero_le_one (by norm_num)
        have hdiv_h : h ^ 2 / (2 * (1 - 1 / 3 : ℝ)) = (3 / 4 : ℝ) * h ^ 2 := by ring
        have hquad := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2 * h + h ^ 2)
        have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
        have hmul : Real.exp 1 * Real.exp h ≤ 2.72 * (1 + h + (3 / 4 : ℝ) * h ^ 2) :=
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le).trans
            (mul_le_mul_of_nonneg_right he1.le (by positivity))
        have hh0 : 0 ≤ h := sub_nonneg.mpr hz1
        have hpoly : 2.72 * (1 + h + (3 / 4 : ℝ) * h ^ 2) - 2 - h ≤
            1 + (2 * h + h ^ 2) + (2 * h + h ^ 2) ^ 2 / 2 := by nlinarith [sq_nonneg h]
        have hz_eq : z = 1 + h := by dsimp [h]; ring
        have hz_sq_eq : (1 + h) ^ 2 - 1 = 2 * h + h ^ 2 := by ring
        rw [hz_eq, hz_sq_eq, Real.exp_add]; linarith
      · exact (Real.exp_le_exp.mpr (by nlinarith : z ≤ z ^ 2 - 1)).trans' (by linarith)
    have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_ne_zero fun hu0 ↦ by simp [z, hu0] at hz1; linarith
    have hy_ge : 1 ≤ u ^ 2 * y ^ 2 := by rw [← hz_sq]; nlinarith
    have hdiff : 1 / u ^ 2 ≤ 1 + (y ^ 2 - z ^ 2) := by
      have hsub : y ^ 2 - z ^ 2 = y ^ 2 * (1 - u ^ 2) := by rw [hz_sq]; ring
      have hy1 : 1 / u ^ 2 ≤ y ^ 2 := (div_le_iff₀ hu_sq_pos).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hy1 (sub_nonneg.mpr hu_sq)
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_sq_pos
      have heq : 1 + (1 / u ^ 2) * (1 - u ^ 2) = 1 / u ^ 2 := by field_simp [hu_ne]; ring
      linarith
    have hexp_diff : 1 ≤ u ^ 2 * Real.exp (y ^ 2 - z ^ 2) := by
      have h1 : 1 / u ^ 2 ≤ Real.exp (y ^ 2 - z ^ 2) :=
        hdiff.trans (by linarith [Real.add_one_le_exp (y ^ 2 - z ^ 2)])
      have h2 := mul_le_mul_of_nonneg_left h1 hu_sq_pos.le
      rwa [mul_one_div_cancel hu_sq_pos.ne'] at h2
    calc Real.exp z - 1 - z
        ≤ 1 * Real.exp (z ^ 2 - 1) := by simpa only [one_mul] using hz_exp
      _ ≤ (u ^ 2 * Real.exp (y ^ 2 - z ^ 2)) * Real.exp (z ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le
      _ = u ^ 2 * Real.exp (y ^ 2 - 1) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private theorem sqrt_exp_sq_le {y : ℝ} :
    Real.exp (y ^ 2 / 2) ≤
      Real.exp (y ^ 2) / (2 * Real.sqrt (Real.exp 1)) + Real.sqrt (Real.exp 1) / 2 := by
  have he_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hsq : Real.exp (y ^ 2 / 2) = Real.sqrt (Real.exp (y ^ 2)) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq (Real.exp _), ← Real.exp_add]; ring_nf
  rw [hsq]
  have h1 : Real.sqrt (Real.exp (y ^ 2)) ^ 2 = Real.exp (y ^ 2) :=
    Real.sq_sqrt (Real.exp_pos _).le
  have h2 : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
  have hcross : 2 * Real.sqrt (Real.exp 1) * Real.sqrt (Real.exp (y ^ 2)) ≤
      Real.exp (y ^ 2) + Real.exp 1 := by
    nlinarith [sq_nonneg (Real.sqrt (Real.exp (y ^ 2)) - Real.sqrt (Real.exp 1))]
  rw [← le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt (Real.exp 1))] at hcross
  refine hcross.trans_eq ?_; field_simp [he_pos.ne']; nlinarith [h2]

/-- **Affine conditional expectation comparison:** if $f \le a + c g$ everywhere with $c \ge 0$
and $\mathbb{E}[g \mid m] \le C$ a.e., then $\mathbb{E}[f \mid m] \le a + c C$ a.e. -/
theorem condExp_le_add_mul_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f g : Ω → ℝ} {a c C : ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hc : 0 ≤ c) (hpt : ∀ ω, f ω ≤ a + c * g ω)
    (hg_ce : P[g | m] ≤ᵐ[P] fun _ ↦ C) : P[f | m] ≤ᵐ[P] fun _ ↦ a + c * C := by
  have hmono := condExp_mono (m := m) hf ((integrable_const a).add (hg.const_mul c))
    (Filter.Eventually.of_forall hpt)
  have hadd := condExp_add (integrable_const a) (hg.const_mul c) m (μ := P)
  have hsmul := condExp_smul c g m (μ := P)
  filter_upwards [hmono, hadd, hsmul, hg_ce] with ω h1 h2 h3 h4
  have h2' : P[(fun _ ↦ a) + fun ω ↦ c * g ω | m] ω = a + c * P[g | m] ω := by
    rw [h2, condExp_const hm]; exact congrArg (a + ·) h3
  exact (h1.trans_eq h2').trans (add_le_add_right (mul_le_mul_of_nonneg_left h4 hc) a)

/-- Integrability of $\exp(t Z)$ when $\exp(Z^2 / s^2)$ is integrable for $s > 0$. -/
theorem integrable_exp_mul_of_integrable_exp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} (hs : 0 < s) {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ_exp : Integrable (fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2)) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Z ω)) P := by
  refine (hZ_exp.const_mul (Real.exp ((t * s) ^ 2 / 4))).mono'
    (hZ_meas.const_mul t).exp.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have hmul : t * Z ω = (t * s) * (Z ω / s) := by field_simp [hs.ne']
  have hquad : (t * s) * (Z ω / s) ≤ (t * s) ^ 2 / 4 + (Z ω / s) ^ 2 := by
    nlinarith [sq_nonneg ((t * s) / 2 - Z ω / s)]
  rw [div_pow] at hquad; exact hmul ▸ hquad

private theorem integrable_of_integrable_exp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} (hs : 0 < s) {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ_exp : Integrable (fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2)) P) : Integrable Z P := by
  refine (hZ_exp.const_mul s).mono' hZ_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |Z ω| / s ≤ 1 + (Z ω) ^ 2 / s ^ 2 := by
    have : (|Z ω| / s) ^ 2 = (Z ω) ^ 2 / s ^ 2 := by rw [div_pow, sq_abs]
    nlinarith [sq_nonneg (|Z ω| / s - 1 / 2)]
  have h2 : |Z ω| / s ≤ Real.exp ((Z ω) ^ 2 / s ^ 2) :=
    h1.trans (by linarith [Real.add_one_le_exp ((Z ω) ^ 2 / s ^ 2)])
  calc |Z ω| = s * (|Z ω| / s) := by field_simp [hs.ne']
    _ ≤ s * Real.exp ((Z ω) ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_left h2 hs.le

/-- **Uncentered exponential bound without mean zero:**
$\mathbb{E}[\exp(t W) \mid m] \le \exp((t s)^2 / 2 + 1 / 2)$ a.e. -/
theorem condExp_exp_mul_le_half_add_half_of_condExp_exp_sq_le {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {s : ℝ} (hs : 0 < s) {W : Ω → ℝ} (hW_meas : AEMeasurable W P)
    (hW_int : Integrable (fun ω ↦ Real.exp ((W ω) ^ 2 / s ^ 2)) P)
    (hW_sg : P[fun ω ↦ Real.exp ((W ω) ^ 2 / s ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1)
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * W ω)) P ∧
      P[fun ω ↦ Real.exp (t * W ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp ((t * s) ^ 2 / 2 + 1 / 2) := by
  have htW_int := integrable_exp_mul_of_integrable_exp_sq hs hW_meas hW_int t
  set r := Real.sqrt (Real.exp 1)
  set c₁ := Real.exp ((t * s) ^ 2 / 2) / (2 * r); set c₂ := Real.exp ((t * s) ^ 2 / 2) * (r / 2)
  have hpt : ∀ ω, Real.exp (t * W ω) ≤ c₂ + c₁ * Real.exp ((W ω) ^ 2 / s ^ 2) := fun ω ↦ by
    have hmul : t * W ω = (t * s) * (W ω / s) := by field_simp [hs.ne']
    have h1 : Real.exp (t * W ω) ≤
        Real.exp ((t * s) ^ 2 / 2) * Real.exp ((W ω / s) ^ 2 / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp, hmul]; nlinarith [sq_nonneg (t * s - W ω / s)]
    have h2 : Real.exp ((W ω / s) ^ 2 / 2) ≤ Real.exp ((W ω) ^ 2 / s ^ 2) / (2 * r) + r / 2 := by
      simpa only [div_pow] using sqrt_exp_sq_le (y := W ω / s)
    calc Real.exp (t * W ω)
        ≤ Real.exp ((t * s) ^ 2 / 2) * (Real.exp ((W ω) ^ 2 / s ^ 2) / (2 * r) + r / 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      _ = c₂ + c₁ * Real.exp ((W ω) ^ 2 / s ^ 2) := by dsimp [c₁, c₂]; ring
  have hce := condExp_le_add_mul_of_condExp_le hm htW_int hW_int (by positivity : 0 ≤ c₁) hpt
    hW_sg
  have hsqrt_eq : Real.exp (1 / 2) = r := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq (Real.exp _), ← Real.exp_add]; ring_nf
  have hr_sq : r * r = Real.exp 1 := Real.mul_self_sqrt (Real.exp_pos 1).le
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have halg : c₂ + c₁ * Real.exp 1 = Real.exp ((t * s) ^ 2 / 2 + 1 / 2) := by
    rw [Real.exp_add, hsqrt_eq]; dsimp [c₁, c₂]; rw [← hr_sq]; field_simp [hr_pos.ne']; ring
  exact ⟨htW_int, hce.trans_eq (by simp only [halg]; rfl)⟩

private theorem condExp_exp_mul_sub_mul_le_of_abs_le_one {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {s t : ℝ} (hs : 0 < s)
    (hts : |t * s| ≤ 1) {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2)) P)
    (hZ_sg : P[fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1) :
    P[fun ω ↦ Real.exp (t * Z ω) - t * Z ω | m] ≤ᵐ[P] fun _ ↦ Real.exp (t ^ 2 * s ^ 2) := by
  have hdiff_int := (integrable_exp_mul_of_integrable_exp_sq hs hZ_meas hZ_int t).sub
    ((integrable_of_integrable_exp_sq hs hZ_meas hZ_int).const_mul t)
  set c : ℝ := (t * s) ^ 2 * Real.exp (-1)
  have hpt : ∀ ω, Real.exp (t * Z ω) - t * Z ω ≤ 1 + c * Real.exp ((Z ω) ^ 2 / s ^ 2) :=
    fun ω ↦ by
      have h1 := exp_mul_sub_one_sub_mul_le (u := t * s) (y := Z ω / s) hts
      have hmul : (t * s) * (Z ω / s) = t * Z ω := by field_simp [hs.ne']
      have hsq : (Z ω / s) ^ 2 - 1 = -1 + (Z ω) ^ 2 / s ^ 2 := by rw [div_pow]; ring
      rw [hmul, hsq, Real.exp_add] at h1; dsimp [c]; linarith
  have hce := condExp_le_add_mul_of_condExp_le hm hdiff_int hZ_int (by positivity : 0 ≤ c) hpt
    hZ_sg
  have hexp_cancel : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hc_eq : c * Real.exp 1 = (t * s) ^ 2 := by dsimp [c]; rw [mul_assoc, hexp_cancel, mul_one]
  exact hce.trans (Filter.Eventually.of_forall fun _ ↦ by
    rw [hc_eq]; linarith [Real.add_one_le_exp (t ^ 2 * s ^ 2)])

/-- **Conditional scalar sub-Gaussian MGF bridge:**
$\mathbb{E}[\exp(t Z) \mid m] \le \exp(t^2 s^2)$ a.e. -/
theorem condExp_exp_mul_le_of_condExp_exp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {s : ℝ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z P) (hZ_cond : P[Z | m] =ᵐ[P] 0)
    (hZ_int : Integrable (fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2)) P)
    (hZ_sg : P[fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1)
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Z ω)) P ∧
      P[fun ω ↦ Real.exp (t * Z ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (t ^ 2 * s ^ 2) := by
  have htZ_int := integrable_exp_mul_of_integrable_exp_sq hs hZ_meas hZ_int t
  refine ⟨htZ_int, ?_⟩
  rcases le_total 1 |t * s| with hts | hts
  · have husq : 1 ≤ (t * s) ^ 2 := by
      simpa only [one_pow, sq_abs] using (sq_le_sq₀ zero_le_one (abs_nonneg (t * s))).mpr hts
    have hce := (condExp_exp_mul_le_half_add_half_of_condExp_exp_sq_le hm hs hZ_meas hZ_int hZ_sg
      t).2
    exact hce.trans (Filter.Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr (by nlinarith))
  · have hZ_int' := integrable_of_integrable_exp_sq hs hZ_meas hZ_int
    have hce := condExp_exp_mul_sub_mul_le_of_abs_le_one hm hs hts hZ_meas hZ_int hZ_sg
    have hsub := condExp_sub htZ_int (hZ_int'.const_mul t) m (μ := P)
    have hsmul := condExp_smul t Z m (μ := P)
    filter_upwards [hce, hsub, hsmul, hZ_cond] with ω h1 h2 h3 h4
    change P[fun ω ↦ Real.exp (t * Z ω) - t * Z ω | m] ω =
      P[fun ω ↦ Real.exp (t * Z ω) | m] ω - P[fun ω ↦ t * Z ω | m] ω at h2
    have h3' : P[fun ω ↦ t * Z ω | m] ω = t * P[Z | m] ω := h3
    have h4' : P[Z | m] ω = 0 := h4
    rw [h3', h4', mul_zero, sub_zero] at h2; exact h2 ▸ h1

/-- **Factor-$2$ conditional scalar sub-Gaussian MGF bridge.** -/
theorem condExp_exp_mul_le_two_mul_of_condExp_exp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {s : ℝ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z P) (hZ_cond : P[Z | m] =ᵐ[P] 0)
    (hZ_int : Integrable (fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2)) P)
    (hZ_sg : P[fun ω ↦ Real.exp ((Z ω) ^ 2 / s ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1)
    (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Z ω)) P ∧
      P[fun ω ↦ Real.exp (t * Z ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (2 * t ^ 2 * s ^ 2) := by
  obtain ⟨hint, hce⟩ :=
    condExp_exp_mul_le_of_condExp_exp_sq_le hm hs hZ_meas hZ_cond hZ_int hZ_sg t
  exact ⟨hint, hce.trans (Filter.Eventually.of_forall fun _ ↦
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t * s)]))⟩

/-- **Uncentered $\exp(t W) - t W$ conditional bound for nonnegative $W$.** -/
theorem condExp_exp_mul_sub_mul_le_of_condExp_exp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {s : ℝ} (hs : 0 < s) {W : Ω → ℝ}
    (hW_meas : AEMeasurable W P) (hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω)
    (hW_int : Integrable (fun ω ↦ Real.exp ((W ω) ^ 2 / s ^ 2)) P)
    (hW_sg : P[fun ω ↦ Real.exp ((W ω) ^ 2 / s ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (t * W ω) - t * W ω) P ∧
      P[fun ω ↦ Real.exp (t * W ω) - t * W ω | m] ≤ᵐ[P] fun _ ↦ Real.exp (t ^ 2 * s ^ 2) := by
  have htW_int := integrable_exp_mul_of_integrable_exp_sq hs hW_meas hW_int t
  have hdiff_int := htW_int.sub ((integrable_of_integrable_exp_sq hs hW_meas hW_int).const_mul t)
  refine ⟨hdiff_int, ?_⟩
  rcases le_total 1 (t * s) with hts | hts
  · have hmono := condExp_mono (m := m) hdiff_int htW_int
      (hW_nonneg.mono fun ω hω ↦ by
        change Real.exp (t * W ω) - t * W ω ≤ Real.exp (t * W ω)
        linarith [mul_nonneg ht hω])
    have hce := (condExp_exp_mul_le_half_add_half_of_condExp_exp_sq_le hm hs hW_meas hW_int hW_sg
      t).2
    have h1 : 1 ≤ (t * s) ^ 2 := by nlinarith
    exact hmono.trans (hce.trans (Filter.Eventually.of_forall fun _ ↦
      Real.exp_le_exp.mpr (by nlinarith)))
  · exact condExp_exp_mul_sub_mul_le_of_abs_le_one hm hs
      (by rwa [abs_of_nonneg (mul_nonneg ht hs.le)]) hW_meas hW_int hW_sg

end ScalarSubGaussianBridge

end Papers.arxiv_2505_06053
