module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.MeasureEquilibrium

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrated Euler–Lagrange Equation, Atomlessness, and Global `C²` Regularity

Global regularity theory under standard Lean axioms for weak equilibrium inverse deformations
$h \in \mathcal{K} \subset H^2(0, \lambda)$: distributional integration yielding the global
du Bois-Reymond constant `duBoisReymondConst`, atomlessness of the equilibrium measure $\mu$,
upgrading $h$ to $C^2([0, \lambda])$, and natural boundary and broken-set curvature vanishing
$h''(0) = h''(\lambda) = 0$ and $h''(y_0) = 0$ for all $y_0 \in \mathcal{B}_h$.

## Main declarations

* `Papers.arxiv_2512_04479.duBoisReymondConst`,
  `Papers.arxiv_2512_04479.exists_duBoisReymond_constants_of_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.eq_duBoisReymondConst_of_ae_eq`.
* `Papers.arxiv_2512_04479.measure_singleton_eq_zero_of_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.contDiffOn_two_Icc_of_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.contDiffOn_two_Icc_of_isEquilibrium`,
  `Papers.arxiv_2512_04479.contDiffOn_two_Ioo_of_isEquilibrium`,
  `Papers.arxiv_2512_04479.integrated_eulerLagrange_Icc_of_isMeasureEquilibrium`,
  `Papers.arxiv_2512_04479.iteratedDeriv_two_eq_iteratedDerivWithin_Icc`,
  `Papers.arxiv_2512_04479.invDefCurv_ae_eq_iteratedDeriv_two`,
  `Papers.arxiv_2512_04479.iteratedDeriv_two_zero_of_isEquilibrium`,
  `Papers.arxiv_2512_04479.iteratedDeriv_two_lam_of_isEquilibrium`,
  `Papers.arxiv_2512_04479.iteratedDerivWithin_two_eq_zero_of_mem_brokenSet`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 2.2, Proposition 2.1 (`\label{propEL}`, `\eqref{th3dev}` and global $C^2$
    regularity): `duBoisReymondConst`, `exists_duBoisReymond_constants_of_isMeasureEquilibrium`,
    `eq_duBoisReymondConst_of_ae_eq`, `measure_singleton_eq_zero_of_isMeasureEquilibrium`,
    `contDiffOn_two_Icc_of_isEquilibrium`, `contDiffOn_two_Ioo_of_isEquilibrium`,
    `integrated_eulerLagrange_Icc_of_isMeasureEquilibrium`, `invDefCurv_ae_eq_iteratedDeriv_two`,
    `iteratedDeriv_two_zero_of_isEquilibrium`, `iteratedDeriv_two_lam_of_isEquilibrium`,
    `iteratedDerivWithin_two_eq_zero_of_mem_brokenSet`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 2. Integrated Euler–Lagrange Identity, Atomlessness, `C²` Regularity & Natural BCs -/

section GlobalRegularity

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooGlobalReg : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- The global Euler–Lagrange integration constant
`C₁ = ((∫_0^lam S*(h'(ξ)) dξ) - μ([0, lam])) / lam` associated with `(h, μ)`. -/
def duBoisReymondConst (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam) (μ : Measure ℝ) : ℝ :=
  ((∫ ξ in (0 : ℝ)..lam, invStress W_star (invDefStrain hlam h ξ)) - μ.real (Icc 0 lam)) / lam

theorem duBoisReymondConst_def (W_star : ℝ → ℝ) (hlam : 0 < lam) (h : BarH2 lam)
    (μ : Measure ℝ) :
    duBoisReymondConst W_star hlam h μ =
      ((∫ ξ in (0 : ℝ)..lam, invStress W_star (invDefStrain hlam h ξ)) -
        μ.real (Icc 0 lam)) / lam := by rfl

/-- Fubini swap on `(0, lam) × ℝ` for a finite measure `μ` supported in `[0, lam]`:
`∫_0^lam μ((-∞, y]) g(y) dy = ∫ (∫_z^lam g(y) dy) dμ(z)`. -/
private lemma integral_measureReal_Iic_mul (hlam : 0 < lam) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_compl : μ (Icc 0 lam)ᶜ = 0) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 lam) volume) :
    ∫ y in (0 : ℝ)..lam, μ.real (Iic y) * g y = ∫ z, (∫ y in z..lam, g y) ∂μ := by
  let ν₁ := volume.restrict (Ioo 0 lam)
  let F : ℝ → ℝ → ℝ := fun y z ↦ if z ≤ y then g y else 0
  have hF_eq : Function.uncurry F =
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} fun p : ℝ × ℝ ↦ g p.1 := by
    ext ⟨y, z⟩; by_cases h : z ≤ y <;> simp [F, h]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν₁.prod μ) := by
    rw [hF_eq]
    exact (hg.aestronglyMeasurable.comp_fst).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hF_int : Integrable (Function.uncurry F) (ν₁.prod μ) := by
    refine (hg.norm.mul_prod (integrable_const (1 : ℝ))).mono' hF_meas
      (Eventually.of_forall fun p ↦ ?_)
    rw [hF_eq]
    by_cases hp : p.2 ≤ p.1 <;> simp [hp]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS : ∫ y in (0 : ℝ)..lam, μ.real (Iic y) * g y = ∫ y, (∫ z, F y z ∂μ) ∂ν₁ := by
    rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have heq : (fun z ↦ F y z) = (Iic y).indicator fun _ ↦ g y := by
      ext z; by_cases hz : z ≤ y <;> simp [F, hz]
    dsimp only
    rw [heq, MeasureTheory.integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  rw [hLHS, hswap]
  have hμ_restr : μ.restrict (Icc 0 lam) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ_compl)
  rw [← hμ_restr]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [intervalIntegral.integral_of_le hz.2]
  have hset : ∫ y in Ioo 0 lam, F y z = ∫ y in Ioc z lam, g y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume z, Measure.ae_ne volume lam] with y hnez hnel
    by_cases hyIoc : y ∈ Ioc z lam
    · have hyIoo : y ∈ Ioo 0 lam := ⟨lt_of_le_of_lt hz.1 hyIoc.1, lt_of_le_of_ne hyIoc.2 hnel⟩
      have hzy : z ≤ y := hyIoc.1.le
      simp [F, hyIoc, hyIoo, hzy]
    · have hnot : ¬ (y ∈ Ioo 0 lam ∧ z ≤ y) := fun ⟨hyIoo, hzy⟩ ↦
        hyIoc ⟨lt_of_le_of_ne hzy hnez.symm, hyIoo.2.le⟩
      by_cases hyIoo : y ∈ Ioo 0 lam
      · have hzy : ¬ z ≤ y := fun h ↦ hnot ⟨hyIoo, h⟩
        simp [F, hyIoc, hyIoo, hzy]
      · simp [F, hyIoc, hyIoo]
  exact hset

/-- **Distributional Euler–Lagrange integration**: for any measure equilibrium `(h, μ)`, there exist
constants `C₁, C₂ : ℝ` such that `ε ^ 2 * invDefCurv h y = ∫_0^y S*(h'(ξ)) dξ - C₁ y - C₂ -
μ((-∞, y])` for Lebesgue-almost every `y ∈ (0, lam)`. -/
theorem exists_duBoisReymond_constants_of_isMeasureEquilibrium {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) :
    ∃ C₁ C₂ : ℝ, ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      ε ^ 2 * invDefCurv h y =
        (∫ ξ in (0 : ℝ)..y, invStress W_star (invDefStrain hlam h ξ)) -
          C₁ * y - C₂ - μ.real (Iic y) := by
  obtain ⟨hh, hμ_fin, -, hμ_supp, hEL⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hμ_broken_compl : μ (brokenSet hlam h)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hμ_supp) Measure.measure_compl_support
  have hμ_restr : μ.restrict (brokenSet hlam h) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ_broken_compl)
  have hμ_Icc_compl : μ (Icc 0 lam)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
      Measure.measure_compl_support
  obtain ⟨χ₀, hχ_smooth, -, -, -, hχ_good, hχ_int⟩ := exists_goodSet_unit_bump hlam hh
  have hχ_broken : ∀ y ∈ brokenSet hlam h, χ₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hm' ↦
      (disjoint_left.mp (disjoint_brokenSet_goodSet hlam h) hy) (hχ_good hm')
  let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  have hdχ_cont : Continuous (deriv χ₀) := (hχ_smooth.of_le (by simp)).continuous_deriv le_rfl
  let C₁ : ℝ := ∫ y in (0 : ℝ)..lam, (ε ^ 2 * invDefCurv h y * deriv χ₀ y + S y * χ₀ y)
  let PS : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, S ξ
  have hPS_deriv : ∀ y, HasDerivAt PS (S y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
      (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt
  have hPS_cont : Continuous PS :=
    continuous_iff_continuousAt.mpr fun y ↦ (hPS_deriv y).continuousAt
  let Φ : ℝ → ℝ := fun y ↦ ε ^ 2 * invDefCurv h y - PS y + C₁ * y + μ.real (Iic y)
  have hΦ_int : IntegrableOn Φ (Ioo 0 lam) volume := by
    have h1 : IntegrableOn (fun y ↦ ε ^ 2 * invDefCurv h y) (Ioo 0 lam) volume :=
      ((memLp_invDefCurv h).integrable one_le_two).const_mul (ε ^ 2)
    have h2 : IntegrableOn (fun y ↦ PS y) (Ioo 0 lam) volume :=
      hPS_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h3 : IntegrableOn (fun y : ℝ ↦ C₁ * y) (Ioo 0 lam) volume :=
      (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h4 : IntegrableOn (fun y ↦ μ.real (Iic y)) (Ioo 0 lam) volume := by
      have hm_mon : Monotone (fun y : ℝ ↦ μ.real (Iic y)) := fun a b hab ↦
        measureReal_mono (Iic_subset_Iic.2 hab)
      refine (integrableOn_const (C := μ.real univ) (by simp)).mono'
        hm_mon.measurable.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    exact ((h1.sub h2).add h3).add h4
  have hweak0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩ Φ 0 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hΦ_int.locallyIntegrableOn,
        locallyIntegrableOn_const 0, fun θ ↦ ?_⟩
    have hθ_smooth : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
    have hθ_tsupp : tsupport (θ : ℝ → ℝ) ⊆ Ioo 0 lam := θ.tsupport_subset
    have hθ0 : (θ : ℝ → ℝ) 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm' ↦ lt_irrefl 0 (hθ_tsupp hm').1
    have hθl : (θ : ℝ → ℝ) lam = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm' ↦ lt_irrefl lam (hθ_tsupp hm').2
    let cθ : ℝ := ∫ t in (0 : ℝ)..lam, (θ : ℝ → ℝ) t
    let w : ℝ → ℝ := fun y ↦ (θ : ℝ → ℝ) y - cθ * χ₀ y
    have hw_smooth : ContDiff ℝ ∞ w := hθ_smooth.sub (contDiff_const.mul hχ_smooth)
    let g : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, w s
    have hg_deriv : ∀ y, HasDerivAt g (w y) y := fun y ↦
      intervalIntegral.integral_hasDerivAt_right (hw_smooth.continuous.intervalIntegrable 0 y)
        (hw_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
        hw_smooth.continuous.continuousAt
    have hg_smooth : ContDiff ℝ ∞ g :=
      contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hg_deriv y).differentiableAt,
        (funext fun y ↦ (hg_deriv y).deriv) ▸ hw_smooth⟩
    obtain ⟨ψ, hψ_val, hψ_strain, hψ_curv⟩ :=
      exists_barH2_of_contDiffOn_Icc hlam (hg_smooth.of_le (by simp)).contDiffOn
    have hψ_mem : ψ ∈ testSubmodule hlam := by
      rw [mem_testSubmodule_iff, hψ_val 0 (left_mem_Icc.2 hlam.le),
        hψ_val lam (right_mem_Icc.2 hlam.le)]
      refine ⟨intervalIntegral.integral_same, ?_⟩
      have hsub_int : ∫ s in (0 : ℝ)..lam, ((θ : ℝ → ℝ) s - cθ * χ₀ s) =
          (∫ s in (0 : ℝ)..lam, (θ : ℝ → ℝ) s) - ∫ s in (0 : ℝ)..lam, cθ * χ₀ s :=
        intervalIntegral.integral_sub (hθ_smooth.continuous.intervalIntegrable 0 lam)
          ((continuous_const.mul hχ_smooth.continuous).intervalIntegrable 0 lam)
      change ∫ s in (0 : ℝ)..lam, ((θ : ℝ → ℝ) s - cθ * χ₀ s) = 0
      rw [hsub_int, intervalIntegral.integral_const_mul, hχ_int, mul_one, sub_self]
    have hψ_strain_eq : ∀ y ∈ Icc 0 lam, invDefStrain hlam ψ y = w y := fun y hy ↦ by
      rw [hψ_strain y hy, (hg_deriv y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam y hy)]
    have hψ_curv_ae : invDefCurv ψ =ᵐ[volume.restrict (Ioo 0 lam)]
        fun y ↦ deriv (θ : ℝ → ℝ) y - cθ * deriv χ₀ y := by
      refine hψ_curv.trans (Eventually.of_forall fun y ↦ ?_)
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hg_deriv t).deriv]
      exact (((hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero y)
        |>.hasDerivAt.sub (((hχ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
          one_ne_zero y).hasDerivAt.const_mul cθ)).deriv
    -- Evaluate `hEL ψ hψ_mem`.
    have hRHS_μ : ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ = ∫ y, (θ : ℝ → ℝ) y ∂μ := by
      have hcongr : ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ =
          ∫ y in brokenSet hlam h, (θ : ℝ → ℝ) y ∂μ := by
        refine setIntegral_congr_fun (measurableSet_brokenSet hlam h) fun y hy ↦ ?_
        rw [hψ_strain_eq y ((mem_brokenSet_iff hlam h y).1 hy).1]
        dsimp [w]; rw [hχ_broken y hy, mul_zero, sub_zero]
      rw [hcongr, hμ_restr]
    have hdθ_cont : Continuous (deriv (θ : ℝ → ℝ)) :=
      (hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_deriv le_rfl
    have hint_θ : IntervalIntegrable
        (fun y ↦ ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y + S y * (θ : ℝ → ℝ) y)
        volume 0 lam := by
      have h1 : IntegrableOn (fun y ↦ (ε ^ 2 * invDefCurv h y) * deriv (θ : ℝ → ℝ) y)
          (Ioo 0 lam) volume :=
        ((memLp_invDefCurv h).const_mul (ε ^ 2)).integrable_mul
          (hdθ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 h1).add
        ((hS_cont.mul hθ_smooth.continuous).intervalIntegrable 0 lam)
    have hint_χ : IntervalIntegrable
        (fun y ↦ ε ^ 2 * invDefCurv h y * deriv χ₀ y + S y * χ₀ y) volume 0 lam := by
      have h1 : IntegrableOn (fun y ↦ (ε ^ 2 * invDefCurv h y) * deriv χ₀ y)
          (Ioo 0 lam) volume :=
        ((memLp_invDefCurv h).const_mul (ε ^ 2)).integrable_mul
          (hdχ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 h1).add
        ((hS_cont.mul hχ_smooth.continuous).intervalIntegrable 0 lam)
    have hLHS_fv : firstVariation ε W_star hlam h ψ =
        (∫ y in (0 : ℝ)..lam,
          (ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y + S y * (θ : ℝ → ℝ) y)) - cθ * C₁ := by
      rw [firstVariation_def]
      have hc : ∫ y in (0 : ℝ)..lam,
          (ε ^ 2 * invDefCurv h y * invDefCurv ψ y + S y * invDefStrain hlam ψ y) =
          ∫ y in (0 : ℝ)..lam,
            ((ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y + S y * (θ : ℝ → ℝ) y) -
              cθ * (ε ^ 2 * invDefCurv h y * deriv χ₀ y + S y * χ₀ y)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hψ_curv_ae,
          Measure.ae_ne volume lam] with y hcy hne hyIoc
        rw [uIoc_of_le hlam.le] at hyIoc
        have hyIoo : y ∈ Ioo 0 lam := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
        rw [hcy hyIoo, hψ_strain_eq y (Ioo_subset_Icc_self hyIoo)]
        dsimp [w]; ring
      rw [hc, intervalIntegral.integral_sub hint_θ (hint_χ.const_mul cθ),
        intervalIntegral.integral_const_mul]
    have heq_θ : (∫ y in (0 : ℝ)..lam,
        (ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y + S y * (θ : ℝ → ℝ) y)) - cθ * C₁ =
        ∫ y, (θ : ℝ → ℝ) y ∂μ := by
      rw [← hLHS_fv, ← hRHS_μ]; exact hEL ψ hψ_mem
    -- Rewrite IBP and Fubini on `[0, lam]`.
    have hibp_PS : ∫ y in (0 : ℝ)..lam, (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y =
        (∫ y in (0 : ℝ)..lam, S y * (θ : ℝ → ℝ) y) - cθ * C₁ := by
      have hd_prod : ∀ y ∈ uIcc 0 lam, HasDerivAt (fun t ↦ (-PS t + C₁ * t) * (θ : ℝ → ℝ) t)
          ((-S y + C₁) * (θ : ℝ → ℝ) y + (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y) y := fun y _ ↦ by
        have hd1 : HasDerivAt (fun t ↦ -PS t + C₁ * t) (-S y + C₁) y := by
          have h1 : HasDerivAt (fun t ↦ -PS t) (-S y) y := (hPS_deriv y).fun_neg
          have h2 : HasDerivAt (fun t ↦ C₁ * t) C₁ y := by
            simpa [mul_one] using (hasDerivAt_id y).const_mul C₁
          exact h1.fun_add h2
        have hd2 : HasDerivAt (θ : ℝ → ℝ) (deriv (θ : ℝ → ℝ) y) y :=
          ((hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero y)
            |>.hasDerivAt
        exact hd1.mul hd2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod
        ((((hS_cont.neg.add continuous_const).mul hθ_smooth.continuous).add
          ((hPS_cont.neg.add (continuous_const.mul continuous_id)).mul
            hdθ_cont)).intervalIntegrable 0 lam)
      have hadd_f : ∫ y in (0 : ℝ)..lam,
          ((-S y + C₁) * (θ : ℝ → ℝ) y + (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y) =
          (∫ y in (0 : ℝ)..lam, (-S y + C₁) * (θ : ℝ → ℝ) y) +
            ∫ y in (0 : ℝ)..lam, (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y :=
        intervalIntegral.integral_add
          (((hS_cont.neg.add continuous_const).mul hθ_smooth.continuous).intervalIntegrable 0 lam)
          (((hPS_cont.neg.add (continuous_const.mul continuous_id)).mul hdθ_cont).intervalIntegrable
            0 lam)
      rw [hθ0, hθl, mul_zero, mul_zero, sub_self, hadd_f] at hftc
      have hsplit : ∫ y in (0 : ℝ)..lam, (-S y + C₁) * (θ : ℝ → ℝ) y =
          -(∫ y in (0 : ℝ)..lam, S y * (θ : ℝ → ℝ) y) + cθ * C₁ := by
        have heq1 : (fun y ↦ (-S y + C₁) * (θ : ℝ → ℝ) y) =
            fun y ↦ -(S y * (θ : ℝ → ℝ) y) + C₁ * (θ : ℝ → ℝ) y := funext fun y ↦ by ring
        have hi1 : IntervalIntegrable (fun y ↦ -(S y * (θ : ℝ → ℝ) y)) volume 0 lam :=
          (hS_cont.mul hθ_smooth.continuous).neg.intervalIntegrable 0 lam
        have hi2 : IntervalIntegrable (fun y ↦ C₁ * (θ : ℝ → ℝ) y) volume 0 lam :=
          (continuous_const.mul hθ_smooth.continuous).intervalIntegrable 0 lam
        rw [heq1, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        dsimp [cθ]; ring
      linarith
    have hfub_μ : ∫ y in (0 : ℝ)..lam, μ.real (Iic y) * deriv (θ : ℝ → ℝ) y =
        -∫ z, (θ : ℝ → ℝ) z ∂μ := by
      rw [integral_measureReal_Iic_mul hlam hμ_Icc_compl
        (hdθ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
      have hftc_z : ∀ z, ∫ y in z..lam, deriv (θ : ℝ → ℝ) y = -(θ : ℝ → ℝ) z := fun z ↦ by
        rw [intervalIntegral.integral_deriv_eq_sub
          (fun x _ ↦ (hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
            one_ne_zero x)
          (hdθ_cont.intervalIntegrable z lam), hθl, zero_sub]
      simp only [hftc_z, MeasureTheory.integral_neg]
    -- Assemble `∫ ℝ, lineDeriv θ 1 • Φ = 0`.
    have hsupp_out : ∀ y ∉ Ioo 0 lam, lineDeriv ℝ (θ : ℝ → ℝ) y 1 • Φ y = 0 := fun y hy ↦ by
      have hd0 : deriv (θ : ℝ → ℝ) y = 0 :=
        Function.notMem_support.1 fun hm' ↦ hy (hθ_tsupp (support_deriv_subset hm'))
      simp [hd0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_out,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlam.le]
    have h0_rhs : -∫ x, (θ : ℝ → ℝ) x • (0 : ℝ → ℝ) x = 0 := by simp
    rw [h0_rhs]
    have hlin : ∫ y in (0 : ℝ)..lam, lineDeriv ℝ (θ : ℝ → ℝ) y 1 • Φ y =
        ∫ y in (0 : ℝ)..lam, Φ y * deriv (θ : ℝ → ℝ) y := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [smul_eq_mul, mul_comm]
    rw [hlin]
    have hint1 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y)
        volume 0 lam := by
      have h1 : IntegrableOn (fun y ↦ (ε ^ 2 * invDefCurv h y) * deriv (θ : ℝ → ℝ) y)
          (Ioo 0 lam) volume :=
        ((memLp_invDefCurv h).const_mul (ε ^ 2)).integrable_mul
          (hdθ_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2)
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 h1
    have hint2 : IntervalIntegrable (fun y ↦ (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y)
        volume 0 lam :=
      ((hPS_cont.neg.add (continuous_const.mul continuous_id)).mul hdθ_cont).intervalIntegrable
        0 lam
    have hint3 : IntervalIntegrable (fun y ↦ μ.real (Iic y) * deriv (θ : ℝ → ℝ) y)
        volume 0 lam := by
      have hm_mon : Monotone (fun y : ℝ ↦ μ.real (Iic y)) := fun a b hab ↦
        measureReal_mono (Iic_subset_Iic.2 hab)
      have h4 : IntegrableOn (fun y ↦ μ.real (Iic y) * deriv (θ : ℝ → ℝ) y) (Ioo 0 lam) volume := by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := lam)).exists_bound_of_continuousOn
          hdθ_cont.continuousOn
        refine (integrableOn_const (C := μ.real univ * |M|) (by simp)).mono'
          (hm_mon.measurable.aestronglyMeasurable.mul
            hdθ_cont.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [norm_mul, Real.norm_eq_abs (μ.real _), abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul (measureReal_mono (subset_univ _))
          ((hM y (Ioo_subset_Icc_self hy)).trans (le_abs_self M)) (norm_nonneg _)
          measureReal_nonneg
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 h4
    have hsplit_Φ : (fun y ↦ Φ y * deriv (θ : ℝ → ℝ) y) =
        fun y ↦ (ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y +
          (-PS y + C₁ * y) * deriv (θ : ℝ → ℝ) y) + μ.real (Iic y) * deriv (θ : ℝ → ℝ) y :=
      funext fun y ↦ by dsimp [Φ]; ring
    have hsplit_θ : ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y + S y * (θ : ℝ → ℝ) y) =
        (∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv h y * deriv (θ : ℝ → ℝ) y) +
          ∫ y in (0 : ℝ)..lam, S y * (θ : ℝ → ℝ) y :=
      intervalIntegral.integral_add hint1
        ((hS_cont.mul hθ_smooth.continuous).intervalIntegrable 0 lam)
    rw [hsplit_Φ, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, hibp_PS, hfub_μ]
    linarith [heq_θ, hsplit_θ]
  obtain ⟨c, hc⟩ := hweak0.exists_ae_eq_const
  refine ⟨C₁, -c, ?_⟩
  filter_upwards [hc] with y hy
  dsimp [Φ, PS, S] at hy
  linarith

/-- Uniqueness and boundary identification of the integration constants: any `(C₁, C₂)` satisfying
the integrated Euler–Lagrange equation almost everywhere on `(0, lam)` must have `C₂ = 0` and
`C₁ = duBoisReymondConst W_star hlam h μ`. -/
theorem eq_duBoisReymondConst_of_ae_eq {ε : ℝ} {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {μ : Measure ℝ}
    (hm : IsMeasureEquilibrium ε W_star hlam h μ) {C₁ C₂ : ℝ}
    (hEL_ae : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      ε ^ 2 * invDefCurv h y =
        (∫ ξ in (0 : ℝ)..y, invStress W_star (invDefStrain hlam h ξ)) -
          C₁ * y - C₂ - μ.real (Iic y)) :
    C₁ = duBoisReymondConst W_star hlam h μ ∧ C₂ = 0 := by
  obtain ⟨-, hμ_fin, -, hμ_supp, hEL_test⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hμ_broken_compl : μ (brokenSet hlam h)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hμ_supp) Measure.measure_compl_support
  have hμ_restr : μ.restrict (brokenSet hlam h) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ_broken_compl)
  have hμ_Icc_compl : μ (Icc 0 lam)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
      Measure.measure_compl_support
  let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  let P : ℝ → ℝ := fun y ↦ (∫ ξ in (0 : ℝ)..y, S ξ) - C₁ * y - C₂
  have hP_deriv : ∀ y, HasDerivAt P (S y - C₁) y := fun y ↦ by
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
      (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt
    simpa [P] using (hd1.sub ((hasDerivAt_id y).const_mul C₁)).sub_const C₂
  have hP_c1 : ContDiff ℝ 1 P :=
    contDiff_one_iff_deriv.2 ⟨fun y ↦ (hP_deriv y).differentiableAt,
      (funext fun y ↦ (hP_deriv y).deriv) ▸ (hS_cont.sub continuous_const)⟩
  -- For every `ψ ∈ testSubmodule hlam`, boundary terms vanish:
  have hbdy : ∀ ψ ∈ testSubmodule hlam,
      (P lam - μ.real (Icc 0 lam)) * invDefStrain hlam ψ lam +
        C₂ * invDefStrain hlam ψ 0 = 0 := by
    intro ψ hψ
    obtain ⟨hψ0, hψl⟩ := (mem_testSubmodule_iff hlam ψ).1 hψ
    let wψ := TauCeti.Wkp.derivW1pL 0 lam 2 ψ
    have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
        (TauCeti.W1p.value wψ) (TauCeti.W1p.gradient wψ) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn wψ).hasWeakLineDerivOn (1 : ℝ)
    have hgrad_int : IntegrableOn (TauCeti.W1p.gradient wψ) (Ioo 0 lam) volume :=
      (Lp.memLp (TauCeti.W1p.gradient wψ)).integrable one_le_two
    have hrep_ae : (TauCeti.W1p.value wψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
        invDefStrain hlam ψ := by
      dsimp only [wψ]
      rw [TauCeti.Wkp.value_derivW1pL]
      exact gradient_lowerOrder_ae_eq_invDefStrain hlam ψ
    have hibp := hw_line.integral_deriv_smul_eq_sub hgrad_int
      (continuous_invDefStrain hlam ψ).continuousOn hrep_ae hlam.le hP_c1
    simp only [smul_eq_mul] at hibp
    have hP0 : P 0 = -C₂ := by simp [P]
    have hibp_curv : ∫ y in (0 : ℝ)..lam, P y * invDefCurv ψ y =
        ∫ y in (0 : ℝ)..lam, P y * TauCeti.W1p.gradient wψ y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (TauCeti.Wkp.gradient_derivW1pL_ae ψ),
        Measure.ae_ne volume lam] with y hy hne hyIoc
      rw [uIoc_of_le hlam.le] at hyIoc
      rw [invDefCurv_def, hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩]
    have hderivP : ∫ y in (0 : ℝ)..lam, deriv P y * invDefStrain hlam ψ y =
        ∫ y in (0 : ℝ)..lam, S y * invDefStrain hlam ψ y := by
      have heq_d : (fun y ↦ deriv P y * invDefStrain hlam ψ y) =
          fun y ↦ S y * invDefStrain hlam ψ y - C₁ * invDefStrain hlam ψ y :=
        funext fun y ↦ by rw [(hP_deriv y).deriv]; ring
      have hsub_int : ∫ y in (0 : ℝ)..lam,
            (S y * invDefStrain hlam ψ y - C₁ * invDefStrain hlam ψ y) =
          (∫ y in (0 : ℝ)..lam, S y * invDefStrain hlam ψ y) -
            ∫ y in (0 : ℝ)..lam, C₁ * invDefStrain hlam ψ y :=
        intervalIntegral.integral_sub
          ((hS_cont.mul (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam)
          ((continuous_const.mul (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam)
      rw [heq_d, hsub_int, intervalIntegral.integral_const_mul,
        integral_invDefStrain_eq_sub hlam ψ (left_mem_Icc.2 hlam.le) (right_mem_Icc.2 hlam.le),
        hψl, hψ0, sub_self, mul_zero, sub_zero]
    have hfub : ∫ y in (0 : ℝ)..lam, μ.real (Iic y) * invDefCurv ψ y =
        μ.real (Icc 0 lam) * invDefStrain hlam ψ lam - ∫ z, invDefStrain hlam ψ z ∂μ := by
      rw [integral_measureReal_Iic_mul hlam hμ_Icc_compl
        ((memLp_invDefCurv ψ).integrable one_le_two)]
      have hμ_eq : μ.restrict (Icc 0 lam) = μ :=
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ_Icc_compl)
      have hint_sub : ∫ z, (∫ y in z..lam, invDefCurv ψ y) ∂μ =
          ∫ z, (invDefStrain hlam ψ lam - invDefStrain hlam ψ z) ∂μ := by
        rw [← hμ_eq]
        refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
        have hftc_curv : ∫ y in z..lam, invDefCurv ψ y =
            ∫ y in z..lam, TauCeti.W1p.gradient wψ y := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
            (TauCeti.Wkp.gradient_derivW1pL_ae ψ), Measure.ae_ne volume lam] with y hy hne hyIoc
          rw [uIoc_of_le hz.2] at hyIoc
          rw [invDefCurv_def]
          exact (hy ⟨lt_of_le_of_lt hz.1 hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩).symm
        rw [hftc_curv, hw_line.integral_eq_sub hgrad_int
          (continuous_invDefStrain hlam ψ).continuousOn hrep_ae hz (right_mem_Icc.2 hlam.le)]
      have hint_strain_μ : Integrable (invDefStrain hlam ψ) μ := by
        rw [← hμ_eq]
        exact (continuous_invDefStrain hlam ψ).continuousOn.integrableOn_compact isCompact_Icc
      rw [hint_sub, integral_sub (integrable_const _) hint_strain_μ,
        MeasureTheory.integral_const, smul_eq_mul]
      have hmeas_univ : μ.real univ = μ.real (Icc 0 lam) := by
        conv_lhs => rw [← hμ_eq]
        rw [Measure.real, Measure.restrict_apply_univ]
        rfl
      rw [hmeas_univ]
    have hfv_eval : firstVariation ε W_star hlam h ψ =
        (∫ y in (0 : ℝ)..lam, (P y * invDefCurv ψ y + S y * invDefStrain hlam ψ y)) -
          ∫ y in (0 : ℝ)..lam, μ.real (Iic y) * invDefCurv ψ y := by
      rw [firstVariation_def]
      have hc : ∫ y in (0 : ℝ)..lam,
          (ε ^ 2 * invDefCurv h y * invDefCurv ψ y + S y * invDefStrain hlam ψ y) =
          ∫ y in (0 : ℝ)..lam,
            ((P y * invDefCurv ψ y + S y * invDefStrain hlam ψ y) -
              μ.real (Iic y) * invDefCurv ψ y) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hEL_ae,
          Measure.ae_ne volume lam] with y hy hne hyIoc
        rw [uIoc_of_le hlam.le] at hyIoc
        rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩]; dsimp [P, S]; ring
      have hint_Pcurv : IntervalIntegrable (fun y ↦ P y * invDefCurv ψ y) volume 0 lam :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2
          ((hP_c1.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2).integrable_mul (memLp_invDefCurv ψ))
      have hint_Sφ : IntervalIntegrable (fun y ↦ S y * invDefStrain hlam ψ y) volume 0 lam :=
        (hS_cont.mul (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam
      have hint_μcurv : IntervalIntegrable (fun y ↦ μ.real (Iic y) * invDefCurv ψ y)
          volume 0 lam := by
        have hm_mon : Monotone (fun y : ℝ ↦ μ.real (Iic y)) := fun a b hab ↦
          measureReal_mono (Iic_subset_Iic.2 hab)
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2 ?_
        refine (((memLp_invDefCurv ψ).integrable one_le_two).norm.const_mul
          (μ.real univ)).mono' (hm_mon.measurable.aestronglyMeasurable.mul
            (memLp_invDefCurv ψ).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs (μ.real _), abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (norm_nonneg _)
      rw [hc, intervalIntegral.integral_sub (hint_Pcurv.add hint_Sφ) hint_μcurv]
    have hPS_sum : ∫ y in (0 : ℝ)..lam, (P y * invDefCurv ψ y + S y * invDefStrain hlam ψ y) =
        P lam * invDefStrain hlam ψ lam + C₂ * invDefStrain hlam ψ 0 := by
      have hint_Pcurv : IntervalIntegrable (fun y ↦ P y * invDefCurv ψ y) volume 0 lam :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le).2
          ((hP_c1.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
            measurableSet_Ioo Ioo_subset_Icc_self 2).integrable_mul (memLp_invDefCurv ψ))
      have hadd_int : ∫ y in (0 : ℝ)..lam, (P y * invDefCurv ψ y + S y * invDefStrain hlam ψ y) =
          (∫ y in (0 : ℝ)..lam, P y * invDefCurv ψ y) +
            ∫ y in (0 : ℝ)..lam, S y * invDefStrain hlam ψ y :=
        intervalIntegral.integral_add hint_Pcurv
          ((hS_cont.mul (continuous_invDefStrain hlam ψ)).intervalIntegrable 0 lam)
      rw [hadd_int, hibp_curv, ← hderivP, hibp, hP0]
      ring
    have htest := hEL_test ψ hψ
    rw [hμ_restr, hfv_eval, hPS_sum, hfub] at htest
    linarith
  -- Test against `ψ₁(y) = y * (lam - y)^2` and `ψ₂(y) = y^2 * (lam - y)`.
  let g₁ : ℝ → ℝ := fun y ↦ y * (lam - y) ^ 2
  have hg₁_cd : ContDiff ℝ ∞ g₁ := contDiff_id.mul ((contDiff_const.sub contDiff_id).pow 2)
  obtain ⟨ψ₁, hψ₁_val, hψ₁_strain, -⟩ :=
    exists_barH2_of_contDiffOn_Icc hlam (hg₁_cd.of_le (by simp)).contDiffOn
  have hψ₁_mem : ψ₁ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hψ₁_val 0 (left_mem_Icc.2 hlam.le),
      hψ₁_val lam (right_mem_Icc.2 hlam.le)]
    simp [g₁]
  have hd_g₁ : ∀ y, HasDerivAt g₁ ((lam - y) ^ 2 - 2 * y * (lam - y)) y := fun y ↦ by
    have h1 := (hasDerivAt_id y).mul (((hasDerivAt_id y).const_sub lam).pow 2)
    refine h1.congr_deriv ?_; dsimp only [Pi.pow_apply, id_eq]; ring
  have hψ₁_0 : invDefStrain hlam ψ₁ 0 = lam ^ 2 := by
    rw [hψ₁_strain 0 (left_mem_Icc.2 hlam.le),
      (hd_g₁ 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam 0 (left_mem_Icc.2 hlam.le))]
    ring
  have hψ₁_l : invDefStrain hlam ψ₁ lam = 0 := by
    rw [hψ₁_strain lam (right_mem_Icc.2 hlam.le),
      (hd_g₁ lam).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlam lam (right_mem_Icc.2 hlam.le))]
    ring
  have hC₂ : C₂ = 0 := by
    have h1 := hbdy ψ₁ hψ₁_mem
    rw [hψ₁_0, hψ₁_l, mul_zero, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 hlam.ne')
  let g₂ : ℝ → ℝ := fun y ↦ y ^ 2 * (lam - y)
  have hg₂_cd : ContDiff ℝ ∞ g₂ := (contDiff_id.pow 2).mul (contDiff_const.sub contDiff_id)
  obtain ⟨ψ₂, hψ₂_val, hψ₂_strain, -⟩ :=
    exists_barH2_of_contDiffOn_Icc hlam (hg₂_cd.of_le (by simp)).contDiffOn
  have hψ₂_mem : ψ₂ ∈ testSubmodule hlam := by
    rw [mem_testSubmodule_iff, hψ₂_val 0 (left_mem_Icc.2 hlam.le),
      hψ₂_val lam (right_mem_Icc.2 hlam.le)]
    simp [g₂]
  have hd_g₂ : ∀ y, HasDerivAt g₂ (2 * y * (lam - y) - y ^ 2) y := fun y ↦ by
    have h1 := ((hasDerivAt_id y).pow 2).mul ((hasDerivAt_id y).const_sub lam)
    refine h1.congr_deriv ?_; dsimp only [Pi.pow_apply, id_eq]; ring
  have hψ₂_l : invDefStrain hlam ψ₂ lam = -(lam ^ 2) := by
    rw [hψ₂_strain lam (right_mem_Icc.2 hlam.le),
      (hd_g₂ lam).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlam lam (right_mem_Icc.2 hlam.le))]
    ring
  have hPlam : P lam - μ.real (Icc 0 lam) = 0 := by
    have h2 := hbdy ψ₂ hψ₂_mem
    rw [hC₂, zero_mul, add_zero, hψ₂_l] at h2
    exact (mul_eq_zero.1 h2).resolve_right (neg_ne_zero.2 (pow_ne_zero 2 hlam.ne'))
  refine ⟨?_, hC₂⟩
  dsimp [P, S] at hPlam
  rw [hC₂, sub_zero] at hPlam
  rw [duBoisReymondConst_def, eq_div_iff hlam.ne']
  linarith

/-- Right limit of `y ↦ μ.real (Iic y)` at `y₀` for a finite measure `μ` on `ℝ`. -/
private lemma tendsto_measureReal_Iic_nhdsGT {μ : Measure ℝ} [IsFiniteMeasure μ] (y₀ : ℝ) :
    Tendsto (fun y ↦ μ.real (Iic y)) (𝓝[>] y₀) (𝓝 (μ.real (Iic y₀))) := by
  have hlim := tendsto_measure_biInter_gt (μ := μ) (s := fun y ↦ Iic y) (a := y₀)
    (fun _ _ ↦ measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hij ↦ Iic_subset_Iic.2 hij) ⟨y₀ + 1, by linarith, measure_ne_top μ _⟩
  have hinter : (⋂ r > y₀, Iic r) = Iic y₀ := by
    ext x; simp only [mem_iInter, mem_Iic]
    exact ⟨fun hall ↦ le_of_forall_gt fun r hr ↦ (hall r hr).trans_lt (lt_add_of_pos_right r
      zero_lt_one) |> fun _ ↦ by
        by_contra hlt; push Not at hlt
        linarith [hall ((y₀ + x) / 2) (by linarith)],
      fun hx r hr ↦ hx.trans hr.le⟩
  rw [hinter] at hlim
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim

/-- Left limit of `y ↦ μ.real (Iic y)` at `y₀` for a finite measure `μ` on `ℝ`. -/
private lemma tendsto_measureReal_Iic_nhdsLT {μ : Measure ℝ} [IsFiniteMeasure μ] (y₀ : ℝ) :
    Tendsto (fun y ↦ μ.real (Iic y)) (𝓝[<] y₀) (𝓝 (μ.real (Iio y₀))) := by
  have hlim := tendsto_measure_biInter_gt (μ := μ) (s := fun δ ↦ Ioi (y₀ - δ)) (a := (0 : ℝ))
    (fun _ _ ↦ measurableSet_Ioi.nullMeasurableSet)
    (fun i j _ hij ↦ Ioi_subset_Ioi (by linarith)) ⟨1, zero_lt_one, measure_ne_top μ _⟩
  have hinter : (⋂ δ > (0 : ℝ), Ioi (y₀ - δ)) = Ici y₀ := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_Ici]
    refine ⟨fun hall ↦ ?_, fun hx δ hδ ↦ by linarith⟩
    by_contra hlt; push Not at hlt
    linarith [hall ((y₀ - x) / 2) (by linarith)]
  rw [hinter] at hlim
  have hmap : Tendsto (fun y : ℝ ↦ y₀ - y) (𝓝[<] y₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun y : ℝ ↦ y₀ - y) := continuous_const.sub continuous_id
      simpa [sub_self] using (hc.continuousAt (x := y₀)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < y₀)
      exact sub_pos.2 hy
  have hIoi : Tendsto (fun y ↦ μ.real (Ioi y)) (𝓝[<] y₀) (𝓝 (μ.real (Ici y₀))) := by
    have h1 := ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim).comp hmap
    exact h1.congr fun y ↦ by simp [Function.comp_apply, Measure.real]
  have hcompl_y : ∀ y, μ.real (Iic y) = μ.real univ - μ.real (Ioi y) := fun y ↦ by
    have h1 : Iic y = (Ioi y)ᶜ := compl_Ioi.symm
    rw [h1, measureReal_compl measurableSet_Ioi]
  have hcompl_0 : μ.real (Iio y₀) = μ.real univ - μ.real (Ici y₀) := by
    have h1 : Iio y₀ = (Ici y₀)ᶜ := compl_Ici.symm
    rw [h1, measureReal_compl measurableSet_Ici]
  rw [hcompl_0]
  exact (tendsto_const_nhds.sub hIoi).congr fun y ↦ (hcompl_y y).symm

/-- Right-sided difference-quotient limit of a primitive at `y₀ ∈ [0, lam)`. -/
private lemma tendsto_slope_right_of_integral_sub {H f : ℝ → ℝ} {y₀ L : ℝ} (hy₀ : y₀ ∈ Ico 0 lam)
    (hftc : ∀ a ∈ Icc 0 lam, ∀ b ∈ Icc 0 lam, H b - H a = ∫ y in a..b, f y)
    (hf_int : IntegrableOn f (Ioo 0 lam) volume)
    (hlim : Tendsto f (𝓝[>] y₀) (𝓝 L)) :
    Tendsto (fun y ↦ (H y - H y₀) / (y - y₀)) (𝓝[>] y₀) (𝓝 L) := by
  have h0lam : 0 ≤ lam := hy₀.1.trans hy₀.2.le
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ := hlim (ε / 2) (half_pos hε)
  let δ := min δ₁ (lam - y₀)
  have hδ : 0 < δ := lt_min hδ₁ (sub_pos.2 hy₀.2)
  refine ⟨δ, hδ, fun y hy_gt hy_dist ↦ ?_⟩
  have hy_lt : y < y₀ + δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy_gt)] at hy_dist
    linarith
  have hyIcc : y ∈ Icc 0 lam := ⟨hy₀.1.trans hy_gt.le, by linarith [min_le_right δ₁ (lam - y₀)]⟩
  have hy₀Icc : y₀ ∈ Icc 0 lam := Ico_subset_Icc_self hy₀
  have hpos : 0 < y - y₀ := sub_pos.2 hy_gt
  have hint : IntervalIntegrable f volume y₀ y :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0lam).2 hf_int).mono_set
      (uIcc_subset_uIcc (uIcc_of_le h0lam ▸ hy₀Icc) (uIcc_of_le h0lam ▸ hyIcc))
  have hdiff_eq : (H y - H y₀) / (y - y₀) - L = (y - y₀)⁻¹ * ∫ t in y₀..y, (f t - L) := by
    rw [hftc y₀ hy₀Icc y hyIcc, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hpos.ne']
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  have hbd : |∫ t in y₀..y, (f t - L)| ≤ (ε / 2) * |y - y₀| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hy_gt.le] at ht
    have ht_gt : t ∈ Ioi y₀ := ht.1
    have ht_dist : dist t y₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      linarith [ht.2, min_le_left δ₁ (lam - y₀)]
    exact (Real.dist_eq (f t) L ▸ hclose ht_gt ht_dist).le
  calc (y - y₀)⁻¹ * |∫ t in y₀..y, (f t - L)|
      ≤ (y - y₀)⁻¹ * ((ε / 2) * (y - y₀)) :=
        mul_le_mul_of_nonneg_left (by rwa [abs_of_pos hpos] at hbd) (inv_pos.2 hpos).le
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- Left-sided difference-quotient limit of a primitive at `y₀ ∈ (0, lam]`. -/
private lemma tendsto_slope_left_of_integral_sub {H f : ℝ → ℝ} {y₀ L : ℝ} (hy₀ : y₀ ∈ Ioc 0 lam)
    (hftc : ∀ a ∈ Icc 0 lam, ∀ b ∈ Icc 0 lam, H b - H a = ∫ y in a..b, f y)
    (hf_int : IntegrableOn f (Ioo 0 lam) volume)
    (hlim : Tendsto f (𝓝[<] y₀) (𝓝 L)) :
    Tendsto (fun y ↦ (H y - H y₀) / (y - y₀)) (𝓝[<] y₀) (𝓝 L) := by
  have h0lam : 0 ≤ lam := hy₀.1.le.trans hy₀.2
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hclose⟩ := hlim (ε / 2) (half_pos hε)
  let δ := min δ₁ y₀
  have hδ : 0 < δ := lt_min hδ₁ hy₀.1
  refine ⟨δ, hδ, fun y (hy_lt : y < y₀) hy_dist ↦ ?_⟩
  have hy_gt : y₀ - δ < y := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy_lt)] at hy_dist
    linarith
  have hyIcc : y ∈ Icc 0 lam := ⟨by linarith [min_le_right δ₁ y₀], hy_lt.le.trans hy₀.2⟩
  have hy₀Icc : y₀ ∈ Icc 0 lam := Ioc_subset_Icc_self hy₀
  have hpos : 0 < y₀ - y := sub_pos.2 hy_lt
  have hint : IntervalIntegrable f volume y y₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0lam).2 hf_int).mono_set
      (uIcc_subset_uIcc (uIcc_of_le h0lam ▸ hyIcc) (uIcc_of_le h0lam ▸ hy₀Icc))
  have hdiff_eq : (H y - H y₀) / (y - y₀) - L = (y₀ - y)⁻¹ * ∫ t in y..y₀, (f t - L) := by
    have hsub : H y - H y₀ = -(H y₀ - H y) := by ring
    rw [hsub, hftc y hyIcc y₀ hy₀Icc, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hne : y - y₀ ≠ 0 := sub_ne_zero.2 hy_lt.ne
    field_simp [hpos.ne', hne]
    ring
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  have hbd : |∫ t in y..y₀, (f t - L)| ≤ (ε / 2) * |y₀ - y| := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [Measure.ae_ne volume y₀] with t hne ht
    rw [uIoc_of_le hy_lt.le] at ht
    have ht_lt : t < y₀ := lt_of_le_of_ne ht.2 hne
    have ht_dist : dist t y₀ < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt)]
      linarith [ht.1, min_le_left δ₁ y₀]
    exact (Real.dist_eq (f t) L ▸ hclose ht_lt ht_dist).le
  calc (y₀ - y)⁻¹ * |∫ t in y..y₀, (f t - L)|
      ≤ (y₀ - y)⁻¹ * ((ε / 2) * (y₀ - y)) :=
        mul_le_mul_of_nonneg_left (by rwa [abs_of_pos hpos] at hbd) (inv_pos.2 hpos).le
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- **Atomlessness of the equilibrium measure**: for any `(h, μ)` satisfying `IsMeasureEquilibrium`
with `0 < ε` and `ContDiff ℝ 2 W_star`, `μ {y₀} = 0` for every `y₀ : ℝ`. -/
theorem measure_singleton_eq_zero_of_isMeasureEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) (y₀ : ℝ) :
    μ {y₀} = 0 := by
  by_cases hy₀B : y₀ ∈ brokenSet hlam h
  · obtain ⟨C₁, C₂, hEL_ae⟩ := exists_duBoisReymond_constants_of_isMeasureEquilibrium hWs hlam hm
    obtain ⟨hC₁_eq, hC₂_eq⟩ := eq_duBoisReymondConst_of_ae_eq hWs hlam hm hEL_ae
    simp only [hC₂_eq, sub_zero] at hEL_ae
    obtain ⟨hh, hμ_fin, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
    have _ : IsFiniteMeasure μ := hμ_fin
    obtain ⟨-, -, hh_nonneg⟩ := (mem_admissibleSet_iff hlam h).1 hh
    obtain ⟨hy₀Icc, hy₀H0⟩ := (mem_brokenSet_iff hlam h y₀).1 hy₀B
    let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
    have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
    let G : ℝ → ℝ := fun y ↦ (∫ ξ in (0 : ℝ)..y, S ξ) - C₁ * y
    have hG_cont : Continuous G :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
          (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y))
          hS_cont.continuousAt).continuousAt).sub (continuous_const.mul continuous_id)
    let rhs : ℝ → ℝ := fun y ↦ (ε ^ 2)⁻¹ * (G y - μ.real (Iic y))
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hcurv_ae : invDefCurv h =ᵐ[volume.restrict (Ioo 0 lam)] rhs := by
      filter_upwards [hEL_ae] with y hy
      dsimp [rhs, G, S]
      rw [← hy, inv_mul_cancel_left₀ hε2_pos.ne']
    have hrhs_int : IntegrableOn rhs (Ioo 0 lam) volume :=
      ((memLp_invDefCurv h).integrable one_le_two).congr hcurv_ae
    have hftc_H : ∀ a ∈ Icc 0 lam, ∀ b ∈ Icc 0 lam,
        invDefStrain hlam h b - invDefStrain hlam h a = ∫ y in a..b, rhs y := by
      intro a ha b hb
      let wh := TauCeti.Wkp.derivW1pL 0 lam 2 h
      have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
          (TauCeti.W1p.value wh) (TauCeti.W1p.gradient wh) 1 := by
        simpa using (TauCeti.W1p.hasWeakFDerivOn wh).hasWeakLineDerivOn (1 : ℝ)
      have hrep : (TauCeti.W1p.value wh : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
          invDefStrain hlam h := by
        dsimp only [wh]
        rw [TauCeti.Wkp.value_derivW1pL]
        exact gradient_lowerOrder_ae_eq_invDefStrain hlam h
      have hsub := hw.integral_eq_sub ((Lp.memLp (TauCeti.W1p.gradient wh)).integrable one_le_two)
        (continuous_invDefStrain hlam h).continuousOn hrep ha hb
      rw [← hsub]
      refine intervalIntegral.integral_congr_ae ?_
      have hgrad_rhs : (TauCeti.W1p.gradient wh : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] rhs := by
        rw [funext (invDefCurv_def h)] at hcurv_ae
        exact (TauCeti.Wkp.gradient_derivW1pL_ae h).trans hcurv_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad_rhs,
        Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume lam] with y hy hne0 hnel hyIoc
      have hyIcc : y ∈ Icc 0 lam :=
        uIoc_subset_uIcc hyIoc |> Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
      exact hy ⟨lt_of_le_of_ne hyIcc.1 hne0.symm, lt_of_le_of_ne hyIcc.2 hnel⟩
    -- Helper: right-derivative nonnegativity when `y₀ < lam`.
    have hR_nonneg : y₀ < lam → 0 ≤ G y₀ - μ.real (Iic y₀) := fun hy₀_lt ↦ by
      have hlim_rhs : Tendsto rhs (𝓝[>] y₀) (𝓝 ((ε ^ 2)⁻¹ * (G y₀ - μ.real (Iic y₀)))) :=
        tendsto_const_nhds.mul
          ((hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
            (tendsto_measureReal_Iic_nhdsGT y₀))
      have hslope := tendsto_slope_right_of_integral_sub ⟨hy₀Icc.1, hy₀_lt⟩ hftc_H hrhs_int hlim_rhs
      have hslope_nn : ∀ᶠ y in 𝓝[>] y₀, 0 ≤ (invDefStrain hlam h y - invDefStrain hlam h y₀) /
          (y - y₀) := by
        filter_upwards [Ioo_mem_nhdsGT hy₀_lt] with y hy
        rw [hy₀H0, sub_zero]
        exact div_nonneg (hh_nonneg y ⟨hy₀Icc.1.trans hy.1.le, hy.2.le⟩) (sub_pos.2 hy.1).le
      have hnn := ge_of_tendsto hslope hslope_nn
      exact nonneg_of_mul_nonneg_right hnn (inv_pos.2 hε2_pos)
    -- Helper: left-derivative nonpositivity when `0 < y₀`.
    have hL_nonpos : 0 < y₀ → G y₀ - μ.real (Iio y₀) ≤ 0 := fun hy₀_gt ↦ by
      have hlim_rhs : Tendsto rhs (𝓝[<] y₀) (𝓝 ((ε ^ 2)⁻¹ * (G y₀ - μ.real (Iio y₀)))) :=
        tendsto_const_nhds.mul
          ((hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
            (tendsto_measureReal_Iic_nhdsLT y₀))
      have hslope := tendsto_slope_left_of_integral_sub ⟨hy₀_gt, hy₀Icc.2⟩ hftc_H hrhs_int hlim_rhs
      have hslope_np : ∀ᶠ y in 𝓝[<] y₀, (invDefStrain hlam h y - invDefStrain hlam h y₀) /
          (y - y₀) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hy₀_gt] with y hy
        rw [hy₀H0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hh_nonneg y ⟨hy.1.le, hy.2.le.trans hy₀Icc.2⟩)
          (sub_neg.2 hy.2).le
      have hnp := le_of_tendsto hslope hslope_np
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε2_pos) hnp
      rwa [mul_inv_cancel_left₀ hε2_pos.ne'] at this
    -- Split `Iic y₀ = Iio y₀ ∪ {y₀}` to relate `μ.real {y₀}` to the jump.
    have hsplit_Iic : μ.real (Iic y₀) = μ.real (Iio y₀) + μ.real {y₀} := by
      have hu : Iic y₀ = Iio y₀ ∪ {y₀} := Iio_union_right.symm
      rw [hu, measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl y₀))
        (measurableSet_singleton y₀)]
    have hμ_Icc_compl : μ (Icc 0 lam)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
        Measure.measure_compl_support
    have hIio0_sub : Iio (0 : ℝ) ⊆ (Icc 0 lam)ᶜ := fun x hx hmem ↦ hx.not_ge hmem.1
    have hreal_zero : μ.real {y₀} = 0 := by
      rcases eq_or_lt_of_le hy₀Icc.1 with hy₀_zero | hy₀_gt
      · subst hy₀_zero
        have hR := hR_nonneg hlam
        have hG0 : G 0 = 0 := by simp [G]
        have hIio0 : μ.real (Iio 0) = 0 := by
          have h0 : μ (Iio 0) = 0 := measure_mono_null hIio0_sub hμ_Icc_compl
          simp [Measure.real, h0]
        linarith [hR, hG0, hsplit_Iic, hIio0, measureReal_nonneg (μ := μ) (s := {0})]
      · rcases eq_or_lt_of_le hy₀Icc.2 with hy₀_lam | hy₀_lt
        · subst y₀
          have hL := hL_nonpos hlam
          have hGlam : G lam = μ.real (Icc 0 lam) := by
            dsimp [G, S]
            rw [hC₁_eq, duBoisReymondConst_def, div_mul_cancel₀ _ hlam.ne']
            ring
          have hIic_lam : μ.real (Iic lam) = μ.real (Icc 0 lam) := by
            have hdiff : Iic lam = Icc 0 lam ∪ Iio 0 := by
              ext x; simp only [mem_Iic, mem_union, mem_Icc, mem_Iio]
              exact ⟨fun hx ↦ (le_or_gt 0 x).imp (fun h0 ↦ ⟨h0, hx⟩) id,
                fun h ↦ h.elim (fun hx ↦ hx.2) fun hx ↦ hx.le.trans hlam.le⟩
            have h0 : μ (Iio 0) = 0 := measure_mono_null hIio0_sub hμ_Icc_compl
            have hdisj : Disjoint (Icc 0 lam) (Iio 0) :=
              Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.not_ge hx1.1
            rw [hdiff, measureReal_union hdisj measurableSet_Iio]
            simp [Measure.real, h0]
          linarith [hL, hGlam, hIic_lam, hsplit_Iic, measureReal_nonneg (μ := μ) (s := {lam})]
        · have hR := hR_nonneg hy₀_lt
          have hL := hL_nonpos hy₀_gt
          linarith [hR, hL, hsplit_Iic, measureReal_nonneg (μ := μ) (s := {y₀})]
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ {y₀})).1 hreal_zero
  · obtain ⟨-, -, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
    exact measure_mono_null
      (singleton_subset_iff.2 fun hm' ↦ hy₀B (hμ_supp hm')) Measure.measure_compl_support

/-- Continuity of `y ↦ μ.real (Iic y)` on `ℝ` for an atomless finite measure `μ`. -/
private lemma continuous_measureReal_Iic_of_atomless {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hatom : ∀ y : ℝ, μ {y} = 0) : Continuous (fun y ↦ μ.real (Iic y)) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  have hIio_eq : μ.real (Iio y₀) = μ.real (Iic y₀) := by
    have hu : Iic y₀ = Iio y₀ ∪ {y₀} := Iio_union_right.symm
    have hsplit : μ.real (Iic y₀) = μ.real (Iio y₀) + μ.real {y₀} := by
      rw [hu, measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl y₀))
        (measurableSet_singleton y₀)]
    rw [show μ.real {y₀} = 0 by simp [Measure.real, hatom y₀], add_zero] at hsplit
    exact hsplit.symm
  have hR := tendsto_measureReal_Iic_nhdsGT (μ := μ) y₀
  have hL := hIio_eq ▸ tendsto_measureReal_Iic_nhdsLT (μ := μ) y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcR⟩ := Metric.tendsto_nhdsWithin_nhds.1 hR ε hε
  obtain ⟨δ₂, hδ₂, hcL⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL ε hε
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · exact hcL hlt (hy.trans_le (min_le_right δ₁ δ₂))
  · simpa using hε
  · exact hcR hgt (hy.trans_le (min_le_left δ₁ δ₂))

/-- Core `C²` regularity helper producing a global `C²(ℝ)` extension `G` of `invDefVal hlam h` on
`[0, lam]` with explicit second derivative. -/
private lemma exists_contDiff_two_extension_of_isMeasureEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧
      (∀ y ∈ Icc 0 lam, invDefVal hlam h y = G y) ∧
      (∀ y, deriv G y = invDefStrain hlam h 0 +
        ∫ s in (0 : ℝ)..y, (ε ^ 2)⁻¹ *
          ((∫ ξ in (0 : ℝ)..s, invStress W_star (invDefStrain hlam h ξ)) -
            duBoisReymondConst W_star hlam h μ * s - μ.real (Iic s))) ∧
      (∀ y, iteratedDeriv 2 G y = (ε ^ 2)⁻¹ *
        ((∫ ξ in (0 : ℝ)..y, invStress W_star (invDefStrain hlam h ξ)) -
          duBoisReymondConst W_star hlam h μ * y - μ.real (Iic y))) := by
  obtain ⟨C₁, C₂, hEL_ae⟩ := exists_duBoisReymond_constants_of_isMeasureEquilibrium hWs hlam hm
  obtain ⟨hC₁_eq, hC₂_eq⟩ := eq_duBoisReymondConst_of_ae_eq hWs hlam hm hEL_ae
  simp only [hC₁_eq, hC₂_eq, sub_zero] at hEL_ae
  obtain ⟨-, hμ_fin, -, -, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hatom : ∀ z : ℝ, μ {z} = 0 :=
    measure_singleton_eq_zero_of_isMeasureEquilibrium hε hWs hlam hm
  let C₀ := duBoisReymondConst W_star hlam h μ
  let S : ℝ → ℝ := fun y ↦ invStress W_star (invDefStrain hlam h y)
  have hS_cont : Continuous S := (continuous_invStress hWs).comp (continuous_invDefStrain hlam h)
  let K : ℝ → ℝ := fun y ↦ (ε ^ 2)⁻¹ * ((∫ ξ in (0 : ℝ)..y, S ξ) - C₀ * y - μ.real (Iic y))
  have hPS_cont : Continuous (fun y ↦ ∫ ξ in (0 : ℝ)..y, S ξ) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
        (hS_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hS_cont.continuousAt).continuousAt
  have hK_cont : Continuous K :=
    continuous_const.mul ((hPS_cont.sub (continuous_const.mul continuous_id)).sub
      (continuous_measureReal_Iic_of_atomless hatom))
  let H₁ : ℝ → ℝ := fun y ↦ invDefStrain hlam h 0 + ∫ s in (0 : ℝ)..y, K s
  have hH₁_deriv : ∀ y, HasDerivAt H₁ (K y) y := fun y ↦ by
    simpa [H₁] using (intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 0 y)
      (hK_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hK_cont.continuousAt).const_add (invDefStrain hlam h 0)
  have hH₁_c1 : ContDiff ℝ 1 H₁ :=
    contDiff_one_iff_deriv.2 ⟨fun y ↦ (hH₁_deriv y).differentiableAt,
      (funext fun y ↦ (hH₁_deriv y).deriv) ▸ hK_cont⟩
  let G : ℝ → ℝ := fun y ↦ invDefVal hlam h 0 + ∫ t in (0 : ℝ)..y, H₁ t
  have hG_deriv : ∀ y, HasDerivAt G (H₁ y) y := fun y ↦ by
    simpa [G] using (intervalIntegral.integral_hasDerivAt_right
      (hH₁_c1.continuous.intervalIntegrable 0 y)
      (hH₁_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 y))
      hH₁_c1.continuous.continuousAt).const_add (invDefVal hlam h 0)
  have hG_c2 : ContDiff ℝ 2 G := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun y ↦ (hG_deriv y).differentiableAt, by simp,
      (funext fun y ↦ (hG_deriv y).deriv) ▸ hH₁_c1⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hcurv_ae : invDefCurv h =ᵐ[volume.restrict (Ioo 0 lam)] K := by
    filter_upwards [hEL_ae] with y hy
    dsimp [K, C₀, S]; rw [← hy, inv_mul_cancel_left₀ hε2_pos.ne']
  -- Show `H₁ = invDefStrain hlam h` on `Icc 0 lam`.
  have hH₁_eq : ∀ y ∈ Icc 0 lam, H₁ y = invDefStrain hlam h y := fun y hy ↦ by
    let wh := TauCeti.Wkp.derivW1pL 0 lam 2 h
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 lam, isOpen_Ioo⟩
        (TauCeti.W1p.value wh) (TauCeti.W1p.gradient wh) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn wh).hasWeakLineDerivOn (1 : ℝ)
    have hrep : (TauCeti.W1p.value wh : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)]
        invDefStrain hlam h := by
      dsimp only [wh]
      rw [TauCeti.Wkp.value_derivW1pL]
      exact gradient_lowerOrder_ae_eq_invDefStrain hlam h
    have hsub := hw.integral_eq_sub ((Lp.memLp (TauCeti.W1p.gradient wh)).integrable one_le_two)
      (continuous_invDefStrain hlam h).continuousOn hrep (left_mem_Icc.2 hlam.le) hy
    have hint : ∫ s in (0 : ℝ)..y, TauCeti.W1p.gradient wh s = ∫ s in (0 : ℝ)..y, K s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hgrad_K : (TauCeti.W1p.gradient wh : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] K := by
        rw [funext (invDefCurv_def h)] at hcurv_ae
        exact (TauCeti.Wkp.gradient_derivW1pL_ae h).trans hcurv_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad_K,
        Measure.ae_ne volume lam] with s hs hnel hsIoc
      rw [uIoc_of_le hy.1] at hsIoc
      exact hs ⟨hsIoc.1, lt_of_le_of_ne (hsIoc.2.trans hy.2) hnel⟩
    dsimp [H₁]; linarith
  have hG_eq : ∀ y ∈ Icc 0 lam, invDefVal hlam h y = G y := fun y hy ↦ by
    dsimp [G]
    have hc : ∫ t in (0 : ℝ)..y, H₁ t = ∫ t in (0 : ℝ)..y, invDefStrain hlam h t :=
      intervalIntegral.integral_congr fun t ht ↦ hH₁_eq t (uIcc_of_le hy.1 ▸ ht |> fun ht' ↦
        ⟨ht'.1, ht'.2.trans hy.2⟩)
    rw [hc, integral_invDefStrain_eq_sub hlam h (left_mem_Icc.2 hlam.le) hy]; ring
  refine ⟨G, hG_c2, hG_eq, fun y ↦ (hG_deriv y).deriv, fun y ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hG_deriv t).deriv,
    (hH₁_deriv y).deriv]

/-- **Global `C²([0, lam])` regularity** of a measure-valued equilibrium `h`. -/
theorem contDiffOn_two_Icc_of_isMeasureEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) :
    ContDiffOn ℝ 2 (invDefVal hlam h) (Icc 0 lam) := by
  obtain ⟨G, hG, heq, -, -⟩ :=
    exists_contDiff_two_extension_of_isMeasureEquilibrium hε hWs hlam hm
  exact hG.contDiffOn.congr heq

/-- **Global `C²([0, lam])` regularity** of any variational equilibrium `h`. -/
theorem contDiffOn_two_Icc_of_isEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) :
    ContDiffOn ℝ 2 (invDefVal hlam h) (Icc 0 lam) := by
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  exact contDiffOn_two_Icc_of_isMeasureEquilibrium hε hWs hlam hm

/-- **Interior `C²((0, lam))` regularity** of any variational equilibrium `h`. -/
theorem contDiffOn_two_Ioo_of_isEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) :
    ContDiffOn ℝ 2 (invDefVal hlam h) (Ioo 0 lam) :=
  (contDiffOn_two_Icc_of_isEquilibrium hε hWs hlam heq).mono Ioo_subset_Icc_self

/-- Helper relating `iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)` to `iteratedDeriv 2 G`
for a `C²(ℝ)` function `G` agreeing with `invDefVal hlam h` on `Icc 0 lam`. -/
private lemma iteratedDerivWithin_two_Icc_eq_of_eqOn (hlam : 0 < lam) {f G : ℝ → ℝ}
    (hG : ContDiff ℝ 2 G) (heq : ∀ y ∈ Icc 0 lam, f y = G y) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    iteratedDerivWithin 2 f (Icc 0 lam) y = iteratedDeriv 2 G y := by
  have hd1 : ∀ x ∈ Icc 0 lam, derivWithin f (Icc 0 lam) x = deriv G x := fun x hx ↦ by
    rw [derivWithin_congr heq (heq x hx),
      ((hG.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
        |>.derivWithin (uniqueDiffOn_Icc hlam x hx)]
  have hd2_G : HasDerivAt (deriv G) (iteratedDeriv 2 G y) y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((ContDiff.deriv' (n := 1) hG).differentiable one_ne_zero y).hasDerivAt
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr hd1 (hd1 y hy),
    hd2_G.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlam y hy)]

/-- **Pointwise integrated Euler–Lagrange equation on `[0, lam]`**: for every `y ∈ [0, lam]`,
`ε ^ 2 * iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y = ∫_0^y S*(h'(ξ)) dξ - C₁ y -
μ((-∞, y])`. -/
theorem integrated_eulerLagrange_Icc_of_isMeasureEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    {μ : Measure ℝ} (hm : IsMeasureEquilibrium ε W_star hlam h μ) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    ε ^ 2 * iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y =
      (∫ ξ in (0 : ℝ)..y, invStress W_star (invDefStrain hlam h ξ)) -
        duBoisReymondConst W_star hlam h μ * y - μ.real (Iic y) := by
  obtain ⟨G, hG, heq, -, hd2⟩ :=
    exists_contDiff_two_extension_of_isMeasureEquilibrium hε hWs hlam hm
  rw [iteratedDerivWithin_two_Icc_eq_of_eqOn hlam hG heq hy, hd2 y,
    mul_inv_cancel_left₀ (sq_pos_of_pos hε).ne']

/-- On `(0, lam)`, `iteratedDeriv 2 (invDefVal hlam h)` agrees with
`iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)`. -/
theorem iteratedDeriv_two_eq_iteratedDerivWithin_Icc (hlam : 0 < lam) (h : BarH2 lam)
    {y : ℝ} (hy : y ∈ Ioo 0 lam) :
    iteratedDeriv 2 (invDefVal hlam h) y =
      iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 y] derivWithin (invDefVal hlam h) (Icc 0 lam) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  rw [hnhds.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]

/-- Almost everywhere on `(0, lam)`, the weak second derivative `invDefCurv h` equals the classical
second derivative `iteratedDeriv 2 (invDefVal hlam h)`. -/
theorem invDefCurv_ae_eq_iteratedDeriv_two (hlam : 0 < lam) (h : BarH2 lam) :
    invDefCurv h =ᵐ[volume.restrict (Ioo 0 lam)] iteratedDeriv 2 (invDefVal hlam h) := by
  rw [funext (invDefCurv_def h)]
  exact (TauCeti.Wkp.iteratedDeriv_two_ae_eq_iteratedGradient_of_continuousOn hlam h
    (continuous_invDefVal hlam h).continuousOn (value_ae_eq_invDefVal hlam h)).symm

/-- **Left natural boundary condition**: `h''(0) = 0` for every variational equilibrium `h`. -/
theorem iteratedDeriv_two_zero_of_isEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) :
    iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) 0 = 0 := by
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  obtain ⟨-, hμ_fin, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hid := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
    (left_mem_Icc.2 hlam.le)
  have hIic0 : μ.real (Iic 0) = 0 := by
    have hu : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    have hIcc_compl : μ (Icc 0 lam)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
        Measure.measure_compl_support
    have hIio0_sub : Iio (0 : ℝ) ⊆ (Icc 0 lam)ᶜ := fun x hx hmem ↦ hx.not_ge hmem.1
    have h0 : μ (Iio 0) = 0 := measure_mono_null hIio0_sub hIcc_compl
    have hs0 := measure_singleton_eq_zero_of_isMeasureEquilibrium hε hWs hlam hm 0
    rw [hu, measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl 0))
      (measurableSet_singleton 0)]
    simp [Measure.real, h0, hs0]
  rw [intervalIntegral.integral_same, mul_zero, sub_self, hIic0, sub_zero] at hid
  exact (mul_eq_zero.1 hid).resolve_left (sq_pos_of_pos hε).ne'

/-- **Right natural boundary condition**: `h''(lam) = 0` for every variational equilibrium `h`. -/
theorem iteratedDeriv_two_lam_of_isEquilibrium {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) :
    iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) lam = 0 := by
  obtain ⟨μ, hm⟩ := (isEquilibrium_iff_exists_measureEquilibrium ε hWs hlam h).1 heq
  obtain ⟨-, hμ_fin, -, hμ_supp, -⟩ := (isMeasureEquilibrium_def ε W_star hlam h μ).1 hm
  have _ : IsFiniteMeasure μ := hμ_fin
  have hid := integrated_eulerLagrange_Icc_of_isMeasureEquilibrium hε hWs hlam hm
    (right_mem_Icc.2 hlam.le)
  have hIic_lam : μ.real (Iic lam) = μ.real (Icc 0 lam) := by
    have hIcc_compl : μ (Icc 0 lam)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (hμ_supp.trans (brokenSet_subset_Icc hlam h)))
        Measure.measure_compl_support
    have hdiff : Iic lam = Icc 0 lam ∪ Iio 0 := by
      ext x; simp only [mem_Iic, mem_union, mem_Icc, mem_Iio]
      exact ⟨fun hx ↦ (le_or_gt 0 x).imp (fun h0 ↦ ⟨h0, hx⟩) id,
        fun hx ↦ hx.elim (fun hx' ↦ hx'.2) fun hx' ↦ hx'.le.trans hlam.le⟩
    have hIio0_sub : Iio (0 : ℝ) ⊆ (Icc 0 lam)ᶜ := fun x hx hmem ↦ hx.not_ge hmem.1
    have h0 : μ (Iio 0) = 0 := measure_mono_null hIio0_sub hIcc_compl
    have hdisj : Disjoint (Icc 0 lam) (Iio 0) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.not_ge hx1.1
    rw [hdiff, measureReal_union hdisj measurableSet_Iio]
    simp [Measure.real, h0]
  rw [hIic_lam, duBoisReymondConst_def, div_mul_cancel₀ _ hlam.ne'] at hid
  have h0 : ε ^ 2 * iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) lam = 0 := by
    linarith [hid]
  exact (mul_eq_zero.1 h0).resolve_left (sq_pos_of_pos hε).ne'

/-- **Vanishing curvature on the broken set**: at every `y₀ ∈ brokenSet hlam h` (including
endpoints, crack faces, and interior points), `iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam)
y₀ = 0`. -/
theorem iteratedDerivWithin_two_eq_zero_of_mem_brokenSet {ε : ℝ} (hε : 0 < ε)
    {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {y₀ : ℝ} (hy₀ : y₀ ∈ brokenSet hlam h) :
    iteratedDerivWithin 2 (invDefVal hlam h) (Icc 0 lam) y₀ = 0 := by
  obtain ⟨hy₀Icc, hy₀H0⟩ := (mem_brokenSet_iff hlam h y₀).1 hy₀
  rcases eq_or_lt_of_le hy₀Icc.1 with rfl | hy₀_gt
  · exact iteratedDeriv_two_zero_of_isEquilibrium hε hWs hlam heq
  · rcases eq_or_lt_of_le hy₀Icc.2 with rfl | hy₀_lt
    · exact iteratedDeriv_two_lam_of_isEquilibrium hε hWs hlam heq
    · have hy₀Ioo : y₀ ∈ Ioo 0 lam := ⟨hy₀_gt, hy₀_lt⟩
      rw [← iteratedDeriv_two_eq_iteratedDerivWithin_Icc hlam h hy₀Ioo]
      obtain ⟨hh, -⟩ := (isEquilibrium_def ε W_star hlam h).1 heq
      obtain ⟨-, -, hh_nonneg⟩ := (mem_admissibleSet_iff hlam h).1 hh
      have hmin : IsLocalMin (invDefStrain hlam h) y₀ := by
        filter_upwards [Icc_mem_nhds hy₀_gt hy₀_lt] with y hy
        change invDefStrain hlam h y₀ ≤ invDefStrain hlam h y
        rw [hy₀H0]; exact hh_nonneg y hy
      have hnhds : deriv (invDefVal hlam h) =ᶠ[𝓝 y₀] invDefStrain hlam h :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy₀_gt hy₀_lt) fun t ht ↦
          (hasDerivAt_invDefVal hlam h ht).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hnhds.deriv_eq]
      exact hmin.deriv_eq_zero

end GlobalRegularity

end Papers.arxiv_2512_04479

end
