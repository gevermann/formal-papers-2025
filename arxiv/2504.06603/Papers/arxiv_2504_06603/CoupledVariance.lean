module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06603.Defs
public import Papers.arxiv_2504_06603.PoissonStability
public import Papers.arxiv_2504_06603.PoissonPerturbation
public import Papers.arxiv_2504_06603.PoissonPerturbationLemmas
public import Papers.arxiv_2504_06603.CoupledCrossBound
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Coupled Cross-Moment Poisson Bounds (Lemmas A.5 & A.6)

Coupled cross-moment bounds for $\widehat{H}_{\theta, l}^2$ and
$K_{\theta, l}(\widehat{H}_{\theta, l})^2$ corresponding to Appendix A, Lemmas A.5
(`\label{lem:av}`) and A.6 (`\label{lem:av1}`) of Ajay Jasra and Abylay Zhumekenov,
*Asymptotic Variance in the Central Limit Theorem for Multilevel Markovian Stochastic
Approximation* (`arXiv:2504.06603`).

## Main declarations

* `Papers.«arxiv-2504.06603».coupled_Hhat_and_KHhat_bounds`
* `Papers.«arxiv-2504.06603».coupled_poissonSol_sq_diff_le`
* `Papers.«arxiv-2504.06603».coupled_markovOpFun_poissonSol_sq_diff_le`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

section CoupledCrossMoments

variable {X : Type*} [MeasurableSpace X]

private lemma poissonSol_HLevel_holder_theta {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {CV : ℝ} (hCV : 1 ≤ CV)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ CV * hA1.V_level θ' l x) :
    ∃ C > 0, ∀ (θ θ' : ℝ) (l : ℕ) (x : X),
      |poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x -
          poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l) x| ≤
        C * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) ∧
      |markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x -
          markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l)) x| ≤
        C * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
  have hr_half : ((1 : ℝ) / 2) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨MH, hMH_pos, hH_sup⟩ := HLevel_rpow_half_bound hA1
  obtain ⟨C_hol, hC_hol_pos, hhol⟩ := poissonSol_holder_theta hA1 hr_half hCV hV_theta
  obtain ⟨Mr, hMr, ρr, ⟨hρ0, hρ1⟩, hgeom_unif⟩ := uniform_rpow_geometric_ergodic
    (hA1.drift_level 0 0).lam_nonneg (hA1.drift_level 0 0).lam_lt_one
    (hA1.drift_level 0 0).b_nonneg hA1.eps_level_pos hA1.eps_level_lt_one hr_half
  set C_sup : ℝ := Mr / (1 - ρr)
  have hC_sup_pos : 0 < C_sup := div_pos hMr (sub_pos.mpr hρ1)
  have hsup : ∀ (θ : ℝ) (l : ℕ) (φ : X → ℝ) {Cφ : ℝ}, 0 ≤ Cφ → Measurable φ →
      (∀ y, |φ y| ≤ Cφ * (hA1.V_level θ l y) ^ ((1 : ℝ) / 2)) →
      ∀ x, |poissonSol (M.KLevel θ l) (M.piLevel θ l) φ x| ≤
          C_sup * Cφ * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) ∧
        |markovOpFun (M.KLevel θ l) (poissonSol (M.KLevel θ l) (M.piLevel θ l) φ) x| ≤
          C_sup * Cφ * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) :=
    fun θ l φ {Cφ} hCφ hφ_meas hφ_le x ↦ by
    have := hA1.isMarkovKernel_KLevel θ l
    have := hA1.isProbabilityMeasure_piLevel θ l
    have hgeom_φ := hgeom_unif (hA1.doeblin_level θ l) (hA1.drift_level θ l)
      (hA1.invariant_KLevel θ l) hφ_meas hCφ hφ_le
    exact ⟨abs_poissonSol_le hρ0.le hρ1 hgeom_φ x,
      abs_markovOpFun_poissonSol_le hρ0.le hρ1 hφ_meas hφ_le
        (fun z n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ l) hr_half z n) hgeom_φ x⟩
  set C_tot : ℝ := C_hol * MH + C_sup * hA1.C11 * Real.sqrt CV
  have hC_tot_pos : 0 < C_tot := by
    have h1 : 0 < C_hol * MH := mul_pos hC_hol_pos hMH_pos
    have h2 : 0 ≤ C_sup * hA1.C11 * Real.sqrt CV :=
      mul_nonneg (mul_nonneg hC_sup_pos.le hA1.C11_pos.le) (Real.sqrt_nonneg _)
    linarith
  refine ⟨C_tot, hC_tot_pos, fun θ θ' l x ↦ ?_⟩
  have := hA1.isMarkovKernel_KLevel θ' l
  have := hA1.isProbabilityMeasure_piLevel θ' l
  let δH : X → ℝ := fun y ↦ M.HLevel θ l y - M.HLevel θ' l y
  have hδH_meas : Measurable δH :=
    (hA1.measurable_HLevel θ l).sub (hA1.measurable_HLevel θ' l)
  have hδH_le : ∀ y, |δH y| ≤ (hA1.C11 * |θ - θ'| ^ hA1.zeta) *
      (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2) := fun y ↦ by
    have h1 : 1 ≤ (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow ((hA1.drift_level θ' l).one_le y) (by norm_num)
    have hc_nn : 0 ≤ hA1.C11 * |θ - θ'| ^ hA1.zeta :=
      mul_nonneg hA1.C11_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
    calc |δH y| ≤ hA1.C11 * |θ - θ'| ^ hA1.zeta := hA1.H_level_holder θ θ' l y
      _ ≤ (hA1.C11 * |θ - θ'| ^ hA1.zeta) * (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2) :=
          le_mul_of_one_le_right hc_nn h1
  have hV'_le_V : (hA1.V_level θ' l x) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt CV * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
    have hV0 : 0 ≤ hA1.V_level θ' l x :=
      (zero_lt_one.trans_le ((hA1.drift_level θ' l).one_le x)).le
    calc (hA1.V_level θ' l x) ^ ((1 : ℝ) / 2)
        ≤ (CV * hA1.V_level θ l x) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hV0 (hV_theta θ' θ l x) (by norm_num)
      _ = Real.sqrt CV * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (zero_le_one.trans hCV)
            (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le, Real.sqrt_eq_rpow]
  obtain ⟨h1_part, h2_part⟩ := hhol θ θ' l (M.HLevel θ l) hMH_pos.le
    (hA1.measurable_HLevel θ l) (hH_sup θ l)
  obtain ⟨h1_lin, h2_lin⟩ := hsup θ' l δH
    (mul_nonneg hA1.C11_pos.le (Real.rpow_nonneg (abs_nonneg _) _)) hδH_meas hδH_le x
  have hr_half_int : ∀ z n, Integrable (fun y ↦ (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2))
      ((M.KLevel θ' l ^ n) z) :=
    fun z n ↦ integrable_rpow_pow_kernel (hA1.drift_level θ' l) hr_half z n
  have hV'_pi : Integrable (fun y ↦ (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2)) (M.piLevel θ' l) :=
    (rpow_invariant_integrable_and_le (hA1.drift_level θ' l) hr_half
      (hA1.invariant_KLevel θ' l)).1
  have hH_theta_V' : ∀ z, |M.HLevel θ l z| ≤
      MH * CV ^ ((1 : ℝ) / 2) * (hA1.V_level θ' l z) ^ ((1 : ℝ) / 2) := fun z ↦ by
    calc |M.HLevel θ l z| ≤ MH * (hA1.V_level θ l z) ^ ((1 : ℝ) / 2) := hH_sup θ l z
      _ ≤ MH * (CV * hA1.V_level θ' l z) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le z)).le
              (hV_theta θ θ' l z) (by norm_num)) hMH_pos.le
      _ = MH * CV ^ ((1 : ℝ) / 2) * (hA1.V_level θ' l z) ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (zero_le_one.trans hCV)
            (zero_lt_one.trans_le ((hA1.drift_level θ' l).one_le z)).le]; ring
  have hlin_pt : ∀ z,
      poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l) z -
        poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l) z =
      poissonSol (M.KLevel θ' l) (M.piLevel θ' l) δH z := by
    intro z
    have hlam0 := (hA1.drift_level 0 0).lam_nonneg
    have hlam1 := (hA1.drift_level 0 0).lam_lt_one
    have hb0 := (hA1.drift_level 0 0).b_nonneg
    obtain ⟨Mr, _, ρr, ⟨hρ0, hρ1⟩, hgeom⟩ :=
      uniform_rpow_geometric_ergodic hlam0 hlam1 hb0 hA1.eps_level_pos hA1.eps_level_lt_one hr_half
    have hs1 := summable_poissonSol hρ0.le hρ1
      (hgeom (hA1.doeblin_level θ' l) (hA1.drift_level θ' l) (hA1.invariant_KLevel θ' l)
        (hA1.measurable_HLevel θ l)
        (mul_nonneg hMH_pos.le (Real.rpow_nonneg (zero_le_one.trans hCV) _)) hH_theta_V') z
    have hs2 := summable_poissonSol hρ0.le hρ1
      (hgeom (hA1.doeblin_level θ' l) (hA1.drift_level θ' l) (hA1.invariant_KLevel θ' l)
        (hA1.measurable_HLevel θ' l) hMH_pos.le (hH_sup θ' l)) z
    rw [poissonSol_def, poissonSol_def, poissonSol_def, ← Summable.tsum_sub hs1 hs2]
    congr 1; ext n
    have hint1_n : Integrable (M.HLevel θ l) ((M.KLevel θ' l ^ n) z) :=
      ((hr_half_int z n).const_mul (MH * CV ^ ((1 : ℝ) / 2))).mono'
        (hA1.measurable_HLevel θ l).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hH_theta_V' u)
    have hint2_n : Integrable (M.HLevel θ' l) ((M.KLevel θ' l ^ n) z) :=
      ((hr_half_int z n).const_mul MH).mono'
        (hA1.measurable_HLevel θ' l).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hH_sup θ' l u)
    have hint1_pi : Integrable (M.HLevel θ l) (M.piLevel θ' l) :=
      (hV'_pi.const_mul (MH * CV ^ ((1 : ℝ) / 2))).mono'
        (hA1.measurable_HLevel θ l).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hH_theta_V' u)
    have hint2_pi : Integrable (M.HLevel θ' l) (M.piLevel θ' l) :=
      (hV'_pi.const_mul MH).mono' (hA1.measurable_HLevel θ' l).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hH_sup θ' l u)
    dsimp [δH]
    rw [markovOpFun_def, markovOpFun_def, markovOpFun_def,
      integral_sub hint1_n hint2_n, integral_sub hint1_pi hint2_pi]
    ring
  have hlin_eq2 :
      markovOpFun (M.KLevel θ' l)
          (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l)) x -
        markovOpFun (M.KLevel θ' l)
          (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l)) x =
      markovOpFun (M.KLevel θ' l)
        (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) δH) x := by
    have hV'1 : Integrable (fun y ↦ (hA1.V_level θ' l y) ^ ((1 : ℝ) / 2)) (M.KLevel θ' l x) := by
      simpa [pow_one] using hr_half_int x 1
    have hp1_int : Integrable
        (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l)) (M.KLevel θ' l x) :=
      (hV'1.const_mul (C_sup * (MH * CV ^ ((1 : ℝ) / 2)))).mono'
        (measurable_poissonSol (hA1.measurable_HLevel θ l)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (hsup θ' l (M.HLevel θ l)
            (mul_nonneg hMH_pos.le (Real.rpow_nonneg (zero_le_one.trans hCV) _))
            (hA1.measurable_HLevel θ l) hH_theta_V' y).1)
    have hp2_int : Integrable
        (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l)) (M.KLevel θ' l x) :=
      (hV'1.const_mul (C_sup * MH)).mono'
        (measurable_poissonSol (hA1.measurable_HLevel θ' l)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (hsup θ' l (M.HLevel θ' l) hMH_pos.le
            (hA1.measurable_HLevel θ' l) (hH_sup θ' l) y).1)
    rw [markovOpFun_def, markovOpFun_def, markovOpFun_def, ← integral_sub hp1_int hp2_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ hlin_pt y)
  have hth_nn : 0 ≤ |θ - θ'| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨?_, ?_⟩
  · have hsplit1 :
        poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x -
          poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l) x =
        (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x -
          poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l) x) +
        (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l) x -
          poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l) x) := by ring
    rw [hsplit1, hlin_pt x]
    calc _ ≤ |poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x -
              poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l) x| +
            |poissonSol (M.KLevel θ' l) (M.piLevel θ' l) δH x| := abs_add_le _ _
      _ ≤ C_hol * MH * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) +
            C_sup * (hA1.C11 * |θ - θ'| ^ hA1.zeta) *
              (Real.sqrt CV * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)) :=
          add_le_add (h1_part x)
            (h1_lin.trans (mul_le_mul_of_nonneg_left hV'_le_V
              (mul_nonneg hC_sup_pos.le (mul_nonneg hA1.C11_pos.le hth_nn))))
      _ = C_tot * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
          dsimp [C_tot]; ring
  · have hsplit2 :
        markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x -
          markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l)) x =
        (markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x -
          markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l)) x) +
        (markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l)) x -
          markovOpFun (M.KLevel θ' l)
            (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ' l)) x) := by ring
    rw [hsplit2, hlin_eq2]
    calc _ ≤ |markovOpFun (M.KLevel θ l)
                (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x -
              markovOpFun (M.KLevel θ' l)
                (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) (M.HLevel θ l)) x| +
            |markovOpFun (M.KLevel θ' l)
              (poissonSol (M.KLevel θ' l) (M.piLevel θ' l) δH) x| := abs_add_le _ _
      _ ≤ C_hol * MH * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) +
            C_sup * (hA1.C11 * |θ - θ'| ^ hA1.zeta) *
              (Real.sqrt CV * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)) :=
          add_le_add (h2_part x)
            (h2_lin.trans (mul_le_mul_of_nonneg_left hV'_le_V
              (mul_nonneg hC_sup_pos.le (mul_nonneg hA1.C11_pos.le hth_nn))))
      _ = C_tot * |θ - θ'| ^ hA1.zeta * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
          dsimp [C_tot]; ring

/-- Simultaneous instantiation of Lemmas A.5 (`\label{lem:av}`) and A.6 (`\label{lem:av1}`) for
both $\widehat{H}_{\theta, l}$ and $K_{\theta, l}(\widehat{H}_{\theta, l})$, together with the
uniform second-moment bounds $\check{\pi}(\widehat{H}^2) \le C V$ and
$\check{\pi}(K(\widehat{H})^2) \le C V$. -/
theorem coupled_Hhat_and_KHhat_bounds {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2)) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 ((1 : ℝ) / 2) * (dyadicStep 0) ^ hA1.beta)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ hA1.C5 * hA1.V_level θ' l x)
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l)) :
    ∃ C > 0, ∀ (θ₁ θ₂ : ℝ) (l : ℕ), 1 ≤ l →
      ∀ {ΔH : ℝ}, 0 ≤ ΔH →
        (∀ x, |M.HLevel θ₁ l x - M.HLevel θ₁ (l - 1) x| ≤
          ΔH * (hA1.V_level θ₁ (l - 1) x) ^ ((1 : ℝ) / 2)) →
        let πc : Measure (X × X) := M.piCoupled (θ₁, θ₂) l
        let Hhat1 : X → ℝ := poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)
        let Hhat2 : X → ℝ :=
          poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1))
        let KH1 : X → ℝ := markovOpFun (M.KLevel θ₁ l) Hhat1
        let KH2 : X → ℝ := markovOpFun (M.KLevel θ₂ (l - 1)) Hhat2
        let MV : ℝ := max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
          (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
        let rate : ℝ := (dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)
        |∫ p : X × X, ((Hhat1 p.1) ^ 2 - (KH1 p.1) ^ 2) ∂πc| ≤ C * MV ∧
        |∫ p : X × X, ((Hhat2 p.2) ^ 2 - (KH2 p.2) ^ 2) ∂πc| ≤ C * MV ∧
        |∫ p : X × X, ((Hhat1 p.1) ^ 2 - Hhat1 p.1 * Hhat2 p.2) ∂πc| ≤ C * MV * rate ∧
        |∫ p : X × X, ((Hhat2 p.2) ^ 2 - Hhat1 p.1 * Hhat2 p.2) ∂πc| ≤ C * MV * rate ∧
        |∫ p : X × X, ((KH1 p.1) ^ 2 - KH1 p.1 * KH2 p.2) ∂πc| ≤ C * MV * rate ∧
        |∫ p : X × X, ((KH2 p.2) ^ 2 - KH1 p.1 * KH2 p.2) ∂πc| ≤ C * MV * rate := by
  have hr_half : ((1 : ℝ) / 2) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨MH, hMH_pos, hH_sup⟩ := HLevel_rpow_half_bound hA1
  obtain ⟨CF_sup, hCF_sup, hsup⟩ := abs_poissonSol_H_le hA1
  obtain ⟨C_lip, hC_lip_pos, hlip⟩ := poissonSol_lipschitz_bound hA1 hr_half
  obtain ⟨C_pert0, hC_pert0_pos, hpert⟩ :=
    poissonSol_perturb_level_unconditional hA1 hr_half hV_exact_le hK0_conv
  obtain ⟨C_hol, hC_hol_pos, hhol⟩ := poissonSol_HLevel_holder_theta hA1
    (le_max_left 1 hA1.C5) (fun θ θ' l x ↦ (hV_theta θ θ' l x).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 hA1.C5)
        (zero_lt_one.trans_le ((hA1.drift_level θ' l).one_le x)).le))
  set CF_pert : ℝ := C_pert0 * max (MH + hA1.C8 ((1 : ℝ) / 2)) 2
  set CF_lip : ℝ := C_lip * (MH + hA1.C14)
  have hCF_pert : 0 < CF_pert :=
    mul_pos hC_pert0_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hCF_lip : 0 < CF_lip :=
    mul_pos hC_lip_pos (by have := hA1.C14_pos; linarith)
  have hpert_app : ∀ θ l (hl : 1 ≤ l) (ΔH : ℝ), 0 ≤ ΔH →
      (∀ x, |M.HLevel θ l x - M.HLevel θ (l - 1) x| ≤
        ΔH * (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2)) →
      (∀ x, |poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l) x -
          poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) (M.HLevel θ (l - 1)) x| ≤
        CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)) ∧
      (∀ x, |markovOpFun (M.KLevel θ l)
            (poissonSol (M.KLevel θ l) (M.piLevel θ l) (M.HLevel θ l)) x -
          markovOpFun (M.KLevel θ (l - 1))
            (poissonSol (M.KLevel θ (l - 1)) (M.piLevel θ (l - 1)) (M.HLevel θ (l - 1))) x| ≤
        CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)) := by
    intro θ l hl ΔH hΔH hdiff_H
    have := hA1.isMarkovKernel_K θ
    have hW_pos : ∀ y, 0 < (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) := fun y ↦
      Real.rpow_pos_of_pos (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le y)) _
    have hbdd_K_diff : BddAbove (Set.range fun y ↦
        |markovOpFun (M.K θ) (fun z ↦ M.HLevel θ l z - M.HLevel θ (l - 1) z) y| /
          (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2)) := by
      refine bddAbove_weightedSupNorm_of_le hW_pos
        (C := 2 * MH * hA1.C5 * (hA1.b_exact ^ ((1 : ℝ) / 2) + 2)) fun y ↦ ?_
      have hV_ex_int : Integrable (fun z ↦ (hA1.V_exact θ z) ^ ((1 : ℝ) / 2)) (M.K θ y) := by
        simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_exact θ) hr_half y 1
      have hdiff_pt : ∀ z, |M.HLevel θ l z - M.HLevel θ (l - 1) z| ≤
          (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) := fun z ↦ by
        have hV_k : ∀ k, (hA1.V_level θ k z) ^ ((1 : ℝ) / 2) ≤
            hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) := fun k ↦ by
          calc (hA1.V_level θ k z) ^ ((1 : ℝ) / 2)
              ≤ (hA1.C5 * hA1.V_exact θ z) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow
                  (zero_lt_one.trans_le ((hA1.drift_level θ k).one_le z)).le
                  (hA1.V_level_le_V_exact θ k z) (by norm_num)
            _ = hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) :=
                Real.mul_rpow hA1.C5_pos.le
                  (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le z)).le
        calc |M.HLevel θ l z - M.HLevel θ (l - 1) z|
            ≤ |M.HLevel θ l z| + |M.HLevel θ (l - 1) z| := abs_sub _ _
          _ ≤ MH * (hA1.V_level θ l z) ^ ((1 : ℝ) / 2) +
                MH * (hA1.V_level θ (l - 1) z) ^ ((1 : ℝ) / 2) :=
              add_le_add (hH_sup θ l z) (hH_sup θ (l - 1) z)
          _ ≤ MH * (hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2)) +
                MH * (hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hV_k l) hMH_pos.le)
                (mul_le_mul_of_nonneg_left (hV_k (l - 1)) hMH_pos.le)
          _ = (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) := by ring
      have hdiff_int : Integrable (fun z ↦ M.HLevel θ l z - M.HLevel θ (l - 1) z) (M.K θ y) :=
        (hV_ex_int.const_mul (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2))).mono'
          ((hA1.measurable_HLevel θ l).sub (hA1.measurable_HLevel θ (l - 1))).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hdiff_pt z)
      have hEx_le : (hA1.V_exact θ y) ^ ((1 : ℝ) / 2) ≤
          hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) := by
        calc (hA1.V_exact θ y) ^ ((1 : ℝ) / 2)
            ≤ (hA1.C5 * hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow
                (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le y)).le
                (hV_exact_le θ (l - 1) y) (by norm_num)
          _ = hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) :=
              Real.mul_rpow hA1.C5_pos.le
                (zero_lt_one.trans_le ((hA1.drift_level θ (l - 1)).one_le y)).le
      have hC5_half : hA1.C5 ^ ((1 : ℝ) / 2) * hA1.C5 ^ ((1 : ℝ) / 2) = hA1.C5 := by
        rw [← Real.rpow_add hA1.C5_pos]; norm_num
      calc |markovOpFun (M.K θ) (fun z ↦ M.HLevel θ l z - M.HLevel θ (l - 1) z) y|
          ≤ ∫ z, |M.HLevel θ l z - M.HLevel θ (l - 1) z| ∂(M.K θ y) := abs_integral_le_integral_abs
        _ ≤ ∫ z, (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) * (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) ∂(M.K θ y) :=
            integral_mono hdiff_int.norm (hV_ex_int.const_mul _) hdiff_pt
        _ = (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) * ∫ z, (hA1.V_exact θ z) ^ ((1 : ℝ) / 2) ∂(M.K θ y) :=
            integral_const_mul _ _
        _ ≤ (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) *
              ((hA1.b_exact ^ ((1 : ℝ) / 2) + 2) * (hA1.V_exact θ y) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (rpow_integral_le_of_drift (hA1.drift_exact θ) hr_half y)
              (mul_nonneg (mul_nonneg (by norm_num) hMH_pos.le)
                (Real.rpow_nonneg hA1.C5_pos.le _))
        _ ≤ (2 * MH * hA1.C5 ^ ((1 : ℝ) / 2)) *
              ((hA1.b_exact ^ ((1 : ℝ) / 2) + 2) *
                (hA1.C5 ^ ((1 : ℝ) / 2) * (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hEx_le
                (add_nonneg (Real.rpow_nonneg (hA1.drift_exact θ).b_nonneg _) (by norm_num)))
              (mul_nonneg (mul_nonneg (by norm_num) hMH_pos.le)
                (Real.rpow_nonneg hA1.C5_pos.le _))
        _ = 2 * MH * (hA1.C5 ^ ((1 : ℝ) / 2) * hA1.C5 ^ ((1 : ℝ) / 2)) *
              (hA1.b_exact ^ ((1 : ℝ) / 2) + 2) *
              (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) := by ring
        _ = 2 * MH * hA1.C5 * (hA1.b_exact ^ ((1 : ℝ) / 2) + 2) *
              (hA1.V_level θ (l - 1) y) ^ ((1 : ℝ) / 2) := by rw [hC5_half]
    have hK_diff_le : ∀ x, |markovOpFun (M.K θ) (fun y ↦ M.HLevel θ l y - M.HLevel θ (l - 1) y) x| ≤
        (hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta) *
          (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2) := fun x ↦
      (abs_apply_le_weightedSupNorm_mul hW_pos hbdd_K_diff x).trans
        (mul_le_mul_of_nonneg_right (hA1.K_H_diff_conv ((1 : ℝ) / 2) hr_half θ l hl)
          (hW_pos x).le)
    have hK_diff_nn : 0 ≤ hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta :=
      mul_nonneg (hA1.C8_pos ((1 : ℝ) / 2) hr_half).le
        (Real.rpow_nonneg (dyadicStep_pos l).le _)
    obtain ⟨hp1, hp2⟩ := hpert θ l hl (M.HLevel θ l) (M.HLevel θ (l - 1))
      hMH_pos.le hΔH hK_diff_nn (hA1.measurable_HLevel θ l) (hA1.measurable_HLevel θ (l - 1))
      (hH_sup θ (l - 1)) hdiff_H hK_diff_le
    have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
    have hV_nn : ∀ x, 0 ≤ (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := fun x ↦
      Real.rpow_nonneg (zero_lt_one.trans_le ((hA1.drift_level θ l).one_le x)).le _
    have hdy_le_one : (dyadicStep l) ^ hA1.beta ≤ 1 :=
      Real.rpow_le_one (dyadicStep_pos l).le (dyadicStep_le_one l) hA1.beta_pos.le
    have hΔH_dy_le : ΔH * (dyadicStep l) ^ hA1.beta ≤ ΔH := by
      simpa using mul_le_mul_of_nonneg_left hdy_le_one hΔH
    have hinner1 : (MH + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
        hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta ≤
        max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ((dyadicStep l) ^ hA1.beta + ΔH) := by
      have hexp : (MH + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
          hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta =
          (MH + hA1.C8 ((1 : ℝ) / 2)) * (dyadicStep l) ^ hA1.beta +
            (ΔH + ΔH * (dyadicStep l) ^ hA1.beta) := by ring
      have h1 : (MH + hA1.C8 ((1 : ℝ) / 2)) * (dyadicStep l) ^ hA1.beta ≤
          max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * (dyadicStep l) ^ hA1.beta :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hdy_nn
      have h2 : 2 * ΔH ≤ max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ΔH :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hΔH
      rw [hexp, mul_add]; linarith
    have hinner2 : (MH + ΔH) * (dyadicStep l) ^ hA1.beta +
        hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta ≤
        max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ((dyadicStep l) ^ hA1.beta + ΔH) := by
      have hexp : (MH + ΔH) * (dyadicStep l) ^ hA1.beta +
          hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta =
          (MH + hA1.C8 ((1 : ℝ) / 2)) * (dyadicStep l) ^ hA1.beta +
            ΔH * (dyadicStep l) ^ hA1.beta := by ring
      have h1 : (MH + hA1.C8 ((1 : ℝ) / 2)) * (dyadicStep l) ^ hA1.beta ≤
          max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * (dyadicStep l) ^ hA1.beta :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hdy_nn
      have h2 : 2 * ΔH ≤ max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ΔH :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hΔH
      rw [hexp, mul_add]; linarith
    refine ⟨fun x ↦ (hp1 x).trans ?_, fun x ↦ (hp2 x).trans ?_⟩
    · calc C_pert0 * ((MH + ΔH) * (dyadicStep l) ^ hA1.beta + ΔH +
              hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta) *
              (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)
          ≤ C_pert0 * (max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ((dyadicStep l) ^ hA1.beta + ΔH)) *
              (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner1 hC_pert0_pos.le) (hV_nn x)
        _ = CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
            dsimp [CF_pert]; ring
    · calc C_pert0 * ((MH + ΔH) * (dyadicStep l) ^ hA1.beta +
              hA1.C8 ((1 : ℝ) / 2) * (dyadicStep l) ^ hA1.beta) *
              (hA1.V_level θ l x) ^ ((1 : ℝ) / 2)
          ≤ C_pert0 * (max (MH + hA1.C8 ((1 : ℝ) / 2)) 2 * ((dyadicStep l) ^ hA1.beta + ΔH)) *
              (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner2 hC_pert0_pos.le) (hV_nn x)
        _ = CF_pert * ((dyadicStep l) ^ hA1.beta + ΔH) * (hA1.V_level θ l x) ^ ((1 : ℝ) / 2) := by
            dsimp [CF_pert]; ring
  obtain ⟨Cav1, hCav1_pos, hav1⟩ := coupled_cross_sq_diff_bound hA1
    (fun θ l ↦ measurable_poissonSol (hA1.measurable_HLevel θ l))
    hCF_sup hCF_pert hCF_lip hC_hol_pos
    (fun θ l x ↦ (hsup θ l x).1)
    (fun θ l hl ΔH hΔH hdiff_H ↦ (hpert_app θ l hl ΔH hΔH hdiff_H).1)
    (fun θ l x y ↦ (hlip θ l x y (M.HLevel θ l) hMH_pos.le hA1.C14_pos.le
      (hA1.measurable_HLevel θ l) (hH_sup θ l) (hA1.H_level_D_lip θ l)).1)
    (fun θ θ' l x ↦ (hhol θ θ' l x).1)
    hD_symm hD_sq_int
  obtain ⟨Cav2, hCav2_pos, hav2⟩ := coupled_cross_sq_diff_bound hA1
    (fun θ l ↦
      (measurable_poissonSol
        (hA1.measurable_HLevel θ l)).stronglyMeasurable.integral_kernel.measurable)
    hCF_sup hCF_pert hCF_lip hC_hol_pos
    (fun θ l x ↦ (hsup θ l x).2)
    (fun θ l hl ΔH hΔH hdiff_H ↦ (hpert_app θ l hl ΔH hΔH hdiff_H).2)
    (fun θ l x y ↦ (hlip θ l x y (M.HLevel θ l) hMH_pos.le hA1.C14_pos.le
      (hA1.measurable_HLevel θ l) (hH_sup θ l) (hA1.H_level_D_lip θ l)).2)
    (fun θ θ' l x ↦ (hhol θ θ' l x).2)
    hD_symm hD_sq_int
  set C_all : ℝ := max (2 * CF_sup ^ 2) (max Cav1 Cav2)
  have hC_all_pos : 0 < C_all :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_all, hC_all_pos, fun θ₁ θ₂ l hl ΔH hΔH hdiff_H ↦ ?_⟩
  have := hA1.isMarkovKernel_KLevel θ₁ l
  have := hA1.isMarkovKernel_KLevel θ₂ (l - 1)
  have := hA1.isProbabilityMeasure_piLevel θ₁ l
  have := hA1.isProbabilityMeasure_piLevel θ₂ (l - 1)
  have := hA1.isProbabilityMeasure_piCoupled (θ₁, θ₂) l hl
  set πc : Measure (X × X) := M.piCoupled (θ₁, θ₂) l
  have hfst : πc.fst = M.piLevel θ₁ l := piCoupled_fst_eq hA1 θ₁ θ₂ hl
  have hsnd : πc.snd = M.piLevel θ₂ (l - 1) := piCoupled_snd_eq hA1 θ₁ θ₂ hl
  obtain ⟨hV1_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ₁ l) hr1 (hA1.invariant_KLevel θ₁ l)
  obtain ⟨hV2_pi, _⟩ :=
    rpow_invariant_integrable_and_le (hA1.drift_level θ₂ (l - 1)) hr1
      (hA1.invariant_KLevel θ₂ (l - 1))
  have hV1_pi' : Integrable (hA1.V_level θ₁ l) (M.piLevel θ₁ l) := by
    simpa only [Real.rpow_one] using hV1_pi
  have hV2_pi' : Integrable (hA1.V_level θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) := by
    simpa only [Real.rpow_one] using hV2_pi
  have hV1_int : Integrable (fun p : X × X ↦ hA1.V_level θ₁ l p.1) πc :=
    integrable_fst_comp (by rw [hfst]; exact hV1_pi')
  have hV2_int : Integrable (fun p : X × X ↦ hA1.V_level θ₂ (l - 1) p.2) πc :=
    integrable_snd_comp (by rw [hsnd]; exact hV2_pi')
  have hI_V1 : ∫ p : X × X, hA1.V_level θ₁ l p.1 ∂πc =
      ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) := by
    rw [integral_fst_comp (hA1.drift_level θ₁ l).measurable, hfst]
  have hI_V2 : ∫ p : X × X, hA1.V_level θ₂ (l - 1) p.2 ∂πc =
      ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) := by
    rw [integral_snd_comp (hA1.drift_level θ₂ (l - 1)).measurable, hsnd]
  have hhalf_sq : ∀ (θ : ℝ) (k : ℕ) (x : X),
      ((hA1.V_level θ k x) ^ ((1 : ℝ) / 2)) ^ 2 = hA1.V_level θ k x := fun θ k x ↦ by
    rw [← Real.rpow_natCast ((hA1.V_level θ k x) ^ _),
      ← Real.rpow_mul (zero_lt_one.trans_le ((hA1.drift_level θ k).one_le x)).le]
    norm_num
  have hsq_bound1 : |∫ p : X × X,
      ((poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 -
        (markovOpFun (M.KLevel θ₁ l)
          (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2) ∂πc| ≤
      C_all * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) := by
    have hpt : ∀ p : X × X,
        |(poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 -
          (markovOpFun (M.KLevel θ₁ l)
            (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2| ≤
        (2 * CF_sup ^ 2) * hA1.V_level θ₁ l p.1 := fun p ↦ by
      have hs := hsup θ₁ l p.1
      have h1 : (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 ≤
          CF_sup ^ 2 * hA1.V_level θ₁ l p.1 := by
        calc _ = |poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hs.1 2
          _ = CF_sup ^ 2 * hA1.V_level θ₁ l p.1 := by rw [mul_pow, hhalf_sq]
      have h2 : (markovOpFun (M.KLevel θ₁ l)
            (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2 ≤
          CF_sup ^ 2 * hA1.V_level θ₁ l p.1 := by
        calc _ = |markovOpFun (M.KLevel θ₁ l)
                (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₁ l p.1) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hs.2 2
          _ = CF_sup ^ 2 * hA1.V_level θ₁ l p.1 := by rw [mul_pow, hhalf_sq]
      have ha_sq : 0 ≤ (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 :=
        sq_nonneg _
      have hb_sq : 0 ≤ (markovOpFun (M.KLevel θ₁ l)
          (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2 :=
        sq_nonneg _
      have habs : |poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1 ^ 2 -
        markovOpFun (M.KLevel θ₁ l)
          (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1 ^ 2| ≤
        poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1 ^ 2 +
        markovOpFun (M.KLevel θ₁ l)
          (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1 ^ 2 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    have hint_diff : Integrable (fun p : X × X ↦
        (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 -
          (markovOpFun (M.KLevel θ₁ l)
            (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2) πc :=
      (hV1_int.const_mul (2 * CF_sup ^ 2)).mono'
        ((((measurable_poissonSol (hA1.measurable_HLevel θ₁ l)).comp measurable_fst).pow_const
          _).sub
          (((measurable_poissonSol
            (hA1.measurable_HLevel θ₁ l)).stronglyMeasurable.integral_kernel.measurable.comp
            measurable_fst).pow_const _)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hpt p)
    have hV1_nn : 0 ≤ ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) :=
      integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le x)).le
    calc _ ≤ ∫ p : X × X, |(poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l) p.1) ^ 2 -
              (markovOpFun (M.KLevel θ₁ l)
                (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)) p.1) ^ 2| ∂πc :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p : X × X, (2 * CF_sup ^ 2) * hA1.V_level θ₁ l p.1 ∂πc :=
          integral_mono hint_diff.norm (hV1_int.const_mul _) hpt
      _ = (2 * CF_sup ^ 2) * ∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l) := by
          rw [integral_const_mul, hI_V1]
      _ ≤ C_all * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
            (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) hV1_nn hC_all_pos.le
  have hsq_bound2 : |∫ p : X × X,
      ((poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1)) p.2) ^ 2 -
        (markovOpFun (M.KLevel θ₂ (l - 1))
          (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
            (M.HLevel θ₂ (l - 1))) p.2) ^ 2) ∂πc| ≤
      C_all * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) := by
    have hpt : ∀ p : X × X,
        |(poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1)) p.2) ^ 2 -
          (markovOpFun (M.KLevel θ₂ (l - 1))
            (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
              (M.HLevel θ₂ (l - 1))) p.2) ^ 2| ≤
        (2 * CF_sup ^ 2) * hA1.V_level θ₂ (l - 1) p.2 := fun p ↦ by
      have hs := hsup θ₂ (l - 1) p.2
      have h1 : (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
            (M.HLevel θ₂ (l - 1)) p.2) ^ 2 ≤ CF_sup ^ 2 * hA1.V_level θ₂ (l - 1) p.2 := by
        calc _ = |poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
                (M.HLevel θ₂ (l - 1)) p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hs.1 2
          _ = CF_sup ^ 2 * hA1.V_level θ₂ (l - 1) p.2 := by rw [mul_pow, hhalf_sq]
      have h2 : (markovOpFun (M.KLevel θ₂ (l - 1))
            (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
              (M.HLevel θ₂ (l - 1))) p.2) ^ 2 ≤ CF_sup ^ 2 * hA1.V_level θ₂ (l - 1) p.2 := by
        calc _ = |markovOpFun (M.KLevel θ₂ (l - 1))
                (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
                  (M.HLevel θ₂ (l - 1))) p.2| ^ 2 := (sq_abs _).symm
          _ ≤ (CF_sup * (hA1.V_level θ₂ (l - 1) p.2) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hs.2 2
          _ = CF_sup ^ 2 * hA1.V_level θ₂ (l - 1) p.2 := by rw [mul_pow, hhalf_sq]
      have ha_sq : 0 ≤ (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
          (M.HLevel θ₂ (l - 1)) p.2) ^ 2 := sq_nonneg _
      have hb_sq : 0 ≤ (markovOpFun (M.KLevel θ₂ (l - 1))
          (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
            (M.HLevel θ₂ (l - 1))) p.2) ^ 2 := sq_nonneg _
      have habs : |poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
          (M.HLevel θ₂ (l - 1)) p.2 ^ 2 -
        markovOpFun (M.KLevel θ₂ (l - 1))
          (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
            (M.HLevel θ₂ (l - 1))) p.2 ^ 2| ≤
        poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
          (M.HLevel θ₂ (l - 1)) p.2 ^ 2 +
        markovOpFun (M.KLevel θ₂ (l - 1))
          (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
            (M.HLevel θ₂ (l - 1))) p.2 ^ 2 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith
    have hint_diff : Integrable (fun p : X × X ↦
        (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1)) p.2) ^ 2 -
          (markovOpFun (M.KLevel θ₂ (l - 1))
            (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
              (M.HLevel θ₂ (l - 1))) p.2) ^ 2) πc :=
      (hV2_int.const_mul (2 * CF_sup ^ 2)).mono'
        (((measurable_poissonSol (hA1.measurable_HLevel θ₂ (l - 1))).comp
          measurable_snd).pow_const _ |>.sub
          (((measurable_poissonSol (hA1.measurable_HLevel θ₂
            (l - 1))).stronglyMeasurable.integral_kernel.measurable.comp
            measurable_snd).pow_const _)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hpt p)
    have hV2_nn : 0 ≤ ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) :=
      integral_nonneg fun y ↦ (zero_lt_one.trans_le ((hA1.drift_level θ₂ (l - 1)).one_le y)).le
    calc _ ≤ ∫ p : X × X,
            |(poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
                (M.HLevel θ₂ (l - 1)) p.2) ^ 2 -
              (markovOpFun (M.KLevel θ₂ (l - 1))
                (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1))
                  (M.HLevel θ₂ (l - 1))) p.2) ^ 2| ∂πc :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p : X × X, (2 * CF_sup ^ 2) * hA1.V_level θ₂ (l - 1) p.2 ∂πc :=
          integral_mono hint_diff.norm (hV2_int.const_mul _) hpt
      _ = (2 * CF_sup ^ 2) * ∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)) := by
          rw [integral_const_mul, hI_V2]
      _ ≤ C_all * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
            (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) hV2_nn hC_all_pos.le
  obtain ⟨ha1, ha2⟩ := hav1 θ₁ θ₂ l hl hΔH hdiff_H
  obtain ⟨hb1, hb2⟩ := hav2 θ₁ θ₂ l hl hΔH hdiff_H
  have hMV_nn : 0 ≤ max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
      (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) :=
    le_trans (integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le x)).le)
      (le_max_left _ _)
  have hrate_nn : 0 ≤ (dyadicStep l) ^ hA1.beta + ΔH + |θ₁ - θ₂| ^ hA1.zeta +
      Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc) := by
    have := Real.rpow_nonneg (dyadicStep_pos l).le hA1.beta
    have := Real.rpow_nonneg (abs_nonneg (θ₁ - θ₂)) hA1.zeta
    have := Real.sqrt_nonneg (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc)
    linarith
  have hCav1_le : Cav1 ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
  have hCav2_le : Cav2 ≤ C_all := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hsq_bound1, hsq_bound2,
    ha1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCav1_le hMV_nn) hrate_nn),
    ha2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCav1_le hMV_nn) hrate_nn),
    hb1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCav2_le hMV_nn) hrate_nn),
    hb2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCav2_le hMV_nn) hrate_nn)⟩

/-- **Lemma A.5 (`\label{lem:av}`, Appendix A)**: coupled expectation bound for
$\widehat{H}_{\theta_1, l}^2 \otimes 1 - \widehat{H}_{\theta_1, l} \otimes
\widehat{H}_{\theta_2, l-1}$ and $1 \otimes \widehat{H}_{\theta_2, l-1}^2 -
\widehat{H}_{\theta_1, l} \otimes \widehat{H}_{\theta_2, l-1}$ under level-rate
$|H_{\theta_1, l} - H_{\theta_1, l-1}|_{V_{\theta_1, l-1}^{1/2}} \le C_H \Delta_l^\beta$. -/
theorem coupled_poissonSol_sq_diff_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2)) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 ((1 : ℝ) / 2) * (dyadicStep 0) ^ hA1.beta)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ hA1.C5 * hA1.V_level θ' l x)
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l))
    {CH : ℝ} (hCH : 0 ≤ CH)
    (hH_diff_rate : ∀ θ l, 1 ≤ l → ∀ x,
      |M.HLevel θ l x - M.HLevel θ (l - 1) x| ≤
        CH * (dyadicStep l) ^ hA1.beta * (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2)) :
    ∃ C > 0, ∀ (θ₁ θ₂ : ℝ) (l : ℕ), 1 ≤ l →
      let πc : Measure (X × X) := M.piCoupled (θ₁, θ₂) l
      let Hhat1 : X → ℝ := poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l)
      let Hhat2 : X → ℝ :=
        poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1))
      let MV : ℝ := max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
      let rhs : ℝ := C * MV *
        ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc))
      |∫ p : X × X, ((Hhat1 p.1) ^ 2 - Hhat1 p.1 * Hhat2 p.2) ∂πc| ≤ rhs ∧
      |∫ p : X × X, ((Hhat2 p.2) ^ 2 - Hhat1 p.1 * Hhat2 p.2) ∂πc| ≤ rhs := by
  obtain ⟨C₀, hC₀, hbound⟩ := coupled_Hhat_and_KHhat_bounds hA1 hV_exact_le hK0_conv
    hV_theta hD_symm hD_sq_int
  refine ⟨C₀ * (1 + CH), mul_pos hC₀ (by linarith), fun θ₁ θ₂ l hl ↦ ?_⟩
  have hΔH_nn : 0 ≤ CH * (dyadicStep l) ^ hA1.beta :=
    mul_nonneg hCH (Real.rpow_nonneg (dyadicStep_pos l).le _)
  obtain ⟨_, _, h1, h2, _, _⟩ := hbound θ₁ θ₂ l hl hΔH_nn (hH_diff_rate θ₁ l hl)
  have hMV_nn : 0 ≤ max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
      (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) :=
    le_trans (integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le x)).le)
      (le_max_left _ _)
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ₁ - θ₂| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)) :=
    Real.sqrt_nonneg _
  have hrate :
      (dyadicStep l) ^ hA1.beta + CH * (dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
        Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)) ≤
      (1 + CH) * ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
        Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l))) := by
    nlinarith
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;>
  · calc C₀ * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
            (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
          ((dyadicStep l) ^ hA1.beta + CH * (dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)))
        ≤ C₀ * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
              (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
            ((1 + CH) * ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)))) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg hC₀.le hMV_nn)
      _ = C₀ * (1 + CH) * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
              (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
            ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l))) := by
          ring

/-- **Lemma A.6 (`\label{lem:av1}`, Appendix A)**: coupled expectation bound for
$K_{\theta_1, l}(\widehat{H}_{\theta_1, l})^2 \otimes 1 -
K_{\theta_1, l}(\widehat{H}_{\theta_1, l}) \otimes K_{\theta_2, l-1}(\widehat{H}_{\theta_2, l-1})$
and $1 \otimes K_{\theta_2, l-1}(\widehat{H}_{\theta_2, l-1})^2 -
K_{\theta_1, l}(\widehat{H}_{\theta_1, l}) \otimes
K_{\theta_2, l-1}(\widehat{H}_{\theta_2, l-1})$. -/
theorem coupled_markovOpFun_poissonSol_sq_diff_le {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (hK0_conv : ∀ θ,
      kernelWeightedNorm (fun x ↦ (hA1.V_level θ 0 x) ^ ((1 : ℝ) / 2)) (M.KLevel θ 0) (M.K θ) ≤
        hA1.C6 ((1 : ℝ) / 2) * (dyadicStep 0) ^ hA1.beta)
    (hV_theta : ∀ θ θ' l x, hA1.V_level θ l x ≤ hA1.C5 * hA1.V_level θ' l x)
    (hD_symm : ∀ x y, hA1.D y x ≤ hA1.D x y)
    (hD_sq_int : ∀ θ₁ θ₂ l, 1 ≤ l →
      Integrable (fun p : X × X ↦ (hA1.D p.1 p.2) ^ 2) (M.piCoupled (θ₁, θ₂) l))
    {CH : ℝ} (hCH : 0 ≤ CH)
    (hH_diff_rate : ∀ θ l, 1 ≤ l → ∀ x,
      |M.HLevel θ l x - M.HLevel θ (l - 1) x| ≤
        CH * (dyadicStep l) ^ hA1.beta * (hA1.V_level θ (l - 1) x) ^ ((1 : ℝ) / 2)) :
    ∃ C > 0, ∀ (θ₁ θ₂ : ℝ) (l : ℕ), 1 ≤ l →
      let πc : Measure (X × X) := M.piCoupled (θ₁, θ₂) l
      let KH1 : X → ℝ := markovOpFun (M.KLevel θ₁ l)
        (poissonSol (M.KLevel θ₁ l) (M.piLevel θ₁ l) (M.HLevel θ₁ l))
      let KH2 : X → ℝ := markovOpFun (M.KLevel θ₂ (l - 1))
        (poissonSol (M.KLevel θ₂ (l - 1)) (M.piLevel θ₂ (l - 1)) (M.HLevel θ₂ (l - 1)))
      let MV : ℝ := max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
        (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1)))
      let rhs : ℝ := C * MV *
        ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
          Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂πc))
      |∫ p : X × X, ((KH1 p.1) ^ 2 - KH1 p.1 * KH2 p.2) ∂πc| ≤ rhs ∧
      |∫ p : X × X, ((KH2 p.2) ^ 2 - KH1 p.1 * KH2 p.2) ∂πc| ≤ rhs := by
  obtain ⟨C₀, hC₀, hbound⟩ := coupled_Hhat_and_KHhat_bounds hA1 hV_exact_le hK0_conv
    hV_theta hD_symm hD_sq_int
  refine ⟨C₀ * (1 + CH), mul_pos hC₀ (by linarith), fun θ₁ θ₂ l hl ↦ ?_⟩
  have hΔH_nn : 0 ≤ CH * (dyadicStep l) ^ hA1.beta :=
    mul_nonneg hCH (Real.rpow_nonneg (dyadicStep_pos l).le _)
  obtain ⟨_, _, _, _, h1, h2⟩ := hbound θ₁ θ₂ l hl hΔH_nn (hH_diff_rate θ₁ l hl)
  have hMV_nn : 0 ≤ max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
      (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) :=
    le_trans (integral_nonneg fun x ↦ (zero_lt_one.trans_le ((hA1.drift_level θ₁ l).one_le x)).le)
      (le_max_left _ _)
  have hdy_nn : 0 ≤ (dyadicStep l) ^ hA1.beta := Real.rpow_nonneg (dyadicStep_pos l).le _
  have hth_nn : 0 ≤ |θ₁ - θ₂| ^ hA1.zeta := Real.rpow_nonneg (abs_nonneg _) _
  have hD_nn : 0 ≤ Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)) :=
    Real.sqrt_nonneg _
  have hrate :
      (dyadicStep l) ^ hA1.beta + CH * (dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
        Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)) ≤
      (1 + CH) * ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
        Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l))) := by
    nlinarith
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;>
  · calc C₀ * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
            (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
          ((dyadicStep l) ^ hA1.beta + CH * (dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
            Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)))
        ≤ C₀ * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
              (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
            ((1 + CH) * ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l)))) :=
          mul_le_mul_of_nonneg_left hrate (mul_nonneg hC₀.le hMV_nn)
      _ = C₀ * (1 + CH) * max (∫ x, hA1.V_level θ₁ l x ∂(M.piLevel θ₁ l))
              (∫ y, hA1.V_level θ₂ (l - 1) y ∂(M.piLevel θ₂ (l - 1))) *
            ((dyadicStep l) ^ hA1.beta + |θ₁ - θ₂| ^ hA1.zeta +
              Real.sqrt (∫ p : X × X, (hA1.D p.1 p.2) ^ 2 ∂(M.piCoupled (θ₁, θ₂) l))) := by
          ring

end CoupledCrossMoments

end Papers.arxiv_2504_06603
