module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.ExpOUGirsanov

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# True Martingale Property of the Exponential OU Asset Price for $\rho \le 0$

This module proves Obligation A (Proposition 7.2 / Theorem 7.1 martingale sufficiency for
$\rho \le 0$, `Sonin_03.01.2025.tex`, Section 7) of Yuri Kabanov and Mikhail A. Sonin,
*"On the entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck stochastic
volatility model"* (`arXiv:2501.02396v1`):

1. **Correlated Girsanov invariance for bounded predictable drifts**:
   `isFilteredCorrelatedBrownian_girsanovDrift_of_bdd` extends
   `isFilteredCorrelatedBrownian_girsanovDrift_zero_of_bdd` from `ρ = 0` to general correlation
   `ρ ∈ [-1, 1]` via Paul Lévy decorrelation (`decorrelatedBMCoord`) and degenerate `ρ = ±1`
   identification (`ae_eq_smul_of_martingale_mul_sub`), and
   `isFilteredCorrelatedBrownian_girsanovDrift_det` specializes to deterministic continuous drifts.
2. **True martingale property for $\rho \le 0$ (`martingale_expOUAssetPrice_of_rho_nonpos`)**:
   under `Q₀ = girsanovMeasure P (hB.stochasticExp (-λ)) T`, the clamped asset price
   `t ↦ expOUAssetPrice p s₀ hB W (min t T)` reduces via `localItoIntegral_girsanovDrift_eq` to
   `s₀ * hBo.stochasticExp Y (min t T)`. Using one-sided upper hitting times `τ_n` of the
   log-volatility `V = expOUVolatilityLog p W`, a pathwise Volterra Fubini identity showing the
   `p.ρ * Y_n` drift contribution is nonpositive when `p.ρ ≤ 0`, and the continuous-time Doob `L²`
   maximal inequality under the tilted measures `R_n`, we obtain `Q₀`-expectation `1` and conclude
   by `martingale_stochasticExp_min_iff_integral_eq_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Correlated Girsanov Invariance for Bounded and Deterministic Drifts -/

/-- **General Girsanov invariance for correlated Brownian motion with bounded predictable drift**:
if `(B, W)` is a filtered `ρ`-correlated Brownian pair under `P` and `H` is strongly predictable
and uniformly bounded by `K ≥ 0`, then under `Q = girsanovMeasure P (hB.stochasticExp H) T`, the
shifted pair `(girsanovDrift B H T, girsanovDrift W (fun s ω ↦ ρ * H s ω) T)` remains a filtered
`ρ`-correlated Brownian pair. -/
theorem isFilteredCorrelatedBrownian_girsanovDrift_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {ρ : ℝ}
    (hBW : IsFilteredCorrelatedBrownian ℱ ρ B W P)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hW_pred : IsStronglyPredictable ℱ W)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (T : ℝ≥0) {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    let Q := girsanovMeasure P (hBW.isFilteredPreBrownianReal_fst.stochasticExp H) T
    let B' := girsanovDrift B H T
    let W' := girsanovDrift W (fun s ω ↦ ρ * H s ω) T
    IsFilteredCorrelatedBrownian ℱ ρ B' W' Q := by
  intro Q B' W'
  have hP_prob : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  have hB := hBW.isFilteredPreBrownianReal_fst
  have hW := hBW.isFilteredPreBrownianReal_snd
  have hcB := hBW.ae_continuous_fst
  have hcW := hBW.ae_continuous_snd
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (brownianIntegrable_of_isStronglyPredictable_bdd hH_pred K hHb).locallyBrownianIntegrable
  have hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K := fun s _ ω ↦ hHb s ω
  obtain ⟨hQ_prob, hQP, _, hB', hB'_bm⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc hbdd
  have : IsProbabilityMeasure Q := hQ_prob
  have h_degen (hc2 : ρ ^ 2 = 1) : IsFilteredCorrelatedBrownian ℱ ρ B' W' Q := by
    have hW_ae : W ≡ᵐ[P] fun t ω ↦ ρ * B t ω :=
      ae_eq_smul_of_martingale_mul_sub hB hW hcB hcW hc2 hBW.martingale_mul_sub
    have hW'_ae : W' ≡ᵐ[Q] fun t ω ↦ ρ * B' t ω := by
      filter_upwards [hQP hW_ae] with ω hω t
      simp only [W', B', girsanovDrift_apply, hω t, integral_const_mul]; ring
    have hW'_adp : Adapted ℱ W' := fun t ↦
      (stronglyAdapted_girsanovDrift (fun s ↦ (hW.adapted s).stronglyMeasurable)
        (hH_pred.const_mul ρ) T t).measurable
    have h1 : IsFilteredCorrelatedBrownian ℱ 1 B' B' Q :=
      ⟨by norm_num, hQ_prob, hB', hB', hB'_bm.2, hB'_bm.2,
        (hB'.martingale_sq_sub).congr
          (fun t ↦ (((hB'.adapted t).mul (hB'.adapted t)).sub
            measurable_const).stronglyMeasurable)
          fun _ ↦ .of_forall fun _ ↦ by dsimp only [B']; simp [sq]⟩
    rcases sq_eq_one_iff.mp hc2 with hρ1 | hρm1
    · rw [hρ1]; exact h1.congr_snd (by simpa [hρ1] using hW'_ae) hW'_adp
    · rw [hρm1]
      have h1neg := h1.neg_right
      have hW'_ae' : W' ≡ᵐ[Q] (-B') := by
        filter_upwards [hW'_ae] with ω hω t
        change W' t ω = -B' t ω; simpa [hρm1] using hω t
      exact (by simpa only [one_mul, neg_mul] using h1neg :
        IsFilteredCorrelatedBrownian ℱ (-1) B' (-B') Q).congr_snd hW'_ae' hW'_adp
  rcases eq_or_ne ρ (-1) with hρ_neg | hρ_ne_neg
  · exact h_degen (by rw [hρ_neg]; norm_num)
  · rcases eq_or_ne ρ 1 with hρ_one | hρ_ne_one
    · exact h_degen (by rw [hρ_one]; norm_num)
    · have hρ_ioo : ρ ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hBW.mem_Icc.1 hρ_ne_neg.symm, lt_of_le_of_ne hBW.mem_Icc.2 hρ_ne_one⟩
      let Bt := decorrelatedBMCoord ρ B W
      have hBBt : IsFilteredCorrelatedBrownian ℱ 0 B Bt P :=
        hBW.isFilteredCorrelatedBrownian_decorrelatedBMCoord hρ_ioo
      have hBt_pred : IsStronglyPredictable ℱ Bt := by
        have h_eq : Function.uncurry Bt = fun p : ℝ≥0 × Ω ↦
            (Function.uncurry W p - ρ * Function.uncurry B p) * (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
          ext ⟨s, ω⟩
          simp only [Function.uncurry_apply_pair, Bt, decorrelatedBMCoord_apply, div_eq_mul_inv]
        change StronglyMeasurable[ℱ.predictable] (Function.uncurry Bt)
        rw [h_eq]
        exact (hW_pred.sub (hB_pred.const_mul ρ)).mul_const _
      have hB'Bt_Q := isFilteredCorrelatedBrownian_girsanovDrift_zero_of_bdd hBBt hB_pred
        hBt_pred hH_pred T hK0 hHb
      let barRho : ℝ := Real.sqrt (1 - ρ ^ 2)
      have hsq_sum : ρ ^ 2 + barRho ^ 2 = 1 := by
        dsimp only [barRho]; rw [Real.sq_sqrt (by nlinarith [hρ_ioo.1, hρ_ioo.2])]; ring
      have hrot := hB'Bt_Q.linearComb_of_zero
        (a₁ := 1) (b₁ := 0) (a₂ := ρ) (b₂ := barRho) (by norm_num) hsq_sum (by ring)
      have h1_eq : (1 : ℝ) • B' + (0 : ℝ) • Bt = B' := by ext t ω; simp
      have h2_eq : ρ • B' + barRho • Bt = W' := by
        ext t ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, B', W', girsanovDrift_apply]
        have hdecomp := eq_add_mul_decorrelatedBMCoord hρ_ioo B W t ω
        dsimp only [Bt, barRho] at hdecomp ⊢; rw [integral_const_mul]; linarith
      rwa [h1_eq, h2_eq] at hrot

/-- **Deterministic-drift Girsanov invariance for correlated Brownian motion**: if `(B, W)` is
filtered `ρ`-correlated Brownian under `P` and `f : ℝ → ℝ` is continuous, then under
`Q = girsanovMeasure P (hB.stochasticExp (fun t _ ↦ -f t)) T`, the shifted pair
`(girsanovDrift B (fun t _ ↦ -f t) T, girsanovDrift W (fun t _ ↦ -ρ * f t) T)` is a filtered
`ρ`-correlated Brownian pair. -/
theorem isFilteredCorrelatedBrownian_girsanovDrift_det {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {ρ : ℝ}
    (hBW : IsFilteredCorrelatedBrownian ℱ ρ B W P)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hW_pred : IsStronglyPredictable ℱ W)
    {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ -f (t : ℝ)
    let Q := girsanovMeasure P (hBW.isFilteredPreBrownianReal_fst.stochasticExp H) T
    let B' := girsanovDrift B H T
    let W' := girsanovDrift W (fun t _ ↦ -ρ * f (t : ℝ)) T
    IsFilteredCorrelatedBrownian ℱ ρ B' W' Q := by
  intro H Q B' W'
  have hP_prob : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  have hB := hBW.isFilteredPreBrownianReal_fst
  have hH_cont : Continuous (fun t : ℝ≥0 ↦ -f (t : ℝ)) := hf.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hH_cont.continuousOn
  let H₀ : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ T then -f (s : ℝ) else 0
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_det_continuous (ℱ := ℱ) hf.neg
  have hH₀_pred : IsStronglyPredictable ℱ H₀ := by
    simpa only [H₀, Function.const_apply, WithTop.coe_le_coe] using
      IsStronglyPredictable.ite_le hH_bi.isStronglyPredictable (isStoppingTime_const ℱ T)
  have hHb : ∀ s ω, |H₀ s ω| ≤ max K₀ 0 := fun s _ ↦ by
    dsimp only [H₀]; split_ifs with hs
    · exact (hK₀ s ⟨zero_le, hs⟩).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hres := isFilteredCorrelatedBrownian_girsanovDrift_of_bdd hBW hB_pred hW_pred
    hH₀_pred T (le_max_right K₀ 0) hHb
  have hB_eq : girsanovDrift B H₀ T = B' := by
    ext t ω; simp only [B', girsanovDrift_apply]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [H₀, H]; exact ite_eq_left (hs.2.trans (min_le_right t T))
  have hW_eq : girsanovDrift W (fun s ω ↦ ρ * H₀ s ω) T = W' := by
    ext t ω; simp only [W', girsanovDrift_apply]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [H₀]; rw [ite_eq_left (hs.2.trans (min_le_right t T))]; ring
  have hZ_ae : hB.stochasticExp H₀ T =ᵐ[P] hB.stochasticExp H T := by
    have hstop := (hB.stoppedProcess_stochasticExp_indist hBW.ae_continuous_fst
      hH_bi.locallyBrownianIntegrable (isStoppingTime_const ℱ T)).ae_eq_eval T
    have hH_ite : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then H t ω else 0)
        = H₀ := by ext t ω; simp only [WithTop.coe_le_coe, H₀, H]
    rw [hH_ite] at hstop
    exact hstop.mono fun ω hω ↦ by rw [stoppedProcess_const_apply, min_self] at hω; exact hω.symm
  have hQ_eq : girsanovMeasure P (hB.stochasticExp H₀) T = Q := by
    dsimp only [Q]; rw [girsanovMeasure_def, girsanovMeasure_def]
    exact withDensity_congr_ae (hZ_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rwa [hB_eq, hW_eq, hQ_eq] at hres

/-! ### 2. Pathwise Volterra Fubini Identity -/

/-- Pathwise Volterra / Fubini integration-by-parts identity for `A u = ∫ r in Ioc 0 u, g r`:
$$A(t) - \alpha \int_0^t e^{-\alpha(t-s)} A(s)\,ds = \int_0^t e^{-\alpha(t-r)} g(r)\,dr$$
for any measurable bounded `g : ℝ≥0 → ℝ` and `α > 0`. -/
private lemma volterra_integral_Ioc_nnvolume {g : ℝ≥0 → ℝ} (hg_m : Measurable g)
    {C : ℝ} (hg_bdd : ∀ r, |g r| ≤ C) {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    let A : ℝ≥0 → ℝ := fun u ↦ ∫ r in Ioc 0 u, g r ∂nnvolume
    A t - α * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) * A s.toNNReal =
      ∫ r in Ioc 0 t, Real.exp (-α * ((t : ℝ) - (r : ℝ))) * g r ∂nnvolume := by
  intro A
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_bdd 0)
  let h : ℝ → ℝ := fun r ↦ g r.toNNReal
  have hm_h : Measurable h := hg_m.comp measurable_real_toNNReal
  have hbdd_h : ∀ r : ℝ, |h r| ≤ C := fun r ↦ hg_bdd r.toNNReal
  have hA_eq (u : ℝ≥0) : A u = ∫ r in Ioc (0 : ℝ) (u : ℝ), h r ∂volume := by
    have h1 : A u = ∫ r in Ioc 0 u, h (r : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [h, Real.toNNReal_coe]
    rw [h1, integral_Ioc_nnvolume_eq_interval h u, intervalIntegral.integral_of_le u.coe_nonneg]
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ → ℝ := fun s r ↦
    if r < s ∧ s ≤ (t : ℝ) then Real.exp (-α * ((t : ℝ) - s)) * h r else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_fst))).measurable).mul
        (hm_h.comp measurable_snd))
      measurable_const
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable C (.of_forall fun ⟨s, r⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, K, Real.norm_eq_abs]
    split_ifs with hs
    · have hexp_le : Real.exp (-α * ((t : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
          (sub_nonneg.mpr hs.2))
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le (hbdd_h r) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)
    · simpa only [abs_zero] using hC0
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hLHS : ∫ s, ∫ r, K s r ∂μ ∂μ =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) * A s.toNNReal := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinner : (∫ r, K s r ∂μ) =
        Real.exp (-α * ((t : ℝ) - s)) * ∫ r in Ioc (0 : ℝ) (t : ℝ),
          (Ioo (0 : ℝ) s).indicator h r ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      dsimp only [K]
      by_cases hrs : r < s
      · rw [ite_eq_left ⟨hrs, hs.2⟩, indicator_of_mem (⟨hr.1, hrs⟩ : r ∈ Ioo (0 : ℝ) s)]
      · rw [ite_eq_right (fun h' ↦ hrs h'.1),
          indicator_of_notMem (fun (h' : r ∈ Ioo (0 : ℝ) s) ↦ hrs h'.2), mul_zero]
    rw [hinner, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
    congr 1; rw [hA_eq s.toNNReal, Real.coe_toNNReal s hs.1.le]
  have hRHS : ∫ r, ∫ s, K s r ∂μ ∂μ =
      (1 / α) * ((∫ r in Ioc (0 : ℝ) (t : ℝ), h r ∂volume) -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - r)) * h r ∂volume) := by
    have hint_h : IntegrableOn h (Ioc (0 : ℝ) (t : ℝ)) volume :=
      IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        hm_h.aestronglyMeasurable C (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hbdd_h r)
    have hint_eh : IntegrableOn (fun r ↦ Real.exp (-α * ((t : ℝ) - r)) * h r)
        (Ioc (0 : ℝ) (t : ℝ)) volume :=
      hint_h.bdd_mul (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).measurable
        ).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
            (sub_nonneg.mpr hr.2)))
    rw [← integral_sub hint_h hint_eh, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hinner : (∫ s, K s r ∂μ) =
        h r * ∫ s in r..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) := by
      rw [intervalIntegral.integral_of_le hr.2, ← integral_const_mul,
        ← inter_eq_right.mpr (Ioc_subset_Ioc_left hr.1.le),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [K]
      by_cases hrs : r < s
      · rw [ite_eq_left ⟨hrs, hs.2⟩, indicator_of_mem (⟨hrs, hs.2⟩ : s ∈ Ioc r (t : ℝ)), mul_comm]
      · rw [ite_eq_right (fun h' ↦ hrs h'.1),
          indicator_of_notMem (fun (h' : s ∈ Ioc r (t : ℝ)) ↦ hrs h'.1)]
    have hderiv (s : ℝ) : HasDerivAt (fun x : ℝ ↦ (1 / α) * Real.exp (-α * ((t : ℝ) - x)))
        (Real.exp (-α * ((t : ℝ) - s))) s := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -α * ((t : ℝ) - x)) α s := by
        simpa using (((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-α))
      have hd2 := (hd1.exp).const_mul (1 / α)
      refine hd2.congr_deriv ?_
      field_simp [hα.ne']
    have hftc : ∫ s in r..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) =
        (1 / α) * (1 - Real.exp (-α * ((t : ℝ) - r))) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable r t)]
      rw [sub_self, mul_zero, Real.exp_zero]; ring
    rw [hinner, hftc]; ring
  have hRHS_val :
      ∫ r in Ioc 0 t, Real.exp (-α * ((t : ℝ) - (r : ℝ))) * g r ∂nnvolume =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - r)) * h r ∂volume := by
    have h1 : (∫ r in Ioc 0 t, Real.exp (-α * ((t : ℝ) - (r : ℝ))) * g r ∂nnvolume) =
        ∫ r in Ioc 0 t, Real.exp (-α * ((t : ℝ) - (r : ℝ))) * h (r : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [h, Real.toNNReal_coe]
    rw [h1, integral_Ioc_nnvolume_eq_interval (fun r : ℝ ↦ Real.exp (-α * ((t : ℝ) - r)) * h r) t,
      intervalIntegral.integral_of_le t.coe_nonneg]
  rw [hA_eq t, hRHS_val]
  have hcomb : α * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) * A s.toNNReal =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), h r ∂volume) -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - r)) * h r ∂volume := by
    calc α * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-α * ((t : ℝ) - s)) * A s.toNNReal
        = α * (∫ s, ∫ r, K s r ∂μ ∂μ) := by rw [hLHS]
      _ = α * (∫ r, ∫ s, K s r ∂μ ∂μ) := by rw [hswap]
      _ = α * ((1 / α) * ((∫ r in Ioc (0 : ℝ) (t : ℝ), h r ∂volume) -
            ∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-α * ((t : ℝ) - r)) * h r ∂volume)) := by
          rw [hRHS]
      _ = _ := by field_simp [hα.ne']
  linarith

/-! ### 3. True Martingale Property for `ρ ≤ 0` (Obligation A) -/

/-- **True martingale property of the exponential OU asset price under $Q^o$ for $\rho \le 0$**:
for every parameter bundle `p : ExpOUParams` with `p.ρ ≤ 0`, every initial price `s₀ : ℝ`, every
continuous filtered `p.ρ`-correlated Brownian pair `(B, W)` under `P`, and every finite horizon
`T : ℝ≥0`, the stopped asset price process `t ↦ expOUAssetPrice p s₀ hB W (min t T)` is a true
`(ℱ, Q₀)`-martingale under the minimal-entropy measure
`Q₀ = girsanovMeasure P (hB.stochasticExp (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ))) T`. -/
theorem martingale_expOUAssetPrice_of_rho_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) (s₀ : ℝ) (hρ : p.ρ ≤ 0)
    (hBW : IsFilteredCorrelatedBrownian ℱ p.ρ B W P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω))
    (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    let hB := hBW.isFilteredPreBrownianReal_fst
    Martingale (fun t ω ↦ expOUAssetPrice p s₀ hB W (min t T) ω) ℱ
      (girsanovMeasure P
        (hB.stochasticExp (fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ))) T) := by
  intro hB
  have hP_prob : IsProbabilityMeasure P := hBW.isProbabilityMeasure
  have hW := hBW.isFilteredPreBrownianReal_snd
  have hcB := hBW.ae_continuous_fst
  have hB_adap : StronglyAdapted ℱ B := fun t ↦ (hB.adapted t).stronglyMeasurable
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hB_pred : IsStronglyPredictable ℱ B :=
    hB_adap.isStronglyPredictable_of_continuous hcB_all
  have hW_pred : IsStronglyPredictable ℱ W :=
    hW_adap.isStronglyPredictable_of_continuous hcW_all
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  let Hlam : ℝ≥0 → Ω → ℝ := fun t _ ↦ -expOUMarketPriceOfRisk p (t : ℝ)
  let Q₀ := girsanovMeasure P (hB.stochasticExp Hlam) T
  let B₀ := girsanovDrift B Hlam T
  let W₀ := girsanovDrift W (fun t _ ↦ -p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) T
  have hBW_Q₀ : IsFilteredCorrelatedBrownian ℱ p.ρ B₀ W₀ Q₀ :=
    isFilteredCorrelatedBrownian_girsanovDrift_det hBW hB_pred hW_pred hlam_cont T
  have : IsProbabilityMeasure Q₀ := hBW_Q₀.isProbabilityMeasure
  have hBo := hBW_Q₀.isFilteredPreBrownianReal_fst
  have hWo := hBW_Q₀.isFilteredPreBrownianReal_snd
  have hcBo := hBW_Q₀.ae_continuous_fst
  have hHlam_cont : Continuous (fun t : ℝ≥0 ↦ -expOUMarketPriceOfRisk p (t : ℝ)) :=
    hlam_cont.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hHlam_cont.continuousOn
  have hHlam_loc : LocallyBrownianIntegrable ℱ P Hlam :=
    (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hlam_cont.neg).locallyBrownianIntegrable
  have hbdd_lam : ∀ s ∈ Ioc 0 T, ∀ ω : Ω, |Hlam s ω| ≤ max K₀ 0 := fun s hs _ ↦
    (hK₀ s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)
  obtain ⟨_, hQ₀P, hPQ₀, _, _⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hHlam_loc hbdd_lam
  have hB₀_cont_all : ∀ ω, Continuous (fun t ↦ B₀ t ω) := fun ω ↦ by
    simp_rw [B₀, girsanovDrift_apply]
    exact (hcB_all ω).sub ((continuous_integral_Ioc_nnvolume hHlam_cont).comp
      (continuous_id.min continuous_const))
  have hW₀_cont_all : ∀ ω, Continuous (fun t ↦ W₀ t ω) := fun ω ↦ by
    have hcont_fW : Continuous (fun t : ℝ≥0 ↦ -p.ρ * expOUMarketPriceOfRisk p (t : ℝ)) :=
      continuous_const.mul (hlam_cont.comp NNReal.continuous_coe)
    simp_rw [W₀, girsanovDrift_apply]
    exact (hcW_all ω).sub ((continuous_integral_Ioc_nnvolume hcont_fW).comp
      (continuous_id.min continuous_const))
  have hB₀_pred : IsStronglyPredictable ℱ B₀ :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hBo.adapted t).stronglyMeasurable) hB₀_cont_all
  have hW₀_pred : IsStronglyPredictable ℱ W₀ :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hWo.adapted t).stronglyMeasurable) hW₀_cont_all
  let V : ℝ≥0 → Ω → ℝ := expOUVolatilityLog p W
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ p.σ * Real.exp (V s ω)
  have hV_adap : StronglyAdapted ℱ V := stronglyAdapted_expOUVolatilityLog p hW_adap hcW_all
  have hV_pred : IsStronglyPredictable ℱ V :=
    isStronglyPredictable_expOUVolatilityLog p hW_adap hcW_all
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) := fun ω ↦
    continuous_expOUVolatilityLog p (hcW_all ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable hV_pred).const_mul p.σ
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦
    continuous_expOUStochasticVol p (hcW_all ω)
  have hY_loc_Q₀ : LocallyBrownianIntegrable ℱ Q₀ Y :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous hY_pred hY_cont
  have hB₀_eq (u : ℝ≥0) (ω : Ω) :
      B₀ u ω = B u ω + ∫ s in Ioc 0 (min u T), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
    rw [show B₀ u ω = girsanovDrift B Hlam T u ω from rfl, girsanovDrift_apply,
      sub_eq_add_neg, ← integral_neg]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [Hlam]
  have hloc_Y := localItoIntegral_girsanovDrift_eq hB hcB hBo hcBo hQ₀P hPQ₀
    hlam_cont hB₀_eq hY_pred (.of_forall hY_cont)
  have hS_ito := isItoProcess_expOUAssetPrice p s₀ hB hcB hW_adap hcW_all
  have hS_min_adp : StronglyAdapted ℱ (fun t ω ↦ expOUAssetPrice p s₀ hB W (min t T) ω) :=
    fun t ↦ (hS_ito.isStronglyPredictable_X.stronglyAdapted (min t T)).mono
      (ℱ.mono (min_le_left t T))
  have hS_ae_Q₀ (t : ℝ≥0) :
      (fun ω ↦ s₀ * hBo.stochasticExp Y (min t T) ω) =ᵐ[Q₀]
        fun ω ↦ expOUAssetPrice p s₀ hB W (min t T) ω := by
    filter_upwards [hQ₀P hloc_Y] with ω hω
    have hloc_t := hω (min t T) (min_le_right t T)
    rw [expOUAssetPrice_apply, hBo.stochasticExp_apply]
    have hdrift_eq :
        (∫ s in Ioc 0 (min t T), ((p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) -
          (1 / 2 : ℝ) * (Y s ω) ^ 2) ∂nnvolume) =
        (∫ s in Ioc 0 (min t T), Y s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
          (1 / 2 : ℝ) * itoQuadVar Y (min t T) ω := by
      have hi1 : IntegrableOn (fun s : ℝ≥0 ↦ (p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω))
          (Ioc 0 (min t T)) nnvolume :=
        integrableOn_nnvolume_of_continuous
          ((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).mul
            (Real.continuous_exp.comp (hV_cont ω))) (min t T)
      have hi2 : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * (Y s ω) ^ 2)
          (Ioc 0 (min t T)) nnvolume :=
        integrableOn_nnvolume_of_continuous (continuous_const.mul ((hY_cont ω).pow 2)) (min t T)
      rw [integral_sub hi1 hi2, itoQuadVar_apply, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [Y]; simp only [expOUMarketPriceOfRisk_apply]
      field_simp [p.sigma_ne_zero]
    change s₀ * Real.exp (hBo.localItoIntegral Y (min t T) ω -
        (1 / 2 : ℝ) * itoQuadVar Y (min t T) ω) =
      s₀ * Real.exp ((∫ s in Ioc 0 (min t T), ((p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) -
        (1 / 2 : ℝ) * (Y s ω) ^ 2) ∂nnvolume) + hB.localItoIntegral Y (min t T) ω)
    rw [hloc_t, hdrift_eq]; congr 2; ring
  have hY_int_one : ∫ ω, hBo.stochasticExp Y T ω ∂Q₀ = 1 := by
    refine le_antisymm (hBo.integral_stochasticExp_le_one hcBo hY_loc_Q₀ T) ?_
    let Lmax : ℝ := max K₀ 0
    have hLmax_nn : 0 ≤ Lmax := le_max_right K₀ 0
    have hlam_bdd_T : ∀ r : ℝ≥0, r ≤ T → |expOUMarketPriceOfRisk p (r : ℝ)| ≤ Lmax := by
      intro r hr
      simpa only [Real.norm_eq_abs, abs_neg] using (hK₀ r ⟨zero_le, hr⟩).trans (le_max_left K₀ 0)
    let C_det : ℝ := |p.θ / p.α| + |p.v - p.θ / p.α| +
      p.β * (1 + p.α * (T : ℝ)) * (Lmax * (T : ℝ))
    let K_T : ℝ := p.β * (1 + p.α * (T : ℝ))
    have hKT_pos : 0 < K_T :=
      mul_pos p.hβ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg p.hα.le T.coe_nonneg))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_det - max p.v 0)
    have hbound_n (n : ℕ) (hn : N₀ ≤ n) :
        1 - 4 * (T : ℝ) / ((max p.v 0 + (n : ℝ) + 1 - C_det) / K_T) ^ 2 ≤
          ∫ ω, hBo.stochasticExp Y T ω ∂Q₀ := by
      let Mn : ℝ := max p.v 0 + (n : ℝ) + 1
      let τn : Ω → WithTop ℝ≥0 := hittingAfter V (Ici Mn) 0
      have hτn : IsStoppingTime ℱ τn :=
        Adapted.isStoppingTime_hittingAfter_of_isClosed (fun t ↦ (hV_adap t).measurable)
          hV_cont isClosed_Ici 0
      let σn : Ω → WithTop ℝ≥0 := fun ω ↦ τn ω ⊓ (T : WithTop ℝ≥0)
      have hσn : IsStoppingTime ℱ σn := hτn.min (isStoppingTime_const ℱ T)
      let Yn : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ σn ω then Y s ω else 0
      have hYn_pred : IsStronglyPredictable ℱ Yn := hY_pred.ite_le hσn
      let Kn : ℝ := p.σ * Real.exp Mn
      have hKn_nn : 0 ≤ Kn := (mul_pos p.hσ (Real.exp_pos _)).le
      have hYn_bdd (s : ℝ≥0) (ω : Ω) : |Yn s ω| ≤ Kn := by
        dsimp only [Yn]
        split_ifs with hs
        · have hV_le : V s ω ≤ Mn := by
            by_contra hgt
            push Not at hgt
            have hV0_lt : V 0 ω < Mn := by
              change expOUVolatilityLog p W 0 ω < Mn
              rw [expOUVolatilityLog_zero]; dsimp only [Mn]
              linarith [le_max_left p.v 0, Nat.cast_nonneg (α := ℝ) n]
            have hcont_r : Continuous (fun x : ℝ ↦ V x.toNNReal ω) :=
              (hV_cont ω).comp continuous_real_toNNReal
            have him := intermediate_value_Icc s.coe_nonneg hcont_r.continuousOn
            have hmem : Mn ∈ Icc (V (0 : ℝ).toNNReal ω) (V (s : ℝ).toNNReal ω) := by
              simp only [Real.toNNReal_zero, Real.toNNReal_coe]; exact ⟨hV0_lt.le, hgt.le⟩
            obtain ⟨u, hu, hu_eq⟩ := him hmem
            let u₀ : ℝ≥0 := u.toNNReal
            have hu₀_coe : (u₀ : ℝ) = u := Real.coe_toNNReal u hu.1
            have hu₀_eq : V u₀ ω = Mn := hu_eq
            have hu₀_lt : u₀ < s := by
              refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (hu₀_coe ▸ hu.2)) ?_
              intro heq; rw [heq] at hu₀_eq; linarith
            have hhit : τn ω ≤ (u₀ : WithTop ℝ≥0) :=
              hittingAfter_le_of_mem zero_le (show V u₀ ω ∈ Ici Mn from hu₀_eq.ge)
            exact (hs.trans inf_le_left).not_gt (hhit.trans_lt (WithTop.coe_lt_coe.mpr hu₀_lt))
          rw [abs_of_pos (mul_pos p.hσ (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hV_le) p.hσ.le
        · simpa only [abs_zero] using hKn_nn
      let Zn := hBo.stochasticExp Yn
      let Rn := girsanovMeasure Q₀ Zn T
      obtain ⟨hmart_Zn, hZn_one, _⟩ :=
        hBo.martingale_stochasticExp_of_bdd hcBo hYn_pred hKn_nn hYn_bdd
      let En : Set Ω := {ω | τn ω ≤ (T : WithTop ℝ≥0)}
      let An : Set Ω := Enᶜ
      have hEn_meas : MeasurableSet En := ℱ.le T _ (hτn T)
      have hZn_int : Integrable (Zn T) Q₀ := hmart_Zn.integrable T
      have hZn_nn : 0 ≤ᵐ[Q₀] Zn T := .of_forall fun ω ↦ (hBo.stochasticExp_pos Yn T ω).le
      have hY_int : Integrable (hBo.stochasticExp Y T) Q₀ :=
        (hBo.supermartingale_stochasticExp hcBo hY_loc_Q₀).integrable T
      have hAn_eq : ∫ ω in An, Zn T ω ∂Q₀ = ∫ ω in An, hBo.stochasticExp Y T ω ∂Q₀ := by
        refine setIntegral_congr_ae hEn_meas.compl ?_
        filter_upwards [(hBo.stoppedProcess_stochasticExp_indist hcBo hY_loc_Q₀ hσn).ae_eq_eval T]
          with ω hstop hωA
        have hT_lt : (T : WithTop ℝ≥0) < τn ω := lt_of_not_ge hωA
        have hT_le_σ : (T : WithTop ℝ≥0) ≤ σn ω := le_inf hT_lt.le le_rfl
        rw [stoppedProcess_eq_of_le hT_le_σ] at hstop; exact hstop.symm
      have hEn_eq : ∫ ω in En, Zn T ω ∂Q₀ = Rn.real En := by
        have h1 := setIntegral_girsanovMeasure_eq hZn_int.aestronglyMeasurable.aemeasurable
          hZn_nn hEn_meas (fun _ ↦ (1 : ℝ))
        simpa [Rn, smul_eq_mul, mul_one, setIntegral_const] using h1.symm
      have h_lower : 1 - Rn.real En ≤ ∫ ω, hBo.stochasticExp Y T ω ∂Q₀ := by
        have hsum := integral_add_compl hEn_meas.compl hZn_int
        rw [compl_compl, hAn_eq, hEn_eq, hZn_one T] at hsum
        have hle := setIntegral_le_integral (s := An) hY_int
          (.of_forall fun ω ↦ hBo.stochasticExp_nonneg Y T ω)
        linarith
      let W0n := girsanovDrift W₀ (fun s ω ↦ p.ρ * Yn s ω) T
      have hBW_Rn := isFilteredCorrelatedBrownian_girsanovDrift_of_bdd hBW_Q₀ hB₀_pred hW₀_pred
        hYn_pred T hKn_nn hYn_bdd
      have : IsProbabilityMeasure Rn := hBW_Rn.isProbabilityMeasure
      have hW0n := hBW_Rn.isFilteredPreBrownianReal_snd
      have hcW0n := hBW_Rn.ae_continuous_snd
      have hRnQ₀ : Rn ≪ Q₀ := girsanovMeasure_absolutelyContinuous Q₀ Zn T
      have hW0_Rn : ∀ᵐ ω ∂Rn, W 0 ω = 0 := hRnQ₀ (hQ₀P hW.eval_zero_ae_eq_zero)
      let Ssup (ω : Ω) : ℝ := sSup ((fun s ↦ |W0n s ω|) '' Icc 0 T)
      have hS_memLp : MemLp Ssup 2 Rn :=
        hW0n.martingale.memLp_sSup_abs_Icc hcW0n T (hW0n.memLp_eval (p := 2) T (by simp))
      have hS_sq_le : ∫ ω, Ssup ω ^ 2 ∂Rn ≤ 4 * (T : ℝ) := by
        have hdoob := hW0n.martingale.integral_sq_sSup_abs_Icc_le hcW0n T
          (hW0n.memLp_eval (p := 2) T (by simp))
        have hW0n_var : ∫ ω, W0n T ω ^ 2 ∂Rn = (T : ℝ) := by
          have hv := (hW0n.hasLaw_eval T).variance_eq
          rw [variance_eq_sub (hW0n.memLp_eval (p := 2) T (by simp)), hW0n.integral_eval,
            variance_id_gaussianReal] at hv
          dsimp only [W0n, Rn]
          simpa using hv
        exact hdoob.trans_eq (by dsimp only [W0n, Rn] at hW0n_var; rw [hW0n_var])
      let D : ℝ≥0 → ℝ := fun u ↦
        ∫ r in Ioc 0 (min u T), p.ρ * expOUMarketPriceOfRisk p (r : ℝ) ∂nnvolume
      have hD_bdd (u : ℝ≥0) : |D u| ≤ Lmax * (T : ℝ) := by
        have hint_D : IntegrableOn (fun r : ℝ≥0 ↦ p.ρ * expOUMarketPriceOfRisk p (r : ℝ))
            (Ioc 0 (min u T)) nnvolume :=
          integrableOn_nnvolume_of_continuous
            (continuous_const.mul (hlam_cont.comp NNReal.continuous_coe)) (min u T)
        have hpt (r : ℝ≥0) (hr : r ∈ Ioc 0 (min u T)) :
            |p.ρ * expOUMarketPriceOfRisk p (r : ℝ)| ≤ Lmax := by
          rw [abs_mul]
          have hρ_abs : |p.ρ| ≤ 1 := abs_le.mpr p.hρ
          calc |p.ρ| * |expOUMarketPriceOfRisk p (r : ℝ)|
              ≤ 1 * Lmax :=
                mul_le_mul hρ_abs (hlam_bdd_T r (hr.2.trans (min_le_right u T)))
                  (abs_nonneg _) zero_le_one
            _ = Lmax := one_mul Lmax
        calc |D u| ≤ ∫ r in Ioc 0 (min u T), |p.ρ * expOUMarketPriceOfRisk p (r : ℝ)| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioc 0 (min u T), Lmax ∂nnvolume :=
              setIntegral_mono_on hint_D.abs
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc hpt
          _ = Lmax * ((min u T : ℝ≥0) : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
          _ ≤ Lmax * (T : ℝ) :=
              mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right u T)) hLmax_nn
      have hD_cont : Continuous (fun s : ℝ ↦ D s.toNNReal) := by
        have h1 : Continuous (fun u : ℝ≥0 ↦
            ∫ r in Ioc 0 u, p.ρ * expOUMarketPriceOfRisk p (r : ℝ) ∂nnvolume) :=
          continuous_integral_Ioc_nnvolume
            (continuous_const.mul (hlam_cont.comp NNReal.continuous_coe))
        exact (h1.comp (continuous_id.min continuous_const)).comp continuous_real_toNNReal
      have ha_pos : 0 < Mn - C_det := by
        dsimp only [Mn]; linarith [(Nat.cast_le (α := ℝ)).mpr hn, hN₀]
      have ha_div_pos : 0 < (Mn - C_det) / K_T := div_pos ha_pos hKT_pos
      have h_ae_En : ∀ᵐ ω ∂Rn, ω ∈ En → ((Mn - C_det) / K_T) ^ 2 ≤ Ssup ω ^ 2 := by
        filter_upwards [hW0_Rn, hcW0n] with ω hW0 hcω hEn
        obtain ⟨t, ht, ht_ge⟩ := (isClosed_Ici.hittingAfter_le_iff (hV_cont ω)).mp hEn
        have htT : t ≤ T := ht.2
        let gω : ℝ≥0 → ℝ := fun r ↦ p.ρ * Yn r ω
        have hm_gω : Measurable gω := measurable_const.mul
          ((hYn_pred.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const))
        have hgω_bdd (r : ℝ≥0) : |gω r| ≤ Kn := by
          dsimp only [gω]; rw [abs_mul]
          exact (mul_le_mul (abs_le.mpr p.hρ) (hYn_bdd r ω) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul Kn)
        let Aω : ℝ≥0 → ℝ := fun u ↦ ∫ r in Ioc 0 u, gω r ∂nnvolume
        have hAω_cont : Continuous (fun s : ℝ ↦ Aω s.toNNReal) := by
          let gR : ℝ → ℝ := fun r ↦ gω r.toNNReal
          have hgR_int (a b : ℝ) : IntervalIntegrable gR volume a b :=
            ⟨IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              (hm_gω.comp measurable_real_toNNReal).aestronglyMeasurable Kn
              (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hgω_bdd r.toNNReal),
            IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
              (hm_gω.comp measurable_real_toNNReal).aestronglyMeasurable Kn
              (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hgω_bdd r.toNNReal)⟩
          have hA_eq (s : ℝ) : Aω s.toNNReal = ∫ r in (0 : ℝ)..(s.toNNReal : ℝ), gR r := by
            have h1 : Aω s.toNNReal = ∫ r in Ioc 0 s.toNNReal, gR (r : ℝ) ∂nnvolume :=
              setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
                simp only [gR, Real.toNNReal_coe]
            rw [h1, integral_Ioc_nnvolume_eq_interval gR s.toNNReal]
          simp_rw [hA_eq]
          exact (intervalIntegral.continuous_primitive hgR_int 0).comp
            (NNReal.continuous_coe.comp continuous_real_toNNReal)
        have hW_split (u : ℝ≥0) (huT : u ≤ T) : W u ω = W0n u ω + Aω u - D u := by
          have h1 : W0n u ω = W₀ u ω - Aω u := by
            simp only [W0n, girsanovDrift_apply, Aω, gω, min_eq_left huT]
          have h2 : W₀ u ω = W u ω + D u := by
            simp only [W₀, girsanovDrift_apply, D, min_eq_left huT, sub_eq_add_neg, ← integral_neg]
            congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
          linarith
        have hhbdd_S : BddAbove ((fun s ↦ |W0n s ω|) '' Icc 0 T) :=
          (isCompact_Icc.image hcω.abs).bddAbove
        have hS_nn : 0 ≤ Ssup ω :=
          (abs_nonneg _).trans (le_csSup hhbdd_S ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
        have hW0n_le (s : ℝ≥0) (hs : s ≤ T) : |W0n s ω| ≤ Ssup ω :=
          le_csSup hhbdd_S ⟨s, ⟨zero_le, hs⟩, rfl⟩
        let e : ℝ → ℝ := fun s ↦ Real.exp (-p.α * ((t : ℝ) - s))
        have he_cont : Continuous e := by dsimp only [e]; fun_prop
        have hi_W : IntervalIntegrable (fun s ↦ e s * W0n s.toNNReal ω) volume 0 (t : ℝ) :=
          (he_cont.mul (hcω.comp continuous_real_toNNReal)).intervalIntegrable 0 t
        have hi_A : IntervalIntegrable (fun s ↦ e s * Aω s.toNNReal) volume 0 (t : ℝ) :=
          (he_cont.mul hAω_cont).intervalIntegrable 0 t
        have hi_D : IntervalIntegrable (fun s ↦ e s * D s.toNNReal) volume 0 (t : ℝ) :=
          (he_cont.mul hD_cont).intervalIntegrable 0 t
        have hint_split :
            (∫ s in (0 : ℝ)..(t : ℝ), e s * W s.toNNReal ω) =
            (∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω) +
            (∫ s in (0 : ℝ)..(t : ℝ), e s * Aω s.toNNReal) -
            (∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal) := by
          have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), e s * W s.toNNReal ω) =
              ∫ s in (0 : ℝ)..(t : ℝ),
                ((e s * W0n s.toNNReal ω + e s * Aω s.toNNReal) - e s * D s.toNNReal) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le t.coe_nonneg] at hs
            have hs_nn : s.toNNReal ≤ T :=
              (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal s hs.1]; exact hs.2)).trans htT
            rw [hW_split s.toNNReal hs_nn]; ring
          rw [hcongr, intervalIntegral.integral_sub (hi_W.add hi_A) hi_D,
            intervalIntegral.integral_add hi_W hi_A]
        have hV_repr :
            V t ω = ornsteinUhlenbeckMean p.α (p.θ / p.α) (t : ℝ) p.v +
              p.β * (W0n t ω - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω) +
              p.β * (Aω t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * Aω s.toNNReal) -
              p.β * (D t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal) := by
          dsimp only [V]; rw [expOUVolatilityLog_eq_wiener_repr p hW0 t]
          rw [hW_split t htT, hint_split]; ring
        have hm_le : ornsteinUhlenbeckMean p.α (p.θ / p.α) (t : ℝ) p.v ≤
            |p.θ / p.α| + |p.v - p.θ / p.α| := by
          rw [ornsteinUhlenbeckMean_apply]
          have hexp1 : Real.exp (-p.α * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hα.le)
              t.coe_nonneg)
          calc p.θ / p.α + Real.exp (-p.α * (t : ℝ)) * (p.v - p.θ / p.α)
              ≤ |p.θ / p.α| + |Real.exp (-p.α * (t : ℝ)) * (p.v - p.θ / p.α)| :=
                add_le_add (le_abs_self _) (le_abs_self _)
            _ = |p.θ / p.α| + Real.exp (-p.α * (t : ℝ)) * |p.v - p.θ / p.α| := by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            _ ≤ |p.θ / p.α| + 1 * |p.v - p.θ / p.α| := by
                gcongr
            _ = |p.θ / p.α| + |p.v - p.θ / p.α| := by rw [one_mul]
        have hW0n_term :
            W0n t ω - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω ≤
              (1 + p.α * (T : ℝ)) * Ssup ω := by
          have hint_abs : |∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω| ≤
              Ssup ω * (T : ℝ) := by
            have h2 : (∫ s in (0 : ℝ)..(t : ℝ), |e s * W0n s.toNNReal ω|) ≤
                ∫ _ in (0 : ℝ)..(t : ℝ), Ssup ω := by
              refine intervalIntegral.integral_mono_on t.coe_nonneg hi_W.abs
                intervalIntegrable_const fun s hs ↦ ?_
              have he_le : e s ≤ 1 := Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hα.le) (sub_nonneg.mpr hs.2))
              have hs_nn : s.toNNReal ≤ T :=
                (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal s hs.1]; exact hs.2)).trans htT
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul he_le (hW0n_le s.toNNReal hs_nn) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul _)
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h2
            calc |∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω|
                ≤ ∫ s in (0 : ℝ)..(t : ℝ), |e s * W0n s.toNNReal ω| :=
                  intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
              _ ≤ Ssup ω * (t : ℝ) := h2
              _ ≤ Ssup ω * (T : ℝ) :=
                mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) hS_nn
          have hmul_le : -p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω ≤
              p.α * (Ssup ω * (T : ℝ)) := by
            rw [neg_mul, ← mul_neg]
            exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hint_abs) p.hα.le
          calc W0n t ω - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω
              ≤ |W0n t ω| + (-p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * W0n s.toNNReal ω) := by
                linarith [le_abs_self (W0n t ω)]
            _ ≤ Ssup ω + p.α * (Ssup ω * (T : ℝ)) :=
                add_le_add (hW0n_le t htT) hmul_le
            _ = (1 + p.α * (T : ℝ)) * Ssup ω := by ring
        have hAω_term : Aω t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * Aω s.toNNReal ≤ 0 := by
          rw [volterra_integral_Ioc_nnvolume hm_gω hgω_bdd p.hα t]
          refine integral_nonpos fun r ↦ ?_
          have hYn_nn : 0 ≤ Yn r ω := by
            dsimp only [Yn]; split_ifs
            · exact (mul_pos p.hσ (Real.exp_pos _)).le
            · exact le_rfl
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (mul_nonpos_of_nonpos_of_nonneg hρ hYn_nn)
        have hD_term : -(D t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal) ≤
            (1 + p.α * (T : ℝ)) * (Lmax * (T : ℝ)) := by
          have hint_abs : |∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal| ≤
              (Lmax * (T : ℝ)) * (T : ℝ) := by
            have h2 : (∫ s in (0 : ℝ)..(t : ℝ), |e s * D s.toNNReal|) ≤
                ∫ _ in (0 : ℝ)..(t : ℝ), (Lmax * (T : ℝ)) := by
              refine intervalIntegral.integral_mono_on t.coe_nonneg hi_D.abs
                intervalIntegrable_const fun s hs ↦ ?_
              have he_le : e s ≤ 1 := Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hα.le) (sub_nonneg.mpr hs.2))
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul he_le (hD_bdd s.toNNReal) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul _)
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h2
            calc |∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal|
                ≤ ∫ s in (0 : ℝ)..(t : ℝ), |e s * D s.toNNReal| :=
                  intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
              _ ≤ (Lmax * (T : ℝ)) * (t : ℝ) := h2
              _ ≤ (Lmax * (T : ℝ)) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT)
                  (mul_nonneg hLmax_nn T.coe_nonneg)
          have hmul_le : p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal ≤
              p.α * ((Lmax * (T : ℝ)) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hint_abs) p.hα.le
          calc -(D t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal)
              = -D t + p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal := by ring
            _ ≤ |D t| + p.α * ((Lmax * (T : ℝ)) * (T : ℝ)) :=
                add_le_add (neg_le_abs (D t)) hmul_le
            _ ≤ Lmax * (T : ℝ) + p.α * ((Lmax * (T : ℝ)) * (T : ℝ)) :=
                add_le_add (hD_bdd t) le_rfl
            _ = (1 + p.α * (T : ℝ)) * (Lmax * (T : ℝ)) := by ring
        have hV_le : V t ω ≤ C_det + K_T * Ssup ω := by
          rw [hV_repr]
          have h1 := mul_le_mul_of_nonneg_left hW0n_term p.hβ.le
          have h2 := mul_nonpos_of_nonneg_of_nonpos p.hβ.le hAω_term
          have h3 : -(p.β * (D t - p.α * ∫ s in (0 : ℝ)..(t : ℝ), e s * D s.toNNReal)) ≤
              p.β * ((1 + p.α * (T : ℝ)) * (Lmax * (T : ℝ))) := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hD_term p.hβ.le
          dsimp only [C_det, K_T]; linarith
        have hlin : (Mn - C_det) / K_T ≤ Ssup ω :=
          (div_le_iff₀ hKT_pos).mpr (by linarith [mem_Ici.mp ht_ge])
        exact pow_le_pow_left₀ ha_div_pos.le hlin 2
      have hEn_prob : ((Mn - C_det) / K_T) ^ 2 * Rn.real En ≤ 4 * (T : ℝ) := by
        have hconst : ((Mn - C_det) / K_T) ^ 2 * Rn.real En =
            ∫ _ in En, ((Mn - C_det) / K_T) ^ 2 ∂Rn := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hmono : ∫ _ in En, ((Mn - C_det) / K_T) ^ 2 ∂Rn ≤ ∫ ω in En, Ssup ω ^ 2 ∂Rn :=
          integral_mono_ae (integrableOn_const (measure_ne_top Rn En))
            hS_memLp.integrable_sq.integrableOn
            ((ae_restrict_mem hEn_meas).mp (ae_restrict_of_ae h_ae_En))
        have hle_tot : ∫ ω in En, Ssup ω ^ 2 ∂Rn ≤ ∫ ω, Ssup ω ^ 2 ∂Rn :=
          setIntegral_le_integral hS_memLp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        linarith [hconst, hmono, hle_tot, hS_sq_le]
      have hRn_le : Rn.real En ≤ 4 * (T : ℝ) / ((Mn - C_det) / K_T) ^ 2 :=
        (le_div_iff₀' (pow_pos ha_div_pos 2)).mpr hEn_prob
      linarith [h_lower, hRn_le]
    have htend : Tendsto (fun n : ℕ ↦
        1 - 4 * (T : ℝ) / ((max p.v 0 + (n : ℝ) + 1 - C_det) / K_T) ^ 2) atTop (𝓝 1) := by
      have ha_top : Tendsto (fun n : ℕ ↦ max p.v 0 + (n : ℝ) + 1 - C_det) atTop atTop :=
        (tendsto_atTop_add_const_left _ (max p.v 0)
          tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds |>.atTop_add
          tendsto_const_nhds
      have hdiv_top : Tendsto (fun n : ℕ ↦ (max p.v 0 + (n : ℝ) + 1 - C_det) / K_T)
          atTop atTop :=
        ha_top.atTop_div_const hKT_pos
      have hsq_top : Tendsto (fun n : ℕ ↦ ((max p.v 0 + (n : ℝ) + 1 - C_det) / K_T) ^ 2)
          atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv_top
      have hq_zero : Tendsto (fun n : ℕ ↦
          4 * (T : ℝ) / ((max p.v 0 + (n : ℝ) + 1 - C_det) / K_T) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq_top
      simpa only [sub_zero] using tendsto_const_nhds.sub hq_zero
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨N₀, hbound_n⟩)
  have hZ_mart : Martingale (fun t ↦ hBo.stochasticExp Y (min t T)) ℱ Q₀ :=
    (hBo.martingale_stochasticExp_min_iff_integral_eq_one hcBo hY_loc_Q₀ T).mpr hY_int_one
  exact (hZ_mart.smul s₀).congr hS_min_adp fun t ↦
    (hS_ae_Q₀ t).mono fun ω hω ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hω

end Papers.arxiv_2501_02396

end
