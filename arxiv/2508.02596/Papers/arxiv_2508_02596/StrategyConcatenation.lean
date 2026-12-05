module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.CoxHuang
public import Papers.arxiv_2508_02596.StoppedIntegralExtension

import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Process.StochasticInterval

/-!
# Admissible Strategy Concatenation at a Bounded Stopping Time (`arXiv:2508.02596`, §3)

Formalizes the stopping-time wealth $L^2$-integrability estimate and admissible strategy splicing
required to prove the Dynamic Programming Principle `\eqref{DPP}` unconditionally:
1. `measurable_untopA_stopped`: `hσ.measurableSpace`-measurability of `(σ ω).untopA`.
2. `stoppedValue_wealth_memLp_two`: for any `(c, π) ∈ 𝒜(x)` and bounded stopping time `σ ≤ h`,
   the stopped wealth `stoppedValue X σ` lies in `L^2(P)`.
3. `concatScale`, `concatWealth`, `concatConsumption`, `concatPortfolio`: splicing `(c, π)` on
   `⟦0, σ⟧` with the optimal proportional feedback strategy started from `max (X_σ) 0` on
   `((σ, ∞))`.
4. `concatScale_mul_gbm_after` and `concatStrategy_isAdmissible`: Strong Markov factorization shows
   the spliced strategy belongs to `𝒜(x)`.

## Main declarations

* `Papers.«arxiv-2508.02596».measurable_untopA_stopped`
* `Papers.«arxiv-2508.02596».stoppedValue_wealth_memLp_two`
* `Papers.«arxiv-2508.02596».concatScale`
* `Papers.«arxiv-2508.02596».concatWealth`
* `Papers.«arxiv-2508.02596».concatConsumption`
* `Papers.«arxiv-2508.02596».concatPortfolio`
* `Papers.«arxiv-2508.02596».concatConsumption_eq_before`
* `Papers.«arxiv-2508.02596».concatConsumption_eq_after`
* `Papers.«arxiv-2508.02596».concatScale_mul_gbm_after`
* `Papers.«arxiv-2508.02596».concatStrategy_isAdmissible`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Section 3):
  stopping-time $L^2$ estimate and measurable concatenation argument supporting `\eqref{DPP}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isStronglyPredictable_ite_le {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
  have hlt : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0)} :=
    hσ.measurableSet_predictable_lt
  have hle : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ σ p.2} := by
    have heq : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ σ p.2} =
        {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ := by
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    rw [heq]
    exact hlt.compl
  have hmeas : Measurable[ℱ.predictable]
      (Function.uncurry fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
    change Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ if (p.1 : WithTop ℝ≥0) ≤ σ p.2 then H p.1 p.2 else 0)
    exact Measurable.ite hle hH.measurable measurable_const
  exact hmeas.stronglyMeasurable

private lemma lintegral_Ioc_exp_lt_top (R : ℝ≥0) (a : ℝ) :
    (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) < ⊤ := by
  let M : ℝ := Real.exp (|a| * (R : ℝ))
  have hle : (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (a * (t : ℝ))) ∂nnvolume) ≤
      ∫⁻ _ in Ioc 0 R, ENNReal.ofReal M ∂nnvolume := by
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    refine Real.exp_le_exp.mpr ?_
    calc a * (t : ℝ) ≤ |a| * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self a) t.coe_nonneg
      _ ≤ |a| * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (abs_nonneg a)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, nnvolume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

end PrivateHelpers

section StoppingAndConcat

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `ω ↦ (σ ω).untopA` is `hσ.measurableSpace`-measurable for any `ℱ`-stopping time `σ`. -/
theorem measurable_untopA_stopped {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) :
    Measurable[hσ.measurableSpace] (fun ω ↦ (σ ω).untopA) := by
  let g : WithTop ℝ≥0 → ℝ≥0 := WithTop.untopA
  have hg : Measurable g := by
    refine measurable_of_Iic fun r ↦ ?_
    change MeasurableSet {y : WithTop ℝ≥0 | y.untopA ≤ r}
    by_cases htop : (⊤ : WithTop ℝ≥0).untopA ≤ r
    · have hset : {y : WithTop ℝ≥0 | y.untopA ≤ r} = Set.Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
        ext y
        cases y with
        | top =>
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_singleton_iff]
          exact ⟨fun _ ↦ Or.inr trivial, fun _ ↦ htop⟩
        | coe y =>
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, WithTop.coe_le_coe,
            Set.mem_singleton_iff, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
          exact ⟨fun h ↦ Or.inl h,
            fun hor ↦ hor.elim id fun ht ↦ False.elim (WithTop.coe_ne_top ht)⟩
      rw [hset]
      exact measurableSet_Iic.union (measurableSet_singleton ⊤)
    · have hset : {y : WithTop ℝ≥0 | y.untopA ≤ r} = Set.Iic (r : WithTop ℝ≥0) := by
        ext y
        cases y with
        | top =>
          simp only [Set.mem_ofPred_eq, Set.mem_Iic, top_le_iff, WithTop.coe_ne_top]
          exact ⟨fun h ↦ absurd h htop, False.elim⟩
        | coe y =>
          simp only [Set.mem_ofPred_eq, Set.mem_Iic, WithTop.coe_le_coe,
            WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      rw [hset]
      exact measurableSet_Iic
  exact hg.comp hσ.measurable

/-- **Stopped wealth $L^2$-integrability**: for any admissible strategy `(c, π)` with nonnegative
wealth `X` and any bounded stopping time `σ ≤ h`, `stoppedValue X σ` belongs to `L^2(P)`. -/
theorem stoppedValue_wealth_memLp_two {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (p : MertonParams) {x : ℝ} {c π X : ℝ≥0 → Ω → ℝ}
    (hc : IsLocL1Control ℱ P c) (hπ : IsLocL2Control ℱ P π)
    (hX : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X) (hX_nn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0)) :
    MemLp (stoppedValue X σ) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (-p.r * (s : ℝ)) * (p.σ * π s ω)
  have hH_pred : IsStronglyPredictable ℱ H := by
    let d : ℝ≥0 × Ω → ℝ := fun q ↦ Real.exp (-p.r * (q.1 : ℝ)) * p.σ
    have hd_meas : Measurable[ℱ.predictable] d :=
      (((Real.continuous_exp.comp
        (continuous_const.mul NNReal.continuous_coe)).mul continuous_const).measurable).comp
          ℱ.measurable_fst_predictable
    have heq : H = fun s ω ↦ d (s, ω) * π s ω := by
      ext s ω
      dsimp only [H, d]
      ring
    rw [heq]
    exact hd_meas.stronglyMeasurable.mul hπ.1
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine ⟨hH_pred, fun R ↦ ?_⟩
    let M : ℝ := Real.exp (|p.r| * (R : ℝ)) * |p.σ|
    refine ((hπ.2 R).const_mul M).mono
      (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    have hset : MeasurableSet
        {q : ℝ≥0 × Ω | ‖Function.uncurry H q‖ ≤ ‖(M • Function.uncurry π) q‖} :=
      measurableSet_le (hH_pred.mono ℱ.predictable_le_prod).measurable.norm
        ((hπ.1.mono ℱ.predictable_le_prod).measurable.const_smul M).norm
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ .of_forall fun ω ↦ ?_
    simp only [Function.uncurry_def, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, H, M,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (abs_nonneg p.σ)]
    have hsr : (s : ℝ) ≤ (R : ℝ) := NNReal.coe_le_coe.mpr hs.2
    have hexp : Real.exp (-p.r * (s : ℝ)) ≤ Real.exp (|p.r| * (R : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -p.r * (s : ℝ) ≤ |-p.r| * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
        _ = |p.r| * (s : ℝ) := by rw [abs_neg]
        _ ≤ |p.r| * (R : ℝ) := mul_le_mul_of_nonneg_left hsr (abs_nonneg _)
    calc Real.exp (-p.r * (s : ℝ)) * (|p.σ| * |π s ω|)
        ≤ Real.exp (|p.r| * (R : ℝ)) * (|p.σ| * |π s ω|) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = Real.exp (|p.r| * (R : ℝ)) * |p.σ| * |π s ω| := by ring
  let g : Ω → ℝ := fun ω ↦ ∫ s in Ioc 0 h, |π s ω| ∂nnvolume
  have hπ_meas : Measurable (Function.uncurry π) :=
    (hπ.1.mono ℱ.predictable_le_prod).measurable
  have hg_meas : StronglyMeasurable g :=
    (continuous_abs.measurable.comp hπ_meas).stronglyMeasurable.integral_prod_left'
  have hg_memLp : MemLp g 2 P := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    have hπ_prod : MemLp (Function.uncurry π) 2 ((nnvolume.restrict (Ioc 0 h)).prod P) := by
      simpa only [timeMeasure_def, ← nnvolume_def] using hπ.memLp_timeMeasure h
    have hsq_prod : Integrable (fun q : ℝ≥0 × Ω ↦ (Function.uncurry π q) ^ 2)
        ((nnvolume.restrict (Ioc 0 h)).prod P) :=
      (memLp_two_iff_integrable_sq hπ_prod.aestronglyMeasurable).mp hπ_prod
    have hsq_int : Integrable (fun ω ↦ ∫ s in Ioc 0 h, π s ω ^ 2 ∂nnvolume) P := by
      simpa only [Function.uncurry_def] using hsq_prod.integral_prod_right
    have hfin_h : IsFiniteMeasure (nnvolume.restrict (Ioc 0 h)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    refine (hsq_int.const_mul (h : ℝ)).mono' (hg_meas.pow 2).aestronglyMeasurable ?_
    filter_upwards [hπ.locallyBrownianIntegrable.ae_memLp] with ω hm
    have hm' : MemLp (fun s ↦ π s ω) 2 (nnvolume.restrict (Ioc 0 h)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm h
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq
      (μ := nnvolume.restrict (Ioc 0 h)) (memLp_const (1 : ℝ)) hm'.abs
    simp only [Pi.abs_apply, one_mul] at hcs
    have h_one : (∫ _ in Ioc 0 h, (1 : ℝ) ^ 2 ∂nnvolume) = (h : ℝ) := by
      simp [Measure.real, nnvolume_Ioc]
    have h_abs : (∫ s in Ioc 0 h, |π s ω| ^ 2 ∂nnvolume) =
        ∫ s in Ioc 0 h, π s ω ^ 2 ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ sq_abs _
    rw [h_one, h_abs] at hcs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g ω))]
    exact hcs
  let S_ito : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 h)
  have hS_memLp : MemLp S_ito 2 P :=
    hW.memLp_sSup_abs_itoIntegral hcW hH_bi h
  let C_drift : ℝ := Real.exp (|p.r| * (h : ℝ)) * |p.σ * p.lam|
  let B : Ω → ℝ := fun ω ↦
    Real.exp (|p.r| * (h : ℝ)) * (max x 0 + C_drift * g ω + S_ito ω)
  have hB_memLp : MemLp B 2 P :=
    (((memLp_const (max x 0)).add (hg_memLp.const_mul C_drift)).add hS_memLp).const_mul _
  have hc_int_h : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ c s ω) (Ioc 0 h) nnvolume := by
    have hprod : Integrable (Function.uncurry c) ((nnvolume.restrict (Ioc 0 h)).prod P) := by
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_def] using hc.2.2 h
    exact hprod.prod_left_ae
  have hsv_meas : Measurable (stoppedValue X σ) :=
    (measurable_stoppedValue hX.2.isStronglyPredictable_X.isStronglyProgressive hσ).mono
      hσ.measurableSpace_le le_rfl
  refine hB_memLp.mono' hsv_meas.aestronglyMeasurable ?_
  filter_upwards [hX_nn, isWealthProcess_discounted_eq_indist hX,
    hW.localItoIntegral_eq_itoIntegral_indist hcW hH_bi,
    hW.ae_continuous_itoIntegral hcW hH_bi, hc_int_h,
    hπ.locallyBrownianIntegrable.ae_memLp]
    with ω hnn hdisc hito hcont_ito hc_int hm_π
  have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
  let u : ℝ≥0 := (σ ω).untopA
  have hu_le : u ≤ h := by
    rw [← WithTop.coe_le_coe]
    have hu_eq : (u : WithTop ℝ≥0) = σ ω := by
      dsimp only [u]; rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
    rw [hu_eq]
    exact hσ_le ω
  have hXu_nn : 0 ≤ X u ω := hnn u
  have hdisc_u := hdisc u
  have hito_u : hW.localItoIntegral H u ω = hW.itoIntegral H u ω := hito u
  change Real.exp (-p.r * (u : ℝ)) * X u ω =
      x + (∫ s in Ioc 0 u, Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω - c s ω) ∂nnvolume) +
        hW.localItoIntegral H u ω at hdisc_u
  have h_fin_h : IsFiniteMeasure (nnvolume.restrict (Ioc 0 h)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hπ_int_h : IntegrableOn (fun s ↦ π s ω) (Ioc 0 h) nnvolume := by
    have hm' : MemLp (fun s ↦ π s ω) 2 (nnvolume.restrict (Ioc 0 h)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm_π h
    exact hm'.integrable one_le_two
  have hc_int_u : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-p.r * (s : ℝ)) * c s ω)
      (Ioc 0 u) nnvolume := by
    refine ((hc_int.mono_set (Ioc_subset_Ioc_right hu_le)).const_mul
      (Real.exp (|p.r| * (h : ℝ)))).mono'
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.mul
        ((hc.1.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hsh : (s : ℝ) ≤ (h : ℝ) := NNReal.coe_le_coe.mpr (hs.2.trans hu_le)
    have hexp : Real.exp (-p.r * (s : ℝ)) ≤ Real.exp (|p.r| * (h : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -p.r * (s : ℝ) ≤ |-p.r| * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
        _ = |p.r| * (s : ℝ) := by rw [abs_neg]
        _ ≤ |p.r| * (h : ℝ) := mul_le_mul_of_nonneg_left hsh (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hc.2.1 s ω)]
    exact mul_le_mul_of_nonneg_right hexp (hc.2.1 s ω)
  have hπ_int_u : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω))
      (Ioc 0 u) nnvolume := by
    refine ((hπ_int_h.mono_set (Ioc_subset_Ioc_right hu_le)).norm.const_mul
      (Real.exp (|p.r| * (h : ℝ)) * |p.σ * p.lam|)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.mul
        (measurable_const.mul (hπ_meas.comp
          (measurable_id.prodMk measurable_const)))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hsh : (s : ℝ) ≤ (h : ℝ) := NNReal.coe_le_coe.mpr (hs.2.trans hu_le)
    have hexp : Real.exp (-p.r * (s : ℝ)) ≤ Real.exp (|p.r| * (h : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -p.r * (s : ℝ) ≤ |-p.r| * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
        _ = |p.r| * (s : ℝ) := by rw [abs_neg]
        _ ≤ |p.r| * (h : ℝ) := mul_le_mul_of_nonneg_left hsh (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-p.r * (s : ℝ)) * (|p.σ * p.lam| * |π s ω|)
        ≤ Real.exp (|p.r| * (h : ℝ)) * (|p.σ * p.lam| * |π s ω|) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = Real.exp (|p.r| * (h : ℝ)) * |p.σ * p.lam| * ‖π s ω‖ := by rw [Real.norm_eq_abs]; ring
  have h_diff_int_u : IntegrableOn
      (fun s : ℝ≥0 ↦ Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω - c s ω))
      (Ioc 0 u) nnvolume :=
    (hπ_int_u.sub hc_int_u).congr_fun (fun s _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioc
  have h_abs_int_h : IntegrableOn (fun s ↦ C_drift * |π s ω|) (Ioc 0 h) nnvolume :=
    hπ_int_h.abs.const_mul C_drift
  have h_drift_le :
      (∫ s in Ioc 0 u, Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω - c s ω) ∂nnvolume) ≤
        C_drift * g ω := by
    calc (∫ s in Ioc 0 u, Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω - c s ω) ∂nnvolume)
        ≤ ∫ s in Ioc 0 u, C_drift * |π s ω| ∂nnvolume := by
          refine setIntegral_mono_on h_diff_int_u
            (h_abs_int_h.mono_set (Ioc_subset_Ioc_right hu_le))
            measurableSet_Ioc fun s hs ↦ ?_
          have hsh : (s : ℝ) ≤ (h : ℝ) := NNReal.coe_le_coe.mpr (hs.2.trans hu_le)
          have hexp : Real.exp (-p.r * (s : ℝ)) ≤ Real.exp (|p.r| * (h : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            calc -p.r * (s : ℝ) ≤ |-p.r| * (s : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
              _ = |p.r| * (s : ℝ) := by rw [abs_neg]
              _ ≤ |p.r| * (h : ℝ) := mul_le_mul_of_nonneg_left hsh (abs_nonneg _)
          have hc_nn : 0 ≤ Real.exp (-p.r * (s : ℝ)) * c s ω :=
            mul_nonneg (Real.exp_pos _).le (hc.2.1 s ω)
          calc Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω - c s ω)
              = Real.exp (-p.r * (s : ℝ)) * (p.σ * p.lam * π s ω) -
                  Real.exp (-p.r * (s : ℝ)) * c s ω := by ring
            _ ≤ Real.exp (-p.r * (s : ℝ)) * (|p.σ * p.lam| * |π s ω|) := by
                have h1 : p.σ * p.lam * π s ω ≤ |p.σ * p.lam| * |π s ω| := by
                  rw [← abs_mul]; exact le_abs_self _
                have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-p.r * (s : ℝ))).le
                linarith
            _ ≤ C_drift * |π s ω| := by
                dsimp only [C_drift]
                calc Real.exp (-p.r * (s : ℝ)) * (|p.σ * p.lam| * |π s ω|)
                    ≤ Real.exp (|p.r| * (h : ℝ)) * (|p.σ * p.lam| * |π s ω|) :=
                      mul_le_mul_of_nonneg_right hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  _ = Real.exp (|p.r| * (h : ℝ)) * |p.σ * p.lam| * |π s ω| := by ring
      _ ≤ ∫ s in Ioc 0 h, C_drift * |π s ω| ∂nnvolume :=
          setIntegral_mono_set h_abs_int_h
            (.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
            (.of_forall (Ioc_subset_Ioc_right hu_le))
      _ = C_drift * g ω := by rw [integral_const_mul]
  have h_ito_le : hW.itoIntegral H u ω ≤ S_ito ω := by
    have hbdd : BddAbove ((fun t ↦ |hW.itoIntegral H t ω|) '' Icc 0 h) :=
      (isCompact_Icc.image (continuous_abs.comp hcont_ito)).bddAbove
    exact (le_abs_self _).trans (le_csSup hbdd ⟨u, ⟨zero_le, hu_le⟩, rfl⟩)
  have hdisc_le : Real.exp (-p.r * (u : ℝ)) * X u ω ≤ max x 0 + C_drift * g ω + S_ito ω := by
    rw [hdisc_u, hito_u]
    linarith [le_max_left x 0]
  have hexp_pos : Real.exp (p.r * (u : ℝ)) ≤ Real.exp (|p.r| * (h : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    calc p.r * (u : ℝ) ≤ |p.r| * (u : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) u.coe_nonneg
      _ ≤ |p.r| * (h : ℝ) := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu_le) (abs_nonneg _)
  have hXu_le : X u ω ≤ B ω := by
    have hmul := mul_le_mul_of_nonneg_left hdisc_le (Real.exp_pos (p.r * (u : ℝ))).le
    have hcancel : Real.exp (p.r * (u : ℝ)) * (Real.exp (-p.r * (u : ℝ)) * X u ω) = X u ω := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [hcancel] at hmul
    have hnn_rhs : 0 ≤ max x 0 + C_drift * g ω + S_ito ω := by
      have h1 : 0 ≤ Real.exp (-p.r * (u : ℝ)) * X u ω :=
        mul_nonneg (Real.exp_pos _).le hXu_nn
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_pos hnn_rhs)
  dsimp only [stoppedValue]
  change ‖X u ω‖ ≤ B ω
  rw [Real.norm_eq_abs, abs_of_nonneg hXu_nn]
  exact hXu_le

/-! ### Concatenation of an admissible strategy with the optimal feedback strategy -/

/-- Nonnegative post-stopping scaling factor `K(ω) = max(X_σ(ω), 0) / Z_σ(ω)` splicing the
stopped wealth `X_σ` into the normalized optimal wealth trajectory `Z`. -/
def concatScale (X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  max (stoppedValue X σ ω) 0 * (stoppedValue Z σ ω)⁻¹

/-- Definitional unfolding of `concatScale`. -/
theorem concatScale_def (X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    concatScale X Z σ ω = max (stoppedValue X σ ω) 0 * (stoppedValue Z σ ω)⁻¹ := by
  dsimp only [concatScale]

/-- Spliced wealth trajectory equal to `X` on `⟦0, σ⟧` and `K(ω) Z_t(ω)` (when `X_σ ≥ 0`) on
`((σ, ∞))`. -/
def concatWealth (X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess X σ t ω + concatScale X Z σ ω * (Z t ω - stoppedProcess Z σ t ω)

/-- Definitional unfolding of `concatWealth`. -/
theorem concatWealth_def (X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    concatWealth X Z σ t ω =
      stoppedProcess X σ t ω + concatScale X Z σ ω * (Z t ω - stoppedProcess Z σ t ω) := by
  dsimp only [concatWealth]

/-- Concatenated consumption rate coinciding with `c` on `⟦0, σ⟧` and `c₀ K Z` on `((σ, ∞))`. -/
def concatConsumption (p : MertonParams) (c X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) ≤ σ ω then c t ω else optimalConsumptionProp p * concatScale X Z σ ω * Z t ω

/-- Concatenated portfolio allocation coinciding with `π` on `⟦0, σ⟧` and `π₀ K Z` on
`((σ, ∞))`. -/
def concatPortfolio (p : MertonParams) (π X Z : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) ≤ σ ω then π t ω else optimalPortfolioProp p * concatScale X Z σ ω * Z t ω

/-- Before and at `σ ω`, `concatConsumption` coincides with `c`. -/
theorem concatConsumption_eq_before (p : MertonParams) (c X Z : ℝ≥0 → Ω → ℝ)
    (σ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ σ ω) :
    concatConsumption p c X Z σ t ω = c t ω :=
  ite_eq_left ht

/-- After `σ ω`, `concatConsumption` coincides with `c₀ * concatScale X Z σ ω * Z t ω`. -/
theorem concatConsumption_eq_after (p : MertonParams) (c X Z : ℝ≥0 → Ω → ℝ)
    (σ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω} (ht : σ ω < (t : WithTop ℝ≥0)) :
    concatConsumption p c X Z σ t ω =
      optimalConsumptionProp p * concatScale X Z σ ω * Z t ω :=
  ite_eq_right (not_le.mpr ht)

/-- After a finite stopping time `σ ω ≤ h`, `concatScale X Z σ ω * Z t ω` factors cleanly
through the shifted Brownian motion `shiftedBrownian W' σ (t - u)`. -/
theorem concatScale_mul_gbm_after (p : MertonParams) (W' : ℝ≥0 → Ω → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) {h : ℝ≥0} (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0))
    {t : ℝ≥0} {ω : Ω} (ht : σ ω < (t : WithTop ℝ≥0)) :
    let c₀ : ℝ := optimalConsumptionProp p
    let π₀ : ℝ := optimalPortfolioProp p
    let μhat : ℝ := p.r + p.σ * p.lam * π₀ - c₀
    let σhat : ℝ := p.σ * π₀
    let Z := proportionalWealth p.r p.σ p.lam 1 c₀ π₀ W'
    concatScale X Z σ ω * Z t ω =
      max (stoppedValue X σ ω) 0 *
        geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) (t - (σ ω).untopA) ω := by
  intro c₀ π₀ μhat σhat Z
  have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
  let u : ℝ≥0 := (σ ω).untopA
  have hu_coe : (u : WithTop ℝ≥0) = σ ω := by
    dsimp only [u]; rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
  have hu_untopD : (σ ω).untopD 0 = u := by
    dsimp only [u]
    cases hσ_eq : σ ω with
    | top => exact absurd hσ_eq hfin
    | coe r =>
      rw [WithTop.untopD_coe, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hut : u ≤ t := by
    rw [← WithTop.coe_le_coe, hu_coe]
    exact ht.le
  have hZ_eq : Z t ω = Z u ω *
      geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) (t - u) ω := by
    dsimp only [Z]
    rw [proportionalWealth_def, proportionalWealth_def,
      geometricBrownianMotion_eq_mul 1 μhat σhat W' u t ω,
      geometricBrownianMotion_def 1 μhat σhat (shiftedBrownian W' σ) (t - u) ω,
      one_mul, ← NNReal.coe_sub hut, shiftedBrownian_apply, hu_untopD,
      tsub_add_cancel_of_le hut]
  have hZpos : 0 < Z u ω := geometricBrownianMotion_pos zero_lt_one μhat σhat W' u ω
  dsimp only [concatScale]
  change max (stoppedValue X σ ω) 0 * (Z u ω)⁻¹ * Z t ω = _
  rw [hZ_eq, mul_assoc, ← mul_assoc (Z u ω)⁻¹ (Z u ω), inv_mul_cancel₀ hZpos.ne', one_mul]

private lemma integrable_pow_ite_lt_concatScale_gbm {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [ℱ.IsComplete P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (p : MertonParams) {X : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0} (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0))
    (hK₀_meas : Measurable[hσ.measurableSpace] (fun ω ↦ max (stoppedValue X σ ω) 0))
    (hK₀_memLp : MemLp (fun ω ↦ max (stoppedValue X σ ω) 0) 2 P)
    (a : ℝ) (q : ℕ) (hq : q = 1 ∨ q = 2) (R : ℝ≥0) :
    let W' := contMod W 0
    let Z := proportionalWealth p.r p.σ p.lam 1 (optimalConsumptionProp p)
      (optimalPortfolioProp p) W'
    let g : ℝ≥0 → Ω → ℝ := fun t ω ↦
      if σ ω < (t : WithTop ℝ≥0) then a * concatScale X Z σ ω * Z t ω else 0
    Measurable (Function.uncurry g) →
    Integrable (fun pair : ℝ≥0 × Ω ↦ (Function.uncurry g pair) ^ q)
      ((nnvolume.restrict (Ioc 0 R)).prod P) := by
  intro W' Z g hg_meas
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c₀ : ℝ := optimalConsumptionProp p
  let π₀ : ℝ := optimalPortfolioProp p
  let μhat : ℝ := p.r + p.σ * p.lam * π₀ - c₀
  let σhat : ℝ := p.σ * π₀
  have hsh_pre : IsPreBrownianReal (shiftedBrownian W' σ) P :=
    (isFilteredPreBrownianReal_contMod hW hcW).isPreBrownianReal_shiftedBrownian
      (.of_forall (contMod_continuous W 0)) hσ
      (.of_forall fun ω ↦ ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h)))
  refine ⟨(hg_meas.pow_const q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm,
    lintegral_prod_symm _ (hg_meas.pow_const q).eNorm.aemeasurable]
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((|a| * max (stoppedValue X σ ω) 0) ^ q)
  let φ : ℝ≥0 → ℝ → ℝ≥0∞ := fun r w ↦
    ENNReal.ofReal ((Real.exp ((μhat - σhat ^ 2 / 2) * (r : ℝ) + σhat * w)) ^ q)
  have hf_meas : Measurable[hσ.measurableSpace] f :=
    ((measurable_const.mul hK₀_meas).pow_const q).ennreal_ofReal
  have hφ_meas : Measurable (Function.uncurry φ) :=
    (((Real.measurable_exp.comp
      ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).add
        (measurable_const.mul measurable_snd))).pow_const q)).ennreal_ofReal
  have hpt (ω : Ω) : (∫⁻ t in Ioc 0 R, ‖g t ω ^ q‖ₑ ∂nnvolume) ≤
      f ω * ∫⁻ r in Ioc 0 R, φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
    let u : ℝ≥0 := (σ ω).untopA
    have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
    have hu_coe : (u : WithTop ℝ≥0) = σ ω := by
      dsimp only [u]; rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
    have hcongr : (∫⁻ t in Ioc 0 R, ‖g t ω ^ q‖ₑ ∂nnvolume) =
        ∫⁻ t in Ioc u R, ‖g t ω ^ q‖ₑ ∂nnvolume := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht_R : t ≤ R
      · by_cases ht_u : u < t
        · have ht_0 : 0 < t := lt_of_le_of_lt zero_le ht_u
          have hm1 : t ∈ Ioc 0 R := ⟨ht_0, ht_R⟩
          have hm2 : t ∈ Ioc u R := ⟨ht_u, ht_R⟩
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        · have hle_σ : (t : WithTop ℝ≥0) ≤ σ ω := by
            rw [← hu_coe, WithTop.coe_le_coe]
            exact not_lt.mp ht_u
          have hg_0 : g t ω = 0 := ite_eq_right (not_lt.mpr hle_σ)
          have hnt2 : t ∉ Ioc u R := fun hm ↦ ht_u hm.1
          rw [Set.indicator_of_notMem hnt2]
          by_cases ht_0 : 0 < t
          · have hm1 : t ∈ Ioc 0 R := ⟨ht_0, ht_R⟩
            rw [Set.indicator_of_mem hm1, hg_0]
            rcases hq with rfl | rfl <;> simp
          · have hnt1 : t ∉ Ioc 0 R := fun hm ↦ ht_0 hm.1
            rw [Set.indicator_of_notMem hnt1]
      · have hnt1 : t ∉ Ioc 0 R := fun hm ↦ ht_R hm.2
        have hnt2 : t ∉ Ioc u R := fun hm ↦ ht_R hm.2
        rw [Set.indicator_of_notMem hnt1, Set.indicator_of_notMem hnt2]
    have hle_Ioc : (∫⁻ t in Ioc u R, ‖g t ω ^ q‖ₑ ∂nnvolume) ≤
        ∫⁻ t in Ioc u R, f ω * φ (t - u) (shiftedBrownian W' σ (t - u) ω) ∂nnvolume := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      have ht_gt : σ ω < (t : WithTop ℝ≥0) := by
        rw [← hu_coe, WithTop.coe_lt_coe]
        exact ht.1
      have hg_eq : g t ω = a * (concatScale X Z σ ω * Z t ω) := by
        dsimp only [g]
        rw [ite_eq_left ht_gt]
        ring
      rw [hg_eq, concatScale_mul_gbm_after p W' X σ hσ_le ht_gt]
      rw [Real.eNorm_eq_ofReal_abs, abs_pow, abs_mul, abs_mul,
        abs_of_nonneg (le_max_right (stoppedValue X σ ω) 0),
        abs_of_pos (geometricBrownianMotion_pos zero_lt_one _ _ _ _ _)]
      have heq_rhs : (|a| * (max (stoppedValue X σ ω) 0 *
            geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) (t - u) ω)) ^ q =
          (|a| * max (stoppedValue X σ ω) 0) ^ q *
            (Real.exp ((μhat - σhat ^ 2 / 2) * ((t - u : ℝ≥0) : ℝ) +
              σhat * shiftedBrownian W' σ (t - u) ω)) ^ q := by
        rw [geometricBrownianMotion_def, one_mul, ← mul_assoc, mul_pow]
      rw [heq_rhs, ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _)) _)]
    have hshift := lintegral_nnvolume_Ioc_shift_le u R
      (fun s ↦ f ω * φ (s - u) (shiftedBrownian W' σ (s - u) ω))
    have hsh_m := shiftedBrownian_contMod_joint_measurable hW hcW hσ hσ_le
    have hmeas_r : Measurable (fun r : ℝ≥0 ↦ φ r (shiftedBrownian W' σ r ω)) :=
      hφ_meas.comp (measurable_id.prodMk (hsh_m.comp (measurable_id.prodMk measurable_const)))
    have heq_add : (∫⁻ r in Ioc 0 R, f ω * φ (u + r - u)
          (shiftedBrownian W' σ (u + r - u) ω) ∂nnvolume) =
        f ω * ∫⁻ r in Ioc 0 R, φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
      have heq1 : (∫⁻ r in Ioc 0 R, f ω * φ (u + r - u)
            (shiftedBrownian W' σ (u + r - u) ω) ∂nnvolume) =
          ∫⁻ r in Ioc 0 R, f ω * φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        rw [add_tsub_cancel_left]
      rw [heq1, lintegral_const_mul _ hmeas_r]
    exact (hcongr.trans_le hle_Ioc).trans (hshift.trans_eq heq_add)
  have hfac := lintegral_stopped_mul_shiftedBrownian_eq hW hcW hσ hσ_le hf_meas hφ_meas
    (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := R))
  have hf_int_lt : (∫⁻ ω, f ω ∂P) < ⊤ := by
    have hpow_int : Integrable (fun ω ↦ (|a| * max (stoppedValue X σ ω) 0) ^ q) P := by
      rcases hq with rfl | rfl
      · simpa only [pow_one] using (hK₀_memLp.integrable one_le_two).const_mul |a|
      · have hmem : MemLp (fun ω ↦ |a| * max (stoppedValue X σ ω) 0) 2 P :=
          hK₀_memLp.const_mul |a|
        exact (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (|a| * max (stoppedValue X σ ω) 0) ^ q :=
      .of_forall fun _ ↦ pow_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _)) _
    rw [← ofReal_integral_eq_lintegral_ofReal hpow_int hnn]
    exact ENNReal.ofReal_lt_top
  have hφ_int_lt : (∫⁻ r in Ioc 0 R,
      ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume) < ⊤ := by
    let α : ℝ := (q : ℝ) * μhat + (q : ℝ) * ((q : ℝ) - 1) * σhat ^ 2 / 2
    have hslice (r : ℝ≥0) : (∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P) =
        ENNReal.ofReal (Real.exp (α * (r : ℝ))) := by
      have hint : Integrable (fun ω ↦
          (geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) ^ (q : ℝ)) P :=
        hsh_pre.integrable_rpow_geometricBrownianMotion 1 μhat σhat (q : ℝ) r
      have hnn : 0 ≤ᵐ[P] fun ω ↦
          (geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) ^ (q : ℝ) :=
        .of_forall fun _ ↦ Real.rpow_nonneg
          (geometricBrownianMotion_pos zero_lt_one _ _ _ _ _).le _
      have hcongr_r : (∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P) =
          ∫⁻ ω, ENNReal.ofReal
            ((geometricBrownianMotion 1 μhat σhat (shiftedBrownian W' σ) r ω) ^ (q : ℝ)) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        dsimp only [φ]
        rw [geometricBrownianMotion_def, one_mul, Real.rpow_natCast]
      rw [hcongr_r, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
        hsh_pre.integral_rpow_geometricBrownianMotion 1 μhat σhat (q : ℝ) r, Real.one_rpow,
        one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hslice r]
    exact lintegral_Ioc_exp_lt_top R α
  calc (∫⁻ ω, ∫⁻ t in Ioc 0 R, ‖Function.uncurry g (t, ω) ^ q‖ₑ ∂nnvolume ∂P)
      ≤ ∫⁻ ω, f ω * ∫⁻ r in Ioc 0 R, φ r (shiftedBrownian W' σ r ω) ∂nnvolume ∂P :=
        lintegral_mono hpt
    _ = (∫⁻ ω, f ω ∂P) *
          ∫⁻ r in Ioc 0 R, ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume := hfac
    _ < ⊤ := ENNReal.mul_lt_top hf_int_lt hφ_int_lt

/-- **Main concatenation admissibility theorem**: splicing an admissible strategy `(c, π) ∈ 𝒜(x)`
before a bounded stopping time `σ ≤ h` with the optimal proportional feedback strategy started from
`max (X_σ) 0` yields an admissible strategy `(concatConsumption, concatPortfolio) ∈ 𝒜(x)` whose
wealth process agrees `P`-a.s. with `concatWealth`. -/
theorem concatStrategy_isAdmissible {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (p : MertonParams) {x : ℝ}
    {c π X : ℝ≥0 → Ω → ℝ} (hc : IsLocL1Control ℱ P c) (hπ : IsLocL2Control ℱ P π)
    (hX : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X) (hX_nn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0)) :
    let W' := contMod W 0
    let Z := proportionalWealth p.r p.σ p.lam 1 (optimalConsumptionProp p)
      (optimalPortfolioProp p) W'
    IsAdmissible ℱ W P p.r p.σ p.lam x
      (concatConsumption p c X Z σ) (concatPortfolio p π X Z σ) := by
  intro W' Z
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let c₀ : ℝ := optimalConsumptionProp p
  let π₀ : ℝ := optimalPortfolioProp p
  have hW' : IsFilteredPreBrownianReal ℱ W' P := isFilteredPreBrownianReal_contMod hW hcW
  have hcW' : ∀ ω, Continuous (fun t ↦ W' t ω) := contMod_continuous W 0
  have hcW'_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ W' t ω) := .of_forall hcW'
  have hW'p : IsStronglyPredictable ℱ W' :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hW'.adapted t).stronglyMeasurable) hcW'
  have hZ_W' : IsWealthProcess ℱ W' P p.r p.σ p.lam 1
      (fun t ω ↦ c₀ * Z t ω) (fun t ω ↦ π₀ * Z t ω) Z :=
    proportionalWealth_isWealthProcess hW' hcW'_ae hW'p p.r p.σ p.lam 1 c₀ π₀
  have hWW' : W ≡ᵐ[P] W' := (contMod_ae_eq hcW 0).mono fun _ hω t ↦ (hω t).symm
  have hZ_W : IsWealthProcess ℱ W P p.r p.σ p.lam 1
      (fun t ω ↦ c₀ * Z t ω) (fun t ω ↦ π₀ * Z t ω) Z :=
    ⟨hZ_W'.1, isItoProcess_of_indist_driver hZ_W'.2 hW hcW hWW'⟩
  have hX_sv_meas : Measurable[hσ.measurableSpace] (stoppedValue X σ) :=
    measurable_stoppedValue hX.2.isStronglyPredictable_X.isStronglyProgressive hσ
  have hZ_sv_meas : Measurable[hσ.measurableSpace] (stoppedValue Z σ) :=
    measurable_stoppedValue hZ_W.2.isStronglyPredictable_X.isStronglyProgressive hσ
  have hK₀_meas : Measurable[hσ.measurableSpace] (fun ω ↦ max (stoppedValue X σ ω) 0) :=
    hX_sv_meas.max measurable_const
  have hK_meas : Measurable[hσ.measurableSpace] (concatScale X Z σ) :=
    hK₀_meas.mul hZ_sv_meas.inv
  have hK_nn : ∀ ω, 0 ≤ concatScale X Z σ ω := fun ω ↦
    mul_nonneg (le_max_right _ _)
      (inv_nonneg.mpr (proportionalWealth_pos zero_lt_one p.r p.σ p.lam c₀ π₀ W' _ _).le)
  have hX_sv_memLp : MemLp (stoppedValue X σ) 2 P :=
    stoppedValue_wealth_memLp_two hW hcW p hc hπ hX hX_nn hσ hσ_le
  have hK₀_memLp : MemLp (fun ω ↦ max (stoppedValue X σ ω) 0) 2 P :=
    hX_sv_memLp.mono (hK₀_meas.mono hσ.measurableSpace_le le_rfl).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hc_conc_pred : IsStronglyPredictable ℱ (concatConsumption p c X Z σ) := by
    have heq : concatConsumption p c X Z σ =
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then c t ω else 0) +
          fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then
            concatScale X Z σ ω * (c₀ * Z t ω) else 0 := by
      ext t ω
      simp only [Pi.add_apply, concatConsumption]
      by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
      · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_right (not_lt_of_ge ht), add_zero]
      · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_left (lt_of_not_ge ht), zero_add]
        dsimp only [c₀]
        ring
    rw [heq]
    exact (isStronglyPredictable_ite_le hσ hc.1).add
      (isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK_meas
        (hZ_W.2.isStronglyPredictable_X.const_mul c₀))
  have hc_conc_nn : ∀ t ω, 0 ≤ concatConsumption p c X Z σ t ω := fun t ω ↦ by
    dsimp only [concatConsumption]
    split_ifs
    · exact hc.2.1 t ω
    · exact mul_nonneg (mul_nonneg (optimalConsumptionProp_pos p).le (hK_nn ω))
        (proportionalWealth_pos zero_lt_one p.r p.σ p.lam c₀ π₀ W' t ω).le
  have hc_conc_int : ∀ R : ℝ≥0,
      Integrable (fun q : ℝ≥0 × Ω ↦ concatConsumption p c X Z σ q.1 q.2)
        ((timeMeasure R).prod P) := by
    intro R
    let c₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then c t ω else 0
    let c₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦
      if σ ω < (t : WithTop ℝ≥0) then c₀ * concatScale X Z σ ω * Z t ω else 0
    have heq : (fun q : ℝ≥0 × Ω ↦ concatConsumption p c X Z σ q.1 q.2) =
        fun q ↦ c₁ q.1 q.2 + c₂ q.1 q.2 := by
      ext ⟨t, ω⟩
      dsimp only [concatConsumption, c₁, c₂]
      by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
      · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_right (not_lt_of_ge ht), add_zero]
      · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_left (lt_of_not_ge ht), zero_add]
    rw [heq]
    have hc₁_pred : IsStronglyPredictable ℱ c₁ := isStronglyPredictable_ite_le hσ hc.1
    have hc₁_int : Integrable (fun q : ℝ≥0 × Ω ↦ c₁ q.1 q.2) ((timeMeasure R).prod P) := by
      refine (hc.2.2 R).mono (hc₁_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      dsimp only [c₁]
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]
        exact norm_nonneg _
    have hc₂_pred : IsStronglyPredictable ℱ c₂ := by
      have heqc₂ : c₂ = fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then
          concatScale X Z σ ω * (c₀ * Z t ω) else 0 := by
        ext t ω
        dsimp only [c₂]
        split_ifs <;> [ring; rfl]
      rw [heqc₂]
      exact isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK_meas
        (hZ_W.2.isStronglyPredictable_X.const_mul c₀)
    have hc₂_meas : Measurable (Function.uncurry c₂) :=
      (hc₂_pred.mono ℱ.predictable_le_prod).measurable
    have hc₂_int : Integrable (fun q : ℝ≥0 × Ω ↦ c₂ q.1 q.2) ((timeMeasure R).prod P) := by
      rw [timeMeasure_def, ← nnvolume_def]
      simpa only [pow_one, Function.uncurry_def, c₂, Z, W'] using
        integrable_pow_ite_lt_concatScale_gbm hW hcW p hσ hσ_le hK₀_meas hK₀_memLp
          c₀ 1 (Or.inl rfl) R hc₂_meas
    exact hc₁_int.add hc₂_int
  have hπ_conc_loc : IsLocL2Control ℱ P (concatPortfolio p π X Z σ) := by
    let π₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then π t ω else 0
    let π₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦
      if σ ω < (t : WithTop ℝ≥0) then π₀ * concatScale X Z σ ω * Z t ω else 0
    have heq_π : concatPortfolio p π X Z σ = π₁ + π₂ := by
      ext t ω
      simp only [Pi.add_apply, concatPortfolio, π₁, π₂]
      by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
      · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_right (not_lt_of_ge ht), add_zero]
      · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_left (lt_of_not_ge ht), zero_add]
    have hπ₁_bi : BrownianIntegrable ℱ P π₁ := hπ.ite_le hσ
    have hπ₂_pred : IsStronglyPredictable ℱ π₂ := by
      have heq₂ : π₂ = fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then
          concatScale X Z σ ω * (π₀ * Z t ω) else 0 := by
        ext t ω
        dsimp only [π₂]
        split_ifs <;> [ring; rfl]
      rw [heq₂]
      exact isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK_meas
        (hZ_W.2.isStronglyPredictable_X.const_mul π₀)
    have hπ₂_bi : BrownianIntegrable ℱ P π₂ := by
      refine ⟨hπ₂_pred, fun R ↦ ?_⟩
      have hπ₂_meas : Measurable (Function.uncurry π₂) :=
        (hπ₂_pred.mono ℱ.predictable_le_prod).measurable
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
        memLp_two_iff_integrable_sq hπ₂_meas.aestronglyMeasurable]
      simpa only [Function.uncurry_def, π₂, Z, W'] using
        integrable_pow_ite_lt_concatScale_gbm hW hcW p hσ hσ_le hK₀_meas hK₀_memLp
          π₀ 2 (Or.inr rfl) R hπ₂_meas
    rw [heq_π]
    exact hπ₁_bi.add hπ₂_bi
  let Xhat := concatWealth X Z σ
  let chat := concatConsumption p c X Z σ
  let πhat := concatPortfolio p π X Z σ
  have hX_stop := hX.2.stoppedProcess hσ
  have hZ_diff := itoProcess_sub hZ_W.2 (hZ_W.2.stoppedProcess hσ)
  have hZ_diff_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω →
      (Z - stoppedProcess Z σ) t ω = 0 := fun t ω ht ↦ by
    simp only [Pi.sub_apply, stoppedProcess_eq_of_le ht, sub_self]
  have hμZ_diff_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω →
      ((fun (t : ℝ≥0) ω ↦ p.r * Z t ω + p.σ * p.lam * (π₀ * Z t ω) - c₀ * Z t ω) -
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then
          p.r * Z t ω + p.σ * p.lam * (π₀ * Z t ω) - c₀ * Z t ω else 0) t ω = 0 :=
    fun t ω ht ↦ by simp only [Pi.sub_apply, ite_eq_left ht, sub_self]
  have hθZ_diff_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω →
      ((fun (t : ℝ≥0) ω ↦ p.σ * (π₀ * Z t ω)) -
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then
          p.σ * (π₀ * Z t ω) else 0) t ω = 0 :=
    fun t ω ht ↦ by simp only [Pi.sub_apply, ite_eq_left ht, sub_self]
  have hK_Z := itoProcess_mul_ite_lt hσ hK_meas hZ_diff hZ_diff_zero hμZ_diff_zero hθZ_diff_zero
  have h_sum := hX_stop.add hK_Z
  have hXhat_wealth : IsWealthProcess ℱ W P p.r p.σ p.lam x chat πhat Xhat := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hX.1] with ω h0
      have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω := bot_le
      dsimp only [Xhat, concatWealth]
      rw [stoppedProcess_eq_of_le h0le, stoppedProcess_eq_of_le h0le, sub_self, mul_zero,
        add_zero, h0]
    · have hdrift_pred : IsStronglyPredictable ℱ
          (fun t ω ↦ p.r * Xhat t ω + p.σ * p.lam * πhat t ω - chat t ω) :=
        ((h_sum.isStronglyPredictable_X.const_mul p.r).add
          ((hπ_conc_loc.1.const_mul (p.σ * p.lam)))).sub hc_conc_pred
      have hdrift_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          ((fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then
              p.r * X t ω + p.σ * p.lam * π t ω - c t ω else 0) +
            fun (t : ℝ≥0) ω ↦ concatScale X Z σ ω *
              ((p.r * Z t ω + p.σ * p.lam * (π₀ * Z t ω) - c₀ * Z t ω) -
                if (t : WithTop ℝ≥0) ≤ σ ω then
                  p.r * Z t ω + p.σ * p.lam * (π₀ * Z t ω) - c₀ * Z t ω else 0)) t ω =
          p.r * Xhat t ω + p.σ * p.lam * πhat t ω - chat t ω := by
        filter_upwards [hX_nn] with ω hω t
        let u : ℝ≥0 := (σ ω).untopA
        have hsv_nn : 0 ≤ stoppedValue X σ ω := hω u
        simp only [Pi.add_apply, Xhat, chat, πhat, concatWealth, concatConsumption, concatPortfolio]
        by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
        · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ite_eq_left ht,
            stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, sub_self, mul_zero,
            add_zero, sub_self, mul_zero, add_zero]
        · have ht_gt : σ ω < (t : WithTop ℝ≥0) := lt_of_not_ge ht
          rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, ite_eq_right ht,
            stoppedProcess_eq_of_ge ht_gt.le, stoppedProcess_eq_of_ge ht_gt.le]
          have hK_Z_eq : concatScale X Z σ ω * stoppedValue Z σ ω = stoppedValue X σ ω := by
            dsimp only [concatScale, stoppedValue] at hsv_nn ⊢
            rw [max_eq_left hsv_nn, mul_assoc, inv_mul_cancel₀
              (proportionalWealth_pos zero_lt_one p.r p.σ p.lam c₀ π₀ W'
                (σ ω).untopA ω).ne',
              mul_one]
          have hX_eq : stoppedValue X σ ω + concatScale X Z σ ω * (Z t ω - stoppedValue Z σ ω) =
              concatScale X Z σ ω * Z t ω := by
            linarith [hK_Z_eq]
          dsimp only [stoppedValue] at hX_eq ⊢
          rw [hX_eq]
          dsimp only [c₀, π₀]
          ring
      have hdiff_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          ((fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then p.σ * π t ω else 0) +
            fun (t : ℝ≥0) ω ↦ concatScale X Z σ ω * ((p.σ * (π₀ * Z t ω)) -
              if (t : WithTop ℝ≥0) ≤ σ ω then p.σ * (π₀ * Z t ω) else 0)) t ω =
          p.σ * πhat t ω := by
        refine .of_forall fun ω t ↦ ?_
        simp only [Pi.add_apply, πhat, concatPortfolio]
        by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
        · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, sub_self, mul_zero, add_zero]
        · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
          dsimp only [π₀]
          ring
      have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
          IntegrableOn (fun s ↦ p.r * Xhat s ω + p.σ * p.lam * πhat s ω - chat s ω)
            (Ioc 0 T) nnvolume := by
        filter_upwards [h_sum.ae_integrableOn_drift, hdrift_ae] with ω hi heq T
        exact (hi T).congr_fun (fun s _ ↦ heq s) measurableSet_Ioc
      exact itoProcess_congr_ae h_sum h_sum.isStronglyPredictable_X h_sum.ae_continuous_X
        hdrift_pred hdrift_int (hπ_conc_loc.const_mul p.σ).locallyBrownianIntegrable
        (.of_forall fun _ _ ↦ rfl) hdrift_ae hdiff_ae
  have hXhat_nn : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Xhat t ω := by
    filter_upwards [hX_nn] with ω hω t
    have hsv_nn : 0 ≤ stoppedValue X σ ω := hω (σ ω).untopA
    dsimp only [Xhat, concatWealth]
    by_cases ht : (t : WithTop ℝ≥0) ≤ σ ω
    · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, sub_self, mul_zero, add_zero]
      exact hω t
    · have ht_gt : σ ω < (t : WithTop ℝ≥0) := lt_of_not_ge ht
      rw [stoppedProcess_eq_of_ge ht_gt.le, stoppedProcess_eq_of_ge ht_gt.le]
      have hK_Z_eq : concatScale X Z σ ω * stoppedValue Z σ ω = stoppedValue X σ ω := by
        dsimp only [concatScale, stoppedValue] at hsv_nn ⊢
        rw [max_eq_left hsv_nn, mul_assoc, inv_mul_cancel₀
          (proportionalWealth_pos zero_lt_one p.r p.σ p.lam c₀ π₀ W' (σ ω).untopA ω).ne',
          mul_one]
      have hX_eq : stoppedValue X σ ω + concatScale X Z σ ω * (Z t ω - stoppedValue Z σ ω) =
          concatScale X Z σ ω * Z t ω := by
        linarith [hK_Z_eq]
      dsimp only [stoppedValue] at hX_eq ⊢
      rw [hX_eq]
      exact mul_nonneg (hK_nn ω) (proportionalWealth_pos zero_lt_one p.r p.σ p.lam c₀ π₀ W' t ω).le
  exact ⟨⟨hc_conc_pred, hc_conc_nn, hc_conc_int⟩, hπ_conc_loc, Xhat, hXhat_wealth, hXhat_nn⟩

end StoppingAndConcat

end Papers.arxiv_2508_02596
