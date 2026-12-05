module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.ContinuousLMixing
public import Papers.arxiv_2504_00217.WeightedSumHelpers

import Papers.arxiv_2504_00217.ContinuousLMixingCalculus
import Papers.arxiv_2504_00217.ContinuousLMixingKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Time $L$-Mixing Integral Moment Bound (Lemma `lem:integral`)

Formalizes progressive strong measurability (`IsProgStronglyMeasurable`), Lemma `lem:integral`
(`lemma_integral`) from Zheng and Lamperski (`arXiv:2504.00217v2`, Section 4), and its
discrete-time specialization (`lemma_integral_stepProcess_bound`) recovering Theorem 1
(`thm:L_mixing_sum`).

## Main declarations

- `Papers.arxiv_2504_00217.IsProgStronglyMeasurable`: progressive strong measurability on
  $[0, s] \times \Omega$ with respect to $\mathcal{B}([0, s]) \otimes \mathcal{F}_s$.
- `Papers.arxiv_2504_00217.isProgStronglyMeasurable_stepProcess`: progressive strong
  measurability of `stepProcess Y` for any discrete-time $L$-mixing process `Y`.
- `Papers.arxiv_2504_00217.lemma_integral`: $L^{2q}(\mu)$ bound on $\int_0^T f(t) U_t \, dt$
  for zero-mean progressively measurable continuous-time $L$-mixing processes.
- `Papers.arxiv_2504_00217.lemma_integral_stepProcess_bound`: recovery of the discrete-time
  weighted sum bound (`theorem_L_mixing_sum`) from `lemma_integral` via `stepProcess Y`.
-/

public section

namespace Papers.arxiv_2504_00217

open MeasureTheory ProbabilityTheory Filter WeightedSumInternal ContinuousLMixingInternal
open scoped ENNReal NNReal BigOperators Topology

section ProgressiveMeasurability

/-- Progressive strong measurability of a continuous-time process `U` with respect to a
filtration `ℱ`: for every `s ≥ 0`, `(t, ω) ↦ if t ∈ [0, s] then U t ω else 0` is strongly
measurable with respect to `ℬ(ℝ) ⊗ ℱ s`. -/
def IsProgStronglyMeasurable {Ω E : Type*} [TopologicalSpace E] [Zero E]
    (ℱ : ℝ → MeasurableSpace Ω) (U : ℝ → Ω → E) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    @StronglyMeasurable (ℝ × Ω) E _ (@Prod.instMeasurableSpace ℝ Ω inferInstance (ℱ s))
      (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then U p.1 p.2 else 0)

lemma isProgStronglyMeasurable_def {Ω E : Type*} [TopologicalSpace E] [Zero E]
    (ℱ : ℝ → MeasurableSpace Ω) (U : ℝ → Ω → E) :
    IsProgStronglyMeasurable ℱ U ↔
      ∀ s : ℝ, 0 ≤ s →
        @StronglyMeasurable (ℝ × Ω) E _ (@Prod.instMeasurableSpace ℝ Ω inferInstance (ℱ s))
          (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then U p.1 p.2 else 0) := by rfl

private lemma stronglyMeasurable_integral_Ioc {Ω E : Type*} [m : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : ℝ} (hs : 0 ≤ s) {f₀ : ℝ → ℂ}
    (hf₀ : StronglyMeasurable f₀) {U : ℝ → Ω → E}
    (hUs : StronglyMeasurable (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then U p.1 p.2 else 0)) :
    StronglyMeasurable[m] (fun ω ↦ ∫ t in (0 : ℝ)..s, f₀ t • U t ω) := by
  have hprod : StronglyMeasurable (Function.uncurry
      (fun t ω ↦ f₀ t • (if t ∈ Set.Icc 0 s then U t ω else 0))) :=
    (hf₀.comp_measurable measurable_fst).smul hUs
  rw [show (fun ω ↦ ∫ t in (0 : ℝ)..s, f₀ t • U t ω) =
      fun ω ↦ ∫ t in Set.Ioc 0 s, f₀ t • (if t ∈ Set.Icc 0 s then U t ω else 0) from
    funext fun ω ↦ (intervalIntegral.integral_of_le hs).trans
      (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [ite_eq_left (Set.mem_Icc.mpr ⟨ht.1.le, ht.2⟩)])]
  exact hprod.integral_prod_left (μ := volume.restrict (Set.Ioc 0 s))

private lemma stronglyMeasurable_stepProcess_aux {Ω E : Type*} [NormedAddCommGroup E]
    {ℱ : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hmono : ∀ ⦃i j : ℕ⦄, i ≤ j → ℱ i ≤ ℱ j)
    (hmeas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (Y k)) (s : ℝ) :
    @StronglyMeasurable (ℝ × Ω) E _
      (@Prod.instMeasurableSpace ℝ Ω inferInstance (stepPast ℱ s))
      (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then stepProcess Y p.1 p.2 else 0) := by
  classical
  let _ : MeasurableSpace Ω := stepPast ℱ s
  have hfl : Measurable (fun t : ℝ ↦ Int.toNat ⌊t⌋) :=
    Monotone.measurable fun _ _ h ↦ Int.toNat_le_toNat (Int.floor_mono h)
  have hsum : StronglyMeasurable (fun p : ℝ × Ω ↦
      ∑ k ∈ Finset.range (Int.toNat ⌊s⌋ + 1),
        if Int.toNat ⌊p.1⌋ = k then Y k p.2 else (0 : E)) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    exact (((hmeas k).mono ((hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_eq
      (stepPast_def ℱ s).symm)).comp_measurable
      (measurable_snd : Measurable fun p : ℝ × Ω ↦ p.2)).ite
      ((hfl.comp measurable_fst) (measurableSet_singleton k)) stronglyMeasurable_const
  refine (show (fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then
      ∑ k ∈ Finset.range (Int.toNat ⌊s⌋ + 1), if Int.toNat ⌊p.1⌋ = k then Y k p.2 else (0 : E)
      else 0) = fun p : ℝ × Ω ↦ if p.1 ∈ Set.Icc 0 s then stepProcess Y p.1 p.2 else 0 from
    funext fun p ↦ by
      split_ifs with hp
      · have hp_le : Int.toNat ⌊p.1⌋ ∈ Finset.range (Int.toNat ⌊s⌋ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Int.toNat_le_toNat (Int.floor_mono hp.2)))
        simp_rw [eq_comm (a := Int.toNat ⌊p.1⌋)]
        rw [Finset.sum_ite_eq' (Finset.range (Int.toNat ⌊s⌋ + 1)) (Int.toNat ⌊p.1⌋) (Y · p.2),
          ite_eq_left hp_le, stepProcess_def]
      · rfl) ▸ hsum.ite (measurable_fst measurableSet_Icc) stronglyMeasurable_const

/-- Any discrete-time $L$-mixing process `Y` embeds via `stepProcess` as a progressively
strongly measurable continuous-time process with respect to `stepPast ℱ`. -/
theorem isProgStronglyMeasurable_stepProcess {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) :
    IsProgStronglyMeasurable (stepPast ℱ) (stepProcess Y) :=
  fun s _hs ↦ stronglyMeasurable_stepProcess_aux hY.pastFuture.mono_past
    (fun k ↦ hY.stronglyMeasurable k) s

end ProgressiveMeasurability

section MainTheorem

/-- Lemma `lem:integral` (`arXiv:2504.00217v2`): for a zero-mean progressively strongly
measurable continuous-time $L$-mixing process $U$ in a finite-dimensional complex inner product
space, $f \in L^2([0, T]; \mathbb{C})$, $T \ge 0$, and $q \ge 1$,
$$\left\|\int_0^T f(t) U_t \, dt\right\|_{L_{2q}} \le
2 \sqrt{(2q - 1) M_{2q}(U) \Gamma_{2q}(U) \int_0^T |f(t)|^2 \, dt}.$$ -/
theorem lemma_integral {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℝ → MeasurableSpace Ω} {U : ℝ → Ω → E}
    (hU : IsContinuousLMixing μ ℱ 𝒢 U) (hzero : ∀ t : ℝ, 0 ≤ t → ∫ ω, U t ω ∂μ = 0)
    (hprog : IsProgStronglyMeasurable ℱ U) {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℂ} (hf_mem : MemLp f 2 (volume.restrict (Set.Icc 0 T)))
    {q : ℝ≥0} (hq : 1 ≤ q) :
    (eLpNorm (fun ω ↦ ∫ t in (0 : ℝ)..T, f t • U t ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * Real.sqrt ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) *
        contMixingSum μ 𝒢 U (2 * q) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  have := FiniteDimensional.completeSpace ℂ E
  rcases hT.eq_or_lt with rfl | hTpos
  · simp
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q : (1 : ℝ≥0) ≤ 2 * q := one_le_two_mul_nnreal hq
  let ν := volume.restrict (Set.Icc 0 T)
  let f₀ : ℝ → ℂ := hf_mem.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf_mem.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : f =ᵐ[ν] f₀ := hf_mem.aestronglyMeasurable.ae_eq_mk
  have hf₀_mem : MemLp f₀ 2 ν := hf_mem.ae_eq hf₀_ae
  have hf₀_ae' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → f t = f₀ t :=
    (ae_restrict_iff' measurableSet_Icc).mp hf₀_ae
  have hf_int_eq : ∀ s ∈ Set.Icc 0 T, ∀ ω,
      ∫ t in (0 : ℝ)..s, f t • U t ω = ∫ t in (0 : ℝ)..s, f₀ t • U t ω := fun s hs ω ↦
    intervalIntegral.integral_congr_ae (hf₀_ae'.mono fun t ht htu ↦ by
      rw [Set.uIoc_of_le hs.1] at htu
      rw [ht ⟨htu.1.le, htu.2.trans hs.2⟩])
  have hf_sq_eq : ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖f₀ t‖ ^ 2 :=
    intervalIntegral.integral_congr_ae (hf₀_ae'.mono fun t ht htu ↦ by
      rw [Set.uIoc_of_le hTpos.le] at htu
      rw [ht ⟨htu.1.le, htu.2⟩])
  let x : ℝ → Ω → E := fun s ω ↦ ∫ t in (0 : ℝ)..s, f₀ t • U t ω
  have hx_m : ∀ s ∈ Set.Icc 0 T, StronglyMeasurable[ℱ s] (x s) := fun s hs ↦
    @stronglyMeasurable_integral_Ioc Ω E (ℱ s) _ _ s hs.1 f₀ hf₀_sm U (hprog s hs.1)
  let H₀ : ℝ × Ω → E := fun p ↦ if p.1 ∈ Set.Icc 0 T then U p.1 p.2 else 0
  have hH₀_sm : StronglyMeasurable H₀ :=
    (hprog T hTpos.le).mono (MeasurableSpace.prod_mono le_rfl (hU.pastFuture.past_le hTpos.le))
  let H_T : ℝ × Ω → E := fun p ↦ if p.1 ∈ Set.Icc 0 T then f₀ p.1 • U p.1 p.2 else 0
  have hH_T_sm : StronglyMeasurable H_T :=
    (show (fun p : ℝ × Ω ↦ f₀ p.1 • H₀ p) = H_T from funext fun p ↦ by
      dsimp only [H₀, H_T]; split_ifs <;> simp) ▸
      (hf₀_sm.comp_measurable measurable_fst).smul hH₀_sm
  let cF : ℝ≥0∞ := (∫⁻ t, ‖f₀ t‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
  have hcF_lt : cF < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by
    have hi := (hf₀_mem.integrable_norm_rpow (by norm_num) (by norm_num)).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hi
    refine (lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_) hi).ne
    rw [← ofReal_norm (f₀ t), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.toReal_ofNat]
    exact ((Real.eNorm_eq_ofReal_abs _).trans (by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])).symm)
  let De : Ω → ℝ≥0∞ := fun ω ↦ cF * (∫⁻ t, ‖H₀ (t, ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
  have hDe_meas : Measurable De :=
    measurable_const.mul ((hH₀_sm.eNorm.pow_const _).lintegral_prod_left'.pow_const _)
  have hDe_eq : ∀ ω, De ω = cF * (∫⁻ t, ‖U t ω‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := fun ω ↦
    congrArg (fun z ↦ cF * z ^ (1 / 2 : ℝ))
      (lintegral_congr_ae ((ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := T))).mono
        fun t ht ↦ by dsimp only [H₀]; rw [ite_eq_left ht]))
  have hDe_lt : ∫⁻ ω, De ω ^ (2 * (q : ℝ)) ∂μ < ⊤ := by
    have hU_lt := lintegral_sq_pow_lt_top hU hTpos (hprog T hTpos.le) hq
    have hDe_pow : ∀ ω, De ω ^ (2 * (q : ℝ)) =
        cF ^ (2 * (q : ℝ)) * (∫⁻ t, ‖U t ω‖ₑ ^ (2 : ℝ) ∂ν) ^ (q : ℝ) := fun ω ↦ by
      rw [hDe_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (2 * (q : ℝ)) = (q : ℝ) by ring]
    simp_rw [hDe_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hcF_lt.ne)]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hcF_lt.ne) hU_lt
  have hDe_ae : ∀ᵐ ω ∂μ, De ω < ⊤ := by
    filter_upwards [ae_lt_top' (hDe_meas.pow_const _).aemeasurable hDe_lt.ne] with ω hω
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hω
    exact hω.false
  have hUω_ae : ∀ ω, AEStronglyMeasurable (fun t ↦ U t ω) ν := fun ω ↦
    (hH₀_sm.comp_measurable (measurable_id.prodMk (measurable_const (a := ω))))
      |>.aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := T))).mono fun t ht ↦ by
        change H₀ (t, ω) = U t ω; dsimp only [H₀]; rw [ite_eq_left ht])
  have hφ_int : ∀ ω, De ω < ⊤ → IntegrableOn (fun t ↦ f₀ t • U t ω) (Set.Icc 0 T) volume :=
    fun ω hω ↦ ⟨hf₀_sm.aestronglyMeasurable.smul (hUω_ae ω), by
      rw [hasFiniteIntegral_iff_eNorm]
      calc ∫⁻ t, ‖f₀ t • U t ω‖ₑ ∂ν = ∫⁻ t, ‖f₀ t‖ₑ * ‖H₀ (t, ω)‖ₑ ∂ν :=
            lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
              dsimp only [H₀]; rw [eNorm_smul, ite_eq_left ht])
        _ ≤ De ω := lintegral_mul_cs hf₀_sm.eNorm.aemeasurable ((hH₀_sm.eNorm.comp
              (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable)
        _ < ⊤ := hω⟩
  have hx_eNorm_le : ∀ s ∈ Set.Icc 0 T, ∀ ω, ‖x s ω‖ₑ ≤ De ω := fun s hs ω ↦
    (eNorm_integral_Icc_le_cs hf₀_sm (hUω_ae ω) hs).trans_eq (hDe_eq ω).symm
  have hx_mem : ∀ s ∈ Set.Icc 0 T, MemLp (x s) ((2 * q : ℝ≥0) : ℝ≥0∞) μ := fun s hs ↦ by
    rw [memLp_iff, eLpNorm_nnreal_eq_eLpNorm' (mul_ne_zero two_ne_zero (by positivity))
      ((hx_m s hs).mono (hU.pastFuture.past_le hs.1)).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, NNReal.coe_mul, NNReal.coe_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hx_eNorm_le s hs ω) (by positivity)).trans_lt
        hDe_lt).ne
  let x_rep : ℝ → Ω → E := fun s ω ↦ ∫ t in Set.Ioc 0 T, if t ≤ s then H_T (t, ω) else 0
  have hx_rep_sm : StronglyMeasurable (fun p : ℝ × Ω ↦ x_rep p.1 p.2) :=
    ((hH_T_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).ite
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      stronglyMeasurable_const).integral_prod_left (μ := volume.restrict (Set.Ioc 0 T))
  have hx_rep_eq : ∀ s ∈ Set.Icc 0 T, ∀ ω, De ω < ⊤ → x_rep s ω = x s ω := fun s hs ω _hω ↦ by
    dsimp only [x_rep, x]
    rw [show (fun t ↦ if t ≤ s then H_T (t, ω) else 0) =
        (Set.Iic s).indicator (fun t ↦ H_T (t, ω)) from funext fun _ ↦ rfl,
      setIntegral_indicator measurableSet_Iic,
      show Set.Ioc 0 T ∩ Set.Iic s = Set.Ioc 0 s from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨ht0, _⟩, hts⟩ ↦ ⟨ht0, hts⟩, fun ⟨ht0, hts⟩ ↦ ⟨⟨ht0, hts.trans hs.2⟩, hts⟩⟩,
      intervalIntegral.integral_of_le hs.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      dsimp only [H_T]; rw [ite_eq_left ⟨ht.1.le, ht.2.trans hs.2⟩]
  let g : ℝ → ℝ := fun s ↦ ∫ ω, ‖x s ω‖ ^ (2 * (q : ℝ)) ∂μ
  let g_rep : ℝ → ℝ := fun s ↦ ∫ ω, ‖x_rep s ω‖ ^ (2 * (q : ℝ)) ∂μ
  have hg_rep_sm : StronglyMeasurable g_rep :=
    ((hx_rep_sm.norm.measurable.pow_const _).stronglyMeasurable).integral_prod_right'
  have hg_eq : Set.EqOn g g_rep (Set.Icc 0 T) := fun s hs ↦
    integral_congr_ae (hDe_ae.mono fun ω hω ↦ by dsimp only; rw [hx_rep_eq s hs ω hω])
  have hg_meas : AEStronglyMeasurable g ν :=
    hg_rep_sm.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      (hg_eq hs).symm)
  have hg_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ g s := fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let B : ℝ := (∫⁻ ω, De ω ^ (2 * (q : ℝ)) ∂μ).toReal
  have hg_le_B : ∀ s ∈ Set.Icc 0 T, g s ≤ B := fun s hs ↦ by
    dsimp only [g, B]
    have hint := integrable_norm_rpow_two_mul hq (hx_mem s hs)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hint.aestronglyMeasurable]
    refine ENNReal.toReal_mono hDe_lt.ne (lintegral_mono fun ω ↦ ?_)
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm]
    exact ENNReal.rpow_le_rpow (hx_eNorm_le s hs ω) (by positivity)
  let γ := contMixingCoeff μ 𝒢 U (2 * q)
  have hγ_int : IntegrableOn γ (Set.Ioi 0) volume := hU.integrableOn_mixingCoeff h2q
  let γ₀ : ℝ → ℝ := fun τ ↦ max (hγ_int.aestronglyMeasurable.mk γ τ) 0
  have hγ₀_m : Measurable γ₀ :=
    hγ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hγ₀_nn : ∀ τ, 0 ≤ γ₀ τ := fun _ ↦ le_max_right _ _
  have hγ_ae : γ =ᵐ[volume.restrict (Set.Ioi 0)] γ₀ := by
    filter_upwards [hγ_int.aestronglyMeasurable.ae_eq_mk] with τ hτ
    dsimp only [γ₀]; rw [← hτ, max_eq_left (contMixingCoeff_nonneg μ 𝒢 U (2 * q) τ)]
  let Γ := contMixingSum μ 𝒢 U (2 * q)
  have hΓ_nn : 0 ≤ Γ := contMixingSum_nonneg μ 𝒢 U (2 * q)
  have hγ₀_int : ∫⁻ τ in Set.Ioi (0 : ℝ), ‖γ₀ τ‖ₑ ∂volume ≤ ENNReal.ofReal Γ := by
    have hγ₀_integrable : IntegrableOn γ₀ (Set.Ioi 0) volume := hγ_int.congr hγ_ae
    have hγ_ae' : ∀ᵐ τ ∂volume, τ ∈ Set.Ioi (0 : ℝ) → γ τ = γ₀ τ :=
      (ae_restrict_iff' measurableSet_Ioi).mp hγ_ae
    rw [show Γ = ∫ τ in Set.Ioi (0 : ℝ), γ₀ τ from by
        dsimp only [Γ]; rw [contMixingSum_def]
        exact setIntegral_congr_ae measurableSet_Ioi hγ_ae',
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hγ₀_nn)
        hγ₀_integrable.aestronglyMeasurable, ENNReal.ofReal_toReal (by
        have hi := hγ₀_integrable.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_eNorm] at hi
        exact (lt_of_eq_of_lt (lintegral_congr fun τ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hγ₀_nn τ)]) hi).ne)]
    exact lintegral_mono fun τ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hγ₀_nn τ)]
  obtain ⟨hK_int, hfh_int, hh_nn, hfh_bound⟩ :=
    kernel_L2_and_integral_bound hTpos hΓ_nn hf₀_sm hf₀_mem hγ₀_m hγ₀_nn hγ₀_int
  let h : ℝ → ℝ := fun s ↦ ∫ u, (if s ≤ u then ‖f₀ u‖ * γ₀ (u - s) else 0) ∂ν
  let Φ : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if p.1.2 ≤ p.1.1 then
    reInner (polyGDeriv q (x_rep p.1.2 p.2) (H_T (p.1.2, p.2))) (H_T (p.1.1, p.2)) else 0
  have hΦ_sm : StronglyMeasurable Φ := by
    have hpg : StronglyMeasurable
        (fun p : (ℝ × ℝ) × Ω ↦ polyGDeriv q (x_rep p.1.2 p.2) (H_T (p.1.2, p.2))) :=
      ContinuousLMixingInternal.stronglyMeasurable_polyGDeriv q
        (hx_rep_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (hH_T_sm.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    simp_rw [Φ, reInner_def]
    exact (Complex.continuous_re.comp_stronglyMeasurable (hpg.inner (hH_T_sm.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).ite
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_fst)) stronglyMeasurable_const
  have hΦ_int : Integrable Φ ((ν.prod ν).prod μ) := by
    refine ⟨hΦ_sm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hΦ_sm.eNorm.aemeasurable]
    refine (lintegral_mono_ae (hDe_ae.mono fun ω hω ↦ ?_)).trans_lt
      (show ∫⁻ ω, ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ)) ∂μ < ⊤ from by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDe_lt)
    have hcs_ω : ∫⁻ t, ‖f₀ t‖ₑ * ‖H₀ (t, ω)‖ₑ ∂ν ≤ De ω := lintegral_mul_cs
      hf₀_sm.eNorm.aemeasurable
      (hH₀_sm.eNorm.comp (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable
    have hHu_m : Measurable (fun t : ℝ ↦ ‖f₀ t‖ₑ * ‖H₀ (t, ω)‖ₑ) := hf₀_sm.eNorm.mul
      (hH₀_sm.eNorm.comp (measurable_id.prodMk (measurable_const (a := ω))))
    have hp1 : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ Set.Icc 0 T := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)]
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Eventually.of_forall fun _ ↦ hu
    have hp2 : ∀ᵐ p ∂(ν.prod ν), p.2 ∈ Set.Icc 0 T := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
      exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
    have hae_us : ∀ᵐ p ∂(ν.prod ν), ‖Φ (p, ω)‖ₑ ≤ ENNReal.ofReal (2 * (q : ℝ) - 1) *
        De ω ^ (2 * (q : ℝ) - 2) * (‖f₀ p.2‖ₑ * ‖H₀ (p.2, ω)‖ₑ) *
        (‖f₀ p.1‖ₑ * ‖H₀ (p.1, ω)‖ₑ) := by
      filter_upwards [hp1, hp2] with p hu hs
      dsimp only [Φ]
      split_ifs
      · have hre_e : ‖reInner (polyGDeriv q (x_rep p.2 ω) (H_T (p.2, ω))) (H_T (p.1, ω))‖ₑ ≤
            ‖polyGDeriv q (x_rep p.2 ω) (H_T (p.2, ω))‖ₑ * ‖H_T (p.1, ω)‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_reInner_le _ _)
        calc ‖reInner (polyGDeriv q (x_rep p.2 ω) (H_T (p.2, ω))) (H_T (p.1, ω))‖ₑ
            ≤ (ENNReal.ofReal (2 * (q : ℝ) - 1) * ‖x_rep p.2 ω‖ₑ ^ (2 * (q : ℝ) - 2) *
                ‖H_T (p.2, ω)‖ₑ) * ‖H_T (p.1, ω)‖ₑ :=
              hre_e.trans (mul_le_mul_of_nonneg_right (eNorm_polyGDeriv_le hq _ _) zero_le)
          _ ≤ ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
                (‖f₀ p.2‖ₑ * ‖H₀ (p.2, ω)‖ₑ) * (‖f₀ p.1‖ₑ * ‖H₀ (p.1, ω)‖ₑ) := by
              dsimp only [H_T, H₀]
              rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hu, ite_eq_left hu,
                eNorm_smul, eNorm_smul]
              gcongr
              all_goals first
                | linarith
                | exact (hx_rep_eq p.2 hs ω hω).symm ▸ hx_eNorm_le p.2 hs ω
      · simp only [eNorm_zero, zero_le]
    have hc1 : ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hω.ne)
    have hprod_bound : ∫⁻ p, ‖Φ (p, ω)‖ₑ ∂(ν.prod ν) ≤
        ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
          (∫⁻ u, ‖f₀ u‖ₑ * ‖H₀ (u, ω)‖ₑ ∂ν) * (∫⁻ s, ‖f₀ s‖ₑ * ‖H₀ (s, ω)‖ₑ ∂ν) := by
      refine (lintegral_mono_ae hae_us).trans_eq ?_
      have hprod_m : AEMeasurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
            (‖f₀ p.2‖ₑ * ‖H₀ (p.2, ω)‖ₑ) * (‖f₀ p.1‖ₑ * ‖H₀ (p.1, ω)‖ₑ)) (ν.prod ν) :=
        ((measurable_const.mul (hHu_m.comp measurable_snd)).mul
          (hHu_m.comp measurable_fst)).aemeasurable
      rw [lintegral_prod _ hprod_m]
      dsimp only
      have h_inner : ∀ u, ∫⁻ s, ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
          (‖f₀ s‖ₑ * ‖H₀ (s, ω)‖ₑ) * (‖f₀ u‖ₑ * ‖H₀ (u, ω)‖ₑ) ∂ν =
          (ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
            (∫⁻ s, ‖f₀ s‖ₑ * ‖H₀ (s, ω)‖ₑ ∂ν)) * (‖f₀ u‖ₑ * ‖H₀ (u, ω)‖ₑ) := fun u ↦ by
        rw [show (fun s ↦ ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) *
              (‖f₀ s‖ₑ * ‖H₀ (s, ω)‖ₑ) * (‖f₀ u‖ₑ * ‖H₀ (u, ω)‖ₑ)) =
            fun s ↦ (ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2)) *
              ((‖f₀ s‖ₑ * ‖H₀ (s, ω)‖ₑ) * (‖f₀ u‖ₑ * ‖H₀ (u, ω)‖ₑ)) from funext fun s ↦ by ring,
          lintegral_const_mul' _ _ hc1,
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]; ring
      simp_rw [h_inner]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hc1 (hcs_ω.trans_lt hω).ne)]
    calc ∫⁻ p, ‖Φ (p, ω)‖ₑ ∂(ν.prod ν)
        ≤ ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ) - 2) * De ω * De ω :=
          hprod_bound.trans (by gcongr)
      _ = ENNReal.ofReal (2 * (q : ℝ) - 1) * (De ω ^ (2 * (q : ℝ) - 2) * De ω ^ (2 : ℝ)) := by
          rw [ENNReal.rpow_two, sq]; ring
      _ = ENNReal.ofReal (2 * (q : ℝ) - 1) * De ω ^ (2 * (q : ℝ)) := by
          rw [← ENNReal.rpow_add_of_nonneg (2 * (q : ℝ) - 2) 2 (by linarith) (by norm_num),
            show 2 * (q : ℝ) - 2 + 2 = 2 * (q : ℝ) by ring]
  let C0 : ℝ := 2 * (2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q)
  have hC0_nn : 0 ≤ C0 := mul_nonneg (mul_nonneg (by positivity) (by linarith))
    (contMomentBound_nonneg μ U (2 * q))
  let K0 : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then ‖f₀ p.2‖ * ‖f₀ p.1‖ * γ₀ (p.1 - p.2) else 0
  have hK0_nn : ∀ p, 0 ≤ K0 p := fun p ↦ by
    dsimp only [K0]; split_ifs
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hγ₀_nn _)
    · exact le_rfl
  let k : ℝ → ℝ := fun s ↦ 2 * (q : ℝ) * C0 * ‖f₀ s‖ * h s
  have hk_int : IntegrableOn k (Set.Icc 0 T) volume :=
    (hfh_int.const_mul (2 * (q : ℝ) * C0)).congr
      (Eventually.of_forall fun s ↦ by dsimp only [k]; ring)
  have hk_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ k s := fun s _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC0_nn) (norm_nonneg _)) (hh_nn s)
  have h1q : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq1)
  have hK_bound_int : Integrable (fun p : ℝ × ℝ ↦ C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p)
      (ν.prod ν) := by
    have hrep_m : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ C0 * g_rep p.2 ^ (1 - 1 / (q : ℝ)) * K0 p) (ν.prod ν) :=
      ((stronglyMeasurable_const.mul ((hg_rep_sm.comp_measurable
        measurable_snd).measurable.pow_const _).stronglyMeasurable).aestronglyMeasurable).mul
        hK_int.aestronglyMeasurable
    have hp2 : ∀ᵐ p ∂(ν.prod ν), p.2 ∈ Set.Icc 0 T := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
      exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
    refine (hK_int.const_mul (C0 * B ^ (1 - 1 / (q : ℝ)))).mono'
      (hrep_m.congr (hp2.mono fun p hp ↦ by simp only [hg_eq hp])) ?_
    filter_upwards [hp2] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC0_nn (Real.rpow_nonneg (hg_nn p.2 hp) _))
      (hK0_nn p))]
    change C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p ≤ C0 * B ^ (1 - 1 / (q : ℝ)) * K0 p
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hg_nn p.2 hp) (hg_le_B p.2 hp) h1q) hC0_nn) (hK0_nn p)
  have hgron : ∀ t ∈ Set.Icc 0 T, g t ≤ ∫ s in (0 : ℝ)..t, g s ^ (1 - 1 / (q : ℝ)) * k s := by
    intro t ht
    let ν_t := volume.restrict (Set.Icc 0 t)
    have hνt_le : ν_t ≤ ν := Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl
    have hΦ_int_t : Integrable Φ ((ν_t.prod ν_t).prod μ) :=
      hΦ_int.mono_measure (Measure.prod_mono (Measure.prod_mono hνt_le hνt_le) le_rfl)
    have hω_eq : ∀ᵐ ω ∂μ, ‖x t ω‖ ^ (2 * (q : ℝ)) =
        2 * (q : ℝ) * ∫ us, Φ (us, ω) ∂(ν_t.prod ν_t) := by
      filter_upwards [hDe_ae, hΦ_int_t.prod_left_ae] with ω hω hus_int
      rw [pathwise_ftc_identity hTpos.le (hφ_int ω hω) hq t ht]
      congr 1
      rw [integral_prod _ hus_int, intervalIntegral.integral_of_le ht.1,
        restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)
      have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      dsimp only
      rw [intervalIntegral.integral_of_le hu.1, show Set.Ioc 0 u = Set.Ioc 0 t ∩ Set.Iic u from by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          exact ⟨fun ⟨hs0, hsu⟩ ↦ ⟨⟨hs0, hsu.trans hu.2⟩, hsu⟩, fun ⟨⟨hs0, _⟩, hsu⟩ ↦ ⟨hs0, hsu⟩⟩,
        ← setIntegral_indicator measurableSet_Iic, restrict_Ioc_eq_restrict_Icc]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp only [Φ]
      rw [Set.indicator_apply]
      by_cases hsu : s ≤ u
      · simp only [hsu, Set.mem_Iic, ↓reduceIte]
        rw [hx_rep_eq s hsT ω hω]
        dsimp only [H_T]; rw [ite_eq_left hsT, ite_eq_left huT]
      · simp only [hsu, Set.mem_Iic, ↓reduceIte]
    have hg_eq_int : g t = 2 * (q : ℝ) * ∫ us, ∫ ω, Φ (us, ω) ∂μ ∂(ν_t.prod ν_t) :=
      calc g t = ∫ ω, 2 * (q : ℝ) * ∫ us, Φ (us, ω) ∂(ν_t.prod ν_t) ∂μ :=
            integral_congr_ae hω_eq
        _ = 2 * (q : ℝ) * ∫ ω, ∫ us, Φ (us, ω) ∂(ν_t.prod ν_t) ∂μ := integral_const_mul _ _
        _ = 2 * (q : ℝ) * ∫ us, ∫ ω, Φ (us, ω) ∂μ ∂(ν_t.prod ν_t) := by
            rw [(integral_prod_symm Φ hΦ_int_t).symm.trans (integral_prod Φ hΦ_int_t)]
    have hγ_sub_t : ∀ᵐ p : ℝ × ℝ ∂(ν_t.prod ν_t), p.2 ≤ p.1 → γ (p.1 - p.2) = γ₀ (p.1 - p.2) :=
      ae_mono (Measure.prod_mono hνt_le hνt_le) (mixingCoeff_ae_eq_comp_sub hγ_ae T)
    have hp1_t : ∀ᵐ p : ℝ × ℝ ∂(ν_t.prod ν_t), p.1 ∈ Set.Icc 0 t := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)]
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Eventually.of_forall fun _ ↦ hu
    have hp2_t : ∀ᵐ p : ℝ × ℝ ∂(ν_t.prod ν_t), p.2 ∈ Set.Icc 0 t := by
      rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
      exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
    have hpt_le : ∀ᵐ p : ℝ × ℝ ∂(ν_t.prod ν_t),
        ∫ ω, Φ (p, ω) ∂μ ≤ C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p := by
      filter_upwards [hp1_t, hp2_t, hγ_sub_t] with p hp1 hp2 hγp
      by_cases hsu : p.2 ≤ p.1
      · have hsT : p.2 ∈ Set.Icc 0 T := ⟨hp2.1, hp2.2.trans ht.2⟩
        have huT : p.1 ∈ Set.Icc 0 T := ⟨hp1.1, hp1.2.trans ht.2⟩
        have hΦ_eq_ω : ∀ᵐ ω ∂μ, Φ (p, ω) =
            reInner (polyGDeriv q (x p.2 ω) (f₀ p.2 • U p.2 ω)) (f₀ p.1 • U p.1 ω) :=
          hDe_ae.mono fun ω hω ↦ by
            dsimp only [Φ, H_T]
            rw [ite_eq_left hsu, hx_rep_eq p.2 hsT ω hω, ite_eq_left hsT, ite_eq_left huT]
        rw [integral_congr_ae hΦ_eq_ω]
        refine (integral_reInner_polyGDeriv_le hU hzero hq hp2.1 hsu
          (hx_m p.2 hsT) (hx_mem p.2 hsT) (f₀ p.2) (f₀ p.1)).trans_eq ?_
        dsimp only [γ] at hγp
        dsimp only [C0, K0, γ, g]; rw [ite_eq_left hsu, hγp hsu]; ring
      · simp only [Φ, K0, hsu, ↓reduceIte, integral_zero, mul_zero, le_refl]
    have hKb_t : Integrable (fun p : ℝ × ℝ ↦ C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p)
        (ν_t.prod ν_t) := hK_bound_int.mono_measure (Measure.prod_mono hνt_le hνt_le)
    have hKb_Tt : Integrable (fun p : ℝ × ℝ ↦ C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p)
        (ν.prod ν_t) := hK_bound_int.mono_measure (Measure.prod_mono le_rfl hνt_le)
    have hmono_1 := integral_mono_ae hΦ_int_t.integral_prod_left hKb_t hpt_le
    have hmono_2 : ∫ p, C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p ∂(ν_t.prod ν_t) ≤
        ∫ p, C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p ∂(ν.prod ν_t) := by
      refine integral_mono_measure (Measure.prod_mono hνt_le le_rfl) ?_ hKb_Tt
      have hp2' : ∀ᵐ p ∂(ν.prod ν_t), p.2 ∈ Set.Icc 0 t := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Icc)]
        exact Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
      filter_upwards [hp2'] with p hp
      exact mul_nonneg (mul_nonneg hC0_nn (Real.rpow_nonneg (hg_nn p.2 ⟨hp.1, hp.2.trans ht.2⟩) _))
        (hK0_nn p)
    have hswap : ∫ p, C0 * g p.2 ^ (1 - 1 / (q : ℝ)) * K0 p ∂(ν.prod ν_t) =
        ∫ s, C0 * g s ^ (1 - 1 / (q : ℝ)) * ‖f₀ s‖ * h s ∂ν_t := by
      rw [integral_prod_symm _ hKb_Tt]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have heq_u : (fun u ↦ C0 * g s ^ (1 - 1 / (q : ℝ)) * K0 (u, s)) =
          fun u ↦ (C0 * g s ^ (1 - 1 / (q : ℝ)) * ‖f₀ s‖) *
            (if s ≤ u then ‖f₀ u‖ * γ₀ (u - s) else 0) := funext fun u ↦ by
        dsimp only [K0]; split_ifs <;> ring
      rw [heq_u, integral_const_mul]
    calc g t = 2 * (q : ℝ) * ∫ us, ∫ ω, Φ (us, ω) ∂μ ∂(ν_t.prod ν_t) := hg_eq_int
      _ ≤ 2 * (q : ℝ) * ∫ s, C0 * g s ^ (1 - 1 / (q : ℝ)) * ‖f₀ s‖ * h s ∂ν_t :=
          mul_le_mul_of_nonneg_left (hmono_1.trans (hmono_2.trans_eq hswap)) (by positivity)
      _ = ∫ s, g s ^ (1 - 1 / (q : ℝ)) * k s ∂ν_t := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [k]; ring
      _ = ∫ s in (0 : ℝ)..t, g s ^ (1 - 1 / (q : ℝ)) * k s := by
          rw [intervalIntegral.integral_of_le ht.1, restrict_Ioc_eq_restrict_Icc]
  have hgT := lemma_support_innerProd hTpos.le hq1 hg_meas hg_nn ⟨B, hg_le_B⟩ hk_int hk_nn hgron T
    ⟨hTpos.le, le_rfl⟩
  have hk_sum : (1 / (q : ℝ)) * ∫ s in (0 : ℝ)..T, k s ≤
      4 * ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
        ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
    rw [show k = fun s ↦ (2 * (q : ℝ) * C0) * (‖f₀ s‖ * h s) from funext fun s ↦ by
        dsimp only [k]; ring, intervalIntegral.integral_const_mul]
    calc (1 / (q : ℝ)) * ((2 * (q : ℝ) * C0) * ∫ s in (0 : ℝ)..T, ‖f₀ s‖ * h s)
        = (2 * C0) * ∫ s in (0 : ℝ)..T, ‖f₀ s‖ * h s := by
          field_simp [show (q : ℝ) ≠ 0 by linarith]
      _ ≤ (2 * C0) * (Γ * ∫ t in (0 : ℝ)..T, ‖f₀ t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfh_bound (mul_nonneg (by positivity) hC0_nn)
      _ = 4 * ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
            ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by dsimp only [C0]; rw [← hf_sq_eq]; ring
  have hrhs_nn : 0 ≤ (2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (contMomentBound_nonneg μ U (2 * q))) hΓ_nn)
      (intervalIntegral.integral_nonneg hTpos.le fun _ _ ↦ sq_nonneg _)
  have hpow_le : g T ≤ (4 * ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
      ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) ^ (q : ℝ) :=
    hgT.trans (Real.rpow_le_rpow (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hTpos.le fun s hs ↦ hk_nn s ⟨hs.1, hs.2.trans le_rfl⟩))
      hk_sum (by linarith))
  rw [show (fun ω ↦ ∫ t in (0 : ℝ)..T, f t • U t ω) = x T from
      funext (hf_int_eq T ⟨hTpos.le, le_rfl⟩),
    eLpNorm_toReal_eq_integral_rpow hq (hx_mem T ⟨hTpos.le, le_rfl⟩)]
  calc (g T) ^ ((2 * (q : ℝ))⁻¹)
      ≤ ((4 * ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
            ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) ^ (q : ℝ)) ^ ((2 * (q : ℝ))⁻¹) :=
          Real.rpow_le_rpow (hg_nn T ⟨hTpos.le, le_rfl⟩) hpow_le (by positivity)
    _ = (4 * ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
            ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (mul_nonneg (by positivity) hrhs_nn),
            show (q : ℝ) * (2 * (q : ℝ))⁻¹ = 1 / 2 by field_simp [show (q : ℝ) ≠ 0 by linarith]]
    _ = 2 * Real.sqrt ((2 * (q : ℝ) - 1) * contMomentBound μ U (2 * q) * Γ *
            ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hrhs_nn,
            show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
              rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by positivity)]]

/-- Corollary 2 (`arXiv:2504.00217v2`, Section 4): applying `lemma_integral` to the piecewise
constant continuous-time embedding `stepProcess Y` and piecewise constant weight `w (⌊t⌋₊)` on
`[0, M]` recovers `theorem_L_mixing_sum`. -/
theorem lemma_integral_stepProcess_bound {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hzero : ∀ k : ℕ, ∫ ω, Y k ω ∂μ = 0)
    (w : ℕ → ℂ) (M : ℕ) {q : ℝ≥0} (hq : 1 ≤ q) :
    (eLpNorm (fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        mixingSum μ 𝒢 Y (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2) := by
  have := FiniteDimensional.completeSpace ℂ E
  let w_step : ℝ → ℂ := fun t ↦ w (Int.toNat ⌊t⌋)
  have hfl : Measurable (fun t : ℝ ↦ Int.toNat ⌊t⌋) :=
    Monotone.measurable fun _ _ h ↦ Int.toNat_le_toNat (Int.floor_mono h)
  have hw_sm : StronglyMeasurable w_step :=
    ((measurable_from_nat.comp hfl) : Measurable w_step).stronglyMeasurable
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hw_mem : MemLp w_step 2 (volume.restrict (Set.Icc 0 (M : ℝ))) :=
    MemLp.of_bound hw_sm.aestronglyMeasurable (∑ k ∈ Finset.range (M + 1), ‖w k‖)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        Finset.single_le_sum (f := fun k : ℕ ↦ ‖w k‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            have hle := Int.toNat_le_toNat (Int.floor_mono ht.2)
            rw [Int.floor_natCast, Int.toNat_natCast] at hle
            exact hle))))
  have hU_mix : IsContinuousLMixing μ (stepPast ℱ) (stepFuture 𝒢) (stepProcess Y) :=
    isContinuousLMixing_stepProcess_iff.mpr hY
  have hU_zero : ∀ t : ℝ, 0 ≤ t → ∫ ω, stepProcess Y t ω ∂μ = 0 := fun t _ ↦ by
    simpa only [stepProcess_def] using hzero (Int.toNat ⌊t⌋)
  have hle := lemma_integral hU_mix hU_zero (isProgStronglyMeasurable_stepProcess hY)
    (Nat.cast_nonneg M) hw_mem hq
  have hsum_eq : (fun ω ↦ ∫ t in (0 : ℝ)..(M : ℝ), w_step t • stepProcess Y t ω) =
      fun ω ↦ ∑ k ∈ Finset.range M, w k • Y k ω := funext fun ω ↦ by
    simpa only [w_step, stepProcess_def] using intervalIntegral_step (fun k ↦ w k • Y k ω) M
  have hnorm_eq : ∫ t in (0 : ℝ)..(M : ℝ), ‖w_step t‖ ^ 2 = ∑ k ∈ Finset.range M, ‖w k‖ ^ 2 := by
    simpa only [w_step] using intervalIntegral_step (fun k ↦ ‖w k‖ ^ 2) M
  rw [hsum_eq, hnorm_eq, contMomentBound_stepProcess] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  have hmix := (contMixingSum_stepProcess_bounds hY (one_le_two_mul_nnreal hq)).2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  calc (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
        contMixingSum μ (stepFuture 𝒢) (stepProcess Y) (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2
      ≤ (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
          (2 * mixingSum μ 𝒢 Y (2 * q)) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2 := by
        gcongr
        · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        · exact mul_nonneg (by linarith) (momentBound_nonneg μ Y (2 * q))
    _ = 2 * (2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) *
          mixingSum μ 𝒢 Y (2 * q) * ∑ k ∈ Finset.range M, ‖w k‖ ^ 2 := by ring

end MainTheorem

end Papers.arxiv_2504_00217
