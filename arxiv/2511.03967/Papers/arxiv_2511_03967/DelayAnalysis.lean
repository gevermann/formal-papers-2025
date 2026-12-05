module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.LordenOvershoot
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Detection-Delay Analysis of min-SCUSUM and Single-Stream SCUSUM

This module formalizes Appendix A's single-channel stopping-time bounds and Theorem 2 (the
asymptotic Lorden detection-delay analysis of `min-SCUSUM` and single-stream `SCUSUM`) from
Sections III-C, V-C, and Appendix A of Chen, Moushegian, Tarokh, and Banerjee
(`arXiv:2511.03967v1`), proved under standard Lean axioms.

In `arXiv:2511.03967v1`, equation `(41)` and the unnumbered
display right after it misprint `\mathbb{E}_j[(U_j^+)^2]` as `\mathbb{E}_j[U_j^+]^2`, while
the resulting expectation bound `(42)` prints the true second moment
`\mathbb{E}_j[(U_j^+)^2]`. We formalize the true Lorden excess-over-the-boundary bound with the
integrable positive-part second moment `(max (scoreDiff f g j (X j 0 ω)) 0) ^ 2`.

## Main declarations

- `Papers.arxiv_2511_03967.scusumRandomWalk`,
  `Papers.arxiv_2511_03967.ofReal_exp_le_lintegral_channelStoppingTime_postChange_of_ne`,
  `Papers.arxiv_2511_03967.exp_le_toReal_lintegral_channelStoppingTime_postChange_of_ne`,
  `Papers.arxiv_2511_03967.lintegral_channelStoppingTime_postChange_self_ne_top`,
  `Papers.arxiv_2511_03967.ae_channelStoppingTime_postChange_self_ne_top`,
  `Papers.arxiv_2511_03967.integral_overshoot_channelStoppingTime_postChange_self_le`,
  `Papers.arxiv_2511_03967.integral_untopA_channelStoppingTime_postChange_self_le`: Appendix A
  off-target ARL lower bound and Lorden on-target overshoot and expected stopping-time bounds.
- `Papers.arxiv_2511_03967.lordenDelay_minScusumStoppingTime_eq`,
  `Papers.arxiv_2511_03967.integral_untopA_minScusumStoppingTime_le_channelStoppingTime`,
  `Papers.arxiv_2511_03967.integral_untopA_minScusumStoppingTime_le`,
  `Papers.arxiv_2511_03967.tendsto_integral_channelStoppingTime_div`,
  `Papers.arxiv_2511_03967.tendsto_integral_minScusumStoppingTime_div`,
  `Papers.arxiv_2511_03967.tendsto_lordenDelay_div`,
  `Papers.arxiv_2511_03967.tendsto_lordenDelay_log_div`,
  `Papers.arxiv_2511_03967.tendsto_lordenDelay_scusum_abs_log_div`: Lorden worst-case delay
  reduction to `ν = 0`, single-channel upper bound, and asymptotic first-order optimality as
  `b → ∞` and as `α → 0⁺` for multi-stream `min-SCUSUM` and single-stream `SCUSUM`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

private lemma ofReal_untopA_eq_toENNReal {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma integral_untopA_eq_toReal_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hm : Measurable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  have hlint : ∫⁻ ω, ENNReal.ofReal (((τ ω).untopA : ℕ) : ℝ) ∂P =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := lintegral_congr_ae
    ((hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin).mono fun _ ↦
      ofReal_untopA_eq_toENNReal)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hm.stronglyMeasurable.aestronglyMeasurable, hlint]

/-! ### Channel-wise random walk, off-target lower bound, and Lorden self-delay bounds -/

section AppendixABounds
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}

/-- The channel-wise SCUSUM random walk `V_j(n) = ∑_{k=0}^{n-1} Y_j(X_{j, k})` starting at
`V_j(0) = 0`. -/
noncomputable def scusumRandomWalk (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (j : ι) (n : ℕ) (ω : Ω) : ℝ :=
  partialSumProcess (channelIncrement f g lam X j) n ω

/-- Definitional bridge from `scusumRandomWalk` to `ProbabilityTheory.partialSumProcess`. -/
theorem scusumRandomWalk_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (j : ι) :
    scusumRandomWalk f g lam X j = partialSumProcess (channelIncrement f g lam X j) := by rfl

/-- Pointwise evaluation of `scusumRandomWalk`. -/
theorem scusumRandomWalk_apply (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (j : ι) (n : ℕ) (ω : Ω) :
    scusumRandomWalk f g lam X j n ω =
      partialSumProcess (channelIncrement f g lam X j) n ω := by rfl

/-- At horizon `0`, `scusumRandomWalk` vanishes identically. -/
@[simp] theorem scusumRandomWalk_zero (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (j : ι) (ω : Ω) :
    scusumRandomWalk f g lam X j 0 ω = 0 := by
  simp [scusumRandomWalk_apply]

/-- One-step recursion `V_j(n + 1) = V_j(n) + Y_j(X_{j, n})` for `scusumRandomWalk`. -/
@[simp] theorem scusumRandomWalk_succ (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (j : ι) (n : ℕ) (ω : Ω) :
    scusumRandomWalk f g lam X j (n + 1) ω =
      scusumRandomWalk f g lam X j n ω + channelIncrement f g lam X j n ω := by
  simp [scusumRandomWalk_apply]

/-- For every threshold `b : ℝ`, `channelStoppingTime` coincides with
`ProbabilityTheory.cusumPosStoppingTime (channelIncrement f g lam X i) b`. -/
theorem channelStoppingTime_eq_cusumPosStoppingTime (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) :
    channelStoppingTime f g lam X i b =
      ProbabilityTheory.cusumPosStoppingTime (channelIncrement f g lam X i) b := by
  ext ω
  rw [channelStoppingTime_def, ProbabilityTheory.cusumPosStoppingTime_def, ← channelScusum_def]

/-- When `b ≤ 0`, `channelStoppingTime f g lam X i b ω` stops immediately at step `1`. -/
theorem channelStoppingTime_eq_one_of_nonpos (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {b : ℝ} (hb : b ≤ 0)
    (ω : Ω) : channelStoppingTime f g lam X i b ω = 1 := by
  refine le_antisymm ?_ (one_le_channelStoppingTime f g lam X i b ω)
  exact channelStoppingTime_le_iff.mpr
    ⟨1, le_rfl, le_rfl, hb.trans (channelScusum_nonneg f g lam X i 1 ω)⟩

private lemma channelIncrement_eq_comp {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ι → ℝ} {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {j : ι} :
    channelIncrement f g lam X j = fun t ↦ scusumIncrement f g lam j ∘ X j t := by
  ext t ω; exact channelIncrement_apply f g lam X j t ω

private lemma integrable_posPart_sq_channelIncrement_postChange_self
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_cp : ℕ → ι → Measure Ω}
    {j : ι} (hlam : 0 < lam j)
    (hsq : Integrable (fun ω ↦ (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp j)) :
    Integrable (fun ω ↦ (max (channelIncrement f g lam X j 0 ω) 0) ^ 2)
      (postChangeMeasure P_cp j) := by
  have heq : (fun ω ↦ (max (channelIncrement f g lam X j 0 ω) 0) ^ 2) =
      fun ω ↦ (lam j) ^ 2 * (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 := by
    ext ω
    have hmax : max (lam j * scoreDiff f g j (X j 0 ω)) 0 =
        lam j * max (scoreDiff f g j (X j 0 ω)) 0 := by
      rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]
    simp only [channelIncrement_apply, scusumIncrement_apply]
    rw [hmax, mul_pow]
  rw [heq]; exact hsq.const_mul ((lam j) ^ 2)

section WithFamily
variable [Fintype ι] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
  {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

/-- Off-target lower bound (`eq:E_j_sigma_i`): when channel `j ≠ i` experiences the change at
`ν = 0` and `E_∞[exp(Y_i(X_{i, 0}))] ≤ 1`, the expected stopping time of channel `i` satisfies
`exp b ≤ E_j[T_i(b)]` for every `0 ≤ b`. -/
theorem ofReal_exp_le_lintegral_channelStoppingTime_postChange_of_ne
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j) {b : ℝ} (hb : 0 ≤ b)
    (hexp_int : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hexp_le : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) :
    ENNReal.ofReal (Real.exp b) ≤
      ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂(postChangeMeasure P_cp j) := by
  have := hM.prob_postChange j
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [Real.exp_zero, ENNReal.ofReal_one]
    calc (1 : ℝ≥0∞)
        = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂(postChangeMeasure P_cp j) := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i 0 ω)
            ∂(postChangeMeasure P_cp j) :=
          lintegral_mono fun ω ↦
            le_trans ENat.toENNReal_one.symm.le
              (ENat.toENNReal_mono (one_le_channelStoppingTime f g lam X i 0 ω))
  · let Pj := postChangeMeasure P_cp j
    let Z : ℕ → Ω → ℝ := fun n ↦ scusumIncrement f g lam i ∘ X i n
    have hZ_eq : channelIncrement f g lam X i = Z := channelIncrement_eq_comp
    have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦
      (measurable_scusumIncrement f g lam i).comp (hM.measurable_obs i n)
    let ℱ := prefixFiltration Z hZ_meas
    have hZ_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n) := fun n ↦
      (measurable_prefixFiltration_succ Z hZ_meas n).stronglyMeasurable
    have hX_id : ∀ n, IdentDistrib (X i n) (X i 0) Pj P_inf := fun n ↦
      ⟨(hM.measurable_obs i n).aemeasurable, (hM.measurable_obs i 0).aemeasurable,
        (hM.map_postChange_of_ne hij n).trans (hM.map_inf i 0).symm⟩
    have hexp_id : ∀ n, IdentDistrib (fun ω ↦ Real.exp (Z n ω))
        (fun ω ↦ Real.exp (Z 0 ω)) Pj P_inf := fun n ↦
      (hX_id n).comp (Real.continuous_exp.measurable.comp (measurable_scusumIncrement f g lam i))
    have hexp_int' : Integrable (fun ω ↦ Real.exp (Z 0 ω)) P_inf := by
      simpa only [Z, Function.comp_apply, ← channelIncrement_apply] using hexp_int
    have hZ_exp_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) Pj := fun n ↦
      (hexp_id n).symm.integrable_snd hexp_int'
    have hindepZ : iIndepFun Z Pj :=
      (hM.iIndepFun_channel_postChange j i).comp (fun _ ↦ scusumIncrement f g lam i)
        (fun _ ↦ measurable_scusumIncrement f g lam i)
    have hZ_cond : ∀ n, Pj[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[Pj] 1 := fun n ↦ by
      filter_upwards [condExp_comp_of_indep hZ_sm (hindepZ.indep_prefixFiltration hZ_meas)
        Real.exp Real.continuous_exp.measurable n] with ω hω
      rw [hω, (hexp_id n).integral_eq, Pi.one_apply]
      simpa only [Z, Function.comp_apply, ← channelIncrement_apply] using hexp_le
    rw [channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb_pos, hZ_eq]
    exact ofReal_exp_le_lintegral_cusumStoppingTime hb_pos hZ_sm hZ_exp_int hZ_cond

/-- Real-valued off-target ARL lower bound (`eq:E_j_sigma_i`) when `E_j[T_i(b)] < ∞`. -/
theorem exp_le_toReal_lintegral_channelStoppingTime_postChange_of_ne
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j) {b : ℝ} (hb : 0 ≤ b)
    (hexp_int : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hexp_le : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1)
    (hfin : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω)
      ∂(postChangeMeasure P_cp j) ≠ ⊤) :
    Real.exp b ≤ (∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω)
      ∂(postChangeMeasure P_cp j)).toReal := by
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos b).le] using ENNReal.toReal_mono hfin
    (ofReal_exp_le_lintegral_channelStoppingTime_postChange_of_ne
      hM hij hb hexp_int hexp_le)

/-- Bochner-integral form of the off-target ARL lower bound (`eq:E_j_sigma_i`) when
`E_j[T_i(b)] < ∞`. -/
theorem exp_le_integral_untopA_channelStoppingTime_postChange_of_ne
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j) {b : ℝ} (hb : 0 ≤ b)
    (hexp_int : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hexp_le : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1)
    (hfin : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω)
      ∂(postChangeMeasure P_cp j) ≠ ⊤) :
    Real.exp b ≤ ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)
      ∂(postChangeMeasure P_cp j) := by
  rw [integral_untopA_eq_toReal_lintegral
    (isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i b) hfin]
  exact exp_le_toReal_lintegral_channelStoppingTime_postChange_of_ne
    hM hij hb hexp_int hexp_le hfin

private lemma measurable_channelIncrement
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (j : ι) :
    ∀ k, Measurable (channelIncrement f g lam X j k) := fun k ↦ by
  rw [channelIncrement_eq_comp]
  exact (measurable_scusumIncrement f g lam j).comp (hM.measurable_obs j k)

private lemma iIndepFun_channelIncrement_postChange
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (i j : ι) :
    iIndepFun (channelIncrement f g lam X j) (postChangeMeasure P_cp i) := by
  rw [channelIncrement_eq_comp]
  exact (hM.iIndepFun_channel_postChange i j).comp (fun _ ↦ scusumIncrement f g lam j)
    (fun _ ↦ measurable_scusumIncrement f g lam j)

private lemma identDistrib_channelIncrement_postChange
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (i j : ι) :
    ∀ k, IdentDistrib (channelIncrement f g lam X j k)
      (channelIncrement f g lam X j 0) (postChangeMeasure P_cp i) (postChangeMeasure P_cp i) :=
  fun k ↦ by
    rw [channelIncrement_eq_comp]
    exact (hM.identDistrib_channel_postChange i j k).comp (measurable_scusumIncrement f g lam j)

/-- Under Hyvärinen regularity and positive post-change drift on channel `j`, `T_j(b)` has
finite post-change expectation under `postChangeMeasure P_cp j` for every `b : ℝ`. -/
theorem lintegral_channelStoppingTime_postChange_self_ne_top
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j)) (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X j b ω)
      ∂(postChangeMeasure P_cp j) ≠ ⊤ := by
  have := hM.prob_postChange j
  rw [channelStoppingTime_eq_cusumPosStoppingTime]
  exact lintegral_cusumPosStoppingTime_ne_top (measurable_channelIncrement hM lam j)
    (iIndepFun_channelIncrement_postChange hM lam j j)
    (identDistrib_channelIncrement_postChange hM lam j j)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0) b

/-- Under Hyvärinen regularity and positive post-change drift on channel `j`, `T_j(b)` is
almost surely finite under `postChangeMeasure P_cp j` for every `b : ℝ`. -/
theorem ae_channelStoppingTime_postChange_self_ne_top
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j)) (b : ℝ) :
    ∀ᵐ ω ∂(postChangeMeasure P_cp j), channelStoppingTime f g lam X j b ω ≠ ⊤ :=
  (isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs j
    b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_channelStoppingTime_postChange_self_ne_top hM hgf hgg hlam hDF b)

/-- Under Hyvärinen regularity and positive post-change drift on channel `j`, `(T_j(b)).untopA`
is integrable under `postChangeMeasure P_cp j` for every `b : ℝ`. -/
theorem integrable_untopA_channelStoppingTime_postChange_self
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j)) (b : ℝ) :
    Integrable (fun ω ↦ (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ))
      (postChangeMeasure P_cp j) := by
  have := hM.prob_postChange j
  simp_rw [channelStoppingTime_eq_cusumPosStoppingTime]
  exact integrable_untopA_cusumPosStoppingTime (measurable_channelIncrement hM lam j)
    (iIndepFun_channelIncrement_postChange hM lam j j)
    (identDistrib_channelIncrement_postChange hM lam j j)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0) b

/-- **Lorden's overshoot bound for `scusumRandomWalk`** (repaired `eq:lorder_excess_bound`):
for `0 ≤ b`, under finite positive-part second moment of `U_j(X_{j, 0})`, the expected overshoot
`E_j[V_j(T_j(b)) - b]` is bounded by
`E_j[(λ_j * max (U_j(X_{j, 0})) 0)^2] / (λ_j * D_F(g_j ‖ f_j))`. -/
theorem integral_overshoot_channelStoppingTime_postChange_self_le
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j))
    (hsq : Integrable (fun ω ↦ (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp j)) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (stoppedValue (scusumRandomWalk f g lam X j)
        (channelStoppingTime f g lam X j b) ω - b) ∂(postChangeMeasure P_cp j) ≤
      (∫ ω, (lam j * max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
        (lam j * InformationTheory.fisherDivergence (g j) (f j)) := by
  have := hM.prob_postChange j
  have hover := integral_overshoot_cusumPosStoppingTime_le (measurable_channelIncrement hM lam j)
    (iIndepFun_channelIncrement_postChange hM lam j j)
    (identDistrib_channelIncrement_postChange hM lam j j)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0)
    (integrable_posPart_sq_channelIncrement_postChange_self hlam hsq) hb
  have hdrift : ∫ ω, channelIncrement f g lam X j 0 ω ∂(postChangeMeasure P_cp j) =
      lam j * InformationTheory.fisherDivergence (g j) (f j) :=
    integral_channelIncrement_postChange_self hM lam hgf hgg 0
  have hnum : (fun ω ↦ (max (channelIncrement f g lam X j 0 ω) 0) ^ 2) =
      fun ω ↦ (lam j * max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 := by
    ext ω; simp only [channelIncrement_apply, scusumIncrement_apply]
    rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]
  rw [scusumRandomWalk_def, channelStoppingTime_eq_cusumPosStoppingTime]
  rwa [hdrift, hnum] at hover

/-- **Lorden's single-channel post-change delay upper bound** (`eq:E_j_sigma_j`): for `0 ≤ b`,
`E_j[T_j(b)] ≤ b / (λ_j * D_F(g_j ‖ f_j)) + E_j[(U_j(X_{j, 0})^+)^2] / D_F(g_j ‖ f_j)^2`. -/
theorem integral_untopA_channelStoppingTime_postChange_self_le
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j))
    (hsq : Integrable (fun ω ↦ (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp j)) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp j) ≤
      b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j)) ^ 2 := by
  have := hM.prob_postChange j
  have hle := integral_untopA_cusumPosStoppingTime_le (measurable_channelIncrement hM lam j)
    (iIndepFun_channelIncrement_postChange hM lam j j)
    (identDistrib_channelIncrement_postChange hM lam j j)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0)
    (integrable_posPart_sq_channelIncrement_postChange_self hlam hsq) hb
  have hdrift : ∫ ω, channelIncrement f g lam X j 0 ω ∂(postChangeMeasure P_cp j) =
      lam j * InformationTheory.fisherDivergence (g j) (f j) :=
    integral_channelIncrement_postChange_self hM lam hgf hgg 0
  have hnum : ∫ ω, (max (channelIncrement f g lam X j 0 ω) 0) ^ 2 ∂(postChangeMeasure P_cp j) =
      (lam j) ^ 2 *
        ∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hmax : max (lam j * scoreDiff f g j (X j 0 ω)) 0 =
        lam j * max (scoreDiff f g j (X j 0 ω)) 0 := by
      rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]
    simp only [channelIncrement_apply, scusumIncrement_apply]
    rw [hmax, mul_pow]
  rw [hdrift, hnum, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hlam.ne')] at hle
  simpa only [channelStoppingTime_eq_cusumPosStoppingTime] using hle

/-- **`L¹`-only linear upper bound on `E_j[T_j(b)]`**: without finite second moments, there
exist `c₁ > 0` and `c₀` such that `E_j[T_j(b)] ≤ c₁ * b + c₀` for all `0 ≤ b`. -/
theorem exists_linear_bound_integral_untopA_channelStoppingTime_postChange_self
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j)) :
    ∃ c₁ c₀ : ℝ, 0 < c₁ ∧ ∀ {b : ℝ}, 0 ≤ b →
      ∫ ω, (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp j) ≤ c₁ * b + c₀ := by
  have := hM.prob_postChange j
  obtain ⟨c₁, c₀, hc₁, hbdd⟩ := exists_linear_bound_integral_untopA_cusumPosStoppingTime
    (measurable_channelIncrement hM lam j) (iIndepFun_channelIncrement_postChange hM lam j j)
    (identDistrib_channelIncrement_postChange hM lam j j)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0)
  refine ⟨c₁, c₀, hc₁, fun {b} hb ↦ ?_⟩
  rw [channelStoppingTime_eq_cusumPosStoppingTime]; exact hbdd hb

end WithFamily
end AppendixABounds

/-! ### Theorem 2: Lorden worst-case delay and asymptotic optimality -/

section DelayAnalysis

private lemma channelScusum_shift_le {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (ν : ℕ) (k : ι) :
    ∀ (t : ℕ) (ω : Ω),
      channelScusum f g lam (fun c s ω' ↦ X c (ν + s) ω') k t ω ≤
        channelScusum f g lam X k (ν + t) ω
  | 0, ω => by simpa only [channelScusum_zero, Nat.add_zero] using
      channelScusum_nonneg f g lam X k ν ω
  | t + 1, ω => by
      have ih := channelScusum_shift_le f g lam X ν k t ω
      have hinc : channelIncrement f g lam (fun c s ω' ↦ X c (ν + s) ω') k t ω =
          channelIncrement f g lam X k (ν + t) ω := by simp
      rw [channelScusum_succ, ← Nat.add_assoc, channelScusum_succ, hinc]
      exact max_le_max (add_le_add_left ih _) le_rfl

private lemma minScusumStoppingTime_le_add_shift {ι Ω : Type*} [Finite ι] [Nonempty ι] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ν : ℕ) (ω : Ω) :
    minScusumStoppingTime f g lam X b ω ≤
      (ν : WithTop ℕ) + minScusumStoppingTime f g lam (fun c s ω' ↦ X c (ν + s) ω') b ω := by
  let X' := fun c s ω' ↦ X c (ν + s) ω'
  change minScusumStoppingTime f g lam X b ω ≤
    (ν : WithTop ℕ) + minScusumStoppingTime f g lam X' b ω
  rcases eq_or_ne (minScusumStoppingTime f g lam X' b ω) ⊤ with htop | hne
  · rw [htop, WithTop.add_top]; exact le_top
  · obtain ⟨k, _, hbk⟩ := exists_channel_achieving_minScusumStoppingTime hne
    have h1 : (1 : WithTop ℕ) ≤ minScusumStoppingTime f g lam X' b ω :=
      one_le_minScusumStoppingTime f g lam X' b ω
    lift minScusumStoppingTime f g lam X' b ω to ℕ using hne with t ht
    have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp (ht ▸ h1)
    have hzt : b ≤ channelScusum f g lam X' k t ω := by
      change b ≤ channelScusum f g lam X' k (minScusumStoppingTime f g lam X' b ω).untopA ω at hbk
      rwa [← ht] at hbk
    have hdom : b ≤ channelScusum f g lam X k (ν + t) ω :=
      hzt.trans (channelScusum_shift_le f g lam X ν k t ω)
    have hTk : channelStoppingTime f g lam X k b ω ≤ ((ν + t : ℕ) : WithTop ℕ) :=
      channelStoppingTime_le_iff.mpr ⟨ν + t, le_trans ht1 (Nat.le_add_left t ν), le_rfl, hdom⟩
    exact (minScusumStoppingTime_le_channelStoppingTime f g lam X k b ω).trans
      (hTk.trans_eq (Nat.cast_add ν t))

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {m : ℕ}
  {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
  {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

/-- Under Hyvärinen regularity and positive post-change drift on channel `i`,
`minScusumStoppingTime` has finite expectation under `postChangeMeasure P_cp i` for every
`b : ℝ`. -/
theorem lintegral_minScusumStoppingTime_postChange_ne_top
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω)
      ∂(postChangeMeasure P_cp i) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (lintegral_channelStoppingTime_postChange_self_ne_top hM hgf hgg hlam hDF b)
    (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω))

/-- Under Hyvärinen regularity and positive post-change drift on channel `i`,
`minScusumStoppingTime` is almost surely finite under `postChangeMeasure P_cp i`. -/
theorem ae_minScusumStoppingTime_postChange_ne_top
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    ∀ᵐ ω ∂(postChangeMeasure P_cp i), minScusumStoppingTime f g lam X b ω ≠ ⊤ :=
  (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs
    b).ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b)

/-- Under Hyvärinen regularity and positive post-change drift on channel `i`, `(T(b)).untopA`
is integrable under `postChangeMeasure P_cp i` for every `b : ℝ`. -/
theorem integrable_untopA_minScusumStoppingTime_postChange
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    Integrable (fun ω ↦ (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ))
      (postChangeMeasure P_cp i) := by
  have hT := isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b
  have hfin := lintegral_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b
  have hm : Measurable (fun ω ↦ (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hT.measurable'
  have hlint : ∫⁻ ω, ENNReal.ofReal (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)
      ∂(postChangeMeasure P_cp i) =
      ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω)
        ∂(postChangeMeasure P_cp i) :=
    lintegral_congr_ae
      ((ae_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b).mono
        fun _ ↦ ofReal_untopA_eq_toENNReal)
  refine ⟨hm.stronglyMeasurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
  rw [hlint]
  exact lt_top_iff_ne_top.mpr hfin

private lemma channelScusum_eq_comp_canonicalObs {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) :
    ∀ (n : ℕ) (ω : Ω),
      channelScusum f g lam X i n ω = channelScusum f g lam canonicalObs i n (fun t k ↦ X k t ω)
  | 0, _ => by simp only [channelScusum_zero]
  | n + 1, ω => by
      rw [channelScusum_succ, channelScusum_succ,
        channelScusum_eq_comp_canonicalObs f g lam X i n ω]
      simp only [channelIncrement_apply, scusumIncrement_apply, canonicalObs_apply]

private lemma minScusumStoppingTime_eq_comp_canonicalObs {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    minScusumStoppingTime f g lam X b =
      (minScusumStoppingTime f g lam canonicalObs b) ∘ (fun ω t k ↦ X k t ω) := by
  ext ω
  simp only [Function.comp_apply, minScusumStoppingTime_def, channelStoppingTime_def]
  refine iInf_congr fun i ↦ congrArg sInf (congrArg (Nat.cast '' ·) ?_)
  ext n; exact and_congr_right fun _ ↦ by rw [channelScusum_eq_comp_canonicalObs]

/-- **Lorden delay reduction (`𝒥_i[T(b)] = E_i[T(b)]`)**: for every `b : ℝ`, the supremum over
all change-point times `ν` and pre-change histories in `lordenDelay` of `minScusumStoppingTime`
is attained at `ν = 0` and equals `∫⁻ ω, ENat.toENNReal (T(b) ω) ∂(postChangeMeasure P_cp i)`. -/
theorem lordenDelay_minScusumStoppingTime_eq (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    lordenDelay X hM.measurable_obs P_cp i (minScusumStoppingTime f g lam X b) =
      ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω)
        ∂(postChangeMeasure P_cp i) := by
  have : Nonempty ι := ⟨i⟩
  have := hM.prob_postChange i
  let T := minScusumStoppingTime f g lam X b
  have hT_stop : IsStoppingTime (obsFiltration X hM.measurable_obs) T :=
    isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b
  have hT_fin_lint := lintegral_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b
  have hT_ae_fin := ae_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b
  have hT_int_post :=
    integrable_untopA_minScusumStoppingTime_postChange hM hgf hgg hlam hDF b
  let Ω₀ := ℕ → ι → EuclideanSpace ℝ (Fin m)
  let canonicalT : Ω₀ → WithTop ℕ := minScusumStoppingTime f g lam canonicalObs b
  have hcan_obs_meas : ∀ (k : ι) (t : ℕ), Measurable (canonicalObs (m := m) k t) := fun k t ↦ by
    rw [canonicalObs_def]; exact (measurable_pi_apply k).comp (measurable_pi_apply t)
  have hcanT_meas : Measurable canonicalT :=
    (isStoppingTime_minScusumStoppingTime f g lam canonicalObs hcan_obs_meas b).measurable'
  let ψ_real : Ω₀ → ℝ := fun u ↦ ((canonicalT u).untopA : ℝ)
  have hψ_real_meas : Measurable ψ_real :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hcanT_meas
  let ψ_enn : Ω₀ → ℝ≥0∞ := fun u ↦ ENat.toENNReal (canonicalT u)
  have hψ_enn_meas : Measurable ψ_enn :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hcanT_meas
  have hT_eq : T = canonicalT ∘ (fun ω t k ↦ X k t ω) :=
    minScusumStoppingTime_eq_comp_canonicalObs f g lam X b
  have hofReal_T : ENNReal.ofReal (∫ ω, ((T ω).untopA : ℝ) ∂(postChangeMeasure P_cp i)) =
      ∫⁻ ω, ENat.toENNReal (T ω) ∂(postChangeMeasure P_cp i) := by
    rw [ofReal_integral_eq_lintegral_ofReal hT_int_post
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact lintegral_congr_ae (hT_ae_fin.mono fun _ ↦ ofReal_untopA_eq_toENNReal)
  rw [lordenDelay_def]
  refine le_antisymm (iSup_le fun ν ↦ ?_) ?_
  · have := hM.prob_cp ν i
    let μ := P_cp ν i
    let ℱ := obsFiltration X hM.measurable_obs
    let A : Set Ω := {ω | (ν : WithTop ℕ) < T ω}
    let Y_traj : Ω → Ω₀ := fun ω (t : ℕ) (k : ι) ↦ X k (ν + t) ω
    have hY_meas : Measurable Y_traj :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun k ↦ hM.measurable_obs k (ν + t)
    let T_shift := minScusumStoppingTime f g lam (fun c s ω' ↦ X c (ν + s) ω') b
    have hT_shift_eq : T_shift = canonicalT ∘ Y_traj :=
      minScusumStoppingTime_eq_comp_canonicalObs f g lam (fun c s ω' ↦ X c (ν + s) ω') b
    have hT_shift_meas : Measurable T_shift := by
      rw [hT_shift_eq]; exact hcanT_meas.comp hY_meas
    let g_shift : Ω → ℝ := fun ω ↦ ((T_shift ω).untopA : ℝ)
    have h_ident := hM.identDistrib_shiftedTrajectory_postChange ν i
    have h_enn_id : IdentDistrib (fun ω ↦ ENat.toENNReal (T_shift ω))
        (fun ω ↦ ENat.toENNReal (T ω)) μ (postChangeMeasure P_cp i) := by
      have h1 : (fun ω ↦ ENat.toENNReal (T_shift ω)) = ψ_enn ∘ Y_traj := by
        ext ω; simp only [ψ_enn, Function.comp_apply, hT_shift_eq]
      have h2 : (fun ω ↦ ENat.toENNReal (T ω)) = ψ_enn ∘ (fun ω t k ↦ X k t ω) := by
        ext ω; simp only [ψ_enn, Function.comp_apply, hT_eq]
      rw [h1, h2]
      exact h_ident.comp hψ_enn_meas
    have h_shift_fin_lint : ∫⁻ ω, ENat.toENNReal (T_shift ω) ∂μ ≠ ⊤ := by
      rw [h_enn_id.lintegral_eq]; exact hT_fin_lint
    have hT_shift_ae_fin : ∀ᵐ ω ∂μ, T_shift ω ≠ ⊤ := by
      have hm_enn : Measurable (fun ω ↦ ENat.toENNReal (T_shift ω)) :=
        (measurable_of_countable _).comp hT_shift_meas
      filter_upwards [ae_lt_top hm_enn h_shift_fin_lint] with ω hω htop
      exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)
    have hT_le_shift : ∀ ω, T ω ≤ (ν : WithTop ℕ) + T_shift ω :=
      minScusumStoppingTime_le_add_shift f g lam X b ν
    have hA_fin : ∫⁻ ω in A, ENat.toENNReal (T ω) ∂μ ≠ ⊤ := by
      have hmono : ∫⁻ ω in A, ENat.toENNReal (T ω) ∂μ ≤
          (ν : ℝ≥0∞) + ∫⁻ ω, ENat.toENNReal (T_shift ω) ∂μ := by
        calc ∫⁻ ω in A, ENat.toENNReal (T ω) ∂μ
            ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂μ := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ ω, ((ν : ℝ≥0∞) + ENat.toENNReal (T_shift ω)) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hT_shift_ae_fin] with ω hfin_s
              have hle := hT_le_shift ω
              lift T_shift ω to ℕ using hfin_s with k hk
              change T ω ≤ (ν : WithTop ℕ) + (k : WithTop ℕ) at hle
              rw [← Nat.cast_add] at hle
              have hcoe : ∀ n : ℕ, ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) :=
                fun n ↦ ENat.toENNReal_coe n
              calc ENat.toENNReal (T ω)
                  ≤ ENat.toENNReal ((ν + k : ℕ) : WithTop ℕ) := ENat.toENNReal_mono hle
                _ = (ν : ℝ≥0∞) + ENat.toENNReal (k : WithTop ℕ) := by
                    rw [hcoe (ν + k), hcoe k, Nat.cast_add]
          _ = (ν : ℝ≥0∞) + ∫⁻ ω, ENat.toENNReal (T_shift ω) ∂μ := by
              rw [lintegral_add_left measurable_const]; simp
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top ν, h_shift_fin_lint⟩) hmono
    rw [lordenDelayAt_def]; dsimp only
    split_ifs with htop
    · exact absurd htop hA_fin
    have hg_shift_id : IdentDistrib g_shift (fun ω ↦ ((T ω).untopA : ℝ))
        μ (postChangeMeasure P_cp i) := by
      have h1 : g_shift = ψ_real ∘ Y_traj := by
        ext ω; simp only [g_shift, ψ_real, Function.comp_apply, hT_shift_eq]
      have h2 : (fun ω ↦ ((T ω).untopA : ℝ)) = ψ_real ∘ (fun ω t k ↦ X k t ω) := by
        ext ω; simp only [ψ_real, Function.comp_apply, hT_eq]
      rw [h1, h2]
      exact h_ident.comp hψ_real_meas
    have hg_shift_int : Integrable g_shift μ := hg_shift_id.symm.integrable_snd hT_int_post
    let f_delay : Ω → ℝ := A.indicator (fun ω' ↦ (((T ω').untopA - ν : ℕ) : ℝ))
    have hA_meas : MeasurableSet A := ℱ.le ν A (hT_stop.measurableSet_gt ν)
    have hf_meas : Measurable f_delay :=
      ((measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA - ν : ℕ) : ℝ))).comp
        hT_stop.measurable').indicator hA_meas
    have hf_le_g : f_delay ≤ᵐ[μ] g_shift := by
      filter_upwards [hT_shift_ae_fin] with ω hfin_s
      by_cases hmem : ω ∈ A
      · have hle : T ω ≤ ((ν + (T_shift ω).untopA : ℕ) : WithTop ℕ) := by
          have h := hT_le_shift ω
          lift T_shift ω to ℕ using hfin_s with k hk
          change T ω ≤ (ν : WithTop ℕ) + (k : WithTop ℕ) at h
          rwa [← Nat.cast_add] at h
        have huntop : (T ω).untopA ≤ ν + (T_shift ω).untopA :=
          (WithTop.untopA_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top hle)).mpr hle
        simp only [f_delay, indicator_of_mem hmem, g_shift]
        exact Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr huntop)
      · simp only [f_delay, indicator_of_notMem hmem, g_shift]; exact Nat.cast_nonneg _
    have hf_int : Integrable f_delay μ := by
      refine hg_shift_int.mono hf_meas.aestronglyMeasurable ?_
      filter_upwards [hf_le_g] with ω hω
      have hnn : 0 ≤ f_delay ω := by by_cases hmem : ω ∈ A <;> simp [f_delay, hmem]
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hω
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap Y_traj inferInstance] g_shift := by
      have h1 : g_shift = ψ_real ∘ Y_traj := by
        ext ω; simp only [g_shift, ψ_real, Function.comp_apply, hT_shift_eq]
      rw [h1]
      exact hψ_real_meas.stronglyMeasurable.comp_measurable (comap_measurable Y_traj)
    have hcond_eq : μ[g_shift | ℱ ν] =ᵐ[μ] fun _ ↦ ∫ ω', g_shift ω' ∂μ :=
      condExp_indep_eq hY_meas.comap_le (ℱ.le ν) hg_sm
        (hM.indep_obsFiltration_shiftedTrajectory ν i).symm
    have hcond_le : μ[f_delay | ℱ ν] ≤ᵐ[μ] fun _ ↦ ∫ ω', g_shift ω' ∂μ :=
      (condExp_mono hf_int hg_shift_int hf_le_g).trans hcond_eq.le
    refine (essSup_le_of_ae_le (ENNReal.ofReal (∫ ω', g_shift ω' ∂μ)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_of_ae hcond_le] with ω hω
      exact ENNReal.ofReal_le_ofReal hω
    · rw [hg_shift_id.integral_eq]; exact hofReal_T
  · have : IsProbabilityMeasure (P_cp 0 i) := hM.prob_cp 0 i
    rw [← lordenDelayAt_zero_eq_lintegral X hM.measurable_obs P_cp i hT_stop
      (one_le_minScusumStoppingTime f g lam X b), ← lordenDelay_def]
    exact lordenDelayAt_le_lordenDelay X hM.measurable_obs P_cp i T 0

/-- Real-valued Lorden delay equality: `(𝒥_i[T(b)]).toReal = E_i[(T(b)).untopA]`. -/
theorem toReal_lordenDelay_minScusumStoppingTime_eq
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    (lordenDelay X hM.measurable_obs P_cp i (minScusumStoppingTime f g lam X b)).toReal =
      ∫ ω, (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp i) := by
  rw [lordenDelay_minScusumStoppingTime_eq hM hgf hgg hlam hDF b]
  exact (integral_untopA_eq_toReal_lintegral
    (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b)
    (lintegral_minScusumStoppingTime_postChange_ne_top hM hgf hgg hlam hDF b)).symm

/-- Single-channel domination: `E_i[T(b)] ≤ E_i[T_i(b)]` for every `b : ℝ`. -/
theorem integral_untopA_minScusumStoppingTime_le_channelStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) (b : ℝ) :
    ∫ ω, (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp i) ≤
      ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp i) := by
  refine integral_mono_ae
    (integrable_untopA_minScusumStoppingTime_postChange hM hgf hgg hlam hDF b)
    (integrable_untopA_channelStoppingTime_postChange_self hM hgf hgg hlam hDF b) ?_
  filter_upwards [ae_channelStoppingTime_postChange_self_ne_top hM hgf hgg hlam hDF b]
    with ω hfin
  lift channelStoppingTime f g lam X i b ω to ℕ using hfin with k hk
  exact_mod_cast WithTop.untopA_le
    ((minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω).trans_eq hk.symm)

/-- Non-asymptotic Lorden upper bound on `E_i[T(b)]` for `0 ≤ b`. -/
theorem integral_untopA_minScusumStoppingTime_le
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i))
    (hsq : Integrable (fun ω ↦ (max (scoreDiff f g i (X i 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp i)) {b : ℝ} (hb : 0 ≤ b) :
    ∫ ω, (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp i) ≤
      b / (lam i * InformationTheory.fisherDivergence (g i) (f i)) +
        (∫ ω, (max (scoreDiff f g i (X i 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp i)) /
          (InformationTheory.fisherDivergence (g i) (f i)) ^ 2 :=
  (integral_untopA_minScusumStoppingTime_le_channelStoppingTime hM hgf hgg hlam hDF b).trans
    (integral_untopA_channelStoppingTime_postChange_self_le hM hgf hgg hlam hDF hsq hb)

/-- First-order asymptotic ratio for the single-channel SCUSUM stopping time `T_i(b)` as
`b → ∞`: `E_i[T_i(b)] / (b / (λ_i * D_F(g_i ‖ f_i))) → 1`. -/
theorem tendsto_integral_channelStoppingTime_div
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) :
    Tendsto (fun b : ℝ ↦
        (∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)
          ∂(postChangeMeasure P_cp i)) /
          (b / (lam i * InformationTheory.fisherDivergence (g i) (f i))))
      atTop (𝓝 1) := by
  have := hM.prob_postChange i
  have hlim := tendsto_integral_cusumPosStoppingTime_div
    (measurable_channelIncrement hM lam i)
    (iIndepFun_channelIncrement_postChange hM lam i i)
    (identDistrib_channelIncrement_postChange hM lam i i)
    (integrable_channelIncrement_postChange_self hM lam hgf hgg 0)
    (integral_channelIncrement_postChange_self_pos hM hgf hgg hlam hDF 0)
  rw [integral_channelIncrement_postChange_self hM lam hgf hgg 0] at hlim
  simpa only [channelStoppingTime_eq_cusumPosStoppingTime] using hlim

private lemma tendsto_sup'_abs_div_zero {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (hlim : Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
      ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|)) / (m : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have habs : Tendsto (fun n : ℕ ↦ |a n| / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero, abs_div, Nat.abs_cast] using hlim.abs
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp habs (δ / 2) (half_pos hδ)
  let B : ℝ := (Finset.range (N₁ + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * B / δ)
  refine ⟨max (max N₁ N₂) 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
  have hmN₂ : N₂ ≤ m := le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hm)
  have hsup_nn : 0 ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ |a r|) := by
    calc (0 : ℝ) = |a 0| := by rw [ha0, abs_zero]
      _ ≤ _ := Finset.le_sup' (fun r ↦ |a r|) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hm_pos.le), div_lt_iff₀ hm_pos]
  refine (Finset.sup'_lt_iff Finset.nonempty_range_add_one).mpr fun r hr ↦ ?_
  have hdm_pos : 0 < δ * (m : ℝ) := mul_pos hδ hm_pos
  rcases le_or_gt r N₁ with hrN₁ | hrN₁
  · have hrB : |a r| ≤ B :=
      Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN₁))
    have h1 : 2 * B < (N₂ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₂
    have h2 : (N₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN₂
    nlinarith
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hrN₁)
    have h := hN₁ r hrN₁.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hr_pos.le),
      div_lt_iff₀ hr_pos] at h
    have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    nlinarith

/-- First-order asymptotic optimality of `E_i[T(b)]` (`thm:Delay_Analysis`, `b → ∞`):
`E_i[T(b)] / (b / (λ_i * D_F(g_i ‖ f_i))) → 1` as `b → ∞`. -/
theorem tendsto_integral_minScusumStoppingTime_div
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hlam_nn : ∀ k, k ≠ i → 0 ≤ lam k)
    (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) :
    Tendsto (fun b : ℝ ↦
        (∫ ω, (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ)
          ∂(postChangeMeasure P_cp i)) /
          (b / (lam i * InformationTheory.fisherDivergence (g i) (f i))))
      atTop (𝓝 1) := by
  have : Nonempty ι := ⟨i⟩
  have := hM.prob_postChange i
  let Pi := postChangeMeasure P_cp i
  let W : ι → ℕ → Ω → ℝ := fun k t ω ↦ channelIncrement f g lam X k t ω
  let S : ι → ℕ → Ω → ℝ := fun k n ω ↦ partialSumProcess (W k) n ω
  let μ : ι → ℝ := fun k ↦ ∫ ω, W k 0 ω ∂Pi
  have hμ_i : μ i = lam i * InformationTheory.fisherDivergence (g i) (f i) :=
    integral_channelIncrement_postChange_self hM lam hgf hgg 0
  have hμ_i_pos : 0 < μ i := hμ_i ▸ mul_pos hlam hDF
  have hμ_ne_nonpos : ∀ k, k ≠ i → μ k ≤ 0 := fun k hki ↦ by
    change ∫ ω, channelIncrement f g lam X k 0 ω ∂Pi ≤ 0
    rw [integral_channelIncrement_postChange_of_ne hM lam hki (hff k hki) (hfg k hki) 0]
    have hDFk : 0 ≤ InformationTheory.fisherDivergence (f k) (g k) :=
      InformationTheory.fisherDivergence_nonneg (fun x ↦ ((hff k hki).pos_p x).le) (g k)
    nlinarith [hlam_nn k hki]
  have hW_int : ∀ k : ι, Integrable (W k 0) Pi := fun k ↦ by
    by_cases hki : k = i
    · subst hki; exact integrable_channelIncrement_postChange_self hM lam hgf hgg 0
    · have heq : W k 0 = fun ω ↦ lam k * scoreDiff f g k (X k 0 ω) := by
        ext ω; simp [W]
      rw [heq]
      exact (integrable_scoreDiff_postChange_of_ne hM hki (hff k hki) (hfg k hki) 0).const_mul
        (lam k)
  have hslln : ∀ᵐ ω ∂Pi, ∀ k : ι,
      Tendsto (fun n : ℕ ↦ S k n ω / (n : ℝ)) atTop (𝓝 (μ k)) :=
    ae_all_iff.mpr fun k ↦ strong_law_ae_real (W k) (hW_int k)
      (fun _ _ hij ↦ (iIndepFun_channelIncrement_postChange hM lam i k).indepFun hij)
      (identDistrib_channelIncrement_postChange hM lam i k)
  let g_trunc : ℝ → Ω → ℝ := fun b ω ↦
    min ((((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ) / (b / μ i)) 1
  have hg_lim : ∀ᵐ ω ∂Pi, Tendsto (fun b : ℝ ↦ g_trunc b ω) atTop (𝓝 1) := by
    filter_upwards [hslln] with ω hω
    have hMerr : ∀ k : ι, Tendsto (fun m : ℕ ↦
        ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ |S k r ω - (r : ℝ) * μ k|)) / (m : ℝ)) atTop (𝓝 0) := by
      intro k
      refine tendsto_sup'_abs_div_zero (by simp [S, partialSumProcess_zero]) ?_
      have hsub : Tendsto (fun n : ℕ ↦ S k n ω / (n : ℝ) - μ k) atTop (𝓝 (μ k - μ k)) :=
        (hω k).sub tendsto_const_nhds
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      field_simp [hn0]
    have hT_fin : ∀ b : ℝ, minScusumStoppingTime f g lam X b ω ≠ ⊤ := fun b ↦ by
      obtain ⟨N₁, hN₁⟩ :=
        ((hω i).eventually (Ioi_mem_nhds (half_lt_self hμ_i_pos))).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (2 * b / μ i) 1)
      let n := max N₁ N₂
      have hn2 : 1 ≤ N₂ := by
        have : (1 : ℝ) < (N₂ : ℝ) := (le_max_right _ _).trans_lt hN₂; exact_mod_cast this.le
      have hn1 : 1 ≤ n := le_trans hn2 (le_max_right N₁ N₂)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h1 := (lt_div_iff₀ hn_pos).mp (hN₁ n (le_max_left N₁ N₂))
      have h2 := (div_lt_iff₀ hμ_i_pos).mp
        (((le_max_left _ _).trans_lt hN₂).trans_le (Nat.cast_le.mpr (le_max_right N₁ N₂)))
      refine ne_top_of_le_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top
        (channelStoppingTime_le_iff.mpr ⟨n, hn1, le_rfl, (by linarith : b ≤ S i n ω).trans
          (by rw [channelScusum_def]; exact sum_range_le_cusumProcess (W i) n ω)⟩))
        (minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω)
    rw [Metric.tendsto_atTop]; intro ε hε
    let ε' := min ε (1 / 2 : ℝ)
    have hε'_pos : 0 < ε' := lt_min hε (by positivity)
    have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hm_bound : ∀ k : ι, ∃ m_k : ℕ, ∀ m ≥ m_k,
        ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ |S k r ω - (r : ℝ) * μ k|)) / (m : ℝ) < (ε' / 4) * μ i := by
      intro k
      obtain ⟨m_k, hm_k⟩ := Metric.tendsto_atTop.mp (hMerr k) ((ε' / 4) * μ i) (by positivity)
      refine ⟨max m_k 1, fun m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
      have hsup_nn : 0 ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
          (fun r ↦ |S k r ω - (r : ℝ) * μ k|) := by
        calc (0 : ℝ) = |S k 0 ω - ((0 : ℕ) : ℝ) * μ k| := by simp [S, partialSumProcess_zero]
          _ ≤ _ := Finset.le_sup' (fun r ↦ |S k r ω - (r : ℝ) * μ k|)
              (Finset.mem_range.mpr (Nat.zero_lt_succ m))
      have hdist := hm_k m (le_trans (le_max_left _ _) hm)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hm_pos.le)] at hdist
    choose m_ch hm_ch using hm_bound
    let m₀ : ℕ := Finset.univ.sup m_ch
    refine ⟨max (((m₀ + 1 : ℝ) / (1 - ε' / 2)) * μ i) (2 * μ i / ε'), fun b hb ↦ ?_⟩
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hb)
    have h1_pos : 0 < 1 - ε' / 2 := by linarith
    let mb : ℕ := Nat.floor ((1 - ε' / 2) * (b / μ i))
    have hmb_ge : m₀ + 1 ≤ mb := by
      refine Nat.le_floor ?_
      have h2 : (m₀ + 1 : ℝ) / (1 - ε' / 2) ≤ b / μ i :=
        (le_div_iff₀ hμ_i_pos).mpr ((le_max_left _ _).trans hb)
      have h3 := (div_le_iff₀ h1_pos).mp h2; push_cast; linarith
    have hmb_pos : (0 : ℝ) < (mb : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmb_le : (mb : ℝ) ≤ (1 - ε' / 2) * (b / μ i) := Nat.floor_le (by positivity)
    have hmb_b : (mb : ℝ) * μ i ≤ (1 - ε' / 2) * b := by
      have hmul := mul_le_mul_of_nonneg_right hmb_le hμ_i_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hμ_i_pos.ne'] at hmul
    have hZ_lt : ∀ k : ι, ∀ n, 1 ≤ n → n ≤ mb → channelScusum f g lam X k n ω < b := by
      intro k n _ hn_mb
      let Merr_k : ℝ := (Finset.range (mb + 1)).sup' Finset.nonempty_range_add_one
        (fun r ↦ |S k r ω - (r : ℝ) * μ k|)
      have hk_le : m_ch k ≤ mb :=
        (Finset.le_sup (f := m_ch) (Finset.mem_univ k)).trans (Nat.le_succ m₀ |>.trans hmb_ge)
      have hMerr_k : Merr_k < (ε' / 4) * μ i * (mb : ℝ) :=
        (div_lt_iff₀ hmb_pos).mp (hm_ch k mb hk_le)
      rw [channelScusum_def, cusumProcess_eq_sum_sub_inf']
      change S k n ω - (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun r ↦ S k r ω) < b
      obtain ⟨r, hr, hinf⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
        (fun j ↦ S k j ω)
      rw [hinf]
      have hr_le_n : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hn_err : |S k n ω - (n : ℝ) * μ k| ≤ Merr_k := Finset.le_sup'
        (fun j ↦ |S k j ω - (j : ℝ) * μ k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn_mb))
      have hr_err : |S k r ω - (r : ℝ) * μ k| ≤ Merr_k := Finset.le_sup'
        (fun j ↦ |S k j ω - (j : ℝ) * μ k|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hr_le_n.trans hn_mb)))
      have hn_le : S k n ω ≤ (n : ℝ) * μ k + Merr_k := by linarith [(abs_le.mp hn_err).2]
      have hr_ge : (r : ℝ) * μ k - Merr_k ≤ S k r ω := by linarith [(abs_le.mp hr_err).1]
      have hrn_cast : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr_le_n
      have hn_cast : (n : ℝ) ≤ (mb : ℝ) := Nat.cast_le.mpr hn_mb
      by_cases hki : k = i
      · subst hki
        calc S k n ω - S k r ω
            ≤ ((n : ℝ) - (r : ℝ)) * μ k + 2 * Merr_k := by linarith
          _ ≤ (mb : ℝ) * μ k + (ε' / 2) * ((mb : ℝ) * μ k) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) r, hμ_i_pos]
          _ = (1 + ε' / 2) * ((mb : ℝ) * μ k) := by ring
          _ ≤ (1 + ε' / 2) * ((1 - ε' / 2) * b) := mul_le_mul_of_nonneg_left hmb_b (by positivity)
          _ = b - (ε' ^ 2 / 4) * b := by ring
          _ < b := sub_lt_self b (by positivity)
      · have hdrift_nonpos : ((n : ℝ) - (r : ℝ)) * μ k ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrn_cast) (hμ_ne_nonpos k hki)
        have heps_lt : (ε' / 2) * (1 - ε' / 2) < 1 := by nlinarith
        calc S k n ω - S k r ω
            ≤ ((n : ℝ) - (r : ℝ)) * μ k + 2 * Merr_k := by linarith
          _ ≤ 2 * Merr_k := by linarith
          _ < (ε' / 2) * ((mb : ℝ) * μ i) := by linarith
          _ ≤ (ε' / 2) * ((1 - ε' / 2) * b) := mul_le_mul_of_nonneg_left hmb_b (by positivity)
          _ = ((ε' / 2) * (1 - ε' / 2)) * b := by ring
          _ < 1 * b := mul_lt_mul_of_pos_right heps_lt hb_pos
          _ = b := one_mul b
    have hT_gt : mb + 1 ≤ (minScusumStoppingTime f g lam X b ω).untopA := by
      obtain ⟨k, _, hbk⟩ := exists_channel_achieving_minScusumStoppingTime (hT_fin b)
      have h1 := one_le_minScusumStoppingTime f g lam X b ω
      lift minScusumStoppingTime f g lam X b ω to ℕ using hT_fin b with m hm
      have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ h1)
      have hge_b : b ≤ channelScusum f g lam X k m ω := by
        change b ≤ channelScusum f g lam X k (minScusumStoppingTime f g lam X b ω).untopA ω
          at hbk
        rwa [← hm] at hbk
      change mb + 1 ≤ m; by_contra! hlt_m
      exact not_lt_of_ge hge_b (hZ_lt k m hm1 (Nat.lt_succ_iff.mp hlt_m))
    have hratio_ge : 1 - ε' / 2 <
        (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ) / (b / μ i) :=
      (lt_div_iff₀ (div_pos hb_pos hμ_i_pos)).mpr
        ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hT_gt))
    dsimp only [g_trunc]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    linarith [lt_min hratio_ge (by linarith : 1 - ε' / 2 < (1 : ℝ)), min_le_left ε (1 / 2 : ℝ)]
  have hg_meas : ∀ᶠ b : ℝ in atTop, AEStronglyMeasurable (g_trunc b) Pi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b _
    exact (((integrable_untopA_minScusumStoppingTime_postChange hM hgf hgg hlam hDF
      b).div_const (b / μ i)).aestronglyMeasurable).inf aestronglyMeasurable_const
  have hg_bdd : ∀ᶠ b : ℝ in atTop, ∀ᵐ ω ∂Pi, ‖g_trunc b ω‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_min (div_nonneg (Nat.cast_nonneg _) (div_pos hb hμ_i_pos).le) zero_le_one)]
    exact min_le_right _ _
  have hint_g : Tendsto (fun b : ℝ ↦ ∫ ω, g_trunc b ω ∂Pi) atTop (𝓝 1) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hg_meas hg_bdd
        (integrable_const 1) hg_lim
  rw [← hμ_i]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hint_g
    (by simpa only [← hμ_i] using tendsto_integral_channelStoppingTime_div hM hgf hgg hlam hDF)
    ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b _
    rw [← integral_div]
    exact integral_mono
      (((integrable_untopA_minScusumStoppingTime_postChange hM hgf hgg hlam hDF b).div_const
        (b / μ i)).inf (integrable_const 1))
      ((integrable_untopA_minScusumStoppingTime_postChange hM hgf hgg hlam hDF b).div_const
        (b / μ i))
      fun _ ↦ min_le_left _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hbm_pos : 0 < b / μ i := div_pos hb hμ_i_pos
    exact div_le_div_of_nonneg_right
      (integral_untopA_minScusumStoppingTime_le_channelStoppingTime hM hgf hgg hlam hDF b)
      hbm_pos.le

/-- **Theorem 2 (`thm:Delay_Analysis`, threshold asymptotic)**:
`(𝒥_i[T(b)]).toReal / (b / (λ_i * D_F(g_i ‖ f_i))) → 1` as `b → ∞`. -/
theorem tendsto_lordenDelay_div
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hlam_nn : ∀ k, k ≠ i → 0 ≤ lam k)
    (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) :
    Tendsto (fun b : ℝ ↦
        (lordenDelay X hM.measurable_obs P_cp i (minScusumStoppingTime f g lam X b)).toReal /
          (b / (lam i * InformationTheory.fisherDivergence (g i) (f i))))
      atTop (𝓝 1) := by
  simp_rw [toReal_lordenDelay_minScusumStoppingTime_eq hM hgf hgg hlam hDF]
  exact tendsto_integral_minScusumStoppingTime_div hM hff hfg hgf hgg hlam hlam_nn hDF

/-- **Theorem 2 (`thm:Delay_Analysis`, false-alarm calibration asymptotic)**: with
`b(α) = log (|ι| / α)`, `(𝒥_i[T(b(α))]).toReal / (log (|ι| / α) / (λ_i * D_F(g_i ‖ f_i))) → 1`
as `α → 0⁺`. -/
theorem tendsto_lordenDelay_log_div
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, k ≠ i → InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hgf : InformationTheory.HasHyvarinenRegularity (g i) (f i))
    (hgg : InformationTheory.HasHyvarinenRegularity (g i) (g i))
    (hlam : 0 < lam i) (hlam_nn : ∀ k, k ≠ i → 0 ≤ lam k)
    (hDF : 0 < InformationTheory.fisherDivergence (g i) (f i)) :
    Tendsto (fun α : ℝ ↦
        (lordenDelay X hM.measurable_obs P_cp i
          (minScusumStoppingTime f g lam X (Real.log ((Fintype.card ι : ℝ) / α)))).toReal /
          (Real.log ((Fintype.card ι : ℝ) / α) /
            (lam i * InformationTheory.fisherDivergence (g i) (f i))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have : Nonempty ι := ⟨i⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : Tendsto (fun α : ℝ ↦ (Fintype.card ι : ℝ) / α) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop hcard
  exact (tendsto_lordenDelay_div hM hff hfg hgf hgg hlam hlam_nn hDF).comp
    (Real.tendsto_log_atTop.comp hdiv)

/-- **Single-stream SCUSUM asymptotic delay (`eq:scusum_add`)**: with threshold `b = |log α|`,
Lorden's worst-case detection delay for single-stream `cusumStoppingTime` satisfies
`𝒥[T_SCUSUM] / (|log α| / (λ * D_F(g ‖ f))) → 1` as `α → 0⁺`. -/
theorem tendsto_lordenDelay_scusum_abs_log_div
    {f₀ g₀ : EuclideanSpace ℝ (Fin m) → ℝ} {lam₀ : ℝ}
    {X₀ : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf₀ : Measure Ω} {P_cp₀ : ℕ → Measure Ω}
    [IsProbabilityMeasure P_inf₀] (hprob_cp : ∀ ν, IsProbabilityMeasure (P_cp₀ ν))
    (hX₀ : ∀ t, Measurable (X₀ t)) (hind_inf : iIndepFun X₀ P_inf₀)
    (hmap_inf : ∀ t, P_inf₀.map (X₀ t) = densityMeasure f₀)
    (hind_cp : ∀ ν, iIndepFun X₀ (P_cp₀ ν))
    (hmap_lt : ∀ ν t, t < ν → (P_cp₀ ν).map (X₀ t) = densityMeasure f₀)
    (hmap_ge : ∀ ν t, ν ≤ t → (P_cp₀ ν).map (X₀ t) = densityMeasure g₀)
    (hgf : InformationTheory.HasHyvarinenRegularity g₀ f₀)
    (hgg : InformationTheory.HasHyvarinenRegularity g₀ g₀)
    (hlam : 0 < lam₀) (hDF : 0 < InformationTheory.fisherDivergence g₀ f₀) :
    Tendsto (fun α : ℝ ↦
        (lordenDelay (fun _ : Unit ↦ X₀) (fun _ ↦ hX₀) (fun ν _ ↦ P_cp₀ ν) ()
          (ProbabilityTheory.cusumStoppingTime (fun t ω ↦ lam₀ *
            (InformationTheory.hyvarinenScore f₀ (X₀ t ω) -
              InformationTheory.hyvarinenScore g₀ (X₀ t ω))) |Real.log α|)).toReal /
          (|Real.log α| / (lam₀ * InformationTheory.fisherDivergence g₀ f₀)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hinj : Function.Injective (fun p : Unit × ℕ ↦ p.2) := by
    rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h; cases h; rfl
  let hM : IsChangePointFamily (fun _ : Unit ↦ f₀) (fun _ : Unit ↦ g₀) (fun _ : Unit ↦ X₀)
      P_inf₀ (fun ν _ ↦ P_cp₀ ν) :=
    { prob_inf := ‹IsProbabilityMeasure P_inf₀›
      prob_cp := fun ν _ ↦ hprob_cp ν
      measurable_obs := fun _ ↦ hX₀
      indep_inf := hind_inf.precomp hinj
      map_inf := fun _ ↦ hmap_inf
      indep_cp := fun ν _ ↦ (hind_cp ν).precomp hinj
      map_cp_of_ne := fun _ _ _ _ hne ↦ absurd rfl hne
      map_cp_of_lt := fun ν _ t ht ↦ hmap_lt ν t ht
      map_cp_of_ge := fun ν _ t ht ↦ hmap_ge ν t ht }
  have hmain := tendsto_lordenDelay_div hM (lam := fun _ : Unit ↦ lam₀) (i := ())
    (fun k hki ↦ absurd (Subsingleton.elim k ()) hki)
    (fun k hki ↦ absurd (Subsingleton.elim k ()) hki)
    hgf hgg hlam (fun k hki ↦ absurd (Subsingleton.elim k ()) hki) hDF
  have hcomp := hmain.comp (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hmin_eq : ∀ b : ℝ, minScusumStoppingTime (fun _ : Unit ↦ f₀) (fun _ : Unit ↦ g₀)
      (fun _ : Unit ↦ lam₀) (fun _ : Unit ↦ X₀) b =
      ProbabilityTheory.cusumPosStoppingTime (fun t ω ↦ lam₀ *
        (InformationTheory.hyvarinenScore f₀ (X₀ t ω) -
          InformationTheory.hyvarinenScore g₀ (X₀ t ω))) b := fun b ↦ by
    ext ω
    simp only [minScusumStoppingTime_def, iInf_unique, channelStoppingTime_eq_cusumPosStoppingTime]
    congr 1; ext t ω'; simp only [channelIncrement_apply, scusumIncrement_apply, scoreDiff_apply]
  refine hcomp.congr' ?_
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hIoo] with α hα
  have habs_pos : 0 < |Real.log α| := abs_pos.mpr (Real.log_neg hα.1 hα.2).ne
  dsimp only [Function.comp_apply]
  rw [hmin_eq |Real.log α|, cusumPosStoppingTime_eq_cusumStoppingTime_of_pos habs_pos]

end DelayAnalysis

end Papers.arxiv_2511_03967
