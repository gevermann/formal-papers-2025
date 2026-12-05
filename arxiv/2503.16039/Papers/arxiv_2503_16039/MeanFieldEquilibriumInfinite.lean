module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldEquilibriumFinite
public import Papers.arxiv_2503_16039.TwoTypeBenchmark

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2503_16039.MeyerMarket
import Papers.arxiv_2503_16039.SchauderFixedPointBridge

/-!
# Mean-Field Equilibrium for Infinitely Many Types

Section 3.3 (`Lemma 3.12`, and `Theorem 3.13`, `main.tex` L1067–1135) of arXiv:2503.16039v4 (Bank &
Sedrakjan):

* **Lemma 3.12 (`\label{lemma:K}`, `mf_bdd_log_jump` and `mfCompactEnvSet_exists`)**: under
  `¬ HasFiniteMeasureSupport 𝕋` and `[Finite Ec]`, uniform a.e. bound
  `|\log(1 + \pi^{\mathtt{t}}(\zeta^{\mathtt{t}}(e)) \eta^{\mathtt{t}}(e))| \le \bar{C}` across all
  `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}` and construction of the nonempty compact convex
  environment box `K = [-C_{m_0}, C_{m_0}] × [\exp(-\bar{C}), \exp(\bar{C})]^{E^{\mathtt{c}}}`
  mapped into itself by `\gamma_{\mathrm{MF}}`.
* **Theorem 3.13 (`\label{thm:mean_field_equilibrium}`,
  `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport`)**: continuity of
  `\gamma_{\mathrm{MF}} : K → K` via Berge's maximum theorem and dominated convergence, existence
  of a fixed point via Schauder's fixed-point theorem, and optimality via `mfBestResponse_isOptimal`
  under the explicit `L¹(𝕋)` initial-utility integrability hypothesis.
* Concrete continuum-type intended-domain witness `exists_mfEquilibrium_infinite_support_nonempty`
  on `T = unitInterval` with Lebesgue measure (`¬ HasFiniteMeasureSupport volume`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Finite Common-Mark Helpers and Uniform Infinite-Support Log-Jump Bounds -/

section InfiniteSupportHelpers

private lemma measurable_of_fintype_singleton {Ec : Type*} [MeasurableSpace Ec]
    [Finite Ec] [MeasurableSingletonClass Ec] (mc : Ec → ℝ) : Measurable mc := by
  let _ := Fintype.ofFinite Ec
  have heq : mc = fun x ↦ ∑ ec : Ec, ({ec} : Set Ec).indicator (fun _ ↦ mc ec) x := by
    ext x
    rw [Finset.sum_eq_single x
      (fun b _ hbx ↦ Set.indicator_of_notMem (by simp [hbx.symm]) _)
      (fun h ↦ absurd (Finset.mem_univ x) h)]
    simp
  rw [heq]
  exact Finset.measurable_sum _ fun ec _ ↦
    measurable_const.indicator (measurableSet_singleton ec)

private lemma continuousOn_integral_of_dominated_inf {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace α] {μ : Measure α} {S : Set X}
    {F : X → α → ℝ} {bound : α → ℝ}
    (hF_meas : ∀ x ∈ S, AEStronglyMeasurable (F x) μ)
    (hbound_int : Integrable bound μ)
    (h_bound : ∀ x ∈ S, ∀ᵐ a ∂μ, ‖F x a‖ ≤ bound a)
    (h_cont : ∀ᵐ a ∂μ, ContinuousOn (fun x ↦ F x a) S) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂μ) S := by
  intro x₀ hx₀
  exact tendsto_integral_filter_of_dominated_convergence bound
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hF_meas x hx)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ h_bound x hx)
    hbound_int (h_cont.mono fun a ha ↦ ha x₀ hx₀)

private lemma mfGoodEnvBestResponse_congr_ae_nuc {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    (goodT : Set T) {lam : ℝ≥0} {νc : Measure Ec} [IsFiniteMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (τ : T → InvestorType (Ec × Ei)) (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (m0 : ℝ) {mc₁ mc₂ : Ec → ℝ}
    (hmc : mc₁ =ᵐ[νc] mc₂) (barPhi : T → ℝ → Set ℝ) (f_off : T → ℝ → ℝ) :
    mfGoodEnvBestResponse goodT (lam • νc.prod νi) τ hη hζ m0 mc₁ barPhi f_off =
      mfGoodEnvBestResponse goodT (lam • νc.prod νi) τ hη hζ m0 mc₂ barPhi f_off := by
  classical
  have : IsFiniteMeasure (lam • νc.prod νi) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have : IsFiniteMeasure ν := ‹_›
  let B_c : Set Ec := toMeasurable νc {ec | mc₁ ec ≠ mc₂ ec}
  have hnull : ν (B_c ×ˢ Set.univ) = 0 := by
    change (lam • νc.prod νi) (B_c ×ˢ Set.univ) = 0
    rw [smul_apply, Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp hmc),
      zero_mul, smul_zero]
  have hae_nu : ∀ᵐ e ∂ν, mc₁ e.1 = mc₂ e.1 :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun e he ↦
      by_contra fun hne ↦ he ⟨subset_toMeasurable νc _ hne, trivial⟩
  have h0_eq (t : T) : mfEnvHJBZeroTarget ν τ m0 mc₁ t = mfEnvHJBZeroTarget ν τ m0 mc₂ t := by
    ext φ; simp only [mfEnvHJBZeroTarget_apply]; congr 1
    exact setIntegral_congr_ae ((τ t).ζ_meas (measurableSet_singleton 0))
      (hae_nu.mono fun e he _ ↦ by rw [he])
  have hnz_eq (t : T) (z : ℝ) :
      mfEnvBestResponseNonzero ν τ hη hζ mc₁ barPhi t z =
        mfEnvBestResponseNonzero ν τ hη hζ mc₂ barPhi t z := by
    simp only [mfEnvBestResponseNonzero_def]
    split_ifs with hact
    · have hK_null : mfTypeKernel ν τ hη hζ (t, z) (B_c ×ˢ Set.univ) = 0 := by
        rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hact.1 hact.2, smul_apply,
          Measure.restrict_apply ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ),
          measure_mono_null Set.inter_subset_left hnull, smul_zero]
      have hae_K : ∀ᵐ e ∂(mfTypeKernel ν τ hη hζ (t, z)), mc₁ e.1 = mc₂ e.1 :=
        Filter.Eventually.mono (compl_mem_ae_iff.mpr hK_null) fun e he ↦
          by_contra fun hne ↦ he ⟨subset_toMeasurable νc _ hne, trivial⟩
      have hJ_eq : mfEnvHJBJumpTarget ν τ hη hζ mc₁ t z =
          mfEnvHJBJumpTarget ν τ hη hζ mc₂ t z := by
        ext φ; simp only [mfEnvHJBJumpTarget_apply]
        exact integral_congr_ae (hae_K.mono fun e he ↦ by dsimp only; rw [he])
      rw [hJ_eq]
    · rfl
  ext t z
  simp only [mfGoodEnvBestResponse_apply, mfEnvBestResponse_apply]
  split_ifs with ht hz0 _
  · rw [mfEnvBestResponseZero_def, mfEnvBestResponseZero_def,
      show lam • νc.prod νi = ν from rfl, h0_eq t]
  · exact hnz_eq t z
  · rfl
  · rfl

private lemma inf_pointwise_jump_lower {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {η ζ : E → ℝ} {K : ℝ → Measure E} {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    {z y φ : ℝ} (hy_low : etaUnder ν η ζ K z ≤ (y : EReal))
    (hy_high : (y : EReal) ≤ etaOver ν η ζ K z)
    (hφ : φ ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν η ζ K z))
      (-(1 - b) * erealInvReal (etaUnder ν η ζ K z))) : min a b ≤ 1 + φ * y := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  obtain ⟨hφl, hφu⟩ := hφ
  rcases lt_trichotomy 0 y with hy_pos | rfl | hy_neg
  · have h_over_pos : 0 < etaOver ν η ζ K z := lt_of_lt_of_le (EReal.coe_pos.mpr hy_pos) hy_high
    induction ho : etaOver ν η ζ K z using EReal.rec with
    | bot => rw [ho] at h_over_pos; exact absurd h_over_pos (not_lt_of_ge bot_le)
    | top =>
      have hxl : 0 ≤ φ := by simpa [ho] using hφl
      exact ((min_le_left a b).trans ha1).trans (le_add_of_nonneg_right (mul_nonneg hxl hy_pos.le))
    | coe u_r =>
      rw [ho] at h_over_pos hy_high hφl
      have hu_pos : 0 < u_r := EReal.coe_pos.mp h_over_pos
      have hyu : y ≤ u_r := EReal.coe_le_coe_iff.mp hy_high
      simp only [erealInvReal_coe] at hφl
      have h1 : -(1 - a) = (-(1 - a) * u_r⁻¹) * u_r := by field_simp [hu_pos.ne']
      have hmul : -(1 - a) ≤ φ * y := by
        by_cases hφ0 : 0 ≤ φ
        · nlinarith [mul_le_mul_of_nonneg_right hφl hu_pos.le,
            mul_le_mul_of_nonneg_left (hy_pos.le.trans hyu) hφ0]
        · push Not at hφ0; nlinarith [mul_nonpos_of_nonpos_of_nonneg hφ0.le hy_pos.le]
      linarith [min_le_left a b]
  · simp [(min_le_left a b).trans ha1]
  · have h_under_neg : etaUnder ν η ζ K z < 0 := lt_of_le_of_lt hy_low (EReal.coe_neg'.mpr hy_neg)
    induction hu : etaUnder ν η ζ K z using EReal.rec with
    | bot =>
      have hxu : φ ≤ 0 := by simpa [hu] using hφu
      exact ((min_le_left a b).trans ha1).trans
        (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hxu hy_neg.le))
    | top => rw [hu] at h_under_neg; exact absurd h_under_neg (not_lt_of_ge le_top)
    | coe l_r =>
      rw [hu] at h_under_neg hy_low hφu
      have hl_neg : l_r < 0 := EReal.coe_neg'.mp h_under_neg
      have hly : l_r ≤ y := EReal.coe_le_coe_iff.mp hy_low
      simp only [erealInvReal_coe] at hφu
      have hφ_le : φ ≤ (1 - b) * (-l_r)⁻¹ := by
        have : -(1 - b) * l_r⁻¹ = (1 - b) * (-l_r)⁻¹ := by rw [inv_neg]; ring
        rwa [this] at hφu
      have hmul : -(1 - b) ≤ φ * y := by
        by_cases hφ0 : φ ≤ 0
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos hφ0 hy_neg.le]
        · push Not at hφ0
          have h1 : φ * (-y) ≤ (1 - b) * (-l_r)⁻¹ * (-l_r) := mul_le_mul hφ_le (by linarith)
            (by linarith) (mul_nonneg h1b (inv_pos.mpr (neg_pos.mpr hl_neg)).le)
          have h2 : (1 - b) * (-l_r)⁻¹ * (-l_r) = 1 - b := by field_simp [hl_neg.ne]
          linarith
      linarith [min_le_right a b]

private lemma isFiniteMeasure_smul_prod_inf (lam : ℝ≥0) {Ec Ei : Type*} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (νc : Measure Ec) [IsFiniteMeasure νc] (νi : Measure Ei)
    [IsFiniteMeasure νi] : IsFiniteMeasure (lam • νc.prod νi) :=
  ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

private lemma ae_all_inf_jump_bounds {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} (hinf : ¬ HasFiniteMeasureSupport 𝕋)
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    ∃ (goodT : Set T) (M c₀ C_bar : ℝ) (S_ok : Set (T × (Ec × Ei))),
      MeasurableSet goodT ∧ 𝕋 goodTᶜ = 0 ∧ 0 < c₀ ∧ 0 < C_bar ∧
      (∀ t ∈ goodT, IsGoodMFType ν τ hτ.measurable_η hτ.measurable_ζ M c₀ t) ∧
      MeasurableSet S_ok ∧ (𝕋.prod (νc.prod νi)) S_okᶜ = 0 ∧
      (∀ q ∈ S_ok, q.1 ∈ goodT ∧
        ∀ φ ∈ barPhi q.1 ((τ q.1).ζ q.2),
          min aInf bInf ≤ 1 + φ * (τ q.1).η q.2 ∧
          |Real.log (1 + φ * (τ q.1).η q.2)| ≤ C_bar) := by
  let ν := lam • νc.prod νi
  have : IsFiniteMeasure ν := isFiniteMeasure_smul_prod_inf lam νc νi
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let l := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  let u := mfBarPhiRight 𝕋 ν τ hη hζ bFin bInf
  have hl_m : Measurable (Function.uncurry l) := by
    have heq : l = mfBarPhiLeft 𝕋 ν τ hη hζ (fun _ ↦ aInf) aInf := by
      ext t z; dsimp only [l]; rw [mfBarPhiLeft_def, mfBarPhiLeft_def]
      simp only [hinf, ↓reduceIte]
    rw [heq]; exact measurable_uncurry_mfBarPhiLeft 𝕋 ν τ hη hζ measurable_const aInf
  have hu_m : Measurable (Function.uncurry u) := by
    have heq : u = mfBarPhiRight 𝕋 ν τ hη hζ (fun _ ↦ bInf) bInf := by
      ext t z; dsimp only [u]; rw [mfBarPhiRight_def, mfBarPhiRight_def]
      simp only [hinf, ↓reduceIte]
    rw [heq]; exact measurable_uncurry_mfBarPhiRight 𝕋 ν τ hη hζ measurable_const bInf
  obtain ⟨goodT, M, c₀, hgood_m, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  obtain ⟨M_η, hM_η_nu⟩ := ((isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm).2.2.2.2.2.2 hinf
  let δ_inf : ℝ := min aInf bInf
  have hδ_pos : 0 < δ_inf := lt_min haInf.1 hbInf.1
  let C_hi : ℝ := 1 + c₀⁻¹ * (1 + max 0 (1 + M_η))
  have hChi_ge1 : 1 ≤ C_hi := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc₀_pos.le)
    (by linarith [le_max_left (0 : ℝ) (1 + M_η)]))
  let C_bar : ℝ := max |Real.log δ_inf| (Real.log C_hi) + 1
  have hCbar_pos : 0 < C_bar := by
    dsimp only [C_bar]
    linarith [le_max_left |Real.log δ_inf| (Real.log C_hi), abs_nonneg (Real.log δ_inf)]
  let S_ok : Set (T × (Ec × Ei)) :=
    {q | q.1 ∈ goodT ∧ -1 ≤ (τ q.1).η q.2 ∧ (τ q.1).η q.2 ≤ M_η ∧
      δ_inf ≤ 1 + l q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 ∧
      δ_inf ≤ 1 + u q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2}
  have hSok_m : MeasurableSet S_ok := by
    have hl_q : Measurable fun q : T × (Ec × Ei) ↦ l q.1 ((τ q.1).ζ q.2) :=
      hl_m.comp (measurable_fst.prodMk hζ)
    have hu_q : Measurable fun q : T × (Ec × Ei) ↦ u q.1 ((τ q.1).ζ q.2) :=
      hu_m.comp (measurable_fst.prodMk hζ)
    exact (hgood_m.preimage measurable_fst).inter
      ((measurableSet_le measurable_const hη).inter
        ((measurableSet_le hη measurable_const).inter
          ((measurableSet_le measurable_const (measurable_const.add (hl_q.mul hη))).inter
            (measurableSet_le measurable_const (measurable_const.add (hu_q.mul hη))))))
  have hSok_ae_nu : ∀ᵐ q ∂(𝕋.prod ν), q ∈ S_ok := by
    refine (Measure.ae_prod_iff_ae_ae hSok_m).mpr ?_
    have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
    have hM_η_ae : ∀ᵐ t ∂𝕋, ∀ᵐ e ∂ν, (τ t).η e ≤ M_η :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le hη measurable_const)).mp hM_η_nu
    filter_upwards [hgood_ae, hM_η_ae] with t ht hηM
    have ht_good := hgood t ht
    have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht_good
    have hfin_t := ht'.2.2.2.1
    have hge_nu : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
      rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t).η).mp ht'.1
    let K_t := fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')
    have hbar_inf (z : ℝ) : barPhi t z = Set.Icc
        (-(1 - aInf) * erealInvReal (etaOver ν (τ t).η (τ t).ζ K_t z))
        (-(1 - bInf) * erealInvReal (etaUnder ν (τ t).η (τ t).ζ K_t z)) := by
      change mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z = _
      rw [mfBarPhi_of_not_hasFiniteMeasureSupport hinf, mfBarPhiInfinite_def,
        mfEtaOver_def, mfEtaUnder_def]
    have hz0 : ∀ᵐ e ∂ν, (τ t).ζ e = 0 → ∀ φ ∈ barPhi t 0, δ_inf ≤ 1 + φ * (τ t).η e := by
      have hinf0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
          etaUnder ν (τ t).η (τ t).ζ K_t 0 ≤ ((τ t).η e : EReal) := by
        rw [etaUnder_zero, jumpEssInf_def]; exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
      have hsup0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
          ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K_t 0 := by
        rw [etaOver_zero, jumpEssSup_def]; exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
      have hres := (ae_restrict_iff' (((τ t).ζ_meas (measurableSet_singleton 0)).inter
        ((τ t).η_meas (measurableSet_singleton 0).compl))).mp (hinf0.and hsup0)
      filter_upwards [hres] with e he hζ0 φ hφ
      by_cases hη0 : (τ t).η e = 0
      · simp [hη0, δ_inf, (min_le_left aInf bInf).trans haInf.2]
      · exact inf_pointwise_jump_lower ν haInf.2 hbInf.2 (he ⟨hζ0, hη0⟩).1 (he ⟨hζ0, hη0⟩).2
          (hbar_inf 0 ▸ hφ)
    let act := activeAtomsFinset ν (τ t).ζ hfin_t
    have hact_ae : ∀ z ∈ act, ∀ᵐ e ∂ν, (τ t).ζ e = z →
        ∀ φ ∈ barPhi t z, δ_inf ≤ 1 + φ * (τ t).η e := by
      intro z hz
      obtain ⟨_, hz_ne, hz_pos⟩ := mem_activeAtomsFinset.mp hz
      have hinfz : ∀ᵐ e ∂(K_t z), etaUnder ν (τ t).η (τ t).ζ K_t z ≤ ((τ t).η e : EReal) := by
        rw [etaUnder_of_ne_zero _ _ _ _ hz_ne, jumpEssInf_def]
        exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
      have hsupz : ∀ᵐ e ∂(K_t z), ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K_t z := by
        rw [etaOver_of_ne_zero _ _ _ _ hz_ne, jumpEssSup_def]
        exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
      have hKz : ∀ᵐ e ∂(K_t z), ∀ φ ∈ barPhi t z, δ_inf ≤ 1 + φ * (τ t).η e :=
        (hinfz.and hsupz).mono fun e ⟨hl, hu⟩ φ hφ ↦
          inf_pointwise_jump_lower ν haInf.2 hbInf.2 hl hu (hbar_inf z ▸ hφ)
      dsimp only [K_t] at hKz
      rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz_ne hz_pos, ae_iff, smul_apply,
        smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)),
        ← ae_iff] at hKz
      exact (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton z))).mp hKz
    filter_upwards [hge_nu, hηM, hz0, (ae_ball_iff act.countable_toSet).mpr hact_ae,
      ae_mem_activeAtomsFinset_of_ne_zero ν hfin_t] with e hη1 hη2 he0 hez he_act
    have hlu_z : l t ((τ t).ζ e) ≤ u t ((τ t).ζ e) := mfBarPhi_Icc_of_nonempty ⟨0,
      zero_mem_mfBarPhi_of_c0 (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
        haFin hbFin haInf hbInf hc₀_pos (ht'.2.2.2.2.2.1 _).1 (ht'.2.2.2.2.2.1 _).2⟩
    have hl_mem : l t ((τ t).ζ e) ∈ barPhi t ((τ t).ζ e) := by
      change _ ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t _; rw [mfBarPhi_eq_Icc]
      exact ⟨le_rfl, hlu_z⟩
    have hu_mem : u t ((τ t).ζ e) ∈ barPhi t ((τ t).ζ e) := by
      change _ ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t _; rw [mfBarPhi_eq_Icc]
      exact ⟨hlu_z, le_rfl⟩
    have hall : ∀ φ ∈ barPhi t ((τ t).ζ e), δ_inf ≤ 1 + φ * (τ t).η e := fun φ hφ ↦ by
      by_cases hze0 : (τ t).ζ e = 0
      · simpa only [hze0] using he0 hze0 φ (hze0 ▸ hφ)
      · exact hez _ (he_act hze0) rfl φ hφ
    exact ⟨ht, hη1, hη2, hall _ hl_mem, hall _ hu_mem⟩
  have hSok_null : (𝕋.prod (νc.prod νi)) S_okᶜ = 0 := by
    have h1 : (𝕋.prod ν) S_okᶜ = 0 := ae_iff.mp hSok_ae_nu
    rwa [show 𝕋.prod ν = (lam : ℝ≥0∞) • 𝕋.prod (νc.prod νi) from by
      simp [ν, Measure.prod_smul_right], smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne')] at h1
  refine ⟨goodT, M, c₀, C_bar, S_ok, hgood_m, hgood_null, hc₀_pos, hCbar_pos, hgood,
    hSok_m, hSok_null, fun q hq ↦ ⟨hq.1, fun φ hφ ↦ ?_⟩⟩
  have hbar_q : mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf q.1 ((τ q.1).ζ q.2) =
      Set.Icc (l q.1 ((τ q.1).ζ q.2)) (u q.1 ((τ q.1).ζ q.2)) :=
    mfBarPhi_eq_Icc 𝕋 ν τ hη hζ aFin bFin aInf bInf _ _
  obtain ⟨hφl, hφu⟩ : φ ∈ Set.Icc (l q.1 ((τ q.1).ζ q.2)) (u q.1 ((τ q.1).ζ q.2)) := by
    rwa [← hbar_q]
  obtain ⟨ht_q, hη1, hηM, hlo_l, hlo_u⟩ := hq
  have hlo : δ_inf ≤ 1 + φ * (τ q.1).η q.2 := by
    rcases le_total 0 ((τ q.1).η q.2) with hη0 | hη0
    · linarith [mul_le_mul_of_nonneg_right hφl hη0]
    · linarith [mul_le_mul_of_nonpos_right hφu hη0]
  have ht_q' := (isGoodMFType_iff ν τ hη hζ M c₀ q.1).mp (hgood q.1 ht_q)
  have hφ_abs : |φ| ≤ c₀⁻¹ := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos
    ht_q'.2.2.2.2.2.1 hφ
  have hη_abs : |(τ q.1).η q.2| ≤ 1 + max 0 (1 + M_η) := by
    rw [abs_le]
    exact ⟨by linarith [le_max_left (0 : ℝ) (1 + M_η)],
      by linarith [le_max_right (0 : ℝ) (1 + M_η)]⟩
  have hhi : 1 + φ * (τ q.1).η q.2 ≤ C_hi := by
    have hmul : φ * (τ q.1).η q.2 ≤ c₀⁻¹ * (1 + max 0 (1 + M_η)) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul hφ_abs hη_abs (abs_nonneg _) (inv_nonneg.mpr hc₀_pos.le)))
    dsimp only [C_hi]; linarith
  have hpos : 0 < 1 + φ * (τ q.1).η q.2 := hδ_pos.trans_le hlo
  have hlog_lo : Real.log δ_inf ≤ Real.log (1 + φ * (τ q.1).η q.2) := Real.log_le_log hδ_pos hlo
  have hlog_hi : Real.log (1 + φ * (τ q.1).η q.2) ≤ Real.log C_hi := Real.log_le_log hpos hhi
  refine ⟨hlo, abs_le.mpr ⟨?_, ?_⟩⟩
  · dsimp only [C_bar]
    linarith [neg_abs_le (Real.log δ_inf), le_max_left |Real.log δ_inf| (Real.log C_hi)]
  · dsimp only [C_bar]
    linarith [le_max_right |Real.log δ_inf| (Real.log C_hi)]

private lemma slice_ec_ae_of_compl_null {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [MeasurableSpace Ei]
    {𝕋 : Measure T} {νc : Measure Ec} [SFinite νc] {νi : Measure Ei} [SFinite νi]
    {Good : Set (T × (Ec × Ei))} (hGood_m : MeasurableSet Good)
    (hGood_null : (𝕋.prod (νc.prod νi)) Goodᶜ = 0) {ec : Ec} (hec_pos : 0 < νc {ec}) :
    ∀ᵐ r : T × Ei ∂(𝕋.prod νi), (r.1, (ec, r.2)) ∈ Good := by
  have h1 : ∀ᵐ t ∂𝕋, ∀ᵐ e ∂(νc.prod νi), (t, e) ∈ Good :=
    (Measure.ae_prod_iff_ae_ae hGood_m).mp (ae_iff.mpr hGood_null)
  have h2 : ∀ᵐ t ∂𝕋, ∀ᵐ ei ∂νi, (t, (ec, ei)) ∈ Good := by
    filter_upwards [h1] with t ht
    have hm_t : MeasurableSet (Prod.mk t ⁻¹' Good) :=
      hGood_m.preimage (measurable_const.prodMk measurable_id)
    have hae_ec := (Measure.ae_prod_iff_ae_ae hm_t).mp ht
    by_contra hnot
    have hsub : ({ec} : Set Ec) ⊆ {ec' | ¬ ∀ᵐ ei ∂νi, (t, (ec', ei)) ∈ Good} := by
      intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact hnot
    exact hec_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_ec))
  have hm_r : MeasurableSet {r : T × Ei | (r.1, (ec, r.2)) ∈ Good} :=
    hGood_m.preimage (measurable_fst.prodMk
      ((measurable_const : Measurable fun _ : T × Ei ↦ ec).prodMk measurable_snd))
  exact (Measure.ae_prod_iff_ae_ae hm_r).mpr h2

end InfiniteSupportHelpers

/-! ### 2. Lemma 3.12 and Theorem 3.13 -/

section InfiniteTypeEquilibrium

/-- **Lemma 3.12 part 1 (`\label{lemma:K}`, `\eqref{eq:bdd_log}`, `main.tex` L1067–1071)**:
under `¬ HasFiniteMeasureSupport 𝕋`, there exists a constant `C_bar > 0` uniformly bounding
`|\log(1 + \pi^{\mathtt{t}}(\zeta^{\mathtt{t}}(e)) \eta^{\mathtt{t}}(e))| ≤ C_bar`
`(𝕋.prod (νc.prod νi))`-almost everywhere across all `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}`. -/
theorem mf_bdd_log_jump {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} (hinf : ¬ HasFiniteMeasureSupport 𝕋)
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    ∃ C_bar : ℝ, 0 < C_bar ∧ ∀ π : T → ℝ → ℝ, IsSignalDrivenMFStrategy barPhi π →
      ∀ᵐ q : T × (Ec × Ei) ∂(𝕋.prod (νc.prod νi)),
        |Real.log (1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2)| ≤ C_bar := by
  obtain ⟨_, _, _, C_bar, S_ok, _, _, _, hCbar_pos, _, _, hSok_null, hSok⟩ :=
    ae_all_inf_jump_bounds hinf hlam hτ hadm haFin hbFin haInf hbInf
  refine ⟨C_bar, hCbar_pos, fun π hπ ↦ ?_⟩
  have hπ_mem := ((isSignalDrivenMFStrategy_iff _ π).mp hπ).2
  have hae : ∀ᵐ q ∂(𝕋.prod (νc.prod νi)), q ∈ S_ok := by rw [ae_iff]; exact hSok_null
  exact hae.mono fun q hq ↦ ((hSok q hq).2 _ (hπ_mem q.1 ((τ q.1).ζ q.2))).2

/-- **Lemma 3.12 part 2 (`\label{lemma:K}`, `main.tex` L1067–1110)**:
under `¬ HasFiniteMeasureSupport 𝕋` and `[Finite Ec]`, there exists a nonempty compact convex
set `K ⊆ ℝ × (Ec → ℝ)` (with jump-mean upper bound `\exp(\bar{C})` rather than `\bar{C}`, and
`m(e^{\mathtt{c}})` in `\eqref{eq:selfmap_pi}`) such that:
1. For every `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}`, `(mfMeanCommonVol 𝕋 τ π, mfMeanJump 𝕋 νi τ π)`
   lies in `K` `νc`-a.e. (and on all of `Ec` whenever `∀ ec, 0 < νc {ec}`).
2. Every `m = (m0, mc) ∈ K` induces `π^\star_m ∈ \bar{\mathcal{A}}_{\mathrm{sig}}` agreeing
   `𝕋`-almost everywhere with `mfEnvBestResponse ... m0 mc`, and the induced environment map
   maps `K` into `K`. -/
theorem mfCompactEnvSet_exists {T Ec Ei : Type*} [MeasurableSpace T]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [Finite Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] (hinf : ¬ HasFiniteMeasureSupport 𝕋)
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi] {τ : T → InvestorType (Ec × Ei)}
    (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (hne_all : ∀ t z,
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ
        aFin bFin aInf bInf t z).Nonempty) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin aInf
    ∃ (C_bar : ℝ) (K : Set (ℝ × (Ec → ℝ))) (π_env : (ℝ × (Ec → ℝ)) → T → ℝ → ℝ),
      0 < C_bar ∧ K.Nonempty ∧ Convex ℝ K ∧ IsCompact K ∧
      (∀ π : T → ℝ → ℝ, IsSignalDrivenMFStrategy barPhi π →
        (∀ᵐ ec ∂νc, mfMeanJump 𝕋 νi τ π ec ∈ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar)) ∧
        (mfMeanCommonVol 𝕋 τ π,
          fun ec ↦ if 0 < νc {ec} then mfMeanJump 𝕋 νi τ π ec else 1) ∈ K ∧
        ((∀ ec : Ec, 0 < νc {ec}) → (mfMeanCommonVol 𝕋 τ π, mfMeanJump 𝕋 νi τ π) ∈ K)) ∧
      (∀ m ∈ K, IsSignalDrivenMFStrategy barPhi (π_env m) ∧
        (∀ᵐ t ∂𝕋, π_env m t = mfEnvBestResponse ν τ hτ.measurable_η hτ.measurable_ζ
          m.1 m.2 barPhi f_off t) ∧
        (mfMeanCommonVol 𝕋 τ (π_env m),
          fun ec ↦ if 0 < νc {ec} then mfMeanJump 𝕋 νi τ (π_env m) ec else 1) ∈ K) := by
  classical
  let _ := Fintype.ofFinite Ec
  dsimp only
  let ν := lam • νc.prod νi
  have : IsFiniteMeasure ν := isFiniteMeasure_smul_prod_inf lam νc νi
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  obtain ⟨goodT, M, c₀, C_bar, S_ok, hgood_m, hgood_null, hc₀_pos, hCbar_pos, hgood,
    hSok_m, hSok_null, hSok⟩ :=
    ae_all_inf_jump_bounds hinf hlam hτ hadm haFin hbFin haInf hbInf
  let C_m0 : ℝ := max 0 M * c₀⁻¹
  have hCm0_nn : 0 ≤ C_m0 := mul_nonneg (le_max_left 0 M) (inv_nonneg.mpr hc₀_pos.le)
  let K : Set (ℝ × (Ec → ℝ)) :=
    Set.Icc (-C_m0) C_m0 ×ˢ Set.univ.pi (fun _ : Ec ↦ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar))
  have h1_mem : (1 : ℝ) ∈ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar) :=
    ⟨(Real.exp_le_one_iff.mpr (by linarith)).trans le_rfl, Real.one_le_exp hCbar_pos.le⟩
  have hK_ne : K.Nonempty :=
    ⟨(0, fun _ ↦ 1), ⟨by linarith, hCm0_nn⟩, fun _ _ ↦ h1_mem⟩
  have hK_conv : Convex ℝ K :=
    (convex_Icc _ _).prod (convex_pi fun _ _ ↦ convex_Icc _ _)
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have h_env_in_K (π : T → ℝ → ℝ) (hπ : IsSignalDrivenMFStrategy barPhi π) :
      mfMeanCommonVol 𝕋 τ π ∈ Set.Icc (-C_m0) C_m0 ∧
      ∀ ec : Ec, 0 < νc {ec} →
        mfMeanJump 𝕋 νi τ π ec ∈ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar) := by
    have hπ' := (isSignalDrivenMFStrategy_iff barPhi π).mp hπ
    have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
    have hm0_bd : ∀ᵐ t ∂𝕋, ‖(τ t).σ₀ * π t 0‖ ≤ C_m0 := by
      filter_upwards [hgood_ae] with t ht
      have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp (hgood t ht)
      have hπ0 := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht'.2.2.2.2.2.1 (hπ'.2 t 0)
      have hσ₀ : (τ t).σ₀ ≤ max 0 M := le_max_of_le_right
        (by linarith [abs_nonneg (τ t).r, abs_nonneg (τ t).κ, (τ t).σ_nonneg, (τ t).α_pos,
          ht'.2.2.2.2.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ t).σ₀_nonneg]
      exact mul_le_mul hσ₀ hπ0 (abs_nonneg _) (le_max_left 0 M)
    have hm0_abs : |mfMeanCommonVol 𝕋 τ π| ≤ C_m0 := by
      rw [mfMeanCommonVol_def, ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const hm0_bd).trans_eq (by simp)
    refine ⟨abs_le.mp hm0_abs, fun ec hec_pos ↦ ?_⟩
    have hsl_ae := slice_ec_ae_of_compl_null hSok_m hSok_null hec_pos
    have hlog_bd : ∀ᵐ r : T × Ei ∂(𝕋.prod νi),
        |Real.log (1 + π r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2))| ≤ C_bar :=
      hsl_ae.mono fun r hr ↦ ((hSok _ hr).2 _ (hπ'.2 r.1 _)).2
    have hlog_m : Measurable fun r : T × Ei ↦
        Real.log (1 + π r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2)) := by
      have hm_ec : Measurable fun r : T × Ei ↦ (ec, r.2) :=
        (measurable_const : Measurable fun _ : T × Ei ↦ ec).prodMk measurable_snd
      exact Real.measurable_log.comp (measurable_const.add
        ((hπ'.1.comp (measurable_fst.prodMk (hζ.comp (measurable_fst.prodMk hm_ec)))).mul
          (hη.comp (measurable_fst.prodMk hm_ec))))
    have hlog_int : Integrable (fun r : T × Ei ↦
        Real.log (1 + π r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2))) (𝕋.prod νi) :=
      Integrable.of_bound hlog_m.aestronglyMeasurable C_bar
        (hlog_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
    have hint_abs : |∫ r : T × Ei,
        Real.log (1 + π r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2)) ∂(𝕋.prod νi)| ≤
        C_bar := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const
        (hlog_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])).trans_eq (by simp)
    rw [mfMeanJump_def]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hint_abs).1,
      Real.exp_le_exp.mpr (abs_le.mp hint_abs).2⟩
  let π_env (m : ℝ × (Ec → ℝ)) : T → ℝ → ℝ :=
    mfGoodEnvBestResponse goodT ν τ hη hζ m.1 m.2 barPhi f_off
  have hπ_env_sig (m : ℝ × (Ec → ℝ)) (hm : m ∈ K) :
      IsSignalDrivenMFStrategy barPhi (π_env m) :=
    isSignalDrivenMFStrategy_mfGoodEnvBestResponse hτ hgood_m hc₀_pos hgood
      haFin_m hbFin_m haFin hbFin haInf hbInf hne_all (Real.exp_pos (-C_bar))
      measurable_const (fun _ ↦ Real.one_le_exp hCbar_pos.le)
      (fun _ _ ↦ integrable_const _) m.1 (measurable_of_fintype_singleton m.2).aemeasurable
      (.of_forall fun ec ↦ hm.2 ec trivial)
  refine ⟨C_bar, K, π_env, hCbar_pos, hK_ne, hK_conv, hK_comp, fun π hπ ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨hm0, hmc⟩ := h_env_in_K π hπ
    have hae_pos : ∀ᵐ ec ∂νc, 0 < νc {ec} := by
      let Z0 : Finset Ec := Finset.univ.filter fun ec ↦ νc {ec} = 0
      have hZ0 : νc (Z0 : Set Ec) = 0 := by
        have heq : (Z0 : Set Ec) = ⋃ ec ∈ Z0, ({ec} : Set Ec) := by ext x; simp
        rw [heq]
        exact le_antisymm ((measure_biUnion_finset_le Z0 _).trans_eq
          (Finset.sum_eq_zero fun ec hec ↦ (Finset.mem_filter.mp hec).2)) bot_le
      exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hZ0) fun ec hec ↦
        pos_iff_ne_zero.mpr fun h0 ↦ hec (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ec, h0⟩))
    refine ⟨hae_pos.mono fun ec hec ↦ hmc ec hec,
      ⟨hm0, fun ec _ ↦ by dsimp only; split_ifs with hp <;> [exact hmc ec hp; exact h1_mem]⟩,
      fun hall ↦ ⟨hm0, fun ec _ ↦ hmc ec (hall ec)⟩⟩
  · have hsig := hπ_env_sig m hm
    obtain ⟨hm0, hmc⟩ := h_env_in_K (π_env m) hsig
    have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
    exact ⟨hsig, hgood_ae.mono fun t ht ↦
      mfGoodEnvBestResponse_of_mem ht ν τ hη hζ m.1 m.2 barPhi f_off,
      ⟨hm0, fun ec _ ↦ by dsimp only; split_ifs with hp <;> [exact hmc ec hp; exact h1_mem]⟩⟩

/-- **Existence of a signal-driven mean-field equilibrium for infinitely many investor types and
finitely many common jump marks (`Theorem 3.13`,
`main.tex` L1113–1135)**:
under `Assumption 3.1` (`IsAdmissibleMFTypeDist`), `¬ HasFiniteMeasureSupport 𝕋`, `[Finite Ec]`,
`L¹(𝕋)` initial CRRA relative utility integrability `hu0_int`, and nonemptiness of `barPhi t z`,
there exists a signal-driven mean-field equilibrium `π_star`. -/
theorem mfEquilibrium_exists_of_not_hasFiniteMeasureSupport {T Ω Ec Ei : Type*}
    [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec] [Finite Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] (hinf : ¬ HasFiniteMeasureSupport 𝕋)
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    (hu0_int : Integrable (fun t ↦ relUtilityReal (τ t).α (τ t).θ (τ t).x₀ (mfMeanX0 𝕋 τ)) 𝕋)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (hne_all : ∀ t z,
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ
        aFin bFin aInf bInf t z).Nonempty)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    let mF0 : MeasurableSpace (T × Ω) :=
      (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
    ∃ π_star : T → ℝ → ℝ,
      IsSignalDrivenMFEquilibrium 𝕋 P mF0 hW hW0 N τ T_hor barPhi π_star := by
  classical
  let _ := Fintype.ofFinite Ec
  dsimp only
  let ν := lam • νc.prod νi
  have : IsFiniteMeasure ν := isFiniteMeasure_smul_prod_inf lam νc νi
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  obtain ⟨goodT, M, c₀, C_bar, S_ok, hgood_m, hgood_null, hc₀_pos, hCbar_pos, hgood,
    hSok_m, hSok_null, hSok⟩ :=
    ae_all_inf_jump_bounds hinf hlam hτ hadm haFin hbFin haInf hbInf
  let C_m0 : ℝ := max 0 M * c₀⁻¹
  have hCm0_nn : 0 ≤ C_m0 := mul_nonneg (le_max_left 0 M) (inv_nonneg.mpr hc₀_pos.le)
  let EnvSpace := ℝ × (Ec → ℝ)
  let K : Set EnvSpace :=
    Set.Icc (-C_m0) C_m0 ×ˢ Set.univ.pi (fun _ : Ec ↦ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar))
  have h1_mem : (1 : ℝ) ∈ Set.Icc (Real.exp (-C_bar)) (Real.exp C_bar) :=
    ⟨(Real.exp_le_one_iff.mpr (by linarith)).trans le_rfl, Real.one_le_exp hCbar_pos.le⟩
  have hK_ne : K.Nonempty := ⟨(0, fun _ ↦ 1), ⟨by linarith, hCm0_nn⟩, fun _ _ ↦ h1_mem⟩
  have hK_conv : Convex ℝ K := (convex_Icc _ _).prod (convex_pi fun _ _ ↦ convex_Icc _ _)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let π_env (m : EnvSpace) : T → ℝ → ℝ :=
    mfGoodEnvBestResponse goodT ν τ hη hζ m.1 m.2 barPhi f_off
  have hπ_env_sig (m : EnvSpace) (hm : m ∈ K) :
      IsSignalDrivenMFStrategy barPhi (π_env m) :=
    isSignalDrivenMFStrategy_mfGoodEnvBestResponse hτ hgood_m hc₀_pos hgood
      haFin_m hbFin_m haFin hbFin haInf hbInf hne_all (Real.exp_pos (-C_bar))
      measurable_const (fun _ ↦ Real.one_le_exp hCbar_pos.le)
      (fun _ _ ↦ integrable_const _) m.1 (measurable_of_fintype_singleton m.2).aemeasurable
      (.of_forall fun ec ↦ hm.2 ec trivial)
  let γ_env (m : EnvSpace) : EnvSpace :=
    (mfMeanCommonVol 𝕋 τ (π_env m),
      fun ec ↦ if 0 < νc {ec} then mfMeanJump 𝕋 νi τ (π_env m) ec else 1)
  have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
  have hmaps : Set.MapsTo γ_env K K := by
    intro m hm
    have hπ' := (isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)
    have hm0_bd : ∀ᵐ t ∂𝕋, ‖(τ t).σ₀ * π_env m t 0‖ ≤ C_m0 := by
      filter_upwards [hgood_ae] with t ht
      have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp (hgood t ht)
      have hπ0 := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht'.2.2.2.2.2.1 (hπ'.2 t 0)
      have hσ₀ : (τ t).σ₀ ≤ max 0 M := le_max_of_le_right
        (by linarith [abs_nonneg (τ t).r, abs_nonneg (τ t).κ, (τ t).σ_nonneg, (τ t).α_pos,
          ht'.2.2.2.2.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ t).σ₀_nonneg]
      exact mul_le_mul hσ₀ hπ0 (abs_nonneg _) (le_max_left 0 M)
    have hm0_abs : |mfMeanCommonVol 𝕋 τ (π_env m)| ≤ C_m0 := by
      rw [mfMeanCommonVol_def, ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const hm0_bd).trans_eq (by simp)
    refine ⟨abs_le.mp hm0_abs, fun ec _ ↦ ?_⟩
    dsimp only [γ_env]
    split_ifs with hec_pos
    · have hsl_ae := slice_ec_ae_of_compl_null hSok_m hSok_null hec_pos
      have hlog_bd : ∀ᵐ r : T × Ei ∂(𝕋.prod νi),
          ‖Real.log (1 + π_env m r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2))‖ ≤ C_bar :=
        hsl_ae.mono fun r hr ↦ by
          rw [Real.norm_eq_abs]; exact ((hSok _ hr).2 _ (hπ'.2 r.1 _)).2
      have hint_abs : |∫ r : T × Ei,
          Real.log (1 + π_env m r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2)) ∂(𝕋.prod νi)| ≤
          C_bar := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const hlog_bd).trans_eq (by simp)
      rw [mfMeanJump_def]
      exact ⟨Real.exp_le_exp.mpr (abs_le.mp hint_abs).1,
        Real.exp_le_exp.mpr (abs_le.mp hint_abs).2⟩
    · exact h1_mem
  -- Berge continuity of `m ↦ π_env m t z` on `K` for every `t ∈ goodT` and `z : ℝ`.
  have hπ_cont_on_K (t : T) (ht : t ∈ goodT) (z : ℝ) :
      ContinuousOn (fun m : EnvSpace ↦ π_env m t z) K := by
    have hgt := hgood t ht
    have hmc_meas : ∀ m ∈ K, AEMeasurable m.2 νc :=
      fun m _ ↦ (measurable_of_fintype_singleton m.2).aemeasurable
    have hmc_cont : ∀ᵐ ec ∂νc, ContinuousOn (fun m : EnvSpace ↦ m.2 ec) K :=
      .of_forall fun ec ↦ ((continuous_apply ec).comp continuous_snd).continuousOn
    have hmc_bdd : ∀ᵐ ec ∂νc, ∀ m ∈ K,
        Real.exp (-C_bar) ≤ m.2 ec ∧ m.2 ec ≤ Real.exp C_bar :=
      .of_forall fun ec m hm ↦ hm.2 ec trivial
    by_cases hz0 : z = 0
    · subst hz0
      have heq : (fun m : EnvSpace ↦ π_env m t 0) =
          fun m ↦ mfEnvBestResponseZero ν τ m.1 m.2 barPhi t := by
        ext m; simp [π_env, ht]
      rw [heq]
      exact continuousOn_mfEnvBestResponseZero (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
        (Real.exp_pos (-C_bar)) measurable_const (fun _ ↦ Real.one_le_exp hCbar_pos.le)
        (fun _ _ ↦ integrable_const _) continuous_fst.continuousOn hmc_meas hmc_cont hmc_bdd
    · by_cases hrg : z ∈ Set.range (τ t).ζ
      · have heq : (fun m : EnvSpace ↦ π_env m t z) =
            fun m ↦ mfEnvBestResponseNonzero ν τ hη hζ m.2 barPhi t z := by
          ext m; simp [π_env, ht, hz0, hrg]
        rw [heq]
        exact continuousOn_mfEnvBestResponseNonzero (𝕋 := 𝕋) hc₀_pos hgt haFin hbFin haInf hbInf
          (Real.exp_pos (-C_bar)) measurable_const (fun _ ↦ Real.one_le_exp hCbar_pos.le)
          (fun _ _ ↦ integrable_const _) hz0 hmc_meas hmc_cont hmc_bdd
      · have heq : (fun m : EnvSpace ↦ π_env m t z) = fun _ ↦ f_off t z := by
          ext m; simp [π_env, ht, hz0, hrg]
        rw [heq]; exact continuousOn_const
  -- Continuity of `γ_env` on `K`.
  have hcont_γ : ContinuousOn γ_env K := by
    refine ContinuousOn.prodMk ?_ (continuousOn_pi.mpr fun ec ↦ ?_)
    · simp_rw [mfMeanCommonVol_def]
      refine continuousOn_integral_of_dominated_inf (bound := fun _ ↦ C_m0) ?_
        (integrable_const C_m0) ?_ ?_
      · intro m hm
        have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)).1
        exact (hτ.measurable_σ₀.mul (hπ_m.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · intro m hm
        have hπ_mem := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)).2
        filter_upwards [hgood_ae] with t ht
        have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp (hgood t ht)
        have hπ0 := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht'.2.2.2.2.2.1
          (hπ_mem t 0)
        have hσ₀ : (τ t).σ₀ ≤ max 0 M := le_max_of_le_right
          (by linarith [abs_nonneg (τ t).r, abs_nonneg (τ t).κ, (τ t).σ_nonneg, (τ t).α_pos,
            ht'.2.2.2.2.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ t).σ₀_nonneg]
        exact mul_le_mul hσ₀ hπ0 (abs_nonneg _) (le_max_left 0 M)
      · filter_upwards [hgood_ae] with t ht
        exact continuousOn_const.mul (hπ_cont_on_K t ht 0)
    · by_cases hec_pos : 0 < νc {ec}
      · simp only [hec_pos, ↓reduceIte]
        have hsl_ae := slice_ec_ae_of_compl_null hSok_m hSok_null hec_pos
        have hint_cont : ContinuousOn (fun m : EnvSpace ↦ ∫ r : T × Ei,
            Real.log (1 + π_env m r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2)) ∂(𝕋.prod νi))
            K := by
          refine continuousOn_integral_of_dominated_inf (bound := fun _ ↦ C_bar) ?_
            (integrable_const C_bar) ?_ ?_
          · intro m hm
            have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)).1
            have hm_ec : Measurable fun r : T × Ei ↦ (ec, r.2) :=
              (measurable_const : Measurable fun _ : T × Ei ↦ ec).prodMk measurable_snd
            exact (Real.measurable_log.comp (measurable_const.add
              ((hπ_m.comp (measurable_fst.prodMk (hζ.comp (measurable_fst.prodMk hm_ec)))).mul
                (hη.comp (measurable_fst.prodMk hm_ec))))).aestronglyMeasurable
          · intro m hm
            have hπ_mem := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)).2
            filter_upwards [hsl_ae] with r hr
            rw [Real.norm_eq_abs]
            exact ((hSok _ hr).2 _ (hπ_mem r.1 _)).2
          · filter_upwards [hsl_ae] with r hr
            have hgt_r := (hSok _ hr).1
            have hinner : ContinuousOn (fun m : EnvSpace ↦
                1 + π_env m r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2)) K :=
              continuousOn_const.add ((hπ_cont_on_K r.1 hgt_r _).mul continuousOn_const)
            refine ContinuousOn.log hinner fun m hm ↦ ?_
            have hπ_mem := ((isSignalDrivenMFStrategy_iff barPhi _).mp (hπ_env_sig m hm)).2
            exact ((lt_min haInf.1 hbInf.1).trans_le ((hSok _ hr).2 _ (hπ_mem r.1 _)).1).ne'
        have heq_mj : (fun m : EnvSpace ↦ mfMeanJump 𝕋 νi τ (π_env m) ec) =
            fun m ↦ Real.exp (∫ r : T × Ei,
              Real.log (1 + π_env m r.1 ((τ r.1).ζ (ec, r.2)) * (τ r.1).η (ec, r.2))
                ∂(𝕋.prod νi)) := by ext m; rw [mfMeanJump_def]
        rw [heq_mj]; exact Real.continuous_exp.comp_continuousOn hint_cont
      · simp only [hec_pos, ↓reduceIte]; exact continuousOn_const
  let γ : C(↥K, ↥K) :=
    ⟨hmaps.restrict γ_env K K,
      (continuousOn_iff_continuous_domRestrict.mp hcont_γ).subtype_mk _⟩
  obtain ⟨m_star, hm_fix⟩ :=
    schauderFixedPoint_compactConvex hK_comp hK_conv hK_ne γ
  have hm_eq : γ_env m_star.1 = m_star.1 := congrArg Subtype.val hm_fix
  have hm0_eq : mfMeanCommonVol 𝕋 τ (π_env m_star.1) = m_star.1.1 := congrArg Prod.fst hm_eq
  have hmc_eq_ae : mfMeanJump 𝕋 νi τ (π_env m_star.1) =ᵐ[νc] m_star.1.2 := by
    let Z0 : Finset Ec := Finset.univ.filter fun ec ↦ νc {ec} = 0
    have hZ0 : νc (Z0 : Set Ec) = 0 := by
      have heq : (Z0 : Set Ec) = ⋃ ec ∈ Z0, ({ec} : Set Ec) := by ext x; simp
      rw [heq]
      exact le_antisymm ((measure_biUnion_finset_le Z0 _).trans_eq
        (Finset.sum_eq_zero fun ec hec ↦ (Finset.mem_filter.mp hec).2)) bot_le
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hZ0) fun ec hec ↦ ?_
    have hp : 0 < νc {ec} := pos_iff_ne_zero.mpr fun h0 ↦
      hec (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ ec, h0⟩))
    have h2 := congrFun (congrArg Prod.snd hm_eq) ec
    dsimp only [γ_env] at h2
    simpa [hp] using h2
  let π_star : T → ℝ → ℝ := π_env m_star.1
  have hπ_star_sig : IsSignalDrivenMFStrategy barPhi π_star := hπ_env_sig m_star.1 m_star.2
  have hπ_star_self : π_star = mfGoodBestResponse goodT 𝕋 ν νi τ hη hζ barPhi f_off π_star := by
    have hcongr := mfGoodEnvBestResponse_congr_ae_nuc (lam := lam) (νi := νi) goodT τ hη hζ
      m_star.1.1 hmc_eq_ae.symm barPhi f_off
    ext t z
    simp only [π_star, π_env, mfGoodBestResponse_apply, hm0_eq]
    exact congrFun (congrFun hcongr t) z
  obtain ⟨π_opt, hπ_opt_sig, hπ_opt_ae, _, _, h_opt_all, _⟩ :=
    mfBestResponse_isOptimal hlam hDrv hτ hadm hu0_int
      haFin_m hbFin_m haFin hbFin haInf hbInf hπ_star_sig T_hor
  have hπ_eq_opt_ae : ∀ᵐ t ∂𝕋, π_star t = π_opt t := by
    filter_upwards [hgood_ae, hπ_opt_ae] with t ht hopt
    have h1 : π_star t = mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π_star t := by
      conv_lhs => rw [hπ_star_self]
      ext z; simp only [mfGoodBestResponse_apply, mfBestResponse_apply,
        mfGoodEnvBestResponse_of_mem ht]
    exact h1.trans hopt.symm
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  let mF0 : MeasurableSpace (T × Ω) :=
    (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
      (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
        (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
        (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
  have hobj_star_eq_opt :
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
        (mfSignalDrivenLift T Ω π_star) =
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_opt)
        (mfSignalDrivenLift T Ω π_star) := by
    have h1 := (mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm hu0_int
      haFin hbFin haInf hbInf hπ_star_sig (hπ_star_sig.isAdmissibleMFStrategy_lift ℱ T_hor)).2
    have h2 := (mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm hu0_int
      haFin hbFin haInf hbInf hπ_star_sig (hπ_opt_sig.isAdmissibleMFStrategy_lift ℱ T_hor)).2
    have hcond_eq := mfGeometricMeanWealth_eq_exp_condExp_log hlam hDrv T_hor τ hτ hadm
      haFin hbFin haInf hbInf hπ_star_sig T_hor le_rfl
    have hae_u (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) :
        (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π_star) T_hor p))
          =ᵐ[𝕋.prod P]
        fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π_star T_hor p.2) :=
      hcond_eq.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [mfObjective_def, integral_congr_ae (hae_u _), h1,
      mfObjective_def, integral_congr_ae (hae_u _), h2]
    refine integral_congr_ae (hπ_eq_opt_ae.mono fun t ht ↦ ?_)
    dsimp only
    have hsl : mfSliceStrategy (mfSignalDrivenLift T Ω π_star) t =
        mfSliceStrategy (mfSignalDrivenLift T Ω π_opt) t := by
      ext q; simp [mfSliceStrategy_apply, mfSignalDrivenLift_apply, ht]
    rw [hsl]
  refine ⟨π_star, (isSignalDrivenMFEquilibrium_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hπ_star_sig, (isMFEquilibrium_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hπ_star_sig.isAdmissibleMFStrategy_lift ℱ T_hor, fun φ_hat hφ ↦ ?_⟩⟩⟩
  rw [hobj_star_eq_opt]
  exact (h_opt_all φ_hat hφ).2

end InfiniteTypeEquilibrium

/-! ### 3. Continuum-Type Intended-Domain Equilibrium Witness -/

section InfiniteSupportWitness

scoped instance instIsFiniteMeasureUnitTwoTypeProd :
    IsFiniteMeasure ((1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)) :=
  ⟨by
    have := isProbabilityMeasure_twoTypeDist (pA := 0.5) (by norm_num)
    rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩

private lemma unitInterval_volume_singleton (u : unitInterval) :
    (volume : Measure unitInterval) {u} = 0 := by
  rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
  · refine measure_mono_null (s := {u}) (t := Set.Iic u) (fun v hv ↦ ?_)
      (by rw [unitInterval.volume_Iic, ← hu0, ENNReal.ofReal_zero])
    simp only [Set.mem_singleton_iff] at hv; subst hv; exact le_rfl
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    let δ : ℝ := min (u : ℝ) (ε : ℝ)
    have hδ_pos : 0 < δ := lt_min hu_pos (NNReal.coe_pos.mp hε)
    let w : unitInterval := ⟨(u : ℝ) - δ, by linarith [min_le_left (u : ℝ) (ε : ℝ)],
      by linarith [u.2.2]⟩
    have hsub : ({u} : Set unitInterval) ⊆ Set.Iic u \ Set.Iic w := by
      intro v hv; simp only [Set.mem_singleton_iff] at hv; rw [hv]
      exact ⟨le_rfl, fun hle ↦ by change (u : ℝ) ≤ (u : ℝ) - δ at hle; linarith⟩
    have hw_le : w ≤ u := show (w : ℝ) ≤ (u : ℝ) by dsimp [w]; linarith
    calc (volume : Measure unitInterval) {u}
        ≤ (volume : Measure unitInterval) (Set.Iic u \ Set.Iic w) := measure_mono hsub
      _ = ENNReal.ofReal (u : ℝ) - ENNReal.ofReal (w : ℝ) := by
          rw [measure_sdiff (Set.Iic_subset_Iic.mpr hw_le) measurableSet_Iic.nullMeasurableSet
            (measure_ne_top _ _), unitInterval.volume_Iic, unitInterval.volume_Iic]
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_sub _ w.2.1]
          congr 1; dsimp [w]; ring
      _ ≤ 0 + ε := by
          rw [zero_add]
          exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_coe_nnreal

/-- Lebesgue measure on `unitInterval` does not have finite measure support (`|supp 𝕋| = ∞`). -/
theorem unitInterval_volume_not_hasFiniteMeasureSupport :
    ¬ HasFiniteMeasureSupport (volume : Measure unitInterval) := by
  intro hfin
  obtain ⟨S, hS_compl⟩ := hasFiniteMeasureSupport_iff.mp hfin
  have hS_zero : (volume : Measure unitInterval) (S : Set unitInterval) = 0 := by
    have heq : (S : Set unitInterval) = ⋃ u ∈ S, ({u} : Set unitInterval) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_coe]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu⟩
    rw [heq]
    exact le_antisymm ((measure_biUnion_finset_le S _).trans_eq
      (Finset.sum_eq_zero fun u _ ↦ unitInterval_volume_singleton u)) bot_le
  have huniv : (volume : Measure unitInterval) Set.univ = 0 := by
    rw [← Set.union_compl_self (S : Set unitInterval)]
    exact measure_union_null hS_zero hS_compl
  exact one_ne_zero ((measure_univ (μ := (volume : Measure unitInterval))).symm.trans huniv)

/-- Symmetric binary stock jump size `η(e) = ±1/2` on `Bool × Bool`. -/
def continuumJumpEta (e : Bool × Bool) : ℝ :=
  if e.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

/-- Binary jump-arrival signal `ζ(e) ∈ {0, 1}` on `Bool × Bool`. -/
def continuumJumpZeta (e : Bool × Bool) : ℝ :=
  if e.2 then (1 : ℝ) else 0

private lemma continuumJump_nu_singleton_pos (b₁ b₂ : Bool) :
    0 < ((1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)) {(b₁, b₂)} := by
  have hb (b : Bool) : 0 < (twoTypeDist 0.5) {b} := by
    rw [twoTypeDist_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    cases b <;> simp <;> norm_num
  have hsing : ({(b₁, b₂)} : Set (Bool × Bool)) = ({b₁} : Set Bool) ×ˢ ({b₂} : Set Bool) := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [smul_apply, hsing, Measure.prod_prod, one_smul]
  exact ENNReal.mul_pos (hb b₁).ne' (hb b₂).ne'

/-- Reusable essential jump bounds `mfEtaOver ≥ 1/2` and `mfEtaUnder ≤ -1/2` for any investor-type
family on `Bool × Bool` with jump `continuumJumpEta` and signal `continuumJumpZeta`. -/
theorem continuumJump_mfEta_bounds {T : Type*} [MeasurableSpace T]
    (τ : T → InvestorType (Bool × Bool))
    (hη_eq : ∀ t, (τ t).η = continuumJumpEta)
    (hζ_eq : ∀ t, (τ t).ζ = continuumJumpZeta)
    (hη : Measurable (Function.uncurry (fun t ↦ (τ t).η)))
    (hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))) (t : T) (z : ℝ) :
    let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
    ((1 / 2 : ℝ) : EReal) ≤ mfEtaOver ν τ hη hζ t z ∧
      mfEtaUnder ν τ hη hζ t z ≤ ((-(1 / 2 : ℝ)) : EReal) := by
  dsimp only
  let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
  have h_ess (μ : Measure (Bool × Bool)) (b : Bool)
      (hpos_t : 0 < μ {(true, b)}) (hpos_f : 0 < μ {(false, b)}) :
      ((1 / 2 : ℝ) : EReal) ≤ jumpEssSup μ (τ t).η ∧
        jumpEssInf μ (τ t).η ≤ ((-(1 / 2 : ℝ)) : EReal) := by
    rw [hη_eq t]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hae : ∀ᵐ e ∂μ, (continuumJumpEta e : EReal) < ((1 / 2 : ℝ) : EReal) :=
        (ae_le_essSup (f := fun e ↦ (continuumJumpEta e : EReal))).mono fun _ h ↦
          lt_of_le_of_lt h (jumpEssSup_def μ continuumJumpEta ▸ hlt)
      exact hpos_t.ne' (measure_mono_null (fun e he ↦ by
        simp only [Set.mem_singleton_iff] at he; subst he; simp [continuumJumpEta])
        (ae_iff.mp hae))
    · by_contra hgt; push Not at hgt
      have hae : ∀ᵐ e ∂μ, ((-(1 / 2 : ℝ)) : EReal) < (continuumJumpEta e : EReal) :=
        (ae_essInf_le (f := fun e ↦ (continuumJumpEta e : EReal))).mono fun _ h ↦
          lt_of_lt_of_le (jumpEssInf_def μ continuumJumpEta ▸ hgt) h
      exact hpos_f.ne' (measure_mono_null (fun e he ↦ by
        simp only [Set.mem_singleton_iff] at he; subst he; simp [continuumJumpEta]; norm_num)
        (ae_iff.mp hae))
  have hS0_pos (b₁ : Bool) : 0 < ν ({e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} ∩ {(b₁, false)}) := by
    refine (continuumJump_nu_singleton_pos b₁ false).trans_le (measure_mono fun e he ↦ ?_)
    simp only [Set.mem_singleton_iff] at he; subst he
    cases b₁ <;> norm_num [hζ_eq t, hη_eq t, continuumJumpZeta, continuumJumpEta]
  by_cases hz0 : z = 0
  · subst hz0
    rw [mfEtaOver_zero, mfEtaUnder_zero]
    refine h_ess _ false ?_ ?_ <;>
      [rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_comm];
       rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_comm]] <;>
      exact hS0_pos _
  · rw [mfEtaOver_of_ne_zero _ _ _ _ _ hz0, mfEtaUnder_of_ne_zero _ _ _ _ _ hz0]
    by_cases hpos_z : 0 < ν {e | (τ t).ζ e = z}
    · have hz1 : z = 1 := by
        by_contra hne1
        refine hpos_z.ne' (measure_mono_null (fun e (he : (τ t).ζ e = z) ↦ ?_) measure_empty)
        rw [hζ_eq t] at he; dsimp [continuumJumpZeta] at he
        split_ifs at he with h2
        · exact hne1 he.symm
        · exact hz0 he.symm
      subst hz1
      rw [mfTypeKernel_of_ne_zero_of_pos _ _ _ _ hz0 hpos_z]
      have h_smul (b₁ : Bool) :
          0 < ((ν {e | (τ t).ζ e = 1})⁻¹ • ν.restrict {e | (τ t).ζ e = 1}) {(b₁, true)} := by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _)]
        refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) ?_
        refine ((continuumJump_nu_singleton_pos b₁ true).trans_le
          (measure_mono fun e he ↦ ?_)).ne'
        simp only [Set.mem_singleton_iff] at he; subst he
        exact ⟨rfl, by simp [hζ_eq t, continuumJumpZeta]⟩
      exact h_ess _ true (h_smul true) (h_smul false)
    · have hna : ν {e | (τ t).ζ e ≠ 0 ∧ ν {e' | (τ t).ζ e' = (τ t).ζ e} = 0} = 0 := by
        refine measure_mono_null (fun e ⟨_, h0⟩ ↦ ?_) measure_empty
        exact (continuumJump_nu_singleton_pos e.1 e.2).ne'
          (measure_mono_null (fun e' he' ↦ by
            simp only [Set.mem_singleton_iff] at he'; subst he'; rfl) h0)
      have hpos0 : 0 < ν {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} :=
        (hS0_pos true).trans_le (measure_mono Set.inter_subset_left)
      have hfb : mfTypeKernel ν τ hη hζ (t, z) =
          (ν {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0})⁻¹ •
            ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0} := by
        rw [mfTypeKernel_def]
        exact paramSignalKernel_eq_unsignaled_fallback ν _ _ hη hζ
          (nonpos_iff_eq_zero.mp (not_lt.mp hpos_z)) hna hpos0
      rw [hfb]
      have h_smul0 (b₁ : Bool) :
          0 < ((ν {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0})⁻¹ •
            ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}) {(b₁, false)} := by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _),
          Set.inter_comm]
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hS0_pos b₁).ne'
      exact h_ess _ false (h_smul0 true) (h_smul0 false)

/-- Uncountable continuum of heterogeneous investor types on `T = unitInterval` with
`α(t) = 2 + t ∈ [2, 3]` and `θ(t) = t / 2 ∈ [0, 1/2]`. -/
def continuumBenchParam (t : unitInterval) : InvestorType (Bool × Bool) where
  x₀ := 1
  r := 0.02
  κ := 0.08
  σ := 0.2
  σ₀ := 0.3
  η := continuumJumpEta
  ζ := continuumJumpZeta
  α := 2 + (t : ℝ)
  θ := (1 / 2 : ℝ) * (t : ℝ)
  η_meas := .of_discrete
  ζ_meas := .of_discrete
  x₀_pos := one_pos
  σ_nonneg := by norm_num
  σ₀_nonneg := by norm_num
  α_pos := by linarith [t.2.1]
  α_ne_one := by linarith [t.2.1]
  θ_nonneg := by linarith [t.2.1]
  θ_le_one := by linarith [t.2.2]

theorem continuumBenchParam_injective : Function.Injective continuumBenchParam := by
  intro t₁ t₂ h
  have hα : (continuumBenchParam t₁).α = (continuumBenchParam t₂).α := congrArg InvestorType.α h
  exact Subtype.ext (by dsimp [continuumBenchParam] at hα; linarith)

theorem continuumBench_isMeasurableTypeParam : IsMeasurableTypeParam continuumBenchParam := by
  rw [isMeasurableTypeParam_iff]
  exact ⟨measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
    measurable_const.add continuous_subtype_val.measurable,
    measurable_const.mul continuous_subtype_val.measurable,
    Measurable.comp .of_discrete measurable_snd,
    Measurable.comp .of_discrete measurable_snd⟩

/-- Concrete non-vacuity witness for `Theorem thm:mean_field_equilibrium`: on the continuum type
space `(unitInterval, volume)` (`¬ HasFiniteMeasureSupport volume`, with `continuumBenchParam`
injective), all hypotheses of `mfEquilibrium_exists_of_not_hasFiniteMeasureSupport` hold and a
signal-driven mean-field equilibrium exists. -/
theorem exists_mfEquilibrium_infinite_support_nonempty (T_hor : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Bool → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × (Bool × Bool)))
      (hDrv : HasMeanFieldDrivers P ℱ B N
        ((1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)))
      (π_star : unitInterval → ℝ → ℝ),
      let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
      let hτ := continuumBench_isMeasurableTypeParam
      let barPhi := mfBarPhi (volume : Measure unitInterval) ν continuumBenchParam
        hτ.measurable_η hτ.measurable_ζ (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2)
      let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
      let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
      let mF0 : MeasurableSpace (unitInterval × Ω) :=
        (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
          (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
            (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
            (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap
          (Prod.snd : unitInterval × Ω → Ω)
      ¬ HasFiniteMeasureSupport (volume : Measure unitInterval) ∧
        Function.Injective continuumBenchParam ∧
        IsSignalDrivenMFEquilibrium (volume : Measure unitInterval) P mF0 hW hW0 N
          continuumBenchParam T_hor barPhi π_star := by
  let ν := (1 : ℝ≥0) • (twoTypeDist 0.5).prod (twoTypeDist 0.5)
  have := isProbabilityMeasure_twoTypeDist (pA := 0.5) (by norm_num)
  have : SigmaFinite ν := inferInstance
  obtain ⟨Ω, mΩ, P, ℱ, B, N, hDrv⟩ := exists_hasMeanFieldDrivers ν
  let hτ := continuumBench_isMeasurableTypeParam
  have hbds (t : unitInterval) (z : ℝ) :=
    continuumJump_mfEta_bounds continuumBenchParam (fun _ ↦ rfl) (fun _ ↦ rfl)
      hτ.measurable_η hτ.measurable_ζ t z
  have hadm : IsAdmissibleMFTypeDist (volume : Measure unitInterval) ν continuumBenchParam
      hτ.measurable_η hτ.measurable_ζ := by
    rw [isAdmissibleMFTypeDist_iff]
    refine ⟨.of_forall fun t ↦ ?_, .of_forall fun t z _ ↦ ?_, .of_forall fun _ ↦ Set.toFinite _,
      ⟨⟨4, .of_forall fun t ↦ ?_⟩, by simp [continuumBenchParam]⟩,
      ⟨1 / 2, by norm_num, .of_forall fun t z ↦ hbds t z⟩,
      ⟨fun hfin ↦ absurd hfin unitInterval_volume_not_hasFiniteMeasureSupport,
       fun _ ↦ ⟨1 / 2, .of_forall fun q ↦ by
         rcases q.2 with ⟨b1, b2⟩
         cases b1 <;> norm_num [continuumBenchParam, continuumJumpEta]⟩⟩⟩
    · rw [nonnegJumpCond_iff]
      exact measure_mono_null (fun e (he : (continuumBenchParam t).η e < -1) ↦ by
        rcases e with ⟨b1, b2⟩
        cases b1 <;> norm_num [continuumBenchParam, continuumJumpEta] at he) measure_empty
    · exact ⟨lt_of_le_of_lt (hbds t z).2 (by norm_num),
        lt_of_lt_of_le (by norm_num) (hbds t z).1⟩
    · dsimp [continuumBenchParam]
      rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
      linarith [t.2.2]
  have hu0_int : Integrable (fun t : unitInterval ↦
      relUtilityReal (continuumBenchParam t).α (continuumBenchParam t).θ (continuumBenchParam t).x₀
        (mfMeanX0 (volume : Measure unitInterval) continuumBenchParam)) volume := by
    have hx0_mean : mfMeanX0 (volume : Measure unitInterval) continuumBenchParam = 1 := by
      simp [mfMeanX0_def, continuumBenchParam]
    have heq : (fun t : unitInterval ↦ relUtilityReal (continuumBenchParam t).α
        (continuumBenchParam t).θ (continuumBenchParam t).x₀
        (mfMeanX0 (volume : Measure unitInterval) continuumBenchParam)) =
        fun t : unitInterval ↦ -(1 + (t : ℝ))⁻¹ := by
      ext t; rw [hx0_mean, relUtilityReal_apply]
      dsimp [continuumBenchParam]
      rw [Real.one_rpow, mul_one, Real.one_rpow]
      have hne : (1 : ℝ) + (t : ℝ) ≠ 0 := by linarith [t.2.1]
      have hne2 : (1 : ℝ) - (2 + (t : ℝ)) ≠ 0 := by linarith [t.2.1]
      field_simp [hne, hne2]; ring
    rw [heq]
    exact Integrable.of_bound
      (measurable_const.add continuous_subtype_val.measurable).inv.neg.aestronglyMeasurable 1
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (by linarith [t.2.1]))]
        exact inv_le_one_of_one_le₀ (by linarith [t.2.1]))
  have hne_all (t : unitInterval) (z : ℝ) :
      (mfBarPhi (volume : Measure unitInterval) ν continuumBenchParam hτ.measurable_η
        hτ.measurable_ζ (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (1 / 2) (1 / 2) t z).Nonempty :=
    ⟨0, zero_mem_mfBarPhi_of_c0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) < 1 / 2) (hbds t z).1 (hbds t z).2⟩
  obtain ⟨π_star, hπ⟩ := mfEquilibrium_exists_of_not_hasFiniteMeasureSupport
    unitInterval_volume_not_hasFiniteMeasureSupport one_pos hDrv hτ hadm hu0_int
    measurable_const measurable_const (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    hne_all T_hor
  exact ⟨Ω, mΩ, P, ℱ, B, N, hDrv, π_star, unitInterval_volume_not_hasFiniteMeasureSupport,
    continuumBenchParam_injective, hπ⟩

end InfiniteSupportWitness

end Papers.arxiv_2503_16039

end
