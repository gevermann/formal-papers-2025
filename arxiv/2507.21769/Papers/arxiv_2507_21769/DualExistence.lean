/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.DualCompactIneq

import PaperLib.Analysis.Convex.ChoquetOrder
import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Existence of a Dual Minimizer (Lemma 15, Proposition 3 Part 2)

Formalization of Appendix B.2 (`FactorizationFisher.tex:3473–3546`) and Proposition 3 Part 2
(`prop : dual no gap`, `FactorizationFisher.tex:1543`) from Amorino and Gloter
(`arXiv:2507.21769v2`). Lemma 14 (`dualFeasible_norm_lp_le`) and Lemma 16
(`dual_crucial_compact_ineq`) are supplied by `Papers.arxiv_2507_21769.DualCompactIneq`.

## Main declarations

* `exists_dual_minimizer`, `dual_no_gap_part2`: **Lemma 15 & Proposition 3 Part 2**, constructing
  a minimizing `f* ∈ L¹(𝒳)` via Prokhorov compactness on `OnePoint ↥𝒳`, Lebesgue/Jordan
  decompositions, inner regularity in `ℝ^d`, and Choquet's maximality theorem.
* `exists_dual_existence_witness`: unconditional non-vacuity witness on `unitDomainIoo` (`α = 1`).

## Source correspondence

* Lemma 15: `\label{prop: dual suppA recast lem}` (`FactorizationFisher.tex:3473–3546`).
* Proposition 3 Part 2: `\label{prop : dual no gap}` (`FactorizationFisher.tex:1543`).

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769


/-! ### 3. Lemma 15 and Proposition 3 Part 2 (`exists_dual_minimizer`) -/

section Lemma15AndProp3Part2

private lemma sigmaFinite_pushOnePoint_domainMeasure {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)] :
    SigmaFinite (pushOnePoint 𝒳 (domainMeasure 𝒳)) := by
  let dm := domainMeasure 𝒳
  refine ⟨⟨{
    set := fun n ↦ OnePoint.some '' (Subtype.val ⁻¹' spanningSets dm n) ∪ {OnePoint.infty}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have h_inf : pushOnePoint 𝒳 dm {OnePoint.infty} = 0 := by
        rw [pushOnePoint_apply_eq_domain h𝒳_open dm isClosed_singleton.measurableSet]; simp
      have h_img :
          pushOnePoint 𝒳 dm (OnePoint.some '' (Subtype.val ⁻¹' spanningSets dm n)) < ∞ := by
        rw [pushOnePoint_apply_eq_domain h𝒳_open dm
          (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
            ((measurableSet_spanningSets dm n).preimage measurable_subtype_coe))]
        refine (measure_mono ?_).trans_lt (measure_spanningSets_lt_top dm n)
        rintro x ⟨y, hy, hyx⟩
        exact hyx ▸
          (by simpa [OnePoint.coe_eq_coe] using hy : y ∈ Subtype.val ⁻¹' spanningSets dm n)
      exact (measure_union_le _ _).trans_lt (by rw [h_inf, add_zero]; exact h_img)
    spanning := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases z with
      | infty => exact ⟨0, Or.inr rfl⟩
      | coe y =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
          (by rw [iUnion_spanningSets]; trivial : y.1 ∈ ⋃ n, spanningSets dm n)
        exact ⟨n, Or.inl ⟨y, hn, rfl⟩⟩ }⟩⟩

private lemma decompose_onePoint_measure_diff {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (OnePoint ↥𝒳)] [BorelSpace (OnePoint ↥𝒳)]
    (νpos νneg : Measure (OnePoint ↥𝒳)) [IsFiniteMeasure νpos] [IsFiniteMeasure νneg] :
    ∃ (ν₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ν₁pos ν₁neg : Measure (OnePoint ↥𝒳))
      (_ : IsFiniteMeasure ν₁pos) (_ : IsFiniteMeasure ν₁neg) (X₁pos X₁neg : Set (OnePoint ↥𝒳)),
      Integrable ν₀ (domainMeasure 𝒳) ∧ MeasurableSet X₁pos ∧ MeasurableSet X₁neg ∧
      Disjoint X₁pos X₁neg ∧ pushOnePoint 𝒳 (domainMeasure 𝒳) X₁pos = 0 ∧
      pushOnePoint 𝒳 (domainMeasure 𝒳) X₁neg = 0 ∧ ν₁pos X₁posᶜ = 0 ∧ ν₁neg X₁negᶜ = 0 ∧
      ∀ φ : C(OnePoint ↥𝒳, ℝ), (∫ z, φ z ∂νpos) - ∫ z, φ z ∂νneg =
        (∫ x, pullOnePoint 𝒳 φ x * ν₀ x ∂(domainMeasure 𝒳)) +
          ((∫ z, φ z ∂ν₁pos) - ∫ z, φ z ∂ν₁neg) := by
  let dm_hat := pushOnePoint 𝒳 (domainMeasure 𝒳)
  have : SigmaFinite dm_hat := sigmaFinite_pushOnePoint_domainMeasure h𝒳_open
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite νpos dm_hat
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite νneg dm_hat
  let ρpos := νpos.rnDeriv dm_hat; let ρneg := νneg.rnDeriv dm_hat
  have hρpos_lt := Measure.lintegral_rnDeriv_lt_top νpos dm_hat
  have hρneg_lt := Measure.lintegral_rnDeriv_lt_top νneg dm_hat
  have hρpos_m := Measure.measurable_rnDeriv νpos dm_hat
  have hρneg_m := Measure.measurable_rnDeriv νneg dm_hat
  have hρpos_int := integrable_toReal_of_lintegral_ne_top hρpos_m.aemeasurable hρpos_lt.ne
  have hρneg_int := integrable_toReal_of_lintegral_ne_top hρneg_m.aemeasurable hρneg_lt.ne
  let ν₀_hat : OnePoint ↥𝒳 → ℝ := fun z ↦ (ρpos z).toReal - (ρneg z).toReal
  have hν₀_hat_m : Measurable ν₀_hat := hρpos_m.ennreal_toReal.sub hρneg_m.ennreal_toReal
  let ν₀ : EuclideanSpace ℝ (Fin d) → ℝ := pullOnePoint 𝒳 ν₀_hat
  have h_val_emb := h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding
  have h_dm_compl : domainMeasure 𝒳 𝒳ᶜ = 0 := by
    rw [domainMeasure_def, Measure.restrict_apply h𝒳_open.measurableSet.compl,
      Set.compl_inter_self, measure_empty]
  have h_map_dm : ((domainMeasure 𝒳).comap (Subtype.val : ↥𝒳 → EuclideanSpace ℝ (Fin d))).map
      Subtype.val = domainMeasure 𝒳 := by
    rw [h_val_emb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h_dm_compl)
  have hν₀_int : Integrable ν₀ (domainMeasure 𝒳) := by
    rw [← h_map_dm]
    exact (integrable_map_measure (measurable_pullOnePoint h𝒳_open hν₀_hat_m).aestronglyMeasurable
      h_val_emb.measurable.aemeasurable).mpr
      (((hρpos_int.sub hρneg_int).comp_measurable OnePoint.continuous_coe.measurable).congr
        (.of_forall fun y ↦ (pullOnePoint_of_mem ν₀_hat y.2).symm))
  let σ₁ := νpos.singularPart dm_hat; let σ₂ := νneg.singularPart dm_hat
  have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_le νpos (Measure.singularPart_le _ _)
  have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_le νneg (Measure.singularPart_le _ _)
  let j := (σ₁.toSignedMeasure - σ₂.toSignedMeasure).toJordanDecomposition
  let ν₁pos := j.posPart; let ν₁neg := j.negPart
  have : IsFiniteMeasure ν₁pos := j.posPart_finite
  have : IsFiniteMeasure ν₁neg := j.negPart_finite
  have hj_eq : ν₁pos + σ₂ = ν₁neg + σ₁ := by
    refine Measure.ext fun A hA ↦ ?_
    have hj := congrArg (fun (s : SignedMeasure (OnePoint ↥𝒳)) ↦ s A)
      (σ₁.toSignedMeasure - σ₂.toSignedMeasure).toSignedMeasure_toJordanDecomposition
    change ν₁pos.toSignedMeasure A - ν₁neg.toSignedMeasure A =
      σ₁.toSignedMeasure A - σ₂.toSignedMeasure A at hj
    simp only [Measure.toSignedMeasure_apply, hA, ↓reduceIte] at hj
    have h_real : (ν₁pos + σ₂).real A = (ν₁neg + σ₁).real A := by
      rw [measureReal_add_apply, measureReal_add_apply]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν₁pos + σ₂) A),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν₁neg + σ₁) A),
      ← measureReal_def, ← measureReal_def, h_real]
  obtain ⟨P, hP_m, hP_pos, hP_neg⟩ := j.mutuallySingular
  have hν₁pos_le : ν₁pos ≤ σ₁ := Measure.le_iff.mpr fun A _ ↦ by
    have h_le1 : ν₁pos (A \ P) ≤ (ν₁pos + σ₂) (A \ P) := le_self_add
    rw [hj_eq, add_apply, measure_mono_null (Set.sdiff_subset_compl (s := A) (t := P)) hP_neg,
      zero_add] at h_le1
    rw [← measure_inter_add_sdiff A hP_m, measure_mono_null Set.inter_subset_right hP_pos, zero_add]
    exact h_le1.trans (measure_mono Set.sdiff_subset)
  have hν₁neg_le : ν₁neg ≤ σ₂ := Measure.le_iff.mpr fun A _ ↦ by
    have h_le1 : ν₁neg (A \ Pᶜ) ≤ (ν₁neg + σ₁) (A \ Pᶜ) := le_self_add
    rw [← hj_eq, add_apply, measure_mono_null (fun _ hx ↦ by simpa using hx.2) hP_pos,
      zero_add] at h_le1
    rw [← measure_inter_add_sdiff A hP_m.compl, measure_mono_null Set.inter_subset_right hP_neg,
      zero_add]
    exact h_le1.trans (measure_mono Set.sdiff_subset)
  obtain ⟨Apos, hApos_m, hApos_1, hApos_2⟩ :=
    (Measure.mutuallySingular_singularPart νpos dm_hat).mono hν₁pos_le le_rfl
  obtain ⟨Aneg, hAneg_m, hAneg_1, hAneg_2⟩ :=
    (Measure.mutuallySingular_singularPart νneg dm_hat).mono hν₁neg_le le_rfl
  let X₁pos : Set (OnePoint ↥𝒳) := Pᶜ ∩ Aposᶜ; let X₁neg : Set (OnePoint ↥𝒳) := P ∩ Anegᶜ
  refine ⟨ν₀, ν₁pos, ν₁neg, inferInstance, inferInstance, X₁pos, X₁neg, hν₀_int,
    hP_m.compl.inter hApos_m.compl, hP_m.inter hAneg_m.compl,
    Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.1 h2.1),
    measure_mono_null Set.inter_subset_right hApos_2,
    measure_mono_null Set.inter_subset_right hAneg_2, ?_, ?_, ?_⟩
  · rw [show X₁posᶜ = P ∪ Apos from by ext z; simp [X₁pos]]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hP_pos, hApos_1, zero_add])) bot_le
  · rw [show X₁negᶜ = Pᶜ ∪ Aneg from by ext z; simp [X₁neg]]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hP_neg, hAneg_1, zero_add])) bot_le
  · intro φ
    have : IsFiniteMeasure (dm_hat.withDensity ρpos) :=
      isFiniteMeasure_of_le νpos (Measure.withDensity_rnDeriv_le _ _)
    have : IsFiniteMeasure (dm_hat.withDensity ρneg) :=
      isFiniteMeasure_of_le νneg (Measure.withDensity_rnDeriv_le _ _)
    have h_ic : ∀ (μ : Measure (OnePoint ↥𝒳)) [IsFiniteMeasure μ],
        Integrable (fun z ↦ φ z) μ := fun _ _ ↦
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_add_m : ∀ (ν : Measure (OnePoint ↥𝒳)) [IsFiniteMeasure ν],
        ∫ z, φ z ∂ν = ∫ z, φ z ∂(ν.singularPart dm_hat) +
          ∫ z, φ z ∂(dm_hat.withDensity (ν.rnDeriv dm_hat)) := fun ν _ ↦ by
      have := isFiniteMeasure_of_le ν (Measure.singularPart_le _ dm_hat)
      have := isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le _ dm_hat)
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add ν dm_hat]
      exact integral_add_measure (h_ic _) (h_ic _)
    have h_sing_eq : ∫ z, φ z ∂σ₁ - ∫ z, φ z ∂σ₂ = ∫ z, φ z ∂ν₁pos - ∫ z, φ z ∂ν₁neg := by
      have hsum := congrArg (fun m ↦ ∫ z, φ z ∂m) hj_eq
      rw [integral_add_measure (h_ic ν₁pos) (h_ic σ₂),
        integral_add_measure (h_ic ν₁neg) (h_ic σ₁)] at hsum; linarith
    have h_wd : ∀ {ρ : OnePoint ↥𝒳 → ℝ≥0∞}, Measurable ρ → (∫⁻ z, ρ z ∂dm_hat) < ∞ →
        ∫ z, φ z ∂(dm_hat.withDensity ρ) = ∫ z, φ z * (ρ z).toReal ∂dm_hat := fun hρ hlt ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hρ (ae_lt_top hρ hlt.ne) _]
      exact integral_congr_ae (.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])
    have h_im : ∀ {ρ : OnePoint ↥𝒳 → ℝ≥0∞}, Integrable (fun z ↦ (ρ z).toReal) dm_hat →
        Integrable (fun z ↦ φ z * (ρ z).toReal) dm_hat := fun hρi ↦
      hρi.bdd_mul (c := ‖φ‖) φ.continuous.aestronglyMeasurable
        (.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm φ z)
    have h_ac_diff : ∫ z, φ z ∂(dm_hat.withDensity ρpos) -
          ∫ z, φ z ∂(dm_hat.withDensity ρneg) =
        ∫ x, pullOnePoint 𝒳 φ x * ν₀ x ∂(domainMeasure 𝒳) := by
      rw [h_wd hρpos_m hρpos_lt, h_wd hρneg_m hρneg_lt,
        ← integral_sub (h_im hρpos_int) (h_im hρneg_int),
        show ∫ z, (φ z * (ρpos z).toReal - φ z * (ρneg z).toReal) ∂dm_hat =
          ∫ z, φ z * ν₀_hat z ∂dm_hat from
          integral_congr_ae (.of_forall fun z ↦ by dsimp only [ν₀_hat]; ring)]
      dsimp only [dm_hat]
      rw [integral_pushOnePoint h𝒳_open (domainMeasure 𝒳) h_dm_compl
          (φ.continuous.measurable.mul hν₀_hat_m) (φ := fun z ↦ φ z * ν₀_hat z)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [ν₀]; by_cases hx : x ∈ 𝒳 <;> simp [hx])
    linarith [h_add_m νpos, h_add_m νneg]

private lemma isDualFeasible_of_compact_indicators {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) {f : Lp ℝ 1 (domainMeasure 𝒳)}
    (hK_feas : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ 𝒳 →
      ∀ hK_m : MeasurableSet K, contFisherObj 𝒳 p₀ s (indicatorWeakDual 𝒳 hα hK_m) ≤
        dualOpA 𝒳 f (indicatorWeakDual 𝒳 hα hK_m)) :
    IsDualFeasible 𝒳 α p₀ s f := by
  have h_meas_feas : ∀ F : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet F → F ⊆ 𝒳 →
      ∀ hF_m : MeasurableSet F, contFisherObj 𝒳 p₀ s (indicatorWeakDual 𝒳 hα hF_m) ≤
        dualOpA 𝒳 f (indicatorWeakDual 𝒳 hα hF_m) := by
    intro F hF hF_sub hF_m
    have hf_int := memLp_one_iff_integrable.mp (Lp.memLp f)
    have hsp_abs : Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳) :=
      hsp_int.abs.congr (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hx])
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |f x| + p₀ x + |s x| * p₀ x
    have hw_int : Integrable w (domainMeasure 𝒳) := (hf_int.abs.add hp₀_int).add hsp_abs
    have hw_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ w x :=
      hp₀_nn.mono fun x hx ↦ by dsimp only [w]; positivity
    let μ_tot := (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (w x))
    have : IsFiniteMeasure μ_tot := isFiniteMeasure_withDensity_ofReal hw_int.2
    have hK_ex : ∀ n : ℕ, ∃ K ⊆ F, IsCompact K ∧
        μ_tot (F \ K) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
      obtain ⟨K, hKF, hK_comp, hK_lt⟩ := (inferInstance :
          μ_tot.InnerRegularCompactLTTop).innerRegular.exists_subset_lt_add
        isCompact_empty ⟨hF, measure_ne_top μ_tot F⟩ (measure_ne_top μ_tot F)
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne'
      refine ⟨K, hKF, hK_comp, ?_⟩
      rw [measure_sdiff hKF hK_comp.isClosed.measurableSet.nullMeasurableSet
        (measure_ne_top μ_tot K)]
      exact ENNReal.sub_lt_of_lt_add (measure_mono hKF) (by rw [add_comm]; exact hK_lt)
    choose K hKF hK_comp hK_lt using hK_ex
    have h_diff_tendsto : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Integrable g (domainMeasure 𝒳) →
        (∀ᵐ x ∂(domainMeasure 𝒳), |g x| ≤ w x) →
          Tendsto (fun n ↦ ∫ x in K n, g x ∂(domainMeasure 𝒳))
          atTop (𝓝 (∫ x in F, g x ∂(domainMeasure 𝒳))) := fun g hg_int hg_le ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_sub_eq : (∫ x in F, g x ∂(domainMeasure 𝒳)) - ∫ x in K n, g x ∂(domainMeasure 𝒳) =
          ∫ x in F \ K n, g x ∂(domainMeasure 𝒳) := by
        have h_u := setIntegral_union (disjoint_sdiff_self_left : Disjoint (F \ K n) (K n))
          (hK_comp n).isClosed.measurableSet hg_int.integrableOn hg_int.integrableOn
        rw [Set.sdiff_union_of_subset (hKF n)] at h_u; linarith
      rw [Real.norm_eq_abs, abs_sub_comm, h_sub_eq]
      calc |∫ x in F \ K n, g x ∂(domainMeasure 𝒳)|
          ≤ ∫ x in F \ K n, |g x| ∂(domainMeasure 𝒳) := abs_integral_le_integral_abs
        _ ≤ ∫ x in F \ K n, w x ∂(domainMeasure 𝒳) :=
            integral_mono_ae hg_int.abs.integrableOn hw_int.integrableOn (ae_restrict_of_ae hg_le)
        _ = μ_tot.real (F \ K n) := by
            rw [measureReal_def, withDensity_apply _ (hF.diff (hK_comp n).isClosed.measurableSet),
              ← ofReal_integral_eq_lintegral_ofReal hw_int.integrableOn (ae_restrict_of_ae hw_nn),
              ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae hw_nn)]
        _ ≤ 1 / ((n : ℝ) + 1) := by
            rw [measureReal_def]
            exact ((ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hK_lt n)).le).trans_eq
              (ENNReal.toReal_ofReal (by positivity))
    have h_f_lim := h_diff_tendsto f hf_int (hp₀_nn.mono fun x hx ↦ by
      dsimp only [w]; linarith [abs_nonneg (f x), mul_nonneg (abs_nonneg (s x)) hx])
    have h_p₀_lim := h_diff_tendsto p₀ hp₀_int (hp₀_nn.mono fun x hx ↦ by
      dsimp only [w]; rw [abs_of_nonneg hx]
      linarith [abs_nonneg (f x), mul_nonneg (abs_nonneg (s x)) hx])
    have h_sp_lim := h_diff_tendsto (fun x ↦ s x * p₀ x) hsp_int (hp₀_nn.mono fun x hx ↦ by
      dsimp only [w]; rw [abs_mul, abs_of_nonneg hx]; linarith [abs_nonneg (f x)])
    have h_rhs_den : ∀ {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E),
        tildeP 𝒳 p₀ (indicatorWeakDual 𝒳 hα hE) =
          1 + (Real.exp α - 1) * ∫ x in E, p₀ x ∂(domainMeasure 𝒳) := fun hE ↦ by
      rw [tildeP_apply, integral_ofLpWeakDual_indicatorWeakDual_mul 𝒳 hα hE hp₀_int, hp₀_one]
    have h_rhs_num : ∀ {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E),
        (∫ x, s x * ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) x * p₀ x ∂(domainMeasure 𝒳)) =
          (∫ x, s x * p₀ x ∂(domainMeasure 𝒳)) +
            (Real.exp α - 1) * ∫ x in E, s x * p₀ x ∂(domainMeasure 𝒳) := fun hE ↦ by
      rw [show (∫ x, s x * ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) x * p₀ x ∂(domainMeasure 𝒳)) =
          ∫ x, ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hE) x * (s x * p₀ x) ∂(domainMeasure 𝒳) from
        integral_congr_ae (.of_forall fun _ ↦ by ring)]
      exact integral_ofLpWeakDual_indicatorWeakDual_mul 𝒳 hα hE hsp_int
    have h_A_lim : Tendsto (fun n ↦ dualOpA 𝒳 f
          (indicatorWeakDual 𝒳 hα (hK_comp n).isClosed.measurableSet)) atTop
        (𝓝 (dualOpA 𝒳 f (indicatorWeakDual 𝒳 hα hF_m))) := by
      simp_rw [dualOpA_indicatorWeakDual]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul h_f_lim)
    have h_den_pos : tildeP 𝒳 p₀ (indicatorWeakDual 𝒳 hα hF_m) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one
        (indicatorWeakDual_mem_hyperrectSet 𝒳 hα hF_m)).1).ne'
    have h_i_lim : Tendsto (fun n ↦ contFisherObj 𝒳 p₀ s
          (indicatorWeakDual 𝒳 hα (hK_comp n).isClosed.measurableSet)) atTop
        (𝓝 (contFisherObj 𝒳 p₀ s (indicatorWeakDual 𝒳 hα hF_m))) := by
      simp_rw [contFisherObj_apply, h_rhs_num, h_rhs_den]
      exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul h_sp_lim)).pow 2).div
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h_p₀_lim))
        (by rw [← h_rhs_den hF_m]; exact h_den_pos)
    exact le_of_tendsto_of_tendsto' h_i_lim h_A_lim fun n ↦
      hK_feas (K n) (hK_comp n) ((hKF n).trans hF_sub) (hK_comp n).isClosed.measurableSet
  have h_ext_feas : ∀ r ∈ extremalSet 𝒳 α, contFisherObj 𝒳 p₀ s r ≤ dualOpA 𝒳 f r := by
    intro r hr
    let F := contPosLevelSet 𝒳 r α ∩ 𝒳
    have hF_m : MeasurableSet F :=
      (measurableSet_contPosLevelSet h𝒳_open.measurableSet r α).inter h𝒳_open.measurableSet
    have hae : (ofLpWeakDual 𝒳 r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
        ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hF_m) := by
      filter_upwards [ae_eq_one_add_indicator_of_mem_extremalSet h𝒳_open.measurableSet hr,
        ofLpWeakDual_indicatorWeakDual_ae 𝒳 hα hF_m,
        ae_restrict_mem h𝒳_open.measurableSet] with x h1 h2 hx
      rw [h1, h2, show (contPosLevelSet 𝒳 r α).indicator (fun _ ↦ (1 : ℝ)) x =
          F.indicator (fun _ ↦ (1 : ℝ)) x from by
        by_cases hxp : x ∈ contPosLevelSet 𝒳 r α <;> simp [F, hxp, hx]]
    rw [show r = indicatorWeakDual 𝒳 hα hF_m from by
      rw [← toLpWeakDual_ofLpWeakDual 𝒳 r,
        ← toLpWeakDual_ofLpWeakDual 𝒳 (indicatorWeakDual 𝒳 hα hF_m)]
      exact congrArg (toLpWeakDual 𝒳) (Lp.ext hae)]
    exact h_meas_feas F hF_m Set.inter_subset_right hF_m
  rw [isDualFeasible_iff]
  intro r hr
  have : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  have : SecondCountableTopology (hyperrectSet 𝒳 α) := secondCountableTopology_hyperrectSet 𝒳 α
  let μ₀ : FiniteMeasure (hyperrectSet 𝒳 α) := ⟨Measure.dirac ⟨r, hr⟩, inferInstance⟩
  obtain ⟨ν, hchoq, -, -, hν_compl, -⟩ := Convex.exists_maximal_choquetLe_extremePoints
    (convex_hyperrectSet 𝒳 α) (isCompact_hyperrectSet 𝒳 α) μ₀
  let i_C : C(hyperrectSet 𝒳 α, ℝ) :=
    ⟨fun r' : hyperrectSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r'.1,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_contFisherObj_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int)⟩
  have h_le_i := Convex.choquetLe_integral_le_of_convex hchoq (f := i_C)
    (Convex.ConvexOnSubtype.of_convexOn (K := hyperrectSet 𝒳 α)
      (convexOn_contFisherObj_hyperrectSet (α := α) hp₀_int hp₀_nn hp₀_one hsp_int))
  have h_eq_A := Convex.choquetLe_integral_strongDual_eq hchoq (WeakDual.eval f)
  have hae_ext : ∀ᵐ y : hyperrectSet 𝒳 α ∂(ν : Measure (hyperrectSet 𝒳 α)),
      y.1 ∈ extremalSet 𝒳 α := by
    rw [← extremePoints_hyperrectSet 𝒳 α]; exact ae_iff.mpr hν_compl
  have h_mono := integral_mono_ae
    (i_C.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((WeakDual.eval f).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hae_ext.mono fun y hy ↦ (h_ext_feas y.1 hy).trans_eq (dualOpA_apply 𝒳 f y.1))
  calc contFisherObj 𝒳 p₀ s r = ∫ y : hyperrectSet 𝒳 α, i_C y ∂(μ₀ : Measure _) := by
        change _ = ∫ y : hyperrectSet 𝒳 α, i_C y ∂(Measure.dirac ⟨r, hr⟩); rw [integral_dirac]; rfl
    _ ≤ ∫ y : hyperrectSet 𝒳 α, i_C y ∂(ν : Measure _) := h_le_i
    _ ≤ ∫ y : hyperrectSet 𝒳 α, WeakDual.eval f y.1 ∂(ν : Measure _) := h_mono
    _ = ∫ y : hyperrectSet 𝒳 α, WeakDual.eval f y.1 ∂(μ₀ : Measure _) := h_eq_A.symm
    _ = dualOpA 𝒳 f r := by
        change ∫ y : hyperrectSet 𝒳 α, WeakDual.eval f y.1 ∂(Measure.dirac ⟨r, hr⟩) = _
        rw [integral_dirac]; exact (dualOpA_apply 𝒳 f r).symm

/-- **Lemma 15 & Proposition 3 Part 2 (`prop: dual suppA recast lem`,
`FactorizationFisher.tex:3473–3546`, `prop : dual no gap`, `L1543`)**:
there exists a dual-feasible `f* ∈ L¹(𝒳)` attaining the dual infimum
`∫_𝒳 f* = dualFisherInf 𝒳 α p₀ s`. -/
theorem exists_dual_minimizer {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (_h𝒳_ne : 𝒳.Nonempty)
    {α : ℝ} (hα : 0 < α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ∃ f_star : Lp ℝ 1 (domainMeasure 𝒳),
      IsDualFeasible 𝒳 α p₀ s f_star ∧
        ∫ x, f_star x ∂(domainMeasure 𝒳) = dualFisherInf 𝒳 α p₀ s := by
  classical
  let I_tilde := dualFisherInf 𝒳 α p₀ s
  have h_ex : ∀ n : ℕ, ∃ f : Lp ℝ 1 (domainMeasure 𝒳), IsDualFeasible 𝒳 α p₀ s f ∧
      ∫ x, f x ∂(domainMeasure 𝒳) < I_tilde + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt_inf : dualFisherInf 𝒳 α p₀ s < dualFisherInf 𝒳 α p₀ s + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [dualFisherInf_def] at hlt_inf
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (nonempty_dualFisherInf hp₀_int hp₀_nn hp₀_one hsp_int) hlt_inf
    rw [← dualFisherInf_def] at hlt; exact ⟨f, hf, hlt⟩
  choose f_seq hf_feas hf_lt using h_ex
  have hI_nn := dualFisherInf_nonneg hα.le hp₀_int hp₀_nn hp₀_one hsp_int
  have h_int_lim : Tendsto (fun n ↦ ∫ x, f_seq n x ∂(domainMeasure 𝒳)) atTop (𝓝 I_tilde) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [one_div, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (fun n ↦ by
      change dualFisherInf 𝒳 α p₀ s ≤ _; rw [dualFisherInf_def]
      exact csInf_le (bddBelow_dualFisherInf hα.le hp₀_int hp₀_nn hp₀_one)
        ⟨f_seq n, hf_feas n, rfl⟩) fun n ↦ (hf_lt n).le
  let C : ℝ := (I_tilde + 1) * (Real.exp α + 1) / (Real.exp α - 1)
  have h_pos_exp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hf_norm_bd : ∀ n, ‖f_seq n‖ ≤ C := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact dualFeasible_norm_lp_le hα hp₀_int hp₀_nn hp₀_one (hf_feas n) (by linarith [hf_lt n])
  let _mOP : MeasurableSpace (OnePoint ↥𝒳) := borel (OnePoint ↥𝒳)
  have _bOP : BorelSpace (OnePoint ↥𝒳) := ⟨rfl⟩
  have : LocallyCompactSpace ↥𝒳 := h𝒳_open.locallyCompactSpace
  have : SecondCountableTopology (OnePoint ↥𝒳) :=
    PaperLib.ProbabilityTheory.onePoint_secondCountableTopology
  let fpos : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ max (f_seq n x) 0
  let fneg : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ max (-f_seq n x) 0
  have hf_int : ∀ n, Integrable (f_seq n : EuclideanSpace ℝ (Fin d) → ℝ) (domainMeasure 𝒳) :=
    fun n ↦ memLp_one_iff_integrable.mp (Lp.memLp (f_seq n))
  have hfpos_int : ∀ n, Integrable (fpos n) (domainMeasure 𝒳) := fun n ↦ (hf_int n).pos_part
  have hfneg_int : ∀ n, Integrable (fneg n) (domainMeasure 𝒳) := fun n ↦ (hf_int n).neg.pos_part
  let μpos_seq : ℕ → Measure (OnePoint ↥𝒳) := fun n ↦
    pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (fpos n x)))
  let μneg_seq : ℕ → Measure (OnePoint ↥𝒳) := fun n ↦
    pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (fneg n x)))
  have h_mass_le : ∀ {n : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ},
      Integrable g (domainMeasure 𝒳) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |f_seq n x|) →
      pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (g x))) Set.univ ≤
        ENNReal.ofReal C := fun {n g} hg_int hg_nn hg_bd ↦ by
    have h1 : (pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity
        (fun x ↦ ENNReal.ofReal (g x)))).real Set.univ ≤ C := by
      rw [measureReal_pushOnePoint_withDensity h𝒳_open hg_int (.of_forall hg_nn) MeasurableSet.univ]
      calc ∫ x in Subtype.val '' (OnePoint.some ⁻¹' Set.univ), g x ∂(domainMeasure 𝒳)
          ≤ ∫ x in Subtype.val '' (OnePoint.some ⁻¹' Set.univ), |f_seq n x| ∂(domainMeasure 𝒳) :=
            setIntegral_mono_on hg_int.integrableOn (hf_int n).abs.integrableOn
              (h𝒳_open.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
                (OnePoint.continuous_coe.measurable MeasurableSet.univ)) (fun x _ ↦ hg_bd x)
        _ ≤ ∫ x, |f_seq n x| ∂(domainMeasure 𝒳) :=
            setIntegral_le_integral (hf_int n).abs (.of_forall fun _ ↦ abs_nonneg _)
        _ = ‖f_seq n‖ := (L1.norm_eq_integral_norm (f_seq n)).symm
        _ ≤ C := hf_norm_bd n
    have := isFiniteMeasure_withDensity_ofReal hg_int.2
    have := isFiniteMeasure_pushOnePoint h𝒳_open
      ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (g x)))
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ Set.univ), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal h1
  have h_mass_pos : ∀ n, μpos_seq n Set.univ ≤ ENNReal.ofReal C := fun n ↦
    h_mass_le (hfpos_int n) (fun _ ↦ le_max_right _ _) fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have h_mass_neg : ∀ n, μneg_seq n Set.univ ≤ ENNReal.ofReal C := fun n ↦
    h_mass_le (hfneg_int n) (fun _ ↦ le_max_right _ _) fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  let C_nn : ℝ≥0 := ⟨C, hC_nn⟩
  let νpos_seq : ℕ → FiniteMeasure (OnePoint ↥𝒳) :=
    fun n ↦ ⟨μpos_seq n, ⟨(h_mass_pos n).trans_lt ENNReal.ofReal_lt_top⟩⟩
  let νneg_seq : ℕ → FiniteMeasure (OnePoint ↥𝒳) :=
    fun n ↦ ⟨μneg_seq n, ⟨(h_mass_neg n).trans_lt ENNReal.ofReal_lt_top⟩⟩
  let S_fm : Set (FiniteMeasure (OnePoint ↥𝒳)) := { μ | μ.mass ≤ C_nn }
  let pseq : ℕ → FiniteMeasure (OnePoint ↥𝒳) × FiniteMeasure (OnePoint ↥𝒳) :=
    fun n ↦ (νpos_seq n, νneg_seq n)
  have h_fm_mem : ∀ (ν : FiniteMeasure (OnePoint ↥𝒳)),
      (ν : Measure (OnePoint ↥𝒳)) Set.univ ≤ ENNReal.ofReal C → ν ∈ S_fm := fun ν hν ↦ by
    change ν.mass ≤ C_nn
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hν.trans_eq (ENNReal.ofReal_coe_nnreal (p := C_nn))
  have hS_comp := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (OnePoint ↥𝒳) C_nn
  obtain ⟨⟨νpos, νneg⟩, -, h_cl⟩ := (hS_comp.prod hS_comp).exists_clusterPt
    (f := Filter.map pseq atTop) (le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.Eventually.of_forall fun n ↦ ⟨h_fm_mem _ (h_mass_pos n), h_fm_mem _ (h_mass_neg n)⟩)))
  have h_ae_mem : ∀ᵐ x ∂(domainMeasure 𝒳), x ∈ 𝒳 := by
    rw [domainMeasure_def]; exact ae_restrict_mem h𝒳_open.measurableSet
  have h_pair_int : ∀ (n : ℕ) (g : C(OnePoint ↥𝒳, ℝ)),
      (∫ z, g z ∂(νpos_seq n : Measure (OnePoint ↥𝒳))) -
        ∫ z, g z ∂(νneg_seq n : Measure (OnePoint ↥𝒳)) =
      ∫ x, pullOnePoint 𝒳 g x * f_seq n x ∂(domainMeasure 𝒳) := fun n g ↦ by
    have h_half : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable w (domainMeasure 𝒳) →
        Measurable w → (∀ x, 0 ≤ w x) →
        ∫ z, g z ∂(pushOnePoint 𝒳 ((domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (w x)))) =
          ∫ x, pullOnePoint 𝒳 g x * w x ∂(domainMeasure 𝒳) := fun {w} hw_int hw_m hw_nn ↦ by
      let μ := (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (w x))
      have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hw_int.2
      have hμ_c : μ 𝒳ᶜ = 0 := withDensity_absolutelyContinuous _ _ (by
        rw [domainMeasure_def, Measure.restrict_apply h𝒳_open.measurableSet.compl,
          Set.compl_inter_self, measure_empty])
      rw [integral_pushOnePoint h𝒳_open μ hμ_c g.continuous.measurable,
        integral_withDensity_eq_integral_toReal_smul hw_m.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp [ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul, mul_comm])
    have hg_asm : AEStronglyMeasurable (pullOnePoint 𝒳 g) (domainMeasure 𝒳) :=
      (measurable_pullOnePoint h𝒳_open g.continuous.measurable).aestronglyMeasurable
    have h_g_bd : ∀ x, ‖pullOnePoint 𝒳 g x‖ ≤ ‖g‖ := fun x ↦ by
      by_cases hx : x ∈ 𝒳
      · rw [pullOnePoint_of_mem g hx]; exact ContinuousMap.norm_coe_le_norm g _
      · rw [pullOnePoint_of_notMem g hx]; simp
    change ∫ z, g z ∂(μpos_seq n) - ∫ z, g z ∂(μneg_seq n) = _
    rw [h_half (hfpos_int n) ((Lp.stronglyMeasurable (f_seq n)).measurable.max measurable_const)
        (fun _ ↦ le_max_right _ _),
      h_half (hfneg_int n) ((Lp.stronglyMeasurable (f_seq n)).measurable.neg.max measurable_const)
        (fun _ ↦ le_max_right _ _),
      ← integral_sub ((hfpos_int n).bdd_mul hg_asm (.of_forall h_g_bd))
        ((hfneg_int n).bdd_mul hg_asm (.of_forall h_g_bd))]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only [fpos, fneg]; rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self])
  have h_cont_eval : ∀ g : C(OnePoint ↥𝒳, ℝ), Continuous
      (fun q : FiniteMeasure (OnePoint ↥𝒳) × FiniteMeasure (OnePoint ↥𝒳) ↦
        (∫ z, g z ∂(q.1 : Measure (OnePoint ↥𝒳))) -
          ∫ z, g z ∂(q.2 : Measure (OnePoint ↥𝒳))) := fun g ↦
    ((FiniteMeasure.continuous_integral_continuousMap g).comp continuous_fst).sub
      ((FiniteMeasure.continuous_integral_continuousMap g).comp continuous_snd)
  have h_mass : (νpos : Measure (OnePoint ↥𝒳)).real Set.univ -
      (νneg : Measure (OnePoint ↥𝒳)).real Set.univ = I_tilde := by
    let g1 : C(OnePoint ↥𝒳, ℝ) := ContinuousMap.const (OnePoint ↥𝒳) 1
    have h_lim1 := h_int_lim.congr fun n ↦
      (integral_congr_ae (h_ae_mem.mono fun x hx ↦ by simp [g1, hx])).trans
        (h_pair_int n g1).symm
    simpa [g1, measureReal_def] using eq_of_nhds_neBot
      ((MapClusterPt.continuousAt_comp (h_cont_eval g1).continuousAt h_cl).clusterPt.mono h_lim1)
  have h_lim : ∀ (g : C(OnePoint ↥𝒳, ℝ)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))),
      ((ofLpWeakDual 𝒳 r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
        fun x ↦ if hx : x ∈ 𝒳 then g (OnePoint.some ⟨x, hx⟩) else 1) →
      (∀ z, 1 ≤ g z ∧ g z ≤ Real.exp α) →
      contFisherObj 𝒳 p₀ s r ≤ (∫ z, g z ∂(νpos : Measure (OnePoint ↥𝒳))) -
        ∫ z, g z ∂(νneg : Measure (OnePoint ↥𝒳)) := by
    intro g r hr_ae hg_bd
    have hr_mem : r ∈ hyperrectSet 𝒳 α := by
      rw [mem_hyperrectSet_iff]; filter_upwards [hr_ae] with x hx
      rw [hx]; by_cases hx𝒳 : x ∈ 𝒳
      · simpa [hx𝒳] using hg_bd (OnePoint.some ⟨x, hx𝒳⟩)
      · simp [hx𝒳, Real.one_le_exp hα.le]
    have h_ge_all : ∀ n, contFisherObj 𝒳 p₀ s r ≤
        (∫ z, g z ∂(νpos_seq n : Measure (OnePoint ↥𝒳))) -
          ∫ z, g z ∂(νneg_seq n : Measure (OnePoint ↥𝒳)) := fun n ↦ by
      rw [h_pair_int n g, ← show dualOpA 𝒳 (f_seq n) r =
          ∫ x, pullOnePoint 𝒳 g x * f_seq n x ∂(domainMeasure 𝒳) by
        rw [dualOpA_eq_integral]
        refine integral_congr_ae (hr_ae.mp (h_ae_mem.mono fun x hx𝒳 hr_x ↦ ?_))
        dsimp only at hr_x ⊢; rw [hr_x]; simp [hx𝒳]]
      exact (isDualFeasible_iff 𝒳 α p₀ s).mp (hf_feas n) r hr_mem
    have h_in_cl : (∫ z, g z ∂(νpos : Measure (OnePoint ↥𝒳))) -
          ∫ z, g z ∂(νneg : Measure (OnePoint ↥𝒳)) ∈
        closure (Set.Ici (contFisherObj 𝒳 p₀ s r)) :=
      mem_closure_iff_clusterPt.mpr
        ((MapClusterPt.continuousAt_comp (h_cont_eval g).continuousAt h_cl).clusterPt.mono
          (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall h_ge_all))))
    rwa [isClosed_Ici.closure_eq] at h_in_cl
  obtain ⟨ν₀, ν₁pos, ν₁neg, _, _, X₁pos, X₁neg, hν₀_int, hX₁pos_m, hX₁neg_m,
      hX₁_disj, hdm_pos, hdm_neg, hν₁pos_supp, hν₁neg_supp, hdecomp⟩ :=
    decompose_onePoint_measure_diff h𝒳_open (νpos : Measure (OnePoint ↥𝒳))
      (νneg : Measure (OnePoint ↥𝒳))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (p₀ x) 0
  have hφ_int : Integrable φ (domainMeasure 𝒳) := hp₀_int.pos_part
  have hφ_one : ∫ x, φ x ∂(domainMeasure 𝒳) = 1 :=
    (integral_congr_ae (hp₀_nn.mono fun x hx ↦ max_eq_left hx)).trans hp₀_one
  let c_sing : ℝ := ν₁pos.real Set.univ - ν₁neg.real Set.univ
  let f_star : Lp ℝ 1 (domainMeasure 𝒳) :=
    (memLp_one_iff_integrable.mpr hν₀_int).toLp ν₀ +
      c_sing • (memLp_one_iff_integrable.mpr hφ_int).toLp φ
  have hf_star_ae : (f_star : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
      fun x ↦ ν₀ x + c_sing * φ x := by
    filter_upwards [Lp.coeFn_add ((memLp_one_iff_integrable.mpr hν₀_int).toLp ν₀)
        (c_sing • (memLp_one_iff_integrable.mpr hφ_int).toLp φ),
      Lp.coeFn_smul c_sing ((memLp_one_iff_integrable.mpr hφ_int).toLp φ),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hν₀_int),
      MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hφ_int)] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  have hf_star_int : ∫ x, f_star x ∂(domainMeasure 𝒳) = I_tilde := by
    have h1 := hdecomp (ContinuousMap.const (OnePoint ↥𝒳) 1)
    simp only [ContinuousMap.coe_const, Function.const_apply] at h1
    rw [show (∫ z, (1 : ℝ) ∂(νpos : Measure (OnePoint ↥𝒳))) -
          ∫ z, (1 : ℝ) ∂(νneg : Measure (OnePoint ↥𝒳)) = I_tilde by
        simpa [measureReal_def] using h_mass,
      show (∫ z, (1 : ℝ) ∂ν₁pos) - ∫ z, (1 : ℝ) ∂ν₁neg = c_sing by simp [c_sing, measureReal_def],
      show ∫ x, pullOnePoint 𝒳 (Function.const (OnePoint ↥𝒳) 1) x *
          ν₀ x ∂(domainMeasure 𝒳) = ∫ x, ν₀ x ∂(domainMeasure 𝒳) from
        integral_congr_ae (h_ae_mem.mono fun x hx ↦ by simp [hx])] at h1
    rw [integral_congr_ae hf_star_ae, integral_add hν₀_int (hφ_int.const_mul c_sing),
      integral_const_mul, hφ_one, mul_one]
    exact h1.symm
  have hf_star_feas : IsDualFeasible 𝒳 α p₀ s f_star := by
    refine isDualFeasible_of_compact_indicators h𝒳_open hα.le hp₀_int hp₀_nn hp₀_one hsp_int
      fun K hK_comp hK_sub hK_m ↦ ?_
    have h_ineq := dual_crucial_compact_ineq h𝒳_open hα.le hp₀_int hp₀_nn hp₀_one hsp_int
      h_mass h_lim hν₀_int hX₁pos_m hX₁neg_m hX₁_disj hdm_pos hdm_neg hν₁pos_supp hν₁neg_supp
      (fun φc ↦ hdecomp φc) hK_comp hK_sub (ofLpWeakDual_indicatorWeakDual_ae 𝒳 hα.le hK_m)
    rw [dualOpA_indicatorWeakDual 𝒳 hα.le hK_m f_star, hf_star_int]
    have h_set_eq : ∫ x in K, f_star x ∂(domainMeasure 𝒳) =
        (∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) + c_sing * ∫ x in K, φ x ∂(domainMeasure 𝒳) := by
      rw [setIntegral_congr_ae hK_m (hf_star_ae.mono fun x hx _ ↦ hx),
        integral_add hν₀_int.integrableOn (hφ_int.integrableOn.const_mul c_sing),
        integral_const_mul]
    have hφ_K_ge : 0 ≤ ∫ x in K, φ x ∂(domainMeasure 𝒳) :=
      setIntegral_nonneg_of_ae (.of_forall fun _ ↦ le_max_right _ _)
    have hφ_K_le : ∫ x in K, φ x ∂(domainMeasure 𝒳) ≤ 1 := by
      rw [← hφ_one]; exact setIntegral_le_integral hφ_int (.of_forall fun _ ↦ le_max_right _ _)
    have hc_ge : -ν₁neg.real Set.univ ≤ c_sing * ∫ x in K, φ x ∂(domainMeasure 𝒳) := by
      dsimp only [c_sing]; nlinarith [measureReal_nonneg (μ := ν₁pos) (s := Set.univ),
        measureReal_nonneg (μ := ν₁neg) (s := Set.univ)]
    have h_mul := mul_le_mul_of_nonneg_left (show (∫ x in K, ν₀ x ∂(domainMeasure 𝒳)) -
        ν₁neg.real Set.univ ≤ ∫ x in K, f_star x ∂(domainMeasure 𝒳) by linarith) h_pos_exp.le
    dsimp only [I_tilde] at h_ineq ⊢; linarith
  exact ⟨f_star, hf_star_feas, hf_star_int⟩

/-- **Proposition 3 Part 2 (`prop : dual no gap`, `FactorizationFisher.tex:1543`)**:
alias of `exists_dual_minimizer`. -/
theorem dual_no_gap_part2 {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {α : ℝ} (hα : 0 < α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ∃ f_star : Lp ℝ 1 (domainMeasure 𝒳),
      IsDualFeasible 𝒳 α p₀ s f_star ∧
        ∫ x, f_star x ∂(domainMeasure 𝒳) = dualFisherInf 𝒳 α p₀ s :=
  exists_dual_minimizer h𝒳_open h𝒳_ne hα hp₀_int hp₀_nn hp₀_one hsp_int

end Lemma15AndProp3Part2

/-! ### 4. Unconditional Non-Vacuity Witness -/

section DualExistenceWitness

/-- **Non-vacuity witness**: on `unitDomainIoo` with `α = 1`, `dualFisherInf 𝒳 α p₀ s > 0`
and is attained by an explicit dual-feasible `f_star ∈ L¹(𝒳)`. -/
theorem exists_dual_existence_witness :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (α : ℝ)
      (_ : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (_ : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))))
      (p₀ s : EuclideanSpace ℝ (Fin 1) → ℝ)
      (f_star : Lp ℝ 1 (domainMeasure 𝒳)),
      IsOpen 𝒳 ∧ 𝒳.Nonempty ∧ 0 < α ∧
        Integrable p₀ (domainMeasure 𝒳) ∧ (∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) ∧
        (∫ x, p₀ x ∂(domainMeasure 𝒳) = 1) ∧
        Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) ∧
        0 < dualFisherInf 𝒳 α p₀ s ∧
        IsDualFeasible 𝒳 α p₀ s f_star ∧
        ∫ x, f_star x ∂(domainMeasure 𝒳) = dualFisherInf 𝒳 α p₀ s := by
  obtain ⟨𝒳, P, θ₀, u, p₀, s₀, h𝒳_open, h𝒳_ne, hP, -, hp₀_meas, hp₀_nn, hPθ₀, hu, hI_pos, -⟩ :=
    exists_continuous_fisher_witness.{0}
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  let dm := domainMeasure 𝒳
  let _mW : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 dm)) := borel _
  have _bW : BorelSpace (WeakDual ℝ (Lp ℝ 1 dm)) := ⟨rfl⟩
  have h_lint : ∫⁻ x, ENNReal.ofReal (p₀ x) ∂dm = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPθ₀, measure_univ]
  have hp₀_int : Integrable p₀ dm := ⟨hp₀_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hp₀_nn)]; exact h_lint.trans_lt ENNReal.one_lt_top⟩
  have hp₀_one : ∫ x, p₀ x ∂dm = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp₀_nn) hp₀_meas.aestronglyMeasurable,
      h_lint, ENNReal.toReal_one]
  let s : EuclideanSpace ℝ (Fin 1) → ℝ := u
  have hs_meas : Measurable s := (Lp.stronglyMeasurable u).measurable
  have hsp_int : Integrable (fun x ↦ s x * p₀ x) dm := by
    have hu_int : Integrable s (P θ₀) := (Lp.memLp u).integrable one_le_two
    refine ⟨(hs_meas.mul hp₀_meas).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖s x * p₀ x‖ₑ ∂dm) < ⊤
    have h_eq_l : ∫⁻ x, ‖s x * p₀ x‖ₑ ∂dm = ∫⁻ x, ‖s x‖ₑ ∂(P θ₀) := by
      rw [hPθ₀, lintegral_withDensity_eq_lintegral_mul (domainMeasure 𝒳)
        hp₀_meas.ennreal_ofReal hs_meas.eNorm]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [eNorm_mul, mul_comm, Real.eNorm_eq_ofReal_abs (p₀ x),
        abs_of_nonneg (hp₀_nn x)]; rfl
    rw [h_eq_l]; exact hu_int.2
  have hIs_pos : 0 < ∫ x, |s x| * p₀ x ∂dm := by
    have hu_ae : s =ᵐ[P θ₀] s₀ := hu; rw [hPθ₀] at hu_ae
    have hae : (fun x ↦ |s x| * p₀ x) =ᵐ[dm] fun x ↦ |s₀ x| * p₀ x :=
      ((ae_withDensity_iff hp₀_meas.ennreal_ofReal).mp hu_ae).mono fun x hx ↦ by
        dsimp only; by_cases hp : p₀ x = 0
        · simp [hp]
        · rw [hx (by simpa [ENNReal.ofReal_eq_zero] using lt_of_le_of_ne (hp₀_nn x) (Ne.symm hp))]
    rwa [integral_congr_ae hae]
  obtain ⟨f_star, hf_feas, hf_int⟩ :=
    exists_dual_minimizer h𝒳_open h𝒳_ne one_pos hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int
  have hr_pos : ∃ r ∈ hyperrectSet 𝒳 1, 0 < contFisherObj 𝒳 p₀ s r := by
    by_cases h0 : ∫ x, s x * p₀ x ∂dm = 0
    · let E : Set (EuclideanSpace ℝ (Fin 1)) := { x | 0 < s x }
      have hE : MeasurableSet E := measurableSet_lt measurable_const hs_meas
      have h_abs_int : Integrable (fun x ↦ |s x| * p₀ x) dm :=
        hsp_int.abs.congr (.of_forall fun x ↦ by dsimp only; rw [abs_mul, abs_of_nonneg (hp₀_nn x)])
      have h_eq_pos : ∫ x in E, s x * p₀ x ∂dm = (1 / 2 : ℝ) * ∫ x, |s x| * p₀ x ∂dm := by
        have h_add := integral_add_compl hE hsp_int
        have h_abs_add := integral_add_compl hE h_abs_int
        have h1 : ∫ x in E, |s x| * p₀ x ∂dm = ∫ x in E, s x * p₀ x ∂dm :=
          setIntegral_congr_ae hE (.of_forall fun x hx ↦ by rw [abs_of_pos (show 0 < s x from hx)])
        have h2 : ∫ x in Eᶜ, |s x| * p₀ x ∂dm = -∫ x in Eᶜ, s x * p₀ x ∂dm := by
          rw [← integral_neg]; exact setIntegral_congr_ae hE.compl (.of_forall fun x hx ↦ by
            rw [abs_of_nonpos (not_lt.mp hx)]; ring)
        linarith
      let r_E := indicatorWeakDual 𝒳 zero_le_one hE
      have hr_E := indicatorWeakDual_mem_hyperrectSet 𝒳 zero_le_one hE
      have h_num : ∫ x, s x * ofLpWeakDual 𝒳 r_E x * p₀ x ∂dm =
          (Real.exp 1 - 1) * ∫ x in E, s x * p₀ x ∂dm := by
        rw [show (∫ x, s x * ofLpWeakDual 𝒳 r_E x * p₀ x ∂dm) =
            ∫ x, ofLpWeakDual 𝒳 r_E x * (s x * p₀ x) ∂dm from
          integral_congr_ae (.of_forall fun _ ↦ by ring),
          integral_ofLpWeakDual_indicatorWeakDual_mul 𝒳 zero_le_one hE hsp_int, h0, zero_add]
      have h_den_pos : 0 < tildeP 𝒳 p₀ r_E := lt_of_lt_of_le zero_lt_one
        (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one hr_E).1
      have h_exp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
      refine ⟨r_E, hr_E, ?_⟩; rw [contFisherObj_apply, h_num]
      exact div_pos (sq_pos_of_ne_zero (mul_pos h_exp_pos (by linarith)).ne') h_den_pos
    · refine ⟨unitWeakDual 𝒳, unitWeakDual_mem_hyperrectSet 𝒳 zero_le_one, ?_⟩
      have h_num : ∫ x, s x * ofLpWeakDual 𝒳 (unitWeakDual 𝒳) x * p₀ x ∂dm =
          ∫ x, s x * p₀ x ∂dm := integral_congr_ae
        ((ofLpWeakDual_unitWeakDual_ae 𝒳).mono fun x hx ↦ by dsimp only; rw [hx, mul_one])
      have h_den : tildeP 𝒳 p₀ (unitWeakDual 𝒳) = 1 := by
        rw [tildeP_apply, integral_congr_ae ((ofLpWeakDual_unitWeakDual_ae 𝒳).mono fun x hx ↦ by
          dsimp only; rw [hx, one_mul] :
          (fun x ↦ ofLpWeakDual 𝒳 (unitWeakDual 𝒳) x * p₀ x) =ᵐ[dm] p₀)]; exact hp₀_one
      rw [contFisherObj_apply, h_num, h_den, div_one]; exact sq_pos_of_ne_zero h0
  obtain ⟨r_E, hr_E, h_i_pos⟩ := hr_pos
  have h_A_le : dualOpA 𝒳 f_star r_E ≤ Real.exp 1 * ‖f_star‖ := by
    rw [dualOpA_eq_integral, L1.norm_eq_integral_norm, ← integral_const_mul]
    have hf_s_int := memLp_one_iff_integrable.mp (Lp.memLp f_star)
    refine integral_mono_ae (hf_s_int.bdd_mul (c := Real.exp 1) (Lp.aestronglyMeasurable _)
        ((mem_hyperrectSet_iff.mp hr_E).mono fun _ hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2))
      (hf_s_int.norm.const_mul _) ((mem_hyperrectSet_iff.mp hr_E).mono fun x hx ↦ by
        dsimp only; rw [Real.norm_eq_abs]
        calc ofLpWeakDual 𝒳 r_E x * f_star x ≤ |ofLpWeakDual 𝒳 r_E x * f_star x| := le_abs_self _
          _ = |ofLpWeakDual 𝒳 r_E x| * |f_star x| := abs_mul _ _
          _ ≤ Real.exp 1 * |f_star x| := by
              rw [abs_of_nonneg (by linarith [hx.1])]
              exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _))
  have h_norm_le :=
    dualFeasible_norm_lp_le_integral one_pos hp₀_int (.of_forall hp₀_nn) hp₀_one hf_feas
  rw [hf_int] at h_norm_le
  have h_fe := (isDualFeasible_iff 𝒳 1 p₀ s).mp hf_feas r_E hr_E
  have hI_pos : 0 < dualFisherInf 𝒳 1 p₀ s := by
    by_contra! hle
    have h_coeff : 0 ≤ (Real.exp 1 + 1) / (Real.exp 1 - 1) := by
      have : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos); positivity
    have h_norm_le0 : ‖f_star‖ ≤ 0 := (h_norm_le.trans (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hle h_coeff)).trans_eq (zero_mul _)
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le h_norm_le0]
  exact ⟨𝒳, 1, _mW, _bW, p₀, s, f_star, h𝒳_open, h𝒳_ne, one_pos, hp₀_int,
    (.of_forall hp₀_nn), hp₀_one, hsp_int, hI_pos, hf_feas, hf_int⟩

end DualExistenceWitness

end Papers.arxiv_2507_21769
