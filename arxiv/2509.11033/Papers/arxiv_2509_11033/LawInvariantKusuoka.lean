module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Hattori, "Choquet integration with
   submodular function on measurable space with sigma-algebra generating chain",
   arXiv:2509.11033, https://arxiv.org/abs/2509.11033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11033.LawInvariant
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kusuoka Representation of Law-Invariant Uniform Submodular Capacities

This module formalizes the second half of Section 4 of Tetsuya Hattori, *Choquet integration with
submodular function on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`):

- The Kusuoka distribution function `kusuokaCdf`, Stieltjes function `kusuokaStieltjes`, and
  probability measure `kusuokaMeasure` (`m` on `(0, 1]`, Eqs. `(rskmSKm)` and
  `(abscontigeneratedmeassprealsprf)`).
- **Lemma 4.7** (`kusuoka_inv_integral_eq`, `\lema{abscontigeneratedmeassprealsprf}`): evaluation of
  the spectral integral `kusuokaSpectralFunc` (`g(γ) = ∫ α in [1 - γ, 1], α⁻¹ ∂m`, Eq.
  `(rskmSKzeta)`) in terms of `rightContInv (rnDistFunc μ ν)`.
- **Proposition 4.8** (`uniformCapacity_choquetIntegral_eq_kusuoka_integral`, Eq. `(rskmSKm2vf)`):
  Kusuoka-type spectral mixture representation of `choquetIntegral (uniformCapacity μ ν) f` via
  `kusuokaTailRisk` (`v_α(f)`).

## Main declarations

- `Papers.arxiv_2509_11033.kusuokaCdf`
- `Papers.arxiv_2509_11033.kusuokaStieltjes`
- `Papers.arxiv_2509_11033.kusuokaMeasure`
- `Papers.arxiv_2509_11033.isProbabilityMeasure_kusuokaMeasure`
- `Papers.arxiv_2509_11033.kusuokaMeasure_real_Ioc`
- `Papers.arxiv_2509_11033.kusuokaMeasure_real_Ioo`
- `Papers.arxiv_2509_11033.kusuokaMeasure_real_singleton_one`
- `Papers.arxiv_2509_11033.kusuokaSpectralFunc`
- `Papers.arxiv_2509_11033.kusuoka_inv_integral_eq`
- `Papers.arxiv_2509_11033.kusuokaTailRisk`
- `Papers.arxiv_2509_11033.uniformCapacity_choquetIntegral_eq_kusuoka_integral`

## Source correspondence

- `cmod24TMJt.tex`
  (Section 4, lines 2165–2390, `arXiv:2509.11033v1`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_11033

section KusuokaMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cumulative distribution function defining the Kusuoka Stieltjes measure `m` on `(0, 1]`
(Eq. `(rskmSKm)`). -/
noncomputable def kusuokaCdf (μ ν : Measure Ω) (γ : ℝ) : ℝ :=
  if γ ≤ 0 then 0 else if 1 ≤ γ then 1 else
    (μ.real Set.univ)⁻¹ *
      ∫ y in {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y},
        (ν.real Set.univ - rnDistFunc μ ν y)

/-- `kusuokaCdf μ ν` vanishes on `(-∞, 0]`. -/
@[simp]
theorem kusuokaCdf_of_nonpos (μ ν : Measure Ω) {γ : ℝ} (hγ : γ ≤ 0) :
    kusuokaCdf μ ν γ = 0 := by
  simp [kusuokaCdf, hγ]

/-- `kusuokaCdf μ ν` vanishes at `0`. -/
theorem kusuokaCdf_zero (μ ν : Measure Ω) : kusuokaCdf μ ν 0 = 0 :=
  kusuokaCdf_of_nonpos μ ν le_rfl

/-- `kusuokaCdf μ ν` equals `1` on `[1, ∞)`. -/
@[simp]
theorem kusuokaCdf_of_one_le (μ ν : Measure Ω) {γ : ℝ} (hγ : 1 ≤ γ) :
    kusuokaCdf μ ν γ = 1 := by
  simp [kusuokaCdf, hγ, not_le.mpr (lt_of_lt_of_le zero_lt_one hγ)]

/-- `kusuokaCdf μ ν` equals `1` at `1`. -/
theorem kusuokaCdf_one (μ ν : Measure Ω) : kusuokaCdf μ ν 1 = 1 :=
  kusuokaCdf_of_one_le μ ν le_rfl

private lemma rnDistFunc_nonneg (μ ν : Measure Ω) (y : ℝ) : 0 ≤ rnDistFunc μ ν y := by
  rw [rnDistFunc_apply]
  exact distFunc_nonneg ν _ y

private lemma rnDistFunc_le_univ (μ ν : Measure Ω) [IsFiniteMeasure ν] (y : ℝ) :
    rnDistFunc μ ν y ≤ ν.real Set.univ := by
  rw [rnDistFunc_apply]
  exact distFunc_le_univ ν _ y

private lemma monotone_rnDistFunc (μ ν : Measure Ω) [IsFiniteMeasure ν] :
    Monotone (rnDistFunc μ ν) := fun y₁ y₂ hy ↦ by
  rw [rnDistFunc_apply, rnDistFunc_apply]
  exact monotone_distFunc ν _ hy

private lemma measurable_rnDistFunc (μ ν : Measure Ω) [IsFiniteMeasure ν] :
    Measurable (rnDistFunc μ ν) :=
  (monotone_rnDistFunc μ ν).measurable

private lemma tendsto_rnDistFunc_atTop (μ ν : Measure Ω) [IsFiniteMeasure ν] :
    Tendsto (rnDistFunc μ ν) atTop (𝓝 (ν.real Set.univ)) := by
  rw [show rnDistFunc μ ν = distFunc ν (rnDerivReal μ ν) from funext (rnDistFunc_apply μ ν)]
  exact tendsto_distFunc_atTop ν (rnDerivReal μ ν)

private lemma measureReal_univ_pos_of_ac {μ ν : Measure Ω} [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) : 0 < ν.real Set.univ := by
  by_contra hle
  push Not at hle
  have hν0 : ν Set.univ = 0 := by
    rw [← measureReal_eq_zero_iff]
    exact le_antisymm hle measureReal_nonneg
  have hμ0 : μ Set.univ = 0 := hμν hν0
  have hμr0 : μ.real Set.univ = 0 := by simp [measureReal_def, hμ0]
  linarith

private lemma measurableSet_kusuokaDomain (μ ν : Measure Ω) [IsFiniteMeasure ν] (γ : ℝ) :
    MeasurableSet {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y} :=
  measurableSet_Ici.inter (measurableSet_le measurable_const (measurable_rnDistFunc μ ν))

private lemma kusuokaDomain_subset_Ici (μ ν : Measure Ω) (γ : ℝ) :
    {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y} ⊆ Set.Ici (0 : ℝ) :=
  fun _ hy ↦ hy.1

private lemma integrableOn_Ici_univ_sub_rnDistFunc (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    IntegrableOn (fun y : ℝ ↦ ν.real Set.univ - rnDistFunc μ ν y) (Set.Ici (0 : ℝ)) volume :=
  (integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma setIntegral_Ici_univ_sub_rnDistFunc {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    ∫ y in Set.Ici (0 : ℝ), (ν.real Set.univ - rnDistFunc μ ν y) = μ.real Set.univ := by
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
  have heq : EqOn (fun y : ℝ ↦ ν.real Set.univ - rnDistFunc μ ν y)
      (fun y : ℝ ↦ ν.real {ω | y < rnDerivReal μ ν ω}) (Set.Ioi (0 : ℝ)) := fun y _ ↦
    (measureReal_rnDerivReal_gt_eq μ ν y).symm
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_eq_setIntegral_Ioi_measureReal_gt (rnDerivReal_nonneg μ ν)
      (integrable_rnDerivReal μ ν),
    integral_rnDerivReal hμν]

private lemma kusuokaCdf_eq_integral_all {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) (γ : ℝ) :
    kusuokaCdf μ ν γ = (μ.real Set.univ)⁻¹ *
      ∫ y in {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y},
        (ν.real Set.univ - rnDistFunc μ ν y) := by
  by_cases hγ0 : γ ≤ 0
  · rw [kusuokaCdf_of_nonpos μ ν hγ0]
    have hzero : ∫ y in {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y},
        (ν.real Set.univ - rnDistFunc μ ν y) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have h1 : ν.real Set.univ ≤ (1 - γ) * ν.real Set.univ :=
        le_mul_of_one_le_left measureReal_nonneg (by linarith)
      have h2 : rnDistFunc μ ν y ≤ ν.real Set.univ := rnDistFunc_le_univ μ ν y
      have h3 : (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y := hy.2
      linarith
    rw [hzero, mul_zero]
  · by_cases hγ1 : 1 ≤ γ
    · rw [kusuokaCdf_of_one_le μ ν hγ1]
      have hset : {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y} =
          Set.Ici (0 : ℝ) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
        intro _
        have hle0 : (1 - γ) * ν.real Set.univ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg
        exact hle0.trans (rnDistFunc_nonneg μ ν y)
      rw [hset, setIntegral_Ici_univ_sub_rnDistFunc hμν, inv_mul_cancel₀ hμ_pos.ne']
    · simp [kusuokaCdf, hγ0, hγ1]

/-- Integral representation of `kusuokaCdf μ ν` for all `γ > 0` (Eq. `(rskmSKm)`). -/
theorem kusuokaCdf_eq_integral {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) {γ : ℝ} (_hγ : 0 < γ) :
    kusuokaCdf μ ν γ = (μ.real Set.univ)⁻¹ *
      ∫ y in {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y},
        (ν.real Set.univ - rnDistFunc μ ν y) :=
  kusuokaCdf_eq_integral_all hμν hμ_pos γ

/-- Monotonicity of `kusuokaCdf μ ν`. -/
theorem monotone_kusuokaCdf {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) : Monotone (kusuokaCdf μ ν) := by
  intro γ₁ γ₂ hle
  rw [kusuokaCdf_eq_integral_all hμν hμ_pos γ₁, kusuokaCdf_eq_integral_all hμν hμ_pos γ₂]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ_pos.le)
  have hsub : {y : ℝ | 0 ≤ y ∧ (1 - γ₁) * ν.real Set.univ ≤ rnDistFunc μ ν y} ⊆
      {y : ℝ | 0 ≤ y ∧ (1 - γ₂) * ν.real Set.univ ≤ rnDistFunc μ ν y} := fun y hy ↦
    ⟨hy.1, le_trans (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg) hy.2⟩
  refine setIntegral_mono_set
    ((integrableOn_Ici_univ_sub_rnDistFunc μ ν).mono_set (kusuokaDomain_subset_Ici μ ν γ₂)) ?_
    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
  exact ae_of_all _ fun y ↦ sub_nonneg.mpr (rnDistFunc_le_univ μ ν y)

/-- Right-continuity of `kusuokaCdf μ ν` at every `γ : ℝ`. -/
theorem continuousWithinAt_kusuokaCdf_Ici {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) (γ : ℝ) :
    ContinuousWithinAt (kusuokaCdf μ ν) (Set.Ici γ) γ := by
  let g : ℝ → ℝ := fun y ↦ ν.real Set.univ - rnDistFunc μ ν y
  let u : ℕ → ℝ := fun n ↦ γ + 1 / ((n : ℝ) + 1)
  have htend_u : Tendsto u atTop (𝓝 γ) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [u, add_zero] using tendsto_const_nhds.add h0
  let Fseq : ℕ → ℝ → ℝ := fun n ↦
    {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g
  let Flim : ℝ → ℝ := {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g
  have hbound : Integrable ((Set.Ici (0 : ℝ)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr (integrableOn_Ici_univ_sub_rnDistFunc μ ν)
  have htend_int : Tendsto (fun n ↦ ∫ y, Fseq n y) atTop (𝓝 (∫ y, Flim y)) := by
    refine tendsto_integral_of_dominated_convergence ((Set.Ici (0 : ℝ)).indicator g)
      (fun n ↦ ?_) hbound (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · exact ((measurable_const.sub (measurable_rnDistFunc μ ν)).indicator
        (measurableSet_kusuokaDomain μ ν (u n))).aestronglyMeasurable
    · have h0 : 0 ≤ Fseq n y :=
        Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (rnDistFunc_le_univ μ ν _)) _
      rw [Real.norm_of_nonneg h0]
      dsimp only [Fseq]
      by_cases hy : y ∈ {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1]
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (rnDistFunc_le_univ μ ν _)) _
    · dsimp only [Fseq, Flim]
      by_cases hy : y ∈ {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y}
      · have hconst : ∀ n,
            {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g y =
              {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g y :=
          fun n ↦ by
          have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y} := by
            refine ⟨hy.1, le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) hy.2⟩
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            dsimp only [u]
            linarith
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
        simp_rw [hconst]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hy]
        by_cases hy0 : 0 ≤ y
        · have hlt : rnDistFunc μ ν y < (1 - γ) * ν.real Set.univ := by
            by_contra hle
            push Not at hle
            exact hy ⟨hy0, hle⟩
          have hlim_c : Tendsto (fun n ↦ (1 - u n) * ν.real Set.univ) atTop
              (𝓝 ((1 - γ) * ν.real Set.univ)) :=
            (tendsto_const_nhds.sub htend_u).mul tendsto_const_nhds
          have hev : ∀ᶠ n in atTop, rnDistFunc μ ν y < (1 - u n) * ν.real Set.univ :=
            (tendsto_order.mp hlim_c).1 _ hlt
          refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
          dsimp only
          have hnot : y ∉ {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y} :=
            fun (hmem : _ ≤ _ ∧ _) ↦ not_lt_of_ge hmem.2 hn
          rw [Set.indicator_of_notMem hnot]
        · have hconst : ∀ n,
              {y : ℝ | 0 ≤ y ∧ (1 - u n) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g y =
                0 := fun n ↦ Set.indicator_of_notMem (fun (hmem : _ ≤ _ ∧ _) ↦ hy0 hmem.1) _
          simp_rw [hconst]
          exact tendsto_const_nhds
  have htend_seq : Tendsto (fun n ↦ kusuokaCdf μ ν (u n)) atTop (𝓝 (kusuokaCdf μ ν γ)) := by
    have heq_n : ∀ n, kusuokaCdf μ ν (u n) = (μ.real Set.univ)⁻¹ * ∫ y, Fseq n y := fun n ↦ by
      rw [kusuokaCdf_eq_integral_all hμν hμ_pos (u n),
        integral_indicator (measurableSet_kusuokaDomain μ ν (u n))]
    have heq_lim : kusuokaCdf μ ν γ = (μ.real Set.univ)⁻¹ * ∫ y, Flim y := by
      rw [kusuokaCdf_eq_integral_all hμν hμ_pos γ,
        integral_indicator (measurableSet_kusuokaDomain μ ν γ)]
    simp_rw [heq_n, heq_lim]
    exact tendsto_const_nhds.mul htend_int
  have hmono := monotone_kusuokaCdf hμν hμ_pos
  have hnhdsGT : Tendsto (kusuokaCdf μ ν) (𝓝[>] γ) (𝓝 (kusuokaCdf μ ν γ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend_seq ε hε
    refine mem_nhdsGT_iff_exists_Ioo_subset.mpr
      ⟨u n, lt_add_of_pos_right γ (by positivity), fun z hz ↦ ?_⟩
    have hlo : kusuokaCdf μ ν γ ≤ kusuokaCdf μ ν z := hmono hz.1.le
    have hhi : kusuokaCdf μ ν z ≤ kusuokaCdf μ ν (u n) := hmono hz.2.le
    have hn' := hn n le_rfl
    dsimp only [Set.mem_ofPred_eq]
    rw [Real.dist_eq, abs_lt] at hn' ⊢
    exact ⟨by linarith, by linarith⟩
  have heq : Set.Ici γ = insert γ (Set.Ioi γ) := by ext x; simp [le_iff_lt_or_eq, or_comm]
  rw [ContinuousWithinAt, heq, nhdsWithin_insert]
  exact Tendsto.sup (tendsto_pure_nhds (kusuokaCdf μ ν) γ) hnhdsGT

/-- Limit of `kusuokaCdf μ ν` at `-∞` equals `0`. -/
theorem tendsto_kusuokaCdf_atBot (μ ν : Measure Ω) :
    Tendsto (kusuokaCdf μ ν) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun _ hx ↦
    (kusuokaCdf_of_nonpos μ ν hx).symm)

/-- Limit of `kusuokaCdf μ ν` at `+∞` equals `1`. -/
theorem tendsto_kusuokaCdf_atTop (μ ν : Measure Ω) :
    Tendsto (kusuokaCdf μ ν) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦
    (kusuokaCdf_of_one_le μ ν hx).symm)

/-- Bundled `StieltjesFunction ℝ` associated with `kusuokaCdf μ ν`. -/
noncomputable def kusuokaStieltjes (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) : StieltjesFunction ℝ where
  toFun := kusuokaCdf μ ν
  mono' := monotone_kusuokaCdf hμν hμ_pos
  right_continuous' := continuousWithinAt_kusuokaCdf_Ici hμν hμ_pos

/-- Evaluation of `kusuokaStieltjes` as `kusuokaCdf`. -/
@[simp]
theorem kusuokaStieltjes_apply (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) (γ : ℝ) :
    kusuokaStieltjes μ ν hμν hμ_pos γ = kusuokaCdf μ ν γ := by
  rfl

/-- The Kusuoka Stieltjes probability measure `m` on `(0, 1]` (Eq. `(rskmSKm)`). -/
noncomputable def kusuokaMeasure (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) : Measure ℝ :=
  (kusuokaStieltjes μ ν hμν hμ_pos).measure

/-- `kusuokaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_kusuokaMeasure {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    IsProbabilityMeasure (kusuokaMeasure μ ν hμν hμ_pos) :=
  (kusuokaStieltjes μ ν hμν hμ_pos).isProbabilityMeasure
    (tendsto_kusuokaCdf_atBot μ ν) (tendsto_kusuokaCdf_atTop μ ν)

/-- `kusuokaMeasure` assigns zero mass to `(-∞, 0]`. -/
theorem kusuokaMeasure_Iic_zero {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    kusuokaMeasure μ ν hμν hμ_pos (Set.Iic 0) = 0 := by
  rw [kusuokaMeasure, (kusuokaStieltjes μ ν hμν hμ_pos).measure_Iic (tendsto_kusuokaCdf_atBot μ ν)]
  simp

/-- `kusuokaMeasure` assigns zero mass to `(1, ∞)`. -/
theorem kusuokaMeasure_Ioi_one {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    kusuokaMeasure μ ν hμν hμ_pos (Set.Ioi 1) = 0 := by
  rw [kusuokaMeasure, (kusuokaStieltjes μ ν hμν hμ_pos).measure_Ioi (tendsto_kusuokaCdf_atTop μ ν)]
  simp

/-- `kusuokaMeasure` gives full mass `1` to `(0, 1]`. -/
theorem kusuokaMeasure_Ioc_zero_one {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    kusuokaMeasure μ ν hμν hμ_pos (Set.Ioc 0 1) = 1 := by
  rw [kusuokaMeasure, StieltjesFunction.measure_Ioc]
  simp

/-- Eq. `(rskmSKm)` (right form): for `γ ∈ Set.Ioc (0 : ℝ) 1`,
`(kusuokaMeasure ...).real (Ioc 0 γ)` equals the normalized integral of
`ν.real Set.univ - rnDistFunc μ ν y` over `F_μ(y) ≥ (1 - γ) ν(Ω)`. -/
theorem kusuokaMeasure_real_Ioc {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioc 0 γ) = (μ.real Set.univ)⁻¹ *
      ∫ y in {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y},
        (ν.real Set.univ - rnDistFunc μ ν y) := by
  rw [Measure.real_def, kusuokaMeasure, StieltjesFunction.measure_Ioc, kusuokaStieltjes_apply,
    kusuokaStieltjes_apply, kusuokaCdf_zero, sub_zero, ENNReal.toReal_ofReal
      (by rw [← kusuokaCdf_zero μ ν]; exact monotone_kusuokaCdf hμν hμ_pos hγ.1.le),
    kusuokaCdf_eq_integral hμν hμ_pos hγ.1]

/-- Eq. `(rskmSKm)` (left form): for `γ ∈ Set.Ioc (0 : ℝ) 1`,
`(kusuokaMeasure ...).real (Ioc 0 γ)` written via Radon-Nikodym superlevel sets
`{ω | y < rnDerivReal μ ν ω}`. -/
theorem kusuokaMeasure_real_Ioc_eq_measureReal_gt {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioc 0 γ) = (μ.real Set.univ)⁻¹ *
      ∫ y in {y : ℝ | 0 ≤ y ∧ ν.real {ω | y < rnDerivReal μ ν ω} ≤ γ * ν.real Set.univ},
        ν.real {ω | y < rnDerivReal μ ν ω} := by
  rw [kusuokaMeasure_real_Ioc hμν hμ_pos hγ]
  have hset : {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ ≤ rnDistFunc μ ν y} =
      {y : ℝ | 0 ≤ y ∧ ν.real {ω | y < rnDerivReal μ ν ω} ≤ γ * ν.real Set.univ} := by
    ext y
    simp only [Set.mem_ofPred_eq, measureReal_rnDerivReal_gt_eq μ ν y]
    constructor <;> rintro ⟨hy0, hle⟩ <;> exact ⟨hy0, by linarith⟩
  rw [hset]
  congr 1
  refine setIntegral_congr_fun ?_ fun y _ ↦ (measureReal_rnDerivReal_gt_eq μ ν y).symm
  exact measurableSet_Ici.inter (measurableSet_le (Antitone.measurable fun _ _ hle ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω) measurable_const)

/-- Eq. `(abscontigeneratedmeassprealsprf)` for open intervals `(0, γ)`, `γ ∈ (0, 1]`. -/
theorem kusuokaMeasure_real_Ioo {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioo 0 γ) = (μ.real Set.univ)⁻¹ *
      ∫ y in Set.Ioi (rightContInv (rnDistFunc μ ν) ((1 - γ) * ν.real Set.univ)),
        (ν.real Set.univ - rnDistFunc μ ν y) := by
  have hν_pos := measureReal_univ_pos_of_ac hμν hμ_pos
  let f := kusuokaStieltjes μ ν hμν hμ_pos
  have hIoo_real : (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioo 0 γ) = leftLim f γ := by
    rw [Measure.real_def, kusuokaMeasure, f.measure_Ioo, kusuokaStieltjes_apply,
      kusuokaCdf_zero, sub_zero, ENNReal.toReal_ofReal]
    calc (0 : ℝ) = f 0 := (kusuokaCdf_zero μ ν).symm
      _ ≤ leftLim f γ := f.mono.le_leftLim hγ.1
  let v : ℕ → ℝ := fun n ↦ γ * (1 - 1 / ((n : ℝ) + 2))
  have hv_lt : ∀ n, v n < γ := fun n ↦ by
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    exact mul_lt_of_lt_one_right hγ.1 h1
  have hv_pos : ∀ n, 0 < v n := fun n ↦ by
    have h1 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    exact mul_pos hγ.1 h1
  have htend_v : Tendsto v atTop (𝓝 γ) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    simpa only [v, mul_one] using tendsto_const_nhds.mul hsub
  have htend_f : Tendsto (fun n ↦ f (v n)) atTop (𝓝 (leftLim f γ)) :=
    (f.mono.tendsto_leftLim γ).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_v
        (Eventually.of_forall hv_lt))
  let g : ℝ → ℝ := fun y ↦ ν.real Set.univ - rnDistFunc μ ν y
  let A_lim : Set ℝ := {y : ℝ | 0 ≤ y ∧ (1 - γ) * ν.real Set.univ < rnDistFunc μ ν y}
  have hA_lim_meas : MeasurableSet A_lim :=
    measurableSet_Ici.inter (measurableSet_lt measurable_const (measurable_rnDistFunc μ ν))
  let Gseq : ℕ → ℝ → ℝ := fun n ↦
    {y : ℝ | 0 ≤ y ∧ (1 - v n) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g
  let Glim : ℝ → ℝ := A_lim.indicator g
  have hbound : Integrable ((Set.Ici (0 : ℝ)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr (integrableOn_Ici_univ_sub_rnDistFunc μ ν)
  have htend_int : Tendsto (fun n ↦ ∫ y, Gseq n y) atTop (𝓝 (∫ y, Glim y)) := by
    refine tendsto_integral_of_dominated_convergence ((Set.Ici (0 : ℝ)).indicator g)
      (fun n ↦ ?_) hbound (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · exact ((measurable_const.sub (measurable_rnDistFunc μ ν)).indicator
        (measurableSet_kusuokaDomain μ ν (v n))).aestronglyMeasurable
    · have h0 : 0 ≤ Gseq n y :=
        Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (rnDistFunc_le_univ μ ν _)) _
      rw [Real.norm_of_nonneg h0]
      dsimp only [Gseq]
      by_cases hy : y ∈ {y : ℝ | 0 ≤ y ∧ (1 - v n) * ν.real Set.univ ≤ rnDistFunc μ ν y}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1]
      · rw [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (rnDistFunc_le_univ μ ν _)) _
    · dsimp only [Gseq, Glim]
      by_cases hy : y ∈ A_lim
      · rw [Set.indicator_of_mem hy]
        have hlim_c : Tendsto (fun n ↦ (1 - v n) * ν.real Set.univ) atTop
            (𝓝 ((1 - γ) * ν.real Set.univ)) :=
          (tendsto_const_nhds.sub htend_v).mul tendsto_const_nhds
        have hev : ∀ᶠ n in atTop, (1 - v n) * ν.real Set.univ < rnDistFunc μ ν y :=
          (tendsto_order.mp hlim_c).2 _ hy.2
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        dsimp only
        have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ (1 - v n) * ν.real Set.univ ≤ rnDistFunc μ ν y} :=
          ⟨hy.1, hn.le⟩
        rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hy]
        have hconst : ∀ n,
            {y : ℝ | 0 ≤ y ∧ (1 - v n) * ν.real Set.univ ≤ rnDistFunc μ ν y}.indicator g y =
              0 := fun n ↦ by
          refine Set.indicator_of_notMem (fun (hmem : _ ≤ _ ∧ _) ↦ hy ⟨hmem.1, ?_⟩) _
          have hlt : (1 - γ) * ν.real Set.univ < (1 - v n) * ν.real Set.univ :=
            mul_lt_mul_of_pos_right (by linarith [hv_lt n]) hν_pos
          exact lt_of_lt_of_le hlt hmem.2
        simp_rw [hconst]
        exact tendsto_const_nhds
  have htend_f2 : Tendsto (fun n ↦ f (v n)) atTop (𝓝 ((μ.real Set.univ)⁻¹ * ∫ y, Glim y)) := by
    have heq_n : ∀ n, f (v n) = (μ.real Set.univ)⁻¹ * ∫ y, Gseq n y := fun n ↦ by
      rw [kusuokaStieltjes_apply, kusuokaCdf_eq_integral hμν hμ_pos (hv_pos n),
        integral_indicator (measurableSet_kusuokaDomain μ ν (v n))]
    simp_rw [heq_n]
    exact tendsto_const_nhds.mul htend_int
  have hlim_eq : leftLim f γ = (μ.real Set.univ)⁻¹ * ∫ y in A_lim, g y := by
    rw [← integral_indicator hA_lim_meas]
    exact tendsto_nhds_unique htend_f htend_f2
  rw [hIoo_real, hlim_eq]
  congr 1
  let a := rightContInv (rnDistFunc μ ν) ((1 - γ) * ν.real Set.univ)
  have ha : 0 ≤ a := rightContInv_nonneg _ _
  have hne : {z : ℝ | 0 ≤ z ∧ (1 - γ) * ν.real Set.univ < rnDistFunc μ ν z}.Nonempty := by
    have hlt : (1 - γ) * ν.real Set.univ < ν.real Set.univ := by
      have : 1 - γ < 1 := by linarith [hγ.1]
      exact mul_lt_of_lt_one_left hν_pos this
    obtain ⟨z, hz1, hz2⟩ :=
      (((tendsto_order.mp (tendsto_rnDistFunc_atTop μ ν)).1 _ hlt).and
        (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨z, hz2, hz1⟩
  have hsub1 : Set.Ioi a ⊆ A_lim := fun y hy ↦ by
    have hy_gt : a < y := hy
    have hy0 : 0 ≤ y := ha.trans hy_gt.le
    refine ⟨hy0, ?_⟩
    exact lt_apply_of_rightContInv_lt (F := rnDistFunc μ ν)
      ((monotone_rnDistFunc μ ν).monotoneOn (Set.Ici 0)) hy0 hy_gt hne
  have hsub2 : A_lim ⊆ Set.Ici a := fun y hy ↦ rightContInv_le hy.1 hy.2
  have hae : A_lim =ᵐ[volume] Set.Ioi a := by
    rw [MeasureTheory.ae_eq_set]
    have hdiff1 : A_lim \ Set.Ioi a ⊆ {a} := fun y ⟨hy1, hy2⟩ ↦
      Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp (by simpa using hy2)) (hsub2 hy1))
    have hdiff2 : Set.Ioi a \ A_lim = ∅ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hy ↦ hsub1 hy
    exact ⟨measure_mono_null hdiff1 (measure_singleton a), by simp [hdiff2]⟩
  exact setIntegral_congr_set hae

/-- Atom mass at `1`: `(kusuokaMeasure ...).real {1} = (ν(Ω) / μ(Ω)) * F_μ⁻¹(0)`. -/
theorem kusuokaMeasure_real_singleton_one {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    (kusuokaMeasure μ ν hμν hμ_pos).real {1} =
      (ν.real Set.univ / μ.real Set.univ) * rightContInv (rnDistFunc μ ν) 0 := by
  have hm_prob := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  let m := kusuokaMeasure μ ν hμν hμ_pos
  have hIoc1 : m.real (Set.Ioc 0 1) = 1 := by
    rw [Measure.real_def, kusuokaMeasure_Ioc_zero_one hμν hμ_pos, ENNReal.toReal_one]
  have hsplit : Set.Ioo (0 : ℝ) 1 ∪ {1} = Set.Ioc 0 1 := by simp
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) {1} := by simp
  have hm_add : m.real (Set.Ioo 0 1) + m.real {1} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton 1), hsplit, hIoc1]
  have hIoo1 := kusuokaMeasure_real_Ioo hμν hμ_pos (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc 0 1)
  simp only [sub_self, zero_mul] at hIoo1
  let a0 := rightContInv (rnDistFunc μ ν) 0
  have ha0 : 0 ≤ a0 := rightContInv_nonneg _ 0
  have hint := integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl
  have h_univ :
      (μ.real Set.univ)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), (ν.real Set.univ - rnDistFunc μ ν y) = 1 := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_Ici_univ_sub_rnDistFunc hμν,
      inv_mul_cancel₀ hμ_pos.ne']
  have h_union : ∫ y in Set.Ioi (0 : ℝ), (ν.real Set.univ - rnDistFunc μ ν y) =
      (∫ y in Set.Ioc (0 : ℝ) a0, (ν.real Set.univ - rnDistFunc μ ν y)) +
        ∫ y in Set.Ioi a0, (ν.real Set.univ - rnDistFunc μ ν y) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ha0)),
      Set.Ioc_union_Ioi_eq_Ioi ha0]
  have hIoc_a0 : ∫ y in Set.Ioc (0 : ℝ) a0, (ν.real Set.univ - rnDistFunc μ ν y) =
      a0 * ν.real Set.univ := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have heq : EqOn (fun y : ℝ ↦ ν.real Set.univ - rnDistFunc μ ν y) (fun _ ↦ ν.real Set.univ)
        (Set.Ioo 0 a0) := fun y hy ↦ by
      have hle : rnDistFunc μ ν y ≤ 0 := apply_le_of_lt_rightContInv _ hy.1.le hy.2
      have hge : 0 ≤ rnDistFunc μ ν y := rnDistFunc_nonneg μ ν y
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le ha0, sub_zero]
  have hm_sing : m.real {1} = (μ.real Set.univ)⁻¹ *
      ∫ y in Set.Ioc (0 : ℝ) a0, (ν.real Set.univ - rnDistFunc μ ν y) := by
    have h1 : m.real {1} = 1 - m.real (Set.Ioo 0 1) := by linarith
    dsimp only [m] at h1
    rw [h1, hIoo1, ← h_univ, h_union]
    ring
  rw [hm_sing, hIoc_a0]
  ring

end KusuokaMeasure

/-! ### Lemma 4.7 (`\lema{abscontigeneratedmeassprealsprf}`) -/

section KusuokaSpectral

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spectral integral `g(γ) = ∫ α in [1 - γ, 1], α⁻¹ ∂m` (Eq. `(rskmSKzeta)`). -/
noncomputable def kusuokaSpectralFunc (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) (γ : ℝ) : ℝ :=
  ∫ α in Set.Icc (1 - γ) 1, α⁻¹ ∂(kusuokaMeasure μ ν hμν hμ_pos)

/-- Pointwise evaluation of `kusuokaSpectralFunc`. -/
@[simp]
theorem kusuokaSpectralFunc_apply (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) (γ : ℝ) :
    kusuokaSpectralFunc μ ν hμν hμ_pos γ =
      ∫ α in Set.Icc (1 - γ) 1, α⁻¹ ∂(kusuokaMeasure μ ν hμν hμ_pos) := by
  rfl

/-- Evaluation at `γ = 0`: `kusuokaSpectralFunc μ ν hμν hμ_pos 0 = m.real {1}`. -/
theorem kusuokaSpectralFunc_zero {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) :
    kusuokaSpectralFunc μ ν hμν hμ_pos 0 = (kusuokaMeasure μ ν hμν hμ_pos).real {1} := by
  rw [kusuokaSpectralFunc_apply, sub_zero, Set.Icc_self, Measure.restrict_singleton,
    integral_smul_measure, integral_dirac, smul_eq_mul, inv_one, mul_one, Measure.real_def]

/-- Integrability of `α ↦ α⁻¹` on `Set.Icc (1 - γ) 1` wrt `kusuokaMeasure` for `γ ∈ [0, 1)`. -/
theorem integrableOn_inv_Icc_kusuokaMeasure {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    IntegrableOn (fun α : ℝ ↦ α⁻¹) (Set.Icc (1 - γ) 1) (kusuokaMeasure μ ν hμν hμ_pos) := by
  have hm := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  have hpos : 0 < 1 - γ := by linarith [hγ.2]
  refine IntegrableOn.of_bound (measure_lt_top (kusuokaMeasure μ ν hμν hμ_pos) _)
    measurable_inv.aestronglyMeasurable (1 - γ)⁻¹ ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun α hα ↦ ?_
  have hα_pos : 0 < α := lt_of_lt_of_le hpos hα.1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
  exact inv_anti₀ hpos hα.1

private lemma kusuokaSpectralFunc_one_sub_eq_lintegral {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) =
      ∫⁻ α in Set.Icc u 1, ENNReal.ofReal α⁻¹ ∂(kusuokaMeasure μ ν hμν hμ_pos) := by
  have h1u : 1 - u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hint := integrableOn_inv_Icc_kusuokaMeasure hμν hμ_pos h1u
  have hsub_eq : 1 - (1 - u) = u := by ring
  rw [kusuokaSpectralFunc_apply, hsub_eq, ofReal_integral_eq_lintegral_ofReal
    (by rwa [← hsub_eq])]
  exact ae_restrict_of_forall_mem measurableSet_Icc fun α hα ↦
    inv_nonneg.mpr (hu.1.le.trans hα.1)

private lemma intervalIntegral_kusuokaSpectralFunc_one_sub {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) volume 0 x ∧
      ∫ u in (0 : ℝ)..x, kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u) =
        (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioo 0 x) +
          x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x) := by
  have hm := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  let m := kusuokaMeasure μ ν hμν hμ_pos
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioc (0 : ℝ) x ∧ p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_Ioc.preimage measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  let φ : ℝ → ℝ → ℝ≥0∞ := fun α u ↦ S.indicator (fun p ↦ ENNReal.ofReal p.1⁻¹) (α, u)
  have hφ_meas : Measurable (Function.uncurry φ) :=
    (measurable_fst.inv.ennreal_ofReal).indicator hS_meas
  have hswap := lintegral_lintegral_swap (μ := m) (ν := volume) hφ_meas.aemeasurable
  have h_lhs : (∫⁻ α, ∫⁻ u, φ α u ∂volume ∂m) =
      ENNReal.ofReal (m.real (Set.Ioo 0 x) + x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x)) := by
    have h_out : (∫⁻ α, ∫⁻ u, φ α u ∂volume ∂m) =
        ∫⁻ α in Set.Ioc (0 : ℝ) 1, ∫⁻ u, φ α u ∂volume ∂m := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun α ↦ ?_
      by_cases hα : α ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hα]
      · rw [Set.indicator_of_notMem hα]
        have h0 : ∀ u, φ α u = 0 := fun u ↦
          Set.indicator_of_notMem (fun (h : (α, u) ∈ S) ↦ hα h.1) _
        simp [h0]
    rw [h_out]
    have h_in : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
        (∫⁻ u, φ α u ∂volume) = ENNReal.ofReal (min α x * α⁻¹) := fun α hα ↦ by
      have hset : (fun u ↦ φ α u) =
          (Set.Ioc 0 (min α x)).indicator (fun _ ↦ ENNReal.ofReal α⁻¹) := by
        ext u
        by_cases hu : u ∈ Set.Ioc (0 : ℝ) (min α x)
        · have hmem : (α, u) ∈ S := ⟨hα, ⟨hu.1, hu.2.trans (min_le_right _ _)⟩,
            hu.2.trans (min_le_left _ _)⟩
          rw [Set.indicator_of_mem hu]
          dsimp only [φ]
          rw [Set.indicator_of_mem hmem]
        · have hnot : (α, u) ∉ S := fun hmem ↦ hu ⟨hmem.2.1.1, le_min hmem.2.2 hmem.2.1.2⟩
          rw [Set.indicator_of_notMem hu]
          dsimp only [φ]
          rw [Set.indicator_of_notMem hnot]
      rw [hset, lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
        sub_zero, mul_comm, ENNReal.ofReal_mul (le_min hα.1.le hx.1.le)]
    rw [setLIntegral_congr_fun measurableSet_Ioc h_in]
    have hunion : Set.Ioo (0 : ℝ) x ∪ Set.Icc x 1 = Set.Ioc (0 : ℝ) 1 := by
      ext α; constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.le.trans hx.2⟩
        · exact ⟨hx.1.trans_le h.1, h.2⟩
      · intro h
        rcases lt_or_ge α x with hlt | hge
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hge, h.2⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) x) (Set.Icc x 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    rw [← hunion, lintegral_union measurableSet_Icc hdisj]
    have hpart1 : (∫⁻ α in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (min α x * α⁻¹) ∂m) =
        ENNReal.ofReal (m.real (Set.Ioo 0 x)) := by
      have hcongr : EqOn (fun α ↦ ENNReal.ofReal (min α x * α⁻¹)) (fun _ ↦ 1) (Set.Ioo 0 x) :=
        fun α hα ↦ by
        dsimp only
        rw [min_eq_left hα.2.le, mul_inv_cancel₀ hα.1.ne', ENNReal.ofReal_one]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, one_mul,
        ofReal_measureReal]
    have hpart2 : (∫⁻ α in Set.Icc x 1, ENNReal.ofReal (min α x * α⁻¹) ∂m) =
        ENNReal.ofReal (x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x)) := by
      have hcongr : EqOn (fun α ↦ ENNReal.ofReal (min α x * α⁻¹))
          (fun α ↦ ENNReal.ofReal x * ENNReal.ofReal α⁻¹) (Set.Icc x 1) := fun α hα ↦ by
        dsimp only
        rw [min_eq_right hα.1, ENNReal.ofReal_mul hx.1.le]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr,
        lintegral_const_mul _ measurable_inv.ennreal_ofReal,
        ← kusuokaSpectralFunc_one_sub_eq_lintegral hμν hμ_pos hx,
        ← ENNReal.ofReal_mul hx.1.le]
    have hnn_spec : 0 ≤ x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x) := by
      refine mul_nonneg hx.1.le (setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_)
      have h1x : 1 - (1 - x) = x := by ring
      rw [h1x] at hα
      exact inv_nonneg.mpr (hx.1.le.trans hα.1)
    rw [hpart1, hpart2, ← ENNReal.ofReal_add measureReal_nonneg hnn_spec]
  have h_rhs : (∫⁻ u, ∫⁻ α, φ α u ∂m ∂volume) =
      ∫⁻ u in Set.Ioc (0 : ℝ) x, ENNReal.ofReal (kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) := by
    have h_out : (∫⁻ u, ∫⁻ α, φ α u ∂m ∂volume) =
        ∫⁻ u in Set.Ioc (0 : ℝ) x, ∫⁻ α, φ α u ∂m := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) x
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        have h0 : ∀ α, φ α u = 0 := fun α ↦
          Set.indicator_of_notMem (fun (h : (α, u) ∈ S) ↦ hu h.2.1) _
        simp [h0]
    rw [h_out]
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hset : (fun α ↦ φ α u) = (Set.Icc u 1).indicator (fun α ↦ ENNReal.ofReal α⁻¹) := by
      ext α
      by_cases hα : α ∈ Set.Icc u 1
      · have hmem : (α, u) ∈ S := ⟨⟨hu.1.trans_le hα.1, hα.2⟩, hu, hα.1⟩
        rw [Set.indicator_of_mem hα]
        dsimp only [φ]
        rw [Set.indicator_of_mem hmem]
      · have hnot : (α, u) ∉ S := fun hmem ↦ hα ⟨hmem.2.2, hmem.1.2⟩
        rw [Set.indicator_of_notMem hα]
        dsimp only [φ]
        rw [Set.indicator_of_notMem hnot]
    rw [hset, lintegral_indicator measurableSet_Icc,
      kusuokaSpectralFunc_one_sub_eq_lintegral hμν hμ_pos ⟨hu.1, hu.2.trans hx.2⟩]
  have hlint_eq : (∫⁻ u in Set.Ioc (0 : ℝ) x,
      ENNReal.ofReal (kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u))) =
      ENNReal.ofReal (m.real (Set.Ioo 0 x) + x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x)) :=
    h_rhs.symm.trans (hswap.symm.trans h_lhs)
  have hmeas_g : Measurable (fun u : ℝ ↦
      (∫⁻ α, ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator
        (fun p ↦ ENNReal.ofReal p.2⁻¹) (u, α)) ∂m).toReal) := by
    have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1} :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have h_meas2 : Measurable (fun p : ℝ × ℝ ↦
        ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator (fun p ↦ ENNReal.ofReal p.2⁻¹) p)) :=
      (measurable_snd.inv.ennreal_ofReal).indicator hset_meas
    exact (Measurable.lintegral_prod_right' h_meas2).ennreal_toReal
  have hae_meas : AEStronglyMeasurable (fun u ↦ kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u))
      (volume.restrict (Set.Ioc 0 x)) := by
    refine hmeas_g.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun u hu ↦ ?_)
    have hsub : (fun α ↦ ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator
        (fun p ↦ ENNReal.ofReal p.2⁻¹) (u, α))) =
        (Set.Icc u 1).indicator (fun α ↦ ENNReal.ofReal α⁻¹) := by
      ext α
      by_cases hα : α ∈ Set.Icc u 1
      · rw [Set.indicator_of_mem hα, Set.indicator_of_mem (show (u, α) ∈ _ from hα)]
      · rw [Set.indicator_of_notMem hα, Set.indicator_of_notMem (show (u, α) ∉ _ from hα)]
    dsimp only
    rw [hsub, lintegral_indicator measurableSet_Icc,
      ← kusuokaSpectralFunc_one_sub_eq_lintegral hμν hμ_pos ⟨hu.1, hu.2.trans hx.2⟩,
      ENNReal.toReal_ofReal]
    refine setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_
    have h1u : 1 - (1 - u) = u := by ring
    rw [h1u] at hα
    exact inv_nonneg.mpr (hu.1.le.trans hα.1)
  have hfin : HasFiniteIntegral (fun u ↦ kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u))
      (volume.restrict (Set.Ioc 0 x)) := by
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_,
      hlint_eq]
    · exact ENNReal.ofReal_lt_top
    · refine Real.eNorm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_)
      have h1u : 1 - (1 - u) = u := by ring
      rw [h1u] at hα
      exact inv_nonneg.mpr (hu.1.le.trans hα.1)
  have hint_on : IntegrableOn (fun u ↦ kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u))
      (Set.Ioc 0 x) volume := ⟨hae_meas, hfin⟩
  have hint_iv : IntervalIntegrable (fun u ↦ kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u))
      volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr hint_on
  refine ⟨hint_iv, ?_⟩
  rw [intervalIntegral.integral_of_le hx.1.le]
  have h_boch : ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) x,
      kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) =
      ENNReal.ofReal (m.real (Set.Ioo 0 x) + x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_on]
    · exact hlint_eq
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
      refine setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_
      have h1u : 1 - (1 - u) = u := by ring
      rw [h1u] at hα
      exact inv_nonneg.mpr (hu.1.le.trans hα.1)
  have hnn_lhs : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) x, kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u) := by
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    refine setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_
    have h1u : 1 - (1 - u) = u := by ring
    rw [h1u] at hα
    exact inv_nonneg.mpr (hu.1.le.trans hα.1)
  have hnn_rhs : 0 ≤ m.real (Set.Ioo 0 x) + x * kusuokaSpectralFunc μ ν hμν hμ_pos (1 - x) := by
    refine add_nonneg measureReal_nonneg (mul_nonneg hx.1.le ?_)
    refine setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_
    have h1x : 1 - (1 - x) = x := by ring
    rw [h1x] at hα
    exact inv_nonneg.mpr (hx.1.le.trans hα.1)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp h_boch

private lemma intervalIntegral_rightContInv_one_sub {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ (ν.real Set.univ / μ.real Set.univ) *
        rightContInv (rnDistFunc μ ν) ((1 - u) * ν.real Set.univ)) volume 0 x ∧
      ∫ u in (0 : ℝ)..x, (ν.real Set.univ / μ.real Set.univ) *
          rightContInv (rnDistFunc μ ν) ((1 - u) * ν.real Set.univ) =
        (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioo 0 x) +
          x * ((ν.real Set.univ / μ.real Set.univ) *
            rightContInv (rnDistFunc μ ν) ((1 - x) * ν.real Set.univ)) := by
  have hν_pos := measureReal_univ_pos_of_ac hμν hμ_pos
  let F := rnDistFunc μ ν
  let U := ν.real Set.univ
  let M := μ.real Set.univ
  have hne0 : {z : ℝ | 0 ≤ z ∧ 0 < F z}.Nonempty := by
    obtain ⟨z, hz1, hz2⟩ :=
      (((tendsto_order.mp (tendsto_rnDistFunc_atTop μ ν)).1 _ hν_pos).and
        (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨z, hz2, hz1⟩
  have hint_F_Ioo : IntegrableOn (rightContInv F) (Set.Ioo 0 U) volume :=
    integrableOn_rightContInv_Ioo ((monotone_rnDistFunc μ ν).monotoneOn (Set.Ici 0))
      (tendsto_rnDistFunc_atTop μ ν) (integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl)
      (rightContInv_nonneg F 0) (Or.inr ⟨hne0, rfl⟩)
  have hint_F_Ioc : IntegrableOn (rightContInv F) (Set.Ioc 0 U) volume :=
    hint_F_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h_iv0 : IntervalIntegrable (rightContInv F) volume ((1 - x) * U) (1 * U) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hν_pos.le).mpr hint_F_Ioc).mono_set ?_
    rw [Set.uIcc_of_le hν_pos.le, Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by linarith [hx.1])
      hν_pos.le)]
    exact Set.Icc_subset_Icc (mul_nonneg (by linarith [hx.2]) hν_pos.le) (by simp)
  have h_iv1 : IntervalIntegrable (fun β' ↦ rightContInv F (β' * U)) volume (1 - x) 1 := by
    have hcomp : IntervalIntegrable (fun β' ↦ rightContInv F (β' * U)) volume
        (((1 - x) * U) / U) ((1 * U) / U) := h_iv0.comp_mul_right
    rwa [mul_div_cancel_right₀ _ hν_pos.ne', mul_div_cancel_right₀ _ hν_pos.ne'] at hcomp
  have h_iv2 : IntervalIntegrable (fun u ↦ rightContInv F ((1 - u) * U)) volume 0 x := by
    have hcomp := h_iv1.comp_sub_left 1
    simpa only [sub_sub_cancel, sub_self] using hcomp.symm
  refine ⟨h_iv2.const_mul (U / M), ?_⟩
  have h_sub_var : ∫ u in (0 : ℝ)..x, rightContInv F ((1 - u) * U) =
      U⁻¹ * ∫ β in ((1 - x) * U)..(1 * U), rightContInv F β := by
    rw [intervalIntegral.integral_comp_sub_left (fun β' ↦ rightContInv F (β' * U)) 1,
      sub_zero, intervalIntegral.integral_comp_mul_right (rightContInv F) hν_pos.ne',
      smul_eq_mul]
  have h_rect : ∫ β in ((1 - x) * U)..(1 * U), rightContInv F β =
      x * U * rightContInv F ((1 - x) * U) +
        ∫ z in Set.Ioi (rightContInv F ((1 - x) * U)), (U - F z) := by
    have hle : (1 - x) * U ≤ 1 * U := mul_le_mul_of_nonneg_right (by linarith [hx.1]) hν_pos.le
    rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc, one_mul]
    have hlt_α : (1 - x) * U < U := mul_lt_of_lt_one_left hν_pos (by linarith [hx.1])
    obtain ⟨z, hz1, hz2⟩ :=
      (((tendsto_order.mp (tendsto_rnDistFunc_atTop μ ν)).1 _ hlt_α).and
        (eventually_ge_atTop (0 : ℝ))).exists
    have h_sub := rightContInv_integral_sub_eq
      ((monotone_rnDistFunc μ ν).monotoneOn (Set.Ici 0)) (tendsto_rnDistFunc_atTop μ ν)
      (integrableOn_Ioi_univ_sub_rnDistFunc μ ν le_rfl)
      (rightContInv_nonneg F ((1 - x) * U)) (Or.inr ⟨⟨z, hz2, hz1⟩, rfl⟩)
    have hlin : U - (1 - x) * U = x * U := by ring
    rw [hlin] at h_sub
    linarith
  have h_tail := kusuokaMeasure_real_Ioo hμν hμ_pos hx
  have h_tail2 : ∫ z in Set.Ioi (rightContInv F ((1 - x) * U)), (U - F z) =
      M * (kusuokaMeasure μ ν hμν hμ_pos).real (Set.Ioo 0 x) := by
    dsimp only [F, U, M]
    rw [h_tail, ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
  rw [intervalIntegral.integral_const_mul, h_sub_var, h_rect, h_tail2]
  dsimp only [F, U, M]
  field_simp [hμ_pos.ne', hν_pos.ne']
  ring

/-- **Lemma 4.7** (`\lema{abscontigeneratedmeassprealsprf}`, Eq. `(rskmSKzeta)`):
for all `γ ∈ Set.Ico (0 : ℝ) 1`,
`kusuokaSpectralFunc μ ν hμν hμ_pos γ = (ν.real Set.univ / μ.real Set.univ) *
rightContInv (rnDistFunc μ ν) (ν.real Set.univ * γ)`. -/
theorem kusuoka_inv_integral_eq {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    kusuokaSpectralFunc μ ν hμν hμ_pos γ =
      (ν.real Set.univ / μ.real Set.univ) *
        rightContInv (rnDistFunc μ ν) (ν.real Set.univ * γ) := by
  let U := ν.real Set.univ
  let M := μ.real Set.univ
  let m := kusuokaMeasure μ ν hμν hμ_pos
  have hm := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  let h : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator fun u ↦
    (U / M) * rightContInv (rnDistFunc μ ν) ((1 - u) * U) -
      kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)
  have h1_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hiv_right := (intervalIntegral_rightContInv_one_sub hμν hμ_pos h1_mem).1
  have hiv_spec := (intervalIntegral_kusuokaSpectralFunc_one_sub hμν hμ_pos h1_mem).1
  have hiv_diff : IntervalIntegrable (fun u ↦
      (U / M) * rightContInv (rnDistFunc μ ν) ((1 - u) * U) -
        kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) volume 0 1 :=
    hiv_right.sub hiv_spec
  have hiv_h : IntervalIntegrable h volume 0 1 := by
    refine hiv_diff.congr (fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    dsimp only [h]
    rw [Set.indicator_of_mem hu]
  have h_prim_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (∫ u in (0 : ℝ)..x, h u) = x * h x := by
    intro x hx
    have hcongr : ∫ u in (0 : ℝ)..x, h u =
        ∫ u in (0 : ℝ)..x, ((U / M) * rightContInv (rnDistFunc μ ν) ((1 - u) * U) -
          kusuokaSpectralFunc μ ν hμν hμ_pos (1 - u)) := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      dsimp only [h]
      rw [Set.indicator_of_mem (⟨hu.1, hu.2.trans hx.2⟩ : u ∈ Set.Ioc 0 1)]
    have hr := intervalIntegral_rightContInv_one_sub hμν hμ_pos hx
    have hs := intervalIntegral_kusuokaSpectralFunc_one_sub hμν hμ_pos hx
    rw [hcongr, intervalIntegral.integral_sub hr.1 hs.1, hr.2, hs.2]
    dsimp only [h]
    rw [Set.indicator_of_mem hx]
    ring
  let H : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, h u
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hiv_h (Set.left_mem_uIcc)
  let g : ℝ → ℝ := fun x ↦ H x / x
  have hg_eq : EqOn h g (Set.Ioc 0 1) := fun x hx ↦ by
    dsimp only [g, H]
    rw [h_prim_eq x hx, mul_div_cancel_left₀ _ hx.1.ne']
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
    (hH_cont.mono Set.Ioc_subset_Icc_self).div continuousOn_id fun x hx ↦ hx.1.ne'
  have hh_cont : ContinuousOn h (Set.Ioc 0 1) := hg_cont.congr hg_eq
  have h_meas : Measurable h := by
    have hmeas_spec : Measurable (fun u : ℝ ↦
        (∫⁻ α, ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator
          (fun p ↦ ENNReal.ofReal p.2⁻¹) (u, α)) ∂m).toReal) := by
      have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1} :=
        (measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have h_ind_meas : Measurable (fun p : ℝ × ℝ ↦
          {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator (fun p ↦ ENNReal.ofReal p.2⁻¹) p) :=
        (measurable_snd.inv.ennreal_ofReal).indicator hset_meas
      exact h_ind_meas.lintegral_prod_right'.ennreal_toReal
    have heq_all : h = (Set.Ioc (0 : ℝ) 1).indicator fun u ↦
        (U / M) * rightContInv (rnDistFunc μ ν) ((1 - u) * U) -
          (∫⁻ α, ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator
            (fun p ↦ ENNReal.ofReal p.2⁻¹) (u, α)) ∂m).toReal := by
      ext u
      dsimp only [h]
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
        congr 1
        have hsub : (fun α ↦ ({p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 1}.indicator
            (fun p ↦ ENNReal.ofReal p.2⁻¹) (u, α))) =
            (Set.Icc u 1).indicator (fun α ↦ ENNReal.ofReal α⁻¹) := by
          ext α
          by_cases hα : α ∈ Set.Icc u 1
          · rw [Set.indicator_of_mem hα, Set.indicator_of_mem (show (u, α) ∈ _ from hα)]
          · rw [Set.indicator_of_notMem hα, Set.indicator_of_notMem (show (u, α) ∉ _ from hα)]
        rw [hsub, lintegral_indicator measurableSet_Icc,
          ← kusuokaSpectralFunc_one_sub_eq_lintegral hμν hμ_pos hu, ENNReal.toReal_ofReal]
        refine setIntegral_nonneg measurableSet_Icc fun α hα ↦ ?_
        have h1u : 1 - (1 - u) = u := by ring
        rw [h1u] at hα
        exact inv_nonneg.mpr (hu.1.le.trans hα.1)
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    rw [heq_all]
    refine Measurable.indicator (Measurable.sub ?_ hmeas_spec) measurableSet_Ioc
    exact measurable_const.mul ((measurable_rightContInv _).comp
      ((measurable_const.sub measurable_id).mul measurable_const))
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 x := fun x hx ↦ by
    have hx_cont : ContinuousAt h x :=
      hh_cont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Ioc_self)
    have hiv_hx : IntervalIntegrable h volume 0 x := hiv_h.mono_set (by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc_right hx.2.le)
    have hH_deriv : HasDerivAt H (h x) x :=
      (intervalIntegral.integral_hasStrictDerivAt_right hiv_hx
        h_meas.stronglyMeasurable.stronglyMeasurableAtFilter hx_cont).hasDerivAt
    have hdiv := hH_deriv.div (hasDerivAt_id' x) hx.1.ne'
    have hnum : (h x * x - H x * 1) / x ^ 2 = 0 := by
      dsimp only [H]
      rw [h_prim_eq x (Set.Ioo_subset_Ioc_self hx)]
      ring
    rwa [hnum] at hdiv
  have hg_const : ∀ x ∈ Set.Ioc (0 : ℝ) 1, g x = g 1 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · rfl
    · have hcont_seg : ContinuousOn g (Set.Icc x 1) :=
        hg_cont.mono ((Set.Icc_subset_Ioc_iff hx_lt.le).mpr ⟨hx.1, le_rfl⟩)
      have hderiv_seg : ∀ y ∈ Set.Ioo x 1, HasDerivAt g 0 y := fun y hy ↦
        hg_deriv y ⟨hx.1.trans hy.1, hy.2⟩
      obtain ⟨_, _, hc⟩ :=
        exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hx_lt hcont_seg hderiv_seg
      have hne : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
      rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at hc
      exact (hc.resolve_right hne).symm
  have hh_one : h 1 = 0 := by
    dsimp only [h]
    rw [Set.indicator_of_mem h1_mem, sub_self, zero_mul, kusuokaSpectralFunc_zero hμν hμ_pos,
      kusuokaMeasure_real_singleton_one hμν hμ_pos, sub_self]
  have hx_mem : 1 - γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have hh_x : h (1 - γ) = 0 := by
    rw [hg_eq hx_mem, hg_const (1 - γ) hx_mem, ← hg_eq h1_mem, hh_one]
  dsimp only [h] at hh_x
  rw [Set.indicator_of_mem hx_mem] at hh_x
  have hsub1 : 1 - (1 - γ) = γ := by ring
  rw [hsub1, mul_comm γ U] at hh_x
  dsimp only [U, M] at hh_x
  linarith

end KusuokaSpectral

/-! ### Proposition 4.8 (Eq. `(rskmSKm2vf)`) -/

section KusuokaRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Tail risk functional `v_α(f) = (μ(Ω) / (α ν(Ω))) ∫_0^∞ min (ν(f > z)) (α ν(Ω)) dz`
(Eq. `(rskmSKm2vf)`). -/
noncomputable def kusuokaTailRisk (μ ν : Measure Ω) (α : ℝ) (f : Ω → ℝ) : ℝ :=
  (μ.real Set.univ / (α * ν.real Set.univ)) *
    ∫ z in Set.Ioi (0 : ℝ), min (ν.real {ω | z < f ω}) (α * ν.real Set.univ)

/-- Pointwise evaluation of `kusuokaTailRisk`. -/
@[simp]
theorem kusuokaTailRisk_apply (μ ν : Measure Ω) (α : ℝ) (f : Ω → ℝ) :
    kusuokaTailRisk μ ν α f = (μ.real Set.univ / (α * ν.real Set.univ)) *
      ∫ z in Set.Ioi (0 : ℝ), min (ν.real {ω | z < f ω}) (α * ν.real Set.univ) := by
  rfl

/-- Set-level Kusuoka integral identity: for every measurable `A : Set Ω`,
`uniformCapacity μ ν A = ∫ α in Set.Ioc 0 1, (μ(Ω) / (α ν(Ω))) * min (ν(A)) (α ν(Ω)) ∂m`. -/
theorem uniformCapacity_eq_kusuoka_integral {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {A : Set Ω} (hA : MeasurableSet A) :
    uniformCapacity μ ν A =
      ∫ α in Set.Ioc (0 : ℝ) 1,
        (μ.real Set.univ / (α * ν.real Set.univ)) * min (ν.real A) (α * ν.real Set.univ)
        ∂(kusuokaMeasure μ ν hμν hμ_pos) := by
  have hν_pos := measureReal_univ_pos_of_ac hμν hμ_pos
  let U := ν.real Set.univ
  let M := μ.real Set.univ
  let m := kusuokaMeasure μ ν hμν hμ_pos
  have hm := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  let c := ν.real A
  by_cases hc : c = 0
  · have hcap0 : uniformCapacity μ ν A = 0 := by
      rw [uniformCapacity_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
      have h0 : 0 ≤ U - rnDistFunc μ ν y := sub_nonneg.mpr (rnDistFunc_le_univ μ ν y)
      rw [show ν.real A = 0 from hc, min_eq_right h0]
    have hint0 : ∫ α in Set.Ioc (0 : ℝ) 1, (M / (α * U)) * min c (α * U) ∂m = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
      rw [hc, min_eq_left (mul_pos hα.1 hν_pos).le, mul_zero]
    rw [hcap0, hint0]
  · have hc_pos : 0 < c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hc)
    have hcomp : ν.real Aᶜ = U - c := measureReal_compl hA
    have h_compl_lt : ν.real Aᶜ < U := by rw [hcomp]; linarith
    let γ := ν.real Aᶜ / U
    have hγ : γ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg measureReal_nonneg hν_pos.le, (div_lt_one hν_pos).mpr h_compl_lt⟩
    have h1_sub_γ : 1 - γ = c / U := by
      dsimp only [γ, U]; rw [hcomp, sub_div, div_self hν_pos.ne']; ring
    have h1_sub_mem : 1 - γ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    have h_split : Set.Ioo (0 : ℝ) (1 - γ) ∪ Set.Icc (1 - γ) 1 = Set.Ioc (0 : ℝ) 1 := by
      ext α; constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.le.trans h1_sub_mem.2⟩
        · exact ⟨h1_sub_mem.1.trans_le h.1, h.2⟩
      · intro h
        rcases lt_or_ge α (1 - γ) with hlt | hge
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨hge, h.2⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - γ)) (Set.Icc (1 - γ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    let f_α : ℝ → ℝ := fun α ↦ (M / (α * U)) * min c (α * U)
    have hf_Ioo : IntegrableOn f_α (Set.Ioo 0 (1 - γ)) m := by
      have heq : EqOn f_α (fun _ ↦ M) (Set.Ioo 0 (1 - γ)) := fun α hα ↦ by
        have hlt : α * U < c := by
          have h1 : α * U < (1 - γ) * U := mul_lt_mul_of_pos_right hα.2 hν_pos
          rwa [h1_sub_γ, div_mul_cancel₀ _ hν_pos.ne'] at h1
        dsimp only [f_α]
        rw [min_eq_right hlt.le, div_mul_cancel₀ _ (mul_pos hα.1 hν_pos).ne']
      exact (integrableOn_const (measure_ne_top m _)).congr_fun heq.symm measurableSet_Ioo
    have hf_Icc : IntegrableOn f_α (Set.Icc (1 - γ) 1) m := by
      have heq : EqOn f_α (fun α ↦ (M * c / U) * α⁻¹) (Set.Icc (1 - γ) 1) := fun α hα ↦ by
        have hle : c ≤ α * U := by
          have h1 : (1 - γ) * U ≤ α * U := mul_le_mul_of_nonneg_right hα.1 hν_pos.le
          rwa [h1_sub_γ, div_mul_cancel₀ _ hν_pos.ne'] at h1
        dsimp only [f_α]
        rw [min_eq_left hle]
        ring
      have h_mul : IntegrableOn (fun α ↦ (M * c / U) * α⁻¹) (Set.Icc (1 - γ) 1) m :=
        (integrableOn_inv_Icc_kusuokaMeasure hμν hμ_pos hγ).const_mul (M * c / U)
      exact h_mul.congr_fun heq.symm measurableSet_Icc
    have hint1 : ∫ α in Set.Ioo (0 : ℝ) (1 - γ), f_α α ∂m =
        ∫ y in Set.Ioi (rightContInv (rnDistFunc μ ν) (ν.real Aᶜ)),
          (U - rnDistFunc μ ν y) := by
      have heq : EqOn f_α (fun _ ↦ M) (Set.Ioo 0 (1 - γ)) := fun α hα ↦ by
        have hlt : α * U < c := by
          have h1 : α * U < (1 - γ) * U := mul_lt_mul_of_pos_right hα.2 hν_pos
          rwa [h1_sub_γ, div_mul_cancel₀ _ hν_pos.ne'] at h1
        dsimp only [f_α]
        rw [min_eq_right hlt.le, div_mul_cancel₀ _ (mul_pos hα.1 hν_pos).ne']
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        mul_comm _ M, kusuokaMeasure_real_Ioo hμν hμ_pos h1_sub_mem]
      have harg : (1 - (1 - γ)) * U = ν.real Aᶜ := by
        dsimp only [γ]; rw [sub_sub_cancel, div_mul_cancel₀ _ hν_pos.ne']
      rw [harg, ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
    have hint2 : ∫ α in Set.Icc (1 - γ) 1, f_α α ∂m =
        c * rightContInv (rnDistFunc μ ν) (ν.real Aᶜ) := by
      have heq : EqOn f_α (fun α ↦ (M * c / U) * α⁻¹) (Set.Icc (1 - γ) 1) := fun α hα ↦ by
        have hle : c ≤ α * U := by
          have h1 : (1 - γ) * U ≤ α * U := mul_le_mul_of_nonneg_right hα.1 hν_pos.le
          rwa [h1_sub_γ, div_mul_cancel₀ _ hν_pos.ne'] at h1
        dsimp only [f_α]
        rw [min_eq_left hle]
        ring
      rw [setIntegral_congr_fun measurableSet_Icc heq, integral_const_mul,
        ← kusuokaSpectralFunc_apply μ ν hμν hμ_pos γ, kusuoka_inv_integral_eq hμν hμ_pos hγ]
      have harg : U * γ = ν.real Aᶜ := by
        dsimp only [γ]; exact mul_div_cancel₀ _ hν_pos.ne'
      rw [harg]
      dsimp only [U, M]
      field_simp [hμ_pos.ne', hν_pos.ne']
    have h_m_int : ∫ α in Set.Ioc (0 : ℝ) 1, f_α α ∂m =
        c * rightContInv (rnDistFunc μ ν) (ν.real Aᶜ) +
          ∫ y in Set.Ioi (rightContInv (rnDistFunc μ ν) (ν.real Aᶜ)),
            (U - rnDistFunc μ ν y) := by
      rw [← h_split, setIntegral_union hdisj measurableSet_Icc hf_Ioo hf_Icc, hint1, hint2,
        add_comm]
    let a := rightContInv (rnDistFunc μ ν) (ν.real Aᶜ)
    have ha : 0 ≤ a := rightContInv_nonneg _ _
    have hne : {z : ℝ | 0 ≤ z ∧ ν.real Aᶜ < rnDistFunc μ ν z}.Nonempty := by
      obtain ⟨z, hz1, hz2⟩ :=
        (((tendsto_order.mp (tendsto_rnDistFunc_atTop μ ν)).1 _ h_compl_lt).and
          (eventually_ge_atTop (0 : ℝ))).exists
      exact ⟨z, hz2, hz1⟩
    have hint_cap := integrableOn_uniformCapacity_integrand μ ν A
    have hcap_split : uniformCapacity μ ν A =
        (∫ y in Set.Ioc (0 : ℝ) a, min (U - rnDistFunc μ ν y) c) +
          ∫ y in Set.Ioi a, min (U - rnDistFunc μ ν y) c := by
      rw [uniformCapacity_apply, ← Set.Ioc_union_Ioi_eq_Ioi ha,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hint_cap.mono_set Set.Ioc_subset_Ioi_self) (hint_cap.mono_set (Set.Ioi_subset_Ioi ha))]
    have hcap1 : ∫ y in Set.Ioc (0 : ℝ) a, min (U - rnDistFunc μ ν y) c = c * a := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have heq : EqOn (fun y ↦ min (U - rnDistFunc μ ν y) c) (fun _ ↦ c) (Set.Ioo 0 a) :=
        fun y hy ↦ by
        have hle1 : rnDistFunc μ ν y ≤ ν.real Aᶜ := apply_le_of_lt_rightContInv _ hy.1.le hy.2
        have hle2 : c ≤ U - rnDistFunc μ ν y := by rw [hcomp] at hle1; linarith
        exact min_eq_right hle2
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le ha, sub_zero, mul_comm]
    have hcap2 : ∫ y in Set.Ioi a, min (U - rnDistFunc μ ν y) c =
        ∫ y in Set.Ioi a, (U - rnDistFunc μ ν y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hlt : ν.real Aᶜ < rnDistFunc μ ν y :=
        lt_apply_of_rightContInv_lt ((monotone_rnDistFunc μ ν).monotoneOn (Set.Ici 0))
          (ha.trans (Set.mem_Ioi.mp hy).le) (Set.mem_Ioi.mp hy) hne
      have hlt2 : U - rnDistFunc μ ν y < c := by rw [hcomp] at hlt; linarith
      exact min_eq_left hlt2.le
    rw [hcap_split, hcap1, hcap2, h_m_int]

/-- For every `α > 0`, `z ↦ min (ν.real {ω | z < f ω}) (α * ν.real Set.univ)` is integrable on
`Set.Ioi 0` when `f` is Choquet integrable with respect to `uniformCapacity μ ν`. -/
theorem integrableOn_kusuokaTailRisk_integrand {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {f : Ω → ℝ} (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun z : ℝ ↦ min (ν.real {ω | z < f ω}) (α * ν.real Set.univ))
      (Set.Ioi (0 : ℝ)) volume := by
  have hν_pos := measureReal_univ_pos_of_ac hμν hμ_pos
  have hy0_ex : ∃ y₀ > (0 : ℝ), rnDistFunc μ ν y₀ < ν.real Set.univ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∫ y in Set.Ioi (0 : ℝ), (ν.real Set.univ - rnDistFunc μ ν y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        have h1 := hnot y hy
        have h2 := rnDistFunc_le_univ μ ν y
        linarith
    have h_univ :
        ∫ y in Set.Ioi (0 : ℝ), (ν.real Set.univ - rnDistFunc μ ν y) = μ.real Set.univ := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_Ici_univ_sub_rnDistFunc hμν]
    linarith
  obtain ⟨y₀, hy₀_pos, hy₀_lt⟩ := hy0_ex
  let c₀ := ν.real Set.univ - rnDistFunc μ ν y₀
  have hc₀_pos : 0 < c₀ := sub_pos.mpr hy₀_lt
  let K := max 1 ((α * ν.real Set.univ) / c₀) / y₀
  have hK_pos : 0 < K := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hy₀_pos
  have hbound : ∀ z : ℝ, min (ν.real {ω | z < f ω}) (α * ν.real Set.univ) ≤
      K * uniformCapacity μ ν {ω | z < f ω} := fun z ↦ by
    let s := {ω | z < f ω}
    have hmin_le : min (ν.real s) (α * ν.real Set.univ) ≤
        max 1 ((α * ν.real Set.univ) / c₀) * min c₀ (ν.real s) := by
      rcases le_total (ν.real s) c₀ with hle | hge
      · rw [min_eq_right hle]
        exact (min_le_left _ _).trans (le_mul_of_one_le_left measureReal_nonneg (le_max_left _ _))
      · rw [min_eq_left hge]
        calc min (ν.real s) (α * ν.real Set.univ) ≤ α * ν.real Set.univ := min_le_right _ _
          _ = ((α * ν.real Set.univ) / c₀) * c₀ := by rw [div_mul_cancel₀ _ hc₀_pos.ne']
          _ ≤ max 1 ((α * ν.real Set.univ) / c₀) * c₀ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀_pos.le
    have hcap_ge : y₀ * min c₀ (ν.real s) ≤ uniformCapacity μ ν s := by
      have hint := integrableOn_uniformCapacity_integrand μ ν s
      have h1 : y₀ * min c₀ (ν.real s) = ∫ _ in Set.Ioc (0 : ℝ) y₀, min c₀ (ν.real s) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy₀_pos.le, sub_zero]
      rw [h1, uniformCapacity_apply]
      have h2 : ∫ _ in Set.Ioc (0 : ℝ) y₀, min c₀ (ν.real s) ≤
          ∫ y in Set.Ioc (0 : ℝ) y₀, min (ν.real Set.univ - rnDistFunc μ ν y) (ν.real s) := by
        refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
          (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun y hy ↦ ?_
        exact min_le_min_right _ (sub_le_sub_left (monotone_rnDistFunc μ ν hy.2) _)
      have h3 : ∫ y in Set.Ioc (0 : ℝ) y₀, min (ν.real Set.univ - rnDistFunc μ ν y) (ν.real s) ≤
          ∫ y in Set.Ioi (0 : ℝ), min (ν.real Set.univ - rnDistFunc μ ν y) (ν.real s) := by
        refine setIntegral_mono_set hint ?_
          (MeasureTheory.ae_subset.mpr
            (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self, measure_empty]))
        exact ae_of_all _ fun y ↦
          le_min (sub_nonneg.mpr (rnDistFunc_le_univ μ ν y)) measureReal_nonneg
      exact h2.trans h3
    calc min (ν.real s) (α * ν.real Set.univ)
        ≤ max 1 ((α * ν.real Set.univ) / c₀) * min c₀ (ν.real s) := hmin_le
      _ = K * (y₀ * min c₀ (ν.real s)) := by dsimp only [K]; field_simp [hy₀_pos.ne']
      _ ≤ K * uniformCapacity μ ν s :=
        mul_le_mul_of_nonneg_left hcap_ge hK_pos.le
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ min (ν.real {ω | z < f ω}) (α * ν.real Set.univ))
      (volume.restrict (Set.Ioi 0)) := by
    have hanti : Antitone (fun z : ℝ ↦ min (ν.real {ω | z < f ω}) (α * ν.real Set.univ)) :=
      fun _ _ hle ↦ min_le_min_right _ (measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω)
    exact hanti.measurable.aestronglyMeasurable
  refine ((isChoquetIntegrable_iff.mp hf_int).1.const_mul K).mono' hmeas ?_
  filter_upwards with z
  have hnn : 0 ≤ min (ν.real {ω | z < f ω}) (α * ν.real Set.univ) :=
    le_min measureReal_nonneg (mul_pos hα hν_pos).le
  rw [Real.norm_of_nonneg hnn]
  exact hbound z

/-- **Proposition 4.8** (Eq. `(rskmSKm2vf)`):
for every nonnegative measurable Choquet-integrable `f`,
`choquetIntegral (uniformCapacity μ ν) f = ∫ α in Set.Ioc 0 1, kusuokaTailRisk μ ν α f ∂m`.
(Holds for any finite measures `μ ≪ ν` with `0 < μ.real Set.univ`, without needing
`generatingChains.Nonempty`.) -/
theorem uniformCapacity_choquetIntegral_eq_kusuoka_integral {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hμ_pos : 0 < μ.real Set.univ)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf_int : IsChoquetIntegrable (uniformCapacity μ ν) f) :
    choquetIntegral (uniformCapacity μ ν) f =
      ∫ α in Set.Ioc (0 : ℝ) 1, kusuokaTailRisk μ ν α f ∂(kusuokaMeasure μ ν hμν hμ_pos) := by
  have hν_pos := measureReal_univ_pos_of_ac hμν hμ_pos
  let U := ν.real Set.univ
  let M := μ.real Set.univ
  let m := kusuokaMeasure μ ν hμν hμ_pos
  have hm := isProbabilityMeasure_kusuokaMeasure hμν hμ_pos
  have hcap_mono := (isSubmodularCapacity_uniformCapacity μ ν).isMonotoneCapacity
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioi
  let ψ : ℝ → ℝ → ℝ≥0∞ := fun α z ↦
    S.indicator (fun p ↦ ENNReal.ofReal ((M / (p.1 * U)) * min (ν.real {ω | p.2 < f ω}) (p.1 * U)))
      (α, z)
  have hψ_meas : Measurable (Function.uncurry ψ) := by
    have h_meas_z : Measurable (fun z : ℝ ↦ ν.real {ω | z < f ω}) :=
      Antitone.measurable fun _ _ hle ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
    have h_base : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((M / (p.1 * U)) * min (ν.real {ω | p.2 < f ω}) (p.1 * U))) :=
      ((measurable_const.div (measurable_fst.mul measurable_const)).mul
        ((h_meas_z.comp measurable_snd).min
          (measurable_fst.mul measurable_const))).ennreal_ofReal
    exact h_base.indicator hS_meas
  have hswap := lintegral_lintegral_swap (μ := m) (ν := volume) hψ_meas.aemeasurable
  have h_rhs : (∫⁻ z, ∫⁻ α, ψ α z ∂m ∂volume) =
      ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) := by
    have h_out : (∫⁻ z, ∫⁻ α, ψ α z ∂m ∂volume) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ α, ψ α z ∂m := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have h0 : ∀ α, ψ α z = 0 := fun α ↦
          Set.indicator_of_notMem (fun (h : (α, z) ∈ S) ↦ hz h.2) _
        simp [h0]
    rw [h_out]
    have h_in : ∀ z ∈ Set.Ioi (0 : ℝ),
        (∫⁻ α, ψ α z ∂m) = ENNReal.ofReal (uniformCapacity μ ν {ω | z < f ω}) := fun z hz ↦ by
      have hset : (fun α ↦ ψ α z) = (Set.Ioc (0 : ℝ) 1).indicator
          (fun α ↦ ENNReal.ofReal ((M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U))) := by
        ext α
        by_cases hα : α ∈ Set.Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hα]
          dsimp only [ψ]
          rw [Set.indicator_of_mem (⟨hα, hz⟩ : (α, z) ∈ S)]
        · rw [Set.indicator_of_notMem hα]
          dsimp only [ψ]
          rw [Set.indicator_of_notMem (fun (h : (α, z) ∈ S) ↦ hα h.1)]
      rw [hset, lintegral_indicator measurableSet_Ioc]
      have h_eq_cap := uniformCapacity_eq_kusuoka_integral hμν hμ_pos
        (measurableSet_lt measurable_const hf) (A := {ω | z < f ω})
      have hint_α : IntegrableOn
          (fun α ↦ (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U))
          (Set.Ioc (0 : ℝ) 1) m := by
        have h_anti : Measurable (fun α : ℝ ↦
            (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U)) :=
          (measurable_const.div (measurable_id.mul measurable_const)).mul
            (measurable_const.min (measurable_id.mul measurable_const))
        refine IntegrableOn.of_bound (measure_lt_top m _) h_anti.aestronglyMeasurable M ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ ?_
        have hαU : 0 < α * U := mul_pos hα.1 hν_pos
        have hnn : 0 ≤ (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U) :=
          mul_nonneg (div_pos hμ_pos hαU).le (le_min measureReal_nonneg hαU.le)
        rw [Real.norm_of_nonneg hnn]
        calc (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U)
            ≤ (M / (α * U)) * (α * U) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (div_pos hμ_pos hαU).le
          _ = M := div_mul_cancel₀ _ hαU.ne'
      rw [← ofReal_integral_eq_lintegral_ofReal hint_α
        (ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ mul_nonneg
          (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le
          (le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le))]
      dsimp only [M, U, m]
      rw [← h_eq_cap]
    rw [setLIntegral_congr_fun measurableSet_Ioi h_in,
      choquetIntegral_eq_setIntegral_Ioi_of_nonneg hcap_mono hf hf0,
      ofReal_integral_eq_lintegral_ofReal (isChoquetIntegrable_iff.mp hf_int).1]
    exact Eventually.of_forall fun z ↦ hcap_mono.nonneg (measurableSet_lt measurable_const hf)
  have h_lhs : (∫⁻ α, ∫⁻ z, ψ α z ∂volume ∂m) =
      ∫⁻ α in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (kusuokaTailRisk μ ν α f) ∂m := by
    have h_out : (∫⁻ α, ∫⁻ z, ψ α z ∂volume ∂m) =
        ∫⁻ α in Set.Ioc (0 : ℝ) 1, ∫⁻ z, ψ α z ∂volume ∂m := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun α ↦ ?_
      by_cases hα : α ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hα]
      · rw [Set.indicator_of_notMem hα]
        have h0 : ∀ z, ψ α z = 0 := fun z ↦
          Set.indicator_of_notMem (fun (h : (α, z) ∈ S) ↦ hα h.1) _
        simp [h0]
    rw [h_out]
    refine setLIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
    have hset : (fun z ↦ ψ α z) = (Set.Ioi (0 : ℝ)).indicator
        (fun z ↦ ENNReal.ofReal ((M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U))) := by
      ext z
      by_cases hz : z ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hz]
        dsimp only [ψ]
        rw [Set.indicator_of_mem (⟨hα, hz⟩ : (α, z) ∈ S)]
      · rw [Set.indicator_of_notMem hz]
        dsimp only [ψ]
        rw [Set.indicator_of_notMem (fun (h : (α, z) ∈ S) ↦ hz h.2)]
    have hint_z := integrableOn_kusuokaTailRisk_integrand hμν hμ_pos hf_int hα.1
    rw [hset, lintegral_indicator measurableSet_Ioi]
    have hint_z_mul : IntegrableOn
        (fun z ↦ (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U)) (Set.Ioi 0) volume :=
      hint_z.const_mul (M / (α * U))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z_mul
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ mul_nonneg
        (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le
        (le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le)),
      integral_const_mul]
    dsimp only [M, U]
    rw [← kusuokaTailRisk_apply]
  have h_lint_eq : (∫⁻ α in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (kusuokaTailRisk μ ν α f) ∂m) =
      ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) :=
    h_lhs.symm.trans (hswap.trans h_rhs)
  have hmeas_tr : Measurable (fun α : ℝ ↦
      (∫⁻ z, (Set.Ioi (0 : ℝ)).indicator
        (fun z ↦ ENNReal.ofReal ((M / (α * U)) *
          min (ν.real {ω | z < f ω}) (α * U))) z).toReal) := by
    have h_meas_z : Measurable (fun z : ℝ ↦ ν.real {ω | z < f ω}) :=
      Antitone.measurable fun _ _ hle ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
    have h_base : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal ((M / (p.1 * U)) * min (ν.real {ω | p.2 < f ω}) (p.1 * U))) :=
      ((measurable_const.div (measurable_fst.mul measurable_const)).mul
        ((h_meas_z.comp measurable_snd).min
          (measurable_fst.mul measurable_const))).ennreal_ofReal
    have h_ind : Measurable (fun p : ℝ × ℝ ↦
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p ↦ ENNReal.ofReal ((M / (p.1 * U)) * min (ν.real {ω | p.2 < f ω}) (p.1 * U))) p) :=
      h_base.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
    have h_eq : (fun α : ℝ ↦ (∫⁻ z, (Set.Ioi (0 : ℝ)).indicator
        (fun z ↦ ENNReal.ofReal ((M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U))) z).toReal) =
        fun α : ℝ ↦ (∫⁻ z, (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p ↦ ENNReal.ofReal ((M / (p.1 * U)) * min (ν.real {ω | p.2 < f ω}) (p.1 * U)))
          (α, z)).toReal := by
      ext α; congr 2; ext z
      by_cases hz : z ∈ Set.Ioi (0 : ℝ) <;> simp [hz]
    rw [h_eq]
    exact h_ind.lintegral_prod_right'.ennreal_toReal
  have hae_tr : AEStronglyMeasurable (fun α ↦ kusuokaTailRisk μ ν α f)
      (m.restrict (Set.Ioc 0 1)) := by
    refine hmeas_tr.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun α hα ↦ ?_)
    have hint_z : IntegrableOn
        (fun z ↦ (M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U)) (Set.Ioi 0) volume :=
      (integrableOn_kusuokaTailRisk_integrand hμν hμ_pos hf_int hα.1).const_mul (M / (α * U))
    have h_eq_l : (∫⁻ z, (Set.Ioi (0 : ℝ)).indicator
        (fun z ↦ ENNReal.ofReal ((M / (α * U)) * min (ν.real {ω | z < f ω}) (α * U))) z) =
        ENNReal.ofReal (kusuokaTailRisk μ ν α f) := by
      rw [lintegral_indicator measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ mul_nonneg
            (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le
            (le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le)),
        integral_const_mul]
      dsimp only [M, U]
      rw [← kusuokaTailRisk_apply]
    have hnn_tr : 0 ≤ kusuokaTailRisk μ ν α f := by
      refine mul_nonneg (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le ?_
      exact setIntegral_nonneg measurableSet_Ioi fun z _ ↦
        le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le
    dsimp only
    rw [h_eq_l, ENNReal.toReal_ofReal hnn_tr]
  have hfin_tr : HasFiniteIntegral (fun α ↦ kusuokaTailRisk μ ν α f)
      (m.restrict (Set.Ioc 0 1)) := by
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_,
      h_lint_eq]
    · exact ENNReal.ofReal_lt_top
    · refine Real.eNorm_of_nonneg (mul_nonneg (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le ?_)
      exact setIntegral_nonneg measurableSet_Ioi fun z _ ↦
        le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le
  have hint_tr : IntegrableOn (fun α ↦ kusuokaTailRisk μ ν α f) (Set.Ioc 0 1) m :=
    ⟨hae_tr, hfin_tr⟩
  have h_boch : ENNReal.ofReal (∫ α in Set.Ioc (0 : ℝ) 1, kusuokaTailRisk μ ν α f ∂m) =
      ENNReal.ofReal (choquetIntegral (uniformCapacity μ ν) f) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_tr]
    · exact h_lint_eq
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦
        mul_nonneg (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le ?_
      exact setIntegral_nonneg measurableSet_Ioi fun z _ ↦
        le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le
  have hnn_int : 0 ≤ ∫ α in Set.Ioc (0 : ℝ) 1, kusuokaTailRisk μ ν α f ∂m := by
    refine setIntegral_nonneg measurableSet_Ioc fun α hα ↦
      mul_nonneg (div_pos hμ_pos (mul_pos hα.1 hν_pos)).le ?_
    exact setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      le_min measureReal_nonneg (mul_pos hα.1 hν_pos).le
  exact ((ENNReal.ofReal_eq_ofReal_iff hnn_int
    (choquetIntegral_nonneg hcap_mono hf hf0)).mp h_boch).symm

end KusuokaRepresentation

end Papers.arxiv_2509_11033
