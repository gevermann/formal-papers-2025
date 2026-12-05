module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.TensorHellinger

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak-Topology Helpers on Polish Spaces for Conic Gromov–Wasserstein

Polish-space weak-topology, Lusin–Tietze, and Prokhorov compactness helpers for
`CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`) under standard Lean
axioms, without compactness or nonemptiness hypotheses on the underlying metric Borel spaces.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2508_10888

/-! ### 1. Joint Weak Continuity of `FiniteMeasure.prod` -/

private lemma finiteMeasure_prod_eq_smul_normalize {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Nonempty A] [Nonempty B] (μ : FiniteMeasure A) (ν : FiniteMeasure B) :
    (μ.prod ν : Measure (A × B)) =
      (((μ.mass * ν.mass : ℝ≥0) : ℝ≥0∞)) •
        ((μ.normalize.prod ν.normalize : ProbabilityMeasure (A × B)) : Measure (A × B)) := by
  have hμ : (μ : Measure A) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure A) := by
    have h := congrArg ((↑) : FiniteMeasure A → Measure A) μ.self_eq_mass_smul_normalize
    simpa [ENNReal.smul_def] using h
  have hν : (ν : Measure B) = (ν.mass : ℝ≥0∞) • (ν.normalize : Measure B) := by
    have h := congrArg ((↑) : FiniteMeasure B → Measure B) ν.self_eq_mass_smul_normalize
    simpa [ENNReal.smul_def] using h
  refine Measure.ext_prod fun {s t} _ _ ↦ ?_
  rw [FiniteMeasure.toMeasure_prod, Measure.prod_prod, hμ, hν, smul_apply,
    smul_apply, smul_apply, ProbabilityMeasure.toMeasure_prod, Measure.prod_prod,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ENNReal.coe_mul]
  ring

private lemma nonempty_of_ne_zero {Z : Type*} [MeasurableSpace Z] {μ : FiniteMeasure Z}
    (hμ : μ ≠ 0) : Nonempty Z := by
  by_contra hZ; have : IsEmpty Z := not_nonempty_iff.mp hZ
  exact hμ (FiniteMeasure.toMeasure_injective (Measure.ext fun s _ ↦ by
    simp [Set.eq_empty_of_isEmpty s]))

/-- Joint weak continuity of the product of finite Borel measures on second-countable
pseudometrizable spaces. -/
theorem finiteMeasure_continuous_prod
    {A B : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    [TopologicalSpace.PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [SecondCountableTopology B]
    [TopologicalSpace.PseudoMetrizableSpace B] [MeasurableSpace B] [BorelSpace B] :
    Continuous (fun p : FiniteMeasure A × FiniteMeasure B ↦ p.1.prod p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨μ, ν⟩
  change Tendsto (fun p : FiniteMeasure A × FiniteMeasure B ↦ p.1.prod p.2)
    (𝓝 (μ, ν)) (𝓝 (μ.prod ν))
  by_cases h0 : μ = 0 ∨ ν = 0
  · have hprod0 : μ.prod ν = 0 := by rcases h0 with rfl | rfl <;> simp
    have hmass0 : (μ.mass * ν.mass : ℝ) = 0 := by rcases h0 with rfl | rfl <;> simp
    rw [hprod0, FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hmass_t : Tendsto (fun p : FiniteMeasure A × FiniteMeasure B ↦
        ‖f‖ * ((p.1.prod p.2).mass : ℝ)) (𝓝 (μ, ν)) (𝓝 0) := by
      have hcont : Continuous fun p : FiniteMeasure A × FiniteMeasure B ↦
          ‖f‖ * ((p.1.mass : ℝ) * (p.2.mass : ℝ)) := continuous_const.mul
        ((NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst)).mul
          (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)))
      simpa [FiniteMeasure.mass_prod, NNReal.coe_mul, hmass0] using
        (hcont.continuousAt (x := (μ, ν))).tendsto
    rw [show ∫ z, f z ∂((0 : FiniteMeasure (A × B)) : Measure (A × B)) = 0 by
      simp [FiniteMeasure.toMeasure_zero]]
    refine squeeze_zero_norm (fun p ↦ ?_) hmass_t
    calc ‖∫ z, f z ∂(p.1.prod p.2 : Measure (A × B))‖
        ≤ ∫ z, ‖f z‖ ∂(p.1.prod p.2 : Measure (A × B)) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : A × B, ‖f‖ ∂(p.1.prod p.2 : Measure (A × B)) :=
          integral_mono (BoundedContinuousFunction.integrable _ f).norm (integrable_const _)
            (fun z ↦ BoundedContinuousFunction.norm_coe_le_norm f z)
      _ = ‖f‖ * ((p.1.prod p.2).mass : ℝ) := by
          rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def, FiniteMeasure.mass]; rfl
  · push Not at h0; rcases h0 with ⟨hμ, hν⟩
    have : Nonempty A := nonempty_of_ne_zero hμ; have : Nonempty B := nonempty_of_ne_zero hν
    have hprod_n : Tendsto (fun p : FiniteMeasure A × FiniteMeasure B ↦
        p.1.normalize.prod p.2.normalize) (𝓝 (μ, ν)) (𝓝 (μ.normalize.prod ν.normalize)) :=
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto).comp
        (((FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hμ).comp
            continuous_fst.continuousAt.tendsto).prodMk_nhds
          ((FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hν).comp
            continuous_snd.continuousAt.tendsto))
    have hmass_t : Tendsto (fun p : FiniteMeasure A × FiniteMeasure B ↦
        ((p.1.mass * p.2.mass : ℝ≥0) : ℝ)) (𝓝 (μ, ν)) (𝓝 ((μ.mass * ν.mass : ℝ≥0) : ℝ)) :=
      (NNReal.continuous_coe.comp ((FiniteMeasure.continuous_mass.comp continuous_fst).mul
        (FiniteMeasure.continuous_mass.comp continuous_snd))).continuousAt.tendsto
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hmul := hmass_t.mul (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod_n f)
    rw [finiteMeasure_prod_eq_smul_normalize μ ν, integral_smul_measure,
      ENNReal.coe_toReal, smul_eq_mul]
    exact hmul.congr fun p ↦ by
      rw [finiteMeasure_prod_eq_smul_normalize p.1 p.2, integral_smul_measure,
        ENNReal.coe_toReal, smul_eq_mul]

/-! ### 2. Weak Upper Semicontinuity of Weighted Hellinger Pairings -/

private lemma dist_le_of_mem_Icc {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a ≤ C)
    (hb0 : 0 ≤ b) (hbC : b ≤ C) : dist a b ≤ C := by
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

private lemma exists_tietze_Icc {Z : Type*} [MetricSpace Z] {F : Set Z} (hF : IsClosed F)
    {g : Z → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ z, g z ∈ Icc (0 : ℝ) B) (hcont : ContinuousOn g F) :
    ∃ g_ext : Z →ᵇ ℝ, (∀ z, g_ext z ∈ Icc (0 : ℝ) B) ∧ ∀ z ∈ F, g_ext z = g z := by
  obtain ⟨g_ext, hIcc, heq⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
      (BoundedContinuousFunction.mkOfBound
        ⟨F.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hcont⟩ B
        fun x y ↦ dist_le_of_mem_Icc (hg x.1).1 (hg x.1).2 (hg y.1).1 (hg y.1).2)
      (fun x ↦ hg x.1) hB hF.isClosedEmbedding_subtypeVal
  exact ⟨g_ext, hIcc, fun z hz ↦ congr($heq ⟨z, hz⟩)⟩

private lemma mk_hellinger_test_fn_polish {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (Φ r_ext s_ext : Z →ᵇ ℝ) {r s : Z → ℝ} {F : Set Z} {M η : ℝ}
    (hΦ_nn : ∀ z, 0 ≤ Φ z) (hΦM : ∀ z, Φ z ≤ M) (hM1 : 1 ≤ M) (hη : 0 < η) (hη1 : η ≤ 1)
    (hr_Icc : ∀ z, r z ∈ Icc (0 : ℝ) 1) (hs_Icc : ∀ z, s z ∈ Icc (0 : ℝ) 1)
    (hr_ext_Icc : ∀ z, r_ext z ∈ Icc (0 : ℝ) 1) (hs_ext_Icc : ∀ z, s_ext z ∈ Icc (0 : ℝ) 1)
    (hr_eq : ∀ z ∈ F, r_ext z = r z) (hs_eq : ∀ z ∈ F, s_ext z = s z)
    {μ σ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (hμσ : μ ≪ σ) (hr_ae : (fun z ↦ (μ.rnDeriv σ z).toReal) =ᵐ[σ] r) :
    ∃ f : Z →ᵇ ℝ,
      (∀ z, f z = (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η))) ∧
      (∀ z, 0 < f z) ∧ (∀ z, f z ≤ (M + 1) * Real.sqrt (2 / η)) ∧
      Integrable (fun z ↦ f z * r z) σ ∧ (∫ z, f z ∂μ = ∫ z, f z * r z ∂σ) ∧
      (∀ z ∈ F, f z * r z ≤ (Φ z + η) * Real.sqrt ((r z + η) * (s z + η))) := by
  let gfn : Z → ℝ := fun z ↦ (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η))
  have hg_pos : ∀ z, 0 < gfn z := fun z ↦ mul_pos (by linarith [hΦ_nn z])
    (Real.sqrt_pos.2 (div_pos (by linarith [(hs_ext_Icc z).1]) (by linarith [(hr_ext_Icc z).1])))
  have hg_le : ∀ z, gfn z ≤ (M + 1) * Real.sqrt (2 / η) := fun z ↦
    mul_le_mul (by linarith [hΦM z]) (Real.sqrt_le_sqrt (div_le_div₀ zero_le_two
      (by linarith [(hs_ext_Icc z).2]) hη (by linarith [(hr_ext_Icc z).1])))
      (Real.sqrt_nonneg _) (by positivity)
  let f : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨gfn, (Φ.continuous.add continuous_const).mul (((s_ext.continuous.add continuous_const).div
      (r_ext.continuous.add continuous_const)
      fun z ↦ (by linarith [(hr_ext_Icc z).1] : (0 : ℝ) < r_ext z + η).ne').sqrt)⟩
    ((M + 1) * Real.sqrt (2 / η)) fun z₁ z₂ ↦
      dist_le_of_mem_Icc (hg_pos z₁).le (hg_le z₁) (hg_pos z₂).le (hg_le z₂)
  have hf_σ : Integrable (fun z ↦ f z * r z) σ := by
    have h1 : Integrable (fun z ↦ (μ.rnDeriv σ z).toReal * f z) σ := by
      simpa [smul_eq_mul] using
        (integrable_rnDeriv_smul_iff (f := fun z ↦ f z) hμσ).2
          (BoundedContinuousFunction.integrable μ f)
    exact h1.congr (by filter_upwards [hr_ae] with z hz; rw [hz, mul_comm])
  have hint_eq : ∫ z, f z ∂μ = ∫ z, f z * r z ∂σ := by
    have h1 : ∫ z, (μ.rnDeriv σ z).toReal * f z ∂σ = ∫ z, f z ∂μ := by
      simpa [smul_eq_mul] using integral_rnDeriv_smul (f := fun z ↦ f z) hμσ
    rw [← h1]
    exact integral_congr_ae (by filter_upwards [hr_ae] with z hz; rw [hz, mul_comm])
  refine ⟨f, fun _ ↦ rfl, hg_pos, hg_le, hf_σ, hint_eq, fun z hzF ↦ ?_⟩
  have hrp : 0 < r z + η := by linarith [(hr_Icc z).1]
  have hsp : 0 < s z + η := by linarith [(hs_Icc z).1]
  calc f z * r z ≤ f z * (r z + η) := mul_le_mul_of_nonneg_left (by linarith) (hg_pos z).le
    _ = (Φ z + η) * Real.sqrt ((r z + η) * (s z + η)) := by
      change (Φ z + η) * Real.sqrt ((s_ext z + η) / (r_ext z + η)) * (r z + η) = _
      rw [hr_eq z hzF, hs_eq z hzF, Real.sqrt_div hsp.le, mul_assoc]
      congr 1
      rw [Real.sqrt_mul hrp.le, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hrp).ne']
      have hsq : Real.sqrt (r z + η) * Real.sqrt (r z + η) = r z + η := Real.mul_self_sqrt hrp.le
      linear_combination Real.sqrt (s z + η) * hsq.symm

private lemma hellinger_test_pointwise_bound {φ r s M η : ℝ} (hφ0 : 0 ≤ φ) (hφM : φ ≤ M)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (φ + η) * Real.sqrt ((r + η) * (s + η)) ≤
      φ * Real.sqrt (r * s) + ((M + 1) * Real.sqrt (3 * η) + η) := by
  have hsq_le : Real.sqrt ((r + η) * (s + η)) ≤ Real.sqrt (r * s) + Real.sqrt (3 * η) := by
    refine (Real.sqrt_le_sqrt (by nlinarith [hr.2, hs.2] :
      (r + η) * (s + η) ≤ r * s + 3 * η)).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [add_sq]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (r * s)) (Real.sqrt_nonneg (3 * η)),
      Real.sq_sqrt (mul_nonneg hr.1 hs.1), Real.sq_sqrt (by positivity : 0 ≤ 3 * η)]
  have hrs_le1 : Real.sqrt (r * s) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hr.2 hs.1).trans (by simpa using hs.2))
  have hφ1 : φ + η ≤ M + 1 := by linarith
  calc (φ + η) * Real.sqrt ((r + η) * (s + η))
      ≤ (φ + η) * (Real.sqrt (r * s) + Real.sqrt (3 * η)) :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith)
    _ = φ * Real.sqrt (r * s) + (φ + η) * Real.sqrt (3 * η) + η * Real.sqrt (r * s) := by ring
    _ ≤ φ * Real.sqrt (r * s) + (M + 1) * Real.sqrt (3 * η) + η * 1 := by gcongr
    _ = φ * Real.sqrt (r * s) + ((M + 1) * Real.sqrt (3 * η) + η) := by ring

private lemma rnDeriv_toReal_ae_eq_min {Z : Type*} [MeasurableSpace Z]
    {μ σ : Measure Z} [IsFiniteMeasure σ] (hle : μ ≤ σ) :
    (fun z ↦ (μ.rnDeriv σ z).toReal) =ᵐ[σ] fun z ↦ min (μ.rnDeriv σ z).toReal 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with z hz
  exact (min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hz))).symm

private lemma exists_boundedContinuous_hellingerPairing_lt_polish {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Φ : Z →ᵇ ℝ) (hΦ_nn : ∀ z, 0 ≤ Φ z) (μ ν : FiniteMeasure Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : Z →ᵇ ℝ, (∀ z, 0 < f z) ∧ (∀ z, 0 < g z) ∧ (∀ z, Φ z ^ 2 ≤ f z * g z) ∧
      (1 / 2 : ℝ) * (∫ z, f z ∂(μ : Measure Z)) +
        (1 / 2 : ℝ) * (∫ z, g z ∂(ν : Measure Z)) <
        hellingerPairing Φ (μ : Measure Z) (ν : Measure Z) + ε := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  set σ : Measure Z := (μ : Measure Z) + (ν : Measure Z); set M := ‖Φ‖ + 1
  have hM1 : 1 ≤ M := by linarith [norm_nonneg Φ]
  have hΦM : ∀ z, Φ z ≤ M := fun z ↦
    (le_abs_self (Φ z)).trans ((BoundedContinuousFunction.norm_coe_le_norm Φ z).trans (by linarith))
  rcases eq_or_ne (σ univ) 0 with hσ0 | hσne
  · refine ⟨BoundedContinuousFunction.const Z M, BoundedContinuousFunction.const Z M,
      fun _ ↦ by simp [M]; linarith [norm_nonneg Φ],
      fun _ ↦ by simp [M]; linarith [norm_nonneg Φ],
      fun z ↦ by rw [BoundedContinuousFunction.const_apply]; nlinarith [hΦ_nn z, hΦM z], ?_⟩
    have hμ0 : (μ : Measure Z) = 0 := Measure.measure_univ_eq_zero.1
      (nonpos_iff_eq_zero.1 (((Measure.le_add_right le_rfl) univ).trans_eq hσ0))
    have hν0 : (ν : Measure Z) = 0 := Measure.measure_univ_eq_zero.1
      (nonpos_iff_eq_zero.1 (((Measure.le_add_left le_rfl) univ).trans_eq hσ0))
    simpa [hμ0, hν0, hellingerPairing_def] using hε
  · have hTpos : 0 < σ.real univ := ENNReal.toReal_pos hσne (measure_ne_top σ univ)
    set T := σ.real univ; set c : ℝ := min 1 (ε / (4 * T * (M + 2)))
    have hcpos : 0 < c := lt_min zero_lt_one (by positivity)
    set η : ℝ := c ^ 2 / 3; have hηpos : 0 < η := by positivity
    have hη_le_c : η ≤ c := by have := min_le_left 1 (ε / (4 * T * (M + 2))); dsimp [η]; nlinarith
    have hη1 : η ≤ 1 := hη_le_c.trans (min_le_left _ _)
    have hterm1 : ((M + 1) * Real.sqrt (3 * η) + η) * T < ε / 2 := by
      have hsq : Real.sqrt (3 * η) = c := by
        rw [show 3 * η = c ^ 2 by dsimp [η]; ring, Real.sqrt_sq hcpos.le]
      calc ((M + 1) * Real.sqrt (3 * η) + η) * T ≤ ((M + 1) * c + c) * T := by rw [hsq]; gcongr
        _ = (M + 2) * T * c := by ring
        _ ≤ (M + 2) * T * (ε / (4 * T * (M + 2))) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp [hTpos.ne', (by positivity : M + 2 ≠ 0)]
        _ < ε / 2 := by linarith
    set K_bound : ℝ := (M + 1) * Real.sqrt (2 / η); have hKpos : 0 < K_bound := by positivity
    set δ : ℝ := ε / (4 * K_bound); have hδpos : 0 < δ := by positivity
    let r : Z → ℝ := fun z ↦ min (((μ : Measure Z).rnDeriv σ z).toReal) 1
    let s : Z → ℝ := fun z ↦ min (((ν : Measure Z).rnDeriv σ z).toReal) 1
    have hr_meas : Measurable r :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
    have hs_meas : Measurable s :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
    have hr_mem : ∀ z, r z ∈ Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
    have hs_mem : ∀ z, s z ∈ Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
    have : σ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure σ
    obtain ⟨F, _, hF_closed, hσF, hcont⟩ :=
      (hr_meas.prodMk hs_meas).exists_isClosed_measure_sdiff_lt_continuousOn
        MeasurableSet.univ (measure_ne_top σ univ) (ENNReal.ofReal_pos.2 hδpos).ne'
    obtain ⟨r_ext, hr_ext_Icc, hr_ext_eq⟩ := exists_tietze_Icc hF_closed zero_le_one hr_mem
      (continuous_fst.comp_continuousOn hcont)
    obtain ⟨s_ext, hs_ext_Icc, hs_ext_eq⟩ := exists_tietze_Icc hF_closed zero_le_one hs_mem
      (continuous_snd.comp_continuousOn hcont)
    have hr_ae := rnDeriv_toReal_ae_eq_min (Measure.le_add_right le_rfl : (μ : Measure Z) ≤ σ)
    have hs_ae := rnDeriv_toReal_ae_eq_min (Measure.le_add_left le_rfl : (ν : Measure Z) ≤ σ)
    obtain ⟨f, hf_eq, hf_pos, hf_le_K, hf_σ, h1_int, hfr_F⟩ :=
      mk_hellinger_test_fn_polish Φ r_ext s_ext hΦ_nn hΦM hM1 hηpos hη1 hr_mem hs_mem
        hr_ext_Icc hs_ext_Icc hr_ext_eq hs_ext_eq
        (Measure.le_add_right le_rfl).absolutelyContinuous hr_ae
    obtain ⟨g, hg_eq, hg_pos, hg_le_K, hg_σ, h2_int, hgs_F⟩ :=
      mk_hellinger_test_fn_polish Φ s_ext r_ext hΦ_nn hΦM hM1 hηpos hη1 hs_mem hr_mem
        hs_ext_Icc hr_ext_Icc hs_ext_eq hr_ext_eq
        (Measure.le_add_left le_rfl).absolutelyContinuous hs_ae
    refine ⟨f, g, hf_pos, hg_pos, fun z ↦ ?_, ?_⟩
    · have hrp : 0 < r_ext z + η := by linarith [(hr_ext_Icc z).1]
      have hsp : 0 < s_ext z + η := by linarith [(hs_ext_Icc z).1]
      have hsq1 : Real.sqrt ((s_ext z + η) / (r_ext z + η)) *
          Real.sqrt ((r_ext z + η) / (s_ext z + η)) = 1 := by
        rw [← Real.sqrt_mul (div_pos hsp hrp).le, div_mul_div_comm,
          mul_comm (s_ext z + η) (r_ext z + η), div_self (mul_pos hrp hsp).ne', Real.sqrt_one]
      have hfg : f z * g z = (Φ z + η) ^ 2 := by
        rw [hf_eq, hg_eq]; linear_combination (Φ z + η) ^ 2 * hsq1
      rw [hfg]; nlinarith [hΦ_nn z]
    · have h_lhs_eq : (1 / 2 : ℝ) * (∫ z, f z ∂(μ : Measure Z)) +
          (1 / 2 : ℝ) * (∫ z, g z ∂(ν : Measure Z)) =
          ∫ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ∂σ := by
        rw [h1_int, h2_int, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hf_σ.const_mul _) (hg_σ.const_mul _)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
      have h_hell_eq : hellingerPairing Φ (μ : Measure Z) (ν : Measure Z) =
          ∫ z, Φ z * Real.sqrt (r z * s z) ∂σ := by
        rw [hellingerPairing_def]; refine integral_congr_ae ?_
        filter_upwards [hr_ae, hs_ae] with z hrz hsz
        change Φ z * Real.sqrt (((μ : Measure Z).rnDeriv σ z).toReal) *
          Real.sqrt (((ν : Measure Z).rnDeriv σ z).toReal) = Φ z * Real.sqrt (r z * s z)
        rw [hrz, hsz, Real.sqrt_mul (hr_mem z).1 (s z), mul_assoc]
      have hpt_all : ∀ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ≤
          (Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η)) +
            Fᶜ.indicator (fun _ ↦ K_bound) z := fun z ↦ by
        by_cases hzF : z ∈ F
        · rw [indicator_of_notMem (notMem_compl_iff.2 hzF), add_zero]
          have hgs : g z * s z ≤ (Φ z + η) * Real.sqrt ((r z + η) * (s z + η)) := by
            simpa [mul_comm (s z + η) (r z + η)] using hgs_F z hzF
          linarith [hfr_F z hzF, hellinger_test_pointwise_bound (hΦ_nn z) (hΦM z) hηpos hη1
            (hr_mem z) (hs_mem z)]
        · rw [indicator_of_mem (mem_compl hzF)]
          have h1 : f z * r z ≤ K_bound :=
            (mul_le_mul (hf_le_K z) (hr_mem z).2 (hr_mem z).1 hKpos.le).trans_eq (mul_one _)
          have h2 : g z * s z ≤ K_bound :=
            (mul_le_mul (hg_le_K z) (hs_mem z).2 (hs_mem z).1 hKpos.le).trans_eq (mul_one _)
          linarith [mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg (r z * s z)),
            (by positivity : 0 ≤ (M + 1) * Real.sqrt (3 * η) + η)]
      have hint_G : Integrable (fun z ↦ Φ z * Real.sqrt (r z * s z)) σ :=
        (integrable_const M).mono'
          (Φ.continuous.measurable.mul (hr_meas.mul hs_meas).sqrt).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nn z) (Real.sqrt_nonneg _))]
            have hrs1 : Real.sqrt (r z * s z) ≤ 1 := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (hr_mem z).2
                (hs_mem z).1).trans (by simpa using (hs_mem z).2))
            exact (mul_le_mul (hΦM z) hrs1 (Real.sqrt_nonneg _) (by positivity)).trans_eq
              (mul_one _))
      have hint_ind : Integrable (Fᶜ.indicator (fun _ : Z ↦ K_bound)) σ :=
        (integrable_const K_bound).indicator hF_closed.isOpen_compl.measurableSet
      have hint_G1 : Integrable (fun z ↦ Φ z * Real.sqrt (r z * s z) +
          ((M + 1) * Real.sqrt (3 * η) + η)) σ := hint_G.add (integrable_const _)
      have hint_mono : ∫ z, (1 / 2 : ℝ) * (f z * r z + g z * s z) ∂σ ≤
          ∫ z, ((Φ z * Real.sqrt (r z * s z) + ((M + 1) * Real.sqrt (3 * η) + η)) +
            Fᶜ.indicator (fun _ ↦ K_bound) z) ∂σ :=
        integral_mono ((hf_σ.add hg_σ).const_mul _) (hint_G1.add hint_ind) hpt_all
      rw [integral_add hint_G1 hint_ind,
        integral_add hint_G (integrable_const _), integral_const, smul_eq_mul,
        integral_indicator hF_closed.isOpen_compl.measurableSet, setIntegral_const,
        smul_eq_mul] at hint_mono
      have hσF' : σ Fᶜ < ENNReal.ofReal δ := by rwa [show Fᶜ = univ \ F by ext; simp]
      have hterm2 : (σ Fᶜ).toReal * K_bound < ε / 2 := by
        have h1 : (σ Fᶜ).toReal * K_bound < δ * K_bound :=
          mul_lt_mul_of_pos_right (ENNReal.toReal_lt_of_lt_ofReal hσF') hKpos
        have h2 : δ * K_bound = ε / 4 := by dsimp [δ]; field_simp [hKpos.ne']
        linarith
      dsimp only [T] at hterm1
      simp only [Measure.real] at hint_mono hterm1; rw [h_lhs_eq, h_hell_eq]
      rw [mul_comm (σ univ).toReal] at hint_mono
      linarith

/-- Weak upper semicontinuity of weighted Hellinger affinity on metrizable Borel spaces for bounded
continuous nonnegative weights. -/
theorem upperSemicontinuous_hellingerPairing_polish
    {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (Φ : Z →ᵇ ℝ) (hΦ_nn : ∀ z, 0 ≤ Φ z) :
    UpperSemicontinuous (fun p : FiniteMeasure Z × FiniteMeasure Z ↦
      hellingerPairing Φ (p.1 : Measure Z) (p.2 : Measure Z)) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]; intro c; rw [isOpen_iff_mem_nhds]
  rintro ⟨μ, ν⟩ hlt
  obtain ⟨f, g, hf_pos, hg_pos, hprod, hint_lt⟩ :=
    exists_boundedContinuous_hellingerPairing_lt_polish Φ hΦ_nn μ ν (sub_pos.2 hlt)
  have hcont : ∀ h : Z →ᵇ ℝ, Continuous fun μ' : FiniteMeasure Z ↦ ∫ z, h z ∂(μ' : Measure Z) :=
    fun h ↦ continuous_iff_continuousAt.2 fun _ ↦
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) h
  have hU_open : IsOpen {p : FiniteMeasure Z × FiniteMeasure Z |
      (1 / 2 : ℝ) * (∫ z, f z ∂(p.1 : Measure Z)) +
        (1 / 2 : ℝ) * (∫ z, g z ∂(p.2 : Measure Z)) < c} := isOpen_lt
    ((continuous_const.mul ((hcont f).comp continuous_fst)).add
      (continuous_const.mul ((hcont g).comp continuous_snd))) continuous_const
  refine mem_of_superset (hU_open.mem_nhds (by change _ < c; linarith)) fun ⟨μ', ν'⟩ hpU ↦ ?_
  exact (hellingerPairing_le_half_add hΦ_nn (fun z ↦ (hf_pos z).le) (fun z ↦ (hg_pos z).le)
    hprod (BoundedContinuousFunction.integrable (μ' : Measure Z) f)
    (BoundedContinuousFunction.integrable (ν' : Measure Z) g)).trans_lt hpU

/-- Weak upper semicontinuity of weighted tensor-product Hellinger affinity on products of
second-countable metrizable Borel spaces. -/
theorem upperSemicontinuous_prodHellingerPairing_polish
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [TopologicalSpace.MetrizableSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (Φ : (A × B) →ᵇ ℝ) (hΦ_nn : ∀ p, 0 ≤ Φ p) :
    UpperSemicontinuous (fun q : (FiniteMeasure A × FiniteMeasure A) ×
        (FiniteMeasure B × FiniteMeasure B) ↦
      prodHellingerPairing Φ (q.1.1 : Measure A) (q.1.2 : Measure A)
        (q.2.1 : Measure B) (q.2.2 : Measure B)) := by
  let mapProd : (FiniteMeasure A × FiniteMeasure A) × (FiniteMeasure B × FiniteMeasure B) →
      FiniteMeasure (A × B) × FiniteMeasure (A × B) :=
    fun q ↦ (q.1.1.prod q.2.1, q.1.2.prod q.2.2)
  have hcont_map : Continuous mapProd :=
    (finiteMeasure_continuous_prod.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (finiteMeasure_continuous_prod.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have husc := upperSemicontinuous_hellingerPairing_polish Φ hΦ_nn
  have heq :
      (fun q : (FiniteMeasure A × FiniteMeasure A) × (FiniteMeasure B × FiniteMeasure B) ↦
        prodHellingerPairing Φ (q.1.1 : Measure A) (q.1.2 : Measure A)
          (q.2.1 : Measure B) (q.2.2 : Measure B)) =
      (fun p : FiniteMeasure (A × B) × FiniteMeasure (A × B) ↦
        hellingerPairing Φ (p.1 : Measure (A × B)) (p.2 : Measure (A × B))) ∘ mapProd := by
    ext ⟨⟨μ₀, μ₁⟩, ⟨ν₀, ν₁⟩⟩
    exact prodHellingerPairing_eq_hellingerPairing_prod Φ.continuous.measurable hΦ_nn _ _ _ _
  rw [heq, upperSemicontinuous_iff_isOpen_preimage]
  exact fun c ↦ (upperSemicontinuous_iff_isOpen_preimage.1 husc c).preimage hcont_map

/-! ### 3. Lusin–Tietze Approximation and Closedness of Semi-Couplings -/

/-- Lusin–Tietze bounded continuous approximation of a bounded nonnegative measurable function on
the product of a second-countable metrizable Borel space with itself. -/
theorem exists_boundedContinuous_omega_near {A : Type*} [TopologicalSpace A]
    [TopologicalSpace.MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {ω : A × A → ℝ} (hωm : Measurable ω)
    (hω0 : ∀ p, 0 ≤ ω p) {M : ℝ} (hωb : ∀ p, ω p ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ (F : Set (A × A)) (ωc : (A × A) →ᵇ ℝ),
      IsClosed F ∧ (μ.prod μ) Fᶜ < ENNReal.ofReal η ∧
      (∀ p, ωc p ∈ Set.Icc 0 (max M 0)) ∧ ∀ p ∈ F, ωc p = ω p := by
  let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  have : (μ.prod μ).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (μ.prod μ)
  obtain ⟨F, _, hF_closed, hμF, hcont⟩ :=
    hωm.exists_isClosed_measure_sdiff_lt_continuousOn
      MeasurableSet.univ (measure_ne_top (μ.prod μ) univ) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨ωc, hωc_Icc, hωc_eq⟩ := exists_tietze_Icc hF_closed (le_max_right M 0)
    (fun p ↦ ⟨hω0 p, (hωb p).trans (le_max_left M 0)⟩) hcont
  exact ⟨F, ωc, hF_closed, by rwa [show Fᶜ = univ \ F by ext; simp], hωc_Icc, hωc_eq⟩

/-- Weak closedness of the set of heterogeneous semi-couplings between fixed finite Borel measures
on second-countable metrizable spaces. -/
theorem isClosed_isHeteroSemiCoupling {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : FiniteMeasure X) (ν : FiniteMeasure Y) :
    IsClosed {p : FiniteMeasure (X × Y) × FiniteMeasure (X × Y) |
      IsHeteroSemiCoupling (p.1 : Measure (X × Y)) (p.2 : Measure (X × Y))
        (μ : Measure X) (ν : Measure Y)} := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hS₀ : IsClosed {γ : FiniteMeasure (X × Y) | γ.map Prod.fst = μ} :=
    isClosed_eq (FiniteMeasure.continuous_map continuous_fst) continuous_const
  have hS₁ : IsClosed {γ : FiniteMeasure (X × Y) | γ.map Prod.snd = ν} :=
    isClosed_eq (FiniteMeasure.continuous_map continuous_snd) continuous_const
  have hset : {p : FiniteMeasure (X × Y) × FiniteMeasure (X × Y) |
      IsHeteroSemiCoupling (p.1 : Measure (X × Y)) (p.2 : Measure (X × Y))
        (μ : Measure X) (ν : Measure Y)} =
      {γ : FiniteMeasure (X × Y) | γ.map Prod.fst = μ} ×ˢ
        {γ : FiniteMeasure (X × Y) | γ.map Prod.snd = ν} := by
    ext ⟨γ₀, γ₁⟩
    simp only [Set.mem_ofPred_eq, isHeteroSemiCoupling_iff, Set.mem_prod,
      ← FiniteMeasure.toMeasure_injective.eq_iff, FiniteMeasure.toMeasure_map]
  exact hset ▸ hS₀.prod hS₁

/-! ### 4. Hellinger Set-Measure Bound and Polish Subsequence Compactness -/

private lemma two_mul_sqrt_mul_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ t * a + t⁻¹ * b := by
  have hdiv := div_le_div_of_nonneg_right (by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (t * Real.sqrt a - Real.sqrt b)] :
    2 * t * (Real.sqrt a * Real.sqrt b) ≤ t ^ 2 * a + b) ht.le
  rw [show 2 * t * (Real.sqrt a * Real.sqrt b) / t = 2 * (Real.sqrt a * Real.sqrt b) by
        field_simp [ht.ne'],
    show (t ^ 2 * a + b) / t = t * a + t⁻¹ * b by field_simp [ht.ne']] at hdiv
  exact hdiv

private lemma integrableOn_and_setIntegral_rnDeriv {Z : Type*} [MeasurableSpace Z]
    {γ σ : Measure Z} [IsFiniteMeasure γ] [IsFiniteMeasure σ] (hγσ : γ ≪ σ) (A : Set Z) :
    IntegrableOn (fun z ↦ (γ.rnDeriv σ z).toReal) A σ ∧
      ∫ z in A, (γ.rnDeriv σ z).toReal ∂σ = γ.real A :=
  ⟨(by simpa [smul_eq_mul] using (integrable_rnDeriv_smul_iff
      (f := fun _ : Z ↦ (1 : ℝ)) hγσ).2 (integrable_const (1 : ℝ)) :
      Integrable (fun z ↦ (γ.rnDeriv σ z).toReal) σ).integrableOn,
   by rw [integral_toReal (Measure.measurable_rnDeriv γ σ).aemeasurable
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top γ σ)),
      Measure.setLIntegral_rnDeriv hγσ A, Measure.real_def]⟩

private lemma setIntegral_sqrt_rnDeriv_mul_le {Z : Type*} [MeasurableSpace Z]
    {γ₀ γ₁ : Measure Z} [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {A : Set Z} :
    ∫ z in A,
      Real.sqrt (γ₀.rnDeriv (γ₀ + γ₁) z).toReal *
        Real.sqrt (γ₁.rnDeriv (γ₀ + γ₁) z).toReal ∂(γ₀ + γ₁) ≤
      Real.sqrt (γ₀.real A) * Real.sqrt (γ₁.real A) := by
  set σ : Measure Z := γ₀ + γ₁
  obtain ⟨hr₀_int, hr₀_eq⟩ := integrableOn_and_setIntegral_rnDeriv
    (Measure.le_add_right le_rfl : γ₀ ≤ σ).absolutelyContinuous A
  obtain ⟨hr₁_int, hr₁_eq⟩ := integrableOn_and_setIntegral_rnDeriv
    (Measure.le_add_left le_rfl : γ₁ ≤ σ).absolutelyContinuous A
  have hprod_int : IntegrableOn (fun z ↦
      Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal) A σ := by
    simpa [one_mul] using (integrable_hellinger_integrand (Φ := fun _ : Z ↦ (1 : ℝ))
      measurable_const (M := 1) (fun _ ↦ by norm_num) γ₀ γ₁ σ).integrableOn (s := A)
  have hbound : ∀ ε : ℝ, 0 < ε →
      ∫ z in A, Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal ∂σ ≤
        Real.sqrt (γ₀.real A + ε) * Real.sqrt (γ₁.real A + ε) := fun ε hε ↦ by
    have ha : 0 < γ₀.real A + ε := by linarith [measureReal_nonneg (μ := γ₀) (s := A)]
    have hb : 0 < γ₁.real A + ε := by linarith [measureReal_nonneg (μ := γ₁) (s := A)]
    set t : ℝ := Real.sqrt (γ₁.real A + ε) / Real.sqrt (γ₀.real A + ε)
    have ht : 0 < t := div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 ha)
    have hint : ∫ z in A, 2 * (Real.sqrt (γ₀.rnDeriv σ z).toReal *
        Real.sqrt (γ₁.rnDeriv σ z).toReal) ∂σ ≤
        ∫ z in A, (t * (γ₀.rnDeriv σ z).toReal + t⁻¹ * (γ₁.rnDeriv σ z).toReal) ∂σ :=
      integral_mono (hprod_int.const_mul 2)
        ((hr₀_int.const_mul t).add (hr₁_int.const_mul t⁻¹))
        (fun z ↦ two_mul_sqrt_mul_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht)
    rw [integral_const_mul, integral_add (hr₀_int.const_mul t) (hr₁_int.const_mul t⁻¹),
      integral_const_mul, integral_const_mul, hr₀_eq, hr₁_eq] at hint
    have hcalc : t * (γ₀.real A + ε) + t⁻¹ * (γ₁.real A + ε) =
        2 * (Real.sqrt (γ₀.real A + ε) * Real.sqrt (γ₁.real A + ε)) := by
      dsimp [t]; field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hb).ne']
      nlinarith [Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hb.le]
    nlinarith [inv_pos.2 ht]
  have htend : Tendsto (fun ε : ℝ ↦ Real.sqrt (γ₀.real A + ε) * Real.sqrt (γ₁.real A + ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (γ₀.real A) * Real.sqrt (γ₁.real A))) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.sqrt (γ₀.real A + ε) * Real.sqrt (γ₁.real A + ε) :=
      by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)

/-- Elementary Hellinger comparison bound between the probabilities of a measurable set under two
probability measures in terms of their unweighted Hellinger affinity. -/
theorem measureReal_le_of_hellingerPairing_const_one {Z : Type*} [MeasurableSpace Z]
    {γ₀ γ₁ : Measure Z} [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁]
    {S : Set Z} (hS : MeasurableSet S) :
    γ₀.real S ≤ 2 * γ₁.real S + 4 * (1 - hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁) := by
  set σ : Measure Z := γ₀ + γ₁
  have hint : Integrable (fun z ↦
      Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal) σ := by
    simpa [one_mul] using integrable_hellinger_integrand (Φ := fun _ : Z ↦ (1 : ℝ))
      measurable_const (M := 1) (fun _ ↦ by norm_num) γ₀ γ₁ σ
  have hH_le : hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ≤
      Real.sqrt (γ₀.real S) * Real.sqrt (γ₁.real S) +
        Real.sqrt (1 - γ₀.real S) * Real.sqrt (1 - γ₁.real S) := by
    rw [hellingerPairing_def, show ∫ z, (1 : ℝ) * Real.sqrt (γ₀.rnDeriv σ z).toReal *
        Real.sqrt (γ₁.rnDeriv σ z).toReal ∂σ =
        (∫ z in S, Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal ∂σ) +
          ∫ z in Sᶜ, Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal ∂σ by
        simpa [one_mul] using (integral_add_compl hS hint).symm,
      ← probReal_compl_eq_one_sub hS, ← probReal_compl_eq_one_sub hS]
    exact add_le_add setIntegral_sqrt_rnDeriv_mul_le setIntegral_sqrt_rnDeriv_mul_le
  have hx1 : 0 ≤ 1 - γ₀.real S := by rw [← probReal_compl_eq_one_sub hS]; exact measureReal_nonneg
  have hy1 : 0 ≤ 1 - γ₁.real S := by rw [← probReal_compl_eq_one_sub hS]; exact measureReal_nonneg
  nlinarith [sq_nonneg (Real.sqrt (γ₀.real S) - 2 * Real.sqrt (γ₁.real S)),
    sq_nonneg (Real.sqrt (1 - γ₀.real S) - Real.sqrt (1 - γ₁.real S)),
    Real.sq_sqrt (measureReal_nonneg (μ := γ₀) (s := S)),
    Real.sq_sqrt (measureReal_nonneg (μ := γ₁) (s := S)),
    Real.sq_sqrt hx1, Real.sq_sqrt hy1, hH_le]

private lemma exists_isCompact_compl_le {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ K : Set Z, IsCompact K ∧ μ Kᶜ ≤ ε := by
  obtain ⟨K, hK, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := μ)) ε hε
  exact ⟨K, hK, hle μ rfl⟩

private lemma isTightMeasureSet_semiCoupling_pair
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (γ₀ γ₁ : ℕ → FiniteMeasure (X × Y))
    (hsemi : ∀ n, IsHeteroSemiCoupling (γ₀ n : Measure (X × Y)) (γ₁ n : Measure (X × Y)) μ ν)
    (hH : Tendsto (fun n ↦ hellingerPairing (fun _ ↦ (1 : ℝ))
      (γ₀ n : Measure (X × Y)) (γ₁ n : Measure (X × Y))) atTop (𝓝 1)) :
    IsTightMeasureSet {m : Measure (X × Y) | ∃ n, m = (γ₀ n : Measure (X × Y))} ∧
    IsTightMeasureSet {m : Measure (X × Y) | ∃ n, m = (γ₁ n : Measure (X × Y))} := by
  have hboth : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (X × Y), IsCompact K ∧
      ∀ n, (γ₀ n : Measure (X × Y)) Kᶜ ≤ ε ∧ (γ₁ n : Measure (X × Y)) Kᶜ ≤ ε := fun ε hε ↦ by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ ↦ ⟨le_top, le_top⟩⟩
    · set r : ℝ := ε.toReal; have hr : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hH :
          Tendsto (fun n ↦ 1 - hellingerPairing (fun _ ↦ (1 : ℝ))
            (γ₀ n : Measure (X × Y)) (γ₁ n : Measure (X × Y))) atTop (𝓝 0)).eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < r / 8)))
      obtain ⟨KX, hKX_c, hKX_l⟩ := exists_isCompact_compl_le μ
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < r / 6))
      obtain ⟨KY, hKY_c, hKY_l⟩ := exists_isCompact_compl_le ν
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < r / 6))
      have hfin : ∀ i : Fin N, ∃ C : Set (X × Y), IsCompact C ∧
          (γ₀ i : Measure (X × Y)) Cᶜ ≤ ε ∧ (γ₁ i : Measure (X × Y)) Cᶜ ≤ ε := fun i ↦ by
        obtain ⟨C₀, hC₀c, hC₀l⟩ := exists_isCompact_compl_le (γ₀ i : Measure (X × Y)) hε
        obtain ⟨C₁, hC₁c, hC₁l⟩ := exists_isCompact_compl_le (γ₁ i : Measure (X × Y)) hε
        exact ⟨C₀ ∪ C₁, hC₀c.union hC₁c,
          (measure_mono (compl_subset_compl.2 subset_union_left)).trans hC₀l,
          (measure_mono (compl_subset_compl.2 subset_union_right)).trans hC₁l⟩
      choose C hC_comp hC₀ hC₁ using hfin
      let K : Set (X × Y) := (KX ×ˢ KY) ∪ ⋃ i : Fin N, C i
      refine ⟨K, (hKX_c.prod hKY_c).union (isCompact_iUnion hC_comp), fun n ↦ ?_⟩
      by_cases hn : n < N
      · have hsub : Kᶜ ⊆ (C ⟨n, hn⟩)ᶜ :=
          compl_subset_compl.2 ((subset_iUnion C ⟨n, hn⟩).trans subset_union_right)
        exact ⟨(measure_mono hsub).trans (hC₀ ⟨n, hn⟩), (measure_mono hsub).trans (hC₁ ⟨n, hn⟩)⟩
      · have : IsProbabilityMeasure (γ₀ n : Measure (X × Y)) :=
          ⟨by rw [(hsemi n).measure_univ_left, measure_univ]⟩
        have : IsProbabilityMeasure (γ₁ n : Measure (X × Y)) :=
          ⟨by rw [(hsemi n).measure_univ_right, measure_univ]⟩
        have hμr : μ.real KXᶜ ≤ r / 6 := ENNReal.toReal_le_of_le_ofReal (by positivity) hKX_l
        have hνr : ν.real KYᶜ ≤ r / 6 := ENNReal.toReal_le_of_le_ofReal (by positivity) hKY_l
        have h1 : (γ₀ n : Measure (X × Y)).real (KXᶜ ×ˢ univ) = μ.real KXᶜ := by
          rw [← (hsemi n).fst_eq, Measure.real_def, Measure.real_def,
            Measure.map_apply measurable_fst hKX_c.isClosed.measurableSet.compl, prod_univ]
        have h2 : (γ₁ n : Measure (X × Y)).real (univ ×ˢ KYᶜ) = ν.real KYᶜ := by
          rw [← (hsemi n).snd_eq, Measure.real_def, Measure.real_def,
            Measure.map_apply measurable_snd hKY_c.isClosed.measurableSet.compl, univ_prod]
        have h3 := measureReal_le_of_hellingerPairing_const_one (γ₀ := (γ₀ n : Measure (X × Y)))
          (γ₁ := (γ₁ n : Measure (X × Y)))
          (MeasurableSet.univ.prod hKY_c.isClosed.measurableSet.compl)
        have h4 := measureReal_le_of_hellingerPairing_const_one (γ₀ := (γ₁ n : Measure (X × Y)))
          (γ₁ := (γ₀ n : Measure (X × Y)))
          (hKX_c.isClosed.measurableSet.compl.prod MeasurableSet.univ)
        rw [h2] at h3; rw [h1, hellingerPairing_comm] at h4
        have hHn := hN n (not_lt.1 hn)
        have hlift : ∀ m : Measure (X × Y), [IsFiniteMeasure m] →
            m.real (KX ×ˢ KY)ᶜ ≤ r → m Kᶜ ≤ ε := fun m _ hm ↦
          (measure_mono (compl_subset_compl.2 subset_union_left)).trans <| by
            rw [← ENNReal.ofReal_toReal (measure_ne_top m _), ← ENNReal.ofReal_toReal hε_top]
            exact ENNReal.ofReal_le_ofReal hm
        exact ⟨hlift _ (by rw [compl_prod_eq_union]; linarith
            [measureReal_union_le (μ := (γ₀ n : Measure (X × Y))) (KXᶜ ×ˢ univ) (univ ×ˢ KYᶜ)]),
          hlift _ (by rw [compl_prod_eq_union]; linarith
            [measureReal_union_le (μ := (γ₁ n : Measure (X × Y))) (KXᶜ ×ˢ univ) (univ ×ˢ KYᶜ)])⟩
  exact ⟨isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ by
      obtain ⟨K, hK, hKn⟩ := hboth ε hε; exact ⟨K, hK, by rintro _ ⟨n, rfl⟩; exact (hKn n).1⟩,
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ by
      obtain ⟨K, hK, hKn⟩ := hboth ε hε; exact ⟨K, hK, by rintro _ ⟨n, rfl⟩; exact (hKn n).2⟩⟩

/-- Subsequence weak compactness for sequences of probability heterogeneous semi-couplings on
Polish Borel spaces whose unweighted Hellinger affinity tends to `1`. -/
theorem exists_subseq_tendsto_semiCoupling_of_hellinger_tendsto_one
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (γ₀ γ₁ : ℕ → FiniteMeasure (X × Y))
    (hsemi : ∀ n, IsHeteroSemiCoupling (γ₀ n : Measure (X × Y)) (γ₁ n : Measure (X × Y)) μ ν)
    (hH : Filter.Tendsto (fun n ↦ hellingerPairing (fun _ ↦ (1 : ℝ))
      (γ₀ n : Measure (X × Y)) (γ₁ n : Measure (X × Y))) Filter.atTop (nhds 1)) :
    ∃ (p₀ : FiniteMeasure (X × Y) × FiniteMeasure (X × Y)) (φ : ℕ → ℕ),
      IsHeteroSemiCoupling (p₀.1 : Measure (X × Y)) (p₀.2 : Measure (X × Y)) μ ν ∧
      StrictMono φ ∧
      Filter.Tendsto (fun k ↦ (γ₀ (φ k), γ₁ (φ k))) Filter.atTop (nhds p₀) := by
  let q₀ : ℕ → ProbabilityMeasure (X × Y) := fun n ↦
    ⟨(γ₀ n : Measure (X × Y)), ⟨by rw [(hsemi n).measure_univ_left, measure_univ]⟩⟩
  let q₁ : ℕ → ProbabilityMeasure (X × Y) := fun n ↦
    ⟨(γ₁ n : Measure (X × Y)), ⟨by rw [(hsemi n).measure_univ_right, measure_univ]⟩⟩
  obtain ⟨hT₀, hT₁⟩ := isTightMeasureSet_semiCoupling_pair γ₀ γ₁ hsemi hH
  have hK₀ : IsCompact (closure (Set.range q₀)) :=
    isCompact_closure_of_isTightMeasureSet (by
      have heq : {x : Measure (X × Y) | ∃ μ ∈ Set.range q₀, (μ : Measure (X × Y)) = x} =
          {m : Measure (X × Y) | ∃ n, m = (γ₀ n : Measure (X × Y))} := by
        ext m; exact ⟨fun ⟨_, ⟨n, rfl⟩, hm⟩ ↦ ⟨n, hm.symm⟩, fun ⟨n, hm⟩ ↦ ⟨q₀ n, ⟨n, rfl⟩, hm.symm⟩⟩
      exact heq ▸ hT₀)
  have hK₁ : IsCompact (closure (Set.range q₁)) :=
    isCompact_closure_of_isTightMeasureSet (by
      have heq : {x : Measure (X × Y) | ∃ μ ∈ Set.range q₁, (μ : Measure (X × Y)) = x} =
          {m : Measure (X × Y) | ∃ n, m = (γ₁ n : Measure (X × Y))} := by
        ext m; exact ⟨fun ⟨_, ⟨n, rfl⟩, hm⟩ ↦ ⟨n, hm.symm⟩, fun ⟨n, hm⟩ ↦ ⟨q₁ n, ⟨n, rfl⟩, hm.symm⟩⟩
      exact heq ▸ hT₁)
  obtain ⟨q_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    (hK₀.prod hK₁).tendsto_subseq (x := fun n ↦ (q₀ n, q₁ n))
      (fun n ↦ ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩)
  let p₀ : FiniteMeasure (X × Y) × FiniteMeasure (X × Y) :=
    (q_lim.1.toFiniteMeasure, q_lim.2.toFiniteMeasure)
  have htend : Tendsto (fun k ↦ (γ₀ (φ k), γ₁ (φ k))) atTop (𝓝 p₀) :=
    (((ProbabilityMeasure.toFiniteMeasure_continuous.prodMap
        ProbabilityMeasure.toFiniteMeasure_continuous).tendsto q_lim).comp hφ_tend).congr
      fun k ↦ by ext1 <;> apply FiniteMeasure.toMeasure_injective <;> rfl
  have hclosed := isClosed_isHeteroSemiCoupling (⟨μ, inferInstance⟩ : FiniteMeasure X)
    (⟨ν, inferInstance⟩ : FiniteMeasure Y)
  exact ⟨p₀, φ, hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ hsemi (φ k)),
    hφ_mono, htend⟩

end Papers.arxiv_2508_10888
