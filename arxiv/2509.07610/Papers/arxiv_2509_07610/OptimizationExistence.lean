module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07610.RateEnergyOptimization

/-!
# Port-Selection Comparisons, Compactness & Pareto Existence (`arXiv:2509.07610v1`)

Formalizes Sections III–IV (`System_model.tex:105-165`) of Mehmood, Krikidis, and Kraidy
(`arXiv:2509.07610v1`) under standard Lean axioms: port-selection RE comparisons on
`faChannelMeasure N W`, `avgDiodeDC`, AQAM vs. APSK superiority, compactness of $\mathcal{P}_1^S$
and $\mathcal{P}_2^S(\epsilon)$, continuity, $\epsilon_{\max}$, and Pareto existence.
-/

open MeasureTheory Finset

public section

namespace Papers.arxiv_2509_07610

private lemma int_norm_pow_std (N : ℕ) [NeZero N] (W : ℝ) (p : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ p) (InformationTheory.complexGaussian1D 0 1) := by
  rw [← map_eval_faChannelMeasure N W 0]
  exact (integrable_map_measure (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ p).aestronglyMeasurable
    (measurable_pi_apply (0 : Fin N)).aemeasurable).mpr
    (integrable_norm_pow_eval_faChannelMeasure N W 0 p)

private lemma int_diodeDC_std (N : ℕ) [NeZero N] (W k₀ k₂ k₄ Rₛ ρ δ : ℝ) {M : ℕ} (x : Fin M → ℂ) :
    Integrable (fun z : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ z x)
      (InformationTheory.complexGaussian1D 0 1) := by
  have := InformationTheory.isProbabilityMeasure_complexGaussian1D 0 1
  rw [show (fun z : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ z x) = fun z ↦ k₀ +
      (k₂ * Rₛ * (1 - ρ) * constellationAvgPower x) * ‖z‖ ^ 2 + ((3 / 4 : ℝ) * k₄ * Rₛ ^ 2 *
        (1 - ρ) ^ 2 * constellationFourthMoment x * Real.exp (-(2 / 3 : ℝ) * δ)) * ‖z‖ ^ 4
      from funext fun z ↦ by rw [diodeDC_def]; ring]
  exact ((integrable_const k₀).add ((int_norm_pow_std N W 2).const_mul _)).add
    ((int_norm_pow_std N W 4).const_mul _)

private lemma fixedPort_fa_moments {N : ℕ} (W : ℝ) (f : Fin N) :
    IsProbabilityMeasure ((faChannelMeasure N W).map (fun h ↦ h f)) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ((faChannelMeasure N W).map (fun h ↦ h f)) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ((faChannelMeasure N W).map (fun h ↦ h f)) := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos f)⟩
  have : IsProbabilityMeasure (faChannelMeasure N W) := by rw [faChannelMeasure_def]; infer_instance
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_pi_apply f).aemeasurable).mpr
    inferInstance, ?_, ?_⟩ <;> rw [map_eval_faChannelMeasure N W f]
  exacts [int_norm_pow_std N W 2, int_norm_pow_std N W 4]

private lemma bestPort_fa_moments (N : ℕ) (W : ℝ) :
    IsProbabilityMeasure ((faChannelMeasure N W).map bestPortChannel) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ((faChannelMeasure N W).map bestPortChannel) ∧
      Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ((faChannelMeasure N W).map bestPortChannel) := by
  have : IsProbabilityMeasure (faChannelMeasure N W) := by rw [faChannelMeasure_def]; infer_instance
  have hm : AEMeasurable (bestPortChannel (N := N)) (faChannelMeasure N W) :=
    (measurable_bestPortChannel N).aemeasurable
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance,
    (integrable_map_measure (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
      hm).mpr (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2),
    (integrable_map_measure (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 4).aestronglyMeasurable
      hm).mpr (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 4)⟩

private lemma stronglyMeasurable_dimiUnscaled {M : ℕ} (ρ N₀ : ℝ) (x : Fin M → ℂ)
    (μN : Measure ℂ) [SFinite μN] :
    StronglyMeasurable (fun h : ℂ ↦ dimiInstantaneousUnscaled ρ N₀ h x μN) := by
  simp only [dimiInstantaneousUnscaled_def]
  refine stronglyMeasurable_const.sub (StronglyMeasurable.const_mul
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (Continuous.logb (by fun_prop)
      (fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩)) :
      Continuous fun p : ℂ × ℂ ↦ Real.logb 2 (∑ i : Fin M, Real.exp
        (-((‖(Real.sqrt ρ : ℂ) * p.1 * x k + p.2 - (Real.sqrt ρ : ℂ) * p.1 * x i‖ ^ 2 -
          ‖p.2‖ ^ 2) / (2 * N₀))))).stronglyMeasurable.integral_prod_right') _)

private lemma continuousAt_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) {x₀ : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Random-Port vs. Fixed-Port & Best-Port RE-Region Comparisons -/

/-- **Random-port vs. fixed-port closed-form RE equality (`System_model.tex:144-153`)**. -/
theorem randomPort_re_region_eq_fixedPort_faChannel {N M : ℕ} [NeZero N] (W : ℝ) (f : Fin N)
    (k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ) (x : Fin M → ℂ) :
    rateEnergyRegion (closedFormRateBoundUnscaled ρ N₀ (∫ h : Fin N → ℂ,
          ∫ n : Fin N, ‖h n‖ ^ 2 ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, ∫ n : Fin N, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h n) x
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) =
      rateEnergyRegion (closedFormRateBoundUnscaled ρ N₀
          (∫ h : Fin N → ℂ, ‖h f‖ ^ 2 ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h f) x ∂(faChannelMeasure N W)) := by
  rw [integral_randomPort_eq_fixedPort_faChannel N W f _ (int_norm_pow_std N W 2),
    integral_randomPort_eq_fixedPort_faChannel N W f _ (int_diodeDC_std N W k₀ k₂ k₄ Rₛ ρ δ x)]

/-- **Best-port vs. random-port closed-form RE-region domination (`System_model.tex:15, 153`)**. -/
theorem bestPort_re_region_superset_randomPort_faChannel {N M : ℕ} [NeZero N] (W : ℝ)
    {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ) :
    rateEnergyRegion (closedFormRateBoundUnscaled ρ N₀ (∫ h : Fin N → ℂ,
          ∫ n : Fin N, ‖h n‖ ^ 2 ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, ∫ n : Fin N, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h n) x
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) ⊆
      rateEnergyRegion (closedFormRateBoundUnscaled ρ N₀
          (∫ h : Fin N → ℂ, bestPortGain h ^ 2 ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ (bestPortGain h : ℂ) x
          ∂(faChannelMeasure N W)) := by
  rw [randomPort_re_region_eq_fixedPort_faChannel W 0 k₀ k₂ k₄ Rₛ ρ N₀ δ x]
  exact bestPort_re_region_superset_faChannel W 0 hk₂ hk₄ hRₛ hρ₀ hρ₁ hN₀ x

/-- **Random-port vs. fixed-port `swiptRERegion` equality (`System_model.tex:144-153`)**. -/
theorem randomPort_exact_re_region_eq_fixedPort_faChannel {N M : ℕ} [NeZero N] (W : ℝ) (f : Fin N)
    {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hρ₀ : 0 ≤ ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) :
    rateEnergyRegion (∫ h : Fin N → ℂ, ∫ n : Fin N,
          dimiInstantaneousUnscaled ρ N₀ (h n) x (InformationTheory.complexGaussian1D 0 (2 * N₀))
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W))
        (∫ h : Fin N → ℂ, ∫ n : Fin N, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h n) x
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) =
      swiptRERegion ((faChannelMeasure N W).map (fun h ↦ h f))
        (InformationTheory.complexGaussian1D 0 (2 * N₀)) k₀ k₂ k₄ Rₛ ρ N₀ δ x := by
  have := InformationTheory.isProbabilityMeasure_complexGaussian1D 0 1
  have := InformationTheory.isProbabilityMeasure_complexGaussian1D 0 (2 * N₀)
  have hdimi : Integrable (fun z : ℂ ↦ dimiInstantaneousUnscaled ρ N₀ z x
      (InformationTheory.complexGaussian1D 0 (2 * N₀))) (InformationTheory.complexGaussian1D 0 1) :=
    (integrable_const (Real.logb 2 (M : ℝ))).mono'
      (stronglyMeasurable_dimiUnscaled ρ N₀ x _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (dimiInstantaneousUnscaled_nonneg_complexGaussian hρ₀ hN₀ z x)]
        exact dimiInstantaneousUnscaled_le_logb_card ρ N₀ z x _)
  have hm : AEMeasurable (fun h : Fin N → ℂ ↦ h f) (faChannelMeasure N W) :=
    (measurable_pi_apply f).aemeasurable
  rw [integral_randomPort_eq_fixedPort_faChannel N W f _ hdimi,
    integral_randomPort_eq_fixedPort_faChannel N W f _ (int_diodeDC_std N W k₀ k₂ k₄ Rₛ ρ δ x)]
  exact congr_arg₂ rateEnergyRegion
    (integral_map hm (by rw [map_eval_faChannelMeasure N W f]; exact hdimi.1)).symm
    (integral_map hm (by
      rw [map_eval_faChannelMeasure N W f]; exact (int_diodeDC_std N W k₀ k₂ k₄ Rₛ ρ δ x).1)).symm

/-- **Best-port vs. random-port exact `swiptRERegion` domination (`System_model.tex:15, 153`)**. -/
theorem bestPort_exact_re_region_superset_randomPort_faChannel {N M : ℕ} [NeZero N] (W : ℝ)
    (hM : 0 < M) {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ) :
    rateEnergyRegion (∫ h : Fin N → ℂ, ∫ n : Fin N,
          dimiInstantaneousUnscaled ρ N₀ (h n) x (InformationTheory.complexGaussian1D 0 (2 * N₀))
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W))
        (∫ h : Fin N → ℂ, ∫ n : Fin N, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h n) x
          ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) ⊆
      swiptRERegion ((faChannelMeasure N W).map bestPortChannel)
        (InformationTheory.complexGaussian1D 0 (2 * N₀)) k₀ k₂ k₄ Rₛ ρ N₀ δ x := by
  rw [randomPort_exact_re_region_eq_fixedPort_faChannel W 0 hρ₀ hN₀ x]
  exact bestPort_exact_re_region_superset_faChannel W 0 hM hk₂ hk₄ hRₛ hρ₀ hρ₁ hN₀ x

/-! ### Averaged Diode DC Current, AQAM vs. APSK & Closed-Form SNR Trends -/

/-- Channel-averaged nonlinear diode DC output $\mathbb{E}_{h}\{i_{\mathrm{DC}}(h)\}$. -/
@[expose] noncomputable def avgDiodeDC (μH : Measure ℂ) (k₀ k₂ k₄ Rₛ ρ : ℝ) {M : ℕ} (δ : ℝ)
    (x : Fin M → ℂ) : ℝ := ∫ h : ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ h x ∂μH

theorem avgDiodeDC_def (μH : Measure ℂ) (k₀ k₂ k₄ Rₛ ρ : ℝ) {M : ℕ} (δ : ℝ) (x : Fin M → ℂ) :
    avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ x = ∫ h : ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ h x ∂μH := rfl

/-- Moment decomposition of `avgDiodeDC` under finite second and fourth channel moments. -/
theorem avgDiodeDC_eq (μH : Measure ℂ) [IsFiniteMeasure μH] (k₀ k₂ k₄ Rₛ ρ : ℝ) {M : ℕ} (δ : ℝ)
    (x : Fin M → ℂ) (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) :
    avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ x = k₀ * μH.real Set.univ +
      k₂ * Rₛ * (1 - ρ) * constellationAvgPower x * (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) +
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * constellationFourthMoment x *
        Real.exp (-(2 / 3 : ℝ) * δ) * (∫ h : ℂ, ‖h‖ ^ 4 ∂μH) := by
  let c₂ := k₂ * Rₛ * (1 - ρ) * constellationAvgPower x
  let c₄ := (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * constellationFourthMoment x *
    Real.exp (-(2 / 3 : ℝ) * δ)
  rw [avgDiodeDC_def, show (fun h : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ h x) = fun h ↦
      (k₀ + c₂ * ‖h‖ ^ 2) + c₄ * ‖h‖ ^ 4 from funext fun h ↦ by rw [diodeDC_def]; ring,
    integral_add (f := fun h : ℂ ↦ k₀ + c₂ * ‖h‖ ^ 2) (g := fun h : ℂ ↦ c₄ * ‖h‖ ^ 4)
      ((integrable_const k₀).add (h2.const_mul c₂)) (h4.const_mul c₄),
    integral_add (f := fun _ : ℂ ↦ k₀) (g := fun h : ℂ ↦ c₂ * ‖h‖ ^ 2)
      (integrable_const k₀) (h2.const_mul c₂),
    integral_const, smul_eq_mul, integral_const_mul, integral_const_mul]
  dsimp only [c₂, c₄]; ring

/-- **Averaged AQAM superiority over APSK (`System_model.tex:153`)** under finite channel moments
with `0 < ∫ ‖h‖ ^ 4 ∂μH`. -/
theorem avgDiodeDC_apsk_lt_of_nonconstantModulus {M : ℕ} (hM : 0 < M)
    {k₀ k₂ k₄ Rₛ ρ δ : ℝ} (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1) (μH : Measure ℂ)
    [IsProbabilityMeasure μH] (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) (h4_pos : 0 < ∫ h : ℂ, ‖h‖ ^ 4 ∂μH)
    {x_apsk x_aqam : Fin M → ℂ} (hapsk : ∀ k : Fin M, ‖x_apsk k‖ = 1)
    (haqam_pow : constellationAvgPower x_aqam = 1) (haqam_nc : ∃ k : Fin M, ‖x_aqam k‖ ≠ 1) :
    avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ x_apsk < avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ x_aqam := by
  obtain ⟨hp, h4a, _⟩ := constantModulus_moments hM hapsk
  have h4q := one_lt_constellationFourthMoment_of_unitPower hM haqam_pow haqam_nc
  rw [avgDiodeDC_eq μH k₀ k₂ k₄ Rₛ ρ δ x_apsk h2 h4,
    avgDiodeDC_eq μH k₀ k₂ k₄ Rₛ ρ δ x_aqam h2 h4, hp, h4a, haqam_pow]
  have := sq_pos_of_ne_zero hRₛ; have := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ))
  have hc : 0 < (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
      Real.exp (-(2 / 3 : ℝ) * δ) * (∫ h : ℂ, ‖h‖ ^ 4 ∂μH) := by positivity
  nlinarith

/-- Averaged AQAM superiority over APSK under fixed-port selection on `faChannelMeasure N W`. -/
theorem avgDiodeDC_apsk_lt_faChannel_fixedPort {N M : ℕ} (W : ℝ) (f : Fin N) (hM : 0 < M)
    {k₀ k₂ k₄ Rₛ ρ δ : ℝ} (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1)
    {x_apsk x_aqam : Fin M → ℂ} (hapsk : ∀ k : Fin M, ‖x_apsk k‖ = 1)
    (haqam_pow : constellationAvgPower x_aqam = 1) (haqam_nc : ∃ k : Fin M, ‖x_aqam k‖ ≠ 1) :
    avgDiodeDC ((faChannelMeasure N W).map (fun h ↦ h f)) k₀ k₂ k₄ Rₛ ρ δ x_apsk <
      avgDiodeDC ((faChannelMeasure N W).map (fun h ↦ h f)) k₀ k₂ k₄ Rₛ ρ δ x_aqam := by
  obtain ⟨_, h2, h4⟩ := fixedPort_fa_moments W f
  have h4_eq : ∫ z : ℂ, ‖z‖ ^ 4 ∂((faChannelMeasure N W).map (fun h ↦ h f)) = 2 := by
    rw [integral_map (measurable_pi_apply f).aemeasurable
        (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 4).aestronglyMeasurable,
      integral_norm_pow_four_eval_faChannelMeasure N W f]
  exact avgDiodeDC_apsk_lt_of_nonconstantModulus hM hk₄ hRₛ hρ _ h2 h4 (by linarith) hapsk
    haqam_pow haqam_nc

/-- Averaged AQAM superiority over APSK under best-port selection on `faChannelMeasure N W`. -/
theorem avgDiodeDC_apsk_lt_faChannel_bestPort {N M : ℕ} [NeZero N] (W : ℝ) (hM : 0 < M)
    {k₀ k₂ k₄ Rₛ ρ δ : ℝ} (hk₄ : 0 < k₄) (hRₛ : Rₛ ≠ 0) (hρ : ρ ≠ 1)
    {x_apsk x_aqam : Fin M → ℂ} (hapsk : ∀ k : Fin M, ‖x_apsk k‖ = 1)
    (haqam_pow : constellationAvgPower x_aqam = 1) (haqam_nc : ∃ k : Fin M, ‖x_aqam k‖ ≠ 1) :
    avgDiodeDC ((faChannelMeasure N W).map bestPortChannel) k₀ k₂ k₄ Rₛ ρ δ x_apsk <
      avgDiodeDC ((faChannelMeasure N W).map bestPortChannel) k₀ k₂ k₄ Rₛ ρ δ x_aqam := by
  obtain ⟨_, h2, h4⟩ := bestPort_fa_moments N W
  have h4_ge : (2 : ℝ) ≤ ∫ z : ℂ, ‖z‖ ^ 4 ∂((faChannelMeasure N W).map bestPortChannel) := by
    rw [integral_map (measurable_bestPortChannel N).aemeasurable
        (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 4).aestronglyMeasurable,
      ← integral_norm_pow_four_eval_faChannelMeasure N W 0]
    exact integral_mono (integrable_norm_pow_eval_faChannelMeasure N W 0 4)
      (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 4)
      fun h ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_bestPortChannel h 0) 4
  exact avgDiodeDC_apsk_lt_of_nonconstantModulus hM hk₄ hRₛ hρ _ h2 h4 (by linarith) hapsk
    haqam_pow haqam_nc

private lemma closedFormRateBoundUnscaled_mono_coeff {M : ℕ} {ρ₁ ρ₂ N₀₁ N₀₂ s₁ s₂ : ℝ}
    (hc : (ρ₁ * s₁) / (2 * N₀₁) ≤ (ρ₂ * s₂) / (2 * N₀₂)) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ₁ N₀₁ s₁ x ≤ closedFormRateBoundUnscaled ρ₂ N₀₂ s₂ x := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp [closedFormRateBoundUnscaled_def]
  · rw [closedFormRateBoundUnscaled_def, closedFormRateBoundUnscaled_def]
    have hsum : (1 / (M : ℝ)) * ∑ k : Fin M, Real.logb 2 (∑ i : Fin M, Real.exp
          (-((ρ₂ * s₂ * ‖x k - x i‖ ^ 2) / (2 * N₀₂)))) ≤ (1 / (M : ℝ)) * ∑ k : Fin M,
          Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ₁ * s₁ * ‖x k - x i‖ ^ 2) / (2 * N₀₁)))) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (Real.logb_le_logb (b := 2)
        (by norm_num) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩)).mpr
        (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_)) (by positivity)
      have := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x k - x i‖)
      linarith [show (ρ₁ * s₁ * ‖x k - x i‖ ^ 2) / (2 * N₀₁) = (ρ₁ * s₁) / (2 * N₀₁) *
        ‖x k - x i‖ ^ 2 by ring, show (ρ₂ * s₂ * ‖x k - x i‖ ^ 2) / (2 * N₀₂) =
        (ρ₂ * s₂) / (2 * N₀₂) * ‖x k - x i‖ ^ 2 by ring]
    linarith

/-- Monotonicity of `closedFormRateBoundUnscaled` in $\rho$ (`System_model.tex:119, 165`). -/
theorem closedFormRateBoundUnscaled_mono_rho {M : ℕ} {ρ₁ ρ₂ N₀ avgChannelSq : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hN₀ : 0 < N₀) (hS : 0 ≤ avgChannelSq) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ₁ N₀ avgChannelSq x ≤
      closedFormRateBoundUnscaled ρ₂ N₀ avgChannelSq x :=
  closedFormRateBoundUnscaled_mono_coeff
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hS) (by linarith)) x

/-- Antitonicity of `closedFormRateBoundUnscaled` in $N_0$ (`System_model.tex:119`). -/
theorem closedFormRateBoundUnscaled_anti_noise {M : ℕ} {ρ N₀₁ N₀₂ avgChannelSq : ℝ}
    (hρ : 0 ≤ ρ) (hN₀₁ : 0 < N₀₁) (hN₀ : N₀₁ ≤ N₀₂) (hS : 0 ≤ avgChannelSq) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ N₀₂ avgChannelSq x ≤
      closedFormRateBoundUnscaled ρ N₀₁ avgChannelSq x :=
  closedFormRateBoundUnscaled_mono_coeff
    (div_le_div_of_nonneg_left (mul_nonneg hρ hS) (by linarith) (by linarith)) x

/-! ### Compactness of $\mathcal{P}_1^S$ & $\mathcal{P}_2^S(\epsilon)$ & Continuity -/

/-- Continuity of the polar constellation map `(δ, r, θ) ↦ (r_k e^{jθ_k})_k`. -/
theorem continuous_polarConstellation {M : ℕ} :
    Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦ polarConstellation u.2.1 u.2.2) := by
  refine continuous_pi fun k ↦ ?_; simp only [polarConstellation_apply, polarPoint_def]; fun_prop

/-- **Compactness of $\mathcal{P}_1^S$ (`Eq. (5)`)**: `feasibleSetP1 M paprMax` is compact. -/
theorem isCompact_feasibleSetP1 {M : ℕ} (paprMax : ℝ) : IsCompact (feasibleSetP1 M paprMax) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact (show feasibleSetP1 0 paprMax = ∅ by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hu ↦ Fin.elim0 hu.phase_attains_max.choose) ▸ isCompact_empty
  · let B : Set (ℝ × (Fin M → ℝ) × (Fin M → ℝ)) := Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ
      (Set.univ.pi (fun _ : Fin M ↦ Set.Icc (0 : ℝ) (Real.sqrt M)) ×ˢ
        Set.univ.pi (fun _ : Fin M ↦ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)))
    have hB : IsCompact B := isCompact_Icc.prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    have hsub : feasibleSetP1 M paprMax ⊆ B := fun ⟨δ, r, θ⟩ hu ↦ by
      have hsum : ∑ j : Fin M, (r j) ^ 2 = (M : ℝ) := by
        have hp := hu.unit_avg_power
        rw [constellationAvgPower_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hM.ne')] at hp
        simpa [polarConstellation_apply, norm_polarPoint_of_nonneg (hu.amp_nonneg _)] using hp
      exact ⟨⟨hu.delta_nonneg, hu.delta_le_half_pi⟩, ⟨fun k _ ↦ ⟨hu.amp_nonneg k,
        Real.le_sqrt_of_sq_le (hsum ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j))
          (Finset.mem_univ k))⟩, fun k _ ↦ ⟨by linarith [(hu.phase_bounds k).1,
            hu.delta_le_half_pi], le_trans (hu.phase_bounds k).2 hu.delta_le_half_pi⟩⟩⟩
    have hc := continuous_polarConstellation (M := M)
    have hpow_c : Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦ constellationAvgPower
        (polarConstellation u.2.1 u.2.2)) := by simp only [constellationAvgPower_def]; fun_prop
    have hmem : ∀ u : ℝ × (Fin M → ℝ) × (Fin M → ℝ),
        u ∈ feasibleSetP1 M paprMax ↔ IsFeasibleP1 M paprMax u.1 u.2.1 u.2.2 := fun _ ↦ Iff.rfl
    refine IsCompact.of_isClosed_subset hB ?_ hsub
    rw [show feasibleSetP1 M paprMax = (⋂ k : Fin M, {u | 0 ≤ u.2.1 k}) ∩
        ({u | 0 ≤ u.1} ∩ {u | u.1 ≤ Real.pi / 2}) ∩ ((⋂ k : Fin M, {u | -u.1 ≤ u.2.2 k}) ∩
        (⋂ k : Fin M, {u | u.2.2 k ≤ u.1})) ∩ ((⋃ k : Fin M, {u | u.2.2 k = u.1}) ∩
        (⋃ k : Fin M, {u | u.2.2 k = -u.1})) ∩ ({u | constellationAvgPower
        (polarConstellation u.2.1 u.2.2) = 1} ∩ (⋂ k : Fin M, {u | (u.2.1 k) ^ 2 ≤ paprMax}))
        from by
      ext ⟨δ, r, θ⟩; rw [hmem]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      refine ⟨fun h ↦ ⟨⟨⟨⟨h.amp_nonneg, h.delta_nonneg, h.delta_le_half_pi⟩, fun k ↦
        (h.phase_bounds k).1, fun k ↦ (h.phase_bounds k).2⟩, h.phase_attains_max,
        h.phase_attains_min⟩, h.unit_avg_power, fun k ↦ ?_⟩, fun ⟨⟨⟨⟨hr, h0, hπ⟩, hl, hu⟩,
          hx, hn⟩, hp, hpa⟩ ↦ ⟨hr, h0, hπ, fun k ↦ ⟨hl k, hu k⟩, hx, hn, hp, ?_⟩⟩
      · have hs := h.papr_le
        rw [constellationPAPR_eq_max_of_unitPower hM h.unit_avg_power, Finset.sup'_le_iff] at hs
        simpa [polarConstellation_apply, norm_polarPoint_of_nonneg (h.amp_nonneg k)] using
          hs k (Finset.mem_univ k)
      · rw [constellationPAPR_eq_max_of_unitPower hM hp, Finset.sup'_le_iff]
        intro k _; simpa [polarConstellation_apply, norm_polarPoint_of_nonneg (hr k)] using hpa k]
    exact ((((isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst
        continuous_const))).inter ((isClosed_iInter fun k ↦ isClosed_le continuous_fst.neg
        (by fun_prop)).inter (isClosed_iInter fun k ↦ isClosed_le (by fun_prop)
        continuous_fst))).inter ((isClosed_iUnion_of_finite fun k ↦ isClosed_eq (by fun_prop)
        continuous_fst).inter (isClosed_iUnion_of_finite fun k ↦ isClosed_eq (by fun_prop)
        continuous_fst.neg))).inter ((isClosed_eq hpow_c continuous_const).inter
        (isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const))

/-- Continuity of `avgDiodeDC` in the polar variables `(δ, r, θ)`. -/
theorem continuous_avgDiodeDC_polar {M : ℕ} (k₀ k₂ k₄ Rₛ ρ : ℝ) (μH : Measure ℂ)
    [IsFiniteMeasure μH] (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) :
    Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ u.1 (polarConstellation u.2.1 u.2.2)) := by
  have hc := continuous_polarConstellation (M := M)
  rw [show (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦ avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ u.1
      (polarConstellation u.2.1 u.2.2)) = fun u ↦ k₀ * μH.real Set.univ + k₂ * Rₛ * (1 - ρ) *
        constellationAvgPower (polarConstellation u.2.1 u.2.2) * (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) +
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * constellationFourthMoment
        (polarConstellation u.2.1 u.2.2) * Real.exp (-(2 / 3 : ℝ) * u.1) *
        (∫ h : ℂ, ‖h‖ ^ 4 ∂μH) from funext fun u ↦ avgDiodeDC_eq μH k₀ k₂ k₄ Rₛ ρ u.1 _ h2 h4]
  simp only [constellationAvgPower_def, constellationFourthMoment_def]; fun_prop

/-- Continuity of `closedFormRateBoundUnscaled` in `(δ, r, θ)`. -/
theorem continuous_closedFormRateBoundUnscaled_polar {M : ℕ} (ρ N₀ avgChannelSq : ℝ) :
    Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      closedFormRateBoundUnscaled ρ N₀ avgChannelSq (polarConstellation u.2.1 u.2.2)) := by
  have hc := continuous_polarConstellation (M := M)
  simp only [closedFormRateBoundUnscaled_def, continuous_iff_continuousAt]
  exact fun _ ↦ continuousAt_const.sub (continuousAt_const.mul (continuousAt_sum_finset Finset.univ
    _ fun k _ ↦ (Continuous.logb (by fun_prop) fun _ ↦ ne_of_gt
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨k, Finset.mem_univ k⟩)).continuousAt))

/-- Continuity of `closedFormRateBound` in `(δ, r, θ)`. -/
theorem continuous_closedFormRateBound_polar {M : ℕ} (ρ N₀ avgChannelSq : ℝ) :
    Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      closedFormRateBound ρ N₀ avgChannelSq (polarConstellation u.2.1 u.2.2)) := by
  simpa only [closedFormRateBound_def] using
    continuous_closedFormRateBoundUnscaled_polar (M := M) ρ (ρ * N₀) avgChannelSq

/-- **Continuity of exact average DIMI in `(δ, r, θ)`** via two-stage dominated convergence. -/
theorem continuous_avgDimiUnscaled_polar {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ)
    (hN₀ : 0 < N₀) (μN μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hnoise : IsZeroMeanComplexNoise μN) (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) :
    Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      ∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h (polarConstellation u.2.1 u.2.2) μN ∂μH) := by
  have := hnoise.isProb; have hη : Integrable (fun η : ℂ ↦ ‖η‖) μN := hnoise.integrable_id.norm
  rw [continuous_iff_continuousAt]; intro u₀
  let R₀ : ℝ := 1 + ∑ j : Fin M, |u₀.2.1 j|
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hball : ∀ u ∈ Metric.ball u₀ 1, ∀ k i : Fin M,
      ‖polarConstellation u.2.1 u.2.2 k - polarConstellation u.2.1 u.2.2 i‖ ≤ 2 * R₀ := by
    intro u hu k i
    have hr : dist u.2.1 u₀.2.1 < 1 := (le_max_left _ _).trans_lt
      ((le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using Metric.mem_ball.mp hu))
    have hn : ∀ j : Fin M, ‖polarConstellation u.2.1 u.2.2 j‖ ≤ R₀ := fun j ↦ by
      have := Real.dist_eq (u.2.1 j) (u₀.2.1 j) ▸ lt_of_le_of_lt (dist_le_pi_dist _ _ j) hr
      have := abs_sub_abs_le_abs_sub (u.2.1 j) (u₀.2.1 j); have := Finset.single_le_sum
        (f := fun m : Fin M ↦ |u₀.2.1 m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      rw [polarConstellation_apply, norm_polarPoint]; dsimp only [R₀]; linarith
    exact le_trans (norm_sub_le _ _) (by linarith [hn k, hn i])
  let g : Fin M → (ℝ × (Fin M → ℝ) × (Fin M → ℝ)) → ℂ → ℂ → ℝ := fun k u h η ↦ Real.logb 2
    (∑ i : Fin M, Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * polarConstellation u.2.1 u.2.2 k + η -
      (Real.sqrt ρ : ℂ) * h * polarConstellation u.2.1 u.2.2 i‖ ^ 2 - ‖η‖ ^ 2) / (2 * N₀))))
  let c : ℝ := Real.sqrt ρ * ((M : ℝ) * (2 * R₀)) / (N₀ * Real.log 2)
  have hc := continuous_polarConstellation (M := M)
  have hg_bd : ∀ k h, ∀ u ∈ Metric.ball u₀ 1, ∀ η : ℂ,
      ‖g k u h η‖ ≤ Real.logb 2 (M : ℝ) + (‖h‖ * c) * ‖η‖ := fun k h u hu η ↦ by
    obtain ⟨h0, h1⟩ := dimiNoiseIntegrand_bounds hM hρ hN₀ h (polarConstellation u.2.1 u.2.2) k η
    rw [Real.norm_of_nonneg h0]
    have hD : ∑ i : Fin M, ‖polarConstellation u.2.1 u.2.2 k - polarConstellation u.2.1 u.2.2 i‖
        ≤ (M : ℝ) * (2 * R₀) := (Finset.sum_le_sum fun i _ ↦ hball u hu k i).trans_eq (by simp)
    have hdiv : ‖h‖ * Real.sqrt ρ * (∑ i : Fin M, ‖polarConstellation u.2.1 u.2.2 k -
        polarConstellation u.2.1 u.2.2 i‖) / (N₀ * Real.log 2) ≤ ‖h‖ * c := by
      have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      rw [show ‖h‖ * c = ‖h‖ * Real.sqrt ρ * ((M : ℝ) * (2 * R₀)) / (N₀ * Real.log 2) by
        dsimp only [c]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD
        (mul_nonneg (norm_nonneg h) (Real.sqrt_nonneg ρ))) (mul_nonneg hN₀.le hlog.le)
    linarith [mul_le_mul_of_nonneg_right hdiv (norm_nonneg η)]
  have hinner : ∀ k h, ContinuousAt (fun u ↦ ∫ η : ℂ, g k u h η ∂μN) u₀ := fun k h ↦
    continuousAt_of_dominated (Filter.Eventually.of_forall fun u ↦ (Continuous.logb (by fun_prop)
      fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        ⟨k, Finset.mem_univ k⟩)).aestronglyMeasurable)
      (Filter.Eventually.mono (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
        Filter.Eventually.of_forall fun η ↦ hg_bd k h u hu η)
      ((integrable_const _).add (hη.const_mul _)) (Filter.Eventually.of_forall fun η ↦
        (Continuous.logb (by fun_prop) fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦
          Real.exp_pos _) ⟨k, Finset.mem_univ k⟩)).continuousAt)
  let C₀ : ℝ := c * ∫ η : ℂ, ‖η‖ ∂μN
  have hC₀ : 0 ≤ C₀ := mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (mul_nonneg hN₀.le (Real.log_pos (by norm_num)).le)) (integral_nonneg fun _ ↦ norm_nonneg _)
  let boundH : ℂ → ℝ := fun h ↦ Real.logb 2 (M : ℝ) + C₀ * (1 + ‖h‖ ^ 2)
  refine continuousAt_of_dominated (bound := boundH) (Filter.Eventually.of_forall fun u ↦
      (stronglyMeasurable_dimiUnscaled ρ N₀ _ μN).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
      Filter.Eventually.of_forall fun h ↦ ?_)
    ((integrable_const _).add (((integrable_const 1).add hH_int).const_mul C₀))
    (Filter.Eventually.of_forall fun h ↦ by
      simp only [dimiInstantaneousUnscaled_def]; exact continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_sum_finset Finset.univ _ fun k _ ↦ hinner k h)))
  · have hkd : ∀ k : Fin M, 0 ≤ ∫ η : ℂ, g k u h η ∂μN ∧
        ∫ η : ℂ, g k u h η ∂μN ≤ Real.logb 2 (M : ℝ) + C₀ * ‖h‖ := fun k ↦
      ⟨integral_nonneg fun η ↦ (dimiNoiseIntegrand_bounds hM hρ hN₀ h _ k η).1,
        (integral_mono (integrable_dimiNoiseIntegrand hM hρ hN₀ h _ k μN hnoise)
          ((integrable_const _).add (hη.const_mul _)) fun η ↦
            le_trans (le_abs_self _) (hg_bd k h u hu η)).trans_eq (by
          dsimp only [Pi.add_apply]; rw [integral_add (integrable_const _) (hη.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]; dsimp only [C₀]; ring)⟩
    have hB0 : 0 ≤ (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ, g k u h η ∂μN :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ (hkd k).1)
    have hB1 : (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ, g k u h η ∂μN ≤
        Real.logb 2 (M : ℝ) + C₀ * ‖h‖ := (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦
      (hkd k).2).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])) (by positivity)).trans_eq (by field_simp [(Nat.cast_ne_zero.mpr hM.ne')])
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (Nat.one_le_cast.mpr hM)
    have := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖h‖ - 1)] : ‖h‖ ≤ 1 + ‖h‖ ^ 2) hC₀
    have : 0 ≤ C₀ * (1 + ‖h‖ ^ 2) := mul_nonneg hC₀ (by positivity)
    change |Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ, g k u h η ∂μN| ≤ boundH h
    rw [abs_le]; exact ⟨by dsimp only [boundH]; linarith, by dsimp only [boundH]; linarith⟩

/-- **Compactness of $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`)** for continuous `avgCurrent`. -/
theorem isCompact_epsilonConstraintSetP2 {M : ℕ} (paprMax ε : ℝ)
    (objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ)
    (hcurr : Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      avgCurrent u.1 (polarConstellation u.2.1 u.2.2))) :
    IsCompact (epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent) := by
  refine PaperLib.Optimization.Multiobjective.isCompact_epsilonConstraintSet
    (isCompact_feasibleSetP1 paprMax) fun i hi ↦ ?_
  fin_cases i
  · exact absurd rfl hi
  · change ContinuousOn (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      -avgCurrent u.1 (polarConstellation u.2.1 u.2.2)) _
    exact (continuous_neg.comp hcurr).continuousOn

/-! ### $\epsilon_{\max}$ Threshold Characterization & Pareto-Optimal Existence (`Eq. (7)`) -/

/-- **Maximum harvested-current threshold $\epsilon_{\max}$ at $\delta = 0$
(`System_model.tex:113`)**: `avgDiodeDC` maximizes over $\mathcal{P}_1^S$ at `(0, r*, 0)`. -/
theorem exists_max_avgDiodeDC_feasibleP1 {M : ℕ} (hM : 2 ≤ M) {paprMax k₀ k₂ k₄ Rₛ ρ : ℝ}
    (hpapr : 1 ≤ paprMax) (hk₄ : 0 ≤ k₄) (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) :
    ∃ uMax ∈ feasibleSetP1 M paprMax, uMax.1 = 0 ∧ uMax.2.2 = 0 ∧
      IsMaxOn (fun u ↦ avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ u.1 (polarConstellation u.2.1 u.2.2))
        (feasibleSetP1 M paprMax) uMax := by
  have hMp : 0 < M := lt_of_lt_of_le (by norm_num) hM
  obtain ⟨r₀, θ₀, hfeas₀⟩ := exists_feasibleP1 hM hpapr le_rfl (by positivity)
  obtain ⟨u₀, hu₀, hmax₀⟩ := (isCompact_feasibleSetP1 paprMax).exists_isMaxOn ⟨(0, r₀, θ₀), hfeas₀⟩
    (continuous_avgDiodeDC_polar (M := M) k₀ k₂ k₄ Rₛ ρ μH h2 h4).continuousOn
  let uMax : ℝ × (Fin M → ℝ) × (Fin M → ℝ) := (0, u₀.2.1, 0)
  let x₀ := polarConstellation u₀.2.1 u₀.2.2; let xMax := polarConstellation uMax.2.1 uMax.2.2
  have hn : ∀ k : Fin M, ‖xMax k‖ = ‖x₀ k‖ := fun k ↦ by
    simp [xMax, x₀, uMax, polarConstellation_apply, norm_polarPoint]
  have ⟨hp, h4e, hpe⟩ : constellationAvgPower xMax = constellationAvgPower x₀ ∧
      constellationFourthMoment xMax = constellationFourthMoment x₀ ∧
      constellationPAPR xMax = constellationPAPR x₀ :=
    ⟨by simp [constellationAvgPower_def, hn], by simp [constellationFourthMoment_def, hn],
      by simp [constellationPAPR_def, constellationAvgPower_def, hn]⟩
  refine ⟨uMax, ⟨hu₀.amp_nonneg, le_rfl, by positivity, fun _ ↦ by dsimp only [uMax]; norm_num,
    ⟨⟨0, hMp⟩, rfl⟩, ⟨⟨0, hMp⟩, by dsimp only [uMax]; norm_num⟩,
    hp.trans hu₀.unit_avg_power, hpe ▸ hu₀.papr_le⟩, rfl, rfl, fun v hv ↦ le_trans (hmax₀ hv) ?_⟩
  dsimp only; rw [avgDiodeDC_eq μH k₀ k₂ k₄ Rₛ ρ u₀.1 _ h2 h4,
    avgDiodeDC_eq μH k₀ k₂ k₄ Rₛ ρ uMax.1 _ h2 h4]
  change _ ≤ _ + _ * constellationAvgPower xMax * _ + _ * constellationFourthMoment xMax * _ * _
  rw [hp, h4e]
  have := constellationFourthMoment_nonneg x₀
  have : 0 ≤ ∫ h : ℂ, ‖h‖ ^ 4 ∂μH := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  have hc : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 *
      constellationFourthMoment x₀ * (∫ h : ℂ, ‖h‖ ^ 4 ∂μH) := by positivity
  nlinarith [Real.exp_le_exp.mpr (by dsimp [uMax]; linarith [hu₀.delta_nonneg] :
    -(2 / 3 : ℝ) * u₀.1 ≤ -(2 / 3 : ℝ) * uMax.1)]

/-- **Feasibility threshold equivalence (`System_model.tex:113`)**:
`epsilonConstraintSetP2` is nonempty iff `ε ≤ ε_max`. -/
theorem feasibleP2_iff_le_maxAvgDiodeDC {M : ℕ} (hM : 2 ≤ M) {paprMax k₀ k₂ k₄ Rₛ ρ ε : ℝ}
    (hpapr : 1 ≤ paprMax) (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ) (hρ : ρ ≤ 1)
    (μH : Measure ℂ) [IsProbabilityMeasure μH] (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) (objectiveRate : ℝ → (Fin M → ℂ) → ℝ) :
    (epsilonConstraintSetP2 M paprMax ε objectiveRate (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)).Nonempty ↔
      ε ≤ sSup { I : ℝ | ∃ δ : ℝ, ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ ∧
        I = avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ (polarConstellation r θ) } := by
  have hbdd := bddAbove_avgDiodeDC_feasibleP1 (lt_of_lt_of_le (by norm_num) hM) hk₂ hk₄ hRₛ hρ
    μH h2 h4 (k₀ := k₀) (paprMax := paprMax)
  refine ⟨fun ⟨_, hu⟩ ↦ eps_le_sup_of_feasibleP2 (mem_epsilonConstraintSetP2_iff.mp hu) hbdd,
    fun hε ↦ ?_⟩
  obtain ⟨uMax, huMax, _, _, hmax⟩ := exists_max_avgDiodeDC_feasibleP1 hM hpapr hk₄ μH h2 h4
    (k₀ := k₀) (k₂ := k₂) (Rₛ := Rₛ) (ρ := ρ)
  exact ⟨uMax, mem_epsilonConstraintSetP2_iff.mpr ⟨huMax, le_trans hε (csSup_le
    ⟨_, uMax.1, uMax.2.1, uMax.2.2, huMax, rfl⟩ fun _ ⟨δ, r, θ, hf, hI⟩ ↦
      hI ▸ isMaxOn_iff.mp hmax (δ, r, θ) hf)⟩⟩

/-- **Existence and weak Pareto efficiency for $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`)**. -/
theorem exists_optimal_weaklyEfficient_P2 {M : ℕ} (hM : 2 ≤ M) {paprMax k₀ k₂ k₄ Rₛ ρ ε : ℝ}
    (hpapr : 1 ≤ paprMax) (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ) (hρ : ρ ≤ 1)
    (μH : Measure ℂ) [IsProbabilityMeasure μH] (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) (objectiveRate : ℝ → (Fin M → ℂ) → ℝ)
    (hrate_cont : Continuous (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      objectiveRate u.1 (polarConstellation u.2.1 u.2.2)))
    (hε : ε ≤ sSup { I : ℝ | ∃ δ : ℝ, ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ ∧
      I = avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ (polarConstellation r θ) }) :
    ∃ uStar ∈ epsilonConstraintSetP2 M paprMax ε objectiveRate (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ),
      IsMaxOn (fun u ↦ objectiveRate u.1 (polarConstellation u.2.1 u.2.2))
        (epsilonConstraintSetP2 M paprMax ε objectiveRate (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar ∧
      Multiobjective.IsWeaklyEfficient (feasibleSetP1 M paprMax)
        (reMinObjective M objectiveRate (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar := by
  have hK := isCompact_epsilonConstraintSetP2 paprMax ε objectiveRate _
    (continuous_avgDiodeDC_polar k₀ k₂ k₄ Rₛ ρ μH h2 h4)
  have hne := (feasibleP2_iff_le_maxAvgDiodeDC hM hpapr hk₂ hk₄ hRₛ hρ μH h2 h4 objectiveRate).mpr
    hε
  obtain ⟨uStar, huStar, hmin⟩ :=
    PaperLib.Optimization.Multiobjective.exists_isMinOn_epsilonConstraintSet hK hne (by
    change ContinuousOn (fun u : ℝ × (Fin M → ℝ) × (Fin M → ℝ) ↦
      -objectiveRate u.1 (polarConstellation u.2.1 u.2.2)) _
    exact (continuous_neg.comp hrate_cont).continuousOn)
  exact ⟨uStar, huStar, fun u hu ↦ neg_le_neg_iff.mp (hmin hu),
    isWeaklyEfficient_of_isMinOn_epsilonConstraintSetP2 huStar hmin⟩

private lemma closedFormRateBoundUnscaled_nonneg {M : ℕ} (hM : 0 < M) {ρ N₀ avgChannelSq : ℝ}
    (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (hS : 0 ≤ avgChannelSq) (x : Fin M → ℂ) :
    0 ≤ closedFormRateBoundUnscaled ρ N₀ avgChannelSq x := by
  rw [closedFormRateBoundUnscaled_def]; have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs : ∀ k : Fin M, Real.logb 2 (∑ i : Fin M, Real.exp
      (-((ρ * avgChannelSq * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤ Real.logb 2 (M : ℝ) := fun k ↦
    (Real.logb_le_logb (b := 2) (by norm_num) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨k, Finset.mem_univ k⟩) hMp).mpr ((Finset.sum_le_sum fun i _ ↦ Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))).trans_eq (by simp))
  have ha : (1 / (M : ℝ)) * ∑ k : Fin M, Real.logb 2 (∑ i : Fin M, Real.exp
      (-((ρ * avgChannelSq * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤ Real.logb 2 (M : ℝ) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hs k) (by positivity)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMp.ne'])
  linarith

/-- **Existence and weak Pareto efficiency for $\mathcal{P}_2^S(\epsilon)$ with closed-form rate
objective (`Eq. (7)`)**. -/
theorem exists_optimal_weaklyEfficient_P2_closedForm {M : ℕ} (hM : 2 ≤ M)
    {paprMax k₀ k₂ k₄ Rₛ ρ N₀ avgChannelSq ε : ℝ} (hpapr : 1 ≤ paprMax) (hk₂ : 0 ≤ k₂)
    (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀)
    (hS : 0 ≤ avgChannelSq) (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH)
    (hε : ε ≤ sSup { I : ℝ | ∃ δ : ℝ, ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ ∧
      I = avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ (polarConstellation r θ) }) :
    let obj : ℝ → (Fin M → ℂ) → ℝ := fun _ x ↦ closedFormRateBoundUnscaled ρ N₀ avgChannelSq x
    ∃ uStar ∈ epsilonConstraintSetP2 M paprMax ε obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ),
      IsMaxOn (fun u ↦ obj u.1 (polarConstellation u.2.1 u.2.2))
        (epsilonConstraintSetP2 M paprMax ε obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar ∧
      Multiobjective.IsWeaklyEfficient (feasibleSetP1 M paprMax)
        (reMinObjective M obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar ∧
      0 ≤ closedFormRateBoundUnscaled ρ N₀ avgChannelSq (polarConstellation uStar.2.1 uStar.2.2) :=
  let ⟨uStar, hu, hm, hw⟩ := exists_optimal_weaklyEfficient_P2 hM hpapr hk₂ hk₄ hRₛ hρ₁ μH h2 h4
    _ (continuous_closedFormRateBoundUnscaled_polar ρ N₀ avgChannelSq) hε
  ⟨uStar, hu, hm, hw, closedFormRateBoundUnscaled_nonneg (lt_of_lt_of_le (by norm_num) hM)
    hρ₀ hN₀ hS _⟩

/-- **Existence and weak Pareto efficiency for $\mathcal{P}_2^S(\epsilon)$ with exact average
DIMI objective (`Eq. (5)` & `Eq. (7)`)**. -/
theorem exists_optimal_weaklyEfficient_P2_exactDIMI {M : ℕ} (hM : 2 ≤ M)
    {paprMax k₀ k₂ k₄ Rₛ ρ N₀ ε : ℝ} (hpapr : 1 ≤ paprMax) (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄)
    (hRₛ : 0 ≤ Rₛ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (μN μH : Measure ℂ)
    [IsProbabilityMeasure μH] (hnoise : IsZeroMeanComplexNoise μN)
    (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH)
    (hε : ε ≤ sSup { I : ℝ | ∃ δ : ℝ, ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ ∧
      I = avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ δ (polarConstellation r θ) }) :
    let obj : ℝ → (Fin M → ℂ) → ℝ := fun _ x ↦ ∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH
    ∃ uStar ∈ epsilonConstraintSetP2 M paprMax ε obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ),
      IsMaxOn (fun u ↦ obj u.1 (polarConstellation u.2.1 u.2.2))
        (epsilonConstraintSetP2 M paprMax ε obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar ∧
      Multiobjective.IsWeaklyEfficient (feasibleSetP1 M paprMax)
        (reMinObjective M obj (avgDiodeDC μH k₀ k₂ k₄ Rₛ ρ)) uStar :=
  exists_optimal_weaklyEfficient_P2 hM hpapr hk₂ hk₄ hRₛ hρ₁ μH h2 h4
    (fun _ x ↦ ∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH)
    (continuous_avgDimiUnscaled_polar (lt_of_lt_of_le (by norm_num) hM) hρ₀ hN₀ μN μH hnoise h2)
    hε

/-- **Concrete optimal-solution existence on best-port `faChannelMeasure N W`** (`M = 16`,
`paprMax = 15`, `ρ = 0.5`, `ε = 0`, `stdDiodeK2`, `stdDiodeK4`, `stdDiodeRs`). -/
theorem exists_optimal_weaklyEfficient_P2_faChannel_stdParams (N : ℕ) (W : ℝ)
    {k₀ N₀ : ℝ} (hk₀ : 0 ≤ k₀) (hN₀ : 0 < N₀) :
    let μH : Measure ℂ := (faChannelMeasure N W).map bestPortChannel
    let avgChannelSq : ℝ := ∫ z : ℂ, ‖z‖ ^ 2 ∂μH
    let obj : ℝ → (Fin 16 → ℂ) → ℝ :=
      fun _ x ↦ closedFormRateBoundUnscaled (1 / 2) N₀ avgChannelSq x
    ∃ uStar ∈ epsilonConstraintSetP2 16 15 0 obj
        (avgDiodeDC μH k₀ stdDiodeK2 stdDiodeK4 stdDiodeRs (1 / 2)),
      IsMaxOn (fun u ↦ obj u.1 (polarConstellation u.2.1 u.2.2))
        (epsilonConstraintSetP2 16 15 0 obj
          (avgDiodeDC μH k₀ stdDiodeK2 stdDiodeK4 stdDiodeRs (1 / 2))) uStar ∧
      Multiobjective.IsWeaklyEfficient (feasibleSetP1 16 15)
        (reMinObjective 16 obj (avgDiodeDC μH k₀ stdDiodeK2 stdDiodeK4 stdDiodeRs (1 / 2))) uStar ∧
      0 ≤ closedFormRateBoundUnscaled (1 / 2) N₀ avgChannelSq
        (polarConstellation uStar.2.1 uStar.2.2) := by
  dsimp only; obtain ⟨_, h2, h4⟩ := bestPort_fa_moments N W
  have hk₂ : 0 ≤ stdDiodeK2 := (by norm_num : (0 : ℝ) ≤ 0.0034)
  have hk₄ : 0 ≤ stdDiodeK4 := (by norm_num : (0 : ℝ) ≤ 0.3829)
  have hRₛ : 0 ≤ stdDiodeRs := (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨r₀, θ₀, hfeas₀⟩ := exists_feasibleP1 (M := 16) (by norm_num) (paprMax := 15)
    (by norm_num) (δ := 0) le_rfl (by positivity)
  have h0_le : 0 ≤ avgDiodeDC ((faChannelMeasure N W).map bestPortChannel) k₀ stdDiodeK2
      stdDiodeK4 stdDiodeRs (1 / 2) 0 (polarConstellation r₀ θ₀) := by
    refine integral_nonneg fun h ↦ ?_; rw [diodeDC_def]
    have := constellationAvgPower_nonneg (polarConstellation r₀ θ₀)
    have := constellationFourthMoment_nonneg (polarConstellation r₀ θ₀); positivity
  exact exists_optimal_weaklyEfficient_P2_closedForm (M := 16) (by norm_num) (by norm_num) hk₂ hk₄
    hRₛ (by norm_num) (by norm_num) hN₀ (integral_nonneg fun _ ↦ sq_nonneg _)
    ((faChannelMeasure N W).map bestPortChannel) h2 h4
    (le_trans h0_le (le_csSup (bddAbove_avgDiodeDC_feasibleP1 (M := 16) (by norm_num) hk₂ hk₄ hRₛ
      (by norm_num : (1 / 2 : ℝ) ≤ 1) ((faChannelMeasure N W).map bestPortChannel) h2 h4
      (k₀ := k₀) (paprMax := 15)) ⟨0, r₀, θ₀, hfeas₀, rfl⟩))

end Papers.arxiv_2509_07610
