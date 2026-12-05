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

public import Papers.arxiv_2509_07610.SystemModel
public import Papers.arxiv_2509_07610.ConstellationAndRectifier
public import Papers.arxiv_2509_07610.MutualInfoBound

/-!
# Rate-Energy Region & Asymmetric QAM $\epsilon$-Constraint Optimization

Formalizes Section III (`System_model.tex:31-166`) of Mehmood, Krikidis, and
Kraidy (`arXiv:2509.07610v1`):
- Rate-energy (RE) region `rateEnergyRegion` (`Eq. (4)`) and `swiptRERegion`, with downward closure,
  convexity, monotonicity, SNR parametrization of `closedFormRateBoundUnscaled`, and enlargement
  under best-port fluid-antenna selection compared to fixed-port selection (both for the closed-form
  upper bound and for exact `swiptRERegion`, including concrete `faChannelMeasure` instances).
- Dual-objective constellation shaping problem $\mathcal{P}_1^S$ (`Eq. (5)`),
  including equivalence of phase-range boundary attainment with `Finset.sup'`/`Finset.inf'`,
  necessary PAPR feasibility condition $1 \le \mathrm{PAPR}_{\max}$, constructive non-vacuity
  witnesses `exists_feasibleP1` for all $M \ge 2$, and finiteness (`BddAbove`) of the maximum
  achievable harvested DC current $\epsilon_{\max}$ (`System_model.tex:113`).
- Single-objective $\epsilon$-constraint reformulation $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`),
  feasibility-set antitonicity in $\epsilon$, the maximum harvested-current threshold
  $\epsilon \le \epsilon_{\max}$, equivalence with `epsilonConstraintSetP2`, and weak/strict Pareto
  optimality bridged to `Multiobjective.IsWeaklyEfficient` and `Multiobjective.IsEfficient`.

## Main declarations

- `rateEnergyRegion_downward_closed`, `convex_rateEnergyRegion`, `rateEnergyRegion_mono`:
  structural properties of the rate-energy region (`Eq. (4)`).
- `closedFormRateBoundUnscaled_mono_channelSq`, `closedFormRateBoundUnscaled_eq_avgFadingSNR`,
  `bestPort_re_region_superset`, `bestPort_re_region_superset_faChannel`,
  `bestPort_exact_re_region_superset`: SNR parametrization and RE-region enlargement under
  best-port fluid-antenna selection.
- `sup'_phase_eq_delta_of_feasibleP1`, `inf'_phase_eq_neg_delta_of_feasibleP1`,
  `one_le_paprMax_of_feasibleP1`, `exists_feasibleP1`, `bddAbove_avgDiodeDC_feasibleP1`:
  structural properties, non-vacuity, and finite harvested-current bound for $\mathcal{P}_1^S$
  (`Eq. (5)`).
- `feasibleP2_antitone_eps`, `eps_le_sup_of_feasibleP2`, `mem_epsilonConstraintSetP2_iff`,
  `epsConstraint_weak_pareto`, `epsConstraint_pareto_of_unique`,
  `isWeaklyEfficient_of_isMinOn_epsilonConstraintSetP2`,
  `isEfficient_of_unique_isMinOn_epsilonConstraintSetP2`: $\epsilon$-constraint problem
  $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`) and Pareto optimality.

## Source correspondence

- `Tex_files/System_model.tex`: Section III,
  Section IV, Eq. `(4)`, Eq. `(5)`, and Eq. `(7)`.

## Source notes

- None in Section III's problem formulations (`Eq. (4)`, `Eq. (5)`, `Eq. (7)`); the objective
  $\tilde{I}_{LB}(X;Y)$ in `Eq. (7)` is an analytical upper bound on average DIMI as proved in
  `MutualInfoBound.lean`.
-/

open MeasureTheory Finset

public section

namespace Papers.arxiv_2509_07610

/-! ### Rate-Energy Region (`Eq. (4)`) & Fluid-Antenna Port-Selection Domination -/

theorem rateEnergyRegion_downward_closed {avgRate avgCurrent : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ rateEnergyRegion avgRate avgCurrent) (hq₁ : q.1 ≤ p.1) (hq₂ : q.2 ≤ p.2) :
    q ∈ rateEnergyRegion avgRate avgCurrent :=
  ⟨le_trans hq₁ hp.1, le_trans hq₂ hp.2⟩

theorem convex_rateEnergyRegion (avgRate avgCurrent : ℝ) :
    Convex ℝ (rateEnergyRegion avgRate avgCurrent) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_rateEnergyRegion_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨?_, ?_⟩
  · calc
      a * p.1 + b * q.1 ≤ a * avgRate + b * avgRate :=
        add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
      _ = (a + b) * avgRate := by ring
      _ = avgRate := by rw [hab, one_mul]
  · calc
      a * p.2 + b * q.2 ≤ a * avgCurrent + b * avgCurrent :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
      _ = (a + b) * avgCurrent := by ring
      _ = avgCurrent := by rw [hab, one_mul]

theorem rateEnergyRegion_mono {r₁ r₂ i₁ i₂ : ℝ} (hr : r₁ ≤ r₂) (hi : i₁ ≤ i₂) :
    rateEnergyRegion r₁ i₁ ⊆ rateEnergyRegion r₂ i₂ :=
  fun _ hp ↦ ⟨le_trans hp.1 hr, le_trans hp.2 hi⟩

/-- Expresses `closedFormRateBoundUnscaled` in terms of the average fading SNR
$\gamma = \mathbb{E}\{|h_n|^2\}\gamma_d$ (`avgFadingSNR`) where $\gamma_d = \rho / (2 N_0)$
(`System_model.tex:119`). -/
theorem closedFormRateBoundUnscaled_eq_avgFadingSNR {M : ℕ} {ρ N₀ : ℝ} (hN₀ : N₀ ≠ 0)
    (avgChannelSq : ℝ) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ N₀ avgChannelSq x =
      Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M,
        Real.logb 2 (∑ i : Fin M, Real.exp (-(avgFadingSNR avgChannelSq ρ N₀ * ‖x k -
          x i‖ ^ 2))) := by
  rw [closedFormRateBoundUnscaled_def]
  refine congrArg (fun s ↦ Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * s) ?_
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (Real.logb 2) ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp ?_
  rw [avgFadingSNR_def, designSNR_def]
  field_simp [hN₀]

/-- Monotonicity of the closed-form Bhattacharyya rate bound `closedFormRateBoundUnscaled` in the
average channel power gain `avgChannelSq` $= \mathbb{E}\{|h|^2\}$. -/
theorem closedFormRateBoundUnscaled_mono_channelSq {M : ℕ} {ρ N₀ s₁ s₂ : ℝ}
    (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (hs : s₁ ≤ s₂) (x : Fin M → ℂ) :
    closedFormRateBoundUnscaled ρ N₀ s₁ x ≤ closedFormRateBoundUnscaled ρ N₀ s₂ x := by
  rw [closedFormRateBoundUnscaled_def, closedFormRateBoundUnscaled_def]
  have hsum :
      (1 / (M : ℝ)) * ∑ k : Fin M,
        Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ * s₂ * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤
      (1 / (M : ℝ)) * ∑ k : Fin M,
        Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ * s₁ * ‖x k - x i‖ ^ 2) / (2 * N₀)))) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
    refine (Real.logb_le_logb (b := 2) (by norm_num)
      (Finset.sum_pos (fun i _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Fin.pos k))))
      (Finset.sum_pos (fun i _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Fin.pos k))))).mpr ?_
    refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
    refine neg_le_neg (div_le_div_of_nonneg_right ?_ (by linarith))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hρ) (sq_nonneg _)
  linarith

private lemma integrable_diodeDC_of_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (k₀ k₂ k₄ Rₛ ρ δ : ℝ) {g : Ω → ℂ} {M : ℕ} (x : Fin M → ℂ)
    (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) (hg4 : Integrable (fun ω ↦ ‖g ω‖ ^ 4) μ) :
    Integrable (fun ω ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ (g ω) x) μ := by
  have hrew : (fun ω ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ (g ω) x) = fun ω ↦
      k₀ + (k₂ * Rₛ * (1 - ρ) * constellationAvgPower x) * ‖g ω‖ ^ 2 +
        ((3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * constellationFourthMoment x *
          Real.exp (-(2 / 3 : ℝ) * δ)) * ‖g ω‖ ^ 4 := by
    ext ω
    rw [diodeDC_def]
    ring
  rw [hrew]
  exact ((integrable_const k₀).add (hg2.const_mul _)).add (hg4.const_mul _)

/-- **Best-port vs. fixed-port RE-region domination (`System_model.tex:15, 153`)**:
For any constellation `x`, power-splitting ratio `ρ ∈ [0, 1]`, and fluid-antenna channel vector
process `h : Ω → Fin N → ℂ`, best-port selection achieves both higher average harvested DC
current and a higher closed-form rate bound than any fixed port `f`, enlarging the rate-energy
region. -/
theorem bestPort_re_region_superset {Ω : Type*} [MeasurableSpace Ω] (μH : Measure Ω)
    {N M : ℕ} (h : Ω → Fin N → ℂ) (f : Fin N)
    {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ)
    (hsq_f : Integrable (fun ω ↦ ‖h ω f‖ ^ 2) μH)
    (hsq_b : Integrable (fun ω ↦ bestPortGain (h ω) ^ 2) μH)
    (hdc_f : Integrable (fun ω ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ (h ω f) x) μH)
    (hdc_b : Integrable (fun ω ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ (bestPortGain (h ω) : ℂ) x) μH) :
    rateEnergyRegion
        (closedFormRateBoundUnscaled ρ N₀ (∫ ω, ‖h ω f‖ ^ 2 ∂μH) x)
        (∫ ω, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h ω f) x ∂μH) ⊆
      rateEnergyRegion
        (closedFormRateBoundUnscaled ρ N₀ (∫ ω, bestPortGain (h ω) ^ 2 ∂μH) x)
        (∫ ω, diodeDC k₀ k₂ k₄ Rₛ ρ δ (bestPortGain (h ω) : ℂ) x ∂μH) := by
  refine rateEnergyRegion_mono ?_ ?_
  · exact closedFormRateBoundUnscaled_mono_channelSq hρ₀ hN₀
      (integral_fixedPort_sq_le_bestPort μH h f hsq_f hsq_b) x
  · refine integral_mono hdc_f hdc_b fun ω ↦ ?_
    refine diodeDC_mono_channelNorm hk₂ hk₄ hRₛ hρ₁ ?_ x
    have hnonneg : 0 ≤ bestPortGain (h ω) := le_trans (norm_nonneg _) (norm_le_bestPortGain (h ω) f)
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact norm_le_bestPortGain (h ω) f

/-- **Best-port vs. fixed-port RE-region domination for the correlated FA channel
`faChannelMeasure N W` (`System_model.tex:15, 153`)**, discharging all moment and rectifier
integrability hypotheses automatically. -/
theorem bestPort_re_region_superset_faChannel {N M : ℕ} (W : ℝ) (f : Fin N)
    {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ) :
    rateEnergyRegion
        (closedFormRateBoundUnscaled ρ N₀
          (∫ h : Fin N → ℂ, ‖h f‖ ^ 2 ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ (h f) x ∂(faChannelMeasure N W)) ⊆
      rateEnergyRegion
        (closedFormRateBoundUnscaled ρ N₀
          (∫ h : Fin N → ℂ, bestPortGain h ^ 2 ∂(faChannelMeasure N W)) x)
        (∫ h : Fin N → ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ (bestPortGain h : ℂ) x
          ∂(faChannelMeasure N W)) := by
  have : IsProbabilityMeasure (faChannelMeasure N W) := by
    rw [faChannelMeasure_def]
    infer_instance
  have hsq_f : Integrable (fun h : Fin N → ℂ ↦ ‖h f‖ ^ 2) (faChannelMeasure N W) :=
    integrable_norm_pow_eval_faChannelMeasure N W f 2
  have h4_f : Integrable (fun h : Fin N → ℂ ↦ ‖h f‖ ^ 4) (faChannelMeasure N W) :=
    integrable_norm_pow_eval_faChannelMeasure N W f 4
  have hsq_b : Integrable (fun h : Fin N → ℂ ↦ bestPortGain h ^ 2) (faChannelMeasure N W) := by
    have heq : (fun h : Fin N → ℂ ↦ bestPortGain h ^ 2) = fun h ↦ ‖bestPortChannel h‖ ^ 2 := by
      ext h
      rw [norm_bestPortChannel]
    rw [heq]
    exact integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2
  have hsq_bc : Integrable (fun h : Fin N → ℂ ↦ ‖(bestPortGain h : ℂ)‖ ^ 2)
      (faChannelMeasure N W) := by
    refine hsq_b.congr (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (bestPortGain_nonneg h)]
  have h4_bc : Integrable (fun h : Fin N → ℂ ↦ ‖(bestPortGain h : ℂ)‖ ^ 4)
      (faChannelMeasure N W) := by
    have heq : (fun h : Fin N → ℂ ↦ ‖(bestPortGain h : ℂ)‖ ^ 4) =
        fun h ↦ ‖bestPortChannel h‖ ^ 4 := by
      ext h
      rw [Complex.norm_real, Real.norm_of_nonneg (bestPortGain_nonneg h), norm_bestPortChannel]
    rw [heq]
    exact integrable_norm_pow_bestPortChannel_faChannelMeasure N W 4
  exact bestPort_re_region_superset (faChannelMeasure N W) id f hk₂ hk₄ hRₛ hρ₀ hρ₁ hN₀ x
    hsq_f hsq_b
    (integrable_diodeDC_of_moments (faChannelMeasure N W) k₀ k₂ k₄ Rₛ ρ δ x hsq_f h4_f)
    (integrable_diodeDC_of_moments (faChannelMeasure N W) k₀ k₂ k₄ Rₛ ρ δ x hsq_bc h4_bc)

/-- **Exact `swiptRERegion` domination under best-port FA selection (`System_model.tex:15, 153`)**:
with complex Gaussian noise $\mathcal{CN}(0, 2N_0)$, best-port channel selection `bestPortChannel`
enlarges the exact rate-energy region `swiptRERegion` relative to any fixed port `f`. -/
theorem bestPort_exact_re_region_superset {N M : ℕ} (μH : Measure (Fin N → ℂ)) (f : Fin N)
    (hM : 0 < M) {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ)
    (hdimi_f : Integrable (fun z : ℂ ↦
      dimiInstantaneousUnscaled ρ N₀ z x (InformationTheory.complexGaussian1D 0 (2 * N₀)))
      (μH.map (fun h ↦ h f)))
    (hdimi_b : Integrable (fun z : ℂ ↦
      dimiInstantaneousUnscaled ρ N₀ z x (InformationTheory.complexGaussian1D 0 (2 * N₀)))
      (μH.map bestPortChannel))
    (hdc_f : Integrable (fun z : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ z x) (μH.map (fun h ↦ h f)))
    (hdc_b : Integrable (fun z : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ z x) (μH.map bestPortChannel)) :
    swiptRERegion (μH.map (fun h ↦ h f)) (InformationTheory.complexGaussian1D 0 (2 * N₀))
        k₀ k₂ k₄ Rₛ ρ N₀ δ x ⊆
      swiptRERegion (μH.map bestPortChannel) (InformationTheory.complexGaussian1D 0 (2 * N₀))
        k₀ k₂ k₄ Rₛ ρ N₀ δ x := by
  have hmeas_f : AEMeasurable (fun h : Fin N → ℂ ↦ h f) μH :=
    (measurable_pi_apply f).aemeasurable
  have hmeas_b : AEMeasurable (bestPortChannel (N := N)) μH :=
    (measurable_bestPortChannel N).aemeasurable
  refine rateEnergyRegion_mono ?_ ?_
  · rw [integral_map hmeas_f hdimi_f.aestronglyMeasurable,
      integral_map hmeas_b hdimi_b.aestronglyMeasurable]
    refine integral_mono
      ((integrable_map_measure hdimi_f.aestronglyMeasurable hmeas_f).mp hdimi_f)
      ((integrable_map_measure hdimi_b.aestronglyMeasurable hmeas_b).mp hdimi_b)
      fun h ↦ ?_
    exact dimiInstantaneousUnscaled_mono_channelNorm_complexGaussian hM hρ₀ hN₀
      (norm_le_norm_bestPortChannel h f) x
  · rw [integral_map hmeas_f hdc_f.aestronglyMeasurable,
      integral_map hmeas_b hdc_b.aestronglyMeasurable]
    refine integral_mono
      ((integrable_map_measure hdc_f.aestronglyMeasurable hmeas_f).mp hdc_f)
      ((integrable_map_measure hdc_b.aestronglyMeasurable hmeas_b).mp hdc_b)
      fun h ↦ ?_
    exact diodeDC_mono_channelNorm hk₂ hk₄ hRₛ hρ₁ (norm_le_norm_bestPortChannel h f) x

private lemma integrable_dimiInstantaneousUnscaled_complexGaussian {M : ℕ} (hM : 0 < M)
    {ρ N₀ : ℝ} (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) (μ : Measure ℂ)
    [IsFiniteMeasure μ] :
    Integrable (fun z : ℂ ↦
      dimiInstantaneousUnscaled ρ N₀ z x (InformationTheory.complexGaussian1D 0 (2 * N₀))) μ := by
  refine (integrable_const (Real.logb 2 (M : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · simp only [dimiInstantaneousUnscaled_def]
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine stronglyMeasurable_const.sub ?_
    refine StronglyMeasurable.const_mul
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_) _
    let F : ℂ × ℂ → ℝ := fun p ↦ Real.logb 2 (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * p.1 * x k + p.2 - (Real.sqrt ρ : ℂ) * p.1 * x i‖ ^ 2 -
        ‖p.2‖ ^ 2) / (2 * N₀))))
    have hF_cont : Continuous F := Continuous.logb
      (by fun_prop)
      fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)))
    exact hF_cont.stronglyMeasurable.integral_prod_right'
  · rw [Real.norm_of_nonneg (dimiInstantaneousUnscaled_nonneg_complexGaussian hρ hN₀ z x)]
    exact dimiInstantaneousUnscaled_le_logb_card ρ N₀ z x _

/-- **Exact `swiptRERegion` domination on `faChannelMeasure N W`**: discharges all DIMI and
rectifier integrability hypotheses for both the fixed-port and best-port channels. -/
theorem bestPort_exact_re_region_superset_faChannel {N M : ℕ} (W : ℝ) (f : Fin N)
    (hM : 0 < M) {k₀ k₂ k₄ Rₛ ρ N₀ δ : ℝ} (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hN₀ : 0 < N₀) (x : Fin M → ℂ) :
    swiptRERegion ((faChannelMeasure N W).map (fun h ↦ h f))
        (InformationTheory.complexGaussian1D 0 (2 * N₀)) k₀ k₂ k₄ Rₛ ρ N₀ δ x ⊆
      swiptRERegion ((faChannelMeasure N W).map bestPortChannel)
        (InformationTheory.complexGaussian1D 0 (2 * N₀)) k₀ k₂ k₄ Rₛ ρ N₀ δ x := by
  have : IsProbabilityMeasure (faChannelMeasure N W) := by
    rw [faChannelMeasure_def]
    infer_instance
  have hmeas_f : Measurable (fun h : Fin N → ℂ ↦ h f) := measurable_pi_apply f
  have hmeas_b : Measurable (bestPortChannel (N := N)) := measurable_bestPortChannel N
  have : IsProbabilityMeasure ((faChannelMeasure N W).map (fun h ↦ h f)) :=
    ⟨by rw [Measure.map_apply hmeas_f MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((faChannelMeasure N W).map bestPortChannel) :=
    ⟨by rw [Measure.map_apply hmeas_b MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsq_f : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ((faChannelMeasure N W).map (fun h ↦ h f)) :=
    (integrable_map_measure (by fun_prop) hmeas_f.aemeasurable).mpr
      (integrable_norm_pow_eval_faChannelMeasure N W f 2)
  have h4_f : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ((faChannelMeasure N W).map (fun h ↦ h f)) :=
    (integrable_map_measure (by fun_prop) hmeas_f.aemeasurable).mpr
      (integrable_norm_pow_eval_faChannelMeasure N W f 4)
  have hsq_b : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ((faChannelMeasure N W).map bestPortChannel) :=
    (integrable_map_measure (by fun_prop) hmeas_b.aemeasurable).mpr
      (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2)
  have h4_b : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ((faChannelMeasure N W).map bestPortChannel) :=
    (integrable_map_measure (by fun_prop) hmeas_b.aemeasurable).mpr
      (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 4)
  exact bestPort_exact_re_region_superset (faChannelMeasure N W) f hM hk₂ hk₄ hRₛ hρ₀ hρ₁ hN₀ x
    (integrable_dimiInstantaneousUnscaled_complexGaussian hM hρ₀ hN₀ x _)
    (integrable_dimiInstantaneousUnscaled_complexGaussian hM hρ₀ hN₀ x _)
    (integrable_diodeDC_of_moments _ k₀ k₂ k₄ Rₛ ρ δ x hsq_f h4_f)
    (integrable_diodeDC_of_moments _ k₀ k₂ k₄ Rₛ ρ δ x hsq_b h4_b)

/-! ### Dual-Objective Constellation Design Problem $\mathcal{P}_1^S$ (`Eq. (5)`) -/

theorem sup'_phase_eq_delta_of_feasibleP1 {M : ℕ} (hM : 0 < M) {paprMax δ : ℝ}
    {r θ : Fin M → ℝ} (hfeas : IsFeasibleP1 M paprMax δ r θ) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) θ = δ := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun k _ ↦ (hfeas.phase_bounds k).2
  · obtain ⟨k₀, hk₀⟩ := hfeas.phase_attains_max
    rw [← hk₀]
    exact Finset.le_sup' θ (Finset.mem_univ k₀)

theorem inf'_phase_eq_neg_delta_of_feasibleP1 {M : ℕ} (hM : 0 < M) {paprMax δ : ℝ}
    {r θ : Fin M → ℝ} (hfeas : IsFeasibleP1 M paprMax δ r θ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)) θ = -δ := by
  apply le_antisymm
  · obtain ⟨k₀, hk₀⟩ := hfeas.phase_attains_min
    rw [← hk₀]
    exact Finset.inf'_le θ (Finset.mem_univ k₀)
  · exact Finset.le_inf' _ _ fun k _ ↦ (hfeas.phase_bounds k).1

theorem one_le_paprMax_of_feasibleP1 {M : ℕ} (hM : 0 < M) {paprMax δ : ℝ}
    {r θ : Fin M → ℝ} (hfeas : IsFeasibleP1 M paprMax δ r θ) :
    1 ≤ paprMax :=
  le_trans (one_le_constellationPAPR_of_unitPower hM hfeas.unit_avg_power) hfeas.papr_le

/-- **Non-vacuity of $\mathcal{P}_1^S$ (`Eq. (5)`)**: for every modulation size $M \ge 2$, every
$\mathrm{PAPR}_{\max} \ge 1$, and every phase range $\delta \in [0, \pi/2]$, there exists a
unit-modulus feasible constellation $(r, \theta)$ satisfying all constraints `(5c)–(5h)`. -/
theorem exists_feasibleP1 {M : ℕ} (hM : 2 ≤ M) {paprMax δ : ℝ} (hpapr : 1 ≤ paprMax)
    (hδ₀ : 0 ≤ δ) (hδπ : δ ≤ Real.pi / 2) :
    ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ := by
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  let r : Fin M → ℝ := fun _ ↦ 1
  let θ : Fin M → ℝ := fun k ↦ if k.val = 0 then -δ else δ
  have hunit : ∀ k : Fin M, ‖polarConstellation r θ k‖ = 1 := by
    intro k
    rw [polarConstellation_apply, norm_polarPoint_of_nonneg zero_le_one]
  obtain ⟨hpow, _, hconst_papr⟩ := constantModulus_moments hMpos hunit
  refine ⟨r, θ, ?_⟩
  refine
    { amp_nonneg := fun _ ↦ zero_le_one
      delta_nonneg := hδ₀
      delta_le_half_pi := hδπ
      phase_bounds := fun k ↦ ?_
      phase_attains_max := ⟨⟨1, hM⟩, by simp [θ]⟩
      phase_attains_min := ⟨⟨0, hMpos⟩, by simp [θ]⟩
      unit_avg_power := hpow
      papr_le := le_trans (le_of_eq hconst_papr) hpapr }
  dsimp [θ]
  split_ifs
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

/-- **Finiteness of the maximum harvested-current threshold $\epsilon_{\max}$
(`System_model.tex:113`)**: under nonnegative diode parameters `k₂, k₄, Rₛ`, `ρ ≤ 1`, and finite
second and fourth channel moments, the set of average DC currents achievable over $\mathcal{P}_1^S$
is bounded above. -/
theorem bddAbove_avgDiodeDC_feasibleP1 {M : ℕ} (hM : 0 < M) {paprMax k₀ k₂ k₄ Rₛ ρ : ℝ}
    (hk₂ : 0 ≤ k₂) (hk₄ : 0 ≤ k₄) (hRₛ : 0 ≤ Rₛ) (hρ : ρ ≤ 1)
    (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (h2 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (h4 : Integrable (fun h : ℂ ↦ ‖h‖ ^ 4) μH) :
    BddAbove { I : ℝ | ∃ δ : ℝ, ∃ r θ : Fin M → ℝ, IsFeasibleP1 M paprMax δ r θ ∧
      I = ∫ h : ℂ, diodeDC k₀ k₂ k₄ Rₛ ρ δ h (polarConstellation r θ) ∂μH } := by
  let U : ℂ → ℝ := fun h ↦
    k₀ + k₂ * Rₛ * (1 - ρ) * ‖h‖ ^ 2 + (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * paprMax * ‖h‖ ^ 4
  have hU_int : Integrable U μH :=
    ((integrable_const k₀).add (h2.const_mul _)).add (h4.const_mul _)
  refine ⟨∫ h : ℂ, U h ∂μH, ?_⟩
  rintro I ⟨δ, r, θ, hfeas, rfl⟩
  let x : Fin M → ℂ := polarConstellation r θ
  have hx_int : Integrable (fun h : ℂ ↦ diodeDC k₀ k₂ k₄ Rₛ ρ δ h x) μH :=
    integrable_diodeDC_of_moments μH k₀ k₂ k₄ Rₛ ρ δ x h2 h4
  refine integral_mono hx_int hU_int fun h ↦ ?_
  have h4_le : constellationFourthMoment x ≤ paprMax :=
    (constellationFourthMoment_le_papr_of_unitPower hM hfeas.unit_avg_power).trans hfeas.papr_le
  have hexp_le : Real.exp (-(2 / 3 : ℝ) * δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [hfeas.delta_nonneg])
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have hcoeff4 : 0 ≤ (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * ‖h‖ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk₄) (sq_nonneg _))
      (sq_nonneg _)) (pow_nonneg (norm_nonneg _) 4)
  have hterm4 : (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * (‖h‖ ^ 4 * constellationFourthMoment x) *
      Real.exp (-(2 / 3 : ℝ) * δ) ≤
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * paprMax * ‖h‖ ^ 4 := by
    calc
      (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * (‖h‖ ^ 4 * constellationFourthMoment x) *
          Real.exp (-(2 / 3 : ℝ) * δ)
          = ((3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * ‖h‖ ^ 4) *
              (constellationFourthMoment x * Real.exp (-(2 / 3 : ℝ) * δ)) := by ring
      _ ≤ ((3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * ‖h‖ ^ 4) * (paprMax * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeff4
          exact mul_le_mul h4_le hexp_le (Real.exp_nonneg _)
            (le_trans (constellationFourthMoment_nonneg x) h4_le)
      _ = (3 / 4 : ℝ) * k₄ * Rₛ ^ 2 * (1 - ρ) ^ 2 * paprMax * ‖h‖ ^ 4 := by ring
  have hterm2 : k₂ * Rₛ * (1 - ρ) * (‖h‖ ^ 2 * constellationAvgPower x) =
      k₂ * Rₛ * (1 - ρ) * ‖h‖ ^ 2 := by
    rw [hfeas.unit_avg_power, mul_one]
  have hcoeff2_nn : 0 ≤ k₂ * Rₛ * (1 - ρ) * ‖h‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hk₂ hRₛ) h1ρ) (sq_nonneg _)
  dsimp only [U]
  rw [diodeDC_def, hterm2]
  linarith [hcoeff2_nn]

/-! ### $\epsilon$-Constraint Single-Objective Problem $\mathcal{P}_2^S(\epsilon)$ (`Eq. (7)`) -/

theorem feasibleP2_antitone_eps {M : ℕ} {paprMax ε₁ ε₂ : ℝ}
    {avgCurrent : ℝ → (Fin M → ℂ) → ℝ} {δ : ℝ} {r θ : Fin M → ℝ}
    (hε : ε₁ ≤ ε₂) (hfeas : IsFeasibleP2 M paprMax ε₂ avgCurrent δ r θ) :
    IsFeasibleP2 M paprMax ε₁ avgCurrent δ r θ :=
  ⟨hfeas.1, le_trans hε hfeas.2⟩

/-- Upper feasibility threshold $\epsilon \le \epsilon_{\max}$ (`System_model.tex:113`): any
threshold $\epsilon$ for which $\mathcal{P}_2^S(\epsilon)$ is feasible is bounded above by the
supremum of achievable average harvested currents over $\mathcal{P}_1^S$. -/
theorem eps_le_sup_of_feasibleP2 {M : ℕ} {paprMax ε : ℝ}
    {avgCurrent : ℝ → (Fin M → ℂ) → ℝ} {δ : ℝ} {r θ : Fin M → ℝ}
    (hfeas : IsFeasibleP2 M paprMax ε avgCurrent δ r θ)
    (hbdd : BddAbove { I : ℝ | ∃ δ' : ℝ, ∃ r' θ' : Fin M → ℝ,
      IsFeasibleP1 M paprMax δ' r' θ' ∧ I = avgCurrent δ' (polarConstellation r' θ') }) :
    ε ≤ sSup { I : ℝ | ∃ δ' : ℝ, ∃ r' θ' : Fin M → ℝ,
      IsFeasibleP1 M paprMax δ' r' θ' ∧ I = avgCurrent δ' (polarConstellation r' θ') } :=
  le_trans hfeas.2 (le_csSup hbdd ⟨δ, r, θ, hfeas.1, rfl⟩)

/-- Membership in `epsilonConstraintSetP2` is equivalent to `IsFeasibleP2`. -/
@[simp]
theorem mem_epsilonConstraintSetP2_iff {M : ℕ} {paprMax ε : ℝ}
    {objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ}
    {u : ℝ × (Fin M → ℝ) × (Fin M → ℝ)} :
    u ∈ epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent ↔
      IsFeasibleP2 M paprMax ε avgCurrent u.1 u.2.1 u.2.2 := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, neg_le_neg_iff.mp (h2 1 (by decide))⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact neg_le_neg_iff.mpr h2

/-- **Weak Pareto optimality via `Multiobjective.epsilonConstraintSet`**: any minimizer of the
first coordinate of `reMinObjective` on `epsilonConstraintSetP2` is weakly Pareto efficient
(`Multiobjective.IsWeaklyEfficient`) on `feasibleSetP1`. -/
theorem isWeaklyEfficient_of_isMinOn_epsilonConstraintSetP2 {M : ℕ} {paprMax ε : ℝ}
    {objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ}
    {uStar : ℝ × (Fin M → ℝ) × (Fin M → ℝ)}
    (huStar : uStar ∈ epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent)
    (hmin : IsMinOn (fun u ↦ reMinObjective M objectiveRate avgCurrent u 0)
      (epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent) uStar) :
    Multiobjective.IsWeaklyEfficient
      (feasibleSetP1 M paprMax) (reMinObjective M objectiveRate avgCurrent) uStar :=
  PaperLib.Optimization.Multiobjective.isWeaklyEfficient_of_isMinOn_epsilonConstraintSet
    huStar hmin

/-- **Strict Pareto optimality via `Multiobjective.epsilonConstraintSet`**: any unique minimizer of
the first coordinate of `reMinObjective` on `epsilonConstraintSetP2` is Pareto efficient
(`Multiobjective.IsEfficient`) on `feasibleSetP1`. -/
theorem isEfficient_of_unique_isMinOn_epsilonConstraintSetP2 {M : ℕ} {paprMax ε : ℝ}
    {objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ}
    {uStar : ℝ × (Fin M → ℝ) × (Fin M → ℝ)}
    (huStar : uStar ∈ epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent)
    (hmin : IsMinOn (fun u ↦ reMinObjective M objectiveRate avgCurrent u 0)
      (epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent) uStar)
    (huniq : ∀ u ∈ epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent,
      IsMinOn (fun v ↦ reMinObjective M objectiveRate avgCurrent v 0)
        (epsilonConstraintSetP2 M paprMax ε objectiveRate avgCurrent) u → u = uStar) :
    Multiobjective.IsEfficient
      (feasibleSetP1 M paprMax) (reMinObjective M objectiveRate avgCurrent) uStar :=
  PaperLib.Optimization.Multiobjective.isEfficient_of_unique_isMinOn_epsilonConstraintSet
    huStar hmin huniq

/-- **Weak Pareto optimality of $\epsilon$-constraint solutions (`System_model.tex:91, 105-113`)**:
If `(δ*, r*, θ*)` maximizes `objectiveRate` over the feasible set of $\mathcal{P}_2^S(\epsilon)$,
then no feasible constellation `(δ, r, θ)` of $\mathcal{P}_1^S$ can strictly improve both
`objectiveRate` and `avgCurrent` simultaneously. -/
theorem epsConstraint_weak_pareto {M : ℕ} {paprMax ε : ℝ}
    {objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ}
    {δStar : ℝ} {rStar θStar : Fin M → ℝ}
    (hfeasStar : IsFeasibleP2 M paprMax ε avgCurrent δStar rStar θStar)
    (hopt : ∀ δ : ℝ, ∀ r θ : Fin M → ℝ,
      IsFeasibleP2 M paprMax ε avgCurrent δ r θ →
      objectiveRate δ (polarConstellation r θ) ≤
        objectiveRate δStar (polarConstellation rStar θStar)) :
    ¬ ∃ δ : ℝ, ∃ r θ : Fin M → ℝ,
      IsFeasibleP1 M paprMax δ r θ ∧
        objectiveRate δStar (polarConstellation rStar θStar) <
          objectiveRate δ (polarConstellation r θ) ∧
        avgCurrent δStar (polarConstellation rStar θStar) <
          avgCurrent δ (polarConstellation r θ) := by
  rintro ⟨δ, r, θ, hfeas1, hrate_lt, hcurr_lt⟩
  have hfeas2 : IsFeasibleP2 M paprMax ε avgCurrent δ r θ :=
    ⟨hfeas1, le_trans hfeasStar.2 (le_of_lt hcurr_lt)⟩
  exact not_lt_of_ge (hopt δ r θ hfeas2) hrate_lt

/-- **Strict Pareto optimality of unique $\epsilon$-constraint maximizers**:
If `(δ*, r*, θ*)` is the unique maximizer of `objectiveRate` over $\mathcal{P}_2^S(\epsilon)$,
then no feasible constellation `(δ, r, θ)` of $\mathcal{P}_1^S$ can improve one objective without
degrading the other. -/
theorem epsConstraint_pareto_of_unique {M : ℕ} {paprMax ε : ℝ}
    {objectiveRate avgCurrent : ℝ → (Fin M → ℂ) → ℝ}
    {δStar : ℝ} {rStar θStar : Fin M → ℝ}
    (hfeasStar : IsFeasibleP2 M paprMax ε avgCurrent δStar rStar θStar)
    (huniq : ∀ δ : ℝ, ∀ r θ : Fin M → ℝ,
      IsFeasibleP2 M paprMax ε avgCurrent δ r θ →
      (δ, r, θ) ≠ (δStar, rStar, θStar) →
      objectiveRate δ (polarConstellation r θ) <
        objectiveRate δStar (polarConstellation rStar θStar)) :
    ¬ ∃ δ : ℝ, ∃ r θ : Fin M → ℝ,
      IsFeasibleP1 M paprMax δ r θ ∧
        objectiveRate δStar (polarConstellation rStar θStar) ≤
          objectiveRate δ (polarConstellation r θ) ∧
        avgCurrent δStar (polarConstellation rStar θStar) ≤
          avgCurrent δ (polarConstellation r θ) ∧
        (objectiveRate δStar (polarConstellation rStar θStar) <
            objectiveRate δ (polarConstellation r θ) ∨
          avgCurrent δStar (polarConstellation rStar θStar) <
            avgCurrent δ (polarConstellation r θ)) := by
  rintro ⟨δ, r, θ, hfeas1, hrate_le, hcurr_le, hstrict⟩
  by_cases heq : (δ, r, θ) = (δStar, rStar, θStar)
  · rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    rcases hstrict with hlt | hlt
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hlt
  · have hfeas2 : IsFeasibleP2 M paprMax ε avgCurrent δ r θ :=
      ⟨hfeas1, le_trans hfeasStar.2 hcurr_le⟩
    exact not_lt_of_ge hrate_le (huniq δ r θ hfeas2 heq)

end Papers.arxiv_2509_07610
