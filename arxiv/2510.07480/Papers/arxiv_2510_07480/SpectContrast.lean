module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.ExponentialFanbeam

/-!
# Conventional Two-Source Fanbeam Kernels and SPECT Inconceivable-Data Contrast

Explicit projection kernels for the conventional two-source fanbeam pair `fanbeamPair`, scalar
uniqueness classification, range exclusion and uniform positive $L^2$ distance for one-sided
nonnegative data contrasted with $\delta$-approximation for `expFanbeamPair`, and concrete
intended-domain witnesses (`fanbeamBallOpens` and the SPECT water-attenuation numerical experiment
`spectExperimentOpens` at $\omega = -0.154$), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
1. **Conventional kernels and inconceivable-data contrast**: `conventionalFanbeamKernel`,
   `isProjKernelPair_fanbeamPair`, `isProjKernelPair_fanbeamPair_iff`,
   `notMem_range_fanbeamPair_eval`, `inconceivable_data_fanbeam_vs_expFanbeam`, and
   `inconceivable_data_fanbeam_vs_expFanbeam_swap`.
2. **Intended-domain witnesses and SPECT numerical experiment**: right-half-plane disk
   `fanbeamBallOpens` (`isFanbeamGeometry_fanbeamBallOpens`) and SPECT domain
   `spectExperimentOpens` with sources `spectSourceLeft = (-80, 0)` and
   `spectSourceTop = (0, 80)`, water attenuation `spectWaterAttenuation = -0.154`,
   `spectSignalG2`, `spectInconceivableData`, and `spect_inconceivable_data_contrast`.

## Main declarations
- `Papers.arxiv_2510_07480.conventionalFanbeamKernel`,
  `Papers.arxiv_2510_07480.isProjKernelPair_fanbeamPair`,
  `Papers.arxiv_2510_07480.isProjKernelPair_fanbeamPair_iff`,
  `Papers.arxiv_2510_07480.notMem_range_fanbeamPair_eval`,
  `Papers.arxiv_2510_07480.inconceivable_data_fanbeam_vs_expFanbeam`,
  `Papers.arxiv_2510_07480.inconceivable_data_fanbeam_vs_expFanbeam_swap`.
- `Papers.arxiv_2510_07480.fanbeamBallOpens`,
  `Papers.arxiv_2510_07480.isFanbeamGeometry_fanbeamBallOpens`,
  `Papers.arxiv_2510_07480.spectExperimentOpens`,
  `Papers.arxiv_2510_07480.spectSourceLeft`,
  `Papers.arxiv_2510_07480.spectSourceTop`,
  `Papers.arxiv_2510_07480.spectWaterAttenuation`,
  `Papers.arxiv_2510_07480.not_isFanbeamGeometry_spectExperimentOpens_swapped`,
  `Papers.arxiv_2510_07480.isFanbeamGeometry_spectExperimentOpens`,
  `Papers.arxiv_2510_07480.fanbeamBaseAngle_spectSources`,
  `Papers.arxiv_2510_07480.spectFanbeamPair`,
  `Papers.arxiv_2510_07480.spectExpFanbeamPair`,
  `Papers.arxiv_2510_07480.two_pi_mem_spectFanbeamPair_second_rayDomain`,
  `Papers.arxiv_2510_07480.spectSignalG2`,
  `Papers.arxiv_2510_07480.spectInconceivableData`,
  `Papers.arxiv_2510_07480.spect_inconceivable_data_contrast`.

## Source correspondence
From `Determination_Range_conditions.tex`:
- `Section_expo_fanbeam_numerics`, `example_surjectivity`:
  `conventionalFanbeamKernel`, `isProjKernelPair_fanbeamPair`,
  `isProjKernelPair_fanbeamPair_iff`, `notMem_range_fanbeamPair_eval`,
  `inconceivable_data_fanbeam_vs_expFanbeam`,
  `inconceivable_data_fanbeam_vs_expFanbeam_swap`.
- `equ_fanbeam_numerics_definition_g2`:
  `spectExperimentOpens`, `spectSourceLeft`, `spectSourceTop`, `spectWaterAttenuation`,
  `not_isFanbeamGeometry_spectExperimentOpens_swapped`,
  `isFanbeamGeometry_spectExperimentOpens`, `fanbeamBaseAngle_spectSources`,
  `spectFanbeamPair`, `spectExpFanbeamPair`,
  `two_pi_mem_spectFanbeamPair_second_rayDomain`, `spectSignalG2`,
  `spectInconceivableData`, `spect_inconceivable_data_contrast`.

## Formalization Notes
In Section 4.2 (`Section_expo_fanbeam_numerics`, line 1768 of `arXiv:2510.07480v1`), the
numerical experiment prose lists the source pair in the order $\lambda_1 = (0, 80)^T$,
$\lambda_2 = (-80, 0)^T$. For that ordering,
$(x - \lambda_1)^\perp \cdot (\lambda_2 - \lambda_1) = -80\,(80 + x_0 - x_1) < 0$ across
$\Omega$ (`Papers.arxiv_2510_07480.not_isFanbeamGeometry_spectExperimentOpens_swapped`), placing
$\overline{\Omega}$ in the opposite half-plane $H((-80, 0), (0, 80))$, so
`Papers.arxiv_2510_07480.isFanbeamGeometry_spectExperimentOpens` holds for
`((-80, 0), (0, 80))`. Swapping the two single projections via
`Papers.arxiv_2510_07480.ProjPairOperator.swap` preserves curve independence, nonexistence of
kernels, dense $L^2$ range, and positive $L^2$ distance for inconceivable data, so
$(\mathcal{E}_{(0, 80), \omega}, \mathcal{E}_{(-80, 0), \omega})$ and
$(\mathcal{F}_{(0, 80)}, \mathcal{F}_{(-80, 0)})$ satisfy all stated conclusions directly
(`Papers.arxiv_2510_07480.spect_inconceivable_data_contrast`).
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set Filter
open scoped Topology Distributions ENNReal NNReal

/-! ### 1. Conventional Two-Source Fanbeam Kernels and Inconceivable-Data Contrast -/
section ConventionalFanbeamAndContrast
/-- Fanbeam kernel $V(r) = \langle \vartheta_r^\perp, \lambda_2 - \lambda_1 \rangle^{-1}$. -/
noncomputable def conventionalFanbeamKernel
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (⟪perpUnit2 (unitCircleMap r).1, lam₂ - lam₁⟫_ℝ)⁻¹

lemma conventionalFanbeamKernel_def (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    conventionalFanbeamKernel lam₁ lam₂ =
      fun r : ℝ ↦ (⟪perpUnit2 (unitCircleMap r).1, lam₂ - lam₁⟫_ℝ)⁻¹ := by
  unfold conventionalFanbeamKernel; rfl

@[simp, grind =] theorem conventionalFanbeamKernel_apply
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    conventionalFanbeamKernel lam₁ lam₂ r =
      (⟪perpUnit2 (unitCircleMap r).1, lam₂ - lam₁⟫_ℝ)⁻¹ := by
  rw [conventionalFanbeamKernel_def]

private lemma measurable_conventionalFanbeamKernel (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (conventionalFanbeamKernel lam₁ lam₂) := by
  rw [conventionalFanbeamKernel_def]
  exact (((continuous_perpUnit2.comp
    (continuous_subtype_val.comp continuous_unitCircleMap)).inner continuous_const).measurable).inv

private lemma memLp_conventionalFanbeamKernel_top_of_bound
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} {R : Set ℝ} (hR : IsOpen R) {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ r ∈ R, ε < ⟪perpUnit2 (unitCircleMap r).1, lam₂ - lam₁⟫_ℝ) :
    MemLp (conventionalFanbeamKernel lam₁ lam₂) ⊤ (volume.restrict R) := by
  refine memLp_top_of_bound
    (measurable_conventionalFanbeamKernel lam₁ lam₂).aestronglyMeasurable ε⁻¹ ?_
  filter_upwards [ae_restrict_mem hR.measurableSet] with r hr
  rw [conventionalFanbeamKernel_apply, Real.norm_eq_abs, abs_inv,
    abs_of_pos (lt_trans hε (hb r hr))]
  exact inv_anti₀ hε (hb r hr).le

section ConventionalKernelAPI
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}

/-- `conventionalFanbeamKernel lam₁ lam₂` is strictly positive on $R_1$. -/
theorem conventionalFanbeamKernel_pos_of_mem_first_rayDomain
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) {r₁ : ℝ}
    (hr₁ : r₁ ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain) :
    0 < conventionalFanbeamKernel lam₁ lam₂ r₁ := by
  obtain ⟨ε, hε, _, _, hb₁, _⟩ := exists_pos_expFanbeamPair_angle_bounds (ω := 0) hΩ
  rw [← expFanbeamPair_first_rayDomain_eq_fanbeamPair Ω lam₁ lam₂ 0 hΩ] at hr₁
  rw [conventionalFanbeamKernel_apply]
  exact inv_pos.mpr (lt_trans hε (hb₁ r₁ hr₁))

/-- `conventionalFanbeamKernel lam₁ lam₂` is strictly positive on $R_2$. -/
theorem conventionalFanbeamKernel_pos_of_mem_second_rayDomain
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) {r₂ : ℝ}
    (hr₂ : r₂ ∈ (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain) :
    0 < conventionalFanbeamKernel lam₁ lam₂ r₂ := by
  obtain ⟨ε, hε, _, _, _, hb₂⟩ := exists_pos_expFanbeamPair_angle_bounds (ω := 0) hΩ
  rw [← expFanbeamPair_second_rayDomain_eq_fanbeamPair Ω lam₁ lam₂ 0 hΩ] at hr₂
  rw [conventionalFanbeamKernel_apply]
  exact inv_pos.mpr (lt_trans hε (hb₂ r₂ hr₂))

/-- `conventionalFanbeamKernel lam₁ lam₂` belongs to `MemLp ⊤` on $R_1$. -/
theorem memLp_conventionalFanbeamKernel_top_first (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    MemLp (conventionalFanbeamKernel lam₁ lam₂) ⊤
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain) := by
  obtain ⟨ε, hε, _, _, hb₁, _⟩ := exists_pos_expFanbeamPair_angle_bounds (ω := 0) hΩ
  rw [← expFanbeamPair_first_rayDomain_eq_fanbeamPair Ω lam₁ lam₂ 0 hΩ]
  exact memLp_conventionalFanbeamKernel_top_of_bound
    (expFanbeamPair Ω lam₁ lam₂ 0 hΩ).first.isOpen_rayDomain hε hb₁

/-- `conventionalFanbeamKernel lam₁ lam₂` belongs to `MemLp ⊤` on $R_2$. -/
theorem memLp_conventionalFanbeamKernel_top_second (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    MemLp (conventionalFanbeamKernel lam₁ lam₂) ⊤
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain) := by
  obtain ⟨ε, hε, _, _, _, hb₂⟩ := exists_pos_expFanbeamPair_angle_bounds (ω := 0) hΩ
  rw [← expFanbeamPair_second_rayDomain_eq_fanbeamPair Ω lam₁ lam₂ 0 hΩ]
  exact memLp_conventionalFanbeamKernel_top_of_bound
    (expFanbeamPair Ω lam₁ lam₂ 0 hΩ).second.isOpen_rayDomain hε hb₂

/-- `conventionalFanbeamKernel lam₁ lam₂` is square-integrable (`MemLp 2`) on $R_1$. -/
theorem memLp_conventionalFanbeamKernel_two_first (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    MemLp (conventionalFanbeamKernel lam₁ lam₂) 2
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain) :=
  (memLp_conventionalFanbeamKernel_top_first hΩ).mono_exponent le_top

/-- `conventionalFanbeamKernel lam₁ lam₂` is square-integrable (`MemLp 2`) on $R_2$. -/
theorem memLp_conventionalFanbeamKernel_two_second (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    MemLp (conventionalFanbeamKernel lam₁ lam₂) 2
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain) :=
  (memLp_conventionalFanbeamKernel_top_second hΩ).mono_exponent le_top

/-- `(conventionalFanbeamKernel lam₁ lam₂, conventionalFanbeamKernel lam₁ lam₂)` is a projection
kernel pair for `fanbeamPair`. -/
theorem isProjKernelPair_fanbeamPair (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).IsProjKernelPair
      (conventionalFanbeamKernel lam₁ lam₂) (conventionalFanbeamKernel lam₁ lam₂) := by
  let P := fanbeamPair Ω lam₁ lam₂ hΩ
  have hint₁ : IntegrableOn (conventionalFanbeamKernel lam₁ lam₂) P.first.rayDomain volume :=
    (memLp_conventionalFanbeamKernel_two_first hΩ).integrable one_le_two
  have hint₂ : IntegrableOn (conventionalFanbeamKernel lam₁ lam₂) P.second.rayDomain volume :=
    (memLp_conventionalFanbeamKernel_two_second hΩ).integrable one_le_two
  rw [P.isProjKernelPair_iff_rayPairKernelRatio hint₁.locallyIntegrableOn
    hint₂.locallyIntegrableOn]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem P.first.isOpen_rayDomain.measurableSet] with r₁ hr₁ using
      (conventionalFanbeamKernel_pos_of_mem_first_rayDomain hΩ hr₁).ne'
  · filter_upwards [ae_restrict_mem P.second.isOpen_rayDomain.measurableSet] with r₂ hr₂ using
      (conventionalFanbeamKernel_pos_of_mem_second_rayDomain hΩ hr₂).ne'
  · filter_upwards [ae_restrict_mem P.isOpen_rayPairDomain.measurableSet] with q hq
    have hprod := P.rayPairDomain_subset_prod hq
    have ha₁ : ⟪perpUnit2 (unitCircleMap q.1).1, lam₂ - lam₁⟫_ℝ ≠ 0 := by
      have hp := conventionalFanbeamKernel_pos_of_mem_first_rayDomain hΩ hprod.1
      rw [conventionalFanbeamKernel_apply, inv_pos] at hp; exact hp.ne'
    have ha₂ : ⟪perpUnit2 (unitCircleMap q.2).1, lam₂ - lam₁⟫_ℝ ≠ 0 := by
      have hp := conventionalFanbeamKernel_pos_of_mem_second_rayDomain hΩ hprod.2
      rw [conventionalFanbeamKernel_apply, inv_pos] at hp; exact hp.ne'
    rw [fanbeamPair_rayPairKernelRatio_eq hΩ hq, conventionalFanbeamKernel_apply,
      conventionalFanbeamKernel_apply]; field_simp

/-- Complete characterization of all projection kernel pairs for `fanbeamPair` up to $c \ne 0$. -/
theorem isProjKernelPair_fanbeamPair_iff
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (V₁ V₂ : ℝ → ℝ) :
    (fanbeamPair Ω lam₁ lam₂ hΩ).IsProjKernelPair V₁ V₂ ↔
      ∃ c : ℝ, c ≠ 0 ∧
        (V₁ =ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain]
          fun r₁ ↦ c * conventionalFanbeamKernel lam₁ lam₂ r₁) ∧
        (V₂ =ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain]
          fun r₂ ↦ c * conventionalFanbeamKernel lam₁ lam₂ r₂) :=
  ⟨fun h ↦ (isProjKernelPair_fanbeamPair hΩ).exists_const_mul_ae_eq h,
    fun ⟨_, hc, h₁, h₂⟩ ↦ ((isProjKernelPair_fanbeamPair hΩ).const_smul hc).congr_ae
      h₁.symm h₂.symm⟩

/-- One-sided nonnegative nonzero signals $(g_1, g_2)$ with $g_1 = 0$ a.e. on $R_1$ lie outside
`Set.range (fanbeamPair Ω lam₁ lam₂ hΩ).eval`. -/
theorem notMem_range_fanbeamPair_eval (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : g₁ =ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).first.rayDomain] 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain] g₂)
    (hg₂_ne : ¬(g₂ =ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain] 0)) :
    (g₁, g₂) ∉ Set.range (fanbeamPair Ω lam₁ lam₂ hΩ).eval :=
  (isProjKernelPair_fanbeamPair hΩ).notMem_range_eval_of_ae_zero_left_nonneg_right
    hg₁ hg₂_nonneg hg₂_ne
end ConventionalKernelAPI

section InconceivableContrast
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}

/-- **Inconceivable-Data Separation**: under `IsFanbeamGeometry Ω lam₁ lam₂` and $\omega \ne 0$, any
$g \in L^2(R_1) \times L^2(R_2)$ with $g_1 = 0$, $g_2 \ge 0$ a.e. on $R_2$, and $g_2 \ne 0$ in
$L^2(R_2)$ has strictly positive uniform $L^2$ distance from `(fanbeamPair Ω lam₁ lam₂ hΩ).toLp2`
yet admits arbitrary $\delta$-approximation under `(expFanbeamPair Ω lam₁ lam₂ ω hΩ).toLp2`. -/
theorem inconceivable_data_fanbeam_vs_expFanbeam
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0)
    {g : ProjPairLp2 (fanbeamPair Ω lam₁ lam₂ hΩ)} (hg₁ : (WithLp.ofLp g).1 = 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).second.rayDomain]
      (WithLp.ofLp g).2)
    (hg₂_ne : (WithLp.ofLp g).2 ≠ 0) :
    (∃ δ₀ > 0, ∀ f : 𝓓(Ω, ℝ), δ₀ ≤ ‖g - (fanbeamPair Ω lam₁ lam₂ hΩ).toLp2 f‖) ∧
      (∀ {δ : ℝ}, 0 < δ →
        ∃ f : 𝓓(Ω, ℝ),
          ‖(projPairLp2_expFanbeamPair_eq_fanbeamPair Ω lam₁ lam₂ ω hΩ).symm ▸ g -
            (expFanbeamPair Ω lam₁ lam₂ ω hΩ).toLp2 f‖ ≤ δ) :=
  ⟨(isProjKernelPair_fanbeamPair hΩ).exists_pos_le_norm_sub_toLp2_of_memLp_two
      (memLp_conventionalFanbeamKernel_two_first hΩ)
      (memLp_conventionalFanbeamKernel_two_second hΩ) hg₁ hg₂_nonneg hg₂_ne,
    fun hδ ↦ exists_norm_sub_expFanbeamPair_toLp2_le hΩ hω _ hδ⟩

/-- Swapped-pair counterpart of `inconceivable_data_fanbeam_vs_expFanbeam`. -/
theorem inconceivable_data_fanbeam_vs_expFanbeam_swap
    (hΩ : IsFanbeamGeometry Ω lam₁ lam₂) (hω : ω ≠ 0)
    {g : ProjPairLp2 (fanbeamPair Ω lam₁ lam₂ hΩ).swap} (hg₁ : (WithLp.ofLp g).1 = 0)
    (hg₂_nonneg : 0 ≤ᵐ[volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).swap.second.rayDomain]
      (WithLp.ofLp g).2)
    (hg₂_ne : (WithLp.ofLp g).2 ≠ 0) :
    (∃ δ₀ > 0, ∀ f : 𝓓(Ω, ℝ), δ₀ ≤ ‖g - (fanbeamPair Ω lam₁ lam₂ hΩ).swap.toLp2 f‖) ∧
      (∀ {δ : ℝ}, 0 < δ →
        ∃ f : 𝓓(Ω, ℝ),
          ‖(projPairLp2_expFanbeamPair_swap_eq_fanbeamPair_swap Ω lam₁ lam₂ ω hΩ).symm ▸ g -
            (expFanbeamPair Ω lam₁ lam₂ ω hΩ).swap.toLp2 f‖ ≤ δ) := by
  let _ : IsCurveIndependent (fanbeamPair Ω lam₁ lam₂ hΩ).swap :=
    (fanbeamPair Ω lam₁ lam₂ hΩ).isCurveIndependent_swap
  have hkp := ((fanbeamPair Ω lam₁ lam₂ hΩ).isProjKernelPair_swap_iff _ _).mpr
    (isProjKernelPair_fanbeamPair hΩ)
  have hmem₁ : MemLp (conventionalFanbeamKernel lam₁ lam₂) 2
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).swap.first.rayDomain) := by
    rw [ProjPairOperator.swap_first]; exact memLp_conventionalFanbeamKernel_two_second hΩ
  have hmem₂ : MemLp (conventionalFanbeamKernel lam₁ lam₂) 2
      (volume.restrict (fanbeamPair Ω lam₁ lam₂ hΩ).swap.second.rayDomain) := by
    rw [ProjPairOperator.swap_second]; exact memLp_conventionalFanbeamKernel_two_first hΩ
  exact ⟨hkp.exists_pos_le_norm_sub_toLp2_of_memLp_two
      hmem₁ hmem₂ hg₁ hg₂_nonneg hg₂_ne,
    fun hδ ↦ ProjPairOperator.exists_norm_sub_toLp2_le_of_not_exists_projKernelPair
      (not_exists_projKernelPair_expFanbeamPair_swap hΩ hω) _ hδ⟩
end InconceivableContrast
end ConventionalFanbeamAndContrast

/-! ### 2. Intended-Domain Witnesses and the SPECT Numerical Experiment -/
section IntendedDomainWitnesses
private lemma inner_perpUnit2_plane (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit2 u, v⟫_ℝ = -u 1 * v 0 + u 0 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, RCLike.inner_apply,
    RCLike.conj_to_real]; ring

private lemma norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma continuous_euclid_zero : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
  continuous_fst.comp planarEuclideanEquiv.symm.continuous

private lemma continuous_euclid_one : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
  continuous_snd.comp planarEuclideanEquiv.symm.continuous

/-- Open unit disk centered at $(2, 0) \in \mathbb{R}^2$ inside $H((0, -2), (0, 2))$. -/
noncomputable def fanbeamBallOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (planarEuclideanEquiv (2, 0)) 1, Metric.isOpen_ball⟩

lemma fanbeamBallOpens_def :
    fanbeamBallOpens = ⟨Metric.ball (planarEuclideanEquiv (2, 0)) 1, Metric.isOpen_ball⟩ := by
  unfold fanbeamBallOpens; rfl

@[simp, grind =] theorem coe_fanbeamBallOpens :
    (fanbeamBallOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.ball (planarEuclideanEquiv (2, 0)) 1 := by
  rw [fanbeamBallOpens_def]; rfl

@[simp, grind =] theorem mem_fanbeamBallOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fanbeamBallOpens ↔ dist x (planarEuclideanEquiv (2, 0)) < 1 := by
  rw [← SetLike.mem_coe, coe_fanbeamBallOpens]; rfl

/-- `fanbeamBallOpens` with sources $(0, -2)$ and $(0, 2)$ satisfies `IsFanbeamGeometry`. -/
theorem isFanbeamGeometry_fanbeamBallOpens :
    IsFanbeamGeometry fanbeamBallOpens
      (planarEuclideanEquiv (0, -2)) (planarEuclideanEquiv (0, 2)) := by
  rw [isFanbeamGeometry_def, coe_fanbeamBallOpens]
  refine ⟨fun h ↦ by have h1 := congrArg (fun z ↦ z 1) h; norm_num at h1, Metric.isBounded_ball,
    ⟨Metric.nonempty_ball.mpr zero_lt_one, (convex_ball _ _).isPreconnected⟩, fun x hx ↦ ?_⟩
  have hcb := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  rw [dist_eq_norm] at hcb
  have hsq : (x 0 - 2) ^ 2 + x 1 ^ 2 ≤ 1 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) hcb 2; rw [norm_sq_plane] at hn; simpa using hn
  rw [mem_fanbeamHalfPlane_iff, inner_perpUnit2_plane]; simp; nlinarith

/-- SPECT numerical-experiment imaging domain
$\Omega = \{(x_0, x_1) \in (-35, 35)^2 \mid |x_1| < \frac{5}{12}(x_0 + 80),\
|x_0| < \frac{5}{12}(80 - x_1)\}$. -/
noncomputable def spectExperimentOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | |x 0| < 35 ∧ |x 1| < 35 ∧
    |x 1| < (5 / 12 : ℝ) * (x 0 + 80) ∧ |x 0| < (5 / 12 : ℝ) * (80 - x 1)}, by
    have hc0 := continuous_euclid_zero; have hc1 := continuous_euclid_one
    exact (isOpen_lt (continuous_abs.comp hc0) continuous_const).inter <|
      (isOpen_lt (continuous_abs.comp hc1) continuous_const).inter <|
      (isOpen_lt (continuous_abs.comp hc1)
        (continuous_const.mul (hc0.add continuous_const))).inter <|
      isOpen_lt (continuous_abs.comp hc0) (continuous_const.mul (continuous_const.sub hc1))⟩

lemma spectExperimentOpens_def : (spectExperimentOpens : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | |x 0| < 35 ∧ |x 1| < 35 ∧
      |x 1| < (5 / 12 : ℝ) * (x 0 + 80) ∧ |x 0| < (5 / 12 : ℝ) * (80 - x 1)} := by
  unfold spectExperimentOpens; rfl

@[simp, grind =] theorem coe_spectExperimentOpens :
    (spectExperimentOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | |x 0| < 35 ∧ |x 1| < 35 ∧
        |x 1| < (5 / 12 : ℝ) * (x 0 + 80) ∧ |x 0| < (5 / 12 : ℝ) * (80 - x 1)} :=
  spectExperimentOpens_def

@[simp, grind =] theorem mem_spectExperimentOpens_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ spectExperimentOpens ↔ |x 0| < 35 ∧ |x 1| < 35 ∧
      |x 1| < (5 / 12 : ℝ) * (x 0 + 80) ∧ |x 0| < (5 / 12 : ℝ) * (80 - x 1) := by
  rw [← SetLike.mem_coe, coe_spectExperimentOpens]; rfl

/-- The origin $0 \in \mathbb{R}^2$ lies inside `spectExperimentOpens`. -/
theorem zero_mem_spectExperimentOpens : (0 : EuclideanSpace ℝ (Fin 2)) ∈ spectExperimentOpens := by
  rw [mem_spectExperimentOpens_iff]; norm_num

/-- Left SPECT source position $(-80, 0) \in \mathbb{R}^2$. -/
noncomputable def spectSourceLeft : EuclideanSpace ℝ (Fin 2) := planarEuclideanEquiv (-80, 0)

lemma spectSourceLeft_def : spectSourceLeft = planarEuclideanEquiv (-80, 0) := by
  unfold spectSourceLeft; rfl

@[simp, grind =] theorem spectSourceLeft_zero : spectSourceLeft 0 = -80 := by
  rw [spectSourceLeft_def]; simp

@[simp, grind =] theorem spectSourceLeft_one : spectSourceLeft 1 = 0 := by
  rw [spectSourceLeft_def]; simp

/-- Top SPECT source position $(0, 80) \in \mathbb{R}^2$. -/
noncomputable def spectSourceTop : EuclideanSpace ℝ (Fin 2) := planarEuclideanEquiv (0, 80)

lemma spectSourceTop_def : spectSourceTop = planarEuclideanEquiv (0, 80) := by
  unfold spectSourceTop; rfl

@[simp, grind =] theorem spectSourceTop_zero : spectSourceTop 0 = 0 := by
  rw [spectSourceTop_def]; simp

@[simp, grind =] theorem spectSourceTop_one : spectSourceTop 1 = 80 := by
  rw [spectSourceTop_def]; simp

/-- SPECT water attenuation coefficient $\omega = -0.154\,\mathrm{cm}^{-1}$ at $140\,\mathrm{keV}$.
-/
noncomputable def spectWaterAttenuation : ℝ := -154 / 1000

lemma spectWaterAttenuation_def : spectWaterAttenuation = -154 / 1000 := by
  unfold spectWaterAttenuation; rfl

/-- `spectWaterAttenuation` is nonzero. -/
theorem spectWaterAttenuation_ne_zero : spectWaterAttenuation ≠ 0 := by
  rw [spectWaterAttenuation_def]; norm_num

/-- Ordering the SPECT sources as $((0, 80), (-80, 0))$ places `spectExperimentOpens` in the
opposite half-plane rather than `fanbeamHalfPlane spectSourceTop spectSourceLeft`. -/
theorem not_isFanbeamGeometry_spectExperimentOpens_swapped :
    ¬IsFanbeamGeometry spectExperimentOpens spectSourceTop spectSourceLeft := by
  intro h; have h0 := h.subset_fanbeamHalfPlane zero_mem_spectExperimentOpens
  rw [mem_fanbeamHalfPlane_iff, inner_perpUnit2_plane] at h0; simp at h0; linarith

private lemma convex_spectExperimentOpens :
    Convex ℝ (spectExperimentOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx y hy a b ha hb hab; rw [coe_spectExperimentOpens, Set.mem_ofPred_eq] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h0, h1]
  have habs : ∀ {u v c d : ℝ}, |u| < c → |v| < d → |a * u + b * v| < a * c + b * d := by
    intro u v c d hu hv
    have htri : |a * u + b * v| ≤ a * |u| + b * |v| := (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp only [zero_mul, zero_add, hb1, one_mul] at htri ⊢; exact lt_of_le_of_lt htri hv
    · exact lt_of_le_of_lt htri (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha_pos)
        (mul_le_mul_of_nonneg_left hv.le hb))
  exact ⟨by simpa [← add_mul, hab] using habs hx.1 hy.1,
    by simpa [← add_mul, hab] using habs hx.2.1 hy.2.1,
    lt_of_lt_of_eq (habs hx.2.2.1 hy.2.2.1) (by linear_combination (5 / 12 * 80) * hab),
    lt_of_lt_of_eq (habs hx.2.2.2 hy.2.2.2) (by linear_combination (5 / 12 * 80) * hab)⟩

/-- `spectExperimentOpens` with sources `spectSourceLeft = (-80, 0)` and `spectSourceTop = (0, 80)`
satisfies `IsFanbeamGeometry`. -/
theorem isFanbeamGeometry_spectExperimentOpens :
    IsFanbeamGeometry spectExperimentOpens spectSourceLeft spectSourceTop := by
  rw [isFanbeamGeometry_def]
  refine ⟨fun h ↦ by
      have h0 := congrArg (fun z ↦ z 0) h
      simp only [spectSourceLeft_zero, spectSourceTop_zero] at h0; norm_num at h0, ?_,
    ⟨⟨0, zero_mem_spectExperimentOpens⟩, convex_spectExperimentOpens.isPreconnected⟩, ?_⟩
  · refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 60)).subset
      fun x hx ↦ mem_ball_zero_iff.mpr ?_
    rw [coe_spectExperimentOpens, Set.mem_ofPred_eq] at hx
    have hsq : ‖x‖ ^ 2 < 60 ^ 2 := by
      rw [norm_sq_plane]
      have hx0 : |x 0| < 35 := hx.1
      have hx1 : |x 1| < 35 := hx.2.1
      nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  · let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 35 ∧ |x 1| ≤ 35}
    have hF_closed : IsClosed F :=
      (isClosed_le (continuous_abs.comp continuous_euclid_zero) continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_euclid_one) continuous_const)
    have hcl_F : closure (spectExperimentOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ F :=
      closure_minimal (fun _ hy ↦ by
        rw [coe_spectExperimentOpens, Set.mem_ofPred_eq] at hy; exact ⟨hy.1.le, hy.2.1.le⟩)
        hF_closed
    intro x hx; obtain ⟨hx0, hx1⟩ := hcl_F hx
    rw [mem_fanbeamHalfPlane_iff, inner_perpUnit2_plane]
    simp only [PiLp.sub_apply, spectSourceTop_zero, spectSourceTop_one,
      spectSourceLeft_zero, spectSourceLeft_one]
    linarith [(abs_le.mp hx0).1, (abs_le.mp hx1).2]

/-- The canonical base angle for `(spectSourceLeft, spectSourceTop)` equals $3\pi / 4$. -/
theorem fanbeamBaseAngle_spectSources :
    fanbeamBaseAngle spectSourceLeft spectSourceTop = 3 * Real.pi / 4 := by
  rw [fanbeamBaseAngle_def]
  have hvec : perpUnit2 (spectSourceTop - spectSourceLeft) =
      (80 * Real.sqrt 2) • (unitCircleMap (3 * Real.pi / 4)).1 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    apply PiLp.ext; intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, perpUnit2_ofLp_zero, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, unitCircleMap_ofLp_zero, hcos]
      change -(spectSourceTop 1 - spectSourceLeft 1) = _
      rw [spectSourceTop_one, spectSourceLeft_one]; nlinarith [hsq2]
    · simp only [Fin.mk_one, Fin.isValue, perpUnit2_ofLp_one, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, unitCircleMap_ofLp_one, hsin]
      change spectSourceTop 0 - spectSourceLeft 0 = _
      rw [spectSourceTop_zero, spectSourceLeft_zero]; nlinarith [hsq2]
  rw [hvec]; exact shiftedArg_smul_unitCircleMap (by positivity)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Conventional SPECT fanbeam pair $(\mathcal{F}_{(0, 80)}, \mathcal{F}_{(-80, 0)})$. -/
noncomputable def spectFanbeamPair : ProjPairOperator spectExperimentOpens :=
  (fanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop
    isFanbeamGeometry_spectExperimentOpens).swap

lemma spectFanbeamPair_def : spectFanbeamPair =
    (fanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop
      isFanbeamGeometry_spectExperimentOpens).swap := by
  unfold spectFanbeamPair; rfl

/-- Exponential SPECT fanbeam pair $(\mathcal{E}_{(0, 80), \omega}, \mathcal{E}_{(-80, 0), \omega})$
at $\omega = -0.154$. -/
noncomputable def spectExpFanbeamPair : ProjPairOperator spectExperimentOpens :=
  (expFanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop spectWaterAttenuation
    isFanbeamGeometry_spectExperimentOpens).swap

lemma spectExpFanbeamPair_def : spectExpFanbeamPair =
    (expFanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop spectWaterAttenuation
      isFanbeamGeometry_spectExperimentOpens).swap := by
  unfold spectExpFanbeamPair; rfl

/-- `spectExpFanbeamPair` and `spectFanbeamPair` share the exact same product $L^2$ codomain. -/
theorem projPairLp2_spectExpFanbeamPair_eq_spectFanbeamPair :
    ProjPairLp2 spectExpFanbeamPair = ProjPairLp2 spectFanbeamPair := by
  rw [spectExpFanbeamPair_def, spectFanbeamPair_def]
  exact projPairLp2_expFanbeamPair_swap_eq_fanbeamPair_swap
    spectExperimentOpens spectSourceLeft spectSourceTop spectWaterAttenuation
    isFanbeamGeometry_spectExperimentOpens

/-- Ray angle $2\pi$ belongs to the second ray domain of `spectFanbeamPair`. -/
theorem two_pi_mem_spectFanbeamPair_second_rayDomain :
    2 * Real.pi ∈ spectFanbeamPair.second.rayDomain := by
  have hmem := spectFanbeamPair.second.rayInv_mem_rayDomain zero_mem_spectExperimentOpens
  have hvec : (0 : EuclideanSpace ℝ (Fin 2)) - spectSourceLeft =
      (80 : ℝ) • (unitCircleMap (2 * Real.pi)).1 := by
    apply PiLp.ext; intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply,
        smul_eq_mul, unitCircleMap_ofLp_zero, Real.cos_two_pi, mul_one]
      change 0 - spectSourceLeft 0 = 80; simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply,
        smul_eq_mul, unitCircleMap_ofLp_one, Real.sin_two_pi, mul_zero]
      change 0 - spectSourceLeft 1 = 0; simp
  have hray : spectFanbeamPair.second.rayInv 0 = 2 * Real.pi := by
    rw [spectFanbeamPair_def, ProjPairOperator.swap_second, fanbeamPair_first,
      fanbeamSingleProj_rayInv, fanbeamBaseAngle_spectSources, hvec]
    exact shiftedArg_smul_unitCircleMap (by norm_num)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rwa [← hray]

/-- Nonnegative second-detector SPECT test profile $g_2(r) = \frac{1}{4} - 9\tan^2(r)$ on
$|r - 2\pi| < \arctan(1/6)$ and $0$ otherwise. -/
noncomputable def spectSignalG2 (r : ℝ) : ℝ :=
  if |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ) then 1 / 4 - 9 * Real.tan r ^ 2 else 0

lemma spectSignalG2_def (r : ℝ) : spectSignalG2 r =
    if |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ) then 1 / 4 - 9 * Real.tan r ^ 2 else 0 := by
  unfold spectSignalG2; rfl

@[simp, grind =] theorem spectSignalG2_two_pi : spectSignalG2 (2 * Real.pi) = 1 / 4 := by
  have htan : Real.tan (2 * Real.pi) = 0 := by
    rw [show 2 * Real.pi = Real.pi + Real.pi by ring, Real.tan_add_pi, Real.tan_pi]
  simp [spectSignalG2_def, htan]

/-- On $|r - 2\pi| < \arctan(1/6)$, `spectSignalG2 r` is strictly positive. -/
theorem spectSignalG2_pos_of_abs_lt {r : ℝ} (hr : |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)) :
    0 < spectSignalG2 r := by
  simp only [spectSignalG2_def, hr, ↓reduceIte]
  let α := r - 2 * Real.pi
  have htan_eq : Real.tan r = Real.tan α := by
    rw [show r = α + Real.pi + Real.pi by simp [α]; ring, Real.tan_add_pi, Real.tan_add_pi]
  have ha_lt := Real.arctan_lt_pi_div_two (1 / 6 : ℝ); have hα_bds := abs_lt.mp hr
  have htan_α : Real.arctan (Real.tan α) = α := Real.arctan_tan (by linarith) (by linarith)
  have hlt1 : -(1 / 6 : ℝ) < Real.tan α :=
    Real.arctan_lt_arctan_iff.mp (by rw [Real.arctan_neg, htan_α]; exact hα_bds.1)
  have hlt2 : Real.tan α < 1 / 6 :=
    Real.arctan_lt_arctan_iff.mp (by rw [htan_α]; exact hα_bds.2)
  rw [htan_eq]; nlinarith

/-- `spectSignalG2` is nonnegative everywhere on $\mathbb{R}$. -/
theorem spectSignalG2_nonneg (r : ℝ) : 0 ≤ spectSignalG2 r := by
  by_cases hr : |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)
  · exact (spectSignalG2_pos_of_abs_lt hr).le
  · simp only [spectSignalG2_def, hr, ↓reduceIte]; exact le_rfl

/-- `spectSignalG2` is bounded above by $1/4$ everywhere on $\mathbb{R}$. -/
theorem spectSignalG2_le_quarter (r : ℝ) : spectSignalG2 r ≤ 1 / 4 := by
  rw [spectSignalG2_def]; split_ifs
  · nlinarith [sq_nonneg (Real.tan r)]
  · norm_num

private lemma measurable_spectSignalG2 : Measurable spectSignalG2 := by
  have heq : spectSignalG2 =
      {r : ℝ | |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)}.indicator
        (fun r ↦ 1 / 4 - 9 * (Real.sin r / Real.cos r) ^ 2) := by
    ext r; by_cases hr : |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)
    · rw [spectSignalG2_def, indicator_of_mem hr]
      simp only [hr, ↓reduceIte, Real.tan_eq_sin_div_cos]
    · rw [spectSignalG2_def, indicator_of_notMem hr]; simp only [hr, ↓reduceIte]
  rw [heq]
  have hopen : IsOpen {r : ℝ | |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  exact (measurable_const.sub (measurable_const.mul
    ((Real.continuous_sin.measurable.div Real.continuous_cos.measurable).pow_const 2))).indicator
    hopen.measurableSet

/-- `spectSignalG2` is square-integrable (`MemLp 2`) on `spectFanbeamPair.second.rayDomain`. -/
theorem memLp_spectSignalG2_two :
    MemLp spectSignalG2 2 (volume.restrict spectFanbeamPair.second.rayDomain) := by
  refine (memLp_top_of_bound measurable_spectSignalG2.aestronglyMeasurable (1 / 4)
    (ae_of_all _ fun r ↦ ?_)).mono_exponent le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (spectSignalG2_nonneg r)]; exact spectSignalG2_le_quarter r

/-- Concrete $L^2$ inconceivable data pair $(0, g_2)$ on `spectFanbeamPair`. -/
noncomputable def spectInconceivableData : ProjPairLp2 spectFanbeamPair :=
  WithLp.toLp 2 (0, memLp_spectSignalG2_two.toLp spectSignalG2)

lemma spectInconceivableData_def : spectInconceivableData =
    WithLp.toLp 2 (0, memLp_spectSignalG2_two.toLp spectSignalG2) := by
  unfold spectInconceivableData; rfl

@[grind =] theorem spectInconceivableData_fst :
    (WithLp.ofLp spectInconceivableData).1 = 0 := by
  rw [spectInconceivableData_def]

@[grind =] theorem spectInconceivableData_snd :
    (WithLp.ofLp spectInconceivableData).2 = memLp_spectSignalG2_two.toLp spectSignalG2 := by
  rw [spectInconceivableData_def]

/-- The second $L^2$ component of `spectInconceivableData` is nonzero. -/
theorem spectInconceivableData_snd_ne_zero :
    (WithLp.ofLp spectInconceivableData).2 ≠ 0 := by
  intro h0
  have hae : spectSignalG2 =ᵐ[volume.restrict spectFanbeamPair.second.rayDomain] 0 := by
    have hcoe := memLp_spectSignalG2_two.coeFn_toLp
    rw [← spectInconceivableData_snd, h0] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 _)
  let W : Set ℝ := spectFanbeamPair.second.rayDomain ∩
    {r : ℝ | |r - 2 * Real.pi| < Real.arctan (1 / 6 : ℝ)}
  have hW_open : IsOpen W := spectFanbeamPair.second.isOpen_rayDomain.inter
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const)
  have hW_ne : W.Nonempty := ⟨2 * Real.pi, two_pi_mem_spectFanbeamPair_second_rayDomain, by simp⟩
  have hnull : volume {r : ℝ | ¬(r ∈ spectFanbeamPair.second.rayDomain → spectSignalG2 r = 0)} =
      0 := ae_iff.mp
        ((ae_restrict_iff' spectFanbeamPair.second.isOpen_rayDomain.measurableSet).mp hae)
  have hsub : W ⊆ {r : ℝ | ¬(r ∈ spectFanbeamPair.second.rayDomain → spectSignalG2 r = 0)} :=
    fun _ ⟨hrR, hrI⟩ himp ↦ (spectSignalG2_pos_of_abs_lt hrI).ne' (himp hrR)
  exact hW_open.measure_ne_zero volume hW_ne (measure_mono_null hsub hnull)

private lemma isCurveIndependent_spectFanbeamPair : IsCurveIndependent spectFanbeamPair := by
  rw [spectFanbeamPair_def]
  exact (fanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop
    isFanbeamGeometry_spectExperimentOpens).isCurveIndependent_swap

private lemma isCurveIndependent_spectExpFanbeamPair : IsCurveIndependent spectExpFanbeamPair := by
  rw [spectExpFanbeamPair_def]
  exact (expFanbeamPair spectExperimentOpens spectSourceLeft spectSourceTop
    spectWaterAttenuation isFanbeamGeometry_spectExperimentOpens).isCurveIndependent_swap

private lemma isProjKernelPair_spectFanbeamPair :
    spectFanbeamPair.IsProjKernelPair
      (conventionalFanbeamKernel spectSourceLeft spectSourceTop)
      (conventionalFanbeamKernel spectSourceLeft spectSourceTop) := by
  rw [spectFanbeamPair_def, ProjPairOperator.isProjKernelPair_swap_iff]
  exact isProjKernelPair_fanbeamPair isFanbeamGeometry_spectExperimentOpens

private lemma not_exists_projKernelPair_spectExpFanbeamPair :
    ¬∃ V₁ V₂, spectExpFanbeamPair.IsProjKernelPair V₁ V₂ := by
  rw [spectExpFanbeamPair_def]
  exact not_exists_projKernelPair_expFanbeamPair_swap
    isFanbeamGeometry_spectExperimentOpens spectWaterAttenuation_ne_zero

/-- **Unconditional SPECT Inconceivable-Data Separation**: on `spectExperimentOpens` with sources
$(0, 80)$ and $(-80, 0)$, `spectInconceivableData` simultaneously has strictly positive uniform
$L^2$ distance from `spectFanbeamPair.toLp2` and admits arbitrary $\delta$-approximation under
`spectExpFanbeamPair` at water attenuation $\omega = -0.154$. -/
theorem spect_inconceivable_data_contrast :
    (∃ δ₀ > 0, ∀ f : 𝓓(spectExperimentOpens, ℝ),
      δ₀ ≤ ‖spectInconceivableData - spectFanbeamPair.toLp2 f‖) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∃ f : 𝓓(spectExperimentOpens, ℝ),
        ‖projPairLp2_spectExpFanbeamPair_eq_spectFanbeamPair.symm ▸ spectInconceivableData -
          spectExpFanbeamPair.toLp2 f‖ ≤ δ) := by
  let _ := isCurveIndependent_spectFanbeamPair
  let _ := isCurveIndependent_spectExpFanbeamPair
  have hg₂_nonneg : 0 ≤ᵐ[volume.restrict spectFanbeamPair.second.rayDomain]
      (WithLp.ofLp spectInconceivableData).2 := by
    rw [spectInconceivableData_snd]
    filter_upwards [memLp_spectSignalG2_two.coeFn_toLp] with r hr
    change 0 ≤ (memLp_spectSignalG2_two.toLp spectSignalG2) r
    rw [hr]; exact spectSignalG2_nonneg r
  have hmem₁ : MemLp (conventionalFanbeamKernel spectSourceLeft spectSourceTop) 2
      (volume.restrict spectFanbeamPair.first.rayDomain) := by
    rw [spectFanbeamPair_def, ProjPairOperator.swap_first]
    exact memLp_conventionalFanbeamKernel_two_second isFanbeamGeometry_spectExperimentOpens
  have hmem₂ : MemLp (conventionalFanbeamKernel spectSourceLeft spectSourceTop) 2
      (volume.restrict spectFanbeamPair.second.rayDomain) := by
    rw [spectFanbeamPair_def, ProjPairOperator.swap_second]
    exact memLp_conventionalFanbeamKernel_two_first isFanbeamGeometry_spectExperimentOpens
  refine ⟨isProjKernelPair_spectFanbeamPair.exists_pos_le_norm_sub_toLp2_of_memLp_two
      hmem₁ hmem₂ spectInconceivableData_fst hg₂_nonneg spectInconceivableData_snd_ne_zero,
    fun {δ} hδ ↦ ProjPairOperator.exists_norm_sub_toLp2_le_of_not_exists_projKernelPair
      not_exists_projKernelPair_spectExpFanbeamPair
      (projPairLp2_spectExpFanbeamPair_eq_spectFanbeamPair.symm ▸ spectInconceivableData) hδ⟩
end IntendedDomainWitnesses

end Papers.arxiv_2510_07480
