module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.GradientBarrier
public import Papers.arxiv_2509_21604.GradientFlowBarrier

import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2509_21604.ChartToManifold

/-!
# Zero-Locus Bijection, Unrestricted Radial Bounds, and Critical-Point Failure

Complementary estimates for the regular zero hypersurface $\Sigma_0 \subset D$ and its tubular
neighborhood $U_\Theta(\Sigma_0)$, following Alexey Elokhin, *Asymptotics for a class of singular
integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), Section 2:

* `Papers.arxiv_2509_21604.normalParamMap_bijOn`: full bijection of the normal parametrization
  map `\pi : \Sigma_0 \times (-\Theta, \Theta) \to U_\Theta(\Sigma_0)` (`Lemma 2.1`).
* `Papers.arxiv_2509_21604.lintegral_regularZeroEuclidean_sdiff_ball_le_full` and
  `Papers.arxiv_2509_21604.lintegral_regularZeroEuclidean_inter_ball_le_full`: unrestricted
  outer shell and inner ball bounds on `\Sigma_0 = \{x \in D \mid \Omega(x) = 0, \nabla\Omega(x)
  \neq 0\}` (`Lemma 2.3`, `\eqref{int_lemm}`, `\eqref{int_lemm_2}`).
* `Papers.arxiv_2509_21604.lintegral_rpow_neg_regularZeroEuclidean_lt_top` and
  `Papers.arxiv_2509_21604.integrable_rpow_neg_regularZeroEuclidean`: finiteness and
  integrability of `\|x_\xi\|^{-p}` on `\Sigma_0` for `p < d - q` (`\eqref{lemm_corollary}`).
* `Papers.arxiv_2509_21604.not_mem_tubularNeighborhood_zero_counterexample`: genuine-carrier
  counterexample in `\mathbb{R}^4` showing that the literal statement of `Lemma 2.4` without `x
  \neq 0` fails at the critical zero `x = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `Lemma 2.1`: `integrals_en_7_.tex` lines 180–196.
* `Lemma 2.3` and Corollary (`\label{lemm_int_over_sigma}`, `\eqref{int_lemm}`,
  `\eqref{int_lemm_2}`, `\eqref{lemm_corollary}`): `integrals_en_7_.tex` lines 279–310.
* `Lemma 2.4`: `integrals_en_7_.tex` lines 312–318.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section TubularBijection

variable {d : ℕ}

/-- **Lemma 2.1 (`\label{unique_param}`, full bijection)**: For any bounded
`D \subset \mathbb{R}^d` and `C^2` function `\Omega`, there exists `\Theta_0 > 0` such that for all
`\Theta \in (0, \Theta_0)`, `\pi(x_\xi, \theta) = x_\xi + \theta \nabla\Omega(x_\xi)` is a
bijection from
`{(x_\xi, \theta) \in \Sigma_0 \times (-\Theta, \Theta) \mid \pi(x_\xi, \theta) \in D}`
onto `U_\Theta(\Sigma_0)`. -/
theorem normalParamMap_bijOn {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 2 Ω) :
    ∃ Θ₀ > 0, ∀ Θ ∈ Ioo 0 Θ₀,
      Set.BijOn (normalParamMap Ω)
        {p : EuclideanSpace ℝ (Fin d) × ℝ |
          p ∈ regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ ∧ normalParamMap Ω p ∈ D}
        (tubularNeighborhood D Ω Θ) := by
  obtain ⟨Θ₀, hΘ₀, hinj⟩ := normalParamMap_injOn hD hΩ
  refine ⟨Θ₀, hΘ₀, fun Θ hΘ ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x₀, θ⟩ ⟨⟨hx₀, hθ⟩, hxD⟩
    exact mem_tubularNeighborhood.mpr ⟨hxD, x₀, hx₀, θ, hθ, rfl⟩
  · exact (hinj Θ hΘ).mono fun _ hp ↦ hp.1
  · rintro x hx
    obtain ⟨hxD, x₀, hx₀, θ, hθ, hpi⟩ := mem_tubularNeighborhood.mp hx
    exact ⟨(x₀, θ), ⟨⟨hx₀, hθ⟩, hpi.symm ▸ hxD⟩, hpi⟩

end TubularBijection

section UnrestrictedRadialBounds

variable {d : ℕ}

private lemma lintegral_regularZeroEuclidean_mono_open
    {D D' : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD'_open : IsOpen D')
    (hDD' : D ⊆ D') {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ S},
      f y.1 ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
      ∫⁻ z in {z : regularZeroEuclidean D' Ω | z.1 ∈ D ∩ S},
        f z.1 ∂euclideanHypersurfaceMeasure hD'_open hΩ := by
  let N₁ := regularZeroEuclidean D Ω
  let N₂ := regularZeroEuclidean D' Ω
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ := euclideanHypersurfaceChartedSpace hD'_open hΩ
  have _ := isManifold_regularZeroEuclidean hD_open hΩ
  have _ := isManifold_regularZeroEuclidean hD'_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 N₁ :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 N₂ :=
    (isManifold_regularZeroEuclidean hD'_open hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace N₁ := borel N₁
  let _ : MeasurableSpace N₂ := borel N₂
  have _ : BorelSpace N₁ := ⟨rfl⟩
  have _ : BorelSpace N₂ := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : N₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun z : N₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) z) :=
    ⟨(euclideanHypersurfaceMetric hD'_open hΩ).toRiemannianMetric⟩
  have h2_1 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : N₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ).inner y,
      (euclideanHypersurfaceMetric hD_open hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have h2_2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun z : N₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) z) :=
    ⟨fun z ↦ (euclideanHypersurfaceMetric hD'_open hΩ).inner z,
      (euclideanHypersurfaceMetric hD'_open hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : N₁ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    (h2_1.of_le zero_le_two).toIsContinuousRiemannianBundle
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun z : N₂ ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) z) :=
    (h2_2.of_le zero_le_two).toIsContinuousRiemannianBundle
  have hemb₁ := isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ
  have hemb₂ := isSmoothEmbedding_coe_regularZeroEuclidean hD'_open hΩ
  let Φ : N₁ → N₂ := fun y ↦ ⟨y.1, hDD' y.2.1, y.2.2⟩
  have hΦ_inj : Function.Injective Φ := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : N₂ ↦ z.1) h)
  have hΦ_open : IsOpenMap Φ := by
    intro U hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    have him : Φ '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (V ∩ D) := by
      ext z
      simp only [mem_image, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨y, hyV, rfl⟩
        exact ⟨hyV, y.2.1⟩
      · rintro ⟨hzV, hzD⟩
        exact ⟨⟨z.1, hzD, z.2.2⟩, hzV, rfl⟩
    rw [him]
    exact (hV.inter hD_open).preimage continuous_subtype_val
  have hΦ_diff : ContMDiff 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) 1 Φ := by
    rw [(hemb₂.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp]
    have hcomp : (Subtype.val : N₂ → EuclideanSpace ℝ (Fin d)) ∘ Φ =
        (Subtype.val : N₁ → EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcomp]
    exact hemb₁.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)
  have hΦ_iso : ∀ y : N₁, ∀ u v : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y,
      inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y v) = inner ℝ u v := by
    intro y u v
    change (euclideanHypersurfaceMetric hD'_open hΩ).inner (Φ y)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y v) =
      (euclideanHypersurfaceMetric hD_open hΩ).inner y u v
    rw [euclideanHypersurfaceMetric_inner hD'_open hΩ,
      euclideanHypersurfaceMetric_inner hD_open hΩ]
    have hmd₁ : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d)
        (Subtype.val : N₂ → EuclideanSpace ℝ (Fin d)) (Φ y) :=
      (hemb₂.contMDiff.mdifferentiable (by norm_cast)) (Φ y)
    have hmd₂ : MDifferentiableAt 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y :=
      (hΦ_diff y).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin (d - 1) → ℝ))
      (I' := 𝓘(ℝ, Fin (d - 1) → ℝ)) (I'' := 𝓡 d) y hmd₁ hmd₂
    have hval_comp : (Subtype.val : N₂ → EuclideanSpace ℝ (Fin d)) ∘ Φ =
        (Subtype.val : N₁ → EuclideanSpace ℝ (Fin d)) := rfl
    change inner ℝ ((mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val (Φ y) ∘SL
        mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y) u)
      ((mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val (Φ y) ∘SL
        mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, Fin (d - 1) → ℝ) Φ y) v) =
      inner ℝ (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val y u)
        (mfderiv 𝓘(ℝ, Fin (d - 1) → ℝ) (𝓡 d) Subtype.val y v)
    rw [← hcomp, hval_comp]
  have hΦ_emb : MeasurableEmbedding Φ := by
    refine Topology.IsEmbedding.measurableEmbedding ⟨Topology.IsInducing.mk ?_, hΦ_inj⟩
      (by simpa using (hΦ_open Set.univ isOpen_univ).measurableSet)
    rw [TopologicalSpace.ext_iff]
    intro U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨Φ '' U, hΦ_open U hU, Set.preimage_image_eq U hΦ_inj⟩, ?_⟩
    rintro ⟨V, hV, rfl⟩
    exact hV.preimage hΦ_diff.continuous
  have hmap_le : Measure.map Φ (euclideanHypersurfaceMeasure hD_open hΩ) ≤
      euclideanHypersurfaceMeasure hD'_open hΩ := by
    refine Measure.le_iff.mpr fun t ht ↦ ?_
    rw [Measure.map_apply hΦ_diff.continuous.measurable ht,
      euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ,
      euclideanHypersurfaceMeasure_eq_riemannianVolume hD'_open hΩ,
      riemannianVolume_eq_map_of_localIsometry hΦ_diff hΦ_inj hΦ_open hΦ_iso
        (ht.preimage hΦ_diff.continuous.measurable)]
    exact measure_mono (Set.image_preimage_subset Φ t)
  let s₁ : Set N₁ := {y : N₁ | y.1 ∈ S}
  have hs₁ : MeasurableSet s₁ := hS_meas.preimage continuous_subtype_val.measurable
  have him_eq : Φ '' s₁ = {z : N₂ | z.1 ∈ D ∩ S} := by
    ext z
    simp only [s₁, mem_image, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨y.2.1, hyS⟩
    · rintro ⟨hzD, hzS⟩
      exact ⟨⟨z.1, hzD, z.2.2⟩, hzS, rfl⟩
  have hfN₂ : Measurable (fun z : N₂ ↦ f z.1) := hf.comp continuous_subtype_val.measurable
  calc ∫⁻ y in s₁, f y.1 ∂euclideanHypersurfaceMeasure hD_open hΩ
      = ∫⁻ y : N₁, (Φ '' s₁).indicator (fun z : N₂ ↦ f z.1) (Φ y)
          ∂euclideanHypersurfaceMeasure hD_open hΩ := by
        rw [← lintegral_indicator hs₁]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ s₁
        · simp only [indicator_of_mem hy, indicator_of_mem (Set.mem_image_of_mem Φ hy)]
          rfl
        · have hnot : Φ y ∉ Φ '' s₁ := fun ⟨y', hy', heq⟩ ↦ hy (hΦ_inj heq ▸ hy')
          simp [hy, hnot]
    _ = ∫⁻ z : N₂, (Φ '' s₁).indicator (fun z : N₂ ↦ f z.1) z
          ∂Measure.map Φ (euclideanHypersurfaceMeasure hD_open hΩ) :=
        (lintegral_map (hfN₂.indicator (hΦ_emb.measurableSet_image.mpr hs₁))
          hΦ_emb.measurable).symm
    _ ≤ ∫⁻ z : N₂, (Φ '' s₁).indicator (fun z : N₂ ↦ f z.1) z
          ∂euclideanHypersurfaceMeasure hD'_open hΩ := lintegral_mono' hmap_le le_rfl
    _ = ∫⁻ z in {z : N₂ | z.1 ∈ D ∩ S}, f z.1 ∂euclideanHypersurfaceMeasure hD'_open hΩ := by
        rw [lintegral_indicator (hΦ_emb.measurableSet_image.mpr hs₁), him_eq]

private lemma lintegral_regularZeroEuclidean_le_ambient
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd : 1 ≤ d)
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    (p : ℝ) :
    ∃ K > 0, ∀ (S U : Set (EuclideanSpace ℝ (Fin d))),
      MeasurableSet S → MeasurableSet U →
      (∀ y ∈ D ∩ S, 0 < ‖y‖ →
        ∀ x : EuclideanSpace ℝ (Fin d),
          (1 / 2) * ‖y‖ ≤ ‖x‖ → ‖x‖ ≤ (3 / 2) * ‖y‖ → x ∈ U) →
      ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ S},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal K * ∫⁻ x in U, ENNReal.ofReal (‖x‖ ^ (-(p + q))) := by
  let D_big : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2
  have hD_big_open : IsOpen D_big := Metric.isOpen_ball
  have hD_big_bdd : Bornology.IsBounded D_big := Metric.isBounded_ball
  have hsub_big : D ⊆ D_big := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hD_unit x hx]
  let _ := euclideanHypersurfaceChartedSpace hD_big_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D_big Ω) := borel (regularZeroEuclidean D_big Ω)
  have _ : BorelSpace (regularZeroEuclidean D_big Ω) := ⟨rfl⟩
  obtain ⟨Θ₁, hΘ₁_mem, htub⟩ := tubular_lintegral_eq hD_big_open hD_big_bdd hΩ hd
  obtain ⟨Θ₂, hΘ₂_mem, C_μ, hC_μ1, hμ_bounds⟩ := normalJacobianFactor_bounds hD_big_bdd hΩ
  let Θ : ℝ := (1 / 2) * min Θ₁ (min Θ₂ (1 / (2 * (c_up + 1))))
  have hΘ_pos : 0 < Θ := by
    have : 0 < min Θ₁ (min Θ₂ (1 / (2 * (c_up + 1)))) :=
      lt_min hΘ₁_mem.1 (lt_min hΘ₂_mem.1 (by positivity))
    dsimp only [Θ]; linarith
  have hΘ_lt1 : Θ < Θ₁ := by
    have hle : min Θ₁ (min Θ₂ (1 / (2 * (c_up + 1)))) ≤ Θ₁ := min_le_left _ _
    dsimp only [Θ]; linarith [hΘ₁_mem.1]
  have hΘ_lt2 : Θ < Θ₂ := by
    have hle : min Θ₁ (min Θ₂ (1 / (2 * (c_up + 1)))) ≤ Θ₂ :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [Θ]; linarith [hΘ₂_mem.1]
  have hΘ_half : Θ ≤ 1 / (2 * (c_up + 1)) := by
    have hle : min Θ₁ (min Θ₂ (1 / (2 * (c_up + 1)))) ≤ 1 / (2 * (c_up + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp only [Θ]
    linarith [show (0 : ℝ) ≤ 1 / (2 * (c_up + 1)) by positivity]
  have hΘc : Θ * c_up ≤ 1 / 2 := by
    have h1 : Θ * (2 * (c_up + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c_up + 1))).mp hΘ_half
    have h2 : Θ * c_up ≤ Θ * (c_up + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hΘ_pos.le
    linarith
  let C_pt : ℝ := (max (2 ^ p) (2 ^ (-p))) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q)
  have hC_pt_pos : 0 < C_pt := by dsimp only [C_pt]; positivity
  refine ⟨(C_μ / (2 * Θ)) * C_pt, by positivity, fun S U hS_meas hU_meas hSU ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    U.indicator (fun x ↦ ENNReal.ofReal (C_pt * ‖x‖ ^ (-(p + q))))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_norm.pow_const _))).indicator hU_meas
  have htub_eq := htub Θ ⟨hΘ_pos, hΘ_lt1⟩ f hf_meas
  let S_big : Set (regularZeroEuclidean D_big Ω) :=
    {z : regularZeroEuclidean D_big Ω | z.1 ∈ D ∩ S}
  have hS_big_meas : MeasurableSet S_big :=
    (hD_open.measurableSet.inter hS_meas).preimage continuous_subtype_val.measurable
  have hfiber_bound : ∀ z ∈ S_big,
      ENNReal.ofReal (‖z.1‖ ^ (-p)) ≤
        ENNReal.ofReal (C_μ / (2 * Θ)) *
          ∫⁻ θ in Ioo (-Θ) Θ,
            D_big.indicator (fun x ↦
              ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
              (normalParamMap Ω (z.1, θ)) ∂volume := by
    intro z hzS
    obtain ⟨hzD, hzS'⟩ := hzS
    have hz_ne : z.1 ≠ 0 := by
      intro hz0
      have hN0 := (mem_regularZeroEuclidean.mp z.2).2.2
      have hup0 := hgrad_upper z.1 hzD
      rw [hz0, norm_zero, mul_zero, norm_le_zero_iff] at hup0
      rw [hz0] at hN0
      exact hN0 hup0
    have hz_norm_pos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz_ne
    have hz_norm_lt1 : ‖z.1‖ < 1 := hD_unit z.1 hzD
    have hinner_pt : ∀ θ ∈ Ioo (-Θ) Θ,
        ENNReal.ofReal (‖z.1‖ ^ (-p)) ≤
          ENNReal.ofReal C_μ *
            D_big.indicator (fun x ↦
              ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
              (normalParamMap Ω (z.1, θ)) := by
      intro θ hθ
      have habs_θ : |θ| < Θ := abs_lt.mpr hθ
      have hgrad_up : ‖normalVec Ω z.1‖ ≤ c_up * ‖z.1‖ := by
        rw [normalVec_def]
        exact hgrad_upper z.1 hzD
      have hstep_le : |θ| * ‖normalVec Ω z.1‖ ≤ (1 / 2) * ‖z.1‖ := by
        calc |θ| * ‖normalVec Ω z.1‖
            ≤ Θ * (c_up * ‖z.1‖) :=
              mul_le_mul habs_θ.le hgrad_up (norm_nonneg _) hΘ_pos.le
          _ = (Θ * c_up) * ‖z.1‖ := by ring
          _ ≤ (1 / 2) * ‖z.1‖ := mul_le_mul_of_nonneg_right hΘc (norm_nonneg _)
      set x := normalParamMap Ω (z.1, θ)
      have hx_diff : ‖x - z.1‖ ≤ (1 / 2) * ‖z.1‖ := by
        simpa [x, normalParamMap_def, norm_smul, Real.norm_eq_abs] using hstep_le
      have hx_lo : (1 / 2) * ‖z.1‖ ≤ ‖x‖ := by
        have := norm_sub_norm_le z.1 x
        rw [norm_sub_rev] at this
        linarith
      have hx_hi : ‖x‖ ≤ (3 / 2) * ‖z.1‖ := by
        have := norm_add_le z.1 (x - z.1)
        rw [add_sub_cancel] at this
        linarith
      have hx_pos : 0 < ‖x‖ := by linarith
      have hx_big : x ∈ D_big := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hxU : x ∈ U := hSU z.1 ⟨hzD, hzS'⟩ hz_norm_pos x hx_lo hx_hi
      rw [indicator_of_mem hx_big]
      simp only [f, indicator_of_mem hxU]
      have hμ_lo : C_μ⁻¹ ≤ normalJacobianFactor Ω z.1 θ :=
        (hμ_bounds Θ ⟨hΘ_pos, hΘ_lt2⟩ z.1 (hsub_big hzD) θ hθ).1
      have hN_lo : c_low * ‖z.1‖ ^ q ≤ ‖normalVec Ω z.1‖ := by
        rw [normalVec_def]
        exact hgrad_lower z.1 hzD
      have hzp_le : ‖z.1‖ ^ (-p) ≤ max (2 ^ p) (2 ^ (-p)) * ‖x‖ ^ (-p) := by
        by_cases hp0 : 0 ≤ p
        · have h1 : ‖x‖ ^ p ≤ (2 * ‖z.1‖) ^ p :=
            Real.rpow_le_rpow hx_pos.le (by linarith) hp0
          rw [Real.mul_rpow (by norm_num) hz_norm_pos.le] at h1
          have h2 : ‖z.1‖ ^ (-p) ≤ 2 ^ p * ‖x‖ ^ (-p) := by
            rw [Real.rpow_neg hz_norm_pos.le, Real.rpow_neg hx_pos.le,
              inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hz_norm_pos p),
              show 2 ^ p * (‖x‖ ^ p)⁻¹ * ‖z.1‖ ^ p = (2 ^ p * ‖z.1‖ ^ p) * (‖x‖ ^ p)⁻¹ by ring,
              le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx_pos p), one_mul]
            exact h1
          exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · push Not at hp0
          have h1 : ‖z.1‖ ^ (-p) ≤ (2 * ‖x‖) ^ (-p) :=
            Real.rpow_le_rpow hz_norm_pos.le (by linarith) (by linarith)
          rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hzq_le : ‖x‖ ^ q ≤ ((3 / 2 : ℝ) * ‖z.1‖) ^ q :=
        Real.rpow_le_rpow hx_pos.le hx_hi (by linarith)
      rw [Real.mul_rpow (by norm_num) hz_norm_pos.le] at hzq_le
      have hN_x : (c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖x‖ ^ q ≤ ‖normalVec Ω z.1‖ := by
        rw [mul_inv, inv_inv]
        calc c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ‖x‖ ^ q
            ≤ c_low * ((3 / 2 : ℝ) ^ q)⁻¹ * ((3 / 2 : ℝ) ^ q * ‖z.1‖ ^ q) :=
              mul_le_mul_of_nonneg_left hzq_le (by positivity)
          _ = c_low * ‖z.1‖ ^ q := by
              rw [← mul_assoc, mul_assoc c_low, inv_mul_cancel₀ (by positivity), mul_one]
          _ ≤ ‖normalVec Ω z.1‖ := hN_lo
      have hprod_ge : ‖z.1‖ ^ (-p) ≤
          C_μ * (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ *
            (C_pt * ‖x‖ ^ (-(p + q)))) := by
        have hx_split : ‖x‖ ^ (-(p + q)) = ‖x‖ ^ (-p) * ‖x‖ ^ (-q) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        rw [hx_split]
        have h1 : 1 ≤ C_μ * normalJacobianFactor Ω z.1 θ := by
          calc (1 : ℝ) = C_μ * C_μ⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
            _ ≤ C_μ * normalJacobianFactor Ω z.1 θ :=
              mul_le_mul_of_nonneg_left hμ_lo (by linarith)
        have h2 : 1 ≤ ‖normalVec Ω z.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖x‖ ^ (-q)) := by
          rw [Real.rpow_neg hx_pos.le]
          calc (1 : ℝ) = ((c_low⁻¹ * (3 / 2 : ℝ) ^ q)⁻¹ * ‖x‖ ^ q) *
                (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖x‖ ^ q)⁻¹) := by field_simp
            _ ≤ ‖normalVec Ω z.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * (‖x‖ ^ q)⁻¹) :=
                mul_le_mul_of_nonneg_right hN_x (by positivity)
        dsimp only [C_pt]
        calc ‖z.1‖ ^ (-p)
            ≤ max (2 ^ p) (2 ^ (-p)) * ‖x‖ ^ (-p) := hzp_le
          _ = (max (2 ^ p) (2 ^ (-p)) * ‖x‖ ^ (-p)) * 1 * 1 := by ring
          _ ≤ (max (2 ^ p) (2 ^ (-p)) * ‖x‖ ^ (-p)) *
                (C_μ * normalJacobianFactor Ω z.1 θ) *
                (‖normalVec Ω z.1‖ * (c_low⁻¹ * (3 / 2 : ℝ) ^ q * ‖x‖ ^ (-q))) := by
              gcongr
          _ = C_μ * (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ *
                (max (2 ^ p) (2 ^ (-p)) * (c_low⁻¹ * (3 / 2 : ℝ) ^ q) *
                  (‖x‖ ^ (-p) * ‖x‖ ^ (-q)))) := by ring
      have hfac_nn : 0 ≤ ‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ :=
        mul_nonneg (norm_nonneg _) (le_trans (by positivity) hμ_lo)
      rw [← ENNReal.ofReal_mul hfac_nn, ← ENNReal.ofReal_mul (by linarith : 0 ≤ C_μ)]
      exact ENNReal.ofReal_le_ofReal hprod_ge
    have hvol_Ioo : volume (Ioo (-Θ) Θ) = ENNReal.ofReal (2 * Θ) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hint_θ : ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖z.1‖ ^ (-p)) ≤
        ENNReal.ofReal C_μ *
          ∫⁻ θ in Ioo (-Θ) Θ,
            D_big.indicator (fun x ↦
              ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
              (normalParamMap Ω (z.1, θ)) ∂volume := by
      calc ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖z.1‖ ^ (-p))
          = ∫⁻ _ in Ioo (-Θ) Θ, ENNReal.ofReal (‖z.1‖ ^ (-p)) ∂volume := by
            rw [setLIntegral_const, hvol_Ioo, mul_comm]
        _ ≤ ∫⁻ θ in Ioo (-Θ) Θ,
              ENNReal.ofReal C_μ *
                D_big.indicator (fun x ↦
                  ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                  (normalParamMap Ω (z.1, θ)) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo hinner_pt
        _ = ENNReal.ofReal C_μ *
              ∫⁻ θ in Ioo (-Θ) Θ,
                D_big.indicator (fun x ↦
                  ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                  (normalParamMap Ω (z.1, θ)) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h2Θ_pos : 0 < 2 * Θ := mul_pos two_pos hΘ_pos
    calc ENNReal.ofReal (‖z.1‖ ^ (-p))
        = ENNReal.ofReal ((2 * Θ)⁻¹ * (2 * Θ)) * ENNReal.ofReal (‖z.1‖ ^ (-p)) := by
          rw [inv_mul_cancel₀ h2Θ_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (2 * Θ)⁻¹ *
            (ENNReal.ofReal (2 * Θ) * ENNReal.ofReal (‖z.1‖ ^ (-p))) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr h2Θ_pos.le), mul_assoc]
      _ ≤ ENNReal.ofReal (2 * Θ)⁻¹ *
            (ENNReal.ofReal C_μ *
              ∫⁻ θ in Ioo (-Θ) Θ,
                D_big.indicator (fun x ↦
                  ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                  (normalParamMap Ω (z.1, θ)) ∂volume) :=
          mul_le_mul_of_nonneg_left hint_θ bot_le
      _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
            ∫⁻ θ in Ioo (-Θ) Θ,
              D_big.indicator (fun x ↦
                ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                (normalParamMap Ω (z.1, θ)) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2Θ_pos.le),
            show (2 * Θ)⁻¹ * C_μ = C_μ / (2 * Θ) by ring]
  have hmono := lintegral_regularZeroEuclidean_mono_open hD_open hD_big_open hsub_big hΩ hS_meas
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const (-p)))
  calc ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ S},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ
      ≤ ∫⁻ z in S_big,
          ENNReal.ofReal (‖z.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_big_open hΩ := hmono
    _ ≤ ∫⁻ z in S_big,
          ENNReal.ofReal (C_μ / (2 * Θ)) *
            (∫⁻ θ in Ioo (-Θ) Θ,
              D_big.indicator (fun x ↦
                ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                (normalParamMap Ω (z.1, θ)) ∂volume)
          ∂euclideanHypersurfaceMeasure hD_big_open hΩ :=
        setLIntegral_mono' hS_big_meas hfiber_bound
    _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
          ∫⁻ z in S_big,
            (∫⁻ θ in Ioo (-Θ) Θ,
              D_big.indicator (fun x ↦
                ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                (normalParamMap Ω (z.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_big_open hΩ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) *
          ∫⁻ z : regularZeroEuclidean D_big Ω,
            (∫⁻ θ in Ioo (-Θ) Θ,
              D_big.indicator (fun x ↦
                ENNReal.ofReal (‖normalVec Ω z.1‖ * normalJacobianFactor Ω z.1 θ) * f x)
                (normalParamMap Ω (z.1, θ)) ∂volume)
            ∂euclideanHypersurfaceMeasure hD_big_open hΩ :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    _ = ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x in tubularNeighborhood D_big Ω Θ, f x := by
        rw [← htub_eq]
    _ ≤ ENNReal.ofReal (C_μ / (2 * Θ)) * ∫⁻ x, f x :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    _ = ENNReal.ofReal (C_μ / (2 * Θ)) *
          (ENNReal.ofReal C_pt * ∫⁻ x in U, ENNReal.ofReal (‖x‖ ^ (-(p + q)))) := by
        congr 1
        dsimp only [f]
        rw [lintegral_indicator hU_meas]
        simp_rw [ENNReal.ofReal_mul hC_pt_pos.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((C_μ / (2 * Θ)) * C_pt) *
          ∫⁻ x in U, ENNReal.ofReal (‖x‖ ^ (-(p + q))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma 2.3 (`\label{lemm_int_over_sigma}`, `\eqref{int_lemm}`, unrestricted on `D`)**:
For open `D \subset B_1(0)`, `p \leq d - q`, and `\delta \in (0, 1/2]`,
`\int_{\Sigma_0 \setminus B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq C \chi_{d, p+q}(\delta)`. -/
theorem lintegral_regularZeroEuclidean_sdiff_ball_le_full
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {p : ℝ} (hp : p ≤ (d : ℝ) - q) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∉ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C * chiFactor (d : ℝ) (p + q) δ) := by
  obtain ⟨K, hK_pos, hK⟩ := lintegral_regularZeroEuclidean_le_ambient hD_open hD_unit hΩ hd hq
    hc_low hc_up hgrad_lower hgrad_upper p
  obtain ⟨C_rad, hC_rad_pos, hrad⟩ :=
    dyadic_outer_rpow_lintegral_le hd (α := p + q) (R := 2) (by linarith) (by norm_num)
  refine ⟨2 * K * C_rad, by positivity, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_half : δ ≤ 1 / 2 := hδ.2
  have hSU : ∀ y ∈ D ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)ᶜ, 0 < ‖y‖ →
      ∀ x : EuclideanSpace ℝ (Fin d),
        (1 / 2) * ‖y‖ ≤ ‖x‖ → ‖x‖ ≤ (3 / 2) * ‖y‖ →
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2) := by
    intro y hy _ x hx_lo hx_hi
    have hy1 : ‖y‖ < 1 := hD_unit y hy.1
    have hyδ : δ ≤ ‖y‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hy.2)
    rw [Set.mem_sdiff, Metric.mem_ball, Metric.mem_ball, dist_zero_right, not_lt]
    exact ⟨by linarith, by linarith⟩
  have hchi_half : chiFactor (d : ℝ) (p + q) (δ / 2) ≤ 2 * chiFactor (d : ℝ) (p + q) δ := by
    by_cases heq : (d : ℝ) = p + q
    · rw [heq, chiFactor_self, chiFactor_self]
      have hlogr_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
      have hlog2_le : Real.log 2 ≤ |Real.log δ| := by
        rw [abs_of_neg hlogr_neg, ← Real.log_inv]
        exact Real.log_le_log (by norm_num)
          ((le_inv_comm₀ (by norm_num) hδ_pos).mpr (by linarith))
      rw [abs_of_neg hlogr_neg] at hlog2_le
      have hlog_div : Real.log (δ / 2) = Real.log δ - Real.log 2 :=
        Real.log_div hδ_pos.ne' (by norm_num)
      rw [hlog_div, abs_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]),
        abs_of_neg hlogr_neg]
      linarith
    · rw [chiFactor_of_ne heq, chiFactor_of_ne heq]; norm_num
  calc ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∉ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ
      ≤ ENNReal.ofReal K *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.ball 0 (δ / 2),
            ENNReal.ofReal (‖x‖ ^ (-(p + q))) :=
        hK _ _ measurableSet_ball.compl (measurableSet_ball.diff measurableSet_ball) hSU
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (p + q) (δ / 2)) :=
        mul_le_mul_of_nonneg_left
          (hrad (δ / 2) ⟨by linarith, le_min (by linarith) (by linarith)⟩) bot_le
    _ = ENNReal.ofReal (K * (C_rad * chiFactor (d : ℝ) (p + q) (δ / 2))) :=
        (ENNReal.ofReal_mul hK_pos.le).symm
    _ ≤ ENNReal.ofReal (2 * K * C_rad * chiFactor (d : ℝ) (p + q) δ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc K * (C_rad * chiFactor (d : ℝ) (p + q) (δ / 2))
            ≤ K * (C_rad * (2 * chiFactor (d : ℝ) (p + q) δ)) := by gcongr
          _ = 2 * K * C_rad * chiFactor (d : ℝ) (p + q) δ := by ring

/-- **Lemma 2.3 (`\label{lemm_int_over_sigma}`, `\eqref{int_lemm_2}`, unrestricted on `D`)**:
For open `D \subset B_1(0)`, `p < d - q`, and `\delta \in (0, 1/2]`,
`\int_{\Sigma_0 \cap B_\delta} \|x_\xi\|^{-p}\,dm(\xi) \leq C_1 \delta^{d - q - p}`. -/
theorem lintegral_regularZeroEuclidean_inter_ball_le_full
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {p : ℝ} (hp : p < (d : ℝ) - q) :
    ∃ C₁ > 0, ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C₁ * δ ^ ((d : ℝ) - q - p)) := by
  obtain ⟨K, hK_pos, hK⟩ := lintegral_regularZeroEuclidean_le_ambient hD_open hD_unit hΩ hd hq
    hc_low hc_up hgrad_lower hgrad_upper p
  obtain ⟨C_rad, hC_rad_pos, hrad⟩ := dyadic_inner_rpow_lintegral_le hd (α := p + q) (by linarith)
  refine ⟨K * C_rad * (3 / 2 : ℝ) ^ ((d : ℝ) - q - p), by positivity, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hSU : ∀ y ∈ D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, 0 < ‖y‖ →
      ∀ x : EuclideanSpace ℝ (Fin d),
        (1 / 2) * ‖y‖ ≤ ‖x‖ → ‖x‖ ≤ (3 / 2) * ‖y‖ →
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0} := by
    intro y hy hy_pos x hx_lo hx_hi
    have hyδ : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
    rw [Set.mem_sdiff, mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    exact ⟨by linarith, norm_pos_iff.mp (by linarith)⟩
  calc ∫⁻ y in {y : regularZeroEuclidean D Ω | y.1 ∈ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ
      ≤ ENNReal.ofReal K *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ) \ {0},
            ENNReal.ofReal (‖x‖ ^ (-(p + q))) :=
        hK _ _ measurableSet_ball (measurableSet_ball.diff (measurableSet_singleton 0)) hSU
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C_rad * ((3 / 2) * δ) ^ ((d : ℝ) - (p + q))) :=
        mul_le_mul_of_nonneg_left (hrad ((3 / 2) * δ) (by positivity)) bot_le
    _ = ENNReal.ofReal (K * C_rad * (3 / 2 : ℝ) ^ ((d : ℝ) - q - p) * δ ^ ((d : ℝ) - q - p)) := by
        rw [← ENNReal.ofReal_mul hK_pos.le, Real.mul_rpow (by norm_num) hδ_pos.le]
        congr 1
        have hexp : (d : ℝ) - (p + q) = (d : ℝ) - q - p := by ring
        rw [hexp]
        ring

/-- **Corollary (`\eqref{lemm_corollary}`, lintegral finiteness)**: Under the hypotheses of
`Lemma 2.3`, `\int_{\Sigma_0} \|x_\xi\|^{-p}\,dm(\xi) < \infty` whenever `p < d - q`. -/
theorem lintegral_rpow_neg_regularZeroEuclidean_lt_top
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {p : ℝ} (hp : p < (d : ℝ) - q) :
    ∫⁻ y : regularZeroEuclidean D Ω,
      ENNReal.ofReal (‖y.1‖ ^ (-p)) ∂euclideanHypersurfaceMeasure hD_open hΩ < ⊤ := by
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  obtain ⟨C, _, h_out⟩ := lintegral_regularZeroEuclidean_sdiff_ball_le_full hD_open hD_unit hΩ hd
    hq hc_low hc_up hgrad_lower hgrad_upper hp.le
  obtain ⟨C₁, _, h_in⟩ := lintegral_regularZeroEuclidean_inter_ball_le_full hD_open hD_unit hΩ hd
    hq hc_low hc_up hgrad_lower hgrad_upper hp
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  let S_in : Set (regularZeroEuclidean D Ω) :=
    {y : regularZeroEuclidean D Ω | y.1 ∈ Metric.ball 0 (1 / 2)}
  have hS_in_meas : MeasurableSet S_in :=
    measurableSet_ball.preimage continuous_subtype_val.measurable
  have hsplit := lintegral_add_compl (μ := euclideanHypersurfaceMeasure hD_open hΩ)
    (fun y : regularZeroEuclidean D Ω ↦ ENNReal.ofReal (‖y.1‖ ^ (-p))) hS_in_meas
  rw [← hsplit]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (h_in (1 / 2) hhalf) ENNReal.ofReal_lt_top
  · exact lt_of_le_of_lt (h_out (1 / 2) hhalf) ENNReal.ofReal_lt_top

/-- **Corollary (`\eqref{lemm_corollary}`, Bochner integrability)**: Under the hypotheses of
`Lemma 2.3`, `y \mapsto \|y\|^{-p}` is `euclideanHypersurfaceMeasure`-integrable on `\Sigma_0`
whenever `p < d - q`. -/
theorem integrable_rpow_neg_regularZeroEuclidean
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (hd : 1 ≤ d) {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {p : ℝ} (hp : p < (d : ℝ) - q) :
    Integrable (fun y : regularZeroEuclidean D Ω ↦ ‖y.1‖ ^ (-p))
      (euclideanHypersurfaceMeasure hD_open hΩ) := by
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  have hf_meas : Measurable (fun y : regularZeroEuclidean D Ω ↦ ‖y.1‖ ^ (-p)) :=
    (continuous_subtype_val.norm.measurable).pow_const (-p)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hfin := lintegral_rpow_neg_regularZeroEuclidean_lt_top hD_open hD_unit hΩ hd hq hc_low
    hc_up hgrad_lower hgrad_upper hp
  have heq : ∫⁻ y : regularZeroEuclidean D Ω, ‖‖y.1‖ ^ (-p)‖ₑ
      ∂euclideanHypersurfaceMeasure hD_open hΩ =
      ∫⁻ y : regularZeroEuclidean D Ω, ENNReal.ofReal (‖y.1‖ ^ (-p))
        ∂euclideanHypersurfaceMeasure hD_open hΩ := by
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [HasFiniteIntegral, heq]
  exact hfin

end UnrestrictedRadialBounds

section Lemma24Counterexample

private def coordProj4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap

private lemma coordProj4_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordProj4 i x = x i := rfl

private def vec4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a, b, c, d]

private lemma vec4_0 (a b c d : ℝ) : (vec4 a b c d) 0 = a := rfl
private lemma vec4_1 (a b c d : ℝ) : (vec4 a b c d) 1 = b := rfl
private lemma vec4_2 (a b c d : ℝ) : (vec4 a b c d) 2 = c := rfl
private lemma vec4_3 (a b c d : ℝ) : (vec4 a b c d) 3 = d := rfl

private lemma eucl4_norm_sq (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma eucl4_dist_sq (u v : EuclideanSpace ℝ (Fin 4)) :
    dist u v ^ 2 =
      (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 + (u 3 - v 3) ^ 2 := by
  rw [dist_eq_norm, eucl4_norm_sq]
  rfl

private lemma quadraticCone_contDiff :
    ContDiff ℝ 5 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) := by
  have h0 : ContDiff ℝ 5 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 ^ 2) :=
    ((coordProj4 0).contDiff.of_le le_top).pow 2
  have h1 : ContDiff ℝ 5 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 ^ 2) :=
    ((coordProj4 1).contDiff.of_le le_top).pow 2
  have h2 : ContDiff ℝ 5 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2 ^ 2) :=
    ((coordProj4 2).contDiff.of_le le_top).pow 2
  have h3 : ContDiff ℝ 5 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3 ^ 2) :=
    ((coordProj4 3).contDiff.of_le le_top).pow 2
  exact ((h0.add h1).sub h2).sub h3

private lemma quadraticCone_hasGradientAt (x : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2)
      (vec4 (2 * x 0) (2 * x 1) (-(2 * x 2)) (-(2 * x 3))) x := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (2 * x 0) • coordProj4 0 + (2 * x 1) • coordProj4 1 -
      (2 * x 2) • coordProj4 2 - (2 * x 3) • coordProj4 3
  have hcoord : ∀ i : Fin 4,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i ^ 2)
        ((2 * x i) • coordProj4 i) x := by
    intro i
    have hp := ((coordProj4 i).hasFDerivAt (x := x)).pow 2
    refine hp.congr_fderiv ?_
    ext v
    simp [coordProj4_apply, smul_eq_mul]
  have hfd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) L x :=
    (((hcoord 0).add (hcoord 1)).sub (hcoord 2)).sub (hcoord 3)
  let g : EuclideanSpace ℝ (Fin 4) := vec4 (2 * x 0) (2 * x 1) (-(2 * x 2)) (-(2 * x 3))
  have hL_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4)) g = L := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [L, sub_apply, add_apply, smul_apply, smul_eq_mul, coordProj4_apply,
      RCLike.inner_apply, conj_trivial]
    rw [vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  change HasFDerivAt
    (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2)
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4)) g) x
  rw [hL_eq]
  exact hfd

private lemma quadraticCone_gradient (x : EuclideanSpace ℝ (Fin 4)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) x =
      vec4 (2 * x 0) (2 * x 1) (-(2 * x 2)) (-(2 * x 3)) :=
  (quadraticCone_hasGradientAt x).gradient

private lemma quadraticCone_norm_gradient (x : EuclideanSpace ℝ (Fin 4)) :
    ‖gradient (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) x‖ =
      2 * ‖x‖ := by
  rw [quadraticCone_gradient x]
  have hsq : ‖vec4 (2 * x 0) (2 * x 1) (-(2 * x 2)) (-(2 * x 3))‖ ^ 2 = (2 * ‖x‖) ^ 2 := by
    rw [eucl4_norm_sq, vec4_0, vec4_1, vec4_2, vec4_3]
    rw [mul_pow (2 : ℝ) ‖x‖, eucl4_norm_sq]
    ring
  have hlhs : 0 ≤ ‖vec4 (2 * x 0) (2 * x 1) (-(2 * x 2)) (-(2 * x 3))‖ := norm_nonneg _
  have hrhs : 0 ≤ 2 * ‖x‖ := by positivity
  nlinarith only [hsq, hlhs, hrhs]

private lemma quadraticCone_D_property (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2)) :
    Metric.infDist x
        (zeroLevelSet (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) ∩
          Metric.ball 0 (1 / 2)) <
      Metric.infDist x
        (zeroLevelSet (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) ∩
          frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 2))) := by
  let Ω : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦ z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2
  let D : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 (1 / 2)
  have hx_norm : ‖x‖ < 1 / 2 := by simpa [D, Metric.mem_ball, dist_zero_right] using hx
  have hx_sq : ‖x‖ ^ 2 < 1 / 4 := by nlinarith only [hx_norm, norm_nonneg x]
  let a : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let b : ℝ := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = x 2 ^ 2 + x 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hab_sq : a ^ 2 + b ^ 2 < 1 / 4 := by
    have hnorm := eucl4_norm_sq x
    linarith only [hx_sq, hnorm, ha_sq, hb_sq]
  let y₀ : ℝ := if a = 0 then (a + b) / 2 else ((a + b) / (2 * a)) * x 0
  let y₁ : ℝ := if a = 0 then 0 else ((a + b) / (2 * a)) * x 1
  let y₂ : ℝ := if b = 0 then (a + b) / 2 else ((a + b) / (2 * b)) * x 2
  let y₃ : ℝ := if b = 0 then 0 else ((a + b) / (2 * b)) * x 3
  let y : EuclideanSpace ℝ (Fin 4) := vec4 y₀ y₁ y₂ y₃
  have hy_left_sq : y 0 ^ 2 + y 1 ^ 2 = ((a + b) / 2) ^ 2 := by
    dsimp only [y]
    rw [vec4_0, vec4_1]
    by_cases ha0 : a = 0
    · simp [y₀, y₁, ha0]
    · simp only [y₀, y₁, ha0, ↓reduceIte]
      calc (((a + b) / (2 * a)) * x 0) ^ 2 + (((a + b) / (2 * a)) * x 1) ^ 2
          = ((a + b) / (2 * a)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = ((a + b) / (2 * a)) ^ 2 * a ^ 2 := by rw [ha_sq]
        _ = ((a + b) / 2) ^ 2 := by field_simp [ha0]
  have hy_right_sq : y 2 ^ 2 + y 3 ^ 2 = ((a + b) / 2) ^ 2 := by
    dsimp only [y]
    rw [vec4_2, vec4_3]
    by_cases hb0 : b = 0
    · simp [y₂, y₃, hb0]
    · simp only [y₂, y₃, hb0, ↓reduceIte]
      calc (((a + b) / (2 * b)) * x 2) ^ 2 + (((a + b) / (2 * b)) * x 3) ^ 2
          = ((a + b) / (2 * b)) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by ring
        _ = ((a + b) / (2 * b)) ^ 2 * b ^ 2 := by rw [hb_sq]
        _ = ((a + b) / 2) ^ 2 := by field_simp [hb0]
  have hy_zero : y ∈ zeroLevelSet Ω := by
    rw [mem_zeroLevelSet]
    dsimp only [Ω]
    linarith only [hy_left_sq, hy_right_sq]
  have hy_norm_sq : ‖y‖ ^ 2 < 1 / 4 := by
    have hnorm := eucl4_norm_sq y
    have h_ab : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
    linarith only [hnorm, hy_left_sq, hy_right_sq, h_ab, hab_sq]
  have hyD : y ∈ D := by
    rw [Metric.mem_ball, dist_zero_right]
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
    nlinarith only [hy_norm_sq, hy_nn]
  have hxy_left_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ((a - b) / 2) ^ 2 := by
    dsimp only [y]
    rw [vec4_0, vec4_1]
    by_cases ha0 : a = 0
    · have hx01 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        rw [← ha_sq, ha0]
        norm_num
      have hx0 : x 0 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hx01, sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hx01, sq_nonneg (x 0), sq_nonneg (x 1)])
      simp only [y₀, y₁, ha0, ↓reduceIte, hx0, hx1]
      ring
    · simp only [y₀, y₁, ha0, ↓reduceIte]
      have hsub : 1 - (a + b) / (2 * a) = (a - b) / (2 * a) := by
        field_simp [ha0]
        ring
      calc (x 0 - ((a + b) / (2 * a)) * x 0) ^ 2 + (x 1 - ((a + b) / (2 * a)) * x 1) ^ 2
          = (1 - (a + b) / (2 * a)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = ((a - b) / (2 * a)) ^ 2 * a ^ 2 := by rw [hsub, ha_sq]
        _ = ((a - b) / 2) ^ 2 := by field_simp [ha0]
  have hxy_right_sq : (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 = ((a - b) / 2) ^ 2 := by
    dsimp only [y]
    rw [vec4_2, vec4_3]
    by_cases hb0 : b = 0
    · have hx23 : x 2 ^ 2 + x 3 ^ 2 = 0 := by
        rw [← hb_sq, hb0]
        norm_num
      have hx2 : x 2 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hx23, sq_nonneg (x 2), sq_nonneg (x 3)])
      have hx3 : x 3 = 0 :=
        sq_eq_zero_iff.mp (by linarith only [hx23, sq_nonneg (x 2), sq_nonneg (x 3)])
      simp only [y₂, y₃, hb0, ↓reduceIte, hx2, hx3]
      ring
    · simp only [y₂, y₃, hb0, ↓reduceIte]
      have hsub : 1 - (a + b) / (2 * b) = (b - a) / (2 * b) := by
        field_simp [hb0]
        ring
      calc (x 2 - ((a + b) / (2 * b)) * x 2) ^ 2 + (x 3 - ((a + b) / (2 * b)) * x 3) ^ 2
          = (1 - (a + b) / (2 * b)) ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by ring
        _ = ((b - a) / (2 * b)) ^ 2 * b ^ 2 := by rw [hsub, hb_sq]
        _ = ((a - b) / 2) ^ 2 := by field_simp [hb0]; ring
  have hdist_xy_sq : dist x y ^ 2 = (a - b) ^ 2 / 2 := by
    have hd := eucl4_dist_sq x y
    linarith only [hd, hxy_left_sq, hxy_right_sq]
  let c : ℝ := Real.sqrt (1 / 8)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_sq : c ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  let z₀ : EuclideanSpace ℝ (Fin 4) := vec4 c 0 c 0
  have hz₀_mem : z₀ ∈ zeroLevelSet Ω ∩ frontier D := by
    refine ⟨?_, ?_⟩
    · rw [mem_zeroLevelSet]
      dsimp only [Ω, z₀]
      rw [vec4_0, vec4_1, vec4_2, vec4_3]
      ring
    · rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num), Metric.mem_sphere,
        dist_zero_right]
      have hz_sq : ‖z₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        have hnz := eucl4_norm_sq z₀
        dsimp only [z₀] at hnz
        rw [vec4_0, vec4_1, vec4_2, vec4_3] at hnz
        linarith only [hnz, hc_sq]
      have hz_nn : 0 ≤ ‖z₀‖ := norm_nonneg _
      nlinarith only [hz_sq, hz_nn]
  have hgap_pos : 0 < (a + b - 2 * c) ^ 2 / 2 := by
    have hab_sum_sq : (a + b) ^ 2 < (2 * c) ^ 2 := by
      have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
      linarith only [h1, hab_sq, hc_sq]
    have hne : a + b ≠ 2 * c := fun h ↦ by rw [h] at hab_sum_sq; exact lt_irrefl _ hab_sum_sq
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) two_pos
  let m : ℝ := Real.sqrt ((a - b) ^ 2 / 2 + (a + b - 2 * c) ^ 2 / 2)
  have hm_pos_dist : ∀ z ∈ zeroLevelSet Ω ∩ frontier D, m ≤ dist x z := by
    intro z hz
    have hz_zero : z 0 ^ 2 + z 1 ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
      have h0 : Ω z = 0 := hz.1
      dsimp only [Ω] at h0
      linarith only [h0]
    have hz_sph : ‖z‖ = 1 / 2 := by
      have hfr := hz.2
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 4)) (by norm_num), Metric.mem_sphere,
        dist_zero_right] at hfr
      exact hfr
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 1 / 4 := by
      have hnz := eucl4_norm_sq z
      rw [hz_sph] at hnz
      linarith only [hnz]
    have hz_left : z 0 ^ 2 + z 1 ^ 2 = c ^ 2 := by linarith only [hz_zero, hz_sq, hc_sq]
    have hz_right : z 2 ^ 2 + z 3 ^ 2 = c ^ 2 := by linarith only [hz_zero, hz_sq, hc_sq]
    have hcs1 : x 0 * z 0 + x 1 * z 1 ≤ a * c := by
      have hsq : (x 0 * z 0 + x 1 * z 1) ^ 2 ≤ (a * c) ^ 2 := by
        have hid : (x 0 * z 0 + x 1 * z 1) ^ 2 + (x 0 * z 1 - x 1 * z 0) ^ 2 =
            (x 0 ^ 2 + x 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by ring
        have hmul : (x 0 ^ 2 + x 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) = (a * c) ^ 2 := by
          rw [← ha_sq, hz_left]
          ring
        linarith only [hid, hmul, sq_nonneg (x 0 * z 1 - x 1 * z 0)]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg ha_nn hc_pos.le)).2
    have hcs2 : x 2 * z 2 + x 3 * z 3 ≤ b * c := by
      have hsq : (x 2 * z 2 + x 3 * z 3) ^ 2 ≤ (b * c) ^ 2 := by
        have hid : (x 2 * z 2 + x 3 * z 3) ^ 2 + (x 2 * z 3 - x 3 * z 2) ^ 2 =
            (x 2 ^ 2 + x 3 ^ 2) * (z 2 ^ 2 + z 3 ^ 2) := by ring
        have hmul : (x 2 ^ 2 + x 3 ^ 2) * (z 2 ^ 2 + z 3 ^ 2) = (b * c) ^ 2 := by
          rw [← hb_sq, hz_right]
          ring
        linarith only [hid, hmul, sq_nonneg (x 2 * z 3 - x 3 * z 2)]
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hb_nn hc_pos.le)).2
    have hxz_left : (a - c) ^ 2 ≤ (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := by
      have hexp : (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 =
          a ^ 2 + c ^ 2 - 2 * (x 0 * z 0 + x 1 * z 1) := by
        rw [ha_sq, ← hz_left]
        ring
      linarith only [hexp, hcs1]
    have hxz_right : (b - c) ^ 2 ≤ (x 2 - z 2) ^ 2 + (x 3 - z 3) ^ 2 := by
      have hexp : (x 2 - z 2) ^ 2 + (x 3 - z 3) ^ 2 =
          b ^ 2 + c ^ 2 - 2 * (x 2 * z 2 + x 3 * z 3) := by
        rw [hb_sq, ← hz_right]
        ring
      linarith only [hexp, hcs2]
    have hdist_xz_sq : (a - b) ^ 2 / 2 + (a + b - 2 * c) ^ 2 / 2 ≤ dist x z ^ 2 := by
      have hdz := eucl4_dist_sq x z
      have hid : (a - b) ^ 2 / 2 + (a + b - 2 * c) ^ 2 / 2 = (a - c) ^ 2 + (b - c) ^ 2 := by ring
      linarith only [hdz, hid, hxz_left, hxz_right]
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hdist_xz_sq
  have hxy_lt_m : dist x y < m := by
    rw [← Real.sqrt_sq dist_nonneg, hdist_xy_sq]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith only [hgap_pos])
  have hinf_le : Metric.infDist x (zeroLevelSet Ω ∩ D) ≤ dist x y :=
    Metric.infDist_le_dist_of_mem ⟨hy_zero, hyD⟩
  have hm_le_inf : m ≤ Metric.infDist x (zeroLevelSet Ω ∩ frontier D) :=
    (Metric.le_infDist ⟨z₀, hz₀_mem⟩).mpr hm_pos_dist
  exact lt_of_le_of_lt hinf_le (lt_of_lt_of_le hxy_lt_m hm_le_inf)

/-- **Lemma 2.4 (`\label{lemm_nbh_property}`, `x = 0` counterexample)**: In `\mathbb{R}^4` with
`q = 1`, `D = B_{1/2}(0)`, and `\Omega(x) = x_0^2 + x_1^2 - x_2^2 - x_3^2`, all standing
assumptions of `Lemma 2.4` hold (`D` is open and bounded in `B_1(0)` with `0 \in D`, `\Omega \in
C^5` with `\Omega(0) = 0`, `\|\nabla \Omega(x)\| = 2 \|x\|`, `\eqref{D_property}` holds on `D`,
`\Sigma_0 \neq \emptyset`, and `\mathrm{dist}(0, \Sigma_0) = 0 \leq \alpha \|0\|^q` for every
`\alpha > 0`), yet `0 \notin U_\Theta(\Sigma_0)` for every `\Theta \in (0, 1 / 2)`. -/
theorem not_mem_tubularNeighborhood_zero_counterexample :
    let D : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 (1 / 2)
    let Ω : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
    IsOpen D ∧ Bornology.IsBounded D ∧ (∀ x ∈ D, ‖x‖ < 1) ∧
    ((0 : EuclideanSpace ℝ (Fin 4)) ∈ D) ∧
    ContDiff ℝ 5 Ω ∧ Ω 0 = 0 ∧
    (∀ x ∈ D, 2 * ‖x‖ ^ (1 : ℝ) ≤ ‖gradient Ω x‖) ∧
    (∀ x ∈ D, ‖gradient Ω x‖ ≤ 2 * ‖x‖) ∧
    (∀ x ∈ D, zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D)) ∧
    (regularZeroEuclidean D Ω).Nonempty ∧
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 4)) (regularZeroEuclidean D Ω) = 0 ∧
    (∀ α > 0,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 4)) (regularZeroEuclidean D Ω) ≤
        α * ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ (1 : ℝ)) ∧
    (∀ Θ ∈ Ioo (0 : ℝ) (1 / 2), (0 : EuclideanSpace ℝ (Fin 4)) ∉ tubularNeighborhood D Ω Θ) := by
  intro D Ω
  have hgrad_norm : ∀ x, ‖gradient Ω x‖ = 2 * ‖x‖ := quadraticCone_norm_gradient
  have hpt_reg : ∀ t : ℝ, 0 < t → t < 1 / 4 → vec4 t 0 t 0 ∈ regularZeroEuclidean D Ω := by
    intro t ht0 ht4
    let p : EuclideanSpace ℝ (Fin 4) := vec4 t 0 t 0
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hp_sq : ‖p‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        dsimp only [p]
        rw [eucl4_norm_sq, vec4_0, vec4_1, vec4_2, vec4_3]
        nlinarith
      have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
      nlinarith
    · dsimp only [Ω, p]
      rw [vec4_0, vec4_1, vec4_2, vec4_3]
      ring
    · rw [← norm_pos_iff, hgrad_norm p]
      have hp_pos : 0 < ‖p‖ := by
        rw [norm_pos_iff]
        intro h0
        have hc : p 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h0
        dsimp only [p] at hc
        rw [vec4_0] at hc
        linarith
      linarith
  have hinf0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin 4)) (regularZeroEuclidean D Ω) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let t : ℝ := min (ε / 4) (1 / 8)
    have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
    have ht4 : t < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let p : EuclideanSpace ℝ (Fin 4) := vec4 t 0 t 0
    have hp_reg : p ∈ regularZeroEuclidean D Ω := hpt_reg t ht0 ht4
    have hp_dist : dist (0 : EuclideanSpace ℝ (Fin 4)) p ≤ ε := by
      rw [dist_zero_left]
      have hp_sq : ‖p‖ ^ 2 ≤ ε ^ 2 := by
        dsimp only [p]
        rw [eucl4_norm_sq, vec4_0, vec4_1, vec4_2, vec4_3]
        have hte : t ≤ ε / 4 := min_le_left _ _
        nlinarith
      have hp_nn : 0 ≤ ‖p‖ := norm_nonneg _
      nlinarith
    exact le_trans (Metric.infDist_le_dist_of_mem hp_reg) hp_dist
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, Metric.mem_ball_self (by norm_num),
    quadraticCone_contDiff, by simp [Ω], ?_, ?_, ?_, ?_, hinf0, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  · intro x _
    rw [Real.rpow_one, hgrad_norm x]
  · intro x _
    rw [hgrad_norm x]
  · intro x hx
    exact Or.inr (quadraticCone_D_property x hx)
  · exact ⟨vec4 (1 / 8) 0 (1 / 8) 0, hpt_reg (1 / 8) (by norm_num) (by norm_num)⟩
  · intro α _
    simp [hinf0]
  · intro Θ hΘ h0_mem
    obtain ⟨_, x₀, hx₀, θ, hθ, hpi⟩ := mem_tubularNeighborhood.mp h0_mem
    have hgrad_x₀ : gradient Ω x₀ = vec4 (2 * x₀ 0) (2 * x₀ 1) (-(2 * x₀ 2)) (-(2 * x₀ 3)) :=
      quadraticCone_gradient x₀
    have hcoord_eq : ∀ i : Fin 4, (x₀ + θ • gradient Ω x₀) i = 0 := fun i ↦ by
      have h0 : x₀ + θ • gradient Ω x₀ = 0 := by
        simpa [normalParamMap_def, normalVec_def] using hpi
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z i) h0
    have hpos1 : 0 < 1 + 2 * θ := by linarith [hΘ.2, hθ.1]
    have hpos2 : 0 < 1 - 2 * θ := by linarith [hΘ.2, hθ.2]
    have hx₀_0 : x₀ 0 = 0 := by
      have hc := hcoord_eq 0
      change x₀ 0 + θ * (gradient Ω x₀) 0 = 0 at hc
      rw [hgrad_x₀, vec4_0] at hc
      nlinarith
    have hx₀_1 : x₀ 1 = 0 := by
      have hc := hcoord_eq 1
      change x₀ 1 + θ * (gradient Ω x₀) 1 = 0 at hc
      rw [hgrad_x₀, vec4_1] at hc
      nlinarith
    have hx₀_2 : x₀ 2 = 0 := by
      have hc := hcoord_eq 2
      change x₀ 2 + θ * (gradient Ω x₀) 2 = 0 at hc
      rw [hgrad_x₀, vec4_2] at hc
      nlinarith
    have hx₀_3 : x₀ 3 = 0 := by
      have hc := hcoord_eq 3
      change x₀ 3 + θ * (gradient Ω x₀) 3 = 0 at hc
      rw [hgrad_x₀, vec4_3] at hc
      nlinarith
    have hx₀_eq0 : x₀ = 0 := by
      ext i
      fin_cases i <;> simp [hx₀_0, hx₀_1, hx₀_2, hx₀_3]
    have hgrad_ne : gradient Ω x₀ ≠ 0 := (mem_regularZeroEuclidean.mp hx₀).2.2
    apply hgrad_ne
    rw [hx₀_eq0, quadraticCone_gradient]
    ext i
    fin_cases i
    · simp [vec4_0]
    · simp [vec4_1]
    · simp [vec4_2]
    · simp [vec4_3]

end Lemma24Counterexample

end Papers.arxiv_2509_21604
