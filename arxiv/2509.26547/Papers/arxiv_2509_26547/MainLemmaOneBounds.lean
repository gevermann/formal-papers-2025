module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.PlaneGeometry
public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Cylinder Riesz Bounds for Lemma 1 (`arXiv:2509.26547`)

Quantitative constants, pushforward measure bridges, exterior ball-complement estimates,
Fubini antisymmetry, and opposite-cylinder vertical lower bounds supporting Lemma `lem1` from
Section 2 of Xavier Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria for uniform
rectifiability* (`arXiv:2509.26547`, lines 438–520).

## Main declarations

* `Papers.«arxiv-2509.26547».lemma1LowerConst`, `Papers.«arxiv-2509.26547».lemma1ExtConst`,
  `Papers.«arxiv-2509.26547».lemma1CollarConst`, `Papers.«arxiv-2509.26547».lemma1MinN`,
  `Papers.«arxiv-2509.26547».lemma1MaxEps`: explicit quantitative constants and thresholds.
* `Papers.«arxiv-2509.26547».norm_setMean_sub_truncatedRieszTransform_sdiff_le`: exterior
  $2^{-N}$ oscillation bound on $2B_R \setminus 2B_{Q^{(j+N)}}$.
* `Papers.«arxiv-2509.26547».setMean_truncatedRieszCoord_self_eq_zero`: Fubini antisymmetry
  vanishing of the vertical self-Riesz mean on a cylinder.
* `Papers.«arxiv-2509.26547».lemma1LowerConst_le_opposite_setMeans`: $\tau(n, C) > 0$ lower bound
  for the opposite-cylinder vertical Riesz means.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Lemma `lem1`, lines
  438–520).

-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Quantitative Constants and Thresholds -/

section Constants

/-- Explicit positive lower-bound constant $\tau(n, C) > 0$ in Lemma `lem1`, depending only on
the Ahlfors–David regularity dimension $n$ and constant $C$. -/
noncomputable def lemma1LowerConst (n : ℕ) (C : ℝ) : ℝ := 64 / (C * (1088 : ℝ) ^ n * 136)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».lemma1LowerConst`. -/
theorem lemma1LowerConst_def (n : ℕ) (C : ℝ) :
    lemma1LowerConst n C = 64 / (C * (1088 : ℝ) ^ n * 136) := by rfl

/-- Strict positivity `0 < lemma1LowerConst n C` whenever `0 < C`. -/
theorem lemma1LowerConst_pos (n : ℕ) {C : ℝ} (hC : 0 < C) : 0 < lemma1LowerConst n C := by
  rw [lemma1LowerConst_def]; positivity

/-- Exterior $2^{-N}$ error prefactor in Lemma `lem1`. -/
noncomputable def lemma1ExtConst (n : ℕ) (C : ℝ) : ℝ :=
  8 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».lemma1ExtConst`. -/
theorem lemma1ExtConst_def (n : ℕ) (C : ℝ) :
    lemma1ExtConst n C =
      8 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) := by
  rfl

/-- Thin-boundary collar error prefactor in Lemma `lem1`. -/
noncomputable def lemma1CollarConst (n : ℕ) (C : ℝ) : ℝ :=
  192 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
    (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».lemma1CollarConst`. -/
theorem lemma1CollarConst_def (n : ℕ) (C : ℝ) :
    lemma1CollarConst n C =
      192 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) *
        (200 * ((8 : ℝ) ^ (n + 1) * C) * (12 : ℝ) ^ n * C * (16 : ℝ) ^ n) := by
  rfl

/-- Explicit integer threshold $N_0(n, C) \ge 3$ ensuring that the exterior contribution
$C_{\mathrm{ext}}(n, C) \cdot 2^{-N}$ is at most $\frac{1}{2}\tau(n, C)$. -/
noncomputable def lemma1MinN (n : ℕ) (C : ℝ) : ℕ :=
  max 3 (Nat.ceil (2 * lemma1ExtConst n C / lemma1LowerConst n C) + 1)

/-- Definitional expansion of `Papers.«arxiv-2509.26547».lemma1MinN`. -/
theorem lemma1MinN_def (n : ℕ) (C : ℝ) :
    lemma1MinN n C =
      max 3 (Nat.ceil (2 * lemma1ExtConst n C / lemma1LowerConst n C) + 1) := by rfl

/-- `3 ≤ lemma1MinN n C` for all `n` and `C`. -/
theorem three_le_lemma1MinN (n : ℕ) (C : ℝ) : 3 ≤ lemma1MinN n C := le_max_left _ _

/-- Exterior error bound `lemma1ExtConst n C * 2^(-N) ≤ lemma1LowerConst n C / 2` for
`N ≥ lemma1MinN`. -/
theorem extConst_mul_two_zpow_neg_le {n : ℕ} {C : ℝ} (hC : 0 < C) {N : ℕ}
    (hN : lemma1MinN n C ≤ N) :
    lemma1ExtConst n C * (2 : ℝ) ^ (-(N : ℤ)) ≤ lemma1LowerConst n C / 2 := by
  have hτ := lemma1LowerConst_pos n hC
  have hext : 0 < lemma1ExtConst n C := by dsimp [lemma1ExtConst]; positivity
  have hN_ge : 2 * lemma1ExtConst n C / lemma1LowerConst n C ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hN))
  have hN_le_2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
  have hmul := (div_le_iff₀ hτ).mp hN_ge; nlinarith

/-- Explicit positive bilateral-error threshold $\varepsilon_{\max}(n, C, N) > 0$ ensuring that
$2^N \varepsilon_1 \le 1/16$ and the thin-boundary collar contribution is at most
$\frac{1}{2}\tau(n, C)$. -/
noncomputable def lemma1MaxEps (n : ℕ) (C : ℝ) (N : ℕ) : ℝ :=
  min ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
    ((lemma1LowerConst n C / (2 * lemma1CollarConst n C)) ^ 2 * (2 : ℝ) ^ (-(N : ℤ)))

/-- Definitional expansion of `Papers.«arxiv-2509.26547».lemma1MaxEps`. -/
theorem lemma1MaxEps_def (n : ℕ) (C : ℝ) (N : ℕ) :
    lemma1MaxEps n C N =
      min ((1 / 16 : ℝ) * (2 : ℝ) ^ (-(N : ℤ)))
        ((lemma1LowerConst n C / (2 * lemma1CollarConst n C)) ^ 2 * (2 : ℝ) ^ (-(N : ℤ))) := by
  rfl

/-- Strict positivity `0 < lemma1MaxEps n C N` whenever `0 < C`. -/
theorem lemma1MaxEps_pos (n : ℕ) {C : ℝ} (hC : 0 < C) (N : ℕ) : 0 < lemma1MaxEps n C N := by
  have hτ := lemma1LowerConst_pos n hC
  have hc : 0 < lemma1CollarConst n C := by dsimp [lemma1CollarConst]; positivity
  rw [lemma1MaxEps_def]; exact lt_min (by positivity) (by positivity)

/-- Smallness `2^N * ε₁ ≤ 1/16` from `ε₁ ≤ lemma1MaxEps n C N`. -/
theorem two_pow_mul_eps_le_one_sixteenth {n : ℕ} {C : ℝ} {N : ℕ} {ε₁ : ℝ}
    (hε₁ : ε₁ ≤ lemma1MaxEps n C N) : (2 : ℝ) ^ N * ε₁ ≤ 1 / 16 := by
  refine (mul_le_mul_of_nonneg_left (hε₁.trans (min_le_left _ _)) (by positivity)).trans_eq ?_
  rw [zpow_neg, zpow_natCast]; field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0)]

/-- Collar error bound `lemma1CollarConst n C * (2^N * ε₁)^(1/2) ≤ lemma1LowerConst n C / 2`. -/
theorem collarConst_mul_rpow_half_le {n : ℕ} {C : ℝ} (hC : 0 < C) {N : ℕ} {ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁ : ε₁ ≤ lemma1MaxEps n C N) :
    lemma1CollarConst n C * ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) ≤ lemma1LowerConst n C / 2 := by
  have hτ := lemma1LowerConst_pos n hC
  have hc : 0 < lemma1CollarConst n C := by dsimp [lemma1CollarConst]; positivity
  set q := lemma1LowerConst n C / (2 * lemma1CollarConst n C)
  have hprod : (2 : ℝ) ^ N * ε₁ ≤ q ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hε₁.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    dsimp [q]; rw [zpow_neg, zpow_natCast]; field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0), hc.ne']
  have hrpow : ((2 : ℝ) ^ N * ε₁) ^ ((1 / 2 : ℝ)) ≤ q :=
    (Real.rpow_le_rpow (by positivity) hprod (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast q 2, ← Real.rpow_mul (by positivity)]; norm_num)
  refine (mul_le_mul_of_nonneg_left hrpow hc.le).trans_eq ?_
  dsimp [q]; field_simp [hc.ne']

end Constants

/-! ### 2. Pushforward Measure Bridges, Integrability, and Orthogonal Equivariance -/

section MeasureAndEquivariance

/-- Pushforward of `IsFiniteMeasureOnCompacts` under a linear isometry equivalence. -/
theorem isFiniteMeasureOnCompacts_map_linearIsometryEquiv {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsFiniteMeasureOnCompacts μ)
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsFiniteMeasureOnCompacts (Measure.map Φ μ) := ⟨fun K hK ↦ by
  rw [Measure.map_apply Φ.continuous.measurable hK.measurableSet]
  exact (Φ.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top⟩

/-- Vanishing of `Measure.map Φ μ` outside `Φ '' μ.support`. -/
theorem measure_map_compl_image_support {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (Φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (Measure.map Φ μ) (Φ '' μ.support)ᶜ = 0 := by
  have hm : MeasurableSet (Φ '' μ.support) :=
    (Φ.toHomeomorph.isClosed_image.mpr Measure.isClosed_support).measurableSet
  rw [Measure.map_apply Φ.continuous.measurable hm.compl,
    show Φ ⁻¹' (Φ '' μ.support)ᶜ = μ.supportᶜ by ext y; simp [Φ.injective.mem_set_image]]
  exact Measure.measure_compl_support

/-- Pushforward of `HasUpperGrowth` under a linear isometry equivalence. -/
theorem measure_map_hasUpperGrowth {n : ℕ} {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hA : HasUpperGrowth n A μ)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    HasUpperGrowth n A (Measure.map Φ μ) := by
  refine ⟨hA.1, fun x r hr ↦ ?_⟩
  rw [Measure.map_apply Φ.continuous.measurable measurableSet_ball,
    show Φ ⁻¹' Metric.ball x r = Metric.ball (Φ.symm x) r by
      ext y; simp only [mem_preimage, Metric.mem_ball]
      rw [← Φ.dist_map y (Φ.symm x), Φ.apply_symm_apply]]
  exact hA.2 (Φ.symm x) r hr

private lemma measure_map_adr_lower_bound {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRegularMeasureWith n C μ)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ Φ '' μ.support)
    {r : ℝ} (hr : 0 < r) (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support) :
    ENNReal.ofReal (C⁻¹ * r ^ n) ≤ (Measure.map Φ μ) (Metric.ball y r) := by
  obtain ⟨x, hxS, rfl⟩ := hy
  rw [Measure.map_apply Φ.continuous.measurable measurableSet_ball,
    show Φ ⁻¹' Metric.ball (Φ x) r = Metric.ball x r by
      ext z; simp only [mem_preimage, Metric.mem_ball, Φ.dist_map]]
  exact hμ.lower_bound hxS hr hr_diam

private lemma measurable_rieszLayerKernel (n : ℕ) :
    Measurable
      (rieszLayerKernel n :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [show (rieszLayerKernel n :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =
    fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1) • z from funext rieszLayerKernel_def]
  exact (continuous_norm.measurable.pow_const _).smul measurable_id

/-- Measurability of `{y | ε < dist x y}`. -/
theorem measurableSet_dist_gt {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin m) | ε < dist x y} :=
  measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable

private lemma norm_rieszLayerKernel_sub_le_rpow {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (h : ε ≤ dist x y) :
    ‖rieszLayerKernel n (x - y)‖ ≤ ε ^ (-(n : ℝ)) :=
  (norm_rieszLayerKernel_le (x - y)).trans
    (Real.rpow_le_rpow_of_nonpos hε (dist_eq_norm x y ▸ h)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))

/-- Integrability of `S.indicator 1 y • rieszLayerKernel n (x - y)` on `{y | ε < dist x y}`. -/
theorem integrableOn_indicator_smul_rieszLayerKernel {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε : ℝ} (hε : 0 < ε) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (fun y ↦ S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y •
      rieszLayerKernel n (x - y)) {y | ε < dist x y} μ := by
  have hmeas_fn : Measurable (fun y ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y •
      rieszLayerKernel n (x - y)) :=
    Measurable.smul (f := fun y ↦ S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y)
      (g := fun y ↦ rieszLayerKernel n (x - y)) (measurable_const.indicator hSm)
      ((measurable_rieszLayerKernel n).comp (measurable_const.sub measurable_id))
  refine ((integrableOn_const (C := ε ^ (-(n : ℝ))) hSb.measure_lt_top.ne).integrable_indicator
    hSm).integrableOn.mono' hmeas_fn.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_dist_gt x ε)] with y hy
  by_cases hyS : y ∈ S
  · simp only [Set.indicator_of_mem hyS, Pi.one_apply, one_smul]
    exact norm_rieszLayerKernel_sub_le_rpow hε (show ε < dist x y from hy).le
  · simp [hyS]

/-- Integrability of `S.indicator 1 y * rieszCoordKernel n j (x - y)` on `{y | ε < dist x y}`. -/
theorem integrableOn_indicator_mul_rieszCoordKernel {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε : ℝ} (hε : 0 < ε) (j : Fin (n + 1)) {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (fun y ↦ S.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y *
      rieszCoordKernel n j (x - y)) {y | ε < dist x y} μ :=
  IntegrableOn.congr_fun
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integrable_comp
      (integrableOn_indicator_smul_rieszLayerKernel hε hSm hSb x))
    (fun _ _ ↦ by simp [rieszCoordKernel_apply, rieszLayerKernel_coord, smul_eq_mul, mul_comm])
    (measurableSet_dist_gt x ε)

/-- Orthogonal equivariance of `truncatedRieszTransform` under `LinearIsometryEquiv`. -/
theorem truncatedRieszTransform_map_linearIsometryEquiv {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ε : ℝ)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Φ (truncatedRieszTransform n μ ε f x) =
      truncatedRieszTransform n (Measure.map Φ μ) ε (fun y ↦ f (Φ.symm y)) (Φ x) := by
  let S₁ := {y : EuclideanSpace ℝ (Fin (n + 1)) | ε < dist x y}
  let S₂ := {y : EuclideanSpace ℝ (Fin (n + 1)) | ε < dist (Φ x) y}
  have hpre : Φ ⁻¹' S₂ = S₁ := by ext y; simp [S₁, S₂, Φ.dist_map]
  rw [truncatedRieszTransform_apply, truncatedRieszTransform_apply]
  have hcomp :
      ((fun y ↦ f (Φ.symm y) • rieszLayerKernel n (Φ x - y)) ∘
        Φ.toHomeomorph.toMeasurableEquiv) =
      fun z ↦ Φ (f z • rieszLayerKernel n (x - z)) := by
    funext z; simp only [Function.comp_apply]
    change f (Φ.symm (Φ z)) • rieszLayerKernel n (Φ x - Φ z) = _
    rw [Φ.symm_apply_apply, ← map_sub, rieszLayerKernel_isometry, map_smul]
  have hpre_me : (Φ.toHomeomorph.toMeasurableEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' S₂ = S₁ := hpre
  by_cases hint : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) S₁ μ
  · have hint_map : IntegrableOn (fun y ↦ f (Φ.symm y) • rieszLayerKernel n (Φ x - y))
        S₂ (Measure.map Φ μ) := by
      refine (integrableOn_map_equiv Φ.toHomeomorph.toMeasurableEquiv).mpr ?_
      rw [hcomp, hpre_me]
      exact hint.norm.mono' (Φ.continuous.comp_aestronglyMeasurable hint.aestronglyMeasurable)
        (ae_of_all _ fun _ ↦ by simp only [norm_smul, LinearIsometryEquiv.norm_map, le_rfl])
    have hmap_eq : Measure.map (⇑Φ) μ = Measure.map (⇑Φ.toHomeomorph.toMeasurableEquiv) μ := rfl
    have hcomm := Φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint
    change ∫ y in S₁, Φ (f y • rieszLayerKernel n (x - y)) ∂μ =
      Φ (∫ y in S₁, f y • rieszLayerKernel n (x - y) ∂μ) at hcomm
    rw [hmap_eq, Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map
        (fun y ↦ f (Φ.symm y) • rieszLayerKernel n (Φ x - y)) S₂, hpre_me, ← hcomm]
    exact setIntegral_congr_fun (measurableSet_dist_gt x ε) fun z _ ↦ by
      change Φ (f z • rieszLayerKernel n (x - z)) =
        f (Φ.symm (Φ z)) • rieszLayerKernel n (Φ x - Φ z)
      rw [Φ.symm_apply_apply, ← map_sub, rieszLayerKernel_isometry, map_smul]
  · have hnot_map : ¬ IntegrableOn
        (fun y ↦ f (Φ.symm y) • rieszLayerKernel n (Φ x - y)) S₂ (Measure.map Φ μ) :=
      fun hmap ↦ by
        apply hint
        have hmap' := (integrableOn_map_equiv Φ.toHomeomorph.toMeasurableEquiv
          (f := fun y ↦ f (Φ.symm y) • rieszLayerKernel n (Φ x - y)) (s := S₂)).mp hmap
        rw [hcomp, hpre_me] at hmap'
        have hsymm : IntegrableOn (fun z ↦ Φ.symm (Φ (f z • rieszLayerKernel n (x - z)))) S₁ μ :=
          Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hmap'
        exact hsymm.congr_fun (fun _ _ ↦ Φ.symm_apply_apply _) (measurableSet_dist_gt x ε)
    rw [integral_undef hint, integral_undef hnot_map, map_zero]

/-- Orthogonal equivariance of `setMean` under `LinearIsometryEquiv`. -/
theorem setMean_map_linearIsometryEquiv {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hSm : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : IntegrableOn g S (Measure.map Φ μ)) :
    setMean (Measure.map Φ μ) S g = Φ (setMean μ (Φ ⁻¹' S) (fun x ↦ Φ.symm (g (Φ x)))) := by
  have hint_pre : IntegrableOn (fun x ↦ g (Φ x)) (Φ ⁻¹' S) μ :=
    (integrableOn_map_equiv Φ.toHomeomorph.toMeasurableEquiv (f := g) (s := S)).mp hg
  have hint_symm : IntegrableOn (fun x ↦ Φ.symm (g (Φ x))) (Φ ⁻¹' S) μ :=
    Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hint_pre
  have hmap_eq : Measure.map (⇑Φ) μ = Measure.map (⇑Φ.toHomeomorph.toMeasurableEquiv) μ := rfl
  have hcomm := Φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint_symm
  change ∫ x in ⇑Φ ⁻¹' S, Φ (Φ.symm (g (Φ x))) ∂μ =
    Φ (∫ y in ⇑Φ ⁻¹' S, Φ.symm (g (Φ y)) ∂μ) at hcomm
  rw [setMean_apply, setMean_apply, Measure.real, Measure.real,
    Measure.map_apply Φ.continuous.measurable hSm, map_smul,
    hmap_eq, Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map g S, ← hcomm]
  congr 1; exact setIntegral_congr_fun (Φ.continuous.measurable hSm) fun _ _ ↦ by simp

/-- Integrability of `truncatedRieszTransform n μ ε (S.indicator 1)` on a finite-measure set `P`. -/
theorem integrableOn_truncatedRieszTransform_indicator {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε : ℝ} (hε : 0 < ε) {S P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) (hP_fin : μ P < ⊤) :
    IntegrableOn (truncatedRieszTransform n μ ε (S.indicator 1)) P μ := by
  classical
  let G : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦
    if ε < dist p.1 p.2 ∧ p.2 ∈ S then rieszLayerKernel n (p.1 - p.2) else 0
  have hG_meas : StronglyMeasurable G :=
    (((measurable_rieszLayerKernel n).comp
      (measurable_fst.sub measurable_snd)).stronglyMeasurable).ite
      ((measurableSet_lt measurable_const (continuous_fst.dist continuous_snd).measurable).inter
        (hSm.preimage measurable_snd)) stronglyMeasurable_const
  have hT_eq : truncatedRieszTransform n μ ε (S.indicator 1) = fun x ↦ ∫ y, G (x, y) ∂μ := by
    funext x; rw [truncatedRieszTransform_apply, ← integral_indicator (measurableSet_dist_gt x ε)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      by_cases hyE : ε < dist x y <;> by_cases hyS : y ∈ S <;> simp [G, hyE, hyS])
  rw [hT_eq]
  have hbound_int : Integrable (S.indicator (fun _ ↦ ε ^ (-(n : ℝ)))) μ :=
    (integrableOn_const hSb.measure_lt_top.ne).integrable_indicator hSm
  refine IntegrableOn.of_bound hP_fin hG_meas.integral_prod_right'.aestronglyMeasurable
    (ε ^ (-(n : ℝ)) * μ.real S) (ae_of_all _ fun x ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hbound_int
      (ae_of_all _ fun y ↦ ?_)).trans_eq ?_)
  · dsimp [G]; split_ifs with hcond
    · rw [Set.indicator_of_mem hcond.2]; exact norm_rieszLayerKernel_sub_le_rpow hε hcond.1.le
    · by_cases hyS : y ∈ S
      · simp only [hyS, Set.indicator_of_mem, norm_zero]; exact Real.rpow_nonneg hε.le _
      · simp only [hyS, not_false_eq_true, Set.indicator_of_notMem, norm_zero]; exact le_rfl
  · rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm]

/-- Integrability of `truncatedRieszCoord n μ ε (S.indicator 1) j` on a measurable finite-measure
set `P`. -/
theorem integrableOn_truncatedRieszCoord_indicator {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε : ℝ} (hε : 0 < ε) (j : Fin (n + 1)) {S P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) (hPm : MeasurableSet P)
    (hP_fin : μ P < ⊤) :
    IntegrableOn (truncatedRieszCoord n μ ε (S.indicator 1) j) P μ :=
  IntegrableOn.congr_fun
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).integrable_comp
      (integrableOn_truncatedRieszTransform_indicator hε hSm hSb hP_fin))
    (fun x _ ↦ truncatedRieszTransform_coord
      (integrableOn_indicator_smul_rieszLayerKernel hε hSm hSb x) j) hPm

private lemma norm_setMean_sub_setMean_le {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin m))} (hS₁m : MeasurableSet S₁) (hS₂m : MeasurableSet S₂)
    (hS₁_pos : 0 < μ.real S₁) (hS₂_pos : 0 < μ.real S₂) (hS₂_top : μ S₂ ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin m) → F} (hf₁ : IntegrableOn f S₁ μ) (hf₂ : IntegrableOn f S₂ μ)
    {M : ℝ} (hM : 0 ≤ M) (hpt : ∀ x ∈ S₁, ∀ y ∈ S₂, ‖f x - f y‖ ≤ M) :
    ‖setMean μ S₁ f - setMean μ S₂ f‖ ≤ M := by
  have hS₁_top : μ S₁ ≠ ⊤ := fun htop ↦ hS₁_pos.ne' (by simp [Measure.real, htop])
  have h1 : ∀ x ∈ S₁, ‖f x - setMean μ S₂ f‖ ≤ M := fun x hx ↦ by
    have heq : f x - setMean μ S₂ f = setMean μ S₂ (fun y ↦ f x - f y) := by
      rw [setMean_apply, setMean_apply, integral_sub (integrableOn_const hS₂_top) hf₂,
        setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hS₂_pos.ne', one_smul]
    rw [heq]; exact norm_setMean_le hS₂m hM ((integrableOn_const hS₂_top).sub hf₂) (hpt x hx)
  have heq2 : setMean μ S₁ f - setMean μ S₂ f = setMean μ S₁ (fun x ↦ f x - setMean μ S₂ f) := by
    rw [setMean_apply μ S₁, setMean_apply μ S₁,
      integral_sub hf₁ (integrableOn_const (C := setMean μ S₂ f) hS₁_top),
      setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hS₁_pos.ne', one_smul]
  rw [heq2]
  exact norm_setMean_le hS₁m hM (hf₁.sub (integrableOn_const (C := setMean μ S₂ f) hS₁_top)) h1

end MeasureAndEquivariance

/-! ### 3. Exterior Ball-Complement Estimate -/

section ExteriorEstimate

private theorem cube_sideLength_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) : Q.sideLength = twoScale Q.level := rfl

private lemma ancestor_add_sideLength_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j N : ℕ) :
    (Q.ancestor (j + N)).sideLength = (Q.ancestor j).sideLength * (2 : ℝ) ^ N := by
  rw [ancestor_sideLength_sub Q (Nat.le_add_right j N), Nat.add_sub_cancel_left]

private lemma ancestor_center_dist_lt {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j N : ℕ) :
    dist (Q.ancestor j).center (Q.ancestor (j + N)).center <
      (Q.ancestor (j + N)).sideLength / 16 := by
  have hsub : (Q.ancestor j).carrier ⊆ (Q.ancestor (j + N)).carrier := by
    simpa [DavidSemmesLattice.Cube.ancestor_add] using (Q.ancestor j).carrier_subset_ancestor N
  exact (Q.ancestor (j + N)).carrier_subset_ball_div_sixteen
    (hsub (Q.ancestor j).center_mem_carrier)

/-- Exterior $2^{-N}$ oscillation estimate (`\eqref{eqfuf1.5}` of `arXiv:2509.26547`). -/
theorem norm_setMean_sub_truncatedRieszTransform_sdiff_le {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {R Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : 3 ≤ N) (hε₁_le : (2 : ℝ) ^ N * ε₁ ≤ 1)
    (hε_tr_pos : 0 < ε_tr) (hε_tr_le : ε_tr ≤ ε₁ * (Q.ancestor (cfg.j + N)).sideLength) :
    let μ_rot := Measure.map cfg.Φ μ
    let A := Metric.ball (cfg.Φ R.center) (4 * R.sideLength)
    let B_big := Metric.ball (cfg.Φ (Q.ancestor (cfg.j + N)).center)
      (2 * (Q.ancestor (cfg.j + N)).sideLength)
    ‖setMean μ_rot cfg.P_t.carrier
        (truncatedRieszTransform n μ_rot ε_tr ((A \ B_big).indicator 1)) -
      setMean μ_rot cfg.P_b.carrier
        (truncatedRieszTransform n μ_rot ε_tr ((A \ B_big).indicator 1))‖ ≤
      lemma1ExtConst n C * (2 : ℝ) ^ (-(N : ℤ)) := by
  intro μ_rot A B_big
  have : IsFiniteMeasureOnCompacts μ_rot :=
    isFiniteMeasureOnCompacts_map_linearIsometryEquiv hμ.isFiniteMeasureOnCompacts cfg.Φ
  have hC := hμ.pos_constant
  have hug : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ_rot :=
    measure_map_hasUpperGrowth (hμ.hasUpperGrowth (hμ.ediam_support_pos hn)) cfg.Φ
  set x_j := (Q.ancestor cfg.j).center; set x_jN := (Q.ancestor (cfg.j + N)).center
  set s_j := (Q.ancestor cfg.j).sideLength; set s_jN := (Q.ancestor (cfg.j + N)).sideLength
  have hs_j : 0 < s_j := (Q.ancestor cfg.j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (cfg.j + N)).sideLength_pos
  have hsjN_eq : s_jN = s_j * (2 : ℝ) ^ N := ancestor_add_sideLength_eq Q cfg.j N
  have h2N_ge : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
    (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
  have hc_dist : dist (cfg.Φ x_j) (cfg.Φ x_jN) < s_jN / 16 := by
    rw [cfg.Φ.dist_map]; exact ancestor_center_dist_lt Q cfg.j N
  have hM_meas : MeasurableSet (A \ B_big) := measurableSet_ball.diff measurableSet_ball
  have hM_bdd : Bornology.IsBounded (A \ B_big) := Metric.isBounded_ball.subset Set.sdiff_subset
  have hPt_fin : μ_rot cfg.P_t.carrier < ⊤ :=
    (Metric.isBounded_ball.subset cfg.hP_t_ball).measure_lt_top
  have hPb_fin : μ_rot cfg.P_b.carrier < ⊤ :=
    (Metric.isBounded_ball.subset cfg.hP_b_ball).measure_lt_top
  refine norm_setMean_sub_setMean_le cfg.P_t.measurableSet_carrier cfg.P_b.measurableSet_carrier
    cfg.hmeas_P_t.2.2.1 cfg.hmeas_P_b.2.2.1 cfg.hmeas_P_b.2.2.2
    (integrableOn_truncatedRieszTransform_indicator hε_tr_pos hM_meas hM_bdd hPt_fin)
    (integrableOn_truncatedRieszTransform_indicator hε_tr_pos hM_meas hM_bdd hPb_fin)
    (by rw [lemma1ExtConst_def]; positivity) fun x hx y hy ↦ ?_
  have hxB : dist x (cfg.Φ x_j) < 4 * s_j := Metric.mem_ball.mp (cfg.hP_t_ball hx)
  have hyB : dist y (cfg.Φ x_j) < 4 * s_j := Metric.mem_ball.mp (cfg.hP_b_ball hy)
  have hxy_norm : ‖x - y‖ ≤ 8 * s_j := by
    rw [← dist_eq_norm]; linarith [dist_triangle x (cfg.Φ x_j) y, dist_comm (cfg.Φ x_j) y]
  have hz_ge : ∀ z ∈ A \ B_big, 2 * s_jN ≤ ‖cfg.Φ x_jN - z‖ := fun z hz ↦ by
    have : z ∉ B_big := hz.2; rwa [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at this
  have hw_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖((1 - t) • y + t • x) - cfg.Φ x_jN‖ ≤ (9 / 16 : ℝ) * s_jN := fun t ht ↦ by
    have h1 : ‖((1 - t) • y + t • x) - cfg.Φ x_j‖ ≤ 4 * s_j := by
      rw [show ((1 - t) • y + t • x) - cfg.Φ x_j =
          (1 - t) • (y - cfg.Φ x_j) + t • (x - cfg.Φ x_j) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1, ← dist_eq_norm, ← dist_eq_norm]; nlinarith [ht.1, ht.2]
    have htri : ‖((1 - t) • y + t • x) - cfg.Φ x_jN‖ ≤
        ‖((1 - t) • y + t • x) - cfg.Φ x_j‖ + ‖cfg.Φ x_j - cfg.Φ x_jN‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (((1 - t) • y + t • x) - cfg.Φ x_j) (cfg.Φ x_j - cfg.Φ x_jN)
    rw [dist_eq_norm] at hc_dist; rw [hsjN_eq]; nlinarith
  have hseg : ∀ z ∈ A \ B_big, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ‖cfg.Φ x_jN - z‖ ≤ ‖((1 - t) • y + t • x) - z‖ := fun z hz t ht ↦ by
    have htri : ‖cfg.Φ x_jN - z‖ ≤
        ‖cfg.Φ x_jN - ((1 - t) • y + t • x)‖ + ‖((1 - t) • y + t • x) - z‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (cfg.Φ x_jN - ((1 - t) • y + t • x)) (((1 - t) • y + t • x) - z)
    rw [norm_sub_rev (cfg.Φ x_jN) ((1 - t) • y + t • x)] at htri
    have := hz_ge z hz; have := hw_dist t ht; linarith
  have hε_lt_s : ε_tr < s_jN := by
    have hε₁_lt : ε₁ ≤ 1 / 8 := by nlinarith
    nlinarith
  have hsub_end : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      A \ B_big ⊆ {z | ε_tr < dist ((1 - t) • y + t • x) z} := fun t ht z hz ↦ by
    have h0 := hseg z hz t ht; have := hz_ge z hz; rw [mem_ofPred_eq, dist_eq_norm]; linarith
  have hsub_x : A \ B_big ⊆ {z | ε_tr < dist x z} := by
    simpa using hsub_end 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hsub_y : A \ B_big ⊆ {z | ε_tr < dist y z} := by
    simpa using hsub_end 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hint_ker : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ z ∈ A \ B_big, ε_tr ≤ dist w z) →
      IntegrableOn (fun z ↦ rieszLayerKernel n (w - z)) (A \ B_big) μ_rot := fun w hw ↦
    IntegrableOn.of_bound hM_bdd.measure_lt_top
      (((measurable_rieszLayerKernel n).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (ε_tr ^ (-(n : ℝ))) (by
        filter_upwards [ae_restrict_mem hM_meas] with z hz
        exact norm_rieszLayerKernel_sub_le_rpow hε_tr_pos (hw z hz))
  have heval : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), A \ B_big ⊆ {z | ε_tr < dist w z} →
      truncatedRieszTransform n μ_rot ε_tr ((A \ B_big).indicator 1) w =
        ∫ z in A \ B_big, rieszLayerKernel n (w - z) ∂μ_rot := fun w hw ↦ by
    rw [truncatedRieszTransform_apply,
      show (fun y ↦ (A \ B_big).indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y •
          rieszLayerKernel n (w - y)) =
        (A \ B_big).indicator (fun y ↦ rieszLayerKernel n (w - y)) from by
        ext y; by_cases hy : y ∈ A \ B_big <;> simp [hy],
      setIntegral_indicator hM_meas, Set.inter_eq_right.mpr hw]
  rw [heval x hsub_x, heval y hsub_y,
    ← integral_sub (hint_ker x fun z hz ↦ (hsub_x hz).le)
      (hint_ker y fun z hz ↦ (hsub_y hz).le)]
  set C₀ : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (8 * s_j)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hpoint : ∀ z ∈ A \ B_big,
      ‖rieszLayerKernel n (x - z) - rieszLayerKernel n (y - z)‖ ≤
        C₀ * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1) := fun z hz ↦ by
    have hz_pos : 0 < ‖cfg.Φ x_jN - z‖ := lt_of_lt_of_le (by positivity) (hz_ge z hz)
    have hmv := norm_rieszLayerKernel_sub_le_of_segment_dist
      (by positivity : 0 < (1 / 2 : ℝ) * ‖cfg.Φ x_jN - z‖) (hseg z hz)
    have hpow : ((1 / 2 : ℝ) * ‖cfg.Φ x_jN - z‖) ^ (-(n : ℝ) - 1) =
        (2 : ℝ) ^ (n + 1) * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1) := by
      rw [Real.mul_rpow (by positivity) hz_pos.le,
        show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast, ← inv_pow]; norm_num
    rw [hpow] at hmv
    calc ‖rieszLayerKernel n (x - z) - rieszLayerKernel n (y - z)‖
        ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1)) *
            ‖x - y‖ := hmv
      _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1)) *
            (8 * s_j) := mul_le_mul_of_nonneg_left hxy_norm (by positivity)
      _ = C₀ * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1) := by dsimp [C₀]; ring
  have hlint :
      ∫⁻ z in A \ B_big, ‖rieszLayerKernel n (x - z) - rieszLayerKernel n (y - z)‖ₑ ∂μ_rot ≤
        ENNReal.ofReal (lemma1ExtConst n C * (2 : ℝ) ^ (-(N : ℤ))) := by
    calc ∫⁻ z in A \ B_big, ‖rieszLayerKernel n (x - z) - rieszLayerKernel n (y - z)‖ₑ ∂μ_rot
        ≤ ∫⁻ z in B_bigᶜ, ENNReal.ofReal (C₀ * ‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1)) ∂μ_rot :=
          (setLIntegral_mono' hM_meas fun z hz ↦
            by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpoint z hz)).trans
            (lintegral_mono_set fun _ hz ↦ hz.2)
      _ = ENNReal.ofReal C₀ *
            ∫⁻ z in B_bigᶜ, ENNReal.ofReal (‖cfg.Φ x_jN - z‖ ^ (-(n : ℝ) - 1)) ∂μ_rot := by
          simp_rw [ENNReal.ofReal_mul hC₀_nn]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₀ *
            ENNReal.ofReal (2 * (2 : ℝ) ^ n * ((8 : ℝ) ^ (n + 1) * C) * (2 * s_jN)⁻¹) :=
          mul_le_mul_right (setLIntegral_rpow_neg_succ_le hug (cfg.Φ x_jN) (by positivity)) _
      _ = ENNReal.ofReal (lemma1ExtConst n C * (2 : ℝ) ^ (-(N : ℤ))) := by
          rw [← ENNReal.ofReal_mul hC₀_nn]; congr 1
          dsimp [C₀]; rw [lemma1ExtConst_def, hsjN_eq, zpow_neg, zpow_natCast]
          field_simp [hs_j.ne', (by positivity : (2 : ℝ) ^ N ≠ 0)]
  refine (ENNReal.ofReal_le_ofReal_iff (by rw [lemma1ExtConst_def]; positivity)).mp ?_
  rw [ofReal_norm]; exact (eNorm_integral_le_lintegral_eNorm _).trans hlint

end ExteriorEstimate

/-! ### 4. Fubini Antisymmetry -/

section FubiniSelfMean

/-- Fubini antisymmetry: the set mean on `P` of the `j`-th coordinate truncated Riesz transform of
`P.indicator 1` vanishes identically. -/
theorem setMean_truncatedRieszCoord_self_eq_zero {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasureOnCompacts μ]
    {ε : ℝ} (hε : 0 < ε) (j : Fin (n + 1)) {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hPm : MeasurableSet P) (hPb : Bornology.IsBounded P) :
    setMean μ P (truncatedRieszCoord n μ ε (P.indicator 1) j) = 0 := by
  classical
  let μP := μ.restrict P; have : IsFiniteMeasure μP := ⟨by simpa [μP] using hPb.measure_lt_top⟩
  let F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦
    if ε < dist p.1 p.2 then rieszCoordKernel n j (p.1 - p.2) else 0
  have hmeas_kj : Measurable (rieszCoordKernel n j) := by
    rw [show rieszCoordKernel n j = fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1) * z j from
      funext (rieszCoordKernel_eq_mul j)]
    exact (continuous_norm.measurable.pow_const _).mul (EuclideanSpace.proj j).continuous.measurable
  have hF_meas : StronglyMeasurable F :=
    ((hmeas_kj.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable).ite
      (measurableSet_lt measurable_const (continuous_fst.dist continuous_snd).measurable)
      stronglyMeasurable_const
  have hF_int : Integrable F (μP.prod μP) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (ε ^ (-(n : ℝ)))
      (ae_of_all _ fun p ↦ ?_)
    dsimp [F]; split_ifs with hcond
    · refine (abs_rieszCoordKernel_le j (p.1 - p.2)).trans
        (Real.rpow_le_rpow_of_nonpos hε (dist_eq_norm p.1 p.2 ▸ hcond.le)
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
    · rw [abs_zero]; positivity
  have hF_skew : ∀ x y, F (x, y) = -F (y, x) := fun x y ↦ by
    simp only [F, dist_comm x y]
    split_ifs
    · rw [show x - y = -(y - x) by abel, rieszCoordKernel_neg]
    · ring
  have hzero : ∫ x, (∫ y, F (x, y) ∂μP) ∂μP = 0 := by
    have hswap_inner : ∀ y, ∫ x, F (y, x) ∂μP = - ∫ x, F (x, y) ∂μP := fun y ↦ by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ hF_skew y x)
    have hswap1 : ∫ x, (∫ y, F (x, y) ∂μP) ∂μP = ∫ y, (∫ x, F (x, y) ∂μP) ∂μP :=
      integral_integral_swap hF_int
    have hswap2 : ∫ y, (∫ x, F (x, y) ∂μP) ∂μP = - ∫ y, (∫ x, F (y, x) ∂μP) ∂μP := by
      rw [integral_congr_ae (ae_of_all μP hswap_inner)]; simp_rw [integral_neg, neg_neg]
    have h1 := hswap1.trans hswap2
    linarith
  have hinner : ∀ x, ∫ y, F (x, y) ∂μP = truncatedRieszCoord n μ ε (P.indicator 1) j x := fun x ↦ by
    rw [truncatedRieszCoord_apply, ← integral_indicator (measurableSet_dist_gt x ε)]
    dsimp [μP]; rw [← integral_indicator hPm]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      by_cases hyE : ε < dist x y <;> by_cases hyP : y ∈ P
      · rw [Set.indicator_of_mem hyP, Set.indicator_of_mem hyE, Set.indicator_of_mem hyP,
          Pi.one_apply, one_mul]
        dsimp only [F]
        split_ifs
        rw [rieszCoordKernel_apply, rieszLayerKernel_coord]
      · rw [Set.indicator_of_notMem hyP, Set.indicator_of_mem hyE, Set.indicator_of_notMem hyP,
          zero_mul]
      · rw [Set.indicator_of_mem hyP, Set.indicator_of_notMem hyE]
        dsimp only [F]
        split_ifs
        rfl
      · rw [Set.indicator_of_notMem hyP, Set.indicator_of_notMem hyE])
  rw [setMean_apply]
  change (μ.real P)⁻¹ • ∫ x, (truncatedRieszCoord n μ ε (P.indicator 1) j x) ∂μP = 0
  simp_rw [← hinner]; rw [hzero, smul_zero]

end FubiniSelfMean

/-! ### 5. Positive Vertical Lower Bound on the Opposite Cylinder -/

section OppositeCylinderLowerBound

private lemma norm_le_norm_initCoords_add_abs_last {n : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ‖z‖ ≤ ‖z.initCoords‖ + |z (Fin.last n)| := by
  have hsq : ‖z‖ ^ 2 ≤ (‖z.initCoords‖ + |z (Fin.last n)|) ^ 2 := by
    conv_lhs => rw [← EuclideanSpace.snocCoords_initCoords_last z]
    rw [EuclideanSpace.norm_sq_snocCoords, ← sq_abs (z (Fin.last n))]
    nlinarith [norm_nonneg z.initCoords, abs_nonneg (z (Fin.last n))]
  nlinarith [norm_nonneg z, norm_nonneg z.initCoords, abs_nonneg (z (Fin.last n))]

private lemma vertical_gap_and_slab_bounds {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₁ : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hε₁_pos : 0 < ε₁) (hε₁_max : ε₁ ≤ lemma1MaxEps n C N)
    (hε₁_m : 256 * (2 : ℝ) ^ m * ε₁ ≤ δ) :
    let h_step := ε₁ * (Q.ancestor (cfg.j + N)).sideLength
    64 * h_step ≤ cfg.z_t - cfg.z_b ∧ cfg.z_t - cfg.z_b ≤ 32 * cfg.r ∧
      |cfg.z_t - (cfg.Φ (Q.ancestor cfg.j).center) (Fin.last n)| ≤
        4 * (Q.ancestor cfg.j).sideLength + 6 * h_step ∧
      |cfg.z_b - (cfg.Φ (Q.ancestor cfg.j).center) (Fin.last n)| ≤
        4 * (Q.ancestor cfg.j).sideLength + 6 * h_step := by
  intro h_step
  set x_j := (Q.ancestor cfg.j).center
  set s_j := (Q.ancestor cfg.j).sideLength; set s_jN := (Q.ancestor (cfg.j + N)).sideLength
  have hs_Q : 0 < Q.sideLength := Q.sideLength_pos
  have hs_j : 0 < s_j := (Q.ancestor cfg.j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (cfg.j + N)).sideLength_pos
  have hsjN_eq_Q : s_jN = Q.sideLength * (2 : ℝ) ^ (cfg.j + N) := by
    simpa [s_jN] using ancestor_sideLength_sub Q (Nat.zero_le (cfg.j + N))
  have hsjN_eq_j : s_jN = s_j * (2 : ℝ) ^ N := ancestor_add_sideLength_eq Q cfg.j N
  have h2jN_le : (2 : ℝ) ^ (cfg.j + N) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ one_le_two (by have := cfg.hj; omega)
  have h64 : 64 * h_step ≤ cfg.z_t - cfg.z_b := by
    refine (le_trans ?_ cfg.hsep_tb)
    change 64 * (ε₁ * s_jN) ≤ (δ / 4) * Q.sideLength
    rw [hsjN_eq_Q]
    have h1 : 64 * (ε₁ * (2 : ℝ) ^ (cfg.j + N)) ≤ δ / 4 := by nlinarith
    nlinarith
  have hne_cyl : ∀ {P : ClosedCylinder n},
      0 < (Measure.map cfg.Φ μ).real P.carrier → P.carrier.Nonempty := by
    intro P hpos; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Measure.real, measure_empty, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨x₀, hx₀⟩ := hne_cyl cfg.hmeas_P_t.2.2.1; obtain ⟨y₀, hy₀⟩ := hne_cyl cfg.hmeas_P_b.2.2.1
  have hlast_le : ∀ {w}, w ∈ Metric.ball (cfg.Φ x_j) (4 * s_j) →
      |w (Fin.last n) - (cfg.Φ x_j) (Fin.last n)| ≤ 4 * s_j := by
    intro w hw
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - cfg.Φ x_j) (Fin.last n) :
        |w (Fin.last n) - (cfg.Φ x_j) (Fin.last n)| ≤ ‖w - cfg.Φ x_j‖).trans
      (dist_eq_norm w (cfg.Φ x_j) ▸ (Metric.mem_ball.mp hw).le)
  have hx₀_last := hlast_le (cfg.hP_t_ball hx₀); have hy₀_last := hlast_le (cfg.hP_b_ball hy₀)
  have hx₀_mem := ClosedCylinder.mem_carrier_iff.mp hx₀
  have hy₀_mem := ClosedCylinder.mem_carrier_iff.mp hy₀
  rw [cfg.hP_t_z.1, cfg.hP_t_z.2] at hx₀_mem; rw [cfg.hP_b_z.1, cfg.hP_b_z.2] at hy₀_mem
  have hzt_bound : |cfg.z_t - (cfg.Φ x_j) (Fin.last n)| ≤ 4 * s_j + 6 * h_step := by
    rw [abs_le] at hx₀_last ⊢; have := cfg.hz_t_gap
    constructor <;> linarith [hx₀_mem.2.1, hx₀_mem.2.2, hx₀_last.1, hx₀_last.2]
  have hzb_bound : |cfg.z_b - (cfg.Φ x_j) (Fin.last n)| ≤ 4 * s_j + 6 * h_step := by
    rw [abs_le] at hy₀_last ⊢; have := cfg.hz_b_gap
    constructor <;> linarith [hy₀_mem.2.1, hy₀_mem.2.2, hy₀_last.1, hy₀_last.2]
  have h32r : cfg.z_t - cfg.z_b ≤ 32 * cfg.r := by
    have h2N_eps := two_pow_mul_eps_le_one_sixteenth hε₁_max
    have hh_sj : h_step ≤ (1 / 16 : ℝ) * s_j := by
      change ε₁ * s_jN ≤ (1 / 16 : ℝ) * s_j; rw [hsjN_eq_j]; nlinarith
    rw [abs_le] at hzt_bound hzb_bound; have := cfg.hr_lo; linarith
  exact ⟨h64, h32r, hzt_bound, hzb_bound⟩

private lemma witness_height_le_ancestor_add_sideLength {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) {j N : ℕ} (hN : 3 ≤ N)
    {ε₁ z_wit c₀ : ℝ} (hε₁_pos : 0 < ε₁) (h2N_eps : (2 : ℝ) ^ N * ε₁ ≤ 1 / 16)
    (hbound : |z_wit - c₀| ≤ 4 * (Q.ancestor j).sideLength +
      6 * (ε₁ * (Q.ancestor (j + N)).sideLength)) :
    |z_wit - c₀| ≤ (Q.ancestor (j + N)).sideLength := by
  set s_j := (Q.ancestor j).sideLength; set s_jN := (Q.ancestor (j + N)).sideLength
  have hs_j : 0 < s_j := (Q.ancestor j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (j + N)).sideLength_pos
  have h2N_ge : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
    (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
  have h8 : 8 * s_j ≤ s_jN := by dsimp [s_j, s_jN]; rw [ancestor_add_sideLength_eq Q j N]; nlinarith
  have hε₁_le1 : ε₁ ≤ 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two; nlinarith
  have h6 : 6 * (ε₁ * s_jN) ≤ (1 / 2 : ℝ) * s_jN := by nlinarith
  change |z_wit - c₀| ≤ 4 * s_j + 6 * (ε₁ * s_jN) at hbound
  rw [abs_le] at hbound ⊢; constructor <;> linarith [mul_pos hε₁_pos hs_jN]

private lemma lemma1LowerConst_le_signed_setMean_opposite {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : 3 ≤ N) (hε₁_pos : 0 < ε₁) (hε₁_max : ε₁ ≤ lemma1MaxEps n C N)
    (hε₁_m : 256 * (2 : ℝ) ^ m * ε₁ ≤ δ)
    (hscale : ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support)
    (hε_tr_pos : 0 < ε_tr) (hε_tr_le : ε_tr ≤ ε₁ * (Q.ancestor (cfg.j + N)).sideLength)
    {sgn z_wit : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {P_src P_dst : ClosedCylinder n}
    (hsrc_c :
      P_src.axisCenter = (cfg.Φ (Q.ancestor cfg.j).center).initCoords ∧ P_src.radius = cfg.r)
    (hsrc_meas :
      0 < (Measure.map cfg.Φ μ).real P_src.carrier ∧ (Measure.map cfg.Φ μ) P_src.carrier ≠ ⊤)
    (hdst_c :
      P_dst.axisCenter = (cfg.Φ (Q.ancestor cfg.j).center).initCoords ∧ P_dst.radius = cfg.r)
    (hdst_ball : P_dst.carrier ⊆
      Metric.ball (cfg.Φ (Q.ancestor cfg.j).center) (4 * (Q.ancestor cfg.j).sideLength))
    (hzwit_last :
      |z_wit - (cfg.Φ (Q.ancestor cfg.j).center) (Fin.last n)| ≤
        (Q.ancestor (cfg.j + N)).sideLength)
    (hwit : ∀ u : EuclideanSpace ℝ (Fin n),
      u.snocCoords z_wit ∈ Metric.ball (cfg.Φ (Q.ancestor (cfg.j + N)).center)
        (2 * (Q.ancestor (cfg.j + N)).sideLength) →
      ∃ y ∈ cfg.Φ '' μ.support,
        dist y (u.snocCoords z_wit) ≤ (1 / 2) * ε₁ * (Q.ancestor (cfg.j + N)).sideLength)
    (h_w_dst : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      |w (Fin.last n) - z_wit| < ε₁ * (Q.ancestor (cfg.j + N)).sideLength →
      P_dst.zMin ≤ w (Fin.last n) ∧ w (Fin.last n) ≤ P_dst.zMax)
    (h_vert_sep : ∀ x ∈ P_src.carrier, ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      |w (Fin.last n) - z_wit| < ε₁ * (Q.ancestor (cfg.j + N)).sideLength →
      (cfg.z_t - cfg.z_b) / 2 ≤ sgn * (x (Fin.last n) - w (Fin.last n)))
    (h_vert_slab : ∀ x ∈ P_src.carrier, ∀ w ∈ P_dst.carrier,
      0 ≤ sgn * (x (Fin.last n) - w (Fin.last n)))
    (h_vert_abs : ∀ x ∈ P_src.carrier, ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      |w (Fin.last n) - z_wit| < ε₁ * (Q.ancestor (cfg.j + N)).sideLength →
      |x (Fin.last n) - w (Fin.last n)| ≤ cfg.z_t - cfg.z_b) :
    lemma1LowerConst n C ≤ sgn * setMean (Measure.map cfg.Φ μ) P_src.carrier
      (truncatedRieszCoord n (Measure.map cfg.Φ μ) ε_tr
        (P_dst.carrier.indicator 1) (Fin.last n)) := by
  classical
  set μ_rot := Measure.map cfg.Φ μ
  have : IsFiniteMeasureOnCompacts μ_rot :=
    isFiniteMeasureOnCompacts_map_linearIsometryEquiv hμ.isFiniteMeasureOnCompacts cfg.Φ
  have hC := hμ.pos_constant
  set x_j := (Q.ancestor cfg.j).center; set x_jN := (Q.ancestor (cfg.j + N)).center
  set s_j := (Q.ancestor cfg.j).sideLength; set s_jN := (Q.ancestor (cfg.j + N)).sideLength
  set h_step := ε₁ * s_jN; set c := (cfg.Φ x_j).initCoords
  have hs_j : 0 < s_j := (Q.ancestor cfg.j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (cfg.j + N)).sideLength_pos
  have hh_pos : 0 < h_step := mul_pos hε₁_pos hs_jN; have hr_pos : 0 < cfg.r := cfg.r_pos
  obtain ⟨h64, h32r, _, _⟩ := vertical_gap_and_slab_bounds cfg hε₁_pos hε₁_max hε₁_m
  have hsjN_eq_j : s_jN = s_j * (2 : ℝ) ^ N := ancestor_add_sideLength_eq Q cfg.j N
  have h2N_ge : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
    (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
  have h2N_eps := two_pow_mul_eps_le_one_sixteenth hε₁_max
  have hdiam_half : ENNReal.ofReal (h_step / 2) ≤ Metric.ediam μ.support := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hscale
    have hsm_ge : s_jN ≤ (Q.ancestor m).sideLength := by
      rw [ancestor_sideLength_sub Q (by have := cfg.hj; omega : cfg.j + N ≤ m)]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - (cfg.j + N)) := one_le_pow₀ one_le_two; nlinarith
    have : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two; have : ε₁ ≤ 1 := by nlinarith
    dsimp [h_step]; nlinarith
  have hc_dist : dist (cfg.Φ x_j) (cfg.Φ x_jN) < s_jN / 16 := by
    rw [cfg.Φ.dist_map]; exact ancestor_center_dist_lt Q cfg.j N
  set ρ_x : ℝ := (cfg.z_t - cfg.z_b) / 128
  have hρ_pos : 0 < ρ_x := by dsimp [ρ_x]; linarith
  have hh_le_2ρ : h_step ≤ 2 * ρ_x := by dsimp [ρ_x]; linarith
  have hρ_le_r4 : ρ_x ≤ cfg.r / 4 := by dsimp [ρ_x]; linarith
  have hpoint : ∀ x ∈ P_src.carrier, lemma1LowerConst n C ≤
      sgn * truncatedRieszCoord n μ_rot ε_tr (P_dst.carrier.indicator 1) (Fin.last n) x := by
    intro x hx
    have hx_mem := ClosedCylinder.mem_carrier_iff.mp hx; rw [hsrc_c.1, hsrc_c.2] at hx_mem
    let u_x := x.initCoords; let t₀ := (ρ_x + h_step) / cfg.r
    have ht₀_pos : 0 < t₀ := by positivity
    have ht₀_lt : t₀ < 1 := by rw [div_lt_one hr_pos]; linarith
    have ht₀_mul : t₀ * cfg.r = ρ_x + h_step := div_mul_cancel₀ _ hr_pos.ne'
    let u_mid := (1 - t₀) • u_x + t₀ • c
    have hu_mid_ux : dist u_mid u_x ≤ ρ_x + h_step := by
      rw [dist_eq_norm, show u_mid - u_x = t₀ • (c - u_x) by dsimp [u_mid]; module,
        norm_smul, Real.norm_of_nonneg ht₀_pos.le, ← dist_eq_norm, dist_comm]
      exact (mul_le_mul_of_nonneg_left hx_mem.1 ht₀_pos.le).trans_eq ht₀_mul
    have hu_mid_c : dist u_mid c ≤ cfg.r - (ρ_x + h_step) := by
      rw [dist_eq_norm, show u_mid - c = (1 - t₀) • (u_x - c) by dsimp [u_mid]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hx_mem.1 (by linarith)).trans_eq
        (by rw [sub_mul, one_mul, ht₀_mul])
    obtain ⟨U_x, hU_sub, hU_sep, hU_cov⟩ := exists_finset_maximal_separated
      (isCompact_closedBall u_mid ρ_x) (by positivity : 0 < 4 * h_step)
    have hU_card : ρ_x ^ n ≤ (U_x.card : ℝ) * (4 * h_step) ^ n :=
      card_maximal_separated_disk_ge hρ_pos (by positivity) hU_cov
    have hex_y : ∀ v : EuclideanSpace ℝ (Fin n),
        ∃ y : EuclideanSpace ℝ (Fin (n + 1)), v ∈ U_x →
          y ∈ cfg.Φ '' μ.support ∧ dist y (v.snocCoords z_wit) ≤ (1 / 2) * h_step := fun v ↦ by
      by_cases hv : v ∈ U_x
      · have hv_ball : v.snocCoords z_wit ∈ Metric.ball (cfg.Φ x_jN) (2 * s_jN) := by
          have hv_c : dist v c ≤ s_j := by
            have := Metric.mem_closedBall.mp (hU_sub hv); have := cfg.hr_hi
            linarith [dist_triangle v u_mid c]
          have hv_xj : dist (v.snocCoords z_wit) (cfg.Φ x_j) ≤ s_j + s_jN := by
            refine (norm_le_norm_initCoords_add_abs_last (v.snocCoords z_wit - cfg.Φ x_j)).trans ?_
            rw [EuclideanSpace.initCoords_sub, EuclideanSpace.initCoords_snocCoords,
              ← dist_eq_norm, PiLp.sub_apply, EuclideanSpace.snocCoords_last]
            linarith
          have h8 : 8 * s_j ≤ s_jN := by rw [hsjN_eq_j]; nlinarith
          rw [Metric.mem_ball]
          linarith [dist_triangle (v.snocCoords z_wit) (cfg.Φ x_j) (cfg.Φ x_jN),
            hv_xj, hc_dist, h8, hs_j]
        obtain ⟨y, hyS, hyd⟩ := hwit v hv_ball
        exact ⟨y, fun _ ↦ ⟨hyS, by dsimp [h_step]; linarith⟩⟩
      · exact ⟨cfg.Φ x_j, fun h ↦ (hv h).elim⟩
    choose y hy_spec using hex_y
    have hwu_of_ball : ∀ v ∈ U_x, ∀ w ∈ Metric.ball (y v) (h_step / 2),
        dist w (v.snocCoords z_wit) < h_step := fun v hv w hw ↦
      (dist_triangle w (y v) (v.snocCoords z_wit)).trans_lt
        (by linarith [Metric.mem_ball.mp hw, (hy_spec v hv).2])
    have hw_last_of_ball : ∀ v ∈ U_x, ∀ w ∈ Metric.ball (y v) (h_step / 2),
        |w (Fin.last n) - z_wit| < h_step := fun v hv w hw ↦ by
      have h1 : |w (Fin.last n) - z_wit| ≤ dist w (v.snocCoords z_wit) := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs, EuclideanSpace.snocCoords_last] using
          PiLp.norm_apply_le (w - v.snocCoords z_wit) (Fin.last n)
      exact h1.trans_lt (hwu_of_ball v hv w hw)
    let E_x := {w : EuclideanSpace ℝ (Fin (n + 1)) | ε_tr < dist x w}
    have hEm : MeasurableSet E_x := measurableSet_dist_gt x ε_tr
    have hball_sub : ∀ v ∈ U_x, Metric.ball (y v) (h_step / 2) ⊆ P_dst.carrier ∩ E_x := by
      intro v hv w hw
      have hw_last := hw_last_of_ball v hv w hw; have hwu := hwu_of_ball v hv w hw
      refine ⟨?_, ?_⟩
      · rw [ClosedCylinder.mem_carrier_iff, hdst_c.1, hdst_c.2]
        have h1 : dist w.initCoords v ≤ dist w (v.snocCoords z_wit) := by
          simpa [EuclideanSpace.initCoords_snocCoords] using
            EuclideanSpace.lipschitzWith_initCoords.dist_le_mul w (v.snocCoords z_wit)
        have := Metric.mem_closedBall.mp (hU_sub hv)
        exact ⟨by linarith [dist_triangle w.initCoords v u_mid, dist_triangle w.initCoords u_mid c],
          h_w_dst w hw_last⟩
      · change ε_tr < dist x w
        have h1 : 64 * ρ_x ≤ dist x w := by
          have h2 : |x (Fin.last n) - w (Fin.last n)| ≤ dist x w := by
            rw [dist_eq_norm]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - w) (Fin.last n)
          have h3 := h_vert_sep x hx w hw_last; dsimp [ρ_x] at h3 ⊢
          rcases hsgn with rfl | rfl <;>
            linarith [(le_abs_self _).trans h2, (neg_le_abs _).trans h2]
        linarith
    have hdisj : (↑U_x : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
        (fun v ↦ Metric.ball (y v) (h_step / 2)) := by
      intro v₁ hv₁ v₂ hv₂ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
      have hv_sep : 4 * h_step ≤ dist (v₁.snocCoords z_wit) (v₂.snocCoords z_wit) := by
        rw [(EuclideanSpace.isometry_snocCoords_const n z_wit).dist_eq]
        exact hU_sep v₁ hv₁ v₂ hv₂ hne
      have hy_sep : 3 * h_step ≤ dist (y v₁) (y v₂) := by
        have htri1 := dist_triangle (v₁.snocCoords z_wit) (y v₁) (v₂.snocCoords z_wit)
        have htri2 := dist_triangle (y v₁) (y v₂) (v₂.snocCoords z_wit)
        rw [dist_comm (v₁.snocCoords z_wit) (y v₁)] at htri1
        linarith [(hy_spec v₁ hv₁).2, (hy_spec v₂ hv₂).2]
      have hw₁' : dist (y v₁) w < h_step / 2 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hw₁
      have hw₂' : dist w (y v₂) < h_step / 2 := Metric.mem_ball.mp hw₂
      linarith [dist_triangle (y v₁) w (y v₂)]
    set m_lo : ℝ := (64 / (136 : ℝ) ^ (n + 1)) * ρ_x ^ (-(n : ℝ))
    have hm_lo_pos : 0 < m_lo := by positivity
    have hkern_ball : ∀ v ∈ U_x, ∀ w ∈ Metric.ball (y v) (h_step / 2),
        m_lo ≤ sgn * rieszCoordKernel n (Fin.last n) (x - w) := fun v hv w hw ↦ by
      have hw_last := hw_last_of_ball v hv w hw; have hwu := hwu_of_ball v hv w hw
      have hvert_ge : 64 * ρ_x ≤ sgn * (x (Fin.last n) - w (Fin.last n)) := by
        have := h_vert_sep x hx w hw_last; dsimp [ρ_x]; linarith
      have hhoriz_le : ‖(x - w).initCoords‖ ≤ 6 * ρ_x := by
        rw [EuclideanSpace.initCoords_sub, ← dist_eq_norm]
        change dist u_x w.initCoords ≤ 6 * ρ_x
        have h1 : dist w.initCoords v ≤ dist w (v.snocCoords z_wit) := by
          simpa [EuclideanSpace.initCoords_snocCoords] using
            EuclideanSpace.lipschitzWith_initCoords.dist_le_mul w (v.snocCoords z_wit)
        have hv_ball := Metric.mem_closedBall.mp (hU_sub hv)
        have hux_v : dist u_x v ≤ 2 * ρ_x + h_step := by
          calc dist u_x v ≤ dist u_x u_mid + dist u_mid v := dist_triangle u_x u_mid v
            _ ≤ (ρ_x + h_step) + ρ_x :=
                add_le_add (by rw [dist_comm]; exact hu_mid_ux) (by rw [dist_comm]; exact hv_ball)
            _ = 2 * ρ_x + h_step := by ring
        calc dist u_x w.initCoords ≤ dist u_x v + dist v w.initCoords :=
              dist_triangle u_x v w.initCoords
          _ ≤ (2 * ρ_x + h_step) + h_step :=
              add_le_add hux_v (by rw [dist_comm]; exact h1.trans hwu.le)
          _ ≤ 6 * ρ_x := by linarith
      have hv_abs : |(x - w) (Fin.last n)| ≤ 128 * ρ_x := by
        rw [PiLp.sub_apply]; have := h_vert_abs x hx w hw_last; dsimp [ρ_x]; linarith
      have hnorm_le : ‖x - w‖ ≤ 136 * ρ_x := by
        linarith [norm_le_norm_initCoords_add_abs_last (x - w)]
      have hnorm_pos : 0 < ‖x - w‖ := by
        have h1 := PiLp.norm_apply_le (x - w) (Fin.last n)
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
        rcases hsgn with rfl | rfl <;> linarith [(le_abs_self _).trans h1, (neg_le_abs _).trans h1]
      rw [rieszCoordKernel_eq_mul, PiLp.sub_apply, ← mul_assoc, mul_comm sgn, mul_assoc]
      have hz_nonpos : -(n : ℝ) - 1 ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have hrpow : (136 * ρ_x) ^ (-(n : ℝ) - 1) ≤ ‖x - w‖ ^ (-(n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le hz_nonpos
      have hm_eq : m_lo = (136 * ρ_x) ^ (-(n : ℝ) - 1) * (64 * ρ_x) := by
        rw [Real.mul_rpow (by positivity) hρ_pos.le,
          show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hρ_split : ρ_x ^ (-((n + 1 : ℕ) : ℝ)) * ρ_x = ρ_x ^ (-(n : ℝ)) := by
          rw [← Real.rpow_add_one hρ_pos.ne']; congr 1; push_cast; ring
        dsimp [m_lo]; calc (64 / (136 : ℝ) ^ (n + 1)) * ρ_x ^ (-(n : ℝ))
            = (64 / (136 : ℝ) ^ (n + 1)) * (ρ_x ^ (-((n + 1 : ℕ) : ℝ)) * ρ_x) := by rw [hρ_split]
          _ = ((136 : ℝ) ^ (n + 1))⁻¹ * ρ_x ^ (-((n + 1 : ℕ) : ℝ)) * (64 * ρ_x) := by ring
      rw [hm_eq]; exact mul_le_mul hrpow hvert_ge (by positivity) (Real.rpow_nonneg hnorm_pos.le _)
    have hDst_bdd : Bornology.IsBounded P_dst.carrier := Metric.isBounded_ball.subset hdst_ball
    have hDstE_fin : μ_rot (P_dst.carrier ∩ E_x) < ⊤ :=
      (hDst_bdd.subset Set.inter_subset_left).measure_lt_top
    have hmeas_kn : Measurable (rieszCoordKernel n (Fin.last n)) := by
      rw [show rieszCoordKernel n (Fin.last n) = fun z ↦ ‖z‖ ^ (-(n : ℝ) - 1) * z (Fin.last n) from
        funext (rieszCoordKernel_eq_mul (Fin.last n))]
      exact (continuous_norm.measurable.pow_const _).mul
        (EuclideanSpace.proj (Fin.last n)).continuous.measurable
    have hint_DstE : IntegrableOn (fun w ↦ sgn * rieszCoordKernel n (Fin.last n) (x - w))
        (P_dst.carrier ∩ E_x) μ_rot :=
      (IntegrableOn.of_bound hDstE_fin
        ((hmeas_kn.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (ε_tr ^ (-(n : ℝ)))
        (by filter_upwards [ae_restrict_mem (P_dst.measurableSet_carrier.inter hEm)] with w hw
            rw [Real.norm_eq_abs]; refine (abs_rieszCoordKernel_le (Fin.last n) (x - w)).trans
              (Real.rpow_le_rpow_of_nonpos hε_tr_pos (dist_eq_norm x w ▸ hw.2.le)
                (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)))).const_mul sgn
    have hsum_int : ∑ v ∈ U_x, ∫ w in Metric.ball (y v) (h_step / 2),
          (sgn * rieszCoordKernel n (Fin.last n) (x - w)) ∂μ_rot ≤
        sgn * truncatedRieszCoord n μ_rot ε_tr (P_dst.carrier.indicator 1) (Fin.last n) x := by
      rw [← integral_biUnion_finset U_x (fun _ _ ↦ measurableSet_ball) hdisj
        (fun v hv ↦ hint_DstE.mono_set (hball_sub v hv)),
        truncatedRieszCoord_apply, ← integral_const_mul]
      have hcongr : ∫ w in E_x, sgn *
            ((P_dst.carrier.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) w) *
            rieszCoordKernel n (Fin.last n) (x - w)) ∂μ_rot =
          ∫ w in P_dst.carrier ∩ E_x, (sgn * rieszCoordKernel n (Fin.last n) (x - w)) ∂μ_rot := by
        rw [← integral_indicator hEm, ← integral_indicator (P_dst.measurableSet_carrier.inter hEm)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          by_cases hwE : w ∈ E_x <;> by_cases hwP : w ∈ P_dst.carrier <;>
            simp [hwE, hwP, Set.indicator])
      rw [hcongr]; refine setIntegral_mono_set hint_DstE
        (ae_restrict_of_forall_mem (P_dst.measurableSet_carrier.inter hEm) fun w ⟨hwDst, _⟩ ↦ ?_)
        (iUnion₂_subset hball_sub).eventuallySubset
      dsimp only
      rw [rieszCoordKernel_eq_mul, PiLp.sub_apply, ← mul_assoc, mul_comm sgn, mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (h_vert_slab x hx w hwDst)
    have hball_int : ∀ v ∈ U_x, (C⁻¹ * (h_step / 2) ^ n) * m_lo ≤
        ∫ w in Metric.ball (y v) (h_step / 2),
          (sgn * rieszCoordKernel n (Fin.last n) (x - w)) ∂μ_rot := by
      intro v hv
      have hB_fin : μ_rot (Metric.ball (y v) (h_step / 2)) ≠ ⊤ :=
        (Metric.isBounded_ball.measure_lt_top).ne
      have hlow_real : C⁻¹ * (h_step / 2) ^ n ≤ μ_rot.real (Metric.ball (y v) (h_step / 2)) := by
        have hlow_r := ENNReal.toReal_mono hB_fin
          (measure_map_adr_lower_bound hμ cfg.Φ (hy_spec v hv).1 (half_pos hh_pos) hdiam_half)
        rwa [ENNReal.toReal_ofReal (by positivity)] at hlow_r
      calc (C⁻¹ * (h_step / 2) ^ n) * m_lo ≤ μ_rot.real (Metric.ball (y v) (h_step / 2)) * m_lo :=
            mul_le_mul_of_nonneg_right hlow_real hm_lo_pos.le
        _ = ∫ _ in Metric.ball (y v) (h_step / 2), m_lo ∂μ_rot := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ w in Metric.ball (y v) (h_step / 2),
              (sgn * rieszCoordKernel n (Fin.last n) (x - w)) ∂μ_rot :=
            setIntegral_mono_on (integrableOn_const hB_fin)
              (hint_DstE.mono_set (hball_sub v hv)) measurableSet_ball (hkern_ball v hv)
    have hconst_le : lemma1LowerConst n C ≤ (U_x.card : ℝ) * ((C⁻¹ * (h_step / 2) ^ n) * m_lo) := by
      have hρ_inv : ρ_x ^ n * ρ_x ^ (-(n : ℝ)) = 1 := by
        rw [← Real.rpow_natCast ρ_x n, ← Real.rpow_add hρ_pos, add_neg_cancel, Real.rpow_zero]
      have h1 : 1 ≤ (U_x.card : ℝ) * ((8 : ℝ) ^ n * (h_step / 2) ^ n) * ρ_x ^ (-(n : ℝ)) :=
        (hρ_inv.symm.trans_le
          (mul_le_mul_of_nonneg_right hU_card (Real.rpow_nonneg hρ_pos.le _))).trans_eq
          (by rw [show (4 * h_step) ^ n = (8 : ℝ) ^ n * (h_step / 2) ^ n by
            rw [← mul_pow]; congr 1; ring])
      calc lemma1LowerConst n C = (64 / (C * (8 : ℝ) ^ n * (136 : ℝ) ^ (n + 1))) * 1 := by
              rw [lemma1LowerConst_def,
                show (1088 : ℝ) ^ n = (8 : ℝ) ^ n * (136 : ℝ) ^ n by rw [← mul_pow]; norm_num,
                pow_succ]; ring
        _ ≤ (64 / (C * (8 : ℝ) ^ n * (136 : ℝ) ^ (n + 1))) *
              ((U_x.card : ℝ) * ((8 : ℝ) ^ n * (h_step / 2) ^ n) * ρ_x ^ (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (U_x.card : ℝ) * ((C⁻¹ * (h_step / 2) ^ n) * m_lo) := by
            dsimp [m_lo]; field_simp [hC.ne', (by positivity : (8 : ℝ) ^ n ≠ 0)]
    exact hconst_le.trans ((by rw [Finset.sum_const, nsmul_eq_mul] :
      (U_x.card : ℝ) * ((C⁻¹ * (h_step / 2) ^ n) * m_lo) =
        ∑ _ ∈ U_x, ((C⁻¹ * (h_step / 2) ^ n) * m_lo)).trans_le
      ((Finset.sum_le_sum hball_int).trans hsum_int))
  have hint_mean := integrableOn_truncatedRieszCoord_indicator hε_tr_pos (Fin.last n)
    P_dst.measurableSet_carrier (Metric.isBounded_ball.subset hdst_ball)
    P_src.measurableSet_carrier hsrc_meas.2.lt_top
  rw [setMean_apply, smul_eq_mul, ← mul_assoc, mul_comm sgn, mul_assoc,
    le_inv_mul_iff₀ hsrc_meas.1, ← integral_const_mul, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const hsrc_meas.2) (hint_mean.const_mul sgn)
    P_src.measurableSet_carrier hpoint

/-- Opposite-cylinder vertical Riesz mean lower bounds
`lemma1LowerConst n C ≤ m_{P_t}(R^{n+1} 1_{P_b})` and
`lemma1LowerConst n C ≤ -m_{P_b}(R^{n+1} 1_{P_t})`. -/
theorem lemma1LowerConst_le_opposite_setMeans {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₁ ε_tr : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : 3 ≤ N) (hε₁_pos : 0 < ε₁) (hε₁_max : ε₁ ≤ lemma1MaxEps n C N)
    (hε₁_m : 256 * (2 : ℝ) ^ m * ε₁ ≤ δ)
    (hscale : ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support)
    (hε_tr_pos : 0 < ε_tr) (hε_tr_le : ε_tr ≤ ε₁ * (Q.ancestor (cfg.j + N)).sideLength) :
    lemma1LowerConst n C ≤ setMean (Measure.map cfg.Φ μ) cfg.P_t.carrier
        (truncatedRieszCoord n (Measure.map cfg.Φ μ) ε_tr
          (cfg.P_b.carrier.indicator 1) (Fin.last n)) ∧
      lemma1LowerConst n C ≤ -setMean (Measure.map cfg.Φ μ) cfg.P_b.carrier
        (truncatedRieszCoord n (Measure.map cfg.Φ μ) ε_tr
          (cfg.P_t.carrier.indicator 1) (Fin.last n)) := by
  obtain ⟨h64, _, hzt_bound, hzb_bound⟩ := vertical_gap_and_slab_bounds cfg hε₁_pos hε₁_max hε₁_m
  have h2N := two_pow_mul_eps_le_one_sixteenth hε₁_max
  set s_j := (Q.ancestor cfg.j).sideLength; set s_jN := (Q.ancestor (cfg.j + N)).sideLength
  set h_step := ε₁ * s_jN
  have hh_pos : 0 < h_step := mul_pos hε₁_pos (Q.ancestor (cfg.j + N)).sideLength_pos
  have hzb_wit_bound :
      |cfg.z_b + 2 * h_step - (cfg.Φ (Q.ancestor cfg.j).center) (Fin.last n)| ≤
        4 * s_j + 6 * h_step := by
    rw [abs_le] at hzt_bound hzb_bound ⊢
    constructor <;> linarith [cfg.hz_b_gap.1, cfg.hz_order.2.1, cfg.hz_order.2.2, hh_pos]
  have hzt_wit_bound :
      |cfg.z_t - 2 * h_step - (cfg.Φ (Q.ancestor cfg.j).center) (Fin.last n)| ≤
        4 * s_j + 6 * h_step := by
    rw [abs_le] at hzt_bound hzb_bound ⊢
    constructor <;> linarith [cfg.hz_t_gap.1, cfg.hz_order.1, cfg.hz_order.2.1, hh_pos]
  refine ⟨?_, ?_⟩
  · simpa using lemma1LowerConst_le_signed_setMean_opposite hμ cfg hN hε₁_pos hε₁_max hε₁_m
      hscale hε_tr_pos hε_tr_le (Or.inl rfl) ⟨cfg.hP_t_center, cfg.hP_t_radius⟩
      ⟨cfg.hmeas_P_t.2.2.1, cfg.hmeas_P_t.2.2.2⟩ ⟨cfg.hP_b_center, cfg.hP_b_radius⟩
      cfg.hP_b_ball
      (witness_height_le_ancestor_add_sideLength Q hN hε₁_pos h2N hzb_wit_bound)
      (by simpa only [h_step, s_jN, mul_assoc] using cfg.hplane_b_witness)
      (fun w hw ↦ ⟨by rw [cfg.hP_b_z.1]; linarith [(abs_lt.mp hw).1, hh_pos],
        by rw [cfg.hP_b_z.2]; linarith [(abs_lt.mp hw).2, cfg.hz_b_gap.1]⟩)
      (fun x hx w hw ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_t_z.1] at hm
        change |w (Fin.last n) - (cfg.z_b + 2 * h_step)| < h_step at hw
        linarith [(abs_lt.mp hw).2, cfg.hz_t_gap.2, hm.2.1, h64])
      (fun x hx w hw ↦ by
        have h1 := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_t_z.1] at h1
        have h2 := ClosedCylinder.mem_carrier_iff.mp hw; rw [cfg.hP_b_z.2] at h2
        linarith [h1.2.1, h2.2.2, cfg.hz_order.2.1])
      (fun x hx w hw ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_t_z.1, cfg.hP_t_z.2] at hm
        change |w (Fin.last n) - (cfg.z_b + 2 * h_step)| < h_step at hw
        rw [abs_of_pos (by linarith [(abs_lt.mp hw).2, cfg.hz_t_gap.2, hm.2.1, h64])]
        linarith [(abs_lt.mp hw).1, hm.2.2, hh_pos])
  · simpa [neg_mul] using lemma1LowerConst_le_signed_setMean_opposite hμ cfg hN hε₁_pos hε₁_max
      hε₁_m hscale hε_tr_pos hε_tr_le (Or.inr rfl) ⟨cfg.hP_b_center, cfg.hP_b_radius⟩
      ⟨cfg.hmeas_P_b.2.2.1, cfg.hmeas_P_b.2.2.2⟩ ⟨cfg.hP_t_center, cfg.hP_t_radius⟩
      cfg.hP_t_ball
      (witness_height_le_ancestor_add_sideLength Q hN hε₁_pos h2N hzt_wit_bound)
      (by simpa only [h_step, s_jN, mul_assoc] using cfg.hplane_t_witness)
      (fun w hw ↦ ⟨by rw [cfg.hP_t_z.1]; linarith [(abs_lt.mp hw).1, cfg.hz_t_gap.1],
        by rw [cfg.hP_t_z.2]; linarith [(abs_lt.mp hw).2, hh_pos]⟩)
      (fun x hx w hw ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_b_z.2] at hm
        change |w (Fin.last n) - (cfg.z_t - 2 * h_step)| < h_step at hw
        linarith [(abs_lt.mp hw).1, cfg.hz_b_gap.2, hm.2.2, h64])
      (fun x hx w hw ↦ by
        have h1 := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_b_z.2] at h1
        have h2 := ClosedCylinder.mem_carrier_iff.mp hw; rw [cfg.hP_t_z.1] at h2
        linarith [h1.2.2, h2.2.1, cfg.hz_order.2.1])
      (fun x hx w hw ↦ by
        have hm := ClosedCylinder.mem_carrier_iff.mp hx; rw [cfg.hP_b_z.1, cfg.hP_b_z.2] at hm
        change |w (Fin.last n) - (cfg.z_t - 2 * h_step)| < h_step at hw
        rw [abs_sub_comm, abs_of_pos (by linarith [(abs_lt.mp hw).1, cfg.hz_b_gap.2, hm.2.2, h64])]
        linarith [(abs_lt.mp hw).2, hm.2.1, hh_pos])

end OppositeCylinderLowerBound

end Papers.arxiv_2509_26547
