module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08676.CirclePolar

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Rotational Power Surfaces and Hausdorff Surface Measure

This module defines the rotational power surfaces
\[
  \mathcal{S}_{k,R} = \{(x', x_n) \in \mathbb{R}^{n-1} \times \mathbb{R} :
    x_n = |x'|^k,\ 0 < |x'| \le R\}
\]
inside `EuclideanSpace ℝ (Fin n)` ($n \ge 3$, $k > 0$, $R > 0$), constructs the normalized
$(n - 1)$-dimensional Euclidean Hausdorff surface measure $\sigma_{k,R}$ via the graph area
formula, and establishes invariance of $\sigma_{k,R}$ under the planar circle rotation action
together with measure-zero nullity of the singular axis
$N = \{x \in \mathcal{S}_{k,R} : x_1 = x_2 = 0\}$.

## Main declarations

- `Papers.arxiv_2512_08676.powerSurface`, `Papers.arxiv_2512_08676.powerSurface_def`,
  `Papers.arxiv_2512_08676.mem_powerSurface_iff`,
  `Papers.arxiv_2512_08676.measurableSet_powerSurface`: the rotational power surface
  $\mathcal{S}_{k,R}$ inside `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) and its Borel measurability.
- `Papers.arxiv_2512_08676.powerSurfaceMeasure`,
  `Papers.arxiv_2512_08676.powerSurfaceMeasure_def`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_powerSurface_eq_lintegral`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_powerSurface_pos`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_powerSurface_lt_top`,
  `Papers.arxiv_2512_08676.isProbabilityMeasure_powerSurfaceMeasure`: the normalized
  $(n - 1)$-dimensional Euclidean Hausdorff surface measure $\sigma_{k,R}$, graph area
  formula, strict positivity, finiteness, and probability-measure normalization.
- `Papers.arxiv_2512_08676.powerSurfaceRotation`,
  `Papers.arxiv_2512_08676.coe_powerSurfaceRotation`,
  `Papers.arxiv_2512_08676.powerSurfaceRotation_zero`,
  `Papers.arxiv_2512_08676.powerSurfaceRotation_add`,
  `Papers.arxiv_2512_08676.measurable_powerSurfaceRotation`,
  `Papers.arxiv_2512_08676.measurePreserving_powerSurfaceRotation`: restriction of
  `planeRotation` to $\mathcal{S}_{k,R}$ as a measure-preserving isometry equivalence.
- `Papers.arxiv_2512_08676.powerSurfaceAxisSet`,
  `Papers.arxiv_2512_08676.powerSurfaceAxisSet_def`,
  `Papers.arxiv_2512_08676.mem_powerSurfaceAxisSet_iff`,
  `Papers.arxiv_2512_08676.measurableSet_powerSurfaceAxisSet`,
  `Papers.arxiv_2512_08676.powerSurfaceMeasure_powerSurfaceAxisSet_eq_zero`: the singular axis
  $N = \{x \in \mathcal{S}_{k,R} : x_1 = x_2 = 0\}$ and its $\sigma_{k,R}$-nullity.

## Source correspondence

- `\label{thm:power-surface-Raimi}`, `\label{section-power-surface}`
  (`Raimi_s_theorem__1_.tex`, Sections 1 and 4): definition of
  rotational power surfaces $\mathcal{S}_{k,R}$, normalized $(n - 1)$-dimensional Euclidean
  Hausdorff surface measure $\sigma_{k,R}$, planar rotation invariance, and nullity of the
  singular axis $N$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Metric Set TauCeti
open scoped ENNReal Real

/-! ### 1. Rotational Power Surface $\mathcal{S}_{k,R}$ and Surface Measure Normalization -/

section SurfaceDef

/-- The rotational power surface
$\mathcal{S}_{k,R} = \{(x', x_n) \in \mathbb{R}^{n-1} \times \mathbb{R} : x_n = |x'|^k,\
0 < |x'| \le R\}$ inside `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`). -/
def powerSurface {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ =
      ‖planeInit hn x‖ ^ k ∧
    0 < ‖planeInit hn x‖ ∧
    ‖planeInit hn x‖ ≤ R}

/-- Definitional characterization of `powerSurface`. -/
theorem powerSurface_def {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    powerSurface hn k R =
      {x | x ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ =
          ‖planeInit hn x‖ ^ k ∧
        0 < ‖planeInit hn x‖ ∧
        ‖planeInit hn x‖ ≤ R} := by
  rfl

/-- Membership characterization for `powerSurface`. -/
@[simp, grind =]
theorem mem_powerSurface_iff {n : ℕ} (hn : 3 ≤ n) {k R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ powerSurface hn k R ↔
      x ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ =
          ‖planeInit hn x‖ ^ k ∧
        0 < ‖planeInit hn x‖ ∧
        ‖planeInit hn x‖ ≤ R :=
  Iff.rfl

/-- `powerSurface hn k R` is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_powerSurface {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    MeasurableSet (powerSurface hn k R) := by
  have hm_last :
      Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        x ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ :=
    (EuclideanSpace.proj (⟨n - 1,
      Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ :
      Fin n)).continuous.measurable
  have hm_norm :
      Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖planeInit hn x‖ :=
    (continuous_norm.comp (continuous_planeInit hn)).measurable
  have hm_pow :
      Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖planeInit hn x‖ ^ k :=
    hm_norm.pow_const k
  exact (measurableSet_eq_fun hm_last hm_pow).inter
    ((measurableSet_lt measurable_const hm_norm).inter
      (measurableSet_le hm_norm measurable_const))

/-- Normalized `(n - 1)`-dimensional Euclidean Hausdorff surface measure $\sigma_{k,R}$ on
`powerSurface hn k R`. -/
def powerSurfaceMeasure {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) : Measure (powerSurface hn k R) :=
  (μHE[n - 1] (powerSurface hn k R))⁻¹ •
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val

/-- Definitional characterization of `powerSurfaceMeasure`. -/
theorem powerSurfaceMeasure_def {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    powerSurfaceMeasure hn k R =
      (μHE[n - 1] (powerSurface hn k R))⁻¹ •
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val := by
  rfl

private def powerDomain (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
  {x' | 0 < ‖x'‖ ∧ ‖x'‖ ≤ R}

private lemma measurableSet_powerDomain (n : ℕ) (R : ℝ) :
    MeasurableSet (powerDomain n R) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private lemma powerSurface_eq_image_normalGraph {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    powerSurface hn k R =
      (snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)) ''
        (normalGraphEmbedding (fun x' : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖x'‖ ^ k) ''
          powerDomain n R) := by
  let e := snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
  ext x
  simp only [mem_powerSurface_iff, mem_image, exists_exists_and_eq_and, powerDomain,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hlast, hpos, hle⟩
    refine ⟨planeInit hn x, ⟨hpos, hle⟩, ?_⟩
    apply e.symm.injective
    rw [e.symm_apply_apply, snocRealEquiv_symm_apply hn x]
    apply WithLp.ofLp_injective 2
    ext <;> simp [hlast]
  · rintro ⟨x', ⟨hpos, hle⟩, rfl⟩
    have hinit : planeInit hn (e (normalGraphEmbedding (fun y ↦ ‖y‖ ^ k) x')) = x' := by
      dsimp only [e]
      rw [planeInit_snocRealEquiv]
      exact normalGraphEmbedding_snd _ _
    have hlast :
        (e (normalGraphEmbedding (fun y ↦ ‖y‖ ^ k) x'))
          ⟨n - 1, Nat.sub_lt (Nat.le_trans (by decide : 1 ≤ 3) hn) zero_lt_one⟩ = ‖x'‖ ^ k := by
      dsimp only [e]
      rw [snocRealEquiv_apply_last]
      exact normalGraphEmbedding_fst _ _
    rw [hinit, hlast]
    exact ⟨rfl, hpos, hle⟩

private lemma hasFDerivAt_norm_rpow (n : ℕ) (k : ℝ)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} (hx' : x' ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖y‖ ^ k)
      ((k * ‖x'‖ ^ (k - 1)) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖y‖) x') x' := by
  have hn_pos : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖y‖) x' :=
    differentiableAt_id.norm ℝ hx'
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ k) (k * ‖x'‖ ^ (k - 1)) ‖x'‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hn_pos.ne')
  exact hrpow.comp_hasFDerivAt x' hnorm_diff.hasFDerivAt

private lemma norm_fderiv_norm_rpow {n : ℕ} (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} (hx' : x' ≠ 0) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖y‖ ^ k) x'‖ = k * ‖x'‖ ^ (k - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖y‖) x' :=
    differentiableAt_id.norm ℝ hx'
  rw [(hasFDerivAt_norm_rpow n k hx').fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_fderiv_norm hnorm_diff, mul_one]

/-- Exact area formula for the `(n - 1)`-dimensional Euclidean Hausdorff measure of
`powerSurface hn k R`:
`μHE[n - 1] (powerSurface hn k R) = ∫⁻ x' in {0 < ‖x'‖ ≤ R}, √(1 + (k * ‖x'‖^(k - 1))²)`. -/
theorem euclideanHausdorffMeasure_powerSurface_eq_lintegral {n : ℕ} (hn : 3 ≤ n)
    {k : ℝ} (hk : 0 < k) (R : ℝ) :
    μHE[n - 1] (powerSurface hn k R) =
      ∫⁻ x' in {x' : EuclideanSpace ℝ (Fin (n - 1)) | 0 < ‖x'‖ ∧ ‖x'‖ ≤ R},
        ENNReal.ofReal (Real.sqrt (1 + (k * ‖x'‖ ^ (k - 1)) ^ 2)) := by
  let e := snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ ‖x'‖ ^ k
  have hdiff : ∀ x' ∈ powerDomain n R, DifferentiableAt ℝ φ x' := fun x' hx' ↦
    (hasFDerivAt_norm_rpow n k (norm_pos_iff.mp hx'.1)).differentiableAt
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  have harea :=
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      (measurableSet_powerDomain n R) hdiff
  rw [hfr] at harea
  rw [powerSurface_eq_image_normalGraph hn k R, e.isometry.euclideanHausdorffMeasure_image, harea]
  refine setLIntegral_congr_fun (measurableSet_powerDomain n R) fun x' hx' ↦ ?_
  rw [norm_fderiv_norm_rpow hn hk (norm_pos_iff.mp hx'.1)]

/-- `powerSurface hn k R` has strictly positive `(n - 1)`-dimensional Hausdorff measure whenever
`0 < R`. -/
theorem euclideanHausdorffMeasure_powerSurface_pos {n : ℕ} (hn : 3 ≤ n) (k : ℝ)
    {R : ℝ} (hR : 0 < R) :
    0 < μHE[n - 1] (powerSurface hn k R) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  let e := snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ ‖x'‖ ^ k
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  have hvol_le : volume (powerDomain n R) ≤ μHE[n - 1] (powerSurface hn k R) := by
    have hlow :=
      volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ (powerDomain n R)
    rw [hfr] at hlow
    rw [powerSurface_eq_image_normalGraph hn k R, e.isometry.euclideanHausdorffMeasure_image]
    exact hlow
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R \ {0} ⊆ powerDomain n R := by
    rintro x' ⟨hx_ball, hx_zero⟩
    refine ⟨norm_pos_iff.mpr hx_zero, (mem_ball_zero_iff.mp hx_ball).le⟩
  have hvol_pos : 0 < volume (powerDomain n R) := by
    have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
      measure_ball_pos volume 0 hR
    have hdiff_eq :
        volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R \ ({0} : Set _)) =
          volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) :=
      measure_sdiff_null (measure_singleton 0)
    exact hball_pos.trans_le (hdiff_eq.symm.le.trans (measure_mono hball_sub))
  exact hvol_pos.trans_le hvol_le

/-- `powerSurface hn k R` has finite `(n - 1)`-dimensional Hausdorff measure whenever `0 < k` and
`0 < R`. -/
theorem euclideanHausdorffMeasure_powerSurface_lt_top {n : ℕ} (hn : 3 ≤ n)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    μHE[n - 1] (powerSurface hn k R) < ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, by simp⟩⟩
  rw [euclideanHausdorffMeasure_powerSurface_eq_lintegral hn hk R]
  let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ 1 + k * ‖x'‖ ^ (k - 1)
  have hsqrt_le :
      ∀ x' : EuclideanSpace ℝ (Fin (n - 1)),
        Real.sqrt (1 + (k * ‖x'‖ ^ (k - 1)) ^ 2) ≤ g x' := fun x' ↦ by
    have ha : 0 ≤ k * ‖x'‖ ^ (k - 1) := by positivity
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hg_nn : ∀ x' : EuclideanSpace ℝ (Fin (n - 1)), 0 ≤ g x' := fun x' ↦ by
    have ha : 0 ≤ k * ‖x'‖ ^ (k - 1) := by positivity
    dsimp only [g]
    linarith
  have hdom_le :
      ∫⁻ x' in powerDomain n R, ENNReal.ofReal (Real.sqrt (1 + (k * ‖x'‖ ^ (k - 1)) ^ 2)) ≤
        ∫⁻ x' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R + 1), ENNReal.ofReal (g x') := by
    have hsub : powerDomain n R ⊆ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R + 1) := by
      intro x' hx'
      rw [mem_ball_zero_iff]
      linarith [hx'.2]
    calc
      ∫⁻ x' in powerDomain n R, ENNReal.ofReal (Real.sqrt (1 + (k * ‖x'‖ ^ (k - 1)) ^ 2))
          ≤ ∫⁻ x' in powerDomain n R, ENNReal.ofReal (g x') :=
            lintegral_mono fun x' ↦ ENNReal.ofReal_le_ofReal (hsqrt_le x')
      _ ≤ ∫⁻ x' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R + 1), ENNReal.ofReal (g x') :=
            lintegral_mono_set hsub
  have hint_norm :
      IntegrableOn (fun x' : EuclideanSpace ℝ (Fin (n - 1)) ↦ ‖x'‖ ^ (k - 1))
        (ball 0 (R + 1)) := by
    rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (n - 1))))
      (f := fun y : ℝ ↦ y ^ (k - 1))]
    rw [finrank_euclideanSpace_fin]
    have hpow_eq :
        EqOn (fun y : ℝ ↦ y ^ ((n - 1) - 1) • (y ^ (k - 1)))
          (fun y : ℝ ↦ y ^ (n - 3) * y ^ k) (Ioo 0 (R + 1)) := fun y hy ↦ by
      dsimp only
      have hy_pos : 0 < y := hy.1
      have hn_sub : (n - 1) - 1 = (n - 3) + 1 := by omega
      rw [smul_eq_mul, hn_sub, pow_succ, mul_assoc, ← Real.rpow_one_add' hy_pos.le (by linarith)]
      ring_nf
    have hbound :
        IntegrableOn (fun y : ℝ ↦ y ^ (n - 3) * y ^ k) (Ioo 0 (R + 1)) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top (by fun_prop)
        ((R + 1) ^ (n - 3) * (R + 1) ^ k)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
      have hy_nn : 0 ≤ y := hy.1.le
      have hy_le : y ≤ R + 1 := hy.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy_nn _) (Real.rpow_nonneg hy_nn _))]
      exact mul_le_mul (pow_le_pow_left₀ hy_nn hy_le _)
        (Real.rpow_le_rpow hy_nn hy_le hk.le) (Real.rpow_nonneg hy_nn _) (by positivity)
    exact hbound.congr_fun hpow_eq.symm measurableSet_Ioo
  have hint_g : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R + 1)) :=
    (integrableOn_const measure_ball_lt_top.ne).add (hint_norm.const_mul k)
  have hl_fin :
      ∫⁻ x' in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R + 1), ENNReal.ofReal (g x') < ⊤ := by
    have hfin := hint_g.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine (le_of_eq ?_).trans_lt hfin
    refine setLIntegral_congr_fun measurableSet_ball fun x' _ ↦ ?_
    rw [Real.eNorm_of_nonneg (hg_nn x')]
  exact hdom_le.trans_lt hl_fin

/-- Whenever `3 ≤ n`, `0 < k`, and `0 < R`, `powerSurfaceMeasure hn k R` is a probability
measure on `powerSurface hn k R`. -/
theorem isProbabilityMeasure_powerSurfaceMeasure {n : ℕ} (hn : 3 ≤ n) {k R : ℝ}
    (hk : 0 < k) (hR : 0 < R) :
    IsProbabilityMeasure (powerSurfaceMeasure hn k R) where
  measure_univ := by
    rw [powerSurfaceMeasure_def, _root_.smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe (measurableSet_powerSurface hn k R)).comap_apply,
      Set.image_univ, Subtype.range_coe]
    exact ENNReal.inv_mul_cancel
      (euclideanHausdorffMeasure_powerSurface_pos hn k hR).ne'
      (euclideanHausdorffMeasure_powerSurface_lt_top hn hk hR).ne

end SurfaceDef

/-! ### 2. Circle Rotation Action and Singular Axis on $\mathcal{S}_{k,R}$ -/

section PowerRotationAndAxis

/-- Restriction of `planeRotation` to `powerSurface hn k R`, as an isometry equivalence. -/
def powerSurfaceRotation {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) (θ : AddCircle (1 : ℝ)) :
    powerSurface hn k R ≃ᵢ powerSurface hn k R where
  toFun x := ⟨planeRotation (Nat.le_of_succ_le hn) θ x, by
    rw [mem_powerSurface_iff,
      planeRotation_apply_last hn θ (x : EuclideanSpace ℝ (Fin n)),
      norm_planeInit_planeRotation hn θ (x : EuclideanSpace ℝ (Fin n))]
    exact x.2⟩
  invFun x := ⟨planeRotation (Nat.le_of_succ_le hn) (-θ) x, by
    rw [mem_powerSurface_iff,
      planeRotation_apply_last hn (-θ) (x : EuclideanSpace ℝ (Fin n)),
      norm_planeInit_planeRotation hn (-θ) (x : EuclideanSpace ℝ (Fin n))]
    exact x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  isometry_toFun x y :=
    (isometry_planeRotation (Nat.le_of_succ_le hn) θ).edist_eq
      (x : EuclideanSpace ℝ (Fin n)) y

/-- Coercion of `powerSurfaceRotation hn k R θ x` to `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem coe_powerSurfaceRotation {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) (θ : AddCircle (1 : ℝ))
    (x : powerSurface hn k R) :
    (powerSurfaceRotation hn k R θ x : EuclideanSpace ℝ (Fin n)) =
      planeRotation (Nat.le_of_succ_le hn) θ x := by
  rfl

/-- `powerSurfaceRotation hn k R 0` is the identity on `powerSurface hn k R`. -/
@[simp, grind =]
theorem powerSurfaceRotation_zero {n : ℕ} (hn : 3 ≤ n) (k R : ℝ)
    (x : powerSurface hn k R) :
    powerSurfaceRotation hn k R 0 x = x := by
  apply Subtype.ext
  rw [coe_powerSurfaceRotation, planeRotation_zero]
  rfl

/-- Group law for `powerSurfaceRotation`: adding angles composes the surface rotations. -/
@[simp, grind =]
theorem powerSurfaceRotation_add {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) (α β : AddCircle (1 : ℝ))
    (x : powerSurface hn k R) :
    powerSurfaceRotation hn k R (α + β) x =
      powerSurfaceRotation hn k R α (powerSurfaceRotation hn k R β x) := by
  apply Subtype.ext
  rw [coe_powerSurfaceRotation, coe_powerSurfaceRotation, coe_powerSurfaceRotation,
    planeRotation_planeRotation]

/-- Borel measurability of `powerSurfaceRotation hn k R θ`. -/
@[fun_prop]
theorem measurable_powerSurfaceRotation {n : ℕ} (hn : 3 ≤ n) (k R : ℝ)
    (θ : AddCircle (1 : ℝ)) :
    Measurable (powerSurfaceRotation hn k R θ) :=
  (powerSurfaceRotation hn k R θ).continuous.measurable

/-- `powerSurfaceRotation hn k R θ` preserves `powerSurfaceMeasure hn k R`. -/
theorem measurePreserving_powerSurfaceRotation {n : ℕ} (hn : 3 ≤ n) (k R : ℝ)
    (θ : AddCircle (1 : ℝ)) :
    MeasurePreserving (powerSurfaceRotation hn k R θ)
      (powerSurfaceMeasure hn k R) (powerSurfaceMeasure hn k R) where
  measurable := measurable_powerSurfaceRotation hn k R θ
  map_eq := by
    have hemb := MeasurableEmbedding.subtype_coe (measurableSet_powerSurface hn k R)
    ext s hs
    rw [Measure.map_apply (measurable_powerSurfaceRotation hn k R θ) hs]
    simp only [powerSurfaceMeasure_def, _root_.smul_apply, smul_eq_mul, hemb.comap_apply]
    congr 1
    have himg :
        Subtype.val '' (powerSurfaceRotation hn k R θ ⁻¹' s) =
          planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) ∩
            powerSurface hn k R := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨powerSurfaceRotation hn k R θ y, hy, rfl⟩, y.2⟩
      · rintro ⟨⟨y, hy, hyx⟩, hxS⟩
        have hy' : powerSurfaceRotation hn k R (-θ) y = ⟨x, hxS⟩ := by
          apply Subtype.ext
          change planeRotation (Nat.le_of_succ_le hn) (-θ) y = x
          rw [hyx, planeRotation_planeRotation, neg_add_cancel, planeRotation_zero]
          rfl
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        have hrot : powerSurfaceRotation hn k R θ ⟨x, hxS⟩ = y := by
          rw [← hy', ← powerSurfaceRotation_add, add_neg_cancel, powerSurfaceRotation_zero]
        rwa [hrot]
    have hpre_eq :
        planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) ∩
            powerSurface hn k R =
          planeRotation (Nat.le_of_succ_le hn) θ ⁻¹' (Subtype.val '' s) := by
      refine Set.inter_eq_left.mpr ?_
      rintro x ⟨y, _, hyx⟩
      have hx_eq : x = (powerSurfaceRotation hn k R (-θ) y : EuclideanSpace ℝ (Fin n)) := by
        change x = planeRotation (Nat.le_of_succ_le hn) (-θ) y
        rw [hyx, planeRotation_planeRotation, neg_add_cancel, planeRotation_zero]
        rfl
      rw [hx_eq]
      exact (powerSurfaceRotation hn k R (-θ) y).2
    rw [himg, hpre_eq, euclideanHausdorffMeasure_preimage_planeRotation]

/-- The singular axis $N = \{x \in \mathcal{S}_{k,R} : x_1 = x_2 = 0\}$ on $\mathcal{S}_{k,R}$. -/
def powerSurfaceAxisSet {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) : Set (powerSurface hn k R) :=
  {x | planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0}

/-- Definitional characterization of `powerSurfaceAxisSet`. -/
theorem powerSurfaceAxisSet_def {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    powerSurfaceAxisSet hn k R =
      {x : powerSurface hn k R |
        planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0} := by
  rfl

/-- Membership characterization for `powerSurfaceAxisSet`. -/
@[simp, grind =]
theorem mem_powerSurfaceAxisSet_iff {n : ℕ} (hn : 3 ≤ n) {k R : ℝ}
    {x : powerSurface hn k R} :
    x ∈ powerSurfaceAxisSet hn k R ↔
      planeFirstTwo (Nat.le_of_succ_le hn) (x : EuclideanSpace ℝ (Fin n)) = 0 :=
  Iff.rfl

/-- `powerSurfaceAxisSet hn k R` is Borel measurable in `powerSurface hn k R`. -/
theorem measurableSet_powerSurfaceAxisSet {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    MeasurableSet (powerSurfaceAxisSet hn k R) :=
  (isClosed_eq ((continuous_planeFirstTwo _).comp continuous_subtype_val)
    continuous_const).measurableSet

/-- `powerSurfaceAxisSet hn k R` has zero surface measure $\sigma_{k,R}(N) = 0$. -/
theorem powerSurfaceMeasure_powerSurfaceAxisSet_eq_zero {n : ℕ} (hn : 3 ≤ n) (k R : ℝ) :
    powerSurfaceMeasure hn k R (powerSurfaceAxisSet hn k R) = 0 := by
  let e := snocRealEquiv (Nat.le_trans (by decide : 1 ≤ 3) hn)
  let φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun x' ↦ ‖x'‖ ^ k
  let Baxis : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    {x' ∈ powerDomain n R | x' ⟨0, by omega⟩ = 0}
  have hBaxis_meas : MeasurableSet Baxis :=
    (measurableSet_powerDomain n R).inter
      (measurableSet_eq_fun
        (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (n - 1))).continuous.measurable
        measurable_const)
  have hBaxis_vol : volume Baxis = 0 := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n - 1))) :=
      LinearMap.ker (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (n - 1)) :
        EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ).toLinearMap
    have hSne : S ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (⟨0, by omega⟩ : Fin (n - 1)) (1 : ℝ) ∈ S :=
        htop ▸ Submodule.mem_top
      simp [S] at hmem
    exact measure_mono_null (fun x' hx' ↦ hx'.2) (Measure.addHaar_submodule volume S hSne)
  have hsub :
      (Subtype.val : powerSurface hn k R → EuclideanSpace ℝ (Fin n)) ''
          powerSurfaceAxisSet hn k R ⊆
        e '' (normalGraphEmbedding φ '' Baxis) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_powerSurfaceAxisSet_iff] at hx
    refine ⟨normalGraphEmbedding φ (planeInit hn x),
      ⟨planeInit hn x, ⟨⟨x.2.2.1, x.2.2.2⟩, ?_⟩, rfl⟩, ?_⟩
    · have hx0 : (planeFirstTwo (Nat.le_of_succ_le hn)
          (x : EuclideanSpace ℝ (Fin n))) 0 = 0 := by simp [hx]
      rw [planeFirstTwo_apply] at hx0
      rw [planeInit_apply]
      exact hx0
    · apply e.symm.injective
      rw [e.symm_apply_apply, snocRealEquiv_symm_apply hn x]
      apply WithLp.ofLp_injective 2
      ext <;> simp [φ, x.2.1]
  have hdiff : ∀ x' ∈ Baxis, DifferentiableAt ℝ φ x' := fun x' hx' ↦
    (hasFDerivAt_norm_rpow n k (norm_pos_iff.mp hx'.1.1)).differentiableAt
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) = n - 1 :=
    finrank_euclideanSpace_fin
  have harea :=
    euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq
      hBaxis_meas hdiff
  rw [hfr] at harea
  have hemb_img :
      μHE[n - 1] (e '' (normalGraphEmbedding φ '' Baxis)) = 0 := by
    rw [e.isometry.euclideanHausdorffMeasure_image, harea,
      Measure.restrict_eq_zero.mpr hBaxis_vol, lintegral_zero_measure]
  have hambient :
      μHE[n - 1] ((Subtype.val : powerSurface hn k R → EuclideanSpace ℝ (Fin n)) ''
        powerSurfaceAxisSet hn k R) = 0 :=
    measure_mono_null hsub hemb_img
  rw [powerSurfaceMeasure_def, _root_.smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe (measurableSet_powerSurface hn k R)).comap_apply,
    hambient, mul_zero]

end PowerRotationAndAxis

end Papers.arxiv_2512_08676

end
