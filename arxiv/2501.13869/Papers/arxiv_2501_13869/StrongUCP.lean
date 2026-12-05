module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13869.Defs
public import Papers.arxiv_2501_13869.KeyIdentity

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Strong Unique Continuation for Locally Uniform Measures

Formalizes Theorem `t:SUCP` (Strong Unique Continuation) and the accompanying Hausdorff measure
identification for locally $k$-uniform measures in $\mathbb{R}^{n+1}$ (`arXiv:2501.13869v2`,
Section 1 `t:SUCP`, and Section 3 `s:UCP`):

1. **Hausdorff affine support and Besicovitch local density**:
   - `support_restrict_affineSubspace_hausdorff`: the support of `μHE[k].restrict P` is `P`.
   - `inter_ball_eq_and_restrict_ball_eq_hausdorff_of_support_subset` and
     `restrict_ball_eq_hausdorff_of_support_subset`: if `μ` is locally $k$-uniform and
     `μ.support ∩ B(z₀, R) ⊆ P` with `z₀ ∈ μ.support` and `R > 0`, then Besicovitch
     differentiation (`Besicovitch.ae_tendsto_rnDeriv`) and connectedness of `P ∩ B(z₀, R)`
     yield `P ∩ B(z₀, R) = μ.support ∩ B(z₀, R)` and `μ.restrict B(z₀, R) = μHE[k].restrict (P ∩
     B(z₀, R))`.
2. **Local flattening at flat and general points**:
   - `support_inter_ball_half_subset_horizontalSubplane` and
     `support_inter_ball_half_eq_horizontalSubplane`: applying `key_equality` at $0$ when the
     mean curvature vector vanishes forces `μ.support ∩ B(0, 1/2) = P₀ ∩ B(0, 1/2)` and
     local equality with `μHE[k]`.
   - `exists_affineSubspace_inter_ball_half_eq_of_hasVanishingMeanCurvatureAt`: rigid-motion
     transport to any point `z ∈ μ.support` with `HasVanishingMeanCurvatureAt k μ.support z`.
3. **Affine uniqueness, connectedness propagation, and measure gluing**:
   - `eq_affineSubspace_of_inter_ball_subset`: two $k$-dimensional affine subspaces sharing a
     ball neighborhood of `z` coincide.
   - `subset_of_isPreconnected_ball_closed`: open-partition propagation along radius-`ε` balls.
   - `restrict_affineSubspace_eq_euclideanHausdorffMeasure_of_local_flat`: gluing local Hausdorff
     identifications over a countable dense subset of `P`.
4. **Headline Strong Unique Continuation Theorems (`t:SUCP`)**:
   - `strong_unique_continuation`, `strong_unique_continuation_measure`,
     `restrict_eq_euclideanHausdorffMeasure_of_hasVanishingMeanCurvatureAt`, and the joint
     non-vacuity check `strong_unique_continuation_nonvacuity_witness`.

## Source correspondence (`main.tex`, `arXiv:2501.13869v2`)

- Section 1, Theorem `t:SUCP`: `strong_unique_continuation`.
- Section 1, Hausdorff measure identification: `strong_unique_continuation_measure`,
  `restrict_eq_euclideanHausdorffMeasure_of_hasVanishingMeanCurvatureAt`.
- Section 3, proof of `t:SUCP`: `support_inter_ball_half_eq_horizontalSubplane`,
  `exists_affineSubspace_inter_ball_half_eq_of_hasVanishingMeanCurvatureAt`,
  `subset_of_isPreconnected_ball_closed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_13869

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

section HausdorffSupportAndDensity

private lemma affineSubspace_eq_vadd_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : AffineSubspace ℝ E} {x : E} (hx : x ∈ (P : Set E)) :
    (P : Set E) = x +ᵥ (P.direction : Set E) := by
  ext y
  simp only [Set.mem_vadd_set, SetLike.mem_coe]
  constructor
  · intro hy
    refine ⟨y -ᵥ x, AffineSubspace.vsub_mem_direction hy hx, ?_⟩
    rw [vsub_eq_sub, vadd_eq_add]
    abel
  · rintro ⟨v, hv, rfl⟩
    change x + v ∈ P
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction hv hx

private lemma closedBall_inter_affineSubspace_eq_vadd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : AffineSubspace ℝ E} {x : E} (hx : x ∈ (P : Set E)) (s : ℝ) :
    Metric.closedBall x s ∩ (P : Set E) =
      x +ᵥ ((P.direction : Set E) ∩ Metric.closedBall (0 : E) s) := by
  rw [affineSubspace_eq_vadd_direction hx, Set.inter_comm]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_vadd_set, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hy⟩
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    simpa [vadd_eq_add] using hy
  · rintro ⟨v, ⟨hv, hvn⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    simpa [vadd_eq_add] using hvn

/-- The support of the $k$-dimensional Euclidean Hausdorff measure restricted to a
$k$-dimensional affine subspace `P` is `P` itself. -/
theorem support_restrict_affineSubspace_hausdorff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : AffineSubspace ℝ E) {k : ℕ} (hk : Module.finrank ℝ P.direction = k) :
    ((μHE[k] : Measure E).restrict (P : Set E)).support = (P : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hsub := Measure.support_restrict_subset (μ := (μHE[k] : Measure E)) (s := (P : Set E))
    have hxcl : x ∈ closure (P : Set E) := (hsub hx).1
    rwa [P.isClosed_of_finiteDimensional.closure_eq] at hxcl
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let s : ℝ := r / 2
    have hs : 0 < s := half_pos hr
    have hsub_ball : Metric.closedBall x s ⊆ Metric.ball x r :=
      Metric.closedBall_subset_ball (half_lt_self hr)
    have hpos :
        0 < ((μHE[k] : Measure E).restrict (P : Set E)) (Metric.closedBall x s) := by
      rw [Measure.restrict_apply measurableSet_closedBall,
        closedBall_inter_affineSubspace_eq_vadd hx s,
        EuclideanSpace.euclideanHausdorffMeasure_vadd_subspace_inter_closedBall
          P.direction hk x hs.le,
        ENNReal.ofReal_pos]
      exact mul_pos (EuclideanSpace.unitBallVolume_pos k) (pow_pos hs k)
    exact hpos.trans_le (measure_mono (hsub_ball.trans hball))

/-- If `μ` is a locally $k$-uniform measure on `E`, `z₀ ∈ μ.support`, `R > 0`, and
`μ.support ∩ B(z₀, R) ⊆ P` for a $k$-dimensional affine subspace `P`, then `P ∩ B(z₀, R)`
coincides with `μ.support ∩ B(z₀, R)` and `μ.restrict B(z₀, R)` coincides with
`μHE[k].restrict (P ∩ B(z₀, R))`. -/
theorem inter_ball_eq_and_restrict_ball_eq_hausdorff_of_support_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {P : AffineSubspace ℝ E} (hk : Module.finrank ℝ P.direction = k)
    {z₀ : E} (hz₀ : z₀ ∈ μ.support) {R : ℝ} (hR : 0 < R)
    (hsub : μ.support ∩ Metric.ball z₀ R ⊆ (P : Set E)) :
    (P : Set E) ∩ Metric.ball z₀ R = μ.support ∩ Metric.ball z₀ R ∧
      μ.restrict (Metric.ball z₀ R) =
        (μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ R) := by
  have hz₀P : z₀ ∈ (P : Set E) := hsub ⟨hz₀, Metric.mem_ball_self hR⟩
  let μ₀ : Measure E := μ.restrict (Metric.ball z₀ R)
  let ν : Measure E := (μHE[k] : Measure E).restrict (P : Set E)
  let ν₀ : Measure E := ν.restrict (Metric.ball z₀ R)
  let l : Measure E := μ₀ + ν₀
  let T : Set E := μ.support ∩ Metric.ball z₀ R
  have hν_unif : IsLocallyUniformMeasure k ν :=
    isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace P hk
  have hν_supp : ν.support = (P : Set E) := support_restrict_affineSubspace_hausdorff P hk
  have hμ_lf : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  have hν_lf : IsLocallyFiniteMeasure ν := hν_unif.isLocallyFiniteMeasure
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact _root_.MeasureTheory.measure_ball_lt_top
  have hν₀_fin : IsFiniteMeasure ν₀ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact _root_.MeasureTheory.measure_ball_lt_top
  have hl_fin : IsFiniteMeasure l := inferInstance
  have hT_meas : MeasurableSet T :=
    Measure.isClosed_support.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hμ₀_ac : μ₀ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν₀_ac : ν₀ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hbes_μ : ∀ᵐ x ∂l,
      Tendsto (fun s ↦ μ₀ (Metric.closedBall x s) / l (Metric.closedBall x s))
        (𝓝[>] 0) (𝓝 (μ₀.rnDeriv l x)) :=
    Besicovitch.ae_tendsto_rnDeriv μ₀ l
  have hbes_ν : ∀ᵐ x ∂l,
      Tendsto (fun s ↦ ν₀ (Metric.closedBall x s) / l (Metric.closedBall x s))
        (𝓝[>] 0) (𝓝 (ν₀.rnDeriv l x)) :=
    Besicovitch.ae_tendsto_rnDeriv ν₀ l
  have hrn_eq_on_T : ∀ᵐ x ∂l, x ∈ T → μ₀.rnDeriv l x = ν₀.rnDeriv l x := by
    filter_upwards [hbes_μ, hbes_ν] with x hxμ hxν hxT
    rcases hxT with ⟨hx_supp, hx_ball⟩
    have hxP : x ∈ ν.support := by
      rw [hν_supp]
      exact hsub ⟨hx_supp, hx_ball⟩
    have hRdist : 0 < R - dist x z₀ := sub_pos.mpr (Metric.mem_ball.mp hx_ball)
    have hδ : 0 < min (R - dist x z₀) 1 := lt_min hRdist one_pos
    have hev : (fun s ↦ μ₀ (Metric.closedBall x s) / l (Metric.closedBall x s)) =ᶠ[𝓝[>] 0]
        fun s ↦ ν₀ (Metric.closedBall x s) / l (Metric.closedBall x s) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s ⟨hs0, hsδ⟩
      have hsr : s < R - dist x z₀ := hsδ.trans_le (min_le_left _ _)
      have hs1 : s < 1 := hsδ.trans_le (min_le_right _ _)
      have hcb_sub : Metric.closedBall x s ⊆ Metric.ball z₀ R := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy
        rw [Metric.mem_ball]
        linarith [dist_triangle y x z₀]
      have hμs : μ₀ (Metric.closedBall x s) =
          ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
        rw [Measure.restrict_apply measurableSet_closedBall,
          Set.inter_eq_left.mpr hcb_sub]
        exact hμ.closedBall_eq hx_supp hs0 hs1
      have hνs : ν₀ (Metric.closedBall x s) =
          ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
        rw [Measure.restrict_apply measurableSet_closedBall,
          Set.inter_eq_left.mpr hcb_sub]
        exact hν_unif.closedBall_eq hxP hs0 hs1
      rw [hμs, hνs]
    exact tendsto_nhds_unique hxμ (hxν.congr' hev.symm)
  have hind_ae : T.indicator (μ₀.rnDeriv l) =ᵐ[l] T.indicator (ν₀.rnDeriv l) := by
    filter_upwards [hrn_eq_on_T] with x hx
    by_cases hxT : x ∈ T
    · simp [hxT, hx hxT]
    · simp [hxT]
  have hμ₀_eq_wd : μ₀ = l.withDensity (μ₀.rnDeriv l) := by
    have hdec := Measure.haveLebesgueDecomposition_add μ₀ l
    rw [Measure.singularPart_eq_zero_of_ac hμ₀_ac, zero_add] at hdec
    exact hdec
  have hν₀_eq_wd : ν₀ = l.withDensity (ν₀.rnDeriv l) := by
    have hdec := Measure.haveLebesgueDecomposition_add ν₀ l
    rw [Measure.singularPart_eq_zero_of_ac hν₀_ac, zero_add] at hdec
    exact hdec
  have hμ₀_restrict_T : μ₀.restrict T = μ₀ := by
    dsimp only [μ₀, T]
    rw [Measure.restrict_restrict hT_meas,
      show (μ.support ∩ Metric.ball z₀ R) ∩ Metric.ball z₀ R =
          Metric.ball z₀ R ∩ μ.support by ext y; simp [and_comm],
      ← Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      Measure.restrict_eq_self_of_ae_mem
        (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)]
  have hμ₀_eq_ν₀_restrict : μ₀ = ν₀.restrict T := by
    calc
      μ₀ = μ₀.restrict T := hμ₀_restrict_T.symm
      _ = (l.withDensity (μ₀.rnDeriv l)).restrict T := by rw [← hμ₀_eq_wd]
      _ = l.withDensity (T.indicator (μ₀.rnDeriv l)) := by
          rw [MeasureTheory.restrict_withDensity hT_meas,
            MeasureTheory.withDensity_indicator hT_meas]
      _ = l.withDensity (T.indicator (ν₀.rnDeriv l)) := MeasureTheory.withDensity_congr_ae hind_ae
      _ = (l.withDensity (ν₀.rnDeriv l)).restrict T := by
          rw [MeasureTheory.restrict_withDensity hT_meas,
            MeasureTheory.withDensity_indicator hT_meas]
      _ = ν₀.restrict T := by rw [← hν₀_eq_wd]
  have hP_ball_sub_supp_loc : ∀ x ∈ (P : Set E) ∩ Metric.ball z₀ R ∩ μ.support,
      (P : Set E) ∩ Metric.ball x (min ((R - dist x z₀) / 2) 1) ⊆ μ.support := by
    rintro x ⟨⟨hxP, hxb⟩, hx_supp⟩
    let s : ℝ := min ((R - dist x z₀) / 2) 1
    have hRdist : 0 < R - dist x z₀ := sub_pos.mpr (Metric.mem_ball.mp hxb)
    have hs0 : 0 < s := lt_min (half_pos hRdist) one_pos
    have hs1 : s ≤ 1 := min_le_right _ _
    have hball_sub : Metric.ball x s ⊆ Metric.ball z₀ R := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have hsr : s ≤ (R - dist x z₀) / 2 := min_le_left _ _
      linarith [dist_triangle y x z₀]
    have hμ_ball : μ₀ (Metric.ball x s) =
        ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub]
      exact hμ x hx_supp s hs0 hs1
    have hν_ball : ν₀ (Metric.ball x s) =
        ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub]
      exact hν_unif x (hν_supp.symm ▸ hxP) s hs0 hs1
    have hν_inter_eq : ν₀ (Metric.ball x s ∩ μ.support) = ν₀ (Metric.ball x s) := by
      calc
        ν₀ (Metric.ball x s ∩ μ.support) = ν₀ (Metric.ball x s ∩ T) := by
          congr 1
          ext y
          simp only [Set.mem_inter_iff, T]
          exact ⟨fun ⟨hyb, hys⟩ ↦ ⟨hyb, hys, hball_sub hyb⟩, fun ⟨hyb, hys, _⟩ ↦ ⟨hyb, hys⟩⟩
        _ = ν₀.restrict T (Metric.ball x s) :=
          (Measure.restrict_apply Metric.isOpen_ball.measurableSet).symm
        _ = μ₀ (Metric.ball x s) := by rw [← hμ₀_eq_ν₀_restrict]
        _ = ν₀ (Metric.ball x s) := by rw [hμ_ball, hν_ball]
    have hν_compl_zero : ν₀ (Metric.ball x s ∩ μ.supportᶜ) = 0 := by
      have hsum : ν₀ (Metric.ball x s ∩ μ.support) + ν₀ (Metric.ball x s \ μ.support) =
          ν₀ (Metric.ball x s) :=
        measure_inter_add_sdiff (Metric.ball x s) Measure.isClosed_support.measurableSet
      have hfin_lt : ν₀ (Metric.ball x s) ≠ ⊤ := by
        rw [hν_ball]
        exact ENNReal.ofReal_ne_top
      rw [hν_inter_eq] at hsum
      have hdiff0 : ν₀ (Metric.ball x s \ μ.support) = 0 :=
        WithTop.add_left_cancel hfin_lt (hsum.trans (add_zero _).symm)
      simpa [Set.sdiff_eq] using hdiff0
    have hopen : IsOpen (Metric.ball x s ∩ μ.supportᶜ) :=
      Metric.isOpen_ball.inter Measure.isOpen_compl_support
    have hν_orig_zero : ν (Metric.ball x s ∩ μ.supportᶜ) = 0 := by
      have hsub_ball : Metric.ball x s ∩ μ.supportᶜ ⊆ Metric.ball z₀ R :=
        Set.inter_subset_left.trans hball_sub
      rwa [← Set.inter_eq_left.mpr hsub_ball,
        ← Measure.restrict_apply hopen.measurableSet]
    have hcompl_sub := Measure.subset_compl_support_of_isOpen hopen hν_orig_zero
    intro y ⟨hyP, hyb⟩
    by_contra hy_nsupp
    have hy_nsupp_ν : y ∉ ν.support := hcompl_sub ⟨hyb, hy_nsupp⟩
    exact hy_nsupp_ν (hν_supp.symm ▸ hyP)
  have hS₀_sub_supp : (P : Set E) ∩ Metric.ball z₀ R ⊆ μ.support := by
    let S₀ : Set E := (P : Set E) ∩ Metric.ball z₀ R
    let u : Set E := ⋃ x ∈ S₀ ∩ μ.support, Metric.ball x (min ((R - dist x z₀) / 2) 1)
    let v : Set E := μ.supportᶜ
    have hS₀_pre : IsPreconnected S₀ :=
      (P.convex.inter (convex_ball z₀ R)).isPreconnected
    have hu_open : IsOpen u := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hv_open : IsOpen v := Measure.isOpen_compl_support
    have hcov : S₀ ⊆ u ∪ v := by
      intro y hy
      by_cases hys : y ∈ μ.support
      · left
        refine Set.mem_biUnion ⟨hy, hys⟩ ?_
        have hRdist : 0 < R - dist y z₀ := sub_pos.mpr (Metric.mem_ball.mp hy.2)
        exact Metric.mem_ball_self (lt_min (half_pos hRdist) one_pos)
      · right
        exact hys
    have hSu : (S₀ ∩ u).Nonempty := by
      refine ⟨z₀, ⟨hz₀P, Metric.mem_ball_self hR⟩, ?_⟩
      refine Set.mem_biUnion ⟨⟨hz₀P, Metric.mem_ball_self hR⟩, hz₀⟩ ?_
      have hRdist : 0 < R - dist z₀ z₀ := by simpa [dist_self] using hR
      exact Metric.mem_ball_self (lt_min (half_pos hRdist) one_pos)
    have hSv_empty : ¬ (S₀ ∩ v).Nonempty := by
      intro hSv
      obtain ⟨y, hyS₀, hyu, hyv⟩ := hS₀_pre u v hu_open hv_open hcov hSu hSv
      rw [Set.mem_iUnion₂] at hyu
      rcases hyu with ⟨x, hx, hy_ball⟩
      have hy_supp : y ∈ μ.support := hP_ball_sub_supp_loc x hx ⟨hyS₀.1, hy_ball⟩
      exact hyv hy_supp
    intro y hy
    by_contra hys
    exact hSv_empty ⟨y, hy, hys⟩
  have hset_eq : (P : Set E) ∩ Metric.ball z₀ R = μ.support ∩ Metric.ball z₀ R :=
    Set.Subset.antisymm (fun y hy ↦ ⟨hS₀_sub_supp hy, hy.2⟩)
      (fun y hy ↦ ⟨hsub hy, hy.2⟩)
  refine ⟨hset_eq, ?_⟩
  have hν₀_eq_res : ν₀ = (μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ R) := by
    dsimp only [ν₀, ν]
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_comm]
  have hν₀_restrict_T : ν₀.restrict T = ν₀ := by
    rw [hν₀_eq_res]
    dsimp only [T]
    rw [← hset_eq, Measure.restrict_restrict
      (P.isClosed_of_finiteDimensional.measurableSet.inter Metric.isOpen_ball.measurableSet),
      Set.inter_self]
  rw [show μ.restrict (Metric.ball z₀ R) = μ₀ from rfl, hμ₀_eq_ν₀_restrict, hν₀_restrict_T,
    hν₀_eq_res]

/-- Standalone measure identification on `Metric.ball z₀ R` when `μ` is locally $k$-uniform and
`μ.support ∩ B(z₀, R) ⊆ P` for a $k$-dimensional affine subspace `P`. -/
theorem restrict_ball_eq_hausdorff_of_support_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {P : AffineSubspace ℝ E} (hk : Module.finrank ℝ P.direction = k)
    {z₀ : E} (hz₀ : z₀ ∈ μ.support) {R : ℝ} (hR : 0 < R)
    (hsub : μ.support ∩ Metric.ball z₀ R ⊆ (P : Set E)) :
    μ.restrict (Metric.ball z₀ R) =
      (μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ R) :=
  (inter_ball_eq_and_restrict_ball_eq_hausdorff_of_support_subset hμ hk hz₀ hR hsub).2

end HausdorffSupportAndDensity

section LocalFlattening

/-- If `μ` is locally $k$-uniform, $0 \in \mathrm{supp}\,\mu$, and $\mathrm{supp}\,\mu$ is locally
a $C^2$ graph around $0$ with vanishing normalized mean curvature at $0$, then
$\mathrm{supp}\,\mu \cap B(0, 1/2)$ lies inside `horizontalSubplane hkm`. -/
theorem support_inter_ball_half_subset_horizontalSubplane {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    μ.support ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ⊆
      (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro y ⟨hy_supp, hy_ball⟩
  let r : ℝ := (dist y 0 + 1 / 2) / 2
  have hr0 : 0 < r := by
    have hnn : 0 ≤ dist y (0 : EuclideanSpace ℝ (Fin (n + 1))) := dist_nonneg
    dsimp only [r]
    linarith
  have hr1 : r < 1 / 2 := by
    have hlt : dist y (0 : EuclideanSpace ℝ (Fin (n + 1))) < 1 / 2 := Metric.mem_ball.mp hy_ball
    dsimp only [r]
    linarith
  have hy_ball_r : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r := by
    have hlt : dist y (0 : EuclideanSpace ℝ (Fin (n + 1))) < 1 / 2 := Metric.mem_ball.mp hy_ball
    rw [Metric.mem_ball]
    dsimp only [r]
    linarith
  have hint_zero :
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
        ‖splitSecond hkm z‖ ^ 2 ∂μ = 0 :=
    integral_norm_sq_splitSecond_eq_zero_of_normalizedMeanCurvature_eq_zero
      hkm hμ hz hr0 hr1 hgraph hH
  have hint_on :
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitSecond hkm z‖ ^ 2)
        (Metric.ball 0 r) μ :=
    integrableOn_norm_sq_splitSecond_ball hkm hμ hz hr0 (by linarith)
  have hae_zero :
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖splitSecond hkm z‖ ^ 2) =ᵐ[
        μ.restrict (Metric.ball 0 r)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_on).mp hint_zero
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Metric.ball 0 r ∩ {z | splitSecond hkm z ≠ 0}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter
      (isClosed_eq (splitSecond hkm).continuous continuous_const).isOpen_compl
  have hU_zero : μ U = 0 := by
    have hsub_supp : U ⊆ {z | ‖splitSecond hkm z‖ ^ 2 ≠ 0} ∩ Metric.ball 0 r := by
      rintro z ⟨hzb, hzne⟩
      refine ⟨?_, hzb⟩
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne)
    rw [Filter.EventuallyEq, ae_iff] at hae_zero
    have hmeas_ne : MeasurableSet {z : EuclideanSpace ℝ (Fin (n + 1)) |
        ‖splitSecond hkm z‖ ^ 2 ≠ 0} :=
      (isClosed_eq ((splitSecond hkm).continuous.norm.pow 2)
        continuous_const).isOpen_compl.measurableSet
    have hae_set : μ ({z | ‖splitSecond hkm z‖ ^ 2 ≠ 0} ∩ Metric.ball 0 r) = 0 := by
      rw [← Measure.restrict_apply hmeas_ne]
      exact hae_zero
    exact measure_mono_null hsub_supp hae_set
  have hU_compl : U ⊆ μ.supportᶜ := Measure.subset_compl_support_of_isOpen hU_open hU_zero
  rw [SetLike.mem_coe, mem_horizontalSubplane_iff]
  by_contra hy_ne
  exact hU_compl ⟨hy_ball_r, hy_ne⟩ hy_supp

/-- Local flattening on $B(0, 1/2)$: under `IsLocallyUniformMeasure k μ`,
$0 \in \mathrm{supp}\,\mu$, a local $C^2$ graph chart at $0$, and vanishing normalized mean
curvature at $0$, both the support and the measure agree with `horizontalSubplane hkm` and
`μHE[k]` on `Metric.ball 0 (1 / 2)`. -/
theorem support_inter_ball_half_eq_horizontalSubplane {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support) {r₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    (hH : normalizedMeanCurvature (graphImmersionCodim hkm φ) 0 = 0) :
    (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) =
      μ.support ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
      μ.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) =
        (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          ((horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) :=
  inter_ball_eq_and_restrict_ball_eq_hausdorff_of_support_subset hμ
    (finrank_horizontalSubplane_direction hkm) hz (by norm_num)
    (support_inter_ball_half_subset_horizontalSubplane hkm hμ hz hgraph hH)

private lemma support_map_isometryEquiv {E F : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (e : E ≃ᵢ F) :
    (μ.map e).support = e '' μ.support := by
  ext y
  have heq : (e.symm y ∈ μ.support) ↔ y ∈ (μ.map e).support := by
    rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    constructor
    · intro hx U hU
      have hpre : e ⁻¹' U ∈ 𝓝 (e.symm y) := by
        simpa using e.continuous.continuousAt (by simpa using hU)
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hpre
      have hVpos : 0 < μ V := hx V (hVopen.mem_nhds hyV)
      have heVopen : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hVopen
      have heVsub : e '' V ⊆ U := by
        rintro _ ⟨x, hxV, rfl⟩
        exact hVsub hxV
      calc
        0 < μ V := hVpos
        _ = μ (e ⁻¹' (e '' V)) := by rw [e.injective.preimage_image]
        _ = (μ.map e) (e '' V) :=
          (Measure.map_apply e.continuous.measurable heVopen.measurableSet).symm
        _ ≤ (μ.map e) U := measure_mono heVsub
    · intro hy U hU
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hU
      have hV'open : IsOpen (e '' V) := e.toHomeomorph.isOpenMap V hVopen
      have hV'nhds : e '' V ∈ 𝓝 y := hV'open.mem_nhds ⟨e.symm y, hyV, e.apply_symm_apply y⟩
      have hpos : 0 < (μ.map e) (e '' V) := hy (e '' V) hV'nhds
      rw [Measure.map_apply e.continuous.measurable hV'open.measurableSet,
        e.injective.preimage_image] at hpos
      exact hpos.trans_le (measure_mono hVsub)
  constructor
  · intro hy
    exact ⟨e.symm y, heq.mpr hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    exact heq.mp (by simpa using hx)

/-- Local flattening around any `z ∈ μ.support` satisfying `HasVanishingMeanCurvatureAt`:
there exists a $k$-dimensional affine subspace `P` containing `z` that coincides with `μ.support`
on `Metric.ball z (1 / 2)` and satisfies `μ.restrict (Metric.ball z (1 / 2)) = μHE[k].restrict (P
∩ Metric.ball z (1 / 2))`. -/
theorem exists_affineSubspace_inter_ball_half_eq_of_hasVanishingMeanCurvatureAt {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ μ.support)
    (hH : HasVanishingMeanCurvatureAt k μ.support z) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      z ∈ P ∧ Module.finrank ℝ P.direction = k ∧
        (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
            Metric.ball z (1 / 2) =
          μ.support ∩ Metric.ball z (1 / 2) ∧
        μ.restrict (Metric.ball z (1 / 2)) =
          (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            ((P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z (1 / 2)) := by
  rcases (hasVanishingMeanCurvatureAt_iff).mp hH with ⟨m, hkm, Φ, r₀, φ, hgraph, hH0⟩
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)) :=
    (IsometryEquiv.vaddConst (-z)).trans Φ.toIsometryEquiv
  let A : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    Φ.symm.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ z)
  have hA_coe : ∀ w, A w = Φ.symm w + z := fun w ↦ by
    simp [A, vadd_eq_add]
  have he_coe : ∀ y, e y = Φ (y - z) := fun y ↦ by
    simp [e, vadd_eq_add, sub_eq_add_neg]
  have hμ'_unif : IsLocallyUniformMeasure k (μ.map e) := hμ.map_isometryEquiv e
  have hsupp_map : (μ.map e).support = Φ '' ((fun x ↦ x - z) '' μ.support) := by
    rw [support_map_isometryEquiv]
    ext w
    simp only [Set.mem_image, he_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - z, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hz'_supp : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ (μ.map e).support := by
    rw [support_map_isometryEquiv]
    refine ⟨z, hz, ?_⟩
    rw [he_coe, sub_self, map_zero]
  have hgraph' : IsLocallyC2GraphAt hkm (μ.map e).support r₀ φ := by
    rwa [hsupp_map]
  have hflat := support_inter_ball_half_eq_horizontalSubplane hkm hμ'_unif hz'_supp hgraph' hH0
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (horizontalSubplane hkm).map A.toAffineMap
  have hzP : z ∈ P := by
    refine (AffineSubspace.mem_map).mpr ⟨0, by simp, ?_⟩
    rw [AffineEquiv.coe_toAffineMap, hA_coe, map_zero, zero_add]
  have hP_dim : Module.finrank ℝ P.direction = k := by
    have hA_lin : A.toAffineMap.linear = Φ.symm.toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      have hv : A (v +ᵥ (0 : EuclideanSpace ℝ (Fin (n + 1)))) =
          A.toAffineMap.linear v +ᵥ A 0 := A.toAffineMap.map_vadd 0 v
      rw [vadd_eq_add, add_zero, hA_coe, hA_coe, map_zero, zero_add, vadd_eq_add,
        add_right_cancel_iff] at hv
      exact hv.symm
    dsimp only [P]
    rw [AffineSubspace.map_direction, hA_lin, Φ.symm.toLinearEquiv.finrank_map_eq,
      finrank_horizontalSubplane_direction hkm]
  have hP_ball : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z (1 / 2) =
      μ.support ∩ Metric.ball z (1 / 2) := by
    ext y
    have he_mem_P : y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔
        e y ∈ (horizontalSubplane hkm : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      simp only [P, SetLike.mem_coe, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap, hA_coe,
        he_coe]
      constructor
      · rintro ⟨w, hw, hwy⟩
        rw [← hwy, add_sub_cancel_right, Φ.apply_symm_apply]
        exact hw
      · intro hyh
        refine ⟨Φ (y - z), hyh, ?_⟩
        rw [Φ.symm_apply_apply, sub_add_cancel]
    have he_mem_ball : y ∈ Metric.ball z (1 / 2) ↔
        e y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) := by
      rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_zero, he_coe,
        Φ.norm_map]
    have he_mem_supp : y ∈ μ.support ↔ e y ∈ (μ.map e).support := by
      rw [support_map_isometryEquiv]
      exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨x, hx, hxy⟩ ↦ (e.injective hxy) ▸ hx⟩
    have hpt := congrArg (fun S : Set _ ↦ e y ∈ S) hflat.1
    simpa only [Set.mem_inter_iff, he_mem_P, he_mem_ball, he_mem_supp, eq_iff_iff] using hpt
  have hmeas_ball := restrict_ball_eq_hausdorff_of_support_subset hμ hP_dim hz (by norm_num)
    (fun y hy ↦ (hP_ball ▸ hy).1)
  exact ⟨P, hzP, hP_dim, hP_ball, hmeas_ball⟩

end LocalFlattening

section AffineUniquenessAndPropagation

/-- Two $k$-dimensional affine subspaces containing `z` such that `(P : Set E) ∩ B(z, r) ⊆ Q`
for some `r > 0` must be equal. -/
theorem eq_affineSubspace_of_inter_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : AffineSubspace ℝ E} {k : ℕ}
    (hP : Module.finrank ℝ P.direction = k) (hQ : Module.finrank ℝ Q.direction = k)
    {z : E} (hzP : z ∈ P) (hzQ : z ∈ Q) {r : ℝ} (hr : 0 < r)
    (hsub : (P : Set E) ∩ Metric.ball z r ⊆ (Q : Set E)) :
    P = Q := by
  have hdir_le : P.direction ≤ Q.direction := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      exact Q.direction.zero_mem
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := by positivity
      let x : E := (t • v) +ᵥ z
      have hxP : x ∈ (P : Set E) :=
        AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) hzP
      have hx_ball : x ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖(t • v + z) - z‖ < r
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hmul : t * ‖v‖ = r / 2 := by
          dsimp only [t]
          have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
          field_simp [hv_ne]
        linarith
      have hxQ : x ∈ Q := hsub ⟨hxP, hx_ball⟩
      have htvQ : t • v ∈ Q.direction := by
        have hvsub := AffineSubspace.vsub_mem_direction hxQ hzQ
        simpa [x, vadd_eq_add, vsub_eq_sub] using hvsub
      have hv_eq : v = t⁻¹ • (t • v) := by
        rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      rw [hv_eq]
      exact Q.direction.smul_mem t⁻¹ htvQ
  have hdir_eq : P.direction = Q.direction := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hdir_le hne)
    omega
  ext y
  constructor
  · intro hy
    have hmem : y -ᵥ z ∈ Q.direction := hdir_eq ▸ AffineSubspace.vsub_mem_direction hy hzP
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem hzQ
  · intro hy
    have hmem : y -ᵥ z ∈ P.direction := hdir_eq ▸ AffineSubspace.vsub_mem_direction hy hzQ
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem hzP

/-- Open-partition propagation along balls of uniform radius: if `C ⊆ S` is preconnected,
`(C ∩ W).Nonempty`, `0 < ε`, and `W` is closed under moving distance `< ε` within `S`, then
`C ⊆ W`. -/
theorem subset_of_isPreconnected_ball_closed {E : Type*} [PseudoMetricSpace E]
    {C S W : Set E} (hCS : C ⊆ S) (hC : IsPreconnected C) (hCW : (C ∩ W).Nonempty)
    {ε : ℝ} (hε : 0 < ε) (hstep : ∀ x ∈ W, ∀ y ∈ S, dist x y < ε → y ∈ W) :
    C ⊆ W := by
  let u : Set E := ⋃ x ∈ W, Metric.ball x (ε / 2)
  let v : Set E := ⋃ x ∈ S \ W, Metric.ball x (ε / 2)
  have hu : IsOpen u := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hv : IsOpen v := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    rw [Set.mem_iUnion₂] at hzu hzv
    rcases hzu with ⟨x₁, hx₁W, hzx₁⟩
    rcases hzv with ⟨x₂, hx₂SW, hzx₂⟩
    rw [Metric.mem_ball] at hzx₁ hzx₂
    have hdist : dist x₁ x₂ < ε := by
      have htri := dist_triangle x₁ z x₂
      rw [dist_comm x₁ z] at htri
      linarith
    exact hx₂SW.2 (hstep x₁ hx₁W x₂ hx₂SW.1 hdist)
  have hCsub : C ⊆ u ∪ v := by
    intro y hyC
    have hyS : y ∈ S := hCS hyC
    by_cases hyW : y ∈ W
    · left
      exact Set.mem_biUnion hyW (Metric.mem_ball_self (half_pos hε))
    · right
      exact Set.mem_biUnion ⟨hyS, hyW⟩ (Metric.mem_ball_self (half_pos hε))
  have hCu : (C ∩ u).Nonempty := by
    obtain ⟨x₀, hx₀C, hx₀W⟩ := hCW
    exact ⟨x₀, hx₀C, Set.mem_biUnion hx₀W (Metric.mem_ball_self (half_pos hε))⟩
  have hCu_sub : C ⊆ u := hC.subset_left_of_subset_union hu hv huv hCsub hCu
  intro y hyC
  have hyS : y ∈ S := hCS hyC
  have hyu : y ∈ u := hCu_sub hyC
  rw [Set.mem_iUnion₂] at hyu
  rcases hyu with ⟨x, hxW, hxy⟩
  rw [Metric.mem_ball, dist_comm] at hxy
  exact hstep x hxW y hyS (hxy.trans (half_lt_self hε))

/-- Gluing local Hausdorff identifications: if `μ` agrees with `μHE[k].restrict P` on `B(x, ε)`
for every `x ∈ P` (for a fixed `ε > 0`), then `μ.restrict P = μHE[k].restrict P`. -/
theorem restrict_affineSubspace_eq_euclideanHausdorffMeasure_of_local_flat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} {P : AffineSubspace ℝ E} {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ x ∈ (P : Set E),
      μ.restrict (Metric.ball x ε) =
        (μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball x ε)) :
    μ.restrict (P : Set E) = (μHE[k] : Measure E).restrict (P : Set E) := by
  obtain ⟨D, hD_count, hD_sub, hP_cl⟩ :=
    TopologicalSpace.exists_countable_dense_subset (P : Set E)
  let U : Set E := ⋃ x ∈ D, Metric.ball x ε
  let μP : Measure E := μ.restrict (P : Set E)
  let νP : Measure E := (μHE[k] : Measure E).restrict (P : Set E)
  have hP_meas : MeasurableSet (P : Set E) := P.isClosed_of_finiteDimensional.measurableSet
  have hP_sub_U : (P : Set E) ⊆ U := by
    intro y hyP
    obtain ⟨x, hxD, hxy⟩ := Metric.mem_closure_iff.mp (hP_cl hyP) ε hε
    exact Set.mem_biUnion hxD (Metric.mem_ball.mpr hxy)
  have hball_eq : ∀ x ∈ D, μP.restrict (Metric.ball x ε) = νP.restrict (Metric.ball x ε) := by
    intro x hxD
    have hxP : x ∈ (P : Set E) := hD_sub hxD
    dsimp only [μP, νP]
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      Set.inter_comm (Metric.ball x ε),
      ← Measure.restrict_restrict hP_meas, hloc x hxP,
      Measure.restrict_restrict hP_meas,
      show (P : Set E) ∩ ((P : Set E) ∩ Metric.ball x ε) = Metric.ball x ε ∩ (P : Set E) by
        ext y; simp [and_comm],
      ← Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
  have hU_eq : μP.restrict U = νP.restrict U :=
    (Measure.restrict_biUnion_congr hD_count).mpr hball_eq
  have hP_eq := Measure.restrict_congr_mono hP_sub_U hU_eq
  dsimp only [μP, νP] at hP_eq
  rwa [Measure.restrict_restrict_of_subset Subset.rfl,
    Measure.restrict_restrict_of_subset Subset.rfl] at hP_eq

end AffineUniquenessAndPropagation

section MainStrongUniqueContinuation

/-- **Strong Unique Continuation (`t:SUCP`, with Hausdorff measure identification)**: if `μ` is a
locally $k$-uniform measure on `ℝ^{n+1}`, `z₀ ∈ μ.support`, and `HasVanishingMeanCurvatureAt k
μ.support z₀`, then there exists a $k$-dimensional affine subspace `P` such that
`connectedComponentIn μ.support z₀ = P` and `μ.restrict P = μHE[k].restrict P`. -/
theorem strong_unique_continuation_measure {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    (hH : HasVanishingMeanCurvatureAt k μ.support z₀) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      Nonempty P ∧ Module.finrank ℝ P.direction = k ∧
        connectedComponentIn μ.support z₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
          (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  obtain ⟨P, hz₀P, hkP, hball_z₀, _⟩ :=
    exists_affineSubspace_inter_ball_half_eq_of_hasVanishingMeanCurvatureAt hμ hz₀ hH
  let C₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := connectedComponentIn μ.support z₀
  let W : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | x ∈ P ∧ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x (1 / 2) =
      μ.support ∩ Metric.ball x (1 / 2)}
  have hstep_of : ∀ x ∈ W, ∀ y,
      y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x (1 / 2) → y ∈ W := by
    intro x ⟨hxP, hx_ball⟩ y ⟨hyP, hy_xb⟩
    have hy_supp : y ∈ μ.support := by
      have hmem : y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x (1 / 2) :=
        ⟨hyP, hy_xb⟩
      rw [hx_ball] at hmem
      exact hmem.1
    let r : ℝ := 1 / 2 - dist y x
    have hr : 0 < r := sub_pos.mpr (Metric.mem_ball.mp hy_xb)
    have hball_sub : Metric.ball y r ⊆ Metric.ball x (1 / 2) := fun w hw ↦ by
      rw [Metric.mem_ball] at hw ⊢
      dsimp only [r] at hw
      linarith [dist_triangle w y x]
    have hball_y : μ.support ∩ Metric.ball y r =
        (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball y r := by
      calc
        μ.support ∩ Metric.ball y r =
            (μ.support ∩ Metric.ball x (1 / 2)) ∩ Metric.ball y r := by
          rw [Set.inter_assoc, Set.inter_eq_right.mpr hball_sub]
        _ = ((P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x (1 / 2)) ∩
              Metric.ball y r := by
          rw [hx_ball]
        _ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball y r := by
          rw [Set.inter_assoc, Set.inter_eq_right.mpr hball_sub]
    have hHy : HasVanishingMeanCurvatureAt k μ.support y :=
      hasVanishingMeanCurvatureAt_of_inter_ball_eq_affineSubspace hkP hyP hr hball_y
    obtain ⟨Q, hyQ, hkQ, hQ_ball, _⟩ :=
      exists_affineSubspace_inter_ball_half_eq_of_hasVanishingMeanCurvatureAt hμ hy_supp hHy
    have hPQ_sub :
        (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball y (min r (1 / 2)) ⊆
          (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro w ⟨hwP, hwb⟩
      rw [Metric.mem_ball, lt_min_iff] at hwb
      have hws : w ∈ μ.support ∩ Metric.ball y (1 / 2) := by
        have hw_r : w ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball y r :=
          ⟨hwP, Metric.mem_ball.mpr hwb.1⟩
        rw [← hball_y] at hw_r
        exact ⟨hw_r.1, Metric.mem_ball.mpr hwb.2⟩
      rw [← hQ_ball] at hws
      exact hws.1
    have hPQ : P = Q := eq_affineSubspace_of_inter_ball_subset hkP hkQ hyP hyQ
      (lt_min hr (by norm_num)) hPQ_sub
    refine ⟨hyP, ?_⟩
    rw [hPQ]
    exact hQ_ball
  have hstep_supp : ∀ x ∈ W, ∀ y ∈ μ.support, dist x y < 1 / 2 → y ∈ W := by
    intro x hxW y hy_supp hxy
    have hy_xb : y ∈ Metric.ball x (1 / 2) := by
      rwa [Metric.mem_ball, dist_comm]
    have hyP : y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have hmem : y ∈ μ.support ∩ Metric.ball x (1 / 2) := ⟨hy_supp, hy_xb⟩
      rw [← hxW.2] at hmem
      exact hmem.1
    exact hstep_of x hxW y ⟨hyP, hy_xb⟩
  have hstep_P : ∀ x ∈ W, ∀ y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      dist x y < 1 / 2 → y ∈ W := by
    intro x hxW y hyP hxy
    have hy_xb : y ∈ Metric.ball x (1 / 2) := by
      rwa [Metric.mem_ball, dist_comm]
    exact hstep_of x hxW y ⟨hyP, hy_xb⟩
  have hz₀W : z₀ ∈ W := ⟨hz₀P, hball_z₀⟩
  have hC₀_sub_W : C₀ ⊆ W :=
    subset_of_isPreconnected_ball_closed (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn ⟨z₀, mem_connectedComponentIn hz₀, hz₀W⟩
      (by norm_num) hstep_supp
  have hC₀_sub_P : C₀ ⊆ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun y hy ↦ (hC₀_sub_W hy).1
  have hP_sub_W : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ W :=
    subset_of_isPreconnected_ball_closed Subset.rfl P.convex.isPreconnected ⟨z₀, hz₀P, hz₀W⟩
      (by norm_num) hstep_P
  have hP_sub_supp : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ μ.support := by
    intro y hyP
    have hyW := hP_sub_W hyP
    have hmem : y ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball y (1 / 2) :=
      ⟨hyP, Metric.mem_ball_self (by norm_num)⟩
    rw [hyW.2] at hmem
    exact hmem.1
  have hP_sub_C₀ : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ C₀ :=
    P.convex.isPreconnected.subset_connectedComponentIn hz₀P hP_sub_supp
  have hconn : C₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Set.Subset.antisymm hC₀_sub_P hP_sub_C₀
  have hloc_meas : ∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      μ.restrict (Metric.ball x (1 / 2)) =
        (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          ((P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball x (1 / 2)) := by
    intro x hxP
    have hxW := hP_sub_W hxP
    exact restrict_ball_eq_hausdorff_of_support_subset hμ hkP (hP_sub_supp hxP) (by norm_num)
      (fun y hy ↦ (hxW.2 ▸ hy).1)
  have hmeas_eq :
      μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    restrict_affineSubspace_eq_euclideanHausdorffMeasure_of_local_flat (by norm_num) hloc_meas
  exact ⟨P, ⟨⟨z₀, hz₀P⟩⟩, hkP, hconn, hmeas_eq⟩

/-- **Strong Unique Continuation (`t:SUCP`)**: if `μ` is a locally $k$-uniform measure on
`ℝ^{n+1}`, `z₀ ∈ μ.support`, and `HasVanishingMeanCurvatureAt k μ.support z₀`, then the connected
component of `μ.support` containing `z₀` is a $k$-dimensional affine subspace. -/
theorem strong_unique_continuation {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    (hH : HasVanishingMeanCurvatureAt k μ.support z₀) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      Nonempty P ∧ Module.finrank ℝ P.direction = k ∧
        connectedComponentIn μ.support z₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  obtain ⟨P, hPne, hkP, hconn, _⟩ := strong_unique_continuation_measure hμ hz₀ hH
  exact ⟨P, hPne, hkP, hconn⟩

/-- In the setting of `strong_unique_continuation`, if `P` is the $k$-dimensional affine subspace
coinciding with `connectedComponentIn μ.support z₀`, then `μ.restrict P = μHE[k].restrict P`. -/
theorem restrict_eq_euclideanHausdorffMeasure_of_hasVanishingMeanCurvatureAt {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformMeasure k μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    (hH : HasVanishingMeanCurvatureAt k μ.support z₀)
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hP : connectedComponentIn μ.support z₀ =
      (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  obtain ⟨Q, _, _, hQ_conn, hQ_meas⟩ := strong_unique_continuation_measure hμ hz₀ hH
  have hPQ : (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hP.symm.trans hQ_conn
  rwa [hPQ]

/-- Joint non-vacuity check for `strong_unique_continuation` on a concrete positive-codimension
domain object: for `n = 1, k = 1`, `P = horizontalSubplane (rfl : 1 + 1 = 2)`, and
`μ = μHE[1].restrict P`, all hypotheses `IsLocallyUniformMeasure 1 μ`, `0 ∈ μ.support`, and
`HasVanishingMeanCurvatureAt 1 μ.support 0` hold simultaneously. -/
theorem strong_unique_continuation_nonvacuity_witness :
    IsLocallyUniformMeasure 1
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2)))).support ∧
    HasVanishingMeanCurvatureAt 1
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2)))).support 0 := by
  let h11 : 1 + 1 = 2 := rfl
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := horizontalSubplane h11
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P : Set (EuclideanSpace ℝ (Fin 2)))
  have hk : Module.finrank ℝ P.direction = 1 := finrank_horizontalSubplane_direction h11
  have hμ : IsLocallyUniformMeasure 1 μ :=
    isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace P hk
  have hsupp : μ.support = (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    support_restrict_affineSubspace_hausdorff P hk
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := by simp [P]
  have h0_supp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ μ.support := by
    rw [hsupp]
    exact h0P
  have hball :
      μ.support ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
        (P : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball 0 1 := by
    rw [hsupp]
  have hH : HasVanishingMeanCurvatureAt 1 μ.support 0 :=
    hasVanishingMeanCurvatureAt_of_inter_ball_eq_horizontalSubplane h11 h0P one_pos hball
  exact ⟨hμ, h0_supp, hH⟩

end MainStrongUniqueContinuation

end Papers.arxiv_2501_13869
