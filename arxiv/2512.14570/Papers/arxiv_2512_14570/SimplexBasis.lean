module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaonan Dong, Tanvi Wadhawan, "A Note on
   the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order
   Subspaces", arXiv:2512.14570, https://arxiv.org/abs/2512.14570, DOI:
   https://doi.org/10.1007/s10915-026-03422-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2512_14570.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# General $d$-Simplex Orthonormal PKD/Dubiner Basis and Sharp Inverse Trace Inequality

This module constructs the recursive multivariate Proriol–Koornwinder–Dubiner (PKD)
$L^2$-orthonormal polynomial basis on the standard reference $d$-simplex
`FiniteElement.refSimplex d`, establishes cone-coordinate and face-trace integral formulas, and
proves the sharp $d$-dimensional inverse trace inequality and its exact attainability on arbitrary
$d$-simplices.

## Main declarations

- `mem_refSimplex_closedInterior_iff`, `snocVec`, `setIntegral_refSimplex_succ`,
  `setIntegral_simplexFace_refSimplex_last_sq`: cone parametrization of `refSimplex (d + 1)` and
  face Hausdorff integral reduction via the radial trace identity and the fundamental theorem of
  calculus.
- `multiDeg`, `simplexBasisPoly`, `simplexBasisFun`, `totalDegree_simplexBasisPoly_le`,
  `simplexBasisFun_mem_polySubspace`, `simplexBasisFun_snocVec_smul`,
  `simplexBasisFun_snocVec_zero`, `integral_simplexBasisFun_mul`: recursive PKD/Dubiner basis and
  its $L^2$-orthonormality on `refSimplex d`.
- `multiIndexSet`, `simplexBasisCoeff`, `eq_sum_simplexBasisFun`, `parseval_refSimplex`,
  `l2ProjSimplex_refSimplex_sub_eq`, `refSimplex_inverse_trace_inequality`: spanning, Parseval's
  identity, orthogonal projection expansion, and the sharp bound on `refSimplex d`.
- `simplex_face_transfer_eq`, `simplex_inverse_trace_inequality`, `simplex_inverse_trace_sharp`:
  affine transfer to any $d$-simplex `T` and any face `i`, proving Theorem 1.1 (Section 4) of
  `Inverse_estimate.tex` together with exact sharpness for all $-1 \le n < p$.

## Source correspondence

- `Inverse_estimate.tex` Section 1 (Theorem 1.1) and Section 4 (Inverse inequality on the
  $d$-dimensional simplex).
-/

public section

namespace Papers.arxiv_2512_14570

open MeasureTheory Polynomial
open scoped RealInnerProductSpace Pointwise

/-! ### Reference simplex geometry, cone integral, and face trace formula -/

section ConeGeometry

private lemma barycentricCoord_refSimplex_succ (d : ℕ) (m : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    FiniteElement.barycentricCoord (FiniteElement.refSimplex d) m.succ u = u.ofLp m := by
  have hcomb : Finset.univ.affineCombination ℝ (FiniteElement.refSimplex d).points
      (fun j ↦ FiniteElement.barycentricCoord (FiniteElement.refSimplex d) j u) = u := by
    have hdef : (fun j ↦ FiniteElement.barycentricCoord (FiniteElement.refSimplex d) j u) =
        fun j ↦ (FiniteElement.simplexAffineBasis (FiniteElement.refSimplex d)).coord j u := by
      ext j; rw [FiniteElement.barycentricCoord_def]
    rw [hdef]
    exact (FiniteElement.simplexAffineBasis
      (FiniteElement.refSimplex d)).affineCombination_coord_eq_self u
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    (FiniteElement.sum_barycentricCoord (FiniteElement.refSimplex d) u)] at hcomb
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp m) hcomb
  rw [WithLp.ofLp_sum, Fin.sum_univ_succ] at hcoord
  simp only [Pi.add_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    FiniteElement.refSimplex_points_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add,
    FiniteElement.refSimplex_points_succ] at hcoord
  have hsingle : ∀ k : Fin d, (EuclideanSpace.single k (1 : ℝ)).ofLp m =
      if m = k then (1 : ℝ) else 0 := fun k ↦ by
    simp [EuclideanSpace.single]
  simp_rw [hsingle] at hcoord
  simpa [Finset.sum_ite_eq] using hcoord

private lemma barycentricCoord_refSimplex_zero (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    FiniteElement.barycentricCoord (FiniteElement.refSimplex d) 0 u =
      1 - ∑ m : Fin d, u.ofLp m := by
  have hsum := FiniteElement.sum_barycentricCoord (FiniteElement.refSimplex d) u
  rw [Fin.sum_univ_succ] at hsum
  simp_rw [barycentricCoord_refSimplex_succ] at hsum
  linarith

/-- Coordinate characterization of the closed reference $d$-simplex. -/
theorem mem_refSimplex_closedInterior_iff (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ (FiniteElement.refSimplex d).closedInterior ↔
      (∀ m : Fin d, 0 ≤ u.ofLp m) ∧ ∑ m : Fin d, u.ofLp m ≤ 1 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_fin_succ,
    barycentricCoord_refSimplex_zero]
  simp_rw [barycentricCoord_refSimplex_succ, sub_nonneg]
  exact and_comm

/-- Append a final scalar coordinate `t` to a vector `v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def snocVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc v.ofLp t)

theorem snocVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    snocVec v t = WithLp.toLp 2 (Fin.snoc v.ofLp t) := by
  unfold snocVec; rfl

@[simp]
theorem snocVec_ofLp_castSucc {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) (m : Fin d) :
    (snocVec v t).ofLp m.castSucc = v.ofLp m := by
  simp [snocVec_def]

@[simp]
theorem snocVec_ofLp_last {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (snocVec v t).ofLp (Fin.last d) = t := by
  simp [snocVec_def]

private lemma continuous_snocVec (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ snocVec p.1 p.2) := by
  have htoLp : Continuous (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)
  refine htoLp.comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · simpa using continuous_snd
  · have hm : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp m) :=
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m
    simp only [Fin.snoc_castSucc]
    exact hm.comp continuous_fst

private lemma snocVec_mem_refSimplex_iff {d : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (u' : EuclideanSpace ℝ (Fin d)) :
    snocVec u' t ∈ (FiniteElement.refSimplex (d + 1)).closedInterior ↔
      u' ∈ (1 - t) • (FiniteElement.refSimplex d).closedInterior := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [mem_refSimplex_closedInterior_iff, Fin.forall_fin_succ', Fin.sum_univ_castSucc]
  simp only [snocVec_ofLp_castSucc, snocVec_ofLp_last, Set.mem_smul_set,
    mem_refSimplex_closedInterior_iff]
  constructor
  · rintro ⟨⟨hu', _⟩, hsum⟩
    refine ⟨(1 - t)⁻¹ • u', ⟨fun m ↦ ?_, ?_⟩, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr h1t.le) (hu' m)
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ h1t, mul_one]
      linarith
    · rw [smul_inv_smul₀ h1t.ne']
  · rintro ⟨v, ⟨hv_nn, hv_sum⟩, rfl⟩
    refine ⟨⟨fun m ↦ ?_, ht.1.le⟩, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg h1t.le (hv_nn m)
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      nlinarith

private noncomputable def euclidSplitEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
  ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

private lemma euclidSplitEquiv_symm_apply (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (euclidSplitEquiv d).symm p = snocVec p.2 p.1 := by
  rcases p with ⟨t, v⟩
  ext i
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · simp [euclidSplitEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.refl, snocVec_ofLp_last]
  · simp [euclidSplitEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.refl, snocVec_ofLp_castSucc]

private lemma volume_preserving_euclidSplitEquiv (d : ℕ) :
    MeasurePreserving (euclidSplitEquiv d) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d))
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin d → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod h3
  exact h4.comp (h2.comp h1)

/-- Cone integral formula on `FiniteElement.refSimplex (d + 1)`. -/
theorem setIntegral_refSimplex_succ (d : ℕ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : Continuous f) :
    ∫ u in (FiniteElement.refSimplex (d + 1)).closedInterior, f u =
      ∫ t in Set.Icc (0 : ℝ) 1,
        (1 - t) ^ d * ∫ v in (FiniteElement.refSimplex d).closedInterior,
          f (snocVec ((1 - t) • v) t) := by
  set K := (FiniteElement.refSimplex (d + 1)).closedInterior
  have hK_meas : MeasurableSet K := (FiniteElement.isClosed_closedInterior _).measurableSet
  have hK_int : Integrable (K.indicator f) volume :=
    (integrable_indicator_iff hK_meas).mpr
      (hf.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior _))
  have hmp := (volume_preserving_euclidSplitEquiv d).symm
  rw [← integral_indicator hK_meas, ← hmp.integral_comp']
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      K.indicator f ((euclidSplitEquiv d).symm p)) (volume.prod volume) :=
    hmp.integrable_comp_emb (euclidSplitEquiv d).symm.measurableEmbedding |>.mpr hK_int
  rw [integral_prod _ hprod_int]
  simp_rw [euclidSplitEquiv_symm_apply]
  have hout_zero : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 1 →
      (∫ u' : EuclideanSpace ℝ (Fin d), K.indicator f (snocVec u' t)) = 0 := by
    intro t ht
    have hzero : ∀ u' : EuclideanSpace ℝ (Fin d), K.indicator f (snocVec u' t) = 0 := fun u' ↦ by
      apply Set.indicator_of_notMem
      intro hmem
      rw [mem_refSimplex_closedInterior_iff, Fin.forall_fin_succ', Fin.sum_univ_castSucc] at hmem
      simp only [snocVec_ofLp_castSucc, snocVec_ofLp_last] at hmem
      have hsum_nn : 0 ≤ ∑ m : Fin d, u'.ofLp m := Finset.sum_nonneg fun m _ ↦ hmem.1.1 m
      exact ht ⟨hmem.1.2, by linarith [hmem.2]⟩
    simp_rw [hzero, integral_zero]
  have heq_Icc : (∫ t : ℝ, ∫ u' : EuclideanSpace ℝ (Fin d), K.indicator f (snocVec u' t)) =
      ∫ t in Set.Icc (0 : ℝ) 1, ∫ u' : EuclideanSpace ℝ (Fin d), K.indicator f (snocVec u' t) := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; funext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hout_zero t ht]
  rw [heq_Icc, ← setIntegral_congr_set Ioo_ae_eq_Icc,
    ← setIntegral_congr_set (s := Set.Ioo (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1) Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hind : ∀ u' : EuclideanSpace ℝ (Fin d), K.indicator f (snocVec u' t) =
      ((1 - t) • (FiniteElement.refSimplex d).closedInterior).indicator
        (fun u' ↦ f (snocVec u' t)) u' := fun u' ↦ by
    by_cases hu : snocVec u' t ∈ K
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((snocVec_mem_refSimplex_iff ht u').mp hu)]
    · rw [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (mt (snocVec_mem_refSimplex_iff ht u').mpr hu)]
  simp_rw [hind]
  have hmeas_smul : MeasurableSet ((1 - t) • (FiniteElement.refSimplex d).closedInterior) := by
    have hcomp : IsCompact ((1 - t) • (FiniteElement.refSimplex d).closedInterior) :=
      (FiniteElement.isCompact_closedInterior _).image (continuous_const_smul (1 - t))
    exact hcomp.isClosed.measurableSet
  rw [integral_indicator hmeas_smul]
  have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun u' : EuclideanSpace ℝ (Fin d) ↦ f (snocVec u' t))
    (FiniteElement.refSimplex d).closedInterior h1t
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  have hpow_ne : (1 - t) ^ d ≠ 0 := pow_ne_zero d h1t.ne'
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]

private lemma refSimplex_points_last (d : ℕ) :
    (FiniteElement.refSimplex (d + 1)).points (Fin.last (d + 1)) = snocVec 0 1 := by
  have hlast : Fin.last (d + 1) = (Fin.last d).succ := by ext; simp
  rw [hlast, FiniteElement.refSimplex_points_succ]
  ext i
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, Fin.castSucc_ne_last]

/-- Face Hausdorff-measure integral formula on the last face of `refSimplex (d + 1)`, derived from
the simplicial radial trace identity, cone coordinates, and the fundamental theorem of calculus. -/
theorem setIntegral_simplexFace_refSimplex_last_sq (d : ℕ)
    {p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hp : ContDiff ℝ 1 p) :
    ∫ x in FiniteElement.simplexFace (FiniteElement.refSimplex (d + 1)) (Fin.last (d + 1)),
      (p x) ^ 2 ∂μHE[d] =
      ∫ v in (FiniteElement.refSimplex d).closedInterior, (p (snocVec v 0)) ^ 2 := by
  have htrace := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq
    (FiniteElement.refSimplex (d + 1)) (Fin.last (d + 1)) hp
  rw [simplexAltitude_refSimplex_last, one_mul] at htrace
  change ∫ x in FiniteElement.simplexFace (FiniteElement.refSimplex (d + 1)) (Fin.last (d + 1)),
      (p x) ^ 2 ∂μHE[d] = _ at htrace
  rw [htrace]
  set eLast : EuclideanSpace ℝ (Fin (d + 1)) :=
    (FiniteElement.refSimplex (d + 1)).points (Fin.last (d + 1))
  have hp_cont : Continuous p := hp.continuous
  have hfd_cont : Continuous (fun u ↦ fderiv ℝ p u) := hp.continuous_fderiv one_ne_zero
  have hrad_cont : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ((d + 1 : ℕ) : ℝ) * (p u) ^ 2 + 2 * p u * fderiv ℝ p u (u - eLast)) := by
    refine (continuous_const.mul (hp_cont.pow 2)).add ?_
    exact (continuous_const.mul hp_cont).mul
      (hfd_cont.clm_apply (continuous_id.sub continuous_const))
  rw [setIntegral_refSimplex_succ d hrad_cont]
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t v ↦
    (1 - t) ^ d * (((d + 1 : ℕ) : ℝ) * (p (snocVec ((1 - t) • v) t)) ^ 2 +
      2 * p (snocVec ((1 - t) • v) t) *
        fderiv ℝ p (snocVec ((1 - t) • v) t) (snocVec ((1 - t) • v) t - eLast))
  have hg_cont : Continuous (Function.uncurry g) := by
    have hγ : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        snocVec ((1 - q.1) • q.2) q.1) :=
      (continuous_snocVec d).comp
        ((((continuous_const.sub continuous_fst).smul continuous_snd).prodMk continuous_fst))
    exact (((continuous_const.sub continuous_fst).pow d).mul (hrad_cont.comp hγ))
  have hswap : ∫ t in Set.Icc (0 : ℝ) 1,
      (1 - t) ^ d * ∫ v in (FiniteElement.refSimplex d).closedInterior,
        (((d + 1 : ℕ) : ℝ) * (p (snocVec ((1 - t) • v) t)) ^ 2 +
          2 * p (snocVec ((1 - t) • v) t) *
            fderiv ℝ p (snocVec ((1 - t) • v) t) (snocVec ((1 - t) • v) t - eLast)) =
      ∫ v in (FiniteElement.refSimplex d).closedInterior, ∫ t in Set.Icc (0 : ℝ) 1, g t v := by
    have hmul : ∀ t : ℝ,
        (1 - t) ^ d * ∫ v in (FiniteElement.refSimplex d).closedInterior,
          (((d + 1 : ℕ) : ℝ) * (p (snocVec ((1 - t) • v) t)) ^ 2 +
            2 * p (snocVec ((1 - t) • v) t) *
              fderiv ℝ p (snocVec ((1 - t) • v) t) (snocVec ((1 - t) • v) t - eLast)) =
        ∫ v in (FiniteElement.refSimplex d).closedInterior, g t v := fun t ↦ by
      rw [← integral_const_mul]
    simp_rw [hmul]
    have hcomp_prod :
        IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (FiniteElement.refSimplex d).closedInterior) :=
      isCompact_Icc.prod (FiniteElement.isCompact_closedInterior _)
    have hint_prod : Integrable (Function.uncurry g)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (FiniteElement.refSimplex d).closedInterior)) := by
      rw [Measure.prod_restrict]
      exact hg_cont.continuousOn.integrableOn_compact hcomp_prod
    exact integral_integral_swap hint_prod
  rw [hswap]
  refine setIntegral_congr_fun (FiniteElement.isClosed_closedInterior _).measurableSet fun v _ ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let γ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦ snocVec ((1 - t) • v) t
  let h : ℝ → ℝ := fun t ↦ -(1 - t) ^ (d + 1) * (p (γ t)) ^ 2
  have hγ_aff : ∀ t : ℝ, γ t = snocVec v 0 + t • (eLast - snocVec v 0) := fun t ↦ by
    ext i
    dsimp only [eLast]
    rw [refSimplex_points_last]
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · simp [γ]
    · simp [γ]; ring
  have hγ_sub : ∀ t : ℝ, (1 - t) • (eLast - snocVec v 0) = -(γ t - eLast) := fun t ↦ by
    ext i
    dsimp only [eLast]
    rw [refSimplex_points_last]
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · simp [γ]
    · simp [γ]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (g t v) t := fun t _ ↦ by
    have hdγ : HasDerivAt γ (eLast - snocVec v 0) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ snocVec v 0 + s • (eLast - snocVec v 0))
          ((1 : ℝ) • (eLast - snocVec v 0)) t :=
        ((hasDerivAt_id t).smul_const (eLast - snocVec v 0)).const_add (snocVec v 0)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_aff)
    have hdp : HasFDerivAt p (fderiv ℝ p (γ t)) (γ t) :=
      (hp.differentiable one_ne_zero (γ t)).hasFDerivAt
    have hdpγ : HasDerivAt (fun s ↦ p (γ s)) (fderiv ℝ p (γ t) (eLast - snocVec v 0)) t :=
      hdp.comp_hasDerivAt t hdγ
    have hd_sq : HasDerivAt (fun s ↦ (p (γ s)) ^ 2)
        (2 * p (γ t) * fderiv ℝ p (γ t) (eLast - snocVec v 0)) t := by
      convert hdpγ.fun_pow 2 using 1
      ring
    have hd_pow : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * (1 - t) ^ d) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h2 := (h1.fun_pow (d + 1)).fun_neg
      convert h2 using 1
      rw [Nat.add_sub_cancel]
      ring
    have hprod := hd_pow.fun_mul hd_sq
    convert hprod using 1
    have hlin : (1 - t) * fderiv ℝ p (γ t) (eLast - snocVec v 0) =
        -fderiv ℝ p (γ t) (γ t - eLast) := by
      rw [← smul_eq_mul, ← map_smul, hγ_sub t, map_neg]
    dsimp only [g]
    symm
    calc ((d + 1 : ℕ) : ℝ) * (1 - t) ^ d * (p (γ t)) ^ 2 +
          -(1 - t) ^ (d + 1) * (2 * p (γ t) * fderiv ℝ p (γ t) (eLast - snocVec v 0))
        = (1 - t) ^ d * (((d + 1 : ℕ) : ℝ) * (p (γ t)) ^ 2 -
            2 * p (γ t) * ((1 - t) * fderiv ℝ p (γ t) (eLast - snocVec v 0))) := by
            rw [pow_succ]; ring
      _ = (1 - t) ^ d * (((d + 1 : ℕ) : ℝ) * (p (γ t)) ^ 2 +
            2 * p (γ t) * fderiv ℝ p (γ t) (γ t - eLast)) := by
            rw [hlin]; ring
  have hint : IntervalIntegrable (fun t ↦ g t v) volume 0 1 :=
    (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [h, γ]

end ConeGeometry

/-! ### Recursive multivariate PKD/Dubiner basis on `refSimplex d` -/

section PKDBasis

/-- Total degree of a multi-index `α : Fin d → ℕ`. -/
def multiDeg {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ m : Fin d, α m

theorem multiDeg_def {d : ℕ} (α : Fin d → ℕ) :
    multiDeg α = ∑ m : Fin d, α m := by
  unfold multiDeg; rfl

@[simp]
theorem multiDeg_zero (d : ℕ) : multiDeg (0 : Fin d → ℕ) = 0 := by
  simp [multiDeg_def]

@[simp]
theorem multiDeg_fin_zero (α : Fin 0 → ℕ) : multiDeg α = 0 := by
  simp [multiDeg_def]

theorem multiDeg_succ {d : ℕ} (α : Fin (d + 1) → ℕ) :
    multiDeg α = multiDeg (α ∘ Fin.castSucc) + α (Fin.last d) := by
  simpa [multiDeg_def] using Fin.sum_univ_castSucc α

@[simp]
theorem multiDeg_snoc {d : ℕ} (α : Fin d → ℕ) (k : ℕ) :
    multiDeg (Fin.snoc α k) = multiDeg α + k := by
  rw [multiDeg_succ]
  have hcomp : Fin.snoc α k ∘ Fin.castSucc = α := by ext m; simp
  rw [hcomp, Fin.snoc_last]

private noncomputable def homogenizeLast {d : ℕ} (s : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ β ∈ P.support,
    MvPolynomial.C (P.coeff β) * (∏ m : Fin d, MvPolynomial.X m.castSucc ^ β m) *
      (1 - MvPolynomial.X (Fin.last d)) ^ (s - ∑ m : Fin d, β m)

private lemma totalDegree_one_sub_X_le {σ : Type*} (i : σ) :
    (1 - MvPolynomial.X i : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  calc (1 - MvPolynomial.X i : MvPolynomial σ ℝ).totalDegree
      ≤ max (1 : MvPolynomial σ ℝ).totalDegree (MvPolynomial.X i : MvPolynomial σ ℝ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
    _ = max 0 1 := by simp [MvPolynomial.totalDegree_X]
    _ = 1 := by norm_num

private lemma totalDegree_homogenizeLast_le {d : ℕ} {s : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ s) :
    (homogenizeLast s P).totalDegree ≤ s := by
  unfold homogenizeLast
  refine MvPolynomial.totalDegree_finsetSum_le fun β hβ ↦ ?_
  have hβ_le : ∑ m : Fin d, β m ≤ s := by
    have h1 : β.sum (fun _ k ↦ k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hβ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    exact h1.trans hP
  have h1 : (MvPolynomial.C (P.coeff β) *
      ∏ m : Fin d, MvPolynomial.X m.castSucc ^ β m : MvPolynomial (Fin (d + 1)) ℝ).totalDegree ≤
      ∑ m : Fin d, β m := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun m _ ↦ ?_
    calc (MvPolynomial.X m.castSucc ^ β m : MvPolynomial (Fin (d + 1)) ℝ).totalDegree
        ≤ β m * (MvPolynomial.X m.castSucc : MvPolynomial (Fin (d + 1)) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
      _ = β m := by simp [MvPolynomial.totalDegree_X]
  have h2 : ((1 - MvPolynomial.X (Fin.last d)) ^ (s - ∑ m : Fin d, β m) :
      MvPolynomial (Fin (d + 1)) ℝ).totalDegree ≤ s - ∑ m : Fin d, β m := by
    calc ((1 - MvPolynomial.X (Fin.last d)) ^ (s - ∑ m : Fin d, β m) :
            MvPolynomial (Fin (d + 1)) ℝ).totalDegree
        ≤ (s - ∑ m : Fin d, β m) *
            (1 - MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℝ).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
      _ ≤ (s - ∑ m : Fin d, β m) * 1 := Nat.mul_le_mul_left _ (totalDegree_one_sub_X_le _)
      _ = s - ∑ m : Fin d, β m := mul_one _
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add h1 h2).trans (by omega))

private lemma eval_homogenizeLast_snocVec {d : ℕ} {s : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ s) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MvPolynomial.eval (snocVec ((1 - t) • v) t).ofLp (homogenizeLast s P) =
      (1 - t) ^ s * MvPolynomial.eval v.ofLp P := by
  unfold homogenizeLast
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ_le : ∑ m : Fin d, β m ≤ s := by
    have h1 : β.sum (fun _ k ↦ k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hβ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    exact h1.trans hP
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, map_one,
    MvPolynomial.eval_X, snocVec_ofLp_castSucc, snocVec_ofLp_last,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  calc P.coeff β * (((1 - t) ^ ∑ m : Fin d, β m) * ∏ m : Fin d, v.ofLp m ^ β m) *
        (1 - t) ^ (s - ∑ m : Fin d, β m)
      = (((1 - t) ^ ∑ m : Fin d, β m) * (1 - t) ^ (s - ∑ m : Fin d, β m)) *
          (P.coeff β * ∏ m : Fin d, v.ofLp m ^ β m) := by ring
    _ = (1 - t) ^ (∑ m : Fin d, β m + (s - ∑ m : Fin d, β m)) *
          (P.coeff β * ∏ m : Fin d, v.ofLp m ^ β m) := by rw [← pow_add]
    _ = (1 - t) ^ s * (P.coeff β * ∏ m : Fin d, v.ofLp m ^ β m) := by
          rw [Nat.add_sub_of_le hβ_le]

private lemma totalDegree_aeval_X_le {σ : Type*} (i : σ) (q : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  have hj_le : j ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
  have h1 : (algebraMap ℝ (MvPolynomial σ ℝ) (q.coeff j) *
      (MvPolynomial.X i : MvPolynomial σ ℝ) ^ j).totalDegree ≤ j := by
    change (MvPolynomial.C (q.coeff j) * (MvPolynomial.X i : MvPolynomial σ ℝ) ^ j).totalDegree ≤ j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    calc ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ j).totalDegree
        ≤ j * (MvPolynomial.X i : MvPolynomial σ ℝ).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ = j := by simp [MvPolynomial.totalDegree_X]
  exact h1.trans hj_le

private lemma eval_aeval_X {σ : Type*} (x : σ → ℝ) (i : σ) (q : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) q) =
      q.eval (x i) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X i) q
  simpa [MvPolynomial.aeval_eq_eval] using h.symm

/-- Recursive multivariate PKD/Dubiner orthonormal basis polynomial on `refSimplex d`. -/
noncomputable def simplexBasisPoly : ∀ (d : ℕ), (Fin d → ℕ) → MvPolynomial (Fin d) ℝ
  | 0, _ => 1
  | d + 1, α =>
      let α' := α ∘ Fin.castSucc
      let s := multiDeg α'
      let k := α (Fin.last d)
      homogenizeLast s (simplexBasisPoly d α') *
        Polynomial.aeval (MvPolynomial.X (Fin.last d)) (unitJacobiPoly (2 * s + d) k)

theorem simplexBasisPoly_zero (α : Fin 0 → ℕ) : simplexBasisPoly 0 α = 1 := by
  unfold simplexBasisPoly; rfl

private lemma simplexBasisPoly_succ (d : ℕ) (α : Fin (d + 1) → ℕ) :
    simplexBasisPoly (d + 1) α =
      homogenizeLast (multiDeg (α ∘ Fin.castSucc)) (simplexBasisPoly d (α ∘ Fin.castSucc)) *
        Polynomial.aeval (MvPolynomial.X (Fin.last d))
          (unitJacobiPoly (2 * multiDeg (α ∘ Fin.castSucc) + d) (α (Fin.last d))) := by
  conv_lhs => unfold simplexBasisPoly

/-- The total degree of `simplexBasisPoly d α` is at most `multiDeg α`. -/
theorem totalDegree_simplexBasisPoly_le :
    ∀ (d : ℕ) (α : Fin d → ℕ), (simplexBasisPoly d α).totalDegree ≤ multiDeg α
  | 0, _ => by simp [simplexBasisPoly_zero]
  | d + 1, α => by
      rw [simplexBasisPoly_succ, multiDeg_succ]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      exact Nat.add_le_add
        (totalDegree_homogenizeLast_le (totalDegree_simplexBasisPoly_le d (α ∘ Fin.castSucc)))
        ((totalDegree_aeval_X_le _ _).trans (natDegree_unitJacobiPoly_le _ _))

/-- The multivariate PKD/Dubiner basis function on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def simplexBasisFun (d : ℕ) (α : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun u ↦ MvPolynomial.eval u.ofLp (simplexBasisPoly d α)

theorem simplexBasisFun_def (d : ℕ) (α : Fin d → ℕ) :
    simplexBasisFun d α = fun u ↦ MvPolynomial.eval u.ofLp (simplexBasisPoly d α) := by
  unfold simplexBasisFun; rfl

@[simp]
theorem simplexBasisFun_apply (d : ℕ) (α : Fin d → ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    simplexBasisFun d α u = MvPolynomial.eval u.ofLp (simplexBasisPoly d α) := by
  unfold simplexBasisFun; rfl

theorem simplexBasisFun_zero (α : Fin 0 → ℕ) (u : EuclideanSpace ℝ (Fin 0)) :
    simplexBasisFun 0 α u = 1 := by
  simp [simplexBasisFun_apply, simplexBasisPoly_zero]

/-- If `multiDeg α ≤ p`, then `simplexBasisFun d α ∈ polySubspace d p`. -/
theorem simplexBasisFun_mem_polySubspace {d p : ℕ} {α : Fin d → ℕ} (hα : multiDeg α ≤ p) :
    simplexBasisFun d α ∈ polySubspace d p := by
  rw [polySubspace_ofNat, Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨simplexBasisPoly d α, ?_, fun _ ↦ rfl⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (totalDegree_simplexBasisPoly_le d α).trans hα

/-- Cone-coordinate factorization of `simplexBasisFun (d + 1) α` for all `t : ℝ`. -/
theorem simplexBasisFun_snocVec_smul (d : ℕ) (α : Fin (d + 1) → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    simplexBasisFun (d + 1) α (snocVec ((1 - t) • v) t) =
      (1 - t) ^ multiDeg (α ∘ Fin.castSucc) * simplexBasisFun d (α ∘ Fin.castSucc) v *
        (unitJacobiPoly (2 * multiDeg (α ∘ Fin.castSucc) + d) (α (Fin.last d))).eval t := by
  rw [simplexBasisFun_apply, simplexBasisPoly_succ, map_mul,
    eval_homogenizeLast_snocVec (totalDegree_simplexBasisPoly_le d (α ∘ Fin.castSucc)),
    eval_aeval_X, snocVec_ofLp_last, simplexBasisFun_apply]

/-- Face trace evaluation of `simplexBasisFun (d + 1) α` at `t = 0`. -/
theorem simplexBasisFun_snocVec_zero (d : ℕ) (α : Fin (d + 1) → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    simplexBasisFun (d + 1) α (snocVec v 0) =
      (-1 : ℝ) ^ (α (Fin.last d)) *
        Real.sqrt ((2 * multiDeg α + (d + 1) : ℕ) : ℝ) *
        simplexBasisFun d (α ∘ Fin.castSucc) v := by
  have h := simplexBasisFun_snocVec_smul d α v 0
  rw [sub_zero, one_smul, one_pow, one_mul, eval_zero_unitJacobiPoly] at h
  rw [h, multiDeg_succ]
  have hnat : 2 * α (Fin.last d) + (2 * multiDeg (α ∘ Fin.castSucc) + d) + 1 =
      2 * (multiDeg (α ∘ Fin.castSucc) + α (Fin.last d)) + (d + 1) := by omega
  rw [hnat]
  ring

private lemma volume_real_refSimplex_zero :
    volume.real (FiniteElement.refSimplex 0).closedInterior = 1 := by
  have huniv : (FiniteElement.refSimplex 0).closedInterior = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ (mem_refSimplex_closedInterior_iff 0 u).mpr
      ⟨fun m ↦ m.elim0, by simp⟩
  rw [huniv, measureReal_def]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
  have hvol := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ] at hvol
  rw [hvol]
  have hpi : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ))) Set.univ = 1
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ)) by
      ext x; simp, Measure.pi_pi]
    simp
  simp [hpi]

/-- $L^2$-orthonormality of the PKD/Dubiner basis on `FiniteElement.refSimplex d`. -/
theorem integral_simplexBasisFun_mul :
    ∀ (d : ℕ) (α β : Fin d → ℕ),
      ∫ u in (FiniteElement.refSimplex d).closedInterior,
        simplexBasisFun d α u * simplexBasisFun d β u = if α = β then 1 else 0
  | 0, α, β => by
      have hsub : α = β := Subsingleton.elim α β
      simp only [hsub, ↓reduceIte, simplexBasisFun_zero, mul_one, setIntegral_const, smul_eq_mul,
        volume_real_refSimplex_zero]
  | d + 1, α, β => by
      have hcont : Continuous (fun u ↦ simplexBasisFun (d + 1) α u *
          simplexBasisFun (d + 1) β u) :=
        (continuous_of_mem_polySubspace
          (simplexBasisFun_mem_polySubspace (p := multiDeg α) le_rfl)).mul
          (continuous_of_mem_polySubspace
            (simplexBasisFun_mem_polySubspace (p := multiDeg β) le_rfl))
      rw [setIntegral_refSimplex_succ d hcont]
      set α' := α ∘ Fin.castSucc
      set β' := β ∘ Fin.castSucc
      set sα := multiDeg α'
      set sβ := multiDeg β'
      set kα := α (Fin.last d)
      set kβ := β (Fin.last d)
      have hinner : ∀ t : ℝ,
          ∫ v in (FiniteElement.refSimplex d).closedInterior,
            simplexBasisFun (d + 1) α (snocVec ((1 - t) • v) t) *
              simplexBasisFun (d + 1) β (snocVec ((1 - t) • v) t) =
          ((1 - t) ^ sα * (1 - t) ^ sβ *
            (unitJacobiPoly (2 * sα + d) kα).eval t *
            (unitJacobiPoly (2 * sβ + d) kβ).eval t) *
          (if α' = β' then 1 else 0) := fun t ↦ by
        have hrew : ∀ v : EuclideanSpace ℝ (Fin d),
            simplexBasisFun (d + 1) α (snocVec ((1 - t) • v) t) *
              simplexBasisFun (d + 1) β (snocVec ((1 - t) • v) t) =
            ((1 - t) ^ sα * (1 - t) ^ sβ *
              (unitJacobiPoly (2 * sα + d) kα).eval t *
              (unitJacobiPoly (2 * sβ + d) kβ).eval t) *
            (simplexBasisFun d α' v * simplexBasisFun d β' v) := fun v ↦ by
          rw [simplexBasisFun_snocVec_smul, simplexBasisFun_snocVec_smul]
          ring
        simp_rw [hrew, integral_const_mul, integral_simplexBasisFun_mul d α' β']
      simp_rw [hinner]
      by_cases h' : α' = β'
      · have hs : sα = sβ := congrArg multiDeg h'
        have hiff : α = β ↔ kα = kβ := by
          constructor
          · intro h; exact congrFun h (Fin.last d)
          · intro hk
            ext i
            refine Fin.lastCases hk (fun m ↦ congrFun h' m) i
        simp only [h', ↓reduceIte, mul_one, hiff]
        rw [← hs]
        have hrew2 : ∀ t : ℝ,
            (1 - t) ^ d * ((1 - t) ^ sα * (1 - t) ^ sα *
              (unitJacobiPoly (2 * sα + d) kα).eval t *
              (unitJacobiPoly (2 * sα + d) kβ).eval t) =
            (1 - t) ^ (2 * sα + d) *
              (unitJacobiPoly (2 * sα + d) kα).eval t *
              (unitJacobiPoly (2 * sα + d) kβ).eval t := fun t ↦ by
          have hpow : (1 - t) ^ (2 * sα + d) = (1 - t) ^ d * ((1 - t) ^ sα * (1 - t) ^ sα) := by
            rw [two_mul, pow_add, pow_add]; ring
          rw [hpow]; ring
        simp_rw [hrew2]
        exact integral_unitJacobiPoly_mul (2 * sα + d) kα kβ
      · have hne : α ≠ β := fun h ↦ h' (congrArg (· ∘ Fin.castSucc) h)
        simp only [h', ↓reduceIte, mul_zero, integral_zero, hne]

end PKDBasis

/-! ### Spanning, Parseval, projection, and reference simplex inverse trace bound -/

section RefSimplexBound

/-- Finite set of multi-indices `α : Fin d → ℕ` with `multiDeg α ≤ p`. -/
def multiIndexSet (d p : ℕ) : Finset (Fin d → ℕ) :=
  MvPolynomial.principalLatticeFinset d p

theorem multiIndexSet_def (d p : ℕ) :
    multiIndexSet d p = MvPolynomial.principalLatticeFinset d p := by
  unfold multiIndexSet; rfl

@[simp]
theorem mem_multiIndexSet_iff {d p : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexSet d p ↔ multiDeg α ≤ p := by
  rw [multiIndexSet_def, MvPolynomial.mem_principalLatticeFinset_iff, multiDeg_def]

theorem card_multiIndexSet (d p : ℕ) : (multiIndexSet d p).card = (d + p).choose p := by
  rw [multiIndexSet_def, MvPolynomial.card_principalLatticeFinset]

/-- $L^2(\hat T)$-inner product coefficient of `f` against `simplexBasisFun d α`. -/
noncomputable def simplexBasisCoeff (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : Fin d → ℕ) : ℝ :=
  ∫ u in (FiniteElement.refSimplex d).closedInterior, f u * simplexBasisFun d α u

theorem simplexBasisCoeff_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ) :
    simplexBasisCoeff d f α =
      ∫ u in (FiniteElement.refSimplex d).closedInterior, f u * simplexBasisFun d α u := by
  unfold simplexBasisCoeff; rfl

private lemma integrableOn_finset_sum_aux {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : Set E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    IntegrableOn (fun u ↦ ∑ i ∈ s, f i u) K μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : Set E} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    ∫ u in K, ∑ i ∈ s, f i u ∂μ = ∑ i ∈ s, ∫ u in K, f i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : IntegrableOn (f a) K μ := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, IntegrableOn (f i) K μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum_int : IntegrableOn (fun u ↦ ∑ i ∈ s, f i u) K μ :=
        integrableOn_finset_sum_aux s f hs_int
      simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hsum_int, ih hs_int]

private lemma continuous_finset_sum_aux {ι E : Type*} [TopologicalSpace E] (s : Finset ι)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact continuous_const
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_mul_simplexBasisFun {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) (β : Fin d → ℕ) :
    ∫ u in (FiniteElement.refSimplex d).closedInterior,
      (∑ α ∈ s, c α • simplexBasisFun d α) u * simplexBasisFun d β u =
      if β ∈ s then c β else 0 := by
  have hrew : ∀ u : EuclideanSpace ℝ (Fin d),
      (∑ α ∈ s, c α • simplexBasisFun d α) u * simplexBasisFun d β u =
      ∑ α ∈ s, c α * (simplexBasisFun d α u * simplexBasisFun d β u) := fun u ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  simp_rw [hrew]
  rw [setIntegral_finset_sum_aux]
  · simp_rw [integral_const_mul, integral_simplexBasisFun_mul]
    simp [Finset.sum_ite_eq']
  · intro α _
    have hcont : Continuous (fun u ↦ c α * (simplexBasisFun d α u * simplexBasisFun d β u)) :=
      continuous_const.mul
        ((continuous_of_mem_polySubspace
          (simplexBasisFun_mem_polySubspace (p := multiDeg α) le_rfl)).mul
          (continuous_of_mem_polySubspace
            (simplexBasisFun_mem_polySubspace (p := multiDeg β) le_rfl)))
    exact hcont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior _)

private lemma integral_sum_sq_simplexBasisFun {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ∫ u in (FiniteElement.refSimplex d).closedInterior,
      ((∑ α ∈ s, c α • simplexBasisFun d α) u) ^ 2 = ∑ α ∈ s, (c α) ^ 2 := by
  have hrew : ∀ u : EuclideanSpace ℝ (Fin d),
      ((∑ α ∈ s, c α • simplexBasisFun d α) u) ^ 2 =
      ∑ α ∈ s, c α * ((∑ β ∈ s, c β • simplexBasisFun d β) u * simplexBasisFun d α u) := fun u ↦ by
    rw [sq, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hrew]
  rw [setIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_const_mul, integral_sum_mul_simplexBasisFun]
    simp [hα, sq]
  · intro α _
    have hsum_cont : Continuous (∑ β ∈ s, c β • simplexBasisFun d β) :=
      continuous_finset_sum_aux s (fun β ↦ c β • simplexBasisFun d β) fun β _ ↦
        continuous_const.smul
          (continuous_of_mem_polySubspace
            (simplexBasisFun_mem_polySubspace (p := multiDeg β) le_rfl))
    have hcont : Continuous (fun u ↦
        c α * ((∑ β ∈ s, c β • simplexBasisFun d β) u * simplexBasisFun d α u)) :=
      continuous_const.mul (hsum_cont.mul
        (continuous_of_mem_polySubspace
          (simplexBasisFun_mem_polySubspace (p := multiDeg α) le_rfl)))
    exact hcont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior _)

/-- Expansion of any `f ∈ polySubspace d p` in the orthonormal PKD/Dubiner basis. -/
theorem eq_sum_simplexBasisFun {d p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ polySubspace d p) :
    f = ∑ α ∈ multiIndexSet d p, simplexBasisCoeff d f α • simplexBasisFun d α := by
  have : Nonempty (multiIndexSet d p) := ⟨⟨0, by simp⟩⟩
  let v : multiIndexSet d p → polySubspace d p :=
    fun α ↦ ⟨simplexBasisFun d α.1, simplexBasisFun_mem_polySubspace (mem_multiIndexSet_iff.mp α.2)⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have hval : (∑ β : multiIndexSet d p, c β • simplexBasisFun d β.1) = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [v] using h0
    let c' : (Fin d → ℕ) → ℝ := fun β ↦ if hβ : β ∈ multiIndexSet d p then c ⟨β, hβ⟩ else 0
    have hsum_eq : ∑ β ∈ multiIndexSet d p, c' β • simplexBasisFun d β = 0 := by
      rw [← hval, ← Finset.sum_attach (multiIndexSet d p)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [c', β.2, ↓reduceDIte]
    have hint := integral_sum_mul_simplexBasisFun (multiIndexSet d p) c' α.1
    rw [hsum_eq] at hint
    simp only [Pi.zero_apply, zero_mul, integral_zero, α.2, ↓reduceIte, c', dite_true] at hint
    exact hint.symm
  have hcard : Fintype.card (multiIndexSet d p) = Module.finrank ℝ (polySubspace d p) := by
    rw [Fintype.card_coe, card_multiIndexSet, polySubspace_ofNat, Module.finrank_polyFunSubmodule,
      finrank_euclideanSpace_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hrepr : (⟨f, hf⟩ : polySubspace d p) =
      ∑ α : multiIndexSet d p, b.repr ⟨f, hf⟩ α • v α := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr ⟨f, hf⟩).symm
  let c : (Fin d → ℕ) → ℝ := fun α ↦
    if hα : α ∈ multiIndexSet d p then b.repr ⟨f, hf⟩ ⟨α, hα⟩ else 0
  have hf_sum : f = ∑ α ∈ multiIndexSet d p, c α • simplexBasisFun d α := by
    have h0 := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, SetLike.val_smul, v] at h0
    conv_lhs => rw [h0]
    rw [← Finset.sum_attach (multiIndexSet d p)]
    refine Finset.sum_congr rfl fun α _ ↦ by simp only [c, α.2, ↓reduceDIte]
  have hcoeff : ∀ β ∈ multiIndexSet d p, simplexBasisCoeff d f β = c β := fun β hβ ↦ by
    rw [simplexBasisCoeff_def, hf_sum, integral_sum_mul_simplexBasisFun]
    simp [hβ]
  conv_lhs => rw [hf_sum]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [hcoeff α hα]

/-- Parseval's identity on `FiniteElement.refSimplex d` for `f ∈ polySubspace d p`. -/
theorem parseval_refSimplex {d p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ polySubspace d p) :
    ∫ u in (FiniteElement.refSimplex d).closedInterior, (f u) ^ 2 =
      ∑ α ∈ multiIndexSet d p, (simplexBasisCoeff d f α) ^ 2 := by
  conv_lhs => rw [eq_sum_simplexBasisFun hf]
  exact integral_sum_sq_simplexBasisFun (multiIndexSet d p) (simplexBasisCoeff d f)

/-- Orthogonal projection residual on `FiniteElement.refSimplex d` in the PKD/Dubiner basis. -/
theorem l2ProjSimplex_refSimplex_sub_eq {d : ℕ} [NeZero d] (p : ℕ) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ξ - l2ProjSimplex (FiniteElement.refSimplex d) n ξ =
      ∑ α ∈ (multiIndexSet d p).filter (fun α ↦ n < (multiDeg α : ℤ)),
        simplexBasisCoeff d ξ α • simplexBasisFun d α := by
  have hξ_sum := eq_sum_simplexBasisFun hξ
  let sLow : Finset (Fin d → ℕ) := (multiIndexSet d p).filter (fun α ↦ (multiDeg α : ℤ) ≤ n)
  let sHigh : Finset (Fin d → ℕ) := (multiIndexSet d p).filter (fun α ↦ n < (multiDeg α : ℤ))
  have hpart : ∑ α ∈ multiIndexSet d p, simplexBasisCoeff d ξ α • simplexBasisFun d α =
      (∑ α ∈ sLow, simplexBasisCoeff d ξ α • simplexBasisFun d α) +
      (∑ α ∈ sHigh, simplexBasisCoeff d ξ α • simplexBasisFun d α) := by
    have hcompl : sHigh = (multiIndexSet d p).filter (fun α ↦ ¬((multiDeg α : ℤ) ≤ n)) := by
      ext α; simp [sHigh, not_le]
    rw [hcompl]
    exact (Finset.sum_filter_add_sum_filter_not (multiIndexSet d p)
      (fun α ↦ (multiDeg α : ℤ) ≤ n) _).symm
  let π : EuclideanSpace ℝ (Fin d) → ℝ :=
    ∑ α ∈ sLow, simplexBasisCoeff d ξ α • simplexBasisFun d α
  have hπ_mem : π ∈ polySubspace d n := by
    by_cases hn0 : 0 ≤ n
    · have hsub : ∀ α ∈ sLow, simplexBasisFun d α ∈ polySubspace d n := fun α hα ↦ by
        simp only [polySubspace_def, hn0, ↓reduceIte]
        have hle : multiDeg α ≤ n.toNat := by
          have h1 : (multiDeg α : ℤ) ≤ n := (Finset.mem_filter.mp hα).2
          omega
        have hmem := simplexBasisFun_mem_polySubspace (p := n.toNat) hle
        rwa [polySubspace_ofNat] at hmem
      exact Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ (hsub α hα)
    · have hempty : sLow = ∅ := by
        ext α
        simp only [sLow, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
        intro _; omega
      simp [π, hempty]
  have hsub_eq : ξ - π = ∑ α ∈ sHigh, simplexBasisCoeff d ξ α • simplexBasisFun d α := by
    conv_lhs => rw [hξ_sum, hpart]
    exact add_sub_cancel_left _ _
  have hπ_eq : π = l2ProjSimplex (FiniteElement.refSimplex d) n ξ := by
    refine eq_l2ProjSimplex_of_ortho (FiniteElement.refSimplex d) n
      (continuous_of_mem_polySubspace hξ).continuousOn hπ_mem fun q hq ↦ ?_
    by_cases hn0 : 0 ≤ n
    · have hq' : q ∈ polySubspace d n.toNat := by
        simp only [polySubspace_def, hn0, ↓reduceIte] at hq
        rwa [polySubspace_ofNat]
      rw [eq_sum_simplexBasisFun hq']
      have hrew : ∀ u : EuclideanSpace ℝ (Fin d),
          (ξ u - π u) * (∑ β ∈ multiIndexSet d n.toNat,
            simplexBasisCoeff d q β • simplexBasisFun d β) u =
          ∑ β ∈ multiIndexSet d n.toNat,
            simplexBasisCoeff d q β * ((ξ - π) u * simplexBasisFun d β u) := fun u ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.sub_apply]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
      simp_rw [hrew]
      rw [setIntegral_finset_sum_aux]
      · refine Finset.sum_eq_zero fun β hβ ↦ ?_
        rw [integral_const_mul, hsub_eq, integral_sum_mul_simplexBasisFun]
        have hnot : β ∉ sHigh := by
          simp only [sHigh, Finset.mem_filter, not_and, not_lt]
          intro _
          have h1 : multiDeg β ≤ n.toNat := mem_multiIndexSet_iff.mp hβ
          omega
        simp [hnot]
      · intro β _
        have hcont : Continuous (fun u ↦
            simplexBasisCoeff d q β * ((ξ - π) u * simplexBasisFun d β u)) :=
          continuous_const.mul
            (((continuous_of_mem_polySubspace hξ).sub (continuous_of_mem_polySubspace hπ_mem)).mul
              (continuous_of_mem_polySubspace
                (simplexBasisFun_mem_polySubspace (p := multiDeg β) le_rfl)))
        exact hcont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior _)
    · have hq0 : q = 0 := by
        rw [polySubspace_of_neg d (not_le.mp hn0), Submodule.mem_bot] at hq
        exact hq
      simp [hq0]
  rw [← hπ_eq, hsub_eq]

private lemma contDiff_one_of_mem_polySubspace {d : ℕ} {n : ℤ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ polySubspace d n) :
    ContDiff ℝ 1 f :=
  ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
    (mem_polyFunSubmodule_of_mem_polySubspace hf)).contDiff).of_le le_top

/-- Sharp inverse trace inequality on the standard reference $d$-simplex `refSimplex d` for the
face opposite vertex `Fin.last d`. -/
theorem refSimplex_inverse_trace_inequality {d : ℕ} [NeZero d] (p : ℕ) {n : ℤ}
    (hn : -1 ≤ n) (hnp : n ≤ p) {ξ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hξ : ξ ∈ polySubspace d p) :
    ∫ x in FiniteElement.simplexFace (FiniteElement.refSimplex d) (Fin.last d),
      (ξ x - l2ProjSimplex (FiniteElement.refSimplex d) n ξ x) ^ 2 ∂μHE[d - 1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) *
        ∫ x in (FiniteElement.refSimplex d).closedInterior,
          (ξ x - l2ProjSimplex (FiniteElement.refSimplex d) n ξ x) ^ 2 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  set θ := ξ - l2ProjSimplex (FiniteElement.refSimplex (d' + 1)) n ξ
  have hθ_mem : θ ∈ polySubspace (d' + 1) p :=
    Submodule.sub_mem _ hξ (polySubspace_mono (d' + 1) hnp (l2ProjSimplex_mem _ _ _))
  have hθ_c1 : ContDiff ℝ 1 θ := contDiff_one_of_mem_polySubspace hθ_mem
  have hθ_eq : θ = ∑ α ∈ (multiIndexSet (d' + 1) p).filter (fun α ↦ n < (multiDeg α : ℤ)),
      simplexBasisCoeff (d' + 1) ξ α • simplexBasisFun (d' + 1) α :=
    l2ProjSimplex_refSimplex_sub_eq p n hξ
  set sHigh := (multiIndexSet (d' + 1) p).filter (fun α ↦ n < (multiDeg α : ℤ))
  set c := simplexBasisCoeff (d' + 1) ξ
  have hL2 : ∫ x in (FiniteElement.refSimplex (d' + 1)).closedInterior, (θ x) ^ 2 =
      ∑ α ∈ sHigh, (c α) ^ 2 := by
    conv_lhs => rw [hθ_eq]
    exact integral_sum_sq_simplexBasisFun sHigh c
  let K : (Fin d' → ℕ) → Finset ℕ := fun α' ↦
    (Finset.Icc 0 p).filter fun k ↦ n < ((multiDeg α' + k : ℕ) : ℤ) ∧ multiDeg α' + k ≤ p
  have hgroup : ∀ (g : (Fin (d' + 1) → ℕ) → ℝ),
      ∑ α ∈ sHigh, g α =
        ∑ α' ∈ multiIndexSet d' p, ∑ k ∈ K α', g (Fin.snoc α' k) := fun g ↦ by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun α ↦ ⟨α ∘ Fin.castSucc, α (Fin.last d')⟩)
      (fun q ↦ Fin.snoc q.1 q.2)
      ?_ ?_ ?_ ?_ ?_
    · intro α hα
      simp only [sHigh, Finset.mem_filter, mem_multiIndexSet_iff, multiDeg_succ] at hα
      simp only [Finset.mem_sigma, mem_multiIndexSet_iff, K, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨by omega, ⟨Nat.zero_le _, by omega⟩, hα.2, hα.1⟩
    · intro q hq
      simp only [Finset.mem_sigma, mem_multiIndexSet_iff, K, Finset.mem_filter, Finset.mem_Icc]
        at hq
      simp only [sHigh, Finset.mem_filter, mem_multiIndexSet_iff, multiDeg_snoc]
      exact ⟨hq.2.2.2, hq.2.2.1⟩
    · intro α _
      ext i
      refine Fin.lastCases (by simp) (fun m ↦ by simp) i
    · intro q _
      ext
      · simp
      · simp
    · intro α _
      congr 1
      ext i
      refine Fin.lastCases (by simp) (fun m ↦ by simp) i
  let coeffFace : (Fin d' → ℕ) → ℝ := fun α' ↦
    ∑ k ∈ K α', c (Fin.snoc α' k) *
      ((-1 : ℝ) ^ k * Real.sqrt ((2 * (multiDeg α' + k) + (d' + 1) : ℕ) : ℝ))
  have hface_fun : (fun v : EuclideanSpace ℝ (Fin d') ↦ θ (snocVec v 0)) =
      ∑ α' ∈ multiIndexSet d' p, coeffFace α' • simplexBasisFun d' α' := by
    funext v
    rw [hθ_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hgroup]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    dsimp only [coeffFace]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [simplexBasisFun_snocVec_zero, Fin.snoc_last, multiDeg_snoc]
    have hcomp : Fin.snoc α' k ∘ Fin.castSucc = α' := by ext m; simp
    rw [hcomp]
    ring
  have hface_int :
      ∫ x in FiniteElement.simplexFace (FiniteElement.refSimplex (d' + 1)) (Fin.last (d' + 1)),
        (θ x) ^ 2 ∂μHE[d'] = ∑ α' ∈ multiIndexSet d' p, (coeffFace α') ^ 2 := by
    rw [setIntegral_simplexFace_refSimplex_last_sq d' hθ_c1]
    have hsq : ∀ v : EuclideanSpace ℝ (Fin d'),
        (θ (snocVec v 0)) ^ 2 = ((∑ α' ∈ multiIndexSet d' p,
          coeffFace α' • simplexBasisFun d' α') v) ^ 2 := fun v ↦ by
      rw [← hface_fun]
    simp_rw [hsq]
    exact integral_sum_sq_simplexBasisFun (multiIndexSet d' p) coeffFace
  have hblock : ∀ α' ∈ multiIndexSet d' p,
      (coeffFace α') ^ 2 ≤
        ((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ)) *
          ∑ k ∈ K α', (c (Fin.snoc α' k)) ^ 2 := fun α' _ ↦ by
    let w : ℕ → ℝ := fun k ↦
      (-1 : ℝ) ^ k * Real.sqrt ((2 * (multiDeg α' + k) + (d' + 1) : ℕ) : ℝ)
    have hcs : (coeffFace α') ^ 2 ≤
        (∑ k ∈ K α', (w k) ^ 2) * (∑ k ∈ K α', (c (Fin.snoc α' k)) ^ 2) := by
      have h1 := rankOne_quadForm_le (K α') w (fun k ↦ c (Fin.snoc α' k))
      rwa [rankOne_quadForm_eq_sq] at h1
    have hw_sq : ∀ k : ℕ,
        (w k) ^ 2 = 2 * ((multiDeg α' + k : ℕ) : ℝ) + ((d' + 1 : ℕ) : ℝ) := by
      intro k
      dsimp only [w]
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; ring
    have hw_sum_le : ∑ k ∈ K α', (w k) ^ 2 ≤
        ((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ)) := by
      rw [← sum_linear_weights (d' + 1) p hn hnp]
      simp_rw [hw_sq]
      have hinj : ∑ k ∈ K α', (2 * ((multiDeg α' + k : ℕ) : ℝ) + ((d' + 1 : ℕ) : ℝ)) =
          ∑ m ∈ (K α').image (fun k ↦ multiDeg α' + k), (2 * (m : ℝ) + ((d' + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        dsimp only at hab
        omega
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ by positivity)
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [Finset.mem_Icc]
      exact ⟨by omega, hk.2.2⟩
    exact hcs.trans (mul_le_mul_of_nonneg_right hw_sum_le
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
  change ∫ x in FiniteElement.simplexFace (FiniteElement.refSimplex (d' + 1)) (Fin.last (d' + 1)),
      (θ x) ^ 2 ∂μHE[d'] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ)) *
        ∫ x in (FiniteElement.refSimplex (d' + 1)).closedInterior, (θ x) ^ 2
  rw [hface_int, hL2, hgroup (fun α ↦ (c α) ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum hblock

end RefSimplexBound

/-! ### Affine transfer to arbitrary $d$-simplices and exact sharpness -/

section AffineTransfer

variable {d : ℕ}

/-- Exact affine face-integral transfer identity between any face `i` of a $d$-simplex `T` and
the last face of `FiniteElement.refSimplex d`. -/
theorem simplex_face_transfer_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    let T' := T.reindex (Equiv.swap i (Fin.last d))
    FiniteElement.simplexAltitude T i *
        ∫ x in FiniteElement.simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] =
      |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
        ∫ u in FiniteElement.simplexFace (FiniteElement.refSimplex d) (Fin.last d),
          (p (FiniteElement.simplexChart T' u)) ^ 2 ∂μHE[d - 1] := by
  intro T'
  let e := Equiv.swap i (Fin.last d)
  have he_symm : e.symm (Fin.last d) = i := by
    apply e.injective
    simp [e]
  have hface_eq : FiniteElement.simplexFace T' (Fin.last d) = FiniteElement.simplexFace T i := by
    rw [simplexFace_reindex, he_symm]
  have halt_eq : FiniteElement.simplexAltitude T' (Fin.last d) =
      FiniteElement.simplexAltitude T i := by
    rw [simplexAltitude_reindex, he_symm]
  rw [← halt_eq, ← hface_eq,
    FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq T' (Fin.last d) hp,
    FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T']
  let A : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (FiniteElement.simplexChart T').toContinuousAffineEquiv.toContinuousAffineMap
  have hA : (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      FiniteElement.simplexChart T' := rfl
  have hA_c1 : ContDiff ℝ 1 (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    have hlin : (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun x ↦ A.contLinear x + A 0 := by
      funext x
      have h1 := A.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
      simpa [vadd_eq_add, add_comm] using h1
    rw [hlin]
    exact A.contLinear.contDiff.add contDiff_const
  let q : EuclideanSpace ℝ (Fin d) → ℝ := p ∘ FiniteElement.simplexChart T'
  have hq : ContDiff ℝ 1 q := hp.comp hA_c1
  have hq_trace := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq
    (FiniteElement.refSimplex d) (Fin.last d) hq
  rw [simplexAltitude_refSimplex_last, one_mul] at hq_trace
  have hq_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      p (FiniteElement.simplexChart T' u) = q u := fun _ ↦ rfl
  simp_rw [hq_eq]
  rw [hq_trace]
  congr 1
  refine setIntegral_congr_fun (FiniteElement.isClosed_closedInterior _).measurableSet fun u _ ↦ ?_
  have hdp : HasFDerivAt p (fderiv ℝ p (A u)) (A u) :=
    (hp.differentiable one_ne_zero (A u)).hasFDerivAt
  have hdq : HasFDerivAt q ((fderiv ℝ p (A u)).comp A.contLinear) u :=
    hdp.comp u A.hasFDerivAt
  have hlin_sub : A.contLinear (u - (FiniteElement.refSimplex d).points (Fin.last d)) =
      FiniteElement.simplexChart T' u - T'.points (Fin.last d) := by
    have h1 := A.map_vadd ((FiniteElement.refSimplex d).points (Fin.last d))
      (u - (FiniteElement.refSimplex d).points (Fin.last d))
    have h2 : (u - (FiniteElement.refSimplex d).points (Fin.last d)) +ᵥ
        (FiniteElement.refSimplex d).points (Fin.last d) = u := by
      simp [vadd_eq_add]
    rw [h2, vadd_eq_add, hA, FiniteElement.simplexChart_apply_vertex] at h1
    exact eq_sub_of_add_eq h1.symm
  rw [hdq.fderiv, ContinuousLinearMap.comp_apply, hlin_sub]
  rfl

/-- **Main Theorem (Theorem 1.1 / Section 4 of `Inverse_estimate.tex`)**:
Sharp inverse trace inequality for polynomials orthogonal to lower-order subspaces on an arbitrary
$d$-simplex `T` (`d ≥ 1`) and any $(d - 1)$-dimensional face `F = T.faceOpposite i`. -/
theorem simplex_inverse_trace_inequality [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ∫ x in FiniteElement.simplexFace T i, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d *
        ((T.faceOpposite i).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  let T' := T.reindex (Equiv.swap i (Fin.last d))
  let θ : EuclideanSpace ℝ (Fin d) → ℝ := ξ - l2ProjSimplex T n ξ
  have hθ_mem : θ ∈ polySubspace d p :=
    Submodule.sub_mem _ hξ (polySubspace_mono d hnp (l2ProjSimplex_mem T n ξ))
  have hθ_c1 : ContDiff ℝ 1 θ := contDiff_one_of_mem_polySubspace hθ_mem
  let ξ_hat : EuclideanSpace ℝ (Fin d) → ℝ := ξ ∘ FiniteElement.simplexChart T'
  have hξ_hat : ξ_hat ∈ polySubspace d p := by
    rw [polySubspace_ofNat] at hξ ⊢
    exact (FiniteElement.comp_simplexChart_mem_polyFunSubmodule T').mpr hξ
  have hproj_comp : ∀ u : EuclideanSpace ℝ (Fin d),
      θ (FiniteElement.simplexChart T' u) =
        ξ_hat u - l2ProjSimplex (FiniteElement.refSimplex d) n ξ_hat u := fun u ↦ by
    have hre := l2ProjSimplex_reindex T (Equiv.swap i (Fin.last d)) n
      (continuous_of_mem_polySubspace hξ).continuousOn
    have hcomp := l2ProjSimplex_comp_simplexChart T' n
      (continuous_of_mem_polySubspace hξ).continuousOn
    have h1 := congrFun hcomp u
    have h2 := congrFun hre (FiniteElement.simplexChart T' u)
    dsimp only [θ, ξ_hat, Pi.sub_apply, Function.comp] at h1 h2 ⊢
    rw [← h2, h1]
  have htrans : FiniteElement.simplexAltitude T i *
      ∫ x in FiniteElement.simplexFace T i, (θ x) ^ 2 ∂μHE[d - 1] =
      |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
        ∫ u in FiniteElement.simplexFace (FiniteElement.refSimplex d) (Fin.last d),
          (θ (FiniteElement.simplexChart T' u)) ^ 2 ∂μHE[d - 1] :=
    simplex_face_transfer_eq T i hθ_c1
  simp_rw [hproj_comp] at htrans
  have href := refSimplex_inverse_trace_inequality p hn hnp hξ_hat
  have hdet_nn : 0 ≤ |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| :=
    abs_nonneg _
  have hmul_le : FiniteElement.simplexAltitude T i *
      ∫ x in FiniteElement.simplexFace T i, (θ x) ^ 2 ∂μHE[d - 1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) *
        ∫ x in T.closedInterior, (θ x) ^ 2 := by
    rw [htrans]
    calc |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
          ∫ u in FiniteElement.simplexFace (FiniteElement.refSimplex d) (Fin.last d),
            (ξ_hat u - l2ProjSimplex (FiniteElement.refSimplex d) n ξ_hat u) ^ 2 ∂μHE[d - 1]
        ≤ |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
          (((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) *
            ∫ u in (FiniteElement.refSimplex d).closedInterior,
              (ξ_hat u - l2ProjSimplex (FiniteElement.refSimplex d) n ξ_hat u) ^ 2) :=
          mul_le_mul_of_nonneg_left href hdet_nn
      _ = ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) *
          (|LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
            ∫ u in (FiniteElement.refSimplex d).closedInterior,
              (θ (FiniteElement.simplexChart T' u)) ^ 2) := by
          simp_rw [hproj_comp]; ring
      _ = ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) *
          ∫ x in T.closedInterior, (θ x) ^ 2 := by
          rw [← FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T'
            (fun x ↦ (θ x) ^ 2), T.closedInterior_reindex]
  have halt_pos : 0 < FiniteElement.simplexAltitude T i := FiniteElement.simplexAltitude_pos T i
  have hle' : ∫ x in FiniteElement.simplexFace T i, (θ x) ^ 2 ∂μHE[d - 1] ≤
      (FiniteElement.simplexAltitude T i)⁻¹ *
        (((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) * ∫ x in T.closedInterior, (θ x) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr halt_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ halt_pos.ne', one_mul] at h1
  rw [inv_simplexAltitude_eq T i] at hle'
  refine hle'.trans_eq ?_
  dsimp only [θ, Pi.sub_apply]
  ring

/-- **Exact sharpness of `simplex_inverse_trace_inequality`**:
For every dimension `d ≥ 1`, every $d$-simplex `T`, every face `i`, and every `-1 ≤ n < p`, there
exists `ξ ∈ polySubspace d p` with strictly positive residual norm attaining equality. -/
theorem simplex_inverse_trace_sharp [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n < p) :
    ∃ ξ ∈ polySubspace d p,
      0 < ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∧
      ∫ x in FiniteElement.simplexFace T i, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] =
        ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d *
          ((T.faceOpposite i).volume / T.volume) *
          ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let T' := T.reindex (Equiv.swap i (Fin.last (d' + 1)))
  let snocZero : ℕ → (Fin (d' + 1) → ℕ) := fun k ↦ Fin.snoc (α := fun _ ↦ ℕ) 0 k
  let idxFinset : Finset (Fin (d' + 1) → ℕ) := (Finset.Icc (n + 1).toNat p).image snocZero
  let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * Real.sqrt ((2 * k + (d' + 1) : ℕ) : ℝ)
  let coeff : (Fin (d' + 1) → ℕ) → ℝ := fun α ↦ w (α (Fin.last d'))
  let ξ_hat : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ :=
    ∑ α ∈ idxFinset, coeff α • simplexBasisFun (d' + 1) α
  have hsnoc_inj : Function.Injective snocZero := by
    intro a b hab
    have := congrFun hab (Fin.last d')
    simpa [snocZero] using this
  have hξ_hat_mem : ξ_hat ∈ polySubspace (d' + 1) p := by
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ ?_
    rcases Finset.mem_image.mp hα with ⟨k, hk, rfl⟩
    refine simplexBasisFun_mem_polySubspace ?_
    dsimp only [snocZero]
    rw [multiDeg_snoc, multiDeg_zero, zero_add]
    exact (Finset.mem_Icc.mp hk).2
  have hproj_hat_zero : l2ProjSimplex (FiniteElement.refSimplex (d' + 1)) n ξ_hat = 0 := by
    refine (eq_l2ProjSimplex_of_ortho (FiniteElement.refSimplex (d' + 1)) n
      (continuous_of_mem_polySubspace hξ_hat_mem).continuousOn (Submodule.zero_mem _)
      fun q hq ↦ ?_).symm
    by_cases hn0 : 0 ≤ n
    · have hq' : q ∈ polySubspace (d' + 1) n.toNat := by
        simp only [polySubspace_def, hn0, ↓reduceIte] at hq
        rwa [polySubspace_ofNat]
      rw [eq_sum_simplexBasisFun hq']
      have hrew : ∀ u : EuclideanSpace ℝ (Fin (d' + 1)),
          (ξ_hat u - (0 : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ) u) *
            (∑ β ∈ multiIndexSet (d' + 1) n.toNat,
              simplexBasisCoeff (d' + 1) q β • simplexBasisFun (d' + 1) β) u =
          ∑ β ∈ multiIndexSet (d' + 1) n.toNat,
            simplexBasisCoeff (d' + 1) q β * (ξ_hat u * simplexBasisFun (d' + 1) β u) := fun u ↦ by
        simp only [Pi.zero_apply, sub_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
      simp_rw [hrew]
      rw [setIntegral_finset_sum_aux]
      · refine Finset.sum_eq_zero fun β hβ ↦ ?_
        rw [integral_const_mul, integral_sum_mul_simplexBasisFun]
        have hnot : β ∉ idxFinset := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
          have hk1 : (n + 1).toNat ≤ k := (Finset.mem_Icc.mp hk).1
          have hβ1 : multiDeg (snocZero k) ≤ n.toNat := mem_multiIndexSet_iff.mp hβ
          dsimp only [snocZero] at hβ1
          rw [multiDeg_snoc, multiDeg_zero, zero_add] at hβ1
          omega
        simp [hnot]
      · intro β _
        have hcont : Continuous (fun u ↦
            simplexBasisCoeff (d' + 1) q β * (ξ_hat u * simplexBasisFun (d' + 1) β u)) :=
          continuous_const.mul ((continuous_of_mem_polySubspace hξ_hat_mem).mul
            (continuous_of_mem_polySubspace
              (simplexBasisFun_mem_polySubspace (p := multiDeg β) le_rfl)))
        exact hcont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior _)
    · have hq0 : q = 0 := by
        rw [polySubspace_of_neg (d' + 1) (not_le.mp hn0), Submodule.mem_bot] at hq
        exact hq
      simp [hq0]
  have hw_sq : ∀ k : ℕ, (w k) ^ 2 = 2 * (k : ℝ) + ((d' + 1 : ℕ) : ℝ) := fun k ↦ by
    dsimp only [w]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have hL2_hat : ∫ u in (FiniteElement.refSimplex (d' + 1)).closedInterior, (ξ_hat u) ^ 2 =
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ)) := by
    rw [integral_sum_sq_simplexBasisFun idxFinset coeff,
      Finset.sum_image (fun a _ b _ h ↦ hsnoc_inj h)]
    simp only [coeff, snocZero, Fin.snoc_last]
    simp_rw [hw_sq]
    exact sum_linear_weights (d' + 1) p hn hnp.le
  have hface_hat :
      ∫ u in FiniteElement.simplexFace (FiniteElement.refSimplex (d' + 1)) (Fin.last (d' + 1)),
        (ξ_hat u) ^ 2 ∂μHE[d'] =
      (((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ))) ^ 2 := by
    rw [setIntegral_simplexFace_refSimplex_last_sq d' (contDiff_one_of_mem_polySubspace hξ_hat_mem)]
    have hval : ∀ v : EuclideanSpace ℝ (Fin d'),
        ξ_hat (snocVec v 0) =
          (((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ))) *
            simplexBasisFun d' 0 v := fun v ↦ by
      simp only [ξ_hat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_image (fun a _ b _ h ↦ hsnoc_inj h)]
      rw [← sum_linear_weights (d' + 1) p hn hnp.le, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [snocZero, coeff]
      rw [simplexBasisFun_snocVec_zero, Fin.snoc_last, multiDeg_snoc, multiDeg_zero, zero_add]
      have hcomp : Fin.snoc (α := fun _ ↦ ℕ) (0 : Fin d' → ℕ) k ∘ Fin.castSucc = 0 := by
        ext m; simp
      rw [hcomp, ← mul_assoc, ← sq, hw_sq k]
    simp_rw [hval, mul_pow, integral_const_mul]
    have hnorm0 : ∫ v in (FiniteElement.refSimplex d').closedInterior,
        (simplexBasisFun d' 0 v) ^ 2 = 1 := by
      simp_rw [sq]
      simpa using integral_simplexBasisFun_mul d' 0 0
    rw [hnorm0, mul_one]
  let ξ : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ := ξ_hat ∘ (FiniteElement.simplexChart T').symm
  have hξ_comp : ξ ∘ FiniteElement.simplexChart T' = ξ_hat := by
    ext u; simp [ξ]
  have hξ_mem : ξ ∈ polySubspace (d' + 1) p := by
    rw [polySubspace_ofNat] at hξ_hat_mem ⊢
    rw [← FiniteElement.comp_simplexChart_mem_polyFunSubmodule T', hξ_comp]
    exact hξ_hat_mem
  have hproj_zero : l2ProjSimplex T n ξ = 0 := by
    have hre := l2ProjSimplex_reindex T (Equiv.swap i (Fin.last (d' + 1))) n
      (continuous_of_mem_polySubspace hξ_mem).continuousOn
    have hcomp := l2ProjSimplex_comp_simplexChart T' n
      (continuous_of_mem_polySubspace hξ_mem).continuousOn
    rw [hre, hξ_comp, hproj_hat_zero] at hcomp
    ext x
    have h1 := congrFun hcomp ((FiniteElement.simplexChart T').symm x)
    simpa [Function.comp] using h1
  refine ⟨ξ, hξ_mem, ?_, ?_⟩
  · simp only [hproj_zero, Pi.zero_apply, sub_zero]
    rw [← T.closedInterior_reindex (Equiv.swap i (Fin.last (d' + 1))),
      FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T']
    have hrew : ∀ u : EuclideanSpace ℝ (Fin (d' + 1)),
        (ξ (FiniteElement.simplexChart T' u)) ^ 2 = (ξ_hat u) ^ 2 := fun u ↦ by
      rw [← Function.comp_apply (f := ξ), hξ_comp]
    simp_rw [hrew, hL2_hat]
    have h1 : (0 : ℝ) < (p : ℝ) - n := by
      have : (n : ℝ) < (p : ℝ) := Int.cast_lt.mpr hnp
      linarith
    have h2 : (0 : ℝ) < (p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ) := by
      have hn' : (-1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hp' : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hd' : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
      linarith
    exact mul_pos (FiniteElement.abs_det_simplexChart_pos T') (mul_pos h1 h2)
  · simp only [hproj_zero, Pi.zero_apply, sub_zero]
    have htrans : FiniteElement.simplexAltitude T i *
        ∫ x in FiniteElement.simplexFace T i, (ξ x) ^ 2 ∂μHE[d'] =
        |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
          ∫ u in FiniteElement.simplexFace (FiniteElement.refSimplex (d' + 1)) (Fin.last (d' + 1)),
            (ξ (FiniteElement.simplexChart T' u)) ^ 2 ∂μHE[d'] :=
      simplex_face_transfer_eq T i (contDiff_one_of_mem_polySubspace hξ_mem)
    have hrew : ∀ u : EuclideanSpace ℝ (Fin (d' + 1)),
        (ξ (FiniteElement.simplexChart T' u)) ^ 2 = (ξ_hat u) ^ 2 := fun u ↦ by
      rw [← Function.comp_apply (f := ξ), hξ_comp]
    simp_rw [hrew] at htrans
    rw [hface_hat] at htrans
    have hvol : ∫ x in T.closedInterior, (ξ x) ^ 2 =
        |LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
          (((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ))) := by
      rw [← T.closedInterior_reindex (Equiv.swap i (Fin.last (d' + 1))),
        FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T']
      simp_rw [hrew, hL2_hat]
    have halt_ne : FiniteElement.simplexAltitude T i ≠ 0 :=
      (FiniteElement.simplexAltitude_pos T i).ne'
    have hface_eq : ∫ x in FiniteElement.simplexFace T i, (ξ x) ^ 2 ∂μHE[d'] =
        (FiniteElement.simplexAltitude T i)⁻¹ *
          (|LinearMap.det (FiniteElement.simplexChart T').linear.toLinearMap| *
            (((p : ℝ) - n) * ((p : ℝ) + n + 1 + ((d' + 1 : ℕ) : ℝ))) ^ 2) := by
      rw [← htrans, ← mul_assoc, inv_mul_cancel₀ halt_ne, one_mul]
    change ∫ x in FiniteElement.simplexFace T i, (ξ x) ^ 2 ∂μHE[d'] = _
    rw [hface_eq, hvol, inv_simplexAltitude_eq T i]
    ring

end AffineTransfer

end Papers.arxiv_2512_14570
