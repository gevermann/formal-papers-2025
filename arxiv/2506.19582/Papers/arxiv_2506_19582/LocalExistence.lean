module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2506_19582.BesselHolderOps
public import Papers.arxiv_2506_19582.PKSModel

import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution
import PaperLib.Analysis.ParabolicEllipticSchauder.CauchyProblem.Forward
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Estimate
import TauCeti.Analysis.PDE.Parabolic.Holder.Weight.Solvability

/-!
# Local-in-Time Existence and Positive Maximal Existence Time for 2D PKS

Formalization of local-in-time existence of classical nonnegative decaying solutions
`IsPKSSolution α n₀ (ENNReal.ofReal T₁) n` (`exists_local_isPKSSolution`) and positivity of the
maximal existence time `0 < pksMaximalTime α n₀` (`pksMaximalTime_pos`) for the two-dimensional
parabolic–elliptic Patlak–Keller–Segel (PKS) equation `∂_t n = Δ n - ∇ · (n ∇(B_α * n))` with
parameter `α > 0` and smooth, compactly supported, nonnegative initial datum `n₀ : ℝ² → ℝ`, via the
Japanese-bracket weighted parabolic Hölder fixed-point theorem (`n = exp (-⟨x⟩) v`) and parabolic
maximum-principle nonnegativity, under standard Lean axioms.

## Main declarations

* `pointwiseDiv_gradient_eq_laplacian`: `pointwiseDiv (∇ φ) x = Δ φ x` for `C²` functions on `ℝ²`.
* `exists_local_isPKSSolution`: for every `α > 0` and smooth, compactly supported, nonnegative
  initial datum `n₀`, there exist `T₁ > 0` and `n` with
  `IsPKSSolution α n₀ (ENNReal.ofReal T₁) n`.
* `pksMaximalTime_pos`: positivity `0 < pksMaximalTime α n₀` of the maximal existence time.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Section 1.1 (`\label{PKSintro}`, `\label{ks}`): local existence of classical nonnegative
    decaying solutions (`exists_local_isPKSSolution`) and positivity of the maximal existence time
    `T* > 0` (`pksMaximalTime_pos`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

/-! ### Divergence-gradient identity and weighted Hölder coefficients -/

/-- For every `C²` scalar function `φ` on `ℝ²`, the pointwise divergence of its Euclidean gradient
equals its Laplacian: `pointwiseDiv (∇ φ) x = Δ φ x`. -/
theorem pointwiseDiv_gradient_eq_laplacian {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (gradient φ) x = Laplacian.laplacian φ x := by
  have hgrad_cont : ContDiff ℝ 1 (gradient φ) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact hφ.contDiffAt.gradient_right (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (gradient φ) x :=
    hgrad_cont.differentiable one_ne_zero x
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.PDE.pointwiseDiv_eq_sum hgrad_diff,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd_diff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ gradient φ w i) =
      fun w ↦ fderiv ℝ φ w (EuclideanSpace.single i 1) :=
    funext fun w ↦ TauCeti.PDE.gradient_apply_eq_fderiv_single i
  rw [hfun, EuclideanSpace.basisFun_apply]

private lemma norm_compSlabSpaceL_le {a b : ℝ}
    (f : TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ) :
    ‖TauCeti.HolderSpace.compSlabSpaceL (a := a) (b := b) f‖ ≤ ‖f‖ := by
  let L := TauCeti.HolderSpace.compLipschitzL (α := (1 / 2 : ℝ≥0)) (Y := ℝ) _
    (TauCeti.ParabolicSpaceTime.lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin 2))
      (a := a) (b := b))
  have heq : TauCeti.HolderSpace.compSlabSpaceL (a := a) (b := b) f = L f :=
    TauCeti.HolderSpace.ext fun p ↦ by simp [L]
  rw [heq]
  exact ((L.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (TauCeti.HolderSpace.norm_compLipschitzL_le_one _) (norm_nonneg f))).trans_eq (one_mul _)

private def weightedInitData {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀) :
    TauCeti.CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ :=
  TauCeti.PDE.ckHolderSpaceTwoHalfOfCompactSupport
    (fun x ↦ Real.exp (TauCeti.PDE.japaneseBracket x) * n₀ x)
    (TauCeti.PDE.contDiff_japaneseBracket.exp.mul hn₀_cd)
    hn₀_cs.mul_left

private lemma weightedInitData_apply {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀)
    (x : EuclideanSpace ℝ (Fin 2)) :
    weightedInitData hn₀_cd hn₀_cs x =
      Real.exp (TauCeti.PDE.japaneseBracket x) * n₀ x :=
  TauCeti.PDE.ckHolderSpaceTwoHalfOfCompactSupport_apply _ _ _ x

private def aId (T₁ : ℝ) (i j : Fin 2) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
  TauCeti.HolderSpace.const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

private lemma aId_lower (T₁ : ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ aId T₁ i j p).toQuadraticForm' ξ := by
  have hI : (Matrix.of fun i j ↦ aId T₁ i j p) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [aId]
  rw [hI, TauCeti.PDE.toQuadraticForm'_one, one_mul]

private lemma norm_aId_le (T₁ : ℝ) (i j : Fin 2) : ‖aId T₁ i j‖ ≤ 1 := by
  refine (TauCeti.HolderSpace.norm_const_le _).trans ?_
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma norm_weightedFirstCoeff_le (T₁ : ℝ)
    {dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ}
    (hdℓ : ∀ i, ‖dℓ i‖ ≤ 5) (i : Fin 2) :
    ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff
        (aId T₁) 0 dℓ i‖ ≤ 20 := by
  have heq : TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ i =
      ∑ j : Fin 2, (aId T₁ i j + aId T₁ j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j) := by
    ext p
    simp
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin 2,
        ‖(aId T₁ i j + aId T₁ j i) * TauCeti.HolderSpace.compSlabSpaceL (dℓ j)‖
      ≤ ∑ j : Fin 2, (1 + 1) * (5 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans ?_
        refine mul_le_mul ((norm_add_le _ _).trans (add_le_add (norm_aId_le T₁ i j)
          (norm_aId_le T₁ j i))) ((norm_compSlabSpaceL_le (dℓ j)).trans (hdℓ j))
          (norm_nonneg _) (by norm_num)
    _ = 20 := by norm_num

private lemma norm_weightedZerothCoeff_le (T₁ : ℝ)
    {dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ}
    {d2ℓ : Fin 2 → Fin 2 →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ}
    (hdℓ : ∀ i, ‖dℓ i‖ ≤ 5) (hd2ℓ : ∀ i j, ‖d2ℓ i j‖ ≤ 12) :
    ‖TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
        (aId T₁) 0 0 dℓ d2ℓ‖ ≤ 148 := by
  have heq : TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
        (aId T₁) 0 0 dℓ d2ℓ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        aId T₁ i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j) := by
    ext p
    simp
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 2, ‖∑ j : Fin 2,
        aId T₁ i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j)‖
      ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        ‖aId T₁ i j * TauCeti.HolderSpace.compSlabSpaceL (d2ℓ i j + dℓ i * dℓ j)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (1 : ℝ) * (12 + 5 * 5) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine (norm_mul_le _ _).trans (mul_le_mul (norm_aId_le T₁ i j) ?_ (norm_nonneg _)
          zero_le_one)
        refine (norm_compSlabSpaceL_le _).trans ((norm_add_le _ _).trans ?_)
        exact add_le_add (hd2ℓ i j) ((norm_mul_le _ _).trans (mul_le_mul (hdℓ i) (hdℓ j)
          (norm_nonneg _) (by norm_num)))
    _ = 148 := by norm_num

/-! ### Bilinear nonlinearity on parabolic Hölder slabs -/

private def sNorm {T₁ : ℝ} (ht : 0 < T₁)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) : ℝ :=
  ‖TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
    ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
      (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖

private lemma sNorm_nonneg {T₁ : ℝ} (ht : 0 < T₁)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    0 ≤ sNorm ht u :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma sNorm_le_mul {T₁ : ℝ} (ht : 0 < T₁)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    sNorm ht u ≤ 24 * ‖u‖ :=
  TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u

private def uVal {T₁ : ℝ} {ht : 0 < T₁}
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
  TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u

private def nHol {T₁ : ℝ} {ht : 0 < T₁}
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
  expNegBracketSlab * uVal u

private lemma norm_nHol_le {T₁ : ℝ} (ht : 0 < T₁)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    ‖nHol u‖ ≤ 2 * sNorm ht u := by
  have h1 : ‖uVal u‖ ≤ sNorm ht u := le_add_of_nonneg_right (norm_nonneg _)
  calc ‖expNegBracketSlab * uVal u‖
      ≤ ‖expNegBracketSlab (t₀ := 0) (t₁ := T₁)‖ * ‖uVal u‖ := norm_mul_le _ _
    _ ≤ 2 * sNorm ht u := mul_le_mul norm_expNegBracketSlab_le h1 (norm_nonneg _) (by norm_num)

private def pksBilinRhs {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (u₁ u₂ : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
  (∑ i : Fin 2,
    (partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁) *
      besselGradConvHolderL hα i (nHol u₂)) +
    uVal u₁ * (α • besselConvHolderL hα (nHol u₂) - nHol u₂)

private def pksWeightedRhs {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
  -pksBilinRhs ht hα dℓ v v

private lemma nHol_sub {T₁ : ℝ} {ht : 0 < T₁}
    (u v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    nHol (u - v) = nHol u - nHol v := by
  simp only [nHol, uVal, map_sub, mul_sub]

private lemma pksBilinRhs_sub_self {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (u v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    pksBilinRhs ht hα dℓ u u - pksBilinRhs ht hα dℓ v v =
      pksBilinRhs ht hα dℓ (u - v) u + pksBilinRhs ht hα dℓ v (u - v) := by
  ext p
  simp only [pksBilinRhs, uVal, nHol_sub, TauCeti.HolderSpace.sub_apply,
    TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.mul_apply,
    TauCeti.HolderSpace.smul_apply, map_sub, smul_eq_mul, Fin.sum_univ_two]
  ring

private noncomputable def pksBilinConst (α : ℝ) : ℝ :=
  24 * (∫ z : EuclideanSpace ℝ (Fin 2), ‖gradient (besselKernel2D α) z‖) + 4

private lemma pksBilinConst_pos (α : ℝ) : 0 < pksBilinConst α := by
  have hint : 0 ≤ ∫ z : EuclideanSpace ℝ (Fin 2), ‖gradient (besselKernel2D α) z‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  dsimp only [pksBilinConst]
  linarith

private lemma norm_pksBilinRhs_le {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    {dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ}
    (hdℓ : ∀ i, ‖dℓ i‖ ≤ 5)
    (u₁ u₂ : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    ‖pksBilinRhs ht hα dℓ u₁ u₂‖ ≤ pksBilinConst α * sNorm ht u₁ * sNorm ht u₂ := by
  set I : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2), ‖gradient (besselKernel2D α) z‖
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hs₁ := sNorm_nonneg ht u₁
  have hs₂ := sNorm_nonneg ht u₂
  have hfac₁ : ∀ i : Fin 2,
      ‖partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁‖ ≤
        6 * sNorm ht u₁ := fun i ↦ by
    have hpd : ‖partialDerivHolderL ht i u₁‖ ≤ sNorm ht u₁ :=
      (norm_partialDerivHolderL_apply_le ht i u₁).trans (le_add_of_nonneg_left (norm_nonneg _))
    have hdl : ‖TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁‖ ≤ 5 * ‖uVal u₁‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_compSlabSpaceL_le (dℓ i)).trans (hdℓ i)) (norm_nonneg _))
    have huv : ‖uVal u₁‖ ≤ sNorm ht u₁ := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁‖
        ≤ ‖partialDerivHolderL ht i u₁‖ +
            ‖TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁‖ := norm_add_le _ _
      _ ≤ sNorm ht u₁ + 5 * sNorm ht u₁ := by linarith
      _ = 6 * sNorm ht u₁ := by ring
  have hgrad : ∀ i : Fin 2, ‖besselGradConvHolderL (t₀ := 0) (t₁ := T₁) hα i (nHol u₂)‖ ≤
      2 * I * sNorm ht u₂ := fun i ↦ by
    calc ‖besselGradConvHolderL (t₀ := 0) (t₁ := T₁) hα i (nHol u₂)‖
        ≤ I * ‖nHol u₂‖ := norm_besselGradConvHolderL_apply_le hα i (nHol u₂)
      _ ≤ I * (2 * sNorm ht u₂) := mul_le_mul_of_nonneg_left (norm_nHol_le ht u₂) hI
      _ = 2 * I * sNorm ht u₂ := by ring
  have hterm1 : ‖∑ i : Fin 2,
      (partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁) *
        besselGradConvHolderL hα i (nHol u₂)‖ ≤ 24 * I * sNorm ht u₁ * sNorm ht u₂ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin 2,
          ‖(partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁) *
            besselGradConvHolderL hα i (nHol u₂)‖
        ≤ ∑ _i : Fin 2, (6 * sNorm ht u₁) * (2 * I * sNorm ht u₂) := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_mul_le _ _).trans ?_
          exact mul_le_mul (hfac₁ i) (hgrad i) (norm_nonneg _) (by positivity)
      _ = 24 * I * sNorm ht u₁ * sNorm ht u₂ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hconv : ‖α • besselConvHolderL (t₀ := 0) (t₁ := T₁) hα (nHol u₂) - nHol u₂‖ ≤
      4 * sNorm ht u₂ := by
    have ha_le : ‖α • besselConvHolderL (t₀ := 0) (t₁ := T₁) hα (nHol u₂)‖ ≤ ‖nHol u₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      calc α * ‖besselConvHolderL (t₀ := 0) (t₁ := T₁) hα (nHol u₂)‖
          ≤ α * (α⁻¹ * ‖nHol u₂‖) :=
            mul_le_mul_of_nonneg_left (norm_besselConvHolderL_apply_le hα _) hα.le
        _ = ‖nHol u₂‖ := by field_simp [hα.ne']
    calc ‖α • besselConvHolderL (t₀ := 0) (t₁ := T₁) hα (nHol u₂) - nHol u₂‖
        ≤ ‖α • besselConvHolderL (t₀ := 0) (t₁ := T₁) hα (nHol u₂)‖ + ‖nHol u₂‖ :=
          norm_sub_le _ _
      _ ≤ ‖nHol u₂‖ + ‖nHol u₂‖ := add_le_add ha_le le_rfl
      _ = 2 * ‖nHol u₂‖ := by ring
      _ ≤ 2 * (2 * sNorm ht u₂) := by linarith [norm_nHol_le ht u₂]
      _ = 4 * sNorm ht u₂ := by ring
  have hterm2 : ‖uVal u₁ * (α • besselConvHolderL hα (nHol u₂) - nHol u₂)‖ ≤
      4 * sNorm ht u₁ * sNorm ht u₂ := by
    have huv : ‖uVal u₁‖ ≤ sNorm ht u₁ := le_add_of_nonneg_right (norm_nonneg _)
    calc ‖uVal u₁ * (α • besselConvHolderL hα (nHol u₂) - nHol u₂)‖
        ≤ ‖uVal u₁‖ * ‖α • besselConvHolderL hα (nHol u₂) - nHol u₂‖ := norm_mul_le _ _
      _ ≤ sNorm ht u₁ * (4 * sNorm ht u₂) :=
          mul_le_mul huv hconv (norm_nonneg _) hs₁
      _ = 4 * sNorm ht u₁ * sNorm ht u₂ := by ring
  calc ‖pksBilinRhs ht hα dℓ u₁ u₂‖
      ≤ ‖∑ i : Fin 2,
          (partialDerivHolderL ht i u₁ + TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal u₁) *
            besselGradConvHolderL hα i (nHol u₂)‖ +
          ‖uVal u₁ * (α • besselConvHolderL hα (nHol u₂) - nHol u₂)‖ := norm_add_le _ _
    _ ≤ 24 * I * sNorm ht u₁ * sNorm ht u₂ + 4 * sNorm ht u₁ * sNorm ht u₂ :=
        add_le_add hterm1 hterm2
    _ = pksBilinConst α * sNorm ht u₁ * sNorm ht u₂ := by dsimp only [pksBilinConst]; ring

/-! ### Fixed-point existence and maximum-principle nonnegativity -/

private lemma nonneg_of_weighted_fixed_point {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀)
    (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (d2ℓ : Fin 2 → Fin 2 →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    {v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht}
    (hpde : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
          (aId T₁) 0 0 dℓ d2ℓ) v =
      pksWeightedRhs ht hα dℓ v)
    (htrace : v.spatialTrace ⟨0, left_mem_Icc.mpr ht.le⟩ = weightedInitData hn₀_cd hn₀_cs)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) :
    0 ≤ v p := by
  let b_w := TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ
  let c_w :=
    TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff (aId T₁) 0 0 dℓ d2ℓ
  let b_eff : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
    fun i ↦ b_w i - besselGradConvHolderL hα i (nHol v)
  let c_eff : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ :=
    c_w - (∑ i : Fin 2,
        TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * besselGradConvHolderL hα i (nHol v)) -
      α • besselConvHolderL hα (nHol v) + nHol v
  have hP_zero : ∀ q,
      TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁) b_eff c_eff (-v) q = 0 := fun q ↦ by
    have hq := congrArg (fun f ↦ f q) hpde
    rw [pksWeightedRhs, TauCeti.HolderSpace.neg_apply] at hq
    have hsum : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁) b_w c_w v q +
        pksBilinRhs ht hα dℓ v v q = 0 := by linarith
    have heq : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁) b_eff c_eff v q =
        TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
          (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁) b_w c_w v q +
          pksBilinRhs ht hα dℓ v v q := by
      simp only [TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply,
        pksBilinRhs, b_eff, c_eff, uVal, TauCeti.HolderSpace.add_apply,
        TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.mul_apply,
        TauCeti.HolderSpace.smul_apply, TauCeti.HolderSpace.compSlabSpaceL_apply,
        partialDerivHolderL_apply, TauCeti.ParabolicC2HolderSpace.valueHolderL_apply,
        smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [map_neg, TauCeti.HolderSpace.neg_apply, heq, hsum, neg_zero]
  have hle :=
    TauCeti.ParabolicC2HolderSpace.le_exp_mul_mul_add_mul_of_euclideanParabolicOperatorL_le
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    (fun q ξ ↦ (mul_nonneg zero_le_one (sq_nonneg _)).trans (aId_lower T₁ q ξ))
    (fun q ↦ (le_abs_self _).trans (TauCeti.HolderSpace.norm_apply_le c_eff q))
    (norm_nonneg c_eff) le_rfl le_rfl (-v)
    (fun q ↦ (hP_zero q).le)
    (fun x ↦ by
      rw [TauCeti.ParabolicC2HolderSpace.neg_apply,
        ← TauCeti.ParabolicC2HolderSpace.spatialTrace_apply v ⟨0, left_mem_Icc.mpr ht.le⟩ x,
        htrace, weightedInitData_apply]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (hn₀_nn x)))
    p
  rw [TauCeti.ParabolicC2HolderSpace.neg_apply] at hle
  linarith

private lemma exists_weighted_fixed_point {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀) :
    ∃ (T₁ : ℝ) (ht : 0 < T₁)
      (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
      (d2ℓ : Fin 2 → Fin 2 →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
      (v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht),
      (∀ i x, fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z) x
          (EuclideanSpace.single i 1) = dℓ i x) ∧
      (∀ i j x, fderiv ℝ (fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x) ∧
      TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
          (aId T₁) 0 0 dℓ d2ℓ) v =
        pksWeightedRhs ht hα dℓ v ∧
      v.spatialTrace ⟨0, left_mem_Icc.mpr ht.le⟩ = weightedInitData hn₀_cd hn₀_cs ∧
      ∀ p, 0 ≤ v p := by
  obtain ⟨dℓ, d2ℓ, hdℓ_eq, hd2ℓ_eq, hdℓ_norm, hd2ℓ_norm⟩ :=
    TauCeti.PDE.exists_holderSpace_derivs_neg_mul_japaneseBracket_sub (d := 2) (1 : ℝ) 0
  have hdℓ_fn : ∀ i x,
      fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z) x (EuclideanSpace.single i 1) =
        dℓ i x := fun i x ↦ by
    simpa only [neg_mul, one_mul, sub_zero] using hdℓ_eq i x
  have hd2ℓ_fn : ∀ i j x,
      fderiv ℝ (fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x := fun i j x ↦ by
    simpa only [neg_mul, one_mul, sub_zero] using hd2ℓ_eq i j x
  have hdℓ_5 : ∀ i, ‖dℓ i‖ ≤ 5 := fun i ↦ by simpa using hdℓ_norm i
  have hd2ℓ_12 : ∀ i j, ‖d2ℓ i j‖ ≤ 12 := fun i j ↦ by simpa using hd2ℓ_norm i j
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨C_par, hC_par_pos, hC_par⟩ :=
    TauCeti.ParabolicC2HolderSpace.exists_norm_euclideanCauchyDataCLE_symm_le_of_norm_le
      (ι := Fin 2) hα0 hα1 zero_lt_one (M_coeff := 200) (T_max := 1) (by norm_num) zero_le_one
  have hCB_nn : 0 ≤ pksBilinConst α := (pksBilinConst_pos α).le
  let g_w := weightedInitData hn₀_cd hn₀_cs
  let M₀ : ℝ := pksBilinConst α * (24 * C_par * ‖g_w‖) ^ 2
  have hM₀ : 0 ≤ M₀ := mul_nonneg hCB_nn (sq_nonneg _)
  let R : ℝ := 2 * C_par * M₀ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let M_sol : ℝ := C_par * ‖g_w‖ + R
  have hM_sol : 0 ≤ M_sol := by dsimp only [M_sol]; positivity
  let η : ℝ := (96 * C_par * pksBilinConst α * M_sol + 1)⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ, hδ_mem, hδ_interp⟩ :=
    exists_delta_norm_valueHolderL_add_norm_spatialFDerivHolderL_le hη
  have ht : 0 < δ := hδ_mem.1
  have hδ1 : δ - 0 ≤ 1 := by simpa using hδ_mem.2
  let b_w := TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId δ) 0 dℓ
  let c_w :=
    TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff (aId δ) 0 0 dℓ d2ℓ
  let Φ_w := TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE ht hα0 hα1
    (aId δ) b_w c_w zero_lt_one (aId_lower δ)
  have hΦ_bound : ∀ f g, ‖Φ_w.symm (f, g)‖ ≤ C_par * (‖f‖ + ‖g‖) := by
    dsimp only [Φ_w]
    exact (hC_par ht hδ1 (aId δ) b_w c_w (aId_lower δ)
      (fun i j ↦ (norm_aId_le δ i j).trans (by norm_num))
      (fun i ↦ (norm_weightedFirstCoeff_le δ hdℓ_5 i).trans (by norm_num))
      ((norm_weightedZerothCoeff_le δ hdℓ_5 hd2ℓ_12).trans (by norm_num))).1
  let v₀ := Φ_w.symm (0, g_w)
  have hv₀_trace : v₀.spatialTrace ⟨0, left_mem_Icc.mpr ht.le⟩ = g_w :=
    ((TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_eq_iff ht
      hα0 hα1 (aId δ) b_w c_w zero_lt_one (aId_lower δ) 0 g_w v₀).mp rfl).2
  have hv₀_norm : ‖v₀‖ ≤ C_par * ‖g_w‖ := by
    dsimp only [v₀]
    simpa only [norm_zero, zero_add] using hΦ_bound 0 g_w
  have hrhs_v₀ : ‖pksWeightedRhs ht hα dℓ v₀‖ ≤ M₀ := by
    rw [pksWeightedRhs, norm_neg]
    have hs : sNorm ht v₀ ≤ 24 * C_par * ‖g_w‖ :=
      (sNorm_le_mul ht v₀).trans (by nlinarith)
    calc ‖pksBilinRhs ht hα dℓ v₀ v₀‖
        ≤ pksBilinConst α * sNorm ht v₀ * sNorm ht v₀ := norm_pksBilinRhs_le ht hα hdℓ_5 v₀ v₀
      _ ≤ pksBilinConst α * (24 * C_par * ‖g_w‖) * (24 * C_par * ‖g_w‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs hCB_nn) hs
            (sNorm_nonneg ht v₀) (by positivity)
      _ = M₀ := by dsimp only [M₀]; ring
  let B : Set (TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :=
    {v | ‖v - v₀‖ ≤ R ∧ v.spatialTrace ⟨0, left_mem_Icc.mpr ht.le⟩ = g_w}
  have hv₀_mem : v₀ ∈ B := ⟨by simpa using hR.le, hv₀_trace⟩
  have hB_eq : B = Metric.closedBall v₀ R ∩
      (TauCeti.ParabolicC2HolderSpace.spatialTraceL ⟨0, left_mem_Icc.mpr ht.le⟩) ⁻¹' {g_w} := by
    ext u
    simp only [B, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, mem_preimage,
      mem_singleton_iff, TauCeti.ParabolicC2HolderSpace.spatialTraceL_apply, mem_ofPred_eq]
  have hB_closed : IsClosed B := by
    rw [hB_eq]
    exact Metric.isClosed_closedBall.inter
      (isClosed_singleton.preimage (TauCeti.ParabolicC2HolderSpace.spatialTraceL _).continuous)
  have hdiff_sNorm : ∀ u ∈ B, ∀ v ∈ B, sNorm ht (u - v) ≤ η * ‖u - v‖ := fun u hu v hv ↦ by
    apply hδ_interp ht (by simp) (u - v)
    intro x
    rw [← TauCeti.ParabolicC2HolderSpace.spatialTrace_apply (u - v) _ x,
      TauCeti.ParabolicC2HolderSpace.spatialTrace_sub, hu.2, hv.2, sub_self]
    simp
  have hnorm_add : ∀ a b : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin 2)) ℝ ht, ‖a + b‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
    simp only [TauCeti.ParabolicC2HolderSpace.norm_eq, map_add]
    have h0 := norm_add_le (TauCeti.ParabolicC2HolderSpace.valueL a)
      (TauCeti.ParabolicC2HolderSpace.valueL b)
    have h1 := norm_add_le (TauCeti.ParabolicC2HolderSpace.spatialFDerivL a)
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL b)
    have h2 := norm_add_le (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL a)
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL b)
    have h3 := norm_add_le (TauCeti.ParabolicC2HolderSpace.timeDerivL a)
      (TauCeti.ParabolicC2HolderSpace.timeDerivL b)
    linarith
  have hnorm_sub_tri : ∀ a b c : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0)
      (EuclideanSpace ℝ (Fin 2)) ℝ ht, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
    simp only [TauCeti.ParabolicC2HolderSpace.norm_eq, map_sub]
    have h0 := norm_sub_le_norm_sub_add_norm_sub (TauCeti.ParabolicC2HolderSpace.valueL a)
      (TauCeti.ParabolicC2HolderSpace.valueL b) (TauCeti.ParabolicC2HolderSpace.valueL c)
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL a)
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL b)
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL c)
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL a)
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL b)
      (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL c)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (TauCeti.ParabolicC2HolderSpace.timeDerivL a)
      (TauCeti.ParabolicC2HolderSpace.timeDerivL b) (TauCeti.ParabolicC2HolderSpace.timeDerivL c)
    linarith
  have hnorm_in_B : ∀ u ∈ B, ‖u‖ ≤ M_sol := fun u hu ↦
    calc ‖u‖ = ‖(u - v₀) + v₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - v₀‖ + ‖v₀‖ := hnorm_add (u - v₀) v₀
      _ ≤ R + C_par * ‖g_w‖ := add_le_add hu.1 hv₀_norm
      _ = M_sol := by dsimp only [M_sol]; ring
  have hpair_dist : ∀ u ∈ B, ∀ v ∈ B,
      ‖Φ_w.symm (pksWeightedRhs ht hα dℓ u, g_w) -
        Φ_w.symm (pksWeightedRhs ht hα dℓ v, g_w)‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u hu v hv
    have heq_rhs : pksWeightedRhs ht hα dℓ u - pksWeightedRhs ht hα dℓ v =
        -(pksBilinRhs ht hα dℓ (u - v) u + pksBilinRhs ht hα dℓ v (u - v)) := by
      dsimp only [pksWeightedRhs]
      rw [neg_sub_neg, ← neg_sub (pksBilinRhs ht hα dℓ u u), pksBilinRhs_sub_self]
    have hsu : sNorm ht u ≤ 24 * M_sol := (sNorm_le_mul ht u).trans (by linarith [hnorm_in_B u hu])
    have hsv : sNorm ht v ≤ 24 * M_sol := (sNorm_le_mul ht v).trans (by linarith [hnorm_in_B v hv])
    have hdiff_s := hdiff_sNorm u hu v hv
    have hrhs_le : ‖pksWeightedRhs ht hα dℓ u - pksWeightedRhs ht hα dℓ v‖ ≤
        48 * pksBilinConst α * M_sol * η * ‖u - v‖ := by
      rw [heq_rhs, norm_neg]
      have h1 : ‖pksBilinRhs ht hα dℓ (u - v) u‖ ≤
          pksBilinConst α * (η * ‖u - v‖) * (24 * M_sol) :=
        (norm_pksBilinRhs_le ht hα hdℓ_5 (u - v) u).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hdiff_s hCB_nn)
          hsu (sNorm_nonneg ht u) (by positivity))
      have h2 : ‖pksBilinRhs ht hα dℓ v (u - v)‖ ≤
          pksBilinConst α * (24 * M_sol) * (η * ‖u - v‖) :=
        (norm_pksBilinRhs_le ht hα hdℓ_5 v (u - v)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hsv hCB_nn)
          hdiff_s (sNorm_nonneg ht (u - v)) (by positivity))
      exact (norm_add_le _ _).trans (by linarith)
    have hmap : Φ_w.symm (pksWeightedRhs ht hα dℓ u, g_w) -
          Φ_w.symm (pksWeightedRhs ht hα dℓ v, g_w) =
        Φ_w.symm (pksWeightedRhs ht hα dℓ u - pksWeightedRhs ht hα dℓ v, 0) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
    have hη_le : 48 * C_par * pksBilinConst α * M_sol * η ≤ 1 / 2 := by
      have hden : 0 < 96 * C_par * pksBilinConst α * M_sol + 1 := by positivity
      dsimp only [η]
      rw [← div_eq_mul_inv, div_le_iff₀ hden]
      nlinarith [mul_nonneg hC_par_pos.le (mul_nonneg (pksBilinConst_pos α).le hM_sol)]
    calc ‖Φ_w.symm (pksWeightedRhs ht hα dℓ u, g_w) -
          Φ_w.symm (pksWeightedRhs ht hα dℓ v, g_w)‖
        = ‖Φ_w.symm (pksWeightedRhs ht hα dℓ u - pksWeightedRhs ht hα dℓ v, 0)‖ := by rw [hmap]
      _ ≤ C_par * (‖pksWeightedRhs ht hα dℓ u - pksWeightedRhs ht hα dℓ v‖ + ‖(0 :
          TauCeti.CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)‖) :=
          hΦ_bound _ 0
      _ ≤ C_par * (48 * pksBilinConst α * M_sol * η * ‖u - v‖) := by
          rw [norm_zero, add_zero]
          exact mul_le_mul_of_nonneg_left hrhs_le hC_par_pos.le
      _ = (48 * C_par * pksBilinConst α * M_sol * η) * ‖u - v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hη_le (norm_nonneg _)
  let T_map : B → B := fun v ↦
    ⟨Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w), by
      refine ⟨?_, ?_⟩
      · have hdist0 : ‖Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w) -
            Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w)‖ ≤ (1 / 2 : ℝ) * ‖v.1 - v₀‖ :=
          hpair_dist v.1 v.2 v₀ hv₀_mem
        have hv₀_step : ‖Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w) - v₀‖ ≤ C_par * M₀ := by
          have hsub : Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w) - v₀ =
              Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, 0) := by
            dsimp only [v₀]
            rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
          rw [hsub]
          have hb := hΦ_bound (pksWeightedRhs ht hα dℓ v₀) 0
          rw [norm_zero, add_zero] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hrhs_v₀ hC_par_pos.le)
        calc ‖Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w) - v₀‖
            ≤ ‖Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w) -
                  Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w)‖ +
                ‖Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w) - v₀‖ :=
              hnorm_sub_tri
                (Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w))
                (Φ_w.symm (pksWeightedRhs ht hα dℓ v₀, g_w)) v₀
          _ ≤ (1 / 2 : ℝ) * ‖v.1 - v₀‖ + C_par * M₀ := add_le_add hdist0 hv₀_step
          _ ≤ (1 / 2 : ℝ) * R + C_par * M₀ := by linarith [v.2.1]
          _ ≤ R := by dsimp only [R]; linarith
      · exact ((TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_eq_iff ht hα0 hα1
          (aId δ) b_w c_w zero_lt_one (aId_lower δ)
          (pksWeightedRhs ht hα dℓ v.1) g_w _).mp rfl).2⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T_map :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ by
      have hval : ∀ w : B,
          (T_map w).1 = Φ_w.symm (pksWeightedRhs ht hα dℓ w.1, g_w) := fun _ ↦ rfl
      have h1 : dist (T_map u) (T_map v) =
          ‖Φ_w.symm (pksWeightedRhs ht hα dℓ u.1, g_w) -
            Φ_w.symm (pksWeightedRhs ht hα dℓ v.1, g_w)‖ := by
        simp only [Subtype.dist_eq, hval, dist_eq_norm]
      have h2 : dist u v = ‖u.1 - v.1‖ := by
        simp only [Subtype.dist_eq, dist_eq_norm]
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [h1, h2, hcoe]
      exact hpair_dist u.1 u.2 v.1 v.2⟩
  have : CompleteSpace B := hB_closed.completeSpace_coe
  have : Nonempty B := ⟨⟨v₀, hv₀_mem⟩⟩
  let v_fix : B := hT_contr.fixedPoint T_map
  have hv_fix : T_map v_fix = v_fix := hT_contr.fixedPoint_isFixedPt
  have hv_eq : Φ_w.symm (pksWeightedRhs ht hα dℓ v_fix.1, g_w) = v_fix.1 :=
    congrArg Subtype.val hv_fix
  obtain ⟨hpde, htrace⟩ := (TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataCLE_symm_eq_iff ht
    hα0 hα1 (aId δ) b_w c_w zero_lt_one (aId_lower δ)
    (pksWeightedRhs ht hα dℓ v_fix.1) g_w v_fix.1).mp hv_eq
  exact ⟨δ, ht, dℓ, d2ℓ, v_fix.1, hdℓ_fn, hd2ℓ_fn, hpde, htrace,
    nonneg_of_weighted_fixed_point ht hα hn₀_nn hn₀_cd hn₀_cs dℓ d2ℓ hpde htrace⟩

/-! ### Solution regularity, decay bounds, and PDE verification -/

private lemma norm_expNegBracket_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-TauCeti.PDE.japaneseBracket x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TauCeti.PDE.japaneseBracket_nonneg x))

private lemma weightedSlice_contDiff_and_bounds {T₁ : ℝ} (ht : 0 < T₁)
    (v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht)
    (τ : Set.Icc 0 T₁) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      Real.exp (-TauCeti.PDE.japaneseBracket x) *
        v (TauCeti.ParabolicSpaceTime.slabMk x τ)
    ContDiff ℝ 2 f ∧
    ∀ x,
      ‖f x‖ ≤ ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ *
          Real.exp (-TauCeti.PDE.japaneseBracket x) ∧
      ‖fderiv ℝ f x‖ ≤
          (‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
            ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) *
          Real.exp (-TauCeti.PDE.japaneseBracket x) ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤
          (‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
            2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
            3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) *
          Real.exp (-TauCeti.PDE.japaneseBracket x) := by
  intro f
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -TauCeti.PDE.japaneseBracket x
  have hℓ_cd : ContDiff ℝ 2 ℓ :=
    (TauCeti.PDE.contDiff_japaneseBracket.neg).of_le (by simp)
  have hcd : ContDiff ℝ 2 f :=
    ((hℓ_cd.exp).mul (TauCeti.ParabolicC2HolderSpace.contDiff_spatialSlice v τ))
  refine ⟨hcd, fun x ↦ ?_⟩
  have hval : ‖v (TauCeti.ParabolicSpaceTime.slabMk x τ)‖ ≤
      ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ :=
    (TauCeti.ParabolicC2HolderSpace.valueL v).norm_coe_le_norm _
  have hgrad : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
      (TauCeti.ParabolicSpaceTime.slabMk x τ)‖ ≤
      ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ :=
    (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v).norm_coe_le_norm _
  have hhess : ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
      (TauCeti.ParabolicSpaceTime.slabMk x τ)‖ ≤
      ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ :=
    TauCeti.HolderSpace.norm_apply_le _ _
  have hdℓ : ‖fderiv ℝ ℓ x‖ ≤ 1 := by
    have h : HasFDerivAt ℓ (-fderiv ℝ TauCeti.PDE.japaneseBracket x) x :=
      (TauCeti.PDE.contDiff_japaneseBracket.differentiable (by simp) x).hasFDerivAt.neg
    rw [h.fderiv, norm_neg]
    exact TauCeti.PDE.norm_fderiv_japaneseBracket_le x
  have hd2ℓ : ‖fderiv ℝ (fderiv ℝ ℓ) x‖ ≤ 2 := by
    have hfun : fderiv ℝ ℓ = fun y ↦ -fderiv ℝ TauCeti.PDE.japaneseBracket y :=
      funext fun y ↦
        ((TauCeti.PDE.contDiff_japaneseBracket.differentiable (by simp) y).hasFDerivAt.neg :
          HasFDerivAt ℓ (-fderiv ℝ TauCeti.PDE.japaneseBracket y) y).fderiv
    have hfd : fderiv ℝ (fderiv ℝ ℓ) x =
        -fderiv ℝ (fderiv ℝ TauCeti.PDE.japaneseBracket) x := by
      rw [hfun]
      exact (((TauCeti.PDE.contDiff_japaneseBracket.fderiv_right (m := 1)
        (by simp)).differentiable one_ne_zero x).hasFDerivAt.neg).fderiv
    rw [hfd]
    exact (norm_neg (fderiv ℝ (fderiv ℝ TauCeti.PDE.japaneseBracket) x)).trans_le
      (TauCeti.PDE.norm_fderiv_fderiv_japaneseBracket_le x)
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right hval (Real.exp_pos _).le
  · have hfd := (TauCeti.ParabolicC2HolderSpace.hasFDerivAt_exp_smul
      (hℓ_cd.differentiable two_ne_zero x) v τ).fderiv
    change fderiv ℝ f x = Real.exp (ℓ x) •
      (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v (TauCeti.ParabolicSpaceTime.slabMk x τ) +
        (fderiv ℝ ℓ x).smulRight (v (TauCeti.ParabolicSpaceTime.slabMk x τ))) at hfd
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hsr : ‖(fderiv ℝ ℓ x).smulRight (v (TauCeti.ParabolicSpaceTime.slabMk x τ))‖ ≤
        1 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hdℓ hval (norm_nonneg _) zero_le_one
    exact (norm_add_le _ _).trans (by linarith)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    have h2 := TauCeti.ParabolicC2HolderSpace.fderiv_fderiv_exp_smul_apply
      hℓ_cd v τ x h k
    change fderiv ℝ (fderiv ℝ f) x h k = Real.exp (ℓ x) • _ at h2
    rw [h2, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hA : ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
        (TauCeti.ParabolicSpaceTime.slabMk x τ) h k‖ ≤
        ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ * ‖h‖ * ‖k‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hhess (norm_nonneg _)) (norm_nonneg _))
    have hB : ‖fderiv ℝ ℓ x h • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
        (TauCeti.ParabolicSpaceTime.slabMk x τ) k‖ ≤
        ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖ * ‖k‖ := by
      rw [smul_eq_mul, norm_mul]
      have h1 : ‖fderiv ℝ ℓ x h‖ ≤ 1 * ‖h‖ :=
        ((fderiv ℝ ℓ x).le_opNorm h).trans (mul_le_mul_of_nonneg_right hdℓ (norm_nonneg h))
      have h2' : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) k‖ ≤
          ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖k‖ :=
        ((TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ)).le_opNorm k).trans
          (mul_le_mul_of_nonneg_right hgrad (norm_nonneg k))
      calc ‖fderiv ℝ ℓ x h‖ * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x τ) k‖
          ≤ (1 * ‖h‖) * (‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖k‖) :=
            mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
        _ = ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖ * ‖k‖ := by ring
    have hC : ‖fderiv ℝ ℓ x k • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
        (TauCeti.ParabolicSpaceTime.slabMk x τ) h‖ ≤
        ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖ * ‖k‖ := by
      rw [smul_eq_mul, norm_mul]
      have h1 : ‖fderiv ℝ ℓ x k‖ ≤ 1 * ‖k‖ :=
        ((fderiv ℝ ℓ x).le_opNorm k).trans (mul_le_mul_of_nonneg_right hdℓ (norm_nonneg k))
      have h2' : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h‖ ≤
          ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖ :=
        ((TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ)).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hgrad (norm_nonneg h))
      calc ‖fderiv ℝ ℓ x k‖ * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x τ) h‖
          ≤ (1 * ‖k‖) * (‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖) :=
            mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
        _ = ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ * ‖h‖ * ‖k‖ := by ring
    have hD : ‖(fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k) •
        v (TauCeti.ParabolicSpaceTime.slabMk x τ)‖ ≤
        3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ * ‖h‖ * ‖k‖ := by
      rw [smul_eq_mul, norm_mul]
      have h2d : ‖fderiv ℝ (fderiv ℝ ℓ) x h k‖ ≤ 2 * ‖h‖ * ‖k‖ :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd2ℓ (norm_nonneg _)) (norm_nonneg _))
      have h1d : ‖fderiv ℝ ℓ x h * fderiv ℝ ℓ x k‖ ≤ 1 * ‖h‖ * ‖k‖ := by
        rw [norm_mul]
        have hh := ((fderiv ℝ ℓ x).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right hdℓ (norm_nonneg _))
        have hk := ((fderiv ℝ ℓ x).le_opNorm k).trans
          (mul_le_mul_of_nonneg_right hdℓ (norm_nonneg _))
        calc ‖fderiv ℝ ℓ x h‖ * ‖fderiv ℝ ℓ x k‖
            ≤ (1 * ‖h‖) * (1 * ‖k‖) := mul_le_mul hh hk (norm_nonneg _) (by positivity)
          _ = 1 * ‖h‖ * ‖k‖ := by ring
      have hsum3 : ‖fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k‖ ≤
          3 * ‖h‖ * ‖k‖ :=
        (norm_add_le _ _).trans (by linarith)
      calc ‖fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k‖ *
            ‖v (TauCeti.ParabolicSpaceTime.slabMk x τ)‖
          ≤ (3 * ‖h‖ * ‖k‖) * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ :=
            mul_le_mul hsum3 hval (norm_nonneg _) (by positivity)
        _ = 3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ * ‖h‖ * ‖k‖ := by ring
    have hsum : ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h k +
        fderiv ℝ ℓ x h • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) k +
        fderiv ℝ ℓ x k • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h +
        (fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k) •
          v (TauCeti.ParabolicSpaceTime.slabMk x τ)‖ ≤
        (‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
          2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
          3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) * ‖h‖ * ‖k‖ := by
      have ht1 := norm_add_le
        (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h k +
          fderiv ℝ ℓ x h • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x τ) k +
          fderiv ℝ ℓ x k • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x τ) h)
        ((fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k) •
          v (TauCeti.ParabolicSpaceTime.slabMk x τ))
      have ht2 := norm_add_le
        (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h k +
          fderiv ℝ ℓ x h • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x τ) k)
        (fderiv ℝ ℓ x k • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h)
      have ht3 := norm_add_le
        (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) h k)
        (fderiv ℝ ℓ x h • TauCeti.ParabolicC2HolderSpace.spatialFDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) k)
      change _ ≤ _ at ht1 ht2 ht3
      linarith
    calc Real.exp (ℓ x) * ‖_‖
        ≤ Real.exp (ℓ x) *
            ((‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
              2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
              3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) * ‖h‖ * ‖k‖) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = (‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
            2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
            3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) *
            Real.exp (-TauCeti.PDE.japaneseBracket x) * ‖h‖ * ‖k‖ := by
          dsimp only [ℓ]; ring

private lemma hasDerivAt_weighted_solution {T₁ : ℝ} (ht : 0 < T₁) {α : ℝ} (hα : 0 < α)
    (dℓ : Fin 2 → TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (d2ℓ : Fin 2 → Fin 2 →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hdℓ : ∀ i x, fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z) x
        (EuclideanSpace.single i 1) = dℓ i x)
    (hd2ℓ : ∀ i j x, fderiv ℝ (fderiv ℝ (fun z ↦ -TauCeti.PDE.japaneseBracket z)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = d2ℓ i j x)
    (v : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht)
    (hpde : TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
          (aId T₁) 0 0 dℓ d2ℓ) v =
      pksWeightedRhs ht hα dℓ v)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T₁) (x : EuclideanSpace ℝ (Fin 2)) :
    let n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦
      Real.exp (-TauCeti.PDE.japaneseBracket y) *
        v (TauCeti.ParabolicSpaceTime.slabMk y (Set.projIcc 0 T₁ ht.le s))
    HasDerivAt (fun s ↦ n s x)
      (Real.exp (-TauCeti.PDE.japaneseBracket x) *
        TauCeti.ParabolicC2HolderSpace.timeDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ⟨ht0.le, htT.le⟩⟩)) t ∧
    HasDerivAt (fun s ↦ n s x)
      (Laplacian.laplacian (n t) x -
        TauCeti.PDE.pointwiseDiv (fun y ↦ n t y • gradient (besselConv α (n t)) y) x) t := by
  intro n
  let τ : Set.Icc 0 T₁ := ⟨t, ⟨ht0.le, htT.le⟩⟩
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -TauCeti.PDE.japaneseBracket y
  have hℓ_cd : ContDiff ℝ 2 ℓ := (TauCeti.PDE.contDiff_japaneseBracket.neg).of_le (by simp)
  have htime : HasDerivAt (fun s ↦ n s x)
      (Real.exp (ℓ x) *
        TauCeti.ParabolicC2HolderSpace.timeDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ)) t := by
    have hdw := TauCeti.ParabolicC2HolderSpace.hasDerivWithinAt_exp_smul (ℓ := ℓ) v x τ
    have hd := hdw.hasDerivAt (Icc_mem_nhds ht0 htT)
    simpa only [n, ℓ, TauCeti.ParabolicC2HolderSpace.timeExtension_def, smul_eq_mul] using hd
  refine ⟨htime, ?_⟩
  have hconj := TauCeti.ParabolicC2HolderSpace.exp_mul_euclideanParabolicOperatorL_eq
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hℓ_cd hdℓ hd2ℓ (a := aId T₁) (b := 0) (c := 0) v
    (u := fun y s ↦ n s y)
    (fun y s ↦ by simp only [n, ℓ, Set.projIcc_val]) x τ
  have hslice_eq : (fun y ↦ n (τ : ℝ) y) = n t := rfl
  have hderivWithin_eq : derivWithin (fun s ↦ n s x) (Icc 0 T₁) t =
      Real.exp (ℓ x) *
        TauCeti.ParabolicC2HolderSpace.timeDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
    rw [htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t τ.2)]
  have hlap_eq :
      (∑ i : Fin 2, ∑ j : Fin 2,
          aId T₁ i j (TauCeti.ParabolicSpaceTime.slabMk x τ) *
            fderiv ℝ (fderiv ℝ (n t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) =
        Laplacian.laplacian (n t) x := by
    have hcd_nt := (weightedSlice_contDiff_and_bounds ht v τ).1
    have hnt_eq : (fun y ↦ Real.exp (-TauCeti.PDE.japaneseBracket y) *
        v (TauCeti.ParabolicSpaceTime.slabMk y τ)) = n t := by
      ext y
      simp only [n, τ, Set.projIcc_of_mem ht.le τ.2]
    rw [hnt_eq] at hcd_nt
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (n t)) x :=
      (hcd_nt.fderiv_right (by norm_num)).differentiable one_ne_zero x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin 2) ℝ) hfd_diff]
    simp only [aId, TauCeti.HolderSpace.const_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply]
    have hev : (fun y ↦ fderiv ℝ (n t) y (EuclideanSpace.single i 1)) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ (n t)) := rfl
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x hfd_diff.hasFDerivAt
    rw [hev, hcomp.fderiv]
    rfl
  have hconj' : Real.exp (ℓ x) *
      TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) (aId T₁)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedFirstOrderCoeff (aId T₁) 0 dℓ)
        (TauCeti.ParabolicC2HolderSpace.euclideanWeightedZerothOrderCoeff
          (aId T₁) 0 0 dℓ d2ℓ) v (TauCeti.ParabolicSpaceTime.slabMk x τ) =
      Real.exp (ℓ x) *
        TauCeti.ParabolicC2HolderSpace.timeDerivL v
          (TauCeti.ParabolicSpaceTime.slabMk x τ) -
        Laplacian.laplacian (n t) x := by
    rw [hconj, hderivWithin_eq, hslice_eq, hlap_eq]
    simp only [TauCeti.HolderSpace.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hnt_cd_bds := weightedSlice_contDiff_and_bounds ht v τ
  have hnt_eq : (fun y ↦ Real.exp (-TauCeti.PDE.japaneseBracket y) *
      v (TauCeti.ParabolicSpaceTime.slabMk y τ)) = n t := by
    ext y
    simp only [n, τ, Set.projIcc_of_mem ht.le τ.2]
  rw [hnt_eq] at hnt_cd_bds
  obtain ⟨hnt_cd, hnt_bds⟩ := hnt_cd_bds
  let C : ℝ := ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
    2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
    3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖
  have hC0 : ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ ≤ C := by
    dsimp only [C]
    linarith [norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v),
      norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v),
      norm_nonneg (TauCeti.ParabolicC2HolderSpace.valueL v)]
  have hC1 : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
      ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ ≤ C := by
    dsimp only [C]
    linarith [norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v),
      norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v),
      norm_nonneg (TauCeti.ParabolicC2HolderSpace.valueL v)]
  have hnt_C : ∀ y, ‖n t y‖ ≤ C ∧ ‖fderiv ℝ (n t) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (n t)) y‖ ≤ C := fun y ↦ by
    obtain ⟨h0, h1, h2⟩ := hnt_bds y
    have hexp1 : Real.exp (-TauCeti.PDE.japaneseBracket y) ≤ 1 := norm_expNegBracket_le_one y
    have hexp0 : 0 ≤ Real.exp (-TauCeti.PDE.japaneseBracket y) := (Real.exp_pos _).le
    refine ⟨?_, ?_, ?_⟩
    · calc ‖n t y‖ ≤ ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ *
            Real.exp (-TauCeti.PDE.japaneseBracket y) := h0
        _ ≤ C * 1 := mul_le_mul hC0 hexp1 hexp0 (by positivity)
        _ = C := mul_one _
    · calc ‖fderiv ℝ (n t) y‖ ≤ (‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
            ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) *
            Real.exp (-TauCeti.PDE.japaneseBracket y) := h1
        _ ≤ C * 1 := mul_le_mul hC1 hexp1 hexp0 (by positivity)
        _ = C := mul_one _
    · calc ‖fderiv ℝ (fderiv ℝ (n t)) y‖ ≤ C * Real.exp (-TauCeti.PDE.japaneseBracket y) := h2
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = C := mul_one _
  have hnt_hol_eq : ∀ y, n t y = nHol v (TauCeti.ParabolicSpaceTime.slabMk y τ) := fun y ↦ by
    simp only [n, nHol, uVal, τ, Set.projIcc_of_mem ht.le τ.2, TauCeti.HolderSpace.mul_apply,
      expNegBracketSlab_apply, TauCeti.ParabolicSpaceTime.space_slabMk,
      TauCeti.ParabolicC2HolderSpace.valueHolderL_apply]
  have hnt_hol_fn : n t = fun y ↦ nHol v (TauCeti.ParabolicSpaceTime.slabMk y τ) :=
    funext hnt_hol_eq
  have hbc_cd : ContDiff ℝ 2 (besselConv α (n t)) :=
    contDiff_two_besselConv hα hnt_cd ⟨C, hnt_C⟩
  have hbc_grad_diff : DifferentiableAt ℝ (gradient (besselConv α (n t))) x := by
    have hcont : ContDiff ℝ 1 (gradient (besselConv α (n t))) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      exact hbc_cd.contDiffAt.gradient_right (by norm_num)
    exact hcont.differentiable one_ne_zero x
  have hdiv_exp : TauCeti.PDE.pointwiseDiv
      (fun y ↦ n t y • gradient (besselConv α (n t)) y) x =
      Real.exp (ℓ x) * pksBilinRhs ht hα dℓ v v (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
    rw [PaperLib.Analysis.ParabolicCauchyRegularity.pointwiseDiv_smul_apply
        (hnt_cd.differentiable two_ne_zero x) hbc_grad_diff,
      pointwiseDiv_gradient_eq_laplacian hbc_cd x]
    have hres := neg_laplacian_add_mul_besselConv hα hnt_cd
      (fun y ↦ (hnt_C y).1) (fun y ↦ (hnt_C y).2.1) (fun y ↦ (hnt_C y).2.2) x
    have hlap_bc : Laplacian.laplacian (besselConv α (n t)) x =
        α * besselConv α (n t) x - n t x := by linarith
    have hbc_pt : besselConv α (n t) x =
        besselConvHolderL hα (nHol v) (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
      rw [besselConvHolderL_apply_slabMk, ← hnt_hol_fn]
    have hgrad_bc : ∀ i : Fin 2, gradient (besselConv α (n t)) x i =
        besselGradConvHolderL hα i (nHol v) (TauCeti.ParabolicSpaceTime.slabMk x τ) := fun i ↦ by
      rw [gradient_besselConv_eq_besselGradConv hα (hnt_cd.of_le one_le_two)
        ⟨C, fun y ↦ ⟨(hnt_C y).1, (hnt_C y).2.1⟩⟩ x, besselGradConvHolderL_apply_slabMk,
        ← hnt_hol_fn]
    have hgrad_n : ∀ i : Fin 2, gradient (n t) x i =
        Real.exp (ℓ x) *
          (partialDerivHolderL ht i v (TauCeti.ParabolicSpaceTime.slabMk x τ) +
            TauCeti.HolderSpace.compSlabSpaceL (dℓ i)
              (TauCeti.ParabolicSpaceTime.slabMk x τ) *
              uVal v (TauCeti.ParabolicSpaceTime.slabMk x τ)) := fun i ↦ by
      rw [TauCeti.PDE.gradient_apply_eq_fderiv_single i]
      have hfd := (TauCeti.ParabolicC2HolderSpace.hasFDerivAt_exp_smul
        (hℓ_cd.differentiable two_ne_zero x) v τ).fderiv
      have heq_f : (fun y ↦ Real.exp (ℓ y) • v (TauCeti.ParabolicSpaceTime.slabMk y τ)) = n t := by
        ext y
        simp only [n, ℓ, τ, Set.projIcc_of_mem ht.le τ.2, smul_eq_mul]
      rw [heq_f] at hfd
      rw [hfd, _root_.smul_apply, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_eq_mul, hdℓ i x,
        partialDerivHolderL_apply, uVal, TauCeti.ParabolicC2HolderSpace.valueHolderL_apply,
        TauCeti.HolderSpace.compSlabSpaceL_apply, TauCeti.ParabolicSpaceTime.space_slabMk]
    have hinner : inner ℝ (gradient (n t) x) (gradient (besselConv α (n t)) x) =
        ∑ i : Fin 2, gradient (n t) x i * gradient (besselConv α (n t)) x i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact mul_comm _ _
    have hterm1 : inner ℝ (gradient (n t) x) (gradient (besselConv α (n t)) x) =
        Real.exp (ℓ x) *
          ∑ i : Fin 2,
            (((partialDerivHolderL ht i v +
                TauCeti.HolderSpace.compSlabSpaceL (dℓ i) * uVal v) *
              besselGradConvHolderL hα i (nHol v) :
                TauCeti.HolderSpace (1 / 2 : ℝ≥0)
                  (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) 0 T₁) ℝ)
              (TauCeti.ParabolicSpaceTime.slabMk x τ)) := by
      rw [hinner]
      simp_rw [hgrad_n, hgrad_bc, mul_assoc]
      rw [← Finset.mul_sum]
      simp only [TauCeti.HolderSpace.mul_apply, TauCeti.HolderSpace.add_apply]
    have hnt_x1 : n t x = Real.exp (ℓ x) * uVal v (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
      simp only [n, ℓ, τ, uVal, Set.projIcc_of_mem ht.le τ.2,
        TauCeti.ParabolicC2HolderSpace.valueHolderL_apply]
    have hnt_x2 : n t x = nHol v (TauCeti.ParabolicSpaceTime.slabMk x τ) := hnt_hol_eq x
    have hterm2 : n t x * Laplacian.laplacian (besselConv α (n t)) x =
        Real.exp (ℓ x) *
          (uVal v * (α • besselConvHolderL hα (nHol v) - nHol v))
            (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
      rw [hlap_bc, hbc_pt]
      calc n t x *
            (α * besselConvHolderL hα (nHol v) (TauCeti.ParabolicSpaceTime.slabMk x τ) - n t x)
          = (Real.exp (ℓ x) * uVal v (TauCeti.ParabolicSpaceTime.slabMk x τ)) *
              (α * besselConvHolderL hα (nHol v) (TauCeti.ParabolicSpaceTime.slabMk x τ) -
                nHol v (TauCeti.ParabolicSpaceTime.slabMk x τ)) := by
            rw [← hnt_x1, ← hnt_x2]
        _ = Real.exp (ℓ x) *
              (uVal v * (α • besselConvHolderL hα (nHol v) - nHol v))
                (TauCeti.ParabolicSpaceTime.slabMk x τ) := by
            simp only [TauCeti.HolderSpace.mul_apply, TauCeti.HolderSpace.sub_apply,
              TauCeti.HolderSpace.smul_apply, smul_eq_mul, mul_assoc]
    rw [hterm1, hterm2, ← mul_add]
    simp only [pksBilinRhs, TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.sum_apply]
  have hpde_pt := congrArg (fun f ↦ Real.exp (ℓ x) * f (TauCeti.ParabolicSpaceTime.slabMk x τ)) hpde
  rw [hconj', pksWeightedRhs, TauCeti.HolderSpace.neg_apply, mul_neg, ← hdiv_exp] at hpde_pt
  have hrhs_eq : Real.exp (ℓ x) *
      TauCeti.ParabolicC2HolderSpace.timeDerivL v
        (TauCeti.ParabolicSpaceTime.slabMk x τ) =
      Laplacian.laplacian (n t) x -
        TauCeti.PDE.pointwiseDiv (fun y ↦ n t y • gradient (besselConv α (n t)) y) x := by
    linarith
  simpa only [ℓ, hrhs_eq] using htime

/-! ### Local-in-time existence and positivity of maximal existence time -/

/-- **Local-in-time existence of classical PKS solutions**: for every `α > 0` and smooth,
compactly supported, nonnegative initial datum `n₀ : ℝ² → ℝ`, there exist `T₁ > 0` and a
classical nonnegative decaying solution `n` satisfying `IsPKSSolution α n₀ (ENNReal.ofReal T₁) n`.
-/
theorem exists_local_isPKSSolution {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∃ n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsPKSSolution α n₀ (ENNReal.ofReal T₁) n := by
  obtain ⟨T₁, ht, dℓ, d2ℓ, v, hdℓ, hd2ℓ, hpde, htrace, hv_nn⟩ :=
    exists_weighted_fixed_point hα hn₀_nn hn₀_cd hn₀_cs
  let n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    Real.exp (-TauCeti.PDE.japaneseBracket x) *
      v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ ht.le t))
  refine ⟨T₁, ht, n, ?_⟩
  have hdom_base : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
        Real.exp (-1 * TauCeti.PDE.japaneseBracket (x - 0))) :=
    TauCeti.PDE.integrable_japaneseBracket_rpow_mul_exp_neg 2 1 zero_lt_one 0
  have hexp_shift : ∀ x : EuclideanSpace ℝ (Fin 2),
      Real.exp (-TauCeti.PDE.japaneseBracket x) =
        Real.exp (-1 * TauCeti.PDE.japaneseBracket (x - 0)) := fun x ↦ by
    simp [neg_mul, one_mul, sub_zero]
  have h1sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      1 + ‖x‖ ^ 2 = TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) := fun x ↦ by
    rw [Real.rpow_two, TauCeti.PDE.japaneseBracket_sq]
  rw [isPKSSolution_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [n]
    rw [Set.projIcc_left,
      ← TauCeti.ParabolicC2HolderSpace.spatialTrace_apply v ⟨0, left_mem_Icc.mpr ht.le⟩ x,
      htrace, weightedInitData_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  · intro t _ _ x
    exact mul_nonneg (Real.exp_pos _).le (hv_nn _)
  · intro t ht0 htT
    have ht_lt : t < T₁ := (ENNReal.ofReal_lt_ofReal_iff ht).mp htT
    let τ : Set.Icc 0 T₁ := ⟨t, ⟨ht0.le, ht_lt.le⟩⟩
    have hslice := weightedSlice_contDiff_and_bounds ht v τ
    have hnt_eq : (fun x ↦ Real.exp (-TauCeti.PDE.japaneseBracket x) *
        v (TauCeti.ParabolicSpaceTime.slabMk x τ)) = n t := by
      ext x
      simp only [n, τ, Set.projIcc_of_mem ht.le τ.2]
    rw [hnt_eq] at hslice
    let C : ℝ := ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
      2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
      3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖
    have hC0 : ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ ≤ C := by
      dsimp only [C]
      linarith [norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v),
        norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v),
        norm_nonneg (TauCeti.ParabolicC2HolderSpace.valueL v)]
    have hC1 : ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
        ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ ≤ C := by
      dsimp only [C]
      linarith [norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v),
        norm_nonneg (TauCeti.ParabolicC2HolderSpace.spatialFDerivL v),
        norm_nonneg (TauCeti.ParabolicC2HolderSpace.valueL v)]
    refine ⟨hslice.1, C, fun x ↦ ?_⟩
    obtain ⟨h0, h1, h2⟩ := hslice.2 x
    have hexp1 : Real.exp (-TauCeti.PDE.japaneseBracket x) ≤ 1 := norm_expNegBracket_le_one x
    have hexp0 : 0 ≤ Real.exp (-TauCeti.PDE.japaneseBracket x) := (Real.exp_pos _).le
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨?_, ?_, ?_⟩
    · exact h0.trans ((mul_le_mul hC0 hexp1 hexp0 hC_nn).trans_eq (mul_one _))
    · exact h1.trans ((mul_le_mul hC1 hexp1 hexp0 hC_nn).trans_eq (mul_one _))
    · exact h2.trans ((mul_le_mul_of_nonneg_left hexp1 hC_nn).trans_eq (mul_one _))
  · intro t ht0 htT x
    have ht_lt : t < T₁ := (ENNReal.ofReal_lt_ofReal_iff ht).mp htT
    exact (hasDerivAt_weighted_solution ht hα dℓ d2ℓ hdℓ hd2ℓ v hpde ht0 ht_lt x).2
  · intro x
    have hcont : Continuous (fun t ↦ n t x) :=
      continuous_const.mul ((TauCeti.ParabolicC2HolderSpace.valueL v).continuous.comp
        (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
          (continuous_const.prodMk (continuous_projIcc (h := ht.le)))))
    exact hcont.continuousOn
  · intro S₁ _ _
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ *
        (TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
          Real.exp (-1 * TauCeti.PDE.japaneseBracket (x - 0)))
    refine ⟨h, hdom_base.const_mul _, fun t _ x ↦ ?_,
      ‖TauCeti.ParabolicC2HolderSpace.valueL v‖, fun t _ x ↦ ?_⟩
    · have hv_bd : v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ ht.le t)) ≤
          ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ :=
        (le_abs_self _).trans ((TauCeti.ParabolicC2HolderSpace.valueL v).norm_coe_le_norm _)
      dsimp only [n, h]
      rw [h1sq x, ← hexp_shift x]
      calc TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
            (Real.exp (-TauCeti.PDE.japaneseBracket x) *
              v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ ht.le t)))
          ≤ TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
              (Real.exp (-TauCeti.PDE.japaneseBracket x) *
                ‖TauCeti.ParabolicC2HolderSpace.valueL v‖) := by
            gcongr
            exact Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) _
        _ = ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ *
              (TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
                Real.exp (-TauCeti.PDE.japaneseBracket x)) := by ring
    · have hv_bd : v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ ht.le t)) ≤
          ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ :=
        (le_abs_self _).trans ((TauCeti.ParabolicC2HolderSpace.valueL v).norm_coe_le_norm _)
      calc n t x = Real.exp (-TauCeti.PDE.japaneseBracket x) *
            v (TauCeti.ParabolicSpaceTime.slabMk x (Set.projIcc 0 T₁ ht.le t)) := rfl
        _ ≤ 1 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ :=
            mul_le_mul (norm_expNegBracket_le_one x) hv_bd (hv_nn _) zero_le_one
        _ = ‖TauCeti.ParabolicC2HolderSpace.valueL v‖ := one_mul _
  · intro a b ha hab hbT
    have hb_lt : b < T₁ := (ENNReal.ofReal_lt_ofReal_iff ht).mp hbT
    refine ⟨⟨fun x ↦ ‖TauCeti.ParabolicC2HolderSpace.timeDerivL v‖ *
        (TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
          Real.exp (-1 * TauCeti.PDE.japaneseBracket (x - 0))),
      hdom_base.const_mul _, fun t htab x ↦ ?_⟩, fun t htab ↦ ?_⟩
    · have ht0 : 0 < t := lt_of_lt_of_le ha htab.1
      have htT : t < T₁ := lt_of_le_of_lt htab.2 hb_lt
      have hd := (hasDerivAt_weighted_solution ht hα dℓ d2ℓ hdℓ hd2ℓ v hpde ht0 htT x).1
      dsimp only
      rw [hd.deriv, abs_mul, abs_of_pos (Real.exp_pos _), h1sq x, ← hexp_shift x]
      have htd_bd :
          |TauCeti.ParabolicC2HolderSpace.timeDerivL v
            (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ⟨ht0.le, htT.le⟩⟩)| ≤
          ‖TauCeti.ParabolicC2HolderSpace.timeDerivL v‖ := by
        simpa only [Real.norm_eq_abs] using
          TauCeti.HolderSpace.norm_apply_le (TauCeti.ParabolicC2HolderSpace.timeDerivL v)
            (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ⟨ht0.le, htT.le⟩⟩)
      calc TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
            (Real.exp (-TauCeti.PDE.japaneseBracket x) *
              |TauCeti.ParabolicC2HolderSpace.timeDerivL v
                (TauCeti.ParabolicSpaceTime.slabMk x ⟨t, ⟨ht0.le, htT.le⟩⟩)|)
          ≤ TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
              (Real.exp (-TauCeti.PDE.japaneseBracket x) *
                ‖TauCeti.ParabolicC2HolderSpace.timeDerivL v‖) := by
            gcongr
            exact Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) _
        _ = ‖TauCeti.ParabolicC2HolderSpace.timeDerivL v‖ *
              (TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
                Real.exp (-TauCeti.PDE.japaneseBracket x)) := by ring
    · have ht0 : 0 < t := lt_of_lt_of_le ha htab.1
      have htT : t < T₁ := lt_of_le_of_lt htab.2 hb_lt
      let τ : Set.Icc 0 T₁ := ⟨t, ⟨ht0.le, htT.le⟩⟩
      have hslice := weightedSlice_contDiff_and_bounds ht v τ
      have hnt_eq : (fun x ↦ Real.exp (-TauCeti.PDE.japaneseBracket x) *
          v (TauCeti.ParabolicSpaceTime.slabMk x τ)) = n t := by
        ext x
        simp only [n, τ, Set.projIcc_of_mem ht.le τ.2]
      rw [hnt_eq] at hslice
      let C : ℝ := ‖TauCeti.ParabolicC2HolderSpace.spatialSecondFDerivL v‖ +
        2 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivL v‖ +
        3 * ‖TauCeti.ParabolicC2HolderSpace.valueL v‖
      have hcont : Continuous (fun x ↦ (1 + ‖x‖ ^ 2) * |Laplacian.laplacian (n t) x|) :=
        ((continuous_const.add (continuous_norm.pow 2)).mul
          hslice.1.continuous_laplacian.abs)
      refine (hdom_base.const_mul (2 * C)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      have hlap_bd : |Laplacian.laplacian (n t) x| ≤
          2 * C * Real.exp (-TauCeti.PDE.japaneseBracket x) := by
        have h1 := TauCeti.norm_laplacian_le (n t) x
        rw [finrank_euclideanSpace_fin, Real.norm_eq_abs] at h1
        have h2 : ‖fderiv ℝ (fderiv ℝ (n t)) x‖ ≤ C * Real.exp (-TauCeti.PDE.japaneseBracket x) :=
          (hslice.2 x).2.2
        calc |Laplacian.laplacian (n t) x|
            ≤ ((2 : ℕ) : ℝ) * ‖fderiv ℝ (fderiv ℝ (n t)) x‖ := h1
          _ ≤ 2 * (C * Real.exp (-TauCeti.PDE.japaneseBracket x)) := by
              simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left h2 zero_le_two
          _ = 2 * C * Real.exp (-TauCeti.PDE.japaneseBracket x) := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)),
        h1sq x, ← hexp_shift x]
      calc TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) * |Laplacian.laplacian (n t) x|
          ≤ TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
              (2 * C * Real.exp (-TauCeti.PDE.japaneseBracket x)) := by
            gcongr
            exact Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) _
        _ = 2 * C * (TauCeti.PDE.japaneseBracket x ^ (2 : ℝ) *
              Real.exp (-TauCeti.PDE.japaneseBracket x)) := by ring

/-- **Positivity of the maximal existence time** for every `α > 0` and smooth, compactly
supported, nonnegative initial datum `n₀ : ℝ² → ℝ`: `0 < pksMaximalTime α n₀`. -/
theorem pksMaximalTime_pos {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_cd : ContDiff ℝ ∞ n₀) (hn₀_cs : HasCompactSupport n₀) :
    0 < pksMaximalTime α n₀ := by
  obtain ⟨T₁, hT₁, n, hn⟩ := exists_local_isPKSSolution hα hn₀_nn hn₀_cd hn₀_cs
  exact (ENNReal.ofReal_pos.mpr hT₁).trans_le (le_pksMaximalTime hn)

end Papers.arxiv_2506_19582

end
