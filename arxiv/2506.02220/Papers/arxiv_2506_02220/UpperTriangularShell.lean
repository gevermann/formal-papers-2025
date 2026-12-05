module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.UpperTriangularLebesgue

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2506_02220.GramDistribution
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Determinant-Cutoff Shell Limit for the Upper-Triangular Factor `R`

This module establishes the determinant-truncated spherical-shell identity
`integral_boltzmannWeight_detCutoff_gramSchmidtR` used to pass from finite radial shells in
`ℝ^{n × k}` to the strictly upper-triangular integral representation of Theorem 5
(`\label{thm: main for R}`).

## Main declarations

- `detCutoff`, `detCutoff_def`, `detCutoff_nonneg`, `detCutoff_le_one`, `continuous_detCutoff`,
  `detCutoff_eq_zero_of_le`, `detCutoff_eq_one_of_le`: continuous ramp cutoff on determinants.
- `continuous_detCutoff_mul_comp_gramSchmidtR`: global continuity of
  `X ↦ detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X)`.
- `integral_boltzmannWeight_detCutoff_gramSchmidtR`: truncated fixed-`δ` integral identity between
  `uniformSpinProdMeasure n k` and `strictUpperSupport k`.

## Source correspondence

- `main.tex` (`\label{thm: main for R}`, lines 622-649):
  `integral_boltzmannWeight_detCutoff_gramSchmidtR`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Determinant Ramp Cutoff and Continuity of Truncated `gramSchmidtR` -/

/-- Continuous ramp cutoff: `0` for `d ≤ δ / 2`, `1` for `δ ≤ d`. -/
def detCutoff (δ d : ℝ) : ℝ :=
  max 0 (min 1 ((d - δ / 2) / (δ / 2)))

/-- Definitional unfolding lemma for `detCutoff`. -/
theorem detCutoff_def (δ d : ℝ) :
    detCutoff δ d = max 0 (min 1 ((d - δ / 2) / (δ / 2))) := by
  rw [detCutoff]

/-- `detCutoff δ d` is nonnegative. -/
theorem detCutoff_nonneg (δ d : ℝ) : 0 ≤ detCutoff δ d := by
  rw [detCutoff_def]
  exact le_max_left _ _

/-- `detCutoff δ d` is at most `1`. -/
theorem detCutoff_le_one (δ d : ℝ) : detCutoff δ d ≤ 1 := by
  rw [detCutoff_def]
  exact max_le zero_le_one (min_le_left _ _)

/-- `detCutoff δ` is continuous everywhere. -/
@[fun_prop]
theorem continuous_detCutoff (δ : ℝ) : Continuous (detCutoff δ) := by
  have hfun : detCutoff δ = fun d ↦ max 0 (min 1 ((d - δ / 2) / (δ / 2))) := by
    funext d
    exact detCutoff_def δ d
  rw [hfun]
  fun_prop

/-- For `0 < δ` and `d ≤ δ / 2`, `detCutoff δ d = 0`. -/
theorem detCutoff_eq_zero_of_le {δ d : ℝ} (hδ : 0 < δ) (hd : d ≤ δ / 2) :
    detCutoff δ d = 0 := by
  have hle : (d - δ / 2) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [detCutoff_def, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- For `0 < δ` and `δ ≤ d`, `detCutoff δ d = 1`. -/
theorem detCutoff_eq_one_of_le {δ d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) :
    detCutoff δ d = 1 := by
  have hge : 1 ≤ (d - δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [detCutoff_def, min_eq_left hge, max_eq_right zero_le_one]

/-- Positive-semidefinite `Mᵀ * M` with strictly positive determinant is positive definite. -/
private theorem posDef_transpose_mul_self_of_det_pos {m k : ℕ}
    {M : Matrix (Fin m) (Fin k) ℝ} (hdet : 0 < (Mᵀ * M).det) :
    (Mᵀ * M).PosDef := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.1, fun v hv ↦ ?_⟩
  have hnn : 0 ≤ star v ⬝ᵥ (Mᵀ * M).mulVec v := hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
  have hsum : ∑ a : Fin m, (M.mulVec v a) ^ 2 = 0 := by
    have hquad : star v ⬝ᵥ (Mᵀ * M).mulVec v = ∑ a : Fin m, (M.mulVec v a) ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    linarith [heq, hquad]
  have hMv : M.mulVec v = 0 := by
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M.mulVec v b)).mp
      hsum a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha
  have hMMv : (Mᵀ * M).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  calc
    v = ((Mᵀ * M)⁻¹ * (Mᵀ * M)).mulVec v := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne'), Matrix.one_mulVec]
    _ = (Mᵀ * M)⁻¹.mulVec ((Mᵀ * M).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hMMv, Matrix.mulVec_zero]

/-- `X ↦ detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X)` is continuous everywhere when `f` is
continuous and `δ > 0`. -/
theorem continuous_detCutoff_mul_comp_gramSchmidtR {n k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦
      detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X)) := by
  let g : Matrix (Fin n) (Fin k) ℝ → ℝ := fun X ↦
    detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X)
  let U₁ : Set (Matrix (Fin n) (Fin k) ℝ) := {X | (Xᵀ * X).det < δ / 2}
  let U₂ : Set (Matrix (Fin n) (Fin k) ℝ) := {X | δ / 4 < (Xᵀ * X).det}
  have hgram : Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have hU₁ : IsOpen U₁ := isOpen_lt hgram.matrix_det continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const hgram.matrix_det
  rw [continuous_iff_continuousAt]
  intro X
  rcases lt_or_ge ((Xᵀ * X).det) (δ / 2) with hlt | hge
  · have hg₁ : ContinuousOn g U₁ := (continuousOn_const (c := (0 : ℝ))).congr fun Y hY ↦ by
      dsimp [g]
      rw [detCutoff_eq_zero_of_le hδ (le_of_lt hY), zero_mul]
    exact hg₁.continuousAt (hU₁.mem_nhds hlt)
  · have hmem₂ : X ∈ U₂ := by dsimp [U₂]; linarith
    have hsub : MapsTo (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ Yᵀ * Y) U₂
        {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} := fun Y hY ↦
      posDef_transpose_mul_self_of_det_pos (by dsimp [U₂] at hY; linarith)
    have hR_cont : ContinuousOn (@gramSchmidtR n k) U₂ := by
      have heq : (@gramSchmidtR n k) = fun Y ↦ rightCholesky (Yᵀ * Y) := by
        funext Y
        exact gramSchmidtR_def Y
      rw [heq]
      exact (continuousOn_rightCholesky_posDef k).comp hgram.continuousOn hsub
    have hg₂ : ContinuousOn g U₂ :=
      ((continuous_detCutoff δ).comp hgram.matrix_det).continuousOn.mul
        (hf.comp_continuousOn hR_cont)
    exact hg₂.continuousAt (hU₂.mem_nhds hmem₂)

/-! ### Private Shell-Limit Helpers in `(r, u)` Coordinates -/

/-- Splitting of `TauCeti.upperTriangle k` into diagonal `Fin k` and `strictUpperTriangle k`. -/
private def upperTriangleSplitEquiv (k : ℕ) :
    Fin k ⊕ strictUpperTriangle k ≃ TauCeti.upperTriangle k where
  toFun
    | Sum.inl j => ⟨(j, j), le_rfl⟩
    | Sum.inr p => ⟨p.1, le_of_lt p.2⟩
  invFun ij :=
    if h : ij.1.1 < ij.1.2 then Sum.inr ⟨ij.1, h⟩
    else Sum.inl ij.1.1
  left_inv
    | Sum.inl j => by simp
    | Sum.inr ⟨⟨i, j⟩, hij⟩ => by simp [hij]
  right_inv ij := by
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    by_cases h : i < j
    · simp [h]
    · have heq : i = j := le_antisymm hij (not_lt.mp h)
      subst heq
      simp

private def upperCoordsFromPair (k : ℕ) :
    (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ≃ᵐ (TauCeti.upperTriangle k → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ strictUpperTriangle k ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ)
      (upperTriangleSplitEquiv k))

private theorem measurePreserving_upperCoordsFromPair (k : ℕ) :
    MeasurePreserving (upperCoordsFromPair k) volume volume := by
  rw [upperCoordsFromPair]
  exact (volume_measurePreserving_piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ)
    (upperTriangleSplitEquiv k)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin k ⊕ strictUpperTriangle k ↦ ℝ))

private abbrev upperMat (k : ℕ) (r : Fin k → ℝ) (u : strictUpperTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  upperTriangularOfCoords k (upperCoordsFromPair k (r, u))

private theorem upperMat_diag (k : ℕ) (r : Fin k → ℝ) (u : strictUpperTriangle k → ℝ)
    (j : Fin k) :
    upperMat k r u j j = r j := by
  rw [upperMat, upperTriangularOfCoords_apply_of_le k _ le_rfl]
  have heq : (⟨(j, j), le_rfl⟩ : TauCeti.upperTriangle k) =
      upperTriangleSplitEquiv k (Sum.inl j) := rfl
  rw [upperCoordsFromPair, MeasurableEquiv.trans_apply, heq,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem upperMat_of_lt (k : ℕ) (r : Fin k → ℝ) (u : strictUpperTriangle k → ℝ)
    {i j : Fin k} (hij : i < j) :
    upperMat k r u i j = u ⟨(i, j), hij⟩ := by
  rw [upperMat, upperTriangularOfCoords_apply_of_le k _ (le_of_lt hij)]
  have heq : (⟨(i, j), le_of_lt hij⟩ : TauCeti.upperTriangle k) =
      upperTriangleSplitEquiv k (Sum.inr ⟨(i, j), hij⟩) := rfl
  rw [upperCoordsFromPair, MeasurableEquiv.trans_apply, heq,
    MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem upperMat_of_gt (k : ℕ) (r : Fin k → ℝ) (u : strictUpperTriangle k → ℝ)
    {i j : Fin k} (hji : j < i) :
    upperMat k r u i j = 0 :=
  upperTriangularOfCoords_apply_of_gt k _ hji

private theorem continuous_upperMat (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦ upperMat k p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((continuous_apply (⟨(i, j), hij⟩ : strictUpperTriangle k)).comp continuous_snd).congr
      fun p ↦ (upperMat_of_lt k p.1 p.2 hij).symm
  · exact ((continuous_apply i).comp continuous_fst).congr fun p ↦
      (upperMat_diag k p.1 p.2 i).symm
  · exact continuous_const.congr fun p ↦ (upperMat_of_gt k p.1 p.2 hji).symm

private theorem transpose_upperMat_mul_self_diag (k : ℕ) (r : Fin k → ℝ)
    (u : strictUpperTriangle k → ℝ) (j : Fin k) :
    ((upperMat k r u)ᵀ * upperMat k r u) j j = (r j) ^ 2 + colOffSqSum k u j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  have hsum : ∑ i : Fin k, (upperMat k r u i j) ^ 2 =
      (r j) ^ 2 + ∑ i : Fin k, if h : i < j then (u ⟨(i, j), h⟩) ^ 2 else 0 := by
    have hsplit : ∀ i : Fin k, (upperMat k r u i j) ^ 2 =
        (if i = j then (r j) ^ 2 else 0) +
          (if h : i < j then (u ⟨(i, j), h⟩) ^ 2 else 0) := by
      intro i
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, ne_of_lt hij, upperMat_of_lt k r u hij]
      · rw [upperMat_diag]; simp
      · simp [not_lt_of_gt hji, ne_of_gt hji, upperMat_of_gt k r u hji]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  congr 1
  rw [colOffSqSum_def]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i < j)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ i < j),
      (if h : i < j then (u ⟨(i, j), h⟩) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ dite_eq_right (Finset.mem_filter.mp hi).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by rw [dite_eq_left i.2])

private theorem upperMat_sqrt_eq (k : ℕ) (u : strictUpperTriangle k → ℝ) :
    upperMat k (fun j ↦ Real.sqrt (1 - colOffSqSum k u j)) u =
      upperTriangularOfStrictUpper k u := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [upperMat_of_lt k _ _ hij, upperTriangularOfStrictUpper_apply_of_lt k u hij]
  · rw [upperMat_diag, upperTriangularOfStrictUpper_apply_diag, ← colOffSqSum_def]
  · rw [upperMat_of_gt k _ _ hji, upperTriangularOfStrictUpper_apply_of_gt k u hji]

/-- Continuous core integrand in `(r, u)` coordinates after factoring out one copy of `∏ j, r j`.
-/
private def upperShellCore (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ)
    (f : Matrix (Fin k) (Fin k) ℝ → ℝ) (p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ)) : ℝ :=
  let R := upperMat k p.1 p.2
  (2 : ℝ) ^ k * wishartNormConst n k *
    Real.exp (β * (n : ℝ) * (A * (Rᵀ * R)).trace) *
    detCutoff δ ((Rᵀ * R).det) *
    (∏ j : Fin k, (p.1 j) ^ (n - j.1 - 2)) * f R

private theorem continuous_upperShellCore {n k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (δ : ℝ) {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    Continuous (upperShellCore n k β A δ f) := by
  unfold upperShellCore
  have hR := continuous_upperMat k
  have hgram : Continuous (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
      (upperMat k p.1 p.2)ᵀ * upperMat k p.1 p.2) :=
    hR.matrix_transpose.matrix_mul hR
  have htr : Continuous (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
      (A * ((upperMat k p.1 p.2)ᵀ * upperMat k p.1 p.2)).trace) :=
    (continuous_const.matrix_mul hgram).matrix_trace
  have hcut : Continuous (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
      detCutoff δ ((upperMat k p.1 p.2)ᵀ * upperMat k p.1 p.2).det) :=
    (continuous_detCutoff δ).comp hgram.matrix_det
  have hprod : Continuous (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
      ∏ j : Fin k, (p.1 j) ^ (n - j.1 - 2)) :=
    continuous_finsetProd _ fun j _ ↦ ((continuous_apply j).comp continuous_fst).pow _
  exact (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul htr))).mul
    hcut).mul hprod).mul (hf.comp hR)

/-- One-dimensional radial shell weight `x ↦ 1_{0 < x, x^2 + c ∈ [1, (1+t)^2]}(x) * x`. -/
private def diagShellWeight1D (c t x : ℝ) : ℝ :=
  {z : ℝ | 0 < z ∧ z ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)}.indicator (fun z ↦ z) x

private theorem diagShellWeight1D_nonneg (c t x : ℝ) : 0 ≤ diagShellWeight1D c t x := by
  by_cases hx : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
  · rw [diagShellWeight1D, indicator_of_mem hx]
    exact hx.1.le
  · rw [diagShellWeight1D, indicator_of_notMem hx]

private theorem measurable_diagShellWeight1D (c t : ℝ) :
    Measurable (diagShellWeight1D c t) := by
  have hs : MeasurableSet {z : ℝ | 0 < z ∧ z ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)} :=
    (isOpen_Ioi.measurableSet).inter
      (measurableSet_Icc.preimage ((continuous_pow 2).add continuous_const).measurable)
  exact measurable_id.indicator hs

private theorem integrable_diagShellWeight1D {c : ℝ} (_hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    Integrable (diagShellWeight1D c t) volume := by
  have heq : diagShellWeight1D c t =
      (Icc (0 : ℝ) (1 + t)).indicator (diagShellWeight1D c t) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) (1 + t)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hmem : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
      · exfalso
        apply hx
        have hsq : x ^ 2 ≤ (1 + t) ^ 2 := by linarith [hmem.2.2]
        exact ⟨hmem.1.le, by nlinarith [hmem.1, ht]⟩
      · rw [diagShellWeight1D, indicator_of_notMem hmem]
  rw [heq]
  refine (Measure.integrableOn_of_bounded (M := 1 + t)
    isCompact_Icc.measure_lt_top.ne (measurable_diagShellWeight1D c t).aestronglyMeasurable
    ?_).integrable_indicator measurableSet_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (diagShellWeight1D_nonneg c t x)]
  by_cases hmem : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
  · rw [diagShellWeight1D, indicator_of_mem hmem]
    exact hx.2
  · rw [diagShellWeight1D, indicator_of_notMem hmem]
    linarith [ht]

private theorem integral_diagShellWeight1D_eq_of_le {c t : ℝ} (ht : 0 < t)
    (hle : c ≤ (1 + t) ^ 2) :
    ∫ x : ℝ, diagShellWeight1D c t x =
      ((1 + t) ^ 2 - c - max 0 (1 - c)) / 2 := by
  let a := Real.sqrt (max 0 (1 - c))
  let b := Real.sqrt ((1 + t) ^ 2 - c)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hab_sq : max 0 (1 - c) ≤ (1 + t) ^ 2 - c := by
    refine max_le (sub_nonneg.mpr hle) ?_
    nlinarith [ht]
  have hab : a ≤ b := Real.sqrt_le_sqrt hab_sq
  have ha_sq : a ^ 2 = max 0 (1 - c) := Real.sq_sqrt (le_max_left _ _)
  have hb_sq : b ^ 2 = (1 + t) ^ 2 - c := Real.sq_sqrt (sub_nonneg.mpr hle)
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ a :=
    ae_iff.mpr (by simp)
  have hae : diagShellWeight1D c t =ᶠ[ae volume] (Ioc a b).indicator (fun z ↦ z) := by
    filter_upwards [hae_ne] with x hx
    by_cases hx_ioc : x ∈ Ioc a b
    · have hx_pos : 0 < x := lt_of_le_of_lt ha_nn hx_ioc.1
      have hx_lo : 1 ≤ x ^ 2 + c := by
        have h1 : a ^ 2 < x ^ 2 := by nlinarith [ha_nn, hx_ioc.1]
        linarith [ha_sq, le_max_right (0 : ℝ) (1 - c)]
      have hx_hi : x ^ 2 + c ≤ (1 + t) ^ 2 := by
        have h1 : x ^ 2 ≤ b ^ 2 := by
          nlinarith [hx_pos, hx_ioc.2, Real.sqrt_nonneg ((1 + t) ^ 2 - c)]
        linarith [hb_sq]
      have hx_mem : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2) := ⟨hx_pos, hx_lo, hx_hi⟩
      rw [diagShellWeight1D, indicator_of_mem hx_mem, indicator_of_mem hx_ioc]
    · rw [indicator_of_notMem hx_ioc]
      by_cases hmem : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
      · exfalso
        apply hx_ioc
        have hax_sq : a ^ 2 ≤ x ^ 2 := by
          rw [ha_sq]
          exact max_le (sq_nonneg x) (by linarith [hmem.2.1])
        have hax : a ≤ x := by nlinarith [ha_nn, hmem.1]
        have hxb_sq : x ^ 2 ≤ b ^ 2 := by linarith [hb_sq, hmem.2.2]
        have hxb : x ≤ b := by nlinarith [hmem.1, Real.sqrt_nonneg ((1 + t) ^ 2 - c)]
        exact ⟨lt_of_le_of_ne hax (Ne.symm hx), hxb⟩
      · rw [diagShellWeight1D, indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_id, ha_sq, hb_sq]

private theorem integral_diagShellWeight1D_le {c : ℝ} (_hc : 0 ≤ c) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    t⁻¹ * ∫ x : ℝ, diagShellWeight1D c t x ≤ 3 / 2 := by
  by_cases hle : c ≤ (1 + t) ^ 2
  · rw [integral_diagShellWeight1D_eq_of_le ht hle]
    have hnum : (1 + t) ^ 2 - c - max 0 (1 - c) ≤ 3 * t := by
      have h1 : 1 - c ≤ max 0 (1 - c) := le_max_right _ _
      nlinarith
    have hdiv : ((1 + t) ^ 2 - c - max 0 (1 - c)) / 2 ≤ (3 / 2 : ℝ) * t := by linarith
    calc
      t⁻¹ * (((1 + t) ^ 2 - c - max 0 (1 - c)) / 2)
        ≤ t⁻¹ * ((3 / 2 : ℝ) * t) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr ht.le)
      _ = 3 / 2 := by field_simp
  · have hzero : ∀ x : ℝ, diagShellWeight1D c t x = 0 := by
      intro x
      by_cases hmem : 0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
      · exfalso
        exact hle (by nlinarith [hmem.2.2, sq_nonneg x])
      · rw [diagShellWeight1D, indicator_of_notMem hmem]
    simp [hzero]
    norm_num

private theorem integral_diagShellWeight1D_of_lt_one {c : ℝ} (hc1 : c < 1) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * ∫ x : ℝ, diagShellWeight1D c t x = 1 + t / 2 := by
  have hle : c ≤ (1 + t) ^ 2 := by nlinarith
  rw [integral_diagShellWeight1D_eq_of_le ht hle, max_eq_right (sub_nonneg.mpr hc1.le)]
  have halg : ((1 + t) ^ 2 - c - (1 - c)) / 2 = t * (1 + t / 2) := by ring
  rw [halg]
  field_simp

private theorem diagShellWeight1D_eq_zero_of_not_mem_Icc {c t x : ℝ} (_hc1 : c < 1) (_ht : 0 < t)
    (hx : x ∉ Icc (Real.sqrt (1 - c)) (Real.sqrt ((1 + t) ^ 2 - c))) :
    diagShellWeight1D c t x = 0 := by
  have hnot : ¬ (0 < x ∧ x ^ 2 + c ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) := by
    rintro ⟨hx_pos, hx_mem⟩
    apply hx
    have h1 : Real.sqrt (1 - c) ≤ x := by
      rw [← Real.sqrt_sq hx_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hx_mem.1])
    have h2 : x ≤ Real.sqrt ((1 + t) ^ 2 - c) := by
      rw [← Real.sqrt_sq hx_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hx_mem.2])
    exact ⟨h1, h2⟩
  rw [diagShellWeight1D, indicator_of_notMem hnot]

/-- Marginalized integrand over `strictUpperTriangle k → ℝ` at radial shell width `t` and
cutoff `δ`. -/
private def upperShellIntegrand (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (δ : ℝ) (f : Matrix (Fin k) (Fin k) ℝ → ℝ) (t : ℝ)
    (u : strictUpperTriangle k → ℝ) : ℝ :=
  (t⁻¹) ^ k * ∫ r : Fin k → ℝ,
    (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
      upperShellCore n k β A δ f (r, u)

/-- Fixed-`δ`, fixed-`t` bridge identity via Proposition 4.1 and Fubini on
`(Fin k → ℝ) × (strictUpperTriangle k → ℝ)`. -/
private theorem integral_boltzmannWeight_detCutoff_shell_eq
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {δ : ℝ} (hδ : 0 < δ) {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    (t⁻¹) ^ k * ∫ v : Fin k → EuclideanSpace ℝ (Fin n),
        (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) *
          (boltzmannWeight n k β A (vecsToMatrix v) *
            (detCutoff δ (((vecsToMatrix v)ᵀ * vecsToMatrix v).det) *
              f (gramSchmidtR (vecsToMatrix v)))) =
      ∫ u : strictUpperTriangle k → ℝ, upperShellIntegrand n k β A δ f t u := by
  have hkn : k ≤ n := by omega
  let h : Matrix (Fin k) (Fin k) ℝ → ℝ := fun M ↦
    (t⁻¹) ^ k *
      (∏ j : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (M j j)) *
      Real.exp (β * (n : ℝ) * (A * M).trace) * detCutoff δ (M.det)
  have hh_meas : Measurable h := by
    dsimp [h]
    have hprod : Measurable (fun M : Matrix (Fin k) (Fin k) ℝ ↦
        ∏ j : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (M j j)) :=
      Finset.measurable_prod _ fun j _ ↦
        (measurable_const.indicator measurableSet_Icc).comp
          (continuous_id.matrix_elem j j).measurable
    have htr : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ (A * M).trace) :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    have hcut : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ detCutoff δ (M.det)) :=
      (continuous_detCutoff δ).comp continuous_id.matrix_det
    exact ((measurable_const.mul hprod).mul
      (Real.continuous_exp.comp (continuous_const.mul htr)).measurable).mul hcut.measurable
  have hh_nn : ∀ M, 0 ≤ h M := by
    intro M
    dsimp [h]
    have h1 : 0 ≤ (t⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr ht_pos.le) k
    have h2 : 0 ≤ ∏ j : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (M j j) :=
      Finset.prod_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h3 : 0 ≤ Real.exp (β * (n : ℝ) * (A * M).trace) := (Real.exp_pos _).le
    have h4 : 0 ≤ detCutoff δ (M.det) := detCutoff_nonneg δ _
    positivity
  have hv_eq :
      (fun v : Fin k → EuclideanSpace ℝ (Fin n) ↦
        (t⁻¹) ^ k *
          ((∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) *
            (boltzmannWeight n k β A (vecsToMatrix v) *
              (detCutoff δ (((vecsToMatrix v)ᵀ * vecsToMatrix v).det) *
                f (gramSchmidtR (vecsToMatrix v)))))) =
      fun v ↦ h ((colsRowsEquiv n k v)ᵀ * colsRowsEquiv n k v) *
        f (gramSchmidtR (colsRowsEquiv n k v)) := by
    funext v
    rw [colsRowsEquiv_apply]
    dsimp [h]
    rw [boltzmannWeight_def]
    have hprod_eq :
        (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) =
        ∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
          (((vecsToMatrix v)ᵀ * vecsToMatrix v) i i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [transpose_vecsToMatrix_mul_vecsToMatrix_diag]
      by_cases hv : ‖v i‖ ∈ Icc (1 : ℝ) (1 + t)
      · have hvsq : ‖v i‖ ^ 2 ∈ Icc (1 : ℝ) ((1 + t) ^ 2) :=
          ⟨by nlinarith [hv.1], by nlinarith [hv.2, norm_nonneg (v i)]⟩
        rw [indicator_of_mem hv, indicator_of_mem hvsq]
      · have hvsq : ‖v i‖ ^ 2 ∉ Icc (1 : ℝ) ((1 + t) ^ 2) := fun hm ↦
          hv ⟨by nlinarith [hm.1, norm_nonneg (v i)], by nlinarith [hm.2, norm_nonneg (v i)]⟩
        rw [indicator_of_notMem hv, indicator_of_notMem hvsq]
    rw [hprod_eq]
    ring
  let xbox : Set (Matrix (Fin n) (Fin k) ℝ) :=
    univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (-2 : ℝ) 2
  have hxbox_meas : MeasurableSet xbox :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hxbox_comp : IsCompact xbox :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hxbox_lt_top : volume xbox < ⊤ := by
    have hmp := (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℝ).symm
      (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ)
    have heq : xbox = (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ).symm ⁻¹'
        (univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (-2 : ℝ) 2) := by
      ext X; rfl
    rw [heq, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦
        measurableSet_Icc).nullMeasurableSet]
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  let g_cont : Matrix (Fin n) (Fin k) ℝ → ℝ := fun X ↦
    (t⁻¹) ^ k * boltzmannWeight n k β A X *
      (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X))
  have hg_cont : Continuous g_cont :=
    (continuous_const.mul (continuous_boltzmannWeight n k β A)).mul
      (continuous_detCutoff_mul_comp_gramSchmidtR hδ hf)
  obtain ⟨Mx, hMx⟩ := hxbox_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hint_X : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * f (gramSchmidtR X)) volume := by
    have hmeas_X : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        h (Xᵀ * X) * f (gramSchmidtR X)) :=
      (hh_meas.comp (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable).mul
        (hf.measurable.comp measurable_gramSchmidtR)
    have heq_ind :
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * f (gramSchmidtR X)) =
        xbox.indicator (fun X : Matrix (Fin n) (Fin k) ℝ ↦
          h (Xᵀ * X) * f (gramSchmidtR X)) := by
      funext X
      by_cases hX : X ∈ xbox
      · rw [indicator_of_mem hX]
      · rw [indicator_of_notMem hX]
        have h0 : (∏ i : Fin k,
            (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i)) = 0 := by
          by_contra hne
          apply hX
          intro a _ i _
          have hdiag : (Xᵀ * X) i i ∈ Icc (1 : ℝ) ((1 + t) ^ 2) := by
            by_contra hni
            exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hni _))
          have hsq_le : (X a i) ^ 2 ≤ (Xᵀ * X) i i := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
            exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (X b i)) (Finset.mem_univ a)
          have hsq4 : (X a i) ^ 2 ≤ 4 := by nlinarith [hdiag.2]
          exact abs_le.mp (by nlinarith [abs_nonneg (X a i), sq_abs (X a i)])
        dsimp [h]
        rw [h0]
        ring
    rw [heq_ind]
    refine (Measure.integrableOn_of_bounded (M := max Mx 0) hxbox_lt_top.ne
      hmeas_X.aestronglyMeasurable ?_).integrable_indicator hxbox_meas
    filter_upwards [ae_restrict_mem hxbox_meas] with X hX
    rw [Real.norm_eq_abs]
    have hprod_nn : 0 ≤ ∏ j : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) j j) :=
      Finset.prod_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hprod_le : (∏ j : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) j j)) ≤ 1 := by
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        by_cases ha_mem : (Xᵀ * X) a a ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · rw [indicator_of_mem ha_mem, one_mul]; exact ih
        · rw [indicator_of_notMem ha_mem, zero_mul]; exact zero_le_one
    have heq_X : h (Xᵀ * X) * f (gramSchmidtR X) = g_cont X * ∏ j : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) j j) := by
      dsimp [h, g_cont]; rw [boltzmannWeight_def]; ring
    rw [heq_X, abs_mul, abs_of_nonneg hprod_nn]
    exact (mul_le_mul (le_trans (hMx X hX) (le_max_left _ _)) hprod_le
      hprod_nn (le_max_right _ _)).trans_eq (mul_one _)
  rw [← integral_const_mul, hv_eq, (volume_preserving_colsRowsEquiv n k).integral_comp'
    (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * f (gramSchmidtR X))]
  have hwd : ∫ X : Matrix (Fin n) (Fin k) ℝ, h (Xᵀ * X) * f (gramSchmidtR X) =
      ∫ X : Matrix (Fin n) (Fin k) ℝ, f (gramSchmidtR X)
        ∂((volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
          fun X ↦ ENNReal.ofReal (h (Xᵀ * X))) := by
    have hgram_meas : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
    have hdens_meas : Measurable fun X : Matrix (Fin n) (Fin k) ℝ ↦
        (ENNReal.ofReal (h (Xᵀ * X))).toNNReal :=
      (ENNReal.measurable_ofReal.comp (hh_meas.comp hgram_meas)).ennreal_toNNReal
    have heq_wd : ((volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
        fun X ↦ ENNReal.ofReal (h (Xᵀ * X))) =
        (volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
          fun X ↦ ((ENNReal.ofReal (h (Xᵀ * X))).toNNReal : ℝ≥0∞) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
    rw [heq_wd, integral_withDensity_eq_integral_smul hdens_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul]
    change _ = (ENNReal.ofReal (h (Xᵀ * X))).toReal * f (gramSchmidtR X)
    rw [ENNReal.toReal_ofReal (hh_nn _)]
  rw [hwd, integral_withDensity_gramSchmidtR_eq_upperTriangularLebesgue hkn hh_meas hh_nn
    hf.measurable hint_X]
  let Rhs : Matrix (Fin k) (Fin k) ℝ → ℝ := fun R ↦
    (2 : ℝ) ^ k * wishartNormConst n k * h (Rᵀ * R) *
      (∏ j : Fin k, R j j ^ (n - j.1 - 1)) * f R
  have hRhs_meas : Measurable Rhs := by
    dsimp [Rhs]
    have hgram : Measurable (fun R : Matrix (Fin k) (Fin k) ℝ ↦ Rᵀ * R) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
    have hprod : Measurable (fun R : Matrix (Fin k) (Fin k) ℝ ↦
        ∏ j : Fin k, R j j ^ (n - j.1 - 1)) :=
      Finset.measurable_prod _ fun j _ ↦
        ((continuous_id.matrix_elem j j).pow (n - j.1 - 1)).measurable
    exact ((measurable_const.mul (hh_meas.comp hgram)).mul hprod).mul hf.measurable
  rw [upperTriangularLebesgue_def,
    integral_map (measurable_upperTriangularOfCoords k).aemeasurable hRhs_meas.aestronglyMeasurable,
    ← integral_indicator (measurableSet_upperTriangularPosDiagRegion k),
    ← (measurePreserving_upperCoordsFromPair k).integral_comp'
      (fun x : TauCeti.upperTriangle k → ℝ ↦
        (upperTriangularPosDiagRegion k).indicator
          (fun x ↦ Rhs (upperTriangularOfCoords k x)) x)]
  let J : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) → ℝ := fun p ↦
    (t⁻¹) ^ k *
      ((∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.2 j) t (p.1 j)) *
        upperShellCore n k β A δ f p)
  have hJ_eq :
      (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
        (upperTriangularPosDiagRegion k).indicator
          (fun x ↦ Rhs (upperTriangularOfCoords k x)) (upperCoordsFromPair k p)) = J := by
    funext p
    rcases p with ⟨r, u⟩
    by_cases hr : ∀ j : Fin k, 0 < r j
    · have hmem : upperCoordsFromPair k (r, u) ∈ upperTriangularPosDiagRegion k := by
        rw [mem_upperTriangularPosDiagRegion]
        intro j
        have heq : upperCoordsFromPair k (r, u) ⟨(j, j), le_rfl⟩ = upperMat k r u j j := by
          rw [upperMat, upperTriangularOfCoords_apply_of_le k _ le_rfl]
        rw [heq, upperMat_diag]
        exact hr j
      rw [indicator_of_mem hmem]
      dsimp [Rhs, h, J, upperShellCore]
      have hdiag : ∀ j : Fin k,
          (upperTriangularOfCoords k (upperCoordsFromPair k (r, u))) j j = r j :=
        fun j ↦ upperMat_diag k r u j
      have hgram_diag : ∀ j : Fin k,
          ((upperMat k r u)ᵀ * upperMat k r u) j j = (r j) ^ 2 + colOffSqSum k u j :=
        fun j ↦ transpose_upperMat_mul_self_diag k r u j
      have hpow : (∏ j : Fin k, (r j) ^ (n - j.1 - 1)) =
          (∏ j : Fin k, r j) * ∏ j : Fin k, (r j) ^ (n - j.1 - 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hsub : n - j.1 - 1 = (n - j.1 - 2) + 1 := by omega
        rw [hsub, pow_succ']
      have hprod_ind :
          (∏ j : Fin k,
              (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
                ((r j) ^ 2 + colOffSqSum k u j)) * (∏ j : Fin k, r j) =
            ∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · have hj' : 0 < r j ∧ (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2) :=
            ⟨hr j, hj⟩
          rw [indicator_of_mem hj, one_mul, diagShellWeight1D, indicator_of_mem hj']
        · have hj' : ¬ (0 < r j ∧ (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
            fun h' ↦ hj h'.2
          rw [indicator_of_notMem hj, zero_mul, diagShellWeight1D, indicator_of_notMem hj']
      simp_rw [hdiag]
      change _ * _ * ((t⁻¹) ^ k * (∏ j : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator
          (fun _ ↦ (1 : ℝ)) (((upperMat k r u)ᵀ * upperMat k r u) j j)) * _ * _) * _ * _ = _
      simp_rw [hgram_diag]
      calc
        (2 : ℝ) ^ k * wishartNormConst n k *
            ((t⁻¹) ^ k *
              (∏ j : Fin k,
                (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
                  ((r j) ^ 2 + colOffSqSum k u j)) *
              Real.exp (β * (n : ℝ) * (A * ((upperMat k r u)ᵀ * upperMat k r u)).trace) *
              detCutoff δ (((upperMat k r u)ᵀ * upperMat k r u).det)) *
            (∏ j : Fin k, (r j) ^ (n - j.1 - 1)) * f (upperMat k r u)
          = (t⁻¹) ^ k *
              (((∏ j : Fin k,
                  (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
                    ((r j) ^ 2 + colOffSqSum k u j)) * (∏ j : Fin k, r j)) *
                ((2 : ℝ) ^ k * wishartNormConst n k *
                  Real.exp (β * (n : ℝ) * (A * ((upperMat k r u)ᵀ * upperMat k r u)).trace) *
                  detCutoff δ (((upperMat k r u)ᵀ * upperMat k r u).det) *
                  (∏ j : Fin k, (r j) ^ (n - j.1 - 2)) * f (upperMat k r u))) := by
              rw [hpow]; ring
        _ = (t⁻¹) ^ k *
              ((∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
                ((2 : ℝ) ^ k * wishartNormConst n k *
                  Real.exp (β * (n : ℝ) * (A * ((upperMat k r u)ᵀ * upperMat k r u)).trace) *
                  detCutoff δ (((upperMat k r u)ᵀ * upperMat k r u).det) *
                  (∏ j : Fin k, (r j) ^ (n - j.1 - 2)) * f (upperMat k r u))) := by
              rw [hprod_ind]
    · have hnmem : upperCoordsFromPair k (r, u) ∉ upperTriangularPosDiagRegion k := by
        intro hmem
        apply hr
        intro j
        have hpos := (mem_upperTriangularPosDiagRegion.mp hmem) j
        have heq : upperCoordsFromPair k (r, u) ⟨(j, j), le_rfl⟩ = upperMat k r u j j := by
          rw [upperMat, upperTriangularOfCoords_apply_of_le k _ le_rfl]
        rw [heq, upperMat_diag] at hpos
        exact hpos
      rw [indicator_of_notMem hnmem]
      push Not at hr
      obtain ⟨j₀, hj₀⟩ := hr
      have hw0 : diagShellWeight1D (colOffSqSum k u j₀) t (r j₀) = 0 := by
        have hnot : ¬ (0 < r j₀ ∧
            (r j₀) ^ 2 + colOffSqSum k u j₀ ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
          fun h' ↦ not_le_of_gt h'.1 hj₀
        rw [diagShellWeight1D, indicator_of_notMem hnot]
      have hprod0 : (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hw0
      dsimp [J]
      rw [hprod0, zero_mul, mul_zero]
  rw [hJ_eq]
  let rbox : Set (Fin k → ℝ) := univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 2
  let ubox : Set (strictUpperTriangle k → ℝ) :=
    univ.pi fun _ : strictUpperTriangle k ↦ Icc (-2 : ℝ) 2
  have hpbox_comp : IsCompact (rbox ×ˢ ubox) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcore_cont := continuous_upperShellCore (n := n) β A δ hf
  obtain ⟨C, hC⟩ := hpbox_comp.exists_bound_of_continuousOn hcore_cont.continuousOn
  have hint_J : Integrable J (volume.prod volume) := by
    have hmeas_J : Measurable J := by
      dsimp [J]
      refine measurable_const.mul (Measurable.mul ?_ hcore_cont.measurable)
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      have hpair : Measurable (fun p : (Fin k → ℝ) × (strictUpperTriangle k → ℝ) ↦
          (colOffSqSum k p.2 j, p.1 j)) :=
        ((continuous_colOffSqSum k j).comp continuous_snd).measurable.prodMk
          ((measurable_pi_apply j).comp measurable_fst)
      have hs_set : MeasurableSet
          {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)} :=
        (isOpen_Ioi.preimage continuous_snd).measurableSet.inter
          (measurableSet_Icc.preimage (((continuous_snd.pow 2).add continuous_fst)).measurable)
      have hw_meas : Measurable (fun q : ℝ × ℝ ↦ diagShellWeight1D q.1 t q.2) := by
        have heq : (fun q : ℝ × ℝ ↦ diagShellWeight1D q.1 t q.2) =
            {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)}.indicator
              (fun q : ℝ × ℝ ↦ q.2) := by
          funext q
          by_cases hq : 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
          · rw [diagShellWeight1D, indicator_of_mem hq, indicator_of_mem hq]
          · rw [diagShellWeight1D, indicator_of_notMem hq, indicator_of_notMem hq]
        rw [heq]
        exact measurable_snd.indicator hs_set
      exact hw_meas.comp hpair
    have heq_Jind : J = (rbox ×ˢ ubox).indicator J := by
      funext p
      by_cases hp : p ∈ rbox ×ˢ ubox
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        dsimp [J]
        by_cases hall : ∀ j : Fin k,
            0 < p.1 j ∧ (p.1 j) ^ 2 + colOffSqSum k p.2 j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · exfalso
          apply hp
          refine ⟨fun j _ ↦ ?_, fun q _ ↦ ?_⟩
          · have hsq : (p.1 j) ^ 2 ≤ 4 := by
              nlinarith [(hall j).2.2, colOffSqSum_nonneg k p.2 j]
            exact ⟨(hall j).1.le, by nlinarith [(hall j).1]⟩
          · have hle : (p.2 q) ^ 2 ≤ colOffSqSum k p.2 q.1.2 := by
              rw [colOffSqSum_def]
              exact Finset.single_le_sum
                (f := fun i : {i : Fin k // i < q.1.2} ↦ (p.2 ⟨(i.1, q.1.2), i.2⟩) ^ 2)
                (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ (⟨q.1.1, q.2⟩ : {i : Fin k // i < q.1.2}))
            have hsq : (p.2 q) ^ 2 ≤ 4 := by
              nlinarith [hle, (hall q.1.2).2.2, sq_nonneg (p.1 q.1.2)]
            exact mem_Icc.mpr (abs_le.mp (by nlinarith [abs_nonneg (p.2 q), sq_abs (p.2 q)]))
        · push Not at hall
          obtain ⟨j₀, hj₀⟩ := hall
          have hw0 : diagShellWeight1D (colOffSqSum k p.2 j₀) t (p.1 j₀) = 0 := by
            have hnot : ¬ (0 < p.1 j₀ ∧
                (p.1 j₀) ^ 2 + colOffSqSum k p.2 j₀ ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
              fun h' ↦ hj₀ h'.1 h'.2
            rw [diagShellWeight1D, indicator_of_notMem hnot]
          have hprod0 : (∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.2 j) t (p.1 j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) hw0
          rw [hprod0, zero_mul, mul_zero]
    rw [heq_Jind]
    refine (Measure.integrableOn_of_bounded (M := (t⁻¹) ^ k * 2 ^ k * max C 0)
      hpbox_comp.measure_lt_top.ne hmeas_J.aestronglyMeasurable ?_).integrable_indicator
      hpbox_comp.measurableSet
    filter_upwards [ae_restrict_mem hpbox_comp.measurableSet] with p hp
    rw [Real.norm_eq_abs]
    dsimp [J]
    rw [abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k),
      abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ diagShellWeight1D_nonneg _ t _)]
    have hprod_le : (∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.2 j) t (p.1 j)) ≤ 2 ^ k := by
      calc
        ∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.2 j) t (p.1 j)
          ≤ ∏ _j : Fin k, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ diagShellWeight1D_nonneg _ t _) fun j _ ↦ ?_
            by_cases hj : 0 < p.1 j ∧
                (p.1 j) ^ 2 + colOffSqSum k p.2 j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
            · rw [diagShellWeight1D, indicator_of_mem hj]
              exact (hp.1 j (mem_univ j)).2
            · rw [diagShellWeight1D, indicator_of_notMem hj]
              norm_num
        _ = 2 ^ k := by simp
    have hcore_le : |upperShellCore n k β A δ f p| ≤ max C 0 :=
      le_trans (hC p hp) (le_max_left _ _)
    calc
      (t⁻¹) ^ k * ((∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.2 j) t (p.1 j)) *
          |upperShellCore n k β A δ f p|)
        ≤ (t⁻¹) ^ k * (2 ^ k * max C 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hprod_le hcore_le (abs_nonneg _) (by positivity))
            (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)
      _ = (t⁻¹) ^ k * 2 ^ k * max C 0 := by ring
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_J]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp [J, upperShellIntegrand]
  rw [integral_const_mul]

/-- Dominated convergence limit as `t → 0⁺` for `∫ u, upperShellIntegrand n k β A δ f t u`. -/
private theorem tendsto_integral_upperShellIntegrand
    {n k : ℕ} (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (δ : ℝ) {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    Tendsto
      (fun t : ℝ ↦ ∫ u : strictUpperTriangle k → ℝ, upperShellIntegrand n k β A δ f t u)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ u in strictUpperSupport k,
        detCutoff δ (((upperTriangularOfStrictUpper k u)ᵀ *
          upperTriangularOfStrictUpper k u).det) *
          strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))) := by
  have hcore_cont := continuous_upperShellCore (n := n) β A δ hf
  let rbox : Set (Fin k → ℝ) := univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 2
  let ubox : Set (strictUpperTriangle k → ℝ) :=
    univ.pi fun _ : strictUpperTriangle k ↦ Icc (-2 : ℝ) 2
  have hubox_comp : IsCompact ubox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hrbox_comp : IsCompact rbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ :=
    (hrbox_comp.prod hubox_comp).exists_bound_of_continuousOn hcore_cont.continuousOn
  let M_dom : ℝ := max C 0 * (3 / 2 : ℝ) ^ k
  let dom : (strictUpperTriangle k → ℝ) → ℝ := ubox.indicator (fun _ ↦ M_dom)
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (hs := hubox_comp.measure_lt_top.ne)).integrable_indicator
      hubox_comp.measurableSet
  have hG_meas : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      AEStronglyMeasurable (upperShellIntegrand n k β A δ f t) volume := by
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    have hm : Measurable (fun p : (strictUpperTriangle k → ℝ) × (Fin k → ℝ) ↦
        (∏ j : Fin k, diagShellWeight1D (colOffSqSum k p.1 j) t (p.2 j)) *
          upperShellCore n k β A δ f (p.2, p.1)) := by
      refine Measurable.mul ?_ (hcore_cont.measurable.comp measurable_swap)
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      have hpair : Measurable (fun p : (strictUpperTriangle k → ℝ) × (Fin k → ℝ) ↦
          (colOffSqSum k p.1 j, p.2 j)) :=
        ((continuous_colOffSqSum k j).comp continuous_fst).measurable.prodMk
          ((measurable_pi_apply j).comp measurable_snd)
      have hs_set : MeasurableSet
          {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)} :=
        (isOpen_Ioi.preimage continuous_snd).measurableSet.inter
          (measurableSet_Icc.preimage (((continuous_snd.pow 2).add continuous_fst)).measurable)
      have hw_meas : Measurable (fun q : ℝ × ℝ ↦ diagShellWeight1D q.1 t q.2) := by
        have heq : (fun q : ℝ × ℝ ↦ diagShellWeight1D q.1 t q.2) =
            {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)}.indicator
              (fun q : ℝ × ℝ ↦ q.2) := by
          funext q
          by_cases hq : 0 < q.2 ∧ q.2 ^ 2 + q.1 ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
          · rw [diagShellWeight1D, indicator_of_mem hq, indicator_of_mem hq]
          · rw [diagShellWeight1D, indicator_of_notMem hq, indicator_of_notMem hq]
        rw [heq]
        exact measurable_snd.indicator hs_set
      exact hw_meas.comp hpair
    have heq_f : upperShellIntegrand n k β A δ f t =
        fun u ↦ (t⁻¹) ^ k * ∫ r : Fin k → ℝ,
          (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
            upperShellCore n k β A δ f (r, u) := by
      funext u
      rfl
    rw [heq_f]
    exact (StronglyMeasurable.const_mul
      (StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable) _).aestronglyMeasurable
  have hG_bound : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      ∀ᵐ u ∂volume, ‖upperShellIntegrand n k β A δ f t u‖ ≤ dom u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 1 := ht.2.le
    refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp [dom, upperShellIntegrand]
    by_cases hu : u ∈ ubox
    · rw [indicator_of_mem hu, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
      have hint_w : Integrable
          (fun r : Fin k → ℝ ↦ ∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j))
          volume := by
        rw [volume_pi]
        exact Integrable.fintype_prod
          (fun j ↦ integrable_diagShellWeight1D (colOffSqSum_nonneg k u j) ht_pos)
      have h_int_r :
          |∫ r : Fin k → ℝ,
            (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
              upperShellCore n k β A δ f (r, u)| ≤
          max C 0 * ∫ r : Fin k → ℝ,
            ∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j) := by
        rw [← integral_const_mul]
        refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_w.const_mul _) (Filter.Eventually.of_forall fun r ↦ ?_))
        dsimp only
        rw [abs_mul, abs_of_nonneg
          (Finset.prod_nonneg fun j _ ↦ diagShellWeight1D_nonneg _ t _), mul_comm (max C 0)]
        by_cases hr : ∀ j : Fin k,
            0 < r j ∧ (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · have hr_box : r ∈ rbox := fun j _ ↦ by
            have hsq : (r j) ^ 2 ≤ 4 := by nlinarith [(hr j).2.2, colOffSqSum_nonneg k u j]
            exact ⟨(hr j).1.le, by nlinarith [(hr j).1]⟩
          have hle : |upperShellCore n k β A δ f (r, u)| ≤ max C 0 :=
            le_trans (hC (r, u) ⟨hr_box, hu⟩) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_left hle
            (Finset.prod_nonneg fun j _ ↦ diagShellWeight1D_nonneg _ t _)
        · push Not at hr
          obtain ⟨j₀, hj₀⟩ := hr
          have hw0 : diagShellWeight1D (colOffSqSum k u j₀) t (r j₀) = 0 := by
            have hnot : ¬ (0 < r j₀ ∧
                (r j₀) ^ 2 + colOffSqSum k u j₀ ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
              fun h' ↦ hj₀ h'.1 h'.2
            rw [diagShellWeight1D, indicator_of_notMem hnot]
          have hprod0 : (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) hw0
          rw [hprod0, zero_mul, zero_mul]
      have hmass :
          (t⁻¹) ^ k * ∫ r : Fin k → ℝ,
              ∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j) ≤
            (3 / 2 : ℝ) ^ k := by
        have hpow : (t⁻¹) ^ k = ∏ _j : Fin k, t⁻¹ := by simp
        rw [volume_pi, integral_fintype_prod_eq_prod
          (fun j x ↦ diagShellWeight1D (colOffSqSum k u j) t x),
          hpow, ← Finset.prod_mul_distrib]
        calc
          ∏ j : Fin k, t⁻¹ * ∫ x : ℝ, diagShellWeight1D (colOffSqSum k u j) t x
            ≤ ∏ _j : Fin k, (3 / 2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le)
                (integral_nonneg fun _ ↦ diagShellWeight1D_nonneg _ t _)) fun j _ ↦
                integral_diagShellWeight1D_le (colOffSqSum_nonneg k u j) ht_pos ht_le
          _ = (3 / 2 : ℝ) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        (t⁻¹) ^ k * |∫ r : Fin k → ℝ, _|
          ≤ (t⁻¹) ^ k * (max C 0 * ∫ r : Fin k → ℝ, _) :=
            mul_le_mul_of_nonneg_left h_int_r (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)
        _ = max C 0 * ((t⁻¹) ^ k * ∫ r : Fin k → ℝ, _) := by ring
        _ ≤ max C 0 * (3 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hmass (le_max_right _ _)
        _ = M_dom := rfl
    · rw [indicator_of_notMem hu, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
      have hzero : ∀ r : Fin k → ℝ,
          (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
            upperShellCore n k β A δ f (r, u) = 0 := by
        intro r
        have hnot : ¬ ∀ j : Fin k,
            0 < r j ∧ (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2) := by
          intro hall
          apply hu
          intro q _
          have hle : (u q) ^ 2 ≤ colOffSqSum k u q.1.2 := by
            rw [colOffSqSum_def]
            exact Finset.single_le_sum
              (f := fun i : {i : Fin k // i < q.1.2} ↦ (u ⟨(i.1, q.1.2), i.2⟩) ^ 2)
              (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ (⟨q.1.1, q.2⟩ : {i : Fin k // i < q.1.2}))
          have hsq : (u q) ^ 2 ≤ 4 := by nlinarith [hle, (hall q.1.2).2.2, sq_nonneg (r q.1.2)]
          exact mem_Icc.mpr (abs_le.mp (by nlinarith [abs_nonneg (u q), sq_abs (u q)]))
        push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        have hw0 : diagShellWeight1D (colOffSqSum k u j₀) t (r j₀) = 0 := by
          have hnot' : ¬ (0 < r j₀ ∧
              (r j₀) ^ 2 + colOffSqSum k u j₀ ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
            fun h' ↦ hj₀ h'.1 h'.2
          rw [diagShellWeight1D, indicator_of_notMem hnot']
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, zero_mul]
      simp [hzero]
  have hae_not_bd : ∀ᵐ u : strictUpperTriangle k → ℝ ∂volume,
      u ∉ strictUpperSupport k \ openStrictUpperSupport k := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using volume_strictUpperSupport_diff_open_eq_zero k
  have hG_lim : ∀ᵐ u : strictUpperTriangle k → ℝ ∂volume,
      Tendsto (fun t : ℝ ↦ upperShellIntegrand n k β A δ f t u) (nhdsWithin 0 (Ioi 0))
        (nhds ((strictUpperSupport k).indicator
          (fun u ↦
            detCutoff δ (((upperTriangularOfStrictUpper k u)ᵀ *
              upperTriangularOfStrictUpper k u).det) *
              strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u)) u)) := by
    filter_upwards [hae_not_bd] with u hu_nbd
    by_cases hu_supp : u ∈ strictUpperSupport k
    · have hu_open : u ∈ openStrictUpperSupport k := by
        by_contra hnot
        exact hu_nbd ⟨hu_supp, hnot⟩
      have hu_col : ∀ j : Fin k, colOffSqSum k u j < 1 := fun j ↦ by
        rw [colOffSqSum_def]
        exact mem_openStrictUpperSupport_iff.mp hu_open j
      rw [indicator_of_mem hu_supp]
      let r₀ : Fin k → ℝ := fun j ↦ Real.sqrt (1 - colOffSqSum k u j)
      have hr₀_mem : upperShellCore n k β A δ f (r₀, u) =
          detCutoff δ (((upperTriangularOfStrictUpper k u)ᵀ *
            upperTriangularOfStrictUpper k u).det) *
            strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) := by
        dsimp [upperShellCore, r₀]
        rw [upperMat_sqrt_eq, strictUpperDensity_def]
        have hdiag_eq : ∀ j : Fin k, Real.sqrt (1 - colOffSqSum k u j) =
            upperTriangularOfStrictUpper k u j j := fun j ↦ by
          rw [upperTriangularOfStrictUpper_apply_diag, ← colOffSqSum_def]
        simp_rw [hdiag_eq]
        ring
      rw [← hr₀_mem]
      have hcore_u : Continuous (fun r : Fin k → ℝ ↦ upperShellCore n k β A δ f (r, u)) :=
        hcore_cont.comp (continuous_id.prodMk continuous_const)
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let B : ℝ := |upperShellCore n k β A δ f (r₀, u)| + 1
      have hB : 0 < B := by positivity
      let ε₁ : ℝ := ε / (2 * ((3 / 2 : ℝ) ^ k + 1))
      have hε₁ : 0 < ε₁ := by positivity
      have hη := Metric.tendsto_nhds.mp (hcore_u.continuousAt (x := r₀)).tendsto ε₁ hε₁
      rw [Metric.eventually_nhds_iff] at hη
      obtain ⟨ρ, hρ_pos, hρ⟩ := hη
      have hev_prod : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          |(1 + t / 2) ^ k - 1| * B < ε / 2 := by
        have hcont_m : Continuous (fun t : ℝ ↦ |(1 + t / 2) ^ k - 1| * B) := by fun_prop
        have hlim_m : Tendsto (fun t : ℝ ↦ |(1 + t / 2) ^ k - 1| * B)
            (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa using (hcont_m.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (Metric.tendsto_nhds.mp hlim_m (ε / 2) (half_pos hε)).mono fun t ht ↦ by
          simpa [Real.dist_eq, abs_of_pos hB] using ht
      have hev_b : ∀ j : Fin k, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j) - r₀ j < ρ := by
        intro j
        have hcont_b : Continuous (fun t : ℝ ↦
            Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j) - r₀ j) := by fun_prop
        have hlim_b : Tendsto (fun t : ℝ ↦
            Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j) - r₀ j)
            (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa [r₀] using (hcont_b.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (Metric.tendsto_nhds.mp hlim_b ρ hρ_pos).mono fun t ht ↦ by
          simpa [Real.dist_eq] using lt_of_le_of_lt (le_abs_self _) ht
      have hev_ioo : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      have hev_all : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          t ∈ Ioo (0 : ℝ) 1 ∧ |(1 + t / 2) ^ k - 1| * B < ε / 2 ∧
            ∀ j : Fin k, Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j) - r₀ j < ρ :=
        hev_ioo.and (hev_prod.and (eventually_all.mpr hev_b))
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev_all
      obtain ⟨γ, hγ_pos, hγ⟩ := hev_all
      refine ⟨γ, hγ_pos, fun {t} ht_mem ht_dist ↦ ?_⟩
      obtain ⟨⟨ht_pos, ht_lt1⟩, hmass_err, hb_close⟩ := hγ ⟨ht_dist, ht_mem⟩
      let w : (Fin k → ℝ) → ℝ := fun r ↦
        ∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)
      have hw_nn : ∀ r, 0 ≤ w r := fun r ↦
        Finset.prod_nonneg fun j _ ↦ diagShellWeight1D_nonneg _ t _
      have hw_int : Integrable w volume := by
        rw [volume_pi]
        exact Integrable.fintype_prod
          (fun j ↦ integrable_diagShellWeight1D (colOffSqSum_nonneg k u j) ht_pos)
      have hmass_eq : (t⁻¹) ^ k * ∫ r : Fin k → ℝ, w r = (1 + t / 2) ^ k := by
        dsimp [w]
        have hpow : (t⁻¹) ^ k = ∏ _j : Fin k, t⁻¹ := by simp
        rw [volume_pi, integral_fintype_prod_eq_prod
          (fun j x ↦ diagShellWeight1D (colOffSqSum k u j) t x),
          hpow, ← Finset.prod_mul_distrib]
        have heq_f : ∀ j : Fin k,
            t⁻¹ * ∫ x : ℝ, diagShellWeight1D (colOffSqSum k u j) t x = 1 + t / 2 := fun j ↦
          integral_diagShellWeight1D_of_lt_one (hu_col j) ht_pos
        simp [heq_f]
      have hint_core : Integrable
          (fun r : Fin k → ℝ ↦ w r * upperShellCore n k β A δ f (r, u)) volume := by
        have hbox_r : IsCompact (univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 2) := hrbox_comp
        have hmeas_w : Measurable w :=
          Finset.measurable_prod _ fun j _ ↦
            (measurable_diagShellWeight1D (colOffSqSum k u j) t).comp (measurable_pi_apply j)
        have heq_ind : (fun r ↦ w r * upperShellCore n k β A δ f (r, u)) =
            rbox.indicator (fun r ↦ w r * upperShellCore n k β A δ f (r, u)) := by
          funext r
          by_cases hr : r ∈ rbox
          · rw [indicator_of_mem hr]
          · rw [indicator_of_notMem hr]
            have h0 : w r = 0 := by
              by_contra hne
              apply hr
              intro j _
              have hmem : r j ∈ Icc (Real.sqrt (1 - colOffSqSum k u j))
                  (Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j)) := by
                by_contra hn
                exact hne (Finset.prod_eq_zero (Finset.mem_univ j)
                  (diagShellWeight1D_eq_zero_of_not_mem_Icc (hu_col j) ht_pos hn))
              have h1 : 0 ≤ r j := le_trans (Real.sqrt_nonneg _) hmem.1
              have h2 : r j ≤ 2 := by
                refine le_trans hmem.2 ?_
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                refine Real.sqrt_le_sqrt ?_
                nlinarith [colOffSqSum_nonneg k u j]
              exact ⟨h1, h2⟩
            rw [h0, zero_mul]
        rw [heq_ind]
        refine (Measure.integrableOn_of_bounded (M := 2 ^ k * max C 0)
          hrbox_comp.measure_lt_top.ne (hmeas_w.mul hcore_u.measurable).aestronglyMeasurable
          ?_).integrable_indicator hrbox_comp.measurableSet
        filter_upwards [ae_restrict_mem hrbox_comp.measurableSet] with r hr
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn r)]
        have hw_le : w r ≤ 2 ^ k := by
          calc
            w r ≤ ∏ _j : Fin k, (2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ diagShellWeight1D_nonneg _ t _) fun j _ ↦ ?_
              by_cases hj : 0 < r j ∧
                  (r j) ^ 2 + colOffSqSum k u j ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
              · rw [diagShellWeight1D, indicator_of_mem hj]
                exact (hr j (mem_univ j)).2
              · rw [diagShellWeight1D, indicator_of_notMem hj]
                norm_num
            _ = 2 ^ k := by simp
        have hcu_le : |upperShellCore n k β A δ f (r, u)| ≤ max C 0 := by
          by_cases hu_box : u ∈ ubox
          · exact le_trans (hC (r, u) ⟨hr, hu_box⟩) (le_max_left _ _)
          · exfalso
            apply hu_box
            intro q _
            have hle : (u q) ^ 2 ≤
                ∑ i : {i : Fin k // i < q.1.2}, (u ⟨(i.1, q.1.2), i.2⟩) ^ 2 :=
              Finset.single_le_sum
                (f := fun i : {i : Fin k // i < q.1.2} ↦ (u ⟨(i.1, q.1.2), i.2⟩) ^ 2)
                (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ (⟨q.1.1, q.2⟩ : {i : Fin k // i < q.1.2}))
            have hsq : (u q) ^ 2 ≤ 1 :=
              hle.trans (mem_strictUpperSupport_iff.mp hu_supp q.1.2)
            exact mem_Icc.mpr (abs_le.mp (by nlinarith [abs_nonneg (u q), sq_abs (u q)]))
        exact mul_le_mul hw_le hcu_le (abs_nonneg _) (by positivity)
      have hsplit :
          upperShellIntegrand n k β A δ f t u - upperShellCore n k β A δ f (r₀, u) =
            ((t⁻¹) ^ k * ∫ r : Fin k → ℝ,
                w r * (upperShellCore n k β A δ f (r, u) - upperShellCore n k β A δ f (r₀, u))) +
              (((1 + t / 2) ^ k - 1) * upperShellCore n k β A δ f (r₀, u)) := by
        dsimp [upperShellIntegrand]
        have heq_sub :
            (fun r : Fin k → ℝ ↦
              w r * (upperShellCore n k β A δ f (r, u) - upperShellCore n k β A δ f (r₀, u))) =
            fun r ↦ w r * upperShellCore n k β A δ f (r, u) -
              w r * upperShellCore n k β A δ f (r₀, u) := by
          funext r; ring
        rw [heq_sub, integral_sub hint_core (hw_int.mul_const _), integral_mul_const,
          mul_sub, ← mul_assoc, hmass_eq]
        ring
      have herr1 :
          |(t⁻¹) ^ k * ∫ r : Fin k → ℝ,
              w r * (upperShellCore n k β A δ f (r, u) -
                upperShellCore n k β A δ f (r₀, u))| ≤ ε / 2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
        have h_int_err :
            |∫ r : Fin k → ℝ,
              w r * (upperShellCore n k β A δ f (r, u) -
                upperShellCore n k β A δ f (r₀, u))| ≤
            ∫ r : Fin k → ℝ, ε₁ * w r := by
          refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hw_int.const_mul _) (Filter.Eventually.of_forall fun r ↦ ?_))
          dsimp only
          rw [abs_mul, abs_of_nonneg (hw_nn r), mul_comm ε₁]
          by_cases hwr : w r = 0
          · simp [hwr]
          · have hdist : dist r r₀ < ρ := by
              rw [dist_pi_lt_iff hρ_pos]
              intro j
              have hmem : r j ∈ Icc (r₀ j) (Real.sqrt ((1 + t) ^ 2 - colOffSqSum k u j)) := by
                by_contra hn
                exact hwr (Finset.prod_eq_zero (Finset.mem_univ j)
                  (diagShellWeight1D_eq_zero_of_not_mem_Icc (hu_col j) ht_pos hn))
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
              exact lt_of_le_of_lt (sub_le_sub_right hmem.2 (r₀ j)) (hb_close j)
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hρ hdist).le)
              (hw_nn r)
        rw [integral_const_mul] at h_int_err
        have hmass_le : (1 + t / 2) ^ k ≤ (3 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        calc
          (t⁻¹) ^ k * |∫ r : Fin k → ℝ, _|
            ≤ (t⁻¹) ^ k * (ε₁ * ∫ r : Fin k → ℝ, w r) :=
              mul_le_mul_of_nonneg_left h_int_err (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)
          _ = ε₁ * ((t⁻¹) ^ k * ∫ r : Fin k → ℝ, w r) := by ring
          _ = ε₁ * (1 + t / 2) ^ k := by rw [hmass_eq]
          _ ≤ ε₁ * (3 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hmass_le hε₁.le
          _ ≤ ε₁ * ((3 / 2 : ℝ) ^ k + 1) := by
              exact mul_le_mul_of_nonneg_left (by linarith) hε₁.le
          _ = ε / 2 := by dsimp [ε₁]; field_simp
      have herr2 : |((1 + t / 2) ^ k - 1) * upperShellCore n k β A δ f (r₀, u)| < ε / 2 := by
        rw [abs_mul]
        calc
          |(1 + t / 2) ^ k - 1| * |upperShellCore n k β A δ f (r₀, u)|
            ≤ |(1 + t / 2) ^ k - 1| * B := by
              refine mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (abs_nonneg _)
          _ < ε / 2 := hmass_err
      rw [Real.dist_eq, hsplit]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    · rw [indicator_of_notMem hu_supp]
      rw [mem_strictUpperSupport_iff] at hu_supp
      push Not at hu_supp
      obtain ⟨j₀, hj₀⟩ := hu_supp
      rw [← colOffSqSum_def] at hj₀
      have hlt_lim : Tendsto (fun t : ℝ ↦ (1 + t) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hev_lt : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), (1 + t) ^ 2 < colOffSqSum k u j₀ :=
        hlt_lim.eventually (Iio_mem_nhds hj₀)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_lt] with t ht_lt
      symm
      dsimp [upperShellIntegrand]
      have hzero : ∀ r : Fin k → ℝ,
          (∏ j : Fin k, diagShellWeight1D (colOffSqSum k u j) t (r j)) *
            upperShellCore n k β A δ f (r, u) = 0 := by
        intro r
        have hw0 : diagShellWeight1D (colOffSqSum k u j₀) t (r j₀) = 0 := by
          have hnot : ¬ (0 < r j₀ ∧
              (r j₀) ^ 2 + colOffSqSum k u j₀ ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :=
            fun h' ↦ not_lt_of_ge h'.2.2 (by nlinarith [sq_nonneg (r j₀)])
          rw [diagShellWeight1D, indicator_of_notMem hnot]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hw0, zero_mul]
      simp [hzero]
  rw [← integral_indicator (measurableSet_strictUpperSupport k)]
  exact tendsto_integral_filter_of_dominated_convergence dom hG_meas hG_bound hdom_int hG_lim

/-- Truncated fixed-`δ` unnormalized integral identity for `gramSchmidtR` (used to prove
Theorem 5 by passing `δ → 0⁺`). -/
theorem integral_boltzmannWeight_detCutoff_gramSchmidtR
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {δ : ℝ} (hδ : 0 < δ) {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    (MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ X, boltzmannWeight n k β A X *
          (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X))
          ∂uniformSpinProdMeasure n k =
      ∫ u in strictUpperSupport k,
        detCutoff δ (((upperTriangularOfStrictUpper k u)ᵀ *
          upperTriangularOfStrictUpper k u).det) *
          strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) := by
  have hn : NeZero n := ⟨by omega⟩
  let Φ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun v ↦
    boltzmannWeight n k β A (vecsToMatrix v) *
      (detCutoff δ (((vecsToMatrix v)ᵀ * vecsToMatrix v).det) *
        f (gramSchmidtR (vecsToMatrix v)))
  have hΦ_cont : Continuous Φ :=
    ((continuous_boltzmannWeight n k β A).comp continuous_vecsToMatrix).mul
      ((continuous_detCutoff_mul_comp_gramSchmidtR hδ hf).comp continuous_vecsToMatrix)
  have hlim_lhs :
      Tendsto
        (fun t : ℝ ↦
          (t⁻¹) ^ k * ∫ v : Fin k → EuclideanSpace ℝ (Fin n),
            (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) * Φ v)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X *
            (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X))
            ∂uniformSpinProdMeasure n k)) := by
    have h := tendsto_one_div_pow_integral_cols_shell n k hΦ_cont
    have hmap :
        (∫ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Φ (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))
          ∂Measure.pi fun _ ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        ∫ X, boltzmannWeight n k β A X *
          (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X))
          ∂uniformSpinProdMeasure n k := by
      have hgm : AEStronglyMeasurable
          (fun X : Matrix (Fin n) (Fin k) ℝ ↦ boltzmannWeight n k β A X *
            (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X)))
          (Measure.map colsToMatrix
            (Measure.pi fun _ ↦
              TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :=
        ((continuous_boltzmannWeight n k β A).mul
          (continuous_detCutoff_mul_comp_gramSchmidtR hδ hf)).aestronglyMeasurable
      rw [uniformSpinProdMeasure_def, integral_map measurable_colsToMatrix.aemeasurable hgm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [Φ, vecsToMatrix_cols_eq_colsToMatrix]
    rwa [hmap] at h
  have hlim_lhs' :
      Tendsto
        (fun t : ℝ ↦
          ∫ u : strictUpperTriangle k → ℝ, upperShellIntegrand n k β A δ f t u)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X *
            (detCutoff δ ((Xᵀ * X).det) * f (gramSchmidtR X))
            ∂uniformSpinProdMeasure n k)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact integral_boltzmannWeight_detCutoff_shell_eq hk β A hδ hf ht.1 ht.2.le
  exact tendsto_nhds_unique hlim_lhs'
    (tendsto_integral_upperShellIntegrand (n := n) β A δ hf)

end Papers.arxiv_2506_02220

end
