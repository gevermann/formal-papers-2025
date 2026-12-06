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

public import Papers.arxiv_2506_02220.HomogeneousDensity
public import Papers.arxiv_2506_02220.ProductShellLimits

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Exact Distribution of the Gram Matrix in the Spherically Lifted Spin Model

This module establishes Theorem 4 of the paper: the exact integral representation and pushforward
measure of the Gram matrix $S = X^{\top} X$ under the $n$-vector spherical spin model in the
over-parameterized regime $n \ge k + 1$, together with the resulting almost-sure positive
definiteness of $X^{\top} X$ under both `boltzmannMeasure` and `uniformSpinProdMeasure`.

## Main declarations

- **Column-wise matrix identifications**: `vecsToMatrix`, `vecsToMatrix_def`,
  `vecsToMatrix_apply`, `continuous_vecsToMatrix`, `vecsToMatrix_cols_eq_colsToMatrix`,
  `transpose_vecsToMatrix_mul_vecsToMatrix_diag`, `colsRowsEquiv`, `colsRowsEquiv_def`,
  `colsRowsEquiv_apply`, `volume_preserving_colsRowsEquiv`.
- **Gram matrix distribution (Theorem 4)**: `integral_boltzmannWeight_gram`,
  `partitionFunction_eq_integral_strictLowerDensity`, `integral_boltzmannMeasure_gram`,
  `boltzmannMeasure_map_gram`.
- **Almost-sure positive definiteness**: `ae_transpose_mul_self_posDef_boltzmannMeasure`,
  `ae_transpose_mul_self_posDef_uniformSpinProdMeasure`.

## Source correspondence

- `main.tex` (Theorem 4, Equations (6)-(7), lines 142-164):
  `integral_boltzmannWeight_gram`, `partitionFunction_eq_integral_strictLowerDensity`,
  `integral_boltzmannMeasure_gram`, `boltzmannMeasure_map_gram`,
  `ae_transpose_mul_self_posDef_boltzmannMeasure`,
  `ae_transpose_mul_self_posDef_uniformSpinProdMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Column-wise Matrix Identifications -/

/-- Concatenate `k` vectors in `EuclideanSpace ℝ (Fin n)` column-wise into an `n × k` real
matrix. -/
def vecsToMatrix {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun a i ↦ (v i).ofLp a

/-- Definitional unfolding lemma for `vecsToMatrix`. -/
theorem vecsToMatrix_def {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    vecsToMatrix v = Matrix.of fun a i ↦ (v i).ofLp a := by
  rw [vecsToMatrix]

/-- Entrywise evaluation of `vecsToMatrix`. -/
@[simp]
theorem vecsToMatrix_apply {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n))
    (a : Fin n) (i : Fin k) :
    vecsToMatrix v a i = (v i).ofLp a := by
  rw [vecsToMatrix_def]
  rfl

/-- Applying `vecsToMatrix` to unit-sphere vectors recovers `colsToMatrix`. -/
theorem vecsToMatrix_cols_eq_colsToMatrix {n k : ℕ}
    (x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    vecsToMatrix (fun i ↦ (x i : EuclideanSpace ℝ (Fin n))) = colsToMatrix x := by
  ext a i
  simp [colsToMatrix_apply]

/-- `vecsToMatrix` is continuous. -/
@[fun_prop]
theorem continuous_vecsToMatrix {n k : ℕ} :
    Continuous (@vecsToMatrix n k) := by
  refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
  have h : (fun v : Fin k → EuclideanSpace ℝ (Fin n) ↦ vecsToMatrix v a i) =
      fun v ↦ (v i).ofLp a := by
    funext v
    exact vecsToMatrix_apply v a i
  rw [h]
  exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp (continuous_apply i)

/-- Each diagonal entry of `(vecsToMatrix v)ᵀ * vecsToMatrix v` equals `‖v i‖ ^ 2`. -/
theorem transpose_vecsToMatrix_mul_vecsToMatrix_diag {n k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    ((vecsToMatrix v)ᵀ * vecsToMatrix v) i i = ‖v i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Matrix.mul_apply, sq]

/-- Volume-preserving measurable equivalence identifying `Fin k → EuclideanSpace ℝ (Fin n)`
with `Matrix (Fin n) (Fin k) ℝ` column-wise. -/
def colsRowsEquiv (n k : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin n)) ≃ᵐ Matrix (Fin n) (Fin k) ℝ :=
  (((vecsRowsEquiv k n).trans
    (Matrix.ofMeasurableEquiv (Fin k) (Fin n) ℝ).symm).trans
    (((MeasurableEquiv.piCurry (fun _ : Fin k ↦ fun _ : Fin n ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin k ↦ ℝ)
        ((Equiv.sigmaEquivProd (Fin k) (Fin n)).trans
          ((Equiv.prodComm (Fin k) (Fin n)).trans
            (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm)))).trans
      ((MeasurableEquiv.piCurry (fun _ : Fin n ↦ fun _ : Fin k ↦ ℝ)).trans
        (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ))))

/-- Definitional unfolding lemma for `colsRowsEquiv`. -/
theorem colsRowsEquiv_def (n k : ℕ) :
    colsRowsEquiv n k =
      (((vecsRowsEquiv k n).trans
        (Matrix.ofMeasurableEquiv (Fin k) (Fin n) ℝ).symm).trans
        (((MeasurableEquiv.piCurry (fun _ : Fin k ↦ fun _ : Fin n ↦ ℝ)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin k ↦ ℝ)
            ((Equiv.sigmaEquivProd (Fin k) (Fin n)).trans
              ((Equiv.prodComm (Fin k) (Fin n)).trans
                (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm)))).trans
          ((MeasurableEquiv.piCurry (fun _ : Fin n ↦ fun _ : Fin k ↦ ℝ)).trans
            (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℝ)))) := by
  rw [colsRowsEquiv]

/-- Applying `colsRowsEquiv n k` yields `vecsToMatrix`. -/
@[simp]
theorem colsRowsEquiv_apply (n k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    colsRowsEquiv n k v = vecsToMatrix v := by
  ext a i
  rw [colsRowsEquiv_def, vecsToMatrix_apply]
  let e : (_ : Fin k) × Fin n ≃ (_ : Fin n) × Fin k :=
    (Equiv.sigmaEquivProd (Fin k) (Fin n)).trans
      ((Equiv.prodComm (Fin k) (Fin n)).trans (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm)
  simp only [MeasurableEquiv.trans_apply, Matrix.ofMeasurableEquiv_apply, Matrix.of_apply,
    MeasurableEquiv.coe_piCurry]
  have he : (⟨a, i⟩ : (_ : Fin n) × Fin k) = e ⟨i, a⟩ := rfl
  change (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin k ↦ ℝ) e) _ ⟨a, i⟩ = _
  rw [he, MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_piCurry_symm,
    Matrix.coe_ofMeasurableEquiv_symm]
  exact vecsRowsEquiv_apply k n v i a

/-- `colsRowsEquiv n k` preserves Lebesgue measure (`volume`). -/
theorem volume_preserving_colsRowsEquiv (n k : ℕ) :
    MeasurePreserving (colsRowsEquiv n k) volume volume := by
  rw [colsRowsEquiv_def]
  have h1 := volume_preserving_vecsRowsEquiv k n
  have h2 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin k) (Fin n) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin k) (Fin n) ℝ)
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun _ : Fin k ↦ fun _ : Fin n ↦ ℝ)).symm volume volume := by
    simpa only [volume_pi] using (TauCeti.measurePreserving_piCurry
      (fun _ : Fin k ↦ fun _ : Fin n ↦ (volume : Measure ℝ))).symm
      (MeasurableEquiv.piCurry (fun _ : Fin k ↦ fun _ : Fin n ↦ ℝ))
  have h4 := volume_measurePreserving_piCongrLeft (fun _ : (_ : Fin n) × Fin k ↦ ℝ)
    ((Equiv.sigmaEquivProd (Fin k) (Fin n)).trans
      ((Equiv.prodComm (Fin k) (Fin n)).trans (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm))
  have h5 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun _ : Fin n ↦ fun _ : Fin k ↦ ℝ)) volume volume := by
    simpa only [volume_pi] using TauCeti.measurePreserving_piCurry
      (fun _ : Fin n ↦ fun _ : Fin k ↦ (volume : Measure ℝ))
  exact (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℝ).comp
    (h5.comp (h4.comp (h3.comp (h2.comp h1))))

/-! ### Private Shell-Limit Helpers for Theorem 4 -/

private theorem continuous_transpose_mul_self (n k : ℕ) :
    Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

private theorem prod_le_one_of_nonneg_of_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))).trans <| by
        simpa using ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))

private theorem prod_setIndicator_one_le_one {ι α : Type*} (s : Finset ι) (A : Set α)
    (x : ι → α) : (∏ i ∈ s, A.indicator (fun _ ↦ (1 : ℝ)) (x i)) ≤ 1 := by
  classical
  exact prod_le_one_of_nonneg_of_le_one s
    (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun i _ ↦ by by_cases hx : x i ∈ A <;> simp [hx])

private theorem prod_indicator_eq_zero_of_not_forall {ι α : Type*} [Fintype ι] (S : Set α)
    {x : ι → α} (hx : ¬ ∀ i : ι, x i ∈ S) :
    (∏ i : ι, S.indicator (fun _ ↦ (1 : ℝ)) (x i)) = 0 := by
  push Not at hx
  obtain ⟨i₀, hi₀⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)

private theorem prod_indicator_one_eq {ι α : Type*} [Fintype ι] (S : Set α) :
    (fun x : ι → α ↦ ∏ i : ι, S.indicator (fun _ ↦ (1 : ℝ)) (x i)) =
      (univ.pi fun _ : ι ↦ S).indicator (fun _ ↦ (1 : ℝ)) := by
  classical
  funext x
  by_cases hx : ∀ i : ι, x i ∈ S
  · rw [indicator_of_mem (mem_univ_pi.mpr hx)]
    exact Finset.prod_eq_one fun i _ ↦ indicator_of_mem (hx i) _
  · rw [indicator_of_notMem (fun h ↦ hx (mem_univ_pi.mp h)),
      prod_indicator_eq_zero_of_not_forall S hx]

private theorem integrable_prod_Icc_indicator (k : ℕ) (a b : ℝ) :
    Integrable
      (fun d : Fin k → ℝ ↦ ∏ i : Fin k, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (d i))
      volume := by
  rw [prod_indicator_one_eq]
  have hlt : (volume (univ.pi fun _ : Fin k ↦ Icc a b)) < ⊤ :=
    (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc).measure_lt_top
  exact (integrableOn_const (hs := hlt.ne)).integrable_indicator
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private theorem shell_diag_mass (k : ℕ) {t : ℝ} (ht_pos : 0 < t) :
    (t⁻¹) ^ k * ∫ d : Fin k → ℝ,
        ∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i) =
      (2 + t) ^ k := by
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ (x : ℝ) ↦
    (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) x)]
  simp only [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
    Real.volume_Icc, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by nlinarith), ← mul_pow]
  congr 1; field_simp; ring

private theorem eventually_one_add_sq_sub_one_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 ∧ (1 + t) ^ 2 - 1 < δ :=
  Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) <| nhdsWithin_le_nhds <|
    (isOpen_lt (by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ 2 - 1) continuous_const).mem_nhds
      (by simpa using hδ)

private theorem dist_ones_lt_of_mem_Icc_one_add_sq {k : ℕ} {d : Fin k → ℝ} {t δ : ℝ}
    (hδ : 0 < δ) (ht : (1 + t) ^ 2 - 1 < δ)
    (hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)) :
    dist d (fun _ : Fin k ↦ (1 : ℝ)) < δ := by
  rw [dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd i).1)]
  linarith [(hd i).2]

/-- Continuous radial cutoff equal to `1` on `(-∞, 2]` and `0` on `[3, ∞)`. -/
private def radialCutoff (r : ℝ) : ℝ :=
  max 0 (min 1 (3 - r))

private theorem radialCutoff_nonneg (r : ℝ) : 0 ≤ radialCutoff r :=
  le_max_left _ _

private theorem radialCutoff_le_one (r : ℝ) : radialCutoff r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem continuous_radialCutoff : Continuous radialCutoff := by
  unfold radialCutoff
  fun_prop

private theorem radialCutoff_eq_one_of_le_two {r : ℝ} (hr : r ≤ 2) : radialCutoff r = 1 := by
  dsimp [radialCutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Splitting of `TauCeti.upperTriangle k` into diagonal `Fin k` and
`TauCeti.strictLowerTriangle k`. -/
private def upperTriangleEquiv (k : ℕ) :
    Fin k ⊕ TauCeti.strictLowerTriangle k ≃ TauCeti.upperTriangle k where
  toFun
    | Sum.inl i => ⟨(i, i), le_rfl⟩
    | Sum.inr p => ⟨(p.1.2, p.1.1), le_of_lt p.2⟩
  invFun ij :=
    if h : ij.1.1 = ij.1.2 then Sum.inl ij.1.1
    else Sum.inr ⟨(ij.1.2, ij.1.1), lt_of_le_of_ne ij.2 h⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr ⟨⟨i, j⟩, hji⟩ => by simp [ne_of_lt hji]
  right_inv ij := by
    obtain ⟨⟨a, b⟩, hab⟩ := ij
    by_cases h : a = b
    · subst h; simp
    · simp [h]

/-- Reconstruct a symmetric matrix from diagonal entries `d : Fin k → ℝ` and strictly
lower-triangular entries `L : TauCeti.strictLowerTriangle k → ℝ`. -/
private def symmFromDiagStrictLower (k : ℕ) (d : Fin k → ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
  (TauCeti.symmetricCoordinates k).symm
    ((MeasurableEquiv.piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ)
      (upperTriangleEquiv k))
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin k ⊕ TauCeti.strictLowerTriangle k ↦ ℝ)).symm (d, L)))

private theorem coe_symmFromDiagStrictLower_diag (k : ℕ)
    (d : Fin k → ℝ) (L : TauCeti.strictLowerTriangle k → ℝ) (i : Fin k) :
    ((symmFromDiagStrictLower k d L : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
      Matrix (Fin k) (Fin k) ℝ) i i = d i := by
  dsimp [symmFromDiagStrictLower]
  rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_le k _ le_rfl]
  have heq : (⟨(i, i), le_rfl⟩ : TauCeti.upperTriangle k) = upperTriangleEquiv k (Sum.inl i) :=
    rfl
  rw [heq, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem coe_symmFromDiagStrictLower_of_lt (k : ℕ)
    (d : Fin k → ℝ) (L : TauCeti.strictLowerTriangle k → ℝ) {i j : Fin k} (hji : j < i) :
    ((symmFromDiagStrictLower k d L : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
      Matrix (Fin k) (Fin k) ℝ) i j = L ⟨(i, j), hji⟩ := by
  dsimp [symmFromDiagStrictLower]
  rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_ge k _ (le_of_lt hji)]
  have heq : (⟨(j, i), le_of_lt hji⟩ : TauCeti.upperTriangle k) =
      upperTriangleEquiv k (Sum.inr ⟨(i, j), hji⟩) := rfl
  rw [heq, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem coe_symmFromDiagStrictLower_of_gt (k : ℕ)
    (d : Fin k → ℝ) (L : TauCeti.strictLowerTriangle k → ℝ) {i j : Fin k} (hij : i < j) :
    ((symmFromDiagStrictLower k d L : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
      Matrix (Fin k) (Fin k) ℝ) i j = L ⟨(j, i), hij⟩ := by
  dsimp [symmFromDiagStrictLower]
  rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_le k _ (le_of_lt hij)]
  have heq : (⟨(i, j), le_of_lt hij⟩ : TauCeti.upperTriangle k) =
      upperTriangleEquiv k (Sum.inr ⟨(j, i), hij⟩) := rfl
  rw [heq, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem coe_symmFromDiagStrictLower_ones_eq (k : ℕ)
    (L : TauCeti.strictLowerTriangle k → ℝ) :
    ((symmFromDiagStrictLower k (fun _ ↦ 1) L :
        selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :
      Matrix (Fin k) (Fin k) ℝ) =
      (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [coe_symmFromDiagStrictLower_of_gt k _ _ hij,
      TauCeti.coe_correlationMatrix_apply_of_lt _ hij]
  · rw [coe_symmFromDiagStrictLower_diag, TauCeti.coe_correlationMatrix_apply_self]
  · rw [coe_symmFromDiagStrictLower_of_lt k _ _ hji,
      TauCeti.coe_correlationMatrix_apply_of_gt _ hji]

private theorem continuous_symmFromDiagStrictLower (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
      symmFromDiagStrictLower k p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((continuous_apply (⟨(j, i), hij⟩ : TauCeti.strictLowerTriangle k)).comp
      continuous_snd).congr fun p ↦ (coe_symmFromDiagStrictLower_of_gt k p.1 p.2 hij).symm
  · exact ((continuous_apply i).comp continuous_fst).congr fun p ↦
      (coe_symmFromDiagStrictLower_diag k p.1 p.2 i).symm
  · exact ((continuous_apply (⟨(i, j), hji⟩ : TauCeti.strictLowerTriangle k)).comp
      continuous_snd).congr fun p ↦ (coe_symmFromDiagStrictLower_of_lt k p.1 p.2 hji).symm

private def symmFromDiagStrictLowerEquiv (k : ℕ) :
    (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin k ⊕ TauCeti.strictLowerTriangle k ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ)
      (upperTriangleEquiv k))).trans
    (TauCeti.symmetricCoordinatesMeasurableEquiv k).symm

private theorem symmFromDiagStrictLowerEquiv_apply (k : ℕ)
    (p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ)) :
    symmFromDiagStrictLowerEquiv k p = symmFromDiagStrictLower k p.1 p.2 := by
  rw [symmFromDiagStrictLowerEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply,
    TauCeti.symmetricCoordinatesMeasurableEquiv_symm_coe]
  rfl

private theorem measurePreserving_symmFromDiagStrictLower (k : ℕ) :
    MeasurePreserving (symmFromDiagStrictLowerEquiv k) volume (TauCeti.symmetricLebesgue k) := by
  have hmp : MeasurePreserving
      (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
        symmFromDiagStrictLower k p.1 p.2)
      volume (TauCeti.symmetricLebesgue k) :=
    (TauCeti.measurePreserving_symmetricCoordinates_symm k).comp <|
      (volume_measurePreserving_piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ)
        (upperTriangleEquiv k)).comp
        (volume_measurePreserving_sumPiEquivProdPi_symm
          (fun _ : Fin k ⊕ TauCeti.strictLowerTriangle k ↦ ℝ))
  exact hmp.congr (symmFromDiagStrictLowerEquiv k).measurable
    (ae_of_all _ fun p ↦ (symmFromDiagStrictLowerEquiv_apply k p).symm)

private abbrev symmDiagMat (k : ℕ) (d : Fin k → ℝ) (L : TauCeti.strictLowerTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (symmFromDiagStrictLower k d L : Matrix (Fin k) (Fin k) ℝ)

private theorem continuous_symmDiagMat (k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
      symmDiagMat k p.1 p.2) :=
  continuous_subtype_val.comp (continuous_symmFromDiagStrictLower k)

/-- Smooth Wishart-Boltzmann integrand in `(d, L)` coordinates. -/
private def strictLowerShellCore (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (f : Matrix (Fin k) (Fin k) ℝ → ℝ)
    (p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ)) : ℝ :=
  wishartNormConst n k * (symmDiagMat k p.1 p.2).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
    Real.exp (β * (n : ℝ) * (A * symmDiagMat k p.1 p.2).trace) * f (symmDiagMat k p.1 p.2)

private theorem continuous_strictLowerShellCore {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    Continuous (strictLowerShellCore n k β A f) := by
  have hexp_nn : 0 ≤ ((n : ℝ) - (k : ℝ) - 1) / 2 := by
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  have hcoe := continuous_symmDiagMat k
  have hdet : Continuous (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
      (symmDiagMat k p.1 p.2).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2)) :=
    hcoe.matrix_det.rpow_const fun _ ↦ Or.inr hexp_nn
  have htr : Continuous (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
      (A * symmDiagMat k p.1 p.2).trace) :=
    (continuous_const.matrix_mul hcoe).matrix_trace
  unfold strictLowerShellCore
  fun_prop

/-- Diagonal-shell marginal integrand over `TauCeti.strictLowerTriangle k → ℝ` at width `t`. -/
private def strictLowerShellIntegrand (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (f : Matrix (Fin k) (Fin k) ℝ → ℝ) (t : ℝ)
    (L : TauCeti.strictLowerTriangle k → ℝ) : ℝ :=
  (t⁻¹) ^ k * ∫ d : Fin k → ℝ,
    (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
      ({d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
        (fun d ↦ strictLowerShellCore n k β A f (d, L)) d)

/-- Entry bound: if `symmDiagMat k d L` is positive definite and `d i ∈ [1, 4]`, then
`L p ∈ [-4, 4]` for every strictly lower-triangular index `p`. -/
private theorem mem_Lbox_of_diag_mem_Icc_of_posDef {k : ℕ} {d : Fin k → ℝ}
    {L : TauCeti.strictLowerTriangle k → ℝ} (hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) 4)
    (hpos : (symmDiagMat k d L).PosDef) :
    L ∈ (univ.pi fun _ : TauCeti.strictLowerTriangle k ↦ Icc (-4 : ℝ) 4) := by
  intro ⟨⟨i, j⟩, hji⟩ _
  let M := symmDiagMat k d L
  have hpsd : M.PosSemidef := hpos.posSemidef
  have hsymm : M j i = M i j := by
    have h := congrFun (congrFun hpsd.1 i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hLij : M i j = L ⟨(i, j), hji⟩ := coe_symmFromDiagStrictLower_of_lt k d L hji
  let u : Fin k → ℝ := Pi.single i 1 - Pi.single j 1
  let v : Fin k → ℝ := Pi.single i 1 + Pi.single j 1
  have hsub : 0 ≤ u ⬝ᵥ M.mulVec u := by simpa [u] using hpsd.dotProduct_mulVec_nonneg u
  have hadd : 0 ≤ v ⬝ᵥ M.mulVec v := by simpa [v] using hpsd.dotProduct_mulVec_nonneg v
  have hMii : M i i = d i := coe_symmFromDiagStrictLower_diag k d L i
  have hMjj : M j j = d j := coe_symmFromDiagStrictLower_diag k d L j
  simp only [u, v, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.add_apply, Pi.single_apply,
    mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hMii, hMjj, hsymm, hLij] at hsub hadd
  have hdi4 : d i ≤ 4 := (hd i).2
  have hdj4 : d j ≤ 4 := (hd j).2
  exact mem_Icc.mpr ⟨by linarith, by linarith⟩

/-- Fixed-`t` bridge identity: for `0 < t ≤ 1`, the radial-shell integral over columns equals
`∫ L, strictLowerShellIntegrand n k β A f t L`. -/
private theorem integral_boltzmannWeight_shell_eq
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    ((t⁻¹) ^ k * ∫ v : Fin k → EuclideanSpace ℝ (Fin n),
      (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) *
        (boltzmannWeight n k β A (vecsToMatrix v) * f ((vecsToMatrix v)ᵀ * vecsToMatrix v))) =
    ∫ L : TauCeti.strictLowerTriangle k → ℝ, strictLowerShellIntegrand n k β A f t L := by
  have hkn : k ≤ n := by omega
  have hcore_cont := continuous_strictLowerShellCore hk β A hf
  let hShell : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ := fun S ↦
    Real.exp (β * (n : ℝ) * (A * (S : Matrix (Fin k) (Fin k) ℝ)).trace) *
      (∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((S : Matrix (Fin k) (Fin k) ℝ) i i)))) *
      (t⁻¹) ^ k *
      (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
        ((S : Matrix (Fin k) (Fin k) ℝ) i i))
  have hmatch :
      (fun v : Fin k → EuclideanSpace ℝ (Fin n) ↦
        (t⁻¹) ^ k *
          ((∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) *
            (boltzmannWeight n k β A (vecsToMatrix v) *
              f ((vecsToMatrix v)ᵀ * vecsToMatrix v)))) =
      fun v ↦
        hShell (TauCeti.Probability.wishartGram (rowsToVecs (colsRowsEquiv n k v))) *
          f ((colsRowsEquiv n k v)ᵀ * colsRowsEquiv n k v) := by
    funext v
    rw [colsRowsEquiv_apply]
    dsimp [hShell]
    rw [coe_wishartGram_rowsToVecs, boltzmannWeight_def]
    have hprod_eq :
        (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) =
        (∏ i : Fin k,
            radialCutoff (Real.sqrt (max 0 (((vecsToMatrix v)ᵀ * vecsToMatrix v) i i)))) *
          (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
            (((vecsToMatrix v)ᵀ * vecsToMatrix v) i i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [transpose_vecsToMatrix_mul_vecsToMatrix_diag,
        max_eq_right (sq_nonneg ‖v i‖), Real.sqrt_sq (norm_nonneg (v i))]
      by_cases hv : ‖v i‖ ∈ Icc (1 : ℝ) (1 + t)
      · have hvsq : ‖v i‖ ^ 2 ∈ Icc (1 : ℝ) ((1 + t) ^ 2) :=
          ⟨by nlinarith [hv.1], by nlinarith [hv.2, norm_nonneg (v i)]⟩
        rw [indicator_of_mem hv, indicator_of_mem hvsq,
          radialCutoff_eq_one_of_le_two (by linarith [hv.2]), one_mul]
      · have hvsq : ‖v i‖ ^ 2 ∉ Icc (1 : ℝ) ((1 + t) ^ 2) := fun hm ↦
          hv ⟨by nlinarith [hm.1, norm_nonneg (v i)], by nlinarith [hm.2, norm_nonneg (v i)]⟩
        rw [indicator_of_notMem hv, indicator_of_notMem hvsq, mul_zero]
    rw [hprod_eq]
    ring
  rw [← integral_const_mul, hmatch]
  have hh_meas : Measurable hShell := by
    have hcoe : Continuous fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (S : Matrix (Fin k) (Fin k) ℝ) := continuous_subtype_val
    have htr : Continuous fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        (A * (S : Matrix (Fin k) (Fin k) ℝ)).trace :=
      (continuous_const.matrix_mul hcoe).matrix_trace
    have hrc : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        ∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((S : Matrix (Fin k) (Fin k) ℝ) i i))) :=
      Finset.measurable_prod _ fun i _ ↦
        (continuous_radialCutoff.comp
          (Real.continuous_sqrt.comp (continuous_const.max (hcoe.matrix_elem i i)))).measurable
    have hprod : Measurable fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        ∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
          ((S : Matrix (Fin k) (Fin k) ℝ) i i) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_const.indicator measurableSet_Icc).comp (hcoe.matrix_elem i i).measurable
    exact (((Real.continuous_exp.comp (continuous_const.mul htr)).measurable.mul hrc).mul
      measurable_const).mul hprod
  have hh_nn : ∀ S, 0 ≤ hShell S := by
    intro S
    have h1 : 0 ≤ ∏ i : Fin k,
        radialCutoff (Real.sqrt (max 0 ((S : Matrix (Fin k) (Fin k) ℝ) i i))) :=
      Finset.prod_nonneg fun i _ ↦ radialCutoff_nonneg _
    have h2 : 0 ≤ ∏ i : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ))
          ((S : Matrix (Fin k) (Fin k) ℝ) i i) :=
      Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    dsimp [hShell]
    positivity
  have hrows_meas : Measurable (@rowsToVecs n k) := by
    have heq : (@rowsToVecs n k) = (vecsRowsEquiv n k).symm := by
      funext X
      exact (vecsRowsEquiv_symm_apply n k X).symm
    rw [heq]
    exact (vecsRowsEquiv n k).symm.measurable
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
  have hint_X : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        hShell (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X))
      volume := by
    have hmeas_X : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        hShell (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) :=
      (hh_meas.comp (TauCeti.Probability.measurable_wishartGram.comp hrows_meas)).mul
        (hf.measurable.comp (continuous_transpose_mul_self n k).measurable)
    let g_cont : Matrix (Fin n) (Fin k) ℝ → ℝ := fun X ↦
      Real.exp (β * (n : ℝ) * (A * (Xᵀ * X)).trace) * (t⁻¹) ^ k * f (Xᵀ * X)
    have hg_cont : Continuous g_cont := by
      dsimp [g_cont]
      have hgram := continuous_transpose_mul_self n k
      fun_prop
    obtain ⟨M, hM⟩ := hxbox_comp.exists_bound_of_continuousOn hg_cont.continuousOn
    have heq_xind :
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦
          hShell (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) =
        xbox.indicator (fun X : Matrix (Fin n) (Fin k) ℝ ↦
          hShell (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X)) := by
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
        dsimp [hShell]
        rw [coe_wishartGram_rowsToVecs, h0]
        ring
    rw [heq_xind]
    refine (Measure.integrableOn_of_bounded (M := max M 0) hxbox_lt_top.ne
      hmeas_X.aestronglyMeasurable ?_).integrable_indicator hxbox_meas
    filter_upwards [ae_restrict_mem hxbox_meas] with X hX
    rw [Real.norm_eq_abs]
    dsimp [hShell]
    rw [coe_wishartGram_rowsToVecs]
    have hrc_nn : 0 ≤ ∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((Xᵀ * X) i i))) :=
      Finset.prod_nonneg fun i _ ↦ radialCutoff_nonneg _
    have hrc_le : (∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((Xᵀ * X) i i)))) ≤ 1 :=
      prod_le_one_of_nonneg_of_le_one Finset.univ
        (fun i _ ↦ radialCutoff_nonneg _) (fun i _ ↦ radialCutoff_le_one _)
    have hind_nn : 0 ≤ ∏ i : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i) :=
      Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hind_le : (∏ i : Fin k,
        (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i)) ≤ 1 :=
      prod_setIndicator_one_le_one Finset.univ (Icc (1 : ℝ) ((1 + t) ^ 2)) fun i ↦ (Xᵀ * X) i i
    have h1 :
        Real.exp (β * (n : ℝ) * (A * (Xᵀ * X)).trace) *
            (∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((Xᵀ * X) i i)))) *
            (t⁻¹) ^ k *
            (∏ i : Fin k,
              (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i)) *
            f (Xᵀ * X) =
          g_cont X *
            ((∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((Xᵀ * X) i i)))) *
            (∏ i : Fin k,
              (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i))) := by
      dsimp [g_cont]; ring
    rw [h1, abs_mul, abs_of_nonneg (mul_nonneg hrc_nn hind_nn)]
    have hprod_le :
        (∏ i : Fin k, radialCutoff (Real.sqrt (max 0 ((Xᵀ * X) i i)))) *
            (∏ i : Fin k,
              (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) ((Xᵀ * X) i i)) ≤ 1 :=
      (mul_le_mul hrc_le hind_le hind_nn zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul (le_trans (hM X hX) (le_max_left _ _)) hprod_le
      (mul_nonneg hrc_nn hind_nn) (le_max_right _ _)).trans_eq (mul_one _)
  rw [(volume_preserving_colsRowsEquiv n k).integral_comp'
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦
        hShell (TauCeti.Probability.wishartGram (rowsToVecs X)) * f (Xᵀ * X))]
  simp_rw [rowsToVecs_def] at hint_X ⊢
  rw [integral_gram_withDensity_eq_symmetricLebesgue hkn hh_meas hh_nn hf.measurable hint_X,
    ← integral_indicator (TauCeti.measurableSet_posDefMatrix k),
    ← (measurePreserving_symmFromDiagStrictLower k).integral_comp'
      (fun S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        {S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
            (S : Matrix (Fin k) (Fin k) ℝ).PosDef}.indicator
          (fun S ↦ wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            hShell S * f (S : Matrix (Fin k) (Fin k) ℝ)) S)]
  simp_rw [symmFromDiagStrictLowerEquiv_apply]
  let J : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) → ℝ := fun p ↦
    (t⁻¹) ^ k *
      ((∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (p.1 i)) *
        ({p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) |
          (symmDiagMat k p.1 p.2).PosDef}.indicator (strictLowerShellCore n k β A f) p))
  have hJ_eq :
      (fun p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) ↦
        {S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
            (S : Matrix (Fin k) (Fin k) ℝ).PosDef}.indicator
          (fun S ↦ wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            hShell S * f (S : Matrix (Fin k) (Fin k) ℝ))
          (symmFromDiagStrictLower k p.1 p.2)) = J := by
    funext p
    dsimp [J, hShell]
    by_cases hpos : (symmDiagMat k p.1 p.2).PosDef
    · rw [indicator_of_mem hpos, indicator_of_mem hpos]
      dsimp [strictLowerShellCore, symmDiagMat]
      by_cases hall : ∀ i : Fin k, p.1 i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
      · have hrc_one : (∏ i : Fin k, radialCutoff (Real.sqrt (max 0 (p.1 i)))) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hdi := hall i
          rw [max_eq_right (by linarith [hdi.1])]
          exact radialCutoff_eq_one_of_le_two <|
            (Real.sqrt_le_sqrt hdi.2).trans (by rw [Real.sqrt_sq (by linarith)]; linarith)
        simp_rw [coe_symmFromDiagStrictLower_diag]
        rw [hrc_one]; ring
      · have hzero := prod_indicator_eq_zero_of_not_forall (Icc (1 : ℝ) ((1 + t) ^ 2)) hall
        simp_rw [coe_symmFromDiagStrictLower_diag]
        rw [hzero]; ring
    · rw [indicator_of_notMem hpos, indicator_of_notMem hpos, mul_zero, mul_zero]
  rw [hJ_eq]
  let dbox : Set (Fin k → ℝ) := univ.pi fun _ : Fin k ↦ Icc (1 : ℝ) 4
  let Lbox : Set (TauCeti.strictLowerTriangle k → ℝ) :=
    univ.pi fun _ : TauCeti.strictLowerTriangle k ↦ Icc (-4 : ℝ) 4
  have hpbox_comp : IsCompact (dbox ×ˢ Lbox) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨C, hC⟩ := hpbox_comp.exists_bound_of_continuousOn hcore_cont.continuousOn
  have hint_J : Integrable J (volume.prod volume) := by
    have hopen : IsOpen {p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) |
        (symmDiagMat k p.1 p.2).PosDef} :=
      (TauCeti.isOpen_posDefMatrix k).preimage (continuous_symmFromDiagStrictLower k)
    have hmeas_J : Measurable J := by
      dsimp [J]
      refine measurable_const.mul (Measurable.mul ?_
        (hcore_cont.measurable.indicator hopen.measurableSet))
      exact Finset.measurable_prod _ fun i _ ↦
        (measurable_const.indicator measurableSet_Icc).comp
          ((measurable_pi_apply i).comp measurable_fst)
    have heq_Jind : J = (dbox ×ˢ Lbox).indicator J := by
      funext p
      by_cases hp : p ∈ dbox ×ˢ Lbox
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp]
        dsimp [J]
        by_cases hpos : (symmDiagMat k p.1 p.2).PosDef
        · by_cases hd : p.1 ∈ dbox
          · exact absurd ⟨hd, mem_Lbox_of_diag_mem_Icc_of_posDef
              (fun i ↦ hd i (mem_univ i)) hpos⟩ hp
          · have hnot : ¬ ∀ i : Fin k, p.1 i ∈ Icc (1 : ℝ) ((1 + t) ^ 2) := fun hall ↦
              hd fun i _ ↦ ⟨(hall i).1, by nlinarith [(hall i).2]⟩
            rw [prod_indicator_eq_zero_of_not_forall _ hnot, zero_mul, mul_zero]
        · rw [indicator_of_notMem hpos, mul_zero, mul_zero]
    rw [heq_Jind]
    refine (Measure.integrableOn_of_bounded (M := (t⁻¹) ^ k * max C 0)
      hpbox_comp.measure_lt_top.ne hmeas_J.aestronglyMeasurable ?_).integrable_indicator
      hpbox_comp.measurableSet
    filter_upwards [ae_restrict_mem hpbox_comp.measurableSet] with p hp
    rw [Real.norm_eq_abs]
    dsimp [J]
    rw [abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k),
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    have hif_le :
        |({p : (Fin k → ℝ) × (TauCeti.strictLowerTriangle k → ℝ) |
            (symmDiagMat k p.1 p.2).PosDef}.indicator (strictLowerShellCore n k β A f) p)| ≤
          max C 0 := by
      by_cases hpos : (symmDiagMat k p.1 p.2).PosDef
      · rw [indicator_of_mem hpos]; exact le_trans (hC p hp) (le_max_left _ _)
      · rw [indicator_of_notMem hpos]; simp
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (prod_setIndicator_one_le_one Finset.univ (Icc (1 : ℝ) ((1 + t) ^ 2)) p.1)
        hif_le (abs_nonneg _) zero_le_one)
      (pow_nonneg (inv_nonneg.mpr ht_pos.le) k) |>.trans_eq (by ring)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_J]
  refine integral_congr_ae (Filter.Eventually.of_forall fun L ↦ ?_)
  dsimp [J, strictLowerShellIntegrand]
  rw [integral_const_mul]
  congr 1

/-- Dominated convergence limit as `t → 0⁺` for
`∫ L, strictLowerShellIntegrand n k β A f t L`. -/
private theorem tendsto_integral_strictLowerShellIntegrand
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    Tendsto
      (fun t : ℝ ↦
        ∫ L : TauCeti.strictLowerTriangle k → ℝ, strictLowerShellIntegrand n k β A f t L)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ L in strictLowerSupport k,
        strictLowerDensity n k β A L *
          f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ))) := by
  have hcore_cont := continuous_strictLowerShellCore hk β A hf
  let dbox : Set (Fin k → ℝ) := univ.pi fun _ : Fin k ↦ Icc (1 : ℝ) 4
  let Lbox : Set (TauCeti.strictLowerTriangle k → ℝ) :=
    univ.pi fun _ : TauCeti.strictLowerTriangle k ↦ Icc (-4 : ℝ) 4
  have hLbox_comp : IsCompact Lbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdbox_comp : IsCompact dbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ :=
    (hdbox_comp.prod hLbox_comp).exists_bound_of_continuousOn hcore_cont.continuousOn
  let M_dom : ℝ := max C 0 * (3 : ℝ) ^ k
  let dom : (TauCeti.strictLowerTriangle k → ℝ) → ℝ := Lbox.indicator (fun _ ↦ M_dom)
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (hs := hLbox_comp.measure_lt_top.ne)).integrable_indicator
      hLbox_comp.measurableSet
  have hG_meas : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      AEStronglyMeasurable (strictLowerShellIntegrand n k β A f t) volume := by
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    have hopen : IsOpen {p : (TauCeti.strictLowerTriangle k → ℝ) × (Fin k → ℝ) |
        (symmDiagMat k p.2 p.1).PosDef} :=
      (TauCeti.isOpen_posDefMatrix k).preimage
        ((continuous_symmFromDiagStrictLower k).comp continuous_swap)
    have hm : Measurable (fun p : (TauCeti.strictLowerTriangle k → ℝ) × (Fin k → ℝ) ↦
        (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (p.2 i)) *
          ({p : (TauCeti.strictLowerTriangle k → ℝ) × (Fin k → ℝ) |
            (symmDiagMat k p.2 p.1).PosDef}.indicator
            (fun p ↦ strictLowerShellCore n k β A f (p.2, p.1)) p)) := by
      refine Measurable.mul ?_
        ((hcore_cont.measurable.comp measurable_swap).indicator hopen.measurableSet)
      exact Finset.measurable_prod _ fun i _ ↦
        (measurable_const.indicator measurableSet_Icc).comp
          ((measurable_pi_apply i).comp measurable_snd)
    have heq_f : strictLowerShellIntegrand n k β A f t =
        fun L ↦ (t⁻¹) ^ k * ∫ d : Fin k → ℝ,
          (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
            ({p : (TauCeti.strictLowerTriangle k → ℝ) × (Fin k → ℝ) |
              (symmDiagMat k p.2 p.1).PosDef}.indicator
              (fun p ↦ strictLowerShellCore n k β A f (p.2, p.1)) (L, d)) := by
      funext L
      dsimp [strictLowerShellIntegrand]
      congr 1
    rw [heq_f]
    exact (StronglyMeasurable.const_mul
      (StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable) _).aestronglyMeasurable
  have hG_bound : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      ∀ᵐ L ∂volume, ‖strictLowerShellIntegrand n k β A f t L‖ ≤ dom L := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 1 := ht.2.le
    refine Filter.Eventually.of_forall fun L ↦ ?_
    dsimp [dom, strictLowerShellIntegrand]
    by_cases hL : L ∈ Lbox
    · rw [indicator_of_mem hL, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
      have hint_d_one := integrable_prod_Icc_indicator k 1 ((1 + t) ^ 2)
      have h_int_d :
          |∫ d : Fin k → ℝ,
            (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
              ({d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
                (fun d ↦ strictLowerShellCore n k β A f (d, L)) d)| ≤
          max C 0 * ∫ d : Fin k → ℝ,
            ∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i) := by
        rw [← integral_const_mul]
        refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_d_one.const_mul _) (Filter.Eventually.of_forall fun d ↦ ?_))
        dsimp only
        rw [abs_mul, abs_of_nonneg
          (Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          mul_comm (max C 0)]
        by_cases hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · have hd_box : d ∈ dbox := fun i _ ↦ ⟨(hd i).1, by nlinarith [(hd i).2]⟩
          have hif :
              |{d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
                (fun d ↦ strictLowerShellCore n k β A f (d, L)) d| ≤ max C 0 := by
            by_cases hpos : (symmDiagMat k d L).PosDef
            · rw [indicator_of_mem hpos]; exact le_trans (hC (d, L) ⟨hd_box, hL⟩) (le_max_left _ _)
            · rw [indicator_of_notMem hpos]; simp
          exact mul_le_mul_of_nonneg_left hif
            (Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        · simp [prod_indicator_eq_zero_of_not_forall _ hd]
      calc
        (t⁻¹) ^ k * |∫ d : Fin k → ℝ, _|
          ≤ (t⁻¹) ^ k * (max C 0 * ∫ d : Fin k → ℝ, _) :=
            mul_le_mul_of_nonneg_left h_int_d (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)
        _ = max C 0 * ((t⁻¹) ^ k * ∫ d : Fin k → ℝ, _) := by ring
        _ = max C 0 * (2 + t) ^ k := by rw [shell_diag_mass k ht_pos]
        _ ≤ M_dom := by dsimp [M_dom]; gcongr; linarith
    · rw [indicator_of_notMem hL, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
      have hzero : ∀ d : Fin k → ℝ,
          (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
            ({d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
              (fun d ↦ strictLowerShellCore n k β A f (d, L)) d) = 0 := by
        intro d
        by_cases hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · by_cases hpos : (symmDiagMat k d L).PosDef
          · exact absurd (mem_Lbox_of_diag_mem_Icc_of_posDef
              (fun i ↦ ⟨(hd i).1, by nlinarith [(hd i).2]⟩) hpos) hL
          · rw [indicator_of_notMem hpos, mul_zero]
        · rw [prod_indicator_eq_zero_of_not_forall _ hd, zero_mul]
      simp [hzero]
  have hG_lim : ∀ᵐ L : TauCeti.strictLowerTriangle k → ℝ ∂volume,
      Tendsto (fun t : ℝ ↦ strictLowerShellIntegrand n k β A f t L) (nhdsWithin 0 (Ioi 0))
        (nhds ((strictLowerSupport k).indicator
          (fun L ↦ strictLowerDensity n k β A L *
            f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) L)) := by
    filter_upwards [ae_posDef_of_mem_strictLowerSupport k] with L hL_pd
    by_cases hL_supp : L ∈ strictLowerSupport k
    · rw [indicator_of_mem hL_supp]
      have hposL : (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).PosDef :=
        TauCeti.mem_posDefCorrelationRegion.mp (hL_pd hL_supp)
      have hopen : IsOpen {d : Fin k → ℝ | (symmDiagMat k d L).PosDef} :=
        (TauCeti.isOpen_posDefMatrix k).preimage
          ((continuous_symmFromDiagStrictLower k).comp (continuous_id.prodMk continuous_const))
      have hmem1 : (fun _ : Fin k ↦ (1 : ℝ)) ∈ {d : Fin k → ℝ | (symmDiagMat k d L).PosDef} := by
        dsimp [symmDiagMat]; rwa [coe_symmFromDiagStrictLower_ones_eq]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem1)
      have hquad_lim := tendsto_one_div_pow_integral_quad_shell (1 / 4 : ℝ) (by norm_num) k
        (B := fun d : Fin k → ℝ ↦ strictLowerShellCore n k β A f (d, L))
        (hcore_cont.comp (continuous_id.prodMk continuous_const))
      have hscale_lim : Tendsto (fun t : ℝ ↦ (2 : ℝ) * t)
          (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (2 : ℝ) * t).tendsto
          0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        change 0 < (2 : ℝ) * t; positivity
      have hlim_L : Tendsto (fun t : ℝ ↦ strictLowerShellIntegrand n k β A f t L)
          (nhdsWithin 0 (Ioi 0))
          (nhds ((2 : ℝ) ^ k * strictLowerShellCore n k β A f (fun _ ↦ 1, L))) := by
        refine (tendsto_const_nhds.mul (hquad_lim.comp hscale_lim)).congr' ?_
        filter_upwards [eventually_one_add_sq_sub_one_lt hδ_pos] with t ⟨⟨ht_pos, _⟩, ht_δ⟩
        dsimp [strictLowerShellIntegrand, Function.comp_apply]
        have halg : (t⁻¹) ^ k = (2 : ℝ) ^ k * (((2 : ℝ) * t)⁻¹) ^ k := by
          rw [← mul_pow]; congr 1; field_simp
        have hint_eq : ∀ d : Fin k → ℝ,
            (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
              ({d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
                (fun d ↦ strictLowerShellCore n k β A f (d, L)) d) =
            (∏ i : Fin k,
              (Icc (1 : ℝ) (1 + 2 * t + (1 / 4) * (2 * t) ^ 2)).indicator
                (fun _ ↦ (1 : ℝ)) (d i)) * strictLowerShellCore n k β A f (d, L) := by
          intro d
          have hinterval : Icc (1 : ℝ) ((1 + t) ^ 2) =
              Icc (1 : ℝ) (1 + 2 * t + (1 / 4) * (2 * t) ^ 2) := by congr 1; ring
          rw [← hinterval]
          by_cases hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
          · rw [indicator_of_mem (hδ (dist_ones_lt_of_mem_Icc_one_add_sq hδ_pos ht_δ hd))]
          · simp [prod_indicator_eq_zero_of_not_forall _ hd]
        simp_rw [hint_eq]
        rw [halg, mul_assoc]
      have hcore1 : (2 : ℝ) ^ k * strictLowerShellCore n k β A f (fun _ ↦ 1, L) =
          strictLowerDensity n k β A L *
            f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) := by
        dsimp [strictLowerShellCore, symmDiagMat]
        rw [coe_symmFromDiagStrictLower_ones_eq, strictLowerDensity_def,
          Matrix.trace_mul_comm A (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)]
        ring
      rwa [hcore1] at hlim_L
    · rw [indicator_of_notMem hL_supp]
      have hnot_psd : ¬ (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).PosSemidef :=
        by rwa [mem_strictLowerSupport_iff] at hL_supp
      have hclosed_psd : IsClosed {d : Fin k → ℝ | (symmDiagMat k d L).PosSemidef} := by
        have hcomp : IsClosed {S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
            (S : Matrix (Fin k) (Fin k) ℝ).PosSemidef} := by
          rw [← TauCeti.closure_posDefMatrix k]; exact isClosed_closure
        exact hcomp.preimage ((continuous_symmFromDiagStrictLower k).comp
          (continuous_id.prodMk continuous_const))
      have hmem1 : (fun _ : Fin k ↦ (1 : ℝ)) ∈
          {d : Fin k → ℝ | ¬ (symmDiagMat k d L).PosSemidef} := by
        dsimp [symmDiagMat]; rwa [coe_symmFromDiagStrictLower_ones_eq]
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hclosed_psd.isOpen_compl.mem_nhds hmem1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_one_add_sq_sub_one_lt hδ_pos] with t ⟨⟨ht_pos, _⟩, ht_δ⟩
      symm
      dsimp [strictLowerShellIntegrand]
      have hzero : ∀ d : Fin k → ℝ,
          (∏ i : Fin k, (Icc (1 : ℝ) ((1 + t) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
            ({d : Fin k → ℝ | (symmDiagMat k d L).PosDef}.indicator
              (fun d ↦ strictLowerShellCore n k β A f (d, L)) d) = 0 := by
        intro d
        by_cases hd : ∀ i : Fin k, d i ∈ Icc (1 : ℝ) ((1 + t) ^ 2)
        · have hnpos : ¬ (symmDiagMat k d L).PosDef := fun hp ↦
            hδ (dist_ones_lt_of_mem_Icc_one_add_sq hδ_pos ht_δ hd) hp.posSemidef
          rw [indicator_of_notMem hnpos, mul_zero]
        · rw [prod_indicator_eq_zero_of_not_forall _ hd, zero_mul]
      simp [hzero]
  rw [← integral_indicator (measurableSet_strictLowerSupport k)]
  exact tendsto_integral_filter_of_dominated_convergence dom hG_meas hG_bound hdom_int hG_lim

/-! ### Theorem 4: Exact Distribution of `S = Xᵀ * X` and Almost-Sure Positive Definiteness -/

/-- Unnormalized Gram integral identity (Theorem 4): for `k + 1 ≤ n` and continuous `f`,
`(MvPolynomial.sphereSurfaceArea n) ^ k * ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X)
∂uniformSpinProdMeasure n k` equals `∫ L in strictLowerSupport k, strictLowerDensity n k β A L *
f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)`. -/
theorem integral_boltzmannWeight_gram
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    (MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X) ∂uniformSpinProdMeasure n k =
      ∫ L in strictLowerSupport k,
        strictLowerDensity n k β A L *
          f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) := by
  have hn : NeZero n := ⟨by omega⟩
  let Φ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun v ↦
    boltzmannWeight n k β A (vecsToMatrix v) * f ((vecsToMatrix v)ᵀ * vecsToMatrix v)
  have hΦ_cont : Continuous Φ :=
    ((continuous_boltzmannWeight n k β A).comp continuous_vecsToMatrix).mul
      (hf.comp ((continuous_transpose_mul_self n k).comp continuous_vecsToMatrix))
  have hlim_lhs :
      Tendsto
        (fun t : ℝ ↦
          (t⁻¹) ^ k * ∫ v : Fin k → EuclideanSpace ℝ (Fin n),
            (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) * Φ v)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X) ∂uniformSpinProdMeasure n k)) := by
    have h := tendsto_one_div_pow_integral_cols_shell n k hΦ_cont
    have hmap : (∫ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Φ (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))
        ∂Measure.pi fun _ ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X) ∂uniformSpinProdMeasure n k := by
      have hgm : AEStronglyMeasurable
          (fun X : Matrix (Fin n) (Fin k) ℝ ↦ boltzmannWeight n k β A X * f (Xᵀ * X))
          (Measure.map colsToMatrix
            (Measure.pi fun _ ↦
              TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :=
        ((continuous_boltzmannWeight n k β A).mul
          (hf.comp (continuous_transpose_mul_self n k))).aestronglyMeasurable
      rw [uniformSpinProdMeasure_def, integral_map measurable_colsToMatrix.aemeasurable hgm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [Φ, vecsToMatrix_cols_eq_colsToMatrix]
    rwa [hmap] at h
  have hlim_lhs' : Tendsto
      (fun t : ℝ ↦
        ∫ L : TauCeti.strictLowerTriangle k → ℝ, strictLowerShellIntegrand n k β A f t L)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X) ∂uniformSpinProdMeasure n k)) := by
    refine hlim_lhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact integral_boltzmannWeight_shell_eq hk β A hf ht.1 ht.2.le
  exact tendsto_nhds_unique hlim_lhs' (tendsto_integral_strictLowerShellIntegrand hk β A hf)

/-- Partition function representation on `strictLowerSupport k` (Theorem 4): for `k + 1 ≤ n`,
`partitionFunction n k β A = ∫ L in strictLowerSupport k, strictLowerDensity n k β A L`. -/
theorem partitionFunction_eq_integral_strictLowerDensity
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    partitionFunction n k β A =
      ∫ L in strictLowerSupport k, strictLowerDensity n k β A L := by
  have h1 := integral_boltzmannWeight_gram hk β A (f := fun _ ↦ (1 : ℝ)) continuous_const
  simpa [partitionFunction_def] using h1

/-- Normalized Gram integral identity (Theorem 4): for `k + 1 ≤ n` and continuous `f`,
`∫ X, f (Xᵀ * X) ∂boltzmannMeasure n k β A` equals
`(partitionFunction n k β A)⁻¹ * ∫ L in strictLowerSupport k,
strictLowerDensity n k β A L * f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)`. -/
theorem integral_boltzmannMeasure_gram
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    ∫ X, f (Xᵀ * X) ∂boltzmannMeasure n k β A =
      (partitionFunction n k β A)⁻¹ *
        ∫ L in strictLowerSupport k,
          strictLowerDensity n k β A L *
            f (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) := by
  have hn : NeZero n := ⟨by omega⟩
  have hpos : 0 < ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
    have hZ := partitionFunction_pos n k β A
    rw [partitionFunction_def] at hZ
    exact pos_of_mul_pos_right hZ
      (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).le
  have hmeas_density : Measurable fun X ↦
      (ENNReal.ofReal (boltzmannWeight n k β A X) : ℝ≥0∞).toNNReal :=
    (ENNReal.measurable_ofReal.comp (measurable_boltzmannWeight n k β A)).ennreal_toNNReal
  rw [boltzmannMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
  have hwd : ∫ X, f (Xᵀ * X) ∂(uniformSpinProdMeasure n k).withDensity
      (fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X)) =
      ∫ X, boltzmannWeight n k β A X * f (Xᵀ * X) ∂uniformSpinProdMeasure n k := by
    have heq : (uniformSpinProdMeasure n k).withDensity
        (fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X)) =
        (uniformSpinProdMeasure n k).withDensity
          (fun X ↦ ((ENNReal.ofReal (boltzmannWeight n k β A X)).toNNReal : ℝ≥0∞)) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
    rw [heq, integral_withDensity_eq_integral_smul hmeas_density]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul]
    change (ENNReal.ofReal (boltzmannWeight n k β A X)).toReal * f (Xᵀ * X) = _
    rw [ENNReal.toReal_ofReal (boltzmannWeight_pos n k β A X).le]
  rw [hwd, ← integral_boltzmannWeight_gram hk β A hf, partitionFunction_def, mul_inv,
    mul_comm ((MvPolynomial.sphereSurfaceArea n) ^ k)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).ne']

/-- Measure-level law of `Xᵀ * X` under `boltzmannMeasure n k β A` (Theorem 4). -/
theorem boltzmannMeasure_map_gram
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    (boltzmannMeasure n k β A).map (fun X ↦ Xᵀ * X) =
      ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ •
        (volume.restrict (strictLowerSupport k)).withDensity
          (fun L ↦ ENNReal.ofReal (strictLowerDensity n k β A L))).map
        (fun L ↦ (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) := by
  have hn : NeZero n := ⟨by omega⟩
  have hgram_meas : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
    (continuous_transpose_mul_self n k).measurable
  have hsymm_cont : Continuous (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) :=
    continuous_subtype_val.comp (TauCeti.correlationMatrix k).continuous
  have hsymm_meas : Measurable (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
      (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)) :=
    hsymm_cont.measurable
  have hsupp_meas : MeasurableSet (strictLowerSupport k) := measurableSet_strictLowerSupport k
  have hsupp_comp : IsCompact (strictLowerSupport k) := isCompact_strictLowerSupport k
  have hexp_nn : 0 ≤ ((n : ℝ) - (k : ℝ) - 1) / 2 := by
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
    linarith
  have hdens_cont : Continuous (strictLowerDensity n k β A) := by
    have hfun : strictLowerDensity n k β A = fun L ↦
        (2 : ℝ) ^ k * wishartNormConst n k *
          Real.exp (β * (n : ℝ) *
            ((TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ) * A).trace) *
          (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det ^
            (((n : ℝ) - (k : ℝ) - 1) / 2) := by
      funext L
      exact strictLowerDensity_def n k β A L
    rw [hfun]
    have hdet_cont : Continuous (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
        (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det) :=
      hsymm_cont.matrix_det
    have hrpow_cont : Continuous (fun L : TauCeti.strictLowerTriangle k → ℝ ↦
        (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det ^
          (((n : ℝ) - (k : ℝ) - 1) / 2)) :=
      hdet_cont.rpow_const fun _ ↦ Or.inr hexp_nn
    fun_prop
  have hdens_nn : ∀ L ∈ strictLowerSupport k, 0 ≤ strictLowerDensity n k β A L := by
    intro L hL
    rw [strictLowerDensity_def]
    have hC : 0 ≤ wishartNormConst n k := (wishartNormConst_pos (by omega)).le
    have hdet : 0 ≤ (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det :=
      (mem_strictLowerSupport_iff.mp hL).det_nonneg
    have hrpow : 0 ≤ (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ).det ^
        (((n : ℝ) - (k : ℝ) - 1) / 2) :=
      Real.rpow_nonneg hdet _
    positivity
  have hdens_int : IntegrableOn (strictLowerDensity n k β A) (strictLowerSupport k) :=
    hdens_cont.continuousOn.integrableOn_compact hsupp_comp
  have hZ_pos : 0 < partitionFunction n k β A := partitionFunction_pos n k β A
  let eM := (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm
  have heM_cont : Continuous eM :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  let μ₁ := (boltzmannMeasure n k β A).map (fun X ↦ Xᵀ * X)
  let ν₂ := (volume.restrict (strictLowerSupport k)).withDensity
    (fun L ↦ ENNReal.ofReal (strictLowerDensity n k β A L))
  let μ₂ := ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ • ν₂).map
    (fun L ↦ (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ))
  have hfin_ν₂ : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hdens_int.lintegral_lt_top
  have hfin_smul : IsFiniteMeasure ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ • ν₂) :=
    Measure.smul_finite ν₂ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ_pos).ne')
  have hfin_μ₁ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have hfin_μ₂ : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have hfin_map₁ : IsFiniteMeasure (μ₁.map eM) := Measure.isFiniteMeasure_map _ _
  have hfin_map₂ : IsFiniteMeasure (μ₂.map eM) := Measure.isFiniteMeasure_map _ _
  have heq_map : μ₁.map eM = μ₂.map eM := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hfM : Continuous (fun S : Matrix (Fin k) (Fin k) ℝ ↦ f (eM S)) :=
      f.continuous.comp heM_cont
    have hf_meas₁ : AEStronglyMeasurable (fun x : Fin k → Fin k → ℝ ↦ f x) (μ₁.map eM) :=
      f.continuous.aestronglyMeasurable
    have hf_meas₂ : AEStronglyMeasurable (fun x : Fin k → Fin k → ℝ ↦ f x) (μ₂.map eM) :=
      f.continuous.aestronglyMeasurable
    rw [integral_map eM.measurable.aemeasurable hf_meas₁,
      integral_map eM.measurable.aemeasurable hf_meas₂,
      integral_map hgram_meas.aemeasurable hfM.aestronglyMeasurable,
      integral_map hsymm_meas.aemeasurable hfM.aestronglyMeasurable,
      integral_boltzmannMeasure_gram hk β A hfM,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
    congr 1
    have hmeas_nnreal : Measurable fun L ↦
        (ENNReal.ofReal (strictLowerDensity n k β A L)).toNNReal :=
      (ENNReal.measurable_ofReal.comp hdens_cont.measurable).ennreal_toNNReal
    have heq : ν₂ = (volume.restrict (strictLowerSupport k)).withDensity
        (fun L ↦ ((ENNReal.ofReal (strictLowerDensity n k β A L)).toNNReal : ℝ≥0∞)) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
    rw [heq, integral_withDensity_eq_integral_smul hmeas_nnreal]
    refine setIntegral_congr_fun hsupp_meas fun L hL ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul]
    change strictLowerDensity n k β A L * f (eM _) =
      (ENNReal.ofReal (strictLowerDensity n k β A L)).toReal * f (eM _)
    rw [ENNReal.toReal_ofReal (hdens_nn L hL)]
  calc
    μ₁ = (μ₁.map eM).map eM.symm := by
          rw [Measure.map_map eM.symm.measurable eM.measurable, eM.symm_comp_self, Measure.map_id]
    _ = (μ₂.map eM).map eM.symm := by rw [heq_map]
    _ = μ₂ := by
          rw [Measure.map_map eM.symm.measurable eM.measurable, eM.symm_comp_self, Measure.map_id]

/-- Almost surely under `boltzmannMeasure n k β A` (for `k + 1 ≤ n`), the Gram matrix `Xᵀ * X`
is strictly positive definite. -/
theorem ae_transpose_mul_self_posDef_boltzmannMeasure
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ∀ᵐ X ∂boltzmannMeasure n k β A, (Xᵀ * X).PosDef := by
  let g : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ := fun X ↦ Xᵀ * X
  let φ : (TauCeti.strictLowerTriangle k → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun L ↦
    (TauCeti.correlationMatrix k L : Matrix (Fin k) (Fin k) ℝ)
  have hg_meas : Measurable g := (continuous_transpose_mul_self n k).measurable
  have hφ_meas : Measurable φ :=
    (continuous_subtype_val.comp (TauCeti.correlationMatrix k).continuous).measurable
  have hs_meas : MeasurableSet ({S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}ᶜ) :=
    (TauCeti.measurableSet_setOfPred_posDef (ι := Fin k)).compl
  rw [ae_iff]
  change (boltzmannMeasure n k β A) (g ⁻¹' {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}ᶜ) = 0
  rw [← Measure.map_apply hg_meas hs_meas, boltzmannMeasure_map_gram hk β A,
    Measure.map_apply hφ_meas hs_meas, smul_apply, smul_eq_mul]
  have hwd_zero : ((volume.restrict (strictLowerSupport k)).withDensity
      fun L ↦ ENNReal.ofReal (strictLowerDensity n k β A L))
      (φ ⁻¹' {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}ᶜ) = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (hφ_meas hs_meas), measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_posDef_of_mem_strictLowerSupport k] with L hL
    rintro ⟨hnot, hsupp⟩
    exact hnot (TauCeti.mem_posDefCorrelationRegion.mp (hL hsupp))
  rw [hwd_zero, mul_zero]

/-- Almost surely under `uniformSpinProdMeasure n k` (for `k + 1 ≤ n`), the Gram matrix `Xᵀ * X`
is strictly positive definite. -/
theorem ae_transpose_mul_self_posDef_uniformSpinProdMeasure
    {n k : ℕ} (hk : k + 1 ≤ n) :
    ∀ᵐ X ∂uniformSpinProdMeasure n k, (Xᵀ * X).PosDef := by
  have hn : NeZero n := ⟨by omega⟩
  have h := ae_transpose_mul_self_posDef_boltzmannMeasure hk 0 (0 : Matrix (Fin k) (Fin k) ℝ)
  rwa [boltzmannMeasure_zero] at h

end Papers.arxiv_2506_02220

end
