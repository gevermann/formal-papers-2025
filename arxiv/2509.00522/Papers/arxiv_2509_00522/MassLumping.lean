module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Basic
public import Papers.arxiv_2509_00522.ConsistentMass

import PaperLib.Analysis.Matrix.Prestability
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Row-Sum Mass Lumping and Positive Definiteness Criterion

Formalizes the row-sum mass lumping theory of Section 3 (`Article.tex:370-422`) of
Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. **Row-sum lumping & block decomposition (`\eqref{eq: row_sum}`, `\eqref{eq: L^alpha_ii}`)**:
   `rowSumLump A = diag(A.rowSum)`, decomposition `L(M) = (⊕_{k=1}^3 L(M_u)) ⊕ (⊕_{α=1}^2 L^α)`,
   and the exact integral formula for `(L^α)_{ii}`.
2. **Lemma `lem: PD_cond` (`\eqref{eq: sufficient_cond}`, `Article.tex:380-418`)**:
   equivalence `(min ‖a_i‖ / max ‖a_i‖ > cos θ(a₁, a₂)) ↔ (a₁₁ > a₂₁ ∧ a₂₂ > a₁₂)`,
   pointwise positivity `a^{α1} + a^{α2} > 0`, and positive definiteness of `L(M)`.
3. **Non-necessity remark & sharpness (`Article.tex:420-422`)**:
   an explicit smooth regular surface `skewVarSurf` on `S = (0, 3) × (0, 1/4)` violating
   `\eqref{eq: sufficient_cond}` on an open set while `L(M).PosDef`, and a global-violation
   sharpness counterexample where `¬ L(M).PosDef`.

## Source correspondence

* Section 3 (`Article.tex:370-422`, `\eqref{eq: row_sum}`,
  `\eqref{eq: sufficient_cond}`, `\eqref{eq: L^alpha_ii}`, Remark at `Article.tex:420-422`)

## Formalization Notes

None in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open InnerProductGeometry Matrix MeasureTheory ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Row-sum lumping operator and block decomposition -/

section LumpingDefs

/-- Row-sum diagonal lumped matrix `L(A) = diag(rowSum A)` (`\eqref{eq: row_sum}`,
`Article.tex:372`). -/
def rowSumLump {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal A.rowSum

theorem rowSumLump_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    rowSumLump A = Matrix.diagonal A.rowSum := by rfl

@[simp, grind =]
theorem rowSumLump_apply {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i j : n) :
    rowSumLump A i j = if i = j then A.rowSum i else 0 := by
  simp [rowSumLump_def, Matrix.diagonal_apply]

/-- Rotation lumped block `L^α = ∑_β L(M_θ^{αβ})` (`Article.tex:394`). -/
def rotLumpedBlock {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ β : Fin 2, rowSumLump (rotMassBlock F S rhotheta B α β)

theorem rotLumpedBlock_def {m : ℕ} (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2) :
    rotLumpedBlock F S rhotheta B α = ∑ β : Fin 2, rowSumLump (rotMassBlock F S rhotheta B α β) :=
  by rfl

/-- Block-diagonal decomposition of the lumped mass matrix
`L(M) = (⊕_{k=1}^3 L(M_u)) ⊕ (⊕_{α=1}^2 L^α)` (`Article.tex:392`). -/
theorem lumpedMassMatrix_eq_directSum {m : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    rowSumLump (consistentMassMatrix F S rhou rhotheta B) =
      Matrix.fromBlocks
        (Matrix.blockDiagonal (fun _ : Fin 3 ↦ rowSumLump (dispMassBlock F S rhou B)))
        0 0 (Matrix.blockDiagonal (rotLumpedBlock F S rhotheta B)) := by
  ext x y
  rcases x with ⟨i, k⟩ | ⟨i, α⟩ <;> rcases y with ⟨j, l⟩ | ⟨j, β⟩
  · simp only [rowSumLump_apply, consistentMassMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.blockDiagonal_apply, Matrix.rowSum_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type_right]
    by_cases hij : i = j <;> by_cases hkl : k = l
    · subst hij hkl
      simp [dispMassMatrix_apply]
    · simp [hij, hkl]
    · simp [hij, hkl]
    · simp [hij, hkl]
  · simp [rowSumLump_apply, Matrix.fromBlocks_apply₁₂]
  · simp [rowSumLump_apply, Matrix.fromBlocks_apply₂₁]
  · simp only [rowSumLump_apply, consistentMassMatrix_def, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.blockDiagonal_apply, rotLumpedBlock_def,
      Matrix.rowSum_apply, Fintype.sum_sum_type, Fintype.sum_prod_type_right, rotMassMatrix_apply,
      Finset.sum_const_zero, zero_add]
    by_cases hij : i = j <;> by_cases hαβ : α = β
    · subst hij hαβ
      simp [Fin.sum_univ_two, rowSumLump_apply, Matrix.rowSum_apply]
    · simp [hij, hαβ]
    · simp [hij, hαβ]
    · simp [hij, hαβ]

/-- Exact integral formula for `(L^α)_{ii}` (`\eqref{eq: L^alpha_ii}`, `Article.tex:397`). -/
theorem rotLumpedBlock_diag_eq {m : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (α : Fin 2) (i : Fin m)
    (hintT : ∀ β j, IntegrableOn
      (fun ξ ↦ rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
      S) :
    rotLumpedBlock F S rhotheta B α i i =
      ∫ ξ in S,
        rhotheta ξ * (∑ j : Fin m, B i ξ * B j ξ) *
          (∑ β : Fin 2, invFirstFundForm F ξ α β) * surfaceAreaElement F ξ := by
  have h1 :
      rotLumpedBlock F S rhotheta B α i i =
        ∑ β : Fin 2, ∑ j : Fin m,
          ∫ ξ in S, rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
            surfaceAreaElement F ξ := by
    simp [rotLumpedBlock_def, rowSumLump_apply, Matrix.rowSum_apply, rotMassBlock_apply]
  have h2 :
      (∑ β : Fin 2, ∑ j : Fin m,
          ∫ ξ in S, rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
            surfaceAreaElement F ξ) =
        ∫ ξ in S, ∑ β : Fin 2, ∑ j : Fin m,
          rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ := by
    have hin : ∀ β : Fin 2,
        (∑ j : Fin m, ∫ ξ in S, rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
            surfaceAreaElement F ξ) =
          ∫ ξ in S, ∑ j : Fin m, rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
            surfaceAreaElement F ξ := fun β ↦ (integral_finsetSum _ fun j _ ↦ hintT β j).symm
    simp_rw [hin]
    exact (integral_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun j _ ↦ hintT β j).symm
  rw [h1, h2]
  congr 1; ext ξ
  symm
  calc
    rhotheta ξ * (∑ j : Fin m, B i ξ * B j ξ) *
        (∑ β : Fin 2, invFirstFundForm F ξ α β) * surfaceAreaElement F ξ
      = ∑ β : Fin 2, rhotheta ξ * (∑ j : Fin m, B i ξ * B j ξ) *
          invFirstFundForm F ξ α β * surfaceAreaElement F ξ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ β : Fin 2, ∑ j : Fin m,
          rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ :=
            Finset.sum_congr rfl fun β _ ↦ by
              simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring

end LumpingDefs

/-! ### 2. Sufficient angle-length condition and Lemma `lem: PD_cond` -/

section AngleCondition

/-- Sufficient covariant angle-length condition `\eqref{eq: sufficient_cond}` (`Article.tex:385`):
`min ‖a₁‖ ‖a₂‖ / max ‖a₁‖ ‖a₂‖ > cos θ(a₁, a₂)`. -/
def SatisfiesAngleCond (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Real.cos (angle (paramTangent F ξ 0) (paramTangent F ξ 1)) <
    min ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ /
      max ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖

theorem satisfiesAngleCond_iff (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesAngleCond F ξ ↔
      Real.cos (angle (paramTangent F ξ 0) (paramTangent F ξ 1)) <
        min ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ /
          max ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ := Iff.rfl

/-- Equivalence `\eqref{eq: sufficient_cond}` `↔` `(a₁₁ > a₂₁ ∧ a₂₂ > a₁₂)` (`Article.tex:401-410`)
at any regular point (`normalCross F ξ ≠ 0`). -/
theorem satisfiesAngleCond_iff_metricDiagGt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) :
    SatisfiesAngleCond F ξ ↔
      firstFundForm F ξ 1 0 < firstFundForm F ξ 0 0 ∧
        firstFundForm F ξ 0 1 < firstFundForm F ξ 1 1 := by
  have hI : (firstFundForm F ξ).PosDef :=
    (firstFundForm_posDef_iff_normalCross_ne_zero F ξ).mpr hnc
  have ha00 : 0 < firstFundForm F ξ 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      hI.dotProduct_mulVec_pos (x := Pi.single 0 (1 : ℝ)) (by simp)
  have ha11 : 0 < firstFundForm F ξ 1 1 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      hI.dotProduct_mulVec_pos (x := Pi.single 1 (1 : ℝ)) (by simp)
  have hn0 : 0 < ‖paramTangent F ξ 0‖ := by
    have hsq : ‖paramTangent F ξ 0‖ ^ 2 = firstFundForm F ξ 0 0 := by
      rw [firstFundForm_apply, real_inner_self_eq_norm_sq]
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      linarith [ha00]
  have hn1 : 0 < ‖paramTangent F ξ 1‖ := by
    have hsq : ‖paramTangent F ξ 1‖ ^ 2 = firstFundForm F ξ 1 1 := by
      rw [firstFundForm_apply, real_inner_self_eq_norm_sq]
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      linarith [ha11]
  have hcos :
      Real.cos (angle (paramTangent F ξ 0) (paramTangent F ξ 1)) =
        firstFundForm F ξ 0 1 / (‖paramTangent F ξ 0‖ * ‖paramTangent F ξ 1‖) := by
    rw [cos_angle, firstFundForm_apply]
  have hminmax :
      min ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ /
          max ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ =
        min (‖paramTangent F ξ 0‖ / ‖paramTangent F ξ 1‖)
          (‖paramTangent F ξ 1‖ / ‖paramTangent F ξ 0‖) := by
    rcases le_total ‖paramTangent F ξ 0‖ ‖paramTangent F ξ 1‖ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, min_eq_left]
      exact (div_le_div_iff₀ hn1 hn0).mpr (by nlinarith)
    · rw [min_eq_right hle, max_eq_left hle, min_eq_right]
      exact (div_le_div_iff₀ hn0 hn1).mpr (by nlinarith)
  have h1 :
      Real.cos (angle (paramTangent F ξ 0) (paramTangent F ξ 1)) <
          ‖paramTangent F ξ 0‖ / ‖paramTangent F ξ 1‖ ↔
        firstFundForm F ξ 1 0 < firstFundForm F ξ 0 0 := by
    rw [hcos, div_lt_div_iff₀ (mul_pos hn0 hn1) hn1]
    have hsym : firstFundForm F ξ 1 0 = firstFundForm F ξ 0 1 := by
      simp only [firstFundForm_apply, real_inner_comm]
    have hsq0 : ‖paramTangent F ξ 0‖ * ‖paramTangent F ξ 0‖ = firstFundForm F ξ 0 0 := by
      rw [firstFundForm_apply, ← real_inner_self_eq_norm_mul_norm]
    rw [hsym]
    constructor
    · intro h
      have h2 : firstFundForm F ξ 0 1 * ‖paramTangent F ξ 1‖ <
          firstFundForm F ξ 0 0 * ‖paramTangent F ξ 1‖ := by
        nlinarith [hsq0]
      exact lt_of_mul_lt_mul_right h2 hn1.le
    · intro h
      nlinarith [hsq0]
  have h2 :
      Real.cos (angle (paramTangent F ξ 0) (paramTangent F ξ 1)) <
          ‖paramTangent F ξ 1‖ / ‖paramTangent F ξ 0‖ ↔
        firstFundForm F ξ 0 1 < firstFundForm F ξ 1 1 := by
    rw [hcos, div_lt_div_iff₀ (mul_pos hn0 hn1) hn0]
    have hsq1 : ‖paramTangent F ξ 1‖ * ‖paramTangent F ξ 1‖ = firstFundForm F ξ 1 1 := by
      rw [firstFundForm_apply, ← real_inner_self_eq_norm_mul_norm]
    constructor
    · intro h
      have h' : firstFundForm F ξ 0 1 * ‖paramTangent F ξ 0‖ <
          firstFundForm F ξ 1 1 * ‖paramTangent F ξ 0‖ := by
        nlinarith [hsq1]
      exact lt_of_mul_lt_mul_right h' hn0.le
    · intro h
      nlinarith [hsq1]
  rw [satisfiesAngleCond_iff, hminmax, lt_min_iff, h1, h2]

/-- Pointwise positivity of both row sums `a^{11}+a^{12} > 0` and `a^{21}+a^{22} > 0` under
`\eqref{eq: sufficient_cond}` (`Article.tex:414-416`). -/
theorem contravariantRowSum_pos_of_angleCond
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) (hang : SatisfiesAngleCond F ξ) (α : Fin 2) :
    0 < ∑ β : Fin 2, invFirstFundForm F ξ α β := by
  obtain ⟨h10, h01⟩ := (satisfiesAngleCond_iff_metricDiagGt hnc).mp hang
  obtain ⟨ha00, ha01, ha10, ha11⟩ := invFirstFundForm_eq_div_det hnc
  have hdet : 0 < (firstFundForm F ξ).det := (firstFundForm_det_pos_iff F ξ).mpr hnc
  rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl
  · rw [Fin.sum_univ_two, ha00, ha01, neg_div, ← sub_eq_add_neg, div_sub_div_same]
    exact div_pos (sub_pos.mpr h01) hdet
  · rw [Fin.sum_univ_two, ha10, ha11, neg_div, add_comm, ← sub_eq_add_neg, div_sub_div_same]
    exact div_pos (sub_pos.mpr h10) hdet

/-- **Lemma `lem: PD_cond` (`Article.tex:380-418`):** under the sufficient angle-length
condition `\eqref{eq: sufficient_cond}` on `S`, the row-sum lumped mass matrix `L(M)` is
positive definite. -/
theorem posDef_lumpedMassMatrix_of_angleCond {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    {rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0)
    (hρu : ∀ ξ ∈ S, 0 < rhou ξ) (hρθ : ∀ ξ ∈ S, 0 < rhotheta ξ)
    (hB_nn : ∀ i, ∀ ξ ∈ S, 0 ≤ B i ξ)
    (hB_cont : ∀ i, ContinuousOn (B i) S)
    (hB_act : ∀ i, ∃ ξ ∈ S, B i ξ ≠ 0)
    (hintU : ∀ i j, IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S)
    (hintT : ∀ α β i j, IntegrableOn
      (fun ξ ↦ rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
      S)
    (hang : ∀ ξ ∈ S, SatisfiesAngleCond F ξ) :
    (rowSumLump (consistentMassMatrix F S rhou rhotheta B)).PosDef := by
  rw [lumpedMassMatrix_eq_directSum, Matrix.PosDef.fromBlocks_diagonal_iff]
  have hu : ∀ _ : Fin 3, (rowSumLump (dispMassBlock F S rhou B)).PosDef := fun _ ↦ by
    rw [rowSumLump_def, Matrix.posDef_diagonal_iff]
    intro i
    have hrow :
        (dispMassBlock F S rhou B).rowSum i =
          ∫ ξ in S, rhou ξ * (∑ j : Fin m, B i ξ * B j ξ) * surfaceAreaElement F ξ := by
      have h1 :
          (dispMassBlock F S rhou B).rowSum i =
            ∑ j : Fin m, ∫ ξ in S, rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ := by
        simp [Matrix.rowSum_apply, dispMassBlock_apply]
      rw [h1, ← integral_finsetSum _ fun j _ ↦ hintU i j]
      congr 1; ext ξ
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrow]
    obtain ⟨ξ₀, hξ₀, hBi₀⟩ := hB_act i
    let U : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ B i ⁻¹' Set.Ioi 0
    have hU_pos : 0 < volume U :=
      ((hB_cont i).isOpen_inter_preimage hS isOpen_Ioi).measure_pos volume
        ⟨ξ₀, hξ₀, lt_of_le_of_ne (hB_nn i ξ₀ hξ₀) hBi₀.symm⟩
    have hf_int : IntegrableOn
        (fun ξ ↦ rhou ξ * (∑ j : Fin m, B i ξ * B j ξ) * surfaceAreaElement F ξ) S := by
      have hfun :
          (fun ξ ↦ ∑ j : Fin m, rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) =
            fun ξ ↦ rhou ξ * (∑ j : Fin m, B i ξ * B j ξ) * surfaceAreaElement F ξ := by
        ext ξ; simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      exact hfun ▸ integrable_finsetSum _ fun j _ ↦ hintU i j
    have hf_nn : 0 ≤ᵐ[volume.restrict S]
        fun ξ ↦ rhou ξ * (∑ j : Fin m, B i ξ * B j ξ) * surfaceAreaElement F ξ := by
      change ∀ᵐ ξ ∂volume.restrict S,
        0 ≤ rhou ξ * (∑ j : Fin m, B i ξ * B j ξ) * surfaceAreaElement F ξ
      rw [ae_restrict_iff' hS.measurableSet]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      have hsum_nn : 0 ≤ ∑ j : Fin m, B i ξ * B j ξ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i ξ hξ) (hB_nn j ξ hξ)
      exact mul_nonneg (mul_nonneg (hρu ξ hξ).le hsum_nn) (surfaceAreaElement_nonneg F ξ)
    refine (setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int).mpr ?_
    refine hU_pos.trans_le (measure_mono fun ξ hξ ↦ ?_)
    have hsum_pos : 0 < ∑ j : Fin m, B i ξ * B j ξ :=
      lt_of_lt_of_le (mul_pos hξ.2 hξ.2)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hB_nn i ξ hξ.1) (hB_nn j ξ hξ.1))
          (Finset.mem_univ i))
    have hpos := mul_pos (mul_pos (hρu ξ hξ.1) hsum_pos)
      ((surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hξ.1))
    exact ⟨hpos.ne', hξ.1⟩
  have hθ : ∀ α : Fin 2, (rotLumpedBlock F S rhotheta B α).PosDef := fun α ↦ by
    have hdiag :
        rotLumpedBlock F S rhotheta B α =
          Matrix.diagonal (fun i ↦ rotLumpedBlock F S rhotheta B α i i) := by
      ext i j
      by_cases hij : i = j <;> simp [rotLumpedBlock_def, rowSumLump_apply, hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i
    rw [rotLumpedBlock_diag_eq F S rhotheta B α i fun β j ↦ hintT α β i j]
    obtain ⟨ξ₀, hξ₀, hBi₀⟩ := hB_act i
    let U : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ B i ⁻¹' Set.Ioi 0
    have hU_pos : 0 < volume U :=
      ((hB_cont i).isOpen_inter_preimage hS isOpen_Ioi).measure_pos volume
        ⟨ξ₀, hξ₀, lt_of_le_of_ne (hB_nn i ξ₀ hξ₀) hBi₀.symm⟩
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      rhotheta ξ * (∑ j : Fin m, B i ξ * B j ξ) *
        (∑ β : Fin 2, invFirstFundForm F ξ α β) * surfaceAreaElement F ξ
    have hg_int : IntegrableOn g S := by
      have hfun :
          (fun ξ ↦ ∑ β : Fin 2, ∑ j : Fin m,
              rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
                surfaceAreaElement F ξ) = g := by
        ext ξ
        symm
        calc
          g ξ = ∑ β : Fin 2, rhotheta ξ * (∑ j : Fin m, B i ξ * B j ξ) *
                invFirstFundForm F ξ α β * surfaceAreaElement F ξ := by
                  simp only [g, Finset.mul_sum, Finset.sum_mul]
          _ = ∑ β : Fin 2, ∑ j : Fin m,
                rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β *
                  surfaceAreaElement F ξ :=
                Finset.sum_congr rfl fun β _ ↦ by
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hfun ▸ integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun j _ ↦ hintT α β i j
    have hg_nn : 0 ≤ᵐ[volume.restrict S] g := by
      change ∀ᵐ ξ ∂volume.restrict S, 0 ≤ g ξ
      rw [ae_restrict_iff' hS.measurableSet]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      have hsum_nn : 0 ≤ ∑ j : Fin m, B i ξ * B j ξ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i ξ hξ) (hB_nn j ξ hξ)
      have ha_pos := contravariantRowSum_pos_of_angleCond (hnc ξ hξ) (hang ξ hξ) α
      exact mul_nonneg (mul_nonneg (mul_nonneg (hρθ ξ hξ).le hsum_nn) ha_pos.le)
        (surfaceAreaElement_nonneg F ξ)
    refine (setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr ?_
    refine hU_pos.trans_le (measure_mono fun ξ hξ ↦ ?_)
    have hsum_pos : 0 < ∑ j : Fin m, B i ξ * B j ξ :=
      lt_of_lt_of_le (mul_pos hξ.2 hξ.2)
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hB_nn i ξ hξ.1) (hB_nn j ξ hξ.1))
          (Finset.mem_univ i))
    have ha_pos := contravariantRowSum_pos_of_angleCond (hnc ξ hξ.1) (hang ξ hξ.1) α
    have hpos := mul_pos (mul_pos (mul_pos (hρθ ξ hξ.1) hsum_pos) ha_pos)
      ((surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc ξ hξ.1))
    exact ⟨hpos.ne', hξ.1⟩
  exact ⟨Matrix.blockDiagonal_posDef_iff.mpr hu, Matrix.blockDiagonal_posDef_iff.mpr hθ⟩

end AngleCondition

/-! ### 3. Non-necessity remark and sharpness counterexamples -/

section RemarksAndSharpness

private lemma fderiv_skewVarSurf (ξ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        toLp 2 ![x 0 + 2 * (1 - x 0) * x 1, x 1, 0]) ξ =
      ContinuousLinearMap.smulRight
          ((1 - 2 * ξ 1) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (2 * (1 - ξ 0)) • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
          (EuclideanSpace.single (0 : Fin 3) 1) +
        ContinuousLinearMap.smulRight
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (EuclideanSpace.single (1 : Fin 3) 1) := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        toLp 2 ![x 0 + 2 * (1 - x 0) * x 1, x 1, 0]) =
      fun x ↦ (P0 x + 2 * (1 - P0 x) * P1 x) • e0 + P1 x • e1 := by
    ext x k; fin_cases k <;> simp [P0, P1, e0, e1]
  have h0 : HasFDerivAt (fun x ↦ P0 x + 2 * (1 - P0 x) * P1 x)
      ((1 - 2 * P1 ξ) • P0 + (2 * (1 - P0 ξ)) • P1) ξ := by
    have hl : HasFDerivAt (fun x ↦ (2 : ℝ) - 2 * P0 x) (-((2 : ℝ) • P0)) ξ := by
      have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ))
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ξ := hasFDerivAt_const (2 : ℝ) ξ
      have hmul2 : HasFDerivAt (fun x ↦ (2 : ℝ) * P0 x) ((2 : ℝ) • P0) ξ := by
        convert hc.fun_mul P0.hasFDerivAt using 1
        ext v; simp [P0]
      convert hc.fun_sub hmul2 using 1
      ext v; simp [P0]
    have hmul : HasFDerivAt (fun x ↦ (2 - 2 * P0 x) * P1 x)
        ((-2 * P1 ξ) • P0 + (2 - 2 * P0 ξ) • P1) ξ := by
      convert hl.fun_mul P1.hasFDerivAt using 1
      ext v; simp [P0, P1]; ring
    have heq : (fun x ↦ P0 x + 2 * (1 - P0 x) * P1 x) =
        fun x ↦ P0 x + (2 - 2 * P0 x) * P1 x := by
      ext x; ring
    rw [heq]
    convert P0.hasFDerivAt.fun_add hmul using 1
    ext v; simp [P0, P1]; ring
  rw [hfun, ((h0.smul_const e0).fun_add (P1.hasFDerivAt.smul_const e1)).fderiv]
  dsimp only [P0, P1, e0, e1]
  simp only [PiLp.proj_apply]

/-- **Remark (`Article.tex:420-422`) — Non-necessity witness:** on the connected open bounded
domain `S = (0, 3) × (0, 1/4)`, there is a smooth regular surface parameterization `F` for which
`\eqref{eq: sufficient_cond}` fails on an open subset (the pointwise integrand `a^{21} + a^{22}`
is strictly negative at `(1/4, 1/8)`), yet the lumped mass matrix `L(M)` is strictly positive
definite. -/
theorem lumpedMassMatrix_angleCond_not_necessary :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ toLp 2 ![ξ 0 + 2 * (1 - ξ 0) * ξ 1, ξ 1, 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ | ξ 0 ∈ Set.Ioo (0 : ℝ) 3 ∧ ξ 1 ∈ Set.Ioo (0 : ℝ) (1 / 4)}
    let B : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    IsOpen S ∧ IsPreconnected S ∧ (∀ ξ ∈ S, normalCross F ξ ≠ 0) ∧
      (∃ ξ ∈ S, ¬ SatisfiesAngleCond F ξ ∧
        (∑ β : Fin 2, invFirstFundForm F ξ 1 β) < 0) ∧
      (rowSumLump (consistentMassMatrix F S (fun _ ↦ 1) (fun _ ↦ 1) B)).PosDef := by
  intro F S B
  have hS_open : IsOpen S :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_cont : Continuous e := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact (PiLp.continuous_toLp 2 _).comp h1
  have hS_conn : IsPreconnected S := by
    have heq : S = e '' (Set.Ioo (0 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) (1 / 4)) := by
      ext ξ
      simp only [S, e, Set.mem_image, Set.mem_prod, MeasurableEquiv.trans_apply,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨(ξ 0, ξ 1), ⟨h0, h1⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨hx, hy⟩
    rw [heq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ he_cont.continuousOn
  have htan0 : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      paramTangent F ξ 0 = toLp 2 ![1 - 2 * ξ 1, 0, 0] := fun ξ ↦ by
    rw [paramTangent_def, fderiv_skewVarSurf]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have htan1 : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      paramTangent F ξ 1 = toLp 2 ![2 * (1 - ξ 0), 1, 0] := fun ξ ↦ by
    rw [paramTangent_def, fderiv_skewVarSurf]
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have hnc_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      normalCross F ξ = toLp 2 ![0, 0, 1 - 2 * ξ 1] := fun ξ ↦ by
    rw [normalCross_def, htan0, htan1]
    ext k; fin_cases k <;> simp [cross_apply]
  have hnc_S : ∀ ξ ∈ S, normalCross F ξ ≠ 0 := fun ξ hξ h0 ↦ by
    have h2 : (normalCross F ξ) 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    rw [hnc_eq] at h2
    have : 1 - 2 * ξ 1 = 0 := by simpa using h2
    linarith [hξ.2.1, hξ.2.2]
  have hI00 : ∀ ξ, firstFundForm F ξ 0 0 = (1 - 2 * ξ 1) ^ 2 := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (1 - 2 * ξ 1) * (1 - 2 * ξ 1) + 0 * 0 + 0 * 0 = _
    ring
  have hI01 : ∀ ξ, firstFundForm F ξ 0 1 = 2 * (1 - ξ 0) * (1 - 2 * ξ 1) := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change 2 * (1 - ξ 0) * (1 - 2 * ξ 1) + 1 * 0 + 0 * 0 = _
    ring
  have hI10 : ∀ ξ, firstFundForm F ξ 1 0 = 2 * (1 - ξ 0) * (1 - 2 * ξ 1) := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (1 - 2 * ξ 1) * (2 * (1 - ξ 0)) + 0 * 1 + 0 * 0 = _
    ring
  have hI11 : ∀ ξ, firstFundForm F ξ 1 1 = 4 * (1 - ξ 0) ^ 2 + 1 := fun ξ ↦ by
    rw [firstFundForm_apply, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change 2 * (1 - ξ 0) * (2 * (1 - ξ 0)) + 1 * 1 + 0 * 0 = _
    ring
  have harea : ∀ ξ ∈ S, surfaceAreaElement F ξ = 1 - 2 * ξ 1 := fun ξ hξ ↦ by
    have hsum : ∑ i : Fin 3, ‖(toLp 2 ![0, 0, 1 - 2 * ξ 1]) i‖ ^ 2 = (1 - 2 * ξ 1) ^ 2 := by
      rw [Fin.sum_univ_three]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖1 - 2 * ξ 1‖ ^ 2 = _
      simp [sq_abs]
    rw [surfaceAreaElement_def, hnc_eq, EuclideanSpace.norm_eq, hsum]
    exact Real.sqrt_sq (by linarith [hξ.2.2])
  have hwit :
      ∃ ξ ∈ S, ¬ SatisfiesAngleCond F ξ ∧
        (∑ β : Fin 2, invFirstFundForm F ξ 1 β) < 0 := by
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1 / 4, 1 / 8]
    have hξ₀ : ξ₀ ∈ S := by
      simp only [S, ξ₀, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    refine ⟨ξ₀, hξ₀, ?_, ?_⟩
    · rw [satisfiesAngleCond_iff_metricDiagGt (hnc_S ξ₀ hξ₀)]
      have hl := hI10 ξ₀
      have hr := hI00 ξ₀
      simp only [ξ₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hl hr
      intro ⟨h, _⟩
      linarith
    · obtain ⟨_, _, ha10, ha11⟩ := invFirstFundForm_eq_div_det (hnc_S ξ₀ hξ₀)
      have hdet : 0 < (firstFundForm F ξ₀).det :=
        (firstFundForm_det_pos_iff F ξ₀).mpr (hnc_S ξ₀ hξ₀)
      rw [Fin.sum_univ_two, ha10, ha11, ← add_div]
      refine div_neg_of_neg_of_pos ?_ hdet
      have hl := hI10 ξ₀
      have hr := hI00 ξ₀
      simp only [ξ₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hl hr
      linarith
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' S = Set.Ioo (0 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) (1 / 4) := by
    ext ⟨x, y⟩; simp [e, S]
  have hint_prod : ∀ f : ℝ × ℝ → ℝ,
      (∫ ξ in S, f (ξ 0, ξ 1)) = ∫ p in Set.Ioo (0 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) (1 / 4), f p :=
    fun f ↦ by
      have h := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun ξ ↦ f (ξ 0, ξ 1)) S
      rw [hpre] at h
      have heval : (fun p : ℝ × ℝ ↦ f ((e p) 0, (e p) 1)) = f :=
        funext fun ⟨x, y⟩ ↦ by simp [e]
      rw [heval] at h
      exact h.symm
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    e '' (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) (1 / 4))
  have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image he_cont
  have hSK : S ⊆ K := fun ξ hξ ↦ ⟨(ξ 0, ξ 1),
    ⟨Set.Ioo_subset_Icc_self hξ.1, Set.Ioo_subset_Icc_self hξ.2⟩,
    by ext i; fin_cases i <;> simp [e]⟩
  have hK_box : ∀ ξ ∈ K, ξ 0 ∈ Set.Icc (0 : ℝ) 3 ∧ ξ 1 ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    rintro ξ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨by simpa [e] using hx, by simpa [e] using hy⟩
  have hpos_L :
      (rowSumLump (consistentMassMatrix F S (fun _ ↦ 1) (fun _ ↦ 1) B)).PosDef := by
    rw [lumpedMassMatrix_eq_directSum, Matrix.PosDef.fromBlocks_diagonal_iff]
    have hdisp : ∀ _ : Fin 3, (rowSumLump (dispMassBlock F S (fun _ ↦ 1) B)).PosDef :=
      fun _ ↦ by
        rw [rowSumLump_def, Matrix.posDef_diagonal_iff]
        intro i
        have hfun : (fun ξ ↦ (1 : ℝ) * B i ξ * B 0 ξ * surfaceAreaElement F ξ) =
            surfaceAreaElement F := by ext ξ; simp [B]
        have hu_int : IntegrableOn (surfaceAreaElement F) S := by
          have hbdd : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 1 - 2 * ξ 1) K := by
            fun_prop
          have hint1 : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 1 - 2 * ξ 1) S :=
            (hbdd.integrableOn_compact hK_cpt).mono_set hSK
          refine hint1.congr_fun ?_ hS_open.measurableSet
          intro ξ hξ; exact (harea ξ hξ).symm
        have hpos_int : 0 < ∫ ξ in S, surfaceAreaElement F ξ := by
          have hnn : 0 ≤ᵐ[volume.restrict S] fun ξ ↦ surfaceAreaElement F ξ :=
            Filter.Eventually.of_forall fun ξ ↦ surfaceAreaElement_nonneg F ξ
          rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hu_int]
          have hsub : S ⊆ Function.support (surfaceAreaElement F) ∩ S := fun ξ hξ ↦
            ⟨((surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr
              (hnc_S ξ hξ)).ne', hξ⟩
          exact (hS_open.measure_pos volume ⟨toLp 2 ![1, 1 / 8],
            ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩).trans_le (measure_mono hsub)
        rw [Matrix.rowSum_apply, Fin.sum_univ_one, dispMassBlock_apply]
        simpa only [hfun] using hpos_int
    refine ⟨Matrix.blockDiagonal_posDef_iff.mpr hdisp, Matrix.blockDiagonal_posDef_iff.mpr ?_⟩
    intro α
    have hdiag : rotLumpedBlock F S (fun _ ↦ 1) B α =
        Matrix.diagonal (fun i ↦ rotLumpedBlock F S (fun _ ↦ 1) B α i i) := by
      ext i j; by_cases hij : i = j <;> simp [rotLumpedBlock_def, rowSumLump_apply, hij]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i
    have hi_zero : ∀ β,
        rotMassBlock F S (fun _ ↦ 1) B α β i 0 =
          ∫ ξ in S, invFirstFundForm F ξ α β * surfaceAreaElement F ξ :=
      fun β ↦ by simp [rotMassBlock_apply, B]
    rw [rotLumpedBlock_def, Fin.sum_univ_two, Matrix.add_apply, rowSumLump_apply,
      rowSumLump_apply]
    simp only [↓reduceIte, Matrix.rowSum_apply, Fin.sum_univ_one, hi_zero 0, hi_zero 1]
    have hint_c : ∀ β, IntegrableOn
        (fun ξ ↦ invFirstFundForm F ξ α β * surfaceAreaElement F ξ) S := by
      intro β
      have hsub_int : ContinuousOn
          (fun ξ ↦ (invFirstFundForm F ξ α β) * (1 - 2 * ξ 1)) K := by
        have hnc_K : ∀ ξ ∈ K, normalCross F ξ ≠ 0 := fun ξ hξ h0 ↦ by
          have h2 : (normalCross F ξ) 2 = 0 :=
            congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
          rw [hnc_eq] at h2
          have hbox := (hK_box ξ hξ).2
          have : 1 - 2 * ξ 1 = 0 := by simpa using h2
          linarith [hbox.1, hbox.2]
        have hIcl : ∀ γ δ, ContinuousOn (fun ξ ↦ firstFundForm F ξ γ δ) K := fun γ δ ↦ by
          rcases (by fin_cases γ <;> simp : γ = 0 ∨ γ = 1) with rfl | rfl <;>
            rcases (by fin_cases δ <;> simp : δ = 0 ∨ δ = 1) with rfl | rfl
          · exact (by fun_prop : ContinuousOn
              (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (1 - 2 * ξ 1) ^ 2) K).congr
                fun ξ _ ↦ hI00 ξ
          · exact (by fun_prop : ContinuousOn
              (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * (1 - ξ 0) * (1 - 2 * ξ 1)) K).congr
                fun ξ _ ↦ hI01 ξ
          · exact (by fun_prop : ContinuousOn
              (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * (1 - ξ 0) * (1 - 2 * ξ 1)) K).congr
                fun ξ _ ↦ hI10 ξ
          · exact (by fun_prop : ContinuousOn
              (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 4 * (1 - ξ 0) ^ 2 + 1) K).congr
                fun ξ _ ↦ hI11 ξ
        have hdet_cl : ContinuousOn (fun ξ ↦ (firstFundForm F ξ).det) K := by
          have hfun : (fun ξ ↦ (firstFundForm F ξ).det) =
              fun ξ ↦ firstFundForm F ξ 0 0 * firstFundForm F ξ 1 1 -
                firstFundForm F ξ 0 1 * firstFundForm F ξ 1 0 := funext fun ξ ↦
            Matrix.det_fin_two _
          rw [hfun]; exact ((hIcl 0 0).mul (hIcl 1 1)).sub ((hIcl 0 1).mul (hIcl 1 0))
        have hdet_ne : ∀ ξ ∈ K, (firstFundForm F ξ).det ≠ 0 := fun ξ hξ ↦
          ((firstFundForm_det_pos_iff F ξ).mpr (hnc_K ξ hξ)).ne'
        have ha_cl : ContinuousOn (fun ξ ↦ invFirstFundForm F ξ α β) K := by
          rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl <;>
            rcases (by fin_cases β <;> simp : β = 0 ∨ β = 1) with rfl | rfl
          · exact ((hIcl 1 1).div hdet_cl hdet_ne).congr fun ξ hξ ↦
              (invFirstFundForm_eq_div_det (hnc_K ξ hξ)).1
          · exact ((hIcl 0 1).neg.div hdet_cl hdet_ne).congr fun ξ hξ ↦
              (invFirstFundForm_eq_div_det (hnc_K ξ hξ)).2.1
          · exact ((hIcl 1 0).neg.div hdet_cl hdet_ne).congr fun ξ hξ ↦
              (invFirstFundForm_eq_div_det (hnc_K ξ hξ)).2.2.1
          · exact ((hIcl 0 0).div hdet_cl hdet_ne).congr fun ξ hξ ↦
              (invFirstFundForm_eq_div_det (hnc_K ξ hξ)).2.2.2
        exact ha_cl.mul (by fun_prop)
      exact ((hsub_int.integrableOn_compact hK_cpt).mono_set hSK).congr_fun
        (fun ξ hξ ↦ by rw [harea ξ hξ]) hS_open.measurableSet
    rw [← integral_add (hint_c 0) (hint_c 1)]
    rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl
    · have hnn : 0 ≤ᵐ[volume.restrict S] fun ξ ↦
          invFirstFundForm F ξ 0 0 * surfaceAreaElement F ξ +
            invFirstFundForm F ξ 0 1 * surfaceAreaElement F ξ := by
        change ∀ᵐ ξ ∂volume.restrict S,
          0 ≤ invFirstFundForm F ξ 0 0 * surfaceAreaElement F ξ +
            invFirstFundForm F ξ 0 1 * surfaceAreaElement F ξ
        rw [ae_restrict_iff' hS_open.measurableSet]
        refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
        obtain ⟨ha00, ha01, _, _⟩ := invFirstFundForm_eq_div_det (hnc_S ξ hξ)
        have hdet : 0 < (firstFundForm F ξ).det :=
          (firstFundForm_det_pos_iff F ξ).mpr (hnc_S ξ hξ)
        rw [← add_mul, ha00, ha01, neg_div, ← sub_eq_add_neg, div_sub_div_same, hI11, hI01]
        have hnum : 0 ≤ 4 * (1 - ξ 0) ^ 2 + 1 - 2 * (1 - ξ 0) * (1 - 2 * ξ 1) := by
          have hx1 := hξ.2
          have hsq : (1 - 2 * ξ 1) ^ 2 < 1 := by nlinarith [hx1.1, hx1.2]
          nlinarith [sq_nonneg (2 * (1 - ξ 0) - (1 - 2 * ξ 1) / 2), hsq]
        exact mul_nonneg (div_nonneg hnum hdet.le) (surfaceAreaElement_nonneg F ξ)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn ((hint_c 0).add (hint_c 1))]
      have hsub : S ⊆ Function.support (fun ξ ↦
          invFirstFundForm F ξ 0 0 * surfaceAreaElement F ξ +
            invFirstFundForm F ξ 0 1 * surfaceAreaElement F ξ) ∩ S :=
          fun ξ hξ ↦ by
        obtain ⟨ha00, ha01, _, _⟩ := invFirstFundForm_eq_div_det (hnc_S ξ hξ)
        have hdet : 0 < (firstFundForm F ξ).det :=
          (firstFundForm_det_pos_iff F ξ).mpr (hnc_S ξ hξ)
        have hnum : 0 < 4 * (1 - ξ 0) ^ 2 + 1 - 2 * (1 - ξ 0) * (1 - 2 * ξ 1) := by
          have hx1 := hξ.2
          have hsq : (1 - 2 * ξ 1) ^ 2 < 1 := by nlinarith [hx1.1, hx1.2]
          nlinarith [sq_nonneg (2 * (1 - ξ 0) - (1 - 2 * ξ 1) / 2), hsq]
        have hpos1 :
            0 < invFirstFundForm F ξ 0 0 + invFirstFundForm F ξ 0 1 := by
          rw [ha00, ha01, neg_div, ← sub_eq_add_neg, div_sub_div_same, hI11, hI01]
          exact div_pos hnum hdet
        have hpos2 :=
          (surfaceAreaElement_pos_iff_normalCross_ne_zero F ξ).mpr (hnc_S ξ hξ)
        have hpos :
            0 < invFirstFundForm F ξ 0 0 * surfaceAreaElement F ξ +
              invFirstFundForm F ξ 0 1 * surfaceAreaElement F ξ := by
          rw [← add_mul]; exact mul_pos hpos1 hpos2
        exact ⟨hpos.ne', hξ⟩
      exact (hS_open.measure_pos volume ⟨toLp 2 ![1, 1 / 8],
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩).trans_le (measure_mono hsub)
    · have heq_lin : ∫ ξ in S,
          (invFirstFundForm F ξ 1 0 * surfaceAreaElement F ξ +
            invFirstFundForm F ξ 1 1 * surfaceAreaElement F ξ) =
          ∫ ξ in S, (2 * ξ 0 - 2 * ξ 1 - 1) := by
        refine setIntegral_congr_fun hS_open.measurableSet fun ξ hξ ↦ ?_
        obtain ⟨_, _, ha10, ha11⟩ := invFirstFundForm_eq_div_det (hnc_S ξ hξ)
        have ha_pos := harea ξ hξ
        have hdet : (firstFundForm F ξ).det = (1 - 2 * ξ 1) ^ 2 := by
          rw [← surfaceAreaElement_sq_eq_det_firstFundForm, ha_pos]
        rw [← add_mul, ha10, ha11, neg_div, add_comm, ← sub_eq_add_neg, div_sub_div_same,
          hI00, hI10, ha_pos, hdet]
        have hne : 1 - 2 * ξ 1 ≠ 0 := by linarith [hξ.2.2]
        field_simp [hne]
        ring
      rw [heq_lin, hint_prod (fun p : ℝ × ℝ ↦ 2 * p.1 - 2 * p.2 - 1)]
      have hint_rect : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * p.1 - 2 * p.2 - 1)
          (Set.Ioo (0 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) (1 / 4)) := by
        have hc : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.1 - 2 * p.2 - 1)
            (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) (1 / 4)) := by fun_prop
        exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [Measure.volume_eq_prod ℝ ℝ] at hint_rect ⊢
      rw [setIntegral_prod _ hint_rect]
      have hinner : ∀ x : ℝ, (∫ y in Set.Ioo (0 : ℝ) (1 / 4), 2 * x - 2 * y - 1) =
          (2 * x - 1) / 4 - 1 / 16 := fun x ↦ by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
        have hi0 : IntervalIntegrable (fun _ : ℝ ↦ 2 * x - 1) volume 0 (1 / 4) :=
          intervalIntegrable_const
        have hi1 : IntervalIntegrable (fun y : ℝ ↦ 2 * y) volume 0 (1 / 4) :=
          (continuous_const.mul continuous_id).intervalIntegrable _ _
        have hrew : (fun y : ℝ ↦ 2 * x - 2 * y - 1) = fun y ↦ (2 * x - 1) - 2 * y := by ext y; ring
        rw [hrew, intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
        norm_num
        ring
      simp_rw [hinner]
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hrew2 : (fun x : ℝ ↦ (2 * x - 1) / 4 - 1 / 16) = fun x ↦ (1 / 2) * x - 5 / 16 := by
        ext x; ring
      have hi0 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x) volume 0 3 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (5 / 16 : ℝ)) volume 0 3 :=
        intervalIntegrable_const
      rw [hrew2, intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
  exact ⟨hS_open, hS_conn, hnc_S, hwit, hpos_L⟩

/-- **Sharpness witness (`Article.tex:380-418`):** when `\eqref{eq: sufficient_cond}` fails across
the entire domain `S`, `L(M)` can become indefinite (`¬ L(M).PosDef`). Here
`F(ξ₁, ξ₂) = (ξ₁ + 2 ξ₂, ξ₂, 0)` gives `a^{21} + a^{22} = -1 < 0` on `S = (0, 1)^2`. -/
theorem exists_not_posDef_lumpedMassMatrix_of_violated_angleCond :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ toLp 2 ![ξ 0 + 2 * ξ 1, ξ 1, 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ | ξ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ξ 1 ∈ Set.Ioo (0 : ℝ) 1}
    let B : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    IsOpen S ∧ (∀ ξ ∈ S, normalCross F ξ ≠ 0) ∧ (∀ ξ ∈ S, ¬ SatisfiesAngleCond F ξ) ∧
      ¬ (rowSumLump (consistentMassMatrix F S (fun _ ↦ 1) (fun _ ↦ 1) B)).PosDef := by
  intro F S B
  have hS_open : IsOpen S :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hF_fun : F = fun ξ ↦ (P0 ξ + 2 * P1 ξ) • e0 + P1 ξ • e1 := by
    ext ξ k; fin_cases k <;> simp [F, P0, P1, e0, e1]
  have hfderiv : ∀ ξ,
      fderiv ℝ F ξ = (P0 + (2 : ℝ) • P1).smulRight e0 + P1.smulRight e1 := fun ξ ↦ by
    have h2 : HasFDerivAt (fun x ↦ (2 : ℝ) * P1 x) ((2 : ℝ) • P1) ξ := by
      convert (hasFDerivAt_const (2 : ℝ) ξ).fun_mul P1.hasFDerivAt using 1
      ext v; simp [P1]
    have hd0 := (P0.hasFDerivAt (x := ξ)).fun_add h2 |>.smul_const e0
    have hd1 := (P1.hasFDerivAt (x := ξ)).smul_const e1
    rw [hF_fun, (hd0.fun_add hd1).fderiv]
  have htan0 : ∀ ξ, paramTangent F ξ 0 = toLp 2 ![1, 0, 0] := fun ξ ↦ by
    rw [paramTangent_def, hfderiv]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have htan1 : ∀ ξ, paramTangent F ξ 1 = toLp 2 ![2, 1, 0] := fun ξ ↦ by
    rw [paramTangent_def, hfderiv]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have hnc_eq : ∀ ξ, normalCross F ξ = toLp 2 ![0, 0, 1] := fun ξ ↦ by
    rw [normalCross_def, htan0, htan1]; ext k; fin_cases k <;> simp [cross_apply]
  have hnc_all : ∀ ξ, normalCross F ξ ≠ 0 := fun ξ h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    rw [hnc_eq] at this; simp at this
  have hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0 := fun ξ _ ↦ hnc_all ξ
  have hI00 : ∀ ξ, firstFundForm F ξ 0 0 = 1 := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1
    norm_num
  have hI01 : ∀ ξ, firstFundForm F ξ 0 1 = 2 := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (2 : ℝ) * 1 + 1 * 0 + 0 * 0 = 2
    norm_num
  have hI10 : ∀ ξ, firstFundForm F ξ 1 0 = 2 := fun ξ ↦ by
    rw [firstFundForm_apply, htan0, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (1 : ℝ) * 2 + 0 * 1 + 0 * 0 = 2
    norm_num
  have hI11 : ∀ ξ, firstFundForm F ξ 1 1 = 5 := fun ξ ↦ by
    rw [firstFundForm_apply, htan1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    change (2 : ℝ) * 2 + 1 * 1 + 0 * 0 = 5
    norm_num
  have hang_no : ∀ ξ ∈ S, ¬ SatisfiesAngleCond F ξ := fun ξ hξ h ↦ by
    have hm := (satisfiesAngleCond_iff_metricDiagGt (hnc ξ hξ)).mp h
    rw [hI10, hI00] at hm; norm_num at hm
  refine ⟨hS_open, hnc, hang_no, fun hPD ↦ ?_⟩
  rw [lumpedMassMatrix_eq_directSum, Matrix.PosDef.fromBlocks_diagonal_iff] at hPD
  have hPD1 := Matrix.blockDiagonal_posDef_iff.mp hPD.2 1
  have hdiag : rotLumpedBlock F S (fun _ ↦ 1) B 1 =
      Matrix.diagonal (fun i ↦ rotLumpedBlock F S (fun _ ↦ 1) B 1 i i) := by
    ext i j; by_cases hij : i = j <;> simp [rotLumpedBlock_def, rowSumLump_apply, hij]
  rw [hdiag, Matrix.posDef_diagonal_iff] at hPD1
  have h00_pos := hPD1 0
  have hint_const : ∀ ξ,
      ((1 : ℝ) * B 0 ξ * B 0 ξ * invFirstFundForm F ξ 1 0 * surfaceAreaElement F ξ) = -2 ∧
      ((1 : ℝ) * B 0 ξ * B 0 ξ * invFirstFundForm F ξ 1 1 * surfaceAreaElement F ξ) = 1 := by
    intro ξ
    have hs : surfaceAreaElement F ξ = 1 := by
      have hsum : ∑ i : Fin 3, ‖(toLp 2 ![0, 0, (1 : ℝ)]) i‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_three]
        change ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2 = 1
        norm_num
      rw [surfaceAreaElement_def, hnc_eq, EuclideanSpace.norm_eq, hsum, Real.sqrt_one]
    have hdet : (firstFundForm F ξ).det = 1 := by
      rw [Matrix.det_fin_two, hI00, hI01, hI10, hI11]; norm_num
    obtain ⟨_, _, ha10, ha11⟩ := invFirstFundForm_eq_div_det (hnc_all ξ)
    have ha10' : invFirstFundForm F ξ 1 0 = -2 := by
      rw [ha10, hI10, hdet]; norm_num
    have ha11' : invFirstFundForm F ξ 1 1 = 1 := by
      rw [ha11, hI00, hdet]; norm_num
    refine ⟨?_, ?_⟩
    · rw [ha10', hs]; norm_num [B]
    · rw [ha11', hs]; norm_num [B]
  have hval : rotLumpedBlock F S (fun _ ↦ 1) B 1 0 0 =
      -(volume.real S) := by
    rw [rotLumpedBlock_def, Fin.sum_univ_two, Matrix.add_apply, rowSumLump_apply,
      rowSumLump_apply]
    simp only [↓reduceIte, Matrix.rowSum_apply, Fin.sum_univ_one, rotMassBlock_apply]
    simp_rw [(hint_const _).1, (hint_const _).2, setIntegral_const, smul_eq_mul]
    ring
  have hS_pos : 0 < volume.real S := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    refine ⟨hS_open.measure_pos volume ⟨toLp 2 ![1 / 2, 1 / 2],
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    have hle : volume S ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      refine measure_mono fun ξ hξ ↦ ?_
      simp only [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [hξ.1.1, hξ.1.2, hξ.2.1, hξ.2.2]
    exact hle.trans_lt measure_ball_lt_top
  rw [hval] at h00_pos
  linarith

end RemarksAndSharpness

end Papers.arxiv_2509_00522
