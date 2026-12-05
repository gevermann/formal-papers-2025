module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_03526.CurveConvergence

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Expectation Recurrence for Regularized RPIA Surface Fitting (Section 4.2)

This module formalizes the Algorithm 2 surface iteration, i.i.d. product probability space,
integrability, and exact matrix/Kronecker expectation recurrences from Section 4.2 of Cen, Zhang,
and Zhong, *A randomized progressive iterative regularization method for data fitting problems*
(`arXiv:2506.03526`):

1. **Algorithm 2 iterates on the i.i.d. product probability space**:
   `regRpiaSurfaceIter` executes `k` steps of Algorithm 2 along a sample sequence `ω : ℕ → ι₁ × ι₂`
   drawn from `rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne`. At `lam = 0`,
   `regRpiaSurfaceIter_zero_lam` recovers the Section 2.2 unregularized RPIA surface iteration.
2. **Exact matrix and Kronecker expectation recurrences**:
   `sum_rpiaBlockPMF_surface_outer`, `expectation_aug_sub_regRpiaSurfaceIter_succ`,
   `expectation_regRpiaSurfaceIter_vec_eq`, and `expectation_regRpiaSurfaceIter_eq`.

## Main declarations

- `Papers.arxiv_2506_03526.regRpiaSurfaceIter`
- `Papers.arxiv_2506_03526.regRpiaSurfaceIter_zero_lam`
- `Papers.arxiv_2506_03526.rpiaSurfaceMeasure`
- `Papers.arxiv_2506_03526.integrable_regRpiaSurfaceIter_entry`
- `Papers.arxiv_2506_03526.sum_rpiaBlockPMF_surface_outer`
- `Papers.arxiv_2506_03526.expectation_aug_sub_regRpiaSurfaceIter_succ`
- `Papers.arxiv_2506_03526.expectation_regRpiaSurfaceIter_vec_eq`
- `Papers.arxiv_2506_03526.expectation_regRpiaSurfaceIter_eq`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 2.2 (lines 91–120), Algorithm 2 (`\label{algorithm2}`,
  lines 281–296), and Section 4.2 (lines 355–417, eqs. `(398)`, `(409)`–`(416)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open Filter MeasureTheory Topology
open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Regularized RPIA surface iterates and i.i.d. sampling measure -/

section SurfaceIterates

/-- `k`-step regularized RPIA control-point grid iterate along block-index sequence
`ω : ℕ → ι₁ × ι₂`. -/
noncomputable def regRpiaSurfaceIter {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ) :
    ℕ → (ℕ → ι₁ × ι₂) → Matrix α₁ α₂ ℝ
  | 0, _ => P₀
  | k + 1, ω =>
    regRpiaSurfaceStep Ahat Bhat Qhat U V (ω k).1 (ω k).2
      (regRpiaSurfaceIter Ahat Bhat Qhat U V P₀ k ω)

/-- Zero-step unfolding for `regRpiaSurfaceIter`. -/
@[simp]
theorem regRpiaSurfaceIter_zero {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ)
    (ω : ℕ → ι₁ × ι₂) :
    regRpiaSurfaceIter Ahat Bhat Qhat U V P₀ 0 ω = P₀ := by rfl

/-- Step unfolding for `regRpiaSurfaceIter`. -/
@[simp]
theorem regRpiaSurfaceIter_succ {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ)
    (k : ℕ) (ω : ℕ → ι₁ × ι₂) :
    regRpiaSurfaceIter Ahat Bhat Qhat U V P₀ (k + 1) ω =
      regRpiaSurfaceStep Ahat Bhat Qhat U V (ω k).1 (ω k).2
        (regRpiaSurfaceIter Ahat Bhat Qhat U V P₀ k ω) := by rfl

/-- At `lam = 0`, regularized RPIA surface iterates on the augmented surface problem agree
identically with unregularized RPIA surface iterates on `(A, B, Q)`. -/
theorem regRpiaSurfaceIter_zero_lam {m p k₁ k₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m] [Fintype p] [Fintype k₁] [Fintype k₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    (A : Matrix m α₁ ℝ) (B : Matrix p α₂ ℝ) (Lu : Matrix k₁ α₁ ℝ) (Lv : Matrix k₂ α₂ ℝ)
    (Q : Matrix m p ℝ) (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ)
    (k : ℕ) (ω : ℕ → ι₁ × ι₂) :
    regRpiaSurfaceIter (augSurfaceLeft A 0 Lu) (augSurfaceRight B 0 Lv)
        (augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) U V P₀ k ω =
      regRpiaSurfaceIter A B Q U V P₀ k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [regRpiaSurfaceIter_succ, ih, regRpiaSurfaceStep_zero_lam]

/-- Genuine i.i.d. product probability measure on `ℕ → ι₁ × ι₂` for regularized RPIA surface
block sampling, with each step drawing `(t_k, s_k)` independently from
`rpiaBlockPMF Ahat PU hAhat_ne` and `rpiaBlockPMF Bhat PV hBhat_ne`. -/
noncomputable def rpiaSurfaceMeasure {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) :
    Measure (ℕ → ι₁ × ι₂) :=
  Measure.infinitePi (fun _ : ℕ ↦
    (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure)

/-- Definitional formula for `rpiaSurfaceMeasure`. -/
theorem rpiaSurfaceMeasure_def {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) :
    rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne =
      Measure.infinitePi (fun _ : ℕ ↦
        (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod
          (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure) := by rfl

/-- `rpiaSurfaceMeasure` is a probability measure. -/
instance isProbabilityMeasure_rpiaSurfaceMeasure {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [MeasurableSpace ι₁] [MeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) :
    IsProbabilityMeasure (rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne) := by
  rw [rpiaSurfaceMeasure_def]
  infer_instance

private noncomputable def regRpiaSurfaceIterFin {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ) :
    (k : ℕ) → (Fin k → ι₁ × ι₂) → Matrix α₁ α₂ ℝ
  | 0, _ => P₀
  | k + 1, τ =>
    regRpiaSurfaceStep Ahat Bhat Qhat U V (τ (Fin.last k)).1 (τ (Fin.last k)).2
      (regRpiaSurfaceIterFin Ahat Bhat Qhat U V P₀ k (fun j ↦ τ j.castSucc))

private lemma regRpiaSurfaceIter_eq_fin {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (U : ι₁ → Finset α₁) (V : ι₂ → Finset α₂) (P₀ : Matrix α₁ α₂ ℝ)
    (k : ℕ) (ω : ℕ → ι₁ × ι₂) :
    regRpiaSurfaceIter Ahat Bhat Qhat U V P₀ k ω =
      regRpiaSurfaceIterFin Ahat Bhat Qhat U V P₀ k (fun j : Fin k ↦ ω j.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [regRpiaSurfaceIter_succ, regRpiaSurfaceIterFin, Fin.val_last, Fin.val_castSucc]
    rw [ih]

private def finEquivRangeSurf (k : ℕ) : Fin k ≃ ↥(Finset.range k) where
  toFun j := ⟨j.1, Finset.mem_range.mpr j.2⟩
  invFun j := ⟨j.1, Finset.mem_range.mp j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Integrability of any entry of `regRpiaSurfaceIter` under `rpiaSurfaceMeasure`. -/
theorem integrable_regRpiaSurfaceIter_entry {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0)
    (P₀ : Matrix α₁ α₂ ℝ) (k : ℕ) (a : α₁) (b : α₂) :
    Integrable (fun ω ↦ regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b)
      (rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne) := by
  have hdep : (fun ω ↦ regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b) =
      (fun u : ↥(Finset.range k) → ι₁ × ι₂ ↦
        regRpiaSurfaceIterFin Ahat Bhat Qhat PU.block PV.block P₀ k
          (u ∘ finEquivRangeSurf k) a b) ∘
      (Finset.range k).restrict := by
    ext ω
    exact congrArg (fun M ↦ M a b)
      (regRpiaSurfaceIter_eq_fin Ahat Bhat Qhat PU.block PV.block P₀ k ω)
  rw [hdep, rpiaSurfaceMeasure_def]
  have hmp : MeasurePreserving (Finset.range k).restrict
      (Measure.infinitePi fun _ : ℕ ↦
        (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod
          (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure)
      (Measure.pi (fun _ : ↥(Finset.range k) ↦
        (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod
          (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure)) :=
    { measurable := Finset.measurable_restrict _
      map_eq := Measure.infinitePi_map_restrict (I := Finset.range k) _ }
  exact hmp.integrable_comp_of_integrable Integrable.of_finite

end SurfaceIterates

/-! ### 2. Exact matrix and Kronecker expectation recurrences -/

section SurfaceExpectationRecurrence

private lemma integral_matrix_left_mul_right {l m n p Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {μ : Measure Ω} (L : Matrix l m ℝ) (F : Ω → Matrix m n ℝ)
    (R : Matrix n p ℝ) (hF : ∀ r s, Integrable (fun ω ↦ F ω r s) μ) (i : l) (j : p) :
    ∫ ω, (L * F ω * R) i j ∂μ =
      (L * (Matrix.of fun r s ↦ ∫ ω, F ω r s ∂μ) * R) i j := by
  have hsum : ∀ ω, (L * F ω * R) i j =
      ∑ s : n, ∑ r : m, L i r * F ω r s * R s j := by
    intro ω
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun s _ ↦ by
    refine integrable_finsetSum _ fun r _ ↦ ?_
    exact ((hF r s).const_mul (L i r)).mul_const (R s j)]
  have hinner : ∀ s : n,
      (∫ ω, ∑ r : m, L i r * F ω r s * R s j ∂μ) =
        ∑ r : m, L i r * (∫ ω, F ω r s ∂μ) * R s j := by
    intro s
    rw [integral_finsetSum _ fun r _ ↦ ((hF r s).const_mul (L i r)).mul_const (R s j)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
  simp_rw [hinner]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc]

/-- Weighted double sum over independent block-sampling PMFs `(PU, PV)` equals the normalized
outer-product sandwich `(‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * Z * (Bhat * Bhatᵀ))`.
-/
theorem sum_rpiaBlockPMF_surface_outer {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) (Z : Matrix m₁ m₂ ℝ) :
    ∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          ((if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
            then (0 : ℝ)
            else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block i) *
              (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block j) *
                (colBlockSubmatrix Bhat (PV.block j))ᵀ))) =
      (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * Z * (Bhat * Bhatᵀ)) := by
  have hAnorm : 0 < ‖Ahat‖ ^ 2 := (frobenius_norm_sq_pos_iff Ahat).mpr hAhat_ne
  have hBnorm : 0 < ‖Bhat‖ ^ 2 := (frobenius_norm_sq_pos_iff Bhat).mpr hBhat_ne
  have hterm : ∀ (i : ι₁) (j : ι₂),
      (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ((rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          ((if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
            then (0 : ℝ)
            else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block i) *
              (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block j) *
                (colBlockSubmatrix Bhat (PV.block j))ᵀ)))) =
      (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
        (colBlockSubmatrix Ahat (PU.block i) *
          (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
          (colBlockSubmatrix Bhat (PV.block j) *
            (colBlockSubmatrix Bhat (PV.block j))ᵀ)) := by
    intro i j
    set wA := ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2
    set wB := ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2
    by_cases hw : wA * wB = 0
    · rcases mul_eq_zero.mp hw with hwA | hwB
      · have hMA : colBlockSubmatrix Ahat (PU.block i) = 0 := by simpa [wA] using hwA
        simp [hw, hMA]
      · have hMB : colBlockSubmatrix Bhat (PV.block j) = 0 := by simpa [wB] using hwB
        simp [hw, hMB]
    · have hwA : wA ≠ 0 := left_ne_zero_of_mul hw
      have hwB : wB ≠ 0 := right_ne_zero_of_mul hw
      have hpA : (rpiaBlockPMF Ahat PU hAhat_ne i).toReal = wA / ‖Ahat‖ ^ 2 :=
        rpiaBlockPMF_apply Ahat PU hAhat_ne i
      have hpB : (rpiaBlockPMF Bhat PV hBhat_ne j).toReal = wB / ‖Bhat‖ ^ 2 :=
        rpiaBlockPMF_apply Bhat PV hBhat_ne j
      rw [hpA, hpB, ite_eq_right hw, smul_smul, smul_smul]
      congr 1
      field_simp [hwA, hwB, hAnorm.ne', hBnorm.ne']
  have hpull : ∀ i : ι₁,
      (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          ((if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
            then (0 : ℝ)
            else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block i) *
              (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block j) *
                (colBlockSubmatrix Bhat (PV.block j))ᵀ))) =
      ∑ j : ι₂, (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
        (colBlockSubmatrix Ahat (PU.block i) *
          (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
          (colBlockSubmatrix Bhat (PV.block j) *
            (colBlockSubmatrix Bhat (PV.block j))ᵀ)) := by
    intro i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ hterm i j
  simp_rw [hpull]
  have hpull2 :
      ∑ i : ι₁, ∑ j : ι₂, (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
        (colBlockSubmatrix Ahat (PU.block i) *
          (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
          (colBlockSubmatrix Bhat (PV.block j) *
            (colBlockSubmatrix Bhat (PV.block j))ᵀ)) =
      (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
        ∑ i : ι₁, ∑ j : ι₂,
          colBlockSubmatrix Ahat (PU.block i) *
            (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
            (colBlockSubmatrix Bhat (PV.block j) *
              (colBlockSubmatrix Bhat (PV.block j))ᵀ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
  rw [hpull2]
  congr 1
  have hsumB : ∀ i : ι₁,
      (∑ j : ι₂, colBlockSubmatrix Ahat (PU.block i) *
        (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
        (colBlockSubmatrix Bhat (PV.block j) * (colBlockSubmatrix Bhat (PV.block j))ᵀ)) =
      colBlockSubmatrix Ahat (PU.block i) * (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
        (Bhat * Bhatᵀ) := by
    intro i
    rw [← Matrix.mul_sum, sum_colBlockSubmatrix_mul_transpose Bhat PV]
  simp_rw [hsumB]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, sum_colBlockSubmatrix_mul_transpose Ahat PU]

private lemma integral_prod_aug_sub_regRpiaSurfaceStep {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0)
    (P PStar : Matrix α₁ α₂ ℝ)
    (hPStar : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat)
    (r : m₁) (s : m₂) :
    let ν : Measure (ι₁ × ι₂) :=
      (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure
    let Z := Ahat * (P - PStar) * Bhatᵀ
    ∫ ij : ι₁ × ι₂,
      (Ahat * (regRpiaSurfaceStep Ahat Bhat Qhat PU.block PV.block ij.1 ij.2 P - PStar) *
        Bhatᵀ) r s ∂ν =
      (Z - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * Z * (Bhat * Bhatᵀ))) r s := by
  intro ν Z
  let ν₁ : Measure ι₁ := (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure
  let ν₂ : Measure ι₂ := (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure
  have hstep : ∀ ij : ι₁ × ι₂,
      (Ahat * (regRpiaSurfaceStep Ahat Bhat Qhat PU.block PV.block ij.1 ij.2 P - PStar) *
          Bhatᵀ) r s =
        (Z -
          (if ‖colBlockSubmatrix Ahat (PU.block ij.1)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block ij.2)‖ ^ 2 = 0
           then (0 : ℝ)
           else (‖colBlockSubmatrix Ahat (PU.block ij.1)‖ ^ 2 *
                 ‖colBlockSubmatrix Bhat (PV.block ij.2)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block ij.1) *
              (colBlockSubmatrix Ahat (PU.block ij.1))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block ij.2) *
                (colBlockSubmatrix Bhat (PV.block ij.2))ᵀ))) r s := fun ij ↦
    congrArg (fun M : Matrix m₁ m₂ ℝ ↦ M r s)
      (aug_mul_regRpiaSurfaceStep_sub Ahat Bhat Qhat PU.block PV.block ij.1 ij.2 P PStar hPStar)
  simp_rw [hstep]
  change ∫ ij : ι₁ × ι₂, _ ∂(ν₁.prod ν₂) = _
  rw [integral_prod _ Integrable.of_finite]
  have hinner_j : ∀ i : ι₁,
      (∫ j : ι₂, (Z -
        (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
              ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
         then (0 : ℝ)
         else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
               ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
          (colBlockSubmatrix Ahat (PU.block i) *
            (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
            (colBlockSubmatrix Bhat (PV.block j) *
              (colBlockSubmatrix Bhat (PV.block j))ᵀ))) r s ∂ν₂) =
      ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
        (Z -
          (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
           then (0 : ℝ)
           else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                 ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block i) *
              (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block j) *
                (colBlockSubmatrix Bhat (PV.block j))ᵀ))) r s :=
    fun _ ↦ PMF.integral_eq_sum _ _
  simp_rw [hinner_j]
  rw [PMF.integral_eq_sum]
  have hsum_ij :
      (∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          (Z -
            (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
             then (0 : ℝ)
             else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                   ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
              (colBlockSubmatrix Ahat (PU.block i) *
                (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
                (colBlockSubmatrix Bhat (PV.block j) *
                  (colBlockSubmatrix Bhat (PV.block j))ᵀ))) r s) =
      (∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          (Z -
            (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
             then (0 : ℝ)
             else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                   ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
              (colBlockSubmatrix Ahat (PU.block i) *
                (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
                (colBlockSubmatrix Bhat (PV.block j) *
                  (colBlockSubmatrix Bhat (PV.block j))ᵀ)))) r s := by
    simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [hsum_ij]
  have hprobA : ∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal = 1 := by
    have htsum : ∑' i : ι₁, rpiaBlockPMF Ahat PU hAhat_ne i = 1 :=
      (rpiaBlockPMF Ahat PU hAhat_ne).tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top _ i), htsum, ENNReal.toReal_one]
  have hprobB : ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal = 1 := by
    have htsum : ∑' j : ι₂, rpiaBlockPMF Bhat PV hBhat_ne j = 1 :=
      (rpiaBlockPMF Bhat PV hBhat_ne).tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun j _ ↦ PMF.apply_ne_top _ j), htsum, ENNReal.toReal_one]
  have hconst :
      (∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal • Z) = Z := by
    have hB : (∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal • Z) = Z := by
      rw [← Finset.sum_smul, hprobB, one_smul]
    simp_rw [hB, ← Finset.sum_smul, hprobA, one_smul]
  have hinner_split : ∀ i : ι₁,
      (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          (Z -
            (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
             then (0 : ℝ)
             else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                   ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
              (colBlockSubmatrix Ahat (PU.block i) *
                (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
                (colBlockSubmatrix Bhat (PV.block j) *
                  (colBlockSubmatrix Bhat (PV.block j))ᵀ))) =
      (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        (∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal • Z) -
      (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        (∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          ((if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
            then (0 : ℝ)
            else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (PU.block i) *
              (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
              (colBlockSubmatrix Bhat (PV.block j) *
                (colBlockSubmatrix Bhat (PV.block j))ᵀ)))) := by
    intro i
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [smul_sub]
  have hmat :
      (∑ i : ι₁, (rpiaBlockPMF Ahat PU hAhat_ne i).toReal •
        ∑ j : ι₂, (rpiaBlockPMF Bhat PV hBhat_ne j).toReal •
          (Z -
            (if ‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                  ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2 = 0
             then (0 : ℝ)
             else (‖colBlockSubmatrix Ahat (PU.block i)‖ ^ 2 *
                   ‖colBlockSubmatrix Bhat (PV.block j)‖ ^ 2)⁻¹) •
              (colBlockSubmatrix Ahat (PU.block i) *
                (colBlockSubmatrix Ahat (PU.block i))ᵀ * Z *
                (colBlockSubmatrix Bhat (PV.block j) *
                  (colBlockSubmatrix Bhat (PV.block j))ᵀ)))) =
      Z - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * Z * (Bhat * Bhatᵀ)) := by
    simp_rw [hinner_split, Finset.sum_sub_distrib]
    rw [hconst, sum_rpiaBlockPMF_surface_outer Ahat Bhat PU PV hAhat_ne hBhat_ne Z]
  rw [hmat]

/-- Exact one-step expectation recurrence for `Z_k(ω) = Ahat * (P_k(ω) - PStar) * Bhatᵀ`. -/
theorem expectation_aug_sub_regRpiaSurfaceIter_succ {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0)
    (P₀ PStar : Matrix α₁ α₂ ℝ)
    (hPStar : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat) (k : ℕ) :
    let μ := rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne
    let EZ : ℕ → Matrix m₁ m₂ ℝ := fun n ↦
      Matrix.of fun r s ↦
        ∫ ω, (Ahat * (regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar) *
          Bhatᵀ) r s ∂μ
    EZ (k + 1) =
      EZ k - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * EZ k * (Bhat * Bhatᵀ)) := by
  intro μ EZ
  let ν : Measure (ι₁ × ι₂) :=
    (rpiaBlockPMF Ahat PU hAhat_ne).toMeasure.prod (rpiaBlockPMF Bhat PV hBhat_ne).toMeasure
  let ZFin : (n : ℕ) → (Fin n → ι₁ × ι₂) → Matrix m₁ m₂ ℝ := fun n τ ↦
    Ahat * (regRpiaSurfaceIterFin Ahat Bhat Qhat PU.block PV.block P₀ n τ - PStar) * Bhatᵀ
  have hZ_eq : ∀ (n : ℕ) (ω : ℕ → ι₁ × ι₂) (r : m₁) (s : m₂),
      (Ahat * (regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar) * Bhatᵀ) r s =
        ZFin n (fun j : Fin n ↦ ω j.1) r s := by
    intro n ω r s
    dsimp only [ZFin]
    rw [regRpiaSurfaceIter_eq_fin]
  have hEZ_fin : ∀ (n : ℕ) (r : m₁) (s : m₂),
      EZ n r s = ∫ τ : Fin n → ι₁ × ι₂, ZFin n τ r s ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    intro n r s
    dsimp only [EZ, Matrix.of_apply]
    simp_rw [hZ_eq n, μ, rpiaSurfaceMeasure_def]
    exact integral_infinitePi_fin_prefix ν n (fun τ ↦ ZFin n τ r s)
  ext r s
  rw [hEZ_fin (k + 1) r s, integral_pi_fin_succ_last ν k (fun τ ↦ ZFin (k + 1) τ r s)]
  have hinner : ∀ τ : Fin k → ι₁ × ι₂,
      ∫ ij : ι₁ × ι₂, ZFin (k + 1) (Fin.snoc τ ij) r s ∂ν =
        (ZFin k τ - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
          ((Ahat * Ahatᵀ) * ZFin k τ * (Bhat * Bhatᵀ))) r s := by
    intro τ
    have hsnoc : ∀ ij : ι₁ × ι₂,
        ZFin (k + 1) (Fin.snoc τ ij) r s =
          (Ahat * (regRpiaSurfaceStep Ahat Bhat Qhat PU.block PV.block ij.1 ij.2
            (regRpiaSurfaceIterFin Ahat Bhat Qhat PU.block PV.block P₀ k τ) - PStar) *
              Bhatᵀ) r s := by
      intro ij
      dsimp only [ZFin, regRpiaSurfaceIterFin]
      have hsnoc_last : Fin.snoc (α := fun _ ↦ ι₁ × ι₂) τ ij (Fin.last k) = ij :=
        Fin.snoc_last (α := fun _ ↦ ι₁ × ι₂) ij τ
      have hsnoc_cast :
          (fun j : Fin k ↦ Fin.snoc (α := fun _ ↦ ι₁ × ι₂) τ ij j.castSucc) = τ := by
        ext j
        · exact congrArg Prod.fst (Fin.snoc_castSucc (α := fun _ ↦ ι₁ × ι₂) ij τ j)
        · exact congrArg Prod.snd (Fin.snoc_castSucc (α := fun _ ↦ ι₁ × ι₂) ij τ j)
      rw [hsnoc_last, hsnoc_cast]
    simp_rw [hsnoc]
    exact integral_prod_aug_sub_regRpiaSurfaceStep Ahat Bhat Qhat PU PV hAhat_ne hBhat_ne
      (regRpiaSurfaceIterFin Ahat Bhat Qhat PU.block PV.block P₀ k τ) PStar hPStar r s
  simp_rw [hinner]
  have hrhs :
      (EZ k - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ • ((Ahat * Ahatᵀ) * EZ k * (Bhat * Bhatᵀ))) r s =
      (∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r s ∂(Measure.pi fun _ : Fin k ↦ ν)) -
        (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ *
          ((Ahat * Ahatᵀ) *
            (Matrix.of fun r' s' ↦
              ∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r' s' ∂(Measure.pi fun _ : Fin k ↦ ν)) *
            (Bhat * Bhatᵀ)) r s := by
    have hez_mat : EZ k = Matrix.of fun r' s' ↦
        ∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r' s' ∂(Measure.pi fun _ : Fin k ↦ ν) := by
      ext r' s'; exact hEZ_fin k r' s'
    change EZ k r s - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ * ((Ahat * Ahatᵀ) * EZ k * (Bhat * Bhatᵀ)) r s =
      _
    rw [← hez_mat, hEZ_fin k r s]
  rw [hrhs]
  have hsub_int :
      (∫ τ : Fin k → ι₁ × ι₂, (ZFin k τ r s -
        ((‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
          ((Ahat * Ahatᵀ) * ZFin k τ * (Bhat * Bhatᵀ))) r s)
        ∂(Measure.pi fun _ : Fin k ↦ ν)) =
      (∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r s ∂(Measure.pi fun _ : Fin k ↦ ν)) -
        (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ *
          ∫ τ : Fin k → ι₁ × ι₂, ((Ahat * Ahatᵀ) * ZFin k τ * (Bhat * Bhatᵀ)) r s
            ∂(Measure.pi fun _ : Fin k ↦ ν) := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul]
  calc (∫ τ : Fin k → ι₁ × ι₂, (ZFin k τ - (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ •
          ((Ahat * Ahatᵀ) * ZFin k τ * (Bhat * Bhatᵀ))) r s ∂(Measure.pi fun _ : Fin k ↦ ν))
      = (∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r s ∂(Measure.pi fun _ : Fin k ↦ ν)) -
          (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ *
            ∫ τ : Fin k → ι₁ × ι₂, ((Ahat * Ahatᵀ) * ZFin k τ * (Bhat * Bhatᵀ)) r s
              ∂(Measure.pi fun _ : Fin k ↦ ν) := hsub_int
    _ = (∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r s ∂(Measure.pi fun _ : Fin k ↦ ν)) -
          (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ *
            ((Ahat * Ahatᵀ) *
              (Matrix.of fun r' s' ↦
                ∫ τ : Fin k → ι₁ × ι₂, ZFin k τ r' s' ∂(Measure.pi fun _ : Fin k ↦ ν)) *
              (Bhat * Bhatᵀ)) r s := by
          congr 2
          exact integral_matrix_left_mul_right (Ahat * Ahatᵀ) (ZFin k) (Bhat * Bhatᵀ)
            (fun _ _ ↦ Integrable.of_finite) r s

/-- Closed-form vectorized expectation formula for regularized RPIA surface control points at
iteration `k`. -/
theorem expectation_regRpiaSurfaceIter_vec_eq {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) (P₀ : Matrix α₁ α₂ ℝ) (k : ℕ) :
    let PStar : Matrix α₁ α₂ ℝ :=
      (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹
    let EP : Matrix α₁ α₂ ℝ := Matrix.of fun a b ↦
      ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b
        ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)
    EP.vec =
      PStar.vec +
        (1 - (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹ • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))) ^ k *ᵥ
          (P₀ - PStar).vec := by
  classical
  intro PStar EP
  have hPDA : (Ahatᵀ * Ahat).PosDef := posDef_transpose_mul_self_of_injective Ahat hAhat
  have hPDB : (Bhatᵀ * Bhat).PosDef := posDef_transpose_mul_self_of_injective Bhat hBhat
  have hdetA : IsUnit (Ahatᵀ * Ahat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDA.isUnit
  have hdetB : IsUnit (Bhatᵀ * Bhat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDB.isUnit
  have hPStar : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat := by
    dsimp only [PStar]
    calc (Ahatᵀ * Ahat) * ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹) *
          (Bhatᵀ * Bhat)
        = ((Ahatᵀ * Ahat) * (Ahatᵀ * Ahat)⁻¹) * (Ahatᵀ * Qhat * Bhat) *
            ((Bhatᵀ * Bhat)⁻¹ * (Bhatᵀ * Bhat)) := by simp only [Matrix.mul_assoc]
      _ = Ahatᵀ * Qhat * Bhat := by
          rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mul,
            Matrix.mul_one]
  let μ := rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne
  let EPn : ℕ → Matrix α₁ α₂ ℝ := fun n ↦ Matrix.of fun a b ↦
    ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω a b ∂μ
  let EZn : ℕ → Matrix m₁ m₂ ℝ := fun n ↦ Matrix.of fun r s ↦
    ∫ ω, (Ahat * (regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar) *
      Bhatᵀ) r s ∂μ
  have hEZn_eq : ∀ n, EZn n = Ahat * (EPn n - PStar) * Bhatᵀ := by
    intro n
    ext r s
    dsimp only [EZn, Matrix.of_apply]
    have hint : ∀ a b,
        Integrable (fun ω ↦
          (regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar) a b) μ :=
      fun a b ↦ (integrable_regRpiaSurfaceIter_entry Ahat Bhat Qhat PU PV hAhat_ne hBhat_ne P₀
        n a b).sub (integrable_const _)
    rw [integral_matrix_left_mul_right Ahat
      (fun ω ↦ regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar)
      Bhatᵀ hint r s]
    have hmat_sub : (Matrix.of fun a b ↦
        ∫ ω, (regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ n ω - PStar) a b ∂μ) =
        EPn n - PStar := by
      ext a b
      simp only [Matrix.of_apply, Matrix.sub_apply, EPn]
      rw [integral_sub (integrable_regRpiaSurfaceIter_entry Ahat Bhat Qhat PU PV hAhat_ne hBhat_ne
        P₀ n a b) (integrable_const _), integral_const]
      simp [μ]
    rw [hmat_sub]
  let K : Matrix (α₂ × α₁) (α₂ × α₁) ℝ := (Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat)
  let c : ℝ := (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹
  have hc_comm : c = (‖Ahat‖ ^ 2 * ‖Bhat‖ ^ 2)⁻¹ := by ring
  have hrec : ∀ n, (Bhatᵀ ⊗ₖ Ahatᵀ) *ᵥ (EZn n).vec =
      (1 - c • K) ^ n *ᵥ ((Bhatᵀ ⊗ₖ Ahatᵀ) *ᵥ (EZn 0).vec) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := expectation_aug_sub_regRpiaSurfaceIter_succ Ahat Bhat Qhat PU PV hAhat_ne
        hBhat_ne P₀ PStar hPStar n
      dsimp only at hstep
      have hZvec : (EZn (n + 1)).vec =
          (EZn n).vec - c • ((Bhat * Bhatᵀ) ⊗ₖ (Ahat * Ahatᵀ)) *ᵥ (EZn n).vec := by
        have hstep' : EZn (n + 1) = EZn n - c • ((Ahat * Ahatᵀ) * EZn n * (Bhat * Bhatᵀ)) := by
          simpa [EZn, μ, hc_comm] using hstep
        rw [hstep', Matrix.vec_sub, Matrix.vec_smul]
        congr 2
        have hBT : (Bhat * Bhatᵀ)ᵀ = Bhat * Bhatᵀ := by simp [Matrix.transpose_mul]
        rw [Matrix.kronecker_mulVec_vec, hBT]
      have hinter : (Bhatᵀ ⊗ₖ Ahatᵀ) * (1 - c • ((Bhat * Bhatᵀ) ⊗ₖ (Ahat * Ahatᵀ))) =
          (1 - c • K) * (Bhatᵀ ⊗ₖ Ahatᵀ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 2
        calc (Bhatᵀ ⊗ₖ Ahatᵀ) * ((Bhat * Bhatᵀ) ⊗ₖ (Ahat * Ahatᵀ))
            = (Bhatᵀ * (Bhat * Bhatᵀ)) ⊗ₖ (Ahatᵀ * (Ahat * Ahatᵀ)) := by
                rw [← Matrix.mul_kronecker_mul]
          _ = ((Bhatᵀ * Bhat) * Bhatᵀ) ⊗ₖ ((Ahatᵀ * Ahat) * Ahatᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = K * (Bhatᵀ ⊗ₖ Ahatᵀ) := by
                rw [← Matrix.mul_kronecker_mul]
      have hstep_vec : (EZn (n + 1)).vec =
          (1 - c • ((Bhat * Bhatᵀ) ⊗ₖ (Ahat * Ahatᵀ))) *ᵥ (EZn n).vec := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hZvec]
      rw [hstep_vec, Matrix.mulVec_mulVec, hinter, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_mulVec, ← pow_succ']
  have hpow_comm : ∀ n, (1 - c • K) ^ n * K = K * (1 - c • K) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (1 - c • K) * K = K * (1 - c • K) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul]
      rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hK_vec : ∀ X : Matrix α₁ α₂ ℝ,
      (Bhatᵀ ⊗ₖ Ahatᵀ) *ᵥ (Ahat * X * Bhatᵀ).vec = K *ᵥ X.vec := by
    intro X
    rw [← Matrix.kronecker_mulVec_vec Ahat X Bhat, Matrix.mulVec_mulVec,
      ← Matrix.mul_kronecker_mul]
  have h0 : EZn 0 = Ahat * (P₀ - PStar) * Bhatᵀ := by
    ext r s
    dsimp only [EZn, Matrix.of_apply]
    simp [μ]
  have hgram : K *ᵥ (EPn k - PStar).vec = K *ᵥ ((1 - c • K) ^ k *ᵥ (P₀ - PStar).vec) := by
    calc K *ᵥ (EPn k - PStar).vec
        = (Bhatᵀ ⊗ₖ Ahatᵀ) *ᵥ (EZn k).vec := by rw [hEZn_eq k, hK_vec]
      _ = (1 - c • K) ^ k *ᵥ ((Bhatᵀ ⊗ₖ Ahatᵀ) *ᵥ (EZn 0).vec) := hrec k
      _ = (1 - c • K) ^ k *ᵥ (K *ᵥ (P₀ - PStar).vec) := by rw [h0, hK_vec]
      _ = ((1 - c • K) ^ k * K) *ᵥ (P₀ - PStar).vec := by rw [Matrix.mulVec_mulVec]
      _ = (K * (1 - c • K) ^ k) *ᵥ (P₀ - PStar).vec := by rw [hpow_comm k]
      _ = K *ᵥ ((1 - c • K) ^ k *ᵥ (P₀ - PStar).vec) := by rw [← Matrix.mulVec_mulVec]
  have hPDK : K.PosDef := Matrix.PosDef.kronecker hPDB hPDA
  have hK_inj : Function.Injective K.mulVec := by
    intro v₁ v₂ hv
    have hdiff : K *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    by_contra hne
    have hpos := hPDK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [hdiff, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdiff : (EPn k - PStar).vec = (1 - c • K) ^ k *ᵥ (P₀ - PStar).vec := hK_inj hgram
  rw [Matrix.vec_sub] at hdiff
  change (EPn k).vec = PStar.vec + (1 - c • K) ^ k *ᵥ (P₀ - PStar).vec
  funext ji
  have hji := congr_fun hdiff ji
  simp only [Pi.sub_apply, Pi.add_apply] at hji ⊢
  linarith

/-- Closed-form matrix expectation formula for regularized RPIA surface control points at
iteration `k`:
`𝔼[P_k] = PStar + vecLinearEquiv.symm ((1 - c • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))) ^ k *ᵥ`
`(P₀ - PStar).vec)`. -/
theorem expectation_regRpiaSurfaceIter_eq {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec)
    (hAhat_ne : Ahat ≠ 0) (hBhat_ne : Bhat ≠ 0) (P₀ : Matrix α₁ α₂ ℝ) (k : ℕ) :
    let PStar : Matrix α₁ α₂ ℝ :=
      (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹
    (Matrix.of fun a b ↦
      ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b
        ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)) =
      PStar +
        (Matrix.vecLinearEquiv ℝ α₁ α₂).symm
          ((1 - (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹ • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))) ^ k *ᵥ
            (P₀ - PStar).vec) := by
  intro PStar
  apply Matrix.vec_inj.mp
  rw [Matrix.vec_add]
  have hsymm : ((Matrix.vecLinearEquiv ℝ α₁ α₂).symm
      ((1 - (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹ • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))) ^ k *ᵥ
        (P₀ - PStar).vec)).vec =
      (1 - (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹ • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))) ^ k *ᵥ
        (P₀ - PStar).vec := by
    ext ⟨b, a⟩
    simp [Matrix.vec]
  rw [hsymm]
  exact expectation_regRpiaSurfaceIter_vec_eq Ahat Bhat Qhat PU PV hAhat hBhat hAhat_ne hBhat_ne
    P₀ k

end SurfaceExpectationRecurrence

end Papers.arxiv_2506_03526
