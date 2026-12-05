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
public import Papers.arxiv_2506_03526.RpiaStep
public import Papers.arxiv_2506_03526.SpectralContraction

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Convergence in Expectation for Regularized RPIA Curve Fitting (Section 4.1)

This module formalizes Algorithm 1 and Theorem 4.1 of Cen, Zhang, and Zhong, *A randomized
progressive iterative regularization method for data fitting problems* (`arXiv:2506.03526`):

1. **Iterates on the i.i.d. product probability space**:
   `regRpiaCurveIter` executes `k` steps of Algorithm 1 along a sample sequence `ω : ℕ → ι` of
   block indices drawn from the genuine i.i.d. product measure
   `rpiaCurveMeasure Ahat P hAhat_ne`, defined as the infinite product of
   `(rpiaBlockPMF Ahat P hAhat_ne).toMeasure`. At `lam = 0`, `regRpiaCurveIter_zero_lam` recovers
   the Section 2.1 unregularized RPIA curve iteration.
2. **Normal equations and exact expectation recurrence**:
   `isLeastSquares_curve_iff_normal` and `isUniqueMin_leastSquaresCurve` characterize the
   least-squares minimizer `pStar` via `(Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat`.
   For `z_k(ω) = Ahat *ᵥ (p_k(ω) - pStar)`, we prove
   `∫ ω, z_{k+1}(ω) ∂μ = (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) *ᵥ (∫ ω, z_k(ω) ∂μ)`
   and hence
   `∫ ω, p_k(ω) ∂μ = pStar + (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar)`.
3. **Convergence in expectation**:
   Under full column rank (`Function.Injective Ahat.mulVec`), the expected control point vector
   converges to `pStar = (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)`
   (`tendsto_expectation_regRpiaCurveIter`), and for any blending basis `{μ_i}` and vector data
   in `ℝ^d`, the expected fitting curve converges pointwise to `fittingCurve μ_basis pStar x`
   (`tendsto_expectation_regRpiaFittingCurve`,
   `tendsto_expectation_regRpiaFittingCurve_collocation`).

## Main declarations

- `Papers.arxiv_2506_03526.regRpiaCurveIter`,
  `Papers.arxiv_2506_03526.regRpiaCurveIter_zero_lam`,
  `Papers.arxiv_2506_03526.rpiaCurveMeasure`
- `Papers.arxiv_2506_03526.integral_infinitePi_fin_prefix`,
  `Papers.arxiv_2506_03526.integral_pi_fin_succ_last`
- `Papers.arxiv_2506_03526.isLeastSquares_curve_iff_normal`,
  `Papers.arxiv_2506_03526.isUniqueMin_leastSquaresCurve`
- `Papers.arxiv_2506_03526.expectation_aug_sub_regRpiaCurveIter_succ`,
  `Papers.arxiv_2506_03526.expectation_regRpiaCurveIter_eq`
- `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaCurveIter`,
  `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaFittingCurve`,
  `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaFittingCurve_collocation`
- `Papers.arxiv_2506_03526.exists_nontrivial_curveConvergence_witness`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 2.1 (lines 61–90), Algorithm 1 (lines 200–211), and
  Section 4.1, Theorem 4.1 (lines 300–348).
-/

public section

namespace Papers.arxiv_2506_03526

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Regularized RPIA curve iterates and i.i.d. sampling measure -/

section CurveIterates

/-- `k`-step regularized RPIA control-point iterate along block-index sequence `ω : ℕ → ι`. -/
noncomputable def regRpiaCurveIter {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (p₀ : α → ℝ) :
    ℕ → (ℕ → ι) → (α → ℝ)
  | 0, _ => p₀
  | k + 1, ω => regRpiaCurveStep Ahat qhat U (ω k) (regRpiaCurveIter Ahat qhat U p₀ k ω)

/-- Zero-step unfolding for `regRpiaCurveIter`. -/
@[simp]
theorem regRpiaCurveIter_zero {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (p₀ : α → ℝ) (ω : ℕ → ι) :
    regRpiaCurveIter Ahat qhat U p₀ 0 ω = p₀ := by rfl

/-- Step unfolding for `regRpiaCurveIter`. -/
@[simp]
theorem regRpiaCurveIter_succ {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (p₀ : α → ℝ) (k : ℕ) (ω : ℕ → ι) :
    regRpiaCurveIter Ahat qhat U p₀ (k + 1) ω =
      regRpiaCurveStep Ahat qhat U (ω k) (regRpiaCurveIter Ahat qhat U p₀ k ω) := by rfl

/-- At `lam = 0`, regularized RPIA curve iterates on `(augCurveMatrix A 0 Γ, augCurveVec q)`
agree identically with unregularized RPIA curve iterates on `(A, q)`. -/
theorem regRpiaCurveIter_zero_lam {m k ι α : Type*} [Fintype m] [Fintype k] [Fintype α]
    [DecidableEq α] (A : Matrix m α ℝ) (Γ : Matrix k α ℝ) (q : m → ℝ) (U : ι → Finset α)
    (p₀ : α → ℝ) (step : ℕ) (ω : ℕ → ι) :
    regRpiaCurveIter (augCurveMatrix A 0 Γ) (augCurveVec (k := k) q) U p₀ step ω =
      regRpiaCurveIter A q U p₀ step ω := by
  induction step with
  | zero => rfl
  | succ step ih => simp only [regRpiaCurveIter_succ, ih, regRpiaCurveStep_zero_lam]

/-- Genuine i.i.d. product probability measure on `ℕ → ι` for regularized RPIA curve block
sampling, with each coordinate distributed as `rpiaBlockPMF Ahat P hAhat_ne`. -/
noncomputable def rpiaCurveMeasure {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [MeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0) :
    Measure (ℕ → ι) :=
  Measure.infinitePi (fun _ : ℕ ↦ (rpiaBlockPMF Ahat P hAhat_ne).toMeasure)

/-- Definitional formula for `rpiaCurveMeasure`. -/
theorem rpiaCurveMeasure_def {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [MeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0) :
    rpiaCurveMeasure Ahat P hAhat_ne =
      Measure.infinitePi (fun _ : ℕ ↦ (rpiaBlockPMF Ahat P hAhat_ne).toMeasure) := by rfl

/-- `rpiaCurveMeasure` is a probability measure. -/
instance isProbabilityMeasure_rpiaCurveMeasure {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [MeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0) :
    IsProbabilityMeasure (rpiaCurveMeasure Ahat P hAhat_ne) := by
  rw [rpiaCurveMeasure_def]
  infer_instance

private noncomputable def regRpiaCurveIterFin {m ι α : Type*} [Fintype m] [Fintype α]
    [DecidableEq α] (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (p₀ : α → ℝ) :
    (k : ℕ) → (Fin k → ι) → (α → ℝ)
  | 0, _ => p₀
  | k + 1, τ =>
    regRpiaCurveStep Ahat qhat U (τ (Fin.last k))
      (regRpiaCurveIterFin Ahat qhat U p₀ k (fun j ↦ τ j.castSucc))

private lemma regRpiaCurveIter_eq_fin {m ι α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (U : ι → Finset α) (p₀ : α → ℝ)
    (k : ℕ) (ω : ℕ → ι) :
    regRpiaCurveIter Ahat qhat U p₀ k ω =
      regRpiaCurveIterFin Ahat qhat U p₀ k (fun j : Fin k ↦ ω j.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [regRpiaCurveIter_succ, regRpiaCurveIterFin, Fin.val_last, Fin.val_castSucc]
    rw [ih]

private def finEquivRange (k : ℕ) : Fin k ≃ ↥(Finset.range k) where
  toFun j := ⟨j.1, Finset.mem_range.mpr j.2⟩
  invFun j := ⟨j.1, Finset.mem_range.mp j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reduction of an integral over `Measure.infinitePi (fun _ : ℕ ↦ ν)` of a function depending
only on the first `k` coordinates to the finite product measure `Measure.pi (fun _ : Fin k ↦ ν)`.
-/
theorem integral_infinitePi_fin_prefix {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] (k : ℕ) (f : (Fin k → ι) → ℝ) :
    ∫ ω : ℕ → ι, f (fun j : Fin k ↦ ω j.1) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      ∫ τ : Fin k → ι, f τ ∂(Measure.pi (fun _ : Fin k ↦ ν)) := by
  let e := finEquivRange k
  let g : (↥(Finset.range k) → ι) → ℝ := fun u ↦ f (u ∘ e)
  have hcomp : (fun ω : ℕ → ι ↦ f (fun j : Fin k ↦ ω j.1)) =
      fun ω ↦ g ((Finset.range k).restrict ω) := by
    ext ω
    rfl
  rw [hcomp]
  have h1 : ∫ ω : ℕ → ι, g ((Finset.range k).restrict ω) ∂(Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      ∫ u : ↥(Finset.range k) → ι, g u ∂(Measure.pi (fun _ : ↥(Finset.range k) ↦ ν)) :=
    integral_restrict_infinitePi (fun _ : ℕ ↦ ν) (Measurable.of_discrete.aestronglyMeasurable)
  rw [h1]
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ι) e)
      (Measure.pi (fun _ : Fin k ↦ ν)) (Measure.pi (fun _ : ↥(Finset.range k) ↦ ν)) :=
    measurePreserving_piCongrLeft (fun _ ↦ ν) e
  have h2 := (hmp.integral_comp' g).symm
  rw [h2]
  rfl

/-- Splitting an integral over `Fin (k + 1) → ι` into the first `k` coordinates and the last
coordinate `Fin.last k`. -/
theorem integral_pi_fin_succ_last {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] (k : ℕ) (f : (Fin (k + 1) → ι) → ℝ) :
    ∫ τ : Fin (k + 1) → ι, f τ ∂(Measure.pi (fun _ : Fin (k + 1) ↦ ν)) =
      ∫ τ : Fin k → ι, (∫ i : ι, f (Fin.snoc τ i) ∂ν) ∂(Measure.pi (fun _ : Fin k ↦ ν)) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) (Fin.last k)).symm
  rw [← hmp.integral_comp']
  have hprod : ∫ p : ι × (Fin k → ι),
        f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ι) (Fin.last k)).symm p)
        ∂(ν.prod (Measure.pi (fun _ : Fin k ↦ ν))) =
      ∫ τ : Fin k → ι, (∫ i : ι,
        f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ι) (Fin.last k)).symm (i, τ)) ∂ν)
        ∂(Measure.pi (fun _ : Fin k ↦ ν)) :=
    integral_prod_symm _ Integrable.of_finite
  rw [hprod]
  congr 1
  ext τ
  congr 1
  ext i
  congr 1
  ext j
  have hsnoc : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ι) (Fin.last k)).symm
      (i, τ) j = Fin.snoc (α := fun _ ↦ ι) τ i j := by
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_apply_below (p := Fin.last k) (j := r) r.isLt]
  exact hsnoc

private lemma integral_mulVec_coord {m n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {μ : Measure Ω} (M : Matrix m n ℝ) (f : Ω → n → ℝ)
    (hf : ∀ j, Integrable (fun ω ↦ f ω j) μ) (i : m) :
    ∫ ω, (M *ᵥ f ω) i ∂μ = (M *ᵥ fun j ↦ ∫ ω, f ω j ∂μ) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ ↦ (hf j).const_mul (M i j)]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul (M i j) _

/-- Integrability of any coordinate of `regRpiaCurveIter` under `rpiaCurveMeasure`. -/
theorem integrable_regRpiaCurveIter_coord {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0)
    (p₀ : α → ℝ) (k : ℕ) (a : α) :
    Integrable (fun ω ↦ regRpiaCurveIter Ahat qhat P.block p₀ k ω a)
      (rpiaCurveMeasure Ahat P hAhat_ne) := by
  have hdep : (fun ω ↦ regRpiaCurveIter Ahat qhat P.block p₀ k ω a) =
      (fun u : ↥(Finset.range k) → ι ↦
        regRpiaCurveIterFin Ahat qhat P.block p₀ k (u ∘ finEquivRange k) a) ∘
      (Finset.range k).restrict := by
    ext ω
    exact congr_fun (regRpiaCurveIter_eq_fin Ahat qhat P.block p₀ k ω) a
  rw [hdep, rpiaCurveMeasure_def]
  have hmp : MeasurePreserving (Finset.range k).restrict
      (Measure.infinitePi (fun _ : ℕ ↦ (rpiaBlockPMF Ahat P hAhat_ne).toMeasure))
      (Measure.pi (fun _ : ↥(Finset.range k) ↦ (rpiaBlockPMF Ahat P hAhat_ne).toMeasure)) :=
    { measurable := Finset.measurable_restrict _
      map_eq := Measure.infinitePi_map_restrict (I := Finset.range k) _ }
  exact hmp.integrable_comp_of_integrable Integrable.of_finite

end CurveIterates

/-! ### 2. Exact expectation recurrence and curve convergence in expectation -/

section CurveConvergence

/-- Weighted expectation of the block outer-product step equals the normalized Gram operator:
`∑ i : ι, P(i) • (c_i • (M_i * M_iᵀ)) = (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)`. -/
theorem sum_rpiaBlockPMF_smul_block_outer {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    (Ahat : Matrix m α ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0) :
    ∑ i : ι, (rpiaBlockPMF Ahat P hAhat_ne i).toReal •
        ((if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
          else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
          (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ)) =
      (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ) := by
  classical
  have hnorm_pos : 0 < ‖Ahat‖ ^ 2 := (frobenius_norm_sq_pos_iff Ahat).mpr hAhat_ne
  have hterm : ∀ i : ι,
      (rpiaBlockPMF Ahat P hAhat_ne i).toReal •
        ((if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
          else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
          (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ)) =
      (‖Ahat‖ ^ 2)⁻¹ •
        (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ) := by
    intro i
    set wi := ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2
    by_cases hwi : wi = 0
    · have hM0 : colBlockSubmatrix Ahat (P.block i) = 0 := by simpa [wi] using hwi
      simp [hwi, hM0]
    · have hpmf : (rpiaBlockPMF Ahat P hAhat_ne i).toReal = wi / ‖Ahat‖ ^ 2 :=
        rpiaBlockPMF_apply Ahat P hAhat_ne i
      rw [hpmf, ite_eq_right hwi, smul_smul]
      congr 1
      field_simp [hwi, hnorm_pos.ne']
  simp_rw [hterm, ← Finset.smul_sum, sum_colBlockSubmatrix_mul_transpose Ahat P]

/-- Exact one-step expectation recurrence for `z_k(ω) = Ahat *ᵥ (p_k(ω) - pStar)`. -/
theorem expectation_aug_sub_regRpiaCurveIter_succ {m ι α : Type*} [Fintype m] [Fintype ι]
    [Fintype α] [DecidableEq m] [DecidableEq α] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (P : BlockPartition ι α) (hAhat_ne : Ahat ≠ 0)
    (p₀ pStar : α → ℝ) (hpStar : (Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat) (k : ℕ) :
    (fun r : m ↦ ∫ ω, (Ahat *ᵥ (regRpiaCurveIter Ahat qhat P.block p₀ (k + 1) ω - pStar)) r
        ∂(rpiaCurveMeasure Ahat P hAhat_ne)) =
      (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) *ᵥ
        (fun r : m ↦ ∫ ω, (Ahat *ᵥ (regRpiaCurveIter Ahat qhat P.block p₀ k ω - pStar)) r
          ∂(rpiaCurveMeasure Ahat P hAhat_ne)) := by
  let ν : Measure ι := (rpiaBlockPMF Ahat P hAhat_ne).toMeasure
  let zFin : (n : ℕ) → (Fin n → ι) → (m → ℝ) :=
    fun n τ ↦ Ahat *ᵥ (regRpiaCurveIterFin Ahat qhat P.block p₀ n τ - pStar)
  have hz_eq : ∀ (n : ℕ) (ω : ℕ → ι) (r : m),
      (Ahat *ᵥ (regRpiaCurveIter Ahat qhat P.block p₀ n ω - pStar)) r =
        zFin n (fun j : Fin n ↦ ω j.1) r := by
    intro n ω r
    dsimp only [zFin]
    rw [regRpiaCurveIter_eq_fin]
  ext r
  simp_rw [hz_eq (k + 1), hz_eq k, rpiaCurveMeasure_def]
  change ∫ ω, zFin (k + 1) (fun j : Fin (k + 1) ↦ ω j.1) r ∂(Measure.infinitePi fun _ ↦ ν) =
    ((1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) *ᵥ
      fun s ↦ ∫ ω, zFin k (fun j : Fin k ↦ ω j.1) s ∂(Measure.infinitePi fun _ ↦ ν)) r
  rw [integral_infinitePi_fin_prefix ν (k + 1) (fun τ ↦ zFin (k + 1) τ r)]
  have hrhs : (fun s : m ↦
      ∫ ω, zFin k (fun j : Fin k ↦ ω j.1) s ∂(Measure.infinitePi fun _ ↦ ν)) =
      fun s : m ↦ ∫ τ : Fin k → ι, zFin k τ s ∂(Measure.pi fun _ : Fin k ↦ ν) := by
    ext s
    exact integral_infinitePi_fin_prefix ν k (fun τ ↦ zFin k τ s)
  rw [hrhs, integral_pi_fin_succ_last ν k (fun τ ↦ zFin (k + 1) τ r)]
  have hinner : ∀ τ : Fin k → ι,
      ∫ i : ι, zFin (k + 1) (Fin.snoc τ i) r ∂ν =
        ((1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) *ᵥ zFin k τ) r := by
    intro τ
    have hstep : ∀ i : ι,
        zFin (k + 1) (Fin.snoc τ i) r =
          ((1 - (if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
              else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ)) *ᵥ
            zFin k τ) r := by
      intro i
      dsimp only [zFin, regRpiaCurveIterFin]
      have hsnoc_last : Fin.snoc (α := fun _ ↦ ι) τ i (Fin.last k) = i :=
        Fin.snoc_last (α := fun _ ↦ ι) i τ
      have hsnoc_cast : (fun j : Fin k ↦ Fin.snoc (α := fun _ ↦ ι) τ i j.castSucc) = τ := by
        ext j; exact Fin.snoc_castSucc (α := fun _ ↦ ι) i τ j
      rw [hsnoc_last, hsnoc_cast]
      have hpStar' : Ahatᵀ *ᵥ (Ahat *ᵥ pStar) = Ahatᵀ *ᵥ qhat := by
        rwa [Matrix.mulVec_mulVec]
      exact congr_fun (aug_mulVec_regRpiaCurveStep_sub Ahat qhat P.block i
        (regRpiaCurveIterFin Ahat qhat P.block p₀ k τ) pStar hpStar') r
    simp_rw [hstep]
    rw [PMF.integral_eq_sum]
    have hsum_mat :
        ∑ i : ι, (rpiaBlockPMF Ahat P hAhat_ne i).toReal •
          ((1 - (if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
              else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ)) *ᵥ
            zFin k τ) r =
        ((∑ i : ι, (rpiaBlockPMF Ahat P hAhat_ne i).toReal •
          (1 - (if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
              else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ))) *ᵥ
          zFin k τ) r := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
    rw [hsum_mat]
    have hmat :
        ∑ i : ι, (rpiaBlockPMF Ahat P hAhat_ne i).toReal •
          (1 - (if ‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2 = 0 then (0 : ℝ)
              else (‖colBlockSubmatrix Ahat (P.block i)‖ ^ 2)⁻¹) •
            (colBlockSubmatrix Ahat (P.block i) * (colBlockSubmatrix Ahat (P.block i))ᵀ)) =
        1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have houter := sum_rpiaBlockPMF_smul_block_outer Ahat P hAhat_ne
      convert congrArg (fun M ↦ (1 : Matrix m m ℝ) - M) houter using 2
      have hprob_sum : ∑ i : ι, (rpiaBlockPMF Ahat P hAhat_ne i).toReal = 1 := by
        have htsum : ∑' i : ι, rpiaBlockPMF Ahat P hAhat_ne i = 1 :=
          (rpiaBlockPMF Ahat P hAhat_ne).tsum_coe
        rw [tsum_fintype] at htsum
        have hfin : ∀ i ∈ (Finset.univ : Finset ι), rpiaBlockPMF Ahat P hAhat_ne i ≠ ⊤ :=
          fun i _ ↦ PMF.apply_ne_top _ i
        rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]
      rw [hprob_sum, one_smul]
    rw [hmat]
  simp_rw [hinner]
  exact integral_mulVec_coord (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) (zFin k)
    (fun _ ↦ Integrable.of_finite) r

private lemma transpose_mul_one_sub_smul_mul_transpose {m α : Type*} [Fintype m] [Fintype α]
    [DecidableEq m] [DecidableEq α] (Ahat : Matrix m α ℝ) (c : ℝ) :
    Ahatᵀ * (1 - c • (Ahat * Ahatᵀ)) = (1 - c • (Ahatᵀ * Ahat)) * Ahatᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Closed-form expectation formula for `regRpiaCurveIter` control points at iteration `k`:
`∫ ω, p_k(ω) ∂μ = pStar + (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar)`. -/
theorem expectation_regRpiaCurveIter_eq {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [DecidableEq α] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (P : BlockPartition ι α)
    (hAhat : Function.Injective Ahat.mulVec) (hAhat_ne : Ahat ≠ 0) (p₀ : α → ℝ) (k : ℕ) :
    let pStar := (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)
    (fun a : α ↦ ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ k ω a
        ∂(rpiaCurveMeasure Ahat P hAhat_ne)) =
      pStar + (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar) := by
  classical
  intro pStar
  have hPD : (Ahatᵀ * Ahat).PosDef := posDef_transpose_mul_self_of_injective Ahat hAhat
  have hdet : IsUnit (Ahatᵀ * Ahat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hpStar : (Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat := by
    dsimp only [pStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  let μ := rpiaCurveMeasure Ahat P hAhat_ne
  let ez : ℕ → (m → ℝ) := fun n r ↦
    ∫ ω, (Ahat *ᵥ (regRpiaCurveIter Ahat qhat P.block p₀ n ω - pStar)) r ∂μ
  let ep : ℕ → (α → ℝ) := fun n a ↦ ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ n ω a ∂μ
  have hez_eq : ∀ n, ez n = Ahat *ᵥ (ep n - pStar) := by
    intro n
    ext r
    dsimp only [ez, ep]
    have hint : ∀ a : α,
        Integrable (fun ω ↦ regRpiaCurveIter Ahat qhat P.block p₀ n ω a - pStar a) μ :=
      fun a ↦ (integrable_regRpiaCurveIter_coord Ahat qhat P hAhat_ne p₀ n a).sub
        (integrable_const _)
    rw [integral_mulVec_coord Ahat
      (fun ω ↦ regRpiaCurveIter Ahat qhat P.block p₀ n ω - pStar) hint r]
    congr 1
    ext a
    change (∫ ω, (regRpiaCurveIter Ahat qhat P.block p₀ n ω a - pStar a) ∂μ) =
      (∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ n ω a ∂μ) - pStar a
    rw [integral_sub (integrable_regRpiaCurveIter_coord Ahat qhat P hAhat_ne p₀ n a)
      (integrable_const _), integral_const]
    simp [μ]
  have hrec : ∀ n, Ahatᵀ *ᵥ ez n =
      (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ n *ᵥ (Ahatᵀ *ᵥ ez 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ez (n + 1) = (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahat * Ahatᵀ)) *ᵥ ez n :=
        expectation_aug_sub_regRpiaCurveIter_succ Ahat qhat P hAhat_ne p₀ pStar hpStar n
      rw [hstep, Matrix.mulVec_mulVec, transpose_mul_one_sub_smul_mul_transpose,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hpow_comm : ∀ n, (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ n * (Ahatᵀ * Ahat) =
      (Ahatᵀ * Ahat) * (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc]
      have h1 : (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) * (Ahatᵀ * Ahat) =
          (Ahatᵀ * Ahat) * (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul]
      rw [h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hgram : (Ahatᵀ * Ahat) *ᵥ (ep k - pStar) =
      (Ahatᵀ * Ahat) *ᵥ ((1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar)) := by
    have h0 : ez 0 = Ahat *ᵥ (p₀ - pStar) := by
      ext r
      dsimp only [ez]
      simp [μ]
    calc (Ahatᵀ * Ahat) *ᵥ (ep k - pStar)
        = Ahatᵀ *ᵥ ez k := by rw [hez_eq k, Matrix.mulVec_mulVec]
      _ = (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (Ahatᵀ *ᵥ (Ahat *ᵥ (p₀ - pStar))) := by
            rw [hrec k, h0]
      _ = ((1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k * (Ahatᵀ * Ahat)) *ᵥ (p₀ - pStar) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Ahatᵀ * Ahat) * (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k) *ᵥ (p₀ - pStar) := by
            rw [hpow_comm k]
      _ = (Ahatᵀ * Ahat) *ᵥ ((1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar)) := by
            rw [Matrix.mulVec_mulVec]
  have hdiff : ep k - pStar = (1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)) ^ k *ᵥ (p₀ - pStar) := by
    have hleft := congrArg ((Ahatᵀ * Ahat)⁻¹ *ᵥ ·) hgram
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at hleft
    exact hleft
  ext a
  have ha := congr_fun hdiff a
  dsimp only [ep, Pi.sub_apply, Pi.add_apply] at ha ⊢
  linarith

/-- Full column rank on a nonempty index type implies the matrix is nonzero. -/
theorem ne_zero_of_injective_mulVec {m α : Type*} [Fintype α] [Nonempty α]
    {Ahat : Matrix m α ℝ} (hAhat : Function.Injective Ahat.mulVec) : Ahat ≠ 0 := by
  intro h0
  have hinj : (0 : α → ℝ) = fun _ ↦ 1 := hAhat (by simp [h0])
  exact one_ne_zero (congr_fun hinj (Classical.arbitrary α)).symm

/-- Finite-sum filter limit lemma: if `f i → l i` at `atTop` for every `i ∈ s`, then
`∑ i ∈ s, f i k → ∑ i ∈ s, l i`. -/
theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- Control-point convergence in expectation: if `Ahat` has full column rank
(`Function.Injective Ahat.mulVec`) on a nonempty control-point index type `α`, then the expected
control-point vector produced by `regRpiaCurveIter` converges to the unique least-squares solution
`pStar = (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)` as `k → ∞`. -/
theorem tendsto_expectation_regRpiaCurveIter {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (P : BlockPartition ι α)
    (hAhat : Function.Injective Ahat.mulVec) (p₀ : α → ℝ) :
    Tendsto
      (fun k : ℕ ↦ fun a : α ↦
        ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ k ω a
          ∂(rpiaCurveMeasure Ahat P (ne_zero_of_injective_mulVec hAhat)))
      atTop (nhds ((Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat))) := by
  let hAhat_ne := ne_zero_of_injective_mulVec hAhat
  let pStar := (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)
  let M : Matrix α α ℝ := 1 - (‖Ahat‖ ^ 2)⁻¹ • (Ahatᵀ * Ahat)
  have hform : (fun k : ℕ ↦ fun a : α ↦
        ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ k ω a ∂(rpiaCurveMeasure Ahat P hAhat_ne)) =
      fun k ↦ pStar + M ^ k *ᵥ (p₀ - pStar) := by
    ext k a
    exact congr_fun (expectation_regRpiaCurveIter_eq Ahat qhat P hAhat hAhat_ne p₀ k) a
  change Tendsto
    (fun k : ℕ ↦ fun a : α ↦
      ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ k ω a ∂(rpiaCurveMeasure Ahat P hAhat_ne))
    atTop (nhds pStar)
  rw [hform]
  have hpow : Tendsto (fun k : ℕ ↦ M ^ k) atTop (nhds 0) :=
    tendsto_one_sub_inv_frobSq_smul_gram_pow Ahat hAhat
  refine tendsto_pi_nhds.mpr fun a ↦ ?_
  have hmul : Tendsto (fun k : ℕ ↦ (M ^ k *ᵥ (p₀ - pStar)) a) atTop (nhds 0) := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : Tendsto
        (fun k : ℕ ↦ ∑ b : α, (M ^ k) a b * (p₀ - pStar) b)
        atTop (nhds (∑ _b : α, (0 : ℝ))) := by
      refine tendsto_sum_finset Finset.univ fun b _ ↦ ?_
      have hab : Tendsto (fun k : ℕ ↦ (M ^ k) a b) atTop (nhds 0) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpow) a)) b
      simpa using hab.mul tendsto_const_nhds
    simpa using hsum
  simpa using tendsto_const_nhds.add hmul

/-- Blending curve convergence in expectation: for any blending basis `{μ_i}`, vector-valued
control points in `Fin d → ℝ`, and evaluation parameter `x`, the expected fitting curve generated by
`regRpiaCurveIter` converges pointwise to the least-squares fitting curve. -/
theorem tendsto_expectation_regRpiaFittingCurve {m ι α : Type*} {d : ℕ}
    [Fintype m] [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (basis : α → ℝ → ℝ) (Ahat : Matrix m α ℝ) (qhat : Fin d → m → ℝ)
    (P : BlockPartition ι α) (hAhat : Function.Injective Ahat.mulVec)
    (p₀ : Fin d → α → ℝ) (x : ℝ) :
    let pStar : α → Fin d → ℝ :=
      fun a c ↦ ((Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat c)) a
    Tendsto
      (fun k : ℕ ↦ fun c : Fin d ↦
        ∫ ω, fittingCurve basis
          (fun a c' ↦ regRpiaCurveIter Ahat (qhat c') P.block (p₀ c') k ω a) x c
          ∂(rpiaCurveMeasure Ahat P (ne_zero_of_injective_mulVec hAhat)))
      atTop (nhds (fittingCurve basis pStar x)) := by
  let hAhat_ne := ne_zero_of_injective_mulVec hAhat
  intro pStar
  refine tendsto_pi_nhds.mpr fun c ↦ ?_
  have hcoord : ∀ k : ℕ,
      (∫ ω, fittingCurve basis
          (fun a c' ↦ regRpiaCurveIter Ahat (qhat c') P.block (p₀ c') k ω a) x c
          ∂(rpiaCurveMeasure Ahat P hAhat_ne)) =
        ∑ a : α, basis a x *
          ∫ ω, regRpiaCurveIter Ahat (qhat c) P.block (p₀ c) k ω a
            ∂(rpiaCurveMeasure Ahat P hAhat_ne) := by
    intro k
    simp_rw [fittingCurve_apply]
    rw [integral_finsetSum _ fun a _ ↦
      (integrable_regRpiaCurveIter_coord Ahat (qhat c) P hAhat_ne (p₀ c) k a).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  simp_rw [hcoord]
  have hlim := tendsto_expectation_regRpiaCurveIter Ahat (qhat c) P hAhat (p₀ c)
  have htarget : fittingCurve basis pStar x c = ∑ a : α, basis a x * pStar a c :=
    fittingCurve_apply basis pStar x c
  rw [htarget]
  refine tendsto_sum_finset Finset.univ fun a _ ↦ ?_
  have ha := (tendsto_pi_nhds.mp hlim) a
  exact tendsto_const_nhds.mul ha

/-- Normal equations characterization of curve least-squares solutions: `pStar` minimizes the
squared residual `∑ r, ((Ahat *ᵥ p - qhat) r) ^ 2` if and only if
`(Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat`. -/
theorem isLeastSquares_curve_iff_normal {m α : Type*} [Fintype m] [Fintype α]
    (Ahat : Matrix m α ℝ) (qhat : m → ℝ) (pStar : α → ℝ) :
    (∀ p : α → ℝ,
      ∑ r : m, ((Ahat *ᵥ pStar - qhat) r) ^ 2 ≤ ∑ r : m, ((Ahat *ᵥ p - qhat) r) ^ 2) ↔
      (Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat := by
  classical
  have hnorm : ∀ p : α → ℝ,
      ‖Ahat.toEuclideanLin (WithLp.toLp 2 p) - WithLp.toLp 2 qhat‖ ^ 2 =
        ∑ r : m, ((Ahat *ᵥ p - qhat) r) ^ 2 := by
    intro p
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hlhs : (∀ p : α → ℝ,
        ∑ r : m, ((Ahat *ᵥ pStar - qhat) r) ^ 2 ≤ ∑ r : m, ((Ahat *ᵥ p - qhat) r) ^ 2) ↔
      Ahat.IsLeastSquaresSol (WithLp.toLp 2 qhat) (WithLp.toLp 2 pStar) := by
    rw [Matrix.isLeastSquaresSol_iff]
    constructor
    · intro h y
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hnorm pStar, hnorm y.ofLp]
      exact h y.ofLp
    · intro h p
      rw [← hnorm pStar, ← hnorm p]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr
        (h (WithLp.toLp 2 p))
  rw [hlhs, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Under full column rank (`Function.Injective Ahat.mulVec`),
`pStar = (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)` is the unique global minimizer of
`∑ r, ((Ahat *ᵥ p - qhat) r) ^ 2`. -/
theorem isUniqueMin_leastSquaresCurve {m α : Type*} [Fintype m] [Fintype α] [DecidableEq α]
    (Ahat : Matrix m α ℝ) (hAhat : Function.Injective Ahat.mulVec) (qhat : m → ℝ) (p : α → ℝ) :
    let pStar := (Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat)
    (∑ r : m, ((Ahat *ᵥ p - qhat) r) ^ 2 ≤ ∑ r : m, ((Ahat *ᵥ pStar - qhat) r) ^ 2) ↔
      p = pStar := by
  intro pStar
  have hPD : (Ahatᵀ * Ahat).PosDef := posDef_transpose_mul_self_of_injective Ahat hAhat
  have hdet : IsUnit (Ahatᵀ * Ahat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hpStar_norm : (Ahatᵀ * Ahat) *ᵥ pStar = Ahatᵀ *ᵥ qhat := by
    dsimp only [pStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hpStar_min : ∀ y : α → ℝ,
      ∑ r : m, ((Ahat *ᵥ pStar - qhat) r) ^ 2 ≤ ∑ r : m, ((Ahat *ᵥ y - qhat) r) ^ 2 :=
    (isLeastSquares_curve_iff_normal Ahat qhat pStar).mpr hpStar_norm
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hp_min : ∀ y : α → ℝ,
      ∑ r : m, ((Ahat *ᵥ p - qhat) r) ^ 2 ≤ ∑ r : m, ((Ahat *ᵥ y - qhat) r) ^ 2 :=
    fun y ↦ hle.trans (hpStar_min y)
  have hp_norm : (Ahatᵀ * Ahat) *ᵥ p = Ahatᵀ *ᵥ qhat :=
    (isLeastSquares_curve_iff_normal Ahat qhat p).mp hp_min
  have hleft := congrArg ((Ahatᵀ * Ahat)⁻¹ *ᵥ ·) (hp_norm.trans hpStar_norm.symm)
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hleft

/-- Collocation-matrix specialization for regularized curve fitting: for blending basis `μ`,
collocation nodes `x`, regularizer `Γ`, and damping `0 ≤ lam`, if
`Ahat = augCurveMatrix (collocationMatrix μ x) lam Γ` has full column rank
(`Function.Injective Ahat.mulVec`), then the expected fitting curve generated by `regRpiaCurveIter`
converges pointwise to `fittingCurve μ pStar y`, where `pStar` is the unique Tikhonov
least-squares solution `(Aᵀ * A + lam • (Γᵀ * Γ))⁻¹ *ᵥ (Aᵀ *ᵥ q c)`. -/
theorem tendsto_expectation_regRpiaFittingCurve_collocation {κ k ι α : Type*} {d : ℕ}
    [Fintype κ] [Fintype k] [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (μ : α → ℝ → ℝ) (x : κ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Γ : Matrix k α ℝ)
    (q : Fin d → κ → ℝ) (P : BlockPartition ι α)
    (hAhat : Function.Injective (augCurveMatrix (collocationMatrix μ x) lam Γ).mulVec)
    (p₀ : Fin d → α → ℝ) (y : ℝ) :
    let A := collocationMatrix μ x
    let Ahat := augCurveMatrix A lam Γ
    let qhat : Fin d → κ ⊕ k → ℝ := fun c ↦ augCurveVec (k := k) (q c)
    let pStar : α → Fin d → ℝ :=
      fun a c ↦ ((Aᵀ * A + lam • (Γᵀ * Γ))⁻¹ *ᵥ (Aᵀ *ᵥ q c)) a
    Tendsto
      (fun step : ℕ ↦ fun c : Fin d ↦
        ∫ ω, fittingCurve μ
          (fun a c' ↦ regRpiaCurveIter Ahat (qhat c') P.block (p₀ c') step ω a) y c
          ∂(rpiaCurveMeasure Ahat P (ne_zero_of_injective_mulVec hAhat)))
      atTop (nhds (fittingCurve μ pStar y)) := by
  intro A Ahat qhat pStar
  have hGram : Ahatᵀ * Ahat = Aᵀ * A + lam • (Γᵀ * Γ) :=
    transpose_augCurveMatrix_mul_self A hlam Γ
  have hRhs : ∀ c : Fin d, Ahatᵀ *ᵥ qhat c = Aᵀ *ᵥ q c :=
    fun c ↦ transpose_augCurveMatrix_mulVec_augCurveVec A lam Γ (q c)
  have hpEq : pStar = fun a c ↦ ((Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat c)) a := by
    ext a c
    simp [pStar, hGram, hRhs c]
  rw [hpEq]
  exact tendsto_expectation_regRpiaFittingCurve μ Ahat qhat P hAhat p₀ y

end CurveConvergence

/-! ### 3. Intended-domain nontrivial witness -/

section Witness

/-- Concrete intended-domain witness for curve convergence in expectation (`m = 3` data points,
`n = 2` control points, Dirichlet difference matrix `Γ = dirichletDiff2 2 1`, damping `lam = 1`,
and a nontrivial two-block partition). -/
theorem exists_nontrivial_curveConvergence_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (P : BlockPartition (Fin 2) (Fin 2)) (q : Fin 3 → ℝ) (p₀ : Fin 2 → ℝ),
      let Ahat := augCurveMatrix A 1 Γ
      let qhat := augCurveVec (k := Fin 2) q
      ∃ hAhat : Function.Injective Ahat.mulVec,
        Tendsto
          (fun k : ℕ ↦ fun a : Fin 2 ↦
            ∫ ω, regRpiaCurveIter Ahat qhat P.block p₀ k ω a
              ∂(rpiaCurveMeasure Ahat P (ne_zero_of_injective_mulVec hAhat)))
          atTop (nhds ((Ahatᵀ * Ahat)⁻¹ *ᵥ (Ahatᵀ *ᵥ qhat))) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := dirichletDiff2 2 1
  let P : BlockPartition (Fin 2) (Fin 2) :=
    { block := fun i ↦ if i = 0 then {0} else {1}
      pairwiseDisjoint := by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [Function.onFun]
        · simp [Function.onFun]
        · exact (hij rfl).elim
      cover := fun a ↦ by
        fin_cases a
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩ }
  let q : Fin 3 → ℝ := ![1, 2, 3]
  let p₀ : Fin 2 → ℝ := ![0, 0]
  have hinj : Function.Injective (augCurveMatrix A 1 Γ).mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy (Sum.inl 0)
    have h1 := congr_fun hxy (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augCurveMatrix_inl, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add] at h0 h1
    ext k
    fin_cases k
    · exact h0
    · exact h1
  exact ⟨A, Γ, P, q, p₀, hinj,
    tendsto_expectation_regRpiaCurveIter (augCurveMatrix A 1 Γ) (augCurveVec (k := Fin 2) q)
      P hinj p₀⟩

end Witness

end Papers.arxiv_2506_03526
