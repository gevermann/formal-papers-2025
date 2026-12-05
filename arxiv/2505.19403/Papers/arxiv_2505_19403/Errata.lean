module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.FunctionalAndDistributional
public import Papers.arxiv_2505_19403.Compositional
public import Papers.arxiv_2505_19403.OutlierDistance

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Source Discrepancies, Precision Notes, and Intended-Domain Witnesses

Formalizes on genuine canonical carriers the source discrepancies, precision notes, and joint
intended-domain non-vacuity witnesses for `arXiv:2505.19403v1`:

1. **Zero ICS eigenvalue (`\label{prp-existence}`, `index.tex:1821-1822`)**: exhibits a 6-point
   empirical sample in `EuclideanSpace ℝ (Fin 2)` with `S₁ = covOp P` (positive definite) and
   `S₂ = weightedCovOp P indicatorWeight` (positive semidefinite, degenerate on the horizontal
   axis), yielding `Λ = ![1, 0]` (`Λ 1 = 0`, contradicting strict positivity `0 < Λ j`). Records
   the sharp repair `prp_existence` (`0 ≤ Λ j`) and `prp_existence_pos_of_isUnit`
   (`IsUnit (S₂ X) → 0 < Λ j`).
2. **Density-subset non-closure under powering (`index.tex:1884-1910`)**: proves that
   `f(t) = (1/2) t^{-1/2}` is a square-log-integrable Bayes probability density on `(0, 1)`, yet
   `exp(2 * clr f)` is a positive scalar multiple of `t⁻¹` and not integrable on `(0, 1)`, so
   `2 ⊙ f` admits no normalized `IsBayesDensity` representative (contrasting with the Hilbert
   quotient carrier `BayesSpace` and bounded CB-spline spaces).
3. **Missing centering in `\label{eq-covw2}` lines (3)–(4) (`index.tex:1938-1939`)**: exhibits a
   deterministic non-uniform element `f₀ ∈ BayesSpace (lebesgueIoo 0 1)` under `Measure.dirac ()`,
   where `covOp (Measure.dirac ()) (fun _ ↦ f₀) = 0` while the uncentered expression is nonzero.
4. **Precision notes (`index.tex:1010`, `index.tex:1185`)**: demonstrates that truncated
   reconstruction norm equals `icsDistSqAt` in the `S₁[X]`-Mahalanobis norm rather than the ambient
   Euclidean norm when `S₁[X] ≠ 1`, and records `Module.finrank ℝ (quadraticLogSubspace 0 1) = 2`.
5. **Joint intended-domain non-vacuity witnesses**: constructs non-degenerate `(Cov, Cov_4)` ICS
   witnesses on `EuclideanSpace ℝ (Fin 2)` (`Λ 0 > Λ 1 > 0`), `AitchisonSimplex 3`, and
   `cbSplineSubspace` (`d = 1`, `m = 5`, `zbDim 1 5 = 2`).
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped BigOperators RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2505_19403

/-! ### Diagonal Euclidean Operator Helpers -/

section DiagonalHelpers

private lemma isPositive_toEuclideanCLM_diagonal {p : ℕ} {d : Fin p → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨fun u v ↦ ?_, fun x ↦ ?_⟩
  · change ⟪Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d) u, v⟫_ℝ =
      ⟪u, Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d) v⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    have h : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x, x⟫_ℝ =
        ∑ i : Fin p, ‖x i‖ ^ 2 * d i := by
      simpa [RCLike.re_to_real] using Matrix.re_inner_toEuclideanLin_diagonal_apply_self d x
    rw [h]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hd i)

private lemma isUnit_toEuclideanCLM_diagonal {p : ℕ} {d : Fin p → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d)) := by
  let e := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
  have hL : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [hd]
  have hR : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [hd]
  refine ⟨⟨e (Matrix.diagonal d), e (Matrix.diagonal (fun i ↦ (d i)⁻¹)), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, hR, map_one]
  · rw [← map_mul, hL, map_one]

private lemma metricChangeTransport_toEuclideanCLM_diagonal {p : ℕ} {d : Fin p → ℝ}
    (hd : ∀ i, 0 < d i) :
    (bilinOfCLM (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (Matrix.diagonal d))).metricChangeTransport =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) := by
  let T := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d)
  let S := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
    (Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))
  have hPosT : T.IsPositive := isPositive_toEuclideanCLM_diagonal fun i ↦ (hd i).le
  have hUnitT : IsUnit T := isUnit_toEuclideanCLM_diagonal fun i ↦ (hd i).ne'
  have hH : IsStrictlyPositive (InnerProductSpace.continuousLinearMapOfBilin (bilinOfCLM T)) :=
    isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPosT hUnitT
  have hPosS : (0 : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ≤ S :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_toEuclideanCLM_diagonal fun i ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hSTS : S * InnerProductSpace.continuousLinearMapOfBilin (bilinOfCLM T) * S = 1 := by
    rw [continuousLinearMapOfBilin_bilinOfCLM]
    dsimp only [S, T]
    rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal
        (fun i ↦ (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
        simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
        field_simp [hsq]
        exact (Real.sq_sqrt (hd i).le).symm
      · simp [hij]
    rw [hdiag, map_one]
  exact (ContinuousLinearMap.metricChangeTransport_eq_iff hH).mpr ⟨hPosS, hSTS⟩

private lemma euclideanSpace_inner_diag {p : ℕ} (d : Fin p → ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (Matrix.diagonal d) u, v⟫_ℝ =
      ∑ i : Fin p, d i * (u i * v i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
  ring

private lemma euclideanOpMatrix_toEuclideanCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    euclideanOpMatrix (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) M) = M := by
  rw [euclideanOpMatrix_def]
  exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm_apply_apply M

private lemma symm_matrix_basis_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (hM : IsUnit M.det) (j i : Fin p) :
    matrixBasis M hM j i = M i j := by
  rw [matrixBasis_apply, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.basisFun_apply]

end DiagonalHelpers

/-! ### 1. Counterexample 1: Zero ICS Eigenvalue (`\label{prp-existence}`, `index.tex:1821-1822`) -/

section CounterexampleOne

/-- Six-point discrete sample in `ℝ²` taking `(±1, 0)` with weight `1/6` each and `(0, ±1)`
with weight `1/3` each (`1/6` twice). -/
noncomputable def zeroEigSample : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, -1]]

theorem zeroEigSample_def :
    zeroEigSample =
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, -1]] := (rfl)

/-- Measurable radial indicator weight `w(r) = 1_{r^2 ≤ 2}` truncating points at Mahalanobis
squared radius `> 2`. -/
noncomputable def indicatorWeight (r : ℝ) : ℝ :=
  if r ^ 2 ≤ 2 then 1 else 0

theorem indicatorWeight_def (r : ℝ) :
    indicatorWeight r = if r ^ 2 ≤ 2 then 1 else 0 := (rfl)

@[simp, grind =]
theorem indicatorWeight_apply (r : ℝ) :
    indicatorWeight r = if r ^ 2 ≤ 2 then 1 else 0 := (rfl)

theorem measurable_indicatorWeight : Measurable indicatorWeight :=
  Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const)
    measurable_const measurable_const

private lemma zeroEigSample_sum_eq_zero : ∑ i : Fin 6, zeroEigSample i = 0 := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_six, zeroEigSample_def]

private lemma covOp_zeroEigSample_eq :
    covOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6)) zeroEigSample =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![1 / 3, 2 / 3]) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [empirical_covOp_inner zeroEigSample u v, zeroEigSample_sum_eq_zero, smul_zero]
  simp_rw [sub_zero]
  rw [euclideanSpace_inner_diag, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [zeroEigSample_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

/-- `covOp (empiricalFiniteMeasure id) zeroEigSample` is invertible (`diag(1/3, 2/3)`). -/
theorem isUnit_covOp_zeroEigSample :
    IsUnit
      (covOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6)) zeroEigSample) := by
  rw [covOp_zeroEigSample_eq]
  exact isUnit_toEuclideanCLM_diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma metricChangeTransport_covOp_zeroEigSample_eq :
    (bilinOfCLM
        (covOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
          zeroEigSample)).metricChangeTransport =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (Matrix.diagonal ![Real.sqrt 3, Real.sqrt (3 / 2)]) := by
  rw [covOp_zeroEigSample_eq, metricChangeTransport_toEuclideanCLM_diagonal (fun i ↦ by
    fin_cases i <;> norm_num)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma norm_sq_transport_zeroEigSample (i : Fin 6) :
    ‖(bilinOfCLM
          (covOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
            zeroEigSample)).metricChangeTransport
        (zeroEigSample i)‖ ^ 2 =
      if i.val < 2 then 3 else 3 / 2 := by
  rw [metricChangeTransport_covOp_zeroEigSample_eq, PiLp.norm_sq_eq_of_L2]
  fin_cases i <;>
    simp [zeroEigSample_def, Fin.sum_univ_two, Matrix.mulVec_diagonal,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma indicatorWeight_zeroEigSample (i : Fin 6) :
    indicatorWeight
        ‖(bilinOfCLM
              (covOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
                zeroEigSample)).metricChangeTransport
          (zeroEigSample i)‖ =
      if i.val < 2 then 0 else 1 := by
  rw [indicatorWeight_apply, norm_sq_transport_zeroEigSample i]
  fin_cases i <;> norm_num

private lemma weightedCovOp_indicatorWeight_zeroEigSample_eq :
    weightedCovOp (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
        indicatorWeight zeroEigSample =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![0, 2 / 3]) := by
  have hdom : zeroEigSample ∈
      weightedCovDomain (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
        (EuclideanSpace ℝ (Fin 2)) indicatorWeight :=
    (mem_weightedCovDomain_empirical_iff _ _).mpr isUnit_covOp_zeroEigSample
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [empirical_weightedCovOp_inner measurable_indicatorWeight hdom u v,
    zeroEigSample_sum_eq_zero, smul_zero]
  simp_rw [sub_zero, indicatorWeight_zeroEigSample]
  rw [euclideanSpace_inner_diag, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [zeroEigSample_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

private lemma isUnit_det_zeroEigMatrix :
    IsUnit (!![(0 : ℝ), Real.sqrt 3; Real.sqrt (3 / 2), 0]).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
  rw [isUnit_iff_ne_zero, neg_ne_zero]
  positivity

/-- Explicit ICS eigenbasis `H = ![ (0, √(3/2)), (√3, 0) ]` for `zeroEigSample` and
`(covOp, weightedCovOp indicatorWeight)`. -/
noncomputable def zeroEigBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  matrixBasis !![(0 : ℝ), Real.sqrt 3; Real.sqrt (3 / 2), 0] isUnit_det_zeroEigMatrix

theorem zeroEigBasis_def
    (hM : IsUnit (!![(0 : ℝ), Real.sqrt 3; Real.sqrt (3 / 2), 0]).det) :
    zeroEigBasis = matrixBasis !![(0 : ℝ), Real.sqrt 3; Real.sqrt (3 / 2), 0] hM := (rfl)

/-- **Counterexample 1 (`\label{prp-existence}`, `index.tex:1821-1822`)**: on the genuine
canonical Euclidean space `EuclideanSpace ℝ (Fin 2)` with canonical empirical measure
`P = empiricalFiniteMeasure (id : Fin 6 → Fin 6)`, the covariance `S₁ = covOp P` and truncated
scatter `S₂ = weightedCovOp P indicatorWeight` are genuine affine-equivariant scatter operators
on `E_w`, `IsUnit (covOp P zeroEigSample)` holds, yet the unique ICS spectrum is `Λ = ![1, 0]`
(`¬ 0 < Λ 1`). The sharp theorem holds with `0 ≤ Λ j` (`prp_existence`) and strictly `0 < Λ j`
under `IsUnit (S₂ X)` (`prp_existence_pos_of_isUnit`). -/
theorem prp_existence_zero_eigenvalue_counterexample :
    let P : Measure (Fin 6) :=
      (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
    let E := EuclideanSpace ℝ (Fin 2)
    let Eset : Set (Fin 6 → E) :=
      weightedCovDomain P E (fun _ ↦ 1) ∩ weightedCovDomain P E indicatorWeight
    IsAffineInvariant Eset ∧
      IsScatterOperator P Eset (covOp P) ∧
      IsScatterOperator P Eset (weightedCovOp P indicatorWeight) ∧
      zeroEigSample ∈ Eset ∧
      IsUnit (covOp P zeroEigSample) ∧
      IsICSSolution (covOp P) (weightedCovOp P indicatorWeight)
        zeroEigSample zeroEigBasis ![1, 0] ∧
      ¬ 0 < (![1, 0] : Fin 2 → ℝ) 1 ∧
      ∀ (H' : Module.Basis (Fin 2) ℝ E) (Λ' : Fin 2 → ℝ),
        IsICSSolution (covOp P) (weightedCovOp P indicatorWeight) zeroEigSample H' Λ' →
          ¬ ∀ j : Fin 2, 0 < Λ' j := by
  intro P E Eset
  have hAff : IsAffineInvariant Eset := by
    rw [isAffineInvariant_iff]
    intro X hX A b
    exact ⟨(isAffineInvariant_iff _).mp (isAffineInvariant_weightedCovDomain measurable_const)
        X hX.1 A b,
      (isAffineInvariant_iff _).mp
        (isAffineInvariant_weightedCovDomain measurable_indicatorWeight) X hX.2 A b⟩
  have hS1 : IsScatterOperator P Eset (covOp P) :=
    covOp_isScatterOperator fun X hX ↦ ((mem_weightedCovDomain_iff _ _ _).mp hX.1).1
  have hS2 : IsScatterOperator P Eset (weightedCovOp P indicatorWeight) := by
    rw [isScatterOperator_iff]
    have hws := weightedCovOp_isScatterOperator (P := P) (E := E) measurable_indicatorWeight
    exact ⟨fun X hX ↦ hws.isPositive hX.2,
      fun X hX Y hY hLaw ↦ hws.map_eq hX.2 hY.2 hLaw,
      fun X hX A b ↦ hws.affine hX.2 A b⟩
  have hMem : zeroEigSample ∈ Eset :=
    ⟨(mem_weightedCovDomain_empirical_iff _ _).mpr isUnit_covOp_zeroEigSample,
     (mem_weightedCovDomain_empirical_iff _ _).mpr isUnit_covOp_zeroEigSample⟩
  have hICS : IsICSSolution (covOp P) (weightedCovOp P indicatorWeight)
      zeroEigSample zeroEigBasis ![1, 0] := by
    rw [isICSSolution_euclidean_iff_matrix]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [zeroEigBasis_def isUnit_det_zeroEigMatrix, basisMatrix_matrixBasis,
        covOp_zeroEigSample_eq, euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;>
        simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
        norm_num
    · rw [zeroEigBasis_def isUnit_det_zeroEigMatrix, basisMatrix_matrixBasis,
        weightedCovOp_indicatorWeight_zeroEigSample_eq, euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf
      simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  refine ⟨hAff, hS1, hS2, hMem, isUnit_covOp_zeroEigSample, hICS, by norm_num, ?_⟩
  intro H' Λ' hICS' hpos
  have hsp := prp_existence_spectrum_unique hICS' hICS
  have h1 := hpos 1
  rw [hsp] at h1
  norm_num at h1

/-- Reference to the sharp repair in `Spectral.lean`: `prp_existence` gives `0 ≤ Λ j`, while
`prp_existence_pos_of_isUnit` recovers `0 < Λ j` under `IsUnit (S₂ X)`. -/
theorem prp_existence_sharp_repair_reference {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} (hp : Module.finrank ℝ E = p)
    (hPos1 : (S₁ X).IsPositive) (hUnit1 : IsUnit (S₁ X)) (hPos2 : (S₂ X).IsPositive) :
    (∃ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution S₁ S₂ X H Λ ∧ ∀ j : Fin p, 0 ≤ Λ j) ∧
      (IsUnit (S₂ X) → ∃ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
        IsICSSolution S₁ S₂ X H Λ ∧ ∀ j : Fin p, 0 < Λ j) :=
  ⟨prp_existence hp hPos1 hUnit1 hPos2, fun hUnit2 ↦
    prp_existence_pos_of_isUnit hp hPos1 hUnit1 hPos2 hUnit2⟩

end CounterexampleOne

/-! ### 2. Counterexample 2: Density-Subset Non-Closure Under Powering (`index.tex:1884-1910`) -/

section CounterexampleTwo

/-- The density `f(t) = (1/2) t^{-1/2}` on `(0, 1)`. -/
noncomputable def invSqrtDensity (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))

theorem invSqrtDensity_def :
    invSqrtDensity = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := (rfl)

@[simp, grind =]
theorem invSqrtDensity_apply (t : ℝ) :
    invSqrtDensity t = (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := (rfl)

/-- `Real.log` belongs to `L^2(lebesgueIoo 0 1)`. -/
theorem memLp_log_lebesgueIoo_zero_one :
    MemLp (fun t : ℝ ↦ Real.log t) 2 (lebesgueIoo 0 1) := by
  have hasm : AEStronglyMeasurable (fun t : ℝ ↦ Real.log t) (lebesgueIoo 0 1) :=
    Real.measurable_log.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  have hrpow_int : Integrable (fun t : ℝ ↦ 16 * t ^ (-(1 / 2 : ℝ))) (lebesgueIoo 0 1) := by
    rw [lebesgueIoo_def]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num)).const_mul 16
  refine hrpow_int.mono' (hasm.pow 2) ?_
  rw [lebesgueIoo_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hlog_le0 : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2.le
  have hlow : -t ^ (-(1 / 4 : ℝ)) / (1 / 4 : ℝ) ≤ Real.log t :=
    Real.neg_rpow_div_le_log ht.1.le (by norm_num : (0 : ℝ) < 1 / 4)
  have habs : |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
    rw [abs_of_nonpos hlog_le0]
    linarith
  have hsq : (Real.log t) ^ 2 ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← sq_abs (Real.log t)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hrpow_sq : (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * t ^ (-(1 / 2 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul ht.1.le]
    norm_num
  rw [hrpow_sq] at hsq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsq

/-- `invSqrtDensity` is square-log-integrable on `(0, 1)`. -/
theorem hasSquareLogIntegrable_invSqrtDensity :
    HasSquareLogIntegrable (lebesgueIoo 0 1) invSqrtDensity := by
  rw [hasSquareLogIntegrable_iff]
  have hpos : ∀ᵐ t ∂lebesgueIoo 0 1, 0 < invSqrtDensity t := by
    rw [lebesgueIoo_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [invSqrtDensity_apply]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)
  refine ⟨hpos, ?_⟩
  have hlog_lp : MemLp (fun t : ℝ ↦ Real.log (1 / 2 : ℝ) + -(1 / 2 : ℝ) * Real.log t) 2
      (lebesgueIoo 0 1) :=
    (memLp_const _).add (memLp_log_lebesgueIoo_zero_one.const_mul _)
  refine hlog_lp.ae_eq ?_
  rw [lebesgueIoo_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [invSqrtDensity_apply, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht.1 _).ne',
    Real.log_rpow ht.1]

/-- `invSqrtDensity` integrates to `1` on `(0, 1)` and is therefore a genuine `IsBayesDensity`. -/
theorem isBayesDensity_invSqrtDensity :
    IsBayesDensity (lebesgueIoo 0 1) invSqrtDensity := by
  rw [isBayesDensity_iff]
  refine ⟨hasSquareLogIntegrable_invSqrtDensity, ?_⟩
  rw [lebesgueIoo_def, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [invSqrtDensity_apply]
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num

/-- `t ↦ t⁻¹` is not Lebesgue integrable on `(0, 1)`. -/
theorem not_integrableOn_inv_Ioo_zero_one :
    ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo 0 1) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegrable_inv_iff]
  push Not
  exact ⟨by norm_num, Set.left_mem_uIcc⟩

/-- Pointwise evaluation of `bayesClrFun (lebesgueIoo 0 1) invSqrtDensity` on `(0, 1)`. -/
theorem bayesClrFun_invSqrtDensity_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    bayesClrFun (lebesgueIoo 0 1) invSqrtDensity t = -(1 / 2 : ℝ) * Real.log t - 1 / 2 := by
  have hint_log : ∫ s in Set.Ioo (0 : ℝ) 1, Real.log (invSqrtDensity s) =
      Real.log (1 / 2 : ℝ) + 1 / 2 := by
    have hae : (fun s : ℝ ↦ Real.log (invSqrtDensity s)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun s ↦ Real.log (1 / 2 : ℝ) + -(1 / 2 : ℝ) * Real.log s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [invSqrtDensity_apply, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hs.1 _).ne',
        Real.log_rpow hs.1]
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_log'.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_log]
    norm_num
  rw [bayesClrFun_lebesgueIoo zero_le_one, hint_log, invSqrtDensity_apply,
    Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht.1 _).ne', Real.log_rpow ht.1]
  ring

/-- The unnormalized exponential `exp(2 * clr(f))` of `2 ⊙ invSqrtDensity` is a positive constant
multiple of `t⁻¹` on `(0, 1)` and hence fails to be integrable on `(0, 1)`. -/
theorem not_integrableOn_exp_two_mul_clr_invSqrtDensity :
    ¬ IntegrableOn (fun t ↦ Real.exp (2 * bayesClrFun (lebesgueIoo 0 1) invSqrtDensity t))
      (Set.Ioo 0 1) volume := by
  intro hint
  have hcongr : IntegrableOn (fun t : ℝ ↦ Real.exp (-1) * t⁻¹) (Set.Ioo 0 1) volume := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [bayesClrFun_invSqrtDensity_eq ht]
    have hexp_eq : 2 * (-(1 / 2 : ℝ) * Real.log t - 1 / 2) = (-1) + (-Real.log t) := by ring
    rw [hexp_eq, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log ht.1]
  have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn]
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (-1)).ne', one_mul] using
      hcongr.const_mul (Real.exp (-1))⁻¹
  exact not_integrableOn_inv_Ioo_zero_one hinv

/-- No `IsBayesDensity` on `(0, 1)` represents
`(2 : ℝ) • bayesClr (lebesgueIoo 0 1) invSqrtDensity`. -/
theorem bayesDensity_not_closed_under_powering :
    ¬ ∃ g : ℝ → ℝ, IsBayesDensity (lebesgueIoo 0 1) g ∧
      bayesClr (lebesgueIoo 0 1) g = (2 : ℝ) • bayesClr (lebesgueIoo 0 1) invSqrtDensity := by
  rintro ⟨g, hg, hclr⟩
  have hsq : HasSquareLogIntegrable (lebesgueIoo 0 1) (fun t ↦ invSqrtDensity t ^ (2 : ℝ)) :=
    hasSquareLogIntegrable_invSqrtDensity.rpow 2
  rw [← bayesClr_rpow (lebesgueIoo 0 1) hasSquareLogIntegrable_invSqrtDensity 2] at hclr
  obtain ⟨c, hc, hgae⟩ := (bayesClr_eq_iff (lebesgueIoo 0 1) hg.hasSquareLogIntegrable hsq).mp hclr
  have hint_g : Integrable g (volume.restrict (Set.Ioo 0 1)) := by
    rw [← lebesgueIoo_def]
    exact hg.integrable
  have hgae' : g =ᵐ[volume.restrict (Set.Ioo 0 1)] fun t ↦ c * invSqrtDensity t ^ (2 : ℝ) := by
    rw [← lebesgueIoo_def]
    exact hgae
  have hcongr : (fun t : ℝ ↦ c * invSqrtDensity t ^ (2 : ℝ)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun t : ℝ ↦ (c / 4) * t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [invSqrtDensity_apply, Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos ht.1 _).le,
      ← Real.rpow_mul ht.1.le]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  have hint_inv : Integrable (fun t : ℝ ↦ (c / 4) * t⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    (hint_g.congr hgae').congr hcongr
  have hc4 : (c / 4 : ℝ) ≠ 0 := by positivity
  have hint_t : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn]
    simpa only [← mul_assoc, inv_mul_cancel₀ hc4, one_mul] using hint_inv.const_mul (c / 4)⁻¹
  exact not_integrableOn_inv_Ioo_zero_one hint_t

/-- **Counterexample 2 (`index.tex:1884-1910`)**: `invSqrtDensity` satisfies `IsBayesDensity` on
`(0, 1)`, yet `exp(2 * clr invSqrtDensity)` is non-integrable and no `IsBayesDensity` represents
`2 ⊙ invSqrtDensity`. Contrasts with the quotient Hilbert carrier `BayesSpace (lebesgueIoo 0 1)`
(closed under `+` and `•`) and bounded CB-spline subspaces (`isBayesDensity_cbSplineFun`). -/
theorem bayesDensity_closure_counterexample :
    HasSquareLogIntegrable (lebesgueIoo 0 1) invSqrtDensity ∧
      IsBayesDensity (lebesgueIoo 0 1) invSqrtDensity ∧
      ¬ IntegrableOn (fun t ↦ Real.exp (2 * bayesClrFun (lebesgueIoo 0 1) invSqrtDensity t))
        (Set.Ioo 0 1) volume ∧
      (¬ ∃ g : ℝ → ℝ, IsBayesDensity (lebesgueIoo 0 1) g ∧
        bayesClr (lebesgueIoo 0 1) g = (2 : ℝ) • bayesClr (lebesgueIoo 0 1) invSqrtDensity) ∧
      bayesClr (lebesgueIoo 0 1) (fun t ↦ invSqrtDensity t ^ (2 : ℝ)) =
        (2 : ℝ) • bayesClr (lebesgueIoo 0 1) invSqrtDensity :=
  ⟨hasSquareLogIntegrable_invSqrtDensity, isBayesDensity_invSqrtDensity,
    not_integrableOn_exp_two_mul_clr_invSqrtDensity, bayesDensity_not_closed_under_powering,
    bayesClr_rpow (lebesgueIoo 0 1) hasSquareLogIntegrable_invSqrtDensity 2⟩

end CounterexampleTwo

/-! ### 3. Counterexample 3: Missing Centering in `\label{eq-covw2}` (`index.tex:1938-1939`) -/

section CounterexampleThree

/-- A deterministic non-uniform element `clr⁻¹(t ↦ t - 1/2)` in `BayesSpace (lebesgueIoo 0 1)`,
represented by the normalized exponential probability density `t ↦ exp(t) / (exp 1 - 1)`. -/
noncomputable def nonUniformBayesElem : BayesSpace (lebesgueIoo 0 1) :=
  quadraticLogElem 0 1 1

theorem nonUniformBayesElem_def :
    nonUniformBayesElem = quadraticLogElem 0 1 1 := (rfl)

theorem nonUniformBayesElem_ne_zero : nonUniformBayesElem ≠ 0 := by
  rw [nonUniformBayesElem_def]
  have hli := linearIndependent_quadraticLogElem zero_lt_one
  exact hli.ne_zero 0

theorem nonUniformBayesElem_eq_mk_exp_density :
    let g : ℝ → ℝ := fun t ↦ Real.exp t / (Real.exp 1 - 1)
    IsBayesDensity (lebesgueIoo 0 1) g ∧
      ∀ hg : HasSquareLogIntegrable (lebesgueIoo 0 1) g,
        nonUniformBayesElem = BayesSpace.mk g hg := by
  intro g
  have hexp_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hg_eq : g = fun t ↦ Real.exp (-Real.log (Real.exp 1 - 1) + 1 * t + 0 * t ^ 2) := by
    ext t
    dsimp only [g]
    rw [one_mul, zero_mul, add_zero, Real.exp_add, Real.exp_neg, Real.exp_log hexp_pos,
      div_eq_mul_inv, mul_comm]
  have hmem := exp_quadratic_mem_quadraticLogSubspace zero_lt_one
    (-Real.log (Real.exp 1 - 1)) 1 0
  rw [← hg_eq] at hmem
  have hint : ∫ t, g t ∂lebesgueIoo 0 1 = 1 := by
    rw [lebesgueIoo_def, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [g, div_eq_mul_inv, mul_comm (Real.exp _)]
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero,
      inv_mul_cancel₀ hexp_pos.ne']
  rw [isBayesDensity_iff]
  refine ⟨⟨hmem.1, hint⟩, fun hg ↦ ?_⟩
  rw [nonUniformBayesElem_def, hmem.2 hg, one_smul, zero_smul, add_zero]

/-- **Counterexample 3 (`\label{eq-covw2}` lines (3)–(4), `index.tex:1938-1939`)**: for the Dirac
measure `P = Measure.dirac ()` and the deterministic non-uniform density `F _ = nonUniformBayesElem`
in `BayesSpace (lebesgueIoo 0 1)`, the centered covariance operator satisfies
`covOp P F = 0` (`bayesCovOp P F = 0`), whereas the uncentered integrals in lines (3)–(4) are
nonzero. Lines (1)–(2) hold universally via `covOp_bayesSpace_apply` and
`bayesCovOp_eq_covOp_clr`. -/
theorem eq_covw2_uncentered_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let F : Unit → BayesSpace (lebesgueIoo 0 1) := fun _ ↦ nonUniformBayesElem
    let u₀ : zeroMeanL2 (lebesgueIoo 0 1) :=
      bayesClrIsometry (lebesgueIoo 0 1) nonUniformBayesElem
    covOp P F = 0 ∧
      bayesCovOp P F = 0 ∧
      bayesClrIsometry (lebesgueIoo 0 1) (covOp P F nonUniformBayesElem) = 0 ∧
      (∫ _ : Unit, ⟪u₀, u₀⟫_ℝ • u₀ ∂P) ≠ 0 ∧
      (∫ _ : Unit, ⟪nonUniformBayesElem, nonUniformBayesElem⟫_ℝ • u₀ ∂P) ≠ 0 ∧
      (bayesClrIsometry (lebesgueIoo 0 1)).symm (∫ _ : Unit, ⟪u₀, u₀⟫_ℝ • u₀ ∂P) ≠
        covOp P F nonUniformBayesElem := by
  intro P F u₀
  have hmean : ∫ t : Unit, F t ∂P = nonUniformBayesElem := by
    change ∫ t : Unit, nonUniformBayesElem ∂Measure.dirac () = nonUniformBayesElem
    exact integral_dirac _ ()
  have hcov : covOp P F = 0 := by
    ext g
    rw [covOp_bayesSpace_apply (memLp_const _) g, zero_apply]
    simp only [F, hmean, sub_self, inner_zero_left, zero_smul, integral_zero]
  have hb_cov : bayesCovOp P F = 0 := by rw [bayesCovOp_def, hcov]
  have hclr_zero : bayesClrIsometry (lebesgueIoo 0 1) (covOp P F nonUniformBayesElem) = 0 := by
    rw [hcov, zero_apply, map_zero]
  have hu0_ne : u₀ ≠ 0 := by
    intro h
    apply nonUniformBayesElem_ne_zero
    exact (bayesClrIsometry (lebesgueIoo 0 1)).injective (h.trans (map_zero _).symm)
  have hinner_pos : 0 < ⟪u₀, u₀⟫_ℝ := real_inner_self_pos.mpr hu0_ne
  have hint_u0 : ∫ _ : Unit, ⟪u₀, u₀⟫_ℝ • u₀ ∂P = ⟪u₀, u₀⟫_ℝ • u₀ :=
    integral_dirac _ ()
  have hint_f0 : ∫ _ : Unit, ⟪nonUniformBayesElem, nonUniformBayesElem⟫_ℝ • u₀ ∂P =
      ⟪u₀, u₀⟫_ℝ • u₀ := by
    change ∫ _ : Unit, ⟪nonUniformBayesElem, nonUniformBayesElem⟫_ℝ • u₀ ∂Measure.dirac () = _
    rw [integral_dirac _ ()]
    congr 1
    exact bayesSpace_inner_eq _ _ _
  have hne1 : (∫ _ : Unit, ⟪u₀, u₀⟫_ℝ • u₀ ∂P) ≠ 0 := by
    rw [hint_u0]
    exact smul_ne_zero hinner_pos.ne' hu0_ne
  have hne2 : (∫ _ : Unit, ⟪nonUniformBayesElem, nonUniformBayesElem⟫_ℝ • u₀ ∂P) ≠ 0 := by
    rw [hint_f0]
    exact smul_ne_zero hinner_pos.ne' hu0_ne
  have hne3 : (bayesClrIsometry (lebesgueIoo 0 1)).symm (∫ _ : Unit, ⟪u₀, u₀⟫_ℝ • u₀ ∂P) ≠
      covOp P F nonUniformBayesElem := by
    rw [hcov, zero_apply]
    intro h
    apply hne1
    have h1 := congrArg (bayesClrIsometry (lebesgueIoo 0 1)) h
    rwa [(bayesClrIsometry (lebesgueIoo 0 1)).apply_symm_apply, map_zero] at h1
  exact ⟨hcov, hb_cov, hclr_zero, hne1, hne2, hne3⟩

end CounterexampleThree

/-! ### 4. Precision Notes (`index.tex:1010` and `index.tex:1185`) -/

section PrecisionNotes

/-- Four-point sample in `ℝ²` with `Cov[X] = diag(4, 1)` used to compare ambient Euclidean norm
and `S₁[X]`-Mahalanobis norm in truncated ICS reconstruction (`index.tex:1010`). -/
noncomputable def anisoSample : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![2, -1],
    WithLp.toLp 2 ![-2, 1], WithLp.toLp 2 ![-2, -1]]

theorem anisoSample_def :
    anisoSample =
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![2, -1],
        WithLp.toLp 2 ![-2, 1], WithLp.toLp 2 ![-2, -1]] := (rfl)

private lemma anisoSample_sum_eq_zero : ∑ i : Fin 4, anisoSample i = 0 := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_four, anisoSample_def]

private lemma covOp_anisoSample_eq :
    covOp (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4)) anisoSample =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![4, 1]) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [empirical_covOp_inner anisoSample u v, anisoSample_sum_eq_zero, smul_zero]
  simp_rw [sub_zero]
  rw [euclideanSpace_inner_diag, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [anisoSample_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

/-- `covOp (empiricalFiniteMeasure id) anisoSample` is invertible (`diag(4, 1)`). -/
theorem isUnit_covOp_anisoSample :
    IsUnit
      (covOp (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4)) anisoSample) := by
  rw [covOp_anisoSample_eq]
  exact isUnit_toEuclideanCLM_diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma metricChangeTransport_covOp_anisoSample_eq :
    (bilinOfCLM
        (covOp (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
          anisoSample)).metricChangeTransport =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![1 / 2, 1]) := by
  rw [covOp_anisoSample_eq, metricChangeTransport_toEuclideanCLM_diagonal (fun i ↦ by
    fin_cases i <;> norm_num)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · simp
  · simp
  · simp

private lemma cov4Op_anisoSample_eq :
    cov4Op (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4)) 2 anisoSample =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![2, 1 / 2]) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [empirical_cov4Op_inner isUnit_covOp_anisoSample u v, anisoSample_sum_eq_zero, smul_zero]
  simp_rw [sub_zero]
  have hnorm : ∀ i : Fin 4,
      ‖(bilinOfCLM
            (covOp (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
              anisoSample)).metricChangeTransport
          (anisoSample i)‖ ^ 2 = 2 := fun i ↦ by
    rw [metricChangeTransport_covOp_anisoSample_eq, PiLp.norm_sq_eq_of_L2]
    fin_cases i <;>
      simp [anisoSample_def, Fin.sum_univ_two, Matrix.mulVec_diagonal, Real.norm_eq_abs] <;>
      norm_num
  simp_rw [hnorm]
  rw [euclideanSpace_inner_diag, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [anisoSample_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

private lemma isUnit_det_anisoMatrix : IsUnit (!![(1 / 2 : ℝ), 0; 0, 1]).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `Cov[X]`-whitened basis `H = ![ (1/2, 0), (0, 1) ]` for `anisoSample`. -/
noncomputable def anisoBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  matrixBasis !![(1 / 2 : ℝ), 0; 0, 1] isUnit_det_anisoMatrix

theorem anisoBasis_def (hM : IsUnit (!![(1 / 2 : ℝ), 0; 0, 1]).det) :
    anisoBasis = matrixBasis !![(1 / 2 : ℝ), 0; 0, 1] hM := (rfl)

/-- **Precision Note (`index.tex:1010`)**: for `Cov[X] = diag(4, 1)` and `κ = 1`, the ambient
squared Euclidean norm `‖r₁ - μ‖² = 4` differs from `icsDistSqAt μ H 1 x = 1`, whereas the
`S₁[X]`-Mahalanobis norm `‖S₁[X]^{-1/2}(r₁ - μ)‖² = 1` matches `icsDistSqAt μ H 1 x` (and ambient
norm agrees whenever `S₁[X] = 1` via `norm_sq_truncatedReconstructionAt_one_sub`). -/
theorem reconstruction_norm_precision_note :
    let P : Measure (Fin 4) := (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
    let S₁ := covOp P
    let S₂ := cov4Op P 2
    let μ := ∫ t, anisoSample t ∂P
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    covOp P anisoSample =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![4, 1]) ∧
      IsICSSolution S₁ S₂ anisoSample anisoBasis ![1 / 2, 1 / 2] ∧
      ‖truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ anisoBasis 1 x -
          μ‖ ^ 2 = 4 ∧
      icsDistSqAt μ anisoBasis 1 x = 1 ∧
      ‖truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ anisoBasis 1 x -
          μ‖ ^ 2 ≠ icsDistSqAt μ anisoBasis 1 x ∧
      ‖(bilinOfCLM (S₁ anisoSample)).metricChangeTransport
          (truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ anisoBasis 1 x -
            μ)‖ ^ 2 = icsDistSqAt μ anisoBasis 1 x := by
  intro P S₁ S₂ μ x
  have hμ : μ = 0 := by
    dsimp only [μ]
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    simp only [id_eq, anisoSample_sum_eq_zero, smul_zero]
  have hICS : IsICSSolution S₁ S₂ anisoSample anisoBasis ![1 / 2, 1 / 2] := by
    rw [isICSSolution_euclidean_iff_matrix]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · dsimp only [S₁]
      rw [anisoBasis_def isUnit_det_anisoMatrix, basisMatrix_matrixBasis, covOp_anisoSample_eq,
        euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · dsimp only [S₂]
      rw [anisoBasis_def isUnit_det_anisoMatrix, basisMatrix_matrixBasis, cov4Op_anisoSample_eq,
        euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hH0 : anisoBasis 0 = WithLp.toLp 2 ![1 / 2, 0] := by
    ext i
    rw [anisoBasis_def isUnit_det_anisoMatrix, symm_matrix_basis_apply]
    fin_cases i <;> simp
  have hS1H0 : S₁ anisoSample (anisoBasis 0) = WithLp.toLp 2 ![2, 0] := by
    dsimp only [S₁]
    rw [hH0, covOp_anisoSample_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
    norm_num
  have hrec : truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ
      anisoBasis 1 x - μ = WithLp.toLp 2 ![2, 0] := by
    rw [truncatedReconstructionAt_apply, add_sub_cancel_left]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hμ, sub_zero, hS1H0, hH0]
    have hinn : ⟪x, WithLp.toLp 2 ![(1 / 2 : ℝ), 0]⟫_ℝ = 1 := by
      simp [x, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinn, one_smul]
  have hnorm_amb :
      ‖truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ anisoBasis 1 x -
          μ‖ ^ 2 = 4 := by
    rw [hrec, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two]
    norm_num
  have hdist : icsDistSqAt μ anisoBasis 1 x = 1 := by
    rw [icsDistSqAt_apply, hμ, sub_zero]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, hH0]
    simp [x, PiLp.inner_apply, Fin.sum_univ_two]
  have hmah :
      ‖(bilinOfCLM (S₁ anisoSample)).metricChangeTransport
          (truncatedReconstructionAt (S₁ anisoSample) isUnit_covOp_anisoSample μ anisoBasis 1 x -
            μ)‖ ^ 2 = icsDistSqAt μ anisoBasis 1 x :=
    norm_metricChangeTransport_truncatedReconstructionAt_sub (covOp_isPositive P anisoSample)
      hICS isUnit_covOp_anisoSample μ 1 x
  exact ⟨covOp_anisoSample_eq, hICS, hnorm_amb, hdist, by rw [hnorm_amb, hdist]; norm_num, hmah⟩

/-- **Precision Note (`index.tex:1185`)**: the quadratic-log exponential family in
`BayesSpace (lebesgueIoo 0 1)` has vector-space (and affine) dimension `2`, rather than `3`,
because additive constant offsets `c₀` in `log f` project to `0` under `clr`. -/
theorem quadraticLogSubspace_finrank_precision_note :
    Module.finrank ℝ (quadraticLogSubspace 0 1) = 2 ∧
      quadraticLogElem 0 1 0 = 0 ∧
      ∀ c₀ c₁ c₂ : ℝ,
        ∃ hmem : HasSquareLogIntegrable (lebesgueIoo 0 1)
            (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)),
          BayesSpace.mk (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)) hmem =
            c₁ • quadraticLogElem 0 1 1 + c₂ • quadraticLogElem 0 1 2 :=
  ⟨finrank_quadraticLogSubspace zero_lt_one, quadraticLogElem_zero 0 1,
    fun c₀ c₁ c₂ ↦
      ⟨(exp_quadratic_mem_quadraticLogSubspace zero_lt_one c₀ c₁ c₂).1,
        (exp_quadratic_mem_quadraticLogSubspace zero_lt_one c₀ c₁ c₂).2 _⟩⟩

end PrecisionNotes

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma cov4Op_zeroEigSample_eq :
    cov4Op (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6)) 2 zeroEigSample =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![1 / 4, 1 / 4]) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [empirical_cov4Op_inner isUnit_covOp_zeroEigSample u v, zeroEigSample_sum_eq_zero, smul_zero]
  simp_rw [sub_zero, norm_sq_transport_zeroEigSample]
  rw [euclideanSpace_inner_diag, Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [zeroEigSample_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num
  ring

private lemma isUnit_det_nonellipticalMatrix :
    IsUnit (!![Real.sqrt 3, (0 : ℝ); 0, Real.sqrt (3 / 2)]).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  rw [isUnit_iff_ne_zero]
  positivity

/-- Explicit ICS eigenbasis `H = ![ (√3, 0), (0, √(3/2)) ]` for the non-elliptical `(Cov, Cov_4)`
witness on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonellipticalBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  matrixBasis !![Real.sqrt 3, (0 : ℝ); 0, Real.sqrt (3 / 2)] isUnit_det_nonellipticalMatrix

theorem nonellipticalBasis_def
    (hM : IsUnit (!![Real.sqrt 3, (0 : ℝ); 0, Real.sqrt (3 / 2)]).det) :
    nonellipticalBasis = matrixBasis !![Real.sqrt 3, (0 : ℝ); 0, Real.sqrt (3 / 2)] hM := (rfl)

/-- **Joint Intended-Domain Non-Vacuity Witness 1 (`ℝ²`, `(Cov, Cov_4)`)**:
exhibits a non-elliptical 6-point sample `zeroEigSample` in `EuclideanSpace ℝ (Fin 2)` inside
`weightedCovDomain P _ (fun _ ↦ 1) ∩ weightedCovDomain P _ (cov4Weight 2)` with
`IsICSSolution (covOp P) (cov4Op P 2) zeroEigSample nonellipticalBasis ![3 / 4, 3 / 8]`,
strict spectral separation `Λ 0 > Λ 1 > 0`, reconstruction (`prp_reconstruction`),
Courant-Fischer characterization (`isGreatest_rayleigh_ics`), and full-component Mahalanobis
distance equality (`icsDistSqAt_eq_mahalanobisSq`). -/
theorem nonelliptical_fin2_cov_cov4_witness :
    let P : Measure (Fin 6) := (empiricalFiniteMeasure (id : Fin 6 → Fin 6) : Measure (Fin 6))
    let Λ : Fin 2 → ℝ := ![3 / 4, 3 / 8]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    zeroEigSample ∈
        weightedCovDomain P (EuclideanSpace ℝ (Fin 2)) (fun _ ↦ 1) ∩
        weightedCovDomain P (EuclideanSpace ℝ (Fin 2)) (cov4Weight 2) ∧
      IsICSSolution (covOp P) (cov4Op P 2) zeroEigSample nonellipticalBasis Λ ∧
      IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
        zeroEigSample nonellipticalBasis Λ ∧
      Λ 1 < Λ 0 ∧ 0 < Λ 1 ∧
      (∀ ω : Fin 6,
        zeroEigSample ω = (∫ t, zeroEigSample t ∂P) +
          ∑ j : Fin 2, invariantCoord P zeroEigSample nonellipticalBasis j ω •
            dualEigenbasis (covOp P zeroEigSample) isUnit_covOp_zeroEigSample
              nonellipticalBasis j) ∧
      (∀ j : Fin 2,
        IsGreatest
          {r : ℝ | ∃ h : EuclideanSpace ℝ (Fin 2), h ≠ 0 ∧
            (∀ j' < j, ⟪covOp P zeroEigSample h, nonellipticalBasis j'⟫_ℝ = 0) ∧
            r = ⟪cov4Op P 2 zeroEigSample h, h⟫_ℝ / ⟪covOp P zeroEigSample h, h⟫_ℝ}
          (Λ j)) ∧
      icsDistSqAt 0 nonellipticalBasis 2 x =
        ProbabilityTheory.mahalanobisSq 0 (euclideanOpMatrix (covOp P zeroEigSample)) x ∧
      icsDistSqAt 0 nonellipticalBasis 2 x = 9 := by
  intro P Λ x
  have hdom : zeroEigSample ∈
      weightedCovDomain P (EuclideanSpace ℝ (Fin 2)) (fun _ ↦ 1) ∩
      weightedCovDomain P (EuclideanSpace ℝ (Fin 2)) (cov4Weight 2) :=
    ⟨(mem_weightedCovDomain_empirical_iff _ _).mpr isUnit_covOp_zeroEigSample,
     mem_weightedCovDomain_cov4_iff.mpr ⟨MemLp.of_discrete, isUnit_covOp_zeroEigSample⟩⟩
  have hICS : IsICSSolution (covOp P) (cov4Op P 2) zeroEigSample nonellipticalBasis Λ := by
    rw [isICSSolution_euclidean_iff_matrix]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      norm_num [Λ]
    · rw [nonellipticalBasis_def isUnit_det_nonellipticalMatrix, basisMatrix_matrixBasis,
        covOp_zeroEigSample_eq, euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;>
        simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
        norm_num
    · rw [nonellipticalBasis_def isUnit_det_nonellipticalMatrix, basisMatrix_matrixBasis,
        cov4Op_zeroEigSample_eq, euclideanOpMatrix_toEuclideanCLM]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Λ] <;>
        ring_nf <;>
        simp only [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
        norm_num
  have hICS_w : IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
      zeroEigSample nonellipticalBasis Λ := by
    rw [isICSSolution_iff, weightedCovOp_one MemLp.of_discrete, ← cov4Op_def]
    exact ⟨hICS.antitone, hICS.inner_left, hICS.inner_right⟩
  have hM1 : (euclideanOpMatrix (covOp P zeroEigSample)).PosDef :=
    posDef_euclideanOpMatrix_of_isICSSolution (covOp_isPositive P zeroEigSample).isSymmetric hICS
  have hmah : icsDistSqAt 0 nonellipticalBasis 2 x =
      ProbabilityTheory.mahalanobisSq 0 (euclideanOpMatrix (covOp P zeroEigSample)) x :=
    icsDistSqAt_eq_mahalanobisSq hM1 hICS 0 x
  have hval : icsDistSqAt 0 nonellipticalBasis 2 x = 9 := by
    rw [icsDistSqAt_eq_sum_univ 0 nonellipticalBasis le_rfl x, Fin.sum_univ_two]
    have h0 : nonellipticalBasis 0 = WithLp.toLp 2 ![Real.sqrt 3, 0] := by
      ext i
      rw [nonellipticalBasis_def isUnit_det_nonellipticalMatrix, symm_matrix_basis_apply]
      fin_cases i <;> simp
    have h1 : nonellipticalBasis 1 = WithLp.toLp 2 ![0, Real.sqrt (3 / 2)] := by
      ext i
      rw [nonellipticalBasis_def isUnit_det_nonellipticalMatrix, symm_matrix_basis_apply]
      fin_cases i <;> simp
    rw [invariantCoordAt_apply, invariantCoordAt_apply, sub_zero, h0, h1]
    simp only [x, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, mul_pow]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hdom, hICS, hICS_w, by norm_num [Λ], by norm_num [Λ],
    fun ω ↦ prp_reconstruction P (covOp_isPositive P zeroEigSample).isSymmetric hICS
      isUnit_covOp_zeroEigSample ω,
    fun j ↦ isGreatest_rayleigh_ics hICS j, hmah, hval⟩

private lemma pairwise_ne_symm4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) :
    let x : Fin 4 → E := ![b 0, -(b 0), b 1, -(b 1)]
    Pairwise (fun i j ↦ x i ≠ x j) := by
  intro x
  have hx0 : ∀ k : Fin 4, b.repr (x k) 0 = ![(1 : ℝ), -1, 0, 0] k := fun k ↦ by
    fin_cases k
    · change b.repr (b 0) 0 = _; simp [b.repr_self 0]
    · change b.repr (-(b 0)) 0 = _; simp [map_neg, b.repr_self 0]
    · change b.repr (b 1) 0 = _; simp [b.repr_self 1]
    · change b.repr (-(b 1)) 0 = _; simp [map_neg, b.repr_self 1]
  have hx1 : ∀ k : Fin 4, b.repr (x k) 1 = ![(0 : ℝ), 0, 1, -1] k := fun k ↦ by
    fin_cases k
    · change b.repr (b 0) 1 = _; simp [b.repr_self 0]
    · change b.repr (-(b 0)) 1 = _; simp [map_neg, b.repr_self 0]
    · change b.repr (b 1) 1 = _; simp [b.repr_self 1]
    · change b.repr (-(b 1)) 1 = _; simp [map_neg, b.repr_self 1]
  intro i j hij hEq
  have hcoord : b.repr (x i) 0 = b.repr (x j) 0 ∧ b.repr (x i) 1 = b.repr (x j) 1 :=
    ⟨congrArg (fun v ↦ b.repr v 0) hEq, congrArg (fun v ↦ b.repr v 1) hEq⟩
  rw [hx0 i, hx0 j, hx1 i, hx1 j] at hcoord
  fin_cases i <;> fin_cases j <;> simp at hij hcoord <;> norm_num at hcoord

private lemma isUnit_covOp_and_cov4Op_symm4 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (b : Module.Basis (Fin 2) ℝ E) :
    let P : Measure (Fin 4) := (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
    let x : Fin 4 → E := ![b 0, -(b 0), b 1, -(b 1)]
    IsUnit (covOp P x) ∧ IsUnit (cov4Op P 2 x) := by
  intro P x
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hsum : ∑ k : Fin 4, x k = 0 := by
    rw [Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    abel
  have hinj_cov : Function.Injective (covOp P x : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : ⟪covOp P x u, u⟫_ℝ = 0 := by
      change ⟪(covOp P x : E →ₗ[ℝ] E) u, u⟫_ℝ = 0
      rw [hu, inner_zero_left]
    rw [empirical_covOp_inner x u u, hsum, smul_zero] at h0
    simp_rw [sub_zero] at h0
    have hsum0 : ∑ k : Fin 4, ⟪x k, u⟫_ℝ * ⟪x k, u⟫_ℝ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hterm : ∀ k : Fin 4, ⟪x k, u⟫_ℝ ^ 2 = 0 := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hsum0 k
        (Finset.mem_univ k)
      simpa only [sq] using hk
    have hb0 : ⟪b 0, u⟫_ℝ = 0 := sq_eq_zero_iff.mp (hterm 0)
    have hb1 : ⟪b 1, u⟫_ℝ = 0 := sq_eq_zero_iff.mp (hterm 2)
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [← b.sum_repr y, sum_inner, inner_zero_right, Fin.sum_univ_two,
      real_inner_smul_left, real_inner_smul_left, hb0, hb1]
    ring
  have hUnitCov : IsUnit (covOp P x) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj_cov,
      LinearMap.injective_iff_surjective.mp hinj_cov⟩
  have hinj_cov4 : Function.Injective (cov4Op P 2 x : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : ⟪cov4Op P 2 x u, u⟫_ℝ = 0 := by
      change ⟪(cov4Op P 2 x : E →ₗ[ℝ] E) u, u⟫_ℝ = 0
      rw [hu, inner_zero_left]
    rw [empirical_cov4Op_inner hUnitCov u u, hsum, smul_zero] at h0
    simp_rw [sub_zero] at h0
    have hsum0 : ∑ k : Fin 4,
        ‖(bilinOfCLM (covOp P x)).metricChangeTransport (x k)‖ ^ 2 *
          ⟪x k, u⟫_ℝ * ⟪x k, u⟫_ℝ = 0 := by
      have h1 : (((2 : ℕ) : ℝ) + 2)⁻¹ ≠ 0 := by norm_num
      have h2 : ((4 : ℕ) : ℝ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1)).resolve_left h2
    have hB_sp : IsStrictlyPositive (bilinOfCLM (covOp P x)).metricChangeTransport :=
      ContinuousLinearMap.isStrictlyPositive_metricChangeTransport
        (isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM (covOp_isPositive P x) hUnitCov)
    have hB_inj := (ContinuousLinearMap.isUnit_iff_bijective.mp hB_sp.isUnit).1
    have hterm : ∀ k : Fin 4, ⟪x k, u⟫_ℝ = 0 := fun k ↦ by
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          0 ≤ ‖(bilinOfCLM (covOp P x)).metricChangeTransport (x i)‖ ^ 2 *
            ⟪x i, u⟫_ℝ * ⟪x i, u⟫_ℝ := fun i _ ↦ by
        rw [mul_assoc]
        exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 k (Finset.mem_univ k)
      have hkx : x k ≠ 0 := by
        fin_cases k
        · exact b.ne_zero 0
        · exact neg_ne_zero.mpr (b.ne_zero 0)
        · exact b.ne_zero 1
        · exact neg_ne_zero.mpr (b.ne_zero 1)
      have hBk_ne : (bilinOfCLM (covOp P x)).metricChangeTransport (x k) ≠ 0 :=
        fun hz ↦ hkx (hB_inj (hz.trans (map_zero _).symm))
      have hnorm_pos : 0 < ‖(bilinOfCLM (covOp P x)).metricChangeTransport (x k)‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hBk_ne)
      rw [mul_assoc, ← sq] at hk
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hnorm_pos.ne')
    have hb0 : ⟪b 0, u⟫_ℝ = 0 := hterm 0
    have hb1 : ⟪b 1, u⟫_ℝ = 0 := hterm 2
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [← b.sum_repr y, sum_inner, inner_zero_right, Fin.sum_univ_two,
      real_inner_smul_left, real_inner_smul_left, hb0, hb1]
    ring
  exact ⟨hUnitCov, ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj_cov4,
    LinearMap.injective_iff_surjective.mp hinj_cov4⟩⟩

/-- **Joint Intended-Domain Non-Vacuity Witness 2 (`AitchisonSimplex 3`)**:
extends `fin3_aitchison_ics_witness` to record distinct positive compositions spanning
`AitchisonSimplex 3`, membership in
`weightedCovDomain ... 1 ∩ weightedCovDomain ... (cov4Weight 2)`, invertibility of both `covOp`
and `cov4Op`, strict positivity `0 < Λ j`, and both the basis and matrix forms of
`sec_icscoda_alr_equiv`. -/
theorem aitchison_fin3_nonvacuity_witness :
    let P : Measure (Fin 4) := (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
    let b := alrBasis (0 : Fin 3)
    let x : Fin 4 → AitchisonSimplex 3 := ![b 0, -(b 0), b 1, -(b 1)]
    Pairwise (fun i j ↦ x i ≠ x j) ∧
      (∀ i : Fin 4, ∀ c : Fin 3, 0 < (x i).1 c ∧ ∑ c : Fin 3, (x i).1 c = 1) ∧
      x ∈ weightedCovDomain P (AitchisonSimplex 3) (fun _ ↦ 1) ∩
        weightedCovDomain P (AitchisonSimplex 3) (cov4Weight 2) ∧
      IsUnit (covOp P x) ∧
      IsUnit (cov4Op P 2 x) ∧
      ∃ (H : Module.Basis (Fin 2) ℝ (AitchisonSimplex 3)) (Λ : Fin 2 → ℝ),
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2)) x H Λ ∧
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
          (fun k ↦ clrTruncated 0 (x k)) (coordBasis b H) Λ ∧
        (basisCoordMatrix b H)ᵀ *
          euclideanOpMatrix (weightedCovOp P (fun _ ↦ 1) (fun k ↦ clrTruncated 0 (x k))) *
          basisCoordMatrix b H = 1 ∧
        (basisCoordMatrix b H)ᵀ *
          euclideanOpMatrix (weightedCovOp P (cov4Weight 2) (fun k ↦ clrTruncated 0 (x k))) *
          basisCoordMatrix b H = Matrix.diagonal Λ ∧
        ∀ j : Fin 2, 0 < Λ j := by
  intro P b x
  have hpair : Pairwise (fun i j ↦ x i ≠ x j) := pairwise_ne_symm4 b
  have hpos_comp : ∀ i : Fin 4, ∀ c : Fin 3, 0 < (x i).1 c ∧ ∑ c : Fin 3, (x i).1 c = 1 :=
    fun i c ↦ ⟨(x i).pos c, (x i).sum_eq_one⟩
  obtain ⟨hUnitCov, hUnitCov4⟩ := isUnit_covOp_and_cov4Op_symm4 b
  have hdom : x ∈ weightedCovDomain P (AitchisonSimplex 3) (fun _ ↦ 1) ∩
      weightedCovDomain P (AitchisonSimplex 3) (cov4Weight 2) :=
    ⟨(mem_weightedCovDomain_empirical_iff _ x).mpr hUnitCov,
     mem_weightedCovDomain_cov4_iff.mpr ⟨MemLp.of_discrete, hUnitCov⟩⟩
  obtain ⟨H, Λ, hICS, hICS_alr, _⟩ := fin3_aitchison_ics_witness
  have hICS_mat := (sec_icscoda_alr_equiv_matrix (0 : Fin 3) measurable_const
    (measurable_cov4Weight 2) hdom H Λ).mp hICS
  have hPos2 : (weightedCovOp P (cov4Weight 2) x).IsPositive :=
    weightedCovOp_isPositive P (cov4Weight 2) x
  have hpos_eigs : ∀ j : Fin 2, 0 < Λ j := fun j ↦
    isICSSolution_eigenvalue_pos_of_isUnit hICS hPos2 (by rw [← cov4Op_def]; exact hUnitCov4) j
  exact ⟨hpair, hpos_comp, hdom, hUnitCov, hUnitCov4, H, Λ, hICS, hICS_alr,
    hICS_mat.2.1, hICS_mat.2.2, hpos_eigs⟩

/-- Knot vector `[0, 0, 1/2, 1, 1, 1, ...]` defining linear (`d = 1`) splines on `(0, 1)` with
one interior knot at `1 / 2` (`m = 5`, `numInteriorKnots 1 5 = 1`, `zbDim 1 5 = 2`). -/
noncomputable def linearSingleKnot : ℕ → ℝ :=
  fun i ↦ if i < 2 then 0 else if i = 2 then 1 / 2 else 1

theorem linearSingleKnot_def :
    linearSingleKnot = fun i ↦ if i < 2 then 0 else if i = 2 then 1 / 2 else 1 := (rfl)

@[simp, grind =]
theorem linearSingleKnot_apply (i : ℕ) :
    linearSingleKnot i = if i < 2 then 0 else if i = 2 then 1 / 2 else 1 := (rfl)

theorem isSimpleOpenKnot_linearSingleKnot :
    BSpline.IsSimpleOpenKnot linearSingleKnot 1 5 0 1 := by
  rw [BSpline.isSimpleOpenKnot_iff]
  refine ⟨by decide, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [linearSingleKnot]
    split_ifs <;> first | omega | exact le_rfl | norm_num
  · intro j hj
    dsimp only [linearSingleKnot]
    split_ifs <;> first | rfl | omega
  · intro i hi j hj hij
    rw [Set.mem_Icc] at hi hj
    have hcases : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases i hi.1 hi.2 with rfl | rfl | rfl <;>
      rcases hcases j hj.1 hj.2 with rfl | rfl | rfl <;>
      first | omega | (dsimp only [linearSingleKnot]; norm_num)
  · intro j hj
    dsimp only [linearSingleKnot]
    split_ifs <;> first | rfl | omega

/-- Exact ZB/CB-spline dimension `zbDim 1 5 = 2` for `linearSingleKnot`. -/
theorem zbDim_linearSingleKnot : zbDim 1 5 = 2 := by
  rw [zbDim_def, BSpline.numBasis_def]

/-- **Joint Intended-Domain Non-Vacuity Witness 3 (`cbSplineSubspace` on `(0, 1)`)**:
for `d = 1`, `m = 5`, and `linearSingleKnot` (`0, 0, 1/2, 1, 1`), verifies
`numInteriorKnots 1 5 = 1`, `zbDim 1 5 = 2`, `finrank cbSplineSubspace = 2`, constructs a
distinct 4-point sample `f : Fin 4 → cbSplineSubspace hk` spanning `cbSplineSubspace hk` with
`IsUnit (covOp P f)` and `IsUnit (cov4Op P 2 f)`, and verifies both `ics_cbSpline_coord_equiv`
and `ics_cbSpline_iff_matrix` non-vacuously with `0 < Λ j` and zero local instance overrides. -/
theorem cbSpline_fin2_nonvacuity_witness :
    let hk := isSimpleOpenKnot_linearSingleKnot
    let P : Measure (Fin 4) := (empiricalFiniteMeasure (id : Fin 4 → Fin 4) : Measure (Fin 4))
    let c := (cbSplineBasis hk).reindex (finCongr zbDim_linearSingleKnot)
    let f : Fin 4 → cbSplineSubspace hk := ![c 0, -(c 0), c 1, -(c 1)]
    numInteriorKnots 1 5 = 1 ∧
      BSpline.numBasis 1 5 = 3 ∧
      zbDim 1 5 = 2 ∧
      Module.finrank ℝ (splineSubspace hk) = 3 ∧
      Module.finrank ℝ (zbSplineSubspace hk) = 2 ∧
      Module.finrank ℝ (cbSplineSubspace hk) = 2 ∧
      Pairwise (fun i j ↦ f i ≠ f j) ∧
      f ∈ weightedCovDomain P (cbSplineSubspace hk) (fun _ ↦ 1) ∩
        weightedCovDomain P (cbSplineSubspace hk) (cov4Weight 2) ∧
      IsUnit (covOp P f) ∧
      IsUnit (cov4Op P 2 f) ∧
      ∃ (H : Module.Basis (Fin (zbDim 1 5)) ℝ (cbSplineSubspace hk))
          (Λ : Fin (zbDim 1 5) → ℝ),
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2)) f H Λ ∧
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
          (fun ω ↦ cbToZbIsometry hk (f ω)) (H.map (cbToZbIsometry hk).toLinearEquiv) Λ ∧
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
          (fun ω ↦ (basisGram (cbSplineBasis hk)).toEuclideanLin
            (coordVec (cbSplineBasis hk) (f ω)))
          (coordBasis (cbSplineBasis hk) H) Λ ∧
        IsICSSolution (weightedCovOp P (fun _ ↦ 1)) (weightedCovOp P (cov4Weight 2))
          (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
            (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))
          (coordBasis (E := ↥(zbSplineSubspace hk)) (zbSplineBasis hk)
            (H.map (cbToZbIsometry hk).toLinearEquiv)) Λ ∧
        (basisCoordMatrix (cbSplineBasis hk) H)ᵀ *
          euclideanOpMatrix (weightedCovOp P (fun _ ↦ 1)
            (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
              (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))) *
          basisCoordMatrix (cbSplineBasis hk) H = 1 ∧
        (basisCoordMatrix (cbSplineBasis hk) H)ᵀ *
          euclideanOpMatrix (weightedCovOp P (cov4Weight 2)
            (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
              (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))) *
          basisCoordMatrix (cbSplineBasis hk) H = Matrix.diagonal Λ ∧
        ∀ j : Fin (zbDim 1 5), 0 < Λ j := by
  intro hk P c f
  have hpair : Pairwise (fun i j ↦ f i ≠ f j) := pairwise_ne_symm4 c
  obtain ⟨hUnitCov, hUnitCov4⟩ := isUnit_covOp_and_cov4Op_symm4 c
  have hdom : f ∈ weightedCovDomain P (cbSplineSubspace hk) (fun _ ↦ 1) ∩
      weightedCovDomain P (cbSplineSubspace hk) (cov4Weight 2) :=
    ⟨(mem_weightedCovDomain_empirical_iff _ f).mpr hUnitCov,
     mem_weightedCovDomain_cov4_iff.mpr ⟨MemLp.of_discrete, hUnitCov⟩⟩
  have hUnit1 : IsUnit (weightedCovOp P (fun _ ↦ 1) f) := by
    rw [weightedCovOp_one MemLp.of_discrete]
    exact hUnitCov
  have hUnit2 : IsUnit (weightedCovOp P (cov4Weight 2) f) := by
    rw [← cov4Op_def]
    exact hUnitCov4
  have hdim_cb_eq : Module.finrank ℝ (cbSplineSubspace hk) = zbDim 1 5 :=
    finrank_cbSplineSubspace_eq_zbDim hk
  have hdim_cb : Module.finrank ℝ (cbSplineSubspace hk) = 2 :=
    hdim_cb_eq.trans zbDim_linearSingleKnot
  obtain ⟨H, Λ, hICS, hpos⟩ := prp_existence_pos_of_isUnit hdim_cb_eq
    (weightedCovOp_isPositive P (fun _ ↦ 1) f) hUnit1
    (weightedCovOp_isPositive P (cov4Weight 2) f) hUnit2
  have htfae := ics_cbSpline_coord_equiv hk measurable_const (measurable_cov4Weight 2) hdom H Λ
  have hmat := (ics_cbSpline_iff_matrix hk measurable_const (measurable_cov4Weight 2)
    hdom H Λ).mp hICS
  refine ⟨by rw [numInteriorKnots_def], by rw [BSpline.numBasis_def],
    zbDim_linearSingleKnot, ?_, ?_, hdim_cb, hpair, hdom, hUnitCov, hUnitCov4, H, Λ, hICS,
    (htfae.out 1 2).mp hICS, (htfae.out 1 3).mp hICS, (htfae.out 1 4).mp hICS,
    hmat.2.1, hmat.2.2, hpos⟩
  · rw [finrank_splineSubspace hk, BSpline.numBasis_def]
  · rw [finrank_zbSplineSubspace hk, numInteriorKnots_def]

end NonVacuityWitnesses

end Papers.arxiv_2505_19403
