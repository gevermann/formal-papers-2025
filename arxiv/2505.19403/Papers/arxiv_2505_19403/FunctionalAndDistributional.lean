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

public import Papers.arxiv_2505_19403.Coordinates
public import Papers.arxiv_2505_19403.CompositionalSplines
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# ICS for Functional Data and Distributional Data

Formalizes Sections 3.2 ("ICS for functional data") and 3.3 ("ICS for
distributional data") of `arXiv:2505.19403v1` (`index.tex:788-969`):

1. **ICS for functional data (`\label{sec-icsfun}`, `index.tex:788-857`)**:
   - General approximating finite-dimensional subspace `E ≤ Lp ℝ 2 μ` and B-spline
     specialization `splineSubspace hk` with `bsplineBasis hk`
     (`ics_functionalSubspace_cor_coord`, `basisGram_bsplineBasis_apply`,
     `ics_splineSubspace_cor_coord`, `ics_splineSubspace_iff_coord`).
   - Orthonormal basis specialization (`basisGram_eq_one_of_orthonormal`, `orthonormalCoordIso`,
     `ics_orthonormal_coord_iff`).
   - Global truncated Hilbert basis ICS (`archimbaud_ics_2022`, `index.tex:853-856`):
     `truncatedHilbertSubspace`, `truncatedHilbertBasis`, `coordVec_truncatedHilbertBasis_eq`,
     and `ics_truncatedHilbert_iff`.
2. **MPL preprocessing projection and `m = 3` penalty (`\label{sec-preproc}`,
   `index.tex:890-933`)**:
   - Constant functions in `splineSubspace hk` (`constLp`, `sum_bsplineL2_eq_constLp_one`,
     `const_mem_splineSubspace`).
   - Orthogonal projection onto `zeroMeanL2` for finite nonzero measures
     (`starProjection_zeroMeanL2_finite_apply`), MPL zero-integral projection
     `mplZeroMeanProj hk : splineSubspace hk →L[ℝ] zbSplineSubspace hk`, and compositional MPL
     projection `mplBayesProj hk : splineSubspace hk →L[ℝ] BayesSpace (lebesgueIoo a b)` with
     `mplBayesProj_mem_cbSplineSubspace`, `mplZeroMeanProj_eq_sub_mean`,
     `mplZeroMeanProj_idem`, and `mplBayesProj_eq_mk_bayesClrInvFun`.
   - Characterization of the vanishing `m = 3` roughness penalty
     (`integral_sq_iteratedDeriv_three_eq_zero_iff`) and the 2-dimensional quadratic-log
     exponential family subspace `quadraticLogSubspace a b` (`finrank_quadraticLogSubspace`).
3. **Distributional ICS equivalences (`\label{sec-icsdens}`, `index.tex:934-969`)**:
   - Isometric equivalence between `cbSplineSubspace hk` and `zbSplineSubspace hk`
     (`ics_cbSpline_iff_zbSpline`), Gram-matrix and coordinate-vector agreement
     (`basisGram_cbSplineBasis_eq_zbSplineBasis`, `coordVec_cbSplineBasis_eq_zbSplineBasis`), and
     the full equivalence chain `ics_cbSpline_coord_equiv` reducing distributional ICS in
     `\mathcal{C}_d^{\Delta\gamma}(a,b)` to `\mathcal{Z}_d^{\Delta\gamma}(a,b)` and to
     multivariate ICS in `\mathbb{R}^{k+d}`.

## Main declarations

- `Papers.arxiv_2505_19403.ics_functionalSubspace_cor_coord`
- `Papers.arxiv_2505_19403.basisGram_bsplineBasis_apply`
- `Papers.arxiv_2505_19403.ics_splineSubspace_cor_coord`
- `Papers.arxiv_2505_19403.basisGram_eq_one_of_orthonormal`
- `Papers.arxiv_2505_19403.orthonormalCoordIso`
- `Papers.arxiv_2505_19403.ics_orthonormal_coord_iff`
- `Papers.arxiv_2505_19403.truncatedHilbertSubspace`, `truncatedHilbertBasis`
- `Papers.arxiv_2505_19403.ics_truncatedHilbert_iff`
- `Papers.arxiv_2505_19403.constLp`, `const_mem_splineSubspace`
- `Papers.arxiv_2505_19403.mplZeroMeanProj`, `mplBayesProj`
- `Papers.arxiv_2505_19403.mplZeroMeanProj_eq_sub_mean`, `mplZeroMeanProj_idem`
- `Papers.arxiv_2505_19403.mplBayesProj_mem_cbSplineSubspace`
- `Papers.arxiv_2505_19403.mplBayesProj_eq_mk_bayesClrInvFun`
- `Papers.arxiv_2505_19403.integral_sq_iteratedDeriv_three_eq_zero_iff`
- `Papers.arxiv_2505_19403.quadraticLogSubspace`, `finrank_quadraticLogSubspace`
- `Papers.arxiv_2505_19403.basisGram_cbSplineBasis_eq_zbSplineBasis`
- `Papers.arxiv_2505_19403.ics_cbSpline_iff_zbSpline`
- `Papers.arxiv_2505_19403.ics_cbSpline_coord_equiv`

## Source correspondence

- Functional ICS in `E ≤ L^2(a, b)` and B-spline coordinates (`index.tex:788-846`):
  `ics_functionalSubspace_cor_coord`, `basisGram_bsplineBasis_apply`,
  `ics_splineSubspace_cor_coord`, `ics_splineSubspace_iff_coord`.
- Orthonormal basis specialization (`index.tex:828-842`): `basisGram_eq_one_of_orthonormal`,
  `orthonormalCoordIso`, `ics_orthonormal_coord_iff`, `ics_orthonormal_coord_matrix`.
- Global truncated Hilbert basis ICS (`archimbaud_ics_2022`, `index.tex:853-856`):
  `truncatedHilbertSubspace`, `truncatedHilbertBasis`, `coordVec_truncatedHilbertBasis_eq`,
  `ics_truncatedHilbert_iff`, `firstHilbertIdx`.
- MPL roughness penalty `m = 3` (`silverman_estimation_1982`, `index.tex:910-917`):
  `integral_sq_iteratedDeriv_three_eq_zero_iff`, `quadraticLogSubspace`,
  `exp_quadratic_mem_quadraticLogSubspace`, `finrank_quadraticLogSubspace`.
- MPL spline projection (`index.tex:927-932`): `constLp`, `const_mem_splineSubspace`,
  `mplZeroMeanProj`, `mplZeroMeanProj_eq_sub_mean`, `mplZeroMeanProj_idem`, `mplBayesProj`,
  `mplBayesProj_mem_cbSplineSubspace`, `mplBayesProj_eq_mk_bayesClrInvFun`.
- Distributional ICS equivalences (`index.tex:934-969`):
  `basisGram_cbSplineBasis_eq_zbSplineBasis`, `coordVec_cbSplineBasis_eq_zbSplineBasis`,
  `ics_cbSpline_iff_zbSpline`, `ics_cbSpline_coord_equiv`, `ics_cbSpline_iff_coord_zbSpline`,
  `ics_cbSpline_iff_matrix`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace Matrix ENNReal Topology

namespace Papers.arxiv_2505_19403

private lemma integral_lebesgueIoo_eq_intervalIntegral' {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x, f x ∂lebesgueIoo a b = ∫ x in a..b, f x := by
  rw [lebesgueIoo_def, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma lp_coeFn_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [Finset.sum_insert hi, hadd, Pi.add_apply, hsum]

private lemma lp_coeFn_sum_smul' {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ((∑ i : ι, c i • f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i : ι, c i * (f i : α → ℝ) x := by
  have hfin : ∀ᵐ x ∂μ, ∀ i : ι, ((c i • f i : Lp ℝ 2 μ) : α → ℝ) x = c i * (f i : α → ℝ) x :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (f i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [lp_coeFn_sum' Finset.univ (fun i ↦ c i • f i), hfin] with x hs hp
  rw [hs]
  exact Finset.sum_congr rfl fun i _ ↦ hp i

/-! ### 1. ICS for Functional Data (`\label{sec-icsfun}`, `index.tex:788-857`) -/

section FunctionalICS

section GeneralAndSpline

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}

/-- Four-way coordinate equivalence for ICS in any finite-dimensional approximating Euclidean
subspace `E ≤ Lp ℝ 2 μ` with basis `B` (`\label{sec-icsfun}`, `index.tex:824-827`). -/
theorem ics_functionalSubspace_cor_coord {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Submodule ℝ (Lp ℝ 2 μ)) {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) :
    let _ : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
    let _ : CompleteSpace E := (Submodule.isClosed_of_finiteDimensional E).completeSpace_coe
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    let _ : SecondCountableTopology E := inferInstance
    ∀ {u : Ω → E},
      u ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂ →
      ∀ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      [ IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ,
        IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
          (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (u ω)))
          (gramSqrtBasis B H) Λ,
        IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
          (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (u ω)))
          (coordBasis B H) Λ,
        IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
          (fun ω ↦ coordVec B (u ω))
          (gramCoordBasis B H) Λ ].TFAE := by
  intro _ _ _ _ _ u hu H Λ
  exact cor_coord B hw₁ hw₂ hu H Λ

/-- Matrix characterization for ICS in a finite-dimensional subspace `E ≤ Lp ℝ 2 μ`. -/
theorem ics_functionalSubspace_cor_coord_matrix {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Submodule ℝ (Lp ℝ 2 μ)) {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) :
    let _ : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
    let _ : CompleteSpace E := (Submodule.isClosed_of_finiteDimensional E).completeSpace_coe
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    let _ : SecondCountableTopology E := inferInstance
    ∀ {u : Ω → E},
      u ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂ →
      ∀ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ ↔
        Antitone Λ ∧
        (basisCoordMatrix B H)ᵀ *
          euclideanOpMatrix (weightedCovOp P w₁
            (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (u ω)))) *
          basisCoordMatrix B H = 1 ∧
        (basisCoordMatrix B H)ᵀ *
          euclideanOpMatrix (weightedCovOp P w₂
            (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (u ω)))) *
          basisCoordMatrix B H = Matrix.diagonal Λ := by
  intro _ _ _ _ _ u hu H Λ
  exact cor_coord_matrix B hw₁ hw₂ hu H Λ

/-- Explicit `L^2(a, b)` integral entries of the B-spline Gram matrix `basisGram (bsplineBasis hk)`:
`G_B(i, j) = ∫ t in a..b, N_i(t) * N_j(t)`. -/
theorem basisGram_bsplineBasis_apply {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (i j : Fin (BSpline.numBasis d m)) :
    basisGram (bsplineBasis hk) i j =
      ∫ t in a..b, BSpline.basis k d i.val t * BSpline.basis k d j.val t := by
  rw [basisGram_apply]
  change ⟪((bsplineBasis hk i : splineSubspace hk) : Lp ℝ 2 (lebesgueIoo a b)),
    ((bsplineBasis hk j : splineSubspace hk) : Lp ℝ 2 (lebesgueIoo a b))⟫_ℝ = _
  rw [bsplineBasis_apply_coe, bsplineBasis_apply_coe, L2.inner_def,
    ← integral_lebesgueIoo_eq_intervalIntegral' hk.lt_endpoints.le]
  refine integral_congr_ae ?_
  filter_upwards [bsplineL2_apply_ae hk i, bsplineL2_apply_ae hk j] with t hi hj
  rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

end GeneralAndSpline

section OrthonormalSpecialization

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix of any orthonormal basis `B` is the identity matrix. -/
theorem basisGram_eq_one_of_orthonormal {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (hB : Orthonormal ℝ B) : basisGram B = 1 := by
  ext i j
  rw [basisGram_apply, Matrix.one_apply, orthonormal_iff_ite.mp hB i j]

/-- For an orthonormal basis `B` of `E`, the coordinate map `coordVec B` is a linear isometric
equivalence `E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` (`index.tex:828-842`). -/
noncomputable def orthonormalCoordIso {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (hB : Orthonormal ℝ B) : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
  (coordVec B).isometryOfInner fun x y ↦ by
    have h1 := inner_coordVec_toEuclideanLin_basisGram B x y
    rw [basisGram_eq_one_of_orthonormal B hB, ← Matrix.toEuclideanCLM_apply, map_one,
      one_apply_eq_self] at h1
    exact h1

theorem orthonormalCoordIso_def {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (hB : Orthonormal ℝ B) :
    (orthonormalCoordIso B hB).toLinearEquiv = coordVec B := (rfl)

@[simp, grind =]
theorem orthonormalCoordIso_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (hB : Orthonormal ℝ B)
    (x : E) : orthonormalCoordIso B hB x = coordVec B x := (rfl)

@[simp, grind =]
theorem orthonormalCoordIso_symm_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (hB : Orthonormal ℝ B) (v : EuclideanSpace ℝ (Fin p)) :
    (orthonormalCoordIso B hB).symm v = (coordVec B).symm v := (rfl)

/-- **Orthonormal basis ICS equivalence (`\label{sec-icsfun}`, `index.tex:828-842`)**:
for an orthonormal basis `B` of `E`, `(H, Λ)` solves `ICS(u, Cov_{w₁}, Cov_{w₂})` in `E`
if and only if `([H]_B, Λ)` solves `ICS([u]_B, Cov_{w₁}, Cov_{w₂})` in `ℝ^p`. -/
theorem ics_orthonormal_coord_iff [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) (hB : Orthonormal ℝ B) {w₁ w₂ : ℝ → ℝ} {u : Ω → E}
    (hu : u ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ coordVec B (u ω)) (H.map (coordVec B)) Λ :=
  (cor_isometry_covw (orthonormalCoordIso B hB) hu).2 H Λ

/-- Matrix characterization of `ics_orthonormal_coord_iff` in `ℝ^p`. -/
theorem ics_orthonormal_coord_matrix [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) (hB : Orthonormal ℝ B) {w₁ w₂ : ℝ → ℝ} {u : Ω → E}
    (hu : u ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ ↔
      Antitone Λ ∧
      (basisCoordMatrix B H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₁ (fun ω ↦ coordVec B (u ω))) *
        basisCoordMatrix B H = 1 ∧
      (basisCoordMatrix B H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₂ (fun ω ↦ coordVec B (u ω))) *
        basisCoordMatrix B H = Matrix.diagonal Λ := by
  rw [ics_orthonormal_coord_iff B hB hu H Λ, isICSSolution_euclidean_iff_matrix,
    ← coordBasis_def B H, basisMatrix_coordBasis B H]

end OrthonormalSpecialization

section TruncatedHilbertBasis

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure α}

/-- Finite-dimensional approximating subspace of `Lp ℝ 2 μ` spanned by a selected `p`-element
subfamily `j ↦ b (idx j)` of a Hilbert basis `b` (`archimbaud_ics_2022`, `index.tex:853-856`). -/
noncomputable def truncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.range fun j : Fin p ↦ b (idx j))

theorem truncatedHilbertSubspace_def {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) :
    truncatedHilbertSubspace b idx = Submodule.span ℝ (Set.range fun j : Fin p ↦ b (idx j)) :=
  (rfl)

/-- Linear independence of a finite injective subfamily `j ↦ b (idx j)` of a `HilbertBasis`. -/
theorem linearIndependent_truncatedHilbert {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) :
    LinearIndependent ℝ (fun j : Fin p ↦ b (idx j)) :=
  b.orthonormal.linearIndependent.comp idx idx.injective

/-- Orthonormal basis of `truncatedHilbertSubspace b idx` indexed by `Fin p`. -/
noncomputable def truncatedHilbertBasis {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : Module.Basis (Fin p) ℝ (truncatedHilbertSubspace b idx) :=
  (Module.Basis.span (linearIndependent_truncatedHilbert b idx)).map
    (LinearEquiv.ofEq _ _ (truncatedHilbertSubspace_def b idx).symm)

theorem truncatedHilbertBasis_def {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (idx : Fin p ↪ ι) :
    truncatedHilbertBasis b idx =
      (Module.Basis.span (linearIndependent_truncatedHilbert b idx)).map
        (LinearEquiv.ofEq _ _ (truncatedHilbertSubspace_def b idx).symm) :=
  (rfl)

@[simp, grind =]
theorem truncatedHilbertBasis_apply_coe {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) (j : Fin p) :
    ((truncatedHilbertBasis b idx j : truncatedHilbertSubspace b idx) : Lp ℝ 2 μ) = b (idx j) := by
  rw [truncatedHilbertBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- The basis `truncatedHilbertBasis b idx` is orthonormal in `truncatedHilbertSubspace b idx`. -/
theorem orthonormal_truncatedHilbertBasis {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : Orthonormal ℝ (truncatedHilbertBasis b idx) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪((truncatedHilbertBasis b idx i : truncatedHilbertSubspace b idx) : Lp ℝ 2 μ),
    ((truncatedHilbertBasis b idx j : truncatedHilbertSubspace b idx) : Lp ℝ 2 μ)⟫_ℝ = _
  rw [truncatedHilbertBasis_apply_coe, truncatedHilbertBasis_apply_coe,
    orthonormal_iff_ite.mp b.orthonormal (idx i) (idx j)]
  simp [idx.injective.eq_iff]

instance instFiniteDimensionalTruncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : FiniteDimensional ℝ (truncatedHilbertSubspace b idx) :=
  (truncatedHilbertBasis b idx).finiteDimensional_of_finite

theorem isClosed_truncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) :
    IsClosed (truncatedHilbertSubspace b idx : Set (Lp ℝ 2 μ)) :=
  Submodule.isClosed_of_finiteDimensional (truncatedHilbertSubspace b idx)

instance instCompleteSpaceTruncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : CompleteSpace (truncatedHilbertSubspace b idx) :=
  (isClosed_truncatedHilbertSubspace b idx).completeSpace_coe

noncomputable instance instMeasurableSpaceTruncatedHilbertSubspace {p : ℕ}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (idx : Fin p ↪ ι) :
    MeasurableSpace (truncatedHilbertSubspace b idx) :=
  borel (truncatedHilbertSubspace b idx)

instance instBorelSpaceTruncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : BorelSpace (truncatedHilbertSubspace b idx) :=
  ⟨rfl⟩

theorem finrank_truncatedHilbertSubspace {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) : Module.finrank ℝ (truncatedHilbertSubspace b idx) = p := by
  rw [Module.finrank_eq_card_basis (truncatedHilbertBasis b idx), Fintype.card_fin]

/-- Truncated Hilbert coordinate vector `(b.repr f (idx j))_{j < p} ∈ ℝ^p` of an element
`f : Lp ℝ 2 μ`. -/
noncomputable def truncatedHilbertCoords {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) (f : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ b.repr f (idx j))

theorem truncatedHilbertCoords_def {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (idx : Fin p ↪ ι)
    (f : Lp ℝ 2 μ) :
    truncatedHilbertCoords b idx f =
      (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j ↦ b.repr f (idx j)) := (rfl)

@[simp, grind =]
theorem truncatedHilbertCoords_apply {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (idx : Fin p ↪ ι)
    (f : Lp ℝ 2 μ) (j : Fin p) :
    truncatedHilbertCoords b idx f j = b.repr f (idx j) := (rfl)

/-- For any `f ∈ truncatedHilbertSubspace b idx`, its coordinate vector in
`truncatedHilbertBasis b idx` equals its truncated `HilbertBasis` expansion coefficients
`b.repr f (idx j) = ⟪b (idx j), f⟫`. -/
theorem coordVec_truncatedHilbertBasis_eq {p : ℕ} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (idx : Fin p ↪ ι) (f : truncatedHilbertSubspace b idx) :
    coordVec (truncatedHilbertBasis b idx) f = truncatedHilbertCoords b idx f.1 := by
  classical
  ext j
  rw [coordVec_apply, truncatedHilbertCoords_apply, b.repr_apply_apply]
  have hrep : (f : Lp ℝ 2 μ) =
      ∑ k : Fin p, (truncatedHilbertBasis b idx).repr f k • b (idx k) := by
    have hf := congrArg (fun v : truncatedHilbertSubspace b idx ↦ (v : Lp ℝ 2 μ))
      ((truncatedHilbertBasis b idx).sum_repr f).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul, truncatedHilbertBasis_apply_coe] using hf
  conv_rhs => rw [hrep]
  rw [inner_sum]
  simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, idx.injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · simp

/-- **Global truncated Hilbert-basis ICS equivalence (`archimbaud_ics_2022`,
`index.tex:853-856`)**: solving ICS in `truncatedHilbertSubspace b idx` is equivalent to
solving multivariate ICS on the truncated Hilbert-basis coordinate vectors in `ℝ^p`. -/
theorem ics_truncatedHilbert_iff {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (idx : Fin p ↪ ι)
    {w₁ w₂ : ℝ → ℝ} {u : Ω → truncatedHilbertSubspace b idx}
    (hu : u ∈ weightedCovDomain P (truncatedHilbertSubspace b idx) w₁ ∩
      weightedCovDomain P (truncatedHilbertSubspace b idx) w₂)
    (H : Module.Basis (Fin p) ℝ (truncatedHilbertSubspace b idx)) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ truncatedHilbertCoords b idx (u ω).1)
        (H.map (coordVec (truncatedHilbertBasis b idx))) Λ := by
  have heq : (fun ω ↦ truncatedHilbertCoords b idx (u ω).1) =
      fun ω ↦ coordVec (truncatedHilbertBasis b idx) (u ω) := by
    funext ω
    exact (coordVec_truncatedHilbertBasis_eq b idx (u ω)).symm
  rw [heq]
  exact ics_orthonormal_coord_iff (truncatedHilbertBasis b idx)
    (orthonormal_truncatedHilbertBasis b idx) hu H Λ

/-- Canonical index embedding `Fin p ↪ ℕ` selecting the first `p` elements of a `ℕ`-indexed
Hilbert basis (`index.tex:855-856`). -/
def firstHilbertIdx (p : ℕ) : Fin p ↪ ℕ :=
  ⟨Fin.val, Fin.val_injective⟩

@[simp, grind =]
theorem firstHilbertIdx_apply (p : ℕ) (j : Fin p) : firstHilbertIdx p j = j.val := (rfl)

end TruncatedHilbertBasis

section SplineICS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **B-spline functional ICS equivalence (`\label{sec-icsfun}`, `index.tex:844-846`)**:
four-way reduction of ICS in `splineSubspace hk` to multivariate ICS in `ℝ^{numBasis d m}`
via the B-spline basis `bsplineBasis hk` and its Gram matrix. -/
theorem ics_splineSubspace_cor_coord {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {u : Ω → splineSubspace hk}
    (hu : u ∈ weightedCovDomain P (splineSubspace hk) w₁ ∩
      weightedCovDomain P (splineSubspace hk) w₂)
    (H : Module.Basis (Fin (BSpline.numBasis d m)) ℝ (splineSubspace hk))
    (Λ : Fin (BSpline.numBasis d m) → ℝ) :
    [ IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (Matrix.covSqrt (basisGram (bsplineBasis hk))).toEuclideanLin
          (coordVec (bsplineBasis hk) (u ω)))
        (gramSqrtBasis (bsplineBasis hk) H) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (bsplineBasis hk)).toEuclideanLin
          (coordVec (bsplineBasis hk) (u ω)))
        (coordBasis (bsplineBasis hk) H) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ coordVec (bsplineBasis hk) (u ω))
        (gramCoordBasis (bsplineBasis hk) H) Λ ].TFAE :=
  cor_coord (bsplineBasis hk) hw₁ hw₂ hu H Λ

/-- Practical B-spline reduction `(1) ↔ (3)` (`index.tex:844-846`): `(H, Λ)` solves ICS in
`splineSubspace hk` iff `([H]_B, Λ)` solves multivariate ICS on `G_B [u]_B`. -/
theorem ics_splineSubspace_iff_coord {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) {u : Ω → splineSubspace hk}
    (hu : u ∈ weightedCovDomain P (splineSubspace hk) w₁ ∩
      weightedCovDomain P (splineSubspace hk) w₂)
    (H : Module.Basis (Fin (BSpline.numBasis d m)) ℝ (splineSubspace hk))
    (Λ : Fin (BSpline.numBasis d m) → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) u H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (bsplineBasis hk)).toEuclideanLin
          (coordVec (bsplineBasis hk) (u ω)))
        (coordBasis (bsplineBasis hk) H) Λ :=
  cor_coord_one_iff_three (bsplineBasis hk) hw₁ hw₂ hu H Λ

end SplineICS

end FunctionalICS

/-! ### 2. MPL Preprocessing Projection and `m = 3` Penalty (`\label{sec-preproc}`,
`index.tex:890-933`) -/

section MPLPreprocessing

section ConstantsAndProjection

/-- Constant function `c` in `Lp ℝ 2 (lebesgueIoo a b)`. -/
noncomputable def constLp (a b c : ℝ) : Lp ℝ 2 (lebesgueIoo a b) :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (lebesgueIoo a b) Set.univ) c

theorem constLp_def (a b c : ℝ) :
    constLp a b c =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (lebesgueIoo a b) Set.univ) c :=
  (rfl)

theorem constLp_coeFn (a b c : ℝ) :
    (constLp a b c : ℝ → ℝ) =ᵐ[lebesgueIoo a b] fun _ ↦ c := by
  rw [constLp_def]
  filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := (2 : ℝ≥0∞))
    (μ := lebesgueIoo a b) (s := Set.univ) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top (lebesgueIoo a b) Set.univ) (c := c)] with x hx
  simpa using hx

theorem constLp_eq_smul_one (a b c : ℝ) :
    constLp a b c = c • constLp a b 1 := by
  refine Lp.ext ?_
  filter_upwards [constLp_coeFn a b c, Lp.coeFn_smul c (constLp a b 1),
    constLp_coeFn a b 1] with x hc hsm h1
  rw [hc, hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]

/-- Partition of unity in `L^2(a, b)`: the active B-splines `bsplineL2 hk j` sum to `constLp a b 1`
on `(a, b)`. -/
theorem sum_bsplineL2_eq_constLp_one {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    ∑ j : Fin (BSpline.numBasis d m), bsplineL2 hk j = constLp a b 1 := by
  refine Lp.ext ?_
  have hsum_fn : ((∑ j : Fin (BSpline.numBasis d m), bsplineL2 hk j :
      Lp ℝ 2 (lebesgueIoo a b)) : ℝ → ℝ) =ᵐ[lebesgueIoo a b]
      fun x ↦ ∑ j : Fin (BSpline.numBasis d m), BSpline.basis k d j.val x := by
    have hbas : ∀ᵐ x ∂lebesgueIoo a b, ∀ j : Fin (BSpline.numBasis d m),
        (bsplineL2 hk j : ℝ → ℝ) x = BSpline.basis k d j.val x :=
      ae_all_iff.mpr (bsplineL2_apply_ae hk)
    filter_upwards [lp_coeFn_sum' Finset.univ (bsplineL2 hk), hbas] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hpart : ∀ x ∈ Set.Ioo a b,
      ∑ j : Fin (BSpline.numBasis d m), BSpline.basis k d j.val x = 1 := by
    intro x hx
    have hm := hk.two_mul_le
    have hN : BSpline.numBasis d m = zbDim d m + 1 := (zbDim_add_one hk).symm
    have hdn : d ≤ zbDim d m := by
      rw [zbDim_def, BSpline.numBasis_def]
      omega
    have hk_d : k d = a := hk.left_clamped le_rfl
    have hk_top : k (zbDim d m + 1) = b := by
      rw [← hN, BSpline.numBasis_def]
      exact hk.right_clamped le_rfl
    have hx_ico : x ∈ Set.Ico (k d) (k (zbDim d m + 1)) := by
      rw [hk_d, hk_top]
      exact ⟨hx.1.le, hx.2⟩
    let e : Fin (zbDim d m + 1) ≃ Fin (BSpline.numBasis d m) := (Fin.castOrderIso hN).symm.toEquiv
    rw [← Equiv.sum_comp e (fun j : Fin (BSpline.numBasis d m) ↦ BSpline.basis k d j.val x)]
    have heval : ∀ r : Fin (zbDim d m + 1), (e r).val = r.val := fun _ ↦ rfl
    simp_rw [heval]
    exact BSpline.sum_basis_fin_eq_one hk.monotone hdn hx_ico
  have hae_one : (fun x ↦ ∑ j : Fin (BSpline.numBasis d m), BSpline.basis k d j.val x) =ᵐ[
      lebesgueIoo a b] fun _ ↦ (1 : ℝ) := by
    rw [lebesgueIoo_def, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall hpart
  exact hsum_fn.trans (hae_one.trans (constLp_coeFn a b 1).symm)

/-- Constant functions on `(a, b)` belong to the B-spline subspace `splineSubspace hk`. -/
theorem const_mem_splineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (c : ℝ) :
    constLp a b c ∈ splineSubspace hk := by
  rw [constLp_eq_smul_one, ← sum_bsplineL2_eq_constLp_one hk]
  exact Submodule.smul_mem _ c
    (Submodule.sum_mem _ fun j _ ↦ bsplineL2_mem_splineSubspace hk j)

/-- Explicit orthogonal projection onto `zeroMeanL2 μ` for any finite nonzero measure `μ`:
`P_{L^2_0(μ)}(f) = f - (μ(Ω)⁻¹ * ∫ f dμ) • 1`. -/
theorem starProjection_zeroMeanL2_finite_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] (f : Lp ℝ 2 μ) :
    ((zeroMeanL2 μ).starProjection f : Lp ℝ 2 μ) =
      f - ((μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ) •
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ) := by
  set u := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  set c := (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (fun h0 ↦ NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0))
      (measure_ne_top μ Set.univ)
  have hu_int : ∫ x, u x ∂μ = μ.real Set.univ := by
    have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (μ := μ) MeasurableSet.univ MeasurableSet.univ
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ, Set.univ_inter] at h
    exact h
  have hv_mem : f - c • u ∈ zeroMeanL2 μ := by
    rw [mem_zeroMeanL2_iff, integral_congr_ae (Lp.coeFn_sub f (c • u))]
    change ∫ x, (f x - (c • u) x) ∂μ = 0
    rw [integral_sub ((Lp.memLp f).integrable one_le_two)
      ((Lp.memLp (c • u)).integrable one_le_two), integral_congr_ae (Lp.coeFn_smul c u)]
    change (∫ x, f x ∂μ) - ∫ x, c • u x ∂μ = 0
    rw [integral_smul, hu_int, smul_eq_mul]
    have hmul : c * μ.real Set.univ = ∫ x, f x ∂μ := by
      dsimp only [c]
      field_simp [hμ_pos.ne']
    rw [hmul, sub_self]
  have hz_orth : c • u ∈ (zeroMeanL2 μ)ᗮ := by
    rw [zeroMeanL2_eq_orthogonal_span_one]
    exact Submodule.smul_mem _ c
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span rfl))
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hz_orth
    (sub_add_cancel f (c • u)).symm

/-- Explicit orthogonal projection onto `zeroMeanL2 (lebesgueIoo a b)` when `a < b`: subtracts
the Lebesgue interval average `(b - a)⁻¹ * ∫_{(a,b)} f`. -/
theorem starProjection_zeroMeanL2_lebesgueIoo_apply {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (lebesgueIoo a b)) :
    ((zeroMeanL2 (lebesgueIoo a b)).starProjection f : Lp ℝ 2 (lebesgueIoo a b)) =
      f - ((b - a)⁻¹ * ∫ x in Set.Ioo a b, f x) • constLp a b 1 := by
  have hne : NeZero (lebesgueIoo a b) := neZero_lebesgueIoo hab
  have h := starProjection_zeroMeanL2_finite_apply (lebesgueIoo a b) f
  rw [lebesgueIoo_real_univ hab.le] at h
  change _ = f - ((b - a)⁻¹ * ∫ x, f x ∂(volume.restrict (Set.Ioo a b))) • constLp a b 1
  rw [← lebesgueIoo_def]
  exact h

/-- Projecting any element of `splineSubspace hk` onto `zeroMeanL2 (lebesgueIoo a b)` lands in
the ZB-spline subspace `zbSplineSubspace hk`. -/
theorem orthogonalProjectionOnto_zeroMeanL2_mem_zbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) {s : Lp ℝ 2 (lebesgueIoo a b)}
    (hs : s ∈ splineSubspace hk) :
    (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto s ∈ zbSplineSubspace hk := by
  rw [← mem_zbSplineSubspace_iff hk, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_zeroMeanL2_lebesgueIoo_apply hk.lt_endpoints s]
  refine Submodule.sub_mem _ hs (Submodule.smul_mem _ _ (const_mem_splineSubspace hk 1))

/-- **MPL zero-integral preprocessing projection** (`index.tex:927-932`):
restricts orthogonal projection onto `zeroMeanL2 (lebesgueIoo a b)` to `splineSubspace hk →L[ℝ]
zbSplineSubspace hk`. -/
noncomputable def mplZeroMeanProj {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    splineSubspace hk →L[ℝ] zbSplineSubspace hk :=
  (((zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto.comp
    (splineSubspace hk).subtypeL)).codRestrict (zbSplineSubspace hk) fun s ↦
    orthogonalProjectionOnto_zeroMeanL2_mem_zbSplineSubspace hk s.2

theorem mplZeroMeanProj_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    mplZeroMeanProj hk =
      (((zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto.comp
        (splineSubspace hk).subtypeL)).codRestrict (zbSplineSubspace hk) fun s ↦
        orthogonalProjectionOnto_zeroMeanL2_mem_zbSplineSubspace hk s.2 :=
  (rfl)

@[simp, grind =]
theorem mplZeroMeanProj_apply_coe {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    ((mplZeroMeanProj hk s : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)) =
      (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto (s : Lp ℝ 2 (lebesgueIoo a b)) :=
  (rfl)

/-- Centering formula for `mplZeroMeanProj hk s`: subtracts the mean `(b - a)⁻¹ * ∫_{(a,b)} s`
times the constant-one element. -/
theorem mplZeroMeanProj_eq_sub_mean {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    (((mplZeroMeanProj hk s : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)) :
        Lp ℝ 2 (lebesgueIoo a b)) =
      (s : Lp ℝ 2 (lebesgueIoo a b)) -
        ((b - a)⁻¹ * ∫ x in Set.Ioo a b, (s : Lp ℝ 2 (lebesgueIoo a b)) x) • constLp a b 1 := by
  rw [mplZeroMeanProj_apply_coe, Submodule.coe_orthogonalProjectionOnto_apply]
  exact starProjection_zeroMeanL2_lebesgueIoo_apply hk.lt_endpoints (s : Lp ℝ 2 (lebesgueIoo a b))

/-- `mplZeroMeanProj hk` fixes every zero-integral spline `u ∈ zbSplineSubspace hk`. -/
theorem mplZeroMeanProj_zbSpline {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (u : zbSplineSubspace hk) :
    mplZeroMeanProj hk
        ⟨((u : zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)),
          (mem_zbSplineSubspace_iff hk u.1).mpr u.2⟩ = u := by
  refine Subtype.ext ?_
  rw [mplZeroMeanProj_apply_coe]
  exact (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto_mem_subspace_eq_self u.1

/-- Idempotence of the MPL zero-integral projection onto `zbSplineSubspace hk`. -/
theorem mplZeroMeanProj_idem {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    mplZeroMeanProj hk
        ⟨(((mplZeroMeanProj hk s : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)) :
            Lp ℝ 2 (lebesgueIoo a b)),
          (mem_zbSplineSubspace_iff hk _).mpr (mplZeroMeanProj hk s).2⟩ =
      mplZeroMeanProj hk s :=
  mplZeroMeanProj_zbSpline hk (mplZeroMeanProj hk s)

/-- **Compositional MPL preprocessing projection** (`index.tex:927-932`):
maps a B-spline log-density estimate `s ∈ splineSubspace hk` to `clr⁻¹(mplZeroMeanProj hk s)`
inside `BayesSpace (lebesgueIoo a b)` (landing in `cbSplineSubspace hk`). -/
noncomputable def mplBayesProj {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    splineSubspace hk →L[ℝ] BayesSpace (lebesgueIoo a b) :=
  (cbSplineSubspace hk).subtypeL.comp
    (((cbToZbIsometry hk).symm.toLinearIsometry.toContinuousLinearMap).comp (mplZeroMeanProj hk))

theorem mplBayesProj_def {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    mplBayesProj hk =
      (cbSplineSubspace hk).subtypeL.comp
        (((cbToZbIsometry hk).symm.toLinearIsometry.toContinuousLinearMap).comp
          (mplZeroMeanProj hk)) := (rfl)

@[simp, grind =]
theorem mplBayesProj_apply {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    mplBayesProj hk s =
      (((cbToZbIsometry hk).symm (mplZeroMeanProj hk s) : cbSplineSubspace hk) :
        BayesSpace (lebesgueIoo a b)) := (rfl)

/-- Every MPL-projected compositional spline `mplBayesProj hk s` belongs to
`\mathcal{C}_d^{\Delta\gamma}(a, b)` (`cbSplineSubspace hk`). -/
theorem mplBayesProj_mem_cbSplineSubspace {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    mplBayesProj hk s ∈ cbSplineSubspace hk := by
  rw [mplBayesProj_apply]
  exact ((cbToZbIsometry hk).symm (mplZeroMeanProj hk s)).2

/-- Applying `bayesClrIsometry` to `mplBayesProj hk s` recovers `mplZeroMeanProj hk s`. -/
theorem bayesClrIsometry_mplBayesProj {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    bayesClrIsometry (lebesgueIoo a b) (mplBayesProj hk s) =
      (mplZeroMeanProj hk s : zeroMeanL2 (lebesgueIoo a b)) := by
  rw [mplBayesProj_apply, cbToZbIsometry_symm_apply_coe,
    (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply]

/-- Explicit density representative of `mplBayesProj hk s` obtained by applying `clr⁻¹`
(`bayesClrInvFun`) to the B-spline expansion of `s` (`index.tex:927-932`). -/
theorem mplBayesProj_eq_mk_bayesClrInvFun {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (s : splineSubspace hk) :
    let u : ℝ → ℝ := fun t ↦
      ∑ j : Fin (BSpline.numBasis d m), (bsplineBasis hk).repr s j * BSpline.basis k d j.val t
    let g : ℝ → ℝ := bayesClrInvFun (lebesgueIoo a b) u
    IsBayesDensity (lebesgueIoo a b) g ∧
      ∀ hg : HasSquareLogIntegrable (lebesgueIoo a b) g,
        mplBayesProj hk s = BayesSpace.mk g hg := by
  intro u g
  have hu_meas : Measurable u :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (BSpline.measurable_basis k d j.val).const_mul _
  have hu_bound : ∃ C : ℝ, ∀ t : ℝ, |u t| ≤ C := by
    refine ⟨∑ j : Fin (BSpline.numBasis d m), |(bsplineBasis hk).repr s j|, fun t ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (BSpline.basis_nonneg hk.monotone d j.val t)]
    exact mul_le_of_le_one_right (abs_nonneg _) (BSpline.basis_le_one hk.monotone d j.val t)
  obtain ⟨C, hC⟩ := hu_bound
  have hexp_int : Integrable (fun t ↦ Real.exp (u t)) (lebesgueIoo a b) := by
    refine (MemLp.of_bound (p := 1)
      (Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable (Real.exp C)
      (Filter.Eventually.of_forall fun t ↦ ?_)).integrable le_rfl
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hC t))
  set Z : ℝ := ∫ t, Real.exp (u t) ∂lebesgueIoo a b
  have hne : NeZero (lebesgueIoo a b) := neZero_lebesgueIoo hk.lt_endpoints
  have hZ_pos : 0 < Z := by
    have hsupp : Function.support (fun t ↦ Real.exp (u t)) = Set.univ := by ext t; simp
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ (Real.exp_pos _).le) hexp_int, hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne (lebesgueIoo a b))
  have hs_ae : ((s : Lp ℝ 2 (lebesgueIoo a b)) : ℝ → ℝ) =ᵐ[lebesgueIoo a b] u := by
    have hrep : (s : Lp ℝ 2 (lebesgueIoo a b)) =
        ∑ j : Fin (BSpline.numBasis d m), (bsplineBasis hk).repr s j • bsplineL2 hk j := by
      have h := congrArg (fun v : splineSubspace hk ↦ (v : Lp ℝ 2 (lebesgueIoo a b)))
        ((bsplineBasis hk).sum_repr s).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul, bsplineBasis_apply_coe] using h
    have hbas : ∀ᵐ t ∂lebesgueIoo a b, ∀ j : Fin (BSpline.numBasis d m),
        (bsplineL2 hk j : ℝ → ℝ) t = BSpline.basis k d j.val t :=
      ae_all_iff.mpr (bsplineL2_apply_ae hk)
    rw [hrep]
    filter_upwards [lp_coeFn_sum_smul' ((bsplineBasis hk).repr s) (bsplineL2 hk), hbas] with
      t hsum hb
    rw [hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hb j]
  have hu_lp : MemLp u 2 (lebesgueIoo a b) :=
    (Lp.memLp (s : Lp ℝ 2 (lebesgueIoo a b))).ae_eq hs_ae
  have hg_log : ∀ t : ℝ, Real.log (g t) = u t - Real.log Z := fun t ↦ by
    dsimp only [g]
    rw [bayesClrInvFun_apply, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hsq : HasSquareLogIntegrable (lebesgueIoo a b) g := by
    rw [hasSquareLogIntegrable_iff]
    refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
    · dsimp only [g]
      rw [bayesClrInvFun_apply]
      exact div_pos (Real.exp_pos _) hZ_pos
    · simp_rw [hg_log]
      exact hu_lp.sub (memLp_const _)
  have hg_int : ∫ t, g t ∂lebesgueIoo a b = 1 := by
    have hg_eq : ∀ t, g t = Real.exp (u t) / Z := fun t ↦ bayesClrInvFun_apply _ _ t
    simp_rw [hg_eq]
    rw [integral_div, div_self hZ_pos.ne']
  refine ⟨(isBayesDensity_iff _ _).mpr ⟨hsq, hg_int⟩, fun hg ↦ ?_⟩
  apply (bayesClrIsometry (lebesgueIoo a b)).injective
  rw [bayesClrIsometry_mplBayesProj hk s, bayesClrIsometry_apply, bayesClrEquiv_mk]
  refine (Subtype.ext (Lp.ext ?_)).symm
  have hpos_len : 0 < b - a := sub_pos.mpr hk.lt_endpoints
  have hint_u : ∫ t in Set.Ioo a b, (s : Lp ℝ 2 (lebesgueIoo a b)) t =
      ∫ t in Set.Ioo a b, u t := by
    rw [← lebesgueIoo_def]
    exact integral_congr_ae hs_ae
  have hint_log : ∫ t in Set.Ioo a b, Real.log (g t) =
      (∫ t in Set.Ioo a b, u t) - (b - a) * Real.log Z := by
    simp_rw [hg_log]
    rw [← lebesgueIoo_def, integral_sub (hu_lp.integrable one_le_two) (integrable_const _),
      integral_const, smul_eq_mul, lebesgueIoo_real_univ hk.lt_endpoints.le]
  have hsub_ae : (((mplZeroMeanProj hk s : zbSplineSubspace hk) :
      zeroMeanL2 (lebesgueIoo a b)) : Lp ℝ 2 (lebesgueIoo a b)) =ᵐ[lebesgueIoo a b]
      fun t ↦ u t - (b - a)⁻¹ * ∫ x in Set.Ioo a b, u x := by
    rw [mplZeroMeanProj_eq_sub_mean]
    filter_upwards [Lp.coeFn_sub (s : Lp ℝ 2 (lebesgueIoo a b))
        (((b - a)⁻¹ * ∫ x in Set.Ioo a b, (s : Lp ℝ 2 (lebesgueIoo a b)) x) • constLp a b 1),
      hs_ae, Lp.coeFn_smul ((b - a)⁻¹ * ∫ x in Set.Ioo a b,
        (s : Lp ℝ 2 (lebesgueIoo a b)) x) (constLp a b 1), constLp_coeFn a b 1] with
      t hsub ht hsm hc1
    rw [hsub, Pi.sub_apply, ht, hsm, Pi.smul_apply, hc1, smul_eq_mul, mul_one, hint_u]
  filter_upwards [bayesClr_apply_ae (lebesgueIoo a b) hg, hsub_ae] with t hclr hsp
  rw [hclr, bayesClrFun_lebesgueIoo hk.lt_endpoints.le, hg_log t, hint_log, hsp]
  field_simp [hpos_len.ne']
  ring

end ConstantsAndProjection

section PenaltyCharacterization

private lemma eq_zero_on_Ioo_of_integral_sq_eq_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioo a b))
    (hg_int : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b)
    (hz : ∫ x in a..b, (g x) ^ 2 = 0) :
    ∀ x ∈ Set.Ioo a b, g x = 0 := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] (fun x ↦ (g x) ^ 2) :=
    Filter.Eventually.of_forall fun x ↦ sq_nonneg (g x)
  have hae_ioc : (fun x ↦ (g x) ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hnonneg hg_int).mp hz
  have hae_ioo : (fun x ↦ (g x) ^ 2) =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
    hae_ioc.filter_mono (ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl))
  intro x hx
  by_contra hne
  have hpos : 0 < (g x) ^ 2 := sq_pos_of_ne_zero hne
  have hcont_sq : ContinuousWithinAt (fun y ↦ (g y) ^ 2) (Set.Ioo a b) x :=
    (hg_cont.continuousWithinAt hx).pow 2
  have hcont_at : ContinuousAt (fun y ↦ (g y) ^ 2) x :=
    hcont_sq.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, 0 < (g y) ^ 2 := hcont_at.eventually (lt_mem_nhds hpos)
  obtain ⟨ε, _, hball⟩ := Metric.mem_nhds_iff.mp hev
  let lo := max a (x - ε)
  let hi := min b (x + ε)
  have hlohi : lo < hi := by
    have h1 : a < x := hx.1
    have h2 : x < b := hx.2
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_ioo : Set.Ioo lo hi ⊆ Set.Ioo a b := fun y hy ↦
    ⟨(le_max_left a (x - ε)).trans_lt hy.1, hy.2.trans_le (min_le_left b (x + ε))⟩
  have hpos_ball : ∀ y ∈ Set.Ioo lo hi, 0 < (g y) ^ 2 := fun y hy ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2.trans_le (min_le_right b (x + ε))],
      by linarith [(le_max_right a (x - ε)).trans_lt hy.1]⟩
  have hne_zero_meas : volume.restrict (Set.Ioo lo hi) ≠ 0 := by
    intro h0
    have hvol : volume (Set.Ioo lo hi) = 0 := by
      have := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
      simpa [Measure.restrict_apply_univ] using this
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have : NeZero (volume.restrict (Set.Ioo lo hi)) := ⟨hne_zero_meas⟩
  have hae_lohi : (fun y ↦ (g y) ^ 2) =ᵐ[volume.restrict (Set.Ioo lo hi)] 0 :=
    hae_ioo.filter_mono (ae_mono (Measure.restrict_mono hsub_ioo le_rfl))
  obtain ⟨y, hy0, hy_mem⟩ := (hae_lohi.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hy_pos : 0 < (g y) ^ 2 := hpos_ball y hy_mem
  have hy0' : (g y) ^ 2 = 0 := by simpa using hy0
  linarith

/-- Characterization of the vanishing `m = 3` roughness penalty (`silverman_estimation_1982`,
`index.tex:910-917`) under local `C^3` regularity on `(a, b)` and continuity on `[a, b]`. -/
theorem integral_sq_iteratedDeriv_three_eq_zero_iff_on {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu_diff : ContDiffOn ℝ 3 u (Set.Ioo a b))
    (hu_int : IntervalIntegrable (fun x ↦ (iteratedDeriv 3 u x) ^ 2) volume a b) :
    ∫ x in a..b, (iteratedDeriv 3 u x) ^ 2 = 0 ↔
      ∃ c₀ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc a b, u x = c₀ + c₁ * x + c₂ * x ^ 2 := by
  constructor
  · intro hz
    have h3_cont : ContinuousOn (iteratedDeriv 3 u) (Set.Ioo a b) := by
      have hcw := hu_diff.continuousOn_iteratedDerivWithin (m := 3) le_rfl isOpen_Ioo.uniqueDiffOn
      exact hcw.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
    have h3_zero : ∀ x ∈ Set.Ioo a b, iteratedDeriv 3 u x = 0 :=
      eq_zero_on_Ioo_of_integral_sq_eq_zero hab h3_cont hu_int hz
    have h2_diff : DifferentiableOn ℝ (iteratedDeriv 2 u) (Set.Ioo a b) := by
      have hdw := hu_diff.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
        isOpen_Ioo.uniqueDiffOn
      exact hdw.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
    have h2_deriv : Set.EqOn (deriv (iteratedDeriv 2 u)) 0 (Set.Ioo a b) := fun x hx ↦ by
      rw [← iteratedDeriv_succ]
      exact h3_zero x hx
    obtain ⟨a₂, ha₂⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo h2_diff h2_deriv
    have h1_diff : DifferentiableOn ℝ (iteratedDeriv 1 u) (Set.Ioo a b) := by
      have hdw := hu_diff.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        isOpen_Ioo.uniqueDiffOn
      exact hdw.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
    let v₁ : ℝ → ℝ := fun x ↦ iteratedDeriv 1 u x - a₂ * x
    have hv₁_diff : DifferentiableOn ℝ v₁ (Set.Ioo a b) :=
      h1_diff.sub (differentiable_const a₂ |>.mul differentiable_id |>.differentiableOn)
    have hv₁_deriv : Set.EqOn (deriv v₁) 0 (Set.Ioo a b) := fun x hx ↦ by
      have hd1 : DifferentiableAt ℝ (iteratedDeriv 1 u) x :=
        h1_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)
      have hd2 : DifferentiableAt ℝ (fun y : ℝ ↦ a₂ * y) x :=
        (differentiable_const a₂).mul differentiable_id x
      have hlin : deriv (fun y : ℝ ↦ a₂ * y) x = a₂ := by
        simp
      change deriv (iteratedDeriv 1 u - fun y ↦ a₂ * y) x = 0
      rw [deriv_sub hd1 hd2, hlin, ← iteratedDeriv_succ, ha₂ x hx, sub_self]
    obtain ⟨a₁, ha₁⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hv₁_diff hv₁_deriv
    have h0_diff : DifferentiableOn ℝ u (Set.Ioo a b) := by
      have hdw := hu_diff.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num)
        isOpen_Ioo.uniqueDiffOn
      simpa using hdw
    let v₀ : ℝ → ℝ := fun x ↦ u x - (a₁ * x + (a₂ / 2) * x ^ 2)
    have hv₀_diff : DifferentiableOn ℝ v₀ (Set.Ioo a b) :=
      h0_diff.sub (((differentiable_const a₁).mul differentiable_id).add
        ((differentiable_const (a₂ / 2)).mul (differentiable_id.pow 2)) |>.differentiableOn)
    have hv₀_deriv : Set.EqOn (deriv v₀) 0 (Set.Ioo a b) := fun x hx ↦ by
      have hd0 : DifferentiableAt ℝ u x := h0_diff.differentiableAt (isOpen_Ioo.mem_nhds hx)
      have hq : HasDerivAt (fun y : ℝ ↦ a₁ * y + (a₂ / 2) * y ^ 2) (a₁ + a₂ * x) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ a₁ * y) a₁ x := by
          simpa using (hasDerivAt_id x).const_mul a₁
        have h2 : HasDerivAt (fun y : ℝ ↦ (a₂ / 2) * y ^ 2) (a₂ * x) x := by
          convert ((hasDerivAt_pow 2 x).const_mul (a₂ / 2)) using 1
          ring
        exact h1.add h2
      change deriv (u - fun y ↦ a₁ * y + (a₂ / 2) * y ^ 2) x = 0
      rw [deriv_sub hd0 hq.differentiableAt, hq.deriv]
      have hderiv_u : deriv u x = a₁ + a₂ * x := by
        rw [← iteratedDeriv_one]
        have hsub := ha₁ x hx
        dsimp only [v₁] at hsub
        linarith
      rw [hderiv_u, sub_self]
    obtain ⟨c₀, hc₀⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hv₀_diff hv₀_deriv
    refine ⟨c₀, a₁, a₂ / 2, ?_⟩
    have h_ioo : Set.EqOn u (fun x ↦ c₀ + a₁ * x + (a₂ / 2) * x ^ 2) (Set.Ioo a b) :=
      fun x hx ↦ by
        have hsub := hc₀ x hx
        dsimp only [v₀] at hsub
        linarith
    have hpoly_cont : ContinuousOn (fun x ↦ c₀ + a₁ * x + (a₂ / 2) * x ^ 2) (Set.Icc a b) :=
      by fun_prop
    have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
    exact h_ioo.of_subset_closure hu_cont hpoly_cont (Set.Ioo_subset_Icc_self) hcl
  · rintro ⟨c₀, c₁, c₂, hu_poly⟩
    have h_ioo : ∀ x ∈ Set.Ioo a b, iteratedDeriv 3 u x = 0 := fun x hx ↦ by
      have hev : u =ᶠ[𝓝 x] fun y ↦ c₀ + c₁ * y + c₂ * y ^ 2 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          hu_poly y (Set.Ioo_subset_Icc_self hy)
      rw [hev.iteratedDeriv_eq 3]
      have hd1 : deriv (fun y : ℝ ↦ c₀ + c₁ * y + c₂ * y ^ 2) = fun y ↦ c₁ + 2 * c₂ * y := by
        ext y
        have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) c₁ y := by
          simpa using ((hasDerivAt_id y).const_mul c₁).const_add c₀
        have h2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) (2 * c₂ * y) y := by
          convert ((hasDerivAt_pow 2 y).const_mul c₂) using 1
          ring
        exact (h1.add h2).deriv
      have hd2 : deriv (fun y : ℝ ↦ c₁ + 2 * c₂ * y) = fun _ ↦ 2 * c₂ := by
        ext y
        simp
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
      simp
    have hae_ioo : (fun x ↦ (iteratedDeriv 3 u x) ^ 2) =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [h_ioo x hx]
    have hae_ioc : (fun x ↦ (iteratedDeriv 3 u x) ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [intervalIntegral.integral_of_le hab.le, integral_congr_ae hae_ioc]
    simp

/-- **Vanishing of `m = 3` roughness penalty (`silverman_estimation_1982`, `index.tex:910-917`)**:
for any `C^3` function `u : ℝ → ℝ` on `[a, b]` (`a < b`),
`∫ x in a..b, (u''' x) ^ 2 = 0 ↔ ∃ c₀ c₁ c₂, ∀ x ∈ [a, b], u x = c₀ + c₁ * x + c₂ * x ^ 2`. -/
theorem integral_sq_iteratedDeriv_three_eq_zero_iff {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) :
    ∫ x in a..b, (iteratedDeriv 3 u x) ^ 2 = 0 ↔
      ∃ c₀ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc a b, u x = c₀ + c₁ * x + c₂ * x ^ 2 :=
  integral_sq_iteratedDeriv_three_eq_zero_iff_on hab hu.continuous.continuousOn hu.contDiffOn
    (((hu.continuous_iteratedDeriv (m := 3) (by norm_num)).pow 2).intervalIntegrable a b)

/-- Every monomial `t ↦ t ^ n` belongs to `L^2` over `(a, b)` (`lebesgueIoo a b`). -/
theorem memLp_monomial_lebesgueIoo (a b : ℝ) (n : ℕ) :
    MemLp (fun t : ℝ ↦ t ^ n) 2 (lebesgueIoo a b) := by
  refine MemLp.of_bound ((continuous_pow n).measurable.aestronglyMeasurable)
    ((max |a| |b|) ^ n) ?_
  rw [lebesgueIoo_def, ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg t) ?_ n
  exact abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, ht.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩

/-- Projection into `BayesSpace (lebesgueIoo a b)` of the monomial `t ↦ t ^ n`. -/
noncomputable def quadraticLogElem (a b : ℝ) (n : ℕ) : BayesSpace (lebesgueIoo a b) :=
  (bayesClrIsometry (lebesgueIoo a b)).symm
    ((zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto
      ((memLp_monomial_lebesgueIoo a b n).toLp (fun t ↦ t ^ n)))

theorem quadraticLogElem_def (a b : ℝ) (n : ℕ) :
    quadraticLogElem a b n =
      (bayesClrIsometry (lebesgueIoo a b)).symm
        ((zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto
          ((memLp_monomial_lebesgueIoo a b n).toLp (fun t ↦ t ^ n))) := (rfl)

/-- Constant monomial `t ↦ t ^ 0 = 1` projects to `0` in `BayesSpace (lebesgueIoo a b)`. -/
theorem quadraticLogElem_zero (a b : ℝ) : quadraticLogElem a b 0 = 0 := by
  rw [quadraticLogElem_def]
  have h0 : (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto
      ((memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0)) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, zeroMeanL2_eq_orthogonal_span_one]
    have h_eq : (memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0) =
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (lebesgueIoo a b) Set.univ) 1 := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 0),
        constLp_coeFn a b 1] with t ht h1
      have hc : (constLp a b 1 : ℝ → ℝ) t =
          (indicatorConstLp 2 MeasurableSet.univ
            (measure_ne_top (lebesgueIoo a b) Set.univ) (1 : ℝ) : ℝ → ℝ) t := rfl
      rw [ht, ← hc, h1, pow_zero]
    rw [h_eq]
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span rfl)
  rw [h0, map_zero]

/-- **Quadratic-log exponential family subspace** in `BayesSpace (lebesgueIoo a b)`
(`silverman_estimation_1982`, `index.tex:913-917`): spanned by the normalized `clr⁻¹` images of
`t ↦ t` and `t ↦ t ^ 2`. Normalization eliminates the constant term `c₀`, reducing the
3-parameter family `exp(c₀ + c₁ t + c₂ t²)` to dimension 2. -/
noncomputable def quadraticLogSubspace (a b : ℝ) :
    Submodule ℝ (BayesSpace (lebesgueIoo a b)) :=
  Submodule.span ℝ {quadraticLogElem a b 1, quadraticLogElem a b 2}

theorem quadraticLogSubspace_def (a b : ℝ) :
    quadraticLogSubspace a b =
      Submodule.span ℝ {quadraticLogElem a b 1, quadraticLogElem a b 2} := (rfl)

theorem mem_quadraticLogSubspace_iff (a b : ℝ) (f : BayesSpace (lebesgueIoo a b)) :
    f ∈ quadraticLogSubspace a b ↔
      ∃ c₁ c₂ : ℝ, f = c₁ • quadraticLogElem a b 1 + c₂ • quadraticLogElem a b 2 := by
  rw [quadraticLogSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨c₁, c₂, h⟩ ↦ ⟨c₁, c₂, h.symm⟩, fun ⟨c₁, c₂, h⟩ ↦ ⟨c₁, c₂, h.symm⟩⟩

/-- Any quadratic-log function `t ↦ exp(c₀ + c₁ t + c₂ t ^ 2)` is square-log integrable on
`(a, b)` and defines an element of `quadraticLogSubspace a b` independent of `c₀`. -/
theorem exp_quadratic_mem_quadraticLogSubspace {a b : ℝ} (hab : a < b) (c₀ c₁ c₂ : ℝ) :
    HasSquareLogIntegrable (lebesgueIoo a b) (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)) ∧
      ∀ hmem : HasSquareLogIntegrable (lebesgueIoo a b)
          (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)),
        BayesSpace.mk (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)) hmem =
          c₁ • quadraticLogElem a b 1 + c₂ • quadraticLogElem a b 2 := by
  have h_lp : MemLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) 2 (lebesgueIoo a b) := by
    refine (((memLp_const c₀).add ((memLp_monomial_lebesgueIoo a b 1).const_mul c₁)).add
      ((memLp_monomial_lebesgueIoo a b 2).const_mul c₂)).ae_eq (Filter.Eventually.of_forall ?_)
    intro t
    simp [pow_one]
  have hsq : HasSquareLogIntegrable (lebesgueIoo a b)
      (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)) :=
    hasSquareLogIntegrable_exp h_lp
  refine ⟨hsq, fun hmem ↦ ?_⟩
  apply (bayesClrIsometry (lebesgueIoo a b)).injective
  rw [map_add, map_smul, map_smul, quadraticLogElem_def, quadraticLogElem_def,
    (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply,
    (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply,
    bayesClrIsometry_apply, bayesClrEquiv_mk]
  have h_log_lp : h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) =
      c₀ • (memLp_monomial_lebesgueIoo a b 0).toLp (fun t ↦ t ^ 0) +
      c₁ • (memLp_monomial_lebesgueIoo a b 1).toLp (fun t ↦ t ^ 1) +
      c₂ • (memLp_monomial_lebesgueIoo a b 2).toLp (fun t ↦ t ^ 2) := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp h_lp,
      Lp.coeFn_add (c₀ • (memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0) +
        c₁ • (memLp_monomial_lebesgueIoo a b 1).toLp (fun t : ℝ ↦ t ^ 1))
        (c₂ • (memLp_monomial_lebesgueIoo a b 2).toLp (fun t : ℝ ↦ t ^ 2)),
      Lp.coeFn_add (c₀ • (memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0))
        (c₁ • (memLp_monomial_lebesgueIoo a b 1).toLp (fun t : ℝ ↦ t ^ 1)),
      Lp.coeFn_smul c₀ ((memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0)),
      Lp.coeFn_smul c₁ ((memLp_monomial_lebesgueIoo a b 1).toLp (fun t : ℝ ↦ t ^ 1)),
      Lp.coeFn_smul c₂ ((memLp_monomial_lebesgueIoo a b 2).toLp (fun t : ℝ ↦ t ^ 2)),
      MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 0),
      MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 1),
      MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 2)] with
      t ht ha2 ha1 hs0 hs1 hs2 h0 h1 h2
    rw [ht, ha2, Pi.add_apply, ha1, Pi.add_apply, hs0, hs1, hs2,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h0, h1, h2, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, pow_zero, pow_one, mul_one]
  have h_clr_proj : bayesClr (lebesgueIoo a b) (fun t ↦ Real.exp (c₀ + c₁ * t + c₂ * t ^ 2)) =
      (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto
        (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2)) := by
    refine Subtype.ext (Lp.ext ?_)
    have hsp := starProjection_zeroMeanL2_lebesgueIoo_apply hab
      (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2))
    rw [Submodule.coe_orthogonalProjectionOnto_apply, hsp]
    have hint_eq : ∫ x in Set.Ioo a b,
        (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) : ℝ → ℝ) x =
        ∫ x in Set.Ioo a b, (c₀ + c₁ * x + c₂ * x ^ 2) := by
      rw [← lebesgueIoo_def]
      exact integral_congr_ae (MemLp.coeFn_toLp h_lp)
    filter_upwards [bayesClr_apply_ae (lebesgueIoo a b) hmem,
      Lp.coeFn_sub (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2))
        (((b - a)⁻¹ * ∫ x in Set.Ioo a b,
          (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) : ℝ → ℝ) x) • constLp a b 1),
      MemLp.coeFn_toLp h_lp,
      Lp.coeFn_smul ((b - a)⁻¹ * ∫ x in Set.Ioo a b,
        (h_lp.toLp (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) : ℝ → ℝ) x) (constLp a b 1),
      constLp_coeFn a b 1] with t hclr hsub ht hsm hc1
    rw [hclr, bayesClrFun_lebesgueIoo hab.le, Real.log_exp, hsub, Pi.sub_apply, ht, hsm,
      Pi.smul_apply, hc1, smul_eq_mul, mul_one, hint_eq]
    simp_rw [Real.log_exp]
  have h0_proj : (zeroMeanL2 (lebesgueIoo a b)).orthogonalProjectionOnto
      ((memLp_monomial_lebesgueIoo a b 0).toLp (fun t : ℝ ↦ t ^ 0)) = 0 := by
    have hq0 := congrArg (bayesClrIsometry (lebesgueIoo a b)) (quadraticLogElem_zero a b)
    rw [quadraticLogElem_def, (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply,
      map_zero] at hq0
    exact hq0
  rw [h_clr_proj, h_log_lp, map_add, map_add, map_smul, map_smul, map_smul, h0_proj, smul_zero,
    zero_add]

private lemma polynomial_eq_zero_of_ae_eq_zero_on_Ioo' {a b : ℝ} (hab : a < b)
    (P : Polynomial ℝ) (hP : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), P.eval x = 0) :
    P = 0 := by
  by_contra hne
  have hsub : Set.Ioo a b ⊆ (P.roots.toFinset : Set ℝ) ∪ ({x | P.eval x ≠ 0} ∩ Set.Ioo a b) :=
    fun x hx ↦ by
      by_cases h0 : P.eval x = 0
      · exact Or.inl (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hne).mpr h0)))
      · exact Or.inr ⟨h0, hx⟩
  have hmeas_ne : MeasurableSet {x : ℝ | P.eval x ≠ 0} :=
    P.continuous.measurable (measurableSet_singleton 0).compl
  have hnull_ne : volume ({x : ℝ | P.eval x ≠ 0} ∩ Set.Ioo a b) = 0 := by
    rw [← Measure.restrict_apply hmeas_ne]
    exact ae_iff.mp hP
  have hnull_Ioo : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (measure_union_null
      (P.roots.toFinset.finite_toSet.measure_zero volume) hnull_ne)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull_Ioo
  linarith

/-- Linear independence of `quadraticLogElem a b 1` and `quadraticLogElem a b 2` when `a < b`. -/
theorem linearIndependent_quadraticLogElem {a b : ℝ} (hab : a < b) :
    LinearIndependent ℝ ![quadraticLogElem a b 1, quadraticLogElem a b 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_coe :
      (bayesClrIsometry (lebesgueIoo a b)
        (c 0 • quadraticLogElem a b 1 + c 1 • quadraticLogElem a b 2) :
          Lp ℝ 2 (lebesgueIoo a b)) = 0 := by
    have hsum : ∑ i : Fin 2, c i • ![quadraticLogElem a b 1, quadraticLogElem a b 2] i =
        c 0 • quadraticLogElem a b 1 + c 1 • quadraticLogElem a b 2 := by
      rw [Fin.sum_univ_two]
      rfl
    rw [← hsum, hc, map_zero, Submodule.coe_zero]
  rw [map_add, map_smul, map_smul, quadraticLogElem_def, quadraticLogElem_def,
    (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply,
    (bayesClrIsometry (lebesgueIoo a b)).apply_symm_apply,
    ← map_smul, ← map_smul, ← map_add] at hc_coe
  set f : Lp ℝ 2 (lebesgueIoo a b) :=
    c 0 • (memLp_monomial_lebesgueIoo a b 1).toLp (fun t ↦ t ^ 1) +
      c 1 • (memLp_monomial_lebesgueIoo a b 2).toLp (fun t ↦ t ^ 2)
  rw [Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_zeroMeanL2_lebesgueIoo_apply hab f] at hc_coe
  set m₀ : ℝ := (b - a)⁻¹ * ∫ x in Set.Ioo a b, (f : ℝ → ℝ) x
  let P : Polynomial ℝ :=
    Polynomial.C (-m₀) + Polynomial.C (c 0) * Polynomial.X +
      Polynomial.C (c 1) * Polynomial.X ^ 2
  have hae_P : ∀ᵐ x ∂lebesgueIoo a b, P.eval x = 0 := by
    have hsub_ae : ((f - m₀ • constLp a b 1 : Lp ℝ 2 (lebesgueIoo a b)) : ℝ → ℝ) =ᵐ[
        lebesgueIoo a b] 0 := by
      rw [hc_coe]
      exact Lp.coeFn_zero ℝ 2 (lebesgueIoo a b)
    filter_upwards [hsub_ae, Lp.coeFn_sub f (m₀ • constLp a b 1),
      Lp.coeFn_add (c 0 • (memLp_monomial_lebesgueIoo a b 1).toLp (fun t : ℝ ↦ t ^ 1))
        (c 1 • (memLp_monomial_lebesgueIoo a b 2).toLp (fun t : ℝ ↦ t ^ 2)),
      Lp.coeFn_smul (c 0) ((memLp_monomial_lebesgueIoo a b 1).toLp (fun t : ℝ ↦ t ^ 1)),
      Lp.coeFn_smul (c 1) ((memLp_monomial_lebesgueIoo a b 2).toLp (fun t : ℝ ↦ t ^ 2)),
      MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 1),
      MemLp.coeFn_toLp (memLp_monomial_lebesgueIoo a b 2),
      Lp.coeFn_smul m₀ (constLp a b 1), constLp_coeFn a b 1] with
      x hx hsub hadd hs0 hs1 hm1 hm2 hsm hc1
    rw [hsub, Pi.zero_apply] at hx
    have hf_x : (f : ℝ → ℝ) x = c 0 * x + c 1 * x ^ 2 := by
      dsimp only [f]
      rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hm1, hm2,
        smul_eq_mul, smul_eq_mul, pow_one]
    have hP_x : P.eval x = c 0 * x + c 1 * x ^ 2 - m₀ := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rw [hP_x, ← hf_x]
    rw [Pi.sub_apply, hsm, Pi.smul_apply, hc1, smul_eq_mul, mul_one] at hx
    exact hx
  have hP0 : P = 0 :=
    polynomial_eq_zero_of_ae_eq_zero_on_Ioo' hab P (lebesgueIoo_def a b ▸ hae_P)
  have hc0 : c 0 = 0 := by
    have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff 1) hP0
    simpa [P] using hcoeff
  have hc1 : c 1 = 0 := by
    have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff 2) hP0
    simpa [P] using hcoeff
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Dimension of the quadratic-log exponential family in `BayesSpace (lebesgueIoo a b)`**:
`Module.finrank ℝ (quadraticLogSubspace a b) = 2` whenever `a < b`. -/
theorem finrank_quadraticLogSubspace {a b : ℝ} (hab : a < b) :
    Module.finrank ℝ (quadraticLogSubspace a b) = 2 := by
  have hspan : quadraticLogSubspace a b =
      Submodule.span ℝ (Set.range ![quadraticLogElem a b 1, quadraticLogElem a b 2]) := by
    rw [quadraticLogSubspace_def]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  let B : Module.Basis (Fin 2) ℝ (quadraticLogSubspace a b) :=
    (Module.Basis.span (linearIndependent_quadraticLogElem hab)).map
      (LinearEquiv.ofEq _ _ hspan.symm)
  have := B.finiteDimensional_of_finite
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

end PenaltyCharacterization

end MPLPreprocessing

/-! ### 3. Distributional ICS in `C_d^{Δγ}` vs `Z_d^{Δγ}` vs `ℝ^{k+d}` (`\label{sec-icsdens}`,
`index.tex:934-969`) -/

section DistributionalICS

section GramAndCoordIdentities

/-- The CB-spline basis of `\mathcal{C}_d^{\Delta\gamma}(a,b)` and the ZB-spline basis of
`\mathcal{Z}_d^{\Delta\gamma}(a,b)` have the exact same Gram matrix (`G_C = G_Z`). -/
theorem basisGram_cbSplineBasis_eq_zbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) :
    basisGram (cbSplineBasis hk) = basisGram (zbSplineBasis hk) := by
  ext i j
  rw [basisGram_apply, basisGram_apply, cbSplineBasis_def, Module.Basis.map_apply,
    Module.Basis.map_apply]
  exact (cbToZbIsometry hk).symm.inner_map_map _ _

/-- Explicit `L^2(a, b)` integral formula for the entries of the ZB-spline Gram matrix
`basisGram (zbSplineBasis hk)`. -/
theorem basisGram_zbSplineBasis_apply {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (i j : Fin (zbDim d m)) :
    basisGram (zbSplineBasis hk) i j =
      ∫ t in a..b, zbSplineFun k d i.val t * zbSplineFun k d j.val t := by
  rw [basisGram_apply]
  change ⟪((zbSplineBasis hk i : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b)),
    ((zbSplineBasis hk j : zbSplineSubspace hk) : zeroMeanL2 (lebesgueIoo a b))⟫_ℝ = _
  rw [zbSplineBasis_apply_coe, zbSplineBasis_apply_coe]
  change ⟪(zbSplineL2 hk i : Lp ℝ 2 (lebesgueIoo a b)),
    (zbSplineL2 hk j : Lp ℝ 2 (lebesgueIoo a b))⟫_ℝ = _
  rw [L2.inner_def, ← integral_lebesgueIoo_eq_intervalIntegral' hk.lt_endpoints.le]
  refine integral_congr_ae ?_
  filter_upwards [zbSplineL2_apply_ae hk i, zbSplineL2_apply_ae hk j] with t hi hj
  rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coordinate vector equality `[g]_C = [clr g]_Z` in `EuclideanSpace ℝ (Fin (zbDim d m))`. -/
theorem coordVec_cbSplineBasis_eq_zbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (g : cbSplineSubspace hk) :
    coordVec (cbSplineBasis hk) g = coordVec (zbSplineBasis hk) (cbToZbIsometry hk g) := by
  ext j
  rw [coordVec_apply, coordVec_apply, repr_cbSpline_eq_repr_zbSpline hk g j]

/-- Coordinate basis equality `[H]_C = [clr(H)]_Z` in `EuclideanSpace ℝ (Fin (zbDim d m))`. -/
theorem coordBasis_cbSplineBasis_eq_zbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) :
    coordBasis (cbSplineBasis hk) H =
      coordBasis (zbSplineBasis hk) (H.map (cbToZbIsometry hk).toLinearEquiv) := by
  ext j i
  rw [coordBasis_apply, coordBasis_apply, Module.Basis.map_apply,
    coordVec_cbSplineBasis_eq_zbSplineBasis]
  rfl

/-- Coordinate matrix equality `[H]_C = [clr(H)]_Z`. -/
theorem basisCoordMatrix_cbSplineBasis_eq_zbSplineBasis {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) :
    basisCoordMatrix (cbSplineBasis hk) H =
      basisCoordMatrix (zbSplineBasis hk) (H.map (cbToZbIsometry hk).toLinearEquiv) := by
  rw [← basisMatrix_coordBasis, ← basisMatrix_coordBasis,
    coordBasis_cbSplineBasis_eq_zbSplineBasis]

end GramAndCoordIdentities

section Equivalences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Distributional ICS equivalence between `C_d^{Δγ}` and `Z_d^{Δγ}` (`\label{sec-icsdens}`,
`index.tex:949-964`)**: `(H, Λ)` solves `ICS(f, Cov_{w₁}, Cov_{w₂})` in `cbSplineSubspace hk`
if and only if `(clr(H), Λ)` solves `ICS(clr(f), Cov_{w₁}, Cov_{w₂})` in `zbSplineSubspace hk`. -/
theorem ics_cbSpline_iff_zbSpline {P : Measure Ω} [IsFiniteMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} {f : Ω → cbSplineSubspace hk}
    (hf : f ∈ weightedCovDomain P (cbSplineSubspace hk) w₁ ∩
      weightedCovDomain P (cbSplineSubspace hk) w₂)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) (Λ : Fin (zbDim d m) → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ cbToZbIsometry hk (f ω)) (H.map (cbToZbIsometry hk).toLinearEquiv) Λ :=
  (cor_isometry_covw (cbToZbIsometry hk) hf).2 H Λ

/-- **Four-way distributional ICS equivalence (`\label{sec-icsdens}`, `index.tex:943-969`)**:
connects coordinate-free ICS in `C_d^{Δγ}(a, b)`, `clr`-transported ICS in `Z_d^{Δγ}(a, b)`,
multivariate ICS on `G_C [f]_C` in `ℝ^{k+d}`, and multivariate ICS on `G_Z [clr f]_Z` in
`ℝ^{k+d}`. -/
theorem ics_cbSpline_coord_equiv {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {f : Ω → cbSplineSubspace hk}
    (hf : f ∈ weightedCovDomain P (cbSplineSubspace hk) w₁ ∩
      weightedCovDomain P (cbSplineSubspace hk) w₂)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) (Λ : Fin (zbDim d m) → ℝ) :
    [ IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ cbToZbIsometry hk (f ω)) (H.map (cbToZbIsometry hk).toLinearEquiv) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (cbSplineBasis hk)).toEuclideanLin
          (coordVec (cbSplineBasis hk) (f ω)))
        (coordBasis (cbSplineBasis hk) H) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
          (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))
        (coordBasis (zbSplineBasis hk) (H.map (cbToZbIsometry hk).toLinearEquiv)) Λ ].TFAE := by
  have h12 : IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ cbToZbIsometry hk (f ω)) (H.map (cbToZbIsometry hk).toLinearEquiv) Λ :=
    ics_cbSpline_iff_zbSpline hk hf H Λ
  have h13 : IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (cbSplineBasis hk)).toEuclideanLin
          (coordVec (cbSplineBasis hk) (f ω)))
        (coordBasis (cbSplineBasis hk) H) Λ :=
    cor_coord_one_iff_three (cbSplineBasis hk) hw₁ hw₂ hf H Λ
  have h34 :
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (cbSplineBasis hk)).toEuclideanLin
          (coordVec (cbSplineBasis hk) (f ω)))
        (coordBasis (cbSplineBasis hk) H) Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
          (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))
        (coordBasis (zbSplineBasis hk) (H.map (cbToZbIsometry hk).toLinearEquiv)) Λ := by
    have hvec :
        (fun ω ↦ (basisGram (cbSplineBasis hk)).toEuclideanLin
          (coordVec (cbSplineBasis hk) (f ω))) =
        fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
          (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))) := by
      funext ω
      rw [basisGram_cbSplineBasis_eq_zbSplineBasis, coordVec_cbSplineBasis_eq_zbSplineBasis]
    rw [hvec, coordBasis_cbSplineBasis_eq_zbSplineBasis]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Direct equivalence between distributional ICS in `\mathcal{C}_d^{\Delta\gamma}(a,b)` and
multivariate ICS on `G_Z [clr(f)]_Z` in `ℝ^{k+d}` (`index.tex:966-969`). -/
theorem ics_cbSpline_iff_coord_zbSpline {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {f : Ω → cbSplineSubspace hk}
    (hf : f ∈ weightedCovDomain P (cbSplineSubspace hk) w₁ ∩
      weightedCovDomain P (cbSplineSubspace hk) w₂)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) (Λ : Fin (zbDim d m) → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
          (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))
        (coordBasis (zbSplineBasis hk) (H.map (cbToZbIsometry hk).toLinearEquiv)) Λ :=
  (ics_cbSpline_coord_equiv hk hw₁ hw₂ hf H Λ).out 1 4

/-- Matrix characterization of distributional ICS in `\mathcal{C}_d^{\Delta\gamma}(a,b)` via
the ZB-spline coordinates `[clr(f)]_Z` and Gram matrix `G_Z = G_C`. -/
theorem ics_cbSpline_iff_matrix {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ} (hk : BSpline.IsSimpleOpenKnot k d m a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {f : Ω → cbSplineSubspace hk}
    (hf : f ∈ weightedCovDomain P (cbSplineSubspace hk) w₁ ∩
      weightedCovDomain P (cbSplineSubspace hk) w₂)
    (H : Module.Basis (Fin (zbDim d m)) ℝ (cbSplineSubspace hk)) (Λ : Fin (zbDim d m) → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) f H Λ ↔
      Antitone Λ ∧
      (basisCoordMatrix (cbSplineBasis hk) H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₁
          (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
            (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))) *
        basisCoordMatrix (cbSplineBasis hk) H = 1 ∧
      (basisCoordMatrix (cbSplineBasis hk) H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₂
          (fun ω ↦ (basisGram (zbSplineBasis hk)).toEuclideanLin
            (coordVec (zbSplineBasis hk) (cbToZbIsometry hk (f ω))))) *
        basisCoordMatrix (cbSplineBasis hk) H = Matrix.diagonal Λ := by
  rw [ics_cbSpline_iff_coord_zbSpline hk hw₁ hw₂ hf H Λ, isICSSolution_euclidean_iff_matrix,
    basisMatrix_coordBasis, ← basisCoordMatrix_cbSplineBasis_eq_zbSplineBasis]

end Equivalences

end DistributionalICS

end Papers.arxiv_2505_19403
