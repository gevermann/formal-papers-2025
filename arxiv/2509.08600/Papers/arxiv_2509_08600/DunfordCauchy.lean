module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Contour.Cycle.Residue

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dunford–Cauchy Integral and Residue Calculus for Matrix Exponentials

This module formalizes the general operator-theoretic and complex-analytic framework of
Alexander Tsirulev's *Computation of operator exponentials using the Dunford-Cauchy integral*
(Sections 2, 3, and 5), over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for
finite complex matrices `M : Matrix ι ι ℂ` with the `L²` operator norm
(`Matrix.Norms.L2Operator`).

## Main results

1. **Spectrum and resolvent singularities (Section 2):**
   `resolvent_eq_smul_one_sub_inv`, `resolvent_eq_det_inv_smul_adjugate`,
   `resolvent_eq_charpoly_inv_smul_adjugate`, `mem_spectrum_iff_det_eq_zero`,
   `spectrumFinset`, `card_spectrumFinset_le`, `isHermitian_spectrum_im_eq_zero`,
   `analyticOnNhd_resolvent`, `meromorphicOn_resolvent`,
   `tendsto_norm_resolvent_atTop_of_mem_spectrum`, `meromorphicOrderAt_resolvent_lt_zero_iff`,
   `analyticAt_resolvent_iff_notMem_spectrum`.
2. **Exponential, holomorphic calculus, and Dunford–Cauchy integral (Sections 2 and 5):**
   `exp_smul_eq_analyticCalc`, `exp_neg_smul_eq_analyticCalc`, `exp_smul_eq_holoCalc`,
   `exp_neg_smul_eq_holoCalc`, `exp_add_smul_one`, `exp_neg_I_mul_mem_unitaryGroup`,
   `isHermitian_exp_neg_smul`, `holoCalc_eq_cycleIntegral`, `holoCalc_eq_circleIntegral`,
   `exp_neg_smul_eq_cycleIntegral`, `exp_neg_smul_eq_circleIntegral`,
   `exp_neg_smul_apply_eq_circleIntegral`, `trace_exp_neg_smul_eq_circleIntegral`.
3. **Matrix residue calculus and basis expansions (Section 3):**
   `clm_map_residue`, `linearMap_map_residue`, `residue_matrix_apply`, `residue_matrix_trace`,
   `cycleIntegral_matrix_eq_smul_sum_residue`, `circleIntegral_matrix_eq_smul_sum_residue`,
   `holoCalc_eq_sum_residue_spectrum`, `exp_neg_smul_eq_sum_residue_spectrum`,
   `sum_residue_basis_expansion`, `holoCalc_eq_sum_residue_basis`,
   `exp_neg_smul_eq_sum_residue_basis`, `exp_neg_smul_eq_sum_residue_biorthogonal`,
   `trace_exp_neg_smul_of_traceless_basis`.
4. **Simple-pole calculus and Hermitian spectral theory (Sections 2–4):**
   `sum_residue_subset_of_meromorphicOrderAt_nonneg`, `sum_residue_subset_of_analyticAt`,
   `residue_mul_eq_mul_of_tendsto_sub_mul`, `residue_mul_div_of_zero_deriv_ne_zero`,
   `pointRieszProjection_toEuclideanCLM_isHermitian_apply`,
   `isSimpleSpectralPole_toEuclideanCLM_of_isHermitian`,
   `meromorphicOrderAt_resolvent_of_isHermitian`,
   `holoCalc_isHermitian_eq_sum_pointRieszProjection`,
   `exp_neg_smul_isHermitian_eq_eigenbasis`, `trace_exp_neg_smul_isHermitian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08600

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Polynomial

section InternalHelpers

private noncomputable def toEuclideanCLMSymmCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℂ] Matrix ι ι ℂ :=
  ⟨(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap,
    Matrix.continuous_toEuclideanCLM_symm⟩

private lemma toEuclideanCLMSymmCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    toEuclideanCLMSymmCLM ι A = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm A :=
  rfl

private noncomputable def toEuclideanCLMCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  ⟨(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap,
    Matrix.continuous_toEuclideanCLM⟩

private lemma toEuclideanCLMCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    toEuclideanCLMCLM ι M = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M :=
  rfl

private noncomputable def matrixEntryCLM (ι : Type*) [Fintype ι] (i j : ι) :
    Matrix ι ι ℂ →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

private lemma matrixEntryCLM_apply {ι : Type*} [Fintype ι] (i j : ι) (M : Matrix ι ι ℂ) :
    matrixEntryCLM ι i j M = M i j :=
  rfl

private noncomputable def matrixTraceCLM (ι : Type*) [Fintype ι] :
    Matrix ι ι ℂ →L[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap

private lemma matrixTraceCLM_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    matrixTraceCLM ι M = M.trace :=
  rfl

private lemma mem_resolventSet_iff_notMem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {z : ℂ} : z ∈ _root_.resolventSet ℂ M ↔ z ∉ spectrum ℂ M := by
  rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff]

private lemma spectrum_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) = spectrum ℂ M :=
  AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv M

private lemma eventually_resolventSet_nhdsNE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, z ∈ _root_.resolventSet ℂ M := by
  have hopen : IsOpen (spectrum ℂ M \ {s})ᶜ :=
    (M.finite_spectrum.subset Set.sdiff_subset).isClosed.isOpen_compl
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (fun h ↦ h.2 rfl)),
    self_mem_nhdsWithin] with z hz1 hz2
  exact mem_resolventSet_iff_notMem_spectrum.mpr fun hzS ↦ hz1 ⟨hzS, hz2⟩

private lemma norm_matrix_one_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

private lemma norm_le_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ M) : ‖z‖ ≤ ‖M‖ :=
  (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
    (mul_le_of_le_one_right (norm_nonneg M) norm_matrix_one_le_one)

private lemma analyticAt_exp_neg_mul (β z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-β * w)) z :=
  (Complex.differentiable_exp.comp ((differentiable_const (-β)).mul differentiable_id)).analyticAt
    z

end InternalHelpers

/-! ### 1. Spectrum and Resolvent Characterization -/

section SpectrumAndResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unconditional algebraic identity for the matrix resolvent `_root_.resolvent M z`. -/
theorem resolvent_eq_smul_one_sub_inv (M : Matrix ι ι ℂ) (z : ℂ) :
    _root_.resolvent M z = (z • (1 : Matrix ι ι ℂ) - M)⁻¹ := by
  rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one, Matrix.nonsing_inv_eq_ringInverse]

/-- Adjugate-determinant representation of the matrix resolvent for all `z : ℂ`. -/
theorem resolvent_eq_det_inv_smul_adjugate (M : Matrix ι ι ℂ) (z : ℂ) :
    _root_.resolvent M z =
      (z • (1 : Matrix ι ι ℂ) - M).det⁻¹ • (z • (1 : Matrix ι ι ℂ) - M).adjugate := by
  rw [resolvent_eq_smul_one_sub_inv, Matrix.inv_def, Ring.inverse_eq_inv]

/-- Characteristic-polynomial representation of the matrix resolvent for all `z : ℂ`. -/
theorem resolvent_eq_charpoly_inv_smul_adjugate (M : Matrix ι ι ℂ) (z : ℂ) :
    _root_.resolvent M z =
      (M.charpoly.eval z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M).adjugate := by
  have hsc : Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [resolvent_eq_det_inv_smul_adjugate, Matrix.eval_charpoly, hsc]

/-- A scalar `z : ℂ` lies in `spectrum ℂ M` iff `det (z • 1 - M) = 0`. -/
theorem mem_spectrum_iff_det_eq_zero (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ (z • (1 : Matrix ι ι ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- The finite set of eigenvalues (`spectrum ℂ M`), defined as `M.charpoly.roots.toFinset`. -/
def spectrumFinset (M : Matrix ι ι ℂ) : Finset ℂ :=
  M.charpoly.roots.toFinset

/-- Unfolding lemma for `spectrumFinset`. -/
theorem spectrumFinset_def (M : Matrix ι ι ℂ) :
    spectrumFinset M = M.charpoly.roots.toFinset := by
  rw [spectrumFinset]

/-- Membership in `spectrumFinset M` coincides with membership in `spectrum ℂ M`. -/
@[simp]
theorem mem_spectrumFinset_iff (M : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrumFinset M ↔ z ∈ spectrum ℂ M := by
  rw [spectrumFinset_def, Multiset.mem_toFinset, Polynomial.mem_roots M.charpoly_monic.ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- Coercion of `spectrumFinset M` to `Set ℂ` equals `spectrum ℂ M`. -/
@[simp]
theorem coe_spectrumFinset (M : Matrix ι ι ℂ) :
    (spectrumFinset M : Set ℂ) = spectrum ℂ M := by
  ext z; exact mem_spectrumFinset_iff M z

/-- The number of distinct eigenvalues of `M` is at most `Fintype.card ι`. -/
theorem card_spectrumFinset_le (M : Matrix ι ι ℂ) :
    (spectrumFinset M).card ≤ Fintype.card ι := by
  rw [spectrumFinset_def]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans_eq M.charpoly_natDegree_eq_dim)

/-- Every spectral point of a Hermitian matrix lies on the real axis. -/
theorem isHermitian_spectrum_im_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z ∈ spectrum ℂ H) : z.im = 0 := by
  rw [hH.spectrum_eq_image_range] at hz; rcases hz with ⟨r, _, rfl⟩; simp

/-- The resolvent set of `Matrix.toEuclideanCLM M` coincides with `_root_.resolventSet ℂ M`. -/
theorem resolventSet_toEuclideanCLM_eq (M : Matrix ι ι ℂ) :
    _root_.resolventSet ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) =
      _root_.resolventSet ℂ M := by
  ext z
  rw [_root_.spectrum.mem_resolventSet_iff, _root_.spectrum.mem_resolventSet_iff,
    ← _root_.spectrum.notMem_iff, ← _root_.spectrum.notMem_iff, spectrum_toEuclideanCLM]

/-- `Matrix.toEuclideanCLM` intertwines matrix resolvents with operator resolvents for all
`z : ℂ`. -/
theorem toEuclideanCLM_resolvent (M : Matrix ι ι ℂ) (z : ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent M z) =
      _root_.resolvent (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) z := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  rw [_root_.resolvent, _root_.resolvent, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← map_one e, ← map_smul, ← map_sub]
  by_cases hz : IsUnit (z • (1 : Matrix ι ι ℂ) - M)
  · exact IsUnit.map_ringInverse e.toRingEquiv.toMonoidHom hz
  · have hnot : ¬ IsUnit (e (z • (1 : Matrix ι ι ℂ) - M)) := fun hunit ↦ by
      have hback : IsUnit (e.symm (e (z • (1 : Matrix ι ι ℂ) - M))) :=
        hunit.map e.symm.toRingEquiv.toMonoidHom
      rw [StarAlgEquiv.symm_apply_apply] at hback
      exact hz hback
    rw [Ring.inverse_non_unit _ hz, Ring.inverse_non_unit _ hnot, map_zero]

/-- On `_root_.resolventSet ℂ M`, `Matrix.toEuclideanCLM (_root_.resolvent M z)` coincides with
the `LinearPMap` resolvent of `toEuclideanCLM M`. -/
theorem toEuclideanCLM_resolvent_eq_toPMap (M : Matrix ι ι ℂ) {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ M) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent M z) =
      ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M :
        EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).resolvent z := by
  rw [toEuclideanCLM_resolvent, ContinuousLinearMap.resolvent_toPMap_top]
  rwa [resolventSet_toEuclideanCLM_eq]

/-- The matrix resolvent `_root_.resolvent M` is analytic on `_root_.resolventSet ℂ M`. -/
theorem analyticOnNhd_resolvent (M : Matrix ι ι ℂ) :
    AnalyticOnNhd ℂ (_root_.resolvent M) (_root_.resolventSet ℂ M) := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hres_eq : _root_.resolventSet ℂ M = (spectrum ℂ M)ᶜ := by
    ext w; exact mem_resolventSet_iff_notMem_spectrum
  have hopen : IsOpen (_root_.resolventSet ℂ M) :=
    hres_eq ▸ (spectrum.isClosed (𝕜 := ℂ) M).isOpen_compl
  intro z hz
  have hzA : z ∈ A.resolventSet := by
    rw [T.mem_resolventSet_toPMap_top_iff, resolventSet_toEuclideanCLM_eq]; exact hz
  have han : AnalyticAt ℂ (fun w ↦ toEuclideanCLMSymmCLM ι (A.resolvent w)) z :=
    ((toEuclideanCLMSymmCLM ι).analyticAt _).comp (A.analyticOnNhd_resolvent z hzA)
  refine han.congr ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  rw [toEuclideanCLMSymmCLM_apply, ← toEuclideanCLM_resolvent_eq_toPMap M hw,
    StarAlgEquiv.symm_apply_apply]

/-- Every matrix entry `z ↦ _root_.resolvent M z i j` is analytic on `_root_.resolventSet ℂ M`. -/
theorem analyticOnNhd_resolvent_apply (M : Matrix ι ι ℂ) (i j : ι) :
    AnalyticOnNhd ℂ (fun z ↦ _root_.resolvent M z i j) (_root_.resolventSet ℂ M) :=
  fun z hz ↦ ((matrixEntryCLM ι i j).analyticAt _).comp (analyticOnNhd_resolvent M z hz)

private lemma differentiable_adjugate_smul_one_sub (M : Matrix ι ι ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M).adjugate) := by
  have hentry : ∀ a b : ι,
      Differentiable ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M).adjugate a b) := by
    intro a b
    have hdet : (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M).adjugate a b) =
        fun z : ℂ ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
          ∏ k : ι,
            ((z • (1 : Matrix ι ι ℂ) - M).updateRow b (Pi.single a (1 : ℂ))) (σ k) k := by
      ext z; rw [Matrix.adjugate_apply, Matrix.det_apply']
    rw [hdet]
    refine Differentiable.fun_sum fun σ _ ↦ Differentiable.const_mul ?_ _
    refine Differentiable.fun_finsetProd fun k _ ↦ ?_
    by_cases hk : σ k = b
    · simp [hk, Matrix.updateRow_apply]
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply]
      exact (differentiable_id.mul_const _).sub_const _
  have hsum : (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M).adjugate) =
      fun z : ℂ ↦ ∑ a : ι, ∑ b : ι,
        ((z • (1 : Matrix ι ι ℂ) - M).adjugate a b) • Matrix.single a b (1 : ℂ) := by
    ext z i j
    conv_lhs => rw [Matrix.matrix_eq_sum_single ((z • (1 : Matrix ι ι ℂ) - M).adjugate)]
    simp
  rw [hsum]
  exact Differentiable.fun_sum fun a _ ↦
    Differentiable.fun_sum fun b _ ↦ (hentry a b).smul_const _

/-- The matrix resolvent `_root_.resolvent M` is meromorphic at every `z₀ : ℂ`. -/
theorem meromorphicAt_resolvent (M : Matrix ι ι ℂ) (z₀ : ℂ) :
    MeromorphicAt (_root_.resolvent M) z₀ := by
  have hchar : AnalyticAt ℂ (fun z : ℂ ↦ M.charpoly.eval z) z₀ :=
    (Polynomial.differentiable (p := M.charpoly)).analyticAt z₀
  have hadj : AnalyticAt ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M).adjugate) z₀ :=
    (differentiable_adjugate_smul_one_sub M).analyticAt z₀
  have hmer : MeromorphicAt
      (fun z : ℂ ↦ (M.charpoly.eval z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M).adjugate) z₀ :=
    hchar.meromorphicAt.inv.smul hadj.meromorphicAt
  exact hmer.congr (Filter.Eventually.of_forall fun z ↦
    (resolvent_eq_charpoly_inv_smul_adjugate M z).symm)

/-- The matrix resolvent `_root_.resolvent M` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_resolvent (M : Matrix ι ι ℂ) :
    MeromorphicOn (_root_.resolvent (R := ℂ) M) Set.univ := fun z _ ↦ meromorphicAt_resolvent M z

/-- Every matrix entry `z ↦ _root_.resolvent M z i j` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_resolvent_apply (M : Matrix ι ι ℂ) (i j : ι) :
    MeromorphicOn (fun z : ℂ ↦ _root_.resolvent M z i j) Set.univ := by
  intro z _
  obtain ⟨n, g, hg, hfg⟩ :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp (meromorphicAt_resolvent M z)
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨n, fun w ↦ g w i j, ((matrixEntryCLM ι i j).analyticAt _).comp hg, ?_⟩
  filter_upwards [hfg] with w hw
  simp [hw, smul_eq_mul]

/-- Every spectral point `z₀ ∈ spectrum ℂ M` is a singularity of the resolvent:
`‖_root_.resolvent M z‖ → ∞` as `z → z₀`, `z ≠ z₀`. -/
theorem tendsto_norm_resolvent_atTop_of_mem_spectrum (M : Matrix ι ι ℂ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ spectrum ℂ M) :
    Filter.Tendsto (fun z ↦ ‖_root_.resolvent M z‖) (𝓝[≠] z₀) Filter.atTop := by
  have hdet0 : (z₀ • (1 : Matrix ι ι ℂ) - M).det = 0 :=
    (mem_spectrum_iff_det_eq_zero M z₀).mp hz₀
  obtain ⟨v, hv_ne, hv_eig⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := z₀ • 1 - M)).mpr hdet0
  have hMv : M *ᵥ v = z₀ • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eig
    exact hv_eig.symm
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  have hbound : ∀ᶠ z in 𝓝[≠] z₀, ‖z - z₀‖⁻¹ ≤ ‖_root_.resolvent M z‖ := by
    filter_upwards [eventually_resolventSet_nhdsNE M z₀, self_mem_nhdsWithin] with z hzR hzne
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - M) := by
      have hz' := _root_.spectrum.mem_resolventSet_iff.mp hzR
      rwa [Algebra.algebraMap_eq_smul_one] at hz'
    have hmul : (z • (1 : Matrix ι ι ℂ) - M) *ᵥ v = (z - z₀) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_smul]
    have hres_v : _root_.resolvent M z *ᵥ v = (z - z₀)⁻¹ • v := by
      rw [resolvent_eq_smul_one_sub_inv]
      have h1 := congrArg ((z • (1 : Matrix ι ι ℂ) - M)⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      simpa only [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] using
        congrArg ((z - z₀)⁻¹ • ·) h1.symm
    have hT : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (_root_.resolvent M z) x =
        (z - z₀)⁻¹ • x := by
      rw [Matrix.toEuclideanCLM_toLp, hres_v]
      rfl
    have hle : ‖(z - z₀)⁻¹ • x‖ ≤ ‖_root_.resolvent M z‖ * ‖x‖ := by
      rw [← hT, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ x
    rw [norm_smul, norm_inv] at hle
    exact (mul_le_mul_iff_left₀ hxnorm).mp hle
  have hinv_top : Filter.Tendsto (fun z : ℂ ↦ ‖z - z₀‖⁻¹) (𝓝[≠] z₀) Filter.atTop := by
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 : Filter.Tendsto (fun z : ℂ ↦ ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
        simpa using
          (continuous_id.sub (continuous_const : Continuous fun _ : ℂ ↦ z₀)).norm.tendsto z₀
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hzne
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
  exact Filter.tendsto_atTop_mono' _ hbound hinv_top

/-- A scalar `z₀ : ℂ` lies in `spectrum ℂ M` iff `_root_.resolvent M` has negative meromorphic
order at `z₀`. -/
theorem meromorphicOrderAt_resolvent_lt_zero_iff (M : Matrix ι ι ℂ) (z₀ : ℂ) :
    meromorphicOrderAt (_root_.resolvent M) z₀ < 0 ↔ z₀ ∈ spectrum ℂ M := by
  constructor
  · intro hlt
    by_contra hz
    exact hlt.not_ge (analyticOnNhd_resolvent M z₀
      (mem_resolventSet_iff_notMem_spectrum.mpr hz)).meromorphicOrderAt_nonneg
  · intro hz
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨L, hL⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg
      (meromorphicAt_resolvent M z₀)).mpr hnot
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_norm_resolvent_atTop_of_mem_spectrum M hz) ‖L‖ hL.norm

/-- `_root_.resolvent M` is analytic at `z₀` iff `z₀ ∉ spectrum ℂ M`. -/
theorem analyticAt_resolvent_iff_notMem_spectrum (M : Matrix ι ι ℂ) (z₀ : ℂ) :
    AnalyticAt ℂ (_root_.resolvent M) z₀ ↔ z₀ ∉ spectrum ℂ M := by
  constructor
  · intro han hz
    exact ((meromorphicOrderAt_resolvent_lt_zero_iff M z₀).mpr hz).not_ge
      han.meromorphicOrderAt_nonneg
  · intro hz
    exact analyticOnNhd_resolvent M z₀ (mem_resolventSet_iff_notMem_spectrum.mpr hz)

end SpectrumAndResolvent

/-! ### 2. Exponential, Holomorphic Functional Calculus, and Dunford–Cauchy Integral -/

section DunfordCauchyIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectrum_subset_ball_norm_add_one (M : Matrix ι ι ℂ) :
    spectrum ℂ M ⊆ Metric.ball (0 : ℂ) (‖M‖ + 1) := fun _ hz ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  linarith [norm_le_of_mem_spectrum hz]

/-- For any `c : ℂ` and `M : Matrix ι ι ℂ`, `NormedSpace.exp (c • M)` equals
`PaperLib.Matrix.analyticCalc (fun z ↦ Complex.exp (c * z)) M`. -/
theorem exp_smul_eq_analyticCalc (c : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp (c • M) =
      PaperLib.Matrix.analyticCalc (fun z ↦ Complex.exp (c * z)) M := by
  let coeff : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * c ^ k
  have hsum_scalar : ∀ z ∈ Metric.ball (0 : ℂ) (‖M‖ + 1),
      HasSum (fun k ↦ coeff k * z ^ k) (Complex.exp (c * z)) := by
    intro z _
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * z)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun k ↦ ?_
    simp only [coeff, smul_eq_mul, mul_pow, mul_assoc]
  have hcalc := PaperLib.Matrix.analyticCalc_hasSum_pow
    (spectrum_subset_ball_norm_add_one M) hsum_scalar
  have hexp : HasSum (fun k ↦ coeff k • M ^ k) (NormedSpace.exp (c • M)) := by
    refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • M)).congr_fun fun k ↦ ?_
    simp only [coeff, smul_pow, smul_smul]
  exact hexp.unique hcalc

/-- `NormedSpace.exp ((-β) • M) = PaperLib.Matrix.analyticCalc (fun z ↦ Complex.exp (-β * z)) M`. -/
theorem exp_neg_smul_eq_analyticCalc (β : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp ((-β) • M) =
      PaperLib.Matrix.analyticCalc (fun z ↦ Complex.exp (-β * z)) M :=
  exp_smul_eq_analyticCalc (-β) M

/-- `NormedSpace.exp M = PaperLib.Matrix.analyticCalc Complex.exp M`. -/
theorem exp_eq_analyticCalc (M : Matrix ι ι ℂ) :
    NormedSpace.exp M = PaperLib.Matrix.analyticCalc Complex.exp M := by
  simpa only [one_smul, one_mul] using exp_smul_eq_analyticCalc 1 M

/-- `NormedSpace.exp (c • M)` agrees with
`PaperLib.Matrix.holoCalc U (fun z ↦ Complex.exp (c * z)) M` on
any open neighborhood `U` of `spectrum ℂ M`. -/
theorem exp_smul_eq_holoCalc {U : Set ℂ} (c : ℂ) {M : Matrix ι ι ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    NormedSpace.exp (c • M) =
      PaperLib.Matrix.holoCalc U (fun z ↦ Complex.exp (c * z)) M := by
  rw [exp_smul_eq_analyticCalc]
  exact PaperLib.Matrix.analyticCalc_eq_holoCalc hU hMU
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul c)).differentiableOn)

/-- `NormedSpace.exp ((-β) • M)` agrees with
`PaperLib.Matrix.holoCalc U (fun z ↦ Complex.exp (-β * z)) M`
on any open neighborhood `U` of `spectrum ℂ M`. -/
theorem exp_neg_smul_eq_holoCalc {U : Set ℂ} (β : ℂ) {M : Matrix ι ι ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    NormedSpace.exp ((-β) • M) =
      PaperLib.Matrix.holoCalc U (fun z ↦ Complex.exp (-β * z)) M :=
  exp_smul_eq_holoCalc (-β) hU hMU

/-- Shifting a matrix by a scalar multiple of the identity pulls out a scalar exponential phase
factor. -/
theorem exp_add_smul_one (c d : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp (c • (M + d • (1 : Matrix ι ι ℂ))) =
      Complex.exp (c * d) • NormedSpace.exp (c • M) := by
  have hcomm : Commute (c • M) ((c * d) • (1 : Matrix ι ι ℂ)) :=
    (Commute.one_right (c • M)).smul_right (c * d)
  have h1 : c • (M + d • (1 : Matrix ι ι ℂ)) = c • M + (c * d) • (1 : Matrix ι ι ℂ) := by
    rw [smul_add, smul_smul]
  have h2 : NormedSpace.exp ((c * d) • (1 : Matrix ι ι ℂ)) =
      Complex.exp (c * d) • (1 : Matrix ι ι ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  rw [h1, Matrix.exp_add_of_commute _ _ hcomm, h2, Matrix.mul_smul, mul_one]

/-- Shifting by `d • 1` in `exp ((-β) • (M + d • 1))` factors out `Complex.exp (-β * d)`. -/
theorem exp_neg_smul_add_smul_one (β d : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp ((-β) • (M + d • (1 : Matrix ι ι ℂ))) =
      Complex.exp (-β * d) • NormedSpace.exp ((-β) • M) :=
  exp_add_smul_one (-β) d M

/-- For a Hermitian Hamiltonian `H` and real time `t`, `exp (-(I * t) • H)` is unitary. -/
theorem exp_neg_I_mul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star ((-(Complex.I * (t : ℂ))) • H) = (Complex.I * (t : ℂ)) • H := by
    rw [star_smul, Matrix.star_eq_conjTranspose, hH.eq]
    congr 1
    simp [mul_comm]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • H) ((-(Complex.I * (t : ℂ))) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [NormedSpace.star_exp, hstar, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- For a Hermitian Hamiltonian `H` and real inverse temperature `β`, `exp (-β • H)` is
Hermitian. -/
theorem isHermitian_exp_neg_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp ((-((β : ℂ))) • H)).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  change ((-((β : ℂ))) • H)ᴴ = (-((β : ℂ))) • H
  rw [Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- A contour cycle `C` lying in `_root_.resolventSet ℂ M` and winding once around every point
of `spectrum ℂ M` is a spectral cycle for `spectrum ℂ (Matrix.toEuclideanCLM M)`. -/
theorem isSpectralCycle_toEuclideanCLM {M : Matrix ι ι ℂ} {C : TauCeti.Contour.Cycle}
    (hCR : C.IsIn (_root_.resolventSet ℂ M))
    (hw : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z C = 1) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)) C := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  refine
    { isIn_resolventSet := TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦ by
        rw [T.mem_resolventSet_toPMap_top_iff, resolventSet_toEuclideanCLM_eq]
        exact TauCeti.Contour.Cycle.isIn_iff.mp hCR hz
      subset_spectrum := by rw [T.spectrum_toPMap_top]
      isCompact := _root_.spectrum.isCompact T
      isClosed_sdiff := by rw [T.spectrum_toPMap_top, sdiff_self]; exact isClosed_empty
      windingNumber_eq_one := fun z hz ↦ hw z ((spectrum_toEuclideanCLM M) ▸ hz)
      windingNumber_eq_zero := fun z hz ↦ by
        rw [T.spectrum_toPMap_top, sdiff_self] at hz
        exact hz.elim }

private lemma circleCycle_isIn_of_closedBall {c : ℂ} {R : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ U) :
    (TauCeti.Contour.circleCycle c R).IsIn U := by
  rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
  exact Metric.sphere_subset_closedBall.trans hball

private lemma circleCycle_isNullHomologous_of_closedBall {c : ℂ} {R : ℝ} {U : Set ℂ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ U) :
    (TauCeti.Contour.circleCycle c R).IsNullHomologous U := by
  rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
  intro z hz
  have hzball : z ∉ Metric.closedBall c R := fun h ↦ hz (hball h)
  rw [Metric.mem_closedBall, not_le] at hzball
  exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hzball

private lemma circleCycle_isIn_resolventSet {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) :
    (TauCeti.Contour.circleCycle c R).IsIn (_root_.resolventSet ℂ M) := by
  rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR]
  intro z hz
  refine mem_resolventSet_iff_notMem_spectrum.mpr fun hmem ↦ ?_
  have hlt : dist z c < R := Metric.mem_ball.mp (hMR hmem)
  rw [Metric.mem_sphere] at hz
  linarith

/-- Any circle `C(c, R)` with `R > 0` enclosing `spectrum ℂ M` defines a spectral cycle for
`Matrix.toEuclideanCLM M`. -/
theorem isSpectralCycle_toEuclideanCLM_circleCycle {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).IsSpectralCycle
        (spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M))
        (TauCeti.Contour.circleCycle c R) :=
  isSpectralCycle_toEuclideanCLM (circleCycle_isIn_resolventSet hR hMR) fun _ hz ↦
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp (hMR hz))

/-- Dunford–Cauchy contour cycle representation for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_eq_cycleIntegral {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ}
    {C : TauCeti.Contour.Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hCR : C.IsIn (_root_.resolventSet ℂ M))
    (hw : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z C = 1)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    PaperLib.Matrix.holoCalc U φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun z ↦ φ z • _root_.resolvent M z) C := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hsc : A.IsSpectralCycle (spectrum ℂ T) C := isSpectralCycle_toEuclideanCLM hCR hw
  have hcont : ContinuousOn (fun z ↦ φ z • _root_.resolvent M z) C.trace :=
    (hφ.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hCU)).smul
      ((analyticOnNhd_resolvent M).continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hCR))
  have hcomm := TauCeti.Contour.Cycle.integral_comp_comm
    (f := fun z ↦ φ z • _root_.resolvent M z)
    (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (toEuclideanCLMCLM ι)
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))
  rw [PaperLib.Matrix.toEuclideanCLM_holoCalc,
    ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hsc hCU hnull,
    LinearPMap.rieszIntegral_def, map_smul, ← toEuclideanCLMCLM_apply, ← hcomm]
  congr 1
  refine TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_
  rw [toEuclideanCLMCLM_apply, map_smul,
    toEuclideanCLM_resolvent_eq_toPMap M (TauCeti.Contour.Cycle.isIn_iff.mp hCR hz)]

/-- Dunford–Cauchy contour cycle representation for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_eq_cycleIntegral {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ}
    {C : TauCeti.Contour.Cycle} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) (hCR : C.IsIn (_root_.resolventSet ℂ M))
    (hw : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z C = 1)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    PaperLib.Matrix.analyticCalc φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun z ↦ φ z • _root_.resolvent M z) C := by
  rw [PaperLib.Matrix.analyticCalc_eq_holoCalc hU hMU hφ]
  exact holoCalc_eq_cycleIntegral hU hφ hCR hw hCU hnull

/-- **Dunford–Cauchy circle integral** for `PaperLib.Matrix.holoCalc` on any closed disk inside
`U` containing `spectrum ℂ M` in its interior. -/
theorem holoCalc_eq_circleIntegral {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hball : Metric.closedBall c R ⊆ U)
    (hMR : spectrum ℂ M ⊆ Metric.ball c R) (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), φ z • _root_.resolvent M z := by
  rw [← TauCeti.Contour.Cycle.integral_circleCycle]
  exact holoCalc_eq_cycleIntegral hU hφ (circleCycle_isIn_resolventSet hR hMR)
    (fun z hz ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp (hMR hz)))
    (circleCycle_isIn_of_closedBall hR hball)
    (circleCycle_isNullHomologous_of_closedBall hR hball)

/-- **Dunford–Cauchy circle integral** for `PaperLib.Matrix.analyticCalc` when `φ` is analytic on
`Metric.closedBall c R` and `spectrum ℂ M ⊆ Metric.ball c R`. -/
theorem analyticCalc_eq_circleIntegral {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R)
    (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall c R)) :
    PaperLib.Matrix.analyticCalc φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), φ z • _root_.resolvent M z := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ φ z}
  have hU : IsOpen U := isOpen_analyticAt ℂ φ
  have hφU : DifferentiableOn ℂ φ U := fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  rw [PaperLib.Matrix.analyticCalc_eq_holoCalc hU
    (hMR.trans (Metric.ball_subset_closedBall.trans hφ)) hφU]
  exact holoCalc_eq_circleIntegral hU hR hφ hMR hφU

/-- Circle Dunford–Cauchy formula centered at `0` with radius `R > ‖M‖` for
`PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_eq_circleIntegral_of_norm_lt {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {R : ℝ}
    (hU : IsOpen U) (hR : ‖M‖ < R) (hball : Metric.closedBall (0 : ℂ) R ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, R), φ z • _root_.resolvent M z :=
  holoCalc_eq_circleIntegral hU ((norm_nonneg M).trans_lt hR) hball (fun _ hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact (norm_le_of_mem_spectrum hz).trans_lt hR) hφ

/-- Circle Dunford–Cauchy formula centered at `0` with radius `R > ‖M‖` for
`PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_eq_circleIntegral_of_norm_lt {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {R : ℝ}
    (hR : ‖M‖ < R) (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall (0 : ℂ) R)) :
    PaperLib.Matrix.analyticCalc φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(0, R), φ z • _root_.resolvent M z := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ φ z}
  have hU : IsOpen U := isOpen_analyticAt ℂ φ
  have hφU : DifferentiableOn ℂ φ U := fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  have hMU : spectrum ℂ M ⊆ U := fun z hz ↦ hφ z (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact (norm_le_of_mem_spectrum hz).trans hR.le))
  rw [PaperLib.Matrix.analyticCalc_eq_holoCalc hU hMU hφU]
  exact holoCalc_eq_circleIntegral_of_norm_lt hU hR hφ hφU

/-- Dunford–Cauchy integral representation: for any contour cycle `C` avoiding `spectrum ℂ M` and
winding once around every spectral point, `exp (-β • M) = (2πi)⁻¹ ∮_C e^{-βz} (z I - M)⁻¹ dz`. -/
theorem exp_neg_smul_eq_cycleIntegral (β : ℂ) {M : Matrix ι ι ℂ} {C : TauCeti.Contour.Cycle}
    (hCR : C.IsIn (_root_.resolventSet ℂ M))
    (hw : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z C = 1) :
    NormedSpace.exp ((-β) • M) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp (-β * z) • _root_.resolvent M z) C := by
  rw [exp_neg_smul_eq_holoCalc β isOpen_univ (subset_univ _)]
  exact holoCalc_eq_cycleIntegral isOpen_univ
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-β))).differentiableOn)
    hCR hw (TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _))
    (TauCeti.Contour.Cycle.isNullHomologous_univ C)

/-- **Dunford–Cauchy circle integral for `exp (-β • M)`** on any disk `Metric.ball c R` containing
`spectrum ℂ M`. -/
theorem exp_neg_smul_eq_circleIntegral (β : ℂ) {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) :
    NormedSpace.exp ((-β) • M) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(c, R), Complex.exp (-β * z) • _root_.resolvent M z := by
  rw [← TauCeti.Contour.Cycle.integral_circleCycle]
  exact exp_neg_smul_eq_cycleIntegral β (circleCycle_isIn_resolventSet hR hMR)
    (fun z hz ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (Metric.mem_ball.mp (hMR hz)))

/-- **Dunford–Cauchy circle integral for `exp (-β • M)`** centered at `0` with radius `R > ‖M‖`.
-/
theorem exp_neg_smul_eq_circleIntegral_of_norm_lt (β : ℂ) {M : Matrix ι ι ℂ} {R : ℝ}
    (hR : ‖M‖ < R) :
    NormedSpace.exp ((-β) • M) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, R), Complex.exp (-β * z) • _root_.resolvent M z := by
  rw [exp_neg_smul_eq_holoCalc β isOpen_univ (subset_univ _)]
  exact holoCalc_eq_circleIntegral_of_norm_lt isOpen_univ hR (subset_univ _)
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-β))).differentiableOn)

private lemma circleIntegrable_exp_neg_smul_resolvent (β : ℂ) {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) :
    CircleIntegrable (fun z ↦ Complex.exp (-β * z) • _root_.resolvent M z) c R := by
  refine ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
    ((analyticOnNhd_resolvent M).continuousOn.mono fun z hz ↦ ?_)).circleIntegrable hR.le
  refine mem_resolventSet_iff_notMem_spectrum.mpr fun hmem ↦ ?_
  have hlt := Metric.mem_ball.mp (hMR hmem)
  rw [Metric.mem_sphere] at hz
  linarith

/-- Entrywise Dunford–Cauchy circle integral for `NormedSpace.exp ((-β) • M)`. -/
theorem exp_neg_smul_apply_eq_circleIntegral (β : ℂ) {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) (i j : ι) :
    NormedSpace.exp ((-β) • M) i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(c, R), Complex.exp (-β * z) * _root_.resolvent M z i j := by
  have hint := circleIntegrable_exp_neg_smul_resolvent β hR hMR
  rw [exp_neg_smul_eq_circleIntegral β hR hMR, Matrix.smul_apply, smul_eq_mul]
  congr 1
  change matrixEntryCLM ι i j (∮ z in C(c, R), Complex.exp (-β * z) • _root_.resolvent M z) = _
  rw [circleIntegral, ← (matrixEntryCLM ι i j).intervalIntegral_comp_comm hint.out]
  simp only [map_smul, matrixEntryCLM_apply, smul_eq_mul]
  rfl

/-- Trace (partition-function) Dunford–Cauchy circle integral for `NormedSpace.exp ((-β) • M)`. -/
theorem trace_exp_neg_smul_eq_circleIntegral (β : ℂ) {M : Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hMR : spectrum ℂ M ⊆ Metric.ball c R) :
    (NormedSpace.exp ((-β) • M)).trace =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(c, R), Complex.exp (-β * z) * (_root_.resolvent M z).trace := by
  have hint := circleIntegrable_exp_neg_smul_resolvent β hR hMR
  rw [exp_neg_smul_eq_circleIntegral β hR hMR, Matrix.trace_smul, smul_eq_mul]
  congr 1
  change matrixTraceCLM ι (∮ z in C(c, R), Complex.exp (-β * z) • _root_.resolvent M z) = _
  rw [circleIntegral, ← (matrixTraceCLM ι).intervalIntegral_comp_comm hint.out]
  simp only [map_smul, matrixTraceCLM_apply, smul_eq_mul]
  rfl

end DunfordCauchyIntegral

/-! ### 3. Residue Calculus for Matrices, Traces, and Basis Expansions -/

section MatrixResidues

/-- A continuous linear map `L : E →L[ℂ] F` commutes with `TauCeti.Contour.residue` on functions
meromorphic at `z₀`. -/
theorem clm_map_residue {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    TauCeti.Contour.residue (fun z ↦ L (f z)) z₀ = L (TauCeti.Contour.residue f z₀) := by
  rcases lt_or_ge (meromorphicOrderAt f z₀) 0 with hlt | hge
  · have hne : meromorphicOrderAt f z₀ ≠ ⊤ := hlt.ne_top
    obtain ⟨g, hg, _, hfg⟩ := (meromorphicOrderAt_ne_top_iff hf).mp hne
    set n : ℤ := (meromorphicOrderAt f z₀).untop₀
    have hn_le : n ≤ -1 := by
      have hcoe : (n : WithTop ℤ) = meromorphicOrderAt f z₀ := WithTop.coe_untop₀_of_ne_top hne
      rw [← hcoe] at hlt
      have : n < 0 := by exact_mod_cast hlt
      omega
    have hLg : AnalyticAt ℂ (L ∘ g) z₀ := (L.analyticAt _).comp hg
    have hLfg : (fun z ↦ L (f z)) =ᶠ[𝓝[≠] z₀] fun z ↦ (z - z₀) ^ n • (L ∘ g) z := by
      filter_upwards [hfg] with z hz
      rw [hz, map_smul, Function.comp_apply]
    rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hn_le hg hfg,
      TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul hn_le hLg hLfg,
      map_smul, L.iteratedDeriv_comp_left hg.contDiffAt le_rfl]
  · obtain ⟨g, hg, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf
      (m := 0) (by simpa using hge)
    have hLg : AnalyticAt ℂ (L ∘ g) z₀ := (L.analyticAt _).comp hg
    have hLfg : (fun z ↦ L (f z)) =ᶠ[𝓝[≠] z₀] L ∘ g := by
      filter_upwards [hfg] with z hz
      simp [hz]
    rw [TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hge, map_zero,
      TauCeti.Contour.residue_congr_nhdsNE hLfg,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hLg]

/-- Postcomposition with a continuous linear map preserves `MeromorphicAt`. -/
theorem meromorphicAt_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : ℂ → E} {z₀ : ℂ}
    (hf : MeromorphicAt f z₀) : MeromorphicAt (fun z ↦ L (f z)) z₀ := by
  obtain ⟨n, g, hg, hfg⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp hf
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨n, L ∘ g, (L.analyticAt _).comp hg, ?_⟩
  filter_upwards [hfg] with z hz
  rw [hz, map_smul, Function.comp_apply]

/-- A `ℂ`-linear map out of a finite-dimensional complex Banach space commutes with
`TauCeti.Contour.residue`. -/
theorem linearMap_map_residue {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : E →ₗ[ℂ] F) {f : ℂ → E} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    TauCeti.Contour.residue (fun z ↦ L (f z)) z₀ = L (TauCeti.Contour.residue f z₀) :=
  clm_map_residue L.toContinuousLinearMap hf

/-- Scaling a scalar meromorphic function by a constant vector commutes with
`TauCeti.Contour.residue`. -/
theorem residue_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) (v : E) :
    TauCeti.Contour.residue (fun z ↦ f z • v) z₀ = TauCeti.Contour.residue f z₀ • v := by
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    clm_map_residue (ContinuousLinearMap.toSpanSingleton ℂ v) hf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entry evaluation commutes with `TauCeti.Contour.residue` for matrix-valued meromorphic
functions. -/
theorem residue_matrix_apply {f : ℂ → Matrix ι ι ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (i j : ι) :
    TauCeti.Contour.residue (fun z ↦ f z i j) z₀ = TauCeti.Contour.residue f z₀ i j :=
  clm_map_residue (matrixEntryCLM ι i j) hf

/-- Matrix trace commutes with `TauCeti.Contour.residue` for matrix-valued meromorphic
functions. -/
theorem residue_matrix_trace {f : ℂ → Matrix ι ι ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) :
    TauCeti.Contour.residue (fun z ↦ (f z).trace) z₀ = (TauCeti.Contour.residue f z₀).trace :=
  clm_map_residue (matrixTraceCLM ι) hf

/-- **Matrix residue theorem for null-homologous cycles.** -/
theorem cycleIntegral_matrix_eq_smul_sum_residue {U : Set ℂ} {f : ℂ → Matrix ι ι ℂ}
    {S : Finset ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s) {C : TauCeti.Contour.Cycle}
    (hCU : C.IsIn U) (hoff : ∀ s ∈ S, s ∉ TauCeti.Contour.Cycle.trace C)
    (hnull : C.IsNullHomologous U) :
    TauCeti.Contour.Cycle.integral f C =
      (2 * (Real.pi : ℂ) * Complex.I) •
        ∑ s ∈ S, TauCeti.Contour.Cycle.windingNumber s C • TauCeti.Contour.residue f s := by
  have hCdiff : C.IsIn (U \ (S : Set ℂ)) := TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
    ⟨TauCeti.Contour.Cycle.isIn_iff.mp hCU hz, fun hzS ↦ hoff z hzS hz⟩
  have hcont : ContinuousOn f (TauCeti.Contour.Cycle.trace C) :=
    hf.continuousOn.mono (TauCeti.Contour.Cycle.isIn_iff.mp hCdiff)
  ext i j
  have hcomm := TauCeti.Contour.Cycle.integral_comp_comm
    (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (matrixEntryCLM ι i j)
  have hscalar := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    hU ((matrixEntryCLM ι i j).differentiable.comp_differentiableOn hf)
    (fun s hs hsU ↦ meromorphicAt_clm_comp (matrixEntryCLM ι i j) (hmero s hs hsU))
    hCU hoff hnull
  change matrixEntryCLM ι i j (TauCeti.Contour.Cycle.integral f C) = _
  rw [← hcomm]
  change TauCeti.Contour.Cycle.integral ((matrixEntryCLM ι i j) ∘ f) C = _
  rw [hscalar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  by_cases hsU : s ∈ U
  · change TauCeti.Contour.Cycle.windingNumber s C *
        TauCeti.Contour.residue (fun z ↦ f z i j) s = _
    rw [Matrix.smul_apply, smul_eq_mul, residue_matrix_apply (hmero s hs hsU) i j]
  · simp [TauCeti.Contour.Cycle.isNullHomologous_iff.mp hnull s hsU]

private lemma circleIntegrable_of_meromorphicOn_ball {f : ℂ → Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (S : Finset ℂ) (hf : MeromorphicOn f (Metric.closedBall c R))
    (hS : (S : Set ℂ) ⊆ Metric.ball c R)
    (hsupp : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt f z < 0 → z ∈ S) :
    CircleIntegrable f c R := by
  have hentry_int : ∀ i j : ι, CircleIntegrable (fun z ↦ f z i j) c R := by
    intro i j
    set fij : ℂ → ℂ := fun z ↦ f z i j
    have hfij : MeromorphicOn fij (Metric.closedBall c R) :=
      fun z hz ↦ meromorphicAt_clm_comp (matrixEntryCLM ι i j) (hf z hz)
    set F := toMeromorphicNFOn fij (Metric.closedBall c R)
    have hF_sphere : ContinuousOn F (Metric.sphere c R) := by
      intro z hz
      have hcb : z ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hz
      have hzS : z ∉ S := fun hzS ↦ by
        have hlt := Metric.mem_ball.mp (hS hzS)
        rw [Metric.mem_sphere] at hz
        linarith
      have h0_fij : 0 ≤ meromorphicOrderAt fij z := by
        have h0_f : 0 ≤ meromorphicOrderAt f z := not_lt.mp fun hlt ↦ hzS (hsupp z hcb hlt)
        obtain ⟨g, hg, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul
          (hf z hcb) (m := 0) (by simpa using h0_f)
        have hfij_eq : fij =ᶠ[𝓝[≠] z] fun w ↦ g w i j := by
          filter_upwards [hfg] with w hw
          simp [fij, hw]
        rw [meromorphicOrderAt_congr hfij_eq]
        exact (((matrixEntryCLM ι i j).analyticAt _).comp hg).meromorphicOrderAt_nonneg
      have h0_F : 0 ≤ meromorphicOrderAt F z := by
        rwa [meromorphicOrderAt_toMeromorphicNFOn hfij hcb]
      have hF_an : AnalyticAt ℂ F z :=
        (meromorphicNFOn_toMeromorphicNFOn fij _ hcb).meromorphicOrderAt_nonneg_iff_analyticAt.mp
          h0_F
      exact hF_an.continuousAt.continuousWithinAt
    have hcodisc : fij =ᶠ[Filter.codiscreteWithin (Metric.sphere c |R|)] F :=
      (toMeromorphicNFOn_eqOn_codiscrete hfij).filter_mono (Filter.codiscreteWithin_mono <| by
        rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall)
    exact (hF_sphere.circleIntegrable hR.le).congr_codiscreteWithin hcodisc.symm
  rw [circleIntegrable_iff R]
  have hint_ij : ∀ i j : ι, IntervalIntegrable
      (fun θ : ℝ ↦ (deriv (circleMap c R) θ • f (circleMap c R θ) i j) •
        Matrix.single i j (1 : ℂ)) volume 0 (2 * Real.pi) := fun i j ↦
    (hentry_int i j).out.smul_continuousOn (continuousOn_const (c := Matrix.single i j (1 : ℂ)))
  have hsum : (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) =
      ∑ i : ι, ∑ j : ι, fun θ : ℝ ↦
        (deriv (circleMap c R) θ • f (circleMap c R θ) i j) • Matrix.single i j (1 : ℂ) := by
    ext θ a b
    simp [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, ite_and]
  rw [hsum]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ij i j

/-- **Matrix residue theorem on a circle.** -/
theorem circleIntegral_matrix_eq_smul_sum_residue {f : ℂ → Matrix ι ι ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (S : Finset ℂ) (hf : MeromorphicOn f (Metric.closedBall c R))
    (hS : (S : Set ℂ) ⊆ Metric.ball c R)
    (hsupp : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt f z < 0 → z ∈ S) :
    (∮ z in C(c, R), f z) =
      (2 * (Real.pi : ℂ) * Complex.I) • ∑ s ∈ S, TauCeti.Contour.residue f s := by
  have hf_int := circleIntegrable_of_meromorphicOn_ball hR S hf hS hsupp
  ext i j
  have hcomm := (matrixEntryCLM ι i j).intervalIntegral_comp_comm hf_int.out
  have hfij : MeromorphicOn (fun z ↦ f z i j) (Metric.closedBall c R) :=
    fun z hz ↦ meromorphicAt_clm_comp (matrixEntryCLM ι i j) (hf z hz)
  have hsupp_ij : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt (fun w ↦ f w i j) z < 0 →
      z ∈ S := by
    intro z hz hlt
    apply hsupp z hz
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨g, hg, hfg⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul
      (hf z hz) (m := 0) (by simpa using hnot)
    have hfij_eq : (fun w ↦ f w i j) =ᶠ[𝓝[≠] z] fun w ↦ g w i j := by
      filter_upwards [hfg] with w hw
      simp [hw]
    have h0_ij : 0 ≤ meromorphicOrderAt (fun w ↦ f w i j) z := by
      rw [meromorphicOrderAt_congr hfij_eq]
      exact (((matrixEntryCLM ι i j).analyticAt _).comp hg).meromorphicOrderAt_nonneg
    exact hlt.not_ge h0_ij
  have hscalar := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hR S hfij hS hsupp_ij
  change matrixEntryCLM ι i j (∮ z in C(c, R), f z) = _
  rw [circleIntegral, ← hcomm]
  change (∮ z in C(c, R), f z i j) = _
  rw [hscalar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦
    residue_matrix_apply (hf s (Metric.ball_subset_closedBall (hS hs))) i j

/-- **Matrix residue theorem for `PaperLib.Matrix.holoCalc` over `spectrumFinset M`.** -/
theorem holoCalc_eq_sum_residue_spectrum {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ M =
      ∑ s ∈ spectrumFinset M, TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  have hTU : spectrum ℂ T ⊆ U := by rwa [spectrum_toEuclideanCLM]
  obtain ⟨C, hC, hCU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
  have hCR : C.IsIn (_root_.resolventSet ℂ M) := TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦ by
    have hzR := TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hz
    rwa [T.mem_resolventSet_toPMap_top_iff, resolventSet_toEuclideanCLM_eq] at hzR
  have hw : ∀ z ∈ spectrum ℂ M, TauCeti.Contour.Cycle.windingNumber z C = 1 := fun z hz ↦
    hC.windingNumber_eq_one z (by rwa [spectrum_toEuclideanCLM])
  have hdiff : DifferentiableOn ℂ (fun z ↦ φ z • _root_.resolvent M z)
      (U \ (spectrumFinset M : Set ℂ)) := fun z hz ↦ by
    have hzR : z ∈ _root_.resolventSet ℂ M :=
      mem_resolventSet_iff_notMem_spectrum.mpr (by simpa [coe_spectrumFinset] using hz.2)
    exact ((hφ z hz.1).mono Set.sdiff_subset).fun_smul
      ((analyticOnNhd_resolvent M z hzR).differentiableAt.differentiableWithinAt)
  have hmero : ∀ s ∈ spectrumFinset M, s ∈ U →
      MeromorphicAt (fun z ↦ φ z • _root_.resolvent M z) s := fun s _ hsU ↦
    (hφ.analyticOnNhd hU s hsU).meromorphicAt.smul (meromorphicAt_resolvent M s)
  have hoff : ∀ s ∈ spectrumFinset M, s ∉ TauCeti.Contour.Cycle.trace C := fun s hs htr ↦
    _root_.spectrum.mem_iff.mp ((mem_spectrumFinset_iff M s).mp hs)
      (TauCeti.Contour.Cycle.isIn_iff.mp hCR htr)
  rw [holoCalc_eq_cycleIntegral hU hφ hCR hw hCU hnull,
    cycleIntegral_matrix_eq_smul_sum_residue hU hdiff hmero hCU hoff hnull, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hw s ((mem_spectrumFinset_iff M s).mp hs), one_smul]

/-- **Matrix residue theorem for `PaperLib.Matrix.holoCalc` over any finite superset `S ⊆ U` of
`spectrum ℂ M`.** -/
theorem holoCalc_eq_sum_residue {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {S : Finset ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hSU : (S : Set ℂ) ⊆ U) (hMS : spectrum ℂ M ⊆ (S : Set ℂ)) :
    PaperLib.Matrix.holoCalc U φ M =
      ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s := by
  have hsub : spectrumFinset M ⊆ S := fun s hs ↦ hMS ((mem_spectrumFinset_iff M s).mp hs)
  rw [holoCalc_eq_sum_residue_spectrum hU (hMS.trans hSU) hφ]
  refine Finset.sum_subset hsub fun s hsS hs_not ↦ ?_
  have hsR : s ∈ _root_.resolventSet ℂ M :=
    mem_resolventSet_iff_notMem_spectrum.mpr (by simpa [mem_spectrumFinset_iff] using hs_not)
  exact TauCeti.Contour.residue_eq_zero_of_analyticAt
    ((hφ.analyticOnNhd hU s (hSU hsS)).smul (analyticOnNhd_resolvent M s hsR))

/-- **Matrix residue theorem for `PaperLib.Matrix.analyticCalc` over `spectrumFinset M`.** -/
theorem analyticCalc_eq_sum_residue_spectrum {φ : ℂ → ℂ} {M : Matrix ι ι ℂ}
    (hφ : ∀ z ∈ spectrum ℂ M, AnalyticAt ℂ φ z) :
    PaperLib.Matrix.analyticCalc φ M =
      ∑ s ∈ spectrumFinset M, TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ φ z}
  have hU : IsOpen U := isOpen_analyticAt ℂ φ
  have hφU : DifferentiableOn ℂ φ U := fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  rw [PaperLib.Matrix.analyticCalc_eq_holoCalc hU hφ hφU]
  exact holoCalc_eq_sum_residue_spectrum hU hφ hφU

/-- **Matrix residue theorem for `PaperLib.Matrix.analyticCalc` over any finite superset `S` of
`spectrum ℂ M` on which `φ` is analytic.** -/
theorem analyticCalc_eq_sum_residue {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {S : Finset ℂ}
    (hφ : ∀ z ∈ S, AnalyticAt ℂ φ z) (hMS : spectrum ℂ M ⊆ (S : Set ℂ)) :
    PaperLib.Matrix.analyticCalc φ M =
      ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ φ z}
  have hU : IsOpen U := isOpen_analyticAt ℂ φ
  have hφU : DifferentiableOn ℂ φ U := fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  rw [PaperLib.Matrix.analyticCalc_eq_holoCalc hU (hMS.trans hφ) hφU]
  exact holoCalc_eq_sum_residue hU hφU hφ hMS

/-- Matrix exponential residue formula over `spectrumFinset M`. -/
theorem exp_neg_smul_eq_sum_residue_spectrum (β : ℂ) (M : Matrix ι ι ℂ) :
    NormedSpace.exp ((-β) • M) =
      ∑ s ∈ spectrumFinset M,
        TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) • _root_.resolvent M z) s := by
  rw [exp_neg_smul_eq_analyticCalc]
  exact analyticCalc_eq_sum_residue_spectrum fun z _ ↦ analyticAt_exp_neg_mul β z

/-- Matrix exponential residue formula over any finite superset `S` of `spectrum ℂ M`. -/
theorem exp_neg_smul_eq_sum_residue (β : ℂ) {M : Matrix ι ι ℂ} {S : Finset ℂ}
    (hMS : spectrum ℂ M ⊆ (S : Set ℂ)) :
    NormedSpace.exp ((-β) • M) =
      ∑ s ∈ S,
        TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) • _root_.resolvent M z) s := by
  rw [exp_neg_smul_eq_analyticCalc]
  exact analyticCalc_eq_sum_residue (fun z _ ↦ analyticAt_exp_neg_mul β z) hMS

/-- Basis-expansion residue swap: when `_root_.resolvent M z = ∑ k ∈ T, r k z • B k` on the
resolvent set with meromorphic scalar coefficients `r k`, the matrix residue sum splits along the
basis `B`. -/
theorem sum_residue_basis_expansion {κ : Type*} {T : Finset κ} {S : Finset ℂ}
    {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (hφ : ∀ s ∈ S, AnalyticAt ℂ φ s)
    (hr_mero : ∀ k ∈ T, ∀ s ∈ S, MeromorphicAt (r k) s)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s =
      ∑ k ∈ T,
        (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z * r k z) s) • B k := by
  have hterm : ∀ s ∈ S,
      TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent M z) s =
        ∑ k ∈ T, TauCeti.Contour.residue (fun z ↦ φ z * r k z) s • B k := by
    intro s hs
    have hev : (fun z ↦ φ z • _root_.resolvent M z) =ᶠ[𝓝[≠] s]
        ∑ k ∈ T, (fun z ↦ (φ z * r k z) • B k) := by
      filter_upwards [eventually_resolventSet_nhdsNE M s] with z hzR
      simp only [Finset.sum_apply, hres z hzR, Finset.smul_sum, smul_smul]
    have hmk : ∀ k ∈ T, MeromorphicAt (fun z ↦ (φ z * r k z) • B k) s := fun k hk ↦
      ((hφ s hs).meromorphicAt.mul (hr_mero k hk s hs)).smul analyticAt_const.meromorphicAt
    rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_sum T hmk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact residue_smul_const ((hφ s hs).meromorphicAt.mul (hr_mero k hk s hs)) (B k)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_smul]

/-- Basis-expansion residue formula for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_eq_sum_residue_basis {κ : Type*} {T : Finset κ} {S : Finset ℂ}
    {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hSU : (S : Set ℂ) ⊆ U) (hMS : spectrum ℂ M ⊆ (S : Set ℂ))
    (hr_mero : ∀ k ∈ T, ∀ s ∈ S, MeromorphicAt (r k) s)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    PaperLib.Matrix.holoCalc U φ M =
      ∑ k ∈ T,
        (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z * r k z) s) • B k := by
  rw [holoCalc_eq_sum_residue hU hφ hSU hMS]
  exact sum_residue_basis_expansion (fun s hs ↦ hφ.analyticOnNhd hU s (hSU hs)) hr_mero hres

/-- Basis-expansion residue formula for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_eq_sum_residue_basis {κ : Type*} {T : Finset κ} {S : Finset ℂ}
    {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (hφ : ∀ s ∈ S, AnalyticAt ℂ φ s) (hMS : spectrum ℂ M ⊆ (S : Set ℂ))
    (hr_mero : ∀ k ∈ T, ∀ s ∈ S, MeromorphicAt (r k) s)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    PaperLib.Matrix.analyticCalc φ M =
      ∑ k ∈ T,
        (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z * r k z) s) • B k := by
  rw [analyticCalc_eq_sum_residue hφ hMS]
  exact sum_residue_basis_expansion hφ hr_mero hres

/-- Basis-expansion residue representation of `NormedSpace.exp ((-β) • M)` via residues of the
resolvent coefficients. -/
theorem exp_neg_smul_eq_sum_residue_basis {κ : Type*} {T : Finset κ} {S : Finset ℂ}
    (β : ℂ) {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (hMS : spectrum ℂ M ⊆ (S : Set ℂ))
    (hr_mero : ∀ k ∈ T, ∀ s ∈ S, MeromorphicAt (r k) s)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    NormedSpace.exp ((-β) • M) =
      ∑ k ∈ T,
        (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r k z) s) • B k := by
  rw [exp_neg_smul_eq_sum_residue β hMS]
  exact sum_residue_basis_expansion (fun _ _ ↦ analyticAt_exp_neg_mul β _) hr_mero hres

/-- Biorthogonality to dual linear functionals automatically makes every resolvent expansion
coefficient `r k` meromorphic on `ℂ`. -/
theorem meromorphicAt_of_biorthogonal_expansion {κ : Type*} [DecidableEq κ] {T : Finset κ}
    {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (ℓ : κ → (Matrix ι ι ℂ →ₗ[ℂ] ℂ))
    (hdual : ∀ k ∈ T, ∀ j ∈ T, ℓ k (B j) = if j = k then 1 else 0)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k)
    {k : κ} (hk : k ∈ T) (s : ℂ) :
    MeromorphicAt (r k) s := by
  have heq : (fun z ↦ ℓ k (_root_.resolvent M z)) =ᶠ[𝓝[≠] s] r k := by
    filter_upwards [eventually_resolventSet_nhdsNE M s] with z hzR
    rw [hres z hzR, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [hdual k hk k hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro j hj hne
      rw [hdual k hk j hj, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  exact (meromorphicAt_clm_comp (ℓ k).toContinuousLinearMap
    (meromorphicAt_resolvent M s)).congr heq

/-- Biorthogonal basis expansion of `NormedSpace.exp ((-β) • M)` with automatic meromorphicity of
the resolvent coefficients from dual functionals (such as Pauli traces). -/
theorem exp_neg_smul_eq_sum_residue_biorthogonal {κ : Type*} [DecidableEq κ] {T : Finset κ}
    {S : Finset ℂ} (β : ℂ) {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ}
    (ℓ : κ → (Matrix ι ι ℂ →ₗ[ℂ] ℂ))
    (hdual : ∀ k ∈ T, ∀ j ∈ T, ℓ k (B j) = if j = k then 1 else 0)
    (hMS : spectrum ℂ M ⊆ (S : Set ℂ))
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    NormedSpace.exp ((-β) • M) =
      ∑ k ∈ T,
        (∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r k z) s) • B k :=
  exp_neg_smul_eq_sum_residue_basis β hMS
    (fun _ hk s _ ↦ meromorphicAt_of_biorthogonal_expansion ℓ hdual hres hk s) hres

/-- Trace residue sum for `PaperLib.Matrix.holoCalc`. -/
theorem trace_holoCalc_eq_sum_residue {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix ι ι ℂ} {S : Finset ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hSU : (S : Set ℂ) ⊆ U) (hMS : spectrum ℂ M ⊆ (S : Set ℂ)) :
    (PaperLib.Matrix.holoCalc U φ M).trace =
      ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ φ z * (_root_.resolvent M z).trace) s := by
  rw [holoCalc_eq_sum_residue hU hφ hSU hMS, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hm : MeromorphicAt (fun z ↦ φ z • _root_.resolvent M z) s :=
    (hφ.analyticOnNhd hU s (hSU hs)).meromorphicAt.smul (meromorphicAt_resolvent M s)
  simpa only [Matrix.trace_smul, smul_eq_mul] using (residue_matrix_trace hm).symm

/-- Trace (partition-function) residue sum for `NormedSpace.exp ((-β) • M)`. -/
theorem trace_exp_neg_smul_eq_sum_residue (β : ℂ) {M : Matrix ι ι ℂ} {S : Finset ℂ}
    (hMS : spectrum ℂ M ⊆ (S : Set ℂ)) :
    (NormedSpace.exp ((-β) • M)).trace =
      ∑ s ∈ S, TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) * (_root_.resolvent M z).trace) s := by
  rw [exp_neg_smul_eq_holoCalc β isOpen_univ (subset_univ _)]
  exact trace_holoCalc_eq_sum_residue isOpen_univ
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-β))).differentiableOn)
    (subset_univ _) hMS

/-- Partition function formula when `B` consists of one non-traceless element `B k₀` and traceless
elements `B k` (`k ≠ k₀`): only the `k₀`-coefficient survives in `tr exp (-β • M)`. -/
theorem trace_exp_neg_smul_of_traceless_basis {κ : Type*} {T : Finset κ} {S : Finset ℂ}
    (β : ℂ) {M : Matrix ι ι ℂ} {B : κ → Matrix ι ι ℂ} {r : κ → ℂ → ℂ} {k₀ : κ}
    (hk₀ : k₀ ∈ T) (htr : ∀ k ∈ T, k ≠ k₀ → (B k).trace = 0)
    (hMS : spectrum ℂ M ⊆ (S : Set ℂ))
    (hr_mero : ∀ k ∈ T, ∀ s ∈ S, MeromorphicAt (r k) s)
    (hres : ∀ z ∈ _root_.resolventSet ℂ M, _root_.resolvent M z = ∑ k ∈ T, r k z • B k) :
    (NormedSpace.exp ((-β) • M)).trace =
      (B k₀).trace *
        ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ Complex.exp (-β * z) * r k₀ z) s := by
  rw [exp_neg_smul_eq_sum_residue_basis β hMS hr_mero hres, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem k₀ hk₀]
  · ring
  · intro k hk hne
    rw [htr k hk hne, mul_zero]

end MatrixResidues

/-! ### 4. Residue Filtering, Simple Poles, and Hermitian Spectral Theory -/

section SimplePolesAndHermitian

/-- Dropping points of nonnegative meromorphic order preserves a finite residue sum. -/
theorem sum_residue_subset_of_meromorphicOrderAt_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {S₁ S₂ : Finset ℂ} (hsub : S₁ ⊆ S₂)
    (hnonneg : ∀ s ∈ S₂, s ∉ S₁ → 0 ≤ meromorphicOrderAt f s) :
    ∑ s ∈ S₂, TauCeti.Contour.residue f s = ∑ s ∈ S₁, TauCeti.Contour.residue f s :=
  (Finset.sum_subset hsub fun s hs2 hs1 ↦
    TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hnonneg s hs2 hs1)).symm

/-- Dropping analytic points preserves a finite residue sum. -/
theorem sum_residue_subset_of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {S₁ S₂ : Finset ℂ} (hsub : S₁ ⊆ S₂)
    (han : ∀ s ∈ S₂, s ∉ S₁ → AnalyticAt ℂ f s) :
    ∑ s ∈ S₂, TauCeti.Contour.residue f s = ∑ s ∈ S₁, TauCeti.Contour.residue f s :=
  sum_residue_subset_of_meromorphicOrderAt_nonneg hsub fun s hs2 hs1 ↦
    (han s hs2 hs1).meromorphicOrderAt_nonneg

/-- Two finite sets give the same residue sum if all symmetric-difference points have nonnegative
meromorphic order. -/
theorem sum_residue_eq_sum_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {S₁ S₂ : Finset ℂ}
    (h₁ : ∀ s ∈ S₁, s ∉ S₂ → 0 ≤ meromorphicOrderAt f s)
    (h₂ : ∀ s ∈ S₂, s ∉ S₁ → 0 ≤ meromorphicOrderAt f s) :
    ∑ s ∈ S₁, TauCeti.Contour.residue f s = ∑ s ∈ S₂, TauCeti.Contour.residue f s := by
  classical
  have hU₁ : ∑ s ∈ S₁ ∪ S₂, TauCeti.Contour.residue f s = ∑ s ∈ S₁, TauCeti.Contour.residue f s :=
    sum_residue_subset_of_meromorphicOrderAt_nonneg Finset.subset_union_left fun s hs hs1 ↦
      h₂ s ((Finset.mem_union.mp hs).resolve_left hs1) hs1
  have hU₂ : ∑ s ∈ S₁ ∪ S₂, TauCeti.Contour.residue f s = ∑ s ∈ S₂, TauCeti.Contour.residue f s :=
    sum_residue_subset_of_meromorphicOrderAt_nonneg Finset.subset_union_right fun s hs hs2 ↦
      h₁ s ((Finset.mem_union.mp hs).resolve_right hs2) hs2
  exact hU₁.symm.trans hU₂

/-- Simple-pole product rule: if `φ` is analytic at `z₀` and `(z - z₀) * g z → L`, then
`res [φ z * g z] z₀ = φ z₀ * L`. -/
theorem residue_mul_eq_mul_of_tendsto_sub_mul {φ g : ℂ → ℂ} {z₀ L : ℂ}
    (hφ : AnalyticAt ℂ φ z₀) (hg : MeromorphicAt g z₀)
    (hlim : Filter.Tendsto (fun z ↦ (z - z₀) * g z) (𝓝[≠] z₀) (𝓝 L)) :
    TauCeti.Contour.residue (fun z ↦ φ z * g z) z₀ = φ z₀ * L := by
  have hm : MeromorphicAt (fun z ↦ φ z * g z) z₀ := hφ.meromorphicAt.mul hg
  have hlim' : Filter.Tendsto (fun z ↦ (z - z₀) * (φ z * g z)) (𝓝[≠] z₀) (𝓝 (φ z₀ * L)) := by
    have hcongr : (fun z ↦ (z - z₀) * (φ z * g z)) = fun z ↦ φ z * ((z - z₀) * g z) := by
      ext z; ring
    rw [hcongr]
    exact (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm hlim'

/-- Simple-pole quotient rule for `φ z * (p z / q z)` when `q z₀ = 0` and `deriv q z₀ ≠ 0`. -/
theorem residue_mul_div_of_zero_deriv_ne_zero {φ p q : ℂ → ℂ} {z₀ : ℂ}
    (hφ : AnalyticAt ℂ φ z₀) (hp : AnalyticAt ℂ p z₀) (hq : AnalyticAt ℂ q z₀)
    (hq0 : q z₀ = 0) (hq' : deriv q z₀ ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ φ z * (p z / q z)) z₀ = φ z₀ * p z₀ / deriv q z₀ := by
  have hfun : (fun z ↦ φ z * (p z / q z)) = fun z ↦ (φ z * p z) / q z := by ext z; ring
  rw [hfun]
  exact TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hφ.mul hp) hq hq0 hq'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every spectral point of a finite complex matrix `M` is an isolated spectral point of
`Matrix.toEuclideanCLM M`. -/
theorem isIsolatedSpectralPoint_toEuclideanCLM (M : Matrix ι ι ℂ) {s₀ : ℂ}
    (hs₀ : s₀ ∈ spectrum ℂ M) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).IsIsolatedSpectralPoint s₀ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hspec : A.spectrum = spectrum ℂ M := by
    rw [T.spectrum_toPMap_top, spectrum_toEuclideanCLM]
  have hfin : (A.spectrum \ {s₀}).Finite := hspec ▸ M.finite_spectrum.subset Set.sdiff_subset
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl s₀ (fun h ↦ h.2 rfl)
  rw [LinearPMap.isIsolatedSpectralPoint_iff]
  refine ⟨r, hr, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ hball hzb ⟨hzs, hne⟩,
    fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hspec.symm ▸ hs₀⟩⟩

/-- Explicit eigenbasis formula for the point Riesz projection of a Hermitian matrix `H` at any
spectral point `s₀ ∈ spectrum ℂ H` (including degenerate eigenvalues). -/
theorem pointRieszProjection_toEuclideanCLM_isHermitian_apply {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {s₀ : ℂ} (hs₀ : s₀ ∈ spectrum ℂ H) (x : EuclideanSpace ℂ ι) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).pointRieszProjection s₀ x =
      ∑ i : ι, if (hH.eigenvalues i : ℂ) = s₀ then
        ⟪hH.eigenvectorBasis i, x⟫_ℂ • hH.eigenvectorBasis i else 0 := by
  classical
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hiso := isIsolatedSpectralPoint_toEuclideanCLM H hs₀
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  have hP := LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
  have heig : ∀ i : ι, A ⟨hH.eigenvectorBasis i, Submodule.mem_top⟩ =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i : EuclideanSpace ℂ ι) := fun i ↦ by
    change T (hH.eigenvectorBasis i) = (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i
    apply WithLp.ofLp_injective
    ext j
    simp [T, hH.mulVec_eigenvectorBasis, Complex.real_smul]
  have hP_eig : ∀ i : ι, A.pointRieszProjection s₀ (hH.eigenvectorBasis i) =
      if (hH.eigenvalues i : ℂ) = s₀ then hH.eigenvectorBasis i else 0 := by
    intro i
    rw [hP, LinearPMap.rieszProjection_def,
      LinearPMap.rieszIntegral_apply hC.isIn_resolventSet continuousOn_const]
    have hcongr : TauCeti.Contour.Cycle.integral
        (fun s ↦ (1 : ℂ) • A.resolvent s (hH.eigenvectorBasis i)) C =
        TauCeti.Contour.Cycle.integral
          (fun s ↦ (s - (hH.eigenvalues i : ℂ))⁻¹ •
            (hH.eigenvectorBasis i : EuclideanSpace ℂ ι)) C :=
      TauCeti.Contour.Cycle.integral_congr fun s hs ↦ by
        rw [one_smul]
        exact LinearPMap.resolvent_apply_of_apply_eq_smul
          (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
          ⟨hH.eigenvectorBasis i, Submodule.mem_top⟩ (heig i)
    have hspec_i : (hH.eigenvalues i : ℂ) ∈ A.spectrum := by
      rw [T.spectrum_toPMap_top, spectrum_toEuclideanCLM, hH.spectrum_eq_image_range]
      exact ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    have hoff_i : (hH.eigenvalues i : ℂ) ∉ TauCeti.Contour.Cycle.trace C := fun htr ↦
      (A.mem_spectrum_iff _).mp hspec_i
        (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet htr)
    have hwind := TauCeti.Contour.Cycle.windingNumber_eq_integral_of_not_mem_trace C hoff_i
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hcongr, TauCeti.Contour.Cycle.integral_smul_const]
    by_cases hi : (hH.eigenvalues i : ℂ) = s₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, hi]
      have hw1 := hC.windingNumber_eq_one s₀ (Set.mem_singleton s₀)
      rw [hi, hw1] at hwind
      have hint_eq : TauCeti.Contour.Cycle.integral (fun s : ℂ ↦ (s - s₀)⁻¹) C =
          2 * (Real.pi : ℂ) * Complex.I := by
        have hmul := congrArg ((2 * (Real.pi : ℂ) * Complex.I) * ·) hwind
        rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at hmul
        exact hmul.symm
      rw [hint_eq, smul_smul, inv_mul_cancel₀ hpi, one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have hw0 := hC.windingNumber_eq_zero _ ⟨hspec_i, hi⟩
      rw [hw0] at hwind
      have hint0 : TauCeti.Contour.Cycle.integral
          (fun s : ℂ ↦ (s - (hH.eigenvalues i : ℂ))⁻¹) C = 0 :=
        (mul_eq_zero.mp hwind.symm).resolve_left (inv_ne_zero hpi)
      rw [hint0, zero_smul, smul_zero]
  conv_lhs => rw [← hH.eigenvectorBasis.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  change _ • A.pointRieszProjection s₀ (hH.eigenvectorBasis i) = _
  rw [hP_eig i]
  split_ifs <;> simp

/-- Every spectral point `s₀ ∈ spectrum ℂ H` of a Hermitian matrix `H` is a simple spectral pole
of `Matrix.toEuclideanCLM H`. -/
theorem isSimpleSpectralPole_toEuclideanCLM_of_isHermitian {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {s₀ : ℂ} (hs₀ : s₀ ∈ spectrum ℂ H) :
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).IsSimpleSpectralPole s₀ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  refine ⟨isIsolatedSpectralPoint_toEuclideanCLM H hs₀, fun x ↦ ?_⟩
  have hAx : A ⟨A.pointRieszProjection s₀ x, Submodule.mem_top⟩ =
      s₀ • A.pointRieszProjection s₀ x := by
    change T (A.pointRieszProjection s₀ x) = s₀ • A.pointRieszProjection s₀ x
    rw [pointRieszProjection_toEuclideanCLM_isHermitian_apply hH hs₀ x, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · have hTeig : T (hH.eigenvectorBasis i) = s₀ • hH.eigenvectorBasis i := by
        apply WithLp.ofLp_injective
        ext j
        simp [T, hH.mulVec_eigenvectorBasis i, Complex.real_smul, hi]
      rw [map_smul, hTeig, smul_comm]
    · simp
  rw [← hAx]
  exact A.mem_graph ⟨A.pointRieszProjection s₀ x, Submodule.mem_top⟩

private lemma eventually_resolventSet_ball_sdiff {H : Matrix ι ι ℂ} {s₀ : ℂ} {r : ℝ}
    (hball : Metric.ball s₀ r ∩ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).spectrum = {s₀}) :
    ∀ z ∈ Metric.ball s₀ r \ {s₀}, z ∈ _root_.resolventSet ℂ H := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  intro z hz
  refine mem_resolventSet_iff_notMem_spectrum.mpr fun hzH ↦ ?_
  have hzA : z ∈ ((T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).spectrum := by
    rwa [T.spectrum_toPMap_top, spectrum_toEuclideanCLM]
  exact hz.2 (hball ▸ ⟨hz.1, hzA⟩)

/-- Every spectral point `s₀ ∈ spectrum ℂ H` of a Hermitian matrix `H` is a simple pole of the
matrix resolvent (`meromorphicOrderAt (_root_.resolvent H) s₀ = -1`). -/
theorem meromorphicOrderAt_resolvent_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {s₀ : ℂ} (hs₀ : s₀ ∈ spectrum ℂ H) :
    meromorphicOrderAt (_root_.resolvent H) s₀ = (-1 : ℤ) := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hsp := isSimpleSpectralPole_toEuclideanCLM_of_isHermitian hH hs₀
  obtain ⟨g, hg, hgne, hfg⟩ := (meromorphicOrderAt_eq_int_iff
    (LinearPMap.meromorphicAt_resolvent_of_isSimpleSpectralPole hsp)).mp
    (LinearPMap.meromorphicOrderAt_resolvent_of_isSimpleSpectralPole hsp)
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hsp.isIsolated
  have hfg_mat : _root_.resolvent H =ᶠ[𝓝[≠] s₀]
      fun z ↦ (z - s₀) ^ (-1 : ℤ) • toEuclideanCLMSymmCLM ι (g z) := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hr) {s₀}, hfg]
      with z hz hzA
    have h1 := congrArg (toEuclideanCLMSymmCLM ι) hzA
    rw [toEuclideanCLMSymmCLM_apply,
      ← toEuclideanCLM_resolvent_eq_toPMap H (eventually_resolventSet_ball_sdiff hball z hz),
      StarAlgEquiv.symm_apply_apply, map_smul] at h1
    exact h1
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_resolvent H s₀)).mpr
    ⟨fun z ↦ toEuclideanCLMSymmCLM ι (g z), (toEuclideanCLMSymmCLM ι).analyticAt _ |>.comp hg,
      ?_, hfg_mat⟩
  intro h0
  apply hgne
  have h1 := congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) h0
  dsimp only at h1
  rw [toEuclideanCLMSymmCLM_apply, StarAlgEquiv.apply_symm_apply, map_zero] at h1
  exact h1

/-- For a Hermitian matrix `H` and holomorphic `φ` on `U ⊇ spectrum ℂ H`, the residue of
`φ z • _root_.resolvent H z` at `s₀ ∈ spectrum ℂ H` is `φ s₀ • P_{s₀}`. -/
theorem residue_resolvent_isHermitian_eq_pointRieszProjection {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {s₀ : ℂ} (hs₀U : s₀ ∈ U) (hs₀ : s₀ ∈ spectrum ℂ H) :
    TauCeti.Contour.residue (fun z ↦ φ z • _root_.resolvent H z) s₀ =
      φ s₀ • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
        (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).pointRieszProjection s₀) := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  let A := (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤
  have hsp := isSimpleSpectralPole_toEuclideanCLM_of_isHermitian hH hs₀
  obtain ⟨r, hr, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hsp.isIsolated
  obtain ⟨G, hG, hdecomp⟩ := LinearPMap.exists_analyticOnNhd_resolvent_eq_simplePole hsp hr hball
  have hφ_an : AnalyticAt ℂ φ s₀ := hφ.analyticOnNhd hU s₀ hs₀U
  let Pmat : Matrix ι ι ℂ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
    (A.pointRieszProjection s₀)
  let Gmat : ℂ → Matrix ι ι ℂ := fun z ↦ toEuclideanCLMSymmCLM ι (G z)
  have hGmat_an : AnalyticAt ℂ Gmat s₀ :=
    (toEuclideanCLMSymmCLM ι).analyticAt _ |>.comp (hG s₀ (Metric.mem_ball_self hr))
  have hev : (fun z ↦ φ z • _root_.resolvent H z) =ᶠ[𝓝[≠] s₀]
      fun z ↦ (z - s₀) ^ (-1 : ℤ) • (φ z • Pmat) + φ z • Gmat z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hr) {s₀}] with z hz
    have h1 := congrArg (toEuclideanCLMSymmCLM ι) (hdecomp z hz)
    rw [toEuclideanCLMSymmCLM_apply,
      ← toEuclideanCLM_resolvent_eq_toPMap H (eventually_resolventSet_ball_sdiff hball z hz),
      StarAlgEquiv.symm_apply_apply, map_add, map_smul] at h1
    rw [h1, smul_add, smul_smul, smul_smul, zpow_neg_one, mul_comm (φ z)]
    rfl
  have h1_an : AnalyticAt ℂ (fun z ↦ φ z • Pmat) s₀ := hφ_an.smul analyticAt_const
  have h2_an : AnalyticAt ℂ (fun z ↦ φ z • Gmat z) s₀ := hφ_an.smul hGmat_an
  have h1_mero : MeromorphicAt (fun z ↦ (z - s₀) ^ (-1 : ℤ) • (φ z • Pmat)) s₀ :=
    (by fun_prop : MeromorphicAt (fun z : ℂ ↦ (z - s₀) ^ (-1 : ℤ)) s₀).smul h1_an.meromorphicAt
  rw [TauCeti.Contour.residue_congr_nhdsNE hev]
  change TauCeti.Contour.residue
    ((fun z ↦ (z - s₀) ^ (-1 : ℤ) • (φ z • Pmat)) + (fun z ↦ φ z • Gmat z)) s₀ = _
  rw [TauCeti.Contour.residue_add h1_mero h2_an.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt h2_an, add_zero,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl h1_an
      Filter.EventuallyEq.rfl]
  dsimp only [Pmat, A, T]; simp

/-- **Riesz-projection spectral decomposition** for `PaperLib.Matrix.holoCalc` of a Hermitian
matrix `H`. -/
theorem holoCalc_isHermitian_eq_sum_pointRieszProjection {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hHU : spectrum ℂ H ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ H =
      ∑ s ∈ spectrumFinset H, φ s • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
        (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).toPMap ⊤).pointRieszProjection s) := by
  rw [holoCalc_eq_sum_residue_spectrum hU hHU hφ]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsH : s ∈ spectrum ℂ H := (mem_spectrumFinset_iff H s).mp hs
  exact residue_resolvent_isHermitian_eq_pointRieszProjection hH hU hφ (hHU hsH) hsH

/-- **Eigenbasis diagonalization** for `PaperLib.Matrix.holoCalc` of a Hermitian matrix `H`. -/
theorem holoCalc_isHermitian_eq_eigenbasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hHU : spectrum ℂ H ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    PaperLib.Matrix.holoCalc U φ H =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ φ (hH.eigenvalues i)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hVinv : V⁻¹ = star V :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hVunit : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det V).mp (Unitary.isUnit_coe (U := hH.eigenvectorUnitary))
  have hHdiag : H = V * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * V⁻¹ := by
    rw [hVinv]; exact hH.spectral_theorem
  have hd : ∀ i : ι, (hH.eigenvalues i : ℂ) ∈ U := fun i ↦
    hHU (hH.spectrum_eq_image_range ▸ ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩)
  rw [PaperLib.Matrix.holoCalc_eq_of_diagonalizable hU hVunit hHdiag hd hφ, hVinv]

/-- **Eigenbasis diagonalization** of `NormedSpace.exp ((-β) • H)` for Hermitian `H`. -/
theorem exp_neg_smul_isHermitian_eq_eigenbasis (β : ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp ((-β) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ Complex.exp (-β * (hH.eigenvalues i : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [exp_neg_smul_eq_holoCalc β isOpen_univ (subset_univ _)]
  exact holoCalc_isHermitian_eq_eigenbasis hH isOpen_univ (subset_univ _)
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-β))).differentiableOn)

/-- **Partition function (`Z = tr exp (-β H)`)** of a Hermitian Hamiltonian `H` equals
`∑ i, exp (-β * λᵢ)`. -/
theorem trace_exp_neg_smul_isHermitian (β : ℂ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp ((-β) • H)).trace = ∑ i : ι, Complex.exp (-β * (hH.eigenvalues i : ℂ)) := by
  let V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [exp_neg_smul_isHermitian_eq_eigenbasis β hH,
    Matrix.trace_mul_comm (V * Matrix.diagonal _), ← mul_assoc,
    show star V * V = (1 : Matrix ι ι ℂ) from Unitary.coe_star_mul_self hH.eigenvectorUnitary,
    one_mul, Matrix.trace_diagonal]

end SimplePolesAndHermitian

end Papers.arxiv_2509_08600

end
