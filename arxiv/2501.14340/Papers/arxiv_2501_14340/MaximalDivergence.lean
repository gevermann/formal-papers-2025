module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2501_14340.ClassicalDivergence

import Papers.arxiv_2501_14340.OperatorConvexity
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Quantum Channels, Quantum $f$-Divergences, and Explicit Maximal Divergence Theorem

This module formalizes Sections I and II.A of Dimitri Lanier, Julien Béguinot, and Olivier Rioul
(`arXiv:2501.14340v1`):

1. **Quantum channels (`IsQuantumChannel`)**: completely positive trace-preserving linear maps
   between finite-dimensional complex matrix algebras, Kraus-operator construction, equivalence
   with `Matrix.IsCPTP`, preservation of positivity, Hermiticity, and density matrices, and
   trace-norm contractivity via Jordan decomposition.
2. **Quantum $f$-divergences (`IsQuantumFDivergence`, `IsQuantumFDivergenceEReal`)**:
   nonnegative divergence measures coinciding with classical $f$-divergence on commuting states
   and satisfying the quantum data-processing inequality.
3. **Maximal quantum $f$-divergence (`maxFDivergence`) and Theorem 1 (`theorem_maintheo`)**:
   explicit classical distributions `maxDivDistR`, `maxDivDistS`, classical states `maxDivStateR`,
   `maxDivStateS`, and reverse channel `maxDivChannel` achieving
   $D_f^{\max}(\rho \| \sigma) = D_f(r \| s)$ and
   $D_f(\rho \| \sigma) \le D_f^{\max}(\rho \| \sigma)$.

## Main declarations

- `Papers.arxiv_2501_14340.IsQuantumChannel`,
  `Papers.arxiv_2501_14340.isQuantumChannel_def`,
  `Papers.arxiv_2501_14340.isQuantumChannel_id`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.comp`,
  `Papers.arxiv_2501_14340.isQuantumChannel_iff_isCPTP`,
  `Papers.arxiv_2501_14340.isQuantumChannel_of_kraus`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.posSemidef`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.isHermitian`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.isDensityMatrix`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.traceNorm_le`,
  `Papers.arxiv_2501_14340.IsQuantumChannel.traceNorm_sub_le`.
- `Papers.arxiv_2501_14340.IsQuantumFDivergence`,
  `Papers.arxiv_2501_14340.isQuantumFDivergence_def`,
  `Papers.arxiv_2501_14340.IsQuantumFDivergenceEReal`,
  `Papers.arxiv_2501_14340.isQuantumFDivergenceEReal_def`.
- `Papers.arxiv_2501_14340.maxFDivergence`,
  `Papers.arxiv_2501_14340.maxFDivergence_def`,
  `Papers.arxiv_2501_14340.maxFDivergence_eq_sqrt_inv`,
  `Papers.arxiv_2501_14340.maxFDivergence_eq_re_trace_sigma_mul`,
  `Papers.arxiv_2501_14340.relOp`, `Papers.arxiv_2501_14340.relOp_def`,
  `Papers.arxiv_2501_14340.relOp_isHermitian`, `Papers.arxiv_2501_14340.relOp_posSemidef`,
  `Papers.arxiv_2501_14340.posSemidef_hermitian_mul_mul`,
  `Papers.arxiv_2501_14340.cfc_sqrt_mul_inv`, `Papers.arxiv_2501_14340.cfc_sqrt_inv_mul`,
  `Papers.arxiv_2501_14340.cfc_sqrt_inv_sq`,
  `Papers.arxiv_2501_14340.conjugate_cfc_sqrt_relOp`,
  `Papers.arxiv_2501_14340.trace_sigma_mul_relOp`.
- `Papers.arxiv_2501_14340.rankOneProj`, `Papers.arxiv_2501_14340.rankOneProj_def`,
  `Papers.arxiv_2501_14340.rankOneProj_apply`,
  `Papers.arxiv_2501_14340.rankOneProj_posSemidef`,
  `Papers.arxiv_2501_14340.rankOneProj_isHermitian`,
  `Papers.arxiv_2501_14340.rankOneProj_mul_rankOneProj`,
  `Papers.arxiv_2501_14340.rankOneProj_mul_self`,
  `Papers.arxiv_2501_14340.rankOneProj_mul_of_inner_eq_zero`,
  `Papers.arxiv_2501_14340.sum_rankOneProj_eq_one`,
  `Papers.arxiv_2501_14340.trace_mul_rankOneProj`,
  `Papers.arxiv_2501_14340.rankOneProj_mul_matrix_mul_rankOneProj`,
  `Papers.arxiv_2501_14340.posDef_eigenvalues_pos`,
  `Papers.arxiv_2501_14340.eq_sum_rankOneProj_of_eig`,
  `Papers.arxiv_2501_14340.trace_rankOneProj_orthonormal`,
  `Papers.arxiv_2501_14340.trace_sum_rankOneProj`,
  `Papers.arxiv_2501_14340.isDensityMatrix_sum_rankOneProj`,
  `Papers.arxiv_2501_14340.cfc_eq_sum_rankOneProj`,
  `Papers.arxiv_2501_14340.isHermitian_eq_sum_rankOneProj`,
  `Papers.arxiv_2501_14340.maxFDivergence_eq_classicalFDiv_of_commute`.
- `Papers.arxiv_2501_14340.maxDivDistS`, `Papers.arxiv_2501_14340.maxDivDistR`,
  `Papers.arxiv_2501_14340.maxDivStateS`, `Papers.arxiv_2501_14340.maxDivStateR`,
  `Papers.arxiv_2501_14340.maxDivKrausOp`, `Papers.arxiv_2501_14340.maxDivChannel`,
  `Papers.arxiv_2501_14340.maxDivDistS_pos`,
  `Papers.arxiv_2501_14340.isProbDist_maxDivDistS`,
  `Papers.arxiv_2501_14340.isProbDist_maxDivDistR`,
  `Papers.arxiv_2501_14340.isDensityMatrix_maxDivStateS`,
  `Papers.arxiv_2501_14340.posDef_maxDivStateS`,
  `Papers.arxiv_2501_14340.isDensityMatrix_maxDivStateR`,
  `Papers.arxiv_2501_14340.maxFDivergence_eq_classicalFDiv_maxDivDist`,
  `Papers.arxiv_2501_14340.maxFDivergence_nonneg`,
  `Papers.arxiv_2501_14340.isQuantumChannel_maxDivChannel`,
  `Papers.arxiv_2501_14340.maxDivChannel_apply_stateS`,
  `Papers.arxiv_2501_14340.maxDivChannel_apply_stateR`,
  `Papers.arxiv_2501_14340.maxFDivergence_maxDivState`,
  `Papers.arxiv_2501_14340.theorem_maintheo`,
  `Papers.arxiv_2501_14340.theorem_maintheo_ereal`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2501.14340v1`):
- Section I, Definition 2 (Eq. (3), lines 168–178): `IsQuantumChannel`, `IsQuantumFDivergence`,
  `IsQuantumFDivergenceEReal`.
- Section II.A, Theorem 1 (Eqs. (4)–(17), lines 196–281):
  `maxFDivergence`, `relOp`, `rankOneProj`, `maxDivDistS`, `maxDivDistR`, `maxDivStateS`,
  `maxDivStateR`, `maxDivKrausOp`, `maxDivChannel`, `theorem_maintheo`, `theorem_maintheo_ereal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_14340

open ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Section 1: Quantum Channels -/

section QuantumChannel

/-- A linear map `W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is a **quantum channel** (completely
positive and trace-preserving) if all matrix amplifications preserve positivity in
`CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)` and `W` preserves matrix trace. -/
def IsQuantumChannel {n m : Type*} [Fintype n] [Fintype m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M →
    0 ≤ M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
      (W.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap))) ∧
  ∀ ρ : Matrix n n ℂ, (W ρ).trace = ρ.trace

/-- Definitional characterization of `IsQuantumChannel`. -/
theorem isQuantumChannel_def {n m : Type*} [Fintype n] [Fintype m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsQuantumChannel W ↔
      (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M →
        0 ≤ M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
          (W.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap))) ∧
      ∀ ρ : Matrix n n ℂ, (W ρ).trace = ρ.trace := by exact Iff.rfl

/-- The identity linear map on `Matrix n n ℂ` is a quantum channel. -/
@[simp]
theorem isQuantumChannel_id {n : Type*} [Fintype n] :
    IsQuantumChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  refine ⟨fun k M hM ↦ ?_, fun _ ↦ rfl⟩
  have hmap : M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
      ((LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ).comp
        CStarMatrix.ofMatrixₗ.symm.toLinearMap)) = M := by ext; rfl
  exact hmap ▸ hM

/-- Composition of two quantum channels is a quantum channel. -/
theorem IsQuantumChannel.comp {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {W₁ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ} {W₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hW₁ : IsQuantumChannel W₁) (hW₂ : IsQuantumChannel W₂) :
    IsQuantumChannel (W₁.comp W₂) := by
  refine ⟨fun k M hM ↦ ?_, fun ρ ↦ (hW₁.2 (W₂ ρ)).trans (hW₂.2 ρ)⟩
  have hmap : M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
      ((W₁.comp W₂).comp CStarMatrix.ofMatrixₗ.symm.toLinearMap)) =
      (M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
        (W₂.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap))).map
        (CStarMatrix.ofMatrixₗ.toLinearMap.comp
          (W₁.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap)) := by ext; rfl
  exact hmap ▸ hW₁.1 k _ (hW₂.1 k M hM)

/-- On square matrix algebras, `IsQuantumChannel` coincides with `Matrix.IsCPTP`. -/
theorem isQuantumChannel_iff_isCPTP {n : Type*} [Fintype n]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQuantumChannel W ↔ Matrix.IsCPTP W := by exact Iff.rfl

/-- Any linear map given by a finite rectangular Kraus operator sum
`W(ρ) = ∑ s, K_s ρ K_sᴴ` with `∑ s, K_sᴴ K_s = 1` is a quantum channel. -/
theorem isQuantumChannel_of_kraus {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Fintype m] {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (K : ι → Matrix m n ℂ)
    (hK : ∑ s : ι, (K s)ᴴ * K s = 1)
    (hW : ∀ ρ : Matrix n n ℂ, W ρ = ∑ s : ι, K s * ρ * (K s)ᴴ) :
    IsQuantumChannel W := by
  refine ⟨fun k M hM ↦ ?_, fun ρ ↦ ?_⟩
  · let L : ι → CStarMatrix n m ℂ := fun s ↦ CStarMatrix.ofMatrix (K s)ᴴ
    have hmap : M.map (CStarMatrix.ofMatrixₗ.toLinearMap.comp
        (W.comp CStarMatrix.ofMatrixₗ.symm.toLinearMap)) = M.map (CStarMatrix.krausMap L) := by
      ext p q i j
      simp only [CStarMatrix.map_apply, CStarMatrix.krausMap_apply, CStarMatrix.sum_apply]
      have hentry := congrArg (fun Z ↦ Z i j) (hW (CStarMatrix.ofMatrix.symm (M p q)))
      simp only [Matrix.sum_apply] at hentry
      change (W (CStarMatrix.ofMatrix.symm (M p q))) i j = _
      rw [hentry]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (K s * CStarMatrix.ofMatrix.symm (M p q) * (K s)ᴴ) i j =
        ∑ a : n, (∑ b : n, star (L s b i) * M p q b a) * L s a j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, CStarMatrix.ofMatrix_apply,
        star_star]
      rfl
    exact hmap ▸ (CStarMatrix.krausMap L).map_cstarMatrix_nonneg M hM
  · rw [hW ρ, Matrix.trace_sum]
    calc
      ∑ s : ι, (K s * ρ * (K s)ᴴ).trace
        = ∑ s : ι, ((K s)ᴴ * K s * ρ).trace :=
          Finset.sum_congr rfl fun s _ ↦ Matrix.trace_mul_cycle _ _ _
      _ = ((∑ s : ι, (K s)ᴴ * K s) * ρ).trace := by rw [← Matrix.trace_sum, ← Matrix.sum_mul]
      _ = ρ.trace := by rw [hK, Matrix.one_mul]

/-- Quantum channels preserve positive semidefiniteness. -/
theorem IsQuantumChannel.posSemidef {n m : Type*} [Fintype n] [Fintype m]
    {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hW : IsQuantumChannel W)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : (W ρ).PosSemidef := by
  let M : CStarMatrix (Fin 1) (Fin 1) (CStarMatrix n n ℂ) :=
    CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.ofMatrix ρ
  have hM : 0 ≤ M := by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
    exact hρ.submatrix Prod.snd
  have hWM := hW.1 1 M hM
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
    at hWM
  exact hWM.submatrix (fun i : m ↦ ((0 : Fin 1), i))

private lemma jordanDecomp {n : Type*} [Fintype n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ Hpos Hneg : Matrix n n ℂ, Hpos.PosSemidef ∧ Hneg.PosSemidef ∧ Hpos - Hneg = H ∧
      RCLike.re Hpos.trace + RCLike.re Hneg.trace = H.traceNorm := by
  classical
  let Hpos : Matrix n n ℂ := cfc (fun x : ℝ ↦ max x 0) H
  let Hneg : Matrix n n ℂ := cfc (fun x : ℝ ↦ max (-x) 0) H
  refine ⟨Hpos, Hneg,
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right x 0),
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right (-x) 0), ?_, ?_⟩
  · rw [← cfc_sub (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) H
      (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _)]
    have hid : (fun x : ℝ ↦ max x 0 - max (-x) 0) = (fun x ↦ x) := by
      funext x
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    rw [hid, cfc_id' ℝ H hH.isSelfAdjoint]
  · rw [hH.traceNorm_eq_sum_abs_eigenvalues]
    simp only [Hpos, Hneg, hH.trace_cfc, map_sum, RCLike.ofReal_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (hH.eigenvalues i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), add_zero, abs_of_nonneg hi]
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_add, abs_of_nonpos hi]

/-- Quantum channels preserve Hermiticity via Jordan decomposition `H = Δ₊ - Δ₋`. -/
theorem IsQuantumChannel.isHermitian {n m : Type*} [Fintype n] [Fintype m]
    {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hW : IsQuantumChannel W)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : (W H).IsHermitian := by
  obtain ⟨Hpos, Hneg, hHpos, hHneg, hsub, _⟩ := jordanDecomp hH
  rw [← hsub, map_sub]
  exact (hW.posSemidef hHpos).isHermitian.sub (hW.posSemidef hHneg).isHermitian

/-- Quantum channels map density matrices to density matrices. -/
theorem IsQuantumChannel.isDensityMatrix {n m : Type*} [Fintype n] [Fintype m]
    {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hW : IsQuantumChannel W)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) : (W ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hW.posSemidef hρ.posSemidef, (hW.2 ρ).trans hρ.trace⟩

/-- Trace-norm contractivity of quantum channels on Hermitian matrices. -/
theorem IsQuantumChannel.traceNorm_le {n m : Type*} [Fintype n] [Fintype m]
    {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hW : IsQuantumChannel W)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : (W H).traceNorm ≤ H.traceNorm := by
  obtain ⟨Hpos, Hneg, hHpos, hHneg, hsub, hsum_tr⟩ := jordanDecomp hH
  calc
    (W H).traceNorm = (W Hpos + (-W Hneg)).traceNorm := by
      rw [← hsub, map_sub, sub_eq_add_neg]
    _ ≤ (W Hpos).traceNorm + (-W Hneg).traceNorm := Matrix.traceNorm_add_le _ _
    _ = RCLike.re (W Hpos).trace + RCLike.re (W Hneg).trace := by
      rw [Matrix.traceNorm_neg, (hW.posSemidef hHpos).traceNorm_eq_re_trace,
        (hW.posSemidef hHneg).traceNorm_eq_re_trace]
    _ = H.traceNorm := by rw [hW.2 Hpos, hW.2 Hneg, hsum_tr]

/-- Trace-norm contractivity on differences of Hermitian matrices: `‖W(ρ) - W(σ)‖₁ ≤ ‖ρ - σ‖₁`. -/
theorem IsQuantumChannel.traceNorm_sub_le {n m : Type*} [Fintype n] [Fintype m]
    {W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hW : IsQuantumChannel W)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (W ρ - W σ).traceNorm ≤ (ρ - σ).traceNorm := by
  rw [← map_sub]; exact hW.traceNorm_le (hρ.sub hσ)

end QuantumChannel

/-! ### Section 2: Quantum $f$-Divergences (Definition 2) -/

section QuantumFDivergence

/-- A real-valued **quantum $f$-divergence** `D` is a nonnegative functional on pairs `(ρ, σ)` of
density matrices (with `σ` positive definite) that agrees with `classicalFDiv f` on commuting
states and satisfies the quantum data-processing inequality under all quantum channels. -/
def IsQuantumFDivergence.{u} (f : ℝ → ℝ)
    (D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ) : Prop :=
  (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
    ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → 0 ≤ D ρ σ) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
    ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → Commute ρ σ →
    ∀ (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
      (∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i) →
      (∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) → D ρ σ = classicalFDiv f p q) ∧
  (∀ {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ), IsQuantumChannel W →
    ∀ (ρ σ : Matrix n n ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix →
      σ.PosDef → (W σ).PosDef → D (W ρ) (W σ) ≤ D ρ σ)

/-- Definitional characterization of `IsQuantumFDivergence`. -/
@[simp, grind =]
theorem isQuantumFDivergence_def.{u} (f : ℝ → ℝ)
    (D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ) :
    IsQuantumFDivergence f D ↔
      (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
        ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → 0 ≤ D ρ σ) ∧
      (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
        ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → Commute ρ σ →
        ∀ (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
          (∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i) →
          (∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) → D ρ σ = classicalFDiv f p q) ∧
      (∀ {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ), IsQuantumChannel W →
        ∀ (ρ σ : Matrix n n ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix →
          σ.PosDef → (W σ).PosDef → D (W ρ) (W σ) ≤ D ρ σ) := by exact Iff.rfl

/-- Nonnegativity of a quantum $f$-divergence. -/
theorem IsQuantumFDivergence.nonneg.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence f D) {n : Type u} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    0 ≤ D ρ σ := hD.1 ρ σ hρ hσ hσ_pos

/-- Reduction of a quantum $f$-divergence to `classicalFDiv` on commuting states. -/
theorem IsQuantumFDivergence.commute_eq.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence f D) {n : Type u} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hcomm : Commute ρ σ) (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ)
    (hp : ∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i)
    (hq : ∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) :
    D ρ σ = classicalFDiv f p q := hD.2.1 ρ σ hρ hσ hσ_pos hcomm u p q hp hq

/-- Data-processing inequality for a quantum $f$-divergence. -/
theorem IsQuantumFDivergence.dpi.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence f D)
    {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) (hWσ_pos : (W σ).PosDef) :
    D (W ρ) (W σ) ≤ D ρ σ := hD.2.2 W hW ρ σ hρ hσ hσ_pos hWσ_pos

/-- An extended-real (`EReal`) **quantum $f$-divergence** defined on all pairs of density
matrices `(ρ, σ)` without requiring invertibility of `σ` in nonnegativity or data processing. -/
def IsQuantumFDivergenceEReal.{u} (f : ℝ → ℝ)
    (D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal) : Prop :=
  (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
    ρ.IsDensityMatrix → σ.IsDensityMatrix → 0 ≤ D ρ σ) ∧
  (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
    ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → Commute ρ σ →
    ∀ (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
      (∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i) →
      (∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) →
      D ρ σ = (classicalFDiv f p q : EReal)) ∧
  (∀ {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ), IsQuantumChannel W →
    ∀ (ρ σ : Matrix n n ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix → D (W ρ) (W σ) ≤ D ρ σ)

/-- Definitional characterization of `IsQuantumFDivergenceEReal`. -/
@[simp, grind =]
theorem isQuantumFDivergenceEReal_def.{u} (f : ℝ → ℝ)
    (D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal) :
    IsQuantumFDivergenceEReal f D ↔
      (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
        ρ.IsDensityMatrix → σ.IsDensityMatrix → 0 ≤ D ρ σ) ∧
      (∀ {n : Type u} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ),
        ρ.IsDensityMatrix → σ.IsDensityMatrix → σ.PosDef → Commute ρ σ →
        ∀ (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ),
          (∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i) →
          (∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) →
          D ρ σ = (classicalFDiv f p q : EReal)) ∧
      (∀ {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
        (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ), IsQuantumChannel W →
        ∀ (ρ σ : Matrix n n ℂ), ρ.IsDensityMatrix → σ.IsDensityMatrix →
          D (W ρ) (W σ) ≤ D ρ σ) := by exact Iff.rfl

/-- Nonnegativity of an `EReal`-valued quantum $f$-divergence. -/
theorem IsQuantumFDivergenceEReal.nonneg.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal f D) {n : Type u} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ D ρ σ := hD.1 ρ σ hρ hσ

/-- Reduction of an `EReal`-valued quantum $f$-divergence to `classicalFDiv` on commuting
states. -/
theorem IsQuantumFDivergenceEReal.commute_eq.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal f D) {n : Type u} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef)
    (hcomm : Commute ρ σ) (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ)
    (hp : ∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i)
    (hq : ∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) :
    D ρ σ = (classicalFDiv f p q : EReal) := hD.2.1 ρ σ hρ hσ hσ_pos hcomm u p q hp hq

/-- Data-processing inequality for an `EReal`-valued quantum $f$-divergence. -/
theorem IsQuantumFDivergenceEReal.dpi.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal f D)
    {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (W : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hW : IsQuantumChannel W)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    D (W ρ) (W σ) ≤ D ρ σ := hD.2.2 W hW ρ σ hρ hσ

end QuantumFDivergence

/-! ### Section 3: Maximal Quantum $f$-Divergence and Theorem 1 -/

section MaximalDivergence

/-- **Maximal quantum $f$-divergence**
`D_f^{max}(ρ ‖ σ) = Re Tr(σ^{1/2} f(σ^{-1/2} ρ σ^{-1/2}) σ^{1/2})`. -/
noncomputable def maxFDivergence (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  RCLike.re (CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ).trace

/-- Definitional unfolding of `maxFDivergence`. -/
theorem maxFDivergence_def (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    maxFDivergence f ρ σ =
      RCLike.re (CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ).trace := by
  rfl

/-- Rewriting `(CFC.sqrt σ)⁻¹` as `CFC.sqrt σ⁻¹` in `maxFDivergence` for positive definite `σ`. -/
theorem maxFDivergence_eq_sqrt_inv (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    maxFDivergence f ρ σ =
      RCLike.re (CFC.sqrt σ * cfc f (CFC.sqrt σ⁻¹ * ρ * CFC.sqrt σ⁻¹) * CFC.sqrt σ).trace := by
  rw [maxFDivergence_def, hσ.posSemidef.inv_sqrt]

/-- Cyclic trace form `D_f^{max}(ρ ‖ σ) = Re Tr(σ f(σ^{-1/2} ρ σ^{-1/2}))` for positive `σ`. -/
theorem maxFDivergence_eq_re_trace_sigma_mul (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    maxFDivergence f ρ σ =
      RCLike.re (σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹)).trace := by
  rw [maxFDivergence_def, hσ.posSemidef.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm]

/-- Relative operator `σ^{-1/2} ρ σ^{-1/2}`. -/
noncomputable def relOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹

/-- Definitional unfolding of `relOp`. -/
theorem relOp_def {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    relOp ρ σ = (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹ := by rfl

/-- `relOp H σ` is Hermitian whenever `H` is Hermitian. -/
theorem relOp_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (σ : Matrix n n ℂ) :
    (relOp H σ).IsHermitian := by
  have hh : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian
  have heq : (CFC.sqrt σ)⁻¹ * H * (CFC.sqrt σ)⁻¹ = ((CFC.sqrt σ)⁻¹)ᴴ * H * (CFC.sqrt σ)⁻¹ := by
    rw [hh.eq]
  rw [relOp_def, heq]; exact Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt σ)⁻¹ hH

private lemma posSemidef_conj_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (σ : Matrix n n ℂ) :
    ((CFC.sqrt σ)⁻¹ * A * (CFC.sqrt σ)⁻¹).PosSemidef := by
  have hh : ((CFC.sqrt σ)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).inv.isHermitian
  have heq : (CFC.sqrt σ)⁻¹ * A * (CFC.sqrt σ)⁻¹ = ((CFC.sqrt σ)⁻¹)ᴴ * A * (CFC.sqrt σ)⁻¹ := by
    rw [hh.eq]
  rw [heq]; exact hA.conjTranspose_mul_mul_same (CFC.sqrt σ)⁻¹

/-- `B * A * B` is positive semidefinite whenever `A` is positive semidefinite and `B` is
Hermitian. -/
theorem posSemidef_hermitian_mul_mul {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (B * A * B).PosSemidef := by
  have heq : B * A * B = Bᴴ * A * B := by rw [hB.eq]
  rw [heq]; exact hA.conjTranspose_mul_mul_same B

/-- `relOp ρ σ` is positive semidefinite whenever `ρ` is positive semidefinite. -/
theorem relOp_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ) :
    (relOp ρ σ).PosSemidef := posSemidef_conj_inv_sqrt hρ σ

private lemma isUnit_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : IsUnit (CFC.sqrt σ) :=
  hσ.isStrictlyPositive.isUnit_cfcSqrt σ

/-- Right inverse identity `σ^{1/2} σ^{-1/2} = 1` for positive definite `σ`. -/
theorem cfc_sqrt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : CFC.sqrt σ * (CFC.sqrt σ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt σ) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hσ))

/-- Left inverse identity `σ^{-1/2} σ^{1/2} = 1` for positive definite `σ`. -/
theorem cfc_sqrt_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : (CFC.sqrt σ)⁻¹ * CFC.sqrt σ = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt σ) ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hσ))

/-- Square of the inverse square root: `σ^{-1/2} σ^{-1/2} = σ⁻¹` for positive definite `σ`. -/
theorem cfc_sqrt_inv_sq {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹ = σ⁻¹ := by
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hmul : σ * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹) = 1 := by
    calc
      σ * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹)
        = (CFC.sqrt σ * CFC.sqrt σ) * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹) := by
          nth_rw 1 [← hss]
      _ = CFC.sqrt σ * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) * (CFC.sqrt σ)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cfc_sqrt_mul_inv hσ, Matrix.mul_one, cfc_sqrt_mul_inv hσ]
  calc
    (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹
      = σ⁻¹ * (σ * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul σ hdet, Matrix.one_mul]
    _ = σ⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Recovery identity `σ^{1/2} (σ^{-1/2} ρ σ^{-1/2}) σ^{1/2} = ρ` for positive definite `σ`. -/
theorem conjugate_cfc_sqrt_relOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    CFC.sqrt σ * ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ = ρ := by
  calc
    CFC.sqrt σ * ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ
      = (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) * ρ * ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) := by
        simp only [Matrix.mul_assoc]
    _ = ρ := by rw [cfc_sqrt_mul_inv hσ, cfc_sqrt_inv_mul hσ, Matrix.one_mul, Matrix.mul_one]

/-- Trace identity `Tr(σ · relOp ρ σ) = Tr(ρ)` for positive definite `σ`. -/
theorem trace_sigma_mul_relOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    (σ * relOp ρ σ).trace = ρ.trace := by
  have hss : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  calc
    (σ * relOp ρ σ).trace
      = ((CFC.sqrt σ * CFC.sqrt σ) * ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹)).trace := by
        rw [relOp_def]; nth_rw 1 [← hss]
    _ = (CFC.sqrt σ * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) * ρ * (CFC.sqrt σ)⁻¹).trace := by
        simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt σ * ρ * (CFC.sqrt σ)⁻¹).trace := by
        rw [cfc_sqrt_mul_inv hσ, Matrix.mul_one]
    _ = ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * ρ)).trace := Matrix.trace_mul_comm _ _
    _ = (((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) * ρ).trace := by rw [Matrix.mul_assoc]
    _ = ρ.trace := by rw [cfc_sqrt_inv_mul hσ, Matrix.one_mul]

/-- Rank-one matrix `|v⟩⟨v|` associated with a vector `v : EuclideanSpace ℂ n`. -/
def rankOneProj {n : Type*} (v : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

/-- Definitional unfolding of `rankOneProj`. -/
theorem rankOneProj_def {n : Type*} (v : EuclideanSpace ℂ n) :
    rankOneProj v = Matrix.of fun i j ↦ v i * star (v j) := by rfl

/-- Entrywise evaluation of `rankOneProj v`. -/
@[simp, grind =]
theorem rankOneProj_apply {n : Type*} (v : EuclideanSpace ℂ n) (i j : n) :
    rankOneProj v i j = v i * star (v j) := by rfl

/-- Every rank-one projector `|v⟩⟨v|` is positive semidefinite. -/
theorem rankOneProj_posSemidef {n : Type*} (v : EuclideanSpace ℂ n) :
    (rankOneProj v).PosSemidef := by
  have h : rankOneProj v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by ext i j; rfl
  rw [h]; exact Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- Every rank-one projector `|v⟩⟨v|` is Hermitian. -/
theorem rankOneProj_isHermitian {n : Type*} (v : EuclideanSpace ℂ n) :
    (rankOneProj v).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Product of two rank-one projectors: `|u⟩⟨u| |v⟩⟨v| = ⟨u, v⟩ |u⟩⟨v|`. -/
theorem rankOneProj_mul_rankOneProj {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n) :
    rankOneProj u * rankOneProj v = ⟪u, v⟫_ℂ • Matrix.of fun i j ↦ u i * star (v j) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring_nf

/-- Self-product of a rank-one projector: `(|u⟩⟨u|)² = ⟨u, u⟩ |u⟩⟨u|`. -/
theorem rankOneProj_mul_self {n : Type*} [Fintype n] (u : EuclideanSpace ℂ n) :
    rankOneProj u * rankOneProj u = ⟪u, u⟫_ℂ • rankOneProj u := by
  rw [rankOneProj_mul_rankOneProj]; rfl

/-- Orthogonality of rank-one projectors: `⟨u, v⟩ = 0 → |u⟩⟨u| |v⟩⟨v| = 0`. -/
theorem rankOneProj_mul_of_inner_eq_zero {n : Type*} [Fintype n] {u v : EuclideanSpace ℂ n}
    (h : ⟪u, v⟫_ℂ = 0) : rankOneProj u * rankOneProj v = 0 := by
  rw [rankOneProj_mul_rankOneProj, h, zero_smul]

private lemma toEuclideanLin_rankOneProj {n : Type*} [Fintype n] [DecidableEq n]
    (v x : EuclideanSpace ℂ n) : (rankOneProj v).toEuclideanLin x = ⟪v, x⟫_ℂ • v := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    rankOneProj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- Completeness relation `∑ i, |u_i⟩⟨u_i| = 1` for an orthonormal basis `u`. -/
theorem sum_rankOneProj_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    ∑ i : n, rankOneProj (u i) = 1 := by
  apply Matrix.toEuclideanLin.injective; ext x i
  simp only [map_sum, LinearMap.sum_apply, toEuclideanLin_rankOneProj]
  have hrepr := congr_fun (congrArg WithLp.ofLp (u.sum_repr x)) i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, OrthonormalBasis.repr_apply_apply] using hrepr

/-- Trace pairing `Tr(A |v⟩⟨v|) = ⟨v, A v⟩`. -/
theorem trace_mul_rankOneProj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (A * rankOneProj v).trace = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneProj_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf

/-- Sandwich identity `|v⟩⟨v| A |v⟩⟨v| = ⟨v, A v⟩ |v⟩⟨v|`. -/
theorem rankOneProj_mul_matrix_mul_rankOneProj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    rankOneProj v * A * rankOneProj v = ⟪v, A.toEuclideanLin v⟫_ℂ • rankOneProj v := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring_nf

private lemma inner_toEuclideanLin_eq_star_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ⟪v, A.toEuclideanLin v⟫_ℂ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) :=
  (EuclideanSpace.inner_eq_star_dotProduct v (A.toEuclideanLin v)).trans (dotProduct_comm _ _)

private lemma orthonormal_inner_self {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i : n) : ⟪u i, u i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 i]; simp

private lemma ofReal_smul_matrix {n : Type*} (r : ℝ) (M : Matrix n n ℂ) :
    (r : ℂ) • M = r • M := by ext i j; simp [Complex.real_smul]

/-- The quadratic form `⟪v, A v⟫` of a Hermitian matrix `A` equals its real part coerced to `ℂ`. -/
theorem inner_hermitian_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ n) :
    ((RCLike.re ⟪v, A.toEuclideanLin v⟫_ℂ : ℝ) : ℂ) = ⟪v, A.toEuclideanLin v⟫_ℂ := by
  apply Complex.ext
  · simp
  · have hconj : starRingEnd ℂ ⟪v, A.toEuclideanLin v⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ := by
      rw [inner_conj_symm]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hA v v
    simpa using (Complex.conj_eq_iff_im.mp hconj).symm

/-- Every eigenvalue of a positive definite matrix in an orthonormal eigenbasis is strictly
positive. -/
theorem posDef_eigenvalues_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (q : n → ℝ) (hq : ∀ i, A.toEuclideanLin (u i) = (q i : ℂ) • u i) (i : n) : 0 < q i := by
  have hui : (u i).ofLp ≠ 0 := fun h0 ↦ u.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  have hre := hA.re_dotProduct_pos hui
  rw [← inner_toEuclideanLin_eq_star_dotProduct] at hre
  simpa [hq i, inner_smul_right, orthonormal_inner_self u i] using hre

/-- Spectral rank-one expansion `A = ∑ i, c_i |u_i⟩⟨u_i|` from an orthonormal eigenbasis. -/
theorem eq_sum_rankOneProj_of_eig {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (c : n → ℝ)
    (hc : ∀ i, A.toEuclideanLin (u i) = (c i : ℂ) • u i) :
    A = ∑ i, (c i : ℂ) • rankOneProj (u i) := by
  apply Matrix.toEuclideanLin.injective; refine u.toBasis.ext fun j ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, hc j, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, toEuclideanLin_rankOneProj]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [u.orthonormal.2 hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma mul_sum_rankOneProj {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (a b : n → ℝ) :
    (∑ i, (a i : ℂ) • rankOneProj (u i)) * (∑ j, (b j : ℂ) • rankOneProj (u j)) =
      ∑ i, ((a i * b i : ℝ) : ℂ) • rankOneProj (u i) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rankOneProj_mul_self,
      orthonormal_inner_self u i, one_smul, Complex.ofReal_mul]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      rankOneProj_mul_of_inner_eq_zero (u.orthonormal.2 (Ne.symm hji)), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Unit trace `Tr(|u_i⟩⟨u_i|) = 1` for vectors in an orthonormal basis. -/
theorem trace_rankOneProj_orthonormal {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (i : n) : (rankOneProj (u i)).trace = 1 := by
  classical
  rw [← Matrix.one_mul (rankOneProj (u i)), trace_mul_rankOneProj]; simp

/-- Trace of a real-weighted sum of orthonormal rank-one projectors:
`Tr(∑ i, w_i |u_i⟩⟨u_i|) = ∑ i, w_i`. -/
theorem trace_sum_rankOneProj {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (w : n → ℝ) :
    (∑ i, (w i : ℂ) • rankOneProj (u i)).trace = ((∑ i, w i : ℝ) : ℂ) := by
  rw [Matrix.trace_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.trace_smul, smul_eq_mul, trace_rankOneProj_orthonormal u i, mul_one]

/-- A real-weighted sum `∑ i, w_i |u_i⟩⟨u_i|` over an orthonormal basis is a density matrix
whenever `w` is a probability distribution. -/
theorem isDensityMatrix_sum_rankOneProj {n : Type*} [Fintype n]
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) {w : n → ℝ} (hw : IsProbDist w) :
    (∑ i, (w i : ℂ) • rankOneProj (u i)).IsDensityMatrix := by
  have hw' := isProbDist_iff.mp hw
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_, ?_⟩
  · rw [ofReal_smul_matrix]; exact (rankOneProj_posSemidef (u i)).smul (hw'.1 i)
  · rw [trace_sum_rankOneProj u w, hw'.2, Complex.ofReal_one]

/-- Spectral rank-one expansion of `cfc f H` for a Hermitian matrix `H`. -/
theorem cfc_eq_sum_rankOneProj {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = ∑ i, (f (hH.eigenvalues i) : ℂ) • rankOneProj (hH.eigenvectorBasis i) := by
  refine eq_sum_rankOneProj_of_eig (cfc f H) hH.eigenvectorBasis (f ∘ hH.eigenvalues) fun j ↦ ?_
  have heig : H.toEuclideanLin (hH.eigenvectorBasis j) =
      (hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j := by
    ext a; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul] using
      congr_fun (hH.mulVec_eigenvectorBasis j) a
  exact hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig

/-- Spectral rank-one expansion `H = ∑ i, λ_i(H) |u_i⟩⟨u_i|` for a Hermitian matrix `H`. -/
theorem isHermitian_eq_sum_rankOneProj {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = ∑ i, (hH.eigenvalues i : ℂ) • rankOneProj (hH.eigenvectorBasis i) := by
  simpa only [cfc_id' ℝ H hH.isSelfAdjoint, id_eq] using cfc_eq_sum_rankOneProj hH id

/-- **Condition (i) for `maxFDivergence`**: on states `ρ, σ` with `σ` positive definite and a
shared orthonormal eigenbasis `u`, `maxFDivergence f ρ σ = classicalFDiv f p q`. -/
theorem maxFDivergence_eq_classicalFDiv_of_commute (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ_pos : σ.PosDef)
    (u : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : n → ℝ)
    (hp : ∀ i, ρ.toEuclideanLin (u i) = (p i : ℂ) • u i)
    (hq : ∀ i, σ.toEuclideanLin (u i) = (q i : ℂ) • u i) :
    maxFDivergence f ρ σ = classicalFDiv f p q := by
  have hq_pos := posDef_eigenvalues_pos hσ_pos u q hq
  let S : Matrix n n ℂ := ∑ i, (Real.sqrt (q i) : ℂ) • rankOneProj (u i)
  have hsqrt_eq : CFC.sqrt σ = S := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [mul_sum_rankOneProj u]
      have hsq : ∀ i : n, ((Real.sqrt (q i) * Real.sqrt (q i) : ℝ) : ℂ) = (q i : ℂ) := fun i ↦
        congrArg Complex.ofReal (Real.mul_self_sqrt (hq_pos i).le)
      simp_rw [hsq]
      exact (eq_sum_rankOneProj_of_eig σ u q hq).symm
    · refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_)
      rw [ofReal_smul_matrix]
      exact (rankOneProj_posSemidef (u i)).smul (Real.sqrt_nonneg _)
  let Sinv : Matrix n n ℂ := ∑ i, Complex.ofReal (Real.sqrt (q i))⁻¹ • rankOneProj (u i)
  have hS_inv_eq : (CFC.sqrt σ)⁻¹ = Sinv := by
    have hmul : CFC.sqrt σ * Sinv = 1 := by
      rw [hsqrt_eq]
      dsimp only [S, Sinv]
      rw [mul_sum_rankOneProj u (fun i ↦ Real.sqrt (q i)) (fun i ↦ (Real.sqrt (q i))⁻¹)]
      have h1 : ∀ i, ((Real.sqrt (q i) * (Real.sqrt (q i))⁻¹ : ℝ) : ℂ) = 1 := fun i ↦ by
        rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq_pos i)).ne', Complex.ofReal_one]
      simp_rw [h1, one_smul]; exact sum_rankOneProj_eq_one u
    calc
      (CFC.sqrt σ)⁻¹ = (CFC.sqrt σ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ * Sinv) := by rw [hmul]
      _ = ((CFC.sqrt σ)⁻¹ * CFC.sqrt σ) * Sinv := by rw [Matrix.mul_assoc]
      _ = Sinv := by rw [cfc_sqrt_inv_mul hσ_pos, Matrix.one_mul]
  have hrel_sum :
      (CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹ =
        ∑ i, Complex.ofReal (p i / q i) • rankOneProj (u i) := by
    rw [hS_inv_eq, eq_sum_rankOneProj_of_eig ρ u p hp]
    dsimp only [Sinv]
    rw [mul_sum_rankOneProj u (fun i ↦ (Real.sqrt (q i))⁻¹) p]
    rw [mul_sum_rankOneProj u (fun i ↦ (Real.sqrt (q i))⁻¹ * p i) (fun i ↦ (Real.sqrt (q i))⁻¹)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (hq_pos i).le, div_eq_mul_inv, mul_comm]
  have hcfc_sum :
      cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) =
        ∑ i, (f (p i / q i) : ℂ) • rankOneProj (u i) := by
    refine eq_sum_rankOneProj_of_eig _ u (fun i ↦ f (p i / q i)) fun j ↦ ?_
    have hrel_h : ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹).IsHermitian := by
      simpa only [relOp_def] using relOp_isHermitian hρ σ
    refine hrel_h.toEuclideanLin_cfc_apply_of_apply_eq_smul f ?_
    rw [hrel_sum]; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      toEuclideanLin_rankOneProj]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [u.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hsand_sum :
      CFC.sqrt σ * cfc f ((CFC.sqrt σ)⁻¹ * ρ * (CFC.sqrt σ)⁻¹) * CFC.sqrt σ =
        ∑ i, ((f (p i / q i) * q i : ℝ) : ℂ) • rankOneProj (u i) := by
    rw [hcfc_sum, hsqrt_eq]
    dsimp only [S]
    rw [mul_sum_rankOneProj u (fun i ↦ Real.sqrt (q i)) (fun i ↦ f (p i / q i))]
    rw [mul_sum_rankOneProj u (fun i ↦ Real.sqrt (q i) * f (p i / q i)) (fun i ↦ Real.sqrt (q i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [mul_right_comm, Real.mul_self_sqrt (hq_pos i).le, mul_comm]
  rw [maxFDivergence_def, hsand_sum, trace_sum_rankOneProj u, classicalFDiv_def]; simp

/-- Explicit classical distribution `s_i = ⟨u_i | σ | u_i⟩`, where `u` is the eigenbasis of
`relOp ρ σ = σ^{-1/2} ρ σ^{-1/2}`. -/
noncomputable def maxDivDistS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) : ℝ :=
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  RCLike.re ⟪u i, (hσ.isHermitian.cfc id).toEuclideanLin (u i)⟫_ℂ

/-- Definitional unfolding of `maxDivDistS` as `Re ⟨u_i, σ u_i⟩`. -/
theorem maxDivDistS_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) :
    maxDivDistS ρ σ hρ hσ i =
      let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
      RCLike.re ⟪u i, σ.toEuclideanLin (u i)⟫_ℂ := by
  dsimp only [maxDivDistS]
  rw [← hσ.isHermitian.cfc_eq, cfc_id ℝ σ hσ.isHermitian.isSelfAdjoint]

/-- Explicit classical distribution `r_i = λ_i s_i` associated with `relOp ρ σ`. -/
noncomputable def maxDivDistR {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) : ℝ :=
  (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvalues i * maxDivDistS ρ σ hρ hσ i

/-- Definitional unfolding of `maxDivDistR`. -/
theorem maxDivDistR_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) :
    maxDivDistR ρ σ hρ hσ i =
      (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvalues i *
        maxDivDistS ρ σ hρ hσ i := by rfl

/-- Classical state `s = ∑ i, s_i |u_i⟩⟨u_i|` in the eigenbasis of `σ^{-1/2} ρ σ^{-1/2}`. -/
noncomputable def maxDivStateS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) : Matrix n n ℂ :=
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  ∑ i, (maxDivDistS ρ σ hρ hσ i : ℂ) • rankOneProj (u i)

/-- Definitional unfolding of `maxDivStateS`. -/
theorem maxDivStateS_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) :
    maxDivStateS ρ σ hρ hσ =
      let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
      ∑ i, (maxDivDistS ρ σ hρ hσ i : ℂ) • rankOneProj (u i) := by rfl

/-- Classical state `r = ∑ i, r_i |u_i⟩⟨u_i|` in the eigenbasis of `σ^{-1/2} ρ σ^{-1/2}`. -/
noncomputable def maxDivStateR {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) : Matrix n n ℂ :=
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  ∑ i, (maxDivDistR ρ σ hρ hσ i : ℂ) • rankOneProj (u i)

/-- Definitional unfolding of `maxDivStateR`. -/
theorem maxDivStateR_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) :
    maxDivStateR ρ σ hρ hσ =
      let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
      ∑ i, (maxDivDistR ρ σ hρ hσ i : ℂ) • rankOneProj (u i) := by rfl

/-- Kraus operator `A_i = (1 / √s_i) σ^{1/2} |u_i⟩⟨u_i|` of the optimal reverse channel `V`. -/
noncomputable def maxDivKrausOp {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) : Matrix n n ℂ :=
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  ((1 / Real.sqrt (maxDivDistS ρ σ hρ hσ i) : ℝ) : ℂ) • (CFC.sqrt σ * rankOneProj (u i))

/-- Definitional unfolding of `maxDivKrausOp`. -/
theorem maxDivKrausOp_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) :
    maxDivKrausOp ρ σ hρ hσ i =
      let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
      ((1 / Real.sqrt (maxDivDistS ρ σ hρ hσ i) : ℝ) : ℂ) •
        (CFC.sqrt σ * rankOneProj (u i)) := by rfl

/-- Optimal reverse quantum channel `V(τ) = ∑ i, A_i τ A_iᴴ` mapping `(r, s)` to `(ρ, σ)`. -/
noncomputable def maxDivChannel {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun τ := ∑ i, maxDivKrausOp ρ σ hρ hσ i * τ * (maxDivKrausOp ρ σ hρ hσ i)ᴴ
  map_add' τ₁ τ₂ := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c τ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional unfolding of `maxDivChannel`. -/
theorem maxDivChannel_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) :
    ⇑(maxDivChannel ρ σ hρ hσ) =
      fun τ ↦ ∑ i, maxDivKrausOp ρ σ hρ hσ i * τ * (maxDivKrausOp ρ σ hρ hσ i)ᴴ := by rfl

/-- Evaluation of `maxDivChannel ρ σ hρ hσ` on a matrix `τ`. -/
@[simp, grind =]
theorem maxDivChannel_apply {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (τ : Matrix n n ℂ) :
    maxDivChannel ρ σ hρ hσ τ =
      ∑ i, maxDivKrausOp ρ σ hρ hσ i * τ * (maxDivKrausOp ρ σ hρ hσ i)ᴴ := by rfl

/-- Every weight `s_i = ⟨u_i | σ | u_i⟩` is strictly positive when `σ` is positive definite. -/
theorem maxDivDistS_pos {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosDef) (i : n) :
    0 < maxDivDistS ρ σ hρ hσ i := by
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  have hui : (u i).ofLp ≠ 0 := fun h0 ↦ u.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
  rw [maxDivDistS_def]; dsimp only; rw [inner_toEuclideanLin_eq_star_dotProduct]
  exact hσ.re_dotProduct_pos hui

/-- `maxDivDistS` is a discrete probability distribution. -/
theorem isProbDist_maxDivDistS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) : IsProbDist (maxDivDistS ρ σ hρ hσ_pos) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (maxDivDistS_pos ρ σ hρ hσ_pos i).le, ?_⟩
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  simp only [maxDivDistS_def, ← trace_mul_rankOneProj σ]
  rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_rankOneProj_eq_one u,
    Matrix.mul_one, hσ.re_trace]

/-- `maxDivDistR` is a discrete probability distribution. -/
theorem isProbDist_maxDivDistR {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    IsProbDist (maxDivDistR ρ σ hρ hσ_pos) := by
  let hrel := relOp_posSemidef hρ.posSemidef σ
  let u := hrel.isHermitian.eigenvectorBasis
  rw [isProbDist_iff]
  refine ⟨fun i ↦ mul_nonneg (hrel.eigenvalues_nonneg i)
    (maxDivDistS_pos ρ σ hρ hσ_pos i).le, ?_⟩
  have hsum : ((∑ i, maxDivDistR ρ σ hρ hσ_pos i : ℝ) : ℂ) = (σ * relOp ρ σ).trace := by
    rw [Complex.ofReal_sum]
    calc
      ∑ i, ((maxDivDistR ρ σ hρ hσ_pos i : ℝ) : ℂ)
        = ∑ i, (σ * ((hrel.isHermitian.eigenvalues i : ℂ) • rankOneProj (u i))).trace := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [maxDivDistR_def, Complex.ofReal_mul]
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_rankOneProj,
            ← inner_hermitian_real hσ_pos.isHermitian (u i), ← maxDivDistS_def ρ σ hρ hσ_pos i]
      _ = (σ * relOp ρ σ).trace := by
          rw [← Matrix.trace_sum, ← Matrix.mul_sum,
            ← isHermitian_eq_sum_rankOneProj hrel.isHermitian]
  exact_mod_cast hsum.trans ((trace_sigma_mul_relOp ρ hσ_pos).trans hρ.trace)

/-- `maxDivStateS` is a density matrix whenever `σ` is a positive-definite density matrix. -/
theorem isDensityMatrix_maxDivStateS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) : (maxDivStateS ρ σ hρ hσ_pos).IsDensityMatrix :=
  isDensityMatrix_sum_rankOneProj _ (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos)

/-- `maxDivStateS` is positive definite. -/
theorem posDef_maxDivStateS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    (maxDivStateS ρ σ hρ hσ_pos).PosDef := by
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  have hherm : (maxDivStateS ρ σ hρ hσ_pos).IsHermitian := by
    rw [maxDivStateS_def]; dsimp only [u]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (rankOneProj_isHermitian (u i)).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hquad : star x ⬝ᵥ ((maxDivStateS ρ σ hρ hσ_pos) *ᵥ x) =
      ∑ i : n, ((maxDivDistS ρ σ hρ hσ_pos i : ℝ) : ℂ) * ((‖⟪u i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_toEuclideanLin_eq_star_dotProduct]
    change ⟪v, (maxDivStateS ρ σ hρ hσ_pos).toEuclideanLin v⟫_ℂ = _
    rw [maxDivStateS_def]; dsimp only [u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      toEuclideanLin_rankOneProj, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_conj_symm v (u i), RCLike.mul_conj]; push_cast; rfl
  rw [hquad, Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum_pos : 0 < ∑ i : n, ‖⟪u i, v⟫_ℂ‖ ^ 2 := by
      rw [u.sum_sq_norm_inner_right v]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hex : ∃ i₀ ∈ Finset.univ, 0 < ‖⟪u i₀, v⟫_ℂ‖ ^ 2 := by
      by_contra! hle; linarith [Finset.sum_nonpos fun i hi ↦ hle i hi]
    obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (maxDivDistS_pos ρ σ hρ hσ_pos i).le (sq_nonneg _))
      ⟨i₀, hi₀_mem, mul_pos (maxDivDistS_pos ρ σ hρ hσ_pos i₀) hi₀⟩
  · simp only [Complex.im_sum, ← Complex.ofReal_mul, Complex.ofReal_im, Finset.sum_const_zero]

/-- `maxDivStateR` is a density matrix. -/
theorem isDensityMatrix_maxDivStateR {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    (maxDivStateR ρ σ hρ hσ_pos).IsDensityMatrix :=
  isDensityMatrix_sum_rankOneProj _ (isProbDist_maxDivDistR ρ σ hρ hσ_pos)

/-- Classical representation `maxFDivergence f ρ σ = classicalFDiv f r s` for any real function
`f`. -/
theorem maxFDivergence_eq_classicalFDiv_maxDivDist (f : ℝ → ℝ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxFDivergence f ρ σ =
      classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  let hrel := relOp_posSemidef hρ.posSemidef σ
  let u := hrel.isHermitian.eigenvectorBasis
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  rw [maxFDivergence_eq_re_trace_sigma_mul f ρ hσ_pos, ← relOp_def,
    cfc_eq_sum_rankOneProj hrel.isHermitian f, Matrix.mul_sum, Matrix.trace_sum, map_sum,
    classicalFDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiv :
      maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i =
        hrel.isHermitian.eigenvalues i := by
    rw [maxDivDistR_def, mul_div_cancel_right₀ _ (hs_pos i).ne']
  rw [hdiv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_rankOneProj,
    ← inner_hermitian_real hσ_pos.isHermitian (u i), ← maxDivDistS_def ρ σ hρ hσ_pos i,
    ← Complex.ofReal_mul]
  simp

/-- Nonnegativity of `maxFDivergence` for any convex generator `f` on `[0, ∞)` with `f 1 = 0`. -/
theorem maxFDivergence_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hσ_pos : σ.PosDef) : 0 ≤ maxFDivergence f ρ σ := by
  rw [maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos]
  exact classicalFDiv_nonneg hf hf1 (isProbDist_maxDivDistR ρ σ hρ hσ_pos)
    (isProbDist_maxDivDistS ρ σ hρ hσ hσ_pos)
    (fun i hi ↦ absurd hi (maxDivDistS_pos ρ σ hρ hσ_pos i).ne')

private lemma maxDivKrausOp_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) (i : n) :
    let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
    (maxDivKrausOp ρ σ hρ hσ_pos i)ᴴ =
      star ((1 / Real.sqrt (maxDivDistS ρ σ hρ hσ_pos i) : ℝ) : ℂ) •
        (rankOneProj (u i) * CFC.sqrt σ) := by
  have hsqrt_herm : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  rw [maxDivKrausOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (rankOneProj_isHermitian _).eq, hsqrt_herm.eq]

/-- The optimal reverse map `maxDivChannel ρ σ hρ hσ_pos` is a quantum channel. -/
theorem isQuantumChannel_maxDivChannel {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    IsQuantumChannel (maxDivChannel ρ σ hρ hσ_pos) := by
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  refine isQuantumChannel_of_kraus (maxDivKrausOp ρ σ hρ hσ_pos) ?_
    (fun τ ↦ maxDivChannel_apply ρ σ hρ hσ_pos τ)
  have hterm : ∀ i : n,
      (maxDivKrausOp ρ σ hρ hσ_pos i)ᴴ * maxDivKrausOp ρ σ hρ hσ_pos i = rankOneProj (u i) := by
    intro i
    set s := maxDivDistS ρ σ hρ hσ_pos i
    have hcoeff :
        star ((1 / Real.sqrt s : ℝ) : ℂ) * ((1 / Real.sqrt s : ℝ) : ℂ) = ((1 / s : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by rw [one_div_mul_one_div, Real.mul_self_sqrt (hs_pos i).le])
    rw [maxDivKrausOp_conjTranspose ρ σ hρ hσ_pos i, maxDivKrausOp_def, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hcoeff]
    have hmid :
        (rankOneProj (u i) * CFC.sqrt σ) * (CFC.sqrt σ * rankOneProj (u i)) =
          ((s : ℝ) : ℂ) • rankOneProj (u i) := by
      calc
        (rankOneProj (u i) * CFC.sqrt σ) * (CFC.sqrt σ * rankOneProj (u i))
          = rankOneProj (u i) * (CFC.sqrt σ * CFC.sqrt σ) * rankOneProj (u i) := by
            simp only [Matrix.mul_assoc]
        _ = ((s : ℝ) : ℂ) • rankOneProj (u i) := by
            rw [CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg,
              rankOneProj_mul_matrix_mul_rankOneProj,
              ← inner_hermitian_real hσ_pos.isHermitian (u i), ← maxDivDistS_def ρ σ hρ hσ_pos i]
    rw [hmid, smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel (hs_pos i).ne',
      Complex.ofReal_one, one_smul]
  simp_rw [hterm]; exact sum_rankOneProj_eq_one u

private lemma maxDivChannel_apply_diag {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) (w : n → ℝ) :
    let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
    maxDivChannel ρ σ hρ hσ_pos (∑ j, (w j : ℂ) • rankOneProj (u j)) =
      CFC.sqrt σ * (∑ i, ((w i / maxDivDistS ρ σ hρ hσ_pos i : ℝ) : ℂ) • rankOneProj (u i)) *
        CFC.sqrt σ := by
  intro u
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  have hact : ∀ i : n,
      maxDivKrausOp ρ σ hρ hσ_pos i * (∑ j, (w j : ℂ) • rankOneProj (u j)) *
        (maxDivKrausOp ρ σ hρ hσ_pos i)ᴴ =
        CFC.sqrt σ * (((w i / maxDivDistS ρ σ hρ hσ_pos i : ℝ) : ℂ) • rankOneProj (u i)) *
          CFC.sqrt σ := by
    intro i
    set s := maxDivDistS ρ σ hρ hσ_pos i
    have hcoeff :
        ((1 / Real.sqrt s : ℝ) : ℂ) * star ((1 / Real.sqrt s : ℝ) : ℂ) = ((1 / s : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by rw [one_div_mul_one_div, Real.mul_self_sqrt (hs_pos i).le])
    have hproj_sum :
        rankOneProj (u i) * (∑ j, (w j : ℂ) • rankOneProj (u j)) * rankOneProj (u i) =
          (w i : ℂ) • rankOneProj (u i) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, Matrix.smul_mul, rankOneProj_mul_self,
          orthonormal_inner_self u i, one_smul, rankOneProj_mul_self,
          orthonormal_inner_self u i, one_smul]
      · intro j _ hji
        rw [Matrix.mul_smul, Matrix.smul_mul,
          rankOneProj_mul_of_inner_eq_zero (u.orthonormal.2 (Ne.symm hji)),
          Matrix.zero_mul, smul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [maxDivKrausOp_conjTranspose ρ σ hρ hσ_pos i, maxDivKrausOp_def]
    calc
      ((1 / Real.sqrt s : ℝ) : ℂ) • (CFC.sqrt σ * rankOneProj (u i)) *
          (∑ j, (w j : ℂ) • rankOneProj (u j)) *
          (star ((1 / Real.sqrt s : ℝ) : ℂ) • (rankOneProj (u i) * CFC.sqrt σ))
        = (((1 / Real.sqrt s : ℝ) : ℂ) * star ((1 / Real.sqrt s : ℝ) : ℂ)) •
            (CFC.sqrt σ *
              (rankOneProj (u i) * (∑ j, (w j : ℂ) • rankOneProj (u j)) * rankOneProj (u i)) *
              CFC.sqrt σ) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1; exact mul_comm _ _
      _ = ((1 / s : ℝ) : ℂ) • (CFC.sqrt σ * ((w i : ℂ) • rankOneProj (u i)) * CFC.sqrt σ) := by
          rw [hcoeff, hproj_sum]
      _ = CFC.sqrt σ * (((w i / s : ℝ) : ℂ) • rankOneProj (u i)) * CFC.sqrt σ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
            one_div_mul_eq_div]
  rw [maxDivChannel_apply]; simp_rw [hact]; rw [← Matrix.sum_mul, ← Matrix.mul_sum]

/-- The reverse channel `maxDivChannel` maps `maxDivStateS` to `σ`. -/
theorem maxDivChannel_apply_stateS {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxDivChannel ρ σ hρ hσ_pos (maxDivStateS ρ σ hρ hσ_pos) = σ := by
  let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  rw [maxDivStateS_def, maxDivChannel_apply_diag ρ σ hρ hσ_pos]
  have h1 :
      (∑ i, ((maxDivDistS ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i : ℝ) : ℂ) •
        rankOneProj (u i)) = 1 := by
    have hdiv : ∀ i : n, maxDivDistS ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i = 1 :=
      fun i ↦ div_self (hs_pos i).ne'
    simp_rw [hdiv, Complex.ofReal_one, one_smul]; exact sum_rankOneProj_eq_one u
  rw [h1, Matrix.mul_one, CFC.sqrt_mul_sqrt_self σ hσ_pos.posSemidef.nonneg]

/-- The reverse channel `maxDivChannel` maps `maxDivStateR` to `ρ`. -/
theorem maxDivChannel_apply_stateR {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxDivChannel ρ σ hρ hσ_pos (maxDivStateR ρ σ hρ hσ_pos) = ρ := by
  let hrel := relOp_posSemidef hρ.posSemidef σ
  have hs_pos := maxDivDistS_pos ρ σ hρ hσ_pos
  rw [maxDivStateR_def, maxDivChannel_apply_diag ρ σ hρ hσ_pos]
  have hdiv : ∀ i : n,
      maxDivDistR ρ σ hρ hσ_pos i / maxDivDistS ρ σ hρ hσ_pos i =
        hrel.isHermitian.eigenvalues i := fun i ↦ by
    rw [maxDivDistR_def, mul_div_cancel_right₀ _ (hs_pos i).ne']
  simp_rw [hdiv]; rw [← isHermitian_eq_sum_rankOneProj hrel.isHermitian, relOp_def]
  exact conjugate_cfc_sqrt_relOp ρ hσ_pos

private lemma maxDivState_commute_and_eig {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    let u := (relOp_posSemidef hρ.posSemidef σ).isHermitian.eigenvectorBasis
    Commute (maxDivStateR ρ σ hρ hσ_pos) (maxDivStateS ρ σ hρ hσ_pos) ∧
      (∀ i, (maxDivStateR ρ σ hρ hσ_pos).toEuclideanLin (u i) =
        (maxDivDistR ρ σ hρ hσ_pos i : ℂ) • u i) ∧
      (∀ i, (maxDivStateS ρ σ hρ hσ_pos).toEuclideanLin (u i) =
        (maxDivDistS ρ σ hρ hσ_pos i : ℂ) • u i) := by
  intro u
  have heig : ∀ w : n → ℝ, ∀ i,
      (∑ j, (w j : ℂ) • rankOneProj (u j)).toEuclideanLin (u i) = (w i : ℂ) • u i := by
    intro w i
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      toEuclideanLin_rankOneProj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [u.orthonormal.2 hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  refine ⟨?_, heig _, heig _⟩
  rw [Commute, SemiconjBy, maxDivStateR_def, maxDivStateS_def,
    mul_sum_rankOneProj u, mul_sum_rankOneProj u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- `D_f^{max}(r ‖ s) = D_f(r ‖ s)` for the classical states `maxDivStateR`, `maxDivStateS`. -/
theorem maxFDivergence_maxDivState (f : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    maxFDivergence f (maxDivStateR ρ σ hρ hσ_pos) (maxDivStateS ρ σ hρ hσ_pos) =
      classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  obtain ⟨_, hR_eig, hS_eig⟩ := maxDivState_commute_and_eig ρ σ hρ hσ_pos
  exact maxFDivergence_eq_classicalFDiv_of_commute f
    (isDensityMatrix_maxDivStateR ρ σ hρ hσ_pos).isHermitian
    (posDef_maxDivStateS ρ σ hρ hσ_pos) _ _ _ hR_eig hS_eig

/-- **Explicit Maximal Divergence Theorem**: for any quantum $f$-divergence `D` and any density
matrices `ρ, σ` with `σ` positive definite, `D ρ σ ≤ D_f^{max}(ρ ‖ σ)` and
`D_f^{max}(ρ ‖ σ) = D_f(r ‖ s)`. -/
theorem theorem_maintheo.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hD : IsQuantumFDivergence.{u} f D) {n : Type u} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    D ρ σ ≤ maxFDivergence f ρ σ ∧
      maxFDivergence f ρ σ =
        classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  have hS_dm := isDensityMatrix_maxDivStateS ρ σ hρ hσ hσ_pos
  have hS_pos := posDef_maxDivStateS ρ σ hρ hσ_pos
  have hR_dm := isDensityMatrix_maxDivStateR ρ σ hρ hσ_pos
  obtain ⟨hcomm, hR_eig, hS_eig⟩ := maxDivState_commute_and_eig ρ σ hρ hσ_pos
  have hDRS := hD.commute_eq hR_dm hS_dm hS_pos hcomm _ _ _ hR_eig hS_eig
  have hVσ : (maxDivChannel ρ σ hρ hσ_pos (maxDivStateS ρ σ hρ hσ_pos)).PosDef := by
    rwa [maxDivChannel_apply_stateS ρ σ hρ hσ_pos]
  have hdpi := hD.dpi _ (isQuantumChannel_maxDivChannel ρ σ hρ hσ_pos) hR_dm hS_dm hS_pos hVσ
  rw [maxDivChannel_apply_stateR ρ σ hρ hσ_pos,
    maxDivChannel_apply_stateS ρ σ hρ hσ_pos, hDRS] at hdpi
  have heq_max := maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos
  exact ⟨hdpi.trans_eq heq_max.symm, heq_max⟩

/-- Extended-real (`EReal`) version of the **Explicit Maximal Divergence Theorem**:
`D ρ σ ≤ (D_f^{max}(ρ ‖ σ) : EReal)` and `D_f^{max}(ρ ‖ σ) = D_f(r ‖ s)`. -/
theorem theorem_maintheo_ereal.{u} {f : ℝ → ℝ}
    {D : ∀ {n : Type u} [Fintype n] [DecidableEq n], Matrix n n ℂ → Matrix n n ℂ → EReal}
    (hD : IsQuantumFDivergenceEReal.{u} f D) {n : Type u} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pos : σ.PosDef) :
    D ρ σ ≤ (maxFDivergence f ρ σ : EReal) ∧
      maxFDivergence f ρ σ =
        classicalFDiv f (maxDivDistR ρ σ hρ hσ_pos) (maxDivDistS ρ σ hρ hσ_pos) := by
  have hS_dm := isDensityMatrix_maxDivStateS ρ σ hρ hσ hσ_pos
  have hS_pos := posDef_maxDivStateS ρ σ hρ hσ_pos
  have hR_dm := isDensityMatrix_maxDivStateR ρ σ hρ hσ_pos
  obtain ⟨hcomm, hR_eig, hS_eig⟩ := maxDivState_commute_and_eig ρ σ hρ hσ_pos
  have hDRS := hD.commute_eq hR_dm hS_dm hS_pos hcomm _ _ _ hR_eig hS_eig
  have hdpi := hD.dpi _ (isQuantumChannel_maxDivChannel ρ σ hρ hσ_pos) hR_dm hS_dm
  rw [maxDivChannel_apply_stateR ρ σ hρ hσ_pos,
    maxDivChannel_apply_stateS ρ σ hρ hσ_pos, hDRS] at hdpi
  have heq_max := maxFDivergence_eq_classicalFDiv_maxDivDist f ρ σ hρ hσ_pos
  exact ⟨hdpi.trans_eq (congrArg Real.toEReal heq_max.symm), heq_max⟩

end MaximalDivergence

end Papers.arxiv_2501_14340
