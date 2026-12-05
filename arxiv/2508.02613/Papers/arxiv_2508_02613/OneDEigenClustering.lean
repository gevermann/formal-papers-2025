module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.OneDSpectralLemma
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ClusteredCG

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Courant-Fischer Eigenvalue Clustering, Remark 1, and Clustered CG Convergence

This module builds on `OneDSpectralLemma` to formalize the zero-mean subspace reduction `E₀^⊥`,
Courant-Fischer eigenvalue clustering, Remark 1, and the
clustered Conjugate Gradient convergence bound for `1`-D periodic `P_1` FEM problems from Appendix A
(`Ladecky_et_al_arxiv.tex` lines 1558--1592) of Ladecký et al. (`arXiv:2508.02613`), using
standard Lean axioms.

## Main declarations

- **Zero-mean reduction & preconditioned operator**: `zeroMeanSubspace`, `zeroMeanBasisMat`,
  `reducedK0`, `reducedKJ`, `precondReducedOp`, `posDef_reducedK0`, `posDef_reducedKJ`,
  `isHermitian_precondReducedOp`, `posDef_precondReducedOp`,
  `precondReducedOp_eigenvaluesInc_zero_le`, `precondReducedOp_le_eigenvaluesInc_of_subspace`.
- **Eigenvalue clustering**: `eigenvalues_precond_clustered_periodic`,
  `eigenvalues_precond_clustered_dirichlet`.
- **Remark 1 & Clustered CG**: `remark1_example_values`,
  `clusteredCG_oneDKJ_bound`.

## Source correspondence

- `Ladecky_et_al_arxiv.tex:1469-1580`:
  `eigenvalues_precond_clustered_periodic`, `eigenvalues_precond_clustered_dirichlet`.
- `Ladecky_et_al_arxiv.tex:1591-1592`:
  `remark1_example_values`, `clusteredCG_oneDKJ_bound`.
-/

public section

namespace Papers.arxiv_2508_02613

open scoped BigOperators Matrix MatrixOrder InnerProductSpace

section ClusteringAndCG

/-- Orthogonal complement `E₀^⊥` of the constant-vector line in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def zeroMeanSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))})ᗮ

/-- Definitional unfolding of `zeroMeanSubspace`. -/
theorem zeroMeanSubspace_def (N : ℕ) :
    zeroMeanSubspace N = (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))})ᗮ := by
  unfold zeroMeanSubspace; rfl

/-- Membership characterization for `zeroMeanSubspace N`: zero mean (`∑ i, x i = 0`). -/
@[simp] theorem mem_zeroMeanSubspace_iff (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ zeroMeanSubspace N ↔ dotProduct x.ofLp (fun _ ↦ 1) = 0 := by
  rw [zeroMeanSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  constructor <;> intro h <;> simpa [mul_comm] using h

/-- `Module.finrank ℝ (zeroMeanSubspace N) = N - 1` for all `N : ℕ`. -/
theorem finrank_zeroMeanSubspace (N : ℕ) :
    Module.finrank ℝ (zeroMeanSubspace N) = N - 1 := by
  cases N with
  | zero =>
    have h0 : Module.finrank ℝ (zeroMeanSubspace 0) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h0
    omega
  | succ n =>
    have hu : (WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))) ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg WithLp.ofLp h0) 0; simp at this
    have hline : Module.finrank ℝ
        (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))}) = 1 :=
      finrank_span_singleton hu
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))})
    rw [← zeroMeanSubspace_def, hline, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℝ (zeroMeanSubspace (n + 1)) = n + 1 at hadd
    rw [Nat.add_sub_cancel]
    omega

/-- `N × (N - 1)` matrix `Q` whose columns form an orthonormal basis of `zeroMeanSubspace N`. -/
noncomputable def zeroMeanBasisMat (N : ℕ) : Matrix (Fin N) (Fin (N - 1)) ℝ :=
  let b := (stdOrthonormalBasis ℝ (zeroMeanSubspace N)).reindex
    (finCongr (finrank_zeroMeanSubspace N))
  Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ (Fin N)).ofLp i

/-- Definitional unfolding of `zeroMeanBasisMat`. -/
theorem zeroMeanBasisMat_def (N : ℕ) :
    zeroMeanBasisMat N =
      let b := (stdOrthonormalBasis ℝ (zeroMeanSubspace N)).reindex
        (finCongr (finrank_zeroMeanSubspace N))
      Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ (Fin N)).ofLp i := by
  unfold zeroMeanBasisMat; rfl

/-- `Qᵀ * Q = 1` for `Q = zeroMeanBasisMat N`. -/
theorem zeroMeanBasisMat_transpose_mul_self (N : ℕ) :
    (zeroMeanBasisMat N)ᵀ * zeroMeanBasisMat N = 1 := by
  let b := (stdOrthonormalBasis ℝ (zeroMeanSubspace N)).reindex
    (finCongr (finrank_zeroMeanSubspace N))
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot : (∑ i : Fin N, (zeroMeanBasisMat N)ᵀ j i * zeroMeanBasisMat N i k) =
      ⟪b j, b k⟫_ℝ := by
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, zeroMeanBasisMat_def, Matrix.transpose_apply,
      Matrix.of_apply, b, mul_comm]
  rw [hdot, orthonormal_iff_ite.mp b.orthonormal j k]

/-- Every vector `Q *ᵥ x` has zero mean (`(Q *ᵥ x) ⬝ᵥ 1 = 0`). -/
theorem dotProduct_const_one_mulVec_zeroMeanBasisMat (N : ℕ) (x : Fin (N - 1) → ℝ) :
    dotProduct (zeroMeanBasisMat N *ᵥ x) (fun _ ↦ 1) = 0 := by
  let b := (stdOrthonormalBasis ℝ (zeroMeanSubspace N)).reindex
    (finCongr (finrank_zeroMeanSubspace N))
  have hvec : zeroMeanBasisMat N *ᵥ x =
      (∑ k : Fin (N - 1), x k • (b k : EuclideanSpace ℝ (Fin N))).ofLp := by
    ext i
    have hsum : ∀ (s : Finset (Fin (N - 1))) (g : Fin (N - 1) → EuclideanSpace ℝ (Fin N)),
        (∑ k ∈ s, g k).ofLp i = ∑ k ∈ s, (g k).ofLp i := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum]
    simp only [Matrix.mulVec, dotProduct, zeroMeanBasisMat_def, Matrix.of_apply, b, mul_comm]
    rfl
  have hmem : (∑ k : Fin (N - 1), x k • (b k : EuclideanSpace ℝ (Fin N))) ∈
      zeroMeanSubspace N :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (b k).2
  rw [hvec]
  exact (mem_zeroMeanSubspace_iff N _).mp hmem

/-- Every zero-mean vector `v : Fin N → ℝ` (`v ⬝ᵥ 1 = 0`) lies in the range of
`zeroMeanBasisMat N *ᵥ ·`. -/
theorem exists_mulVec_zeroMeanBasisMat {N : ℕ} {v : Fin N → ℝ}
    (hv : dotProduct v (fun _ ↦ 1) = 0) :
    ∃ x : Fin (N - 1) → ℝ, zeroMeanBasisMat N *ᵥ x = v := by
  let b := (stdOrthonormalBasis ℝ (zeroMeanSubspace N)).reindex
    (finCongr (finrank_zeroMeanSubspace N))
  let ve : zeroMeanSubspace N := ⟨WithLp.toLp 2 v, (mem_zeroMeanSubspace_iff N _).mpr hv⟩
  refine ⟨fun k ↦ b.repr ve k, ?_⟩
  have hrepr : ∑ k : Fin (N - 1), b.repr ve k • (b k : zeroMeanSubspace N) = ve :=
    b.sum_repr ve
  have hcoe := congrArg (fun z : zeroMeanSubspace N ↦ (z : EuclideanSpace ℝ (Fin N)).ofLp) hrepr
  ext i
  have hi := congrFun hcoe i
  have hsum : ((∑ k : Fin (N - 1), b.repr ve k • (b k : zeroMeanSubspace N) :
      zeroMeanSubspace N) : EuclideanSpace ℝ (Fin N)).ofLp i =
      ∑ k : Fin (N - 1), b.repr ve k * (b k : EuclideanSpace ℝ (Fin N)).ofLp i := by
    rw [Submodule.coe_sum]
    have hloop : ∀ (s : Finset (Fin (N - 1))) (g : Fin (N - 1) → EuclideanSpace ℝ (Fin N)),
        (∑ k ∈ s, g k).ofLp i = ∑ k ∈ s, (g k).ofLp i := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hloop]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  rw [hsum] at hi
  simpa [Matrix.mulVec, dotProduct, zeroMeanBasisMat_def, b, ve, mul_comm] using hi

/-- Reduced `(N - 1) × (N - 1)` stiffness matrix `Qᵀ K_0 Q` on `E₀^⊥`. -/
noncomputable def reducedK0 (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (zeroMeanBasisMat N)ᵀ * oneDK0 N * zeroMeanBasisMat N

/-- Definitional unfolding of `reducedK0`. -/
theorem reducedK0_def (N : ℕ) :
    reducedK0 N = (zeroMeanBasisMat N)ᵀ * oneDK0 N * zeroMeanBasisMat N := by
  unfold reducedK0; rfl

/-- Reduced `(N - 1) × (N - 1)` Jacobi-scaled stiffness matrix `Qᵀ K_J Q` on `E₀^⊥`. -/
noncomputable def reducedKJ (c : ℝ → ℝ) (N : ℕ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (zeroMeanBasisMat N)ᵀ * oneDKJ c N * zeroMeanBasisMat N

/-- Definitional unfolding of `reducedKJ`. -/
theorem reducedKJ_def (c : ℝ → ℝ) (N : ℕ) :
    reducedKJ c N = (zeroMeanBasisMat N)ᵀ * oneDKJ c N * zeroMeanBasisMat N := by
  unfold reducedKJ; rfl

/-- Positive definiteness of `reducedK0 N` on `E₀^⊥` for `2 ≤ N`. -/
theorem posDef_reducedK0 {N : ℕ} (hN : 2 ≤ N) : (reducedK0 N).PosDef := by
  have hsym : (reducedK0 N).IsHermitian := by
    rw [reducedK0_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul (zeroMeanBasisMat N) (isHermitian_oneDK0 N)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [star_trivial]
  have hnum : dotProduct x (reducedK0 N *ᵥ x) =
      dotProduct (zeroMeanBasisMat N *ᵥ x) (oneDK0 N *ᵥ (zeroMeanBasisMat N *ᵥ x)) := by
    rw [reducedK0_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hQx_ne : zeroMeanBasisMat N *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have hmul := congrArg ((zeroMeanBasisMat N)ᵀ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, zeroMeanBasisMat_transpose_mul_self, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  rw [hnum]
  refine lt_of_le_of_ne ?_ fun h0 ↦ ?_
  · simpa [star_trivial] using (posSemidef_oneDK0 hN).dotProduct_mulVec_nonneg
      (zeroMeanBasisMat N *ᵥ x)
  · have hker : oneDK0 N *ᵥ (zeroMeanBasisMat N *ᵥ x) = 0 :=
      (posSemidef_oneDK0 hN).dotProduct_mulVec_zero_iff.mp (by simpa [star_trivial] using h0.symm)
    rcases (ker_oneDK0_eq_const hN _).mp hker with ⟨α, hα⟩
    have hmean := dotProduct_const_one_mulVec_zeroMeanBasisMat N x
    rw [hα] at hmean
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hmean
    have hα0 : α = 0 := (mul_eq_zero.mp hmean).resolve_left
      (by exact_mod_cast (by omega : N ≠ 0))
    exact hQx_ne (by rw [hα, hα0]; rfl)

/-- Positive definiteness of `reducedKJ c N` on `E₀^⊥` for `2 ≤ N` and `c > 0` on nodes. -/
theorem posDef_reducedKJ {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) : (reducedKJ c N).PosDef := by
  have hsym : (reducedKJ c N).IsHermitian := by
    rw [reducedKJ_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul (zeroMeanBasisMat N) (isHermitian_oneDKJ c N)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  rw [star_trivial]
  have hnum : dotProduct x (reducedKJ c N *ᵥ x) =
      dotProduct (zeroMeanBasisMat N *ᵥ x) (oneDKJ c N *ᵥ (zeroMeanBasisMat N *ᵥ x)) := by
    rw [reducedKJ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hQx_ne : zeroMeanBasisMat N *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    have hmul := congrArg ((zeroMeanBasisMat N)ᵀ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, zeroMeanBasisMat_transpose_mul_self, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  rw [hnum]
  refine lt_of_le_of_ne ?_ fun h0 ↦ ?_
  · simpa [star_trivial] using (posSemidef_oneDKJ hN (fun q ↦ (hc q).le)).dotProduct_mulVec_nonneg
      (zeroMeanBasisMat N *ᵥ x)
  · have hker : oneDKJ c N *ᵥ (zeroMeanBasisMat N *ᵥ x) = 0 :=
      (posSemidef_oneDKJ hN (fun q ↦ (hc q).le)).dotProduct_mulVec_zero_iff.mp
        (by simpa [star_trivial] using h0.symm)
    let w := oneDJacobiSqrt c N *ᵥ (zeroMeanBasisMat N *ᵥ x)
    have hJpos : ∀ i : Fin N, 0 < Real.sqrt (oneDJacobiDiag c N i) := fun i ↦
      Real.sqrt_pos.mpr (oneDJacobiDiag_pos hc i)
    have hK_ker : oneDMidpointStiffness c N *ᵥ w = 0 := by
      rw [oneDKJ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hker
      change oneDJacobiSqrt c N *ᵥ (oneDMidpointStiffness c N *ᵥ w) = 0 at hker
      ext i
      have hi := congrFun hker i
      rw [oneDJacobiSqrt_def, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      rw [Pi.zero_apply]
      exact (mul_eq_zero.mp hi).resolve_left (hJpos i).ne'
    rcases (ker_oneDMidpointStiffness_eq_const hN hc w).mp hK_ker with ⟨α, hα⟩
    have hdot_w : dotProduct (zeroMeanBasisMat N *ᵥ x) (fun _ ↦ 1) = 0 :=
      dotProduct_const_one_mulVec_zeroMeanBasisMat N x
    have hsum_pos : 0 < ∑ i : Fin N, (Real.sqrt (oneDJacobiDiag c N i))⁻¹ :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hJpos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hQx_eq : ∀ i : Fin N, (zeroMeanBasisMat N *ᵥ x) i =
        α * (Real.sqrt (oneDJacobiDiag c N i))⁻¹ := fun i ↦ by
      have hi := congrFun hα i
      dsimp [w] at hi
      rw [oneDJacobiSqrt_def, Matrix.mulVec_diagonal] at hi
      exact (eq_inv_mul_iff_mul_eq₀ (hJpos i).ne').mpr hi |>.trans (mul_comm _ _)
    have hα_sum : α * (∑ i : Fin N, (Real.sqrt (oneDJacobiDiag c N i))⁻¹) = 0 := by
      simp only [dotProduct, hQx_eq, mul_one, ← Finset.mul_sum] at hdot_w
      exact hdot_w
    have hα0 : α = 0 := (mul_eq_zero.mp hα_sum).resolve_right hsum_pos.ne'
    exact hQx_ne (funext fun i ↦ by rw [hQx_eq i, hα0, zero_mul, Pi.zero_apply])

/-- Reduced `(N - 1) × (N - 1)` symmetric Green-Jacobi preconditioned operator
`A = S⁻¹ (Qᵀ K_J Q) S⁻¹` on `E₀^⊥`, where `S = √(Qᵀ K_0 Q)`. -/
noncomputable def precondReducedOp (c : ℝ → ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (CFC.sqrt (reducedK0 N))⁻¹ * reducedKJ c N * (CFC.sqrt (reducedK0 N))⁻¹

/-- Definitional unfolding of `precondReducedOp`. -/
theorem precondReducedOp_def (c : ℝ → ℝ) (N : ℕ) :
    precondReducedOp c N =
      (CFC.sqrt (reducedK0 N))⁻¹ * reducedKJ c N * (CFC.sqrt (reducedK0 N))⁻¹ := by
  unfold precondReducedOp; rfl

private lemma isHermitian_sqrt_reducedK0 (N : ℕ) :
    (CFC.sqrt (reducedK0 N)).IsHermitian := by
  simpa using (CFC.sqrt_nonneg (reducedK0 N)).1

private lemma isUnit_sqrt_reducedK0 {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (CFC.sqrt (reducedK0 N)) := by
  have hK0 := posDef_reducedK0 hN
  have hdet : (CFC.sqrt (reducedK0 N)).det ≠ 0 := by
    rw [hK0.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hK0.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hK0.det_pos).ne'
  exact (CFC.sqrt (reducedK0 N)).isUnit_iff_isUnit_det.mpr hdet.isUnit

/-- Hermiticity (symmetry) of `precondReducedOp c N`. -/
theorem isHermitian_precondReducedOp (c : ℝ → ℝ) (N : ℕ) :
    (precondReducedOp c N).IsHermitian := by
  have hS_symm : (CFC.sqrt (reducedK0 N))ᵀ = CFC.sqrt (reducedK0 N) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_sqrt_reducedK0 N).eq
  have hS : (CFC.sqrt (reducedK0 N))⁻¹ᵀ = (CFC.sqrt (reducedK0 N))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hKJ : (reducedKJ c N).IsHermitian := by
    rw [reducedKJ_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul (zeroMeanBasisMat N) (isHermitian_oneDKJ c N)
  rw [precondReducedOp_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt (reducedK0 N))⁻¹ hKJ

/-- Positive definiteness of `precondReducedOp c N` for `2 ≤ N` and `c > 0` on nodes. -/
theorem posDef_precondReducedOp {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hc : ∀ q : Fin N, 0 < c (quadPoint N q.1)) : (precondReducedOp c N).PosDef := by
  have hS_symm : (CFC.sqrt (reducedK0 N))ᵀ = CFC.sqrt (reducedK0 N) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_sqrt_reducedK0 N).eq
  have hS_inv : (CFC.sqrt (reducedK0 N))⁻¹ᵀ = (CFC.sqrt (reducedK0 N))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hS_det : IsUnit (CFC.sqrt (reducedK0 N)).det :=
    (CFC.sqrt (reducedK0 N)).isUnit_iff_isUnit_det.mp (isUnit_sqrt_reducedK0 hN)
  have hS_inv_unit : IsUnit (CFC.sqrt (reducedK0 N))⁻¹ :=
    (CFC.sqrt (reducedK0 N))⁻¹.isUnit_iff_isUnit_det.mpr
      (Matrix.isUnit_nonsing_inv_det _ hS_det)
  have hvec_inj : Function.Injective (CFC.sqrt (reducedK0 N))⁻¹.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr hS_inv_unit
  have hmul := (posDef_reducedKJ hN hc).mul_mul_conjTranspose_same hvec_inj
  have heq : (CFC.sqrt (reducedK0 N))⁻¹ * reducedKJ c N * (CFC.sqrt (reducedK0 N))⁻¹ᴴ =
      precondReducedOp c N := by
    rw [precondReducedOp_def, Matrix.conjTranspose_eq_transpose_of_trivial, hS_inv]
  rwa [heq] at hmul

private noncomputable def precondMap {N : ℕ} :
    (Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  (zeroMeanBasisMat N).mulVecLin.comp (CFC.sqrt (reducedK0 N))⁻¹.mulVecLin

private lemma precondMap_injective {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (precondMap (N := N)) := by
  intro y₁ y₂ h
  have hQ : Function.Injective (zeroMeanBasisMat N).mulVecLin := fun x₁ x₂ hx ↦ by
    have hmul := congrArg ((zeroMeanBasisMat N)ᵀ *ᵥ ·) hx
    simpa [Matrix.mulVec_mulVec, zeroMeanBasisMat_transpose_mul_self] using hmul
  have hS : (CFC.sqrt (reducedK0 N)) * (CFC.sqrt (reducedK0 N))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((CFC.sqrt (reducedK0 N)).isUnit_iff_isUnit_det.mp (isUnit_sqrt_reducedK0 hN))
  have hx := hQ h
  have hy := congrArg (CFC.sqrt (reducedK0 N) *ᵥ ·) hx
  simpa [Matrix.mulVec_mulVec, hS] using hy

private lemma mem_range_precondMap_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    v ∈ LinearMap.range (precondMap (N := N)) ↔ dotProduct v (fun _ ↦ 1) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact dotProduct_const_one_mulVec_zeroMeanBasisMat N _
  · intro hv
    obtain ⟨x, rfl⟩ := exists_mulVec_zeroMeanBasisMat hv
    refine ⟨CFC.sqrt (reducedK0 N) *ᵥ x, ?_⟩
    have hS : (CFC.sqrt (reducedK0 N))⁻¹ * CFC.sqrt (reducedK0 N) = 1 :=
      Matrix.nonsing_inv_mul _
        ((CFC.sqrt (reducedK0 N)).isUnit_iff_isUnit_det.mp (isUnit_sqrt_reducedK0 hN))
    simp only [precondMap, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS,
      Matrix.one_mulVec]

private lemma rayleighQuotient_precondReducedOp_eq {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (y : Fin (N - 1) → ℝ) :
    Matrix.rayleighQuotient (precondReducedOp c N) y =
      dotProduct (precondMap y) (oneDKJ c N *ᵥ precondMap y) /
        dotProduct (precondMap y) (oneDK0 N *ᵥ precondMap y) := by
  let S := CFC.sqrt (reducedK0 N)
  have hS_herm := isHermitian_sqrt_reducedK0 N
  have hS_symm : Sᵀ = S := by simpa using hS_herm.eq
  have hS_det := S.isUnit_iff_isUnit_det.mp (isUnit_sqrt_reducedK0 hN)
  have hS_invT : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hS_sq : S * S = reducedK0 N :=
    CFC.sqrt_mul_sqrt_self _ (posDef_reducedK0 hN).posSemidef.nonneg
  let x := S⁻¹ *ᵥ y
  have hy_eq : y = S *ᵥ x := by
    dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
  have hden : dotProduct y y = dotProduct (precondMap y) (oneDK0 N *ᵥ precondMap y) := by
    calc dotProduct y y = dotProduct (S *ᵥ x) (S *ᵥ x) := by rw [hy_eq]
      _ = dotProduct x (Sᵀ *ᵥ (S *ᵥ x)) := by
          simpa only [Matrix.vecMul_transpose] using
            (Matrix.dotProduct_mulVec x Sᵀ (S *ᵥ x)).symm
      _ = dotProduct x ((Sᵀ * S) *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = dotProduct x (reducedK0 N *ᵥ x) := by rw [hS_symm, hS_sq]
      _ = dotProduct x ((zeroMeanBasisMat N)ᵀ *ᵥ
            (oneDK0 N *ᵥ (zeroMeanBasisMat N *ᵥ x))) := by
          rw [reducedK0_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* (zeroMeanBasisMat N)ᵀ)
            (oneDK0 N *ᵥ (zeroMeanBasisMat N *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (precondMap y) (oneDK0 N *ᵥ precondMap y) := by
          rw [Matrix.vecMul_transpose]
          rfl
  have hnum : dotProduct y (precondReducedOp c N *ᵥ y) =
      dotProduct (precondMap y) (oneDKJ c N *ᵥ precondMap y) := by
    calc dotProduct y (precondReducedOp c N *ᵥ y)
        = dotProduct y (S⁻¹ *ᵥ (reducedKJ c N *ᵥ x)) := by
          rw [precondReducedOp_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = dotProduct (y ᵥ* S⁻¹) (reducedKJ c N *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct x (reducedKJ c N *ᵥ x) := by
          rw [← Matrix.mulVec_transpose, hS_invT]
      _ = dotProduct x ((zeroMeanBasisMat N)ᵀ *ᵥ
            (oneDKJ c N *ᵥ (zeroMeanBasisMat N *ᵥ x))) := by
          rw [reducedKJ_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* (zeroMeanBasisMat N)ᵀ)
            (oneDKJ c N *ᵥ (zeroMeanBasisMat N *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (precondMap y) (oneDKJ c N *ᵥ precondMap y) := by
          rw [Matrix.vecMul_transpose]
          rfl
  rw [Matrix.rayleighQuotient_def, hnum, hden]

private lemma exists_submodule_le_of_le_finrank {m : Type*} (B : Submodule ℝ (m → ℝ))
    {k : ℕ} (hk : k ≤ Module.finrank ℝ B) :
    ∃ F : Submodule ℝ (m → ℝ), F ≤ B ∧ Module.finrank ℝ F = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  have hv' := hv.map' B.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (Set.range (B.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2),
    by rw [finrank_span_eq_card hv', Fintype.card_fin]⟩

/-- Variational lower bound on the `k`-th eigenvalue of `precondReducedOp c N`: if `V` is a
zero-mean subspace of dimension at least `N - 1 - k` on which every nonzero `v ∈ V` satisfies
`L ≤ (v ⬝ᵥ (K_J *ᵥ v)) / (v ⬝ᵥ (K_0 *ᵥ v))`, then `L ≤ λ_k(precondReducedOp c N)`. -/
theorem precondReducedOp_le_eigenvaluesInc_of_subspace {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (V : Submodule ℝ (Fin N → ℝ))
    (hV_mean : ∀ v ∈ V, dotProduct v (fun _ ↦ 1) = 0)
    {k : Fin (Fintype.card (Fin (N - 1)))} (hk : N - 1 - k.1 ≤ Module.finrank ℝ V)
    {L : ℝ}
    (hV_ray : ∀ v ∈ V, v ≠ 0 →
      L ≤ dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v)) :
    let hA := isHermitian_precondReducedOp c N
    L ≤ hA.eigenvaluesInc k := by
  intro hA
  have hk_lt : k.1 < N - 1 := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin (N - 1))
  let W : Submodule ℝ (Fin (N - 1) → ℝ) := V.comap precondMap
  have hW_map : W.map precondMap = V := by
    rw [Submodule.map_comap_eq, inf_eq_right]
    intro v hv
    rw [mem_range_precondMap_iff hN]
    exact hV_mean v hv
  have hW_dim : N - 1 - k.1 ≤ Module.finrank ℝ W := by
    have h := (Submodule.equivMapOfInjective precondMap (precondMap_injective hN) W).finrank_eq
    rwa [← hW_map, ← h] at hk
  have hW_ray : ∀ y ∈ W, y ≠ 0 →
      L ≤ Matrix.rayleighQuotient (precondReducedOp c N) y := fun y hy hy0 ↦ by
    have hv_mem : precondMap y ∈ V := hy
    have hv_ne : precondMap y ≠ 0 := fun h ↦
      hy0 (precondMap_injective hN (h.trans (map_zero precondMap).symm))
    rw [rayleighQuotient_precondReducedOp_eq hN y]
    exact hV_ray _ hv_mem hv_ne
  rw [hA.eigenvaluesInc_eq_maxMinFunctional]
  obtain ⟨CA, hCA⟩ := hA.bddAbove_rayleighQuotient ⊤
  have hcard_eq : Fintype.card (Fin (N - 1)) = N - 1 := Fintype.card_fin (N - 1)
  have h1 := Matrix.maxMinSubspaceFunctional_le_maxMinFunctional
    (k := Fintype.card (Fin (N - 1)) - k.1) W (by omega) (by omega)
    ⟨CA, fun _ ⟨y, hy0, hr⟩ ↦ hr ▸ hCA ⟨y, trivial, hy0, rfl⟩⟩
  obtain ⟨F, hFW, hFk⟩ := exists_submodule_le_of_le_finrank W hW_dim
  have hFk_card : Module.finrank ℝ F = Fintype.card (Fin (N - 1)) - k.1 := by omega
  have hmem_F : Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F ∈
      {r : ℝ | ∃ F : Submodule ℝ (Fin (N - 1) → ℝ),
        F ≤ W ∧ Module.finrank ℝ F = Fintype.card (Fin (N - 1)) - k.1 ∧
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F = r} :=
    ⟨F, hFW, hFk_card, rfl⟩
  have hbdd_max : BddAbove {r : ℝ | ∃ F : Submodule ℝ (Fin (N - 1) → ℝ),
      F ≤ W ∧ Module.finrank ℝ F = Fintype.card (Fin (N - 1)) - k.1 ∧
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F = r} :=
    ⟨CA, fun _ ⟨G, hGW, hGk, hr⟩ ↦ hr ▸ by
      obtain ⟨y₀, hy₀G, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot : G = ⊥ ↦ by rw [hbot, finrank_bot] at hGk; omega)
      have hbG : BddBelow {r : ℝ | ∃ y ∈ G, y ≠ 0 ∧
          Matrix.rayleighQuotient (precondReducedOp c N) y = r} :=
        ⟨L, fun _ ⟨y, hyG, hy0, hry⟩ ↦ hry ▸ hW_ray y (hGW hyG) hy0⟩
      exact (csInf_le hbG ⟨y₀, hy₀G, hy₀0, rfl⟩).trans (hCA ⟨y₀, trivial, hy₀0, rfl⟩)⟩
  have hinf_ge : L ≤ Matrix.subspaceInfNonZero
      (Matrix.rayleighQuotient (precondReducedOp c N)) F := by
    obtain ⟨y₀, hy₀F, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot : F = ⊥ ↦ by rw [hbot, finrank_bot] at hFk; omega)
    exact le_csInf ⟨_, y₀, hy₀F, hy₀0, rfl⟩ fun _ ⟨y, hyF, hy0, hry⟩ ↦
      hry ▸ hW_ray y (hFW hyF) hy0
  exact hinf_ge.trans ((le_csSup hbdd_max hmem_F).trans h1)

private lemma eigenvaluesInc_clustered_of_subspace {c : ℝ → ℝ} {N d : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (_hε : 0 ≤ ε) (V : Submodule ℝ (Fin N → ℝ))
    (hV_mean : ∀ v ∈ V, dotProduct v (fun _ ↦ 1) = 0)
    (hV_dim : N - 1 - d ≤ Module.finrank ℝ V)
    (hV_ray : ∀ v ∈ V, v ≠ 0 →
      0 < dotProduct v (oneDK0 N *ᵥ v) ∧
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤ ε) :
    let hA := isHermitian_precondReducedOp c N
    ∀ k : Fin (Fintype.card (Fin (N - 1))), d ≤ k.1 → k.1 + d < N - 1 →
      |hA.eigenvaluesInc k - 1| ≤ ε := by
  intro hA k hkd hk_hi
  have hk_lt : k.1 < N - 1 := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin (N - 1))
  let W : Submodule ℝ (Fin (N - 1) → ℝ) := V.comap precondMap
  have hW_map : W.map precondMap = V := by
    rw [Submodule.map_comap_eq, inf_eq_right]
    intro v hv
    rw [mem_range_precondMap_iff hN]
    exact hV_mean v hv
  have hW_dim : N - 1 - d ≤ Module.finrank ℝ W := by
    have h := (Submodule.equivMapOfInjective precondMap (precondMap_injective hN) W).finrank_eq
    rwa [← hW_map, ← h] at hV_dim
  have hW_ray : ∀ y ∈ W, y ≠ 0 → 1 - ε ≤ Matrix.rayleighQuotient (precondReducedOp c N) y ∧
      Matrix.rayleighQuotient (precondReducedOp c N) y ≤ 1 + ε := fun y hy hy0 ↦ by
    have hv_mem : precondMap y ∈ V := hy
    have hv_ne : precondMap y ≠ 0 := fun h ↦
      hy0 (precondMap_injective hN (h.trans (map_zero precondMap).symm))
    have hr := (hV_ray _ hv_mem hv_ne).2
    rw [← rayleighQuotient_precondReducedOp_eq hN y, abs_sub_le_iff] at hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hup : hA.eigenvaluesInc k ≤ 1 + ε := by
    rw [hA.eigenvaluesInc_eq_minMaxFunctional]
    obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient ⊤
    have hk_leW : k.1 + 1 ≤ Module.finrank ℝ W := by omega
    have h1 := Matrix.minMaxFunctional_le_minMaxSubspaceFunctional W (Nat.succ_pos _) hk_leW
      ⟨cA, fun _ ⟨y, hy0, hr⟩ ↦ hr ▸ hcA ⟨y, trivial, hy0, rfl⟩⟩
    obtain ⟨F, hFW, hFk⟩ := exists_submodule_le_of_le_finrank W hk_leW
    have hmem_F : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F ∈
        {r : ℝ | ∃ F : Submodule ℝ (Fin (N - 1) → ℝ), F ≤ W ∧ Module.finrank ℝ F = k.1 + 1 ∧
          Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F = r} :=
      ⟨F, hFW, hFk, rfl⟩
    have hbdd_min : BddBelow {r : ℝ | ∃ F : Submodule ℝ (Fin (N - 1) → ℝ),
        F ≤ W ∧ Module.finrank ℝ F = k.1 + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (precondReducedOp c N)) F = r} :=
      ⟨1 - ε, fun _ ⟨G, hGW, hGk, hr⟩ ↦ hr ▸ by
        obtain ⟨y₀, hy₀G, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (fun hbot : G = ⊥ ↦ by rw [hbot, finrank_bot] at hGk; omega)
        have hbG : BddAbove {r : ℝ | ∃ y ∈ G, y ≠ 0 ∧
            Matrix.rayleighQuotient (precondReducedOp c N) y = r} :=
          ⟨1 + ε, fun _ ⟨y, hyG, hy0, hry⟩ ↦ hry ▸ (hW_ray y (hGW hyG) hy0).2⟩
        exact (hW_ray y₀ (hGW hy₀G) hy₀0).1.trans (le_csSup hbG ⟨y₀, hy₀G, hy₀0, rfl⟩)⟩
    have hsup_le : Matrix.subspaceSupNonZero
        (Matrix.rayleighQuotient (precondReducedOp c N)) F ≤ 1 + ε := by
      obtain ⟨y₀, hy₀F, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot : F = ⊥ ↦ by rw [hbot, finrank_bot] at hFk; omega)
      exact csSup_le ⟨_, y₀, hy₀F, hy₀0, rfl⟩ fun _ ⟨y, hyF, hy0, hry⟩ ↦
        hry ▸ (hW_ray y (hFW hyF) hy0).2
    exact h1.trans ((csInf_le hbdd_min hmem_F).trans hsup_le)
  have hlo : 1 - ε ≤ hA.eigenvaluesInc k :=
    precondReducedOp_le_eigenvaluesInc_of_subspace hN V hV_mean (by omega) fun v hv hv0 ↦ by
      have hr := (hV_ray v hv hv0).2
      rw [abs_sub_le_iff] at hr
      linarith [hr.2]
  rw [abs_sub_le_iff]
  refine ⟨by linarith, by linarith⟩

/-- Courant-Fischer eigenvalue clustering for `precondReducedOp c N` in the periodic `C^2(ℝ)`
setting: all but at most `2 * m` (`m = 2 ⌊N^α / 2⌋`) eigenvalues lie in `[1 - ε, 1 + ε]`, where
`ε = 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α)` (or the refined `O(h^{2α}) +
O(h)` radius). -/
theorem eigenvalues_precond_clustered_periodic {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let hA := isHermitian_precondReducedOp c N
    let m := dirichletLowCutoff N α
    let ε₁ := 2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
      2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N
    let ε₂ := 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α)
    ∀ k : Fin (N - 1), m ≤ k.1 → k.1 + m < N - 1 →
      |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (N - 1)).symm k) - 1| ≤ ε₁ ∧
      |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (N - 1)).symm k) - 1| ≤ ε₂ := by
  intro hA m ε₁ ε₂ k hkm hk_hi
  have h0 := hb 0
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  have hN1 : 1 ≤ N := by omega
  have hε₁_nn : 0 ≤ ε₁ := by
    have := taylorCoeffBound_nonneg (c₁ := c₁) hc₀ hc₂_nn
    have := offDiagCubicConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := Real.rpow_nonneg (meshStep_pos hN1).le (2 * α)
    have := (meshStep_pos hN1).le
    dsimp [ε₁]; positivity
  have hε₂_nn : 0 ≤ ε₂ := by
    have := offDiagQuadraticConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := Real.rpow_nonneg (meshStep_pos hN1).le (2 * α)
    dsimp [ε₂]; positivity
  obtain ⟨hdim, hmean, hray⟩ := lemma1_periodic_fourier hc₀ hc hper hb hN hα0 hα1
  have hdim' : N - 1 - m ≤ Module.finrank ℝ (fourierSpectralSubspace N α) := by
    dsimp [m]; rw [hdim, dirichletLowCutoff_apply]; omega
  let kc : Fin (Fintype.card (Fin (N - 1))) := Fin.cast (Fintype.card_fin (N - 1)).symm k
  exact ⟨eigenvaluesInc_clustered_of_subspace hN hε₁_nn (fourierSpectralSubspace N α) hmean hdim'
      (fun v hv hv0 ↦ ⟨(hray v hv hv0).1, (hray v hv hv0).2.1⟩) kc hkm hk_hi,
    eigenvaluesInc_clustered_of_subspace hN hε₂_nn (fourierSpectralSubspace N α) hmean hdim'
      (fun v hv hv0 ↦ ⟨(hray v hv hv0).1, (hray v hv hv0).2.2⟩) kc hkm hk_hi⟩

/-- Courant-Fischer eigenvalue clustering for `precondReducedOp c N` in the general non-periodic
`C^2([0, 1])` setting: intersecting `dirichletSpectralSubspace N α ∩ E₀^⊥` leaves at most
`2 * (m + 1)` outlier eigenvalues outside `[1 - ε, 1 + ε]`. -/
theorem eigenvalues_precond_clustered_dirichlet {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiffOn ℝ 2 c (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let hA := isHermitian_precondReducedOp c N
    let m := dirichletLowCutoff N α
    let ε₁ := 2 * taylorCoeffBound c₀ c₁ c₂ * (meshStep N) ^ (2 * α) +
      2 * offDiagCubicConst c₀ c₁ c₂ * meshStep N
    let ε₂ := 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α)
    ∀ k : Fin (N - 1), m + 1 ≤ k.1 → k.1 + (m + 1) < N - 1 →
      |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (N - 1)).symm k) - 1| ≤ ε₁ ∧
      |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (N - 1)).symm k) - 1| ≤ ε₂ := by
  intro hA m ε₁ ε₂ k hkm hk_hi
  have h0 := hb 0 ⟨le_rfl, zero_le_one⟩
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  have hN1 : 1 ≤ N := by omega
  have hε₁_nn : 0 ≤ ε₁ := by
    have := taylorCoeffBound_nonneg (c₁ := c₁) hc₀ hc₂_nn
    have := offDiagCubicConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := Real.rpow_nonneg (meshStep_pos hN1).le (2 * α)
    have := (meshStep_pos hN1).le
    dsimp [ε₁]; positivity
  have hε₂_nn : 0 ≤ ε₂ := by
    have := offDiagQuadraticConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := Real.rpow_nonneg (meshStep_pos hN1).le (2 * α)
    dsimp [ε₂]; positivity
  let Eperp : Submodule ℝ (Fin N → ℝ) :=
    (zeroMeanSubspace N).map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
  let V : Submodule ℝ (Fin N → ℝ) := dirichletSpectralSubspace N α ⊓ Eperp
  have hmean : ∀ v ∈ V, dotProduct v (fun _ ↦ 1) = 0 := fun v hv ↦ by
    rcases Submodule.mem_map.mp hv.2 with ⟨x, hx, rfl⟩
    exact (mem_zeroMeanSubspace_iff N x).mp hx
  have hE_dim : Module.finrank ℝ Eperp = N - 1 := by
    rw [LinearEquiv.finrank_map_eq, finrank_zeroMeanSubspace]
  have hsup : Module.finrank ℝ (dirichletSpectralSubspace N α ⊔ Eperp : Submodule ℝ (Fin N → ℝ)) ≤
      N := by
    have hle := Submodule.finrank_le (dirichletSpectralSubspace N α ⊔ Eperp)
    simpa only [Module.finrank_pi, Fintype.card_fin] using hle
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (dirichletSpectralSubspace N α) Eperp
  have hD_dim := finrank_dirichletSpectralSubspace hN α
  have hV_dim : N - 1 - (m + 1) ≤ Module.finrank ℝ V := by
    dsimp [V, m]
    rw [hD_dim, hE_dim, ← dirichletLowCutoff_apply] at hadd
    omega
  have hV_ray : ∀ v ∈ V, v ≠ 0 →
      0 < dotProduct v (oneDK0 N *ᵥ v) ∧
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤ ε₁ ∧
      |dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) - 1| ≤ ε₂ := fun v hv hv0 ↦ by
    have hv0' := zero_at_zero_of_mem_dirichletSpectralSubspace (by omega) hv.1
    have hK0 := rayleigh_oneDK0_ge_of_mem_dirichletSpectralSubspace hN hα0 hα1 hv.1
    obtain ⟨hd1, hd2⟩ := abs_dotProduct_oneDKJ_sub_oneDK0_le hc₀ hc hb hN hv0'
    exact rayleigh_error_from_bounds hN hα0 hc₀ hc₁_nn hc₂_nn hv0 hK0 hd1 hd2
  let kc : Fin (Fintype.card (Fin (N - 1))) := Fin.cast (Fintype.card_fin (N - 1)).symm k
  exact ⟨eigenvaluesInc_clustered_of_subspace hN hε₁_nn V hmean hV_dim
      (fun v hv hv0 ↦ ⟨(hV_ray v hv hv0).1, (hV_ray v hv hv0).2.1⟩) kc hkm hk_hi,
    eigenvaluesInc_clustered_of_subspace hN hε₂_nn V hmean hV_dim
      (fun v hv hv0 ↦ ⟨(hV_ray v hv hv0).1, (hV_ray v hv hv0).2.2⟩) kc hkm hk_hi⟩

/-- Variational upper bound on the smallest eigenvalue of `precondReducedOp c N`:
for any nonzero zero-mean vector `v : Fin N → ℝ` (`v ⬝ᵥ 1 = 0`, `v ≠ 0`),
`λ_0(precondReducedOp c N) ≤ (v ⬝ᵥ (K_J *ᵥ v)) / (v ⬝ᵥ (K_0 *ᵥ v))`. -/
theorem precondReducedOp_eigenvaluesInc_zero_le {c : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    {v : Fin N → ℝ} (hv_mean : dotProduct v (fun _ ↦ 1) = 0) (hv0 : v ≠ 0) :
    let hA := isHermitian_precondReducedOp c N
    hA.eigenvaluesInc ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤
      dotProduct v (oneDKJ c N *ᵥ v) / dotProduct v (oneDK0 N *ᵥ v) := by
  intro hA
  have hmem : v ∈ LinearMap.range (precondMap (N := N)) := by
    rw [mem_range_precondMap_iff hN]; exact hv_mean
  rcases hmem with ⟨y, rfl⟩
  have hy0 : y ≠ 0 := fun h ↦ hv0 (by rw [h, map_zero])
  let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  have hle := hA.eigenvaluesInc_zero_le_rayleighQuotient hy0
  rw [rayleighQuotient_precondReducedOp_eq hN y] at hle
  exact hle

/-- Numeric verification of the `N = 1000`, `α = 1 / 3` example values. -/
theorem remark1_example_values :
    (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 ∧
    2 * Nat.floor ((1000 : ℝ) ^ (1 / 3 : ℝ) / 2) + 1 = 11 ∧
    (meshStep 1000) ^ (2 * (1 / 3 : ℝ)) = 1 / 100 ∧
    (1 + 1 / 100 : ℝ) / (1 - 1 / 100) = 101 / 99 := by
  have h1000 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
    rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hfl : Nat.floor ((1000 : ℝ) ^ (1 / 3 : ℝ) / 2) = 5 := by
    rw [h1000, show (10 : ℝ) / 2 = ((5 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hstep : (meshStep 1000) ^ (2 * (1 / 3 : ℝ)) = 1 / 100 := by
    rw [meshStep_apply, show (1 : ℝ) / ((1000 : ℕ) : ℝ) = (1 / 10 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (1 / 10 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  refine ⟨h1000, by rw [hfl], hstep, by norm_num⟩

/-- Clustered Conjugate Gradient convergence bound (`ClusteredCG.lean`) applied to the reduced
Green-Jacobi preconditioned operator `A = precondReducedOp c N` on `E₀^⊥`: when `ε < 1`, outliers
`σ₀` have cardinality `≤ 2 * m` (`m = dirichletLowCutoff N α`), and for `r ≥ σ₀.card` the energy
error decays with clustered contraction factor `((√((1+ε)/(1-ε)) - 1) / (√((1+ε)/(1-ε)) + 1))`.
-/
theorem clusteredCG_oneDKJ_bound {c : ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀)
    (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hb : ∀ x : ℝ, c₀ ≤ c x ∧ |deriv c x| ≤ c₁ ∧ |iteratedDeriv 2 c x| ≤ c₂)
    {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε_lt : 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α) < 1)
    (b x₀ : EuclideanSpace ℝ (Fin (N - 1))) {r : ℕ}
    (hr : 2 * dirichletLowCutoff N α ≤ r) :
    let A := precondReducedOp c N
    let hA := posDef_precondReducedOp hN (fun _q ↦ lt_of_lt_of_le hc₀ (hb _).1)
    let m := dirichletLowCutoff N α
    let ε := 2 * offDiagQuadraticConst c₀ c₁ c₂ * (meshStep N) ^ (2 * α)
    let σ₀ := (Finset.univ.filter
      (fun k : Fin (Fintype.card (Fin (N - 1))) ↦ k.1 < m ∨ N - 1 ≤ k.1 + m)).image
      hA.isHermitian.eigenvaluesInc
    let C := ∏ μ ∈ σ₀, max 1 ((1 + ε) / μ - 1)
    let x_star := A⁻¹.toEuclideanLin b
    σ₀.card ≤ 2 * m ∧
    A.energyNorm (A.cgIterate b x₀ r - x_star) ≤
      2 * C * ((Real.sqrt ((1 + ε) / (1 - ε)) - 1) / (Real.sqrt ((1 + ε) / (1 - ε)) + 1)) ^
          (r - σ₀.card) *
        A.energyNorm (x₀ - x_star) := by
  intro A hA m ε σ₀ C x_star
  have h0 := hb 0
  have hc₁_nn : 0 ≤ c₁ := (abs_nonneg _).trans h0.2.1
  have hc₂_nn : 0 ≤ c₂ := (abs_nonneg _).trans h0.2.2
  have hN1 : 1 ≤ N := by omega
  have hε_nn : 0 ≤ ε := by
    have := offDiagQuadraticConst_nonneg hc₀ hc₁_nn hc₂_nn
    have := Real.rpow_nonneg (meshStep_pos hN1).le (2 * α)
    dsimp [ε]; positivity
  have hcard : σ₀.card ≤ 2 * m := by
    let idx := Fin (Fintype.card (Fin (N - 1)))
    let sL := Finset.univ.filter (fun k : idx ↦ k.1 < m)
    let sR := Finset.univ.filter (fun k : idx ↦ N - 1 ≤ k.1 + m)
    have hsL : sL.card ≤ m := by
      have hinj : ∀ k ∈ sL, k.1 ∈ Finset.range m := fun k hk ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      calc sL.card ≤ (Finset.range m).card :=
            Finset.card_le_card_of_injOn Fin.val hinj (fun a _ b _ hab ↦ Fin.ext hab)
        _ = m := Finset.card_range m
    have hsR : sR.card ≤ m := by
      have hinj : ∀ k ∈ sR, (N - 1) - 1 - k.1 ∈ Finset.range m := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hlt : k.1 < N - 1 := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin (N - 1))
        exact Finset.mem_range.mpr (by omega)
      calc sR.card ≤ (Finset.range m).card :=
            Finset.card_le_card_of_injOn (fun k : idx ↦ (N - 1) - 1 - k.1) hinj
              (fun a ha b hb hab ↦ Fin.ext <| by
                have ha_lt : a.1 < N - 1 := Nat.lt_of_lt_of_eq a.isLt (Fintype.card_fin (N - 1))
                have hb_lt : b.1 < N - 1 := Nat.lt_of_lt_of_eq b.isLt (Fintype.card_fin (N - 1))
                dsimp at hab; omega)
        _ = m := Finset.card_range m
    have hsub : Finset.univ.filter (fun k : idx ↦ k.1 < m ∨ N - 1 ≤ k.1 + m) ⊆ sL ∪ sR :=
      fun k hk ↦ by
        rcases (Finset.mem_filter.mp hk).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    calc σ₀.card ≤ (Finset.univ.filter (fun k : idx ↦
          k.1 < m ∨ N - 1 ≤ k.1 + m)).card := Finset.card_image_le
      _ ≤ (sL ∪ sR).card := Finset.card_le_card hsub
      _ ≤ sL.card + sR.card := Finset.card_union_le _ _
      _ ≤ m + m := add_le_add hsL hsR
      _ = 2 * m := by ring
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (N - 1))))
  have heig_pos : ∀ k : Fin (Fintype.card (Fin (N - 1))),
      0 < hA.isHermitian.eigenvaluesInc k := fun k ↦ by
    have hk_eq : hA.isHermitian.eigenvaluesInc k = hA.isHermitian.eigenvalues (e k.rev) := by
      change hA.isHermitian.eigenvalues₀ k.rev = hA.isHermitian.eigenvalues₀ (e.symm (e k.rev))
      rw [Equiv.symm_apply_apply]
    rw [hk_eq]
    exact hA.eigenvalues_pos _
  have hσ₀_ne : ∀ μ ∈ σ₀, μ ≠ 0 := fun μ hμ ↦ by
    rcases Finset.mem_image.mp hμ with ⟨k, _, rfl⟩
    exact (heig_pos k).ne'
  have hclust := eigenvalues_precond_clustered_periodic hc₀ hc hper hb hN hα0 hα1
  have hspec : ∀ i : Fin (N - 1), hA.isHermitian.eigenvalues i ∈ σ₀ ∨
      hA.isHermitian.eigenvalues i ∈ Set.Icc (1 - ε) (1 + ε) := fun i ↦ by
    let k : Fin (Fintype.card (Fin (N - 1))) := (e.symm i).rev
    have hk_eq : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvaluesInc k := by
      change hA.isHermitian.eigenvalues₀ (e.symm i) = hA.isHermitian.eigenvalues₀ (e.symm i).rev.rev
      rw [Fin.rev_rev]
    by_cases hout : k.1 < m ∨ N - 1 ≤ k.1 + m
    · left; rw [hk_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩)
    · right
      push Not at hout
      let k' : Fin (N - 1) := Fin.cast (Fintype.card_fin (N - 1)) k
      have hk_cast : Fin.cast (Fintype.card_fin (N - 1)).symm k' = k := Fin.ext rfl
      have hbd := (hclust k' hout.1 hout.2).2
      rw [hk_cast, ← hk_eq, abs_sub_le_iff] at hbd
      exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  have hC : ∀ i : Fin (N - 1), hA.isHermitian.eigenvalues i ∉ σ₀ →
      (∏ μ ∈ σ₀, |1 - hA.isHermitian.eigenvalues i / μ|) ≤ C := fun i hi ↦ by
    have hIcc : hA.isHermitian.eigenvalues i ∈ Set.Icc (1 - ε) (1 + ε) :=
      (hspec i).resolve_left hi
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun μ hμ ↦ ?_
    have hμ_pos : 0 < μ := by
      rcases Finset.mem_image.mp hμ with ⟨k, _, rfl⟩
      exact heig_pos k
    have hi_nn : 0 ≤ hA.isHermitian.eigenvalues i := (hA.eigenvalues_pos i).le
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : 1 - hA.isHermitian.eigenvalues i / μ ≥ 1 - (1 + ε) / μ := by
        gcongr; exact hIcc.2
      linarith [le_max_right (1 : ℝ) ((1 + ε) / μ - 1)]
    · have h1 : 1 - hA.isHermitian.eigenvalues i / μ ≤ 1 := by
        have : 0 ≤ hA.isHermitian.eigenvalues i / μ := div_nonneg hi_nn hμ_pos.le
        linarith
      exact h1.trans (le_max_left _ _)
  exact ⟨hcard, Matrix.energyNorm_cgIterate_sub_le_clustered hA hσ₀_ne (by linarith)
    (by linarith) hspec hC0 hC b x₀ (hcard.trans hr)⟩

end ClusteringAndCG

end Papers.arxiv_2508_02613
