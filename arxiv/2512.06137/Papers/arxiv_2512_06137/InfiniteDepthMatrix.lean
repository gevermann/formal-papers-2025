module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06137.InfiniteDepthSubmersion

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Infinite-Depth Matrix Equivariance, SVD Decoupling, and Equilibrium Orbits

Infinite-depth counterparts (Remark 1.4 of `arXiv:2512.06137v1`) of matrix equivariance,
diagonal reduction, SVD decoupling (`\dot U = \dot V = 0`), and equilibrium and global minimizer
orbit characterization `𝒪_⋆^∞ = {σ_⋆^∞ Q : Q ∈ O_d}` (`cor:matrix-orbit`, unconditionally for all
`2 ≤ d`).

(Infinite-depth matrix local-rate splitting and constrained dual maximization appear in
`InfiniteDepthMatrixRates.lean`.)

## Main declarations

* `Papers.«arxiv-2512.06137».dlnMetricInfOpCLM_orthogonal_mul`,
  `Papers.«arxiv-2512.06137».frobeniusGrad_freeEnergyInfMatrix_orthogonal_mul`,
  `Papers.«arxiv-2512.06137».matrixFlowInfRHS_orthogonal_mul`,
  `Papers.«arxiv-2512.06137».matrixFlowInfRHS_diagonal_eq`,
  `Papers.«arxiv-2512.06137».matrixFlowInfRHS_svd_eq`: `O_d × O_d`-equivariance and diagonal/SVD
  reductions of `matrixFlowInfRHS`.
* `Papers.«arxiv-2512.06137».hasDerivAt_matrixFlowInfRHS_of_svd_const`,
  `Papers.«arxiv-2512.06137».svd_decoupling_inf_of_hasDerivAt`: forward constant-frame SVD
  evolution and converse `\dot U = \dot V = 0` decoupling along simple singular values.
* `Papers.«arxiv-2512.06137».equilibrium_and_minimizer_freeEnergyInfMatrix`,
  `Papers.«arxiv-2512.06137».mgradient_freeEnergyInfMatrix_eq_zero_iff`: unconditional `2 ≤ d`
  equilibrium and global minimizer orbit characterization (`cor:matrix-orbit` counterpart).

## Source correspondence

* Remark 1.4 (`chen_kotwal_menon-v2.tex`, lines 296–309) applied to:
  - Section 1.3 (SVD decoupling and Corollary 1.5 `\label{cor:matrix-orbit}`):
    `matrixFlowInfRHS_svd_eq`, `svd_decoupling_inf_of_hasDerivAt`,
    `equilibrium_and_minimizer_freeEnergyInfMatrix`.

## Formalization notes

None in this module (the Remark 1.4 counterexample to `thm:concavity-gap2` is proved in
`InfiniteDepthGeometry.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2512_06137

open Filter Function Manifold Matrix MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Topology

/-! ### 1. Orthogonal Equivariance and Diagonal Chamber Reduction -/

private lemma posSemidefRpow_orthogonal_conj_inf {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℝ) :
    Matrix.posSemidefRpow r (U * A * Uᵀ) = U * Matrix.posSemidefRpow r A * Uᵀ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ r
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hAt : Aᵀ = A := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have hUAUherm : (U * A * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAt, Matrix.mul_assoc]
  have hinter : (U * A * Uᵀ) * U = U * A := by
    simp only [Matrix.mul_assoc, hUgram, Matrix.mul_one]
  have hmul := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hUAUherm hA hinter f
  rw [Matrix.posSemidefRpow_def, Matrix.posSemidefRpow_def]
  calc
    cfc f (U * A * Uᵀ) = cfc f (U * A * Uᵀ) * (U * Uᵀ) := by rw [hUorth, Matrix.mul_one]
    _ = (cfc f (U * A * Uᵀ) * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * cfc f A * Uᵀ := by rw [hmul]

open scoped Matrix.Norms.Frobenius

section InfEquivarianceAndDiagonal

private lemma posSemidefRpow_diagonal_sq_inf {d : ℕ} {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (r : ℝ) :
    Matrix.posSemidefRpow r (Matrix.diagonal (fun i ↦ σ i ^ 2)) =
      Matrix.diagonal (fun i ↦ σ i ^ (2 * r)) := by
  simpa using posSemidefRpow_orthogonal_conj_diagonal_sq (Submonoid.one_mem _) hσ r

private lemma orthogonalGroup_det_isUnit_inf {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : IsUnit U.det := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨U.det, h⟩

private lemma transpose_mem_orthogonalGroup_inf {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU

private lemma orthogonal_perm_diagonal_eq_inf {d : ℕ} (σ : Fin d → ℝ) (π : Equiv.Perm (Fin d)) :
    (π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * ((π⁻¹).permMatrix ℝ)ᵀ =
      Matrix.diagonal σ := by
  rw [Matrix.transpose_permMatrix, inv_inv]
  have hvec : ∀ j : Fin d,
      ((π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * π.permMatrix ℝ) *ᵥ
        Pi.single j (1 : ℝ) = Matrix.diagonal σ *ᵥ Pi.single j (1 : ℝ) := fun j ↦ by
    funext i
    simp only [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal,
      Function.comp_def, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  ext i j
  have hi := congrFun (hvec j) i
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hi

private lemma posSemidef_transpose_mul_self_mat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (Xᵀ * X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  have hdot : v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = ∑ i : Fin d, (X *ᵥ v) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  simp only [star_trivial]; rw [hdot]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private lemma posSemidef_mul_transpose_self_mat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.transpose_transpose] using posSemidef_transpose_mul_self_mat Xᵀ

private lemma continuous_sum_finset_mat {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_posSemidefRpow_param_mat {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {r : ℝ → ℝ} (hr : Continuous r) (a b : Fin d) :
    Continuous (fun u : ℝ ↦ Matrix.posSemidefRpow (r u) A a b) := by
  have heq : (fun u : ℝ ↦ Matrix.posSemidefRpow (r u) A a b) = fun u : ℝ ↦ ∑ k : Fin d,
      ((if hA.isHermitian.eigenvalues k = 0 then (0 : ℝ)
          else (hA.isHermitian.eigenvalues k) ^ r u) *
        hA.isHermitian.eigenvectorUnitary a k * hA.isHermitian.eigenvectorUnitary b k) := by
    funext u; exact Matrix.posSemidefRpow_apply hA.isHermitian (r u) a b
  rw [heq]
  refine continuous_sum_finset_mat Finset.univ fun k _ ↦ ?_
  by_cases hk : hA.isHermitian.eigenvalues k = 0
  · simp only [hk, ↓reduceIte, zero_mul]
    exact continuous_const
  · simp only [hk, ↓reduceIte]
    have hcr : Continuous (fun u : ℝ ↦ (hA.isHermitian.eigenvalues k) ^ r u) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (Real.continuousAt_const_rpow hk).comp hr.continuousAt
    exact (hcr.mul continuous_const).mul continuous_const

private lemma continuous_dlnMetricInfOp_integrand_mat {d : ℕ} (X P : Matrix (Fin d) (Fin d) ℝ)
    (r c : Fin d) :
    Continuous (fun u : ℝ ↦
      (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * P * Matrix.posSemidefRpow u (Xᵀ * X)) r c) := by
  have heq : (fun u : ℝ ↦
      (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * P * Matrix.posSemidefRpow u (Xᵀ * X)) r c) =
      fun u ↦ ∑ j : Fin d, ∑ i : Fin d,
        (Matrix.posSemidefRpow (1 - u) (X * Xᵀ) r i * P i j) *
          Matrix.posSemidefRpow u (Xᵀ * X) j c := by
    funext u; simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [heq]
  refine continuous_sum_finset_mat Finset.univ fun j _ ↦
    continuous_sum_finset_mat Finset.univ fun i _ ↦ ?_
  exact ((continuous_posSemidefRpow_param_mat (posSemidef_mul_transpose_self_mat X)
    (continuous_const.sub continuous_id) r i).mul continuous_const).mul
    (continuous_posSemidefRpow_param_mat (posSemidef_transpose_mul_self_mat X) continuous_id j c)

private lemma integrable_sum_finset_mat {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun u ↦ ∑ a ∈ s, f a u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset_mat {α : Type*} (s : Finset α)
    {f : α → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ u : ℝ, ∑ a ∈ s, f a u ∂μ) = ∑ a ∈ s, ∫ u : ℝ, f a u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hs : Integrable (fun u ↦ ∑ b ∈ s, f b u) μ :=
      integrable_sum_finset_mat s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Orthogonal equivariance of `dlnMetricInfOpCLM`:
`𝒜_{∞, U X V}(U P V) = U 𝒜_{∞, X}(P) V` for `U, V ∈ O_d`. -/
theorem dlnMetricInfOpCLM_orthogonal_mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInfOpCLM d (U * X * V) (U * P * V) = U * dlnMetricInfOpCLM d X P * V := by
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hVorth : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup_inf hV
  have hXXt_eq : (U * X * V) * (U * X * V)ᵀ = U * (X * Xᵀ) * Uᵀ := by
    calc (U * X * V) * (U * X * V)ᵀ
        = U * (X * (V * Vᵀ) * Xᵀ) * Uᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U * (X * Xᵀ) * Uᵀ := by rw [hVorth, Matrix.mul_one]
  have hXtX_eq : (U * X * V)ᵀ * (U * X * V) = Vᵀ * (Xᵀ * X) * (Vᵀ)ᵀ := by
    calc (U * X * V)ᵀ * (U * X * V)
        = Vᵀ * (Xᵀ * (Uᵀ * U) * X) * (Vᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * (Xᵀ * X) * (Vᵀ)ᵀ := by rw [hUgram, Matrix.mul_one]
  have hXXt_herm : (X * Xᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  have hXtX_herm : (Xᵀ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul]
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun u ↦
    Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * P * Matrix.posSemidefRpow u (Xᵀ * X)
  have hint_mat : ∀ u : ℝ,
      Matrix.posSemidefRpow (1 - u) ((U * X * V) * (U * X * V)ᵀ) * (U * P * V) *
          Matrix.posSemidefRpow u ((U * X * V)ᵀ * (U * X * V)) = U * M u * V := fun u ↦ by
    rw [hXXt_eq, hXtX_eq, posSemidefRpow_orthogonal_conj_inf hU hXXt_herm,
      posSemidefRpow_orthogonal_conj_inf hVt hXtX_herm, Matrix.transpose_transpose]
    calc (U * Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * Uᵀ) * (U * P * V) *
          (Vᵀ * Matrix.posSemidefRpow u (Xᵀ * X) * V)
        = U * Matrix.posSemidefRpow (1 - u) (X * Xᵀ) * ((Uᵀ * U) * P * (V * Vᵀ)) *
            Matrix.posSemidefRpow u (Xᵀ * X) * V := by simp only [Matrix.mul_assoc]
      _ = U * M u * V := by
          rw [hUgram, hVorth, Matrix.one_mul, Matrix.mul_one]; simp [M, Matrix.mul_assoc]
  have hint_term : ∀ (r c a b : Fin d),
      IntegrableOn (fun u : ℝ ↦ (U r a * V b c) * M u a b) (Set.Ioc 0 1) := fun r c a b ↦
    ((continuous_const.mul
      (continuous_dlnMetricInfOp_integrand_mat X P a b)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_row : ∀ (r c a : Fin d),
      IntegrableOn (fun u : ℝ ↦ ∑ b : Fin d, (U r a * V b c) * M u a b) (Set.Ioc 0 1) :=
    fun r c a ↦ integrable_sum_finset_mat Finset.univ fun b _ ↦ hint_term r c a b
  ext r c
  rw [dlnMetricInfOpCLM_apply_entry]
  simp_rw [hint_mat]
  have hsum_eq : (fun u : ℝ ↦ (U * M u * V) r c) =
      fun u : ℝ ↦ ∑ a : Fin d, ∑ b : Fin d, (U r a * V b c) * M u a b := by
    funext u; simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  rw [hsum_eq, integral_sum_finset_mat Finset.univ fun a _ ↦ hint_row r c a]
  have hrhs : (U * dlnMetricInfOpCLM d X P * V) r c =
      ∑ a : Fin d, ∑ b : Fin d, (U r a * V b c) * (dlnMetricInfOpCLM d X P) a b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_sum_finset_mat Finset.univ fun b _ ↦ hint_term r c a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, ← dlnMetricInfOpCLM_apply_entry]

/-- Orthogonal equivariance of `frobeniusGrad (freeEnergyInfMatrix E d β)`. -/
theorem frobeniusGrad_freeEnergyInfMatrix_orthogonal_mul {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    frobeniusGrad (freeEnergyInfMatrix E d β) (U * X * V) =
      U * frobeniusGrad (freeEnergyInfMatrix E d β) X * V := by
  have hUXV : IsUnit (U * X * V).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact ((orthogonalGroup_det_isUnit_inf hU).mul hX).mul (orthogonalGroup_det_isUnit_inf hV)
  exact frobeniusGrad_orthogonal_mul (freeEnergyInfMatrix E d β) hU hV
    (fun Y ↦ freeEnergyInfMatrix_orthogonal_mul E d β hU hV Y)
    (differentiableAt_freeEnergyInfMatrix_of_c1 β hg_diff hf_c1 hUXV)

/-- Orthogonal equivariance of `matrixFlowInfRHS E d β`. -/
theorem matrixFlowInfRHS_orthogonal_mul {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsUnit X.det) :
    matrixFlowInfRHS E d β (U * X * V) = U * matrixFlowInfRHS E d β X * V := by
  rw [matrixFlowInfRHS_def, matrixFlowInfRHS_def,
    frobeniusGrad_freeEnergyInfMatrix_orthogonal_mul β hg_diff hf_c1 hU hV hX,
    dlnMetricInfOpCLM_orthogonal_mul hU hV, Matrix.mul_neg, Matrix.neg_mul]

/-- Permutation invariance of `dlnEntropyInfChamber d`. -/
theorem dlnEntropyInfChamber_comp_perm {d : ℕ} (π : Equiv.Perm (Fin d)) (σ : Fin d → ℝ) :
    dlnEntropyInfChamber d (σ ∘ π) = dlnEntropyInfChamber d σ := by
  rw [dlnEntropyInfChamber_def, dlnEntropyInfChamber_def]
  congr 1
  let f : Fin d → Fin d → ℝ := fun i j ↦ Real.log (if σ i = σ j then σ i ^ 2
    else (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2)))
  have hf_symm : ∀ a b : Fin d, f a b = f b a := fun a b ↦ by
    dsimp only [f]
    by_cases hab : σ a = σ b
    · simp [hab]
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rw [show σ b ^ 2 - σ a ^ 2 = -(σ a ^ 2 - σ b ^ 2) by ring,
        show Real.log (σ b ^ 2) - Real.log (σ a ^ 2) =
          -(Real.log (σ a ^ 2) - Real.log (σ b ^ 2)) by ring, neg_div_neg_eq]
  have hdouble (τ : Fin d → ℝ) :
      2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Real.log (if τ i = τ j then τ i ^ 2
          else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2))) := by
    let g : Fin d → Fin d → ℝ := fun i j ↦ Real.log (if τ i = τ j then τ i ^ 2
      else (τ i ^ 2 - τ j ^ 2) / (Real.log (τ i ^ 2) - Real.log (τ j ^ 2)))
    have hg_symm : ∀ a b : Fin d, g a b = g b a := fun a b ↦ by
      dsimp only [g]
      by_cases hab : τ a = τ b
      · simp [hab]
      · simp only [hab, Ne.symm hab, ↓reduceIte]
        rw [show τ b ^ 2 - τ a ^ 2 = -(τ a ^ 2 - τ b ^ 2) by ring,
          show Real.log (τ b ^ 2) - Real.log (τ a ^ 2) =
            -(Real.log (τ a ^ 2) - Real.log (τ b ^ 2)) by ring, neg_div_neg_eq]
    have hswap : (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, g i j) =
        ∑ i : Fin d, ∑ j ∈ Finset.Iio i, g i j := by
      have h1 : ∀ i : Fin d, (∑ j ∈ Finset.Ioi i, g i j) =
          ∑ j : Fin d, if i < j then g i j else 0 := fun i ↦ by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      have h2 : ∀ i : Fin d, (∑ j ∈ Finset.Iio i, g i j) =
          ∑ j : Fin d, if j < i then g i j else 0 := fun i ↦ by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [hg_symm]
    change 2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, g i j =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, g i j
    rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
      Finset.disjoint_left.mpr fun _ hm1 hm2 ↦
        lt_asymm (Finset.mem_Ioi.mp hm1) (Finset.mem_Iio.mp hm2)
    rw [← hunion, Finset.sum_union hdisj]
  have hbij : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f (π i) (π j) =
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j := by
    have hinner : ∀ i : Fin d,
        ∑ j ∈ Finset.univ.erase i, f (π i) (π j) =
          ∑ j ∈ Finset.univ.erase (π i), f (π i) j := fun i ↦ by
      refine Finset.sum_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (π.injective h), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact π.injective h
      · intro k hk; refine ⟨π.symm k, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, by simp⟩
        exact (Finset.mem_erase.mp hk).1 (by rw [← h]; simp)
      · intro j _; rfl
    simp_rw [hinner]
    exact Equiv.sum_comp π (fun i ↦ ∑ j ∈ Finset.univ.erase i, f i j)
  have hd1 := hdouble (σ ∘ π)
  have hd2 := hdouble σ
  dsimp only [f, Function.comp_apply] at hbij
  dsimp only [Function.comp_apply] at hd1 ⊢
  linarith

/-- Permutation invariance of `freeEnergyInfChamber`. -/
theorem freeEnergyInfChamber_comp_perm {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (π : Equiv.Perm (Fin d)) (σ : Fin d → ℝ) :
    freeEnergyInfChamber E d β (σ ∘ π) = freeEnergyInfChamber E d β σ := by
  rw [freeEnergyInfChamber_def, freeEnergyInfChamber_def, dlnEntropyInfChamber_comp_perm]
  have hE : E.evalChamber (σ ∘ π) = E.evalChamber σ := by
    simp only [SpectralEnergy.evalChamber_apply, Function.comp_apply]
    rw [Equiv.sum_comp π (fun i ↦ E.f (σ i))]
  rw [hE]

/-- Diagonal evaluation `freeEnergyInfMatrix E d β (diagonal σ) = freeEnergyInfChamber E d β σ`. -/
theorem freeEnergyInfMatrix_diagonal_eq (E : SpectralEnergy) {d : ℕ} (β : ℝ)
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    freeEnergyInfMatrix E d β (Matrix.diagonal σ) = freeEnergyInfChamber E d β σ := by
  let π := Tuple.sortDesc σ
  have hU : (π⁻¹).permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Matrix.permMatrix_mem_orthogonalGroup ℝ π⁻¹
  have hUt : ((π⁻¹).permMatrix ℝ)ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    transpose_mem_orthogonalGroup_inf hU
  have hanti : Antitone (σ ∘ π) := Tuple.antitone_sortDesc σ
  have hnonneg : ∀ i, 0 ≤ (σ ∘ π) i := fun i ↦ (hpos (π i)).le
  calc
    freeEnergyInfMatrix E d β (Matrix.diagonal σ)
        = freeEnergyInfMatrix E d β
            ((π⁻¹).permMatrix ℝ * Matrix.diagonal (σ ∘ π) * ((π⁻¹).permMatrix ℝ)ᵀ) := by
          rw [orthogonal_perm_diagonal_eq_inf]
    _ = freeEnergyInfMatrix E d β (Matrix.diagonal (σ ∘ π)) :=
          freeEnergyInfMatrix_orthogonal_mul E d β hU hUt (Matrix.diagonal (σ ∘ π))
    _ = freeEnergyInfChamber E d β (singularValues (Matrix.diagonal (σ ∘ π))) :=
          freeEnergyInfMatrix_eq_freeEnergyInfChamber E d β _
    _ = freeEnergyInfChamber E d β (σ ∘ π) := by rw [singularValues_diagonal hanti hnonneg]
    _ = freeEnergyInfChamber E d β σ := freeEnergyInfChamber_comp_perm β π σ

private lemma isUnit_det_diagonal_of_pos_inf {d : ℕ} {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    IsUnit (Matrix.diagonal σ).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_pos (fun i _ ↦ hpos i)).ne'

/-- Diagonal Frobenius gradient: `frobeniusGrad (freeEnergyInfMatrix E d β) (diagonal σ)` is
diagonal with entries `∂_{σ_i} F_β^∞(σ)`. -/
theorem frobeniusGrad_freeEnergyInfMatrix_diagonal {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    frobeniusGrad (freeEnergyInfMatrix E d β) (Matrix.diagonal σ) =
      Matrix.diagonal (fun i ↦ fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1)) := by
  have hX : IsUnit (Matrix.diagonal σ).det := isUnit_det_diagonal_of_pos_inf hpos
  let G := frobeniusGrad (freeEnergyInfMatrix E d β) (Matrix.diagonal σ)
  have hoff : ∀ i j : Fin d, i ≠ j → G i j = 0 := fun i j hij ↦ by
    let R : Matrix (Fin d) (Fin d) ℝ := TauCeti.orthogonalDiagonalReflection ℝ i
    have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (TauCeti.orthogonalDiagonalReflection ℝ i).2
    have hRdiag : R * Matrix.diagonal σ * R = Matrix.diagonal σ := by
      ext a b
      simp only [R, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul_diagonal]
      by_cases hab : a = b
      · subst hab; by_cases ha : a = i <;> simp [ha]
      · simp [hab]
    have heq := frobeniusGrad_freeEnergyInfMatrix_orthogonal_mul β hg_diff hf_c1 hR hR hX
    rw [hRdiag] at heq
    have hent := congrFun (congrFun heq i) j
    have hentry : (R * G * R) i j = -G i j := by
      simp only [R, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Function.update_self, Function.update_of_ne hij.symm, Pi.one_apply,
        neg_mul, mul_one, one_mul]
    linarith
  have hdiag : ∀ i : Fin d,
      G i i = fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1) := by
    intro i
    let diagLM : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := Matrix.diagonal
        map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
        map_smul' := fun c x ↦ by simp [Matrix.diagonal_smul] }
    let diagL : (Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := diagLM.toContinuousLinearMap
    let e : Fin d → ℝ := Pi.single i 1
    let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ diagL (σ + t • e)
    have hline : HasDerivAt (fun t : ℝ ↦ σ + t • e) e 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const e
      simpa using h.const_add σ
    have hγ : HasDerivAt γ (Matrix.single i i (1 : ℝ)) 0 := by
      have hcomp := diagL.hasFDerivAt.comp_hasDerivAt 0 hline
      refine hcomp.congr_deriv ?_
      ext a b
      simp only [diagL, diagLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.diagonal_apply, Matrix.single_apply, e, Pi.single_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai, Ne.symm hai]
      · simp [hab, show ¬ (i = a ∧ i = b) from fun h ↦ hab (h.1.symm.trans h.2)]
    have hγ0 : γ 0 = Matrix.diagonal σ := by simp [γ, diagL, diagLM]
    have hF_diff := differentiableAt_freeEnergyInfMatrix_of_c1 β hg_diff hf_c1 hX
    have hLHS : HasDerivAt (fun t : ℝ ↦ freeEnergyInfMatrix E d β (γ t)) (G i i) 0 := by
      have hF0 : HasFDerivAt (freeEnergyInfMatrix E d β)
          (fderiv ℝ (freeEnergyInfMatrix E d β) (Matrix.diagonal σ)) (γ 0) :=
        hγ0.symm ▸ hF_diff.hasFDerivAt
      have hc := hF0.comp_hasDerivAt 0 hγ
      simpa only [Function.comp_def, G, frobeniusGrad_apply] using hc
    have hC_diff : DifferentiableAt ℝ (freeEnergyInfChamber E d β) σ := by
      have hf_at : ∀ k, DifferentiableAt ℝ E.f (σ k) := fun k ↦
        ((hf_c1.contDiffAt (isOpen_Ioi.mem_nhds (hpos k))).differentiableAt (by norm_num))
      exact (hasFDerivAt_freeEnergyInfChamber β hpos (hg_diff _) hf_at).differentiableAt
    have hRHS : HasDerivAt (fun t : ℝ ↦ freeEnergyInfChamber E d β (σ + t • e))
        (fderiv ℝ (freeEnergyInfChamber E d β) σ e) 0 := by
      have hC0 : HasFDerivAt (freeEnergyInfChamber E d β)
          (fderiv ℝ (freeEnergyInfChamber E d β) σ) (σ + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using hC_diff.hasFDerivAt
      exact (hC0.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun t : ℝ ↦ freeEnergyInfMatrix E d β (γ t)) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ freeEnergyInfChamber E d β (σ + t • e)) := by
      have hopen : IsOpen {t : ℝ | ∀ k : Fin d, 0 < (σ + t • e) k} := by
        rw [show {t : ℝ | ∀ k : Fin d, 0 < (σ + t • e) k} =
            ⋂ k : Fin d, {t : ℝ | 0 < σ k + t * e k} by ext t; simp]
        exact isOpen_iInter_of_finite fun k ↦
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hpos)] with t ht
      exact freeEnergyInfMatrix_diagonal_eq E β ht
    exact hLHS.unique (hRHS.congr_of_eventuallyEq hev)
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; exact hdiag i
  · simp only [hij, ↓reduceIte]; exact hoff i j hij

/-- Diagonal reduction of `matrixFlowInfRHS`:
`matrixFlowInfRHS E d β (diagonal σ) = diagonal (chamberFlowInfVec E d β σ)`. -/
theorem matrixFlowInfRHS_diagonal_eq {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    matrixFlowInfRHS E d β (Matrix.diagonal σ) = Matrix.diagonal (chamberFlowInfVec E d β σ) := by
  have hdiag_mul :
      Matrix.diagonal σ * (Matrix.diagonal σ)ᵀ = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  have hdiag_mul' :
      (Matrix.diagonal σ)ᵀ * Matrix.diagonal σ = Matrix.diagonal (fun i ↦ σ i ^ 2) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring
  rw [matrixFlowInfRHS_def, frobeniusGrad_freeEnergyInfMatrix_diagonal β hg_diff hf_c1 hpos]
  ext a b
  rw [Matrix.neg_apply, dlnMetricInfOpCLM_apply_entry, hdiag_mul, hdiag_mul']
  set g : Fin d → ℝ := fun i ↦ fderiv ℝ (freeEnergyInfChamber E d β) σ (Pi.single i 1)
  have hconst : ∀ u : ℝ,
      Matrix.posSemidefRpow (1 - u) (Matrix.diagonal (fun i ↦ σ i ^ 2)) * Matrix.diagonal g *
          Matrix.posSemidefRpow u (Matrix.diagonal (fun i ↦ σ i ^ 2)) =
        Matrix.diagonal (fun i ↦ σ i ^ 2 * g i) := fun u ↦ by
    rw [posSemidefRpow_diagonal_sq_inf hpos, posSemidefRpow_diagonal_sq_inf hpos,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    calc σ i ^ (2 * (1 - u)) * g i * σ i ^ (2 * u)
        = (σ i ^ (2 * (1 - u)) * σ i ^ (2 * u)) * g i := by ring
      _ = σ i ^ 2 * g i := by
        rw [← Real.rpow_add (hpos i), show 2 * (1 - u) + 2 * u = 2 by ring, Real.rpow_two]
  have hint_eq : (fun u : ℝ ↦
      (Matrix.posSemidefRpow (1 - u) (Matrix.diagonal (fun i ↦ σ i ^ 2)) *
        Matrix.diagonal g *
        Matrix.posSemidefRpow u (Matrix.diagonal (fun i ↦ σ i ^ 2))) a b) =
      fun _ ↦ Matrix.diagonal (fun i ↦ σ i ^ 2 * g i) a b :=
    funext fun u ↦ congrFun (congrFun (hconst u) a) b
  rw [hint_eq, setIntegral_const, smul_eq_mul]
  have hvol : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Ioc]
  rw [hvol, one_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab; simp [g, chamberFlowInfVec_apply, chamberFlowInfRHS_apply]
  · simp

/-- SVD reduction of `matrixFlowInfRHS`:
`matrixFlowInfRHS E d β (U * diagonal σ * Vᵀ) = U * diagonal (chamberFlowInfVec E d β σ) * Vᵀ`. -/
theorem matrixFlowInfRHS_svd_eq {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i) :
    matrixFlowInfRHS E d β (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (chamberFlowInfVec E d β σ) * Vᵀ := by
  rw [matrixFlowInfRHS_orthogonal_mul β hg_diff hf_c1 hU (transpose_mem_orthogonalGroup_inf hV)
    (isUnit_det_diagonal_of_pos_inf hpos), matrixFlowInfRHS_diagonal_eq β hg_diff hf_c1 hpos]

end InfEquivarianceAndDiagonal

/-! ### 2. Infinite-Depth SVD Decoupling (`\dot U = \dot V = 0`) -/

section InfSVDDecoupling

private lemma hasDerivAt_matrix_entry_inf {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (i j : Fin d) :
    HasDerivAt (fun τ ↦ M τ i j) (M' i j) t := by
  have h := (matrixEntryCLM d i j).hasFDerivAt.comp_hasDerivAt t hM
  rw [matrixEntryCLM_apply] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (matrixEntryCLM_apply d i j (M τ)).symm)

private lemma matrix_eq_sum_single_basis_inf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro r _ hr; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hr]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma hasDerivAt_of_matrix_entry_inf {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {M' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin d, HasDerivAt (fun τ ↦ M τ i j) (M' i j) t) :
    HasDerivAt M M' t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin d, ∑ j : Fin d, M τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin d, ∑ j : Fin d, M' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hM i j).smul_const _
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    matrix_eq_sum_single_basis_inf (M τ))).congr_deriv (matrix_eq_sum_single_basis_inf M').symm

private lemma orthogonal_deriv_skew_inf {d : ℕ} {U : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {U' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hU_orth : ∀ τ, U τ ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hU_deriv : HasDerivAt U U' t) :
    ((U t)ᵀ * U')ᵀ + (U t)ᵀ * U' = 0 := by
  ext i j
  have hconst : (fun τ ↦ ∑ k : Fin d, U τ k i * U τ k j) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    funext τ
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hU_orth τ)) i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin d, U τ k i * U τ k j)
      (∑ k : Fin d, (U' k i * U t k j + U t k i * U' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_entry_inf hU_deriv k i).mul (hasDerivAt_matrix_entry_inf hU_deriv k j)
  have hzero := (hasDerivAt_const t ((1 : Matrix (Fin d) (Fin d) ℝ) i j)).unique
    (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hconst.symm)))
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.zero_apply]
  calc (∑ k : Fin d, U t k j * U' k i) + ∑ k : Fin d, U t k i * U' k j
      = ∑ k : Fin d, (U' k i * U t k j + U t k i * U' k j) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := hzero.symm

private lemma hasDerivAt_svd_product_inf {d : ℕ}
    {U V : ℝ → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ → Fin d → ℝ}
    {U' V' : Matrix (Fin d) (Fin d) ℝ} {σ' : Fin d → ℝ} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ ↦ U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ)
      (U' * Matrix.diagonal (σ t) * (V t)ᵀ + U t * Matrix.diagonal σ' * (V t)ᵀ +
        U t * Matrix.diagonal (σ t) * V'ᵀ) t := by
  have hσk : ∀ k : Fin d, HasDerivAt (fun τ ↦ σ τ k) (σ' k) t := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt t hσ
  refine hasDerivAt_of_matrix_entry_inf fun i j ↦ ?_
  have hfun : (fun τ ↦ (U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ) i j) =
      fun τ ↦ ∑ k : Fin d, (U τ i k * σ τ k) * V τ j k := by
    funext τ; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin d, (U τ i k * σ τ k) * V τ j k)
      (∑ k : Fin d, ((U' i k * σ t k + U t i k * σ' k) * V t j k +
        (U t i k * σ t k) * V' j k)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_matrix_entry_inf hU i k).mul (hσk k)).mul (hasDerivAt_matrix_entry_inf hV j k)
  refine hsum.congr_deriv ?_
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.transpose_apply]; ring

/-- Forward infinite-depth SVD evolution with constant `U, V ∈ O_d`. -/
theorem hasDerivAt_matrixFlowInfRHS_of_svd_const {E : SpectralEnergy} {d : ℕ}
    (β : ℝ) (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) {σ : ℝ → Fin d → ℝ} {t : ℝ}
    (hpos : ∀ i, 0 < σ t i)
    (hflow : HasDerivAt σ (chamberFlowInfVec E d β (σ t)) t) :
    HasDerivAt (fun τ ↦ U * Matrix.diagonal (σ τ) * Vᵀ)
      (matrixFlowInfRHS E d β (U * Matrix.diagonal (σ t) * Vᵀ)) t := by
  have hprod := hasDerivAt_svd_product_inf (hasDerivAt_const t U) (hasDerivAt_const t V) hflow
  rw [Matrix.zero_mul, Matrix.zero_mul, zero_add, Matrix.transpose_zero, Matrix.mul_zero,
    add_zero, ← matrixFlowInfRHS_svd_eq β hg_diff hf_c1 hU hV hpos] at hprod
  exact hprod

/-- Infinite-depth SVD decoupling: along simple positive singular values,
`X' = matrixFlowInfRHS E d β X` implies `U' = 0`, `V' = 0`, `(U Vᵀ)' = 0`, and
`σ' = chamberFlowInfVec E d β (σ t)`. -/
theorem svd_decoupling_inf_of_hasDerivAt {E : SpectralEnergy} {d : ℕ} (β : ℝ)
    (hg_diff : Differentiable ℝ E.g) (hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0))
    {U V : ℝ → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ → Fin d → ℝ}
    {U' V' : Matrix (Fin d) (Fin d) ℝ} {σ' : Fin d → ℝ} {t : ℝ}
    (hU_orth : ∀ τ, U τ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV_orth : ∀ τ, V τ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hpos : ∀ i, 0 < σ t i) (hdist : ∀ i j, i ≠ j → σ t i ≠ σ t j)
    (hU_deriv : HasDerivAt U U' t) (hV_deriv : HasDerivAt V V' t) (hσ_deriv : HasDerivAt σ σ' t)
    (hflow : HasDerivAt (fun τ ↦ U τ * Matrix.diagonal (σ τ) * (V τ)ᵀ)
      (matrixFlowInfRHS E d β (U t * Matrix.diagonal (σ t) * (V t)ᵀ)) t) :
    U' = 0 ∧ V' = 0 ∧ U' * (V t)ᵀ + U t * V'ᵀ = 0 ∧
      σ' = chamberFlowInfVec E d β (σ t) := by
  have hprod := hasDerivAt_svd_product_inf hU_deriv hV_deriv hσ_deriv
  have heq_deriv := hprod.unique hflow
  rw [matrixFlowInfRHS_svd_eq β hg_diff hf_c1 (hU_orth t) (hV_orth t) hpos] at heq_deriv
  have hUt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hU_orth t)
  have hUto := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hU_orth t)
  have hVt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hV_orth t)
  have hVto := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hV_orth t)
  let A : Matrix (Fin d) (Fin d) ℝ := (U t)ᵀ * U'
  let B : Matrix (Fin d) (Fin d) ℝ := (V t)ᵀ * V'
  have hA_skew : Aᵀ + A = 0 := orthogonal_deriv_skew_inf hU_orth hU_deriv
  have hB_skew : Bᵀ + B = 0 := orthogonal_deriv_skew_inf hV_orth hV_deriv
  have hA_entry : ∀ i j, A j i = -A i j := fun i j ↦ by
    have h := congrFun (congrFun hA_skew i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h; linarith
  have hB_entry : ∀ i j, B j i = -B i j := fun i j ↦ by
    have h := congrFun (congrFun hB_skew i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h; linarith
  have hA_diag : ∀ i, A i i = 0 := fun i ↦ by linarith [hA_entry i i]
  have hB_diag : ∀ i, B i i = 0 := fun i ↦ by linarith [hB_entry i i]
  have hBt_eq : V'ᵀ * V t = Bᵀ := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hconj : A * Matrix.diagonal (σ t) + Matrix.diagonal σ' +
      Matrix.diagonal (σ t) * Bᵀ = Matrix.diagonal (chamberFlowInfVec E d β (σ t)) := by
    have hmul := congrArg (fun M ↦ (U t)ᵀ * M * V t) heq_deriv
    have h1 : (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ) * V t =
        A * Matrix.diagonal (σ t) := by
      calc (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ) * V t
          = ((U t)ᵀ * U') * Matrix.diagonal (σ t) * ((V t)ᵀ * V t) := by
            simp only [Matrix.mul_assoc]
        _ = A * Matrix.diagonal (σ t) := by rw [hVt, Matrix.mul_one]
    have h2 : (U t)ᵀ * (U t * Matrix.diagonal σ' * (V t)ᵀ) * V t = Matrix.diagonal σ' := by
      calc (U t)ᵀ * (U t * Matrix.diagonal σ' * (V t)ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal σ' * ((V t)ᵀ * V t) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ' := by rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
    have h3 : (U t)ᵀ * (U t * Matrix.diagonal (σ t) * V'ᵀ) * V t =
        Matrix.diagonal (σ t) * Bᵀ := by
      calc (U t)ᵀ * (U t * Matrix.diagonal (σ t) * V'ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal (σ t) * (V'ᵀ * V t) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (σ t) * Bᵀ := by rw [hUt, Matrix.one_mul, hBt_eq]
    have h4 : (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowInfVec E d β (σ t)) * (V t)ᵀ) * V t =
        Matrix.diagonal (chamberFlowInfVec E d β (σ t)) := by
      calc (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowInfVec E d β (σ t)) * (V t)ᵀ) * V t
          = ((U t)ᵀ * U t) * Matrix.diagonal (chamberFlowInfVec E d β (σ t)) *
              ((V t)ᵀ * V t) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (chamberFlowInfVec E d β (σ t)) := by
            rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
    calc A * Matrix.diagonal (σ t) + Matrix.diagonal σ' + Matrix.diagonal (σ t) * Bᵀ
        = (U t)ᵀ * (U' * Matrix.diagonal (σ t) * (V t)ᵀ + U t * Matrix.diagonal σ' * (V t)ᵀ +
            U t * Matrix.diagonal (σ t) * V'ᵀ) * V t := by
          simp only [Matrix.mul_add, Matrix.add_mul, h1, h2, h3]
      _ = (U t)ᵀ * (U t * Matrix.diagonal (chamberFlowInfVec E d β (σ t)) * (V t)ᵀ) * V t := hmul
      _ = Matrix.diagonal (chamberFlowInfVec E d β (σ t)) := h4
  have hA_zero : A = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hA_diag i
    · have h1 := congrFun (congrFun hconj i) j
      have h2 := congrFun (congrFun hconj j) i
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply, hij, Ne.symm hij, ↓reduceIte, Matrix.transpose_apply,
        add_zero] at h1 h2
      rw [hB_entry i j] at h1; rw [hA_entry i j] at h2
      have hlin : (σ t j ^ 2 - σ t i ^ 2) * A i j = 0 := by
        linear_combination σ t j * h1 + σ t i * h2
      have hdiff : σ t j ^ 2 - σ t i ^ 2 ≠ 0 := by
        rw [show σ t j ^ 2 - σ t i ^ 2 = (σ t j - σ t i) * (σ t j + σ t i) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr (hdist i j hij).symm) (add_pos (hpos j) (hpos i)).ne'
      exact (mul_eq_zero.mp hlin).resolve_left hdiff
  have hB_zero : B = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hB_diag i
    · have h1 := congrFun (congrFun hconj i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_apply, hij, ↓reduceIte,
        Matrix.transpose_apply, hA_zero, zero_mul, zero_add, hB_entry i j] at h1
      have hne : -(σ t i) ≠ 0 := neg_ne_zero.mpr (hpos i).ne'
      have hmul0 : -(σ t i) * B i j = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hU'_zero : U' = 0 := by
    calc U' = (U t * (U t)ᵀ) * U' := by rw [hUto, Matrix.one_mul]
      _ = U t * A := by simp only [Matrix.mul_assoc, A]
      _ = 0 := by rw [hA_zero, Matrix.mul_zero]
  have hV'_zero : V' = 0 := by
    calc V' = (V t * (V t)ᵀ) * V' := by rw [hVto, Matrix.one_mul]
      _ = V t * B := by simp only [Matrix.mul_assoc, B]
      _ = 0 := by rw [hB_zero, Matrix.mul_zero]
  refine ⟨hU'_zero, hV'_zero, by simp [hU'_zero, hV'_zero], ?_⟩
  ext i; have h := congrFun (congrFun hconj i) i; simpa [hA_zero, hB_zero] using h

end InfSVDDecoupling

/-! ### 3. Infinite-Depth Matrix Equilibrium Orbit (`cor:matrix-orbit`, `2 ≤ d`) -/

section InfMatrixOrbit

private lemma matrixEquilibriumOrbit_subset_invertibleMatricesOpen_inf {d : ℕ} {s : ℝ}
    (hs : 0 < s) : matrixEquilibriumOrbit d s ⊆ (invertibleMatricesOpen d : Set _) := by
  intro X hX; rcases mem_matrixEquilibriumOrbit_iff.mp hX with ⟨Q, hQ, rfl⟩
  rw [SetLike.mem_coe, mem_invertibleMatricesOpen_iff, Matrix.det_smul, Fintype.card_fin]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero d hs.ne'))
    (orthogonalGroup_det_isUnit_inf hQ)

/-- **Corollary 1.5 infinite-depth counterpart** (`\label{cor:matrix-orbit}`, Remark 1.4):
for ALL `2 ≤ d` (without any `(2, 2)` exception), `0 < β`, convex `C¹` `g`, `C¹` `f`, and
positive witness `∃ σ₁ > 0, 0 < g'(d f(σ₁)) f'(σ₁)`, the equilibrium and global minimizer set of
`freeEnergyInfMatrix E d β` on `invertibleMatricesOpen d` equals
`matrixEquilibriumOrbit d (balanceInfSigma E d β)`. -/
theorem equilibrium_and_minimizer_freeEnergyInfMatrix {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g)) (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁) :
    let σStar := balanceInfSigma E d β
    matrixEquilibriumOrbit d σStar ⊆ (invertibleMatricesOpen d : Set _) ∧
      (∀ X ∈ (invertibleMatricesOpen d : Set _),
        matrixFlowInfRHS E d β X = 0 ↔ X ∈ matrixEquilibriumOrbit d σStar) ∧
      (∀ X ∈ matrixEquilibriumOrbit d σStar,
        IsMinOn (freeEnergyInfMatrix E d β) (invertibleMatricesOpen d : Set _) X) ∧
      {X ∈ (invertibleMatricesOpen d : Set _) |
          IsMinOn (freeEnergyInfMatrix E d β) (invertibleMatricesOpen d : Set _) X} =
        matrixEquilibriumOrbit d σStar := by
  dsimp only
  set σStar := balanceInfSigma E d β
  have hthm := equilibrium_and_minimizer_freeEnergyInfChamber hd hβ hg_conv hg_diff hg_cont
    hf_diff hf_cont hpos_witness
  rcases hthm with ⟨hvec_mem, hchar, hmin_vec, hmin_set⟩
  have hσStar_pos : 0 < σStar := by
    simpa [σStar] using (mem_svChamber_iff.mp hvec_mem).2 ⟨0, by omega⟩
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) :=
    contDiffOn_one_of_differentiableOn_deriv hf_diff hf_cont
  have horb_sub : matrixEquilibriumOrbit d σStar ⊆ (invertibleMatricesOpen d : Set _) :=
    matrixEquilibriumOrbit_subset_invertibleMatricesOpen_inf hσStar_pos
  have hequil : ∀ X ∈ (invertibleMatricesOpen d : Set _),
      matrixFlowInfRHS E d β X = 0 ↔ X ∈ matrixEquilibriumOrbit d σStar := by
    intro X hX
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    let Xgl := Matrix.nonsingInvUnit X hX'
    let D := Matrix.canonicalFullSVD X
    have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
    have hσ_mem : singularValues X ∈ svChamber d := singularValues_mem_svChamber Xgl
    have hσ_pos : ∀ i, 0 < singularValues X i := (mem_svChamber_iff.mp hσ_mem).2
    have hX_svd : X = D.U * Matrix.diagonal (singularValues X) * D.Vᵀ := by
      have hSig : D.sigmaMatrix = Matrix.diagonal (singularValues X) := by
        ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact singularValues_eq_of_isFullSVD hD i
        · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); simp [hij, hval]
      conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSig]
    have hflow_eq : matrixFlowInfRHS E d β X =
        D.U * Matrix.diagonal (chamberFlowInfVec E d β (singularValues X)) * D.Vᵀ := by
      conv_lhs => rw [hX_svd]
      exact matrixFlowInfRHS_svd_eq β hg_diff hf_c1 hD.1 hD.2.1 hσ_pos
    have hUt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
    have hVt := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
    rw [← singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le,
      ← hchar (singularValues X) hσ_mem]
    constructor
    · intro h0 i
      have hdiag0 : Matrix.diagonal (chamberFlowInfVec E d β (singularValues X)) = 0 := by
        calc Matrix.diagonal (chamberFlowInfVec E d β (singularValues X))
            = (D.Uᵀ * D.U) * Matrix.diagonal (chamberFlowInfVec E d β (singularValues X)) *
                (D.Vᵀ * D.V) := by rw [hUt, hVt, Matrix.one_mul, Matrix.mul_one]
          _ = D.Uᵀ * (D.U * Matrix.diagonal (chamberFlowInfVec E d β (singularValues X)) *
                D.Vᵀ) * D.V := by simp only [Matrix.mul_assoc]
          _ = D.Uᵀ * matrixFlowInfRHS E d β X * D.V := by rw [← hflow_eq]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hent := congrFun (congrFun hdiag0 i) i
      simpa only [Matrix.diagonal_apply, ↓reduceIte, chamberFlowInfVec_apply,
        Matrix.zero_apply] using hent
    · intro h0
      have hdiag0 : Matrix.diagonal (chamberFlowInfVec E d β (singularValues X)) = 0 := by
        ext i j; rw [Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs with hij
        · subst hij; exact (chamberFlowInfVec_apply E d β (singularValues X) i).trans (h0 i)
        · rfl
      rw [hflow_eq, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hmin : ∀ X ∈ matrixEquilibriumOrbit d σStar,
      IsMinOn (freeEnergyInfMatrix E d β) (invertibleMatricesOpen d : Set _) X := by
    intro X hX Y hY
    have hσX := (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le).mpr hX
    have hY' := mem_invertibleMatricesOpen_iff.mp hY
    have hσY : singularValues Y ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit Y hY')
    change freeEnergyInfMatrix E d β X ≤ freeEnergyInfMatrix E d β Y
    rw [freeEnergyInfMatrix_eq_freeEnergyInfChamber, freeEnergyInfMatrix_eq_freeEnergyInfChamber,
      hσX]
    exact hmin_vec hσY
  refine ⟨horb_sub, hequil, hmin, ?_⟩
  ext X; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hX, hX_min⟩
    have hX' := mem_invertibleMatricesOpen_iff.mp hX
    have hσ_mem : singularValues X ∈ svChamber d :=
      singularValues_mem_svChamber (Matrix.nonsingInvUnit X hX')
    have hσ_min : IsMinOn (freeEnergyInfChamber E d β) (svChamber d) (singularValues X) := by
      intro τ hτ
      have hτ_pos : ∀ i, 0 < τ i := (mem_svChamber_iff.mp hτ).2
      have hτ_anti : Antitone τ := (mem_svChamber_iff.mp hτ).1
      have hdiag_mem : Matrix.diagonal τ ∈ (invertibleMatricesOpen d : Set _) :=
        mem_invertibleMatricesOpen_iff.mpr (isUnit_det_diagonal_of_pos_inf hτ_pos)
      have hle := hX_min hdiag_mem
      change freeEnergyInfMatrix E d β X ≤ freeEnergyInfMatrix E d β (Matrix.diagonal τ) at hle
      rwa [freeEnergyInfMatrix_eq_freeEnergyInfChamber, freeEnergyInfMatrix_eq_freeEnergyInfChamber,
        singularValues_diagonal hτ_anti (fun i ↦ (hτ_pos i).le)] at hle
    have hσ_in : singularValues X ∈
        {σ ∈ svChamber d | IsMinOn (freeEnergyInfChamber E d β) (svChamber d) σ} :=
      ⟨hσ_mem, hσ_min⟩
    rw [hmin_set, Set.mem_singleton_iff] at hσ_in
    exact (singularValues_eq_vecDiag_iff_mem_matrixEquilibriumOrbit hσStar_pos.le).mp hσ_in
  · intro hX; exact ⟨horb_sub hX, hmin X hX⟩

/-- Infinite-depth Riemannian gradient characterization on `InvertibleMatricesInfManifold d`:
`grad_{g^∞} F_β^∞(X) = 0 ↔ X ∈ matrixEquilibriumOrbit d (balanceInfSigma E d β)`. -/
theorem mgradient_freeEnergyInfMatrix_eq_zero_iff {E : SpectralEnergy} {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hg_conv : ConvexOn ℝ Set.univ E.g) (hg_diff : Differentiable ℝ E.g)
    (hg_cont : Continuous (deriv E.g)) (hf_diff : DifferentiableOn ℝ E.f (Set.Ioi 0))
    (hf_cont : ContinuousOn (deriv E.f) (Set.Ioi 0))
    (hpos_witness : ∃ σ₁ : ℝ, 0 < σ₁ ∧ 0 < deriv E.g ((d : ℝ) * E.f σ₁) * deriv E.f σ₁)
    (X : InvertibleMatricesInfManifold d) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ)
        (freeEnergyInfMatrix E d β ∘ Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) X = 0 ↔
      X.ofWithMetric.1 ∈ matrixEquilibriumOrbit d (balanceInfSigma E d β) := by
  have hf_c1 : ContDiffOn ℝ 1 E.f (Set.Ioi 0) :=
    contDiffOn_one_of_differentiableOn_deriv hf_diff hf_cont
  have hF_diff : DifferentiableAt ℝ (freeEnergyInfMatrix E d β) X.ofWithMetric.1 :=
    differentiableAt_freeEnergyInfMatrix_of_c1 β hg_diff hf_c1
      (mem_invertibleMatricesOpen_iff.mp X.ofWithMetric.2)
  have hcast := neg_mgradient_freeEnergyInfMatrix_eq β X hF_diff
  have hequil := (equilibrium_and_minimizer_freeEnergyInfMatrix hd hβ hg_conv hg_diff hg_cont
    hf_diff hf_cont hpos_witness).2.1 X.ofWithMetric.1 X.ofWithMetric.2
  rw [← hequil, ← hcast, map_neg, neg_eq_zero,
    (tangentSpaceCastModel 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) X).map_eq_zero_iff]

end InfMatrixOrbit

end Papers.arxiv_2512_06137
