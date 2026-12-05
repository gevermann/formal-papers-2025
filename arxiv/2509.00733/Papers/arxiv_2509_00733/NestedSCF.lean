/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Xu, "Effective approximations for
   Hartree-Fock exchange potential", arXiv:2509.00733 (v1), https://arxiv.org/abs/2509.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00733.ApproxExchange

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Level Nested SCF Consistency, Spatial Kernel Integration, and Non-Degenerate Witness

Formalizes the self-consistent field fixed-point equivalence for the two-level nested SCF
iteration (Algorithm 1 of Xu, `arXiv:2509.00733v1`), the spatial integral kernel evaluation on
measurable domains, and a non-degenerate three-dimensional Hilbert-space instantiation with
singular exchange Gram matrix.

## Main declarations

* `Papers.arxiv_2509_00733.isHFEigenstate`,
  `Papers.arxiv_2509_00733.isExactHFSolution`,
  `Papers.arxiv_2509_00733.isNestedSCFFixedPoint`: linearized Hartree–Fock eigenvalue
  equations, exact nonlinear Hartree–Fock self-consistency, and two-level nested SCF fixed
  points.
* `Papers.arxiv_2509_00733.nestedSCFFixedPoint_isExactHFSolution`: proof that any converged
  two-level nested SCF state reproduces an exact Hartree–Fock eigen-family and exact exchange
  energy.
* `Papers.arxiv_2509_00733.approxExchangeIntegral`,
  `Papers.arxiv_2509_00733.approxExchangeIntegral_eq_sum_inner`: spatial kernel integration
  matching the finite-rank operator decomposition.
* `Papers.arxiv_2509_00733.nondegenerate_singular_exchange_witness`: concrete `ℂ³`
  instantiation with `N_e = 2` orthonormal occupied orbitals and a singular rank-1 exchange Gram
  matrix, verifying joint non-vacuity and virtual-space compression.

## Source correspondence

* `Hartree-Fock-Projecct-arxiv2.tex` (`arXiv:2509.00733v1`),
  Section 2.1, Section 2.2,
  and Section 2.3 (Algorithm 1).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2509_00733

section TwoLevelSCF

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Linearized Hartree–Fock eigenvalue equations `(T₀ + V_Har + V_ex) φ_l = eig_l • φ_l` for
occupied orbitals `φ : ι → H` and orbital energies `eig : ι → 𝕜`. -/
def isHFEigenstate (T₀ V_Har V_ex : H →L[𝕜] H) (φ : ι → H) (eig : ι → 𝕜) : Prop :=
  ∀ l : ι, (T₀ + V_Har + V_ex) (φ l) = eig l • φ l

/-- Definitional characterization of `isHFEigenstate`. -/
theorem isHFEigenstate_iff (T₀ V_Har V_ex : H →L[𝕜] H) (φ : ι → H) (eig : ι → 𝕜) :
    isHFEigenstate T₀ V_Har V_ex φ eig ↔ ∀ l : ι, (T₀ + V_Har + V_ex) (φ l) = eig l • φ l := by
  rw [isHFEigenstate]

/-- Exact nonlinear self-consistent Hartree–Fock stationarity: `(φ, eig)` is an eigen-family of
`T₀ + V_Har[P[φ]] + V_x[P[φ]]`. -/
def isExactHFSolution [Fintype ι] (T₀ : H →L[𝕜] H)
    (V_Har V_x : (H →L[𝕜] H) → (H →L[𝕜] H)) (φ : ι → H) (eig : ι → 𝕜) : Prop :=
  let P := densityMatrixOp (𝕜 := 𝕜) φ
  isHFEigenstate T₀ (V_Har P) (V_x P) φ eig

/-- Definitional characterization of `isExactHFSolution`. -/
theorem isExactHFSolution_iff [Fintype ι] (T₀ : H →L[𝕜] H)
    (V_Har V_x : (H →L[𝕜] H) → (H →L[𝕜] H)) (φ : ι → H) (eig : ι → 𝕜) :
    isExactHFSolution T₀ V_Har V_x φ eig ↔
      ∀ l : ι,
        (T₀ + V_Har (densityMatrixOp (𝕜 := 𝕜) φ) + V_x (densityMatrixOp (𝕜 := 𝕜) φ)) (φ l) =
          eig l • φ l := by
  rw [isExactHFSolution, isHFEigenstate]

/-- Converged two-level nested SCF fixed point (Algorithm 1): `φ` is orthonormal, `A₁₁` is
Hermitian, and `(φ, eig)` solves the inner-loop eigenvalue problem with the outer-loop
approximate exchange operator constructed from `φ`. -/
def isNestedSCFFixedPoint [Fintype ι] [DecidableEq ι] (T₀ : H →L[𝕜] H)
    (V_Har V_x : (H →L[𝕜] H) → (H →L[𝕜] H)) (A₁₁ : Matrix ι ι 𝕜)
    (φ : ι → H) (eig : ι → 𝕜) : Prop :=
  let P := densityMatrixOp (𝕜 := 𝕜) φ
  let VxP := V_x P
  let Vtilde := approxExchangeOp (𝕜 := 𝕜) (orbitAction VxP φ) φ
    (canonicalBlockMatrix (exchangeGramMatrix VxP φ) A₁₁)
  Orthonormal 𝕜 φ ∧
  A₁₁.IsHermitian ∧
  isHFEigenstate T₀ (V_Har P) Vtilde φ eig

/-- Definitional characterization of `isNestedSCFFixedPoint`. -/
theorem isNestedSCFFixedPoint_iff [Fintype ι] [DecidableEq ι] (T₀ : H →L[𝕜] H)
    (V_Har V_x : (H →L[𝕜] H) → (H →L[𝕜] H)) (A₁₁ : Matrix ι ι 𝕜)
    (φ : ι → H) (eig : ι → 𝕜) :
    isNestedSCFFixedPoint T₀ V_Har V_x A₁₁ φ eig ↔
      Orthonormal 𝕜 φ ∧
      A₁₁.IsHermitian ∧
      ∀ l : ι,
        (T₀ + V_Har (densityMatrixOp (𝕜 := 𝕜) φ) +
          approxExchangeOp (𝕜 := 𝕜) (orbitAction (V_x (densityMatrixOp (𝕜 := 𝕜) φ)) φ) φ
            (canonicalBlockMatrix
              (exchangeGramMatrix (V_x (densityMatrixOp (𝕜 := 𝕜) φ)) φ) A₁₁)) (φ l) =
          eig l • φ l := by
  rw [isNestedSCFFixedPoint, isHFEigenstate]

/-- **Two-Level Nested SCF Exactness Theorem**: when `V_x (densityMatrixOp φ)` is self-adjoint,
every converged two-level nested SCF fixed point `(φ, eig)` is an exact self-consistent solution of
the nonlinear Hartree–Fock equation and reproduces the exact Hartree–Fock exchange energy. -/
theorem nestedSCFFixedPoint_isExactHFSolution [CompleteSpace H] [Fintype ι] [DecidableEq ι]
    {T₀ : H →L[𝕜] H} {V_Har V_x : (H →L[𝕜] H) → (H →L[𝕜] H)} {A₁₁ : Matrix ι ι 𝕜}
    {φ : ι → H} {eig : ι → 𝕜}
    (hV : IsSelfAdjoint (V_x (densityMatrixOp (𝕜 := 𝕜) φ)))
    (hfp : isNestedSCFFixedPoint T₀ V_Har V_x A₁₁ φ eig) :
    let P := densityMatrixOp (𝕜 := 𝕜) φ
    let VxP := V_x P
    let Vtilde := approxExchangeOp (𝕜 := 𝕜) (orbitAction VxP φ) φ
      (canonicalBlockMatrix (exchangeGramMatrix VxP φ) A₁₁)
    isExactHFSolution T₀ V_Har V_x φ eig ∧
    (((2 : ℝ)⁻¹ : 𝕜) * ∑ l : ι, ⟪φ l, Vtilde (φ l)⟫_𝕜 =
      ((2 : ℝ)⁻¹ : 𝕜) * ∑ l : ι, ⟪φ l, VxP (φ l)⟫_𝕜) := by
  rw [isNestedSCFFixedPoint_iff] at hfp
  rcases hfp with ⟨hφ, hA, heig⟩
  obtain ⟨_, horb, _, _⟩ := generalized_approxExchange_hermitian_and_consistent hV hφ hA
  refine ⟨?_, ?_⟩
  · rw [isExactHFSolution_iff]
    intro l
    have hl := heig l
    simp only [add_apply] at hl ⊢
    rwa [horb l] at hl
  · congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [horb l]

end TwoLevelSCF

section SpatialKernelIntegration

open MeasureTheory

/-- Spatial action `(Ṽ_x ψ)(r) = ∫ r', approxExchangeKernel W φ A r r' * ψ r' ∂μ` on a
measurable domain `Ω`. -/
def approxExchangeIntegral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (W φ : ι → Ω → ℂ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (ψ : Ω → ℂ) (r : Ω) : ℂ :=
  ∫ r', approxExchangeKernel W φ A r r' * ψ r' ∂μ

/-- Definitional unfolding of `approxExchangeIntegral`. -/
theorem approxExchangeIntegral_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (W φ : ι → Ω → ℂ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (ψ : Ω → ℂ) (r : Ω) :
    approxExchangeIntegral μ W φ A ψ r =
      ∫ r', approxExchangeKernel W φ A r r' * ψ r' ∂μ := by
  rw [approxExchangeIntegral]

private lemma integrable_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset α) (f : α → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun r ↦ ∑ i ∈ s, f i r) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert a s, f i r) = fun r ↦ f a r + ∑ i ∈ s, f i r := by
      ext r
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset α) (f : α → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ r, ∑ i ∈ s, f i r ∂μ) = ∑ i ∈ s, ∫ r, f i r ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Pointwise evaluation of the spatial integral operator `approxExchangeIntegral` as a finite
rank-one sum over `u = Sum.elim W φ`, matching `approxExchangeOp_apply` in `L²(μ)`. -/
theorem approxExchangeIntegral_eq_sum_inner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (W φ : ι → Ω → ℂ) (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (ψ : Ω → ℂ)
    (hint : ∀ β : ι ⊕ ι,
      Integrable (fun r' ↦ starRingEnd ℂ (Sum.elim W φ β r') * ψ r') μ)
    (r : Ω) :
    approxExchangeIntegral μ W φ A ψ r =
      ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι,
        A α β * (∫ r', starRingEnd ℂ (Sum.elim W φ β r') * ψ r' ∂μ) *
          Sum.elim W φ α r := by
  let u : ι ⊕ ι → Ω → ℂ := Sum.elim W φ
  rw [approxExchangeIntegral_def]
  have hrewrite :
      (fun r' ↦ approxExchangeKernel W φ A r r' * ψ r') =
        fun r' ↦ ∑ α : ι ⊕ ι, ∑ β : ι ⊕ ι,
          (A α β * u α r) * (starRingEnd ℂ (u β r') * ψ r') := by
    ext r'
    rw [approxExchangeKernel_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [u]
    ring
  rw [hrewrite, integral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [integral_const_mul]
      dsimp only [u]
      ring
    · intro β _
      exact (hint β).const_mul (A α β * u α r)
  · intro α _
    exact integrable_finset_sum_aux μ Finset.univ _ fun β _ ↦ (hint β).const_mul (A α β * u α r)

end SpatialKernelIntegration

section NonDegenerateWitness

/-- **Non-degenerate intended-domain witness (`ℂ³`, `N_e = 2`, singular rank-1 `M`)**:
for the diagonal self-adjoint operator `V_x = diag(-2, 0, -5)` on `EuclideanSpace ℂ (Fin 3)` and
the `N_e = 2` orthonormal occupied orbitals `φ_0 = e_0`, `φ_1 = e_1`:
1. `V_x` is self-adjoint and `φ` is orthonormal;
2. The `2 × 2` exchange Gram matrix `M = exchangeGramMatrix V_x φ` is singular (`M.det = 0`),
   nonzero (`M ≠ 0`), and non-identity;
3. The Case 4 spectral pseudoinverse construction yields `Ũᴴ * Ũ ≠ 0`, self-adjoint `Ṽ_x`,
   exactness `Ṽ_x (φ_0) = V_x (φ_0)` and `Ṽ_x (φ_1) = V_x (φ_1)` on occupied orbitals, and
   compression `Ṽ_x e_2 = 0 ≠ V_x e_2` on the virtual orbital `e_2`. -/
theorem nondegenerate_singular_exchange_witness :
    let H3 := EuclideanSpace ℂ (Fin 3)
    let e : Fin 3 → H3 := fun k ↦ EuclideanSpace.single k (1 : ℂ)
    let V_x : H3 →L[ℂ] H3 :=
      (-2 : ℂ) • InnerProductSpace.rankOne ℂ (e 0) (e 0) +
      (-5 : ℂ) • InnerProductSpace.rankOne ℂ (e 2) (e 2)
    let φ : Fin 2 → H3 := fun l ↦ e l.castSucc
    let M := exchangeGramMatrix V_x φ
    let hM : M.IsHermitian := by
      have horth3 : ∀ a b : Fin 3, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0 :=
        orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single
      have hnorm3 : ∀ a : Fin 3, ‖e a‖ = 1 :=
        (EuclideanSpace.orthonormal_single : Orthonormal ℂ e).1
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [M, V_x, φ, exchangeGramMatrix_apply, add_apply, smul_apply,
          InnerProductSpace.rankOne_apply, horth3, hnorm3, inner_smul_left, map_ofNat]
    let U : Matrix (Fin 2) (Fin 2) ℂ := (star hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    let Λplus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦
      if hM.eigenvalues i ≠ 0 then (RCLike.ofReal (hM.eigenvalues i))⁻¹ else 0
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * Λplus * U
    let Utilde : Matrix (Fin 2) (Fin 2) ℂ := (1 - Λ * Λplus) * U
    let Vtilde := approxExchangeOp (𝕜 := ℂ) (orbitAction V_x φ) φ (canonicalBlockMatrix M A₁₁)
    IsSelfAdjoint V_x ∧
    Orthonormal ℂ φ ∧
    M.det = 0 ∧
    M ≠ 0 ∧
    Utildeᴴ * Utilde ≠ 0 ∧
    IsSelfAdjoint Vtilde ∧
    (∀ l : Fin 2, Vtilde (φ l) = V_x (φ l)) ∧
    Vtilde (e 2) = 0 ∧
    V_x (e 2) ≠ 0 := by
  intro H3 e V_x φ M hM U Λ Λplus A₁₁ Utilde Vtilde
  have horth3 : ∀ a b : Fin 3, ⟪e a, e b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single
  have hnorm3 : ∀ a : Fin 3, ‖e a‖ = 1 :=
    (EuclideanSpace.orthonormal_single : Orthonormal ℂ e).1
  have hV : IsSelfAdjoint V_x := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
    dsimp only [V_x]
    rw [map_add, map_smulₛₗ, map_smulₛₗ, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.adjoint_rankOne]
    simp only [map_neg, map_ofNat]
  have hφ : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [φ, horth3, hnorm3]
  have hM00 : M 0 0 = -2 := by
    simp [M, V_x, φ, exchangeGramMatrix_apply, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, horth3, hnorm3, inner_smul_left, map_ofNat]
  have hM01 : M 0 1 = 0 := by
    simp [M, V_x, φ, exchangeGramMatrix_apply, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, horth3, inner_smul_left]
  have hM10 : M 1 0 = 0 := by
    simp [M, V_x, φ, exchangeGramMatrix_apply, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, horth3]
  have hM11 : M 1 1 = 0 := by
    simp [M, V_x, φ, exchangeGramMatrix_apply, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, horth3]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    ring
  have hM_ne : M ≠ 0 := by
    intro h0
    have h00 : M 0 0 = 0 := by rw [h0]; simp
    rw [hM00] at h00
    norm_num at h00
  obtain ⟨_, _, h1_sub_AM, _, _, hsa_tilde, horb_tilde, _⟩ :=
    approxExchangeOp_case4_spectral hV hφ
  have hUtilde_ne : Utildeᴴ * Utilde ≠ 0 := by
    intro h0
    have h1 : (1 - A₁₁ * M) 1 1 = 0 := by
      have h1' : Utildeᴴ * Utilde = 1 - A₁₁ * M := h1_sub_AM.symm
      rw [h0] at h1'
      simpa using (congr_fun (congr_fun h1' 1) 1).symm
    have hAM11 : (A₁₁ * M) 1 1 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM11]
    simp [Matrix.sub_apply, hAM11] at h1
  have hVtilde_e2 : Vtilde (e 2) = 0 := by
    dsimp only [Vtilde]
    rw [approxExchangeOp_apply]
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
    have hinner : ⟪Sum.elim (orbitAction V_x φ) φ β, e 2⟫_ℂ = 0 := by
      rcases β with i | i <;> fin_cases i <;>
        simp [V_x, φ, orbitAction_apply, add_apply, smul_apply,
          InnerProductSpace.rankOne_apply, horth3, inner_smul_left]
    simp [hinner]
  have hVx_e2 : V_x (e 2) ≠ 0 := by
    intro h0
    have hval : ⟪e 2, V_x (e 2)⟫_ℂ = 0 := by rw [h0]; simp
    simp [V_x, add_apply, smul_apply, InnerProductSpace.rankOne_apply, horth3, hnorm3,
      inner_smul_right] at hval
  exact ⟨hV, hφ, hdet, hM_ne, hUtilde_ne, hsa_tilde, horb_tilde, hVtilde_e2, hVx_e2⟩

end NonDegenerateWitness

end Papers.arxiv_2509_00733
