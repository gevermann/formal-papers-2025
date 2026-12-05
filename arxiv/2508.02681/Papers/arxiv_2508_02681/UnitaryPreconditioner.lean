module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Papers.arxiv_2508_02681.GridAndNeuralOperators

/-!
# Unitary Neural Operator Preconditioners for Conjugate Gradient Solvers

Formalization of Conjugate Gradient (CG) preconditioner admissibility axioms, Hilbert-space
Unitary Neural Operator (UNO) preconditioner architectures, local Cholesky-like parametrizations
($c = 1, 2, 3$ and general $c$), frequency-mode selection across periodic, Dirichlet, and mixed
boundary conditions, component-major sparse band matrices and global parametrizations,
block-diagonal permutation similarity and spectral decomposition, and Sylvester eigenvalue safety
criteria from Section 4.2, Appendix B.1, and Appendix C of Julius Herb and Felix Fritzen,
*Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators*
(`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.

## Main declarations

* **CG admissibility & UNO architecture**: `IsLinearPrecondOp`, `IsSymmPrecondOp`,
  `IsPosDefPrecondOp`, `IsAdmissibleCGPrecondOp`, `isSymmAndPosDef_toLp_mulVec_iff`,
  `isAdmissibleCGPrecondOp_toLp_mulVec_iff`, `unoModeFundSol`, `unoHilbertOp`,
  `unoHilbertOp_eq_fundSol`, `unoHilbertOp_eq_sum_hadamardProd`, `isLinearPrecondOp_unoHilbertOp`,
  `isSymmPrecondOp_unoHilbertOp`, `isPosDefPrecondOp_unoHilbertOp`,
  `isAdmissibleCGPrecondOp_unoHilbertOp`.
* **Local parametrizations & mode selection**: `symPackedDim`, `unoWeightDim`, `localParamLower`,
  `posDef_localParamLower_iff_isUnit`, `isUnit_iff_diag_ne_zero_of_isLowerTriangular`,
  `posDef_localParamLower_iff_diag_ne_zero`, `localParam1`, `posDef_localParam1_iff`,
  `choleskyFactor2`, `localParam2`, `det_localParam2`, `posDef_localParam2_iff`, `choleskyFactor3`,
  `localParam3`, `det_localParam3`, `posDef_localParam3_iff`, `unoParamKernel`,
  `posDef_unoModeFundSol_unoParamKernel`, `unoPeriodicModes`, `unoPeriodicConjModes`,
  `card_unoPeriodicModes`, `card_unoPeriodicConjModes`, `unoDirichletModes`,
  `card_unoDirichletModes`, `unoMixedModes2D`, `unoMixedConjModes2D`, `card_unoMixedModes2D`.
* **Sparse matrix, global parametrization, spectrum, safety check**: `unoSparseMatrix`,
  `entryZeroNorm_unoSparseMatrix_le`, `unoSparseMatrix1`, `unoSparseMatrix2`, `unoSparseMatrix3`,
  `globalParam1`, `globalParam2`, `globalParam3`, `unoPrecondComplex`, `unoPrecondReal`,
  `unoPrecondFromComplex`, `unoPermMatrix`, `unoPermMatrix_mul_unoSparseMatrix_mul_transpose`,
  `reindex_unoSparseMatrix_eq_blockDiagonal'`, `spectrum_unoPrecondComplex`,
  `posDef_unoSparseMatrix_iff`, `spectrum_unoPrecondReal`, `posDef_unoPrecondReal_iff`,
  `spectrum_real_of_map_eq_unoPrecondComplex`, `posDef_of_map_eq_unoPrecondComplex_iff`,
  `forall_gt_spectrum_unoSparseMatrix_iff`, `forall_gt_spectrum_of_map_eq_unoPrecondComplex_iff`,
  `forall_gt_spectrum_unoPrecond_iff_isSylvesterPosDef3`, `unoTransformDST2D`,
  `posDef_unoPrecondReal_dst2D_localParam3`, `unoTransformDFT2D`,
  `unoTransformDFT2D_mem_unitaryGroup`, `map_ofReal_unoPrecondFromComplex_dft2D`,
  `posDef_unoPrecondFromComplex_dft2D_iff`, `unoParamKernel_neg2D_symm`,
  `map_ofReal_unoPrecondFromComplex_dft2D_unoParamKernel`,
  `posDef_unoPrecondFromComplex_dft2D_unoParamKernel`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04): Section 4.2,
  Appendix B.1, and Appendix C.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02681

open scoped BigOperators InnerProductSpace Kronecker Matrix

/-! ### Section 4.2: Conjugate Gradient Preconditioner Admissibility Axioms -/

section PrecondAxioms
section Linearity
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- Linearity $\mathcal{P}(\alpha r_1 + r_2) = \alpha \mathcal{P}(r_1) + \mathcal{P}(r_2)$. -/
def IsLinearPrecondOp (P : H → H) : Prop := ∀ (α : ℝ) (r₁ r₂ : H), P (α • r₁ + r₂) = α • P r₁ + P r₂
theorem isLinearPrecondOp_def (P : H → H) :
    IsLinearPrecondOp P = ∀ (α : ℝ) (r₁ r₂ : H), P (α • r₁ + r₂) = α • P r₁ + P r₂ := by rfl
@[simp, grind =] theorem isLinearPrecondOp_iff (P : H → H) :
    IsLinearPrecondOp P ↔ ∀ (α : ℝ) (r₁ r₂ : H), P (α • r₁ + r₂) = α • P r₁ + P r₂ := Iff.rfl
end Linearity
section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Symmetry $\langle r_1, \mathcal{P} r_2 \rangle_{\mathbb{R}} =
\langle r_2, \mathcal{P} r_1 \rangle_{\mathbb{R}}$. -/
def IsSymmPrecondOp (P : H → H) : Prop := ∀ r₁ r₂ : H, ⟪r₁, P r₂⟫_ℝ = ⟪r₂, P r₁⟫_ℝ
theorem isSymmPrecondOp_def (P : H → H) :
    IsSymmPrecondOp P = ∀ r₁ r₂ : H, ⟪r₁, P r₂⟫_ℝ = ⟪r₂, P r₁⟫_ℝ := by rfl
@[simp, grind =] theorem isSymmPrecondOp_iff (P : H → H) :
    IsSymmPrecondOp P ↔ ∀ r₁ r₂ : H, ⟪r₁, P r₂⟫_ℝ = ⟪r₂, P r₁⟫_ℝ := Iff.rfl
/-- Strict positive definiteness $\langle r, \mathcal{P} r \rangle_{\mathbb{R}} > 0$ ($r \ne 0$). -/
def IsPosDefPrecondOp (P : H → H) : Prop := ∀ r : H, r ≠ 0 → 0 < ⟪r, P r⟫_ℝ
theorem isPosDefPrecondOp_def (P : H → H) :
    IsPosDefPrecondOp P = ∀ r : H, r ≠ 0 → 0 < ⟪r, P r⟫_ℝ := by rfl
@[simp, grind =] theorem isPosDefPrecondOp_iff (P : H → H) :
    IsPosDefPrecondOp P ↔ ∀ r : H, r ≠ 0 → 0 < ⟪r, P r⟫_ℝ := Iff.rfl
/-- Admissibility of a CG preconditioner: linearity, symmetry, and strict positive definiteness. -/
def IsAdmissibleCGPrecondOp (P : H → H) : Prop :=
  IsLinearPrecondOp P ∧ IsSymmPrecondOp P ∧ IsPosDefPrecondOp P
theorem isAdmissibleCGPrecondOp_def (P : H → H) : IsAdmissibleCGPrecondOp P =
    (IsLinearPrecondOp P ∧ IsSymmPrecondOp P ∧ IsPosDefPrecondOp P) := by rfl
@[simp, grind =] theorem isAdmissibleCGPrecondOp_iff (P : H → H) : IsAdmissibleCGPrecondOp P ↔
    IsLinearPrecondOp P ∧ IsSymmPrecondOp P ∧ IsPosDefPrecondOp P := Iff.rfl
end InnerProduct
section EuclideanMatrixAxioms
variable {I : Type*} [Fintype I]
private lemma inner_toLp_right (r₁ : EuclideanSpace ℝ I) (v : I → ℝ) :
    ⟪r₁, WithLp.toLp 2 v⟫_ℝ = r₁.ofLp ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
/-- For any `P : Matrix I I ℝ`, `r ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)` satisfies `IsLinearPrecondOp`. -/
theorem isLinearPrecondOp_toLp_mulVec (P : Matrix I I ℝ) :
    IsLinearPrecondOp (fun r : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)) := by
  intro α r₁ r₂; ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
/-- `r ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)` satisfies `IsSymmPrecondOp` iff `P.IsSymm`. -/
theorem isSymmPrecondOp_toLp_mulVec_iff (P : Matrix I I ℝ) :
    IsSymmPrecondOp (fun r : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)) ↔ P.IsSymm := by
  classical
  refine ⟨fun hsym ↦ ?_, fun hP r₁ r₂ ↦ ?_⟩
  · ext i j; have hij := hsym (WithLp.toLp 2 (Pi.single j 1)) (WithLp.toLp 2 (Pi.single i 1))
    rw [inner_toLp_right, inner_toLp_right] at hij; simpa [Matrix.mulVec_single_one] using hij
  · rw [inner_toLp_right, inner_toLp_right, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hP.eq, dotProduct_comm]
/-- `r ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)` is symmetric and positive definite iff `P.PosDef`. -/
theorem isSymmAndPosDef_toLp_mulVec_iff (P : Matrix I I ℝ) :
    (IsSymmPrecondOp (fun r : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)) ∧
      IsPosDefPrecondOp (fun r : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (P *ᵥ r.ofLp))) ↔ P.PosDef := by
  rw [isSymmPrecondOp_toLp_mulVec_iff, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h r hr ↦ ?_⟩
  · have hpos := h (WithLp.toLp 2 x) fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    rwa [inner_toLp_right, ← star_trivial x] at hpos
  · simpa only [inner_toLp_right, star_trivial] using h (fun h0 ↦ hr (WithLp.ofLp_injective 2 h0))
/-- `r ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)` satisfies `IsAdmissibleCGPrecondOp` iff `P.PosDef`. -/
theorem isAdmissibleCGPrecondOp_toLp_mulVec_iff (P : Matrix I I ℝ) :
    IsAdmissibleCGPrecondOp (fun r : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (P *ᵥ r.ofLp)) ↔
      P.PosDef := by
  rw [isAdmissibleCGPrecondOp_iff, ← isSymmAndPosDef_toLp_mulVec_iff]
  exact and_iff_right (isLinearPrecondOp_toLp_mulVec P)
end EuclideanMatrixAxioms
end PrecondAxioms

/-! ### Section 4.2.1: Continuous Hilbert-Space UNO Preconditioner Architecture -/

section ContinuousUNOArchitecture
section FundSol
variable {c : ℕ} {I : Type*}
/-- Modewise $c \times c$ fundamental solution $\widetilde{\Phi}(i) = \widetilde{W} +
\widetilde{K}(i)$. -/
def unoModeFundSol (W_tilde : Matrix (Fin c) (Fin c) ℝ) (K_tilde : I → Matrix (Fin c) (Fin c) ℝ)
    (i : I) : Matrix (Fin c) (Fin c) ℝ := W_tilde + K_tilde i
theorem unoModeFundSol_def (W_tilde : Matrix (Fin c) (Fin c) ℝ)
    (K_tilde : I → Matrix (Fin c) (Fin c) ℝ) (i : I) :
    unoModeFundSol W_tilde K_tilde i = W_tilde + K_tilde i := by rfl
@[simp, grind =] theorem unoModeFundSol_apply (W_tilde : Matrix (Fin c) (Fin c) ℝ)
    (K_tilde : I → Matrix (Fin c) (Fin c) ℝ) (i : I) (a b : Fin c) :
    unoModeFundSol W_tilde K_tilde i a b = W_tilde a b + K_tilde i a b := by rfl
/-- Symmetry of `unoModeFundSol` when $\widetilde{W}$ and $\widetilde{K}(i)$ are symmetric. -/
theorem isSymm_unoModeFundSol {W_tilde : Matrix (Fin c) (Fin c) ℝ}
    {K_tilde : I → Matrix (Fin c) (Fin c) ℝ} (hW : W_tilde.IsSymm) {i : I}
    (hK : (K_tilde i).IsSymm) : (unoModeFundSol W_tilde K_tilde i).IsSymm := hW.add hK
/-- Positive definiteness of `unoModeFundSol` from PD bypass and PSD mode kernel. -/
theorem posDef_unoModeFundSol {W_tilde : Matrix (Fin c) (Fin c) ℝ}
    {K_tilde : I → Matrix (Fin c) (Fin c) ℝ} (hW : W_tilde.PosDef) {i : I}
    (hK : (K_tilde i).PosSemidef) : (unoModeFundSol W_tilde K_tilde i).PosDef :=
  hW.add_posSemidef hK
end FundSol
section HilbertOperator
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I] {c : ℕ}
variable (T : H ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I ↦ EuclideanSpace ℝ (Fin c)))
section Defs
variable (W_tilde : Matrix (Fin c) (Fin c) ℝ) (K_tilde : I → Matrix (Fin c) (Fin c) ℝ)
/-- Hilbert-space UNO preconditioner $\mathcal{T}^{-1}(\widetilde{W}\mathcal{T}(r) +
\widetilde{K} \odot \mathcal{T}(r))$. -/
noncomputable def unoHilbertOp (r : H) : H :=
  T.symm (WithLp.toLp 2 fun i ↦
    WithLp.toLp 2 (W_tilde *ᵥ ((T r) i).ofLp + K_tilde i *ᵥ ((T r) i).ofLp))
theorem unoHilbertOp_def (r : H) : unoHilbertOp T W_tilde K_tilde r =
    T.symm (WithLp.toLp 2 fun i ↦
      WithLp.toLp 2 (W_tilde *ᵥ ((T r) i).ofLp + K_tilde i *ᵥ ((T r) i).ofLp)) := by rfl
@[simp, grind =] theorem map_unoHilbertOp (r : H) (i : I) :
    (T (unoHilbertOp T W_tilde K_tilde r) i).ofLp =
      W_tilde *ᵥ ((T r) i).ofLp + K_tilde i *ᵥ ((T r) i).ofLp := by simp [unoHilbertOp_def]
/-- Fundamental-solution representation of `unoHilbertOp` via `unoModeFundSol`. -/
theorem unoHilbertOp_eq_fundSol (r : H) : unoHilbertOp T W_tilde K_tilde r =
    T.symm (WithLp.toLp 2 fun i ↦
      WithLp.toLp 2 (unoModeFundSol W_tilde K_tilde i *ᵥ ((T r) i).ofLp)) := by
  rw [unoHilbertOp_def]; congr 2; ext i a; simp [unoModeFundSol_def, Matrix.add_mulVec]
/-- Componentwise Hadamard-product representation of `unoHilbertOp`. -/
theorem unoHilbertOp_eq_sum_hadamardProd (r : H) : unoHilbertOp T W_tilde K_tilde r =
    T.symm (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a ↦ ∑ b : Fin c,
      hadamardProd (fun k ↦ unoModeFundSol W_tilde K_tilde k a b)
        (fun k ↦ ((T r) k).ofLp b) i) := by
  rw [unoHilbertOp_eq_fundSol]; congr 2; ext i a; simp [Matrix.mulVec, dotProduct]
private lemma inner_unoHilbertOp (r₁ r₂ : H) :
    ⟪r₁, unoHilbertOp T W_tilde K_tilde r₂⟫_ℝ =
      ∑ i : I, ((T r₁) i).ofLp ⬝ᵥ (unoModeFundSol W_tilde K_tilde i *ᵥ ((T r₂) i).ofLp) := by
  rw [unoHilbertOp_eq_fundSol, ← T.inner_map_map r₁, T.apply_symm_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ inner_toLp_right ((T r₁) i) _
/-- `unoHilbertOp` unconditionally satisfies `IsLinearPrecondOp`. -/
theorem isLinearPrecondOp_unoHilbertOp : IsLinearPrecondOp (unoHilbertOp T W_tilde K_tilde) := by
  intro α r₁ r₂; apply T.injective; ext i a
  simp only [map_add, map_smul, map_unoHilbertOp, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring
end Defs
/-- `unoHilbertOp` satisfies `IsSymmPrecondOp` when bypass and mode kernels are symmetric. -/
theorem isSymmPrecondOp_unoHilbertOp {W_tilde : Matrix (Fin c) (Fin c) ℝ}
    {K_tilde : I → Matrix (Fin c) (Fin c) ℝ} (hW : W_tilde.IsSymm)
    (hK : ∀ i : I, (K_tilde i).IsSymm) : IsSymmPrecondOp (unoHilbertOp T W_tilde K_tilde) := by
  intro r₁ r₂; rw [inner_unoHilbertOp, inner_unoHilbertOp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_unoModeFundSol hW (hK i)).eq,
    dotProduct_comm]
/-- `unoHilbertOp` satisfies `IsPosDefPrecondOp` when every `unoModeFundSol` block is `PosDef`. -/
theorem isPosDefPrecondOp_unoHilbertOp {W_tilde : Matrix (Fin c) (Fin c) ℝ}
    {K_tilde : I → Matrix (Fin c) (Fin c) ℝ}
    (hPos : ∀ i : I, (unoModeFundSol W_tilde K_tilde i).PosDef) :
    IsPosDefPrecondOp (unoHilbertOp T W_tilde K_tilde) := by
  intro r hr; rw [inner_unoHilbertOp]
  have hTr : T r ≠ 0 := fun h0 ↦ hr (T.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, ((T r) i₀).ofLp ≠ 0 := by
    by_contra hall; push Not at hall; apply hTr; ext i a; exact congrFun (hall i) a
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa only [star_trivial] using (hPos i).posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using (hPos i₀).dotProduct_mulVec_pos hi₀
/-- `unoHilbertOp` satisfies `IsAdmissibleCGPrecondOp` when every mode block is `PosDef`. -/
theorem isAdmissibleCGPrecondOp_unoHilbertOp {W_tilde : Matrix (Fin c) (Fin c) ℝ}
    {K_tilde : I → Matrix (Fin c) (Fin c) ℝ}
    (hPos : ∀ i : I, (unoModeFundSol W_tilde K_tilde i).PosDef) :
    IsAdmissibleCGPrecondOp (unoHilbertOp T W_tilde K_tilde) :=
  ⟨isLinearPrecondOp_unoHilbertOp T W_tilde K_tilde, fun r₁ r₂ ↦ by
    rw [inner_unoHilbertOp, inner_unoHilbertOp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp (hPos i).1).eq, dotProduct_comm],
    isPosDefPrecondOp_unoHilbertOp T hPos⟩
end HilbertOperator
end ContinuousUNOArchitecture

/-! ### Section 4.2.2 & Appendix B.1: Local Cholesky-Like Parametrizations -/

section LocalParametrizations
/-- Number of independent entries $\tilde{c} = c(c + 1)/2$ of a symmetric $c \times c$ matrix. -/
def symPackedDim (c : ℕ) : ℕ := c * (c + 1) / 2
theorem symPackedDim_def (c : ℕ) : symPackedDim c = c * (c + 1) / 2 := by rfl
@[simp, grind =] theorem symPackedDim_apply (c : ℕ) : symPackedDim c = c * (c + 1) / 2 := by rfl
/-- For $c = 1$, $\tilde{c} = 1$. -/
theorem symPackedDim_one : symPackedDim 1 = 1 := by rfl
/-- For $c = 2$, $\tilde{c} = 3$. -/
theorem symPackedDim_two : symPackedDim 2 = 3 := by rfl
/-- For $c = 3$, $\tilde{c} = 6$. -/
theorem symPackedDim_three : symPackedDim 3 = 6 := by rfl
/-- Total number of learnable scalar weights $n_\theta = \tilde{c}(k_{\max} + 1)$. -/
def unoWeightDim (c k_max : ℕ) : ℕ := symPackedDim c * (k_max + 1)
theorem unoWeightDim_def (c k_max : ℕ) : unoWeightDim c k_max = symPackedDim c * (k_max + 1) := by
  rfl
@[simp, grind =] theorem unoWeightDim_apply (c k_max : ℕ) :
    unoWeightDim c k_max = symPackedDim c * (k_max + 1) := by rfl
section GeneralLower
variable {c : ℕ}
/-- General $c \times c$ Cholesky-like local parametrization $L \mapsto L L^\top$. -/
def localParamLower (L : Matrix (Fin c) (Fin c) ℝ) : Matrix (Fin c) (Fin c) ℝ := L * Lᵀ
theorem localParamLower_def (L : Matrix (Fin c) (Fin c) ℝ) : localParamLower L = L * Lᵀ := by rfl
@[simp, grind =] theorem localParamLower_apply (L : Matrix (Fin c) (Fin c) ℝ) (a b : Fin c) :
    localParamLower L a b = ∑ k : Fin c, L a k * L b k := by
  simp [localParamLower_def, Matrix.mul_apply]
/-- Determinant identity $\det(L L^\top) = (\det L)^2$. -/
theorem det_localParamLower (L : Matrix (Fin c) (Fin c) ℝ) : (localParamLower L).det = L.det ^ 2 :=
  by rw [localParamLower_def, Matrix.det_mul, Matrix.det_transpose, sq]
/-- `localParamLower L` is symmetric for every $L$. -/
theorem isSymm_localParamLower (L : Matrix (Fin c) (Fin c) ℝ) : (localParamLower L).IsSymm := by
  rw [Matrix.IsSymm, localParamLower_def, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- `localParamLower L` is positive semidefinite for every $L$. -/
theorem posSemidef_localParamLower (L : Matrix (Fin c) (Fin c) ℝ) :
    (localParamLower L).PosSemidef := by
  simpa only [localParamLower_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose L
/-- `localParamLower L` is strictly positive definite if and only if `IsUnit L`. -/
theorem posDef_localParamLower_iff_isUnit (L : Matrix (Fin c) (Fin c) ℝ) :
    (localParamLower L).PosDef ↔ IsUnit L := by
  rw [(posSemidef_localParamLower L).posDef_iff_det_ne_zero, det_localParamLower, sq,
    mul_self_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
/-- A lower-triangular $c \times c$ real matrix is `IsUnit` iff all diagonal entries are nonzero. -/
theorem isUnit_iff_diag_ne_zero_of_isLowerTriangular {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) : IsUnit L ↔ ∀ a : Fin c, L a a ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hL.det_ne_zero_iff]; rfl
/-- For lower-triangular `L`, `localParamLower L` is `PosDef` iff every `L a a ≠ 0`. -/
theorem posDef_localParamLower_iff_diag_ne_zero {L : Matrix (Fin c) (Fin c) ℝ}
    (hL : L.IsLowerTriangular) : (localParamLower L).PosDef ↔ ∀ a : Fin c, L a a ≠ 0 := by
  rw [posDef_localParamLower_iff_isUnit, isUnit_iff_diag_ne_zero_of_isLowerTriangular hL]
end GeneralLower
/-- Local Cholesky-like parametrization $\psi(\theta) = [\theta_0^2]$ for $c = 1$. -/
def localParam1 (θ : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ θ 0 * θ 0
theorem localParam1_def (θ : Fin 1 → ℝ) : localParam1 θ = Matrix.of fun _ _ ↦ θ 0 * θ 0 := by rfl
@[simp, grind =] theorem localParam1_apply (θ : Fin 1 → ℝ) (a b : Fin 1) :
    localParam1 θ a b = θ 0 * θ 0 := by rfl
/-- `localParam1 θ` is symmetric. -/
theorem isSymm_localParam1 (θ : Fin 1 → ℝ) : (localParam1 θ).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ rfl
/-- `localParam1 θ` is positive semidefinite. -/
theorem posSemidef_localParam1 (θ : Fin 1 → ℝ) : (localParam1 θ).PosSemidef := by
  have h : localParam1 θ = localParamLower (Matrix.of fun _ _ : Fin 1 ↦ θ 0) := by
    ext a b; simp [localParamLower_apply]
  exact h ▸ posSemidef_localParamLower _
/-- `localParam1 θ` is strictly positive definite iff $\theta_0 \ne 0$. -/
theorem posDef_localParam1_iff (θ : Fin 1 → ℝ) : (localParam1 θ).PosDef ↔ θ 0 ≠ 0 := by
  rw [(posSemidef_localParam1 θ).posDef_iff_det_ne_zero, Matrix.det_unique, localParam1_apply,
    mul_self_ne_zero]
/-- Lower-triangular $2 \times 2$ Cholesky-like factor `![![θ 0, 0], ![θ 2, θ 1]]` for $c = 2$. -/
def choleskyFactor2 (θ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![θ 0, 0], ![θ 2, θ 1]]
theorem choleskyFactor2_def (θ : Fin 3 → ℝ) :
    choleskyFactor2 θ = Matrix.of ![![θ 0, 0], ![θ 2, θ 1]] := by rfl
/-- Local Cholesky-like parametrization $\psi(\theta) = L_2(\theta) L_2(\theta)^\top$ ($c = 2$). -/
def localParam2 (θ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  choleskyFactor2 θ * (choleskyFactor2 θ)ᵀ
theorem localParam2_def (θ : Fin 3 → ℝ) :
    localParam2 θ = choleskyFactor2 θ * (choleskyFactor2 θ)ᵀ := by rfl
@[simp, grind =] theorem localParam2_apply_00 (θ : Fin 3 → ℝ) : localParam2 θ 0 0 = θ 0 * θ 0 := by
  rw [localParam2_def, Matrix.mul_apply, Fin.sum_univ_two]; dsimp [choleskyFactor2]; ring
@[simp, grind =] theorem localParam2_apply_01 (θ : Fin 3 → ℝ) : localParam2 θ 0 1 = θ 0 * θ 2 := by
  rw [localParam2_def, Matrix.mul_apply, Fin.sum_univ_two]; dsimp [choleskyFactor2]; ring
@[simp, grind =] theorem localParam2_apply_10 (θ : Fin 3 → ℝ) : localParam2 θ 1 0 = θ 0 * θ 2 := by
  rw [localParam2_def, Matrix.mul_apply, Fin.sum_univ_two]; dsimp [choleskyFactor2]; ring
@[simp, grind =] theorem localParam2_apply_11 (θ : Fin 3 → ℝ) :
    localParam2 θ 1 1 = θ 1 * θ 1 + θ 2 * θ 2 := by
  rw [localParam2_def, Matrix.mul_apply, Fin.sum_univ_two]; dsimp [choleskyFactor2]; ring
/-- Exact determinant $\det(\psi(\theta)) = (\theta_0 \theta_1)^2$ for $c = 2$. -/
theorem det_localParam2 (θ : Fin 3 → ℝ) : (localParam2 θ).det = (θ 0 * θ 1) ^ 2 := by
  change (localParamLower (choleskyFactor2 θ)).det = _
  rw [det_localParamLower, Matrix.det_fin_two]; simp [choleskyFactor2_def]
/-- `localParam2 θ` is symmetric. -/
theorem isSymm_localParam2 (θ : Fin 3 → ℝ) : (localParam2 θ).IsSymm :=
  isSymm_localParamLower (choleskyFactor2 θ)
/-- `localParam2 θ` is positive semidefinite. -/
theorem posSemidef_localParam2 (θ : Fin 3 → ℝ) : (localParam2 θ).PosSemidef :=
  posSemidef_localParamLower (choleskyFactor2 θ)
/-- `localParam2 θ` is strictly positive definite iff $\theta_0 \ne 0$ and $\theta_1 \ne 0$. -/
theorem posDef_localParam2_iff (θ : Fin 3 → ℝ) :
    (localParam2 θ).PosDef ↔ θ 0 ≠ 0 ∧ θ 1 ≠ 0 := by
  rw [(posSemidef_localParam2 θ).posDef_iff_det_ne_zero, det_localParam2, sq, mul_self_ne_zero,
    mul_ne_zero_iff]
/-- Lower-triangular $3 \times 3$ Cholesky-like factor for $c = 3$. -/
def choleskyFactor3 (θ : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![θ 0, 0, 0], ![θ 2, θ 1, 0], ![θ 5, θ 4, θ 3]]
theorem choleskyFactor3_def (θ : Fin 6 → ℝ) :
    choleskyFactor3 θ = Matrix.of ![![θ 0, 0, 0], ![θ 2, θ 1, 0], ![θ 5, θ 4, θ 3]] := by rfl
/-- Local Cholesky-like parametrization $\psi(\theta) = L_3(\theta) L_3(\theta)^\top$ ($c = 3$). -/
def localParam3 (θ : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  choleskyFactor3 θ * (choleskyFactor3 θ)ᵀ
theorem localParam3_def (θ : Fin 6 → ℝ) :
    localParam3 θ = choleskyFactor3 θ * (choleskyFactor3 θ)ᵀ := by rfl
section Entries3
variable (θ : Fin 6 → ℝ)
private lemma lp3_e :
    (localParam3 θ 0 0 = θ 0 * θ 0 ∧ localParam3 θ 0 1 = θ 0 * θ 2 ∧
      localParam3 θ 0 2 = θ 0 * θ 5) ∧
    (localParam3 θ 1 0 = θ 0 * θ 2 ∧ localParam3 θ 1 1 = θ 1 * θ 1 + θ 2 * θ 2 ∧
      localParam3 θ 1 2 = θ 1 * θ 4 + θ 2 * θ 5) ∧
    (localParam3 θ 2 0 = θ 0 * θ 5 ∧ localParam3 θ 2 1 = θ 1 * θ 4 + θ 2 * θ 5 ∧
      localParam3 θ 2 2 = θ 3 * θ 3 + θ 4 * θ 4 + θ 5 * θ 5) ∧
    (choleskyFactor3 θ).det = θ 0 * θ 1 * θ 3 := by
  rcases (⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ :
    (choleskyFactor3 θ 0 0 = θ 0 ∧ choleskyFactor3 θ 0 1 = 0 ∧ choleskyFactor3 θ 0 2 = 0) ∧
    (choleskyFactor3 θ 1 0 = θ 2 ∧ choleskyFactor3 θ 1 1 = θ 1 ∧ choleskyFactor3 θ 1 2 = 0) ∧
    (choleskyFactor3 θ 2 0 = θ 5 ∧ choleskyFactor3 θ 2 1 = θ 4 ∧ choleskyFactor3 θ 2 2 = θ 3))
    with ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals try rw [localParam3_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.transpose_apply, Matrix.transpose_apply]
  all_goals try rw [Matrix.det_fin_three]
  all_goals repeat first
    | rw [e00] | rw [e01] | rw [e02] | rw [e10] | rw [e11] | rw [e12] | rw [e20] | rw [e21]
    | rw [e22]
  all_goals ring
@[simp, grind =] theorem localParam3_apply_00 : localParam3 θ 0 0 = θ 0 * θ 0 := (lp3_e θ).1.1
@[simp, grind =] theorem localParam3_apply_01 : localParam3 θ 0 1 = θ 0 * θ 2 := (lp3_e θ).1.2.1
@[simp, grind =] theorem localParam3_apply_02 : localParam3 θ 0 2 = θ 0 * θ 5 := (lp3_e θ).1.2.2
@[simp, grind =] theorem localParam3_apply_10 : localParam3 θ 1 0 = θ 0 * θ 2 := (lp3_e θ).2.1.1
@[simp, grind =] theorem localParam3_apply_11 :
    localParam3 θ 1 1 = θ 1 * θ 1 + θ 2 * θ 2 := (lp3_e θ).2.1.2.1
@[simp, grind =] theorem localParam3_apply_12 :
    localParam3 θ 1 2 = θ 1 * θ 4 + θ 2 * θ 5 := (lp3_e θ).2.1.2.2
@[simp, grind =] theorem localParam3_apply_20 : localParam3 θ 2 0 = θ 0 * θ 5 := (lp3_e θ).2.2.1.1
@[simp, grind =] theorem localParam3_apply_21 :
    localParam3 θ 2 1 = θ 1 * θ 4 + θ 2 * θ 5 := (lp3_e θ).2.2.1.2.1
@[simp, grind =] theorem localParam3_apply_22 :
    localParam3 θ 2 2 = θ 3 * θ 3 + θ 4 * θ 4 + θ 5 * θ 5 := (lp3_e θ).2.2.1.2.2
/-- Exact determinant $\det(\psi(\theta)) = (\theta_0 \theta_1 \theta_3)^2$ for $c = 3$. -/
theorem det_localParam3 : (localParam3 θ).det = (θ 0 * θ 1 * θ 3) ^ 2 := by
  change (localParamLower (choleskyFactor3 θ)).det = _
  rw [det_localParamLower, (lp3_e θ).2.2.2]
/-- `localParam3 θ` is symmetric. -/
theorem isSymm_localParam3 : (localParam3 θ).IsSymm := isSymm_localParamLower (choleskyFactor3 θ)
/-- `localParam3 θ` is positive semidefinite. -/
theorem posSemidef_localParam3 : (localParam3 θ).PosSemidef :=
  posSemidef_localParamLower (choleskyFactor3 θ)
/-- `localParam3 θ` is `PosDef` iff $\theta_0 \ne 0$, $\theta_1 \ne 0$, and $\theta_3 \ne 0$. -/
theorem posDef_localParam3_iff : (localParam3 θ).PosDef ↔ θ 0 ≠ 0 ∧ θ 1 ≠ 0 ∧ θ 3 ≠ 0 := by
  rw [(posSemidef_localParam3 θ).posDef_iff_det_ne_zero, det_localParam3, sq, mul_self_ne_zero,
    mul_ne_zero_iff, mul_ne_zero_iff, and_assoc]
end Entries3
end LocalParametrizations

/-! ### Section 4.2.2: Mode Kernel Parametrization and Table 1 Mode Selection -/

section ModeKernelAndSelection
section ModeKernel
variable {α Θ : Type*} [DecidableEq α] {k_max c : ℕ}
/-- Parameterized real UNO mode kernel $\widetilde{K}$ on learned and conjugate modes. -/
noncomputable def unoParamKernel (conjOp : α → α) (modes : Fin k_max ↪ α)
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ) (k : α) :
    Matrix (Fin c) (Fin c) ℝ :=
  if h₁ : ∃ i : Fin k_max, modes i = k then ψ (θ_modes h₁.choose)
  else if h₂ : ∃ i : Fin k_max, conjOp (modes i) = k then ψ (θ_modes h₂.choose)
  else 0
theorem unoParamKernel_def (conjOp : α → α) (modes : Fin k_max ↪ α)
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ) (k : α) :
    unoParamKernel conjOp modes ψ θ_modes k =
      if h₁ : ∃ i : Fin k_max, modes i = k then ψ (θ_modes h₁.choose)
      else if h₂ : ∃ i : Fin k_max, conjOp (modes i) = k then ψ (θ_modes h₂.choose)
      else 0 := by rfl
@[simp] theorem unoParamKernel_modes (conjOp : α → α) (modes : Fin k_max ↪ α)
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ) (i : Fin k_max) :
    unoParamKernel conjOp modes ψ θ_modes (modes i) = ψ (θ_modes i) := by
  rw [unoParamKernel_def]; split_ifs with h₁ <;> try exact (h₁ ⟨i, rfl⟩).elim
  exact congrArg (fun j ↦ ψ (θ_modes j)) (modes.injective h₁.choose_spec)
/-- On `conjOp (modes i)` outside the learned set, `unoParamKernel` equals `ψ (θ_modes i)`. -/
theorem unoParamKernel_conj_modes {conjOp : α → α} (hInj : Function.Injective conjOp)
    (modes : Fin k_max ↪ α) (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ)
    {i : Fin k_max} (hnotMem : ∀ j : Fin k_max, modes j ≠ conjOp (modes i)) :
    unoParamKernel conjOp modes ψ θ_modes (conjOp (modes i)) = ψ (θ_modes i) := by
  rw [unoParamKernel_def]; split_ifs with h₁ h₂
  · rcases h₁ with ⟨j, hj⟩; exact (hnotMem j hj).elim
  · exact congrArg (fun j ↦ ψ (θ_modes j)) (modes.injective (hInj h₂.choose_spec))
  · exact (h₂ ⟨i, rfl⟩).elim
/-- Outside $\mathcal{K} \cup \mathcal{K}_{\mathrm{c}}$, `unoParamKernel` vanishes. -/
theorem unoParamKernel_eq_zero_of_notMem (conjOp : α → α) (modes : Fin k_max ↪ α)
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ) {k : α}
    (h₁ : ∀ i : Fin k_max, modes i ≠ k) (h₂ : ∀ i : Fin k_max, conjOp (modes i) ≠ k) :
    unoParamKernel conjOp modes ψ θ_modes k = 0 := by
  rw [unoParamKernel_def]; split_ifs with ha hb
  · rcases ha with ⟨i, hi⟩; exact (h₁ i hi).elim
  · rcases hb with ⟨i, hi⟩; exact (h₂ i hi).elim
  · rfl
/-- If every `ψ θ` is symmetric, then `unoParamKernel` is symmetric at every mode `k`. -/
theorem isSymm_unoParamKernel (conjOp : α → α) (modes : Fin k_max ↪ α)
    {ψ : Θ → Matrix (Fin c) (Fin c) ℝ} (hψ : ∀ θ : Θ, (ψ θ).IsSymm)
    (θ_modes : Fin k_max → Θ) (k : α) :
    (unoParamKernel conjOp modes ψ θ_modes k).IsSymm := by
  rw [unoParamKernel_def]; split_ifs; exacts [hψ _, hψ _, Matrix.isSymm_zero]
/-- If every `ψ θ` is positive semidefinite, `unoParamKernel` is PSD at every mode `k`. -/
theorem posSemidef_unoParamKernel (conjOp : α → α) (modes : Fin k_max ↪ α)
    {ψ : Θ → Matrix (Fin c) (Fin c) ℝ} (hψ : ∀ θ : Θ, (ψ θ).PosSemidef)
    (θ_modes : Fin k_max → Θ) (k : α) :
    (unoParamKernel conjOp modes ψ θ_modes k).PosSemidef := by
  rw [unoParamKernel_def]; split_ifs; exacts [hψ _, hψ _, Matrix.PosSemidef.zero]
/-- If `(ψ θ₀).PosDef` and `ψ` is PSD, `unoModeFundSol` is `PosDef` for **every** mode `k : α`. -/
theorem posDef_unoModeFundSol_unoParamKernel (conjOp : α → α) (modes : Fin k_max ↪ α)
    {ψ : Θ → Matrix (Fin c) (Fin c) ℝ} {θ₀ : Θ} (hθ₀ : (ψ θ₀).PosDef)
    (hψ : ∀ θ : Θ, (ψ θ).PosSemidef) (θ_modes : Fin k_max → Θ) (k : α) :
    (unoModeFundSol (ψ θ₀) (unoParamKernel conjOp modes ψ θ_modes) k).PosDef :=
  posDef_unoModeFundSol hθ₀ (posSemidef_unoParamKernel conjOp modes hψ θ_modes k)
end ModeKernel
section ModeSelection
/-- Learned periodic mode set $\mathcal{K} = [-M .. M]^d \times [0 .. M] \setminus \{0\}$. -/
def unoPeriodicModes (d M : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  (Fintype.piFinset (Fin.lastCases (motive := fun _ ↦ Finset ℤ) (modeInterval 0 (M : ℤ))
    (fun _ : Fin d ↦ modeInterval (-(M : ℤ)) (M : ℤ)))).erase 0
theorem unoPeriodicModes_def (d M : ℕ) : unoPeriodicModes d M =
    (Fintype.piFinset (Fin.lastCases (motive := fun _ ↦ Finset ℤ) (modeInterval 0 (M : ℤ))
      (fun _ : Fin d ↦ modeInterval (-(M : ℤ)) (M : ℤ)))).erase 0 := by rfl
@[simp, grind =] theorem mem_unoPeriodicModes_iff {d M : ℕ} {k : Fin (d + 1) → ℤ} :
    k ∈ unoPeriodicModes d M ↔ k ≠ 0 ∧ (0 ≤ k (Fin.last d) ∧ k (Fin.last d) ≤ (M : ℤ)) ∧
      ∀ j : Fin d, -(M : ℤ) ≤ k j.castSucc ∧ k j.castSucc ≤ (M : ℤ) := by
  rw [unoPeriodicModes_def, Finset.mem_erase, Fintype.mem_piFinset]
  refine and_congr_right fun _ ↦ ?_; rw [Fin.forall_fin_succ', and_comm]; simp
/-- Conjugate periodic mode set $\mathcal{K}_{\mathrm{c}} = [-M .. M]^d \times [-M .. -1]$. -/
def unoPeriodicConjModes (d M : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Fintype.piFinset (Fin.lastCases (motive := fun _ ↦ Finset ℤ) (modeInterval (-(M : ℤ)) (-1))
    (fun _ : Fin d ↦ modeInterval (-(M : ℤ)) (M : ℤ)))
theorem unoPeriodicConjModes_def (d M : ℕ) : unoPeriodicConjModes d M =
    Fintype.piFinset (Fin.lastCases (motive := fun _ ↦ Finset ℤ) (modeInterval (-(M : ℤ)) (-1))
      (fun _ : Fin d ↦ modeInterval (-(M : ℤ)) (M : ℤ))) := by rfl
@[simp, grind =] theorem mem_unoPeriodicConjModes_iff {d M : ℕ} {k : Fin (d + 1) → ℤ} :
    k ∈ unoPeriodicConjModes d M ↔ (-(M : ℤ) ≤ k (Fin.last d) ∧ k (Fin.last d) ≤ -1) ∧
      ∀ j : Fin d, -(M : ℤ) ≤ k j.castSucc ∧ k j.castSucc ≤ (M : ℤ) := by
  rw [unoPeriodicConjModes_def, Fintype.mem_piFinset, Fin.forall_fin_succ', and_comm]; simp
/-- `unoPeriodicModes d M` and `unoPeriodicConjModes d M` are disjoint for all $d, M$. -/
theorem disjoint_unoPeriodicModes_unoPeriodicConjModes (d M : ℕ) :
    Disjoint (unoPeriodicModes d M) (unoPeriodicConjModes d M) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_unoPeriodicModes_iff] at hk₁; rw [mem_unoPeriodicConjModes_iff] at hk₂; omega
private lemma card_modeInterval_symm (M : ℕ) :
    (modeInterval (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [card_modeInterval (by omega)]; omega
private lemma card_modeInterval_neg (M : ℕ) : (modeInterval (-(M : ℤ)) (-1)).card = M := by
  rcases eq_or_ne M 0 with rfl | _
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_modeInterval_iff] at hx; omega
  · rw [card_modeInterval (by omega)]; omega
/-- Exact cardinality $|\mathcal{K}| = (2M + 1)^d (M + 1) - 1$ of `unoPeriodicModes d M`. -/
theorem card_unoPeriodicModes (d M : ℕ) :
    (unoPeriodicModes d M).card = (2 * M + 1) ^ d * (M + 1) - 1 := by
  have hzero : (0 : Fin (d + 1) → ℤ) ∈ Fintype.piFinset
      (Fin.lastCases (motive := fun _ ↦ Finset ℤ) (modeInterval 0 (M : ℤ))
        (fun _ : Fin d ↦ modeInterval (-(M : ℤ)) (M : ℤ))) := by
    rw [Fintype.mem_piFinset, Fin.forall_fin_succ']; simp [mem_modeInterval_iff]
  have hc0 : (modeInterval 0 (M : ℤ)).card = M + 1 := by rw [card_modeInterval (by omega)]; omega
  rw [unoPeriodicModes_def, Finset.card_erase_of_mem hzero, Fintype.card_piFinset,
    Fin.prod_univ_castSucc]; simp [card_modeInterval_symm, hc0]
/-- Exact cardinality $|\mathcal{K}_{\mathrm{c}}| = (2M + 1)^d M$ of `unoPeriodicConjModes d M`. -/
theorem card_unoPeriodicConjModes (d M : ℕ) :
    (unoPeriodicConjModes d M).card = (2 * M + 1) ^ d * M := by
  rw [unoPeriodicConjModes_def, Fintype.card_piFinset, Fin.prod_univ_castSucc]
  simp [card_modeInterval_symm, card_modeInterval_neg]
/-- Learned Dirichlet mode set $\mathcal{K} = [0 .. 2M]^d$ in $d$ dimensions. -/
def unoDirichletModes (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ modeInterval 0 (2 * (M : ℤ))
theorem unoDirichletModes_def (d M : ℕ) :
    unoDirichletModes d M = Fintype.piFinset fun _ : Fin d ↦ modeInterval 0 (2 * (M : ℤ)) := by rfl
@[simp, grind =] theorem mem_unoDirichletModes_iff {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ unoDirichletModes d M ↔ ∀ a : Fin d, 0 ≤ k a ∧ k a ≤ 2 * (M : ℤ) := by
  rw [unoDirichletModes_def, Fintype.mem_piFinset]; simp
/-- Exact cardinality $|\mathcal{K}| = (2M + 1)^d$ of `unoDirichletModes d M`. -/
theorem card_unoDirichletModes (d M : ℕ) : (unoDirichletModes d M).card = (2 * M + 1) ^ d := by
  have hc : (modeInterval 0 (2 * (M : ℤ))).card = 2 * M + 1 := by
    rw [card_modeInterval (by omega)]; omega
  rw [unoDirichletModes_def, Fintype.card_piFinset]; simp [hc]
/-- Learned 2D mixed-BC mode set $\mathcal{K} = [0 .. M] \times [0 .. 2M]$. -/
def unoMixedModes2D (M : ℕ) : Finset (ℤ × ℤ) :=
  modeInterval 0 (M : ℤ) ×ˢ modeInterval 0 (2 * (M : ℤ))
theorem unoMixedModes2D_def (M : ℕ) :
    unoMixedModes2D M = modeInterval 0 (M : ℤ) ×ˢ modeInterval 0 (2 * (M : ℤ)) := by rfl
@[simp, grind =] theorem mem_unoMixedModes2D_iff {M : ℕ} {k : ℤ × ℤ} :
    k ∈ unoMixedModes2D M ↔
      (0 ≤ k.1 ∧ k.1 ≤ (M : ℤ)) ∧ (0 ≤ k.2 ∧ k.2 ≤ 2 * (M : ℤ)) := by
  rw [unoMixedModes2D_def, Finset.mem_product, mem_modeInterval_iff, mem_modeInterval_iff]
/-- Conjugate 2D mixed-BC mode set $\mathcal{K}_{\mathrm{c}} = [-M .. -1] \times [0 .. 2M]$. -/
def unoMixedConjModes2D (M : ℕ) : Finset (ℤ × ℤ) :=
  modeInterval (-(M : ℤ)) (-1) ×ˢ modeInterval 0 (2 * (M : ℤ))
theorem unoMixedConjModes2D_def (M : ℕ) :
    unoMixedConjModes2D M = modeInterval (-(M : ℤ)) (-1) ×ˢ modeInterval 0 (2 * (M : ℤ)) := by rfl
@[simp, grind =] theorem mem_unoMixedConjModes2D_iff {M : ℕ} {k : ℤ × ℤ} :
    k ∈ unoMixedConjModes2D M ↔
      (-(M : ℤ) ≤ k.1 ∧ k.1 ≤ -1) ∧ (0 ≤ k.2 ∧ k.2 ≤ 2 * (M : ℤ)) := by
  rw [unoMixedConjModes2D_def, Finset.mem_product, mem_modeInterval_iff, mem_modeInterval_iff]
@[simp] theorem unoMixedConjModes2D_zero : unoMixedConjModes2D 0 = ∅ := by
  ext ⟨kx, ky⟩; simp only [mem_unoMixedConjModes2D_iff, Finset.notMem_empty, iff_false]; omega
/-- `unoMixedModes2D M` and `unoMixedConjModes2D M` are disjoint for every $M \in \mathbb{N}$. -/
theorem disjoint_unoMixedModes2D_unoMixedConjModes2D (M : ℕ) :
    Disjoint (unoMixedModes2D M) (unoMixedConjModes2D M) := by
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_unoMixedModes2D_iff] at hk₁; rw [mem_unoMixedConjModes2D_iff] at hk₂; omega
/-- Exact cardinality $|\mathcal{K}| = (2M + 1)(M + 1)$ of `unoMixedModes2D M`. -/
theorem card_unoMixedModes2D (M : ℕ) : (unoMixedModes2D M).card = (2 * M + 1) * (M + 1) := by
  rw [unoMixedModes2D_def, Finset.card_product, card_modeInterval (by omega),
    card_modeInterval (by omega), show ((M : ℤ) + 1 - 0).toNat = M + 1 by omega,
    show (2 * (M : ℤ) + 1 - 0).toNat = 2 * M + 1 by omega, mul_comm]
/-- Exact cardinality $|\mathcal{K}_{\mathrm{c}}| = (2M + 1) M$ of `unoMixedConjModes2D M`. -/
theorem card_unoMixedConjModes2D (M : ℕ) : (unoMixedConjModes2D M).card = (2 * M + 1) * M := by
  rw [unoMixedConjModes2D_def, Finset.card_product, card_modeInterval_neg,
    card_modeInterval (by omega), show (2 * (M : ℤ) + 1 - 0).toNat = 2 * M + 1 by omega, mul_comm]
end ModeSelection
end ModeKernelAndSelection

/-! ### Section 4.2.3: Algebraic Sparse Band Matrix, Global Parametrization, and Preconditioner -/

section AlgebraicSparseAndGlobalParam
section SparseMatrix
variable {c : ℕ} {I : Type*} [DecidableEq I]
/-- Component-major $cn \times cn$ sparse band matrix $Q$ with diagonal $(a, b)$ blocks. -/
def unoSparseMatrix (Φ : I → Matrix (Fin c) (Fin c) ℝ) : Matrix (Fin c × I) (Fin c × I) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then Φ p.2 p.1 q.1 else 0
theorem unoSparseMatrix_def (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoSparseMatrix Φ = Matrix.of fun p q ↦ if p.2 = q.2 then Φ p.2 p.1 q.1 else 0 := by rfl
@[simp, grind =] theorem unoSparseMatrix_apply (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (p q : Fin c × I) : unoSparseMatrix Φ p q = if p.2 = q.2 then Φ p.2 p.1 q.1 else 0 := by rfl
/-- `unoSparseMatrix Φ` coincides with `Matrix.blockDiagonal Φ` on `Fin c × I`. -/
theorem unoSparseMatrix_eq_blockDiagonal (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoSparseMatrix Φ = Matrix.blockDiagonal Φ := by rfl
/-- Each $(a, b)$ component block of `unoSparseMatrix Φ` equals `Matrix.diagonal (Φ · a b)`. -/
theorem unoSparseMatrix_block_eq_diagonal (Φ : I → Matrix (Fin c) (Fin c) ℝ) (a b : Fin c) :
    Matrix.of (fun i j : I ↦ unoSparseMatrix Φ (a, i) (b, j)) =
      Matrix.diagonal (fun i : I ↦ Φ i a b) := by ext i j; simp [Matrix.diagonal_apply]
/-- `unoSparseMatrix Φ` is symmetric iff every mode block `Φ i` is symmetric. -/
theorem isSymm_unoSparseMatrix_iff (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    (unoSparseMatrix Φ).IsSymm ↔ ∀ i : I, (Φ i).IsSymm := by
  rw [unoSparseMatrix_eq_blockDiagonal, Matrix.IsSymm, Matrix.blockDiagonal_transpose,
    Matrix.blockDiagonal_inj, funext_iff]; rfl
/-- Entrywise $\ell_0$ sparsity bound: `unoSparseMatrix Φ` has at most $c^2 |I|$ nonzeros. -/
theorem entryZeroNorm_unoSparseMatrix_le [Fintype I] (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    (unoSparseMatrix Φ).entryZeroNorm ≤ c ^ 2 * Fintype.card I := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter]
  let f : (Fin c × Fin c) × I → (Fin c × I) × (Fin c × I) := fun ⟨⟨a, b⟩, i⟩ ↦ ((a, i), (b, i))
  have hsub : (Finset.univ.filter fun pq : (Fin c × I) × (Fin c × I) ↦
      unoSparseMatrix Φ pq.1 pq.2 ≠ 0) ⊆ Finset.univ.image f := fun ⟨⟨a, i⟩, ⟨b, j⟩⟩ hpq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, unoSparseMatrix_apply] at hpq
    by_cases hij : i = j
    · subst hij; exact Finset.mem_image.mpr ⟨((a, b), i), Finset.mem_univ _, rfl⟩
    · simp [hij] at hpq
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [sq]))
end SparseMatrix
section SpecialSparseAndGlobalParam
variable {I : Type*} [DecidableEq I]
/-- Scalar ($c = 1$) sparse diagonal matrix $Q = \mathrm{diag}(v)$ on `Fin 1 × I`. -/
def unoSparseMatrix1 (v : I → ℝ) : Matrix (Fin 1 × I) (Fin 1 × I) ℝ :=
  unoSparseMatrix fun i ↦ Matrix.of fun _ _ ↦ v i
theorem unoSparseMatrix1_def (v : I → ℝ) :
    unoSparseMatrix1 v = unoSparseMatrix fun i ↦ Matrix.of fun _ _ ↦ v i := by rfl
@[simp, grind =] theorem unoSparseMatrix1_apply (v : I → ℝ) (p q : Fin 1 × I) :
    unoSparseMatrix1 v p q = if p.2 = q.2 then v p.2 else 0 := by rfl
/-- `unoSparseMatrix1` coincides with `unoSparseMatrix` for any $1 \times 1$ mode family `Φ`. -/
theorem unoSparseMatrix1_eq_unoSparseMatrix (Φ : I → Matrix (Fin 1) (Fin 1) ℝ) :
    unoSparseMatrix1 (fun i ↦ Φ i 0 0) = unoSparseMatrix Φ := by
  ext ⟨a, i⟩ ⟨b, j⟩; rw [Fin.eq_zero a, Fin.eq_zero b]; rfl
/-- Two-component ($c = 2$) symmetric sparse band matrix on `Fin 2 × I` with blocks `v₁, v₂, v₃`. -/
def unoSparseMatrix2 (v₁ v₂ v₃ : I → ℝ) : Matrix (Fin 2 × I) (Fin 2 × I) ℝ :=
  unoSparseMatrix fun i ↦ Matrix.of ![![v₁ i, v₃ i], ![v₃ i, v₂ i]]
theorem unoSparseMatrix2_def (v₁ v₂ v₃ : I → ℝ) : unoSparseMatrix2 v₁ v₂ v₃ =
    unoSparseMatrix fun i ↦ Matrix.of ![![v₁ i, v₃ i], ![v₃ i, v₂ i]] := by rfl
@[simp, grind =] theorem unoSparseMatrix2_apply (v₁ v₂ v₃ : I → ℝ) (p q : Fin 2 × I) :
    unoSparseMatrix2 v₁ v₂ v₃ p q =
      if p.2 = q.2 then ![![v₁ p.2, v₃ p.2], ![v₃ p.2, v₂ p.2]] p.1 q.1 else 0 := by rfl
/-- For symmetric $2 \times 2$ blocks `Φ`, `unoSparseMatrix2` equals `unoSparseMatrix Φ`. -/
theorem unoSparseMatrix2_eq_unoSparseMatrix {Φ : I → Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : ∀ i : I, (Φ i).IsSymm) :
    unoSparseMatrix2 (fun i ↦ Φ i 0 0) (fun i ↦ Φ i 1 1) (fun i ↦ Φ i 0 1) =
      unoSparseMatrix Φ := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp [(hΦ i).apply 0 1]
  · simp [hij]
/-- Three-component ($c = 3$) symmetric sparse band matrix on `Fin 3 × I` from `v₁..v₆`. -/
def unoSparseMatrix3 (v₁ v₂ v₃ v₄ v₅ v₆ : I → ℝ) : Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  unoSparseMatrix fun i ↦ Matrix.of ![![v₁ i, v₃ i, v₆ i], ![v₃ i, v₂ i, v₅ i], ![v₆ i, v₅ i, v₄ i]]
theorem unoSparseMatrix3_def (v₁ v₂ v₃ v₄ v₅ v₆ : I → ℝ) : unoSparseMatrix3 v₁ v₂ v₃ v₄ v₅ v₆ =
    unoSparseMatrix fun i ↦
      Matrix.of ![![v₁ i, v₃ i, v₆ i], ![v₃ i, v₂ i, v₅ i], ![v₆ i, v₅ i, v₄ i]] := by rfl
@[simp, grind =] theorem unoSparseMatrix3_apply (v₁ v₂ v₃ v₄ v₅ v₆ : I → ℝ) (p q : Fin 3 × I) :
    unoSparseMatrix3 v₁ v₂ v₃ v₄ v₅ v₆ p q = if p.2 = q.2 then
      ![![v₁ p.2, v₃ p.2, v₆ p.2], ![v₃ p.2, v₂ p.2, v₅ p.2], ![v₆ p.2, v₅ p.2, v₄ p.2]]
        p.1 q.1 else 0 := by rfl
/-- For symmetric $3 \times 3$ blocks `Φ`, `unoSparseMatrix3` equals `unoSparseMatrix Φ`. -/
theorem unoSparseMatrix3_eq_unoSparseMatrix {Φ : I → Matrix (Fin 3) (Fin 3) ℝ}
    (hΦ : ∀ i : I, (Φ i).IsSymm) :
    unoSparseMatrix3 (fun i ↦ Φ i 0 0) (fun i ↦ Φ i 1 1) (fun i ↦ Φ i 0 1)
      (fun i ↦ Φ i 2 2) (fun i ↦ Φ i 1 2) (fun i ↦ Φ i 0 2) = unoSparseMatrix Φ := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;>
      simp [(hΦ i).apply 0 1, (hΦ i).apply 0 2, (hΦ i).apply 1 2]
  · simp [hij]
section GlobalParam
variable {k_max : ℕ} (conjOp : I → I) (modes : Fin k_max ↪ I)
/-- Global weight-to-diagonal parametrization $\Psi_1(\theta) : I \to \mathbb{R}$ for $c = 1$. -/
noncomputable def globalParam1 (θ : Fin (k_max + 1) → Fin 1 → ℝ) (i : I) : ℝ :=
  unoModeFundSol (localParam1 (θ 0))
    (unoParamKernel conjOp modes localParam1 (fun m ↦ θ m.succ)) i 0 0
theorem globalParam1_def (θ : Fin (k_max + 1) → Fin 1 → ℝ) (i : I) :
    globalParam1 conjOp modes θ i = unoModeFundSol (localParam1 (θ 0))
      (unoParamKernel conjOp modes localParam1 (fun m ↦ θ m.succ)) i 0 0 := by rfl
/-- Assembling `unoSparseMatrix1` from `globalParam1` reproduces `unoSparseMatrix`. -/
theorem unoSparseMatrix1_globalParam1 (θ : Fin (k_max + 1) → Fin 1 → ℝ) :
    unoSparseMatrix1 (globalParam1 conjOp modes θ) =
      unoSparseMatrix (unoModeFundSol (localParam1 (θ 0))
        (unoParamKernel conjOp modes localParam1 (fun m ↦ θ m.succ))) :=
  unoSparseMatrix1_eq_unoSparseMatrix _
/-- Global parametrization $\Psi_2(\theta) : I \to \mathrm{Fin}\,3 \to \mathbb{R}$ ($c = 2$). -/
noncomputable def globalParam2 (θ : Fin (k_max + 1) → Fin 3 → ℝ) (i : I) : Fin 3 → ℝ :=
  let M := unoModeFundSol (localParam2 (θ 0))
    (unoParamKernel conjOp modes localParam2 (fun m ↦ θ m.succ)) i
  ![M 0 0, M 1 1, M 0 1]
theorem globalParam2_def (θ : Fin (k_max + 1) → Fin 3 → ℝ) (i : I) :
    globalParam2 conjOp modes θ i =
      let M := unoModeFundSol (localParam2 (θ 0))
        (unoParamKernel conjOp modes localParam2 (fun m ↦ θ m.succ)) i
      ![M 0 0, M 1 1, M 0 1] := by rfl
/-- Assembling `unoSparseMatrix2` from `globalParam2` reproduces `unoSparseMatrix`. -/
theorem unoSparseMatrix2_globalParam2 (θ : Fin (k_max + 1) → Fin 3 → ℝ) :
    unoSparseMatrix2 (fun i ↦ globalParam2 conjOp modes θ i 0)
        (fun i ↦ globalParam2 conjOp modes θ i 1) (fun i ↦ globalParam2 conjOp modes θ i 2) =
      unoSparseMatrix (unoModeFundSol (localParam2 (θ 0))
        (unoParamKernel conjOp modes localParam2 (fun m ↦ θ m.succ))) :=
  unoSparseMatrix2_eq_unoSparseMatrix fun i ↦ isSymm_unoModeFundSol (isSymm_localParam2 _)
    (isSymm_unoParamKernel conjOp modes isSymm_localParam2 _ i)
/-- Global parametrization $\Psi_3(\theta) : I \to \mathrm{Fin}\,6 \to \mathbb{R}$ ($c = 3$). -/
noncomputable def globalParam3 (θ : Fin (k_max + 1) → Fin 6 → ℝ) (i : I) : Fin 6 → ℝ :=
  let M := unoModeFundSol (localParam3 (θ 0))
    (unoParamKernel conjOp modes localParam3 (fun m ↦ θ m.succ)) i
  ![M 0 0, M 1 1, M 0 1, M 2 2, M 1 2, M 0 2]
theorem globalParam3_def (θ : Fin (k_max + 1) → Fin 6 → ℝ) (i : I) :
    globalParam3 conjOp modes θ i =
      let M := unoModeFundSol (localParam3 (θ 0))
        (unoParamKernel conjOp modes localParam3 (fun m ↦ θ m.succ)) i
      ![M 0 0, M 1 1, M 0 1, M 2 2, M 1 2, M 0 2] := by rfl
/-- Assembling `unoSparseMatrix3` from `globalParam3` reproduces `unoSparseMatrix`. -/
theorem unoSparseMatrix3_globalParam3 (θ : Fin (k_max + 1) → Fin 6 → ℝ) :
    unoSparseMatrix3 (fun i ↦ globalParam3 conjOp modes θ i 0)
        (fun i ↦ globalParam3 conjOp modes θ i 1) (fun i ↦ globalParam3 conjOp modes θ i 2)
        (fun i ↦ globalParam3 conjOp modes θ i 3) (fun i ↦ globalParam3 conjOp modes θ i 4)
        (fun i ↦ globalParam3 conjOp modes θ i 5) =
      unoSparseMatrix (unoModeFundSol (localParam3 (θ 0))
        (unoParamKernel conjOp modes localParam3 (fun m ↦ θ m.succ))) :=
  unoSparseMatrix3_eq_unoSparseMatrix fun i ↦ isSymm_unoModeFundSol (isSymm_localParam3 _)
    (isSymm_unoParamKernel conjOp modes isSymm_localParam3 _ i)
end GlobalParam
end SpecialSparseAndGlobalParam
section DiscretePreconditioner
variable {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
/-- Complex unitary discrete UNO preconditioner matrix $P_\theta = T^{\mathrm{H}} Q T$. -/
noncomputable def unoPrecondComplex (T : Matrix (Fin c × I) (Fin c × I) ℂ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) : Matrix (Fin c × I) (Fin c × I) ℂ :=
  Tᴴ * (unoSparseMatrix Φ).map Complex.ofReal * T
theorem unoPrecondComplex_def (T : Matrix (Fin c × I) (Fin c × I) ℂ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoPrecondComplex T Φ = Tᴴ * (unoSparseMatrix Φ).map Complex.ofReal * T := by rfl
/-- Real orthogonal discrete UNO preconditioner matrix $P_\theta = T^\top Q T$. -/
def unoPrecondReal (T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) : Matrix (Fin c × I) (Fin c × I) ℝ :=
  Tᵀ * unoSparseMatrix Φ * T
theorem unoPrecondReal_def (T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) : unoPrecondReal T Φ = Tᵀ * unoSparseMatrix Φ * T := by rfl
/-- Complexifying `unoPrecondReal T Φ` yields `unoPrecondComplex (T.map Complex.ofReal) Φ`. -/
theorem map_ofReal_unoPrecondReal (T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    (unoPrecondReal T Φ).map Complex.ofReal = unoPrecondComplex (T.map Complex.ofReal) Φ := by
  have hmul : ∀ A B : Matrix (Fin c × I) (Fin c × I) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B ↦ by ext p q; simp [Matrix.mul_apply]
  have htr : (Tᵀ).map Complex.ofReal = (T.map Complex.ofReal)ᴴ := by ext p q; simp
  rw [unoPrecondReal_def, unoPrecondComplex_def, hmul, hmul, htr]
end DiscretePreconditioner
end AlgebraicSparseAndGlobalParam

/-! ### Section 4.2.4, Appendix C, and Safety Check: Permutation Similarity and Spectrum -/

section SpectrumAndSafetyCheck
section PermutationSimilarity
/-- Permutation matrix $R_\pi$ reordering component-major coordinates into node-major ones. -/
def unoPermMatrix (c : ℕ) (I : Type*) [DecidableEq I] : Matrix (I × Fin c) (Fin c × I) ℝ :=
  Matrix.of fun p q ↦ if Equiv.prodComm (Fin c) I q = p then 1 else 0
theorem unoPermMatrix_def (c : ℕ) (I : Type*) [DecidableEq I] :
    unoPermMatrix c I = Matrix.of fun p q ↦ if Equiv.prodComm (Fin c) I q = p then 1 else 0 := by
  rfl
@[simp, grind =] theorem unoPermMatrix_apply (c : ℕ) (I : Type*) [DecidableEq I]
    (p : I × Fin c) (q : Fin c × I) :
    unoPermMatrix c I p q = if Equiv.prodComm (Fin c) I q = p then 1 else 0 := by rfl
/-- Right orthogonality $R_\pi R_\pi^\top = I$ of `unoPermMatrix c I`. -/
theorem unoPermMatrix_mul_transpose (c : ℕ) (I : Type*) [Fintype I] [DecidableEq I] :
    unoPermMatrix c I * (unoPermMatrix c I)ᵀ = 1 := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unoPermMatrix_apply, Equiv.prodComm_apply,
    Prod.swap_eq_iff_eq_swap, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.one_apply, Prod.swap_swap]
/-- Left orthogonality $R_\pi^\top R_\pi = I$ of `unoPermMatrix c I`. -/
theorem unoPermMatrix_transpose_mul (c : ℕ) (I : Type*) [Fintype I] [DecidableEq I] :
    (unoPermMatrix c I)ᵀ * unoPermMatrix c I = 1 := by
  ext q₁ q₂; rw [Matrix.mul_apply, Finset.sum_eq_single q₁.swap]
  · by_cases h : q₁ = q₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro p _ hp; have hne : q₁.swap ≠ p := hp.symm
    simp only [Matrix.transpose_apply, unoPermMatrix_apply, Equiv.prodComm_apply, hne, ↓reduceIte,
      zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
/-- Similarity $R_\pi Q R_\pi^\top$ reindexes `unoSparseMatrix Φ` along `Equiv.prodComm`. -/
theorem unoPermMatrix_mul_unoSparseMatrix_mul_transpose {c : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoPermMatrix c I * unoSparseMatrix Φ * (unoPermMatrix c I)ᵀ =
      Matrix.reindex (Equiv.prodComm (Fin c) I) (Equiv.prodComm (Fin c) I)
        (unoSparseMatrix Φ) := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unoPermMatrix_apply, Equiv.prodComm_apply,
    Prod.swap_eq_iff_eq_swap, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm]
/-- Reindexing `unoSparseMatrix Φ` to `Σ _ : I, Fin c` yields `Matrix.blockDiagonal' Φ`. -/
theorem reindex_unoSparseMatrix_eq_blockDiagonal' {c : ℕ} {I : Type*} [DecidableEq I]
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    Matrix.reindex ((Equiv.prodComm (Fin c) I).trans (Equiv.sigmaEquivProd I (Fin c)).symm)
        ((Equiv.prodComm (Fin c) I).trans (Equiv.sigmaEquivProd I (Fin c)).symm)
        (unoSparseMatrix Φ) = Matrix.blockDiagonal' (fun i : I ↦ Φ i) := by
  ext ⟨i₁, a⟩ ⟨i₂, b⟩; by_cases h : i₁ = i₂
  · subst h; simp
  · simp [h, Matrix.blockDiagonal'_apply_ne (fun i ↦ Φ i) a b h]
end PermutationSimilarity
section SpectralHelpers
private lemma spectrum_blockDiagonal_eq_iUnion {c : ℕ} {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [CommRing 𝕜] (M : I → Matrix (Fin c) (Fin c) 𝕜) :
    spectrum 𝕜 (Matrix.blockDiagonal M) = ⋃ i : I, spectrum 𝕜 (M i) := by
  ext μ; simp only [spectrum.mem_iff, Set.mem_iUnion]
  have halg : algebraMap 𝕜 (Matrix (Fin c × I) (Fin c × I) 𝕜) μ - Matrix.blockDiagonal M =
      Matrix.blockDiagonal (fun i ↦ algebraMap 𝕜 (Matrix (Fin c) (Fin c) 𝕜) μ - M i) := by
    ext ⟨a, i⟩ ⟨b, j⟩; by_cases hij : i = j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal_apply, Matrix.one_apply, hij]
  rw [halg, Matrix.isUnit_iff_isUnit_det, Matrix.det_blockDiagonal, IsUnit.prod_univ_iff]
  simp_rw [← Matrix.isUnit_iff_isUnit_det]; push Not; rfl
private lemma posDef_iff_isSymm_and_spectrum_pos {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) : A.PosDef ↔ A.IsSymm ∧ ∀ μ ∈ spectrum ℝ A, 0 < μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hS, hμ⟩ ↦ ?_⟩
  · have hS := Matrix.isHermitian_iff_isSymm.mp h.1
    rw [h.1.spectrum_real_eq_range_eigenvalues]; simp [hS, h.eigenvalues_pos]
  · have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
    rw [hH.posDef_iff_eigenvalues_pos]
    exact fun k ↦ hμ _ (hH.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self k)
/-- `unoSparseMatrix Φ` is positive definite iff every mode block `Φ i` is positive definite. -/
theorem posDef_unoSparseMatrix_iff {c : ℕ} {I : Type*} [Finite I] [DecidableEq I]
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    (unoSparseMatrix Φ).PosDef ↔ ∀ i : I, (Φ i).PosDef := by
  cases nonempty_fintype I
  have hspec : spectrum ℝ (unoSparseMatrix Φ) = ⋃ i : I, spectrum ℝ (Φ i) :=
    spectrum_blockDiagonal_eq_iUnion Φ
  rw [posDef_iff_isSymm_and_spectrum_pos, isSymm_unoSparseMatrix_iff, hspec]
  simp only [Set.mem_iUnion, forall_exists_index, posDef_iff_isSymm_and_spectrum_pos, forall_and]
  exact and_congr_right' ⟨fun h i μ hμ ↦ h μ i hμ, fun h μ i hμ ↦ h i μ hμ⟩
end SpectralHelpers
section SpectralDecomposition
variable {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
private lemma ofReal_mem_spectrum_complex_map_iff {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ↔ r ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_not, not_not]
  have hmap : algebraMap ℂ (Matrix m m ℂ) (r : ℂ) - A.map Complex.ofReal =
      RingHom.mapMatrix (Complex.ofRealHom : ℝ →+* ℂ) (algebraMap ℝ (Matrix m m ℝ) r - A) := by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hpq]
  rw [hmap, ← RingHom.map_det]; exact Complex.ofReal_eq_zero
private lemma isHermitian_map_ofReal_iff {m : Type*} (A : Matrix m m ℝ) :
    (A.map Complex.ofReal).IsHermitian ↔ A.IsSymm :=
  ⟨fun h ↦ Matrix.IsSymm.ext fun p q ↦ Complex.ofReal_injective <| by
      simpa using congrFun (congrFun h p) q,
    fun h ↦ Matrix.ext fun p q ↦ by simp [h.apply q p]⟩
/-- Complex spectrum of `(unoSparseMatrix Φ).map Complex.ofReal` as a union over modes. -/
theorem spectrum_unoSparseMatrix_complex (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    spectrum ℂ ((unoSparseMatrix Φ).map Complex.ofReal) =
      ⋃ i : I, spectrum ℂ ((Φ i).map Complex.ofReal) := by
  rw [unoSparseMatrix_eq_blockDiagonal,
    Matrix.blockDiagonal_map Φ Complex.ofReal Complex.ofReal_zero]
  exact spectrum_blockDiagonal_eq_iUnion _
/-- Unitary similarity invariance $\mathrm{spec}_{\mathbb{C}}(T^{\mathrm{H}} Q T) =
\mathrm{spec}_{\mathbb{C}}(Q)$. -/
theorem spectrum_unoPrecondComplex_eq_sparse {T : Matrix (Fin c × I) (Fin c × I) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    spectrum ℂ (unoPrecondComplex T Φ) =
      spectrum ℂ ((unoSparseMatrix Φ).map Complex.ofReal) :=
  Unitary.spectrum_star_left_conjugate (U := ⟨T, hT⟩)
/-- Complex spectrum of `unoPrecondComplex T Φ` for unitary $T$ equals the modewise union. -/
theorem spectrum_unoPrecondComplex {T : Matrix (Fin c × I) (Fin c × I) ℂ}
    (hT : T ∈ Matrix.unitaryGroup (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    spectrum ℂ (unoPrecondComplex T Φ) =
      ⋃ i : I, spectrum ℂ ((Φ i).map Complex.ofReal) := by
  rw [spectrum_unoPrecondComplex_eq_sparse hT, spectrum_unoSparseMatrix_complex]
/-- Real spectrum of `unoSparseMatrix Φ` equals the union of mode spectra. -/
theorem spectrum_unoSparseMatrix_real (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    spectrum ℝ (unoSparseMatrix Φ) = ⋃ i : I, spectrum ℝ (Φ i) :=
  spectrum_blockDiagonal_eq_iUnion Φ
/-- Real spectrum of `unoPrecondReal T Φ` for orthogonal $T$ equals the modewise union. -/
theorem spectrum_unoPrecondReal {T : Matrix (Fin c × I) (Fin c × I) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    spectrum ℝ (unoPrecondReal T Φ) = ⋃ i : I, spectrum ℝ (Φ i) := by
  let U : unitary (Matrix (Fin c × I) (Fin c × I) ℝ) := ⟨T, hT⟩
  have h : unoPrecondReal T Φ =
      (star U : Matrix _ _ ℝ) * unoSparseMatrix Φ * (U : Matrix _ _ ℝ) := by
    simp [unoPrecondReal_def, U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h, Unitary.spectrum_star_left_conjugate, spectrum_unoSparseMatrix_real]
/-- For orthogonal $T$, `(unoPrecondReal T Φ).PosDef ↔ ∀ i : I, (Φ i).PosDef`. -/
theorem posDef_unoPrecondReal_iff {T : Matrix (Fin c × I) (Fin c × I) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    (unoPrecondReal T Φ).PosDef ↔ ∀ i : I, (Φ i).PosDef := by
  have hU : IsUnit T := Unitary.isUnit_coe (U := (⟨T, hT⟩ : unitary _))
  have hstar : Tᵀ = star T := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [unoPrecondReal_def, hstar, Matrix.IsUnit.posDef_star_left_conjugate_iff hU,
    posDef_unoSparseMatrix_iff]
/-- Real spectrum of $P$ when `P.map Complex.ofReal = unoPrecondComplex T_U Φ` ($T_U$ unitary). -/
theorem spectrum_real_of_map_eq_unoPrecondComplex {P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) :
    spectrum ℝ P = ⋃ i : I, spectrum ℝ (Φ i) := by
  ext r; rw [← ofReal_mem_spectrum_complex_map_iff P r, hP, spectrum_unoPrecondComplex hT]
  simp only [Set.mem_iUnion, ofReal_mem_spectrum_complex_map_iff]
private lemma isSymm_of_map_eq_unoPrecondComplex_iff {P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) :
    P.IsSymm ↔ ∀ i : I, (Φ i).IsSymm := by
  rw [← isHermitian_map_ofReal_iff, hP]
  refine ⟨fun hH ↦ ?_, fun hΦ ↦ Matrix.isHermitian_conjTranspose_mul_mul T_U
    ((isHermitian_map_ofReal_iff _).mpr ((isSymm_unoSparseMatrix_iff Φ).mpr hΦ))⟩
  have hU : T_U * T_Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hT
  have hQ : (unoSparseMatrix Φ).map Complex.ofReal = T_U * unoPrecondComplex T_U Φ * T_Uᴴ := by
    rw [unoPrecondComplex_def]
    calc (unoSparseMatrix Φ).map Complex.ofReal
        = (T_U * T_Uᴴ) * (unoSparseMatrix Φ).map Complex.ofReal * (T_U * T_Uᴴ) := by simp [hU]
      _ = T_U * (T_Uᴴ * (unoSparseMatrix Φ).map Complex.ofReal * T_U) * T_Uᴴ := by
          simp only [Matrix.mul_assoc]
  have hQH : ((unoSparseMatrix Φ).map Complex.ofReal).IsHermitian := by
    rw [hQ]; simpa using Matrix.isHermitian_conjTranspose_mul_mul T_Uᴴ hH
  exact (isSymm_unoSparseMatrix_iff Φ).mp ((isHermitian_map_ofReal_iff _).mp hQH)
/-- For real $P$ with `P.map Complex.ofReal = unoPrecondComplex T_U Φ` ($T_U$ unitary),
`P.PosDef ↔ ∀ i : I, (Φ i).PosDef`. -/
theorem posDef_of_map_eq_unoPrecondComplex_iff {P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) :
    P.PosDef ↔ ∀ i : I, (Φ i).PosDef := by
  rw [posDef_iff_isSymm_and_spectrum_pos, isSymm_of_map_eq_unoPrecondComplex_iff hT hP,
    spectrum_real_of_map_eq_unoPrecondComplex hT hP]
  simp only [Set.mem_iUnion, forall_exists_index, posDef_iff_isSymm_and_spectrum_pos, forall_and]
  exact and_congr_right' ⟨fun h i μ hμ ↦ h μ i hμ, fun h μ i hμ ↦ h i μ hμ⟩
end SpectralDecomposition
section SafetyCheck
variable {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
private lemma posDef_sub_smul_one_iff_forall_spectrum_gt {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (ε : ℝ) :
    (A - ε • 1).PosDef ↔ ∀ μ ∈ spectrum ℝ A, ε < μ := by
  rw [posDef_iff_isSymm_and_spectrum_pos, and_iff_right (hA.sub (Matrix.isSymm_one.smul ε))]
  have hshift : ∀ μ : ℝ, μ ∈ spectrum ℝ (A - ε • 1) ↔ μ + ε ∈ spectrum ℝ A := fun μ ↦ by
    rw [spectrum.mem_iff, spectrum.mem_iff]
    have heq : algebraMap ℝ (Matrix m m ℝ) μ - (A - ε • 1) =
        algebraMap ℝ (Matrix m m ℝ) (μ + ε) - A := by
      simp [Algebra.algebraMap_eq_smul_one, add_smul, sub_eq_add_neg, add_assoc, add_left_comm]
    rw [heq]
  exact ⟨fun h ν hν ↦ by linarith [h (ν - ε) ((hshift (ν - ε)).mpr (by ring_nf; exact hν))],
    fun h μ hμ ↦ by linarith [h (μ + ε) ((hshift μ).mp hμ)]⟩
/-- Eigenvalue lower bound `> ε` on `unoSparseMatrix Φ` iff `∀ i, (Φ i - ε • 1).PosDef`. -/
theorem forall_gt_spectrum_unoSparseMatrix_iff {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hΦ : ∀ i : I, (Φ i).IsSymm) (ε : ℝ) :
    (∀ μ ∈ spectrum ℝ (unoSparseMatrix Φ), ε < μ) ↔ ∀ i : I, (Φ i - ε • 1).PosDef := by
  rw [spectrum_unoSparseMatrix_real]; simp only [Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i ↦ (posDef_sub_smul_one_iff_forall_spectrum_gt (hΦ i) ε).mpr fun μ hμ ↦ h μ i hμ,
    fun h μ i hμ ↦ (posDef_sub_smul_one_iff_forall_spectrum_gt (hΦ i) ε).mp (h i) μ hμ⟩
/-- Eigenvalue lower bound `> ε` for orthogonal `unoPrecondReal T Φ`. -/
theorem forall_gt_spectrum_unoPrecondReal_iff {T : Matrix (Fin c × I) (Fin c × I) ℝ}
    (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ) {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hΦ : ∀ i : I, (Φ i).IsSymm) (ε : ℝ) :
    (∀ μ ∈ spectrum ℝ (unoPrecondReal T Φ), ε < μ) ↔ ∀ i : I, (Φ i - ε • 1).PosDef := by
  rw [spectrum_unoPrecondReal hT, ← spectrum_unoSparseMatrix_real,
    forall_gt_spectrum_unoSparseMatrix_iff hΦ]
/-- Eigenvalue lower bound `> ε` for complex-unitary real UNO preconditioners. -/
theorem forall_gt_spectrum_of_map_eq_unoPrecondComplex_iff {P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).IsSymm)
    (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) (ε : ℝ) :
    (∀ μ ∈ spectrum ℝ P, ε < μ) ↔ ∀ i : I, (Φ i - ε • 1).PosDef := by
  rw [spectrum_real_of_map_eq_unoPrecondComplex hT hP, ← spectrum_unoSparseMatrix_real,
    forall_gt_spectrum_unoSparseMatrix_iff hΦ]
/-- $3 \times 3$ Sylvester safety check (`c = 3`) via `Elasticity.IsSylvesterPosDef3`. -/
theorem forall_gt_spectrum_unoPrecond_iff_isSylvesterPosDef3
    {P : Matrix (Fin 3 × I) (Fin 3 × I) ℝ}
    {T_U : Matrix (Fin 3 × I) (Fin 3 × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin 3 × I) ℂ)
    {Φ : I → Matrix (Fin 3) (Fin 3) ℝ} (hΦ : ∀ i : I, (Φ i).IsSymm)
    (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) (ε : ℝ) :
    (∀ μ ∈ spectrum ℝ P, ε < μ) ↔ ∀ i : I, Elasticity.IsSylvesterPosDef3 (Φ i - ε • 1) := by
  rw [forall_gt_spectrum_of_map_eq_unoPrecondComplex_iff hT hΦ hP]
  exact forall_congr' fun i ↦ Elasticity.posDef_iff_isSylvesterPosDef3
end SafetyCheck
section ConcreteTransformsAndBenchmarks
/-- Componentwise 2D orthogonal DST-I matrix $I_c \otimes S_m^{(2\mathrm{D})}$ on
`Fin c × (Fin m × Fin m)`. -/
noncomputable def unoTransformDST2D (c m : ℕ) :
    Matrix (Fin c × (Fin m × Fin m)) (Fin c × (Fin m × Fin m)) ℝ :=
  (1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ Matrix.dstMatrix2D m
theorem unoTransformDST2D_def (c m : ℕ) :
    unoTransformDST2D c m = (1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ Matrix.dstMatrix2D m := by rfl
/-- `unoTransformDST2D c m` belongs to `Matrix.orthogonalGroup`. -/
theorem unoTransformDST2D_mem_orthogonalGroup (c m : ℕ) :
    unoTransformDST2D c m ∈ Matrix.orthogonalGroup (Fin c × (Fin m × Fin m)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, unoTransformDST2D_def, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.transpose_dstMatrix2D, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.dstMatrix2D_mul_self, Matrix.one_kronecker_one]
/-- Concrete $c = 3$ 2D DST-I UNO preconditioner positive-definiteness benchmark. -/
theorem posDef_unoPrecondReal_dst2D_localParam3 (m : ℕ) {k_max : ℕ}
    (modes : Fin k_max ↪ Fin m × Fin m) (θ : Fin (k_max + 1) → Fin 6 → ℝ)
    (h0 : θ 0 0 ≠ 0) (h1 : θ 0 1 ≠ 0) (h3 : θ 0 3 ≠ 0) :
    (unoPrecondReal (unoTransformDST2D 3 m) (unoModeFundSol (localParam3 (θ 0))
      (unoParamKernel id modes localParam3 (fun r ↦ θ r.succ)))).PosDef := by
  rw [posDef_unoPrecondReal_iff (unoTransformDST2D_mem_orthogonalGroup 3 m)]
  exact fun i ↦ posDef_unoModeFundSol_unoParamKernel id modes
    ((posDef_localParam3_iff (θ 0)).mpr ⟨h0, h1, h3⟩) posSemidef_localParam3 _ i

/-- Real part `(unoPrecondComplex T_U Φ).map Complex.re` of a complex-unitary UNO
preconditioner matrix $T_U^{\mathrm{H}} Q T_U$. -/
noncomputable def unoPrecondFromComplex {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    Matrix (Fin c × I) (Fin c × I) ℝ :=
  (unoPrecondComplex T_U Φ).map Complex.re

theorem unoPrecondFromComplex_def {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoPrecondFromComplex T_U Φ = (unoPrecondComplex T_U Φ).map Complex.re := by rfl

@[simp, grind =] theorem unoPrecondFromComplex_apply {c : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] (T_U : Matrix (Fin c × I) (Fin c × I) ℂ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (p q : Fin c × I) :
    unoPrecondFromComplex T_U Φ p q = (unoPrecondComplex T_U Φ p q).re := by rfl

/-- For a real transform $T$, `unoPrecondFromComplex (T.map Complex.ofReal) Φ` equals
`unoPrecondReal T Φ`. -/
@[simp] theorem unoPrecondFromComplex_map_ofReal {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix (Fin c × I) (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ) :
    unoPrecondFromComplex (T.map Complex.ofReal) Φ = unoPrecondReal T Φ := by
  ext p q; rw [unoPrecondFromComplex_apply, ← map_ofReal_unoPrecondReal]; simp

/-- Any real matrix $P$ whose complexification equals `unoPrecondComplex T_U Φ` coincides with
`unoPrecondFromComplex T_U Φ`. -/
theorem eq_unoPrecondFromComplex_of_map_ofReal_eq {c : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] {P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ) :
    P = unoPrecondFromComplex T_U Φ := by
  ext p q; simpa using congrArg Complex.re (congrFun (congrFun hP p) q)

/-- Matrix-vector product of `unoPrecondFromComplex T_U Φ` with a real residual $r$ equals the
real part of the 3-stage complex transform application $T_U^{\mathrm{H}} (Q (T_U r))$. -/
theorem unoPrecondFromComplex_mulVec {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (r : Fin c × I → ℝ) :
    unoPrecondFromComplex T_U Φ *ᵥ r =
      fun p ↦ ((T_Uᴴ *ᵥ ((unoSparseMatrix Φ).map Complex.ofReal *ᵥ
        (T_U *ᵥ fun q ↦ (r q : ℂ)))) p).re := by
  ext p
  have hvec : (T_Uᴴ *ᵥ ((unoSparseMatrix Φ).map Complex.ofReal *ᵥ
      (T_U *ᵥ fun q ↦ (r q : ℂ)))) p =
      (unoPrecondComplex T_U Φ *ᵥ fun q ↦ (r q : ℂ)) p := by
    simp only [unoPrecondComplex_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hvec]; simp [Matrix.mulVec, dotProduct, Complex.re_sum]

/-- Componentwise 2D complex unitary DFT matrix $I_c \otimes F_{n_r, n_c}$ on
`Fin c × (Fin nr × Fin nc)`. -/
noncomputable def unoTransformDFT2D (c nr nc : ℕ) :
    Matrix (Fin c × (Fin nr × Fin nc)) (Fin c × (Fin nr × Fin nc)) ℂ :=
  ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ Matrix.unitaryDFT2D nr nc

theorem unoTransformDFT2D_def (c nr nc : ℕ) :
    unoTransformDFT2D c nr nc =
      ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ Matrix.unitaryDFT2D nr nc := by rfl

/-- For positive grid dimensions, `unoTransformDFT2D c nr nc` belongs to `Matrix.unitaryGroup`. -/
theorem unoTransformDFT2D_mem_unitaryGroup (c nr nc : ℕ) [NeZero nr] [NeZero nc] :
    unoTransformDFT2D c nr nc ∈ Matrix.unitaryGroup (Fin c × (Fin nr × Fin nc)) ℂ := by
  have hone : ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) =
      (1 : Matrix (Fin c) (Fin c) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hct : (unoTransformDFT2D c nr nc)ᴴ =
      (1 : Matrix (Fin c) (Fin c) ℂ) ⊗ₖ (Matrix.unitaryDFT2D nr nc)ᴴ := by
    ext ⟨i, p⟩ ⟨j, q⟩
    rw [Matrix.conjTranspose_apply, unoTransformDFT2D_def, hone]
    by_cases hij : i = j
    · subst hij; simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
    · simp [hij, Ne.symm hij, Matrix.kroneckerMap_apply]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct, unoTransformDFT2D_def,
    hone, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.unitaryDFT2D_mul_conjTranspose,
    Matrix.one_kronecker_one]

/-- Blockwise 2D Fourier multiplier formula for
`unoPrecondComplex (unoTransformDFT2D c nr nc) Φ`. -/
theorem unoPrecondComplex_dft2D_entry (c nr nc : ℕ)
    (Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ) (i j : Fin c) (p q : Fin nr × Fin nc) :
    unoPrecondComplex (unoTransformDFT2D c nr nc) Φ (i, p) (j, q) =
      ((Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal (fun ξ ↦ (Φ ξ i j : ℂ)) *
        Matrix.unitaryDFT2D nr nc) p q := by
  rw [unoPrecondComplex_def, unoTransformDFT2D_def, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ (k : Fin c) (ξ : Fin nr × Fin nc),
      (((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal ⊗ₖ Matrix.unitaryDFT2D nr nc)ᴴ *
        (unoSparseMatrix Φ).map Complex.ofReal) (i, p) (k, ξ) =
        (Matrix.unitaryDFT2D nr nc)ᴴ p ξ * (Φ ξ i k : ℂ) := fun k ξ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ m : Fin c, ∑ n : Fin nr × Fin nc,
        ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal ⊗ₖ Matrix.unitaryDFT2D nr nc)ᴴ
          (i, p) (m, n) * ((unoSparseMatrix Φ).map Complex.ofReal) (m, n) (k, ξ) =
        if m = i then (Matrix.unitaryDFT2D nr nc)ᴴ p ξ * (Φ ξ i k : ℂ) else 0 := fun m ↦ by
      rcases eq_or_ne m i with rfl | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single ξ]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, unoSparseMatrix_apply]
        · intro n _ hn
          simp [unoSparseMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        · intro hmem; exact absurd (Finset.mem_univ ξ) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; refine Finset.sum_eq_zero fun n _ ↦ ?_
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have houter : ∀ k : Fin c, ∑ ξ : Fin nr × Fin nc,
      (((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal ⊗ₖ Matrix.unitaryDFT2D nr nc)ᴴ *
        (unoSparseMatrix Φ).map Complex.ofReal) (i, p) (k, ξ) *
      ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal ⊗ₖ Matrix.unitaryDFT2D nr nc)
        (k, ξ) (j, q) =
      if k = j then ∑ ξ : Fin nr × Fin nc, (Matrix.unitaryDFT2D nr nc)ᴴ p ξ *
        (Φ ξ i j : ℂ) * Matrix.unitaryDFT2D nr nc ξ q else 0 := fun k ↦ by
    rcases eq_or_ne k j with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [h1 k ξ]; simp [Matrix.kroneckerMap_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]

/-- When a real mode kernel $\Phi$ on `Fin nr × Fin nc` satisfies negation symmetry
$\Phi(-\xi_1, -\xi_2) = \Phi(\xi_1, \xi_2)$, `unoPrecondComplex (unoTransformDFT2D c nr nc) Φ` is
purely real-valued and equals `(unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ).map ofReal`. -/
theorem map_ofReal_unoPrecondFromComplex_dft2D {c nr nc : ℕ} [NeZero nr] [NeZero nc]
    {Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ}
    (hSymm : ∀ ξ : Fin nr × Fin nc, Φ (-ξ.1, -ξ.2) = Φ ξ) :
    (unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ).map Complex.ofReal =
      unoPrecondComplex (unoTransformDFT2D c nr nc) Φ := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.map_apply, unoPrecondFromComplex_apply]
  suffices him : (unoPrecondComplex (unoTransformDFT2D c nr nc) Φ (i, p) (j, q)).im = 0 from
    Complex.ext rfl him.symm
  rw [unoPrecondComplex_dft2D_entry]
  let δ : Fin nr × Fin nc → ℝ := Pi.single q 1
  have hsingle : (fun r : Fin nr × Fin nc ↦ (δ r : ℂ)) = Pi.single q 1 := by
    ext r; by_cases hrq : r = q <;> simp [δ, hrq]
  have hreal := (unitaryDFT2D_multiplier_real_iff nr nc (fun ξ ↦ (Φ ξ i j : ℂ))).mpr
    (fun ξ ↦ by simp [hSymm ξ]) δ p
  rw [hsingle, Matrix.mulVec_single_one] at hreal
  exact hreal

/-- Under negation symmetry $\Phi(-\xi_1, -\xi_2) = \Phi(\xi_1, \xi_2)$, the real periodic 2D DFT
UNO preconditioner is positive definite iff every mode block $\Phi(\xi)$ is positive definite. -/
theorem posDef_unoPrecondFromComplex_dft2D_iff {c nr nc : ℕ} [NeZero nr] [NeZero nc]
    {Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ}
    (hSymm : ∀ ξ : Fin nr × Fin nc, Φ (-ξ.1, -ξ.2) = Φ ξ) :
    (unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ).PosDef ↔
      ∀ ξ : Fin nr × Fin nc, (Φ ξ).PosDef :=
  posDef_of_map_eq_unoPrecondComplex_iff (unoTransformDFT2D_mem_unitaryGroup c nr nc)
    (map_ofReal_unoPrecondFromComplex_dft2D hSymm)

/-- Full 2D mode-negation symmetry of `unoParamKernel` when learned modes are disjoint from their
own negations. -/
theorem unoParamKernel_neg2D_symm {nr nc c k_max : ℕ} {Θ : Type*}
    (modes : Fin k_max ↪ Fin nr × Fin nc)
    (hDisj : ∀ r s : Fin k_max, modes s ≠ (-(modes r).1, -(modes r).2))
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ_modes : Fin k_max → Θ)
    (ξ : Fin nr × Fin nc) :
    unoParamKernel (fun p : Fin nr × Fin nc ↦ (-p.1, -p.2)) modes ψ θ_modes (-ξ.1, -ξ.2) =
      unoParamKernel (fun p : Fin nr × Fin nc ↦ (-p.1, -p.2)) modes ψ θ_modes ξ := by
  let conj2D : Fin nr × Fin nc → Fin nr × Fin nc := fun p ↦ (-p.1, -p.2)
  have hInv : ∀ p : Fin nr × Fin nc, conj2D (conj2D p) = p := fun ⟨a, b⟩ ↦ by simp [conj2D]
  have hInj : Function.Injective conj2D := Function.LeftInverse.injective hInv
  change unoParamKernel conj2D modes ψ θ_modes (conj2D ξ) =
    unoParamKernel conj2D modes ψ θ_modes ξ
  by_cases h1 : ∃ r : Fin k_max, modes r = ξ
  · rcases h1 with ⟨r, rfl⟩
    rw [unoParamKernel_modes, unoParamKernel_conj_modes hInj modes ψ θ_modes (hDisj r)]
  · by_cases h2 : ∃ r : Fin k_max, conj2D (modes r) = ξ
    · rcases h2 with ⟨r, hr⟩
      have hξ : conj2D ξ = modes r := by rw [← hr, hInv]
      rw [hξ, unoParamKernel_modes, ← hr,
        unoParamKernel_conj_modes hInj modes ψ θ_modes (hDisj r)]
    · push Not at h1 h2
      have hc1 : ∀ r : Fin k_max, modes r ≠ conj2D ξ := fun r hr ↦ h2 r (by rw [hr, hInv])
      have hc2 : ∀ r : Fin k_max, conj2D (modes r) ≠ conj2D ξ := fun r hr ↦ h1 r (hInj hr)
      rw [unoParamKernel_eq_zero_of_notMem conj2D modes ψ θ_modes hc1 hc2,
        unoParamKernel_eq_zero_of_notMem conj2D modes ψ θ_modes h1 h2]

/-- Complexification identity for any 2D periodic DFT UNO preconditioner parameterized via
`unoParamKernel` with negation-disjoint `modes`. -/
theorem map_ofReal_unoPrecondFromComplex_dft2D_unoParamKernel {nr nc c k_max : ℕ}
    [NeZero nr] [NeZero nc] {Θ : Type*} (modes : Fin k_max ↪ Fin nr × Fin nc)
    (hDisj : ∀ r s : Fin k_max, modes s ≠ (-(modes r).1, -(modes r).2))
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) (θ₀ : Θ) (θ_modes : Fin k_max → Θ) :
    let Φ := unoModeFundSol (ψ θ₀)
      (unoParamKernel (fun p : Fin nr × Fin nc ↦ (-p.1, -p.2)) modes ψ θ_modes)
    (unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ).map Complex.ofReal =
      unoPrecondComplex (unoTransformDFT2D c nr nc) Φ :=
  map_ofReal_unoPrecondFromComplex_dft2D fun ξ ↦ by
    simp [unoModeFundSol_def, unoParamKernel_neg2D_symm modes hDisj ψ θ_modes ξ]

/-- Positive definiteness of the real periodic 2D DFT UNO preconditioner built from
`unoParamKernel` with positive definite bypass `ψ θ₀` and positive semidefinite mode blocks. -/
theorem posDef_unoPrecondFromComplex_dft2D_unoParamKernel {nr nc c k_max : ℕ}
    [NeZero nr] [NeZero nc] {Θ : Type*} (modes : Fin k_max ↪ Fin nr × Fin nc)
    (hDisj : ∀ r s : Fin k_max, modes s ≠ (-(modes r).1, -(modes r).2))
    {ψ : Θ → Matrix (Fin c) (Fin c) ℝ} {θ₀ : Θ} (hθ₀ : (ψ θ₀).PosDef)
    (hψ : ∀ θ : Θ, (ψ θ).PosSemidef) (θ_modes : Fin k_max → Θ) :
    (unoPrecondFromComplex (unoTransformDFT2D c nr nc)
      (unoModeFundSol (ψ θ₀)
        (unoParamKernel (fun p : Fin nr × Fin nc ↦ (-p.1, -p.2)) modes ψ θ_modes))).PosDef := by
  rw [posDef_unoPrecondFromComplex_dft2D_iff fun ξ ↦ by
    simp [unoModeFundSol_def, unoParamKernel_neg2D_symm modes hDisj ψ θ_modes ξ]]
  exact posDef_unoModeFundSol_unoParamKernel _ modes hθ₀ hψ θ_modes
end ConcreteTransformsAndBenchmarks
end SpectrumAndSafetyCheck

end Papers.arxiv_2508_02681
