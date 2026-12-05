module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul E. Barbone (arXiv metadata: Paul E
   Parbone), Mark Spivack, Orsola Rath Spivack, "Convergence analysis of Left-Right splitting
   surface scattering method", arXiv:2508.12342 (v1), https://arxiv.org/abs/2508.12342v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_12342.ShanksEigenspaces
public import Papers.arxiv_2508_12342.SpectralProjection

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Self-Adjoint Power Iteration, Matrix Deflation, and Shanks-L-R Acceleration

This module formalizes under standard Lean axioms the non-self-adjoint power-method eigenvalue
and eigenvector asymptotics, inverse-eigenvector-matrix incident-field deflation, direct scalar,
vector, and iterated Shanks acceleration of Left-Right (L-R) operator partial sums, and multi-mode
discretized triangular scattering witnesses of Paul E. Barbone, Mark Spivack, and Orsola Rath
Spivack, *Convergence analysis of Left-Right splitting surface scattering method*
(`arXiv:2508.12342v1`).

We establish four interconnected developments:

1. **Parameterized $3 \times 3$ discretized triangular L-R scattering family**: We introduce
   `lrThreeL α γ` (unit lower-triangular) and `lrThreeR` (strictly upper-triangular superdiagonal
   shift) on `Fin 3`, derive closed forms for `(lrThreeL α γ)⁻¹`, `-(lrThreeR * (lrThreeL α γ)⁻¹)`,
   and `(lrThreeL α γ + lrThreeR).det = (1 + α) * (1 + γ)`, prove unconditional
   non-self-adjointness of `lrIterOp`, and construct the explicit non-orthogonal eigenbasis
   `lrThreeEigenbasis` for simple nonzero eigenvalues $\mu_1 = -\alpha, \mu_2 = -\gamma$ together
   with $\mu_3 = 0$.
2. **Power iteration for a unique dominant eigenvalue**: We define `powerRayleighQuotient` with
   squared norm denominator $\langle B^n u, B^{n+1} u \rangle / \|B^n u\|^2$ alongside the printed
   unsquared quotient `literalUnsquaredPowerQuotient`, prove rescaled iterate convergence
   $(\mu_{i_0}^{-1})^n B^n u \to P_{i_0} u$, Rayleigh-quotient convergence to $\mu_{i_0}$, and
   phase-normalized unit-iterate convergence to $(\|b_{i_0}\|)^{-1} b_{i_0}$ under the oblique
   spectral coordinate condition $b.\mathrm{coord}_{i_0}(u) \neq 0$, prove the orthogonal-basis
   equivalence $b.\mathrm{coord}_{i_0}(u) \neq 0 \iff \langle b_{i_0}, u \rangle \neq 0$, and
   exhibit counterexamples on `(lrThreeL (-5) (-2), lrThreeR)` for both the unsquared denominator
   and the inner-product condition $\langle b_0, u \rangle \neq 0$ on non-self-adjoint operators.
3. **Eigenvector-matrix incident-field deflation**: We define `matrixDeflatedIncident` implementing
   $\psi' = V^{-1} \psi_{\mathrm{inc}}$ and $\psi_{\mathrm{inc}}' = \sum_{k \notin D} \psi'_k v_k$,
   prove that when the columns of $V$ form an eigenbasis of $B = -R L^{-1}$ (or via $L$-pushforward
   from $\widetilde{B} = -L^{-1} R$), `matrixDeflatedIncident V D ψInc` coincides with
   $\psi_{\mathrm{inc}} - \sum_{k \in D} P_k \psi_{\mathrm{inc}}$ and yields convergent L-R partial
   sums whenever $\|\mu_k\| < 1$ for $k \notin D$, and prove on the rational $3 \times 3$ system
   `(lrThreeL (-8/5) (-3/5), lrThreeR)` that deflating via eigenvectors of $C = L^{-1} B$ leaves a
   divergent $(8/5)^n$ mode in `lrPartialSum`.
4. **Shanks transformations applied to `lrPartialSum` and master joint scattering witness**: We
   connect `scalarShanks`, `vectorShanks`, `vectorShanksRatio`, `vectorShanksMode`,
   `iteratedVectorShanks 2`, and `secondShanksLimVec` directly to `lrPartialSum L R`, proving
   one-step single-eigenvector exactness (even in the dilating regime $1 < \|\mu\|$), asymptotic
   recovery on a convergent background plus a dilating eigenmode, second-order Shanks convergence
   and dominant solution-eigenspace plane coincidence on two-mode incident fields, and a unified
   $3 \times 3$ master witness simultaneously instantiating all structural, spectral, deflation, and
   second-order Shanks hypotheses.

## Main declarations

- `Papers.arxiv_2508_12342.lrThreeL`, `Papers.arxiv_2508_12342.lrThreeR`,
  `Papers.arxiv_2508_12342.inv_lrThreeL`, `Papers.arxiv_2508_12342.neg_mul_inv_lrThree`,
  `Papers.arxiv_2508_12342.det_add_lrThree`, `Papers.arxiv_2508_12342.isUnit_add_lrThree_iff`,
  `Papers.arxiv_2508_12342.lrIterOp_lrThree_adjoint_ne_self`,
  `Papers.arxiv_2508_12342.lrThreeEigenbasis`:
  parameterized $3 \times 3$ discretized triangular L-R scattering matrices and their explicit
  non-orthogonal eigenbasis.
- `Papers.arxiv_2508_12342.powerRayleighQuotient`,
  `Papers.arxiv_2508_12342.literalUnsquaredPowerQuotient`,
  `Papers.arxiv_2508_12342.tendsto_rescaled_pow_dominant_eigenmode`,
  `Papers.arxiv_2508_12342.tendsto_powerRayleighQuotient`,
  `Papers.arxiv_2508_12342.tendsto_phaseNormalized_pow_dominant_eigenvector`,
  `Papers.arxiv_2508_12342.tendsto_unit_pow_dominant_eigenvector_of_pos`,
  `Papers.arxiv_2508_12342.coord_ne_zero_iff_inner_ne_zero_of_pairwise_ortho`,
  `Papers.arxiv_2508_12342.literalUnsquaredPowerQuotient_diverges_lrThree`,
  `Papers.arxiv_2508_12342.powerRayleighQuotient_subdominant_counterexample_lrThree`:
  power-iteration asymptotics for a unique dominant eigenvalue, orthogonal-eigenbasis equivalence,
  and non-self-adjoint triangular counterexamples.
- `Papers.arxiv_2508_12342.matrixDeflatedIncident`,
  `Papers.arxiv_2508_12342.matrixDeflatedIncident_eq_sub_sum_basisCoordProj`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_matrixDeflatedIncident`,
  `Papers.arxiv_2508_12342.tendsto_lrPartialSum_solSpace_matrixDeflatedIncident`,
  `Papers.arxiv_2508_12342.appendixA_operatorC_deflation_diverges_lrThree`:
  eigenvector-matrix incident-field deflation in data and solution spaces, together with a
  rational $3 \times 3$ counterexample for $C = L^{-1} B$ deflation.
- `Papers.arxiv_2508_12342.vectorShanks_lrPartialSum_of_eq_smul`,
  `Papers.arxiv_2508_12342.scalarShanks_apply_lrPartialSum_of_eq_smul`,
  `Papers.arxiv_2508_12342.tendsto_vectorShanks_lrPartialSum_add_dilating`,
  `Papers.arxiv_2508_12342.tendsto_iteratedVectorShanks_two_lrPartialSum`,
  `Papers.arxiv_2508_12342.span_secondShanksLimVec_lrPartialSum_eq`,
  `Papers.arxiv_2508_12342.joint_lr_scattering_master_witness`:
  Shanks transformations applied directly to `lrPartialSum` and master $3 \times 3$ joint
  non-vacuity witness.

## Source correspondence

- `convergence-new.tex`, Appendix A (lines 908--919):
  `powerRayleighQuotient`, `literalUnsquaredPowerQuotient`,
  `tendsto_rescaled_pow_dominant_eigenmode`, `tendsto_powerRayleighQuotient`,
  `tendsto_phaseNormalized_pow_dominant_eigenvector`,
  `tendsto_unit_pow_dominant_eigenvector_of_pos`,
  `coord_ne_zero_iff_inner_ne_zero_of_pairwise_ortho`,
  `literalUnsquaredPowerQuotient_diverges_lrThree`,
  `powerRayleighQuotient_subdominant_counterexample_lrThree`.
- Appendix A, Equation `\label{modified}` (lines 947--965):
  `matrixDeflatedIncident`, `matrixDeflatedIncident_filter_lt`,
  `matrixDeflatedIncident_eq_sub_sum_basisCoordProj`,
  `tendsto_lrPartialSum_matrixDeflatedIncident`,
  `tendsto_lrPartialSum_matrixDeflatedIncident_add_exact`,
  `tendsto_lrPartialSum_solSpace_matrixDeflatedIncident`,
  `appendixA_operatorC_deflation_diverges_lrThree`.
- Sections 5.2--5.3 (lines 741--823):
  `vectorShanks_lrPartialSum_of_eq_smul`, `vectorShanksRatio_lrPartialSum_of_eq_smul`,
  `vectorShanksMode_lrPartialSum_of_eq_smul`, `scalarShanks_apply_lrPartialSum_of_eq_smul`,
  `tendsto_vectorShanks_lrPartialSum_add_dilating`,
  `tendsto_vectorShanksRatio_lrPartialSum_add_dilating`,
  `tendsto_vectorShanksMode_lrPartialSum_add_dilating`,
  `tendsto_iteratedVectorShanks_two_lrPartialSum`, `span_secondShanksLimVec_lrPartialSum_eq`,
  `secondShanksLimVec_lrPartialSum_ne_smul`, `joint_lr_scattering_master_witness`.

## Formalization Notes

- `arXiv:2508.12342v1`, Appendix A (lines 916--918): The power-method eigenvalue quotient is
  printed as $\langle B^{n+1} u, B^n u \rangle / \|B^n u\| \sim \lambda$ with an unsquared norm in
  the denominator, and the non-degeneracy hypothesis on the initial vector $u$ for a general
  (non-self-adjoint) operator $B$ is written $\langle u, v \rangle \neq 0$ rather than non-vanishing
  of the spectral coordinate of $u$ along $v$. On `(lrThreeL (-5) (-2), lrThreeR)` ($\mu_1 = 5 >
  \mu_2 = 2 > 0$), `literalUnsquaredPowerQuotient_diverges_lrThree` shows that the unsquared
  quotient at $u = (1, 0, 0)^{\mathsf{T}}$ grows as $5^{n+1} \to \infty$, while
  `powerRayleighQuotient_subdominant_counterexample_lrThree` shows that $u = (1, 3, 0)^{\mathsf{T}}$
  satisfies $\langle v_0, u \rangle = 1 \neq 0$ yet has constant squared Rayleigh quotient $2 \neq
  5$ and unit iterates outside $\mathbb{C} v_0$. The repaired statements
  `tendsto_powerRayleighQuotient` and `tendsto_phaseNormalized_pow_dominant_eigenvector` use
  $\|B^n u\|^2$ and $b.\mathrm{coord}_{i_0}(u) \neq 0$.
- `arXiv:2508.12342v1`, Appendix A, Equation `\label{modified}` (lines 948--965): Lines 948--958
  compute the eigenvector matrix $V$ of $C = L^{-1} B$ ($= \pm L^{-1} R L^{-1}$) and remove columns
  of $V$ whose $C$-eigenvalues have modulus exceeding $1$. Because left-multiplying $B$ by $L^{-1}$
  without right-multiplying by $L$ is not a similarity transformation when $L \neq I$, the
  invariant subspaces and eigenvalues of $C$ differ from those of both $B = -R L^{-1}$ and
  $\widetilde{B} = -L^{-1} R$. On `(lrThreeL (-8/5) (-3/5), lrThreeR)`,
  `appendixA_operatorC_deflation_diverges_lrThree` proves that $C$ has simple eigenvalues
  $\pm 18/5, \pm 4/5, 0$ (only index $0$ has modulus $> 1$), yet after removing all $C$-eigenmodes
  with $|\mu_k| > 1$ from column $1$ of $V_C$, the L-R partial sums still diverge at rate
  $(8/5)^n$. The repaired theorems `tendsto_lrPartialSum_matrixDeflatedIncident` and
  `tendsto_lrPartialSum_solSpace_matrixDeflatedIncident` deflate using the eigenvector matrix of
  $-R L^{-1}$ (or $L$-pushed eigenvectors of $-L^{-1} R$).
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Matrix NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2508_12342

/-! ### Parameterized `3 × 3` discretized triangular Left-Right scattering family -/

section TriangularThreeByThree

/-- Parameterized $3 \times 3$ unit lower-triangular left-going discretized scattering matrix with
subdiagonal entries $-\alpha, -\gamma$ and corner entry $\alpha \gamma$. -/
def lrThreeL (α γ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![-α, 1, 0], ![α * γ, -γ, 1]]

/-- Definitional formula for `lrThreeL`. -/
theorem lrThreeL_def (α γ : ℂ) :
    lrThreeL α γ = Matrix.of ![![1, 0, 0], ![-α, 1, 0], ![α * γ, -γ, 1]] := rfl

/-- Superdiagonal $3 \times 3$ strictly upper-triangular right-going scattering matrix. -/
def lrThreeR : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- Definitional formula for `lrThreeR`. -/
theorem lrThreeR_def :
    lrThreeR = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] := rfl

/-- `lrThreeL α γ` is lower triangular for all parameters $\alpha, \gamma \in \mathbb{C}$. -/
theorem isLowerTriangularMat_lrThreeL (α γ : ℂ) :
    IsLowerTriangularMat (lrThreeL α γ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [lrThreeL_def] at hij ⊢

/-- Every diagonal entry of `lrThreeL α γ` equals $1 \neq 0$. -/
theorem diag_ne_zero_lrThreeL (α γ : ℂ) :
    ∀ i : Fin 3, lrThreeL α γ i i ≠ 0 := fun i ↦ by fin_cases i <;> simp [lrThreeL_def]

/-- `lrThreeR` is strictly upper triangular. -/
theorem isStrictUpperTriangularMat_lrThreeR :
    IsStrictUpperTriangularMat lrThreeR := fun i j hji ↦ by
  fin_cases i <;> fin_cases j <;> simp [lrThreeR_def] at hji ⊢

/-- Continuous linear preconditioner equivalence on `EuclideanSpace ℂ (Fin 3)` induced by
`lrThreeL α γ`. -/
def lrThreePrecondEquiv (α γ : ℂ) :
    EuclideanSpace ℂ (Fin 3) ≃L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ) (diag_ne_zero_lrThreeL α γ)

/-- Definitional formula for `lrThreePrecondEquiv`. -/
theorem lrThreePrecondEquiv_def (α γ : ℂ) :
    lrThreePrecondEquiv α γ =
      triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ) (diag_ne_zero_lrThreeL α γ) := rfl

/-- Closed-form inverse of `lrThreeL α γ` as a unit lower-bidiagonal matrix. -/
theorem inv_lrThreeL (α γ : ℂ) :
    (lrThreeL α γ)⁻¹ = Matrix.of ![![1, 0, 0], ![α, 1, 0], ![0, γ, 1]] :=
  Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lrThreeL_def, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- Exact data-space iterating matrix $-(R L^{-1})$ for `(lrThreeL α γ, lrThreeR)`. -/
theorem neg_mul_inv_lrThree (α γ : ℂ) :
    -(lrThreeR * (lrThreeL α γ)⁻¹) =
      Matrix.of ![![-α, -1, 0], ![0, -γ, -1], ![0, 0, 0]] := by
  rw [inv_lrThreeL]; ext i j; fin_cases i <;> fin_cases j <;> simp [lrThreeR_def]

/-- Exact determinant `(lrThreeL α γ + lrThreeR).det = (1 + α) * (1 + γ)`. -/
theorem det_add_lrThree (α γ : ℂ) :
    (lrThreeL α γ + lrThreeR).det = (1 + α) * (1 + γ) := by
  rw [lrThreeL_def, lrThreeR_def, Matrix.det_fin_three]; simp; ring

/-- `lrThreeL α γ + lrThreeR` is invertible (`IsUnit`) iff $\alpha \neq -1$ and $\gamma \neq -1$. -/
theorem isUnit_add_lrThree_iff (α γ : ℂ) :
    IsUnit (lrThreeL α γ + lrThreeR) ↔ α ≠ -1 ∧ γ ≠ -1 := by
  rw [(lrThreeL α γ + lrThreeR).isUnit_iff_isUnit_det, det_add_lrThree, isUnit_iff_ne_zero,
    mul_ne_zero_iff]
  have hiff : ∀ z : ℂ, 1 + z ≠ 0 ↔ z ≠ -1 := fun z ↦
    not_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]; ring⟩
  rw [hiff α, hiff γ]

/-- Unconditional non-self-adjointness of `lrIterOp` on `(lrThreeL α γ, lrThreeR)`. -/
theorem lrIterOp_lrThree_adjoint_ne_self (α γ : ℂ) :
    (lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ)
        (diag_ne_zero_lrThreeL α γ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR)).adjoint ≠
    lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ)
        (diag_ne_zero_lrThreeL α γ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR) := by
  rw [lrIterOp_triangularPrecondEquiv, Matrix.adjoint_toEuclideanCLM]
  intro heq
  have hmat : (-(lrThreeR * (lrThreeL α γ)⁻¹))ᴴ = -(lrThreeR * (lrThreeL α γ)⁻¹) :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)).injective heq
  have h10 := congr_fun (congr_fun hmat 1) 0
  rw [neg_mul_inv_lrThree] at h10
  norm_num [Matrix.conjTranspose_apply] at h10

/-- `lrIterOp` of `(lrThreeL α γ, lrThreeR)` is never self-adjoint (`¬ IsSelfAdjoint`). -/
theorem not_isSelfAdjoint_lrIterOp_lrThree (α γ : ℂ) :
    ¬ IsSelfAdjoint
      (lrIterOp (triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ)
          (diag_ne_zero_lrThreeL α γ))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR)) := fun hSA ↦
  lrIterOp_lrThree_adjoint_ne_self α γ hSA.adjoint_eq

/-- Explicit non-orthogonal eigenbasis of `lrIterOp` on `EuclideanSpace ℂ (Fin 3)` for
`(lrThreeL (-μ₁) (-μ₂), lrThreeR)` with distinct nonzero eigenvalues $\mu_1, \mu_2$ and $0$:
$v_0 = (1, 0, 0)^{\mathsf{T}}$, $v_1 = (1, \mu_1 - \mu_2, 0)^{\mathsf{T}}$, and
$v_2 = (1, \mu_1, \mu_1 \mu_2)^{\mathsf{T}}$. -/
def lrThreeEigenbasis {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Module.Basis.mk
    (v := ![!₂[(1 : ℂ), 0, 0], !₂[(1 : ℂ), μ₁ - μ₂, 0], !₂[(1 : ℂ), μ₁, μ₁ * μ₂]])
    (by
      have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h₁₂
      have hmul : μ₁ * μ₂ ≠ 0 := mul_ne_zero h₁ h₂
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have hc2 : g 2 * (μ₁ * μ₂) = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply] using
          congr_arg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 2) hg
      have hg2 : g 2 = 0 := (mul_eq_zero.mp hc2).resolve_right hmul
      have hc1 : g 1 * (μ₁ - μ₂) = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, hg2] using
          congr_arg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 1) hg
      have hg1 : g 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hsub
      have hc0 : g 0 = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, hg1, hg2] using
          congr_arg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) hg
      intro i; fin_cases i
      · exact hc0
      · exact hg1
      · exact hg2)
    (by
      have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h₁₂
      have hmul : μ₁ * μ₂ ≠ 0 := mul_ne_zero h₁ h₂
      intro x _
      let vec : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
        ![!₂[(1 : ℂ), 0, 0], !₂[(1 : ℂ), μ₁ - μ₂, 0], !₂[(1 : ℂ), μ₁, μ₁ * μ₂]]
      let c₂ : ℂ := x 2 / (μ₁ * μ₂)
      let c₁ : ℂ := (x 1 - c₂ * μ₁) / (μ₁ - μ₂)
      let c₀ : ℂ := x 0 - c₁ - c₂
      have hx : x = c₀ • vec 0 + c₁ • vec 1 + c₂ • vec 2 := by
        ext i; fin_cases i
        · simp [vec, c₀, PiLp.add_apply, PiLp.smul_apply]; ring
        · simp only [Fin.mk_one, vec, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, mul_zero, zero_add, c₁]
          rw [div_mul_cancel₀ _ hsub, sub_add_cancel]
        · simp [vec, c₂, PiLp.add_apply, PiLp.smul_apply, div_mul_cancel₀ _ hmul]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

/-- Evaluation of `lrThreeEigenbasis` on `i : Fin 3`. -/
theorem lrThreeEigenbasis_apply {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0)
    (i : Fin 3) :
    lrThreeEigenbasis h₁₂ h₁ h₂ i =
      ![!₂[(1 : ℂ), 0, 0], !₂[(1 : ℂ), μ₁ - μ₂, 0], !₂[(1 : ℂ), μ₁, μ₁ * μ₂]] i :=
  Module.Basis.mk_apply _ _ i

/-- First eigenvector $v_0 = (1, 0, 0)^{\mathsf{T}}$ of `lrThreeEigenbasis`. -/
@[simp, grind =]
theorem lrThreeEigenbasis_zero {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    lrThreeEigenbasis h₁₂ h₁ h₂ 0 = !₂[(1 : ℂ), 0, 0] := by rw [lrThreeEigenbasis_apply]; rfl

/-- Second eigenvector $v_1 = (1, \mu_1 - \mu_2, 0)^{\mathsf{T}}$ of `lrThreeEigenbasis`. -/
@[simp, grind =]
theorem lrThreeEigenbasis_one {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    lrThreeEigenbasis h₁₂ h₁ h₂ 1 = !₂[(1 : ℂ), μ₁ - μ₂, 0] := by rw [lrThreeEigenbasis_apply]; rfl

/-- Third eigenvector $v_2 = (1, \mu_1, \mu_1 \mu_2)^{\mathsf{T}}$ of `lrThreeEigenbasis`. -/
@[simp, grind =]
theorem lrThreeEigenbasis_two {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) :
    lrThreeEigenbasis h₁₂ h₁ h₂ 2 = !₂[(1 : ℂ), μ₁, μ₁ * μ₂] := by rw [lrThreeEigenbasis_apply]; rfl

/-- Non-orthogonality $\langle v_0, v_1 \rangle_{\mathbb{C}} = 1 \neq 0$ in `lrThreeEigenbasis`. -/
theorem inner_lrThreeEigenbasis_zero_one {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0)
    (h₂ : μ₂ ≠ 0) :
    ⟪lrThreeEigenbasis h₁₂ h₁ h₂ 0, lrThreeEigenbasis h₁₂ h₁ h₂ 1⟫_ℂ = 1 := by
  rw [lrThreeEigenbasis_zero, lrThreeEigenbasis_one]
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- Eigenvalue equations $B b_i = \mu_i b_i$ for `lrThreeEigenbasis` on
`(lrThreeL (-μ₁) (-μ₂), lrThreeR)` with eigenvalues $(\mu_1, \mu_2, 0)$. -/
theorem lrIterOp_lrThreeEigenbasis_eq_smul {μ₁ μ₂ : ℂ} (h₁₂ : μ₁ ≠ μ₂) (h₁ : μ₁ ≠ 0)
    (h₂ : μ₂ ≠ 0) (i : Fin 3) :
    lrIterOp
      (triangularPrecondEquiv (isLowerTriangularMat_lrThreeL (-μ₁) (-μ₂))
        (diag_ne_zero_lrThreeL (-μ₁) (-μ₂)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR) (lrThreeEigenbasis h₁₂ h₁ h₂ i) =
      (![μ₁, μ₂, 0] i) • lrThreeEigenbasis h₁₂ h₁ h₂ i := by
  rw [lrIterOp_triangularPrecondEquiv, neg_mul_inv_lrThree]
  ext j
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- Eigenvalue equations for `lrThreeL α γ` parameterized directly by $(\alpha, \gamma)$ with
$\mu_1 = -\alpha$ and $\mu_2 = -\gamma$. -/
theorem lrIterOp_lrThree_eq_smul {α γ : ℂ} (h₁₂ : -α ≠ -γ) (h₁ : -α ≠ 0) (h₂ : -γ ≠ 0)
    (i : Fin 3) :
    lrIterOp
      (triangularPrecondEquiv (isLowerTriangularMat_lrThreeL α γ)
        (diag_ne_zero_lrThreeL α γ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR) (lrThreeEigenbasis h₁₂ h₁ h₂ i) =
      (![-α, -γ, 0] i) • lrThreeEigenbasis h₁₂ h₁ h₂ i := by
  have hEqL : lrThreeL α γ = lrThreeL (-(-α)) (-(-γ)) := by rw [neg_neg, neg_neg]
  rw [lrIterOp_triangularPrecondEquiv, hEqL, ← lrIterOp_triangularPrecondEquiv]
  exact lrIterOp_lrThreeEigenbasis_eq_smul h₁₂ h₁ h₂ i

end TriangularThreeByThree

/-! ### Power iteration for a unique dominant eigenvalue and non-self-adjoint counterexamples -/

section PowerIteration

private lemma tendsto_sum_finset {ι α E' : Type*} [NormedAddCommGroup E'] {l : Filter α}
    (s : Finset ι) {f : ι → α → E'} {g : ι → E'}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section GeneralPowerMethod

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Rayleigh quotient $\langle B^n u, B^{n+1} u \rangle_{\mathbb{K}} / \|B^n u\|^2$ of consecutive
power iterates of $B : E \to_L E$ starting at $u \in E$.

Because Mathlib's `inner 𝕜 x y` is conjugate-linear in `x` and linear in `y`, placing `(B ^ n) u`
in the first slot and `(B ^ (n + 1)) u` in the second slot matches the first-slot-linear notation
$\langle B^{n+1} u, B^n u \rangle / \|B^n u\|^2$ so that $B^{n+1} u \approx \mu B^n u$ yields
$\mu$ rather than $\overline{\mu}$. -/
def powerRayleighQuotient (B : E →L[𝕜] E) (u : E) (n : ℕ) : 𝕜 :=
  ⟪(B ^ n) u, (B ^ (n + 1)) u⟫_𝕜 / ((‖(B ^ n) u‖ : 𝕜) ^ 2)

/-- Definitional formula for `powerRayleighQuotient`. -/
theorem powerRayleighQuotient_def (B : E →L[𝕜] E) (u : E) (n : ℕ) :
    powerRayleighQuotient B u n =
      ⟪(B ^ n) u, (B ^ (n + 1)) u⟫_𝕜 / ((‖(B ^ n) u‖ : 𝕜) ^ 2) := rfl

/-- Literal unsquared power quotient $\langle B^n u, B^{n+1} u \rangle_{\mathbb{K}} / \|B^n u\|$
with a single power of $\|B^n u\|$ in the denominator. -/
def literalUnsquaredPowerQuotient (B : E →L[𝕜] E) (u : E) (n : ℕ) : 𝕜 :=
  ⟪(B ^ n) u, (B ^ (n + 1)) u⟫_𝕜 / (‖(B ^ n) u‖ : 𝕜)

/-- Definitional formula for `literalUnsquaredPowerQuotient`. -/
theorem literalUnsquaredPowerQuotient_def (B : E →L[𝕜] E) (u : E) (n : ℕ) :
    literalUnsquaredPowerQuotient B u n =
      ⟪(B ^ n) u, (B ^ (n + 1)) u⟫_𝕜 / (‖(B ^ n) u‖ : 𝕜) := rfl

/-- Exact relation `literalUnsquaredPowerQuotient B u n = powerRayleighQuotient B u n * ‖(B ^ n) u‖`
exhibiting the uncancelled norm factor. -/
theorem literalUnsquaredPowerQuotient_eq_mul_norm (B : E →L[𝕜] E) (u : E) (n : ℕ) :
    literalUnsquaredPowerQuotient B u n =
      powerRayleighQuotient B u n * (‖(B ^ n) u‖ : 𝕜) := by
  by_cases h0 : ‖(B ^ n) u‖ = 0
  · simp [literalUnsquaredPowerQuotient_def, powerRayleighQuotient_def, h0]
  · have hK : (‖(B ^ n) u‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr h0
    rw [literalUnsquaredPowerQuotient_def, powerRayleighQuotient_def, sq, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hK]

/-- For any pairwise orthogonal basis `b`, $\langle b_{i_0}, u \rangle =
b.\mathrm{coord}_{i_0}(u) \cdot \|b_{i_0}\|^2$. -/
theorem inner_basis_eq_coord_mul_norm_sq {b : Module.Basis ι 𝕜 E}
    (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_𝕜 = 0) (i₀ : ι) (u : E) :
    ⟪b i₀, u⟫_𝕜 = b.coord i₀ u * ((‖b i₀‖ : 𝕜) ^ 2) := by
  classical
  have hrepr : ∑ j ∈ (b.repr u).support, (b.repr u j) • b j = u := b.linearCombination_repr u
  conv_lhs => rw [← hrepr]
  rw [inner_sum]
  have hsingle : ∑ j ∈ (b.repr u).support, ⟪b i₀, (b.repr u j) • b j⟫_𝕜 =
      ⟪b i₀, (b.repr u i₀) • b i₀⟫_𝕜 :=
    Finset.sum_eq_single i₀
      (fun j _ hji ↦ by rw [inner_smul_right, horth hji.symm, mul_zero])
      (fun hni ↦ by rw [Finsupp.notMem_support_iff.mp hni, zero_smul, inner_zero_right])
  rw [hsingle, inner_smul_right, inner_self_eq_norm_sq_to_K, b.coord_apply]

/-- **Orthogonal-eigenbasis non-degeneracy bridge**: when an eigenbasis `b` is pairwise orthogonal,
`b.coord i₀ u ≠ 0` is equivalent to `⟪b i₀, u⟫_𝕜 ≠ 0`. -/
theorem coord_ne_zero_iff_inner_ne_zero_of_pairwise_ortho {b : Module.Basis ι 𝕜 E}
    (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_𝕜 = 0) (i₀ : ι) (u : E) :
    b.coord i₀ u ≠ 0 ↔ ⟪b i₀, u⟫_𝕜 ≠ 0 := by
  have hnorm_ne : ((‖b i₀‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (b.ne_zero i₀)))
  rw [inner_basis_eq_coord_mul_norm_sq horth i₀ u]
  exact ⟨fun hc ↦ mul_ne_zero hc hnorm_ne, fun hmul hc ↦ hmul (by rw [hc, zero_mul])⟩

variable [FiniteDimensional 𝕜 E]

/-- Spectral expansion `(B ^ n) u = ∑ i, (μ i ^ n) • basisCoordProj b i u` of the $n$-th iterate of
any continuous linear operator $B$ admitting a finite eigenbasis `b` with eigenvalues `μ`. -/
theorem pow_apply_eq_sum_basisCoordProj [Fintype ι] {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, B (b i) = μ i • b i) (n : ℕ) (u : E) :
    (B ^ n) u = ∑ i : ι, (μ i ^ n) • basisCoordProj b i u := by
  have hu : u = ∑ i : ι, basisCoordProj b i u := by
    have hid := DFunLike.congr_fun (sum_basisCoordProj_eq_id b) u
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] at hid
    exact hid.symm
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisCoordProj_apply, map_smul, continuousLinearMap_pow_apply_of_eq_smul (heig i) n,
    smul_comm]

/-- **Rescaled power-iterate convergence**: if $B$ has eigenbasis $b$ with eigenvalues $\mu$ and
unique strictly dominant index $i_0$ ($\|\mu_j\| < \|\mu_{i_0}\|$ for $j \neq i_0$,
$0 < \|\mu_{i_0}\|$), then $(\mu_{i_0}^{-1})^n B^n u \to P_{i_0} u$ for every $u \in E$. -/
theorem tendsto_rescaled_pow_dominant_eigenmode {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, B (b i) = μ i • b i) {i₀ : ι}
    (hdom : ∀ j : ι, j ≠ i₀ → ‖μ j‖ < ‖μ i₀‖) (hpos : 0 < ‖μ i₀‖) (u : E) :
    Tendsto (fun n : ℕ ↦ ((μ i₀)⁻¹ ^ n) • (B ^ n) u) atTop (𝓝 (basisCoordProj b i₀ u)) := by
  classical
  let _ : Finite ι := b.linearIndependent.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  have hμ₀ : μ i₀ ≠ 0 := norm_pos_iff.mp hpos
  have hdecomp : ∀ n : ℕ, ((μ i₀)⁻¹ ^ n) • (B ^ n) u =
      basisCoordProj b i₀ u +
        ∑ j ∈ Finset.univ.erase i₀, ((μ j / μ i₀) ^ n) • basisCoordProj b j u := fun n ↦ by
    rw [pow_apply_eq_sum_basisCoordProj heig n u, Finset.smul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hμ₀, one_pow, one_smul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, div_eq_mul_inv, mul_pow, mul_comm]
  simp_rw [hdecomp]
  have htail : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.univ.erase i₀, ((μ j / μ i₀) ^ n) • basisCoordProj b j u)
      atTop (𝓝 0) := by
    have hsum := tendsto_sum_finset (Finset.univ.erase i₀)
      (g := fun _ ↦ (0 : E)) fun j hj ↦ by
        have hlt : ‖μ j / μ i₀‖ < 1 := by
          rw [norm_div]; exact (div_lt_one hpos).mpr (hdom j (Finset.ne_of_mem_erase hj))
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).smul_const
          (basisCoordProj b j u)
    simpa using hsum
  simpa using tendsto_const_nhds.add htail

/-- **Power-method Rayleigh-quotient convergence**: under a unique strictly dominant eigenvalue
$\mu_{i_0}$ ($0 < \|\mu_{i_0}\|$) and `b.coord i₀ u ≠ 0`, `powerRayleighQuotient B u` converges to
$\mu_{i_0}$. -/
theorem tendsto_powerRayleighQuotient {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E} {μ : ι → 𝕜}
    (heig : ∀ i : ι, B (b i) = μ i • b i) {i₀ : ι}
    (hdom : ∀ j : ι, j ≠ i₀ → ‖μ j‖ < ‖μ i₀‖) (hpos : 0 < ‖μ i₀‖) {u : E}
    (hcoord : b.coord i₀ u ≠ 0) :
    Tendsto (powerRayleighQuotient B u) atTop (𝓝 (μ i₀)) := by
  have hμ₀ : μ i₀ ≠ 0 := norm_pos_iff.mp hpos
  let Z : ℕ → E := fun n ↦ ((μ i₀)⁻¹ ^ n) • (B ^ n) u
  let w : E := basisCoordProj b i₀ u
  have hw_ne : w ≠ 0 := by
    rw [show w = (b.coord i₀ u) • b i₀ from basisCoordProj_apply b i₀ u]
    exact smul_ne_zero hcoord (b.ne_zero i₀)
  have hw_norm_sq : ((‖w‖ : 𝕜) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne))
  have hZ : Tendsto Z atTop (𝓝 w) := tendsto_rescaled_pow_dominant_eigenmode heig hdom hpos u
  have hZ1 : Tendsto (fun n ↦ μ i₀ • Z (n + 1)) atTop (𝓝 (μ i₀ • w)) :=
    (hZ.comp (tendsto_add_atTop_nat 1)).const_smul (μ i₀)
  have hden : Tendsto (fun n ↦ ((‖Z n‖ : 𝕜) ^ 2)) atTop (𝓝 ((‖w‖ : 𝕜) ^ 2)) :=
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto ‖w‖ |>.comp hZ.norm).pow 2
  have hquot := (hZ.inner hZ1).div hden hw_norm_sq
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_div_cancel_right₀ (μ i₀) hw_norm_sq]
    at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hBn : (B ^ n) u = (μ i₀ ^ n) • Z n := by
    dsimp only [Z]; rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hμ₀, one_pow, one_smul]
  have hBn1 : (B ^ (n + 1)) u = (μ i₀ ^ n) • (μ i₀ • Z (n + 1)) := by
    dsimp only [Z]
    rw [smul_smul, ← pow_succ, smul_smul, ← mul_pow, mul_inv_cancel₀ hμ₀, one_pow, one_smul]
  rw [powerRayleighQuotient_def, hBn, hBn1, vectorShanksRatio_scale_cancel (pow_ne_zero n hμ₀)]

/-- **Phase-normalized power-iterate eigenvector convergence**: under a unique strictly dominant
eigenvalue $\mu_{i_0}$ ($0 < \|\mu_{i_0}\|$) and `b.coord i₀ u ≠ 0`, the phase-compensated unit
iterates converge to $(\|b_{i_0}\|)^{-1} b_{i_0}$. -/
theorem tendsto_phaseNormalized_pow_dominant_eigenvector {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, B (b i) = μ i • b i) {i₀ : ι}
    (hdom : ∀ j : ι, j ≠ i₀ → ‖μ j‖ < ‖μ i₀‖) (hpos : 0 < ‖μ i₀‖) {u : E}
    (hcoord : b.coord i₀ u ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        ((‖b.coord i₀ u‖ : 𝕜) / b.coord i₀ u) •
          ((((‖μ i₀‖ : 𝕜) / μ i₀) ^ n) • ((‖(B ^ n) u‖ : 𝕜)⁻¹ • (B ^ n) u)))
      atTop (𝓝 ((‖b i₀‖ : 𝕜)⁻¹ • b i₀)) := by
  have hμ₀ : μ i₀ ≠ 0 := norm_pos_iff.mp hpos
  have hμ₀_norm_K : (‖μ i₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
  have hc_norm_K : (‖b.coord i₀ u‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcoord)
  let Z : ℕ → E := fun n ↦ ((μ i₀)⁻¹ ^ n) • (B ^ n) u
  let w : E := basisCoordProj b i₀ u
  have hw_eq : w = (b.coord i₀ u) • b i₀ := basisCoordProj_apply b i₀ u
  have hw_ne : w ≠ 0 := by rw [hw_eq]; exact smul_ne_zero hcoord (b.ne_zero i₀)
  have hw_norm_K : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
  have hZ : Tendsto Z atTop (𝓝 w) := tendsto_rescaled_pow_dominant_eigenmode heig hdom hpos u
  have hZ_norm_K : Tendsto (fun n : ℕ ↦ (‖Z n‖ : 𝕜)) atTop (𝓝 (‖w‖ : 𝕜)) :=
    (RCLike.continuous_ofReal (K := 𝕜)).tendsto ‖w‖ |>.comp hZ.norm
  have hunitZ : Tendsto (fun n : ℕ ↦ (‖Z n‖ : 𝕜)⁻¹ • Z n) atTop (𝓝 ((‖w‖ : 𝕜)⁻¹ • w)) :=
    (hZ_norm_K.inv₀ hw_norm_K).smul hZ
  have hlim_eq : ((‖b.coord i₀ u‖ : 𝕜) / b.coord i₀ u) • ((‖w‖ : 𝕜)⁻¹ • w) =
      (‖b i₀‖ : 𝕜)⁻¹ • b i₀ := by
    rw [hw_eq, norm_smul, RCLike.ofReal_mul, mul_inv, smul_smul, smul_smul]
    congr 1; field_simp [hcoord, hc_norm_K]
  have hterm_eq : ∀ n : ℕ,
      ((((‖μ i₀‖ : 𝕜) / μ i₀) ^ n) • ((‖(B ^ n) u‖ : 𝕜)⁻¹ • (B ^ n) u)) =
        (‖Z n‖ : 𝕜)⁻¹ • Z n := fun n ↦ by
    have hBn : (B ^ n) u = (μ i₀ ^ n) • Z n := by
      dsimp only [Z]; rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hμ₀, one_pow, one_smul]
    rw [hBn, norm_smul, norm_pow, RCLike.ofReal_mul, RCLike.ofReal_pow, mul_inv, smul_smul,
      smul_smul]
    congr 1
    have hp1 : μ i₀ ^ n ≠ 0 := pow_ne_zero n hμ₀
    have hp2 : (‖μ i₀‖ : 𝕜) ^ n ≠ 0 := pow_ne_zero n hμ₀_norm_K
    rw [div_pow]; field_simp [hp1, hp2]
  have hmain := hunitZ.const_smul ((‖b.coord i₀ u‖ : 𝕜) / b.coord i₀ u)
  rw [hlim_eq] at hmain
  exact hmain.congr fun n ↦ by rw [hterm_eq n]

/-- **Unphased unit-iterate convergence**: when $\mu_{i_0} = r > 0$ and
$b.\mathrm{coord}_{i_0}(u) = c > 0$ are positive reals, the normalized iterates
$(\|B^n u\|)^{-1} B^n u$ converge directly to $(\|b_{i_0}\|)^{-1} b_{i_0}$. -/
theorem tendsto_unit_pow_dominant_eigenvector_of_pos {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, B (b i) = μ i • b i) {i₀ : ι}
    (hdom : ∀ j : ι, j ≠ i₀ → ‖μ j‖ < ‖μ i₀‖) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hμ₀ : μ i₀ = (r : 𝕜)) {u : E} (hcu : b.coord i₀ u = (c : 𝕜)) :
    Tendsto (fun n : ℕ ↦ (‖(B ^ n) u‖ : 𝕜)⁻¹ • (B ^ n) u) atTop
      (𝓝 ((‖b i₀‖ : 𝕜)⁻¹ • b i₀)) := by
  have hnorm_r : ‖μ i₀‖ = r := by rw [hμ₀, RCLike.norm_ofReal, abs_of_pos hr]
  have hnorm_c : ‖b.coord i₀ u‖ = c := by rw [hcu, RCLike.norm_ofReal, abs_of_pos hc]
  have hpos : 0 < ‖μ i₀‖ := by rwa [hnorm_r]
  have hcoord : b.coord i₀ u ≠ 0 := by rw [hcu]; exact RCLike.ofReal_ne_zero.mpr hc.ne'
  have hrK : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have hcK : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
  refine (tendsto_phaseNormalized_pow_dominant_eigenvector heig hdom hpos hcoord).congr fun n ↦ ?_
  rw [hnorm_r, hμ₀, div_self hrK, one_pow, one_smul, hnorm_c, hcu, div_self hcK, one_smul]

/-- Self-adjoint/orthogonal-eigenbasis power-method corollary: when `b` is a pairwise orthogonal
eigenbasis of $B$ and $\langle b_{i_0}, u \rangle \neq 0$, `powerRayleighQuotient B u` converges to
$\mu_{i_0}$. -/
theorem tendsto_powerRayleighQuotient_of_pairwise_ortho {B : E →L[𝕜] E} {b : Module.Basis ι 𝕜 E}
    {μ : ι → 𝕜} (heig : ∀ i : ι, B (b i) = μ i • b i)
    (horth : Pairwise fun i j ↦ ⟪b i, b j⟫_𝕜 = 0) {i₀ : ι}
    (hdom : ∀ j : ι, j ≠ i₀ → ‖μ j‖ < ‖μ i₀‖) (hpos : 0 < ‖μ i₀‖) {u : E}
    (hinner : ⟪b i₀, u⟫_𝕜 ≠ 0) :
    Tendsto (powerRayleighQuotient B u) atTop (𝓝 (μ i₀)) :=
  tendsto_powerRayleighQuotient heig hdom hpos
    ((coord_ne_zero_iff_inner_ne_zero_of_pairwise_ortho horth i₀ u).mpr hinner)

end GeneralPowerMethod

section PowerMethodCounterexamples

private theorem lrThree_five_two_props :
    IsUnit (lrThreeL (-5) (-2) + lrThreeR) ∧
      Function.Injective (![(5 : ℂ), 2, 0] : Fin 3 → ℂ) ∧
      ∀ j : Fin 3, j ≠ 0 → ‖(![(5 : ℂ), 2, 0] : Fin 3 → ℂ) j‖ <
        ‖(![(5 : ℂ), 2, 0] : Fin 3 → ℂ) 0‖ := by
  refine ⟨(isUnit_add_lrThree_iff (-5) (-2)).mpr ⟨by norm_num, by norm_num⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢, fun j hj ↦ ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · norm_num
  · simp

/-- Counterexample on `(lrThreeL (-5) (-2), lrThreeR)` ($\mu_1 = 5 > \mu_2 = 2 > 0$): at
$u = (1, 0, 0)^{\mathsf{T}}$ ($\langle v_0, u \rangle = 1 \neq 0$),
`literalUnsquaredPowerQuotient B u n = 5 ^ (n + 1)` diverges in norm to $+\infty$ rather than
converging to $5$, whereas `powerRayleighQuotient B u n = 5` for every $n \in \mathbb{N}$. -/
theorem literalUnsquaredPowerQuotient_diverges_lrThree :
    let L := lrThreeL (-5) (-2)
    let B := lrIterOp (lrThreePrecondEquiv (-5) (-2)) (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR)
    let b := lrThreeEigenbasis (μ₁ := 5) (μ₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    let μ : Fin 3 → ℂ := ![5, 2, 0]
    let u : EuclideanSpace ℂ (Fin 3) := !₂[(1 : ℂ), 0, 0]
    IsLowerTriangularMat L ∧ (∀ i : Fin 3, L i i ≠ 0) ∧ IsStrictUpperTriangularMat lrThreeR ∧
      IsUnit (L + lrThreeR) ∧ B.adjoint ≠ B ∧ Function.Injective μ ∧
      (∀ i : Fin 3, B (b i) = μ i • b i) ∧ (∀ j : Fin 3, j ≠ 0 → ‖μ j‖ < ‖μ 0‖) ∧
      ⟪b 0, u⟫_ℂ = 1 ∧ (∀ n : ℕ, powerRayleighQuotient B u n = 5) ∧
      (∀ n : ℕ, literalUnsquaredPowerQuotient B u n = (5 : ℂ) ^ (n + 1)) ∧
      Tendsto (fun n : ℕ ↦ ‖literalUnsquaredPowerQuotient B u n‖) atTop atTop ∧
      ¬ Tendsto (literalUnsquaredPowerQuotient B u) atTop (𝓝 (5 : ℂ)) := by
  intro L B b μ u
  obtain ⟨hunit, hinj, hdom⟩ := lrThree_five_two_props
  have heig : ∀ i : Fin 3, B (b i) = μ i • b i :=
    lrIterOp_lrThreeEigenbasis_eq_smul (by norm_num) (by norm_num) (by norm_num)
  have hb0 : b 0 = u := lrThreeEigenbasis_zero _ _ _
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [u]
    nlinarith [norm_nonneg u]
  have hinner : ⟪b 0, u⟫_ℂ = 1 := by rw [hb0, inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  have hBu : B u = (5 : ℂ) • u := by simpa [hb0, μ] using heig 0
  have hpow : ∀ n : ℕ, (B ^ n) u = ((5 : ℂ) ^ n) • u :=
    continuousLinearMap_pow_apply_of_eq_smul hBu
  have hray : ∀ n : ℕ, powerRayleighQuotient B u n = 5 := fun n ↦ by
    have h5n : (5 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [powerRayleighQuotient_def, hpow n, hpow (n + 1), pow_succ', mul_comm (5 : ℂ), mul_smul,
      vectorShanksRatio_scale_cancel h5n, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    norm_num
  have hlit : ∀ n : ℕ, literalUnsquaredPowerQuotient B u n = (5 : ℂ) ^ (n + 1) := fun n ↦ by
    rw [literalUnsquaredPowerQuotient_eq_mul_norm, hray n, hpow n, norm_smul, Complex.norm_pow,
      Complex.norm_ofNat, hu_norm, mul_one]
    push_cast; rw [← pow_succ']
  have hdiv : Tendsto (fun n : ℕ ↦ ‖literalUnsquaredPowerQuotient B u n‖) atTop atTop := by
    have hnorm_eq : (fun n : ℕ ↦ ‖literalUnsquaredPowerQuotient B u n‖) =
        fun n : ℕ ↦ (5 : ℝ) ^ (n + 1) := by
      ext n; rw [hlit n, Complex.norm_pow, Complex.norm_ofNat]
    rw [hnorm_eq]
    exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hnot : ¬ Tendsto (literalUnsquaredPowerQuotient B u) atTop (𝓝 (5 : ℂ)) := fun hc ↦
    not_tendsto_nhds_of_tendsto_atTop hdiv ‖(5 : ℂ)‖ hc.norm
  exact ⟨isLowerTriangularMat_lrThreeL (-5) (-2), diag_ne_zero_lrThreeL (-5) (-2),
    isStrictUpperTriangularMat_lrThreeR, hunit, lrIterOp_lrThree_adjoint_ne_self (-5) (-2),
    hinj, heig, hdom, hinner, hray, hlit, hdiv, hnot⟩

/-- Counterexample on `(lrThreeL (-5) (-2), lrThreeR)` ($\mu_1 = 5 > \mu_2 = 2 > 0$): the
subdominant eigenvector $u = (1, 3, 0)^{\mathsf{T}}$ satisfies $\langle v_0, u \rangle = 1 \neq 0$
against $v_0 = (1, 0, 0)^{\mathsf{T}}$, yet `powerRayleighQuotient B u n = 2` for all $n \in
\mathbb{N}$ (never converging to $5$) and $\|B^n u\|^{-1} B^n u$ never lies in or converges toward
$\mathbb{C} v_0$. -/
theorem powerRayleighQuotient_subdominant_counterexample_lrThree :
    let L := lrThreeL (-5) (-2)
    let B := lrIterOp (lrThreePrecondEquiv (-5) (-2)) (Matrix.toEuclideanCLM (𝕜 := ℂ) lrThreeR)
    let b := lrThreeEigenbasis (μ₁ := 5) (μ₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    let μ : Fin 3 → ℂ := ![5, 2, 0]
    let u : EuclideanSpace ℂ (Fin 3) := !₂[(1 : ℂ), 3, 0]
    IsLowerTriangularMat L ∧ (∀ i : Fin 3, L i i ≠ 0) ∧ IsStrictUpperTriangularMat lrThreeR ∧
      IsUnit (L + lrThreeR) ∧ B.adjoint ≠ B ∧ Function.Injective μ ∧
      (∀ i : Fin 3, B (b i) = μ i • b i) ∧ (∀ j : Fin 3, j ≠ 0 → ‖μ j‖ < ‖μ 0‖) ∧
      ⟪b 0, u⟫_ℂ ≠ 0 ∧ b.coord 0 u = 0 ∧ (∀ n : ℕ, powerRayleighQuotient B u n = 2) ∧
      ¬ Tendsto (powerRayleighQuotient B u) atTop (𝓝 (5 : ℂ)) ∧
      (∀ n : ℕ, (‖(B ^ n) u‖⁻¹ : ℝ) • (B ^ n) u ∉ (ℂ ∙ b 0)) ∧
      ∀ w ∈ (ℂ ∙ b 0), ¬ Tendsto (fun n : ℕ ↦ (‖(B ^ n) u‖⁻¹ : ℝ) • (B ^ n) u) atTop (𝓝 w) := by
  intro L B b μ u
  obtain ⟨hunit, hinj, hdom⟩ := lrThree_five_two_props
  have heig : ∀ i : Fin 3, B (b i) = μ i • b i :=
    lrIterOp_lrThreeEigenbasis_eq_smul (by norm_num) (by norm_num) (by norm_num)
  have hb1 : b 1 = u := by rw [lrThreeEigenbasis_one]; ext i; fin_cases i <;> norm_num [u]
  have hinner : ⟪b 0, u⟫_ℂ ≠ 0 := by rw [← hb1, inner_lrThreeEigenbasis_zero_one]; exact one_ne_zero
  have hcoord0 : b.coord 0 u = 0 := by
    rw [← hb1, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by decide)]
  have hu_ne : u ≠ 0 := by rw [← hb1]; exact b.ne_zero 1
  have hu_norm_ne : ((‖u‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne))
  have hBu : B u = (2 : ℂ) • u := by simpa [hb1, μ] using heig 1
  have hpow : ∀ n : ℕ, (B ^ n) u = ((2 : ℂ) ^ n) • u :=
    continuousLinearMap_pow_apply_of_eq_smul hBu
  have hray : ∀ n : ℕ, powerRayleighQuotient B u n = 2 := fun n ↦ by
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [powerRayleighQuotient_def, hpow n, hpow (n + 1), pow_succ', mul_comm (2 : ℂ), mul_smul,
      vectorShanksRatio_scale_cancel h2n, inner_smul_right, inner_self_eq_norm_sq_to_K]
    exact mul_div_cancel_right₀ (2 : ℂ) hu_norm_ne
  have hnot5 : ¬ Tendsto (powerRayleighQuotient B u) atTop (𝓝 (5 : ℂ)) := by
    intro hc
    have hc' : Tendsto (fun _ : ℕ ↦ (2 : ℂ)) atTop (𝓝 (5 : ℂ)) := hc.congr hray
    have heq : (2 : ℂ) = 5 := tendsto_nhds_unique tendsto_const_nhds hc'
    norm_num at heq
  have hunit_const : ∀ n : ℕ, (‖(B ^ n) u‖⁻¹ : ℝ) • (B ^ n) u = (‖u‖⁻¹ : ℝ) • u := fun n ↦ by
    rw [hpow n, norm_smul, Complex.norm_pow, Complex.norm_ofNat, mul_inv,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; rw [smul_smul]; congr 1
    have h2K : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2K]
  have hnot_mem : (‖u‖⁻¹ : ℝ) • u ∉ (ℂ ∙ b 0) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc1 := congr_arg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 1) hc
    rw [lrThreeEigenbasis_zero] at hc1
    simp only [PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
      RCLike.real_smul_eq_coe_smul (K := ℂ), u] at hc1
    have hinv_ne : ((‖u‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hu_ne))
    exact mul_ne_zero hinv_ne (by norm_num : (3 : ℂ) ≠ 0) hc1.symm
  have hnot_span : ∀ n : ℕ, (‖(B ^ n) u‖⁻¹ : ℝ) • (B ^ n) u ∉ (ℂ ∙ b 0) := fun n ↦ by
    rw [hunit_const n]; exact hnot_mem
  have hnot_lim : ∀ w ∈ (ℂ ∙ b 0),
      ¬ Tendsto (fun n : ℕ ↦ (‖(B ^ n) u‖⁻¹ : ℝ) • (B ^ n) u) atTop (𝓝 w) :=
    fun w hw hc ↦ by
      have hc' : Tendsto (fun _ : ℕ ↦ (‖u‖⁻¹ : ℝ) • u) atTop (𝓝 w) := hc.congr hunit_const
      exact hnot_mem (tendsto_nhds_unique tendsto_const_nhds hc' ▸ hw)
  exact ⟨isLowerTriangularMat_lrThreeL (-5) (-2), diag_ne_zero_lrThreeL (-5) (-2),
    isStrictUpperTriangularMat_lrThreeR, hunit, lrIterOp_lrThree_adjoint_ne_self (-5) (-2),
    hinj, heig, hdom, hinner, hcoord0, hray, hnot5, hnot_span, hnot_lim⟩

end PowerMethodCounterexamples

end PowerIteration

/-! ### Eigenvector-matrix incident-field deflation and `C = L⁻¹ B` counterexample -/

section MatrixDeflation

private lemma euclidean_sum_apply {N : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin N ↦ ℂ) i) f s

section RepairedMatrixDeflation

/-- Modified incident field obtained by expanding $\psi_{\mathrm{inc}}$ in the columns of an
eigenvector matrix $V$ via $\psi' = V^{-1} \psi_{\mathrm{inc}}$ and retaining only the modes
outside a deflated index set $D \subseteq \mathrm{Fin}\;N$:
$(\psi_{\mathrm{inc}}')_i = \sum_{k \in D^{\mathrm{c}}} (V^{-1} \psi_{\mathrm{inc}})_k V_{ik}$. -/
def matrixDeflatedIncident {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) (D : Finset (Fin N))
    (ψInc : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ ∑ k ∈ Dᶜ, (V⁻¹ *ᵥ ψInc.ofLp) k * V i k)

/-- Definitional formula for `matrixDeflatedIncident`. -/
theorem matrixDeflatedIncident_def {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) (D : Finset (Fin N))
    (ψInc : EuclideanSpace ℂ (Fin N)) :
    matrixDeflatedIncident V D ψInc =
      WithLp.toLp 2 (fun i ↦ ∑ k ∈ Dᶜ, (V⁻¹ *ᵥ ψInc.ofLp) k * V i k) := rfl

/-- Coordinate evaluation of `matrixDeflatedIncident`. -/
@[simp, grind =]
theorem matrixDeflatedIncident_apply {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) (D : Finset (Fin N))
    (ψInc : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    matrixDeflatedIncident V D ψInc i = ∑ k ∈ Dᶜ, (V⁻¹ *ᵥ ψInc.ofLp) k * V i k := rfl

/-- Prefix-cutoff specialization of `matrixDeflatedIncident`: when $D = \{k \mid k < K\}$, the
retained sum runs over $\{k \mid K \le k\}$. -/
theorem matrixDeflatedIncident_filter_lt {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) (K : ℕ)
    (ψInc : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    matrixDeflatedIncident V (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < K) ψInc i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ K ≤ (k : ℕ)),
        (V⁻¹ *ᵥ ψInc.ofLp) k * V i k := by
  rw [matrixDeflatedIncident_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp [not_lt]

/-- Whenever the columns of $V$ form a basis `b` of `EuclideanSpace ℂ (Fin N)`, $V$ is invertible
(`IsUnit V`) with inverse entries $V^{-1}_{kj} = b.\mathrm{coord}_k(e_j)$. -/
theorem inv_eq_and_isUnit_of_col_basis {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ}
    {b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hb : ∀ i k : Fin N, b k i = V i k) :
    V⁻¹ = Matrix.of (fun k j : Fin N ↦ b.coord k (EuclideanSpace.single j 1)) ∧ IsUnit V := by
  let W : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun k j : Fin N ↦ b.coord k (EuclideanSpace.single j 1)
  have hVW : V * W = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin N, V i k * W k j =
        (∑ k : Fin N, (b.repr (EuclideanSpace.single j 1) k) • b k) i := by
      rw [euclidean_sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [W, hb i k, b.coord_apply, mul_comm]
    rw [hsum, b.sum_repr (EuclideanSpace.single j 1)]
    by_cases hij : i = j
    · subst hij; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hij]
  have hdet : V.det * W.det = 1 := by rw [← Matrix.det_mul, hVW, Matrix.det_one]
  exact ⟨Matrix.inv_eq_right_inv hVW,
    V.isUnit_iff_isUnit_det.mpr (IsUnit.of_mul_eq_one W.det hdet)⟩

/-- When the columns of $V$ form a basis `b` of `EuclideanSpace ℂ (Fin N)`, applying $V^{-1}$ to
$\psi_{\mathrm{inc}}$ recovers `(V⁻¹ *ᵥ ψInc.ofLp) k = b.coord k ψInc`. -/
theorem inv_mulVec_ofLp_eq_coord {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ}
    {b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hb : ∀ i k : Fin N, b k i = V i k) (ψInc : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    (V⁻¹ *ᵥ ψInc.ofLp) k = b.coord k ψInc := by
  have hinv := (inv_eq_and_isUnit_of_col_basis hb).1
  have hexp : ψInc = ∑ j : Fin N, ψInc j • EuclideanSpace.single j 1 := by
    ext i; rw [euclidean_sum_apply]; simp [EuclideanSpace.single]
  conv_rhs => rw [hexp, map_sum]
  rw [hinv, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]

/-- **Exact operator-projection identity for `matrixDeflatedIncident`**: when the columns of $V$
form a basis `b` of `EuclideanSpace ℂ (Fin N)`, `matrixDeflatedIncident V D ψInc` equals
$\psi_{\mathrm{inc}} - \sum_{k \in D} P_k \psi_{\mathrm{inc}}$. -/
theorem matrixDeflatedIncident_eq_sub_sum_basisCoordProj {N : ℕ} {V : Matrix (Fin N) (Fin N) ℂ}
    {b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hb : ∀ i k : Fin N, b k i = V i k) (D : Finset (Fin N))
    (ψInc : EuclideanSpace ℂ (Fin N)) :
    matrixDeflatedIncident V D ψInc = ψInc - ∑ k ∈ D, basisCoordProj b k ψInc := by
  have hsplit : ψInc - ∑ k ∈ D, basisCoordProj b k ψInc =
      ∑ k ∈ Dᶜ, basisCoordProj b k ψInc := by
    have hid := DFunLike.congr_fun (sum_basisCoordProj_eq_id b) ψInc
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] at hid
    rw [← Finset.sum_add_sum_compl D] at hid
    exact sub_eq_of_eq_add' hid.symm
  rw [hsplit]
  ext i
  rw [matrixDeflatedIncident_apply, euclidean_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_mulVec_ofLp_eq_coord hb ψInc k, basisCoordProj_apply, PiLp.smul_apply, smul_eq_mul,
    hb i k]

/-- **Repaired eigenvector-matrix deflation convergence**: when $L$ is lower triangular with
nonzero diagonal and the columns of $V$ form an eigenbasis `b` of $-(R L^{-1})$ (`lrIterOp`),
`lrPartialSum` on `matrixDeflatedIncident V D ψInc` converges whenever $\|\mu_k\| < 1$ for all
$k \notin D$. -/
theorem tendsto_lrPartialSum_matrixDeflatedIncident {N : ℕ} {L R V : Matrix (Fin N) (Fin N) ℂ}
    (hL : IsLowerTriangularMat L) (hdiag : ∀ i : Fin N, L i i ≠ 0)
    {b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hb : ∀ i k : Fin N, b k i = V i k) {μ : Fin N → ℂ}
    (heig : ∀ k : Fin N,
      lrIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) (b k) =
        μ k • b k)
    (D : Finset (Fin N)) (hrem : ∀ k : Fin N, k ∉ D → ‖μ k‖ < 1)
    (ψInc : EuclideanSpace ℂ (Fin N)) :
    Tendsto
      (fun n : ℕ ↦
        lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n
          (matrixDeflatedIncident V D ψInc))
      atTop
      (𝓝 (∑ k ∈ Dᶜ, (1 - μ k)⁻¹ •
        (triangularPrecondEquiv hL hdiag).symm (basisCoordProj b k ψInc))) := by
  rw [matrixDeflatedIncident_eq_sub_sum_basisCoordProj hb D ψInc]
  exact tendsto_lrPartialSum_sub_dilating_modes heig D hrem ψInc

/-- Adding the exact analytic inverse sum $\sum_{k \in D} (1 - \mu_k)^{-1} L^{-1} P_k
\psi_{\mathrm{inc}}$ to the `matrixDeflatedIncident` Left-Right partial sums converges to
$(L + R)^{-1} \psi_{\mathrm{inc}}$. -/
theorem tendsto_lrPartialSum_matrixDeflatedIncident_add_exact {N : ℕ}
    {L R V : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0) (hA : IsUnit (L + R))
    {b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hb : ∀ i k : Fin N, b k i = V i k) {μ : Fin N → ℂ}
    (heig : ∀ k : Fin N,
      lrIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) (b k) =
        μ k • b k)
    (D : Finset (Fin N)) (hD : ∀ k ∈ D, μ k ≠ 1) (hrem : ∀ k : Fin N, k ∉ D → ‖μ k‖ < 1)
    (ψInc : EuclideanSpace ℂ (Fin N)) :
    Tendsto
      (fun n : ℕ ↦
        lrPartialSum (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) n
          (matrixDeflatedIncident V D ψInc) +
          ∑ k ∈ D, (1 - μ k)⁻¹ •
            (triangularPrecondEquiv hL hdiag).symm (basisCoordProj b k ψInc))
      atTop (𝓝 ((L + R)⁻¹.toEuclideanLin ψInc)) := by
  have hAdet : (L + R).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hA)
  let A_equiv := (L + R).toEuclideanCLE hAdet
  have hA_coe : A_equiv.toContinuousLinearMap =
      lrTotalOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R) := by
    rw [Matrix.coe_toEuclideanCLE, lrTotalOp_triangularPrecondEquiv]
  rw [matrixDeflatedIncident_eq_sub_sum_basisCoordProj hb D ψInc,
    ← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet ψInc]
  exact tendsto_lrPartialSum_sub_add_exact_dilating_modes hA_coe heig D hD hrem ψInc

/-- **Solution-space eigenvector-matrix deflation**: if the columns of $V_{\mathrm{sol}}$ form an
eigenbasis `bSol` of `lrSolIterOp` ($-L^{-1} R$), then pushing `matrixDeflatedIncident V_sol D
(L⁻¹ ψInc)` forward by $L$ coincides with data-space deflation by $L V_{\mathrm{sol}}$, and its
Left-Right partial sums converge whenever $\|\mu_k\| < 1$ for all $k \notin D$. -/
theorem tendsto_lrPartialSum_solSpace_matrixDeflatedIncident {N : ℕ}
    {L R V_sol : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerTriangularMat L)
    (hdiag : ∀ i : Fin N, L i i ≠ 0)
    {bSol : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))}
    (hbSol : ∀ i k : Fin N, bSol k i = V_sol i k) {μ : Fin N → ℂ}
    (heigSol : ∀ k : Fin N,
      lrSolIterOp (triangularPrecondEquiv hL hdiag) (Matrix.toEuclideanCLM (𝕜 := ℂ) R)
        (bSol k) = μ k • bSol k)
    (D : Finset (Fin N)) (hrem : ∀ k : Fin N, k ∉ D → ‖μ k‖ < 1)
    (ψInc : EuclideanSpace ℂ (Fin N)) :
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    L_equiv (matrixDeflatedIncident V_sol D (L_equiv.symm ψInc)) =
      matrixDeflatedIncident (L * V_sol) D ψInc ∧
    Tendsto
      (fun n : ℕ ↦
        lrPartialSum L_equiv R_clm n
          (L_equiv (matrixDeflatedIncident V_sol D (L_equiv.symm ψInc))))
      atTop (𝓝 (∑ k ∈ Dᶜ, (1 - μ k)⁻¹ • basisCoordProj bSol k (L_equiv.symm ψInc))) := by
  intro L_equiv R_clm
  let bData : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    bSol.map L_equiv.toLinearEquiv
  have hbData : ∀ i k : Fin N, bData k i = (L * V_sol) i k := fun i k ↦ by
    change L_equiv.toContinuousLinearMap (bSol k) i = (L * V_sol) i k
    rw [toContinuousLinearMap_triangularPrecondEquiv, Matrix.toEuclideanCLM_apply_apply,
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbSol j k]
  have hcoordData : ∀ k : Fin N, bData.coord k ψInc = bSol.coord k (L_equiv.symm ψInc) := fun k ↦ by
    simp [bData, Module.Basis.coord_apply]
  have hproj_eq : ∀ k : Fin N,
      basisCoordProj bData k ψInc =
        L_equiv (basisCoordProj bSol k (L_equiv.symm ψInc)) := fun k ↦ by
    rw [basisCoordProj_apply, basisCoordProj_apply, map_smul, hcoordData k]; rfl
  have hmat_eq : L_equiv (matrixDeflatedIncident V_sol D (L_equiv.symm ψInc)) =
      matrixDeflatedIncident (L * V_sol) D ψInc := by
    rw [matrixDeflatedIncident_eq_sub_sum_basisCoordProj hbSol D (L_equiv.symm ψInc),
      matrixDeflatedIncident_eq_sub_sum_basisCoordProj hbData D ψInc, map_sub,
      L_equiv.apply_symm_apply, map_sum]
    congr 1
    exact (Finset.sum_congr rfl fun k _ ↦ hproj_eq k).symm
  have heigData : ∀ k : Fin N, lrIterOp L_equiv R_clm (bData k) = μ k • bData k := fun k ↦
    (lrIterOp_apply_coe_eq_smul_iff L_equiv R_clm (bSol k) (μ k)).mpr (heigSol k)
  refine ⟨hmat_eq, ?_⟩
  rw [hmat_eq]
  have hlim_eq : (∑ k ∈ Dᶜ, (1 - μ k)⁻¹ • L_equiv.symm (basisCoordProj bData k ψInc)) =
      ∑ k ∈ Dᶜ, (1 - μ k)⁻¹ • basisCoordProj bSol k (L_equiv.symm ψInc) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hproj_eq k, L_equiv.symm_apply_apply]
  rw [← hlim_eq]
  exact tendsto_lrPartialSum_matrixDeflatedIncident hL hdiag hbData heigData D hrem ψInc

end RepairedMatrixDeflation

section OperatorCCounterexample

/-- Explicit eigenvector matrix $V_C$ of $C = L^{-1}(-(R L^{-1}))$ (and of $L^{-1} R L^{-1}$) for
`(lrThreeL (-8/5) (-3/5), lrThreeR)`, with columns $(25, -50, 6)^{\mathsf{T}}$ ($\mu = 18/5$),
$(25, 20, -36)^{\mathsf{T}}$ ($\mu = 4/5$), and $(25, 40, 24)^{\mathsf{T}}$ ($\mu = 0$). -/
def appendixAOperatorCEigMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![25, 25, 25], ![-50, 20, 40], ![6, -36, 24]]

/-- Definitional formula for `appendixAOperatorCEigMat`. -/
theorem appendixAOperatorCEigMat_def :
    appendixAOperatorCEigMat = Matrix.of ![![25, 25, 25], ![-50, 20, 40], ![6, -36, 24]] := rfl

/-- Counterexample on `L = lrThreeL (-8/5) (-3/5)`, `R = lrThreeR`: $C = L^{-1}(-(R L^{-1}))$ (and
likewise $L^{-1} R L^{-1}$) has strictly ordered simple eigenvalues with moduli
$18/5 > 1 > 4/5 > 0$, so removing all $C$-eigenmodes of modulus $> 1$ gives $D = \{0\}$; yet at
$\psi_{\mathrm{inc}} = (25, 20, -36)^{\mathsf{T}}$ (column $1$ of $V_C$),
`matrixDeflatedIncident V_C {0} ψInc = ψInc` and `lrPartialSum` still diverges at rate $(8/5)^n$. -/
theorem appendixA_operatorC_deflation_diverges_lrThree :
    let L := lrThreeL (-8 / 5) (-3 / 5); let R := lrThreeR
    let hL := isLowerTriangularMat_lrThreeL (-8 / 5) (-3 / 5)
    let hdiag := diag_ne_zero_lrThreeL (-8 / 5) (-3 / 5)
    let L_equiv := triangularPrecondEquiv hL hdiag
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    let C := L⁻¹ * (-(R * L⁻¹)); let V_C := appendixAOperatorCEigMat
    let μ_C : Fin 3 → ℂ := ![(18 / 5 : ℂ), 4 / 5, 0]
    let ψInc : EuclideanSpace ℂ (Fin 3) := !₂[(25 : ℂ), 20, -36]
    IsLowerTriangularMat L ∧ (∀ i : Fin 3, L i i ≠ 0) ∧ IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧ (lrIterOp L_equiv R_clm).adjoint ≠ lrIterOp L_equiv R_clm ∧
      IsUnit V_C ∧ C * V_C = V_C * Matrix.diagonal μ_C ∧
      (L⁻¹ * R * L⁻¹) * V_C = V_C * Matrix.diagonal (-μ_C) ∧
      ‖μ_C 0‖ > 1 ∧ 1 > ‖μ_C 1‖ ∧ ‖μ_C 1‖ > ‖μ_C 2‖ ∧
      (Finset.univ.filter (fun k : Fin 3 ↦ 1 < ‖μ_C k‖) = {0}) ∧
      matrixDeflatedIncident V_C {0} ψInc = ψInc ∧
      ¬ ∃ w : EuclideanSpace ℂ (Fin 3),
          Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n (matrixDeflatedIncident V_C {0} ψInc))
            atTop (𝓝 w) := by
  intro L R hL hdiag L_equiv R_clm C V_C μ_C ψInc
  have hunitA : IsUnit (L + R) :=
    (isUnit_add_lrThree_iff (-8 / 5) (-3 / 5)).mpr ⟨by norm_num, by norm_num⟩
  have hdetV : V_C.det ≠ 0 := by
    dsimp only [V_C]; rw [appendixAOperatorCEigMat_def, Matrix.det_fin_three]; norm_num
  have hunitV : IsUnit V_C := V_C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdetV)
  have hC_eq : C = Matrix.of ![![(8 / 5 : ℂ), -1, 0], ![-64 / 25, 11 / 5, -1],
      ![0, -9 / 25, 3 / 5]] := by
    dsimp only [C, L, R]; rw [neg_mul_inv_lrThree, inv_lrThreeL]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have heigC : C * V_C = V_C * Matrix.diagonal μ_C := by
    dsimp only [V_C]; rw [hC_eq, appendixAOperatorCEigMat_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, μ_C] <;> norm_num
  have heigC_pos : (L⁻¹ * R * L⁻¹) * V_C = V_C * Matrix.diagonal (-μ_C) := by
    have hnegC : L⁻¹ * R * L⁻¹ = -C := by
      dsimp only [C]; rw [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hnegC, Matrix.neg_mul, heigC, ← Matrix.mul_neg]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hmod0 : ‖μ_C 0‖ = 18 / 5 := by simp [μ_C]
  have hmod1 : ‖μ_C 1‖ = 4 / 5 := by simp [μ_C]
  have hmod2 : ‖μ_C 2‖ = 0 := by simp [μ_C]
  have hDomSet : Finset.univ.filter (fun k : Fin 3 ↦ 1 < ‖μ_C k‖) = {0} := by
    ext k; fin_cases k <;> simp [hmod0, hmod1, hmod2] <;> norm_num
  have hV_col1 : V_C *ᵥ ![(0 : ℂ), 1, 0] = ψInc.ofLp := by
    ext i; fin_cases i <;>
      simp [V_C, appendixAOperatorCEigMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ψInc]
  have hVinv_ψ : V_C⁻¹ *ᵥ ψInc.ofLp = ![(0 : ℂ), 1, 0] := by
    rw [← hV_col1, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul V_C (isUnit_iff_ne_zero.mpr hdetV), Matrix.one_mulVec]
  have hdefl_eq : matrixDeflatedIncident V_C {0} ψInc = ψInc := by
    ext i; rw [matrixDeflatedIncident_apply, hVinv_ψ]
    rw [show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide]
    fin_cases i <;> simp [V_C, appendixAOperatorCEigMat_def, ψInc]
  have hdiv : ¬ ∃ w : EuclideanSpace ℂ (Fin 3),
      Tendsto (fun n : ℕ ↦ lrPartialSum L_equiv R_clm n (matrixDeflatedIncident V_C {0} ψInc))
        atTop (𝓝 w) := by
    rw [hdefl_eq]; rintro ⟨w, hw⟩
    have hdiff0 : Tendsto
        (fun n : ℕ ↦ lrPartialSum L_equiv R_clm (n + 1) ψInc - lrPartialSum L_equiv R_clm n ψInc)
        atTop (𝓝 0) := by simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hw).sub hw
    have hLdiff0 : Tendsto (fun n : ℕ ↦ (lrIterOp L_equiv R_clm ^ (n + 1)) ψInc) atTop (𝓝 0) := by
      have h := (L_equiv.continuous.tendsto 0).comp hdiff0; rw [map_zero] at h
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; rw [lrPartialSum_succ_sub, L_equiv.apply_symm_apply]
    let wLeft : EuclideanSpace ℂ (Fin 3) := !₂[(8 : ℂ), -8, 5]
    have hadj_w : (lrIterOp L_equiv R_clm).adjoint wLeft = (8 / 5 : ℂ) • wLeft := by
      rw [show lrIterOp L_equiv R_clm = Matrix.toEuclideanCLM (𝕜 := ℂ) (-(R * L⁻¹)) from
        lrIterOp_triangularPrecondEquiv hL hdiag R, Matrix.adjoint_toEuclideanCLM]
      ext i; rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three]
      dsimp only [L, R]; rw [neg_mul_inv_lrThree]
      fin_cases i <;> simp [Matrix.conjTranspose_apply, wLeft] <;> norm_num
    have hinner_pow : ∀ k : ℕ,
        ⟪wLeft, (lrIterOp L_equiv R_clm ^ k) ψInc⟫_ℂ = (8 / 5 : ℂ) ^ k * (-140) := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, one_apply_eq_self, PiLp.inner_apply, Fin.sum_univ_three]
        simp [wLeft, ψInc, map_ofNat]; norm_num
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hadj_w,
          inner_smul_left, ih, pow_succ', map_div₀, map_ofNat, map_ofNat]; ring
    have hcont : Continuous (fun x : EuclideanSpace ℂ (Fin 3) ↦ ⟪wLeft, x⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hinner0 : Tendsto
        (fun n : ℕ ↦ ‖⟪wLeft, (lrIterOp L_equiv R_clm ^ (n + 1)) ψInc⟫_ℂ‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ⟪wLeft, (lrIterOp L_equiv R_clm ^ (n + 1)) ψInc⟫_ℂ)
          atTop (𝓝 0) := by simpa [Function.comp_def] using (hcont.tendsto 0).comp hLdiff0
      simpa using h0.norm
    have hge : ∀ n : ℕ,
        (140 : ℝ) ≤ ‖⟪wLeft, (lrIterOp L_equiv R_clm ^ (n + 1)) ψInc⟫_ℂ‖ := fun n ↦ by
      rw [hinner_pow (n + 1), norm_mul, Complex.norm_pow, norm_div]
      simp only [Complex.norm_ofNat, norm_neg]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8 / 5) (n := n + 1)]
    linarith [ge_of_tendsto' hinner0 hge]
  exact ⟨hL, hdiag, isStrictUpperTriangularMat_lrThreeR, hunitA,
    lrIterOp_lrThree_adjoint_ne_self (-8 / 5) (-3 / 5), hunitV, heigC, heigC_pos,
    by rw [hmod0]; norm_num, by rw [hmod1]; norm_num, by rw [hmod1, hmod2]; norm_num,
    hDomSet, hdefl_eq, hdiv⟩

end OperatorCCounterexample

end MatrixDeflation

/-! ### Shanks transformations applied directly to `lrPartialSum` and master joint witness -/

section ShanksAppliedToLRSeries

section SingleAndTwoModeLRShanks

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **One-step exactness of `vectorShanks` on a single eigenvector of `lrIterOp`**: if
`lrIterOp L R v₀ = μ • v₀` with $v_0 \neq 0$, $\mu \neq 0$, and $\mu \neq 1$ (including dilating
$1 < \|\mu\|$), then `vectorShanks (fun k ↦ lrPartialSum L R k v₀) n = A.symm v₀` for all $n$. -/
theorem vectorShanks_lrPartialSum_of_eq_smul {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {v₀ : E} {μ : 𝕜}
    (hv : lrIterOp L R v₀ = μ • v₀) (hv₀ : v₀ ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanks (𝕜 := 𝕜) (fun k ↦ lrPartialSum L R k v₀) n = A.symm v₀ := by
  have hu₀ : (μ / (μ - 1)) • L.symm v₀ ≠ 0 :=
    smul_ne_zero (div_ne_zero hμ0 (sub_ne_zero.mpr hμ1)) (L.symm.map_eq_zero_iff.not.mpr hv₀)
  have hseq : (fun k ↦ lrPartialSum L R k v₀) =
      fun k ↦ A.symm v₀ + μ ^ k • ((μ / (μ - 1)) • L.symm v₀) := by
    ext k; rw [lrPartialSum_eq_inv_one_sub_add_pow_smul hv hμ1 k,
      ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA hv hμ1]
  rw [hseq]; exact vectorShanks_singleMode hu₀ hμ0 hμ1 n

/-- Exact single-eigenvector eigenvalue recovery `vectorShanksRatio (fun k ↦ lrPartialSum L R k v₀)
n = μ` for every $n \in \mathbb{N}$ when $v_0 \neq 0$, $\mu \neq 0$, and $\mu \neq 1$. -/
theorem vectorShanksRatio_lrPartialSum_of_eq_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v₀ : E}
    {μ : 𝕜} (hv : lrIterOp L R v₀ = μ • v₀) (hv₀ : v₀ ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ lrPartialSum L R k v₀) n = μ := by
  have hu₀ : (μ / (μ - 1)) • L.symm v₀ ≠ 0 :=
    smul_ne_zero (div_ne_zero hμ0 (sub_ne_zero.mpr hμ1)) (L.symm.map_eq_zero_iff.not.mpr hv₀)
  rw [funext (lrPartialSum_eq_inv_one_sub_add_pow_smul hv hμ1)]
  exact vectorShanksRatio_singleMode hu₀ hμ0 hμ1 n

/-- Exact single-eigenvector mode recovery `vectorShanksMode (fun k ↦ lrPartialSum L R k v₀) μ n =
(μ / (μ - 1)) • L.symm v₀` for every $n \in \mathbb{N}$ when $\mu \neq 0$ and $\mu \neq 1$. -/
theorem vectorShanksMode_lrPartialSum_of_eq_smul {L : E ≃L[𝕜] E} {R : E →L[𝕜] E} {v₀ : E}
    {μ : 𝕜} (hv : lrIterOp L R v₀ = μ • v₀) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (n : ℕ) :
    vectorShanksMode (fun k ↦ lrPartialSum L R k v₀) μ n = (μ / (μ - 1)) • L.symm v₀ := by
  rw [funext (lrPartialSum_eq_inv_one_sub_add_pow_smul hv hμ1)]
  exact vectorShanksMode_singleMode _ _ hμ0 hμ1 n

/-- **One-step exactness of `scalarShanks` on any observable linear functional of a single
eigenvector's Left-Right series**: whenever `ℓ (L.symm v₀) ≠ 0`, $\mu \neq 0$, and $\mu \neq 1$,
`scalarShanks (fun k ↦ ℓ (lrPartialSum L R k v₀)) n = ℓ (A.symm v₀)` for all $n \in \mathbb{N}$. -/
theorem scalarShanks_apply_lrPartialSum_of_eq_smul {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {v₀ : E} {μ : 𝕜}
    (hv : lrIterOp L R v₀ = μ • v₀) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (ℓ : E →L[𝕜] 𝕜)
    (hℓ : ℓ (L.symm v₀) ≠ 0) (n : ℕ) :
    scalarShanks (fun k ↦ ℓ (lrPartialSum L R k v₀)) n = ℓ (A.symm v₀) := by
  let α : 𝕜 := (μ / (μ - 1)) * ℓ (L.symm v₀)
  have hα : α ≠ 0 := mul_ne_zero (div_ne_zero hμ0 (sub_ne_zero.mpr hμ1)) hℓ
  have hseq : (fun k ↦ ℓ (lrPartialSum L R k v₀)) = fun k ↦ ℓ (A.symm v₀) + α * μ ^ k := by
    ext k
    rw [lrPartialSum_eq_inv_one_sub_add_pow_smul hv hμ1 k,
      ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA hv hμ1, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    dsimp only [α]; ring
  rw [hseq]; exact scalarShanks_singleTransient hα hμ0 hμ1 n

private theorem lrPartialSum_add_dilating_decomp {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) (vConv : E) {v₀ : E} {μ : 𝕜} (α : 𝕜)
    (hdil : IsDilatingEigenpair (lrIterOp L R) v₀ μ) (k : ℕ) :
    lrPartialSum L R k (vConv + α • v₀) =
      (lrPartialSum L R k vConv + α • A.symm v₀) +
        μ ^ k • ((α * μ / (μ - 1)) • L.symm v₀) := by
  rw [map_add, map_smul, lrPartialSum_eq_inv_one_sub_add_pow_smul hdil.apply_eq_smul
    hdil.eigenvalue_ne_one k, ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA
    hdil.apply_eq_smul hdil.eigenvalue_ne_one, smul_add, smul_smul, smul_smul,
    show α * μ ^ k * (μ / (μ - 1)) = μ ^ k * (α * μ / (μ - 1)) by ring, ← mul_smul, add_assoc]

/-- **Asymptotic `vectorShanks` recovery on `lrPartialSum` with a convergent background plus a
dilating eigenmode**: if `lrPartialSum L R k vConv → A.symm vConv`, $(v_0, \mu)$ is a dilating
eigenpair of `lrIterOp L R`, and $\alpha \neq 0$, then for $v = v_{\mathrm{conv}} + \alpha v_0$,
`vectorShanks (fun k ↦ lrPartialSum L R k v)` converges to `A.symm v`. -/
theorem tendsto_vectorShanks_lrPartialSum_add_dilating {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {vConv v₀ : E} {μ α : 𝕜}
    (hConv : Tendsto (fun k ↦ lrPartialSum L R k vConv) atTop (𝓝 (A.symm vConv)))
    (hdil : IsDilatingEigenpair (lrIterOp L R) v₀ μ) (hα : α ≠ 0) :
    Tendsto (vectorShanks (𝕜 := 𝕜) (fun k ↦ lrPartialSum L R k (vConv + α • v₀)))
      atTop (𝓝 (A.symm (vConv + α • v₀))) := by
  have hC : Tendsto (fun k ↦ lrPartialSum L R k vConv + α • A.symm v₀)
      atTop (𝓝 (A.symm (vConv + α • v₀))) := by
    rw [map_add, map_smul]; exact hConv.add_const (α • A.symm v₀)
  have hw : (α * μ / (μ - 1)) • L.symm v₀ ≠ 0 := smul_ne_zero
    (div_ne_zero (mul_ne_zero hα hdil.eigenvalue_ne_zero) (sub_ne_zero.mpr hdil.eigenvalue_ne_one))
    (L.symm.map_eq_zero_iff.not.mpr hdil.vec_ne_zero)
  rw [funext (lrPartialSum_add_dilating_decomp hA vConv α hdil)]
  exact tendsto_vectorShanks_of_dilatingMode hC hw hdil.one_lt_norm

/-- Asymptotic eigenvalue recovery `vectorShanksRatio (fun k ↦ lrPartialSum L R k (vConv + α • v₀))
→ μ` for a convergent background perturbed by a dilating eigenmode $(v_0, \mu)$. -/
theorem tendsto_vectorShanksRatio_lrPartialSum_add_dilating {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {vConv v₀ : E} {μ α : 𝕜}
    (hConv : Tendsto (fun k ↦ lrPartialSum L R k vConv) atTop (𝓝 (A.symm vConv)))
    (hdil : IsDilatingEigenpair (lrIterOp L R) v₀ μ) (hα : α ≠ 0) :
    Tendsto (vectorShanksRatio (𝕜 := 𝕜) (fun k ↦ lrPartialSum L R k (vConv + α • v₀)))
      atTop (𝓝 μ) := by
  have hw : (α * μ / (μ - 1)) • L.symm v₀ ≠ 0 := smul_ne_zero
    (div_ne_zero (mul_ne_zero hα hdil.eigenvalue_ne_zero) (sub_ne_zero.mpr hdil.eigenvalue_ne_one))
    (L.symm.map_eq_zero_iff.not.mpr hdil.vec_ne_zero)
  rw [funext (lrPartialSum_add_dilating_decomp hA vConv α hdil)]
  exact tendsto_vectorShanksRatio_of_dilatingMode (hConv.add_const _) hw hdil.one_lt_norm

/-- Asymptotic mode-vector recovery `vectorShanksMode (fun k ↦ lrPartialSum L R k (vConv + α • v₀))
μ → (α * μ / (μ - 1)) • L.symm v₀` for a convergent background perturbed by a dilating eigenmode. -/
theorem tendsto_vectorShanksMode_lrPartialSum_add_dilating {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {vConv v₀ : E} {μ α : 𝕜}
    (hConv : Tendsto (fun k ↦ lrPartialSum L R k vConv) atTop (𝓝 (A.symm vConv)))
    (hdil : IsDilatingEigenpair (lrIterOp L R) v₀ μ) (hα : α ≠ 0) :
    Tendsto (vectorShanksMode (fun k ↦ lrPartialSum L R k (vConv + α • v₀)) μ)
      atTop (𝓝 ((α * μ / (μ - 1)) • L.symm v₀)) := by
  have hw : (α * μ / (μ - 1)) • L.symm v₀ ≠ 0 := smul_ne_zero
    (div_ne_zero (mul_ne_zero hα hdil.eigenvalue_ne_zero) (sub_ne_zero.mpr hdil.eigenvalue_ne_one))
    (L.symm.map_eq_zero_iff.not.mpr hdil.vec_ne_zero)
  rw [funext (lrPartialSum_add_dilating_decomp hA vConv α hdil)]
  exact tendsto_vectorShanksMode_of_dilatingMode (hConv.add_const _) hw hdil.one_lt_norm

private theorem linearIndependent_scaled_symm_pair {L : E ≃L[𝕜] E} {v₁ v₂ : E} {c₁ c₂ : 𝕜}
    (hli : LinearIndependent 𝕜 ![v₁, v₂]) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    LinearIndependent 𝕜 ![c₁ • L.symm v₁, c₂ • L.symm v₂] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg; rw [Fin.sum_univ_two] at hg
  have hL_zero : g 0 • c₁ • v₁ + g 1 • c₂ • v₂ = 0 := by
    apply L.symm.injective; simpa [map_add, map_smul] using hg
  have hsum : ∑ i : Fin 2, (![g 0 * c₁, g 1 * c₂] i) • (![v₁, v₂] i) = 0 := by
    simpa [Fin.sum_univ_two, mul_smul] using hL_zero
  intro i; fin_cases i
  · exact (mul_eq_zero.mp (hli ![g 0 * c₁, g 1 * c₂] hsum 0)).resolve_right hc₁
  · exact (mul_eq_zero.mp (hli ![g 0 * c₁, g 1 * c₂] hsum 1)).resolve_right hc₂

/-- **Second-order `iteratedVectorShanks 2` convergence on two-eigenvector Left-Right partial
sums**: if $v_1, v_2$ are linearly independent eigenvectors of `lrIterOp L R` with eigenvalues
$0 < \|\mu_2\| < \|\mu_1\|$ ($\mu_1, \mu_2 \neq 1$, $\|\mu_2\|^2 < \|\mu_1\|$) and $\alpha_1,
\alpha_2 \neq 0$, then `iteratedVectorShanks 2 (fun k ↦ lrPartialSum L R k (α₁ • v₁ + α₂ • v₂))`
converges to `A.symm (α₁ • v₁ + α₂ • v₂)`. -/
theorem tendsto_iteratedVectorShanks_two_lrPartialSum {L A : E ≃L[𝕜] E} {R : E →L[𝕜] E}
    (hA : A.toContinuousLinearMap = lrTotalOp L R) {v₁ v₂ : E} {μ₁ μ₂ α₁ α₂ : 𝕜}
    (hli : LinearIndependent 𝕜 ![v₁, v₂])
    (hv₁ : lrIterOp L R v₁ = μ₁ • v₁) (hv₂ : lrIterOp L R v₂ = μ₂ • v₂)
    (hμ₂_pos : 0 < ‖μ₂‖) (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖) (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hsq : ‖μ₂‖ ^ 2 < ‖μ₁‖) :
    Tendsto (iteratedVectorShanks (𝕜 := 𝕜) 2 (fun k ↦ lrPartialSum L R k (α₁ • v₁ + α₂ • v₂)))
      atTop (𝓝 (A.symm (α₁ • v₁ + α₂ • v₂))) := by
  have hc₁ : α₁ * μ₁ / (μ₁ - 1) ≠ 0 := div_ne_zero
    (mul_ne_zero hα₁ (norm_pos_iff.mp (hμ₂_pos.trans hμ₂₁))) (sub_ne_zero.mpr hμ₁1)
  have hc₂ : α₂ * μ₂ / (μ₂ - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα₂ (norm_pos_iff.mp hμ₂_pos)) (sub_ne_zero.mpr hμ₂1)
  let u₁ : E := (α₁ * μ₁ / (μ₁ - 1)) • L.symm v₁
  let u₂ : E := (α₂ * μ₂ / (μ₂ - 1)) • L.symm v₂
  have hli_u : LinearIndependent 𝕜 ![u₁, u₂] := linearIndependent_scaled_symm_pair hli hc₁ hc₂
  have hseq : (fun k ↦ lrPartialSum L R k (α₁ • v₁ + α₂ • v₂)) =
      fun k ↦ A.symm (α₁ • v₁ + α₂ • v₂) + μ₁ ^ k • u₁ + μ₂ ^ k • u₂ := by
    ext k
    rw [map_add, map_smul, map_smul, lrPartialSum_eq_inv_one_sub_add_pow_smul hv₁ hμ₁1 k,
      lrPartialSum_eq_inv_one_sub_add_pow_smul hv₂ hμ₂1 k,
      ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA hv₁ hμ₁1,
      ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA hv₂ hμ₂1,
      A.symm.map_add, A.symm.map_smul, A.symm.map_smul, smul_add, smul_add]
    dsimp only [u₁, u₂]
    rw [smul_smul, smul_smul, smul_smul, smul_smul,
      show α₁ * μ₁ ^ k * (μ₁ / (μ₁ - 1)) = μ₁ ^ k * (α₁ * μ₁ / (μ₁ - 1)) by ring,
      show α₂ * μ₂ ^ k * (μ₂ / (μ₂ - 1)) = μ₂ ^ k * (α₂ * μ₂ / (μ₂ - 1)) by ring,
      ← mul_smul, ← mul_smul]
    abel
  rw [hseq]
  exact tendsto_iteratedVectorShanks_two_twoMode hμ₂₁ hμ₂_pos hμ₁1 hμ₂1 hli_u hsq

/-- **Dominant solution-eigenspace plane coincidence for `lrPartialSum`**: for two modes
$(v_1, \mu_1), (v_2, \mu_2)$ with $0 < \|\mu_2\| < \|\mu_1\|$ ($\mu_1, \mu_2 \neq 1$) and nonzero
amplitudes $\alpha_1, \alpha_2$, the span of `{u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂}` coincides with
`Submodule.span 𝕜 {L.symm v₁, L.symm v₂}`. -/
theorem span_secondShanksLimVec_lrPartialSum_eq (L : E ≃L[𝕜] E) (v₁ v₂ : E)
    {μ₁ μ₂ α₁ α₂ : 𝕜} (hμ₂_pos : 0 < ‖μ₂‖) (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖)
    (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    let u₁ := (α₁ * μ₁ / (μ₁ - 1)) • L.symm v₁
    let u₂ := (α₂ * μ₂ / (μ₂ - 1)) • L.symm v₂
    Submodule.span 𝕜 {u₁, secondShanksLimVec μ₁ μ₂ u₁ u₂} =
      Submodule.span 𝕜 {L.symm v₁, L.symm v₂} := by
  intro u₁ u₂
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ (ne_of_lt hμ₂₁) (by rw [h])
  have hc₁ : α₁ * μ₁ / (μ₁ - 1) ≠ 0 := div_ne_zero
    (mul_ne_zero hα₁ (norm_pos_iff.mp (hμ₂_pos.trans hμ₂₁))) (sub_ne_zero.mpr hμ₁1)
  have hc₂ : α₂ * μ₂ / (μ₂ - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα₂ (norm_pos_iff.mp hμ₂_pos)) (sub_ne_zero.mpr hμ₂1)
  rw [span_secondShanksLimVec_eq u₁ u₂ hμ₁₂ hμ₁1]
  apply le_antisymm <;> rw [Submodule.span_le] <;> intro x hx
  · rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Set.mem_singleton_iff.mp hx']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · have h1 : L.symm v₁ = (α₁ * μ₁ / (μ₁ - 1))⁻¹ • u₁ := by
        dsimp only [u₁]; rw [inv_smul_smul₀ hc₁]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Set.mem_singleton_iff.mp hx']
      have h2 : L.symm v₂ = (α₂ * μ₂ / (μ₂ - 1))⁻¹ • u₂ := by
        dsimp only [u₂]; rw [inv_smul_smul₀ hc₂]
      rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **Non-collinearity of the second Shanks vector with `L.symm v₂`** when the solution-space
eigenvectors `L.symm v₁` and `L.symm v₂` are non-orthogonal (`⟪L.symm v₁, L.symm v₂⟫_𝕜 ≠ 0`). -/
theorem secondShanksLimVec_lrPartialSum_ne_smul {L : E ≃L[𝕜] E} {v₁ v₂ : E} {μ₁ μ₂ α₁ α₂ : 𝕜}
    (hli : LinearIndependent 𝕜 ![v₁, v₂]) (hμ₂_pos : 0 < ‖μ₂‖) (hμ₂₁ : ‖μ₂‖ < ‖μ₁‖)
    (hμ₁1 : μ₁ ≠ 1) (hμ₂1 : μ₂ ≠ 1) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hinner : ⟪L.symm v₁, L.symm v₂⟫_𝕜 ≠ 0) (c : 𝕜) :
    let u₁ := (α₁ * μ₁ / (μ₁ - 1)) • L.symm v₁
    let u₂ := (α₂ * μ₂ / (μ₂ - 1)) • L.symm v₂
    secondShanksLimVec μ₁ μ₂ u₁ u₂ ≠ c • L.symm v₂ := by
  intro u₁ u₂ heq
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ (ne_of_lt hμ₂₁) (by rw [h])
  have hc₁ : α₁ * μ₁ / (μ₁ - 1) ≠ 0 := div_ne_zero
    (mul_ne_zero hα₁ (norm_pos_iff.mp (hμ₂_pos.trans hμ₂₁))) (sub_ne_zero.mpr hμ₁1)
  have hc₂ : α₂ * μ₂ / (μ₂ - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hα₂ (norm_pos_iff.mp hμ₂_pos)) (sub_ne_zero.mpr hμ₂1)
  have hli_u : LinearIndependent 𝕜 ![u₁, u₂] := linearIndependent_scaled_symm_pair hli hc₁ hc₂
  have hinner_u : ⟪u₁, u₂⟫_𝕜 ≠ 0 := by
    dsimp only [u₁, u₂]; rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero (starRingEnd 𝕜)).mpr hc₁) hc₂) hinner
  have hrew : c • L.symm v₂ = (c * (α₂ * μ₂ / (μ₂ - 1))⁻¹) • u₂ := by
    dsimp only [u₂]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
  exact secondShanksLimVec_ne_smul_right hli_u hμ₁₂ hμ₁1 hμ₂1 hinner_u
    (c * (α₂ * μ₂ / (μ₂ - 1))⁻¹) (heq.trans hrew)

end SingleAndTwoModeLRShanks

section MasterJointScatteringWitness

/-- **Master joint intended-domain non-vacuity witness** on `EuclideanSpace ℂ (Fin 3)` for
`L = lrThreeL (-5) (-2)`, `R = lrThreeR`, and `ψInc = b 0 + b 1 + b 2` (all three spectral
coordinates equal to $1 \neq 0$): simultaneously certifies triangular structure, invertibility of
$L + R$, non-self-adjointness of `lrIterOp`, two dilating non-orthogonal eigenmodes ($\mu_1 = 5$,
$\mu_2 = 2$ with $1 < \|\mu_2\|$ and $\|\mu_2\|^2 < \|\mu_1\|$), divergence of raw `lrPartialSum`,
convergence of `B`-deflated `lrPartialSum` plus exact dilating modes to `(L + R)⁻¹ ψInc`, and
direct convergence of `iteratedVectorShanks 2` on `lrPartialSum` to `(L + R)⁻¹ ψInc`. -/
theorem joint_lr_scattering_master_witness :
    let L := lrThreeL (-5) (-2); let R := lrThreeR
    let L_equiv := lrThreePrecondEquiv (-5) (-2)
    let R_clm := Matrix.toEuclideanCLM (𝕜 := ℂ) R
    let B := lrIterOp L_equiv R_clm
    let b := lrThreeEigenbasis (μ₁ := 5) (μ₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    let μ : Fin 3 → ℂ := ![5, 2, 0]
    let ψInc : EuclideanSpace ℂ (Fin 3) := b 0 + b 1 + b 2
    IsLowerTriangularMat L ∧ (∀ i : Fin 3, L i i ≠ 0) ∧ IsStrictUpperTriangularMat R ∧
      IsUnit (L + R) ∧ B.adjoint ≠ B ∧
      (∀ i : Fin 3, B (b i) = μ i • b i) ∧ (∀ i : Fin 3, b.coord i ψInc = 1) ∧
      IsDilatingEigenpair B (b 0) 5 ∧ IsDilatingEigenpair B (b 1) 2 ∧
      1 < ‖(2 : ℂ)‖ ∧ ‖(2 : ℂ)‖ ^ 2 < ‖(5 : ℂ)‖ ∧
      ⟪b 0, b 1⟫_ℂ ≠ 0 ∧ ⟪L_equiv.symm (b 0), L_equiv.symm (b 1)⟫_ℂ ≠ 0 ∧
      (¬ ∃ w : EuclideanSpace ℂ (Fin 3),
          Tendsto (fun k : ℕ ↦ lrPartialSum L_equiv R_clm k ψInc) atTop (𝓝 w)) ∧
      Tendsto
        (fun k : ℕ ↦
          lrPartialSum L_equiv R_clm k
            (ψInc - ∑ i ∈ ({0, 1} : Finset (Fin 3)), basisCoordProj b i ψInc) +
            ∑ i ∈ ({0, 1} : Finset (Fin 3)),
              (1 - μ i)⁻¹ • L_equiv.symm (basisCoordProj b i ψInc))
        atTop (𝓝 ((L + R)⁻¹.toEuclideanLin ψInc)) ∧
      Tendsto
        (iteratedVectorShanks (𝕜 := ℂ) 2 (fun k : ℕ ↦ lrPartialSum L_equiv R_clm k ψInc))
        atTop (𝓝 ((L + R)⁻¹.toEuclideanLin ψInc)) := by
  intro L R L_equiv R_clm B b μ ψInc
  obtain ⟨hunit, _, _⟩ := lrThree_five_two_props
  have hAdet : (L + R).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((L + R).isUnit_iff_isUnit_det.mp hunit)
  let A_equiv := (L + R).toEuclideanCLE hAdet
  have hA_coe : A_equiv.toContinuousLinearMap = lrTotalOp L_equiv R_clm := by
    dsimp only [L_equiv]
    rw [Matrix.coe_toEuclideanCLE, lrThreePrecondEquiv_def, lrTotalOp_triangularPrecondEquiv]
  have heig : ∀ i : Fin 3, B (b i) = μ i • b i :=
    lrIterOp_lrThreeEigenbasis_eq_smul (by norm_num) (by norm_num) (by norm_num)
  have hcoord : ∀ i : Fin 3, b.coord i ψInc = 1 := fun i ↦ by
    dsimp only [ψInc]; rw [map_add, map_add, b.coord_apply, b.repr_self]
    fin_cases i <;> simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
  have hdil0 : IsDilatingEigenpair B (b 0) 5 := ⟨b.ne_zero 0, heig 0, by norm_num⟩
  have hdil1 : IsDilatingEigenpair B (b 1) 2 := ⟨b.ne_zero 1, heig 1, by norm_num⟩
  have hnonorth_data : ⟪b 0, b 1⟫_ℂ ≠ 0 := by
    rw [inner_lrThreeEigenbasis_zero_one]; exact one_ne_zero
  have hnonorth_sol : ⟪L_equiv.symm (b 0), L_equiv.symm (b 1)⟫_ℂ ≠ 0 := by
    have hL0 : L_equiv.symm (b 0) = !₂[(1 : ℂ), -5, 0] := by
      ext i; change L_equiv.symm.toContinuousLinearMap (b 0) i = _
      dsimp only [L_equiv]
      rw [lrThreePrecondEquiv_def, symm_toContinuousLinearMap_triangularPrecondEquiv,
        Matrix.toEuclideanCLM_apply_apply]
      dsimp only [L]; rw [inv_lrThreeL, lrThreeEigenbasis_zero, Fin.sum_univ_three]
      fin_cases i <;> simp
    have hL1 : L_equiv.symm (b 1) = !₂[(1 : ℂ), -2, -6] := by
      ext i; change L_equiv.symm.toContinuousLinearMap (b 1) i = _
      dsimp only [L_equiv]
      rw [lrThreePrecondEquiv_def, symm_toContinuousLinearMap_triangularPrecondEquiv,
        Matrix.toEuclideanCLM_apply_apply]
      dsimp only [L]; rw [inv_lrThreeL, lrThreeEigenbasis_one, Fin.sum_univ_three]
      fin_cases i <;> simp <;> norm_num
    rw [hL0, hL1, PiLp.inner_apply, Fin.sum_univ_three]
    simp [map_ofNat]; norm_num
  have hraw_div : ¬ ∃ w : EuclideanSpace ℂ (Fin 3),
      Tendsto (fun k : ℕ ↦ lrPartialSum L_equiv R_clm k ψInc) atTop (𝓝 w) := by
    rintro ⟨w, hw⟩
    have hdiff0 : Tendsto
        (fun k : ℕ ↦ lrPartialSum L_equiv R_clm (k + 1) ψInc - lrPartialSum L_equiv R_clm k ψInc)
        atTop (𝓝 0) := by simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hw).sub hw
    let f0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
      (b.coord 0).toContinuousLinearMap.comp L_equiv.toContinuousLinearMap
    have hf0 : Tendsto (fun k : ℕ ↦ ‖f0 (lrPartialSum L_equiv R_clm (k + 1) ψInc -
        lrPartialSum L_equiv R_clm k ψInc)‖) atTop (𝓝 0) := by
      simpa using ((f0.continuous.tendsto 0).comp hdiff0).norm
    have hval : ∀ k : ℕ,
        f0 (lrPartialSum L_equiv R_clm (k + 1) ψInc - lrPartialSum L_equiv R_clm k ψInc) =
          (5 : ℂ) ^ (k + 1) := fun k ↦ by
      dsimp only [f0]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, lrPartialSum_succ_sub,
        L_equiv.apply_symm_apply]
      change b.coord 0 ((B ^ (k + 1)) ψInc) = (5 : ℂ) ^ (k + 1)
      rw [pow_apply_eq_sum_basisCoordProj heig (k + 1) ψInc, map_sum, Fin.sum_univ_three]
      simp only [basisCoordProj_apply, hcoord, one_smul, map_smul, b.coord_apply, b.repr_self, μ]
      norm_num [Finsupp.single_eq_same, Finsupp.single_eq_of_ne]
    simp_rw [hval] at hf0
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ ‖(5 : ℂ) ^ (k + 1)‖ := fun k ↦ by
      rw [Complex.norm_pow, Complex.norm_ofNat]; exact one_le_pow₀ (by norm_num)
    linarith [ge_of_tendsto' hf0 hge]
  have hdefl_conv : Tendsto
      (fun k : ℕ ↦
        lrPartialSum L_equiv R_clm k
          (ψInc - ∑ i ∈ ({0, 1} : Finset (Fin 3)), basisCoordProj b i ψInc) +
          ∑ i ∈ ({0, 1} : Finset (Fin 3)),
            (1 - μ i)⁻¹ • L_equiv.symm (basisCoordProj b i ψInc))
      atTop (𝓝 ((L + R)⁻¹.toEuclideanLin ψInc)) := by
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet ψInc]
    refine tendsto_lrPartialSum_sub_add_exact_dilating_modes hA_coe heig {0, 1}
      (fun i hi ↦ by fin_cases i <;> simp [μ] at hi ⊢)
      (fun i hi ↦ by fin_cases i <;> simp [μ] at hi ⊢) ψInc
  have hshanks_conv : Tendsto
      (iteratedVectorShanks (𝕜 := ℂ) 2 (fun k : ℕ ↦ lrPartialSum L_equiv R_clm k ψInc))
      atTop (𝓝 ((L + R)⁻¹.toEuclideanLin ψInc)) := by
    rw [← Matrix.toEuclideanCLE_symm_apply (L + R) hAdet ψInc]
    have hli01 : LinearIndependent ℂ ![b 0, b 1] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • b 0 + g 1 • b 1 + (0 : ℂ) • b 2 = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hsum3 : ∑ j : Fin 3, (![g 0, g 1, 0] j) • b j = 0 := by
        simpa [Fin.sum_univ_three] using hsum
      have hall := Fintype.linearIndependent_iff.mp b.linearIndependent ![g 0, g 1, 0] hsum3
      intro i; fin_cases i
      · exact hall 0
      · exact hall 1
    let u₁ : EuclideanSpace ℂ (Fin 3) := ((5 : ℂ) / (5 - 1)) • L_equiv.symm (b 0)
    let u₂ : EuclideanSpace ℂ (Fin 3) := ((2 : ℂ) / (2 - 1)) • L_equiv.symm (b 1)
    have hli_u : LinearIndependent ℂ ![u₁, u₂] :=
      linearIndependent_scaled_symm_pair hli01 (by norm_num) (by norm_num)
    have hB2_zero : ∀ k : ℕ, lrPartialSum L_equiv R_clm k (b 2) = A_equiv.symm (b 2) := fun k ↦ by
      have hb2 : B (b 2) = (0 : ℂ) • b 2 := by simpa [μ] using heig 2
      rw [lrPartialSum_eq_inv_one_sub_add_pow_smul hb2 zero_ne_one k,
        ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA_coe hb2 zero_ne_one]; simp
    have hseq : (fun k : ℕ ↦ lrPartialSum L_equiv R_clm k ψInc) =
        fun k : ℕ ↦ A_equiv.symm ψInc + (5 : ℂ) ^ k • u₁ + (2 : ℂ) ^ k • u₂ :=
      funext fun k ↦ by
        have he0 : B (b 0) = (5 : ℂ) • b 0 := by simpa [μ] using heig 0
        have he1 : B (b 1) = (2 : ℂ) • b 1 := by simpa [μ] using heig 1
        dsimp only [ψInc]
        rw [map_add, map_add, hB2_zero k,
          lrPartialSum_eq_inv_one_sub_add_pow_smul he0 (by norm_num) k,
          lrPartialSum_eq_inv_one_sub_add_pow_smul he1 (by norm_num) k,
          ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA_coe he0 (by norm_num),
          ← symm_apply_eq_inv_one_sub_smul_of_lrIterOp_eq_smul hA_coe he1 (by norm_num),
          A_equiv.symm.map_add, A_equiv.symm.map_add]
        dsimp only [u₁, u₂]; abel
    rw [hseq]
    exact tendsto_iteratedVectorShanks_two_twoMode
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hli_u (by norm_num)
  exact ⟨isLowerTriangularMat_lrThreeL (-5) (-2), diag_ne_zero_lrThreeL (-5) (-2),
    isStrictUpperTriangularMat_lrThreeR, hunit, lrIterOp_lrThree_adjoint_ne_self (-5) (-2),
    heig, hcoord, hdil0, hdil1, by norm_num, by norm_num, hnonorth_data, hnonorth_sol,
    hraw_div, hdefl_conv, hshanks_conv⟩

end MasterJointScatteringWitness

end ShanksAppliedToLRSeries

end Papers.arxiv_2508_12342

end
