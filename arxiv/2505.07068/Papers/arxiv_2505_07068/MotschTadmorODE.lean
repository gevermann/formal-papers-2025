module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Sui Tang, "A Sparse Bayesian
   Learning Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model",
   arXiv:2505.07068, https://arxiv.org/abs/2505.07068. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Motsch-Tadmor First- and Second-Order Interaction Models

Standard Lean axioms Lean 4 formalization of the interacting-particle ODE models, implicit
variational
residuals, scaling invariance, and momentum-conservation contrast from Section 1, Section 2,
Section 3, Section 4.1, and Section 4.2 of Jinchao Feng and Sui Tang, *A Sparse Bayesian Learning
Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model* (`arXiv:2505.07068`,
`main_SBL.tex`).

## Main declarations

- **Kernel weights and normalized influences**:
  - `Papers.arxiv_2505_07068.totalKernelWeight`, `Papers.arxiv_2505_07068.totalKernelWeightOffDiag`,
    `totalKernelWeight_eq_totalKernelWeightOffDiag_add`: total and off-diagonal
    interaction weights $c_i(x) = \sum_j \phi(\|x_j - x_i\|)$ and
    $c_i^{\neq}(x) = \sum_{j \neq i} \phi(\|x_j - x_i\|)$.
  - `Papers.arxiv_2505_07068.asymmetricInfluence`,
    `Papers.arxiv_2505_07068.asymmetricInfluenceOffDiag`,
    `Papers.arxiv_2505_07068.symmetricInfluence`: normalized asymmetric Motsch–Tadmor weights (with
    full and off-diagonal denominators) and symmetric $1/N$ weights, together with kernel-scaling
    invariance `Papers.arxiv_2505_07068.asymmetricInfluence_smul` and
    `Papers.arxiv_2505_07068.asymmetricInfluenceOffDiag_smul`.
- **First-order vector fields, implicit residual, and solutions**:
  - `Papers.arxiv_2505_07068.motschTadmorRhs`, `Papers.arxiv_2505_07068.motschTadmorRhsOffDiag`,
    `symmetricInteractionRhs`, `motschTadmorRhs_smul`,
    `Papers.arxiv_2505_07068.motschTadmorRhsOffDiag_smul`.
  - `Papers.arxiv_2505_07068.sum_symmetricInteractionRhs_eq_zero`,
    `exists_sum_motschTadmorRhs_ne_zero`: momentum conservation for symmetric
    interactions versus an explicit $3$-agent asymmetric counterexample.
  - `Papers.arxiv_2505_07068.implicitFirstOrderResidual`,
    `Papers.arxiv_2505_07068.sourcePrintedImplicitFirstOrderResidual`,
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_sub`,
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_smul_sub`,
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_zero_iff`,
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_sum_smul`.
  - `Papers.arxiv_2505_07068.IsFirstOrderMotschTadmorAt`,
    `Papers.arxiv_2505_07068.IsFirstOrderMotschTadmorSolution`,
    `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorAt`,
    `implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorSolution`,
    `Papers.arxiv_2505_07068.exists_isFirstOrderMotschTadmorSolution_fin_two`.
- **Second-order Cucker–Smale Motsch–Tadmor system**:
  - `Papers.arxiv_2505_07068.cuckerSmaleMotschTadmorRhs`,
    `Papers.arxiv_2505_07068.cuckerSmaleMotschTadmorRhs_smul`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual`,
    `Papers.arxiv_2505_07068.sourcePrintedImplicitSecondOrderResidual`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_sub`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_smul_sub`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_zero_iff`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_sum_smul`.
  - `Papers.arxiv_2505_07068.IsSecondOrderMotschTadmorAt`,
    `Papers.arxiv_2505_07068.IsSecondOrderMotschTadmorSolution`,
    `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorAt`,
    `implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorSolution`,
    `Papers.arxiv_2505_07068.exists_isSecondOrderMotschTadmorSolution_fin_two`.
- **Counterexamples for sign and normalization variants**:
  - `Papers.arxiv_2505_07068.erratum_newode_sign_disproof`,
    `Papers.arxiv_2505_07068.erratum_eq_2ndOrder_sign_disproof`,
    `Papers.arxiv_2505_07068.erratum_ode1_vs_1storderOD_diag_disproof`.

## Source correspondence

From `main_SBL.tex`:
- Section 1 (first-order ODE): `Papers.arxiv_2505_07068.totalKernelWeight`,
  `Papers.arxiv_2505_07068.asymmetricInfluence`, `Papers.arxiv_2505_07068.symmetricInfluence`,
  `Papers.arxiv_2505_07068.motschTadmorRhs`, `Papers.arxiv_2505_07068.symmetricInteractionRhs`,
  `Papers.arxiv_2505_07068.IsFirstOrderMotschTadmorAt`,
  `Papers.arxiv_2505_07068.IsFirstOrderMotschTadmorSolution`.
- Section 1 (momentum-conservation remark):
  `Papers.arxiv_2505_07068.sum_symmetricInteractionRhs_eq_zero`,
  `Papers.arxiv_2505_07068.exists_sum_motschTadmorRhs_ne_zero`.
- Section 2 (basis expansion and implicit constraint):
  `Papers.arxiv_2505_07068.implicitFirstOrderResidual`,
  `Papers.arxiv_2505_07068.sourcePrintedImplicitFirstOrderResidual`,
  `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_zero_iff`,
  `Papers.arxiv_2505_07068.implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorSolution`,
  `Papers.arxiv_2505_07068.implicitFirstOrderResidual_sum_smul`.
- Section 3 (kernel-scaling invariance): `Papers.arxiv_2505_07068.asymmetricInfluence_smul`,
  `Papers.arxiv_2505_07068.motschTadmorRhs_smul`,
  `Papers.arxiv_2505_07068.cuckerSmaleMotschTadmorRhs_smul`.
- Section 4.1 (off-diagonal opinion dynamics): `Papers.arxiv_2505_07068.totalKernelWeightOffDiag`,
  `Papers.arxiv_2505_07068.asymmetricInfluenceOffDiag`,
  `Papers.arxiv_2505_07068.motschTadmorRhsOffDiag`,
  `Papers.arxiv_2505_07068.totalKernelWeight_eq_totalKernelWeightOffDiag_add`.
- Section 4.2 (second-order Cucker–Smale system):
  `Papers.arxiv_2505_07068.cuckerSmaleMotschTadmorRhs`,
  `Papers.arxiv_2505_07068.implicitSecondOrderResidual`,
  `Papers.arxiv_2505_07068.sourcePrintedImplicitSecondOrderResidual`,
  `Papers.arxiv_2505_07068.IsSecondOrderMotschTadmorAt`,
  `Papers.arxiv_2505_07068.IsSecondOrderMotschTadmorSolution`,
  `Papers.arxiv_2505_07068.implicitSecondOrderResidual_eq_zero_iff`,
  `implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorSolution`.
-/

public section

namespace Papers.arxiv_2505_07068

/-! ### Kernel normalization weights and influence coefficients -/

section KernelWeights

variable {N d : ℕ}

/-- Total kernel normalization weight $c_i(x) = \sum_{j=1}^N \phi(\|x_j - x_i\|)$ of agent $i$
with respect to kernel $\phi$ and positions $x : \mathrm{Fin}\, N \to \mathbb{R}^d$. -/
noncomputable def totalKernelWeight (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : ℝ :=
  ∑ j : Fin N, φ ‖x j - x i‖

lemma totalKernelWeight_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeight φ x = fun i ↦ ∑ j : Fin N, φ ‖x j - x i‖ := by rfl

@[simp, grind =]
lemma totalKernelWeight_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    totalKernelWeight φ x i = ∑ j : Fin N, φ ‖x j - x i‖ := by rfl

@[simp, grind =]
lemma totalKernelWeight_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeight 0 x = 0 := by
  ext i
  simp

@[simp, grind =]
lemma totalKernelWeight_add (φ ψ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeight (φ + ψ) x = totalKernelWeight φ x + totalKernelWeight ψ x := by
  ext i
  simp [Finset.sum_add_distrib]

@[simp, grind =]
lemma totalKernelWeight_smul (a : ℝ) (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeight (a • φ) x = a • totalKernelWeight φ x := by
  ext i
  simp [Finset.mul_sum]

lemma totalKernelWeight_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 ≤ totalKernelWeight φ x i :=
  Finset.sum_nonneg fun _ _ ↦ hφ _

lemma totalKernelWeight_pos (hN : 0 < N) {φ : ℝ → ℝ} (hφ : ∀ r, 0 < φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < totalKernelWeight φ x i :=
  Finset.sum_pos (fun _ _ ↦ hφ _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

lemma totalKernelWeight_pos_of_nonneg {φ : ℝ → ℝ} (hφ0 : 0 < φ 0) (hφ : ∀ r, 0 ≤ φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 < totalKernelWeight φ x i := by
  rw [totalKernelWeight_apply]
  refine Finset.sum_pos' (fun _ _ ↦ hφ _) ⟨i, Finset.mem_univ i, ?_⟩
  simpa using hφ0

/-- Off-diagonal kernel normalization weight
$c_i^{\neq}(x) = \sum_{j \neq i} \phi(\|x_j - x_i\|)$ from the opinion-dynamics equation. -/
noncomputable def totalKernelWeightOffDiag (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : ℝ :=
  ∑ j : Fin N with j ≠ i, φ ‖x j - x i‖

lemma totalKernelWeightOffDiag_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeightOffDiag φ x = fun i ↦ ∑ j : Fin N with j ≠ i, φ ‖x j - x i‖ := by rfl

@[simp, grind =]
lemma totalKernelWeightOffDiag_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    totalKernelWeightOffDiag φ x i = ∑ j : Fin N with j ≠ i, φ ‖x j - x i‖ := by rfl

@[simp, grind =]
lemma totalKernelWeightOffDiag_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeightOffDiag 0 x = 0 := by
  ext i
  simp

@[simp, grind =]
lemma totalKernelWeightOffDiag_add (φ ψ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeightOffDiag (φ + ψ) x =
      totalKernelWeightOffDiag φ x + totalKernelWeightOffDiag ψ x := by
  ext i
  simp [Finset.sum_add_distrib]

@[simp, grind =]
lemma totalKernelWeightOffDiag_smul (a : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    totalKernelWeightOffDiag (a • φ) x = a • totalKernelWeightOffDiag φ x := by
  ext i
  simp [Finset.mul_sum]

lemma totalKernelWeightOffDiag_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    0 ≤ totalKernelWeightOffDiag φ x i :=
  Finset.sum_nonneg fun _ _ ↦ hφ _

/-- Splitting the full kernel weight into its off-diagonal part and the diagonal term $\phi(0)$.
-/
theorem totalKernelWeight_eq_totalKernelWeightOffDiag_add (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    totalKernelWeight φ x i = totalKernelWeightOffDiag φ x i + φ 0 := by
  rw [totalKernelWeight_apply, totalKernelWeightOffDiag_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ φ ‖x j - x i‖) (Finset.mem_univ i)]
  have herase : Finset.univ.erase i = Finset.univ.filter (fun j : Fin N ↦ j ≠ i) := by
    ext j
    simp [and_comm]
  rw [herase, sub_self, norm_zero, add_comm]

/-- Normalized asymmetric Motsch–Tadmor influence coefficient
$a_t(i, j) = \phi(\|x_j - x_i\|) / \sum_k \phi(\|x_k - x_i\|)$. -/
noncomputable def asymmetricInfluence (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : ℝ :=
  φ ‖x j - x i‖ / totalKernelWeight φ x i

lemma asymmetricInfluence_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    asymmetricInfluence φ x = fun i j ↦ φ ‖x j - x i‖ / totalKernelWeight φ x i := by rfl

@[simp, grind =]
lemma asymmetricInfluence_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    asymmetricInfluence φ x i j = φ ‖x j - x i‖ / totalKernelWeight φ x i := by rfl

@[simp, grind =]
lemma asymmetricInfluence_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    asymmetricInfluence 0 x = 0 := by
  ext i j
  simp

/-- Scaling invariance of `MotschTadmor.asymmetricInfluence` under nonzero kernel scaling
$\phi \mapsto a \phi$. -/
theorem asymmetricInfluence_smul {a : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    asymmetricInfluence (a • φ) x i j = asymmetricInfluence φ x i j := by
  simp only [asymmetricInfluence_apply, totalKernelWeight_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

lemma asymmetricInfluence_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    0 ≤ asymmetricInfluence φ x i j :=
  div_nonneg (hφ _) (totalKernelWeight_nonneg hφ x i)

lemma sum_asymmetricInfluence_eq_one {φ : ℝ → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hw : totalKernelWeight φ x i ≠ 0) :
    ∑ j : Fin N, asymmetricInfluence φ x i j = 1 := by
  simp only [asymmetricInfluence_apply, ← Finset.sum_div]
  exact div_self hw

/-- Off-diagonal normalized asymmetric influence coefficient
$\phi(\|x_j - x_i\|) / \sum_{k \neq i} \phi(\|x_k - x_i\|)$. -/
noncomputable def asymmetricInfluenceOffDiag (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : ℝ :=
  φ ‖x j - x i‖ / totalKernelWeightOffDiag φ x i

lemma asymmetricInfluenceOffDiag_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    asymmetricInfluenceOffDiag φ x =
      fun i j ↦ φ ‖x j - x i‖ / totalKernelWeightOffDiag φ x i := by rfl

@[simp, grind =]
lemma asymmetricInfluenceOffDiag_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    asymmetricInfluenceOffDiag φ x i j = φ ‖x j - x i‖ / totalKernelWeightOffDiag φ x i := by rfl

@[simp, grind =]
lemma asymmetricInfluenceOffDiag_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    asymmetricInfluenceOffDiag 0 x = 0 := by
  ext i j
  simp

/-- Scaling invariance of `MotschTadmor.asymmetricInfluenceOffDiag` under nonzero kernel scaling
$\phi \mapsto a \phi$. -/
theorem asymmetricInfluenceOffDiag_smul {a : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    asymmetricInfluenceOffDiag (a • φ) x i j = asymmetricInfluenceOffDiag φ x i j := by
  simp only [asymmetricInfluenceOffDiag_apply, totalKernelWeightOffDiag_smul, Pi.smul_apply,
    smul_eq_mul]
  exact mul_div_mul_left _ _ ha

lemma asymmetricInfluenceOffDiag_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    0 ≤ asymmetricInfluenceOffDiag φ x i j :=
  div_nonneg (hφ _) (totalKernelWeightOffDiag_nonneg hφ x i)

lemma sum_asymmetricInfluenceOffDiag_eq_one {φ : ℝ → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin N} (hw : totalKernelWeightOffDiag φ x i ≠ 0) :
    ∑ j : Fin N with j ≠ i, asymmetricInfluenceOffDiag φ x i j = 1 := by
  simp only [asymmetricInfluenceOffDiag_apply, ← Finset.sum_div]
  exact div_self hw

/-- Normalized symmetric interaction influence coefficient $\phi(\|x_j - x_i\|) / N$. -/
noncomputable def symmetricInfluence (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : ℝ :=
  φ ‖x j - x i‖ / (N : ℝ)

lemma symmetricInfluence_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInfluence φ x = fun i j ↦ φ ‖x j - x i‖ / (N : ℝ) := by rfl

@[simp, grind =]
lemma symmetricInfluence_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    symmetricInfluence φ x i j = φ ‖x j - x i‖ / (N : ℝ) := by rfl

@[simp, grind =]
lemma symmetricInfluence_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInfluence 0 x = 0 := by
  ext i j
  simp

@[simp, grind =]
lemma symmetricInfluence_smul (a : ℝ) (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInfluence (a • φ) x = a • symmetricInfluence φ x := by
  ext i j
  simp [mul_div_assoc]

lemma symmetricInfluence_comm (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) :
    symmetricInfluence φ x i j = symmetricInfluence φ x j i := by
  simp only [symmetricInfluence_apply, norm_sub_rev]

end KernelWeights

/-! ### First-order interaction vector fields and momentum conservation -/

section FirstOrderRhs

variable {N d : ℕ}

/-- First-order Motsch–Tadmor vector field
$\sum_{j=1}^N a_t(i, j)(x_j - x_i)$ using the full kernel normalization `totalKernelWeight`. -/
noncomputable def motschTadmorRhs (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, asymmetricInfluence φ x i j • (x j - x i)

lemma motschTadmorRhs_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    motschTadmorRhs φ x = fun i ↦ ∑ j : Fin N, asymmetricInfluence φ x i j • (x j - x i) := by
  rfl

@[simp, grind =]
lemma motschTadmorRhs_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    motschTadmorRhs φ x i = ∑ j : Fin N, asymmetricInfluence φ x i j • (x j - x i) := by rfl

@[simp, grind =]
lemma motschTadmorRhs_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    motschTadmorRhs 0 x = 0 := by
  ext i
  simp

/-- Scaling invariance of `MotschTadmor.motschTadmorRhs` under nonzero kernel scaling. -/
theorem motschTadmorRhs_smul {a : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    motschTadmorRhs (a • φ) x i = motschTadmorRhs φ x i := by
  simp only [motschTadmorRhs_apply, asymmetricInfluence_smul ha]

/-- First-order Motsch–Tadmor vector field using the off-diagonal normalization
`totalKernelWeightOffDiag`. -/
noncomputable def motschTadmorRhsOffDiag (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, asymmetricInfluenceOffDiag φ x i j • (x j - x i)

lemma motschTadmorRhsOffDiag_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    motschTadmorRhsOffDiag φ x =
      fun i ↦ ∑ j : Fin N, asymmetricInfluenceOffDiag φ x i j • (x j - x i) := by rfl

@[simp, grind =]
lemma motschTadmorRhsOffDiag_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    motschTadmorRhsOffDiag φ x i =
      ∑ j : Fin N, asymmetricInfluenceOffDiag φ x i j • (x j - x i) := by rfl

@[simp, grind =]
lemma motschTadmorRhsOffDiag_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    motschTadmorRhsOffDiag 0 x = 0 := by
  ext i
  simp

/-- Scaling invariance of `MotschTadmor.motschTadmorRhsOffDiag` under nonzero kernel scaling. -/
theorem motschTadmorRhsOffDiag_smul {a : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    motschTadmorRhsOffDiag (a • φ) x i = motschTadmorRhsOffDiag φ x i := by
  simp only [motschTadmorRhsOffDiag_apply, asymmetricInfluenceOffDiag_smul ha]

/-- Symmetric first-order interaction vector field
$\sum_{j=1}^N \frac{\phi(\|x_j - x_i\|)}{N} (x_j - x_i)$. -/
noncomputable def symmetricInteractionRhs (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, symmetricInfluence φ x i j • (x j - x i)

lemma symmetricInteractionRhs_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInteractionRhs φ x =
      fun i ↦ ∑ j : Fin N, symmetricInfluence φ x i j • (x j - x i) := by rfl

@[simp, grind =]
lemma symmetricInteractionRhs_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    symmetricInteractionRhs φ x i =
      ∑ j : Fin N, symmetricInfluence φ x i j • (x j - x i) := by rfl

@[simp, grind =]
lemma symmetricInteractionRhs_zero (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInteractionRhs 0 x = 0 := by
  ext i
  simp

@[simp, grind =]
lemma symmetricInteractionRhs_smul (a : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    symmetricInteractionRhs (a • φ) x = a • symmetricInteractionRhs φ x := by
  ext i k
  simp [mul_div_assoc, mul_assoc, Finset.mul_sum]

/-- Conservation of total momentum for the symmetric first-order interaction vector field when
$N > 0$: the sum of all interaction forces vanishes identically. -/
theorem sum_symmetricInteractionRhs_eq_zero (hN : 0 < N) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, symmetricInteractionRhs φ x i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← smul_right_inj hN0, smul_zero]
  simp only [symmetricInteractionRhs_apply, symmetricInfluence_apply, Finset.smul_sum, smul_smul,
    mul_div_cancel₀ _ hN0, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev]

private noncomputable def e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) r

private lemma e1_add (a b : ℝ) : e1 a + e1 b = e1 (a + b) := by
  ext k
  fin_cases k
  simp [e1]

private lemma e1_sub (a b : ℝ) : e1 a - e1 b = e1 (a - b) := by
  ext k
  fin_cases k
  simp [e1]

private lemma e1_smul (c a : ℝ) : c • e1 a = e1 (c * a) := by
  ext k
  fin_cases k
  simp [e1]

private lemma e1_eq_smul (r : ℝ) : e1 r = r • e1 1 := by
  rw [e1_smul, mul_one]

private lemma norm_e1 (a : ℝ) : ‖e1 a‖ = |a| := by
  simp [e1, Real.norm_eq_abs]

private lemma e1_ne_zero_of_ne {a : ℝ} (ha : a ≠ 0) : e1 a ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  simp [e1, ha] at h0

private lemma hasDerivAt_e1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ e1 (f s)) (e1 f') t := by
  simpa only [← e1_eq_smul] using hf.smul_const (e1 1)

private lemma hasDerivAt_neg_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have h := (hasDerivAt_id t).neg.exp
  simpa [mul_neg_one] using h

private lemma hasDerivAt_neg_neg_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
  convert (hasDerivAt_neg_exp t).neg using 1
  simp

/-- Non-conservation of total momentum for the asymmetric Motsch–Tadmor model: there exist a
strictly positive kernel $\phi$ and a $3$-agent $1$D configuration with nonzero total weights whose
sum of right-hand sides is nonzero. -/
theorem exists_sum_motschTadmorRhs_ne_zero :
    ∃ (φ : ℝ → ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      (∀ r, 0 < φ r) ∧
      (∀ i, totalKernelWeight φ x i ≠ 0) ∧
      ∑ i : Fin 3, motschTadmorRhs φ x i ≠ 0 := by
  let φ : ℝ → ℝ := fun r ↦ (1 + r ^ 2)⁻¹
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![e1 0, e1 1, e1 3]
  have hφ : ∀ r, 0 < φ r := fun r ↦ by positivity
  have hw : ∀ i, totalKernelWeight φ x i ≠ 0 :=
    fun i ↦ (totalKernelWeight_pos (by decide) hφ x i).ne'
  refine ⟨φ, x, hφ, hw, ?_⟩
  have hsum : ∑ i : Fin 3, motschTadmorRhs φ x i = e1 (-43 / 442) := by
    simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, totalKernelWeight_apply,
      Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [e1_sub, norm_e1, sub_self, smul_zero, zero_add, add_zero, e1_smul, e1_add]
    congr 1
    norm_num [φ]
  rw [hsum]
  exact e1_ne_zero_of_ne (by norm_num)

end FirstOrderRhs

/-! ### Implicit residual helper lemmas -/

section ResidualHelpers

private lemma sum_kernel_smul_sub_eq_sub {N d : ℕ} (φ : ℝ → ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (∑ j : Fin N, φ ‖x j - x i‖ • (u - (w j - w i))) =
      totalKernelWeight φ x i • u - ∑ j : Fin N, φ ‖x j - x i‖ • (w j - w i) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, totalKernelWeight_apply]

private lemma sum_kernel_smul_sub_eq_smul_sub {N d : ℕ} {φ : ℝ → ℝ}
    {x w : Fin N → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hw : totalKernelWeight φ x i ≠ 0) :
    (∑ j : Fin N, φ ‖x j - x i‖ • (u - (w j - w i))) =
      totalKernelWeight φ x i •
        (u - ∑ j : Fin N, asymmetricInfluence φ x i j • (w j - w i)) := by
  rw [sum_kernel_smul_sub_eq_sub, smul_sub]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [asymmetricInfluence_apply, smul_smul, mul_div_cancel₀ _ hw]

private lemma sum_kernel_smul_sub_eq_zero_iff {N d : ℕ} {φ : ℝ → ℝ}
    {x w : Fin N → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hw : totalKernelWeight φ x i ≠ 0) :
    (∑ j : Fin N, φ ‖x j - x i‖ • (u - (w j - w i))) = 0 ↔
      u = ∑ j : Fin N, asymmetricInfluence φ x i j • (w j - w i) := by
  rw [sum_kernel_smul_sub_eq_smul_sub hw, smul_eq_zero, or_iff_right hw, sub_eq_zero]

private lemma sum_smul_sum_kernel_sub {N d K : ℕ} (c : Fin K → ℝ) (ξ : Fin K → ℝ → ℝ)
    (x w : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (∑ k : Fin K, c k • ∑ j : Fin N, ξ k ‖x j - x i‖ • (u - (w j - w i))) =
      ∑ j : Fin N, (∑ k : Fin K, c k * ξ k ‖x j - x i‖) • (u - (w j - w i)) := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]

end ResidualHelpers

/-! ### First-order implicit residual and ODE solution predicate -/

section FirstOrderImplicit

variable {N d : ℕ}

/-- Repaired first-order implicit Motsch–Tadmor residual
$\sum_{j=1}^N \phi(\|x_j - x_i\|)(v_i - (x_j - x_i))$, obtained by clearing the normalization
denominator `totalKernelWeight φ x i`. -/
noncomputable def implicitFirstOrderResidual (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x j - x i))

lemma implicitFirstOrderResidual_def (φ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitFirstOrderResidual φ x v =
      fun i ↦ ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x j - x i)) := by rfl

@[simp, grind =]
lemma implicitFirstOrderResidual_apply (φ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    implicitFirstOrderResidual φ x v i =
      ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x j - x i)) := by rfl

@[simp, grind =]
lemma implicitFirstOrderResidual_zero (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitFirstOrderResidual 0 x v = 0 := by
  ext i
  simp

@[simp, grind =]
lemma implicitFirstOrderResidual_add (φ ψ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitFirstOrderResidual (φ + ψ) x v =
      implicitFirstOrderResidual φ x v + implicitFirstOrderResidual ψ x v := by
  ext i
  simp [add_smul, Finset.sum_add_distrib]

@[simp, grind =]
lemma implicitFirstOrderResidual_smul (a : ℝ) (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitFirstOrderResidual (a • φ) x v = a • implicitFirstOrderResidual φ x v := by
  ext i
  simp [smul_smul, Finset.smul_sum]

/-- Decomposition of `MotschTadmor.implicitFirstOrderResidual` into total-weight scaling of
`v i` minus the unnormalized interaction sum. -/
theorem implicitFirstOrderResidual_eq_sub (φ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    implicitFirstOrderResidual φ x v i =
      totalKernelWeight φ x i • v i - ∑ j : Fin N, φ ‖x j - x i‖ • (x j - x i) :=
  sum_kernel_smul_sub_eq_sub φ x x (v i) i

/-- Factored form of `MotschTadmor.implicitFirstOrderResidual` when
`totalKernelWeight φ x i ≠ 0`. -/
theorem implicitFirstOrderResidual_eq_smul_sub {φ : ℝ → ℝ}
    {x v : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hw : totalKernelWeight φ x i ≠ 0) :
    implicitFirstOrderResidual φ x v i =
      totalKernelWeight φ x i • (v i - motschTadmorRhs φ x i) := by
  simpa only [implicitFirstOrderResidual_apply, motschTadmorRhs_apply] using
    sum_kernel_smul_sub_eq_smul_sub hw

/-- When `totalKernelWeight φ x i ≠ 0`, vanishing of the implicit residual is equivalent to the
explicit Motsch–Tadmor ODE equation `v i = motschTadmorRhs φ x i`. -/
theorem implicitFirstOrderResidual_eq_zero_iff {φ : ℝ → ℝ}
    {x v : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hw : totalKernelWeight φ x i ≠ 0) :
    implicitFirstOrderResidual φ x v i = 0 ↔ v i = motschTadmorRhs φ x i := by
  simpa only [implicitFirstOrderResidual_apply, motschTadmorRhs_apply] using
    sum_kernel_smul_sub_eq_zero_iff hw

/-- Linearity of `MotschTadmor.implicitFirstOrderResidual` in finite basis expansions
$\phi = \sum_{k=1}^K c_k \xi_k$. -/
theorem implicitFirstOrderResidual_sum_smul {K : ℕ} (c : Fin K → ℝ) (ξ : Fin K → ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (∑ k : Fin K, c k • implicitFirstOrderResidual (ξ k) x v i) =
      implicitFirstOrderResidual (fun r ↦ ∑ k : Fin K, c k * ξ k r) x v i :=
  sum_smul_sum_kernel_sub c ξ x x (v i) i

/-- First-order implicit residual variant using `v i - (x i - x j)` instead of
`v i - (x j - x i)`, formalizing the reversed relative-position sign bug. -/
noncomputable def sourcePrintedImplicitFirstOrderResidual (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x i - x j))

lemma sourcePrintedImplicitFirstOrderResidual_def (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedImplicitFirstOrderResidual φ x v =
      fun i ↦ ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x i - x j)) := by rfl

@[simp, grind =]
lemma sourcePrintedImplicitFirstOrderResidual_apply (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sourcePrintedImplicitFirstOrderResidual φ x v i =
      ∑ j : Fin N, φ ‖x j - x i‖ • (v i - (x i - x j)) := by rfl

@[simp, grind =]
lemma sourcePrintedImplicitFirstOrderResidual_zero (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedImplicitFirstOrderResidual 0 x v = 0 := by
  ext i
  simp

/-- Pointwise first-order Motsch–Tadmor ODE condition at time $t$: every agent has nonzero total
kernel weight and satisfies $\dot{x}_i(t) = v_i(t)$ equal to `motschTadmorRhs φ (x t) i`. -/
def IsFirstOrderMotschTadmorAt (φ : ℝ → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  ∀ i : Fin N,
    totalKernelWeight φ (x t) i ≠ 0 ∧
      HasDerivAt (fun s ↦ x s i) (v t i) t ∧
      v t i = motschTadmorRhs φ (x t) i

lemma isFirstOrderMotschTadmorAt_def (φ : ℝ → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsFirstOrderMotschTadmorAt φ x v t =
      (∀ i : Fin N,
        totalKernelWeight φ (x t) i ≠ 0 ∧
          HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          v t i = motschTadmorRhs φ (x t) i) := by rfl

@[simp, grind =]
lemma isFirstOrderMotschTadmorAt_iff {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    IsFirstOrderMotschTadmorAt φ x v t ↔
      ∀ i : Fin N,
        totalKernelWeight φ (x t) i ≠ 0 ∧
          HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          v t i = motschTadmorRhs φ (x t) i := by rfl

lemma IsFirstOrderMotschTadmorAt.totalKernelWeight_ne_zero {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsFirstOrderMotschTadmorAt φ x v t) (i : Fin N) :
    totalKernelWeight φ (x t) i ≠ 0 :=
  (h i).1

lemma IsFirstOrderMotschTadmorAt.hasDerivAt {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsFirstOrderMotschTadmorAt φ x v t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (v t i) t :=
  (h i).2.1

lemma IsFirstOrderMotschTadmorAt.eq_motschTadmorRhs {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsFirstOrderMotschTadmorAt φ x v t) (i : Fin N) :
    v t i = motschTadmorRhs φ (x t) i :=
  (h i).2.2

/-- First-order Motsch–Tadmor ODE solution predicate on a time set `tSet : Set ℝ`. -/
def IsFirstOrderMotschTadmorSolution (φ : ℝ → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (tSet : Set ℝ) : Prop :=
  ∀ t ∈ tSet,
    ∀ i : Fin N,
      totalKernelWeight φ (x t) i ≠ 0 ∧
        HasDerivAt (fun s ↦ x s i) (v t i) t ∧
        v t i = motschTadmorRhs φ (x t) i

lemma isFirstOrderMotschTadmorSolution_def (φ : ℝ → ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (tSet : Set ℝ) :
    IsFirstOrderMotschTadmorSolution φ x v tSet =
      (∀ t ∈ tSet,
        ∀ i : Fin N,
          totalKernelWeight φ (x t) i ≠ 0 ∧
            HasDerivAt (fun s ↦ x s i) (v t i) t ∧
            v t i = motschTadmorRhs φ (x t) i) := by rfl

@[simp, grind =]
lemma isFirstOrderMotschTadmorSolution_iff {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ} :
    IsFirstOrderMotschTadmorSolution φ x v tSet ↔
      ∀ t ∈ tSet,
        ∀ i : Fin N,
          totalKernelWeight φ (x t) i ≠ 0 ∧
            HasDerivAt (fun s ↦ x s i) (v t i) t ∧
            v t i = motschTadmorRhs φ (x t) i := by rfl

lemma isFirstOrderMotschTadmorSolution_iff_forall_at {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ} :
    IsFirstOrderMotschTadmorSolution φ x v tSet ↔
      ∀ t ∈ tSet, IsFirstOrderMotschTadmorAt φ x v t := by rfl

lemma IsFirstOrderMotschTadmorSolution.at {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ}
    (h : IsFirstOrderMotschTadmorSolution φ x v tSet) {t : ℝ} (ht : t ∈ tSet) :
    IsFirstOrderMotschTadmorAt φ x v t :=
  h t ht

lemma IsFirstOrderMotschTadmorSolution.mono {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet sSet : Set ℝ}
    (h : IsFirstOrderMotschTadmorSolution φ x v tSet) (hs : sSet ⊆ tSet) :
    IsFirstOrderMotschTadmorSolution φ x v sSet :=
  fun t ht ↦ h t (hs ht)

/-- Pointwise vanishing of `MotschTadmor.implicitFirstOrderResidual` along a first-order
Motsch–Tadmor solution at time $t$. -/
theorem implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorAt {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsFirstOrderMotschTadmorAt φ x v t) (i : Fin N) :
    implicitFirstOrderResidual φ (x t) (v t) i = 0 :=
  (implicitFirstOrderResidual_eq_zero_iff (h.totalKernelWeight_ne_zero i)).mpr
    (h.eq_motschTadmorRhs i)

/-- Every first-order Motsch–Tadmor solution on `tSet` annihilates the repaired implicit
residual `MotschTadmor.implicitFirstOrderResidual` at every $t \in \mathrm{tSet}$ and agent $i$.
-/
theorem implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorSolution {φ : ℝ → ℝ}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ}
    (h : IsFirstOrderMotschTadmorSolution φ x v tSet) {t : ℝ} (ht : t ∈ tSet) (i : Fin N) :
    implicitFirstOrderResidual φ (x t) (v t) i = 0 :=
  implicitFirstOrderResidual_eq_zero_of_isFirstOrderMotschTadmorAt (h.at ht) i

/-- Non-vacuity witness for `MotschTadmor.IsFirstOrderMotschTadmorSolution`: an explicit
globally defined, collision-free, non-stationary $2$-agent $1$D trajectory on `Set.univ` with a
strictly positive kernel. -/
theorem exists_isFirstOrderMotschTadmorSolution_fin_two :
    ∃ (φ : ℝ → ℝ) (x v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ r, 0 < φ r) ∧
      (∀ t, x t 0 ≠ x t 1) ∧
      IsFirstOrderMotschTadmorSolution φ x v Set.univ := by
  let φ : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ ![e1 (-Real.exp (-t)), e1 (Real.exp (-t))]
  let v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ ![e1 (Real.exp (-t)), e1 (-Real.exp (-t))]
  refine ⟨φ, x, v, fun _ ↦ zero_lt_one, fun t h ↦ ?_, fun t _ ↦ ?_⟩
  · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    have hexp : Real.exp (-t) > 0 := Real.exp_pos _
    simp [x, e1] at hcoord
    linarith
  · rw [Fin.forall_fin_two]
    have hw : ∀ i, totalKernelWeight φ (x t) i = 2 := by
      intro i
      simp [totalKernelWeight_apply, φ]
    refine ⟨⟨by rw [hw]; norm_num, ?_, ?_⟩, ⟨by rw [hw]; norm_num, ?_, ?_⟩⟩
    · simpa [x, v] using hasDerivAt_e1 (hasDerivAt_neg_neg_exp t)
    · simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, hw, Fin.sum_univ_two,
        x, v, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add, φ]
      congr 1
      ring
    · simpa [x, v] using hasDerivAt_e1 (hasDerivAt_neg_exp t)
    · simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, hw, Fin.sum_univ_two,
        x, v, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add, φ]
      congr 1
      ring

end FirstOrderImplicit

/-! ### Second-order Cucker–Smale Motsch–Tadmor system -/

section SecondOrder

variable {N d : ℕ}

/-- Second-order Cucker–Smale Motsch–Tadmor right-hand side
$\sum_{j=1}^N a_t(i, j)(v_j - v_i)$. -/
noncomputable def cuckerSmaleMotschTadmorRhs (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, asymmetricInfluence φ x i j • (v j - v i)

lemma cuckerSmaleMotschTadmorRhs_def (φ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleMotschTadmorRhs φ x v =
      fun i ↦ ∑ j : Fin N, asymmetricInfluence φ x i j • (v j - v i) := by rfl

@[simp, grind =]
lemma cuckerSmaleMotschTadmorRhs_apply (φ : ℝ → ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    cuckerSmaleMotschTadmorRhs φ x v i =
      ∑ j : Fin N, asymmetricInfluence φ x i j • (v j - v i) := by rfl

@[simp, grind =]
lemma cuckerSmaleMotschTadmorRhs_zero (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleMotschTadmorRhs 0 x v = 0 := by
  ext i
  simp

/-- Scaling invariance of `MotschTadmor.cuckerSmaleMotschTadmorRhs` under nonzero kernel
scaling. -/
theorem cuckerSmaleMotschTadmorRhs_smul {a : ℝ} (ha : a ≠ 0) (φ : ℝ → ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    cuckerSmaleMotschTadmorRhs (a • φ) x v i = cuckerSmaleMotschTadmorRhs φ x v i := by
  simp only [cuckerSmaleMotschTadmorRhs_apply, asymmetricInfluence_smul ha]

/-- Repaired second-order implicit Cucker–Smale Motsch–Tadmor residual
$\sum_{j=1}^N \phi(\|x_j - x_i\|)(m_i a_i - (v_j - v_i))$. -/
noncomputable def implicitSecondOrderResidual (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v j - v i))

lemma implicitSecondOrderResidual_def (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitSecondOrderResidual m φ x v a =
      fun i ↦ ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v j - v i)) := by rfl

@[simp, grind =]
lemma implicitSecondOrderResidual_apply (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    implicitSecondOrderResidual m φ x v a i =
      ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v j - v i)) := by rfl

@[simp, grind =]
lemma implicitSecondOrderResidual_zero (m : Fin N → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitSecondOrderResidual m 0 x v a = 0 := by
  ext i
  simp

@[simp, grind =]
lemma implicitSecondOrderResidual_add (m : Fin N → ℝ) (φ ψ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitSecondOrderResidual m (φ + ψ) x v a =
      implicitSecondOrderResidual m φ x v a + implicitSecondOrderResidual m ψ x v a := by
  ext i
  simp [add_smul, Finset.sum_add_distrib]

@[simp, grind =]
lemma implicitSecondOrderResidual_smul (m : Fin N → ℝ) (c : ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    implicitSecondOrderResidual m (c • φ) x v a = c • implicitSecondOrderResidual m φ x v a := by
  ext i
  simp [smul_smul, Finset.smul_sum]

/-- Decomposition of `MotschTadmor.implicitSecondOrderResidual` into total-weight scaling of
`m i • a i` minus the unnormalized velocity-alignment sum. -/
theorem implicitSecondOrderResidual_eq_sub (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    implicitSecondOrderResidual m φ x v a i =
      totalKernelWeight φ x i • (m i • a i) -
        ∑ j : Fin N, φ ‖x j - x i‖ • (v j - v i) :=
  sum_kernel_smul_sub_eq_sub φ x v (m i • a i) i

/-- Factored form of `MotschTadmor.implicitSecondOrderResidual` when
`totalKernelWeight φ x i ≠ 0`. -/
theorem implicitSecondOrderResidual_eq_smul_sub {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hw : totalKernelWeight φ x i ≠ 0) :
    implicitSecondOrderResidual m φ x v a i =
      totalKernelWeight φ x i • (m i • a i - cuckerSmaleMotschTadmorRhs φ x v i) := by
  simpa only [implicitSecondOrderResidual_apply, cuckerSmaleMotschTadmorRhs_apply] using
    sum_kernel_smul_sub_eq_smul_sub hw

/-- When `totalKernelWeight φ x i ≠ 0`, vanishing of `MotschTadmor.implicitSecondOrderResidual`
is equivalent to the second-order Cucker–Smale Motsch–Tadmor equation
`m i • a i = cuckerSmaleMotschTadmorRhs φ x v i`. -/
theorem implicitSecondOrderResidual_eq_zero_iff {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} (hw : totalKernelWeight φ x i ≠ 0) :
    implicitSecondOrderResidual m φ x v a i = 0 ↔
      m i • a i = cuckerSmaleMotschTadmorRhs φ x v i := by
  simpa only [implicitSecondOrderResidual_apply, cuckerSmaleMotschTadmorRhs_apply] using
    sum_kernel_smul_sub_eq_zero_iff hw

/-- Linearity of `MotschTadmor.implicitSecondOrderResidual` in finite basis expansions
$\phi = \sum_{k=1}^K c_k \xi_k$. -/
theorem implicitSecondOrderResidual_sum_smul {K : ℕ} (m : Fin N → ℝ) (c : Fin K → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (∑ k : Fin K, c k • implicitSecondOrderResidual m (ξ k) x v a i) =
      implicitSecondOrderResidual m (fun r ↦ ∑ k : Fin K, c k * ξ k r) x v a i :=
  sum_smul_sum_kernel_sub c ξ x v (m i • a i) i

/-- Second-order implicit residual variant using `m i • a i - (v i - v j)` instead of
`m i • a i - (v j - v i)`, formalizing the reversed relative-velocity sign bug. -/
noncomputable def sourcePrintedImplicitSecondOrderResidual (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v i - v j))

lemma sourcePrintedImplicitSecondOrderResidual_def (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedImplicitSecondOrderResidual m φ x v a =
      fun i ↦ ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v i - v j)) := by rfl

@[simp, grind =]
lemma sourcePrintedImplicitSecondOrderResidual_apply (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sourcePrintedImplicitSecondOrderResidual m φ x v a i =
      ∑ j : Fin N, φ ‖x j - x i‖ • (m i • a i - (v i - v j)) := by rfl

@[simp, grind =]
lemma sourcePrintedImplicitSecondOrderResidual_zero (m : Fin N → ℝ)
    (x v a : Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedImplicitSecondOrderResidual m 0 x v a = 0 := by
  ext i
  simp

/-- Pointwise second-order Cucker–Smale Motsch–Tadmor ODE condition at time $t$. -/
def IsSecondOrderMotschTadmorAt (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  ∀ i : Fin N,
    totalKernelWeight φ (x t) i ≠ 0 ∧
      HasDerivAt (fun s ↦ x s i) (v t i) t ∧
      HasDerivAt (fun s ↦ v s i) (a t i) t ∧
      m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i

lemma isSecondOrderMotschTadmorAt_def (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsSecondOrderMotschTadmorAt m φ x v a t =
      (∀ i : Fin N,
        totalKernelWeight φ (x t) i ≠ 0 ∧
          HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          HasDerivAt (fun s ↦ v s i) (a t i) t ∧
          m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i) := by rfl

@[simp, grind =]
lemma isSecondOrderMotschTadmorAt_iff {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    IsSecondOrderMotschTadmorAt m φ x v a t ↔
      ∀ i : Fin N,
        totalKernelWeight φ (x t) i ≠ 0 ∧
          HasDerivAt (fun s ↦ x s i) (v t i) t ∧
          HasDerivAt (fun s ↦ v s i) (a t i) t ∧
          m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i := by rfl

lemma IsSecondOrderMotschTadmorAt.totalKernelWeight_ne_zero {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsSecondOrderMotschTadmorAt m φ x v a t) (i : Fin N) :
    totalKernelWeight φ (x t) i ≠ 0 :=
  (h i).1

lemma IsSecondOrderMotschTadmorAt.hasDerivAt_pos {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsSecondOrderMotschTadmorAt m φ x v a t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (v t i) t :=
  (h i).2.1

lemma IsSecondOrderMotschTadmorAt.hasDerivAt_vel {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsSecondOrderMotschTadmorAt m φ x v a t) (i : Fin N) :
    HasDerivAt (fun s ↦ v s i) (a t i) t :=
  (h i).2.2.1

lemma IsSecondOrderMotschTadmorAt.eq_cuckerSmaleMotschTadmorRhs {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsSecondOrderMotschTadmorAt m φ x v a t) (i : Fin N) :
    m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i :=
  (h i).2.2.2

/-- Second-order Cucker–Smale Motsch–Tadmor ODE solution predicate on a time set `tSet : Set ℝ`.
-/
def IsSecondOrderMotschTadmorSolution (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (tSet : Set ℝ) : Prop :=
  ∀ t ∈ tSet,
    ∀ i : Fin N,
      totalKernelWeight φ (x t) i ≠ 0 ∧
        HasDerivAt (fun s ↦ x s i) (v t i) t ∧
        HasDerivAt (fun s ↦ v s i) (a t i) t ∧
        m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i

lemma isSecondOrderMotschTadmorSolution_def (m : Fin N → ℝ) (φ : ℝ → ℝ)
    (x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (tSet : Set ℝ) :
    IsSecondOrderMotschTadmorSolution m φ x v a tSet =
      (∀ t ∈ tSet,
        ∀ i : Fin N,
          totalKernelWeight φ (x t) i ≠ 0 ∧
            HasDerivAt (fun s ↦ x s i) (v t i) t ∧
            HasDerivAt (fun s ↦ v s i) (a t i) t ∧
            m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i) := by rfl

@[simp, grind =]
lemma isSecondOrderMotschTadmorSolution_iff {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ} :
    IsSecondOrderMotschTadmorSolution m φ x v a tSet ↔
      ∀ t ∈ tSet,
        ∀ i : Fin N,
          totalKernelWeight φ (x t) i ≠ 0 ∧
            HasDerivAt (fun s ↦ x s i) (v t i) t ∧
            HasDerivAt (fun s ↦ v s i) (a t i) t ∧
            m i • a t i = cuckerSmaleMotschTadmorRhs φ (x t) (v t) i := by rfl

lemma isSecondOrderMotschTadmorSolution_iff_forall_at {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ} :
    IsSecondOrderMotschTadmorSolution m φ x v a tSet ↔
      ∀ t ∈ tSet, IsSecondOrderMotschTadmorAt m φ x v a t := by rfl

lemma IsSecondOrderMotschTadmorSolution.at {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ}
    (h : IsSecondOrderMotschTadmorSolution m φ x v a tSet) {t : ℝ} (ht : t ∈ tSet) :
    IsSecondOrderMotschTadmorAt m φ x v a t :=
  h t ht

lemma IsSecondOrderMotschTadmorSolution.mono {m : Fin N → ℝ} {φ : ℝ → ℝ}
    {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet sSet : Set ℝ}
    (h : IsSecondOrderMotschTadmorSolution m φ x v a tSet) (hs : sSet ⊆ tSet) :
    IsSecondOrderMotschTadmorSolution m φ x v a sSet :=
  fun t ht ↦ h t (hs ht)

/-- Pointwise vanishing of `MotschTadmor.implicitSecondOrderResidual` along a second-order
Cucker–Smale Motsch–Tadmor solution at time $t$. -/
theorem implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorAt {m : Fin N → ℝ}
    {φ : ℝ → ℝ} {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h : IsSecondOrderMotschTadmorAt m φ x v a t) (i : Fin N) :
    implicitSecondOrderResidual m φ (x t) (v t) (a t) i = 0 :=
  (implicitSecondOrderResidual_eq_zero_iff (h.totalKernelWeight_ne_zero i)).mpr
    (h.eq_cuckerSmaleMotschTadmorRhs i)

/-- Every second-order Cucker–Smale Motsch–Tadmor solution on `tSet` annihilates the repaired
implicit residual `MotschTadmor.implicitSecondOrderResidual` at every $t \in \mathrm{tSet}$ and
agent $i$. -/
theorem implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorSolution {m : Fin N → ℝ}
    {φ : ℝ → ℝ} {x v a : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {tSet : Set ℝ}
    (h : IsSecondOrderMotschTadmorSolution m φ x v a tSet) {t : ℝ} (ht : t ∈ tSet) (i : Fin N) :
    implicitSecondOrderResidual m φ (x t) (v t) (a t) i = 0 :=
  implicitSecondOrderResidual_eq_zero_of_isSecondOrderMotschTadmorAt (h.at ht) i

/-- Non-vacuity witness for `MotschTadmor.IsSecondOrderMotschTadmorSolution`: an explicit
globally defined, collision-free, non-stationary $2$-agent $1$D trajectory on `Set.univ` with
positive masses and a strictly positive kernel. -/
theorem exists_isSecondOrderMotschTadmorSolution_fin_two :
    ∃ (m : Fin 2 → ℝ) (φ : ℝ → ℝ) (x v a : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 < m i) ∧
      (∀ r, 0 < φ r) ∧
      (∀ t, x t 0 ≠ x t 1 ∧ v t 0 ≠ v t 1) ∧
      IsSecondOrderMotschTadmorSolution m φ x v a Set.univ := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun _ ↦ 1
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ ![e1 (-Real.exp (-t)), e1 (Real.exp (-t))]
  let v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ ![e1 (Real.exp (-t)), e1 (-Real.exp (-t))]
  let a : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ ![e1 (-Real.exp (-t)), e1 (Real.exp (-t))]
  refine ⟨m, φ, x, v, a, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun t ↦ ?_, fun t _ ↦ ?_⟩
  · have hexp : Real.exp (-t) > 0 := Real.exp_pos _
    constructor <;> intro h
    · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
      simp [x, e1] at hcoord
      linarith
    · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
      simp [v, e1] at hcoord
      linarith
  · rw [Fin.forall_fin_two]
    have hw : ∀ i, totalKernelWeight φ (x t) i = 2 := by
      intro i
      simp [totalKernelWeight_apply, φ]
    refine ⟨⟨by rw [hw]; norm_num, ?_, ?_, ?_⟩, ⟨by rw [hw]; norm_num, ?_, ?_, ?_⟩⟩
    · simpa [x, v] using hasDerivAt_e1 (hasDerivAt_neg_neg_exp t)
    · simpa [v, a] using hasDerivAt_e1 (hasDerivAt_neg_exp t)
    · simp only [cuckerSmaleMotschTadmorRhs_apply, asymmetricInfluence_apply, hw,
        Fin.sum_univ_two, m, v, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
        e1_sub, e1_smul, e1_add, φ]
      congr 1
      ring
    · simpa [x, v] using hasDerivAt_e1 (hasDerivAt_neg_exp t)
    · simpa [v, a] using hasDerivAt_e1 (hasDerivAt_neg_neg_exp t)
    · simp only [cuckerSmaleMotschTadmorRhs_apply, asymmetricInfluence_apply, hw,
        Fin.sum_univ_two, m, v, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
        e1_sub, e1_smul, e1_add, φ]
      congr 1
      ring

end SecondOrder

/-! ### Compiling disproofs of source discrepancies -/

section ErrataDisproofs

/-- Counterexample to the reversed position-difference sign residual: there exist a strictly
positive kernel $\phi$ and a $2$-agent $1$D configuration $(x, v)$ satisfying
`totalKernelWeight φ x i ≠ 0` and `v i = motschTadmorRhs φ x i` for every agent $i$, yet
`sourcePrintedImplicitFirstOrderResidual φ x v ≠ 0`. -/
theorem erratum_newode_sign_disproof :
    ∃ (φ : ℝ → ℝ) (x v : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ r, 0 < φ r) ∧
      (∀ i, totalKernelWeight φ x i ≠ 0) ∧
      (∀ i, v i = motschTadmorRhs φ x i) ∧
      sourcePrintedImplicitFirstOrderResidual φ x v ≠ 0 := by
  let φ : ℝ → ℝ := fun _ ↦ 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 0, e1 1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 (1 / 2), e1 (-1 / 2)]
  refine ⟨φ, x, v, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    simp [totalKernelWeight_apply, φ]
  · rw [Fin.forall_fin_two]
    constructor
    · simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, totalKernelWeight_apply,
        Fin.sum_univ_two, x, v, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul,
        e1_add, φ]
      congr 1
      norm_num
    · simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, totalKernelWeight_apply,
        Fin.sum_univ_two, x, v, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul,
        e1_add, φ]
      congr 1
      norm_num
  · intro hzero
    have h0 := congrFun hzero 0
    have hcalc : sourcePrintedImplicitFirstOrderResidual φ x v 0 = e1 2 := by
      simp only [sourcePrintedImplicitFirstOrderResidual_apply, Fin.sum_univ_two, x, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, e1_sub, e1_add, φ]
      congr 1
      norm_num
    rw [hcalc] at h0
    exact e1_ne_zero_of_ne (by norm_num) h0

/-- Counterexample to the reversed relative-velocity sign residual: there exist positive masses
$m$, a strictly positive kernel $\phi$, and a $2$-agent $1$D state $(x, v, a)$ satisfying
`totalKernelWeight φ x i ≠ 0` and `m i • a i = cuckerSmaleMotschTadmorRhs φ x v i` for every
agent $i$, yet `sourcePrintedImplicitSecondOrderResidual m φ x v a ≠ 0`. -/
theorem erratum_eq_2ndOrder_sign_disproof :
    ∃ (m : Fin 2 → ℝ) (φ : ℝ → ℝ) (x v a : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 < m i) ∧
      (∀ r, 0 < φ r) ∧
      (∀ i, totalKernelWeight φ x i ≠ 0) ∧
      (∀ i, m i • a i = cuckerSmaleMotschTadmorRhs φ x v i) ∧
      sourcePrintedImplicitSecondOrderResidual m φ x v a ≠ 0 := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun _ ↦ 1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 0, e1 1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 0, e1 1]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 (1 / 2), e1 (-1 / 2)]
  refine ⟨m, φ, x, v, a, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    simp [totalKernelWeight_apply, φ]
  · rw [Fin.forall_fin_two]
    constructor
    · simp only [cuckerSmaleMotschTadmorRhs_apply, asymmetricInfluence_apply,
        totalKernelWeight_apply, Fin.sum_univ_two, m, v, a, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, e1_sub, e1_smul, e1_add, φ]
      congr 1
      norm_num
    · simp only [cuckerSmaleMotschTadmorRhs_apply, asymmetricInfluence_apply,
        totalKernelWeight_apply, Fin.sum_univ_two, m, v, a, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul, e1_sub, e1_smul, e1_add, φ]
      congr 1
      norm_num
  · intro hzero
    have h0 := congrFun hzero 0
    have hcalc : sourcePrintedImplicitSecondOrderResidual m φ x v a 0 = e1 2 := by
      simp only [sourcePrintedImplicitSecondOrderResidual_apply, Fin.sum_univ_two, m, v, a,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, e1_sub, e1_add, φ]
      congr 1
      norm_num
    rw [hcalc] at h0
    exact e1_ne_zero_of_ne (by norm_num) h0

/-- Diagonal-term normalization separation: for the constant kernel $\phi \equiv 1$ on $N = 2$
agents in $1$D, both the full weight `totalKernelWeight` and the off-diagonal weight
`totalKernelWeightOffDiag` are nonzero, yet `motschTadmorRhs` and `motschTadmorRhsOffDiag`
disagree at agent `0`. -/
theorem erratum_ode1_vs_1storderOD_diag_disproof :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i, totalKernelWeight (fun _ ↦ 1) x i ≠ 0) ∧
      (∀ i, totalKernelWeightOffDiag (fun _ ↦ 1) x i ≠ 0) ∧
      motschTadmorRhs (fun _ ↦ 1) x 0 ≠ motschTadmorRhsOffDiag (fun _ ↦ 1) x 0 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e1 0, e1 1]
  have hw_full : ∀ i, totalKernelWeight (fun _ ↦ 1) x i = 2 := by
    intro i
    simp [totalKernelWeight_apply]
  have hw_off : ∀ i, totalKernelWeightOffDiag (fun _ ↦ 1) x i = 1 := by
    intro i
    have h := totalKernelWeight_eq_totalKernelWeightOffDiag_add (fun _ ↦ 1) x i
    rw [hw_full i] at h
    linarith
  refine ⟨x, fun i ↦ by rw [hw_full i]; norm_num, fun i ↦ by rw [hw_off i]; norm_num, ?_⟩
  have h1 : motschTadmorRhs (fun _ ↦ 1) x 0 = e1 (1 / 2) := by
    simp only [motschTadmorRhs_apply, asymmetricInfluence_apply, hw_full, Fin.sum_univ_two, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add]
    congr 1
    norm_num
  have h2 : motschTadmorRhsOffDiag (fun _ ↦ 1) x 0 = e1 1 := by
    simp only [motschTadmorRhsOffDiag_apply, asymmetricInfluenceOffDiag_apply, hw_off,
      Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add]
    congr 1
    norm_num
  rw [h1, h2]
  intro h
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
  simp [e1] at hcoord

end ErrataDisproofs

end Papers.arxiv_2505_07068
