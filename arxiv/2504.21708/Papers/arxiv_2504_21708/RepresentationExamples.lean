module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21708.NewtonHenselExamples
public import Papers.arxiv_2504_21708.Representation

/-!
# Worked Examples for the Polynomial Representation Algorithm (Examples 3.2, 3.3, and Appendix A)

This module formalizes the concrete examples accompanying Section 3 and Appendix A of Thi Xuan Vu,
*Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`):
- Examples 3.2 and 3.3 (lines 605–611, 620–626):
  the bivariate Newton power-sum generators $(x_1 + x_2, x_1^2 + x_2^2)$ at the rank-deficient
  origin $(0, 0)$ (rank $1$) versus the generic point $(-1, 3)$ (rank $2$, determinant $8$).
- Appendix A (lines 910–970): the trivariate power-sum symmetric polynomial
  representation example for $h = x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3$ at
  $\alpha = (4, 6, 0)$, together with concrete division-free straight-line programs
  `appendixA_γ₁` (length $12$) and `appendixA_γ₂` (length $15$) and the joint non-vacuity witness
  `appendixA_theorem_1_1_and_3_4` instantiating `theorem_1_1_and_3_4`.

## Main declarations

- `Papers.«arxiv-2504.21708».example3_2_g`,
  `Papers.«arxiv-2504.21708».example3_2_eval_zero`,
  `Papers.«arxiv-2504.21708».example3_2_det_jacobiMatrixAt_zero`,
  `Papers.«arxiv-2504.21708».example3_2_rank_jacobiMatrixAt_zero`,
  `Papers.«arxiv-2504.21708».example3_2_notMem_fullRankLocus_zero`,
  `Papers.«arxiv-2504.21708».example3_3_det_jacobiMatrixAt`,
  `Papers.«arxiv-2504.21708».example3_3_rank_jacobiMatrixAt`,
  `Papers.«arxiv-2504.21708».example3_3_mem_fullRankLocus`,
  `Papers.«arxiv-2504.21708».example3_2_algebraicIndependent`.
- `Papers.«arxiv-2504.21708».appendixA_g`, `Papers.«arxiv-2504.21708».appendixA_h`,
  `Papers.«arxiv-2504.21708».appendixA_α`, `Papers.«arxiv-2504.21708».appendixA_f`,
  `Papers.«arxiv-2504.21708».appendixA_ℓ`, `Papers.«arxiv-2504.21708».appendixA_eval_g`,
  `Papers.«arxiv-2504.21708».appendixA_det_jacobiMatrixAt`,
  `Papers.«arxiv-2504.21708».appendixA_mem_fullRankLocus`,
  `Papers.«arxiv-2504.21708».appendixA_algebraicIndependent`,
  `Papers.«arxiv-2504.21708».appendixA_aeval_f_eq_h`,
  `Papers.«arxiv-2504.21708».appendixA_shifted_f_eq_ℓ`,
  `Papers.«arxiv-2504.21708».appendixA_unshifted_ℓ_eq_f`,
  `Papers.«arxiv-2504.21708».appendixA_representationShiftedPoly_eq_ℓ`,
  `Papers.«arxiv-2504.21708».appendixA_representationAlg_eq_f`,
  `Papers.«arxiv-2504.21708».appendixA_γ₁`, `Papers.«arxiv-2504.21708».appendixA_γ₁_def`,
  `Papers.«arxiv-2504.21708».appendixA_γ₁_computesFamily`,
  `Papers.«arxiv-2504.21708».appendixA_γ₂`, `Papers.«arxiv-2504.21708».appendixA_γ₂_def`,
  `Papers.«arxiv-2504.21708».appendixA_γ₂_computesPoly`,
  `Papers.«arxiv-2504.21708».appendixA_theorem_1_1_and_3_4`.

## Source correspondence

- `main.tex`:
  - Example 3.2 (lines 605–611) & Example 3.3 (lines 620–626).
  - Appendix A (lines 910–970) and Theorems 1.1 / 3.4 (lines 242–252, 643–718).
-/

public section

namespace Papers.arxiv_2504_21708

open Matrix

/-! ### 1. Examples 3.2 and 3.3: Newton Power Sums at $(0, 0)$ vs. $(-1, 3)$ -/

section Examples3_2And3_3

/-- The bivariate Newton power-sum generators $g = (x_1 + x_2, x_1^2 + x_2^2) \in
\mathbb{Q}[x_1, x_2]^2$. -/
noncomputable def example3_2_g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2]

/-- Definitional expansion of `example3_2_g`. -/
theorem example3_2_g_def :
    example3_2_g =
      ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2] := by
  rfl

/-- First generator $g_1 = x_1 + x_2$ of `example3_2_g`. -/
@[simp, grind =] theorem example3_2_g_zero :
    example3_2_g 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := by rfl

/-- Second generator $g_2 = x_1^2 + x_2^2$ of `example3_2_g`. -/
@[simp, grind =] theorem example3_2_g_one :
    example3_2_g 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by rfl

/-- The origin $\alpha = (0, 0) \in \mathbb{Q}^2$ is a common zero of $g_1$ and $g_2$. -/
theorem example3_2_eval_zero (i : Fin 2) :
    MvPolynomial.eval (0 : Fin 2 → ℚ) (example3_2_g i) = 0 := by
  fin_cases i <;> simp [example3_2_g]

/-- The Jacobian matrix of `example3_2_g` at $\alpha = (0, 0)$ is
$\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. -/
theorem example3_2_jacobiMatrixAt_zero :
    TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ) = !![(1 : ℚ), 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.jacobiMatrixAt_apply, example3_2_g, MvPolynomial.pderiv_X, sq]

/-- The Jacobian determinant of `example3_2_g` at $\alpha = (0, 0)$ is $0$. -/
theorem example3_2_det_jacobiMatrixAt_zero :
    (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).det = 0 := by
  rw [example3_2_jacobiMatrixAt_zero, Matrix.det_fin_two]; norm_num

/-- The origin $(0, 0) \in \mathbb{Q}^2$ does not belong to `fullRankLocus example3_2_g`. -/
theorem example3_2_notMem_fullRankLocus_zero :
    (0 : Fin 2 → ℚ) ∉ fullRankLocus example3_2_g := by
  rw [mem_fullRankLocus_iff, example3_2_det_jacobiMatrixAt_zero]; exact not_not.mpr rfl

/-- The Jacobian matrix of `example3_2_g` at $\alpha = (0, 0)$ has rank $1 < 2$. -/
theorem example3_2_rank_jacobiMatrixAt_zero :
    (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).rank = 1 := by
  have hle1 : (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).rank ≤ 1 := by
    have hsupp : Function.support
        (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).row ⊆ ({0} : Finset (Fin 2)) := by
      intro i hi
      rw [Function.mem_support] at hi
      fin_cases i
      · simp
      · exfalso; apply hi; ext j; fin_cases j <;> simp [example3_2_jacobiMatrixAt_zero]
    simpa using (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).rank_le_card_of_support_subset
      ({0} : Finset (Fin 2)) hsupp
  have hne0 : (TauCeti.jacobiMatrixAt example3_2_g (0 : Fin 2 → ℚ)).rank ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    have h1 := congrFun (LinearMap.congr_fun h0 ![1, 0]) 0
    simp [Matrix.mulVec, dotProduct, example3_2_jacobiMatrixAt_zero] at h1
  omega

/-- At the generic point $\alpha = (-1, 3) \in \mathbb{Q}^2$, the Jacobian matrix of `example3_2_g`
is $\begin{pmatrix} 1 & 1 \\ -2 & 6 \end{pmatrix}$. -/
theorem example3_3_jacobiMatrixAt :
    TauCeti.jacobiMatrixAt example3_2_g example2_1_α = !![(1 : ℚ), 1; -2, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.jacobiMatrixAt_apply, example3_2_g, MvPolynomial.pderiv_X, sq] <;>
    norm_num

/-- At $\alpha = (-1, 3) \in \mathbb{Q}^2$, the Jacobian determinant of `example3_2_g` equals
$8 \neq 0$. -/
theorem example3_3_det_jacobiMatrixAt :
    (TauCeti.jacobiMatrixAt example3_2_g example2_1_α).det = 8 := by
  rw [example3_3_jacobiMatrixAt, Matrix.det_fin_two]; norm_num

/-- The point $\alpha = (-1, 3)$ lies in `fullRankLocus example3_2_g`. -/
theorem example3_3_mem_fullRankLocus :
    example2_1_α ∈ fullRankLocus example3_2_g := by
  rw [mem_fullRankLocus_iff, example3_3_det_jacobiMatrixAt]; norm_num

/-- At $\alpha = (-1, 3)$, the Jacobian matrix of `example3_2_g` has full rank $2$. -/
theorem example3_3_rank_jacobiMatrixAt :
    (TauCeti.jacobiMatrixAt example3_2_g example2_1_α).rank = 2 :=
  (rank_jacobiMatrixAt_eq_iff_det_ne_zero example3_2_g example2_1_α).mpr
    (mem_fullRankLocus_iff.mp example3_3_mem_fullRankLocus)

/-- The bivariate Newton power sums `example3_2_g` $= (x_1 + x_2, x_1^2 + x_2^2)$ are algebraically
independent over $\mathbb{Q}$. -/
theorem example3_2_algebraicIndependent :
    AlgebraicIndependent ℚ example3_2_g :=
  (algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero example3_2_g).mpr
    ⟨example2_1_α, mem_fullRankLocus_iff.mp example3_3_mem_fullRankLocus⟩

end Examples3_2And3_3

/-! ### 2. Appendix A: Trivariate Power-Sum Worked Example -/

section AppendixA

/-- The trivariate power-sum generators
$g = (x_1 + x_2 + x_3, x_1^2 + x_2^2 + x_3^2, x_1^3 + x_2^3 + x_3^3) \in
\mathbb{Q}[x_1, x_2, x_3]^3$ from Appendix A. -/
noncomputable def appendixA_g : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2,
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3]

/-- Definitional expansion of `appendixA_g`. -/
theorem appendixA_g_def :
    appendixA_g =
      ![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2,
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2,
        MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3] := by rfl

/-- First power sum $g_1 = x_1 + x_2 + x_3$ of `appendixA_g`. -/
@[simp, grind =] theorem appendixA_g_zero :
    appendixA_g 0 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by rfl

/-- Second power sum $g_2 = x_1^2 + x_2^2 + x_3^2$ of `appendixA_g`. -/
@[simp, grind =] theorem appendixA_g_one :
    appendixA_g 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 := by rfl

/-- Third power sum $g_3 = x_1^3 + x_2^3 + x_3^3$ of `appendixA_g`. -/
@[simp, grind =] theorem appendixA_g_two :
    appendixA_g 2 = MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 := by rfl

/-- The symmetric polynomial
$h = x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3 \in \mathbb{Q}[x_1, x_2, x_3]$ from
Appendix A. -/
noncomputable def appendixA_h : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 -
    MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2

/-- Definitional expansion of `appendixA_h`. -/
theorem appendixA_h_def :
    appendixA_h =
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 -
        MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
        MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 := by rfl

/-- The chosen generic base point $\alpha = (4, 6, 0) \in \mathbb{Q}^3$ in Appendix A. -/
def appendixA_α : Fin 3 → ℚ := ![4, 6, 0]

/-- The target representing polynomial
$f = -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3 \in \mathbb{Q}[u_1, u_2, u_3]$ from
Appendix A. -/
noncomputable def appendixA_f : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.X 0 +
    MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2

/-- Definitional expansion of `appendixA_f`. -/
theorem appendixA_f_def :
    appendixA_f =
      MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 +
        MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2 := by rfl

/-- The intermediate shifted representation polynomial
$\ell = -\frac{1}{3} u_1^3 - 10 u_1^2 + u_1 u_2 - 49 u_1 + 10 u_2 + \frac{1}{3} u_3 + 270 \in
\mathbb{Q}[u_1, u_2, u_3]$ from Appendix A. -/
noncomputable def appendixA_ℓ : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 -
    MvPolynomial.C 10 * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C 49 * MvPolynomial.X 0 +
    MvPolynomial.C 10 * MvPolynomial.X 1 +
    MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2 +
    MvPolynomial.C 270

/-- Definitional expansion of `appendixA_ℓ`. -/
private theorem appendixA_ℓ_def :
    appendixA_ℓ =
      MvPolynomial.C (-1 / 3 : ℚ) * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C 10 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C 49 * MvPolynomial.X 0 +
        MvPolynomial.C 10 * MvPolynomial.X 1 +
        MvPolynomial.C (1 / 3 : ℚ) * MvPolynomial.X 2 +
        MvPolynomial.C 270 := by rfl

/-- Evaluating the generators `appendixA_g` at $\alpha = (4, 6, 0)$ yields
$(c_1, c_2, c_3) = (10, 52, 280)$. -/
theorem appendixA_eval_g :
    (fun i ↦ MvPolynomial.eval appendixA_α (appendixA_g i)) = ![(10 : ℚ), 52, 280] := by
  funext i; fin_cases i <;> simp [appendixA_g, appendixA_α] <;> norm_num

/-- The Jacobian matrix of `appendixA_g` at $\alpha = (4, 6, 0)$ is
$\begin{pmatrix} 1 & 1 & 1 \\ 8 & 12 & 0 \\ 48 & 108 & 0 \end{pmatrix}$. -/
theorem appendixA_jacobiMatrixAt :
    TauCeti.jacobiMatrixAt appendixA_g appendixA_α =
      !![(1 : ℚ), 1, 1; 8, 12, 0; 48, 108, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.jacobiMatrixAt_apply, appendixA_g, appendixA_α, MvPolynomial.pderiv_X,
      pow_succ, pow_zero] <;>
    norm_num

/-- The Jacobian determinant of `appendixA_g` at $\alpha = (4, 6, 0)$ is $288 \neq 0$. -/
theorem appendixA_det_jacobiMatrixAt :
    (TauCeti.jacobiMatrixAt appendixA_g appendixA_α).det = 288 := by
  rw [appendixA_jacobiMatrixAt, Matrix.det_fin_three]; norm_num

/-- The base point $\alpha = (4, 6, 0)$ lies in `fullRankLocus appendixA_g`. -/
theorem appendixA_mem_fullRankLocus :
    appendixA_α ∈ fullRankLocus appendixA_g := by
  rw [mem_fullRankLocus_iff, appendixA_det_jacobiMatrixAt]; norm_num

/-- The trivariate power sums `appendixA_g` are algebraically independent over $\mathbb{Q}$. -/
theorem appendixA_algebraicIndependent :
    AlgebraicIndependent ℚ appendixA_g :=
  (algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero appendixA_g).mpr
    ⟨appendixA_α, mem_fullRankLocus_iff.mp appendixA_mem_fullRankLocus⟩

/-- Evaluating $f = -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3$ at
$(g_1, g_2, g_3)$ yields $h = x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3$. -/
theorem appendixA_aeval_f_eq_h :
    MvPolynomial.aeval appendixA_g appendixA_f = appendixA_h := by
  set X0 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  set X1 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  set X2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  set c : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (1 / 3 : ℚ)
  have hc : 3 * c = 1 := by
    dsimp [c]; rw [← map_ofNat MvPolynomial.C 3, ← map_mul, ← map_one MvPolynomial.C]
    congr 1; norm_num
  have hmc : (MvPolynomial.C (-1 / 3 : ℚ) : MvPolynomial (Fin 3) ℚ) = -c := by
    dsimp [c]; rw [← map_neg]; congr 1; norm_num
  have h2 : (MvPolynomial.C (2 : ℚ) : MvPolynomial (Fin 3) ℚ) = 2 := map_ofNat _ 2
  simp only [appendixA_f_def, appendixA_h_def, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    appendixA_g_zero, appendixA_g_one, appendixA_g_two]
  rw [hmc, h2]
  change -c * (X0 + X1 + X2) ^ 3 + (X0 + X1 + X2) * (X0 ^ 2 + X1 ^ 2 + X2 ^ 2) -
      (X0 + X1 + X2) + c * (X0 ^ 3 + X1 ^ 3 + X2 ^ 3) =
    X0 ^ 3 + X1 ^ 3 + X2 ^ 3 - 2 * X0 * X1 * X2 - X0 - X1 - X2
  linear_combination (-(X0 ^ 2 * X1 + X0 ^ 2 * X2 + X0 * X1 ^ 2 + 2 * X0 * X1 * X2 +
    X0 * X2 ^ 2 + X1 ^ 2 * X2 + X1 * X2 ^ 2)) * hc

/-- Substituting $u_i \mapsto u_i + g_i(\alpha) = (u_1 + 10, u_2 + 52, u_3 + 280)$ into
`appendixA_f` produces `appendixA_ℓ`. -/
theorem appendixA_shifted_f_eq_ℓ :
    MvPolynomial.aeval
      (fun i ↦ MvPolynomial.X i + MvPolynomial.C (MvPolynomial.eval appendixA_α (appendixA_g i)))
      appendixA_f = appendixA_ℓ := by
  have heval : ∀ i : Fin 3,
      MvPolynomial.eval appendixA_α (appendixA_g i) = (![(10 : ℚ), 52, 280] : Fin 3 → ℚ) i :=
    congrFun appendixA_eval_g
  simp only [heval]
  set U0 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0
  set U1 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 1
  set U2 : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
  set c : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (1 / 3 : ℚ)
  have hc : 3 * c = 1 := by
    dsimp [c]; rw [← map_ofNat MvPolynomial.C 3, ← map_mul, ← map_one MvPolynomial.C]
    congr 1; norm_num
  have hmc : (MvPolynomial.C (-1 / 3 : ℚ) : MvPolynomial (Fin 3) ℚ) = -c := by
    dsimp [c]; rw [← map_neg]; congr 1; norm_num
  have h10 : (MvPolynomial.C (10 : ℚ) : MvPolynomial (Fin 3) ℚ) = 10 := map_ofNat _ 10
  have h49 : (MvPolynomial.C (49 : ℚ) : MvPolynomial (Fin 3) ℚ) = 49 := map_ofNat _ 49
  have h52 : (MvPolynomial.C (52 : ℚ) : MvPolynomial (Fin 3) ℚ) = 52 := map_ofNat _ 52
  have h270 : (MvPolynomial.C (270 : ℚ) : MvPolynomial (Fin 3) ℚ) = 270 := map_ofNat _ 270
  have h280 : (MvPolynomial.C (280 : ℚ) : MvPolynomial (Fin 3) ℚ) = 280 := map_ofNat _ 280
  simp only [appendixA_f_def, appendixA_ℓ_def, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hmc, h10, h49, h52, h270, h280]
  change -c * (U0 + 10) ^ 3 + (U0 + 10) * (U1 + 52) - (U0 + 10) + c * (U2 + 280) =
    -c * U0 ^ 3 - 10 * U0 ^ 2 + U0 * U1 - 49 * U0 + 10 * U1 + c * U2 + 270
  linear_combination (-10 * U0 ^ 2 - 100 * U0 - 240) * hc

/-- Applying the inverse translation $u_i \leftarrow u_i - g_i(\alpha) =
(u_1 - 10, u_2 - 52, u_3 - 280)$ to `appendixA_ℓ` recovers `appendixA_f` (Appendix A,
lines 968–969). -/
theorem appendixA_unshifted_ℓ_eq_f :
    MvPolynomial.aeval
      (fun i ↦ MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval appendixA_α (appendixA_g i)))
      appendixA_ℓ = appendixA_f := by
  rw [← appendixA_shifted_f_eq_ℓ, aeval_X_sub_C_aeval_X_add_C]

/-- The total degree of `appendixA_f` is at most $3$. -/
theorem appendixA_totalDegree_f_le : appendixA_f.totalDegree ≤ 3 := by
  rw [appendixA_f_def]
  have h1 : (MvPolynomial.C (-1 / 3 : ℚ) *
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ 3).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have h2 : ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) * MvPolynomial.X 1).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by simp
  have h4 : (MvPolynomial.C (1 / 3 : ℚ) *
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)

/-- Steps 3–4 of Algorithm 2 (`representationShiftedPoly`) on the Appendix A input at degree bound
$\Delta = 3$ produce `appendixA_ℓ`. -/
theorem appendixA_representationShiftedPoly_eq_ℓ :
    representationShiftedPoly appendixA_g appendixA_h appendixA_α 3 = appendixA_ℓ := by
  rw [← appendixA_aeval_f_eq_h,
    representationShiftedPoly_eq_aeval_add appendixA_mem_fullRankLocus appendixA_totalDegree_f_le,
    appendixA_shifted_f_eq_ℓ]

/-- **Complete verification of Appendix A**: running `representationAlg` on `appendixA_g`,
`appendixA_h`, $\alpha = (4, 6, 0)$, and degree bound $\Delta = 3$ returns
`appendixA_f` $= -\frac{1}{3} u_1^3 + u_1 u_2 - u_1 + \frac{1}{3} u_3$. -/
theorem appendixA_representationAlg_eq_f :
    representationAlg appendixA_g appendixA_h appendixA_α 3 = appendixA_f := by
  rw [← appendixA_aeval_f_eq_h]
  exact representationAlg_aeval_eq appendixA_mem_fullRankLocus appendixA_totalDegree_f_le

private theorem polyNodes_var {K : Type*} [CommRing K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (i : ℕ) (hi : i < n) (hi' : i < n + L) :
    γ.polyNodes ⟨i, hi'⟩ = MvPolynomial.X ⟨i, hi⟩ := by
  rw [← Computability.StraightLineProgram.varIdx_def L ⟨i, hi⟩]
  exact γ.polyNodes_varIdx ⟨i, hi⟩

private theorem polyNodes_snoc_lt {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k < n + L) (hk' : k < n + (L + 1)) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = prog.polyNodes ⟨k, hk⟩ :=
  prog.polyNodes_snoc_castLE instr ⟨k, hk⟩

private theorem polyNodes_snoc_eq {K : Type*} [CommRing K] {n L : ℕ}
    (prog : StraightLineProgram K n L) (instr : Computability.SLPInstr K (n + L))
    (k : ℕ) (hk : k = n + L) (hk' : k < n + (L + 1)) :
    (prog.snoc instr).polyNodes ⟨k, hk'⟩ = instr.eval prog.polyNodes := by
  subst hk
  rw [← Computability.StraightLineProgram.lastIdx_def n L,
    Computability.StraightLineProgram.polyNodes_snoc_last]

/-- A concrete $12$-gate division-free straight-line program over $\mathbb{Q}$ in $3$ variables
computing the trivariate power-sum family
`appendixA_g` $= (x_1 + x_2 + x_3, x_1^2 + x_2^2 + x_3^2, x_1^3 + x_2^3 + x_3^3)$:
nodes $3, 4$ compute $g_1$; nodes $5, 6, 7, 8, 9$ compute $x_1^2, x_2^2, x_3^2$ and $g_2$; and
nodes $10, 11, 12, 13, 14$ compute $x_1^3, x_2^3, x_3^3$ and $g_3$. -/
def appendixA_γ₁ : StraightLineProgram ℚ 3 12 :=
  ((((((((((((Computability.StraightLineProgram.nil.snoc
    (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .add ⟨3, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨2, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .add ⟨5, by omega⟩ ⟨6, by omega⟩)).snoc
    (.binaryOp .add ⟨8, by omega⟩ ⟨7, by omega⟩)).snoc
    (.binaryOp .mul ⟨5, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨6, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨7, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .add ⟨10, by omega⟩ ⟨11, by omega⟩)).snoc
    (.binaryOp .add ⟨13, by omega⟩ ⟨12, by omega⟩))

/-- Definitional expansion of `appendixA_γ₁`. -/
theorem appendixA_γ₁_def :
    appendixA_γ₁ =
      ((((((((((((Computability.StraightLineProgram.nil.snoc
        (.binaryOp .add ⟨0, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .add ⟨3, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨2, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .add ⟨5, by omega⟩ ⟨6, by omega⟩)).snoc
        (.binaryOp .add ⟨8, by omega⟩ ⟨7, by omega⟩)).snoc
        (.binaryOp .mul ⟨5, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨6, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨7, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .add ⟨10, by omega⟩ ⟨11, by omega⟩)).snoc
        (.binaryOp .add ⟨13, by omega⟩ ⟨12, by omega⟩)) := by rfl

/-- The $12$-gate straight-line program `appendixA_γ₁` computes the trivariate power-sum family
`appendixA_g` (at node indices $4$, $9$, and $14$). -/
theorem appendixA_γ₁_computesFamily :
    appendixA_γ₁.ComputesFamily appendixA_g := by
  rw [Computability.StraightLineProgram.computesFamily_iff]
  intro i
  rw [Computability.StraightLineProgram.computesPoly_iff]
  fin_cases i
  · refine ⟨⟨4, by omega⟩, ?_⟩
    rw [appendixA_γ₁_def]
    simp (disch := omega) only [polyNodes_var, polyNodes_snoc_lt, polyNodes_snoc_eq,
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add]
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, appendixA_g_zero]
  · refine ⟨⟨9, by omega⟩, ?_⟩
    rw [appendixA_γ₁_def]
    simp (disch := omega) only [polyNodes_var, polyNodes_snoc_lt, polyNodes_snoc_eq,
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add,
      Computability.ArithOp.eval_mul]
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, appendixA_g_one]
    ring
  · refine ⟨⟨14, by omega⟩, ?_⟩
    rw [appendixA_γ₁_def]
    simp (disch := omega) only [polyNodes_var, polyNodes_snoc_lt, polyNodes_snoc_eq,
      Computability.SLPInstr.eval_binaryOp, Computability.ArithOp.eval_add,
      Computability.ArithOp.eval_mul]
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, appendixA_g_two]
    ring

/-- A concrete $15$-gate division-free straight-line program over $\mathbb{Q}$ in $3$ variables
computing `appendixA_h` $= x_1^3 + x_2^3 + x_3^3 - 2 x_1 x_2 x_3 - x_1 - x_2 - x_3$:
nodes $3$–$10$ compute $x_1^3 + x_2^3 + x_3^3$, nodes $11$–$13$ compute $2 x_1 x_2 x_3$, and
nodes $14$–$17$ subtract $2 x_1 x_2 x_3$, $x_1$, $x_2$, and $x_3$. -/
def appendixA_γ₂ : StraightLineProgram ℚ 3 15 :=
  (((((((((((((((Computability.StraightLineProgram.nil.snoc
    (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨3, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨5, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨2, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .mul ⟨7, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .add ⟨4, by omega⟩ ⟨6, by omega⟩)).snoc
    (.binaryOp .add ⟨9, by omega⟩ ⟨8, by omega⟩)).snoc
    (.scalarOp .mul 2 ⟨0, by omega⟩)).snoc
    (.binaryOp .mul ⟨11, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .mul ⟨12, by omega⟩ ⟨2, by omega⟩)).snoc
    (.binaryOp .sub ⟨10, by omega⟩ ⟨13, by omega⟩)).snoc
    (.binaryOp .sub ⟨14, by omega⟩ ⟨0, by omega⟩)).snoc
    (.binaryOp .sub ⟨15, by omega⟩ ⟨1, by omega⟩)).snoc
    (.binaryOp .sub ⟨16, by omega⟩ ⟨2, by omega⟩))

/-- Definitional expansion of `appendixA_γ₂`. -/
theorem appendixA_γ₂_def :
    appendixA_γ₂ =
      (((((((((((((((Computability.StraightLineProgram.nil.snoc
        (.binaryOp .mul ⟨0, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨3, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨1, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨5, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨2, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .mul ⟨7, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .add ⟨4, by omega⟩ ⟨6, by omega⟩)).snoc
        (.binaryOp .add ⟨9, by omega⟩ ⟨8, by omega⟩)).snoc
        (.scalarOp .mul 2 ⟨0, by omega⟩)).snoc
        (.binaryOp .mul ⟨11, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .mul ⟨12, by omega⟩ ⟨2, by omega⟩)).snoc
        (.binaryOp .sub ⟨10, by omega⟩ ⟨13, by omega⟩)).snoc
        (.binaryOp .sub ⟨14, by omega⟩ ⟨0, by omega⟩)).snoc
        (.binaryOp .sub ⟨15, by omega⟩ ⟨1, by omega⟩)).snoc
        (.binaryOp .sub ⟨16, by omega⟩ ⟨2, by omega⟩)) := by rfl

/-- The $15$-gate straight-line program `appendixA_γ₂` computes `appendixA_h` at node $17$. -/
theorem appendixA_γ₂_computesPoly :
    appendixA_γ₂.ComputesPoly appendixA_h := by
  rw [Computability.StraightLineProgram.computesPoly_iff]
  refine ⟨⟨17, by omega⟩, ?_⟩
  rw [appendixA_γ₂_def]
  simp (disch := omega) only [polyNodes_var, polyNodes_snoc_lt, polyNodes_snoc_eq,
    Computability.SLPInstr.eval_binaryOp, Computability.SLPInstr.eval_scalarOp,
    Computability.ArithOp.eval_add, Computability.ArithOp.eval_sub,
    Computability.ArithOp.eval_mul, MvPolynomial.algebraMap_eq]
  rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
    show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, appendixA_h_def]
  ring

/-- **Joint non-vacuity witness for Theorems 1.1 and 3.4 on Appendix A**: unconditionally
instantiates `theorem_1_1_and_3_4` on `appendixA_g`, `appendixA_h`, `appendixA_α = ![4, 6, 0]`,
degree bound $\Delta = 3$, concrete SLPs `appendixA_γ₁` ($L_1 = 12$) and `appendixA_γ₂`
($L_2 = 15$), and `kroneckerSeriesMulCostModel`, verifying non-emptiness of `fullRankLocus`,
the Schwartz–Zippel grid bound, exact recovery `representationAlg appendixA_g appendixA_h
appendixA_α 3 = appendixA_f`, concrete Newton–Hensel step SLP existence/evaluation/cost bound,
and both symbolic and concrete circuit `IsSoftONat` bounds. -/
theorem appendixA_theorem_1_1_and_3_4 :
    appendixA_α ∈ fullRankLocus appendixA_g ∧
      (fullRankLocus appendixA_g).Nonempty ∧
      (∀ S : Finset ℚ,
        2 * (MvPolynomial.jacobianMatrix appendixA_g).det.totalDegree < S.card →
        S.card ^ 3 < 2 * (Finset.univ.filter (fun α : Fin 3 → S ↦
          (fun i ↦ (α i : ℚ)) ∈ fullRankLocus appendixA_g)).card) ∧
      representationAlg appendixA_g appendixA_h appendixA_α 3 = appendixA_f ∧
      (∀ (α : Fin 3 → ℚ) (hα : α ∈ fullRankLocus appendixA_g),
        (∀ i : Fin 3, ∃ idx₁ : Fin (3 + 12),
          appendixA_γ₁.evalNodes α idx₁ = MvPolynomial.eval α (appendixA_g i)) ∧
        (∃ idx₂ : Fin (3 + 15), MvPowerSeries.truncTotal (3 + 1) (appendixA_γ₂.evalNodes
          (newtonLiftSeq (shiftedPolySystem appendixA_g α) α (Nat.clog 2 (3 + 1))) idx₂) =
            representationShiftedPoly appendixA_g appendixA_h α 3) ∧
        representationAlg appendixA_g appendixA_h α 3 = appendixA_f ∧
        MvPolynomial.aeval appendixA_g (representationAlg appendixA_g appendixA_h α 3) =
          appendixA_h ∧
        (∀ f' : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval appendixA_g f' = appendixA_h →
          f' = representationAlg appendixA_g appendixA_h α 3) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (3 * 12 + 3 ^ 4))
          (γ_step : StraightLineProgram ℚ (3 + 3) L_step) (detIdx : Fin (3 + 3 + L_step))
          (adjMulIdx : Fin 3 → Fin (3 + 3 + L_step)),
          (∀ w : Fin 3 → MvPowerSeries (Fin 3) ℚ,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem appendixA_g α) w).det ∧
            (∀ i : Fin 3, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              ((jacobianXSeries (shiftedPolySystem appendixA_g α) w).adjugate *ᵥ
                evalSeriesVec (shiftedPolySystem appendixA_g α) w) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem appendixA_g α) w).det)
                (i : Fin 3),
              newtonHenselStep (shiftedPolySystem appendixA_g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem appendixA_g α)
            (newtonLiftSeq (shiftedPolySystem appendixA_g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin 3),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem appendixA_g α)
                (newtonLiftSeq (shiftedPolySystem appendixA_g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq
                (evalAtZeroU_shiftedPolySystem_self appendixA_g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem appendixA_g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem appendixA_g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin 3) ℚ)ˣ) : MvPowerSeries (Fin 3) ℚ) *
                  γ_step.evalNodes
                    (seriesInputVec (newtonLiftSeq (shiftedPolySystem appendixA_g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost 3 L_step 12 15 kroneckerSeriesMulCostModel.M 3 ≤
            22 * representationTotalCost 3 12 15 kroneckerSeriesMulCostModel.M 3)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          representationTotalCost p.1.val p.2.1 p.2.2.1 kroneckerSeriesMulCostModel.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1
            kroneckerSeriesMulCostModel.M p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            kroneckerSeriesMulCostModel.M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  have hh : appendixA_h ∈ generatedSubalgebra appendixA_g :=
    mem_generatedSubalgebra_iff.mpr ⟨appendixA_f, appendixA_aeval_f_eq_h⟩
  have hrep : representationPoly appendixA_algebraicIndependent ⟨appendixA_h, hh⟩ = appendixA_f :=
    ((eq_representationPoly_iff appendixA_algebraicIndependent ⟨appendixA_h, hh⟩
      appendixA_f).mpr appendixA_aeval_f_eq_h).symm
  have hΔ : (representationPoly appendixA_algebraicIndependent ⟨appendixA_h, hh⟩).totalDegree ≤ 3 :=
    hrep ▸ appendixA_totalDegree_f_le
  have hthm := theorem_1_1_and_3_4 (by decide : 0 < 3) appendixA_algebraicIndependent hh hΔ
    appendixA_γ₁_computesFamily appendixA_γ₂_computesPoly kroneckerSeriesMulCostModel
    kroneckerSeriesMulCostModel_ge_deg
  rcases hthm with ⟨hnonempty, hsz, hall, hsoft_sym, hsoft_circ⟩
  refine ⟨appendixA_mem_fullRankLocus, hnonempty, hsz, appendixA_representationAlg_eq_f,
    fun α hα ↦ ?_, hsoft_sym, hsoft_circ⟩
  rcases hall α hα with ⟨heval₁, heval₂, halg, haeval, huniq, hstep⟩
  exact ⟨heval₁, heval₂, halg.trans hrep, haeval, huniq, hstep⟩

end AppendixA

end Papers.arxiv_2504_21708

