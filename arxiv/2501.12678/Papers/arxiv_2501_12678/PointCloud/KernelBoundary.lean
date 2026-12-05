module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12678.PointCloud.QuadraticChart

/-!
# Quadratic SVM Kernel Trick, Lemma G.1, and Precomputed Quartic Transition Boundaries

This module formalizes §5.2.2 (`sec:chart_boundaries`, `eqn:simplified_quartic`), Appendix E.2
(`sec:transition_boundaries`, `eqn:transition_boundary_klein`), and Appendix G.3
(`sec:kernel_trick`, `lem:quad_linear_vanish`) of Robinett, Orecchia, and Riesenfeld
(`arXiv:2501.12678v1`):

1. **Quadratic Hyperplane Symmetrization and SVM Kernel Trick** (App. G.3):
   `symmetrizeUpperTri`, `quadForm_symmetrizeUpperTri`, `quadHyperplane_iff_quadForm`,
   `quadKernel`, `quadKernel_deduction_chain`, the repaired $\sqrt{2}$ upper-triangular feature map
   `upperTriQuadFeature` (`upperTriQuadFeature_dotProduct`), and the $d = 2$ counterexample
   `paperFeatureMap_dotProduct_ne_quadKernel` refuting the factor-of-$2$ feature map $\varphi'$.
2. **Eliminating the Linear Term by Coordinate Translation** (Lemma G.1):
   `quad_translate_expand`, `quad_linear_term_eq_zero_iff`, and `quad_linear_vanish_of_isUnit_det`.
3. **Dimension-Independent Precomputed Quartic Transition Boundaries** (§5.2.2, App. E.2):
   `quarticCoeffA`, `quarticCoeffA1`, `quarticCoeffA2a`, `quarticCoeffA2b`, `quarticCoeffA3`,
   `quarticCoeffA4`, `simplified_quartic_eq`, and `transition_boundary_klein_eq`.

## Source correspondence

* §5.2.2 (`sec:chart_boundaries`, `eqn:simplified_quartic`, `ex_article.tex` lines 559–592):
  `quarticCoeffA`, `quarticCoeffA1`, `quarticCoeffA2a`, `quarticCoeffA2b`, `quarticCoeffA3`,
  `quarticCoeffA4`, `simplified_quartic_eq`.
* App. E.2 (`sec:transition_boundaries`, `eqn:transition_boundary_klein`, `ex_supplement.tex`
  lines 430–435): `transition_boundary_klein_eq`.
* App. G.3 (`sec:kernel_trick`, `lem:quad_linear_vanish`, `ex_supplement.tex` lines 862–898):
  `symmetrizeUpperTri`, `quadForm_symmetrizeUpperTri`, `quadHyperplane_iff_quadForm`, `quadKernel`,
  `quadKernel_deduction_chain`, `upperTriQuadFeature`, `upperTriQuadFeature_dotProduct`,
  `paperFeatureMap2`, `paperFeatureMap_dotProduct_ne_quadKernel`, `quad_translate_expand`,
  `quad_linear_term_eq_zero_iff`, `quad_linear_vanish_of_isUnit_det`.

## Formalization notes

* `ex_supplement.tex` line 882 (`sec:kernel_trick`, `arXiv:2501.12678v1`): The off-diagonal
  feature coordinate must be scaled by $\sqrt{2}$ (`upperTriQuadFeature_dotProduct`) rather than $2$
  for $\vec{x}^\top\vec{y} + \varphi(\vec{x}) \cdot \varphi(\vec{y})$ to equal `quadKernel x y`;
  witnessed at $d = 2, \vec{x} = \vec{y} = (1, 1)^\top$ by
  `paperFeatureMap_dotProduct_ne_quadKernel` ($8 \neq 6$).
-/

public section

namespace Papers.arxiv_2501_12678

open Matrix BigOperators

/-! ### 1. Quadratic Hyperplane Symmetrization and SVM Kernel Trick (App. G.3) -/

/-- Symmetrization of an upper-triangular quadratic coefficient table $\mu_{ij}$ ($i \le j$) into a
symmetric matrix $M \in \mathbb{R}^{d \times d}$ satisfying
$\sum_{i \le j} \mu_{ij} x_i x_j = \vec{x}^\top M \vec{x}$ (`ex_supplement.tex` lines 871–877). -/
@[expose] noncomputable def symmetrizeUpperTri {d : ℕ} (μ : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then μ i i else if i < j then (1 / 2 : ℝ) * μ i j else (1 / 2 : ℝ) * μ j i

lemma symmetrizeUpperTri_def {d : ℕ} (μ : Fin d → Fin d → ℝ) :
    symmetrizeUpperTri μ =
      Matrix.of fun i j ↦
        if i = j then μ i i else if i < j then (1 / 2 : ℝ) * μ i j else (1 / 2 : ℝ) * μ j i := rfl

@[simp]
theorem symmetrizeUpperTri_transpose {d : ℕ} (μ : Fin d → Fin d → ℝ) :
    (symmetrizeUpperTri μ)ᵀ = symmetrizeUpperTri μ := by
  ext i j
  simp only [symmetrizeUpperTri_def, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · contradiction
    · simp [hgt, not_lt_of_gt hgt]

/-- The quadratic form $\vec{x}^\top (\mathrm{symmetrizeUpperTri}\,\mu)\vec{x}$ equals the
upper-triangular sum $\sum_{i \le j} \mu_{ij} x_i x_j$ (`ex_supplement.tex` line 874). -/
theorem quadForm_symmetrizeUpperTri {d : ℕ} (μ : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((symmetrizeUpperTri μ).mulVec x) =
      ∑ i : Fin d, ∑ j : Fin d, if i ≤ j then μ i j * (x i * x j) else 0 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hsplit : ∀ i j : Fin d,
      x i * (symmetrizeUpperTri μ i j * x j) =
        (if i = j then μ i i * (x i * x i) else 0) +
        (if i < j then (1 / 2 : ℝ) * (μ i j * (x i * x j)) else 0) +
        (if j < i then (1 / 2 : ℝ) * (μ j i * (x j * x i)) else 0) := fun i j ↦ by
    simp only [symmetrizeUpperTri_def, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]; ring
    · simp; ring
    · simp [ne_of_gt hgt, hgt, not_lt_of_gt hgt]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ x_1 : Fin d, ∑ x_2 : Fin d,
        if x_2 < x_1 then (1 / 2 : ℝ) * (μ x_2 x_1 * (x x_2 * x x_1)) else 0) =
      (∑ x_1 : Fin d, ∑ x_2 : Fin d,
        if x_1 < x_2 then (1 / 2 : ℝ) * (μ x_1 x_2 * (x x_1 * x x_2)) else 0) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [le_of_lt hlt, hlt, ne_of_lt hlt]; ring
  · simp
  · simp [not_le_of_gt hgt, not_lt_of_gt hgt, ne_of_gt hgt]

/-- Hyperplane equations $\vec{\lambda}^\top\vec{x} + \sum_{i \le j} \mu_{ij} x_i x_j = b$
reduce to symmetric quadratic equations $\vec{x}^\top M \vec{x} + \vec{\lambda}^\top\vec{x} + (-b) =
0$ (`ex_supplement.tex` lines 870–878). -/
theorem quadHyperplane_iff_quadForm {d : ℕ} (lam : Fin d → ℝ) (μ : Fin d → Fin d → ℝ)
    (b : ℝ) (x : Fin d → ℝ) :
    lam ⬝ᵥ x + (∑ i : Fin d, ∑ j : Fin d, if i ≤ j then μ i j * (x i * x j) else 0) = b ↔
      x ⬝ᵥ ((symmetrizeUpperTri μ).mulVec x) + lam ⬝ᵥ x + (-b) = 0 := by
  rw [← quadForm_symmetrizeUpperTri]
  constructor <;> intro h <;> linarith

/-- The inhomogeneous quadratic SVM kernel $k'(\vec{x}, \vec{y}) = \vec{x}^\top\vec{y} +
(\vec{x}^\top\vec{y})^2$ (`ex_supplement.tex` line 890). -/
@[expose] def quadKernel {d : ℕ} (x y : Fin d → ℝ) : ℝ := x ⬝ᵥ y + (x ⬝ᵥ y) ^ 2

lemma quadKernel_def {d : ℕ} (x y : Fin d → ℝ) :
    quadKernel x y = x ⬝ᵥ y + (x ⬝ᵥ y) ^ 2 := rfl

theorem quadKernel_comm {d : ℕ} (x y : Fin d → ℝ) :
    quadKernel x y = quadKernel y x := by
  simp [quadKernel_def, dotProduct_comm]

/-- Dot product of vectorized outer products $\mathbf{vec}(\vec{x}\vec{x}^\top) \cdot
\mathbf{vec}(\vec{y}\vec{y}^\top) = (\vec{x}^\top\vec{y})^2$. -/
theorem kroneckerVec_self_dotProduct {d : ℕ} (x y : Fin d → ℝ) :
    kroneckerVec x x ⬝ᵥ kroneckerVec y y = (x ⬝ᵥ y) ^ 2 := by
  rw [kroneckerVec_dotProduct, sq]

/-- Trace of product of rank-1 outer products
$\mathbf{Tr}(\vec{x}\vec{x}^\top \vec{y}\vec{y}^\top) = (\vec{x}^\top\vec{y})^2$. -/
theorem trace_outerProduct_mul_outerProduct {d : ℕ} (x y : Fin d → ℝ) :
    (Matrix.vecMulVec x x * Matrix.vecMulVec y y).trace = (x ⬝ᵥ y) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact deduction chain (`ex_supplement.tex` lines 888–890):
$\vec{x}^\top\vec{y} + (\vec{x}\otimes\vec{x}) \cdot (\vec{y}\otimes\vec{y}) =
\vec{x}^\top\vec{y} + \mathbf{Tr}(\vec{x}\vec{x}^\top\vec{y}\vec{y}^\top) =
\vec{x}^\top\vec{y} + (\vec{x}^\top\vec{y})^2$. -/
theorem quadKernel_deduction_chain {d : ℕ} (x y : Fin d → ℝ) :
    x ⬝ᵥ y + kroneckerVec x x ⬝ᵥ kroneckerVec y y =
      x ⬝ᵥ y + (Matrix.vecMulVec x x * Matrix.vecMulVec y y).trace ∧
    x ⬝ᵥ y + (Matrix.vecMulVec x x * Matrix.vecMulVec y y).trace =
      quadKernel x y := by
  rw [kroneckerVec_self_dotProduct, trace_outerProduct_mul_outerProduct, quadKernel_def]
  exact ⟨rfl, rfl⟩

/-- Repaired upper-triangular quadratic feature map scaling off-diagonal monomials $x_i x_j$
($i < j$) by $\sqrt{2}$ (repairing factor $2$ in `ex_supplement.tex` line 882). -/
@[expose] noncomputable def upperTriQuadFeature {d : ℕ} (x : Fin d → ℝ) (p : Fin d × Fin d) :
    ℝ :=
  if p.1 = p.2 then x p.1 ^ 2 else if p.1 < p.2 then Real.sqrt 2 * x p.1 * x p.2 else 0

lemma upperTriQuadFeature_def {d : ℕ} (x : Fin d → ℝ) (p : Fin d × Fin d) :
    upperTriQuadFeature x p =
      if p.1 = p.2 then x p.1 ^ 2 else if p.1 < p.2 then Real.sqrt 2 * x p.1 * x p.2 else 0 := rfl

/-- The dot product of `upperTriQuadFeature` satisfies
$\vec{x}^\top\vec{y} + \varphi_{\sqrt{2}}(\vec{x}) \cdot \varphi_{\sqrt{2}}(\vec{y}) =
\vec{x}^\top\vec{y} + (\vec{x}^\top\vec{y})^2$. -/
theorem upperTriQuadFeature_dotProduct {d : ℕ} (x y : Fin d → ℝ) :
    x ⬝ᵥ y + upperTriQuadFeature x ⬝ᵥ upperTriQuadFeature y = quadKernel x y := by
  rw [quadKernel_def, ← kroneckerVec_self_dotProduct]
  congr 1
  simp only [dotProduct, Fintype.sum_prod_type, upperTriQuadFeature_def, kroneckerVec_apply]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsplit : ∀ i j : Fin d,
      (if i = j then x i ^ 2 else if i < j then Real.sqrt 2 * x i * x j else 0) *
      (if i = j then y i ^ 2 else if i < j then Real.sqrt 2 * y i * y j else 0) =
      (if i = j then (x i * x i) * (y i * y i) else 0) +
      (if i < j then (x i * x j) * (y i * y j) else 0) +
      (if i < j then (x j * x i) * (y j * y i) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [ne_of_lt hlt, hlt, ↓reduceIte, zero_add]
      calc (Real.sqrt 2 * x i * x j) * (Real.sqrt 2 * y i * y j)
        _ = (Real.sqrt 2 * Real.sqrt 2) * ((x i * x j) * (y i * y j)) := by ring
        _ = 2 * ((x i * x j) * (y i * y j)) := by rw [hsq2]
        _ = (x i * x j) * (y i * y j) + (x j * x i) * (y j * y i) := by ring
    · simp; ring
    · simp [ne_of_gt hgt, not_lt_of_gt hgt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d, if i < j then (x j * x i) * (y j * y i) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if j < i then (x i * x j) * (y i * y j) else 0) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [ne_of_lt hlt, hlt, not_lt_of_gt hlt]
  · simp
  · simp [ne_of_gt hgt, not_lt_of_gt hgt, hgt]

/-- Unedited $d = 2$ feature map $\varphi'(\vec{x}) = (x_0, x_1, x_0^2, 2 x_0 x_1, x_1^2)^\top$
(`ex_supplement.tex` line 882). -/
@[expose] def paperFeatureMap2 (x : Fin 2 → ℝ) : Fin 5 → ℝ :=
  ![x 0, x 1, x 0 ^ 2, 2 * x 0 * x 1, x 1 ^ 2]

lemma paperFeatureMap2_def (x : Fin 2 → ℝ) :
    paperFeatureMap2 x = ![x 0, x 1, x 0 ^ 2, 2 * x 0 * x 1, x 1 ^ 2] := rfl

/-- **Erratum counterexample (`\label{sec:kernel_trick}`, `ex_supplement.tex` lines 882–890)**:
at $d = 2, \vec{x} = \vec{y} = (1, 1)^\top$, $\varphi'(\vec{x}) \cdot \varphi'(\vec{y}) = 8 \neq 6 =
k'(\vec{x}, \vec{y})$. -/
theorem paperFeatureMap_dotProduct_ne_quadKernel :
    paperFeatureMap2 ![1, 1] ⬝ᵥ paperFeatureMap2 ![1, 1] = 8 ∧
    quadKernel (![1, 1] : Fin 2 → ℝ) ![1, 1] = 6 ∧
    paperFeatureMap2 ![1, 1] ⬝ᵥ paperFeatureMap2 ![1, 1] ≠
      quadKernel (![1, 1] : Fin 2 → ℝ) ![1, 1] := by
  have h1 : paperFeatureMap2 ![1, 1] ⬝ᵥ paperFeatureMap2 ![1, 1] = 8 := by
    simp [paperFeatureMap2_def, dotProduct, Fin.sum_univ_five]; norm_num
  have h2 : quadKernel (![1, 1] : Fin 2 → ℝ) ![1, 1] = 6 := by
    simp [quadKernel_def, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 2. Eliminating the Linear Term by Coordinate Translation (Lemma G.1) -/

/-- **Lemma G.1 (`\label{lem:quad_linear_vanish}`, translation expansion, `ex_supplement.tex`
lines 893–898)**: for symmetric $A$, substituting $\vec{x} = \vec{y} - \vec{\lambda}$ rewrites
$\vec{x}^\top A\vec{x} + \vec{b}^\top\vec{x} + c$ as
$\vec{y}^\top A\vec{y} + (\vec{b} - 2A\vec{\lambda})^\top\vec{y} +
(\vec{\lambda}^\top A\vec{\lambda} - \vec{b}^\top\vec{\lambda} + c)$. -/
theorem quad_translate_expand {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A)
    (b : Fin d → ℝ) (c : ℝ) (y lam : Fin d → ℝ) :
    (y - lam) ⬝ᵥ A.mulVec (y - lam) + b ⬝ᵥ (y - lam) + c =
      y ⬝ᵥ A.mulVec y + (b - (2 : ℝ) • A.mulVec lam) ⬝ᵥ y +
        (lam ⬝ᵥ A.mulVec lam - b ⬝ᵥ lam + c) := by
  have hsymm : lam ⬝ᵥ A.mulVec y = A.mulVec lam ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, smul_dotProduct, smul_eq_mul,
    hsymm, dotProduct_comm y (A.mulVec lam)]
  ring

/-- The linear term $\vec{b} - 2A\vec{\lambda}$ vanishes iff $2A\vec{\lambda} = \vec{b}$. -/
theorem quad_linear_term_eq_zero_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b lam : Fin d → ℝ) :
    b - (2 : ℝ) • A.mulVec lam = 0 ↔ (2 : ℝ) • A.mulVec lam = b := by
  rw [sub_eq_zero, eq_comm]

/-- **Lemma G.1 (`\label{lem:quad_linear_vanish}`, existence when $A$ is invertible)**:
setting $\vec{\lambda} = \frac{1}{2} A^{-1}\vec{b}$ eliminates the linear term of
$\vec{x}^\top A\vec{x} + \vec{b}^\top\vec{x} + c$. -/
theorem quad_linear_vanish_of_isUnit_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ = A) (hA_det : IsUnit A.det) (b : Fin d → ℝ) (c : ℝ) :
    ∃ lam : Fin d → ℝ,
      (2 : ℝ) • A.mulVec lam = b ∧
      ∀ y : Fin d → ℝ,
        (y - lam) ⬝ᵥ A.mulVec (y - lam) + b ⬝ᵥ (y - lam) + c =
          y ⬝ᵥ A.mulVec y + (lam ⬝ᵥ A.mulVec lam - b ⬝ᵥ lam + c) := by
  have h1 : (2 : ℝ) • A.mulVec ((1 / 2 : ℝ) • A⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
    norm_num
  refine ⟨(1 / 2 : ℝ) • A⁻¹.mulVec b, h1, fun y ↦ ?_⟩
  rw [quad_translate_expand A hA b c y, h1, sub_self, zero_dotProduct, add_zero]

/-! ### 3. Precomputed Quartic Transition Boundaries (§5.2.2, App. E.2) -/

/-- Constant term $a = c + \vec{c}_0^\top A \vec{c}_0$ (`eqn:simplified_quartic`). -/
@[expose] def quarticCoeffA {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (c₀ : Fin D → ℝ) (c : ℝ) : ℝ :=
  c + c₀ ⬝ᵥ A.mulVec c₀

lemma quarticCoeffA_def {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (c₀ : Fin D → ℝ) (c : ℝ) :
    quarticCoeffA A c₀ c = c + c₀ ⬝ᵥ A.mulVec c₀ := rfl

/-- Degree-1 vector $A_1 = 2 L^\top A \vec{c}_0$ (`eqn:simplified_quartic`). -/
@[expose] def quarticCoeffA1 {D d : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) (c₀ : Fin D → ℝ) : Fin d → ℝ :=
  (2 : ℝ) • Lᵀ.mulVec (A.mulVec c₀)

lemma quarticCoeffA1_def {D d : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (L : Matrix (Fin D) (Fin d) ℝ)
    (c₀ : Fin D → ℝ) :
    quarticCoeffA1 A L c₀ = (2 : ℝ) • Lᵀ.mulVec (A.mulVec c₀) := rfl

/-- Kronecker-linear vector $A_{2a} = (MH)^\top A \vec{c}_0$ (`eqn:simplified_quartic`). -/
@[expose] def quarticCoeffA2a {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) (H : Matrix (Fin m) (Fin d × Fin d) ℝ) (c₀ : Fin D → ℝ) :
    Fin d × Fin d → ℝ :=
  (M * H)ᵀ.mulVec (A.mulVec c₀)

lemma quarticCoeffA2a_def {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) (H : Matrix (Fin m) (Fin d × Fin d) ℝ) (c₀ : Fin D → ℝ) :
    quarticCoeffA2a A M H c₀ = (M * H)ᵀ.mulVec (A.mulVec c₀) := rfl

/-- Quadratic matrix $A_{2b} = L^\top A L$ (`eqn:simplified_quartic`). -/
@[expose] def quarticCoeffA2b {D d : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Lᵀ * A * L

lemma quarticCoeffA2b_def {D d : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) :
    quarticCoeffA2b A L = Lᵀ * A * L := rfl

/-- Cubic coupling matrix $A_3 = L^\top A M H$ (`eqn:simplified_quartic`). -/
@[expose] def quarticCoeffA3 {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) (M : Matrix (Fin D) (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin d × Fin d) ℝ) : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  Lᵀ * A * (M * H)

lemma quarticCoeffA3_def {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) (M : Matrix (Fin D) (Fin m) ℝ)
    (H : Matrix (Fin m) (Fin d × Fin d) ℝ) :
    quarticCoeffA3 A L M H = Lᵀ * A * (M * H) := rfl

/-- Quartic matrix $A_4 = \frac{1}{4} (MH)^\top A (MH)$ (`eqn:simplified_quartic`). -/
@[expose] noncomputable def quarticCoeffA4 {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) (H : Matrix (Fin m) (Fin d × Fin d) ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  (1 / 4 : ℝ) • ((M * H)ᵀ * A * (M * H))

lemma quarticCoeffA4_def {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin m) ℝ) (H : Matrix (Fin m) (Fin d × Fin d) ℝ) :
    quarticCoeffA4 A M H = (1 / 4 : ℝ) • ((M * H)ᵀ * A * (M * H)) := rfl

/-- **Equation (`\label{eqn:simplified_quartic}`, `ex_article.tex` lines 567–584)**:
dimension-reduced quartic representation of $\vec{x}^\top A\vec{x} + c$ along `quadChartApprox`. -/
theorem simplified_quartic_eq {D d m : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (hA : Aᵀ = A)
    (M : Matrix (Fin D) (Fin m) ℝ) (H : Matrix (Fin m) (Fin d × Fin d) ℝ)
    (L : Matrix (Fin D) (Fin d) ℝ) (c₀ : Fin D → ℝ) (c : ℝ) (ξ : Fin d → ℝ) :
    quadChartApprox M H L c₀ ξ ⬝ᵥ A.mulVec (quadChartApprox M H L c₀ ξ) + c =
      kroneckerVec ξ ξ ⬝ᵥ (quarticCoeffA4 A M H).mulVec (kroneckerVec ξ ξ) +
      ξ ⬝ᵥ (quarticCoeffA3 A L M H).mulVec (kroneckerVec ξ ξ) +
      quarticCoeffA2a A M H c₀ ⬝ᵥ kroneckerVec ξ ξ +
      ξ ⬝ᵥ (quarticCoeffA2b A L).mulVec ξ +
      quarticCoeffA1 A L c₀ ⬝ᵥ ξ +
      quarticCoeffA A c₀ c := by
  let q : Fin D → ℝ := (M * H).mulVec (kroneckerVec ξ ξ)
  let l : Fin D → ℝ := L.mulVec ξ
  have hsymm : ∀ u v : Fin D → ℝ, u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  have hA4 : kroneckerVec ξ ξ ⬝ᵥ (quarticCoeffA4 A M H).mulVec (kroneckerVec ξ ξ) =
      (1 / 4 : ℝ) * (q ⬝ᵥ A.mulVec q) := by
    simp only [quarticCoeffA4_def, q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hA3 : ξ ⬝ᵥ (quarticCoeffA3 A L M H).mulVec (kroneckerVec ξ ξ) = l ⬝ᵥ A.mulVec q := by
    simp only [quarticCoeffA3_def, q, l, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hA2a : quarticCoeffA2a A M H c₀ ⬝ᵥ kroneckerVec ξ ξ = q ⬝ᵥ A.mulVec c₀ := by
    simp only [quarticCoeffA2a_def, q]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hA2b : ξ ⬝ᵥ (quarticCoeffA2b A L).mulVec ξ = l ⬝ᵥ A.mulVec l := by
    simp only [quarticCoeffA2b_def, l, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hA1 : quarticCoeffA1 A L c₀ ⬝ᵥ ξ = 2 * (l ⬝ᵥ A.mulVec c₀) := by
    simp only [quarticCoeffA1_def, l, smul_dotProduct, smul_eq_mul]; congr 1
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hA4, hA3, hA2a, hA2b, hA1, quadChartApprox_def, quarticCoeffA_def]
  change ((1 / 2 : ℝ) • q + l + c₀) ⬝ᵥ A.mulVec ((1 / 2 : ℝ) • q + l + c₀) + c = _
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm q l, hsymm c₀ q, hsymm c₀ l]
  ring

/-- **Equation (`\label{eqn:transition_boundary_klein}`, `ex_supplement.tex` lines 430–435)**:
on an orthogonal frame $(L_i, M_i)$, the ball membership inequality $\vec{y}^\top\vec{y} - r_i^2$
reduces to a dimension-$d$ quartic expression in $\vec{\xi}$. -/
theorem transition_boundary_klein_eq {D d m : ℕ} {L : Matrix (Fin D) (Fin d) ℝ}
    {M : Matrix (Fin D) (Fin m) ℝ} (hLM : IsOrthogonalFrame L M)
    (K : Matrix (Fin m) (Fin d × Fin d) ℝ) (h : Fin m → ℝ) (r : ℝ) (ξ : Fin d → ℝ) :
    let y : Fin D → ℝ :=
      (1 / 2 : ℝ) • (M * K).mulVec (kroneckerVec ξ ξ) + M.mulVec h + L.mulVec ξ
    y ⬝ᵥ y - r ^ 2 =
      (1 / 4 : ℝ) * (kroneckerVec ξ ξ ⬝ᵥ (Kᵀ * K).mulVec (kroneckerVec ξ ξ)) +
      h ⬝ᵥ K.mulVec (kroneckerVec ξ ξ) +
      ξ ⬝ᵥ ξ + h ⬝ᵥ h - r ^ 2 := by
  intro y
  rw [isOrthogonalFrame_iff] at hLM
  rcases hLM with ⟨hLL, hMM, hLM0, _⟩
  let u : Fin m → ℝ := K.mulVec (kroneckerVec ξ ξ)
  have hy : y = M.mulVec ((1 / 2 : ℝ) • u + h) + L.mulVec ξ := by
    simp only [y, u, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hM_dot : ∀ a b : Fin m → ℝ, M.mulVec a ⬝ᵥ M.mulVec b = a ⬝ᵥ b := fun a b ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hMM, Matrix.one_mulVec]
  have hL_dot : ∀ a b : Fin d → ℝ, L.mulVec a ⬝ᵥ L.mulVec b = a ⬝ᵥ b := fun a b ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hLL, Matrix.one_mulVec]
  have hML_dot : ∀ (a : Fin m → ℝ) (b : Fin d → ℝ), M.mulVec a ⬝ᵥ L.mulVec b = 0 := fun a b ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hLM0, Matrix.zero_mulVec, zero_dotProduct]
  have hLM_dot : ∀ (a : Fin d → ℝ) (b : Fin m → ℝ), L.mulVec a ⬝ᵥ M.mulVec b = 0 := fun a b ↦ by
    rw [dotProduct_comm, hML_dot]
  have hKK : kroneckerVec ξ ξ ⬝ᵥ (Kᵀ * K).mulVec (kroneckerVec ξ ξ) = u ⬝ᵥ u := by
    simp only [u]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hy, add_dotProduct, dotProduct_add, dotProduct_add, hM_dot, hL_dot, hML_dot, hLM_dot, hKK]
  simp only [u, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (K.mulVec (kroneckerVec ξ ξ)) h]
  ring

end Papers.arxiv_2501_12678
