module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Dione, "Stabilization of the
   Gradient Method for Solving Linear Algebraic Systems -- A Method Related to the Normal
   Equation", arXiv:2506.00702 (v1), https://arxiv.org/abs/2506.00702. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_00702/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_00702.Algorithm
public import Papers.arxiv_2506_00702.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Ill-Conditioned Inverse Problems and Reaction-Diffusion PDE Examples

Formalizes the analytical problem formulations and mathematical properties of Section 4.3 of
Ibrahima Dione, *Stabilization of the Gradient Method for Solving Linear
Algebraic Systems — A Method Related to the Normal Equation* (`arXiv:2506.00702v1`), under
standard Lean axioms on `ℝ`, `EuclideanSpace ℝ (Fin n)`, and `Matrix (Fin n) (Fin n) ℝ`.

## Main declarations

- **Fredholm first-kind midpoint quadrature-collocation**:
  `Papers.arxiv_2506_00702.quadStep`, `Papers.arxiv_2506_00702.collocNode`,
  `Papers.arxiv_2506_00702.quadNode`, `Papers.arxiv_2506_00702.quadMidpoint`,
  `Papers.arxiv_2506_00702.fredholmMatrix`, `Papers.arxiv_2506_00702.fredholmSymMatrix`,
  `Papers.arxiv_2506_00702.fredholmRhs`, `Papers.arxiv_2506_00702.fredholmSolVec`,
  `Papers.arxiv_2506_00702.quadMidpoint_eq`, `Papers.arxiv_2506_00702.quadMidpoint_mem_Ioo`,
  `Papers.arxiv_2506_00702.fredholmMatrix_toEuclideanLin_apply`,
  `Papers.arxiv_2506_00702.fredholmMatrix_toeplitz`,
  `Papers.arxiv_2506_00702.fredholmSymMatrix_toeplitz`,
  `Papers.arxiv_2506_00702.isSymm_fredholmSymMatrix`.
- **Small-scale inverse problems (`shaw`, `heat`, `gravity`)**:
  `Papers.arxiv_2506_00702.shawExactSol`, `Papers.arxiv_2506_00702.shawPsi`,
  `Papers.arxiv_2506_00702.shawKernel`, `Papers.arxiv_2506_00702.shawExactSol_pos`,
  `Papers.arxiv_2506_00702.shawKernel_nonneg`,
  `Papers.arxiv_2506_00702.shawKernel_eq_of_psi_ne_zero`,
  `Papers.arxiv_2506_00702.heatConvKernel`, `Papers.arxiv_2506_00702.heatExactSol`,
  `Papers.arxiv_2506_00702.heatConvKernel_pos`, `Papers.arxiv_2506_00702.heatExactSol_nonneg`,
  `Papers.arxiv_2506_00702.heatExactSol_at_junctions`,
  `Papers.arxiv_2506_00702.heatExactSol_continuous_junction_limits`,
  `Papers.arxiv_2506_00702.gravityExactSol`, `Papers.arxiv_2506_00702.gravityKernel`,
  `Papers.arxiv_2506_00702.gravityExactSol_zero`,
  `Papers.arxiv_2506_00702.gravityExactSol_one`,
  `Papers.arxiv_2506_00702.gravityExactSol_pos_of_mem_Ioo`,
  `Papers.arxiv_2506_00702.gravityKernel_symm`, `Papers.arxiv_2506_00702.gravityKernel_pos`,
  `Papers.arxiv_2506_00702.gravityKernel_le_one`,
  `Papers.arxiv_2506_00702.isSymm_gravitySymMatrix`,
  `Papers.arxiv_2506_00702.gravitySymMatrix_toeplitz`,
  `Papers.arxiv_2506_00702.not_isSymm_gravityCollocMatrix_two`.
- **Reaction-diffusion PDE and $P_1$ finite element mesh-size convergence**:
  `Papers.arxiv_2506_00702.pdeDomain`, `Papers.arxiv_2506_00702.pdeExactSol`,
  `Papers.arxiv_2506_00702.pdeRhs`, `Papers.arxiv_2506_00702.femMeshSize`,
  `Papers.arxiv_2506_00702.mem_frontier_pdeDomain_iff`,
  `Papers.arxiv_2506_00702.pdeExactSol_eq_zero_on_frontier`,
  `Papers.arxiv_2506_00702.hasDerivAt_pdeExactSol_x`,
  `Papers.arxiv_2506_00702.hasDerivAt_pdeExactSol_xx`,
  `Papers.arxiv_2506_00702.hasDerivAt_pdeExactSol_y`,
  `Papers.arxiv_2506_00702.hasDerivAt_pdeExactSol_yy`,
  `Papers.arxiv_2506_00702.pdeExactSol_solves_reactionDiffusion`,
  `Papers.arxiv_2506_00702.femMeshSize_one`, `Papers.arxiv_2506_00702.femMeshSize_pos`,
  `Papers.arxiv_2506_00702.femMeshSize_succ`,
  `Papers.arxiv_2506_00702.tendsto_femMeshSize_zero`,
  `Papers.arxiv_2506_00702.tendsto_stabGradIter_of_posDef_and_one_step_meshSize`.

## Source correspondence

Corresponds to `Main_File.tex` (`arXiv:2506.00702v1`), lines
998–1724:
- Section 4.3.1, Fredholm discretization (`\eqref{Fredholm1}`,
  `\eqref{Fredholm5}`, `\eqref{Fredholm7}`, `\eqref{Fredholm8}`, lines 1000–1018):
  `quadStep`, `collocNode`, `quadNode`, `quadMidpoint`, `fredholmMatrix`, `fredholmSymMatrix`,
  `fredholmRhs`, `fredholmSolVec`, `quadMidpoint_eq`, `quadMidpoint_mem_Ioo`,
  `fredholmMatrix_toEuclideanLin_apply`, `fredholmMatrix_toeplitz`,
  `fredholmSymMatrix_toeplitz`, `isSymm_fredholmSymMatrix`.
- Section 4.3.1, `shaw` (`\eqref{Fredholm2}`, `\eqref{SetPar2}`, `\eqref{Fredholm3}`,
  lines 1021–1039): `shawExactSol`, `shawPsi`, `shawKernel`, `shawExactSol_pos`,
  `shawKernel_nonneg`, `shawKernel_eq_of_psi_ne_zero`.
- Section 4.3.1, `heat` (`\eqref{Heat2}`, lines 1180–1197): `heatConvKernel`, `heatExactSol`,
  `heatConvKernel_pos`, `heatExactSol_nonneg`, `heatExactSol_at_junctions`,
  `heatExactSol_continuous_junction_limits`.
- Section 4.3.1, `gravity` (`\eqref{GravSol}`, lines 1324–1334): `gravityExactSol`,
  `gravityKernel`, `gravityExactSol_zero`, `gravityExactSol_one`,
  `gravityExactSol_pos_of_mem_Ioo`, `gravityKernel_symm`, `gravityKernel_pos`,
  `gravityKernel_le_one`, `isSymm_gravitySymMatrix`, `gravitySymMatrix_toeplitz`,
  `not_isSymm_gravityCollocMatrix_two`.
- Section 4.3.2 (`\label{LSP1}`, `\eqref{Equat1}`–`\eqref{Appro3}`, lines 1457–1486):
  `pdeDomain`, `pdeExactSol`, `pdeRhs`, `femMeshSize`, `mem_frontier_pdeDomain_iff`,
  `pdeExactSol_eq_zero_on_frontier`, `hasDerivAt_pdeExactSol_x`, `hasDerivAt_pdeExactSol_xx`,
  `hasDerivAt_pdeExactSol_y`, `hasDerivAt_pdeExactSol_yy`,
  `pdeExactSol_solves_reactionDiffusion`, `femMeshSize_one`, `femMeshSize_pos`,
  `femMeshSize_succ`, `tendsto_femMeshSize_zero`,
  `tendsto_stabGradIter_of_posDef_and_one_step_meshSize`.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2506_00702

/-! ### 1. Fredholm First-Kind Midpoint Quadrature-Collocation -/

/-- Uniform quadrature step size $h = (b - a) / n$ on $[a, b]$. -/
noncomputable def quadStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n

/-- Definitional expansion of `quadStep`. -/
theorem quadStep_def (a b : ℝ) (n : ℕ) : quadStep a b n = (b - a) / n := by rfl

/-- Collocation node $s_i = c + (i + 1) h$ (0-indexed `i : Fin n` for 1-indexed $s_1, \dots, s_n$).
-/
noncomputable def collocNode (c a b : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  c + ((i : ℕ) + 1 : ℝ) * quadStep a b n

/-- Definitional expansion of `collocNode`. -/
theorem collocNode_def (c a b : ℝ) (n : ℕ) (i : Fin n) :
    collocNode c a b n i = c + ((i : ℕ) + 1 : ℝ) * quadStep a b n := by rfl

/-- Right-endpoint quadrature node $t_j = a + (j + 1) h$ (0-indexed `j : Fin n`). -/
noncomputable def quadNode (a b : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  a + ((j : ℕ) + 1 : ℝ) * quadStep a b n

/-- Definitional expansion of `quadNode`. -/
theorem quadNode_def (a b : ℝ) (n : ℕ) (j : Fin n) :
    quadNode a b n j = a + ((j : ℕ) + 1 : ℝ) * quadStep a b n := by rfl

/-- Midpoint quadrature node $t_j^\star = t_j - h / 2$. -/
noncomputable def quadMidpoint (a b : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  quadNode a b n j - quadStep a b n / 2

/-- Definitional expansion of `quadMidpoint`. -/
theorem quadMidpoint_def (a b : ℝ) (n : ℕ) (j : Fin n) :
    quadMidpoint a b n j = quadNode a b n j - quadStep a b n / 2 := by rfl

/-- Midpoint quadrature-collocation matrix $A_{ij} = h \, K(s_i, t_j^\star)$. -/
noncomputable def fredholmMatrix (K : ℝ → ℝ → ℝ) (a b c : ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ quadStep a b n * K (collocNode c a b n i) (quadMidpoint a b n j)

/-- Definitional expansion of `fredholmMatrix`. -/
theorem fredholmMatrix_def (K : ℝ → ℝ → ℝ) (a b c : ℝ) (n : ℕ) :
    fredholmMatrix K a b c n =
      Matrix.of fun i j ↦ quadStep a b n * K (collocNode c a b n i) (quadMidpoint a b n j) := by
  rfl

/-- Entry formula for `fredholmMatrix`. -/
@[simp]
theorem fredholmMatrix_apply (K : ℝ → ℝ → ℝ) (a b c : ℝ) (n : ℕ) (i j : Fin n) :
    fredholmMatrix K a b c n i j =
      quadStep a b n * K (collocNode c a b n i) (quadMidpoint a b n j) := by rfl

/-- Symmetric midpoint quadrature-collocation matrix $A_{ij} = h \, K(t_i^\star, t_j^\star)$
using collocation points $s_i = t_i^\star$. -/
noncomputable def fredholmSymMatrix (K : ℝ → ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ quadStep a b n * K (quadMidpoint a b n i) (quadMidpoint a b n j)

/-- Definitional expansion of `fredholmSymMatrix`. -/
theorem fredholmSymMatrix_def (K : ℝ → ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    fredholmSymMatrix K a b n =
      Matrix.of fun i j ↦ quadStep a b n * K (quadMidpoint a b n i) (quadMidpoint a b n j) := by
  rfl

/-- Entry formula for `fredholmSymMatrix`. -/
@[simp]
theorem fredholmSymMatrix_apply (K : ℝ → ℝ → ℝ) (a b : ℝ) (n : ℕ) (i j : Fin n) :
    fredholmSymMatrix K a b n i j =
      quadStep a b n * K (quadMidpoint a b n i) (quadMidpoint a b n j) := by rfl

/-- Collocated right-hand side vector $b_i = f(s_i)$. -/
noncomputable def fredholmRhs (f : ℝ → ℝ) (a b c : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ f (collocNode c a b n i)

/-- Definitional expansion of `fredholmRhs`. -/
theorem fredholmRhs_def (f : ℝ → ℝ) (a b c : ℝ) (n : ℕ) :
    fredholmRhs f a b c n = WithLp.toLp 2 fun i ↦ f (collocNode c a b n i) := by rfl

/-- Coordinate formula for `fredholmRhs`. -/
@[simp]
theorem fredholmRhs_apply (f : ℝ → ℝ) (a b c : ℝ) (n : ℕ) (i : Fin n) :
    fredholmRhs f a b c n i = f (collocNode c a b n i) := by rfl

/-- Sampled exact solution vector $x^\star_j = x^\star(t_j^\star)$. -/
noncomputable def fredholmSolVec (xStar : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ xStar (quadMidpoint a b n j)

/-- Definitional expansion of `fredholmSolVec`. -/
theorem fredholmSolVec_def (xStar : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    fredholmSolVec xStar a b n = WithLp.toLp 2 fun j ↦ xStar (quadMidpoint a b n j) := by rfl

/-- Coordinate formula for `fredholmSolVec`. -/
@[simp]
theorem fredholmSolVec_apply (xStar : ℝ → ℝ) (a b : ℝ) (n : ℕ) (j : Fin n) :
    fredholmSolVec xStar a b n j = xStar (quadMidpoint a b n j) := by rfl

/-- Closed form $t_j^\star = a + (j + 1/2) h$ for the midpoint quadrature nodes. -/
theorem quadMidpoint_eq (a b : ℝ) (n : ℕ) (j : Fin n) :
    quadMidpoint a b n j = a + ((j : ℕ) + (1 / 2 : ℝ)) * quadStep a b n := by
  rw [quadMidpoint_def, quadNode_def]; ring

/-- Every midpoint quadrature node $t_j^\star$ lies strictly inside $(a, b)$ when $a < b$. -/
theorem quadMidpoint_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (j : Fin n) :
    quadMidpoint a b n j ∈ Set.Ioo a b := by
  rw [quadMidpoint_eq, quadStep_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < (b - a) / (n : ℝ) := div_pos hba hn_pos
  have hj_nonneg : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hj_lt : ((j : ℕ) : ℝ) + 1 / 2 < (n : ℝ) := by
    have h1 : ((j : ℕ) + 1 : ℕ) ≤ n := j.isLt
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  constructor
  · have : 0 < (((j : ℕ) : ℝ) + 1 / 2) * ((b - a) / (n : ℝ)) :=
      mul_pos (by linarith) hh
    linarith
  · have hmul : (((j : ℕ) : ℝ) + 1 / 2) * ((b - a) / (n : ℝ)) <
        (n : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hj_lt hh
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith

/-- Matrix-vector action of `fredholmMatrix` on `fredholmSolVec` recovers the discretized
Fredholm sum $\sum_{j=1}^n h K(s_i, t_j^\star) x^\star(t_j^\star)$. -/
theorem fredholmMatrix_toEuclideanLin_apply (K : ℝ → ℝ → ℝ) (xStar : ℝ → ℝ) (a b c : ℝ)
    (n : ℕ) (i : Fin n) :
    (fredholmMatrix K a b c n).toEuclideanLin (fredholmSolVec xStar a b n) i =
      ∑ j : Fin n,
        quadStep a b n * K (collocNode c a b n i) (quadMidpoint a b n j) *
          xStar (quadMidpoint a b n j) := by
  change ((fredholmMatrix K a b c n) *ᵥ (fredholmSolVec xStar a b n).ofLp) i = _
  simp [Matrix.mulVec, dotProduct]

/-- For a convolution kernel $K(s, t) = \varphi(s - t)$, `fredholmMatrix` is Toeplitz. -/
theorem fredholmMatrix_toeplitz {K : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} (hK : ∀ s t, K s t = φ (s - t))
    (a b c : ℝ) (n : ℕ) {i₁ j₁ i₂ j₂ : Fin n}
    (h : (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ)) :
    fredholmMatrix K a b c n i₁ j₁ = fredholmMatrix K a b c n i₂ j₂ := by
  simp only [fredholmMatrix_apply, hK]
  have hreal : ((i₁ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ) = ((i₂ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ) := by
    exact_mod_cast h
  have hdiff :
      collocNode c a b n i₁ - quadMidpoint a b n j₁ =
        collocNode c a b n i₂ - quadMidpoint a b n j₂ := by
    rw [collocNode_def, collocNode_def, quadMidpoint_eq, quadMidpoint_eq]
    linear_combination hreal * quadStep a b n
  rw [hdiff]

/-- For a convolution kernel $K(s, t) = \varphi(s - t)$, `fredholmSymMatrix` is Toeplitz. -/
theorem fredholmSymMatrix_toeplitz {K : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} (hK : ∀ s t, K s t = φ (s - t))
    (a b : ℝ) (n : ℕ) {i₁ j₁ i₂ j₂ : Fin n}
    (h : (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ)) :
    fredholmSymMatrix K a b n i₁ j₁ = fredholmSymMatrix K a b n i₂ j₂ := by
  simp only [fredholmSymMatrix_apply, hK]
  have hreal : ((i₁ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ) = ((i₂ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ) := by
    exact_mod_cast h
  have hdiff :
      quadMidpoint a b n i₁ - quadMidpoint a b n j₁ =
        quadMidpoint a b n i₂ - quadMidpoint a b n j₂ := by
    rw [quadMidpoint_eq, quadMidpoint_eq, quadMidpoint_eq, quadMidpoint_eq]
    linear_combination hreal * quadStep a b n
  rw [hdiff]

/-- For a symmetric kernel $K(s, t) = K(t, s)$, `fredholmSymMatrix` is symmetric. -/
theorem isSymm_fredholmSymMatrix {K : ℝ → ℝ → ℝ} (hK : ∀ s t, K s t = K t s)
    (a b : ℝ) (n : ℕ) : (fredholmSymMatrix K a b n).IsSymm := by
  ext i j
  simp [hK]

/-! ### 2. Small-Scale Inverse Problems (`shaw`, `heat`, `gravity`) -/

/-! #### 2.1 The Shaw Test Problem -/

/-- Exact solution of the Shaw inverse problem:
$x^\star(t) = 2 \exp(-6(t - 4/5)^2) + \exp(-2(t + 1/2)^2)$. -/
noncomputable def shawExactSol (t : ℝ) : ℝ :=
  2 * Real.exp (-6 * (t - 4 / 5) ^ 2) + Real.exp (-2 * (t + 1 / 2) ^ 2)

/-- Definitional expansion of `shawExactSol`. -/
theorem shawExactSol_def (t : ℝ) :
    shawExactSol t = 2 * Real.exp (-6 * (t - 4 / 5) ^ 2) + Real.exp (-2 * (t + 1 / 2) ^ 2) := by
  rfl

/-- Phase function $\psi(s, t) = \pi (\sin s + \cos t)$ of the Shaw kernel. -/
noncomputable def shawPsi (s t : ℝ) : ℝ :=
  Real.pi * (Real.sin s + Real.cos t)

/-- Definitional expansion of `shawPsi`. -/
theorem shawPsi_def (s t : ℝ) : shawPsi s t = Real.pi * (Real.sin s + Real.cos t) := by rfl

/-- Kernel of the Shaw inverse problem with continuous extension $\mathrm{sinc}(0) = 1$:
$K(s, t) = (\cos s + \cos t)^2 (\sin(\psi(s, t)) / \psi(s, t))^2$. -/
noncomputable def shawKernel (s t : ℝ) : ℝ :=
  (Real.cos s + Real.cos t) ^ 2 *
    (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) (shawPsi s t) +
      Set.indicator ({0} : Set ℝ)ᶜ (fun u ↦ Real.sin u / u) (shawPsi s t)) ^ 2

/-- Definitional expansion of `shawKernel`. -/
theorem shawKernel_def (s t : ℝ) :
    shawKernel s t =
      (Real.cos s + Real.cos t) ^ 2 *
        (Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) (shawPsi s t) +
          Set.indicator ({0} : Set ℝ)ᶜ (fun u ↦ Real.sin u / u) (shawPsi s t)) ^ 2 := by rfl

/-- The Shaw exact solution is strictly positive everywhere on $\mathbb{R}$. -/
theorem shawExactSol_pos (t : ℝ) : 0 < shawExactSol t := by
  rw [shawExactSol_def]; positivity

/-- The Shaw kernel is everywhere nonnegative. -/
theorem shawKernel_nonneg (s t : ℝ) : 0 ≤ shawKernel s t := by
  rw [shawKernel_def]; positivity

/-- Closed form of the Shaw kernel away from the removable singularity $\psi(s, t) = 0$. -/
theorem shawKernel_eq_of_psi_ne_zero {s t : ℝ} (h : shawPsi s t ≠ 0) :
    shawKernel s t =
      (Real.cos s + Real.cos t) ^ 2 * (Real.sin (shawPsi s t) / shawPsi s t) ^ 2 := by
  have hnot : shawPsi s t ∉ ({0} : Set ℝ) := h
  have hmem : shawPsi s t ∈ ({0} : Set ℝ)ᶜ := h
  rw [shawKernel_def, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]

/-! #### 2.2 The Heat Test Problem -/

/-- Causal convolution kernel $\mathcal{K}_\kappa(u)$ of the inverse heat problem, extended by
$0$ for $u \le 0$. -/
noncomputable def heatConvKernel (κ u : ℝ) : ℝ :=
  Set.indicator (Set.Ioi 0)
    (fun v ↦ (2 * κ * Real.sqrt Real.pi * v ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(4 * κ ^ 2 * v)⁻¹)) u

/-- Definitional expansion of `heatConvKernel`. -/
theorem heatConvKernel_def (κ u : ℝ) :
    heatConvKernel κ u =
      Set.indicator (Set.Ioi 0)
        (fun v ↦
          (2 * κ * Real.sqrt Real.pi * v ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(4 * κ ^ 2 * v)⁻¹)) u := by
  rfl

/-- Piecewise exact solution $x^\star(t)$ of the inverse heat problem. -/
noncomputable def heatExactSol (t : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) (1 / 10)) (fun v ↦ (300 / 4 : ℝ) * v ^ 2) t +
    Set.indicator (Set.Ioc (1 / 10 : ℝ) (3 / 20)) (fun v ↦ 3 / 4 + (20 * v - 2) * (3 - 20 * v)) t +
    Set.indicator (Set.Ioc (3 / 20 : ℝ) (1 / 2)) (fun v ↦ (3 / 4 : ℝ) * Real.exp (2 * (3 - 20 * v)))
      t

/-- Definitional expansion of `heatExactSol`. -/
theorem heatExactSol_def (t : ℝ) :
    heatExactSol t =
      Set.indicator (Set.Icc (0 : ℝ) (1 / 10)) (fun v ↦ (300 / 4 : ℝ) * v ^ 2) t +
        Set.indicator (Set.Ioc (1 / 10 : ℝ) (3 / 20))
          (fun v ↦ 3 / 4 + (20 * v - 2) * (3 - 20 * v)) t +
        Set.indicator (Set.Ioc (3 / 20 : ℝ) (1 / 2))
          (fun v ↦ (3 / 4 : ℝ) * Real.exp (2 * (3 - 20 * v))) t := by rfl

/-- For $\kappa > 0$ and $u > 0$, the inverse heat convolution kernel is strictly positive. -/
theorem heatConvKernel_pos {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u) : 0 < heatConvKernel κ u := by
  rw [heatConvKernel_def, Set.indicator_of_mem hu]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hur : 0 < u ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hu _
  positivity

/-- The piecewise exact solution of the inverse heat problem is nonnegative everywhere. -/
theorem heatExactSol_nonneg (t : ℝ) : 0 ≤ heatExactSol t := by
  rw [heatExactSol_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
  · refine Set.indicator_nonneg (fun v hv ↦ ?_) t
    have h2a : 0 ≤ 20 * v - 2 := by linarith [hv.1]
    have h2b : 0 ≤ 3 - 20 * v := by linarith [hv.2]
    have hprod : 0 ≤ (20 * v - 2) * (3 - 20 * v) := mul_nonneg h2a h2b
    linarith
  · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t

/-- Exact values of `heatExactSol` at the piecewise junctions $1/10$, $3/20$, and $1/2$. -/
theorem heatExactSol_at_junctions :
    heatExactSol (1 / 10) = 3 / 4 ∧
      heatExactSol (3 / 20) = 3 / 4 ∧
      heatExactSol (1 / 2) = (3 / 4 : ℝ) * Real.exp (-14) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heatExactSol_def,
      Set.indicator_of_mem (show (1 / 10 : ℝ) ∈ Set.Icc 0 (1 / 10) by constructor <;> norm_num),
      Set.indicator_of_notMem (show (1 / 10 : ℝ) ∉ Set.Ioc (1 / 10) (3 / 20) by simp),
      Set.indicator_of_notMem (show (1 / 10 : ℝ) ∉ Set.Ioc (3 / 20) (1 / 2) by norm_num)]
    norm_num
  · rw [heatExactSol_def,
      Set.indicator_of_notMem (show (3 / 20 : ℝ) ∉ Set.Icc 0 (1 / 10) by norm_num),
      Set.indicator_of_mem (show (3 / 20 : ℝ) ∈ Set.Ioc (1 / 10) (3 / 20) by
        constructor <;> norm_num),
      Set.indicator_of_notMem (show (3 / 20 : ℝ) ∉ Set.Ioc (3 / 20) (1 / 2) by simp)]
    norm_num
  · rw [heatExactSol_def,
      Set.indicator_of_notMem (show (1 / 2 : ℝ) ∉ Set.Icc 0 (1 / 10) by norm_num),
      Set.indicator_of_notMem (show (1 / 2 : ℝ) ∉ Set.Ioc (1 / 10) (3 / 20) by norm_num),
      Set.indicator_of_mem (show (1 / 2 : ℝ) ∈ Set.Ioc (3 / 20) (1 / 2) by
        constructor <;> norm_num)]
    norm_num

/-- `heatExactSol` is continuous at the interior junctions $1/10$ and $3/20$, strictly positive at
$1/2$, and vanishes identically for $t > 1/2$ (exhibiting a jump discontinuity at $1/2$). -/
theorem heatExactSol_continuous_junction_limits :
    ContinuousAt heatExactSol (1 / 10) ∧
      ContinuousAt heatExactSol (3 / 20) ∧
      0 < heatExactSol (1 / 2) ∧
      ∀ t, 1 / 2 < t → heatExactSol t = 0 := by
  have hval := heatExactSol_at_junctions
  have hc10 : ContinuousAt heatExactSol (1 / 10) := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ (300 / 4 : ℝ) * t ^ 2)
          (Set.Iio (1 / 10)) (1 / 10) :=
        ((continuous_const.mul (continuous_pow 2)).continuousAt).continuousWithinAt
      have heq : (fun t : ℝ ↦ (300 / 4 : ℝ) * t ^ 2) =ᶠ[𝓝[<] (1 / 10)] heatExactSol := by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht
        rw [heatExactSol_def,
          Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) (1 / 10) from ⟨ht.1.le, ht.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht.2]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht.2]),
          add_zero, add_zero]
      refine hcont.congr_of_eventuallyEq heq.symm ?_
      rw [hval.1]; norm_num
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ (3 / 4 : ℝ) + (20 * t - 2) * (3 - 20 * t))
          (Set.Ioi (1 / 10)) (1 / 10) := by
        fun_prop
      have heq : (fun t : ℝ ↦ (3 / 4 : ℝ) + (20 * t - 2) * (3 - 20 * t)) =ᶠ[𝓝[>] (1 / 10)]
          heatExactSol := by
        filter_upwards [Ioo_mem_nhdsGT (show (1 / 10 : ℝ) < 3 / 20 by norm_num)] with t ht
        rw [heatExactSol_def,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht.1]),
          Set.indicator_of_mem (show t ∈ Set.Ioc (1 / 10 : ℝ) (3 / 20) from ⟨ht.1, ht.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht.2]),
          zero_add, add_zero]
      refine hcont.congr_of_eventuallyEq heq.symm ?_
      rw [hval.1]; norm_num
  have hc15 : ContinuousAt heatExactSol (3 / 20) := by
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ (3 / 4 : ℝ) + (20 * t - 2) * (3 - 20 * t))
          (Set.Iio (3 / 20)) (3 / 20) := by
        fun_prop
      have heq : (fun t : ℝ ↦ (3 / 4 : ℝ) + (20 * t - 2) * (3 - 20 * t)) =ᶠ[𝓝[<] (3 / 20)]
          heatExactSol := by
        filter_upwards [Ioo_mem_nhdsLT (show (1 / 10 : ℝ) < 3 / 20 by norm_num)] with t ht
        rw [heatExactSol_def,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht.1]),
          Set.indicator_of_mem (show t ∈ Set.Ioc (1 / 10 : ℝ) (3 / 20) from ⟨ht.1, ht.2.le⟩),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, ht.2]),
          zero_add, add_zero]
      refine hcont.congr_of_eventuallyEq heq.symm ?_
      rw [hval.2.1]; norm_num
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ (3 / 4 : ℝ) * Real.exp (2 * (3 - 20 * t)))
          (Set.Ioi (3 / 20)) (3 / 20) := by
        fun_prop
      have heq : (fun t : ℝ ↦ (3 / 4 : ℝ) * Real.exp (2 * (3 - 20 * t))) =ᶠ[𝓝[>] (3 / 20)]
          heatExactSol := by
        filter_upwards [Ioo_mem_nhdsGT (show (3 / 20 : ℝ) < 1 / 2 by norm_num)] with t ht
        rw [heatExactSol_def,
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht.1]),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, ht.1]),
          Set.indicator_of_mem (show t ∈ Set.Ioc (3 / 20 : ℝ) (1 / 2) from ⟨ht.1, ht.2.le⟩),
          zero_add, zero_add]
      refine hcont.congr_of_eventuallyEq heq.symm ?_
      rw [hval.2.1]; norm_num
  refine ⟨hc10, hc15, ?_, ?_⟩
  · rw [hval.2.2]; positivity
  · intro t ht
    rw [heatExactSol_def,
      Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
      Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
      Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
      zero_add, zero_add]

/-! #### 2.3 The Gravity Surveying Test Problem -/

/-- Exact solution of the gravity surveying inverse problem:
$x^\star(t) = \sin(\pi t) + \frac{1}{2} \sin(2 \pi t)$. -/
noncomputable def gravityExactSol (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * t)

/-- Definitional expansion of `gravityExactSol`. -/
theorem gravityExactSol_def (t : ℝ) :
    gravityExactSol t = Real.sin (Real.pi * t) + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * t) := by
  rfl

/-- Convolution kernel of the gravity surveying inverse problem:
$K(s, t) = (1 + (s - t)^2)^{-3/2}$. -/
noncomputable def gravityKernel (s t : ℝ) : ℝ :=
  (1 + (s - t) ^ 2) ^ (-(3 / 2 : ℝ))

/-- Definitional expansion of `gravityKernel`. -/
theorem gravityKernel_def (s t : ℝ) :
    gravityKernel s t = (1 + (s - t) ^ 2) ^ (-(3 / 2 : ℝ)) := by rfl

/-- Boundary value $x^\star(0) = 0$ of the gravity exact solution. -/
@[simp]
theorem gravityExactSol_zero : gravityExactSol 0 = 0 := by
  simp [gravityExactSol_def]

/-- Boundary value $x^\star(1) = 0$ of the gravity exact solution. -/
@[simp]
theorem gravityExactSol_one : gravityExactSol 1 = 0 := by
  simp [gravityExactSol_def]

/-- Positivity of the gravity exact solution on the open interval $(0, 1)$. -/
theorem gravityExactSol_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gravityExactSol t := by
  have hfac : gravityExactSol t = Real.sin (Real.pi * t) * (1 + Real.cos (Real.pi * t)) := by
    rw [gravityExactSol_def, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    ring
  rw [hfac]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt_pi : Real.pi * t < Real.pi := by nlinarith [ht.2]
  have hpos_pi : 0 < Real.pi * t := mul_pos hpi ht.1
  have hsin : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi hpos_pi hlt_pi
  have hcos : -1 < Real.cos (Real.pi * t) := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hpos_pi.le, hlt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨hpi.le, le_rfl⟩) hlt_pi
    simpa [Real.cos_pi] using hlt
  exact mul_pos hsin (by linarith)

/-- Symmetry $K(s, t) = K(t, s)$ of the gravity kernel. -/
theorem gravityKernel_symm (s t : ℝ) : gravityKernel s t = gravityKernel t s := by
  rw [gravityKernel_def, gravityKernel_def, show (s - t) ^ 2 = (t - s) ^ 2 by ring]

/-- Strict positivity of the gravity kernel everywhere. -/
theorem gravityKernel_pos (s t : ℝ) : 0 < gravityKernel s t := by
  rw [gravityKernel_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Upper bound $K(s, t) \le 1$ on the gravity kernel. -/
theorem gravityKernel_le_one (s t : ℝ) : gravityKernel s t ≤ 1 := by
  rw [gravityKernel_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (s - t)]) (by norm_num)

/-- Symmetric midpoint discretization of the gravity problem produces a symmetric matrix. -/
theorem isSymm_gravitySymMatrix (n : ℕ) : (fredholmSymMatrix gravityKernel 0 1 n).IsSymm :=
  isSymm_fredholmSymMatrix gravityKernel_symm 0 1 n

/-- Symmetric midpoint discretization of the gravity problem produces a Toeplitz matrix. -/
theorem gravitySymMatrix_toeplitz (n : ℕ) {i₁ j₁ i₂ j₂ : Fin n}
    (h : (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ)) :
    fredholmSymMatrix gravityKernel 0 1 n i₁ j₁ = fredholmSymMatrix gravityKernel 0 1 n i₂ j₂ :=
  fredholmSymMatrix_toeplitz (φ := fun u ↦ (1 + u ^ 2) ^ (-(3 / 2 : ℝ)))
    (fun _ _ ↦ rfl) 0 1 n h

/-- Non-symmetric endpoint collocation ($s_i = i h$, $t_j^\star = (j - 1/2) h$) fails to preserve
symmetry for the gravity kernel already at $n = 2$, showing that symmetric midpoint collocation
$s_i = t_i^\star$ is necessary for the symmetric Toeplitz matrix in the gravity problem. -/
theorem not_isSymm_gravityCollocMatrix_two : ¬ (fredholmMatrix gravityKernel 0 1 0 2).IsSymm := by
  intro hsym
  have h01 : fredholmMatrix gravityKernel 0 1 0 2 0 1 =
      fredholmMatrix gravityKernel 0 1 0 2 1 0 := by
    have h := congrFun (congrFun hsym 1) 0
    simpa [Matrix.transpose_apply] using h
  simp only [fredholmMatrix_apply, gravityKernel_def, collocNode_def, quadMidpoint_eq,
    quadStep_def] at h01
  norm_num at h01
  have hgt : (25 / 16 : ℝ) ^ (-(3 / 2 : ℝ)) < (17 / 16 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
  linarith

/-! ### 3. Reaction-Diffusion PDE and $P_1$ FEM Discretization -/

/-- Square spatial domain $\Omega = [-1, 1] \times [-1, 1] \subset \mathbb{R}^2$. -/
def pdeDomain : Set (ℝ × ℝ) :=
  Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- Definitional expansion of `pdeDomain`. -/
theorem pdeDomain_def : pdeDomain = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Membership characterization for `pdeDomain`. -/
@[simp]
theorem mem_pdeDomain_iff (p : ℝ × ℝ) :
    p ∈ pdeDomain ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) := by
  rw [pdeDomain_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- Analytical exact solution of the reaction-diffusion boundary value problem:
$u^\star(x, y) = \cos(\frac{\pi}{2} x) \sin(4 \pi y) - (x^2 - 1)(y^2 - 1)$. -/
noncomputable def pdeExactSol (x y : ℝ) : ℝ :=
  Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y) - (x ^ 2 - 1) * (y ^ 2 - 1)

/-- Definitional expansion of `pdeExactSol`. -/
theorem pdeExactSol_def (x y : ℝ) :
    pdeExactSol x y =
      Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y) -
        (x ^ 2 - 1) * (y ^ 2 - 1) := by rfl

/-- Manufactured right-hand side $f = -\Delta u^\star + \kappa^2 u^\star$ of the
reaction-diffusion equation. -/
noncomputable def pdeRhs (κ x y : ℝ) : ℝ :=
  ((Real.pi / 2) ^ 2 + (4 * Real.pi) ^ 2 + κ ^ 2) *
      (Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y)) +
    2 * (x ^ 2 + y ^ 2 - 2) - κ ^ 2 * (x ^ 2 - 1) * (y ^ 2 - 1)

/-- Definitional expansion of `pdeRhs`. -/
theorem pdeRhs_def (κ x y : ℝ) :
    pdeRhs κ x y =
      ((Real.pi / 2) ^ 2 + (4 * Real.pi) ^ 2 + κ ^ 2) *
          (Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y)) +
        2 * (x ^ 2 + y ^ 2 - 2) - κ ^ 2 * (x ^ 2 - 1) * (y ^ 2 - 1) := by rfl

/-- Mesh size $h_i = \sqrt{2} / 2^{i - 1}$ of the $i$-th regular triangulation refinement. -/
noncomputable def femMeshSize (i : ℕ) : ℝ :=
  Real.sqrt 2 / (2 : ℝ) ^ (i - 1)

/-- Definitional expansion of `femMeshSize`. -/
theorem femMeshSize_def (i : ℕ) : femMeshSize i = Real.sqrt 2 / (2 : ℝ) ^ (i - 1) := by rfl

/-- Explicit characterization of the topological boundary $\partial \Omega$ of the square
$\Omega = [-1, 1] \times [-1, 1]$. -/
theorem mem_frontier_pdeDomain_iff (p : ℝ × ℝ) :
    p ∈ frontier pdeDomain ↔ p ∈ pdeDomain ∧ (p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1) := by
  have hcl : closure pdeDomain = pdeDomain :=
    (isClosed_Icc.prod isClosed_Icc).closure_eq
  have hint : interior pdeDomain = Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    rw [pdeDomain_def, interior_prod_eq, interior_Icc]
  rw [frontier, Set.mem_sdiff, hcl, hint, Set.mem_prod]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    rw [mem_pdeDomain_iff] at hp
    by_contra h
    push Not at h
    rcases h with ⟨hx1, hx2, hy1, hy2⟩
    exact hnot ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hx1), lt_of_le_of_ne hp.1.2 hx2⟩,
      ⟨lt_of_le_of_ne hp.2.1 (Ne.symm hy1), lt_of_le_of_ne hp.2.2 hy2⟩⟩
  · rintro ⟨hp, hbd⟩
    refine ⟨hp, fun hmem ↦ ?_⟩
    rcases hbd with h | h | h | h
    · linarith [hmem.1.1]
    · linarith [hmem.1.2]
    · linarith [hmem.2.1]
    · linarith [hmem.2.2]

/-- The exact solution $u^\star$ satisfies the homogeneous Dirichlet condition $u^\star = 0$ on
$\partial \Omega$. -/
theorem pdeExactSol_eq_zero_on_frontier :
    ∀ p ∈ frontier pdeDomain, pdeExactSol p.1 p.2 = 0 := by
  intro p hp
  rw [mem_frontier_pdeDomain_iff] at hp
  rw [pdeExactSol_def]
  rcases hp.2 with h | h | h | h
  · rw [h]
    have hcos : Real.cos (Real.pi / 2 * (-1)) = 0 := by
      rw [mul_neg_one, Real.cos_neg, Real.cos_pi_div_two]
    rw [hcos]; ring
  · rw [h, mul_one, Real.cos_pi_div_two]; ring
  · rw [h]
    have hsin : Real.sin (4 * Real.pi * (-1)) = 0 := by
      have : 4 * Real.pi * (-1) = (-4 : ℤ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [hsin]; ring
  · rw [h]
    have hsin : Real.sin (4 * Real.pi * 1) = 0 := by
      have : 4 * Real.pi * 1 = (4 : ℤ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [hsin]; ring

/-- First partial derivative $\partial_x u^\star(x, y)$. -/
theorem hasDerivAt_pdeExactSol_x (x y : ℝ) :
    HasDerivAt (fun u ↦ pdeExactSol u y)
      (-(Real.pi / 2) * Real.sin ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y) -
        2 * x * (y ^ 2 - 1)) x := by
  have h1 : HasDerivAt (fun u ↦ Real.cos ((Real.pi / 2) * u) * Real.sin (4 * Real.pi * y))
      (-(Real.pi / 2) * Real.sin ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y)) x := by
    have hlin : HasDerivAt (fun u ↦ (Real.pi / 2) * u) (Real.pi / 2) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.pi / 2)
    have hcos : HasDerivAt (fun u ↦ Real.cos ((Real.pi / 2) * u))
        (-Real.sin ((Real.pi / 2) * x) * (Real.pi / 2)) x :=
      (Real.hasDerivAt_cos ((Real.pi / 2) * x)).comp x hlin
    convert hcos.mul_const (Real.sin (4 * Real.pi * y)) using 1; ring
  have h2 : HasDerivAt (fun u ↦ (u ^ 2 - 1) * (y ^ 2 - 1)) (2 * x * (y ^ 2 - 1)) x := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).sub_const 1)
    exact hsq.mul_const (y ^ 2 - 1)
  simpa only [pdeExactSol_def] using h1.fun_sub h2

/-- Second partial derivative $\partial_{xx} u^\star(x, y)$. -/
theorem hasDerivAt_pdeExactSol_xx (x y : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ pdeExactSol u y) s)
      (-((Real.pi / 2) ^ 2) * Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y) -
        2 * (y ^ 2 - 1)) x := by
  have hfun : (fun s ↦ deriv (fun u ↦ pdeExactSol u y) s) =
      fun s ↦ -(Real.pi / 2) * Real.sin ((Real.pi / 2) * s) * Real.sin (4 * Real.pi * y) -
        2 * s * (y ^ 2 - 1) :=
    funext fun s ↦ (hasDerivAt_pdeExactSol_x s y).deriv
  rw [hfun]
  have h1 : HasDerivAt
      (fun s ↦ -(Real.pi / 2) * Real.sin ((Real.pi / 2) * s) * Real.sin (4 * Real.pi * y))
      (-((Real.pi / 2) ^ 2) * Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y)) x := by
    have hlin : HasDerivAt (fun s ↦ (Real.pi / 2) * s) (Real.pi / 2) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.pi / 2)
    have hsin : HasDerivAt (fun s ↦ Real.sin ((Real.pi / 2) * s))
        (Real.cos ((Real.pi / 2) * x) * (Real.pi / 2)) x :=
      (Real.hasDerivAt_sin ((Real.pi / 2) * x)).comp x hlin
    convert (hsin.const_mul (-(Real.pi / 2))).mul_const (Real.sin (4 * Real.pi * y)) using 1
    ring
  have h2 : HasDerivAt (fun s ↦ 2 * s * (y ^ 2 - 1)) (2 * (y ^ 2 - 1)) x := by
    convert (((hasDerivAt_id' x).const_mul 2).mul_const (y ^ 2 - 1)) using 1; ring
  exact h1.fun_sub h2

/-- First partial derivative $\partial_y u^\star(x, y)$. -/
theorem hasDerivAt_pdeExactSol_y (x y : ℝ) :
    HasDerivAt (fun v ↦ pdeExactSol x v)
      (4 * Real.pi * Real.cos ((Real.pi / 2) * x) * Real.cos (4 * Real.pi * y) -
        (x ^ 2 - 1) * (2 * y)) y := by
  have h1 : HasDerivAt (fun v ↦ Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * v))
      (4 * Real.pi * Real.cos ((Real.pi / 2) * x) * Real.cos (4 * Real.pi * y)) y := by
    have hlin : HasDerivAt (fun v ↦ 4 * Real.pi * v) (4 * Real.pi) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (4 * Real.pi)
    have hsin : HasDerivAt (fun v ↦ Real.sin (4 * Real.pi * v))
        (Real.cos (4 * Real.pi * y) * (4 * Real.pi)) y :=
      (Real.hasDerivAt_sin (4 * Real.pi * y)).comp y hlin
    convert hsin.const_mul (Real.cos ((Real.pi / 2) * x)) using 1; ring
  have h2 : HasDerivAt (fun v ↦ (x ^ 2 - 1) * (v ^ 2 - 1)) ((x ^ 2 - 1) * (2 * y)) y := by
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 1) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).sub_const 1)
    exact hsq.const_mul (x ^ 2 - 1)
  simpa only [pdeExactSol_def] using h1.fun_sub h2

/-- Second partial derivative $\partial_{yy} u^\star(x, y)$. -/
theorem hasDerivAt_pdeExactSol_yy (x y : ℝ) :
    HasDerivAt (fun t ↦ deriv (fun v ↦ pdeExactSol x v) t)
      (-((4 * Real.pi) ^ 2) * Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y) -
        2 * (x ^ 2 - 1)) y := by
  have hfun : (fun t ↦ deriv (fun v ↦ pdeExactSol x v) t) =
      fun t ↦ 4 * Real.pi * Real.cos ((Real.pi / 2) * x) * Real.cos (4 * Real.pi * t) -
        (x ^ 2 - 1) * (2 * t) :=
    funext fun t ↦ (hasDerivAt_pdeExactSol_y x t).deriv
  rw [hfun]
  have h1 : HasDerivAt
      (fun t ↦ 4 * Real.pi * Real.cos ((Real.pi / 2) * x) * Real.cos (4 * Real.pi * t))
      (-((4 * Real.pi) ^ 2) * Real.cos ((Real.pi / 2) * x) * Real.sin (4 * Real.pi * y)) y := by
    have hlin : HasDerivAt (fun t ↦ 4 * Real.pi * t) (4 * Real.pi) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (4 * Real.pi)
    have hcos : HasDerivAt (fun t ↦ Real.cos (4 * Real.pi * t))
        (-Real.sin (4 * Real.pi * y) * (4 * Real.pi)) y :=
      (Real.hasDerivAt_cos (4 * Real.pi * y)).comp y hlin
    convert hcos.const_mul (4 * Real.pi * Real.cos ((Real.pi / 2) * x)) using 1; ring
  have h2 : HasDerivAt (fun t ↦ (x ^ 2 - 1) * (2 * t)) (2 * (x ^ 2 - 1)) y := by
    convert (((hasDerivAt_id' y).const_mul 2).const_mul (x ^ 2 - 1)) using 1; ring
  exact h1.fun_sub h2

/-- The exact solution $u^\star$ solves the reaction-diffusion PDE
$-\Delta u^\star + \kappa^2 u^\star = f$ pointwise everywhere on $\mathbb{R}^2$. -/
theorem pdeExactSol_solves_reactionDiffusion (κ x y : ℝ) :
    -deriv (fun s ↦ deriv (fun u ↦ pdeExactSol u y) s) x -
      deriv (fun t ↦ deriv (fun v ↦ pdeExactSol x v) t) y +
      κ ^ 2 * pdeExactSol x y = pdeRhs κ x y := by
  rw [(hasDerivAt_pdeExactSol_xx x y).deriv, (hasDerivAt_pdeExactSol_yy x y).deriv,
    pdeExactSol_def, pdeRhs_def]
  ring

/-- Coarsest mesh size $h_1 = \sqrt{2}$. -/
@[simp]
theorem femMeshSize_one : femMeshSize 1 = Real.sqrt 2 := by
  simp [femMeshSize_def]

/-- Strict positivity of every triangulation mesh size $h_i > 0$. -/
theorem femMeshSize_pos (i : ℕ) : 0 < femMeshSize i := by
  rw [femMeshSize_def]; positivity

/-- Regular refinement halves the mesh size: $h_{i + 1} = h_i / 2$ for $i \ge 1$. -/
theorem femMeshSize_succ {i : ℕ} (hi : 1 ≤ i) : femMeshSize (i + 1) = femMeshSize i / 2 := by
  rw [femMeshSize_def, femMeshSize_def]
  have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [hsub, pow_succ, div_div]

/-- The mesh sizes $h_i = \sqrt{2} / 2^{i - 1}$ converge to $0$ as $i \to \infty$. -/
theorem tendsto_femMeshSize_zero : Filter.Tendsto femMeshSize Filter.atTop (nhds 0) := by
  have hrew : femMeshSize = fun i : ℕ ↦ Real.sqrt 2 * (1 / 2 : ℝ) ^ (i - 1) := by
    funext i
    rw [femMeshSize_def, div_eq_mul_inv, ← inv_pow, one_div]
  rw [hrew]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift : Filter.Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i - 1)) Filter.atTop (nhds 0) :=
    hpow.comp (tendsto_sub_atTop_nat 1)
  simpa only [mul_zero] using hshift.const_mul (Real.sqrt 2)

/-- For any SPD finite-element stiffness matrix $A \in \mathbb{R}^{n \times n}$, nonzero exact
solution $x^\star = A^{-1} b$, constant stepsize $\alpha$, and mesh level $i$:
1. the stabilized gradient iterates converge to $x^\star$ from every initial guess whenever
   $\gamma > \max(0, (\|I - \alpha A\|_2 - 1) / \sigma_{n-1}(A)^2)$;
2. there exists a threshold $\Gamma > 0$ such that for all $\gamma > \Gamma$, a single stabilized
   gradient step from $x_0 = 0$ already satisfies the mesh-size relative-error stopping criterion
   $\|x^\star - x_\gamma^{[1]}\| / \|x^\star\| < h_i$. -/
theorem tendsto_stabGradIter_of_posDef_and_one_step_meshSize {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    (hb : exactSol A b ≠ 0) (α : ℝ) (i : ℕ) :
    (∀ {γ : ℝ},
      max 0 ((‖1 - α • A‖ - 1) / (Matrix.toEuclideanLin A).singularValues (n - 1) ^ 2) < γ →
        ∀ x₀, Filter.Tendsto (stabGradIter A b (fun _ ↦ α) γ x₀) Filter.atTop
          (nhds (exactSol A b))) ∧
    (∃ Γ > 0, ∀ {γ : ℝ}, Γ < γ →
      ‖exactSol A b - stabGradIter A b (fun _ ↦ α) γ 0 1‖ / ‖exactSol A b‖ <
        femMeshSize i) := by
  refine ⟨fun hγ x₀ ↦
    tendsto_stabGradIter_const_exactSol_of_gt_threshold hA.isUnit b α hγ x₀, ?_⟩
  have hlim : Filter.Tendsto (fun γ : ℝ ↦ stabGradIter A b (fun _ ↦ α) γ 0 1)
      Filter.atTop (nhds (exactSol A b)) :=
    tendsto_stabGradIter_gamma_atTop_exactSol hA.isUnit b α 0 le_rfl
  have hnorm : Filter.Tendsto
      (fun γ : ℝ ↦ ‖exactSol A b - stabGradIter A b (fun _ ↦ α) γ 0 1‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hx_pos : 0 < ‖exactSol A b‖ := norm_pos_iff.mpr hb
  have hrel : Filter.Tendsto
      (fun γ : ℝ ↦ ‖exactSol A b - stabGradIter A b (fun _ ↦ α) γ 0 1‖ / ‖exactSol A b‖)
      Filter.atTop (nhds 0) := by
    simpa only [zero_div] using hnorm.div_const ‖exactSol A b‖
  obtain ⟨Γ₀, hΓ₀⟩ := Filter.eventually_atTop.mp
    (hrel.eventually (gt_mem_nhds (femMeshSize_pos i)))
  refine ⟨max 1 Γ₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 Γ₀), fun {γ} hγ ↦ ?_⟩
  exact hΓ₀ γ (le_trans (le_max_right 1 Γ₀) hγ.le)

end Papers.arxiv_2506_00702
