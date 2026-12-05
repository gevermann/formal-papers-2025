module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhibin Yan, "When Tangent Plane = Limit of
   Secant Plane", arXiv:2502.10484 (v1), https://arxiv.org/abs/2502.10484v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Secant Planes and Total Differentiability: Core Definitions

Core definitions for the formalization of Zhibin Yan, *"When Tangent Plane = Limit of Secant
Plane"* (`arXiv:2502.10484v1`).

## Main declarations

- `Papers.arxiv_2502_10484.secantIncrementMatrix`: the $2 \times 2$ increment matrix with columns
  $A - P$ and $B - P$ in $\mathbb{R}^2$.
- `Papers.arxiv_2502_10484.secantValueRow`: the $1 \times 2$ row matrix of function increments
  $[f(A) - f(P) \quad f(B) - f(P)]$.
- `Papers.arxiv_2502_10484.secantSlopeMatrix`: the $1 \times 2$ slope matrix
  $[f(A) - f(P) \quad f(B) - f(P)] \cdot [A - P \quad B - P]^{-1}$.
- `Papers.arxiv_2502_10484.secantPlaneEval`: affine evaluation of the secant plane through
  $(P, f(P))$, $(A, f(A))$, and $(B, f(B))$ at a point $Q \in \mathbb{R}^2$.
- `Papers.arxiv_2502_10484.jacobianCLM`: the continuous linear functional on
  `EuclideanSpace ℝ (Fin 2)` represented by a $1 \times 2$ Jacobian matrix $J$.
- `Papers.arxiv_2502_10484.fderivRowMatrix`: the $1 \times 2$ Jacobian matrix representing a
  continuous linear functional on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2502_10484.hasFDerivAt_jacobianCLM_iff`: equivalence between `HasFDerivAt` and the
  Jacobian limit condition.

## Source correspondence

- `TangentPlane.tex`, lines 110–157 (Eq. `\ref{EqTotalDiff}`): increment matrix, Jacobian matrix,
  and total differentiability at $P$.
- `TangentPlane.tex`, lines 167–176 (Eq. `\ref{EqKey}`) and lines 328–345: secant slope matrix
  $[\alpha_k \quad \beta_k]$ and secant plane equation
  $z = z_0 + \alpha_k(x - x_0) + \beta_k(y - y_0)$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_10484

open Filter Topology

public section

/-- The $2 \times 2$ matrix whose columns are the displacement vectors $A - P$ and $B - P$ in
$\mathbb{R}^2$:
$$\begin{bmatrix} A_0 - P_0 & B_0 - P_0 \\ A_1 - P_1 & B_1 - P_1 \end{bmatrix}.$$ -/
def secantIncrementMatrix (P A B : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if j = 0 then A i - P i else B i - P i

theorem secantIncrementMatrix_def (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantIncrementMatrix P A B =
      Matrix.of fun i j : Fin 2 ↦ if j = 0 then A i - P i else B i - P i := by
  unfold secantIncrementMatrix
  rfl

@[simp]
theorem secantIncrementMatrix_apply_zero (P A B : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    secantIncrementMatrix P A B i 0 = A i - P i := by
  unfold secantIncrementMatrix
  rfl

@[simp]
theorem secantIncrementMatrix_apply_one (P A B : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    secantIncrementMatrix P A B i 1 = B i - P i := by
  unfold secantIncrementMatrix
  rfl

/-- The $1 \times 2$ row matrix of function value increments
$[f(A) - f(P) \quad f(B) - f(P)]$. -/
def secantValueRow (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then f A - f P else f B - f P

theorem secantValueRow_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantValueRow f P A B =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then f A - f P else f B - f P := by
  unfold secantValueRow
  rfl

@[simp]
theorem secantValueRow_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantValueRow f P A B 0 0 = f A - f P := by
  unfold secantValueRow
  rfl

@[simp]
theorem secantValueRow_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantValueRow f P A B 0 1 = f B - f P := by
  unfold secantValueRow
  rfl

/-- The $1 \times 2$ secant slope matrix
$$[f(A) - f(P) \quad f(B) - f(P)] \cdot
\begin{bmatrix} A_0 - P_0 & B_0 - P_0 \\ A_1 - P_1 & B_1 - P_1 \end{bmatrix}^{-1}.$$ -/
noncomputable def secantSlopeMatrix (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 2) ℝ :=
  secantValueRow f P A B * (secantIncrementMatrix P A B)⁻¹

theorem secantSlopeMatrix_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B : EuclideanSpace ℝ (Fin 2)) :
    secantSlopeMatrix f P A B = secantValueRow f P A B * (secantIncrementMatrix P A B)⁻¹ := by
  unfold secantSlopeMatrix
  rfl

/-- Affine evaluation $z_0 + \alpha (Q_0 - P_0) + \beta (Q_1 - P_1)$ of the secant plane passing
through $(P, f(P))$, $(A, f(A))$, and $(B, f(B))$, where
$[\alpha \quad \beta] = \mathrm{secantSlopeMatrix}\ f\ P\ A\ B$. -/
noncomputable def secantPlaneEval (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B Q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  f P + secantSlopeMatrix f P A B 0 0 * (Q 0 - P 0) +
    secantSlopeMatrix f P A B 0 1 * (Q 1 - P 1)

theorem secantPlaneEval_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P A B Q : EuclideanSpace ℝ (Fin 2)) :
    secantPlaneEval f P A B Q =
      f P + secantSlopeMatrix f P A B 0 0 * (Q 0 - P 0) +
        secantSlopeMatrix f P A B 0 1 * (Q 1 - P 1) := by
  unfold secantPlaneEval
  rfl

/-- The continuous linear functional on `EuclideanSpace ℝ (Fin 2)` given by multiplication by a
$1 \times 2$ Jacobian matrix $J$: $\Delta \mapsto J_{0,0}\Delta_0 + J_{0,1}\Delta_1$. -/
noncomputable def jacobianCLM (J : Matrix (Fin 1) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  J 0 0 • EuclideanSpace.proj (0 : Fin 2) + J 0 1 • EuclideanSpace.proj (1 : Fin 2)

theorem jacobianCLM_def (J : Matrix (Fin 1) (Fin 2) ℝ) :
    jacobianCLM J =
      J 0 0 • EuclideanSpace.proj (0 : Fin 2) + J 0 1 • EuclideanSpace.proj (1 : Fin 2) := by
  unfold jacobianCLM
  rfl

@[simp]
theorem jacobianCLM_apply (J : Matrix (Fin 1) (Fin 2) ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    jacobianCLM J Δ = J 0 0 * Δ 0 + J 0 1 * Δ 1 := by
  simp [jacobianCLM, smul_eq_mul]

/-- The $1 \times 2$ Jacobian matrix associated to a continuous linear functional
$L : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2) \to_L[\mathbb{R}] \mathbb{R}$. -/
noncomputable def fderivRowMatrix (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ L (EuclideanSpace.single j 1)

theorem fderivRowMatrix_def (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    fderivRowMatrix L =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ L (EuclideanSpace.single j 1) := by
  unfold fderivRowMatrix
  rfl

@[simp]
theorem fderivRowMatrix_apply_zero (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    fderivRowMatrix L 0 0 = L (EuclideanSpace.single 0 1) := by
  unfold fderivRowMatrix
  rfl

@[simp]
theorem fderivRowMatrix_apply_one (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    fderivRowMatrix L 0 1 = L (EuclideanSpace.single 1 1) := by
  unfold fderivRowMatrix
  rfl

@[simp]
theorem jacobianCLM_fderivRowMatrix (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    jacobianCLM (fderivRowMatrix L) = L := by
  ext Δ
  have hΔ : Δ = Δ 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      Δ 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  conv_rhs => rw [hΔ]
  simp [map_add, map_smul, smul_eq_mul, mul_comm]

@[simp]
theorem fderivRowMatrix_jacobianCLM (J : Matrix (Fin 1) (Fin 2) ℝ) :
    fderivRowMatrix (jacobianCLM J) = J := by
  ext i j
  fin_cases i
  fin_cases j <;> simp

/-- A function $f : \mathbb{R}^2 \to \mathbb{R}$ has total derivative represented by the
$1 \times 2$ Jacobian matrix $J$ at $P$ if and only if
$$\lim_{\Delta \to 0,\, \Delta \ne 0}
\frac{|f(P + \Delta) - f(P) - (J_{0,0}\Delta_0 + J_{0,1}\Delta_1)|}{\|\Delta\|} = 0.$$ -/
theorem hasFDerivAt_jacobianCLM_iff (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (J : Matrix (Fin 1) (Fin 2) ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt f (jacobianCLM J) P ↔
      Tendsto (fun Δ : EuclideanSpace ℝ (Fin 2) ↦
        |f (P + Δ) - f P - (J 0 0 * Δ 0 + J 0 1 * Δ 1)| / ‖Δ‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto]
  have hwithin :
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - P‖⁻¹ * ‖f x - f P - jacobianCLM J (x - P)‖) (𝓝 P) (𝓝 0) ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - P‖⁻¹ * ‖f x - f P - jacobianCLM J (x - P)‖) (𝓝[≠] P) (𝓝 0) := by
    refine ⟨fun h ↦ h.mono_left nhdsWithin_le_nhds, fun h ↦ ?_⟩
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (h ε hε)] with x hx
    by_cases hxP : x = P
    · subst hxP
      simpa using hε
    · exact hx hxP
  rw [hwithin]
  have hmap : Tendsto (fun Δ : EuclideanSpace ℝ (Fin 2) ↦ P + Δ) (𝓝[≠] 0) (𝓝[≠] P) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun Δ : EuclideanSpace ℝ (Fin 2) ↦ P + Δ) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
      simpa using hΔ
  have hcomp :
      Tendsto (fun Δ : EuclideanSpace ℝ (Fin 2) ↦
        ‖P + Δ - P‖⁻¹ * ‖f (P + Δ) - f P - jacobianCLM J (P + Δ - P)‖) (𝓝[≠] 0) (𝓝 0) ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - P‖⁻¹ * ‖f x - f P - jacobianCLM J (x - P)‖) (𝓝[≠] P) (𝓝 0) := by
    constructor
    · intro h
      have hsub : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - P) (𝓝[≠] P) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - P) P :=
            (continuous_id.sub continuous_const).continuousAt
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact sub_ne_zero.mpr hx
      simpa [Function.comp_def, add_sub_cancel] using h.comp hsub
    · intro h
      exact h.comp hmap
  rw [← hcomp]
  refine tendsto_congr fun Δ ↦ ?_
  simp only [add_sub_cancel_left, jacobianCLM_apply, Real.norm_eq_abs]
  ring

/-- Total differentiability of $f$ at $P$ is equivalent to the existence of a $1 \times 2$
Jacobian matrix $J$ satisfying `HasFDerivAt f (jacobianCLM J) P`. -/
theorem differentiableAt_iff_exists_jacobian (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ f P ↔ ∃ J : Matrix (Fin 1) (Fin 2) ℝ, HasFDerivAt f (jacobianCLM J) P := by
  constructor
  · intro hf
    exact ⟨fderivRowMatrix (fderiv ℝ f P), by simpa using hf.hasFDerivAt⟩
  · rintro ⟨J, hJ⟩
    exact hJ.differentiableAt

end

end Papers.arxiv_2502_10484
