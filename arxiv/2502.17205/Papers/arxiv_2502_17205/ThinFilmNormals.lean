module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Layer Thin Film Unit Normal and Tangent Frames

Formalization of the unit normal and tangent vectors at the fluid-fluid interface $z = f$ and
free surface $z = f + g$ in Section 2 (`sec:2`, `main.tex:542–553`) of Rahul Barthwal and
Christian Rohde, *A hyperbolic model for two-layer thin film flow with a perfectly soluble
anti-surfactant* (`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`), proved under standard Lean
axioms.

## Main definitions

* `normalVec`, `tangentVec`, `interfaceNormalVec`, `interfaceTangentVec`, `freeSurfaceNormalVec`,
  `freeSurfaceTangentVec`: unit normal and tangent vectors at $z = f$ and $z = f + g$
  (`main.tex:542–553`).

## Main results

* `normalVec_norm_sq`, `tangentVec_norm_sq`, `normalVec_dot_tangentVec`,
  `interface_normal_tangent_orthonormal`, `freeSurface_normal_tangent_orthonormal`: unit norm and
  orthogonality of the interface and free-surface frames.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### Unit normal and tangent vectors at $z = f$ and $z = f + g$ (`main.tex:542–553`) -/

/-- Outward unit normal $\hat{\mathbf{n}}(h_x) = (1 + h_x^2)^{-1/2} (-h_x, 1)^\top$ to
$z = h(x, t)$. -/
def normalVec (hx : ℝ) : Fin 2 → ℝ :=
  ![-(hx / Real.sqrt (1 + hx ^ 2)), 1 / Real.sqrt (1 + hx ^ 2)]

@[simp] lemma normalVec_zero (hx : ℝ) : normalVec hx 0 = -(hx / Real.sqrt (1 + hx ^ 2)) := by
  simp [normalVec]

@[simp] lemma normalVec_one (hx : ℝ) : normalVec hx 1 = 1 / Real.sqrt (1 + hx ^ 2) := by
  simp [normalVec]

/-- Unit tangent $\hat{\mathbf{t}}(h_x) = (1 + h_x^2)^{-1/2} (1, h_x)^\top$ to $z = h(x, t)$. -/
def tangentVec (hx : ℝ) : Fin 2 → ℝ :=
  ![1 / Real.sqrt (1 + hx ^ 2), hx / Real.sqrt (1 + hx ^ 2)]

@[simp] lemma tangentVec_zero (hx : ℝ) : tangentVec hx 0 = 1 / Real.sqrt (1 + hx ^ 2) := by
  simp [tangentVec]

@[simp] lemma tangentVec_one (hx : ℝ) : tangentVec hx 1 = hx / Real.sqrt (1 + hx ^ 2) := by
  simp [tangentVec]

/-- Outward unit normal $\hat{\mathbf{n}}_1$ at the fluid-fluid interface $z = f$. -/
def interfaceNormalVec (fx : ℝ) : Fin 2 → ℝ := normalVec fx

/-- Unit tangent $\hat{\mathbf{t}}_1$ at the fluid-fluid interface $z = f$. -/
def interfaceTangentVec (fx : ℝ) : Fin 2 → ℝ := tangentVec fx

/-- Outward unit normal $\hat{\mathbf{n}}_2$ at the free surface $z = f + g$. -/
def freeSurfaceNormalVec (fx gx : ℝ) : Fin 2 → ℝ := normalVec (fx + gx)

/-- Unit tangent $\hat{\mathbf{t}}_2$ at the free surface $z = f + g$. -/
def freeSurfaceTangentVec (fx gx : ℝ) : Fin 2 → ℝ := tangentVec (fx + gx)

/-- The outward normal vector $\hat{\mathbf{n}}(h_x)$ has Euclidean norm $1$. -/
theorem normalVec_norm_sq (hx : ℝ) : (normalVec hx 0) ^ 2 + (normalVec hx 1) ^ 2 = 1 := by
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hsq : Real.sqrt (1 + hx ^ 2) ^ 2 = 1 + hx ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [normalVec_zero, normalVec_one]
  field_simp
  nlinarith

/-- The tangent vector $\hat{\mathbf{t}}(h_x)$ has Euclidean norm $1$. -/
theorem tangentVec_norm_sq (hx : ℝ) : (tangentVec hx 0) ^ 2 + (tangentVec hx 1) ^ 2 = 1 := by
  have hpos : 0 < 1 + hx ^ 2 := by positivity
  have hsq : Real.sqrt (1 + hx ^ 2) ^ 2 = 1 + hx ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + hx ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [tangentVec_zero, tangentVec_one]
  field_simp
  nlinarith

/-- The outward normal $\hat{\mathbf{n}}(h_x)$ and tangent $\hat{\mathbf{t}}(h_x)$ are
orthogonal. -/
theorem normalVec_dot_tangentVec (hx : ℝ) :
    dotProduct (normalVec hx) (tangentVec hx) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, normalVec_zero, normalVec_one, tangentVec_zero,
    tangentVec_one]
  ring

/-- Unit norm and orthogonality at the interface $z = f$. -/
theorem interface_normal_tangent_orthonormal (fx : ℝ) :
    (interfaceNormalVec fx 0) ^ 2 + (interfaceNormalVec fx 1) ^ 2 = 1 ∧
      (interfaceTangentVec fx 0) ^ 2 + (interfaceTangentVec fx 1) ^ 2 = 1 ∧
      dotProduct (interfaceNormalVec fx) (interfaceTangentVec fx) = 0 := by
  unfold interfaceNormalVec interfaceTangentVec
  exact ⟨normalVec_norm_sq fx, tangentVec_norm_sq fx, normalVec_dot_tangentVec fx⟩

/-- Unit norm and orthogonality at the free surface $z = f + g$. -/
theorem freeSurface_normal_tangent_orthonormal (fx gx : ℝ) :
    (freeSurfaceNormalVec fx gx 0) ^ 2 + (freeSurfaceNormalVec fx gx 1) ^ 2 = 1 ∧
      (freeSurfaceTangentVec fx gx 0) ^ 2 + (freeSurfaceTangentVec fx gx 1) ^ 2 = 1 ∧
      dotProduct (freeSurfaceNormalVec fx gx) (freeSurfaceTangentVec fx gx) = 0 := by
  unfold freeSurfaceNormalVec freeSurfaceTangentVec
  exact ⟨normalVec_norm_sq (fx + gx), tangentVec_norm_sq (fx + gx),
    normalVec_dot_tangentVec (fx + gx)⟩

end Papers.arxiv_2502_17205
