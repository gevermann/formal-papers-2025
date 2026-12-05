module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radially Symmetric Harmonic Map Heat Flow: Continuous Formulation

This module formalizes Section 1 and the continuous PDE / weighted operator formulation of
Section 2 of Nam Anh Nguyen and Arnold Reusken, *Discretization error analysis for a radially
symmetric harmonic map heat flow problem* (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`):

1. **Polar radially symmetric sphere ansatz and domain-guarded partial derivatives**:
   `radialSphereMap`, `norm_radialSphereMap`, `radialSphereMap_mem_sphere`, and domain-guarded
   partial derivatives `partialX` (on `[0, 1]`) and `partialT` (on `[0, T]`).
2. **Singular radial linear spatial operator, weighted inner product, Dirichlet energy, and
   classical PDE**:
   `radialLinearDiffOp` ($L w = -w_{xx} - \frac{1}{x} w_x$) with the power identity
   $x^{2 - \alpha} L(x^\alpha) = -\alpha^2$, `radialWeightedInner` with integration-by-parts
   symmetry and positive definiteness, `radialDirichletEnergy`, `polarSphereEnergy` with the polar
   reduction $E(u) = \pi \mathcal{E}(w)$ and energy decomposition, and the classical PDE predicates
   `IsInhomogeneousRadialHMHFSolution` and `IsRadialHMHFSolution` witnessed by the exact
   Belavin–Polyakov harmonic-map family $u(x, t) = 2 \arctan(k x)$.

## Main declarations

* `Papers.arxiv_2503_03525.radialSphereMap`, `Papers.arxiv_2503_03525.norm_radialSphereMap`,
  `Papers.arxiv_2503_03525.radialSphereMap_mem_sphere`
* `Papers.arxiv_2503_03525.partialX`, `Papers.arxiv_2503_03525.partialT`
* `Papers.arxiv_2503_03525.radialLinearDiffOp`,
  `Papers.arxiv_2503_03525.mul_radialLinearDiffOp_rpow`
* `Papers.arxiv_2503_03525.radialWeightedInner`,
  `Papers.arxiv_2503_03525.radialWeightedInner_radialLinearDiffOp`,
  `Papers.arxiv_2503_03525.radialWeightedInner_radialLinearDiffOp_self_nonneg`,
  `Papers.arxiv_2503_03525.radialWeightedInner_radialLinearDiffOp_self_eq_zero_iff`
* `Papers.arxiv_2503_03525.radialDirichletEnergy`, `Papers.arxiv_2503_03525.polarSphereEnergy`,
  `Papers.arxiv_2503_03525.polarSphereEnergy_eq_pi_mul_radialDirichletEnergy`,
  `Papers.arxiv_2503_03525.radialDirichletEnergy_eq_radialWeightedInner_add_integral`
* `Papers.arxiv_2503_03525.IsInhomogeneousRadialHMHFSolution`,
  `Papers.arxiv_2503_03525.IsRadialHMHFSolution`,
  `Papers.arxiv_2503_03525.isInhomogeneousRadialHMHFSolution_two_mul_arctan`,
  `Papers.arxiv_2503_03525.isRadialHMHFSolution_zero`

## Source correspondence

`HMHFdiscreteRevision.tex`:
* Section 1:
  `radialSphereMap`, `norm_radialSphereMap`, `radialSphereMap_mem_sphere`,
  `radialRadius`, `cartesianRadialSphereMap`, `cartesianRadialSphereMap_polar`,
  `norm_cartesianRadialSphereMap`, `cartesianRadialSphereMap_mem_sphere`,
  `norm_sq_grad_cartesianRadialSphereMap`, `cartesianRadialSphereMap_hmhf_iff`,
  `radialDirichletEnergy`, `polarSphereEnergy`,
  `polarSphereEnergy_eq_pi_mul_radialDirichletEnergy`.
* Section 2:
  `partialX`, `partialT`, `radialLinearDiffOp`, `radialWeightedInner`,
  `radialWeightedInner_radialLinearDiffOp`, `IsInhomogeneousRadialHMHFSolution`,
  `IsRadialHMHFSolution`, `isInhomogeneousRadialHMHFSolution_two_mul_arctan`.
* Section 3 (line 270) and Section 5 (line 499):
  `mul_radialLinearDiffOp_rpow`, `radialDirichletEnergy_eq_radialWeightedInner_add_integral`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_03525

/-! ### 1. Polar Radially Symmetric Sphere Ansatz and Domain-Guarded Partial Derivatives -/

/-- Polar radially symmetric ansatz
`(r, ψ, t) ↦ (cos ψ * sin (u r t), sin ψ * sin (u r t), cos (u r t))` into
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def radialSphereMap (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.cos ψ * Real.sin (u r t), Real.sin ψ * Real.sin (u r t), Real.cos (u r t)]

/-- Definitional unfolding of `radialSphereMap`. -/
theorem radialSphereMap_def (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    radialSphereMap u r ψ t =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos ψ * Real.sin (u r t), Real.sin ψ * Real.sin (u r t), Real.cos (u r t)] := rfl

@[simp, grind =]
theorem radialSphereMap_apply_zero (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    radialSphereMap u r ψ t 0 = Real.cos ψ * Real.sin (u r t) := rfl

@[simp, grind =]
theorem radialSphereMap_apply_one (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    radialSphereMap u r ψ t 1 = Real.sin ψ * Real.sin (u r t) := rfl

@[simp, grind =]
theorem radialSphereMap_apply_two (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    radialSphereMap u r ψ t 2 = Real.cos (u r t) := rfl

/-- Pointwise unit-norm property `‖radialSphereMap u r ψ t‖ = 1` in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_radialSphereMap (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    ‖radialSphereMap u r ψ t‖ = 1 := by
  have hsq : ‖radialSphereMap u r ψ t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [radialSphereMap_apply_zero, radialSphereMap_apply_one, radialSphereMap_apply_two]
    calc
      (Real.cos ψ * Real.sin (u r t)) ^ 2 + (Real.sin ψ * Real.sin (u r t)) ^ 2 +
          Real.cos (u r t) ^ 2
        = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by
            ring
      _ = 1 * Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq (u r t)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (radialSphereMap u r ψ t)])

/-- `radialSphereMap u r ψ t` lies in the unit sphere `Metric.sphere 0 1` of
`EuclideanSpace ℝ (Fin 3)` for all `(r, ψ, t)`. -/
theorem radialSphereMap_mem_sphere (u : ℝ → ℝ → ℝ) (r ψ t : ℝ) :
    radialSphereMap u r ψ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_radialSphereMap]

private lemma uniqueDiffOn_Icc_zero_one : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc zero_lt_one

private lemma uniqueDiffOn_Icc_zero_of_pos {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) :=
  uniqueDiffOn_Icc hT

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo {a b : ℝ} :
    ∀ (k : ℕ) (f : ℝ → ℝ) {x : ℝ}, x ∈ Set.Ioo a b →
      iteratedDerivWithin k f (Set.Icc a b) x = iteratedDeriv k f x
  | 0, f, _, _ => by simp
  | k + 1, f, x, hx => by
      have heq : iteratedDerivWithin k f (Set.Icc a b) =ᶠ[𝓝 x] iteratedDeriv k f := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo k f hy
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
        heq.deriv_eq, iteratedDeriv_succ]

/-- Spatial `k`-th partial derivative of `u : ℝ → ℝ → ℝ` restricted to the unit interval
`Set.Icc 0 1`. -/
noncomputable def partialX (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDerivWithin k (fun s ↦ u s t) (Set.Icc 0 1) x

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX k u x t = iteratedDerivWithin k (fun s ↦ u s t) (Set.Icc 0 1) x := rfl

@[simp, grind =]
theorem partialX_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) : partialX 0 u x t = u x t := by
  simp [partialX]

/-- For `k = 1`, `partialX 1 u x t` equals `derivWithin (fun s ↦ u s t) (Set.Icc 0 1) x`. -/
theorem partialX_one (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX 1 u x t = derivWithin (fun s ↦ u s t) (Set.Icc 0 1) x := by
  simp [partialX]

/-- Recurrence
`partialX (k + 1) u x t = derivWithin (fun s ↦ partialX k u s t) (Set.Icc 0 1) x`. -/
theorem partialX_succ (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (k + 1) u x t = derivWithin (fun s ↦ partialX k u s t) (Set.Icc 0 1) x := by
  simp [partialX, iteratedDerivWithin_succ]

/-- Agreement of `partialX k u x t` with `iteratedDeriv` when `s ↦ u s t` is `C^k` at
`x ∈ Set.Icc 0 1`. -/
theorem partialX_eq_iteratedDeriv_of_contDiffAt {k : ℕ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : ContDiffAt ℝ k (fun s ↦ u s t) x) (hx : x ∈ Set.Icc 0 1) :
    partialX k u x t = iteratedDeriv k (fun s ↦ u s t) x :=
  iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one h hx

/-- Agreement of `partialX k u x t` with `iteratedDeriv` when `s ↦ u s t` is globally `C^k` and
`x ∈ Set.Icc 0 1`. -/
theorem partialX_eq_iteratedDeriv_of_contDiff {k : ℕ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : ContDiff ℝ k (fun s ↦ u s t)) (hx : x ∈ Set.Icc 0 1) :
    partialX k u x t = iteratedDeriv k (fun s ↦ u s t) x :=
  partialX_eq_iteratedDeriv_of_contDiffAt h.contDiffAt hx

/-- Agreement of `partialX 1 u x t` with `deriv` when `s ↦ u s t` is differentiable at
`x ∈ Set.Icc 0 1`. -/
theorem partialX_one_eq_deriv_of_differentiableAt {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun s ↦ u s t) x) (hx : x ∈ Set.Icc 0 1) :
    partialX 1 u x t = deriv (fun s ↦ u s t) x := by
  rw [partialX_one, h.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]

/-- Unconditional agreement of `partialX k u x t` with `iteratedDeriv` on the open interior
`Set.Ioo 0 1`. -/
theorem partialX_eq_iteratedDeriv_of_mem_Ioo (k : ℕ) (u : ℝ → ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (t : ℝ) :
    partialX k u x t = iteratedDeriv k (fun s ↦ u s t) x :=
  iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo k (fun s ↦ u s t) hx

/-- Unconditional agreement of `partialX 1 u x t` with `deriv` on the open interior
`Set.Ioo 0 1`. -/
theorem partialX_one_eq_deriv_of_mem_Ioo (u : ℝ → ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (t : ℝ) :
    partialX 1 u x t = deriv (fun s ↦ u s t) x := by
  rw [partialX_eq_iteratedDeriv_of_mem_Ioo 1 u hx t, iteratedDeriv_one]

/-- Temporal `k`-th partial derivative of `u : ℝ → ℝ → ℝ` restricted to the time interval
`Set.Icc 0 T`. -/
noncomputable def partialT (T : ℝ) (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDerivWithin k (fun τ ↦ u x τ) (Set.Icc 0 T) t

/-- Definitional unfolding of `partialT`. -/
theorem partialT_def (T : ℝ) (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT T k u x t = iteratedDerivWithin k (fun τ ↦ u x τ) (Set.Icc 0 T) t := rfl

@[simp, grind =]
theorem partialT_zero (T : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : partialT T 0 u x t = u x t := by
  simp [partialT]

/-- For `k = 1`, `partialT T 1 u x t` equals `derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) t`. -/
theorem partialT_one (T : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT T 1 u x t = derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) t := by
  simp [partialT]

/-- Recurrence
`partialT T (k + 1) u x t = derivWithin (fun τ ↦ partialT T k u x τ) (Set.Icc 0 T) t`. -/
theorem partialT_succ (T : ℝ) (k : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT T (k + 1) u x t = derivWithin (fun τ ↦ partialT T k u x τ) (Set.Icc 0 T) t := by
  simp [partialT, iteratedDerivWithin_succ]

/-- Agreement of `partialT T k u x t` with `iteratedDeriv` for `0 < T` when `τ ↦ u x τ` is `C^k` at
`t ∈ Set.Icc 0 T`. -/
theorem partialT_eq_iteratedDeriv_of_contDiffAt {T : ℝ} (hT : 0 < T) {k : ℕ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (h : ContDiffAt ℝ k (fun τ ↦ u x τ) t) (ht : t ∈ Set.Icc 0 T) :
    partialT T k u x t = iteratedDeriv k (fun τ ↦ u x τ) t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc_zero_of_pos hT) h ht

/-- Agreement of `partialT T k u x t` with `iteratedDeriv` for `0 < T` when `τ ↦ u x τ` is globally
`C^k` and `t ∈ Set.Icc 0 T`. -/
theorem partialT_eq_iteratedDeriv_of_contDiff {T : ℝ} (hT : 0 < T) {k : ℕ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (h : ContDiff ℝ k (fun τ ↦ u x τ)) (ht : t ∈ Set.Icc 0 T) :
    partialT T k u x t = iteratedDeriv k (fun τ ↦ u x τ) t :=
  partialT_eq_iteratedDeriv_of_contDiffAt hT h.contDiffAt ht

/-- Agreement of `partialT T 1 u x t` with `deriv` for `0 < T` when `τ ↦ u x τ` is differentiable at
`t ∈ Set.Icc 0 T`. -/
theorem partialT_one_eq_deriv_of_differentiableAt {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (h : DifferentiableAt ℝ (fun τ ↦ u x τ) t) (ht : t ∈ Set.Icc 0 T) :
    partialT T 1 u x t = deriv (fun τ ↦ u x τ) t := by
  rw [partialT_one, h.derivWithin (uniqueDiffOn_Icc_zero_of_pos hT t ht)]

/-- Unconditional agreement of `partialT T k u x t` with `iteratedDeriv` on `Set.Ioo 0 T`. -/
theorem partialT_eq_iteratedDeriv_of_mem_Ioo (T : ℝ) (k : ℕ) (u : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    partialT T k u x t = iteratedDeriv k (fun τ ↦ u x τ) t :=
  iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo k (fun τ ↦ u x τ) ht

/-- Unconditional agreement of `partialT T 1 u x t` with `deriv` on `Set.Ioo 0 T`. -/
theorem partialT_one_eq_deriv_of_mem_Ioo (T : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    partialT T 1 u x t = deriv (fun τ ↦ u x τ) t := by
  rw [partialT_eq_iteratedDeriv_of_mem_Ioo T 1 u x ht, iteratedDeriv_one]

/-! ### 2. Linear Spatial Operator, Weighted Inner Product, Energy, and Continuous PDE -/

/-- Singular radial linear spatial differential operator
`L w (x) = -w_{xx}(x) - (1 / x) * w_x(x)` on `Set.Icc 0 1`. -/
noncomputable def radialLinearDiffOp (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -iteratedDerivWithin 2 w (Set.Icc 0 1) x - (1 / x) * derivWithin w (Set.Icc 0 1) x

/-- Definitional unfolding of `radialLinearDiffOp`. -/
theorem radialLinearDiffOp_def (w : ℝ → ℝ) (x : ℝ) :
    radialLinearDiffOp w x =
      -iteratedDerivWithin 2 w (Set.Icc 0 1) x - (1 / x) * derivWithin w (Set.Icc 0 1) x := rfl

/-- Expression of `radialLinearDiffOp` on a time-dependent profile via `partialX`. -/
theorem radialLinearDiffOp_eq_partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    radialLinearDiffOp (fun s ↦ u s t) x = -partialX 2 u x t - (1 / x) * partialX 1 u x t := by
  rw [radialLinearDiffOp_def, partialX_def, partialX_one]

/-- Exact power-function eigen-identity `x ^ (2 - α) * L(s ↦ s ^ α)(x) = -α ^ 2` on `(0, 1]`. -/
theorem mul_radialLinearDiffOp_rpow {α x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    x ^ (2 - α) * radialLinearDiffOp (fun s : ℝ ↦ s ^ α) x = -(α ^ 2) := by
  have hxpos : 0 < x := hx.1
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxpos.le, hx.2⟩
  have hcont2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ α) x :=
    Real.contDiffAt_rpow_const_of_ne hxpos.ne'
  have hd1 : derivWithin (fun s : ℝ ↦ s ^ α) (Set.Icc 0 1) x = α * x ^ (α - 1) := by
    rw [(hcont2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      (by norm_num) |>.derivWithin (uniqueDiffOn_Icc_zero_one x hxIcc)]
    exact (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).deriv
  have hd2 : iteratedDerivWithin 2 (fun s : ℝ ↦ s ^ α) (Set.Icc 0 1) x =
      α * (α - 1) * x ^ (α - 2) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hcont2 hxIcc,
      iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv (fun s : ℝ ↦ s ^ α) =ᶠ[𝓝 x] fun s : ℝ ↦ α * s ^ (α - 1) := by
      filter_upwards [Ioi_mem_nhds hxpos] with s hs
      exact (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hs).ne')).deriv
    rw [heq.deriv_eq]
    have h2 : HasDerivAt (fun s : ℝ ↦ α * s ^ (α - 1)) (α * ((α - 1) * x ^ (α - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).const_mul α
    rw [h2.deriv, show α - 1 - 1 = α - 2 by ring, mul_assoc]
  have hmul2 : x ^ (2 - α) * x ^ (α - 2) = 1 := by
    rw [← Real.rpow_add hxpos, show 2 - α + (α - 2) = 0 by ring, Real.rpow_zero]
  have hmul1 : x ^ (2 - α) * ((1 / x) * x ^ (α - 1)) = 1 := by
    rw [one_div, ← Real.rpow_neg_one x, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
      show 2 - α + (-1 + (α - 1)) = 0 by ring, Real.rpow_zero]
  rw [radialLinearDiffOp_def, hd2, hd1]
  calc
    x ^ (2 - α) * (-(α * (α - 1) * x ^ (α - 2)) - 1 / x * (α * x ^ (α - 1)))
      = -(α * (α - 1)) * (x ^ (2 - α) * x ^ (α - 2)) -
          α * (x ^ (2 - α) * ((1 / x) * x ^ (α - 1))) := by ring
    _ = -(α * (α - 1)) * 1 - α * 1 := by rw [hmul2, hmul1]
    _ = -(α ^ 2) := by ring

/-- Specialization of `mul_radialLinearDiffOp_rpow` to exponents `α ∈ Set.Icc 0 1`. -/
theorem mul_radialLinearDiffOp_rpow_of_mem_Icc {α x : ℝ} (_hα : α ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Ioc 0 1) :
    x ^ (2 - α) * radialLinearDiffOp (fun s : ℝ ↦ s ^ α) x = -(α ^ 2) :=
  mul_radialLinearDiffOp_rpow hx

/-- Radially weighted `L^2` inner product `(f, g)_w = ∫ x in 0..1, x * f x * g x`. -/
noncomputable def radialWeightedInner (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * f x * g x

/-- Definitional unfolding of `radialWeightedInner`. -/
theorem radialWeightedInner_def (f g : ℝ → ℝ) :
    radialWeightedInner f g = ∫ x in (0 : ℝ)..1, x * f x * g x := rfl

/-- Symmetry `(f, g)_w = (g, f)_w` of the radially weighted inner product. -/
theorem radialWeightedInner_comm (f g : ℝ → ℝ) :
    radialWeightedInner f g = radialWeightedInner g f := by
  simp only [radialWeightedInner_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Integration-by-parts identity `(L u, v)_w = (u_x, v_x)_w` for `C^2` `u` and `C^1` `v` on
`Set.Icc 0 1` vanishing at `0` and `1`. -/
theorem radialWeightedInner_radialLinearDiffOp {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    radialWeightedInner (radialLinearDiffOp u) v =
      radialWeightedInner (derivWithin u (Set.Icc 0 1)) (derivWithin v (Set.Icc 0 1)) := by
  set u' : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  set v' : ℝ → ℝ := derivWithin v (Set.Icc 0 1)
  set u'' : ℝ → ℝ := iteratedDerivWithin 2 u (Set.Icc 0 1)
  have hu'1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) := by
    have hsucc := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (n := 1) uniqueDiffOn_Icc_zero_one (f := u)).mp hu
    simpa [u'] using hsucc.2
  have hu'_cont : ContinuousOn u' (Set.Icc 0 1) := hu'1.continuousOn
  have hv_cont : ContinuousOn v (Set.Icc 0 1) := hv.continuousOn
  have hv'_cont : ContinuousOn v' (Set.Icc 0 1) := by
    simpa [v', iteratedDerivWithin_one] using
      hv.continuousOn_iteratedDerivWithin (m := 1) le_rfl uniqueDiffOn_Icc_zero_one
  have hu''_cont : ContinuousOn u'' (Set.Icc 0 1) :=
    hu.continuousOn_iteratedDerivWithin (m := 2) le_rfl uniqueDiffOn_Icc_zero_one
  have hcongr : Set.EqOn (fun x ↦ x * radialLinearDiffOp u x * v x)
      (fun x ↦ (-x * u'' x - u' x) * v x) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x _hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hv0]
    · simp only [radialLinearDiffOp_def, u'', u']
      field_simp [hx0]
  let F : ℝ → ℝ := fun x ↦ -x * u' x * v x
  let g : ℝ → ℝ := fun x ↦ (-x * u'' x - u' x) * v x - x * u' x * v' x
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    (continuousOn_id.neg.mul hu'_cont).mul hv_cont
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (g x) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdu' : HasDerivAt u' (u'' x) x := by
      have hd : DifferentiableWithinAt ℝ u' (Set.Icc 0 1) x :=
        hu'1.differentiableOn one_ne_zero x hxIcc
      have hd' := hd.hasDerivWithinAt.hasDerivAt hnhds
      have h2 : derivWithin u' (Set.Icc 0 1) x = u'' x := by
        simp [u'', u', iteratedDerivWithin_succ]
      rwa [h2] at hd'
    have hdv : HasDerivAt v (v' x) x :=
      ((hv.differentiableOn one_ne_zero x hxIcc).hasDerivWithinAt).hasDerivAt hnhds
    have hprod := (((hasDerivAt_id x).neg.fun_mul hdu').fun_mul hdv)
    have hg : ((-1 * u' x + (-id) x * u'' x) * v x + (-id) x * u' x * v' x) = g x := by
      simp only [g, Pi.neg_apply, id_eq]
      ring
    rwa [hg] at hprod
  have hlhs_cont : ContinuousOn (fun x ↦ (-x * u'' x - u' x) * v x) (Set.Icc 0 1) :=
    ((continuousOn_id.neg.mul hu''_cont).sub hu'_cont).mul hv_cont
  have hrhs_cont : ContinuousOn (fun x ↦ x * u' x * v' x) (Set.Icc 0 1) :=
    (continuousOn_id.mul hu'_cont).mul hv'_cont
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (hlhs_cont.sub hrhs_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ x in (0 : ℝ)..1, g x = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hg_int
  have hF01 : F 1 - F 0 = 0 := by simp [F, hv0, hv1]
  have hsub : (∫ x in (0 : ℝ)..1, (-x * u'' x - u' x) * v x) -
      ∫ x in (0 : ℝ)..1, x * u' x * v' x = 0 := by
    rw [← intervalIntegral.integral_sub (hlhs_cont.intervalIntegrable_of_Icc zero_le_one)
      (hrhs_cont.intervalIntegrable_of_Icc zero_le_one)]
    exact hftc.trans hF01
  rw [radialWeightedInner_def, intervalIntegral.integral_congr hcongr, radialWeightedInner_def]
  exact sub_eq_zero.mp hsub

/-- Nonnegativity `0 ≤ (L u, u)_w` for `C^2` functions on `Set.Icc 0 1` vanishing at `0` and `1`. -/
theorem radialWeightedInner_radialLinearDiffOp_self_nonneg {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    0 ≤ radialWeightedInner (radialLinearDiffOp u) u := by
  rw [radialWeightedInner_radialLinearDiffOp hu (hu.of_le (by norm_num)) hu0 hu1,
    radialWeightedInner_def]
  refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ ?_
  nlinarith [hx.1, sq_nonneg (derivWithin u (Set.Icc 0 1) x)]

private lemma eq_zero_on_Icc_of_continuousOn_nonneg_integral_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (hint : ∫ x in (0 : ℝ)..1, f x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := (hnn x₀ hx₀).lt_of_ne' hne
  have hlt : f x₀ / 2 < f x₀ := half_lt_self hpos
  have hmem : {y : ℝ | f x₀ / 2 < f y} ∈ 𝓝[Set.Icc 0 1] x₀ :=
    hf x₀ hx₀ (Ioi_mem_nhds hlt)
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ, hsub⟩ := hmem
  set δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  set a : ℝ := max 0 (x₀ - δ' / 2)
  set b : ℝ := min 1 (x₀ + δ' / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, by linarith [hx₀.2, hδ']⟩, ⟨by linarith [hx₀.1, hδ'], by linarith [hδ']⟩⟩
  have ha0 : 0 ≤ a := le_max_left 0 _
  have hb1 : b ≤ 1 := min_le_left 1 _
  have hab_sub : Set.Icc a b ⊆ Set.Icc 0 1 :=
    fun y hy ↦ ⟨ha0.trans hy.1, hy.2.trans hb1⟩
  have hhalf_le : ∀ y ∈ Set.Icc a b, f x₀ / 2 ≤ f y := by
    intro y hy
    have hdist : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hle_δ : δ' ≤ δ := min_le_left δ 1
      exact ⟨by linarith [le_max_right 0 (x₀ - δ' / 2), hy.1, hle_δ],
        by linarith [min_le_right 1 (x₀ + δ' / 2), hy.2, hle_δ]⟩
    exact (hsub ⟨hdist, hab_sub hy⟩).le
  have hint_all : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.intervalIntegrable_of_Icc zero_le_one
  have hint_0a : IntervalIntegrable f MeasureTheory.volume 0 a :=
    hint_all.mono_set (by rw [Set.uIcc_of_le ha0, Set.uIcc_of_le zero_le_one]
                          exact Set.Icc_subset_Icc_right (hab.le.trans hb1))
  have hint_ab : IntervalIntegrable f MeasureTheory.volume a b :=
    hint_all.mono_set (by rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le zero_le_one]; exact hab_sub)
  have hint_0b : IntervalIntegrable f MeasureTheory.volume 0 b :=
    hint_all.mono_set (by rw [Set.uIcc_of_le (ha0.trans hab.le), Set.uIcc_of_le zero_le_one]
                          exact Set.Icc_subset_Icc_right hb1)
  have hint_b1 : IntervalIntegrable f MeasureTheory.volume b 1 :=
    hint_all.mono_set (by rw [Set.uIcc_of_le hb1, Set.uIcc_of_le zero_le_one]
                          exact Set.Icc_subset_Icc_left (ha0.trans hab.le))
  have hsplit1 : (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) = ∫ x in (0 : ℝ)..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  have hsplit2 : (∫ x in (0 : ℝ)..b, f x) + (∫ x in b..1, f x) = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals hint_0b hint_b1
  have hIa : 0 ≤ ∫ x in (0 : ℝ)..a, f x :=
    intervalIntegral.integral_nonneg ha0 fun y hy ↦
      hnn y ⟨hy.1, hy.2.trans (hab.le.trans hb1)⟩
  have hIb : 0 ≤ ∫ x in b..1, f x :=
    intervalIntegral.integral_nonneg hb1 fun y hy ↦
      hnn y ⟨(ha0.trans hab.le).trans hy.1, hy.2⟩
  have hIab : (b - a) * (f x₀ / 2) ≤ ∫ x in a..b, f x := by
    calc
      (b - a) * (f x₀ / 2) = ∫ _ in a..b, (f x₀ / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ x in a..b, f x := intervalIntegral.integral_mono_on hab.le
            intervalIntegrable_const hint_ab hhalf_le
  have hpos_int : 0 < (b - a) * (f x₀ / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos)
  linarith

/-- Positive-definiteness characterization `(L u, u)_w = 0 ↔ ∀ x ∈ Set.Icc 0 1, u x = 0` for
`C^2` functions on `Set.Icc 0 1` vanishing at `0` and `1`. -/
theorem radialWeightedInner_radialLinearDiffOp_self_eq_zero_iff {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    radialWeightedInner (radialLinearDiffOp u) u = 0 ↔ ∀ x ∈ Set.Icc 0 1, u x = 0 := by
  have hu1_reg : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hu.of_le (by norm_num)
  rw [radialWeightedInner_radialLinearDiffOp hu hu1_reg hu0 hu1, radialWeightedInner_def]
  constructor
  · intro hint x hx
    set u' : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
    have hu'_cont : ContinuousOn u' (Set.Icc 0 1) := by
      simpa [u', iteratedDerivWithin_one] using
        hu1_reg.continuousOn_iteratedDerivWithin (m := 1) le_rfl uniqueDiffOn_Icc_zero_one
    have hf_cont : ContinuousOn (fun y ↦ y * u' y * u' y) (Set.Icc 0 1) :=
      (continuousOn_id.mul hu'_cont).mul hu'_cont
    have hf_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y * u' y * u' y := fun y hy ↦ by
      nlinarith [hy.1, sq_nonneg (u' y)]
    have hzero := eq_zero_on_Icc_of_continuousOn_nonneg_integral_eq_zero hf_cont hf_nn hint
    have hderiv0 : ∀ y ∈ Set.Ico (0 : ℝ) 1, u' y = 0 := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · have hlim : Filter.Tendsto u' (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (u' 0)) :=
          (hu'_cont 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left
            (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
        have hmem_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_lt_one.ne]
          exact Set.left_mem_Icc.mpr zero_le_one
        have hnb : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        have hev : ∀ᶠ z in 𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ), u' z = 0 := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 := hzero z (Set.Ioo_subset_Icc_self hz)
          rcases mul_eq_zero.mp hz0 with hmul | hu'z
          · exact (mul_eq_zero.mp hmul).resolve_left hz.1.ne'
          · exact hu'z
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      · have hy0 := hzero y ⟨hypos.le, hy.2.le⟩
        rcases mul_eq_zero.mp hy0 with hmul | hu'y
        · exact (mul_eq_zero.mp hmul).resolve_left hypos.ne'
        · exact hu'y
    have hconst := constant_of_derivWithin_zero (hu1_reg.differentiableOn one_ne_zero) hderiv0 x hx
    exact hconst.trans hu0
  · intro hzero
    have heq : Set.EqOn u 0 (Set.Icc 0 1) := fun x hx ↦ hzero x hx
    refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    have hd0 : derivWithin u (Set.Icc 0 1) x = 0 := by
      rw [derivWithin_congr heq (hzero x hx)]
      exact (hasDerivWithinAt_const x (Set.Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc_zero_one x hx)
    simp [hd0]

/-- Reduced radial Dirichlet energy
`𝓔(w) = ∫ x in 0..1, ((w_x(x)) ^ 2 + (sin (w x) / x) ^ 2) * x`. -/
noncomputable def radialDirichletEnergy (w : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((derivWithin w (Set.Icc 0 1) x) ^ 2 + (Real.sin (w x) / x) ^ 2) * x

/-- Definitional unfolding of `radialDirichletEnergy`. -/
theorem radialDirichletEnergy_def (w : ℝ → ℝ) :
    radialDirichletEnergy w =
      ∫ x in (0 : ℝ)..1, ((derivWithin w (Set.Icc 0 1) x) ^ 2 + (Real.sin (w x) / x) ^ 2) * x :=
  rfl

/-- Full 2D polar Dirichlet energy on the unit disk of the radially symmetric sphere map induced
by a profile `w : ℝ → ℝ`. -/
noncomputable def polarSphereEnergy (w : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    ∫ r in (0 : ℝ)..1,
      (‖derivWithin (fun s ↦ radialSphereMap (fun x _ ↦ w x) s ψ 0) (Set.Icc 0 1) r‖ ^ 2 +
        (‖deriv (fun φ ↦ radialSphereMap (fun x _ ↦ w x) r φ 0) ψ‖ / r) ^ 2) * r

/-- Definitional unfolding of `polarSphereEnergy`. -/
theorem polarSphereEnergy_def (w : ℝ → ℝ) :
    polarSphereEnergy w =
      (1 / 2) * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∫ r in (0 : ℝ)..1,
          (‖derivWithin (fun s ↦ radialSphereMap (fun x _ ↦ w x) s ψ 0) (Set.Icc 0 1) r‖ ^ 2 +
            (‖deriv (fun φ ↦ radialSphereMap (fun x _ ↦ w x) r φ 0) ψ‖ / r) ^ 2) * r := rfl

/-- Polar energy reduction `E(u) = π * 𝓔(w)` for any profile `w` differentiable on
`Set.Icc 0 1`. -/
theorem polarSphereEnergy_eq_pi_mul_radialDirichletEnergy {w : ℝ → ℝ}
    (hw : DifferentiableOn ℝ w (Set.Icc 0 1)) :
    polarSphereEnergy w = Real.pi * radialDirichletEnergy w := by
  have hinner : ∀ ψ : ℝ,
      (∫ r in (0 : ℝ)..1,
        (‖derivWithin (fun s ↦ radialSphereMap (fun x _ ↦ w x) s ψ 0) (Set.Icc 0 1) r‖ ^ 2 +
          (‖deriv (fun φ ↦ radialSphereMap (fun x _ ↦ w x) r φ 0) ψ‖ / r) ^ 2) * r) =
        radialDirichletEnergy w := by
    intro ψ
    rw [radialDirichletEnergy_def]
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro r hr
    dsimp only
    set w' : ℝ := derivWithin w (Set.Icc 0 1) r
    have hdw : HasDerivWithinAt w w' (Set.Icc 0 1) r := (hw r hr).hasDerivWithinAt
    let vr : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos ψ * (Real.cos (w r) * w'), Real.sin ψ * (Real.cos (w r) * w'),
          -Real.sin (w r) * w']
    have hdr : HasDerivWithinAt (fun s ↦ radialSphereMap (fun x _ ↦ w x) s ψ 0) vr
        (Set.Icc 0 1) r := by
      have h0 : HasDerivWithinAt (fun s ↦ Real.cos ψ * Real.sin (w s))
          (Real.cos ψ * (Real.cos (w r) * w')) (Set.Icc 0 1) r :=
        (hdw.sin).const_mul (Real.cos ψ)
      have h1 : HasDerivWithinAt (fun s ↦ Real.sin ψ * Real.sin (w s))
          (Real.sin ψ * (Real.cos (w r) * w')) (Set.Icc 0 1) r :=
        (hdw.sin).const_mul (Real.sin ψ)
      have h2 : HasDerivWithinAt (fun s ↦ Real.cos (w s)) (-Real.sin (w r) * w') (Set.Icc 0 1) r :=
        hdw.cos
      have hpi : HasDerivWithinAt
          (fun s ↦ ![Real.cos ψ * Real.sin (w s), Real.sin ψ * Real.sin (w s), Real.cos (w s)])
          ![Real.cos ψ * (Real.cos (w r) * w'), Real.sin ψ * (Real.cos (w r) * w'),
            -Real.sin (w r) * w'] (Set.Icc 0 1) r := by
        rw [hasDerivWithinAt_pi]
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : Fin 3 ↦ ℝ)
        ![Real.cos ψ * Real.sin (w r), Real.sin ψ * Real.sin (w r),
          Real.cos (w r)]).comp_hasDerivWithinAt r hpi
      convert! hcomp using 1
    let vψ : EuclideanSpace ℝ (Fin 3) :=
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![-Real.sin ψ * Real.sin (w r), Real.cos ψ * Real.sin (w r), 0]
    have hdψ : HasDerivAt (fun φ ↦ radialSphereMap (fun x _ ↦ w x) r φ 0) vψ ψ := by
      have h0 : HasDerivAt (fun φ ↦ Real.cos φ * Real.sin (w r))
          (-Real.sin ψ * Real.sin (w r)) ψ :=
        (Real.hasDerivAt_cos ψ).mul_const (Real.sin (w r))
      have h1 : HasDerivAt (fun φ ↦ Real.sin φ * Real.sin (w r))
          (Real.cos ψ * Real.sin (w r)) ψ :=
        (Real.hasDerivAt_sin ψ).mul_const (Real.sin (w r))
      have h2 : HasDerivAt (fun _ : ℝ ↦ Real.cos (w r)) 0 ψ :=
        hasDerivAt_const ψ (Real.cos (w r))
      have hpi : HasDerivAt
          (fun φ ↦ ![Real.cos φ * Real.sin (w r), Real.sin φ * Real.sin (w r), Real.cos (w r)])
          ![-Real.sin ψ * Real.sin (w r), Real.cos ψ * Real.sin (w r), 0] ψ := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : Fin 3 ↦ ℝ)
        ![Real.cos ψ * Real.sin (w r), Real.sin ψ * Real.sin (w r),
          Real.cos (w r)]).comp_hasDerivAt ψ hpi
      convert! hcomp using 1
    have hnr : ‖derivWithin (fun s ↦ radialSphereMap (fun x _ ↦ w x) s ψ 0) (Set.Icc 0 1) r‖ ^ 2 =
        w' ^ 2 := by
      rw [hdr.derivWithin (uniqueDiffOn_Icc_zero_one r hr), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      simp only [vr, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      calc
        (Real.cos ψ * (Real.cos (w r) * w')) ^ 2 + (Real.sin ψ * (Real.cos (w r) * w')) ^ 2 +
            (-Real.sin (w r) * w') ^ 2
          = ((Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * Real.cos (w r) ^ 2 + Real.sin (w r) ^ 2) *
              w' ^ 2 := by ring
        _ = (1 * Real.cos (w r) ^ 2 + Real.sin (w r) ^ 2) * w' ^ 2 := by
              rw [Real.cos_sq_add_sin_sq]
        _ = (Real.sin (w r) ^ 2 + Real.cos (w r) ^ 2) * w' ^ 2 := by ring
        _ = w' ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    have hnψ : ‖deriv (fun φ ↦ radialSphereMap (fun x _ ↦ w x) r φ 0) ψ‖ ^ 2 =
        Real.sin (w r) ^ 2 := by
      rw [hdψ.deriv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [vψ, WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      calc
        (-Real.sin ψ * Real.sin (w r)) ^ 2 + (Real.cos ψ * Real.sin (w r)) ^ 2 + (0 : ℝ) ^ 2
          = (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) * Real.sin (w r) ^ 2 := by ring
        _ = Real.sin (w r) ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
    rw [hnr, div_pow, hnψ, ← div_pow]
  rw [polarSphereEnergy_def]
  simp only [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Continuity of `x ↦ (Real.sin (u x)) ^ 2 / x` on `Set.Icc 0 1` when `u` is `C^1` on
`Set.Icc 0 1` and `u 0 = 0` (since `0 / 0 = 0` coincides with its limit at `0`). -/
theorem continuousOn_sin_sq_div {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (hu0 : u 0 = 0) :
    ContinuousOn (fun x ↦ (Real.sin (u x)) ^ 2 / x) (Set.Icc 0 1) := by
  have hu'_cont : ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa [iteratedDerivWithin_one] using
      hu.continuousOn_iteratedDerivWithin (m := 1) le_rfl uniqueDiffOn_Icc_zero_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
  set M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M * x := by
    intro x hx
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment (hu.differentiableOn one_ne_zero)
      (fun y hy ↦ (hC y ⟨hy.1, hy.2.le⟩).trans (le_max_left C 0)) x hx
    simpa [hu0, Real.norm_eq_abs, abs_of_nonneg hx.1] using hmv
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M ^ 2 + 1), div_pos hε (by positivity), fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, div_zero, sub_zero]
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · simpa using hε
    · have hsin : |Real.sin (u y)| ≤ M * y :=
        (Real.abs_sin_le_abs).trans (hbound y hy)
      have hsq : Real.sin (u y) ^ 2 ≤ (M * y) ^ 2 := by
        rw [← sq_abs (Real.sin (u y)), ← sq_abs (M * y)]
        have hMy_nn : 0 ≤ M * y := mul_nonneg hM0 hypos.le
        rw [abs_of_nonneg hMy_nn]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (u y))]) hsin
      have hval : |Real.sin (u y) ^ 2 / y| ≤ (M ^ 2 + 1) * y := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hypos.le)]
        calc
          Real.sin (u y) ^ 2 / y ≤ (M * y) ^ 2 / y := div_le_div_of_nonneg_right hsq hypos.le
          _ = M ^ 2 * y := by field_simp [hypos.ne']
          _ ≤ (M ^ 2 + 1) * y := by nlinarith [hypos.le]
      have hydist : y < ε / (M ^ 2 + 1) := by
        simpa [Real.dist_eq, abs_of_pos hypos] using hdist
      calc
        |Real.sin (u y) ^ 2 / y| ≤ (M ^ 2 + 1) * y := hval
        _ < (M ^ 2 + 1) * (ε / (M ^ 2 + 1)) :=
            mul_lt_mul_of_pos_left hydist (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hcont_on : ContinuousOn (fun y : ℝ ↦ (Real.sin (u y)) ^ 2 / y)
        (Set.Icc 0 1 ∩ {y : ℝ | y ≠ 0}) :=
      ((Real.continuous_sin.comp_continuousOn
          (hu.continuousOn.mono Set.inter_subset_left)).pow 2).div
        (continuousOn_id.mono Set.inter_subset_left) (fun _ hy ↦ hy.2)
    have hmem : Set.Icc (0 : ℝ) 1 ∩ {y : ℝ | y ≠ 0} ∈ 𝓝[Set.Icc 0 1] x :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0))
    exact (hcont_on x ⟨hx, hx0⟩).mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Interval integrability of `x ↦ (Real.sin (u x)) ^ 2 / x` on `0..1` when `u` is `C^1` on
`Set.Icc 0 1` and `u 0 = 0`. -/
theorem intervalIntegrable_sin_sq_div {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (hu0 : u 0 = 0) :
    IntervalIntegrable (fun x ↦ (Real.sin (u x)) ^ 2 / x) MeasureTheory.volume 0 1 :=
  (continuousOn_sin_sq_div hu hu0).intervalIntegrable_of_Icc zero_le_one

/-- Energy decomposition `𝓔(u) = (L u, u)_w + ∫ x in 0..1, (sin (u x)) ^ 2 / x` for `C^2`
functions `u` on `Set.Icc 0 1` vanishing at `0` and `1`. -/
theorem radialDirichletEnergy_eq_radialWeightedInner_add_integral {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    radialDirichletEnergy u =
      radialWeightedInner (radialLinearDiffOp u) u +
        ∫ x in (0 : ℝ)..1, (Real.sin (u x)) ^ 2 / x := by
  have hu1_reg : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hu.of_le (by norm_num)
  rw [radialWeightedInner_radialLinearDiffOp hu hu1_reg hu0 hu1, radialDirichletEnergy_def,
    radialWeightedInner_def]
  set u' : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have hu'_cont : ContinuousOn u' (Set.Icc 0 1) := by
    simpa [u', iteratedDerivWithin_one] using
      hu1_reg.continuousOn_iteratedDerivWithin (m := 1) le_rfl uniqueDiffOn_Icc_zero_one
  have hint1 : IntervalIntegrable (fun x ↦ x * u' x * u' x) MeasureTheory.volume 0 1 :=
    ((continuousOn_id.mul hu'_cont).mul hu'_cont).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun x ↦ (Real.sin (u x)) ^ 2 / x) MeasureTheory.volume 0 1 :=
    intervalIntegrable_sin_sq_div hu1_reg hu0
  rw [← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]
  intro x _hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · field_simp [hx0]

/-- Classical solution predicate for the radially symmetric HMHF partial differential equation on
`[0, 1] × [0, T]` with possibly inhomogeneous outer boundary datum `u(1, t) = b`. -/
def IsInhomogeneousRadialHMHFSolution (T b : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧
    u₀ 0 = 0 ∧
    u₀ 1 = b ∧
    ContinuousOn u.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
    (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
      DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Ioc 0 1)) ∧
    (∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) ∧
    (∀ t ∈ Set.Icc 0 T, u 0 t = 0 ∧ u 1 t = b) ∧
    ∀ x ∈ Set.Ioc 0 1, ∀ t ∈ Set.Icc 0 T,
      partialT T 1 u x t =
        partialX 2 u x t + (1 / x) * partialX 1 u x t - Real.sin (2 * u x t) / (2 * x ^ 2)

/-- Definitional unfolding of `IsInhomogeneousRadialHMHFSolution`. -/
theorem isInhomogeneousRadialHMHFSolution_def (T b : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsInhomogeneousRadialHMHFSolution T b u₀ u ↔
      0 < T ∧
        u₀ 0 = 0 ∧
        u₀ 1 = b ∧
        ContinuousOn u.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
        (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Ioc 0 1)) ∧
        (∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) ∧
        (∀ t ∈ Set.Icc 0 T, u 0 t = 0 ∧ u 1 t = b) ∧
        ∀ x ∈ Set.Ioc 0 1, ∀ t ∈ Set.Icc 0 T,
          partialT T 1 u x t =
            partialX 2 u x t + (1 / x) * partialX 1 u x t -
              Real.sin (2 * u x t) / (2 * x ^ 2) := Iff.rfl

@[grind =]
theorem isInhomogeneousRadialHMHFSolution_iff {T b : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsInhomogeneousRadialHMHFSolution T b u₀ u ↔
      0 < T ∧
        u₀ 0 = 0 ∧
        u₀ 1 = b ∧
        ContinuousOn u.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
        (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Ioc 0 1)) ∧
        (∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) ∧
        (∀ t ∈ Set.Icc 0 T, u 0 t = 0 ∧ u 1 t = b) ∧
        ∀ x ∈ Set.Ioc 0 1, ∀ t ∈ Set.Icc 0 T,
          partialT T 1 u x t =
            partialX 2 u x t + (1 / x) * partialX 1 u x t -
              Real.sin (2 * u x t) / (2 * x ^ 2) := Iff.rfl

/-- Classical solution predicate for the homogeneous radially symmetric HMHF partial differential
equation (`b = 0`). -/
def IsRadialHMHFSolution (T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsInhomogeneousRadialHMHFSolution T 0 u₀ u

/-- Definitional unfolding of `IsRadialHMHFSolution`. -/
theorem isRadialHMHFSolution_def (T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsRadialHMHFSolution T u₀ u ↔ IsInhomogeneousRadialHMHFSolution T 0 u₀ u := Iff.rfl

@[grind =]
theorem isRadialHMHFSolution_iff {T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsRadialHMHFSolution T u₀ u ↔
      0 < T ∧
        u₀ 0 = 0 ∧
        u₀ 1 = 0 ∧
        ContinuousOn u.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
        (∀ x ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 T,
          DifferentiableWithinAt ℝ (fun τ ↦ u x τ) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 2 (fun x ↦ u x t) (Set.Ioc 0 1)) ∧
        (∀ x ∈ Set.Icc 0 1, u x 0 = u₀ x) ∧
        (∀ t ∈ Set.Icc 0 T, u 0 t = 0 ∧ u 1 t = 0) ∧
        ∀ x ∈ Set.Ioc 0 1, ∀ t ∈ Set.Icc 0 T,
          partialT T 1 u x t =
            partialX 2 u x t + (1 / x) * partialX 1 u x t -
              Real.sin (2 * u x t) / (2 * x ^ 2) := Iff.rfl

/-- Exact Belavin–Polyakov stationary harmonic-map solution `u(x, t) = 2 * arctan (k * x)` of the
inhomogeneous radially symmetric HMHF PDE with boundary value `b = 2 * arctan k`. -/
theorem isInhomogeneousRadialHMHFSolution_two_mul_arctan {T : ℝ} (hT : 0 < T) (k : ℝ) :
    IsInhomogeneousRadialHMHFSolution T (2 * Real.arctan k)
      (fun x ↦ 2 * Real.arctan (k * x)) (fun x _ ↦ 2 * Real.arctan (k * x)) := by
  let φ : ℝ → ℝ := fun x ↦ 2 * Real.arctan (k * x)
  have hφ_smooth : ContDiff ℝ 2 φ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  have hdφ : ∀ s : ℝ, HasDerivAt φ (2 * k / (1 + (k * s) ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ ↦ k * y) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (k * y)) (1 / (1 + (k * s) ^ 2) * k) s :=
      (Real.hasDerivAt_arctan (k * s)).comp s h1
    convert h2.const_mul 2 using 1
    ring
  have hd2φ : ∀ s : ℝ, HasDerivAt (fun y ↦ 2 * k / (1 + (k * y) ^ 2))
      (-4 * k ^ 3 * s / (1 + (k * s) ^ 2) ^ 2) s := by
    intro s
    have hden_pos : 0 < 1 + (k * s) ^ 2 := by positivity
    have hinner : HasDerivAt (fun y ↦ 1 + (k * y) ^ 2) (2 * k ^ 2 * s) s := by
      have hk : HasDerivAt (fun y ↦ k * y) k s := by
        simpa using (hasDerivAt_id s).const_mul k
      convert (hk.pow 2).const_add 1 using 1
      ring
    convert (hasDerivAt_const s (2 * k)).div hinner hden_pos.ne' using 1
    ring
  refine ⟨hT, by simp, by simp, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ ⟨by simp, by simp⟩, ?_⟩
  · have hcont : Continuous (fun p : ℝ × ℝ ↦ 2 * Real.arctan (k * p.1)) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_fst))
    exact hcont.continuousOn
  · intro x _hx t _ht
    exact (differentiableAt_const (2 * Real.arctan (k * x))).differentiableWithinAt
  · intro _t _ht
    exact hφ_smooth.contDiffOn
  · intro x hx t ht
    have hxpos : 0 < x := hx.1
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxpos.le, hx.2⟩
    have hpt : partialT T 1 (fun s _ ↦ φ s) x t = 0 := by
      rw [partialT_one_eq_deriv_of_differentiableAt hT (differentiableAt_const (φ x)) ht,
        deriv_const]
    have hpx1 : partialX 1 (fun s _ ↦ φ s) x t = 2 * k / (1 + (k * x) ^ 2) := by
      rw [partialX_one_eq_deriv_of_differentiableAt (hdφ x).differentiableAt hxIcc,
        (hdφ x).deriv]
    have hpx2 : partialX 2 (fun s _ ↦ φ s) x t = -4 * k ^ 3 * x / (1 + (k * x) ^ 2) ^ 2 := by
      rw [partialX_eq_iteratedDeriv_of_contDiff hφ_smooth hxIcc, iteratedDeriv_succ,
        iteratedDeriv_one]
      have hderiv_eq : deriv φ = fun s ↦ 2 * k / (1 + (k * s) ^ 2) :=
        funext fun s ↦ (hdφ s).deriv
      rw [hderiv_eq, (hd2φ x).deriv]
    have hsin4 : Real.sin (2 * φ x) =
        4 * k * x * (1 - (k * x) ^ 2) / (1 + (k * x) ^ 2) ^ 2 := by
      set y : ℝ := k * x
      set θ : ℝ := Real.arctan y
      have hden_pos : 0 < 1 + y ^ 2 := by positivity
      have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt hden_pos.le
      have hsin2 : Real.sin (2 * θ) = 2 * y / (1 + y ^ 2) := by
        rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
        calc
          2 * (y / Real.sqrt (1 + y ^ 2)) * (1 / Real.sqrt (1 + y ^ 2))
            = 2 * y / (Real.sqrt (1 + y ^ 2) ^ 2) := by ring
          _ = 2 * y / (1 + y ^ 2) := by rw [hsq]
      have hcos2 : Real.cos (2 * θ) = (1 - y ^ 2) / (1 + y ^ 2) := by
        rw [Real.cos_two_mul', Real.cos_sq_arctan, Real.sin_sq_arctan]
        ring
      have h4 : 2 * φ x = 2 * (2 * θ) := rfl
      rw [h4, Real.sin_two_mul, hsin2, hcos2]
      dsimp [y]
      rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_div]
      congr 1
      · ring
      · ring
    rw [hpt, hpx2, hpx1, hsin4]
    have hden_ne : 1 + (k * x) ^ 2 ≠ 0 := by positivity
    field_simp [hxpos.ne', hden_ne]
    ring

/-- The identically zero function solves `IsRadialHMHFSolution T (fun _ ↦ 0) (fun _ _ ↦ 0)` for
`0 < T`. -/
theorem isRadialHMHFSolution_zero {T : ℝ} (hT : 0 < T) :
    IsRadialHMHFSolution T (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  simpa [IsRadialHMHFSolution] using isInhomogeneousRadialHMHFSolution_two_mul_arctan hT 0

/-! ### 3. Cartesian 2D Harmonic Map Heat Flow Reduction -/

/-- Euclidean radial coordinate `r(x, y) = √(x ^ 2 + y ^ 2)` on `ℝ × ℝ`. -/
noncomputable def radialRadius (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2)

/-- Definitional unfolding of `radialRadius`. -/
theorem radialRadius_def (x y : ℝ) : radialRadius x y = Real.sqrt (x ^ 2 + y ^ 2) := rfl

theorem radialRadius_comm (x y : ℝ) : radialRadius x y = radialRadius y x := by
  rw [radialRadius_def, radialRadius_def, add_comm]

theorem radialRadius_nonneg (x y : ℝ) : 0 ≤ radialRadius x y :=
  Real.sqrt_nonneg _

theorem sq_radialRadius (x y : ℝ) : radialRadius x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Cartesian 2D radially symmetric sphere-valued map
`(x, y, t) ↦ ((x / r) * sin (u r t), (y / r) * sin (u r t), cos (u r t))`
with `r = radialRadius x y`. -/
noncomputable def cartesianRadialSphereMap (u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let r := radialRadius x y
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![(x / r) * Real.sin (u r t), (y / r) * Real.sin (u r t), Real.cos (u r t)]

/-- Definitional unfolding of `cartesianRadialSphereMap`. -/
theorem cartesianRadialSphereMap_def (u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    cartesianRadialSphereMap u x y t =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![(x / radialRadius x y) * Real.sin (u (radialRadius x y) t),
          (y / radialRadius x y) * Real.sin (u (radialRadius x y) t),
          Real.cos (u (radialRadius x y) t)] := rfl

/-- Agreement `cartesianRadialSphereMap u (r cos ψ) (r sin ψ) t = radialSphereMap u r ψ t` in polar
coordinates for `0 < r`. -/
theorem cartesianRadialSphereMap_polar (u : ℝ → ℝ → ℝ) {r : ℝ} (hr : 0 < r) (ψ t : ℝ) :
    cartesianRadialSphereMap u (r * Real.cos ψ) (r * Real.sin ψ) t = radialSphereMap u r ψ t := by
  have hrad : radialRadius (r * Real.cos ψ) (r * Real.sin ψ) = r := by
    rw [radialRadius_def, show (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2 = r ^ 2 by
      calc (r * Real.cos ψ) ^ 2 + (r * Real.sin ψ) ^ 2
          = r ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]]
    exact Real.sqrt_sq hr.le
  rw [cartesianRadialSphereMap_def, radialSphereMap_def, hrad,
    mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne']

/-- Pointwise unit-length constraint `‖cartesianRadialSphereMap u x y t‖ = 1` away from the
origin (`0 < radialRadius x y`). -/
theorem norm_cartesianRadialSphereMap (u : ℝ → ℝ → ℝ) {x y : ℝ} (hr : 0 < radialRadius x y)
    (t : ℝ) :
    ‖cartesianRadialSphereMap u x y t‖ = 1 := by
  set r : ℝ := radialRadius x y
  have hsq : ‖cartesianRadialSphereMap u x y t‖ ^ 2 = 1 := by
    rw [cartesianRadialSphereMap_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hxy : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← sq_radialRadius, div_self (pow_ne_zero 2 hr.ne')]
    calc
      ((x / r) * Real.sin (u r t)) ^ 2 + ((y / r) * Real.sin (u r t)) ^ 2 + Real.cos (u r t) ^ 2
        = ((x / r) ^ 2 + (y / r) ^ 2) * Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by ring
      _ = Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by rw [hxy, one_mul]
      _ = 1 := Real.sin_sq_add_cos_sq (u r t)
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (cartesianRadialSphereMap u x y t)])

/-- Sphere membership `cartesianRadialSphereMap u x y t ∈ Metric.sphere 0 1` for
`0 < radialRadius x y`. -/
theorem cartesianRadialSphereMap_mem_sphere (u : ℝ → ℝ → ℝ) {x y : ℝ}
    (hr : 0 < radialRadius x y) (t : ℝ) :
    cartesianRadialSphereMap u x y t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_cartesianRadialSphereMap u hr t]

private noncomputable def radialPolarTangent (u : ℝ → ℝ → ℝ) (x y t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let r := radialRadius x y
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![(x / r) * Real.cos (u r t), (y / r) * Real.cos (u r t), -Real.sin (u r t)]

private lemma radialPolarTangent_ne_zero (u : ℝ → ℝ → ℝ) {x y : ℝ} (hr : 0 < radialRadius x y)
    (t : ℝ) :
    radialPolarTangent u x y t ≠ 0 := by
  intro h0
  set r : ℝ := radialRadius x y
  have hsq : ‖radialPolarTangent u x y t‖ ^ 2 = 1 := by
    rw [radialPolarTangent, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hxy : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, ← sq_radialRadius, div_self (pow_ne_zero 2 hr.ne')]
    calc
      ((x / r) * Real.cos (u r t)) ^ 2 + ((y / r) * Real.cos (u r t)) ^ 2 + (-Real.sin (u r t)) ^ 2
        = ((x / r) ^ 2 + (y / r) ^ 2) * Real.cos (u r t) ^ 2 + Real.sin (u r t) ^ 2 := by ring
      _ = Real.sin (u r t) ^ 2 + Real.cos (u r t) ^ 2 := by rw [hxy, one_mul, add_comm]
      _ = 1 := Real.sin_sq_add_cos_sq (u r t)
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact zero_ne_one hsq

private lemma hasDerivAt_toLp_finThree {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ ξ : ℝ}
    (h0 : HasDerivAt f₀ d₀ ξ) (h1 : HasDerivAt f₁ d₁ ξ) (h2 : HasDerivAt f₂ d₂ ξ) :
    HasDerivAt (fun s ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![f₀ s, f₁ s, f₂ s])
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![d₀, d₁, d₂]) ξ := by
  have hpi : HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] ξ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i; exacts [h0, h1, h2]
  convert! (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : Fin 3 ↦ ℝ)
    ![f₀ ξ, f₁ ξ, f₂ ξ]).comp_hasDerivAt ξ hpi using 1

private lemma hasDerivAt_radialRadius_fst {a b : ℝ} (hr : 0 < radialRadius a b) :
    HasDerivAt (fun ξ ↦ radialRadius ξ b) (a / radialRadius a b) a := by
  set r : ℝ := radialRadius a b
  have hpos : 0 < a ^ 2 + b ^ 2 := by rw [← sq_radialRadius]; positivity
  have h1 : HasDerivAt (fun ξ : ℝ ↦ ξ ^ 2 + b ^ 2) (2 * a) a :=
    (((hasDerivAt_id' a).fun_pow 2).add_const (b ^ 2)).congr_deriv (by ring)
  have hfun : (fun ξ : ℝ ↦ radialRadius ξ b) = fun ξ : ℝ ↦ (ξ ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
    ext ξ; rw [radialRadius_def, Real.sqrt_eq_rpow]
  rw [hfun]
  refine (h1.rpow_const (p := 1 / 2) (Or.inl hpos.ne')).congr_deriv ?_
  have hrp : (a ^ 2 + b ^ 2) ^ ((1 / 2 : ℝ) - 1) = r⁻¹ := by
    rw [← sq_radialRadius, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  rw [hrp]
  ring

private lemma radial_comp_hasDerivAt_fst {H H₁ : ℝ → ℝ} {H₂ a b : ℝ}
    (hr : radialRadius a b ∈ Set.Ioo 0 1)
    (hH1 : ∀ s ∈ Set.Ioo 0 1, HasDerivAt H (H₁ s) s)
    (hH2 : HasDerivAt H₁ H₂ (radialRadius a b)) :
    (∀ᶠ ξ in 𝓝 a,
        HasDerivAt (fun ζ ↦ H (radialRadius ζ b))
          (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b)) ξ ∧
        HasDerivAt (fun ζ ↦ ζ * H (radialRadius ζ b))
          (H (radialRadius ξ b) + ξ * (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b))) ξ) ∧
      HasDerivAt (fun ξ ↦ H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b))
        (H₂ * (a / radialRadius a b) ^ 2 +
          H₁ (radialRadius a b) * (b ^ 2 / radialRadius a b ^ 3)) a ∧
      HasDerivAt
        (fun ξ ↦ H (radialRadius ξ b) + ξ * (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b)))
        (2 * (a / radialRadius a b) * H₁ (radialRadius a b) +
          a * (H₂ * (a / radialRadius a b) ^ 2 +
            H₁ (radialRadius a b) * (b ^ 2 / radialRadius a b ^ 3))) a := by
  set r : ℝ := radialRadius a b
  have hcont : Continuous (fun ξ ↦ radialRadius ξ b) :=
    Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hmem : {ξ : ℝ | radialRadius ξ b ∈ Set.Ioo 0 1} ∈ 𝓝 a :=
    hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  have hd_rad : ∀ ξ, radialRadius ξ b ∈ Set.Ioo 0 1 →
      HasDerivAt (fun ζ ↦ H (radialRadius ζ b))
        (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b)) ξ := fun ξ hξ ↦
    (hH1 _ hξ).comp ξ (hasDerivAt_radialRadius_fst hξ.1)
  have hd_mul : ∀ ξ, radialRadius ξ b ∈ Set.Ioo 0 1 →
      HasDerivAt (fun ζ ↦ ζ * H (radialRadius ζ b))
        (H (radialRadius ξ b) + ξ * (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b))) ξ :=
    fun ξ hξ ↦ ((hasDerivAt_id' ξ).fun_mul (hd_rad ξ hξ)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun ξ ↦ ξ / radialRadius ξ b) (b ^ 2 / r ^ 3) a := by
    refine ((hasDerivAt_id' a).fun_div (hasDerivAt_radialRadius_fst hr.1) hr.1.ne').congr_deriv ?_
    have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := by linarith [sq_radialRadius a b]
    dsimp only [r] at hb2 hr ⊢
    rw [hb2]
    field_simp [hr.1.ne']
  have hd_rad2 : HasDerivAt (fun ξ ↦ H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b))
      (H₂ * (a / r) ^ 2 + H₁ r * (b ^ 2 / r ^ 3)) a :=
    ((hH2.comp a (hasDerivAt_radialRadius_fst hr.1)).fun_mul hquot).congr_deriv
      (by dsimp only [r, Function.comp_def]; ring)
  have hstep : HasDerivAt
      (fun ξ ↦ H (radialRadius ξ b) + ξ * (H₁ (radialRadius ξ b) * (ξ / radialRadius ξ b)))
      (2 * (a / r) * H₁ r + a * (H₂ * (a / r) ^ 2 + H₁ r * (b ^ 2 / r ^ 3))) a :=
    ((hd_rad a hr).fun_add ((hasDerivAt_id' a).fun_mul hd_rad2)).congr_deriv
      (by dsimp only [r]; ring)
  refine ⟨?_, hd_rad2, hstep⟩
  filter_upwards [hmem] with ξ hξ using ⟨hd_rad ξ hξ, hd_mul ξ hξ⟩

private lemma c2_hasDerivAt_on_Ioo {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioc 0 1)) :
    (∀ s ∈ Set.Ioo 0 1, HasDerivAt g (deriv g s) s) ∧
      ∀ s ∈ Set.Ioo 0 1, HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := by
  have hg_open : ContDiffOn ℝ 2 g (Set.Ioo 0 1) := hg.mono Set.Ioo_subset_Ioc_self
  have hsucc := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
    (n := 1) isOpen_Ioo.uniqueDiffOn (f := g)).mp hg_open
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact ((hsucc.1.differentiableOn one_ne_zero).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
  · have h1 : DifferentiableAt ℝ (iteratedDerivWithin 1 g (Set.Ioo 0 1)) s :=
      (hsucc.2.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
    have hev : iteratedDerivWithin 1 g (Set.Ioo 0 1) =ᶠ[𝓝 s] deriv g := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_Ioo hy]
    have hd : DifferentiableAt ℝ (deriv g) s := h1.congr_of_eventuallyEq hev.symm
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd.hasDerivAt

/-- Cartesian gradient-norm-squared identity
`‖∂_x U‖^2 + ‖∂_y U‖^2 = (u_r)^2 + (sin u / r)^2` for `U = cartesianRadialSphereMap u` on the
punctured open unit disk (`radialRadius x y ∈ Set.Ioo 0 1`). -/
theorem norm_sq_grad_cartesianRadialSphereMap {u : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : radialRadius x y ∈ Set.Ioo 0 1)
    (hu : ContDiffOn ℝ 2 (fun s ↦ u s t) (Set.Ioc 0 1)) :
    ‖deriv (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x‖ ^ 2 +
        ‖deriv (fun η ↦ cartesianRadialSphereMap u x η t) y‖ ^ 2 =
      (partialX 1 u (radialRadius x y) t) ^ 2 +
        (Real.sin (u (radialRadius x y) t) / radialRadius x y) ^ 2 := by
  set r : ℝ := radialRadius x y
  set g : ℝ → ℝ := fun s ↦ u s t
  obtain ⟨hg1, hg2⟩ := c2_hasDerivAt_on_Ioo hu
  let F : ℝ → ℝ := fun s ↦ Real.sin (g s) / s
  let F₁ : ℝ → ℝ := fun s ↦ (Real.cos (g s) * deriv g s * s - Real.sin (g s)) / s ^ 2
  let F₂ : ℝ := (((-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) * r +
      Real.cos (g r) * deriv g r - Real.cos (g r) * deriv g r) * r ^ 2 -
      (Real.cos (g r) * deriv g r * r - Real.sin (g r)) * (2 * r)) / (r ^ 2) ^ 2
  have hF1 : ∀ s ∈ Set.Ioo 0 1, HasDerivAt F (F₁ s) s := fun s hs ↦
    (((hg1 s hs).sin).fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv (by dsimp [F₁]; ring)
  have hF2 : HasDerivAt F₁ F₂ r := by
    have hp1 : HasDerivAt (fun s ↦ Real.cos (g s) * deriv g s)
        (-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) r :=
      (((hg1 r hr).cos).fun_mul (hg2 r hr)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s ↦ Real.cos (g s) * deriv g s * s - Real.sin (g s))
        ((-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) * r +
          Real.cos (g r) * deriv g r - Real.cos (g r) * deriv g r) r :=
      ((hp1.fun_mul (hasDerivAt_id' r)).fun_sub ((hg1 r hr).sin)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
      ((hasDerivAt_id' r).fun_pow 2).congr_deriv (by ring)
    exact hnum.fun_div hden (pow_ne_zero 2 hr.1.ne')
  let G : ℝ → ℝ := fun s ↦ Real.cos (g s)
  let G₁ : ℝ → ℝ := fun s ↦ -Real.sin (g s) * deriv g s
  let G₂ : ℝ := -Real.cos (g r) * (deriv g r) ^ 2 - Real.sin (g r) * iteratedDeriv 2 g r
  have hG1 : ∀ s ∈ Set.Ioo 0 1, HasDerivAt G (G₁ s) s := fun s hs ↦ (hg1 s hs).cos
  have hG2 : HasDerivAt G₁ G₂ r :=
    ((((hg1 r hr).sin).fun_neg).fun_mul (hg2 r hr)).congr_deriv (by dsimp [G₂]; ring)
  have hr_yx : radialRadius y x ∈ Set.Ioo 0 1 := radialRadius_comm x y ▸ hr
  have hF2_yx : HasDerivAt F₁ F₂ (radialRadius y x) := by rw [← radialRadius_comm x y]; exact hF2
  have hG2_yx : HasDerivAt G₁ G₂ (radialRadius y x) := by rw [← radialRadius_comm x y]; exact hG2
  have hFx := radial_comp_hasDerivAt_fst hr hF1 hF2
  have hGx := radial_comp_hasDerivAt_fst hr hG1 hG2
  have hFy := radial_comp_hasDerivAt_fst hr_yx hF1 hF2_yx
  have hGy := radial_comp_hasDerivAt_fst hr_yx hG1 hG2_yx
  have hU_eq : ∀ a b, cartesianRadialSphereMap u a b t =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![a * F (radialRadius a b), b * F (radialRadius a b), G (radialRadius a b)] := by
    intro a b
    ext i
    fin_cases i
    · simp [cartesianRadialSphereMap_def, F, g]; ring
    · simp [cartesianRadialSphereMap_def, F, g]; ring
    · simp [cartesianRadialSphereMap_def, G, g]
  have hdx : deriv (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![F r + x * (F₁ r * (x / r)), y * (F₁ r * (x / r)), G₁ r * (x / r)] := by
    simp only [hU_eq]
    have hx0 := hFx.1.self_of_nhds
    have hgx0 := hGx.1.self_of_nhds
    exact (hasDerivAt_toLp_finThree hx0.2 (hx0.1.const_mul y) hgx0.1).deriv
  have hdy : deriv (fun η ↦ cartesianRadialSphereMap u x η t) y =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![x * (F₁ r * (y / r)), F r + y * (F₁ r * (y / r)), G₁ r * (y / r)] := by
    have hcomm : ∀ η, cartesianRadialSphereMap u x η t =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![x * F (radialRadius η x), η * F (radialRadius η x), G (radialRadius η x)] :=
      fun η ↦ by rw [hU_eq, radialRadius_comm]
    simp only [hcomm]
    have hy0 := hFy.1.self_of_nhds
    have hgy0 := hGy.1.self_of_nhds
    convert (hasDerivAt_toLp_finThree (hy0.1.const_mul x) hy0.2 hgy0.1).deriv using 2
    simp only [radialRadius_comm y x, r]
  rw [hdx, hdy, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, partialX_one_eq_deriv_of_mem_Ioo u hr t]
  simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, F, F₁, G₁, g]
  have hy2 : y ^ 2 = r ^ 2 - x ^ 2 := by linarith [sq_radialRadius x y]
  have hcos2 : Real.cos (u r t) ^ 2 = 1 - Real.sin (u r t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (u r t)]
  dsimp only [r] at hy2 hcos2 hr ⊢
  field_simp [hr.1.ne']
  rw [hy2]
  ring_nf
  rw [hcos2]
  ring

/-- **Cartesian-to-polar HMHF PDE equivalence**: on the punctured open unit disk
(`radialRadius x y ∈ Set.Ioo 0 1`) for `0 < T` and `t ∈ Set.Icc 0 T`, the 2D harmonic map heat
flow equation `∂_t U = Δ U + (‖∂_x U‖^2 + ‖∂_y U‖^2) • U` for `U = cartesianRadialSphereMap u`
holds if and only if `u` satisfies the 1D singular radial PDE
`u_t = u_{rr} + (1 / r) u_r - sin(2 u) / (2 r^2)` at `r = radialRadius x y`. -/
theorem cartesianRadialSphereMap_hmhf_iff {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {x y t : ℝ}
    (hr : radialRadius x y ∈ Set.Ioo 0 1) (ht : t ∈ Set.Icc 0 T)
    (hut : DifferentiableWithinAt ℝ (fun τ ↦ u (radialRadius x y) τ) (Set.Icc 0 T) t)
    (hux : ContDiffOn ℝ 2 (fun s ↦ u s t) (Set.Ioc 0 1)) :
    derivWithin (fun τ ↦ cartesianRadialSphereMap u x y τ) (Set.Icc 0 T) t =
        iteratedDeriv 2 (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x +
          iteratedDeriv 2 (fun η ↦ cartesianRadialSphereMap u x η t) y +
          (‖deriv (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x‖ ^ 2 +
            ‖deriv (fun η ↦ cartesianRadialSphereMap u x η t) y‖ ^ 2) •
            cartesianRadialSphereMap u x y t ↔
      partialT T 1 u (radialRadius x y) t =
        partialX 2 u (radialRadius x y) t + (1 / radialRadius x y) *
            partialX 1 u (radialRadius x y) t -
          Real.sin (2 * u (radialRadius x y) t) / (2 * radialRadius x y ^ 2) := by
  set r : ℝ := radialRadius x y
  set g : ℝ → ℝ := fun s ↦ u s t
  have hdt : derivWithin (fun τ ↦ cartesianRadialSphereMap u x y τ) (Set.Icc 0 T) t =
      partialT T 1 u r t • radialPolarTangent u x y t := by
    have hdu : HasDerivWithinAt (fun τ ↦ u r τ) (partialT T 1 u r t) (Set.Icc 0 T) t := by
      rw [partialT_one]
      exact hut.hasDerivWithinAt
    have h0 : HasDerivWithinAt (fun τ ↦ (x / r) * Real.sin (u r τ))
        ((x / r) * (Real.cos (u r t) * partialT T 1 u r t)) (Set.Icc 0 T) t :=
      (hdu.sin).const_mul (x / r)
    have h1 : HasDerivWithinAt (fun τ ↦ (y / r) * Real.sin (u r τ))
        ((y / r) * (Real.cos (u r t) * partialT T 1 u r t)) (Set.Icc 0 T) t :=
      (hdu.sin).const_mul (y / r)
    have h2 : HasDerivWithinAt (fun τ ↦ Real.cos (u r τ))
        (-Real.sin (u r t) * partialT T 1 u r t) (Set.Icc 0 T) t := hdu.cos
    have hpi : HasDerivWithinAt
        (fun τ ↦ ![(x / r) * Real.sin (u r τ), (y / r) * Real.sin (u r τ), Real.cos (u r τ)])
        ![(x / r) * (Real.cos (u r t) * partialT T 1 u r t),
          (y / r) * (Real.cos (u r t) * partialT T 1 u r t),
          -Real.sin (u r t) * partialT T 1 u r t] (Set.Icc 0 T) t := by
      rw [hasDerivWithinAt_pi]
      intro i; fin_cases i; exacts [h0, h1, h2]
    have hcomp : HasDerivWithinAt (fun τ ↦ cartesianRadialSphereMap u x y τ)
        (partialT T 1 u r t • radialPolarTangent u x y t) (Set.Icc 0 T) t := by
      convert! (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : Fin 3 ↦ ℝ)
        ![(x / r) * Real.sin (u r t), (y / r) * Real.sin (u r t),
          Real.cos (u r t)]).comp_hasDerivWithinAt t hpi using 1
      ext i
      fin_cases i <;>
        simp [radialPolarTangent, r, mul_comm, mul_assoc]
    exact hcomp.derivWithin (uniqueDiffOn_Icc_zero_of_pos hT t ht)
  obtain ⟨hg1, hg2⟩ := c2_hasDerivAt_on_Ioo hux
  let F : ℝ → ℝ := fun s ↦ Real.sin (g s) / s
  let F₁ : ℝ → ℝ := fun s ↦ (Real.cos (g s) * deriv g s * s - Real.sin (g s)) / s ^ 2
  let F₂ : ℝ := (((-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) * r +
      Real.cos (g r) * deriv g r - Real.cos (g r) * deriv g r) * r ^ 2 -
      (Real.cos (g r) * deriv g r * r - Real.sin (g r)) * (2 * r)) / (r ^ 2) ^ 2
  have hF1 : ∀ s ∈ Set.Ioo 0 1, HasDerivAt F (F₁ s) s := fun s hs ↦
    (((hg1 s hs).sin).fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv (by dsimp [F₁]; ring)
  have hF2 : HasDerivAt F₁ F₂ r := by
    have hp1 : HasDerivAt (fun s ↦ Real.cos (g s) * deriv g s)
        (-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) r :=
      (((hg1 r hr).cos).fun_mul (hg2 r hr)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s ↦ Real.cos (g s) * deriv g s * s - Real.sin (g s))
        ((-Real.sin (g r) * (deriv g r) ^ 2 + Real.cos (g r) * iteratedDeriv 2 g r) * r +
          Real.cos (g r) * deriv g r - Real.cos (g r) * deriv g r) r :=
      ((hp1.fun_mul (hasDerivAt_id' r)).fun_sub ((hg1 r hr).sin)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
      ((hasDerivAt_id' r).fun_pow 2).congr_deriv (by ring)
    exact hnum.fun_div hden (pow_ne_zero 2 hr.1.ne')
  let G : ℝ → ℝ := fun s ↦ Real.cos (g s)
  let G₁ : ℝ → ℝ := fun s ↦ -Real.sin (g s) * deriv g s
  let G₂ : ℝ := -Real.cos (g r) * (deriv g r) ^ 2 - Real.sin (g r) * iteratedDeriv 2 g r
  have hG1 : ∀ s ∈ Set.Ioo 0 1, HasDerivAt G (G₁ s) s := fun s hs ↦ (hg1 s hs).cos
  have hG2 : HasDerivAt G₁ G₂ r :=
    ((((hg1 r hr).sin).fun_neg).fun_mul (hg2 r hr)).congr_deriv (by dsimp [G₂]; ring)
  have hr_yx : radialRadius y x ∈ Set.Ioo 0 1 := radialRadius_comm x y ▸ hr
  have hF2_yx : HasDerivAt F₁ F₂ (radialRadius y x) := by rw [← radialRadius_comm x y]; exact hF2
  have hG2_yx : HasDerivAt G₁ G₂ (radialRadius y x) := by rw [← radialRadius_comm x y]; exact hG2
  have hFx := radial_comp_hasDerivAt_fst hr hF1 hF2
  have hGx := radial_comp_hasDerivAt_fst hr hG1 hG2
  have hFy := radial_comp_hasDerivAt_fst hr_yx hF1 hF2_yx
  have hGy := radial_comp_hasDerivAt_fst hr_yx hG1 hG2_yx
  have hU_eq : ∀ a b, cartesianRadialSphereMap u a b t =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![a * F (radialRadius a b), b * F (radialRadius a b), G (radialRadius a b)] := by
    intro a b
    ext i
    fin_cases i
    · simp [cartesianRadialSphereMap_def, F, g]; ring
    · simp [cartesianRadialSphereMap_def, F, g]; ring
    · simp [cartesianRadialSphereMap_def, G, g]
  have hd2x : iteratedDeriv 2 (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![2 * (x / r) * F₁ r + x * (F₂ * (x / r) ^ 2 + F₁ r * (y ^ 2 / r ^ 3)),
          y * (F₂ * (x / r) ^ 2 + F₁ r * (y ^ 2 / r ^ 3)),
          G₂ * (x / r) ^ 2 + G₁ r * (y ^ 2 / r ^ 3)] := by
    simp only [hU_eq]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun ξ ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![ξ * F (radialRadius ξ y), y * F (radialRadius ξ y), G (radialRadius ξ y)]) =ᶠ[𝓝 x]
        fun ξ ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![F (radialRadius ξ y) + ξ * (F₁ (radialRadius ξ y) * (ξ / radialRadius ξ y)),
            y * (F₁ (radialRadius ξ y) * (ξ / radialRadius ξ y)),
            G₁ (radialRadius ξ y) * (ξ / radialRadius ξ y)] := by
      filter_upwards [hFx.1, hGx.1] with ξ hξf hξg
      exact (hasDerivAt_toLp_finThree hξf.2 (hξf.1.const_mul y) hξg.1).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_toLp_finThree hFx.2.2 (hFx.2.1.const_mul y) hGx.2.1).deriv
  have hd2y : iteratedDeriv 2 (fun η ↦ cartesianRadialSphereMap u x η t) y =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![x * (F₂ * (y / r) ^ 2 + F₁ r * (x ^ 2 / r ^ 3)),
          2 * (y / r) * F₁ r + y * (F₂ * (y / r) ^ 2 + F₁ r * (x ^ 2 / r ^ 3)),
          G₂ * (y / r) ^ 2 + G₁ r * (x ^ 2 / r ^ 3)] := by
    have hcomm : ∀ η, cartesianRadialSphereMap u x η t =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![x * F (radialRadius η x), η * F (radialRadius η x), G (radialRadius η x)] :=
      fun η ↦ by rw [hU_eq, radialRadius_comm]
    simp only [hcomm]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun η ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![x * F (radialRadius η x), η * F (radialRadius η x), G (radialRadius η x)]) =ᶠ[𝓝 y]
        fun η ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![x * (F₁ (radialRadius η x) * (η / radialRadius η x)),
            F (radialRadius η x) + η * (F₁ (radialRadius η x) * (η / radialRadius η x)),
            G₁ (radialRadius η x) * (η / radialRadius η x)] := by
      filter_upwards [hFy.1, hGy.1] with η hηf hηg
      exact (hasDerivAt_toLp_finThree (hηf.1.const_mul x) hηf.2 hηg.1).deriv
    rw [hev.deriv_eq]
    convert (hasDerivAt_toLp_finThree (hFy.2.1.const_mul x) hFy.2.2 hGy.2.1).deriv using 2
    simp only [radialRadius_comm y x, r]
  have hrhs :
      iteratedDeriv 2 (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x +
        iteratedDeriv 2 (fun η ↦ cartesianRadialSphereMap u x η t) y +
        (‖deriv (fun ξ ↦ cartesianRadialSphereMap u ξ y t) x‖ ^ 2 +
          ‖deriv (fun η ↦ cartesianRadialSphereMap u x η t) y‖ ^ 2) •
          cartesianRadialSphereMap u x y t =
      (partialX 2 u r t + (1 / r) * partialX 1 u r t -
        Real.sin (2 * u r t) / (2 * r ^ 2)) • radialPolarTangent u x y t := by
    rw [norm_sq_grad_cartesianRadialSphereMap hr hux, hd2x, hd2y,
      partialX_eq_iteratedDeriv_of_mem_Ioo 2 u hr t,
      partialX_one_eq_deriv_of_mem_Ioo u hr t]
    have hy2 : y ^ 2 = r ^ 2 - x ^ 2 := by linarith [sq_radialRadius x y]
    have hcos2 : Real.cos (u r t) ^ 2 = 1 - Real.sin (u r t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (u r t)]
    ext i
    fin_cases i
    · simp [cartesianRadialSphereMap_def, radialPolarTangent, r, F₁, F₂, g, Real.sin_two_mul]
      dsimp only [r] at hy2 hcos2 hr
      field_simp [hr.1.ne']
      rw [hy2]
      ring_nf
      rw [hcos2]
      ring
    · simp [cartesianRadialSphereMap_def, radialPolarTangent, r, F₁, F₂, g, Real.sin_two_mul]
      dsimp only [r] at hy2 hcos2 hr
      field_simp [hr.1.ne']
      rw [hy2]
      ring_nf
      rw [hcos2]
      ring
    · simp [cartesianRadialSphereMap_def, radialPolarTangent, r, G₁, G₂, g, Real.sin_two_mul]
      dsimp only [r] at hy2 hr
      field_simp [hr.1.ne']
      rw [hy2]
      ring
  rw [hdt, hrhs]
  exact ⟨fun h ↦ smul_left_injective ℝ (radialPolarTangent_ne_zero u hr.1 t) h,
    fun h ↦ congrArg (· • radialPolarTangent u x y t) h⟩

end Papers.arxiv_2503_03525
