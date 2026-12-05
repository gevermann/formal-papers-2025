module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Bratus, Tatiana Yakushkina,
   Vladimir Posvyanski, "Flow-Based Modelling of Population Dynamics with Consecutive Continuous
   Mutations", arXiv:2512.08660 (v1), https://arxiv.org/abs/2512.08660. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08660.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Solutions for Variable Carrying Capacity

Formalization of Theorem 2, interface continuity across `x = V(t)`, and the
Bernoulli characteristic reductions for the continuous mutation-selection advection-reaction PDE
with genotype-dependent carrying capacity `q(x)` from Bratus, Yakushkina, and Posvyanski
(`arXiv:2512.08660v1`, Section 5).

## Main declarations

- `Papers.arxiv_2512_08660.solD₁Var`, `Papers.arxiv_2512_08660.riccatiRhs₁`: closed-form
  characteristic solution `u₁(x,t)` and auxiliary Riccati-type PDE right-hand side for `Z₁(x,t)`
  in the initial-data region `D₁`.
- `Papers.arxiv_2512_08660.solD₁Var_initial`, `Papers.arxiv_2512_08660.solD₁Var_solves_pde`,
  `Papers.arxiv_2512_08660.bernoulli_reduction_D₁`: verification of the initial condition,
  logistic advection-reaction PDE, and Bernoulli characteristic ODE for `w₁ = exp(Z₁)` in `D₁`.
- `Papers.arxiv_2512_08660.solD₂Var`, `Papers.arxiv_2512_08660.riccatiRhs₂`: closed-form
  characteristic solution `u₂(x,t)` and repaired auxiliary PDE right-hand side for `Z₂(x,t)` in
  the boundary-inflow region `D₂`.
- `Papers.arxiv_2512_08660.solD₂Var_boundary`, `Papers.arxiv_2512_08660.solD₂Var_solves_pde`,
  `Papers.arxiv_2512_08660.bernoulli_reduction_D₂`: verification of the boundary condition,
  logistic advection-reaction PDE, and Bernoulli characteristic ODE for `w₂ = exp(Z₂)` in `D₂`.
- `Papers.arxiv_2512_08660.solD₁Var_eq_solD₂Var_on_interface`: continuity across the
  characteristic interface `x = V(t)` when `φ(0) = g(0) = 0`.
- `Papers.arxiv_2512_08660.theorem_2_variable_capacity`: bundled Theorem 2.

## Source correspondence

- `Bratus2025.tex:389-449`.

## Formalization Notes

- In `Bratus2025.tex`, Eq. (425) prints `q(x) - g(y₂)` instead of `q(x) - q(y₂)` in the
  nonlinear term of the `Z₂` PDE; `riccatiRhs₂` uses the mathematically consistent numerator
  `q(x) - q(y₂)` (see `Papers/arxiv_2512_08660/README.md`, `## Formalization Notes`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2512_08660

/-! ### Private Calculus and Characteristic-Ansatz Helpers -/

private lemma advectionOperator_eq_of_hasDerivAt {v : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t ut ux : ℝ}
    (ht : HasDerivAt (fun s ↦ u x s) ut t) (hx : HasDerivAt (fun ξ ↦ u ξ t) ux x) :
    advectionOperator v u x t = ut + v t * ux := by
  rw [advectionOperator_def, ht.deriv, hx.deriv]

private theorem logistic_ansatz_solves_pde {v : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {a q : ℝ → ℝ}
    {y Z : ℝ → ℝ → ℝ} {x t yx yt : ℝ}
    (hy_x : HasDerivAt (fun ξ ↦ y ξ t) yx x)
    (hy_t : HasDerivAt (fun s ↦ y x s) yt t)
    (hy_char : yt + v t * yx = 0)
    (ha : DifferentiableAt ℝ a (y x t))
    (hq : DifferentiableAt ℝ q (y x t))
    (hZ_x : DifferentiableAt ℝ (fun ξ ↦ Z ξ t) x)
    (hZ_t : DifferentiableAt ℝ (fun s ↦ Z x s) t)
    (hZ_pde : advectionOperator v Z x t =
      r x t * q x +
        (r x t * a (y x t) * (q x - q (y x t))) / (q (y x t) - a (y x t)) * Real.exp (Z x t))
    (hqa : q (y x t) ≠ a (y x t))
    (hdenom : a (y x t) + (q (y x t) - a (y x t)) * Real.exp (-Z x t) ≠ 0) :
    advectionOperator v
        (fun ξ s ↦ (q (y ξ s) * a (y ξ s)) /
          (a (y ξ s) + (q (y ξ s) - a (y ξ s)) * Real.exp (-Z ξ s))) x t =
      localLogisticSource r q
        (fun ξ s ↦ (q (y ξ s) * a (y ξ s)) /
          (a (y ξ s) + (q (y ξ s) - a (y ξ s)) * Real.exp (-Z ξ s))) x t := by
  let y₀ := y x t
  let q₀ := q y₀
  let a₀ := a y₀
  let dq := deriv q y₀
  let da := deriv a y₀
  let z₀ := Z x t
  let Zx := deriv (fun ξ ↦ Z ξ t) x
  let Zt := deriv (fun s ↦ Z x s) t
  let D₀ := a₀ + (q₀ - a₀) * Real.exp (-z₀)
  let N₀ := q₀ * a₀
  have hqx : HasDerivAt (fun ξ ↦ q (y ξ t)) (dq * yx) x := hq.hasDerivAt.comp x hy_x
  have hax : HasDerivAt (fun ξ ↦ a (y ξ t)) (da * yx) x := ha.hasDerivAt.comp x hy_x
  have hNx : HasDerivAt (fun ξ ↦ q (y ξ t) * a (y ξ t)) (dq * yx * a₀ + q₀ * (da * yx)) x :=
    hqx.mul hax
  have hexpx : HasDerivAt (fun ξ ↦ Real.exp (-Z ξ t)) (Real.exp (-z₀) * -Zx) x :=
    hZ_x.hasDerivAt.neg.exp
  have hDx : HasDerivAt
      (fun ξ ↦ a (y ξ t) + (q (y ξ t) - a (y ξ t)) * Real.exp (-Z ξ t))
      (da * yx + ((dq * yx - da * yx) * Real.exp (-z₀) +
        (q₀ - a₀) * (Real.exp (-z₀) * -Zx))) x :=
    hax.add ((hqx.sub hax).mul hexpx)
  let numX := (dq * yx * a₀ + q₀ * (da * yx)) * D₀ -
    N₀ * (da * yx + ((dq * yx - da * yx) * Real.exp (-z₀) +
      (q₀ - a₀) * (Real.exp (-z₀) * -Zx)))
  let numT := (dq * yt * a₀ + q₀ * (da * yt)) * D₀ -
    N₀ * (da * yt + ((dq * yt - da * yt) * Real.exp (-z₀) +
      (q₀ - a₀) * (Real.exp (-z₀) * -Zt)))
  have hux : HasDerivAt
      (fun ξ ↦ (q (y ξ t) * a (y ξ t)) /
        (a (y ξ t) + (q (y ξ t) - a (y ξ t)) * Real.exp (-Z ξ t)))
      (numX / D₀ ^ 2) x :=
    hNx.div hDx hdenom
  have hqt : HasDerivAt (fun s ↦ q (y x s)) (dq * yt) t := hq.hasDerivAt.comp t hy_t
  have hat : HasDerivAt (fun s ↦ a (y x s)) (da * yt) t := ha.hasDerivAt.comp t hy_t
  have hNt : HasDerivAt (fun s ↦ q (y x s) * a (y x s)) (dq * yt * a₀ + q₀ * (da * yt)) t :=
    hqt.mul hat
  have hexpt : HasDerivAt (fun s ↦ Real.exp (-Z x s)) (Real.exp (-z₀) * -Zt) t :=
    hZ_t.hasDerivAt.neg.exp
  have hDt : HasDerivAt
      (fun s ↦ a (y x s) + (q (y x s) - a (y x s)) * Real.exp (-Z x s))
      (da * yt + ((dq * yt - da * yt) * Real.exp (-z₀) +
        (q₀ - a₀) * (Real.exp (-z₀) * -Zt))) t :=
    hat.add ((hqt.sub hat).mul hexpt)
  have hut : HasDerivAt
      (fun s ↦ (q (y x s) * a (y x s)) /
        (a (y x s) + (q (y x s) - a (y x s)) * Real.exp (-Z x s)))
      (numT / D₀ ^ 2) t :=
    hNt.div hDt hdenom
  rw [advectionOperator_eq_of_hasDerivAt hut hux, localLogisticSource_apply]
  have hZ_op : Zt + v t * Zx =
      r x t * q x + (r x t * a₀ * (q x - q₀)) / (q₀ - a₀) * Real.exp z₀ := by
    simpa [advectionOperator_def, y₀, q₀, a₀, z₀, Zx, Zt] using hZ_pde
  have h_num_char : numT + v t * numX = N₀ * (q₀ - a₀) * Real.exp (-z₀) * (Zt + v t * Zx) := by
    have h1 : numT + v t * numX - N₀ * (q₀ - a₀) * Real.exp (-z₀) * (Zt + v t * Zx) =
        (yt + v t * yx) * ((dq * a₀ + q₀ * da) * D₀ -
          N₀ * (da + (dq - da) * Real.exp (-z₀))) := by
      dsimp [numT, numX]
      ring
    rw [sub_eq_zero.mp (h1.trans (by rw [hy_char, zero_mul]))]
  have h_quot : numT / D₀ ^ 2 + v t * (numX / D₀ ^ 2) =
      (N₀ * (q₀ - a₀) * Real.exp (-z₀) * (Zt + v t * Zx)) / D₀ ^ 2 := by
    rw [← mul_div_assoc, ← add_div, h_num_char]
  change numT / D₀ ^ 2 + v t * (numX / D₀ ^ 2) = r x t * (q x - N₀ / D₀) * (N₀ / D₀)
  rw [h_quot, hZ_op]
  have hqa_sub : q₀ - a₀ ≠ 0 := sub_ne_zero.mpr hqa
  have hexp_cancel : Real.exp (-z₀) * Real.exp z₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [sub_div' hdenom]
  field_simp [hdenom, hqa_sub]
  rw [div_eq_div_iff (pow_ne_zero 2 hdenom) hdenom]
  dsimp [N₀, D₀]
  calc
    q₀ * a₀ * Real.exp (-z₀) * r x t * ((q₀ - a₀) * q x + a₀ * (q x - q₀) * Real.exp z₀) *
        (a₀ + (q₀ - a₀) * Real.exp (-z₀)) * (a₀ + (q₀ - a₀) * Real.exp (-z₀)) =
      q₀ * a₀ * r x t * (a₀ + (q₀ - a₀) * Real.exp (-z₀)) ^ 2 *
        ((q₀ - a₀) * q x * Real.exp (-z₀) +
          a₀ * (q x - q₀) * (Real.exp (-z₀) * Real.exp z₀)) := by ring
    _ = q₀ * a₀ * r x t * (a₀ + (q₀ - a₀) * Real.exp (-z₀)) ^ 2 *
          ((q₀ - a₀) * q x * Real.exp (-z₀) + a₀ * (q x - q₀) * 1) := by
        rw [hexp_cancel]
    _ = q₀ * a₀ * r x t * (q x * (a₀ + (q₀ - a₀) * Real.exp (-z₀)) - q₀ * a₀) *
          (a₀ + (q₀ - a₀) * Real.exp (-z₀)) ^ 2 := by ring

/-! ### Part (i): Initial-Data Region `D₁` (`Bratus2025.tex`, Eqs. (397)–(410), (439)–(446)) -/

/-- Closed-form solution `u₁(x,t)` in `D₁` for a genotype-dependent carrying capacity `q(x)`
(`Bratus2025.tex`, Eq. (397)). -/
noncomputable def solD₁Var (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (q (x - cumulativeVelocity v t) * φ (x - cumulativeVelocity v t)) /
    (φ (x - cumulativeVelocity v t) +
      (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
        Real.exp (-Z₁ x t))

lemma solD₁Var_def (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) :
    solD₁Var v φ q Z₁ = fun x t ↦
      (q (x - cumulativeVelocity v t) * φ (x - cumulativeVelocity v t)) /
        (φ (x - cumulativeVelocity v t) +
          (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
            Real.exp (-Z₁ x t)) := by
  unfold solD₁Var; rfl

@[simp]
lemma solD₁Var_apply (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    solD₁Var v φ q Z₁ x t =
      (q (x - cumulativeVelocity v t) * φ (x - cumulativeVelocity v t)) /
        (φ (x - cumulativeVelocity v t) +
          (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
            Real.exp (-Z₁ x t)) := by
  unfold solD₁Var; rfl

/-- Right-hand side of the auxiliary transport PDE for `Z₁(x,t)` in `D₁`
(`Bratus2025.tex`, Eqs. (406)–(408)). -/
noncomputable def riccatiRhs₁ (r : ℝ → ℝ → ℝ) (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  q x * r x t +
    (r x t * φ (x - cumulativeVelocity v t) * (q x - q (x - cumulativeVelocity v t))) /
      (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) * Real.exp (Z₁ x t)

lemma riccatiRhs₁_def (r : ℝ → ℝ → ℝ) (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) :
    riccatiRhs₁ r v φ q Z₁ = fun x t ↦
      q x * r x t +
        (r x t * φ (x - cumulativeVelocity v t) * (q x - q (x - cumulativeVelocity v t))) /
          (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
          Real.exp (Z₁ x t) := by
  unfold riccatiRhs₁; rfl

@[simp]
lemma riccatiRhs₁_apply (r : ℝ → ℝ → ℝ) (v φ q : ℝ → ℝ) (Z₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    riccatiRhs₁ r v φ q Z₁ x t =
      q x * r x t +
        (r x t * φ (x - cumulativeVelocity v t) * (q x - q (x - cumulativeVelocity v t))) /
          (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
          Real.exp (Z₁ x t) := by
  unfold riccatiRhs₁; rfl

/-- Verification of the initial condition `u₁(x, 0) = φ(x)` (`Bratus2025.tex`, Eq. (133)). -/
theorem solD₁Var_initial {v φ q : ℝ → ℝ} {Z₁ : ℝ → ℝ → ℝ} {x : ℝ}
    (hZ : Z₁ x 0 = 0) (hq : q x ≠ 0) :
    solD₁Var v φ q Z₁ x 0 = φ x := by
  simp only [solD₁Var_apply, cumulativeVelocity_zero, sub_zero, hZ, neg_zero, Real.exp_zero,
    mul_one, add_sub_cancel]
  exact mul_div_cancel_left₀ (φ x) hq

/-- Verification that `u₁(x,t)` solves the local logistic advection-reaction PDE in `D₁` when
`Z₁` solves `∂ₜ Z₁ + v(t) ∂ₓ Z₁ = riccatiRhs₁` (`Bratus2025.tex`, Eqs. (397)–(410)). -/
theorem solD₁Var_solves_pde {v φ q : ℝ → ℝ} {r Z₁ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv : Continuous v)
    (hφ : DifferentiableAt ℝ φ (x - cumulativeVelocity v t))
    (hq : DifferentiableAt ℝ q (x - cumulativeVelocity v t))
    (hZ_x : DifferentiableAt ℝ (fun ξ ↦ Z₁ ξ t) x)
    (hZ_t : DifferentiableAt ℝ (fun s ↦ Z₁ x s) t)
    (hZ_pde : advectionOperator v Z₁ x t = riccatiRhs₁ r v φ q Z₁ x t)
    (hqφ : q (x - cumulativeVelocity v t) ≠ φ (x - cumulativeVelocity v t))
    (hdenom : φ (x - cumulativeVelocity v t) +
      (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
        Real.exp (-Z₁ x t) ≠ 0) :
    advectionOperator v (solD₁Var v φ q Z₁) x t =
      localLogisticSource r q (solD₁Var v φ q Z₁) x t := by
  have hy_x : HasDerivAt (fun ξ ↦ ξ - cumulativeVelocity v t) 1 x :=
    (hasDerivAt_id x).sub_const (cumulativeVelocity v t)
  have hy_t : HasDerivAt (fun s ↦ x - cumulativeVelocity v s) (-v t) t :=
    (hasDerivAt_cumulativeVelocity hv t).const_sub x
  have hy_char : -v t + v t * 1 = 0 := by ring
  have hZ_pde' : advectionOperator v Z₁ x t =
      r x t * q x +
        (r x t * φ (x - cumulativeVelocity v t) * (q x - q (x - cumulativeVelocity v t))) /
          (q (x - cumulativeVelocity v t) - φ (x - cumulativeVelocity v t)) *
          Real.exp (Z₁ x t) := by
    rw [hZ_pde, riccatiRhs₁_apply]
    ring
  rw [solD₁Var_def]
  exact logistic_ansatz_solves_pde hy_x hy_t hy_char hφ hq hZ_x hZ_t hZ_pde' hqφ hdenom

/-- Reduction of the `Z₁` transport PDE along the characteristic `x = y₁ + V(t)` to a Bernoulli
ODE for `w₁(t) = exp(Z₁(y₁ + V(t), t))` (`Bratus2025.tex`, Eqs. (439)–(446)). -/
theorem bernoulli_reduction_D₁ {v φ q : ℝ → ℝ} {r Z₁ : ℝ → ℝ → ℝ} (y₁ : ℝ)
    (hv : Continuous v) :
    (Z₁ y₁ 0 = 0 → Real.exp (Z₁ (y₁ + cumulativeVelocity v 0) 0) = 1) ∧
    ∀ t : ℝ,
      DifferentiableAt ℝ (Function.uncurry Z₁) (y₁ + cumulativeVelocity v t, t) →
      advectionOperator v Z₁ (y₁ + cumulativeVelocity v t) t =
        riccatiRhs₁ r v φ q Z₁ (y₁ + cumulativeVelocity v t) t →
      HasDerivAt (fun s ↦ Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s))
        (r (y₁ + cumulativeVelocity v t) t * q (y₁ + cumulativeVelocity v t) *
            Real.exp (Z₁ (y₁ + cumulativeVelocity v t) t) +
          r (y₁ + cumulativeVelocity v t) t * φ y₁ *
            ((q (y₁ + cumulativeVelocity v t) - q y₁) / (q y₁ - φ y₁)) *
            (Real.exp (Z₁ (y₁ + cumulativeVelocity v t) t)) ^ 2) t := by
  refine ⟨fun h0 ↦ by simp [h0], fun t hZ_diff hZ_pde ↦ ?_⟩
  have hγ : HasDerivAt (fun s ↦ y₁ + cumulativeVelocity v s) (v t) t :=
    (hasDerivAt_cumulativeVelocity hv t).const_add y₁
  have hZ_along : HasDerivAt (fun s ↦ Z₁ (y₁ + cumulativeVelocity v s) s)
      (advectionOperator v Z₁ (y₁ + cumulativeVelocity v t) t) t :=
    hasDerivAt_along_characteristic hγ hZ_diff
  have hw : HasDerivAt (fun s ↦ Real.exp (Z₁ (y₁ + cumulativeVelocity v s) s))
      (Real.exp (Z₁ (y₁ + cumulativeVelocity v t) t) *
        advectionOperator v Z₁ (y₁ + cumulativeVelocity v t) t) t :=
    hZ_along.exp
  convert hw using 1
  rw [hZ_pde, riccatiRhs₁_apply]
  simp only [add_sub_cancel_right]
  ring

/-! ### Part (ii): Boundary-Inflow Region `D₂` (`Bratus2025.tex`, Eqs. (415)–(428), line 448) -/

/-- Closed-form solution `u₂(x,t)` in `D₂` for a genotype-dependent carrying capacity `q(x)`
(`Bratus2025.tex`, Eq. (415)). -/
noncomputable def solD₂Var (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  (q y₂ * g y₂) / (g y₂ + (q y₂ - g y₂) * Real.exp (-Z₂ x t))

lemma solD₂Var_def (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) :
    solD₂Var v g q Z₂ = fun x t ↦
      let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
      (q y₂ * g y₂) / (g y₂ + (q y₂ - g y₂) * Real.exp (-Z₂ x t)) := by
  unfold solD₂Var; rfl

@[simp]
lemma solD₂Var_apply (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    solD₂Var v g q Z₂ x t =
      (q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) *
          g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) /
        (g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
          (q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
              g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
            Real.exp (-Z₂ x t)) := by
  unfold solD₂Var; rfl

/-- Right-hand side of the auxiliary transport PDE for `Z₂(x,t)` in `D₂`, with the repaired
numerator `q(x) - q(y₂)` (`Bratus2025.tex`, Eqs. (423)–(426)). -/
noncomputable def riccatiRhs₂ (r : ℝ → ℝ → ℝ) (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
  r x t * q x + (r x t * g y₂ * (q x - q y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ x t)

lemma riccatiRhs₂_def (r : ℝ → ℝ → ℝ) (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) :
    riccatiRhs₂ r v g q Z₂ = fun x t ↦
      let y₂ := inverseCumulativeVelocity v (cumulativeVelocity v t - x)
      r x t * q x + (r x t * g y₂ * (q x - q y₂)) / (q y₂ - g y₂) * Real.exp (Z₂ x t) := by
  unfold riccatiRhs₂; rfl

@[simp]
lemma riccatiRhs₂_apply (r : ℝ → ℝ → ℝ) (v g q : ℝ → ℝ) (Z₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    riccatiRhs₂ r v g q Z₂ x t =
      r x t * q x +
        (r x t * g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) *
            (q x - q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))) /
          (q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
            g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
          Real.exp (Z₂ x t) := by
  unfold riccatiRhs₂; rfl

/-- Verification of the boundary inflow condition `u₂(0, t) = g(t)`
(`Bratus2025.tex`, Eq. (133)). -/
theorem solD₂Var_boundary {v g q : ℝ → ℝ} {Z₂ : ℝ → ℝ → ℝ} {t : ℝ}
    (hv : Continuous v) (hv_pos : ∀ s ≥ 0, 0 < v s) (ht : 0 < t)
    (hZ : Z₂ 0 t = 0) (hq : q t ≠ 0) :
    solD₂Var v g q Z₂ 0 t = g t := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  have hy₂ : inverseCumulativeVelocity v (cumulativeVelocity v t - 0) = t := by
    rw [sub_zero]
    exact inverseCumulativeVelocity_cumulativeVelocity hV_mono ht.le
  simp only [solD₂Var_apply, hy₂, hZ, neg_zero, Real.exp_zero, mul_one, add_sub_cancel]
  exact mul_div_cancel_left₀ (g t) hq

/-- Verification that `u₂(x,t)` solves the local logistic advection-reaction PDE in `D₂°` when
`Z₂` solves `∂ₜ Z₂ + v(t) ∂ₓ Z₂ = riccatiRhs₂` (`Bratus2025.tex`, Eqs. (415)–(428)). -/
theorem solD₂Var_solves_pde {v g q : ℝ → ℝ} {r Z₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv : Continuous v) (hv_pos : ∀ s ≥ 0, 0 < v s)
    (hp : (x, t) ∈ openCharacteristicRegion₂ v)
    (hg : DifferentiableAt ℝ g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))
    (hq : DifferentiableAt ℝ q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))
    (hZ_x : DifferentiableAt ℝ (fun ξ ↦ Z₂ ξ t) x)
    (hZ_t : DifferentiableAt ℝ (fun s ↦ Z₂ x s) t)
    (hZ_pde : advectionOperator v Z₂ x t = riccatiRhs₂ r v g q Z₂ x t)
    (hqg : q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) ≠
      g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))
    (hdenom : g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) +
      (q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
        g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
        Real.exp (-Z₂ x t) ≠ 0) :
    advectionOperator v (solD₂Var v g q Z₂) x t =
      localLogisticSource r q (solD₂Var v g q Z₂) x t := by
  rw [mem_openCharacteristicRegion₂_iff] at hp
  rcases hp with ⟨hx0, hxV, ht0⟩
  have hs0 : 0 < cumulativeVelocity v t - x := sub_pos.mpr hxV
  have hst : cumulativeVelocity v t - x < cumulativeVelocity v t := sub_lt_self _ hx0
  have hVinv : HasDerivAt (inverseCumulativeVelocity v)
      (v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹
      (cumulativeVelocity v t - x) :=
    hasDerivAt_inverseCumulativeVelocity hv hv_pos ht0 hs0 hst
  have hy_x : HasDerivAt (fun ξ ↦ inverseCumulativeVelocity v (cumulativeVelocity v t - ξ))
      (-(v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹) x := by
    have h1 : HasDerivAt (fun ξ ↦ cumulativeVelocity v t - ξ) (-1) x :=
      (hasDerivAt_id x).const_sub (cumulativeVelocity v t)
    have h2 : HasDerivAt (inverseCumulativeVelocity v ∘ fun ξ ↦ cumulativeVelocity v t - ξ)
        ((v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹ * (-1)) x :=
      hVinv.comp x h1
    simpa only [Function.comp_def, mul_neg, mul_one] using h2
  have hy_t : HasDerivAt (fun s ↦ inverseCumulativeVelocity v (cumulativeVelocity v s - x))
      ((v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹ * v t) t := by
    have h1 : HasDerivAt (fun s ↦ cumulativeVelocity v s - x) (v t) t :=
      (hasDerivAt_cumulativeVelocity hv t).sub_const x
    exact hVinv.comp t h1
  have hy_char :
      (v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹ * v t +
        v t * (-(v (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))⁻¹) = 0 := by
    ring
  have hZ_pde' : advectionOperator v Z₂ x t =
      r x t * q x +
        (r x t * g (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) *
            (q x - q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)))) /
          (q (inverseCumulativeVelocity v (cumulativeVelocity v t - x)) -
            g (inverseCumulativeVelocity v (cumulativeVelocity v t - x))) *
          Real.exp (Z₂ x t) := by
    rw [hZ_pde, riccatiRhs₂_apply]
  rw [solD₂Var_def]
  exact logistic_ansatz_solves_pde hy_x hy_t hy_char hg hq hZ_x hZ_t hZ_pde' hqg hdenom

/-- Reduction of the `Z₂` transport PDE along the characteristic `x = V(t) - V(y₂)` to a
Bernoulli ODE for `w₂(t) = exp(Z₂(V(t) - V(y₂), t))` (`Bratus2025.tex`, line 448). -/
theorem bernoulli_reduction_D₂ {v g q : ℝ → ℝ} {r Z₂ : ℝ → ℝ → ℝ} {y₂ : ℝ}
    (hv : Continuous v) (hv_pos : ∀ s ≥ 0, 0 < v s) (hy₂ : 0 ≤ y₂) :
    (Z₂ 0 y₂ = 0 →
      Real.exp (Z₂ (cumulativeVelocity v y₂ - cumulativeVelocity v y₂) y₂) = 1) ∧
    ∀ t : ℝ,
      DifferentiableAt ℝ (Function.uncurry Z₂)
        (cumulativeVelocity v t - cumulativeVelocity v y₂, t) →
      advectionOperator v Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t =
        riccatiRhs₂ r v g q Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t →
      HasDerivAt (fun s ↦ Real.exp (Z₂ (cumulativeVelocity v s - cumulativeVelocity v y₂) s))
        (r (cumulativeVelocity v t - cumulativeVelocity v y₂) t *
            q (cumulativeVelocity v t - cumulativeVelocity v y₂) *
            Real.exp (Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t) +
          r (cumulativeVelocity v t - cumulativeVelocity v y₂) t * g y₂ *
            ((q (cumulativeVelocity v t - cumulativeVelocity v y₂) - q y₂) / (q y₂ - g y₂)) *
            (Real.exp (Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t)) ^ 2) t := by
  refine ⟨fun h0 ↦ by simp [h0], fun t hZ_diff hZ_pde ↦ ?_⟩
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  have hy₂_inv : inverseCumulativeVelocity v
      (cumulativeVelocity v t - (cumulativeVelocity v t - cumulativeVelocity v y₂)) = y₂ := by
    rw [sub_sub_cancel]
    exact inverseCumulativeVelocity_cumulativeVelocity hV_mono hy₂
  have hγ : HasDerivAt (fun s ↦ cumulativeVelocity v s - cumulativeVelocity v y₂) (v t) t :=
    (hasDerivAt_cumulativeVelocity hv t).sub_const _
  have hZ_along : HasDerivAt (fun s ↦ Z₂ (cumulativeVelocity v s - cumulativeVelocity v y₂) s)
      (advectionOperator v Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t) t :=
    hasDerivAt_along_characteristic hγ hZ_diff
  have hw : HasDerivAt (fun s ↦ Real.exp (Z₂ (cumulativeVelocity v s - cumulativeVelocity v y₂) s))
      (Real.exp (Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t) *
        advectionOperator v Z₂ (cumulativeVelocity v t - cumulativeVelocity v y₂) t) t :=
    hZ_along.exp
  convert hw using 1
  rw [hZ_pde, riccatiRhs₂_apply, hy₂_inv]
  ring

/-! ### Interface Continuity and Bundled Theorem 2 (`Bratus2025.tex`) -/

/-- Along the characteristic interface `x = V(t)` (`t ≥ 0`), when `φ 0 = 0`, `g 0 = 0`, and
`q 0 ≠ 0`, both piecewise solutions `solD₁Var` and `solD₂Var` vanish identically and therefore
agree across `x = V(t)`. -/
theorem solD₁Var_eq_solD₂Var_on_interface {v φ g q : ℝ → ℝ} {Z₁ Z₂ : ℝ → ℝ → ℝ}
    (hv : Continuous v) (hv_pos : ∀ s ≥ 0, 0 < v s)
    (hφ0 : φ 0 = 0) (hg0 : g 0 = 0) (hq0 : q 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    solD₁Var v φ q Z₁ (cumulativeVelocity v t) t =
      solD₂Var v g q Z₂ (cumulativeVelocity v t) t := by
  have hV_mono := strictMonoOn_cumulativeVelocity hv hv_pos
  have ht_img : cumulativeVelocity v t ∈ cumulativeVelocity v '' Ici 0 :=
    cumulativeVelocity_mem_image ht
  have hden₁ : q 0 * Real.exp (-Z₁ (cumulativeVelocity v t) t) ≠ 0 :=
    mul_ne_zero hq0 (Real.exp_ne_zero _)
  have hden₂ : q 0 * Real.exp (-Z₂ (cumulativeVelocity v t) t) ≠ 0 :=
    mul_ne_zero hq0 (Real.exp_ne_zero _)
  have h1 : solD₁Var v φ q Z₁ (cumulativeVelocity v t) t = 0 := by
    simp only [solD₁Var_apply, sub_self, hφ0, mul_zero, zero_add, sub_zero]
    exact (div_eq_iff hden₁).mpr (by ring)
  have h2 : solD₂Var v g q Z₂ (cumulativeVelocity v t) t = 0 := by
    simp only [solD₂Var_apply, sub_self, inverseCumulativeVelocity_zero hV_mono,
      hg0, mul_zero, zero_add, sub_zero]
    exact (div_eq_iff hden₂).mpr (by ring)
  rw [h1, h2]

/-- Theorem 2 of Bratus, Yakushkina, and Posvyanski (`Bratus2025.tex:391-430`):
exact characteristic solutions `u₁` in `D₁` and `u₂` in `D₂` for the first-order advection-logistic
PDE with variable carrying capacity `q(x)`, together with interface continuity across
`x = V(t)`. -/
theorem theorem_2_variable_capacity {v φ g q : ℝ → ℝ} {r Z₁ Z₂ : ℝ → ℝ → ℝ}
    (hv : Continuous v) (hv_pos : ∀ t ≥ 0, 0 < v t)
    (hφ_diff : ∀ y ≥ 0, DifferentiableAt ℝ φ y)
    (hg_diff : ∀ y ≥ 0, DifferentiableAt ℝ g y)
    (hq_diff : ∀ y ≥ 0, DifferentiableAt ℝ q y)
    (hφ0 : φ 0 = 0) (hg0 : g 0 = 0)
    (hq_ne : ∀ y ≥ 0, q y ≠ 0)
    (hZ₁_diff : ∀ p ∈ openCharacteristicRegion₁ v, DifferentiableAt ℝ (Function.uncurry Z₁) p)
    (hZ₁_ic : ∀ x ≥ 0, Z₁ x 0 = 0)
    (hZ₁_pde : ∀ p ∈ openCharacteristicRegion₁ v,
      advectionOperator v Z₁ p.1 p.2 = riccatiRhs₁ r v φ q Z₁ p.1 p.2)
    (hnondeg₁ : ∀ p ∈ openCharacteristicRegion₁ v,
      q (p.1 - cumulativeVelocity v p.2) ≠ φ (p.1 - cumulativeVelocity v p.2) ∧
      φ (p.1 - cumulativeVelocity v p.2) +
        (q (p.1 - cumulativeVelocity v p.2) - φ (p.1 - cumulativeVelocity v p.2)) *
          Real.exp (-Z₁ p.1 p.2) ≠ 0)
    (hZ₂_diff : ∀ p ∈ openCharacteristicRegion₂ v, DifferentiableAt ℝ (Function.uncurry Z₂) p)
    (hZ₂_bc : ∀ t > 0, Z₂ 0 t = 0)
    (hZ₂_pde : ∀ p ∈ openCharacteristicRegion₂ v,
      advectionOperator v Z₂ p.1 p.2 = riccatiRhs₂ r v g q Z₂ p.1 p.2)
    (hnondeg₂ : ∀ p ∈ openCharacteristicRegion₂ v,
      q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ≠
        g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) ∧
      g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) +
        (q (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1)) -
          g (inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1))) *
          Real.exp (-Z₂ p.1 p.2) ≠ 0) :
    (∀ x ≥ 0, solD₁Var v φ q Z₁ x 0 = φ x) ∧
    (∀ p ∈ openCharacteristicRegion₁ v,
      advectionOperator v (solD₁Var v φ q Z₁) p.1 p.2 =
        localLogisticSource r q (solD₁Var v φ q Z₁) p.1 p.2) ∧
    (∀ t > 0, solD₂Var v g q Z₂ 0 t = g t) ∧
    (∀ p ∈ openCharacteristicRegion₂ v,
      advectionOperator v (solD₂Var v g q Z₂) p.1 p.2 =
        localLogisticSource r q (solD₂Var v g q Z₂) p.1 p.2) ∧
    (∀ t ≥ 0, solD₁Var v φ q Z₁ (cumulativeVelocity v t) t =
      solD₂Var v g q Z₂ (cumulativeVelocity v t) t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact solD₁Var_initial (hZ₁_ic x hx) (hq_ne x hx)
  · intro p hp
    have hp' := mem_openCharacteristicRegion₁_iff.mp hp
    have hy₁_nonneg : 0 ≤ p.1 - cumulativeVelocity v p.2 := sub_nonneg.mpr hp'.1.le
    have hZ_d := hZ₁_diff p hp
    exact solD₁Var_solves_pde hv (hφ_diff _ hy₁_nonneg) (hq_diff _ hy₁_nonneg)
      (differentiableAt_fst_of_uncurry hZ_d) (differentiableAt_snd_of_uncurry hZ_d)
      (hZ₁_pde p hp) (hnondeg₁ p hp).1 (hnondeg₁ p hp).2
  · intro t ht
    exact solD₂Var_boundary hv hv_pos ht (hZ₂_bc t ht) (hq_ne t ht.le)
  · intro p hp
    have hp' := mem_openCharacteristicRegion₂_iff.mp hp
    have hs_mem : cumulativeVelocity v p.2 - p.1 ∈ cumulativeVelocity v '' Ici 0 :=
      mem_image_cumulativeVelocity_of_le hv hp'.2.2.le (sub_nonneg.mpr hp'.2.1.le)
        (sub_le_self _ hp'.1.le)
    have hy₂_nonneg : 0 ≤ inverseCumulativeVelocity v (cumulativeVelocity v p.2 - p.1) :=
      inverseCumulativeVelocity_nonneg hs_mem
    have hZ_d := hZ₂_diff p hp
    exact solD₂Var_solves_pde hv hv_pos hp (hg_diff _ hy₂_nonneg) (hq_diff _ hy₂_nonneg)
      (differentiableAt_fst_of_uncurry hZ_d) (differentiableAt_snd_of_uncurry hZ_d)
      (hZ₂_pde p hp) (hnondeg₂ p hp).1 (hnondeg₂ p hp).2
  · intro t ht
    exact solD₁Var_eq_solD₂Var_on_interface hv hv_pos hφ0 hg0 (hq_ne 0 le_rfl) ht

end Papers.arxiv_2512_08660
