module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.EnergyStability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Setup, Continuous Solution Context, and Auxiliary-Variable Estimate

This module formalizes the discretization-independent continuous periodic Allen--Cahn PDE data
structures layered by regularity (`ContinuousAllenCahnEstigData`, `ContinuousAllenCahnPredData`,
`ContinuousAllenCahnData`), the proven continuous SAV ODE derivative `RExact_hasDerivWithinAt`,
quadrature and Lipschitz consequences (`quad_potential_error_le`, `quad_ft_error_le`,
`RExact_sub_le`), the mesh-independent initial-energy bound `discreteOrigEnergy_gridSample_zero_le`,
the discrete error functions `ePhiHat`, `ePhi`, `eR`, and the uniform auxiliary-variable
approximation bound Lemma \ref{lem:estig} for `arXiv:2502.04616`.

## Main declarations

- `gridSample`, `time_mem_Icc`, `time_mem_Icc_T`.
- `ContinuousAllenCahnEstigData`, `ContinuousAllenCahnPredData`, `ContinuousAllenCahnData`.
- `ContinuousAllenCahnEstigData.RExact`, `ContinuousAllenCahnEstigData.RExact_hasDerivWithinAt`,
  `ContinuousAllenCahnEstigData.RExact_sub_le`,
  `ContinuousAllenCahnEstigData.quad_potential_error_le`.
- `ContinuousAllenCahnData.quad_ft_error_le`,
  `ContinuousAllenCahnData.discreteOrigEnergy_gridSample_zero_le`.
- `ePhiHat`, `ePhi`, `eR`.
- `estigVarsigma`, `estig_bound` (\label{lem:estig}).

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:313-321, 405-458, 764-776`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators

/-! ### 1. Grid Restriction, Time Membership, and Layered Continuous PDE Data -/

section ContinuousSolution

/-- Restriction of a space-time function $u(t, x, y)$ to the periodic spatial grid
$((i h, j h))$ at time $t$. -/
noncomputable def gridSample (h : ℝ) {M : ℕ} (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) : GridFunc M :=
  fun p ↦ u t ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)

theorem gridSample_def (h : ℝ) {M : ℕ} (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    gridSample (M := M) h u t = fun p ↦ u t ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h) := by rfl

/-- Membership of partition time $t_n$ in $[0, t_N]$ for $n \le N$. -/
theorem time_mem_Icc (P : TemporalPartition) {N n : ℕ} (hn : n ≤ N) :
    P.time n ∈ Set.Icc 0 (P.time N) := by
  refine ⟨P.time_nonneg n, ?_⟩
  rw [TemporalPartition.time_def, TemporalPartition.time_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn)
    fun k hk _ ↦ (P.τ_pos k (Finset.mem_Icc.mp hk).1).le

/-- Membership of partition time $t_n$ in $[0, T]$ when $n \le N$ and $t_N \le T$. -/
theorem time_mem_Icc_T (P : TemporalPartition) {N n : ℕ} {T : ℝ}
    (hn : n ≤ N) (hTN : P.time N ≤ T) :
    P.time n ∈ Set.Icc 0 T :=
  ⟨(time_mem_Icc P hn).1, (time_mem_Icc P hn).2.trans hTN⟩

/-- Minimal continuous data for Lemma \ref{lem:estig} on $[0, T] \times (0, L)^2$:
$W^{1,\infty}_t$ regularity of $\phi$ and spatial $C^2$ regularity of $F(\phi)$ for
periodic trapezoidal quadrature. -/
structure ContinuousAllenCahnEstigData (L T : ℝ) (F f : ℝ → ℝ) (β Kbar : ℝ) where
  /-- Exact phase-field function $\phi(t, x, y)$. -/
  ϕ : ℝ → ℝ × ℝ → ℝ
  /-- Exact first time derivative $\partial_t \phi(t, x, y)$. -/
  ϕt : ℝ → ℝ × ℝ → ℝ
  /-- Temporal derivative bound $M_{t,1}$ on $|\partial_t \phi|$. -/
  M_t1 : ℝ
  /-- Second spatial derivative bound $M_{F,2}$ on $\partial_{xx}(F(\phi))$,
  $\partial_{yy}(F(\phi))$. -/
  M_F2 : ℝ
  /-- Positivity of domain length $L > 0$. -/
  hL : 0 < L
  /-- Nonnegativity of horizon $T \ge 0$. -/
  hT : 0 ≤ T
  /-- Nonnegativity of $\overline{K} \ge 0$. -/
  hKbar : 0 ≤ Kbar
  /-- Maximum bound $|\phi(t, x, y)| \le \beta$ on $[0, T] \times \mathbb{R}^2$. -/
  mbp_bound : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, |ϕ t (x, y)| ≤ β
  /-- Joint spatial continuity of $(x, y) \mapsto \phi(t, x, y)$ on $[0, L]^2$. -/
  cont_space : ∀ t ∈ Set.Icc 0 T, ContinuousOn (ϕ t) (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  /-- Joint spatial continuity of $(x, y) \mapsto \partial_t \phi(t, x, y)$ on $[0, L]^2$. -/
  ϕt_cont_space : ∀ t ∈ Set.Icc 0 T, ContinuousOn (ϕt t) (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  /-- Periodicity of $\phi$ in $x$. -/
  per_x : ∀ t x y : ℝ, ϕ t (x + L, y) = ϕ t (x, y)
  /-- Periodicity of $\phi$ in $y$. -/
  per_y : ∀ t x y : ℝ, ϕ t (x, y + L) = ϕ t (x, y)
  /-- First time derivative relation $\partial_t \phi$ on $[0, T]$. -/
  hasDeriv_t : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕ s (x, y)) (ϕt t (x, y)) t
  /-- Differentiability of $F$ on $[-\beta, \beta]$ with $F' = -f$. -/
  F_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt F (-f z) z
  /-- Continuity of $f$ on $[-\beta, \beta]$. -/
  f_cont : ContinuousOn f (Set.Icc (-β) β)
  /-- Uniform bounds $|F(z)|, |f(z)| \le \overline{K}$ on $[-\beta, \beta]$. -/
  F_f_bounds : ∀ z ∈ Set.Icc (-β) β, |F z| ≤ Kbar ∧ |f z| ≤ Kbar
  /-- Temporal derivative bound $M_{t,1}$. -/
  t1_bound : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, |ϕt t (x, y)| ≤ M_t1
  /-- Quadrature regularity in $x$ for $F(\phi(t, \cdot, \cdot))$ on $[0, L]^2$. -/
  F_comp_c2_x : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ F (ϕ t (s, y))) x ∧
      |iteratedDeriv 2 (fun s ↦ F (ϕ t (s, y))) x| ≤ M_F2
  /-- Quadrature regularity in $y$ for $F(\phi(t, \cdot, \cdot))$ on $[0, L]^2$. -/
  F_comp_c2_y : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ F (ϕ t (x, s))) y ∧
      |iteratedDeriv 2 (fun s ↦ F (ϕ t (x, s))) y| ≤ M_F2

/-- Minimal continuous data for Lemma \ref{lem:estihat} (Appendix \ref{App:B}):
$\phi \in W^{2,\infty}(0, T; L^\infty(\Omega)) \cap L^\infty(0, T; W^{4,\infty}(\Omega))$
solving the periodic Allen--Cahn equation \eqref{Model:tAC} on $[0, T] \times (0, L)^2$. -/
structure ContinuousAllenCahnPredData (L T ε : ℝ) (f f' : ℝ → ℝ) (β Kbar : ℝ) where
  /-- Exact phase-field solution $\phi(t, x, y)$. -/
  ϕ : ℝ → ℝ × ℝ → ℝ
  /-- Exact first time derivative $\partial_t \phi(t, x, y)$. -/
  ϕt : ℝ → ℝ × ℝ → ℝ
  /-- Exact second time derivative $\partial_t^2 \phi(t, x, y)$. -/
  ϕtt : ℝ → ℝ × ℝ → ℝ
  /-- Temporal bound $M_{t,1}$ on $|\partial_t \phi|$. -/
  M_t1 : ℝ
  /-- Temporal bound $M_{t,2}$ on $|\partial_t^2 \phi|$. -/
  M_t2 : ℝ
  /-- Spatial fourth-derivative bound $M_{x,4}$ on $|\partial_x^4 \phi|, |\partial_y^4 \phi|$. -/
  M_x4 : ℝ
  /-- Positivity of domain length $L > 0$. -/
  hL : 0 < L
  /-- Nonnegativity of horizon $T \ge 0$. -/
  hT : 0 ≤ T
  /-- Positivity of $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Nonnegativity of $\overline{K} \ge 0$. -/
  hKbar : 0 ≤ Kbar
  /-- Maximum bound $|\phi(t, x, y)| \le \beta$ on $[0, T] \times \mathbb{R}^2$. -/
  mbp_bound : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, |ϕ t (x, y)| ≤ β
  /-- Periodicity of $\phi$ in $x$. -/
  per_x : ∀ t x y : ℝ, ϕ t (x + L, y) = ϕ t (x, y)
  /-- Periodicity of $\phi$ in $y$. -/
  per_y : ∀ t x y : ℝ, ϕ t (x, y + L) = ϕ t (x, y)
  /-- First time derivative relation $\partial_t \phi$ on $[0, T]$. -/
  hasDeriv_t : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕ s (x, y)) (ϕt t (x, y)) t
  /-- Second time derivative relation $\partial_t^2 \phi$ on $[0, T]$. -/
  hasDeriv_tt : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕt s (x, y)) (ϕtt t (x, y)) t
  /-- Differentiability of $f$ on $[-\beta, \beta]$ with derivative $f'$. -/
  f_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z
  /-- Continuity of $f$ on $[-\beta, \beta]$. -/
  f_cont : ContinuousOn f (Set.Icc (-β) β)
  /-- Uniform bound $|f'(z)| \le \overline{K}$ on $[-\beta, \beta]$. -/
  f_deriv_bound : ∀ z ∈ Set.Icc (-β) β, |f' z| ≤ Kbar
  /-- Spatial $C^4$ regularity in $x$. -/
  contDiff_x : ∀ t y : ℝ, ContDiff ℝ 4 (fun x ↦ ϕ t (x, y))
  /-- Spatial $C^4$ regularity in $y$. -/
  contDiff_y : ∀ t x : ℝ, ContDiff ℝ 4 (fun y ↦ ϕ t (x, y))
  /-- Exact Allen--Cahn PDE \eqref{Model:tAC} at all $t \in [0, T]$, $(x, y) \in \mathbb{R}^2$. -/
  pde : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ,
    ϕt t (x, y) = ε ^ 2 * (iteratedDeriv 2 (fun s ↦ ϕ t (s, y)) x +
      iteratedDeriv 2 (fun s ↦ ϕ t (x, s)) y) + f (ϕ t (x, y))
  /-- Temporal derivative bounds $M_{t,1}, M_{t,2}$. -/
  t12_bounds : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ,
    |ϕt t (x, y)| ≤ M_t1 ∧ |ϕtt t (x, y)| ≤ M_t2
  /-- Spatial fourth-derivative bounds $M_{x,4}$. -/
  x4_bounds : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
    |iteratedDeriv 4 (fun s ↦ ϕ t (s, y)) x| ≤ M_x4 ∧
      |iteratedDeriv 4 (fun s ↦ ϕ t (x, s)) y| ≤ M_x4

/-- Full discretization-independent continuous Allen--Cahn PDE solution data on
$[0, T] \times (0, L)^2$ matching Section 4 and Theorems \ref{thm:Err_Energy}, \ref{thm:ErrR},
and \ref{thm:ErrPhi}:
$\phi \in W^{3,\infty}(0, T; L^\infty) \cap W^{1,\infty}(0, T; W^{2,\infty}) \cap
L^\infty(0, T; W^{4,\infty})$. -/
structure ContinuousAllenCahnData (L T ε : ℝ) (F f f' : ℝ → ℝ) (β Kbar : ℝ) where
  /-- Exact phase-field solution $\phi(t, x, y)$. -/
  ϕ : ℝ → ℝ × ℝ → ℝ
  /-- Exact time derivative $\partial_t \phi(t, x, y)$. -/
  ϕt : ℝ → ℝ × ℝ → ℝ
  /-- Exact second time derivative $\partial_t^2 \phi(t, x, y)$. -/
  ϕtt : ℝ → ℝ × ℝ → ℝ
  /-- Exact third time derivative $\partial_t^3 \phi(t, x, y)$. -/
  ϕttt : ℝ → ℝ × ℝ → ℝ
  /-- Temporal bound $M_{t,1}$ on $|\partial_t \phi|$. -/
  M_t1 : ℝ
  /-- Temporal bound $M_{t,2}$ on $|\partial_t^2 \phi|$. -/
  M_t2 : ℝ
  /-- Temporal bound $M_{t,3}$ on $|\partial_t^3 \phi|$. -/
  M_t3 : ℝ
  /-- Spatial fourth-derivative bound $M_{x,4}$ on $|\partial_x^4 \phi|, |\partial_y^4 \phi|$. -/
  M_x4 : ℝ
  /-- Second-derivative bound $M_{F,2}$ on $\partial_{xx}(F(\phi)), \partial_{yy}(F(\phi))$. -/
  M_F2 : ℝ
  /-- Second-derivative bound $M_{ft,2}$ on
  $\partial_{xx}(f(\phi)\partial_t\phi), \partial_{yy}(f(\phi)\partial_t\phi)$. -/
  M_ft2 : ℝ
  /-- Positivity of domain length $L > 0$. -/
  hL : 0 < L
  /-- Nonnegativity of horizon $T \ge 0$. -/
  hT : 0 ≤ T
  /-- Positivity of $\varepsilon > 0$. -/
  hε : 0 < ε
  /-- Nonnegativity of $\overline{K} \ge 0$. -/
  hKbar : 0 ≤ Kbar
  /-- Maximum bound $|\phi(t, x, y)| \le \beta$ on $[0, T] \times \mathbb{R}^2$. -/
  mbp_bound : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ, |ϕ t (x, y)| ≤ β
  /-- Joint spatial continuity of $(x, y) \mapsto \phi(t, x, y)$ on $[0, L]^2$. -/
  cont_space : ∀ t ∈ Set.Icc 0 T, ContinuousOn (ϕ t) (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  /-- Joint spatial continuity of $(x, y) \mapsto \partial_t \phi(t, x, y)$ on $[0, L]^2$. -/
  ϕt_cont_space : ∀ t ∈ Set.Icc 0 T, ContinuousOn (ϕt t) (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  /-- Periodicity of $\phi$ in $x$. -/
  per_x : ∀ t x y : ℝ, ϕ t (x + L, y) = ϕ t (x, y)
  /-- Periodicity of $\phi$ in $y$. -/
  per_y : ∀ t x y : ℝ, ϕ t (x, y + L) = ϕ t (x, y)
  /-- Periodicity of $\partial_t \phi$ in $x$. -/
  ϕt_per_x : ∀ t x y : ℝ, ϕt t (x + L, y) = ϕt t (x, y)
  /-- Periodicity of $\partial_t \phi$ in $y$. -/
  ϕt_per_y : ∀ t x y : ℝ, ϕt t (x, y + L) = ϕt t (x, y)
  /-- First time derivative relation $\partial_t \phi$ on $[0, T]$. -/
  hasDeriv_t : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕ s (x, y)) (ϕt t (x, y)) t
  /-- Second time derivative relation $\partial_t^2 \phi$ on $[0, T]$. -/
  hasDeriv_tt : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕt s (x, y)) (ϕtt t (x, y)) t
  /-- Third time derivative relation $\partial_t^3 \phi$ on $[0, T]$. -/
  hasDeriv_ttt : ∀ x y : ℝ, ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s ↦ ϕtt s (x, y)) (ϕttt t (x, y)) t
  /-- Differentiability of $F$ on $[-\beta, \beta]$ with $F' = -f$. -/
  F_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt F (-f z) z
  /-- Differentiability of $f$ on $[-\beta, \beta]$ with derivative $f'$. -/
  f_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z
  /-- Continuity of $f$ on $[-\beta, \beta]$. -/
  f_cont : ContinuousOn f (Set.Icc (-β) β)
  /-- Uniform bound $|F(z)|, |f(z)|, |f'(z)| \le \overline{K}$ on $[-\beta, \beta]$
  \eqref{Bound_expf}. -/
  f_bounds : ∀ z ∈ Set.Icc (-β) β, |F z| ≤ Kbar ∧ |f z| ≤ Kbar ∧ |f' z| ≤ Kbar
  /-- Spatial $C^4$ regularity in $x$. -/
  contDiff_x : ∀ t y : ℝ, ContDiff ℝ 4 (fun x ↦ ϕ t (x, y))
  /-- Spatial $C^4$ regularity in $y$. -/
  contDiff_y : ∀ t x : ℝ, ContDiff ℝ 4 (fun y ↦ ϕ t (x, y))
  /-- Exact Allen--Cahn PDE \eqref{Model:tAC} at all $t \in [0, T]$, $(x, y) \in \mathbb{R}^2$. -/
  pde : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ,
    ϕt t (x, y) = ε ^ 2 * (iteratedDeriv 2 (fun s ↦ ϕ t (s, y)) x +
      iteratedDeriv 2 (fun s ↦ ϕ t (x, s)) y) + f (ϕ t (x, y))
  /-- Temporal derivative bounds $M_{t,1}, M_{t,2}, M_{t,3}$. -/
  t_bounds : ∀ t ∈ Set.Icc 0 T, ∀ x y : ℝ,
    |ϕt t (x, y)| ≤ M_t1 ∧ |ϕtt t (x, y)| ≤ M_t2 ∧ |ϕttt t (x, y)| ≤ M_t3
  /-- Spatial fourth-derivative bounds $M_{x,4}$. -/
  x4_bounds : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
    |iteratedDeriv 4 (fun s ↦ ϕ t (s, y)) x| ≤ M_x4 ∧
      |iteratedDeriv 4 (fun s ↦ ϕ t (x, s)) y| ≤ M_x4
  /-- Quadrature regularity in $x$ for $F(\phi(t, \cdot, \cdot))$ on $[0, L]^2$. -/
  F_comp_c2_x : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ F (ϕ t (s, y))) x ∧
      |iteratedDeriv 2 (fun s ↦ F (ϕ t (s, y))) x| ≤ M_F2
  /-- Quadrature regularity in $y$ for $F(\phi(t, \cdot, \cdot))$ on $[0, L]^2$. -/
  F_comp_c2_y : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ F (ϕ t (x, s))) y ∧
      |iteratedDeriv 2 (fun s ↦ F (ϕ t (x, s))) y| ≤ M_F2
  /-- Quadrature regularity in $x$ for
  $f(\phi(t, \cdot, \cdot)) \partial_t \phi(t, \cdot, \cdot)$. -/
  ft_comp_c2_x : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ f (ϕ t (s, y)) * ϕt t (s, y)) x ∧
      |iteratedDeriv 2 (fun s ↦ f (ϕ t (s, y)) * ϕt t (s, y)) x| ≤ M_ft2
  /-- Quadrature regularity in $y$ for
  $f(\phi(t, \cdot, \cdot)) \partial_t \phi(t, \cdot, \cdot)$. -/
  ft_comp_c2_y : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L,
    ContDiffAt ℝ 2 (fun s ↦ f (ϕ t (x, s)) * ϕt t (x, s)) y ∧
      |iteratedDeriv 2 (fun s ↦ f (ϕ t (x, s)) * ϕt t (x, s)) y| ≤ M_ft2

namespace ContinuousAllenCahnEstigData

variable {L T : ℝ} {F f : ℝ → ℝ} {β Kbar : ℝ}

/-- Exact SAV variable $R(t) = E_1[\phi(t)] = \int_0^L \int_0^L F(\phi(t, x, y)) \, dy \, dx$. -/
noncomputable def RExact (D : ContinuousAllenCahnEstigData L T F f β Kbar) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (D.ϕ t (x, y))

theorem RExact_def (D : ContinuousAllenCahnEstigData L T F f β Kbar) (t : ℝ) :
    D.RExact t = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (D.ϕ t (x, y)) := by rfl

theorem M_t1_nonneg (D : ContinuousAllenCahnEstigData L T F f β Kbar) : 0 ≤ D.M_t1 :=
  (abs_nonneg _).trans (D.t1_bound 0 ⟨le_rfl, D.hT⟩ 0 0)

theorem M_F2_nonneg (D : ContinuousAllenCahnEstigData L T F f β Kbar) : 0 ≤ D.M_F2 :=
  (abs_nonneg _).trans
    (D.F_comp_c2_x 0 ⟨le_rfl, D.hT⟩ 0 ⟨le_rfl, D.hL.le⟩ 0 ⟨le_rfl, D.hL.le⟩).2

theorem gridSample_mbp (D : ContinuousAllenCahnEstigData L T F f β Kbar)
    {M : ℕ} [NeZero M] (h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    linftyNorm (gridSample (M := M) h D.ϕ t) ≤ β :=
  linftyNorm_le_iff.mpr fun _p ↦ D.mbp_bound t ht _ _

/-- Quadrature error $|E_{1h}[\phi(t)] - E_1[\phi(t)]| \le \frac{L^2 M_{F,2}}{6} h^2$ proved
directly via `periodic_trapezoidal_2d_error_le`. -/
theorem quad_potential_error_le (D : ContinuousAllenCahnEstigData L T F f β Kbar)
    {M : ℕ} [NeZero M] {h : ℝ} (hh : 0 < h) (hLM : L = (M : ℝ) * h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |discretePotentialEnergy h F (gridSample (M := M) h D.ϕ t) - D.RExact t| ≤
      (L ^ 2 * D.M_F2 / 6) * h ^ 2 := by
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) := fun z hz ↦
    (D.F_deriv z hz).continuousAt.continuousWithinAt
  rw [discretePotentialEnergy_def, RExact_def]
  exact periodic_trapezoidal_2d_error_le hh hLM (fun p ↦ F (D.ϕ t p))
    (hF_cont.comp (D.cont_space t ht) fun p _ ↦ abs_le.mp (D.mbp_bound t ht p.1 p.2))
    (fun y _ ↦ by rw [show (L, y) = (0 + L, y) by simp, D.per_x])
    (fun x _ ↦ by rw [show (x, L) = (x, 0 + L) by simp, D.per_y])
    (fun y hy x hx ↦ (D.F_comp_c2_x t ht y hy x hx).1)
    (fun x hx y hy ↦ (D.F_comp_c2_y t ht x hx y hy).1)
    (fun x hx y hy ↦ (D.F_comp_c2_x t ht y hy x hx).2)
    (fun x hx y hy ↦ (D.F_comp_c2_y t ht x hx y hy).2)

/-- Differentiation under the integral sign for the exact SAV ODE \eqref{sav_1}:
$R'(t) = -\int_0^L \int_0^L f(\phi(t, x, y)) \partial_t \phi(t, x, y) \, dy \, dx$ within $[0, T]$,
proved via dominated convergence along difference quotients. -/
theorem RExact_hasDerivWithinAt (D : ContinuousAllenCahnEstigData L T F f β Kbar)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt D.RExact
      (-(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)))
      (Set.Icc 0 T) t := by
  let μ₁ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 L)
  let μ : MeasureTheory.Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hμ_eq : μ = MeasureTheory.volume.restrict (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) := by
    dsimp [μ, μ₁]
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) := fun z hz ↦
    (D.F_deriv z hz).continuousAt.continuousWithinAt
  have h_int_F : ∀ s ∈ Set.Icc 0 T,
      MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ F (D.ϕ s p)) μ := fun s hs ↦ by
    rw [hμ_eq, ← MeasureTheory.IntegrableOn]
    exact ((hF_cont.comp (D.cont_space s hs) fun p _ ↦
      abs_le.mp (D.mbp_bound s hs p.1 p.2)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_RExact_prod : ∀ s ∈ Set.Icc 0 T,
      D.RExact s = ∫ p : ℝ × ℝ, F (D.ϕ s p) ∂μ := fun s hs ↦ by
    rw [RExact_def, MeasureTheory.integral_prod _ (h_int_F s hs)]
    simp only [intervalIntegral.integral_of_le D.hL.le]; rfl
  have h_ft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f (D.ϕ t p) * D.ϕt t p)
      (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    (D.f_cont.comp (D.cont_space t ht) fun p _ ↦
      abs_le.mp (D.mbp_bound t ht p.1 p.2)).mul (D.ϕt_cont_space t ht)
  have h_int_ft : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ f (D.ϕ t p) * D.ϕt t p) μ := by
    rw [hμ_eq, ← MeasureTheory.IntegrableOn]
    exact (h_ft_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_rhs_prod :
      -(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) =
        ∫ p : ℝ × ℝ, -(f (D.ϕ t p) * D.ϕt t p) ∂μ := by
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_prod _ h_int_ft]
    simp only [intervalIntegral.integral_of_le D.hL.le]; rfl
  rw [hasDerivWithinAt_iff_tendsto_slope, h_rhs_prod]
  let l : Filter ℝ := nhdsWithin t (Set.Icc 0 T \ {t})
  have hl_mem : ∀ᶠ s in l, s ∈ Set.Icc 0 T \ {t} := eventually_mem_nhdsWithin
  have hslope_eq : ∀ᶠ s in l,
      slope D.RExact t s = ∫ p : ℝ × ℝ, slope (fun u ↦ F (D.ϕ u p)) t s ∂μ := by
    refine hl_mem.mono fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := hs.1
    rw [slope_def_field, h_RExact_prod s hs_mem, h_RExact_prod t ht,
      ← MeasureTheory.integral_sub (h_int_F s hs_mem) (h_int_F t ht), div_eq_inv_mul,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [slope_def_field, div_eq_inv_mul]
  refine Filter.Tendsto.congr' (hslope_eq.mono fun _ h ↦ h.symm) ?_
  have hmeas : ∀ᶠ s in l,
      MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ slope (fun u ↦ F (D.ϕ u p)) t s) μ := by
    refine hl_mem.mono fun s hs ↦ ?_
    rw [hμ_eq]
    have hcont_s : ContinuousOn (fun p : ℝ × ℝ ↦ (F (D.ϕ s p) - F (D.ϕ t p)) / (s - t))
        (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) := by
      refine ContinuousOn.div_const ?_ _
      exact ((hF_cont.comp (D.cont_space s hs.1) fun p _ ↦
        abs_le.mp (D.mbp_bound s hs.1 p.1 p.2)).sub
        (hF_cont.comp (D.cont_space t ht) fun p _ ↦
        abs_le.mp (D.mbp_bound t ht p.1 p.2))).mono
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simpa only [slope_def_field] using
      hcont_s.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hbound : ∀ᶠ s in l, ∀ᵐ p ∂μ,
      ‖slope (fun u ↦ F (D.ϕ u p)) t s‖ ≤ Kbar * D.M_t1 := by
    refine hl_mem.mono fun s hs ↦ Filter.Eventually.of_forall fun p ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := hs.1
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    have hmvt : |F (D.ϕ s p) - F (D.ϕ t p)| ≤ (Kbar * D.M_t1) * |s - t| := by
      rcases le_total t s with hle | hle
      · have hres := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := fun u ↦ F (D.ϕ u p)) (f' := fun u ↦ -f (D.ϕ u p) * D.ϕt u p)
          (a := t) (b := s)
          (fun u hu ↦ ((D.F_deriv (D.ϕ u p)
            (abs_le.mp (D.mbp_bound u ⟨ht.1.trans hu.1, hu.2.trans hs_mem.2⟩ p.1 p.2))).comp
            u (D.hasDeriv_t p.1 p.2 u ⟨ht.1.trans hu.1, hu.2.trans hs_mem.2⟩)).hasDerivWithinAt)
          (fun u hu ↦ by
            have hu_mem : u ∈ Set.Icc 0 T := ⟨ht.1.trans hu.1, hu.2.le.trans hs_mem.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_neg]
            exact mul_le_mul (D.F_f_bounds _ (abs_le.mp (D.mbp_bound u hu_mem p.1 p.2))).2
              (D.t1_bound u hu_mem p.1 p.2) (abs_nonneg _) D.hKbar)
          s (Set.right_mem_Icc.mpr hle)
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] using hres
      · have hres := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := fun u ↦ F (D.ϕ u p)) (f' := fun u ↦ -f (D.ϕ u p) * D.ϕt u p)
          (a := s) (b := t)
          (fun u hu ↦ ((D.F_deriv (D.ϕ u p)
            (abs_le.mp (D.mbp_bound u ⟨hs_mem.1.trans hu.1, hu.2.trans ht.2⟩ p.1 p.2))).comp
            u (D.hasDeriv_t p.1 p.2 u ⟨hs_mem.1.trans hu.1, hu.2.trans ht.2⟩)).hasDerivWithinAt)
          (fun u hu ↦ by
            have hu_mem : u ∈ Set.Icc 0 T := ⟨hs_mem.1.trans hu.1, hu.2.le.trans ht.2⟩
            rw [Real.norm_eq_abs, abs_mul, abs_neg]
            exact mul_le_mul (D.F_f_bounds _ (abs_le.mp (D.mbp_bound u hu_mem p.1 p.2))).2
              (D.t1_bound u hu_mem p.1 p.2) (abs_nonneg _) D.hKbar)
          t (Set.right_mem_Icc.mpr hle)
        rw [Real.norm_eq_abs, abs_sub_comm (F (D.ϕ t p))] at hres
        rwa [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [Real.norm_eq_abs, slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
    exact hmvt
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ × ℝ ↦ Kbar * D.M_t1) μ := by
    rw [hμ_eq, ← MeasureTheory.IntegrableOn]
    exact (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have htend : ∀ᵐ p ∂μ,
      Filter.Tendsto (fun s ↦ slope (fun u ↦ F (D.ϕ u p)) t s) l
        (nhds (-(f (D.ϕ t p) * D.ϕt t p))) := Filter.Eventually.of_forall fun p ↦ by
    have hd : HasDerivAt (fun u ↦ F (D.ϕ u p)) (-(f (D.ϕ t p) * D.ϕt t p)) t := by
      simpa only [Function.comp_def, Prod.mk.eta, neg_mul] using
        (D.F_deriv (D.ϕ t p) (abs_le.mp (D.mbp_bound t ht p.1 p.2))).comp t
          (D.hasDeriv_t p.1 p.2 t ht)
    exact hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Kbar * D.M_t1)
    hmeas hbound hbound_int htend

/-- Lipschitz bound $|R(t_2) - R(t_1)| \le L^2 \overline{K} M_{t,1} |t_2 - t_1|$ via the mean
value theorem and `RExact_hasDerivWithinAt`. -/
theorem RExact_sub_le (D : ContinuousAllenCahnEstigData L T F f β Kbar)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    |D.RExact t₂ - D.RExact t₁| ≤ (L ^ 2 * Kbar * D.M_t1) * (t₂ - t₁) := by
  let R' : ℝ → ℝ := fun t ↦ -(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    f (D.ϕ t (x, y)) * D.ϕt t (x, y))
  have hderiv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt D.RExact (R' t) (Set.Icc t₁ t₂) t :=
    fun t ht ↦ (D.RExact_hasDerivWithinAt ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩).mono
      fun u hu ↦ ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
  have hbound : ∀ t ∈ Set.Ico t₁ t₂, ‖R' t‖ ≤ L ^ 2 * Kbar * D.M_t1 := fun t ht ↦ by
    have ht_mem : t ∈ Set.Icc 0 T := ⟨ht₁.1.trans ht.1, ht.2.le.trans ht₂.2⟩
    have hinner : ∀ x ∈ Set.Icc 0 L,
        ‖∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)‖ ≤ L * (Kbar * D.M_t1) := by
      intro x _
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (f := fun y ↦ f (D.ϕ t (x, y)) * D.ϕt t (x, y)) fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (D.F_f_bounds _ (abs_le.mp (D.mbp_bound t ht_mem x y))).2
            (D.t1_bound t ht_mem x y) (abs_nonneg _) D.hKbar
      rw [sub_zero, abs_of_pos D.hL] at hb
      exact hb.trans_eq (by ring)
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun x ↦ ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)) fun x hx ↦ by
        rw [Set.uIoc_of_le D.hL.le] at hx
        exact hinner x (Set.Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos D.hL] at houter
    change |R' t| ≤ L ^ 2 * Kbar * D.M_t1
    dsimp [R']; rw [abs_neg]
    exact houter.trans_eq (by ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound t₂
    (Set.right_mem_Icc.mpr hle)
  simpa only [Real.norm_eq_abs] using hmvt

end ContinuousAllenCahnEstigData

namespace ContinuousAllenCahnPredData

variable {L T ε : ℝ} {f f' : ℝ → ℝ} {β Kbar : ℝ}

theorem M_t1_nonneg (D : ContinuousAllenCahnPredData L T ε f f' β Kbar) : 0 ≤ D.M_t1 :=
  (abs_nonneg _).trans (D.t12_bounds 0 ⟨le_rfl, D.hT⟩ 0 0).1

theorem M_t2_nonneg (D : ContinuousAllenCahnPredData L T ε f f' β Kbar) : 0 ≤ D.M_t2 :=
  (abs_nonneg _).trans (D.t12_bounds 0 ⟨le_rfl, D.hT⟩ 0 0).2

theorem M_x4_nonneg (D : ContinuousAllenCahnPredData L T ε f f' β Kbar) : 0 ≤ D.M_x4 :=
  (abs_nonneg _).trans
    (D.x4_bounds 0 ⟨le_rfl, D.hT⟩ 0 ⟨le_rfl, D.hL.le⟩ 0 ⟨le_rfl, D.hL.le⟩).1

theorem gridSample_mbp (D : ContinuousAllenCahnPredData L T ε f f' β Kbar)
    {M : ℕ} [NeZero M] (h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    linftyNorm (gridSample (M := M) h D.ϕ t) ≤ β :=
  linftyNorm_le_iff.mpr fun _p ↦ D.mbp_bound t ht _ _

end ContinuousAllenCahnPredData

namespace ContinuousAllenCahnData

variable {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}

/-- Projection to minimal data for Lemma \ref{lem:estig}. -/
@[expose] def toEstigData (D : ContinuousAllenCahnData L T ε F f f' β Kbar) :
    ContinuousAllenCahnEstigData L T F f β Kbar where
  ϕ := D.ϕ
  ϕt := D.ϕt
  M_t1 := D.M_t1
  M_F2 := D.M_F2
  hL := D.hL
  hT := D.hT
  hKbar := D.hKbar
  mbp_bound := D.mbp_bound
  cont_space := D.cont_space
  ϕt_cont_space := D.ϕt_cont_space
  per_x := D.per_x
  per_y := D.per_y
  hasDeriv_t := D.hasDeriv_t
  F_deriv := D.F_deriv
  f_cont := D.f_cont
  F_f_bounds := fun z hz ↦ ⟨(D.f_bounds z hz).1, (D.f_bounds z hz).2.1⟩
  t1_bound := fun t ht x y ↦ (D.t_bounds t ht x y).1
  F_comp_c2_x := D.F_comp_c2_x
  F_comp_c2_y := D.F_comp_c2_y

/-- Projection to minimal data for Lemma \ref{lem:estihat}. -/
@[expose] def toPredData (D : ContinuousAllenCahnData L T ε F f f' β Kbar) :
    ContinuousAllenCahnPredData L T ε f f' β Kbar where
  ϕ := D.ϕ
  ϕt := D.ϕt
  ϕtt := D.ϕtt
  M_t1 := D.M_t1
  M_t2 := D.M_t2
  M_x4 := D.M_x4
  hL := D.hL
  hT := D.hT
  hε := D.hε
  hKbar := D.hKbar
  mbp_bound := D.mbp_bound
  per_x := D.per_x
  per_y := D.per_y
  hasDeriv_t := D.hasDeriv_t
  hasDeriv_tt := D.hasDeriv_tt
  f_deriv := D.f_deriv
  f_cont := D.f_cont
  f_deriv_bound := fun z hz ↦ (D.f_bounds z hz).2.2
  contDiff_x := D.contDiff_x
  contDiff_y := D.contDiff_y
  pde := D.pde
  t12_bounds := fun t ht x y ↦ ⟨(D.t_bounds t ht x y).1, (D.t_bounds t ht x y).2.1⟩
  x4_bounds := D.x4_bounds

/-- Exact SAV variable $R(t) = E_1[\phi(t)] = \int_0^L \int_0^L F(\phi(t, x, y)) \, dy \, dx$. -/
@[expose] noncomputable def RExact (D : ContinuousAllenCahnData L T ε F f f' β Kbar) (t : ℝ) :
    ℝ :=
  D.toEstigData.RExact t

theorem RExact_def (D : ContinuousAllenCahnData L T ε F f f' β Kbar) (t : ℝ) :
    D.RExact t = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (D.ϕ t (x, y)) := by rfl

theorem M_t1_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_t1 :=
  (abs_nonneg _).trans (D.t_bounds 0 ⟨le_rfl, D.hT⟩ 0 0).1

theorem M_t2_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_t2 :=
  (abs_nonneg _).trans (D.t_bounds 0 ⟨le_rfl, D.hT⟩ 0 0).2.1

theorem M_t3_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_t3 :=
  (abs_nonneg _).trans (D.t_bounds 0 ⟨le_rfl, D.hT⟩ 0 0).2.2

theorem M_x4_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_x4 :=
  (abs_nonneg _).trans
    (D.x4_bounds 0 ⟨le_rfl, D.hT⟩ 0 ⟨le_rfl, D.hL.le⟩ 0 ⟨le_rfl, D.hL.le⟩).1

theorem M_F2_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_F2 :=
  (abs_nonneg _).trans
    (D.F_comp_c2_x 0 ⟨le_rfl, D.hT⟩ 0 ⟨le_rfl, D.hL.le⟩ 0 ⟨le_rfl, D.hL.le⟩).2

theorem M_ft2_nonneg (D : ContinuousAllenCahnData L T ε F f f' β Kbar) : 0 ≤ D.M_ft2 :=
  (abs_nonneg _).trans
    (D.ft_comp_c2_x 0 ⟨le_rfl, D.hT⟩ 0 ⟨le_rfl, D.hL.le⟩ 0 ⟨le_rfl, D.hL.le⟩).2

theorem gridSample_mbp (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {M : ℕ} [NeZero M] (h : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    linftyNorm (gridSample (M := M) h D.ϕ t) ≤ β :=
  D.toEstigData.gridSample_mbp h ht

theorem quad_potential_error_le (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {M : ℕ} [NeZero M] {h : ℝ} (hh : 0 < h) (hLM : L = (M : ℝ) * h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |discretePotentialEnergy h F (gridSample (M := M) h D.ϕ t) - D.RExact t| ≤
      (L ^ 2 * D.M_F2 / 6) * h ^ 2 :=
  D.toEstigData.quad_potential_error_le hh hLM ht

/-- Quadrature error $|\langle f(\phi(t)), \partial_t \phi(t) \rangle -
\int_0^L \int_0^L f(\phi(t)) \partial_t \phi(t) \, dy \, dx| \le \frac{L^2 M_{ft,2}}{6} h^2$. -/
theorem quad_ft_error_le (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {M : ℕ} [NeZero M] {h : ℝ} (hh : 0 < h) (hLM : L = (M : ℝ) * h)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |discreteInner h (f ∘ gridSample (M := M) h D.ϕ t) (gridSample (M := M) h D.ϕt t) -
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)| ≤
      (L ^ 2 * D.M_ft2 / 6) * h ^ 2 := by
  have hf_cont : ContinuousOn (fun p ↦ f (D.ϕ t p) * D.ϕt t p)
      (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    ((D.f_cont.comp (D.cont_space t ht) fun p _ ↦
      abs_le.mp (D.mbp_bound t ht p.1 p.2)).mul (D.ϕt_cont_space t ht))
  have hinner : discreteInner h (f ∘ gridSample (M := M) h D.ϕ t)
      (gridSample (M := M) h D.ϕt t) =
      discreteInner (M := M) h (fun p ↦ f (D.ϕ t ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)) *
        D.ϕt t ((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)) (fun _ ↦ 1) := by
    simp only [discreteInner_def, gridSample_def, Function.comp_apply, mul_one]
  rw [hinner]
  exact periodic_trapezoidal_2d_error_le hh hLM (fun p ↦ f (D.ϕ t p) * D.ϕt t p) hf_cont
    (fun y _ ↦ by rw [show (L, y) = (0 + L, y) by simp, D.per_x, D.ϕt_per_x])
    (fun x _ ↦ by rw [show (x, L) = (x, 0 + L) by simp, D.per_y, D.ϕt_per_y])
    (fun y hy x hx ↦ (D.ft_comp_c2_x t ht y hy x hx).1)
    (fun x hx y hy ↦ (D.ft_comp_c2_y t ht x hx y hy).1)
    (fun x hx y hy ↦ (D.ft_comp_c2_x t ht y hy x hx).2)
    (fun x hx y hy ↦ (D.ft_comp_c2_y t ht x hx y hy).2)

theorem RExact_hasDerivWithinAt (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt D.RExact
      (-(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f (D.ϕ t (x, y)) * D.ϕt t (x, y)))
      (Set.Icc 0 T) t :=
  D.toEstigData.RExact_hasDerivWithinAt ht

theorem RExact_sub_le (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) :
    |D.RExact t₂ - D.RExact t₁| ≤ (L ^ 2 * Kbar * D.M_t1) * (t₂ - t₁) :=
  D.toEstigData.RExact_sub_le ht₁ ht₂ hle

private lemma periodic_deriv_le_of_second_deriv {f : ℝ → ℝ} {L M : ℝ} (hL : 0 < L)
    (hper : ∀ x : ℝ, f (x + L) = f x) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (hM : ∀ x : ℝ, |deriv (deriv f) x| ≤ M) (x : ℝ) :
    |deriv f x| ≤ L * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdf_per : ∀ t : ℝ, deriv f (t + L) = deriv f t := fun t ↦ by
    have hcomp : HasDerivAt (fun s ↦ f (s + L)) (deriv f (t + L)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hf (t + L)).hasDerivAt.comp t ((hasDerivAt_id t).add_const L)
    have hfn : (fun s ↦ f (s + L)) = f := funext hper
    have horig : HasDerivAt (fun s ↦ f (s + L)) (deriv f t) t := by
      rw [hfn]; exact (hf t).hasDerivAt
    exact hcomp.unique horig
  have hdf_per_sub : ∀ t : ℝ, deriv f (t - L) = deriv f t := fun t ↦ by
    simpa [sub_add_cancel] using (hdf_per (t - L)).symm
  have hshift : ∀ n : ℤ, deriv f (x + n * L) = deriv f x := fun n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hdf_per, ih]
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hdf_per_sub, ih]
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hL hf.continuous.continuousOn
    (by simpa using (hper 0).symm)
  have hbound_Icc : ∀ y ∈ Set.Icc (0 : ℝ) L, |deriv f y| ≤ L * M := fun y hy ↦ by
    have hyc : |y - c| ≤ L := abs_le.mpr ⟨by linarith [hy.1, hc.2], by linarith [hy.2, hc.1]⟩
    have hmvt : |deriv f y - deriv f c| ≤ M * |y - c| := by
      rcases le_total c y with hcy | hcy
      · have hm := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun t _ ↦ (hdf t).hasDerivAt.hasDerivWithinAt)
          (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hM t) y (Set.right_mem_Icc.mpr hcy)
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcy)] using hm
      · have hm := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun t _ ↦ (hdf t).hasDerivAt.hasDerivWithinAt)
          (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hM t) c (Set.right_mem_Icc.mpr hcy)
        rw [Real.norm_eq_abs, abs_sub_comm (deriv f c)] at hm
        rwa [abs_sub_comm y c, abs_of_nonneg (sub_nonneg.mpr hcy)]
    rw [hc0, sub_zero] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hyc hM_nn |>.trans_eq (mul_comm _ _))
  have hmem : x + ((-⌊x / L⌋ : ℤ) : ℝ) * L ∈ Set.Icc (0 : ℝ) L := by
    have h1' : (⌊x / L⌋ : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
    have h2' : x < ((⌊x / L⌋ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
    rw [Int.cast_neg]; exact ⟨by linarith, by linarith⟩
  rw [← hshift (-⌊x / L⌋)]
  exact hbound_Icc _ hmem

private lemma periodic_deriv_le_of_iteratedDeriv4 {g : ℝ → ℝ} {L M₄ : ℝ} (hL : 0 < L)
    (hper : ∀ x : ℝ, g (x + L) = g x) (hc : ContDiff ℝ 4 g)
    (hM₄ : ∀ x ∈ Set.Icc (0 : ℝ) L, |iteratedDeriv 4 g x| ≤ M₄) (x : ℝ) :
    |deriv g x| ≤ L ^ 3 * M₄ := by
  have hper_k : ∀ (k : ℕ) (t : ℝ), iteratedDeriv k g (t + L) = iteratedDeriv k g t := fun k t ↦ by
    rw [← congrFun (iteratedDeriv_comp_add_const k g L) t]
    congr 1; ext s; exact hper s
  have hper_k_sub : ∀ (k : ℕ) (t : ℝ), iteratedDeriv k g (t - L) = iteratedDeriv k g t :=
    fun k t ↦ by simpa [sub_add_cancel] using (hper_k k (t - L)).symm
  have h4_all : ∀ t : ℝ, |iteratedDeriv 4 g t| ≤ M₄ := fun t ↦ by
    have hshift : ∀ n : ℤ, iteratedDeriv 4 g (t + n * L) = iteratedDeriv 4 g t := fun n ↦ by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper_k, ih]
      | pred k ih =>
        rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hper_k_sub, ih]
    have hmem : t + ((-⌊t / L⌋ : ℤ) : ℝ) * L ∈ Set.Icc (0 : ℝ) L := by
      have h1' : (⌊t / L⌋ : ℝ) * L ≤ t := (le_div_iff₀ hL).mp (Int.floor_le (t / L))
      have h2' : t < ((⌊t / L⌋ : ℝ) + 1) * L :=
        (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L))
      rw [Int.cast_neg]; exact ⟨by linarith, by linarith⟩
    rw [← hshift (-⌊t / L⌋)]; exact hM₄ _ hmem
  have hd0 : Differentiable ℝ g := hc.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (iteratedDeriv 1 g) :=
    hc.differentiable_iteratedDeriv 1 (by norm_num)
  have hd2 : Differentiable ℝ (iteratedDeriv 2 g) :=
    hc.differentiable_iteratedDeriv 2 (by norm_num)
  have hd3 : Differentiable ℝ (iteratedDeriv 3 g) :=
    hc.differentiable_iteratedDeriv 3 (by norm_num)
  have h3_le : ∀ t : ℝ, |iteratedDeriv 3 g t| ≤ L * M₄ := fun t ↦ by
    have hd2' : Differentiable ℝ (deriv (iteratedDeriv 2 g)) := by
      simpa only [← iteratedDeriv_succ] using hd3
    have h4' : ∀ s : ℝ, |deriv (deriv (iteratedDeriv 2 g)) s| ≤ M₄ := fun s ↦ by
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      exact h4_all s
    have h := periodic_deriv_le_of_second_deriv hL (hper_k 2) hd2 hd2' h4' t
    simpa only [← iteratedDeriv_succ] using h
  have h2_le : ∀ t : ℝ, |iteratedDeriv 2 g t| ≤ L * (L * M₄) := fun t ↦ by
    have hd1' : Differentiable ℝ (deriv (iteratedDeriv 1 g)) := by
      simpa only [← iteratedDeriv_succ] using hd2
    have h3' : ∀ s : ℝ, |deriv (deriv (iteratedDeriv 1 g)) s| ≤ L * M₄ := fun s ↦ by
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      exact h3_le s
    have h := periodic_deriv_le_of_second_deriv hL (hper_k 1) hd1 hd1' h3' t
    simpa only [← iteratedDeriv_succ] using h
  have h1_le : |deriv g x| ≤ L * (L * (L * M₄)) := by
    have hdf : Differentiable ℝ (deriv g) := by
      simpa only [← iteratedDeriv_one] using hd1
    refine periodic_deriv_le_of_second_deriv hL hper hd0 hdf (fun s ↦ ?_) x
    rw [← iteratedDeriv_one (f := g), ← iteratedDeriv_succ]
    exact h2_le s
  exact h1_le.trans_eq (by ring)

private lemma periodic_fwd_diff_le {M : ℕ} [NeZero M] {h L B : ℝ}
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) {g : ℝ → ℝ}
    (hper : ∀ x : ℝ, g (x + L) = g x) (hg : Differentiable ℝ g)
    (hB : ∀ x : ℝ, |deriv g x| ≤ B) (i : ZMod M) :
    |(g (((i + 1 : ZMod M).val : ℝ) * h) - g ((i.val : ℝ) * h)) / h| ≤ B := by
  have hshift : g (((i + 1 : ZMod M).val : ℝ) * h) = g ((i.val : ℝ) * h + h) := by
    have hadd : (i + 1 : ZMod M).val = (i.val + 1) % M := by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hi_lt : i.val < M := ZMod.val_lt i
    by_cases hi1 : i.val + 1 < M
    · rw [hadd, Nat.mod_eq_of_lt hi1]; congr 1; push_cast; ring
    · have hi_eq : i.val + 1 = M := by omega
      have hi_r : (i.val : ℝ) + 1 = M := by exact_mod_cast hi_eq
      rw [hadd, hi_eq, Nat.mod_self, Nat.cast_zero, zero_mul, ← hper 0, zero_add, hLM]
      congr 1; rw [← hi_r]; ring
  rw [hshift]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := g) (f' := deriv g) (a := (i.val : ℝ) * h) (b := (i.val : ℝ) * h + h)
    (fun t _ ↦ (hg t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hB t)
    ((i.val : ℝ) * h + h) (Set.right_mem_Icc.mpr (by linarith only [hh]))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hmvt

/-- Uniform, mesh-independent upper bound on the discrete initial original energy
$E_h[\phi(0)]$ via Rolle's theorem on the smooth periodic initial state $\phi(0)$:
$E_h[\phi(0)] \le \varepsilon^2 L^2 (L^3 M_{x,4})^2 + L^2 \overline{K}$. -/
theorem discreteOrigEnergy_gridSample_zero_le (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    {M : ℕ} [NeZero M] {h : ℝ} (hh : 0 < h) (hLM : L = (M : ℝ) * h) :
    discreteOrigEnergy M ε h F (gridSample (M := M) h D.ϕ 0) ≤
      ε ^ 2 * L ^ 2 * (L ^ 3 * D.M_x4) ^ 2 + L ^ 2 * Kbar := by
  have hnode : ∀ k : ZMod M, (k.val : ℝ) * h ∈ Set.Icc (0 : ℝ) L := fun k ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
     by rw [hLM]; exact mul_le_mul_of_nonneg_right (Nat.cast_lt.mpr (ZMod.val_lt k)).le hh.le⟩
  have hgx_linfty : linftyNorm (discreteGradX2D M h (gridSample (M := M) h D.ϕ 0)) ≤
      L ^ 3 * D.M_x4 := linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ by
    rw [discreteGradX2D_apply, gridSample_def]
    let g : ℝ → ℝ := fun y ↦ D.ϕ 0 ((i.val : ℝ) * h, y)
    have hB : ∀ y : ℝ, |deriv g y| ≤ L ^ 3 * D.M_x4 := fun y ↦
      periodic_deriv_le_of_iteratedDeriv4 D.hL (fun s ↦ D.per_y 0 _ s) (D.contDiff_y 0 _)
        (fun s hs ↦ (D.x4_bounds 0 ⟨le_rfl, D.hT⟩ _ (hnode i) s hs).2) y
    exact periodic_fwd_diff_le hh hLM (fun s ↦ D.per_y 0 _ s)
      ((D.contDiff_y 0 _).differentiable (by norm_num)) hB j
  have hgy_linfty : linftyNorm (discreteGradY2D M h (gridSample (M := M) h D.ϕ 0)) ≤
      L ^ 3 * D.M_x4 := linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ by
    rw [discreteGradY2D_apply, gridSample_def]
    let g : ℝ → ℝ := fun x ↦ D.ϕ 0 (x, (j.val : ℝ) * h)
    have hB : ∀ x : ℝ, |deriv g x| ≤ L ^ 3 * D.M_x4 := fun x ↦
      periodic_deriv_le_of_iteratedDeriv4 D.hL (fun s ↦ D.per_x 0 s _) (D.contDiff_x 0 _)
        (fun s hs ↦ (D.x4_bounds 0 ⟨le_rfl, D.hT⟩ s hs _ (hnode j)).1) x
    exact periodic_fwd_diff_le hh hLM (fun s ↦ D.per_x 0 s _)
      ((D.contDiff_x 0 _).differentiable (by norm_num)) hB i
  have hl2_sq_bound : ∀ u : GridFunc M, linftyNorm u ≤ L ^ 3 * D.M_x4 →
      discreteInner h u u ≤ L ^ 2 * (L ^ 3 * D.M_x4) ^ 2 := fun u hu ↦ by
    have hl2 : discreteL2Norm h u ≤ L * (L ^ 3 * D.M_x4) := by
      calc discreteL2Norm h u ≤ (M : ℝ) * h * linftyNorm u :=
          discreteL2Norm_le_mul_linftyNorm hh.le u
        _ = L * linftyNorm u := by rw [hLM]
        _ ≤ L * (L ^ 3 * D.M_x4) := mul_le_mul_of_nonneg_left hu D.hL.le
    rw [← discreteL2Norm_sq]
    exact (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hl2 2).trans_eq (by ring)
  have hgrad_inner :
      discreteVecInner h (discreteGrad2D M h (gridSample (M := M) h D.ϕ 0))
          (discreteGrad2D M h (gridSample (M := M) h D.ϕ 0)) ≤
        2 * L ^ 2 * (L ^ 3 * D.M_x4) ^ 2 := by
    rw [discreteVecInner_def, discreteGrad2D_fst, discreteGrad2D_snd]
    have hx := hl2_sq_bound _ hgx_linfty
    have hy := hl2_sq_bound _ hgy_linfty
    linarith only [hx, hy]
  have hpot : discretePotentialEnergy h F (gridSample (M := M) h D.ϕ 0) ≤ L ^ 2 * Kbar := by
    rw [discretePotentialEnergy_apply]
    calc h ^ 2 * ∑ p : ZMod M × ZMod M, F (gridSample (M := M) h D.ϕ 0 p)
        ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, Kbar := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg _)
          exact (le_abs_self _).trans ((D.f_bounds _ (abs_le.mp
            (D.mbp_bound 0 ⟨le_rfl, D.hT⟩ _ _))).1)
      _ = L ^ 2 * Kbar := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
            nsmul_eq_mul, Nat.cast_mul]
          rw [hLM]; ring
  rw [discreteOrigEnergy_def]
  have hm := mul_le_mul_of_nonneg_left hgrad_inner (by positivity : 0 ≤ ε ^ 2 / 2)
  linarith only [hm, hpot]

end ContinuousAllenCahnData

/-- Predictor error function $\hat{e}_\phi^n := \phi(t_n) - \hat{\phi}^n$. -/
noncomputable def ePhiHat (P : TemporalPartition) (h : ℝ) {M : ℕ}
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (n : ℕ) : GridFunc M :=
  gridSample h ϕExact (P.time n) - ϕHat n

theorem ePhiHat_def (P : TemporalPartition) (h : ℝ) {M : ℕ}
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (n : ℕ) :
    ePhiHat P h ϕExact ϕHat n = gridSample h ϕExact (P.time n) - ϕHat n := by rfl

/-- Phase error function $e_\phi^n := \phi(t_n) - \phi^n$. -/
noncomputable def ePhi (P : TemporalPartition) (h : ℝ) {M : ℕ}
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ : ℕ → GridFunc M) (n : ℕ) : GridFunc M :=
  gridSample h ϕExact (P.time n) - ϕ n

theorem ePhi_def (P : TemporalPartition) (h : ℝ) {M : ℕ}
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (ϕ : ℕ → GridFunc M) (n : ℕ) :
    ePhi P h ϕExact ϕ n = gridSample h ϕExact (P.time n) - ϕ n := by rfl

/-- Auxiliary-variable error $e_R^n := R(t_n) - R^n$. -/
noncomputable def eR (P : TemporalPartition) (RExact : ℝ → ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  RExact (P.time n) - R n

theorem eR_def (P : TemporalPartition) (RExact : ℝ → ℝ) (R : ℕ → ℝ) (n : ℕ) :
    eR P RExact R n = RExact (P.time n) - R n := by rfl

end ContinuousSolution

/-! ### 2. Estimate for $V(g_h(\hat{\phi}^n, R^{n-1})) - 1$ (Lemma \ref{lem:estig}) -/

section EstiG

/-- Auxiliary error quantity
$\varsigma_n := \|\hat{e}_\phi^n\| + |e_R^{n-1}| + \tau_n + h^2$ from Lemma \ref{lem:estig}. -/
noncomputable def estigVarsigma (P : TemporalPartition) (h : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  discreteL2Norm h (ePhiHat P h ϕExact ϕHat n) + |eR P RExact R (n - 1)| + P.τ n + h ^ 2

theorem estigVarsigma_def (P : TemporalPartition) (h : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) (n : ℕ) :
    estigVarsigma P h ϕExact RExact ϕHat R n =
      discreteL2Norm h (ePhiHat P h ϕExact ϕHat n) + |eR P RExact R (n - 1)| + P.τ n + h ^ 2 := by
  rfl

theorem estigVarsigma_nonneg (P : TemporalPartition) (h : ℝ) {M : ℕ} [NeZero M]
    (ϕExact : ℝ → ℝ × ℝ → ℝ) (RExact : ℝ → ℝ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ estigVarsigma P h ϕExact RExact ϕHat R n := by
  rw [estigVarsigma_def]
  have h1 := discreteL2Norm_nonneg h (ePhiHat P h ϕExact ϕHat n)
  have h2 := abs_nonneg (eR P RExact R (n - 1))
  have h3 := (P.τ_pos n hn).le
  have h4 := sq_nonneg h
  positivity

private lemma exp_sub_exp_le_of_le {a b U : ℝ} (ha : a ≤ U) (hb : b ≤ U) :
    |Real.exp a - Real.exp b| ≤ Real.exp U * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_sub_comm (Real.exp a) (Real.exp b)]
    by_cases heq : a = b
    · subst heq; simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp (lt_of_le_of_ne hab heq)
        Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
      have hdiff : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
        rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr (lt_of_le_of_ne hab heq)).ne']
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c),
        abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hab heq))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hb)) (by linarith)
  · by_cases heq : b = a
    · subst heq; simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp (lt_of_le_of_ne hba heq)
        Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
      have hdiff : Real.exp a - Real.exp b = Real.exp c * (a - b) := by
        rw [hsl, div_mul_cancel₀ _ (sub_pos.mpr (lt_of_le_of_ne hba heq)).ne']
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c),
        abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hba heq))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans ha)) (by linarith)

/-- **Lemma `lem:estig`**: Assuming (**A1**), $R^k \le \mathcal{M}_R$, and
$\|\hat{\phi}^n\|_\infty \le \beta$, there exists a mesh-independent constant $C > 0$ depending
only on $L$, $V$, $\overline{K}$, $\mathcal{M}_R$, $M_{t,1}$, and $M_{F,2}$ (independent of
$P$, $M$, $N$, $h$, $n$, $\hat{\phi}$, and $R$) such that
$|V(g_h(\hat{\phi}^n, R^{n-1})) - 1| \le C \min(\varsigma_n, \varsigma_n^2)$. -/
theorem estig_bound {L T : ℝ} {F f V : ℝ → ℝ} {β Kbar M_R : ℝ}
    (D : ContinuousAllenCahnEstigData L T F f β Kbar)
    (hV : AuxCutoffA1 V) :
    ∃ C > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      ∀ (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) {n : ℕ}, 1 ≤ n → n ≤ N →
      R (n - 1) ≤ M_R → linftyNorm (ϕHat n) ≤ β →
      |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1| ≤
        C * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
          (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2) := by
  obtain ⟨CV, hCV_pos, hCV⟩ := hV.abs_sub_one_le_min
  let E_lo : ℝ := -(L ^ 2 * Kbar)
  let E_hi : ℝ := L ^ 2 * Kbar
  let R_hi : ℝ := max M_R E_hi
  let c1 : ℝ := Real.exp (-E_lo) * Real.exp R_hi
  let c2 : ℝ := Real.exp R_hi * Real.exp E_hi * Real.exp (-2 * E_lo) * (L * Kbar)
  let c3 : ℝ := Real.exp (-E_lo) * Real.exp E_hi * (L ^ 2 * Kbar * D.M_t1)
  let c4 : ℝ := Real.exp (-E_lo) * Real.exp E_hi * (L ^ 2 * D.M_F2 / 6)
  let C_g : ℝ := max (max c1 c2) (max c3 c4)
  have hC_g_pos : 0 < C_g := by
    have hE_lo_pos : 0 < Real.exp (-E_lo) * Real.exp R_hi :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    exact lt_max_of_lt_left (lt_max_of_lt_left hE_lo_pos)
  refine ⟨CV * max C_g (C_g ^ 2), mul_pos hCV_pos (lt_max_of_lt_left hC_g_pos), ?_⟩
  intro P M N _ h hh hLM hTN ϕHat R n hn1 hnN hRn_le hphiHat_le
  have hE_bound : ∀ v : GridFunc M, linftyNorm v ≤ β →
      E_lo ≤ discretePotentialEnergy h F v ∧ discretePotentialEnergy h F v ≤ E_hi := by
    intro v hv
    have hpt : ∀ p, |F (v p)| ≤ Kbar := fun p ↦
      (D.F_f_bounds _ (abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv))).1
    have hsum_abs : |discretePotentialEnergy h F v| ≤ E_hi := by
      rw [discretePotentialEnergy_apply, abs_mul, abs_of_pos (sq_pos_of_pos hh)]
      calc h ^ 2 * |∑ p : ZMod M × ZMod M, F (v p)|
          ≤ h ^ 2 * ∑ p : ZMod M × ZMod M, |F (v p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)
        _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, Kbar :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (sq_nonneg _)
        _ = E_hi := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
              nsmul_eq_mul, Nat.cast_mul]
            dsimp [E_hi]; rw [hLM]; ring
    exact abs_le.mp hsum_abs
  have ht_n := time_mem_Icc_T P hnN hTN
  have ht_prev := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have hE_hat := hE_bound (ϕHat n) hphiHat_le
  have hE_exact := hE_bound (gridSample h D.ϕ (P.time n)) (D.gridSample_mbp h ht_n)
  have hRExact_bound : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → D.RExact t ≤ E_hi := fun {t} ht ↦ by
    rw [D.RExact_def]
    have hinner : ∀ x ∈ Set.Icc 0 L,
        ‖∫ y in (0 : ℝ)..L, F (D.ϕ t (x, y))‖ ≤ L * Kbar := fun x _ ↦ by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (f := fun y ↦ F (D.ϕ t (x, y))) fun y _ ↦ by
          rw [Real.norm_eq_abs]
          exact (D.F_f_bounds _ (abs_le.mp (D.mbp_bound t ht x y))).1
      rw [sub_zero, abs_of_pos D.hL] at hb
      exact hb.trans_eq (by ring)
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun x ↦ ∫ y in (0 : ℝ)..L, F (D.ϕ t (x, y))) fun x hx ↦ by
        rw [Set.uIoc_of_le D.hL.le] at hx
        exact hinner x (Set.Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos D.hL] at houter
    exact (le_abs_self _).trans (houter.trans_eq (by dsimp [E_hi]; ring))
  have hRExact_le := hRExact_bound ht_prev
  have hRExact_n_le := hRExact_bound ht_n
  let phiN := gridSample (M := M) h D.ϕ (P.time n)
  let g1 := gDiscrete h F (ϕHat n) (R (n - 1))
  let g2 := gDiscrete h F (ϕHat n) (D.RExact (P.time (n - 1)))
  let g3 := gDiscrete h F phiN (D.RExact (P.time (n - 1)))
  let g4 := gDiscrete h F phiN (D.RExact (P.time n))
  have hS1 : |g1 - g2| ≤ C_g * |eR P D.RExact R (n - 1)| := by
    have hdiff : g1 - g2 =
        (Real.exp (R (n - 1)) - Real.exp (D.RExact (P.time (n - 1)))) /
          Real.exp (discretePotentialEnergy h F (ϕHat n)) := by
      simp only [g1, g2, gDiscrete_def]; ring
    rw [hdiff, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    have hle1 : Real.exp (-discretePotentialEnergy h F (ϕHat n)) ≤ Real.exp (-E_lo) :=
      Real.exp_le_exp.mpr (neg_le_neg hE_hat.1)
    have hle2 := exp_sub_exp_le_of_le (hRn_le.trans (le_max_left _ _))
      (hRExact_le.trans (le_max_right _ _))
    rw [abs_sub_comm (R (n - 1)) _] at hle2
    calc |Real.exp (R (n - 1)) - Real.exp (D.RExact (P.time (n - 1)))| *
            Real.exp (-discretePotentialEnergy h F (ϕHat n))
        ≤ (Real.exp R_hi * |eR P D.RExact R (n - 1)|) * Real.exp (-E_lo) :=
          mul_le_mul hle2 hle1 (Real.exp_pos _).le (by positivity)
      _ = c1 * |eR P D.RExact R (n - 1)| := by dsimp [c1, eR]; ring
      _ ≤ C_g * |eR P D.RExact R (n - 1)| :=
          mul_le_mul_of_nonneg_right ((le_max_left c1 c2).trans (le_max_left _ _)) (abs_nonneg _)
  have hS2 : |g2 - g3| ≤ C_g * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) := by
    have hdiff : g2 - g3 =
        Real.exp (D.RExact (P.time (n - 1))) *
          (Real.exp (discretePotentialEnergy h F phiN) -
            Real.exp (discretePotentialEnergy h F (ϕHat n))) /
          (Real.exp (discretePotentialEnergy h F (ϕHat n)) *
            Real.exp (discretePotentialEnergy h F phiN)) := by
      simp only [g2, g3, gDiscrete_def]
      field_simp [(Real.exp_pos _).ne']
    rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hden : Real.exp (2 * E_lo) ≤
        Real.exp (discretePotentialEnergy h F (ϕHat n)) *
          Real.exp (discretePotentialEnergy h F phiN) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hE_hat.1, hE_exact.1])
    have hnum1 : Real.exp (D.RExact (P.time (n - 1))) ≤ Real.exp R_hi :=
      Real.exp_le_exp.mpr (hRExact_le.trans (le_max_right _ _))
    have hnum2 := exp_sub_exp_le_of_le hE_exact.2 hE_hat.2
    have hF_diff : ∀ p, |F (phiN p) - F (ϕHat n p)| ≤ Kbar * |ePhiHat P h D.ϕ ϕHat n p| := by
      intro p
      have hp1 : phiN p ∈ Set.Icc (-β) β :=
        abs_le.mp ((abs_apply_le_linftyNorm phiN p).trans (D.gridSample_mbp h ht_n))
      have hp2 : ϕHat n p ∈ Set.Icc (-β) β :=
        abs_le.mp ((abs_apply_le_linftyNorm (ϕHat n) p).trans hphiHat_le)
      have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
          |F b - F a| ≤ Kbar * |b - a| := by
        intro a b ha hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (fun z ↦ -f z) hlt
            (ContinuousOn.mono (fun z hz ↦ (D.F_deriv z hz).continuousAt.continuousWithinAt)
              (Set.Icc_subset_Icc ha.1 hb.2))
            (fun z hz ↦ D.F_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩)
          have hFc : |-(f c)| ≤ Kbar := by
            rw [abs_neg]
            exact (D.F_f_bounds c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩).2
          rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hFc
          rwa [abs_of_pos (sub_pos.mpr hlt)]
      rcases le_total (ϕHat n p) (phiN p) with hle | hle
      · simpa only [ePhiHat_def, Pi.sub_apply] using hmvt _ _ hp2 hp1 hle
      · rw [abs_sub_comm (F (phiN p))]
        simpa only [ePhiHat_def, Pi.sub_apply, abs_sub_comm (ϕHat n p)] using hmvt _ _ hp1 hp2 hle
    have hE_cs : |discretePotentialEnergy h F phiN - discretePotentialEnergy h F (ϕHat n)| ≤
        L * Kbar * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) := by
      have hdiffE :
          discretePotentialEnergy h F phiN - discretePotentialEnergy h F (ϕHat n) =
            discreteInner h (fun p ↦ F (phiN p) - F (ϕHat n p)) (fun _ ↦ 1) := by
        simp only [discretePotentialEnergy_def, discreteInner_def, mul_one,
          Finset.sum_sub_distrib, mul_sub]
        rfl
      rw [hdiffE]
      have hcs := abs_discreteInner_le h (fun p ↦ F (phiN p) - F (ϕHat n p)) (fun _ ↦ 1)
      have hnorm1 : discreteL2Norm h (fun _ : ZMod M × ZMod M ↦ (1 : ℝ)) = L := by
        rw [discreteL2Norm_def, discreteInner_def]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
          nsmul_eq_mul, Nat.cast_mul]
        rw [show h ^ 2 * ((M : ℝ) * (M : ℝ)) = L ^ 2 by rw [hLM]; ring,
          Real.sqrt_sq D.hL.le]
      have hnorm_diff : discreteL2Norm h (fun p ↦ F (phiN p) - F (ϕHat n p)) ≤
          Kbar * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) := by
        rw [discreteL2Norm_def, discreteL2Norm_def]
        have hsqrt_k : Real.sqrt (Kbar ^ 2 *
            discreteInner h (ePhiHat P h D.ϕ ϕHat n) (ePhiHat P h D.ϕ ϕHat n)) =
            Kbar * Real.sqrt
              (discreteInner h (ePhiHat P h D.ϕ ϕHat n) (ePhiHat P h D.ϕ ϕHat n)) := by
          rw [Real.sqrt_mul (sq_nonneg Kbar), Real.sqrt_sq D.hKbar]
        rw [← hsqrt_k]
        refine Real.sqrt_le_sqrt ?_
        rw [discreteInner_def, discreteInner_def]
        have hsum_le :
            ∑ p : ZMod M × ZMod M, (F (phiN p) - F (ϕHat n p)) * (F (phiN p) - F (ϕHat n p)) ≤
              ∑ p : ZMod M × ZMod M,
                (Kbar ^ 2) * (ePhiHat P h D.ϕ ϕHat n p * ePhiHat P h D.ϕ ϕHat n p) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← sq, ← sq_abs (F (phiN p) - F (ϕHat n p)), ← sq,
            ← sq_abs (ePhiHat P h D.ϕ ϕHat n p)]
          calc |F (phiN p) - F (ϕHat n p)| ^ 2
              ≤ (Kbar * |ePhiHat P h D.ϕ ϕHat n p|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hF_diff p) 2
            _ = Kbar ^ 2 * |ePhiHat P h D.ϕ ϕHat n p| ^ 2 := by ring
        calc h ^ 2 * ∑ p, (F (phiN p) - F (ϕHat n p)) * (F (phiN p) - F (ϕHat n p))
            ≤ h ^ 2 * ∑ p, Kbar ^ 2 * (ePhiHat P h D.ϕ ϕHat n p * ePhiHat P h D.ϕ ϕHat n p) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
          _ = Kbar ^ 2 * (h ^ 2 * ∑ p, ePhiHat P h D.ϕ ϕHat n p * ePhiHat P h D.ϕ ϕHat n p) := by
              rw [← Finset.mul_sum]; ring
      rw [hnorm1] at hcs
      exact hcs.trans ((mul_le_mul_of_nonneg_right hnorm_diff D.hL.le).trans_eq (by ring))
    have hle_exp : (Real.exp (discretePotentialEnergy h F (ϕHat n)) *
        Real.exp (discretePotentialEnergy h F phiN))⁻¹ ≤ Real.exp (-2 * E_lo) := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
        show (-2 * E_lo : ℝ) = -(2 * E_lo) by ring, Real.exp_neg]
      calc (1 : ℝ) = (Real.exp (2 * E_lo))⁻¹ * Real.exp (2 * E_lo) :=
            (inv_mul_cancel₀ (Real.exp_pos _).ne').symm
        _ ≤ (Real.exp (2 * E_lo))⁻¹ *
              (Real.exp (discretePotentialEnergy h F (ϕHat n)) *
                Real.exp (discretePotentialEnergy h F phiN)) :=
            mul_le_mul_of_nonneg_left hden (inv_nonneg.mpr (Real.exp_pos _).le)
    have hE_cs_nn : 0 ≤ L * Kbar * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) :=
      mul_nonneg (mul_nonneg D.hL.le D.hKbar) (discreteL2Norm_nonneg _ _)
    rw [div_eq_mul_inv]
    calc Real.exp (D.RExact (P.time (n - 1))) *
            |Real.exp (discretePotentialEnergy h F phiN) -
              Real.exp (discretePotentialEnergy h F (ϕHat n))| *
            (Real.exp (discretePotentialEnergy h F (ϕHat n)) *
              Real.exp (discretePotentialEnergy h F phiN))⁻¹
        ≤ Real.exp R_hi *
            (Real.exp E_hi * (L * Kbar * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n))) *
            Real.exp (-2 * E_lo) :=
          mul_le_mul (mul_le_mul hnum1 (hnum2.trans (mul_le_mul_of_nonneg_left hE_cs
            (Real.exp_pos _).le)) (abs_nonneg _) (Real.exp_pos _).le) hle_exp
            (inv_nonneg.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hE_cs_nn))
      _ = c2 * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) := by dsimp [c2]; ring
      _ ≤ C_g * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) :=
          mul_le_mul_of_nonneg_right ((le_max_right c1 c2).trans (le_max_left _ _))
            (discreteL2Norm_nonneg _ _)
  have hS3 : |g3 - g4| ≤ C_g * P.τ n := by
    have hdiff : g3 - g4 =
        (Real.exp (D.RExact (P.time (n - 1))) - Real.exp (D.RExact (P.time n))) /
          Real.exp (discretePotentialEnergy h F phiN) := by
      simp only [g3, g4, gDiscrete_def]; ring
    rw [hdiff, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    have hle1 : Real.exp (-discretePotentialEnergy h F phiN) ≤ Real.exp (-E_lo) :=
      Real.exp_le_exp.mpr (neg_le_neg hE_exact.1)
    have hle2 := exp_sub_exp_le_of_le hRExact_le hRExact_n_le
    have hsn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    have ht_diff : P.time n - P.time (n - 1) = P.τ n := by
      calc P.time n - P.time (n - 1) = P.time ((n - 1) + 1) - P.time (n - 1) := by rw [hsn]
        _ = P.τ ((n - 1) + 1) := by rw [P.time_succ, add_sub_cancel_left]
        _ = P.τ n := by rw [hsn]
    have hRdiff := D.RExact_sub_le ht_prev ht_n (by
      have hp := (P.τ_pos n hn1).le; rw [← ht_diff] at hp; linarith)
    rw [ht_diff] at hRdiff
    rw [abs_sub_comm (D.RExact (P.time (n - 1)))] at hle2
    have hR_nn : 0 ≤ L ^ 2 * Kbar * D.M_t1 * P.τ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) D.hKbar) D.M_t1_nonneg)
        (P.τ_pos n hn1).le
    calc |Real.exp (D.RExact (P.time (n - 1))) - Real.exp (D.RExact (P.time n))| *
            Real.exp (-discretePotentialEnergy h F phiN)
        ≤ (Real.exp E_hi * (L ^ 2 * Kbar * D.M_t1 * P.τ n)) * Real.exp (-E_lo) :=
          mul_le_mul (hle2.trans (mul_le_mul_of_nonneg_left hRdiff (Real.exp_pos _).le)) hle1
            (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hR_nn)
      _ = c3 * P.τ n := by dsimp [c3]; ring
      _ ≤ C_g * P.τ n :=
          mul_le_mul_of_nonneg_right ((le_max_left c3 c4).trans (le_max_right _ _))
            (P.τ_pos n hn1).le
  have hS4 : |g4 - 1| ≤ C_g * h ^ 2 := by
    have hdiff : g4 - 1 =
        (Real.exp (D.RExact (P.time n)) - Real.exp (discretePotentialEnergy h F phiN)) /
          Real.exp (discretePotentialEnergy h F phiN) := by
      simp only [g4, gDiscrete_def]
      field_simp [(Real.exp_pos _).ne']
    rw [hdiff, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    have hle1 : Real.exp (-discretePotentialEnergy h F phiN) ≤ Real.exp (-E_lo) :=
      Real.exp_le_exp.mpr (neg_le_neg hE_exact.1)
    have hle2 := exp_sub_exp_le_of_le hRExact_n_le hE_exact.2
    have hq := D.quad_potential_error_le hh hLM ht_n
    rw [abs_sub_comm] at hq
    have hq_nn : 0 ≤ (L ^ 2 * D.M_F2 / 6) * h ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) D.M_F2_nonneg) (by norm_num))
        (sq_nonneg h)
    calc |Real.exp (D.RExact (P.time n)) - Real.exp (discretePotentialEnergy h F phiN)| *
            Real.exp (-discretePotentialEnergy h F phiN)
        ≤ (Real.exp E_hi * ((L ^ 2 * D.M_F2 / 6) * h ^ 2)) * Real.exp (-E_lo) :=
          mul_le_mul (hle2.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)) hle1
            (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hq_nn)
      _ = c4 * h ^ 2 := by dsimp [c4]; ring
      _ ≤ C_g * h ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_max_right c3 c4).trans (le_max_right _ _)) (sq_nonneg h)
  have hg_sub : |g1 - 1| ≤ C_g * estigVarsigma P h D.ϕ D.RExact ϕHat R n := by
    have htri : |g1 - 1| ≤ |g1 - g2| + |g2 - g3| + |g3 - g4| + |g4 - 1| := by
      calc |g1 - 1| = |(g1 - g2) + (g2 - g3) + (g3 - g4) + (g4 - 1)| := by ring_nf
        _ ≤ |(g1 - g2) + (g2 - g3) + (g3 - g4)| + |g4 - 1| := abs_add_le _ _
        _ ≤ (|(g1 - g2) + (g2 - g3)| + |g3 - g4|) + |g4 - 1| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |g1 - g2| + |g2 - g3| + |g3 - g4| + |g4 - 1| := by
            linarith [abs_add_le (g1 - g2) (g2 - g3)]
    have hsum :
        C_g * |eR P D.RExact R (n - 1)| + C_g * discreteL2Norm h (ePhiHat P h D.ϕ ϕHat n) +
            C_g * P.τ n + C_g * h ^ 2 =
          C_g * estigVarsigma P h D.ϕ D.RExact ϕHat R n := by
      rw [estigVarsigma_def]; ring
    linarith
  have hς_nn := estigVarsigma_nonneg P h D.ϕ D.RExact ϕHat R hn1
  have hmin : min |g1 - 1| (|g1 - 1| ^ 2) ≤
      max C_g (C_g ^ 2) * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
        (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2) := by
    rw [mul_min_of_nonneg _ _ (le_max_of_le_left hC_g_pos.le)]
    refine min_le_min (hg_sub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hς_nn)) ?_
    have hsq : |g1 - 1| ^ 2 ≤ C_g ^ 2 * estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 := by
      calc |g1 - 1| ^ 2 ≤ (C_g * estigVarsigma P h D.ϕ D.RExact ϕHat R n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hg_sub 2
        _ = C_g ^ 2 * estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2 := by ring
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  calc |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1|
      ≤ CV * min |g1 - 1| (|g1 - 1| ^ 2) := hCV g1
    _ ≤ CV * (max C_g (C_g ^ 2) * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
          (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2)) :=
        mul_le_mul_of_nonneg_left hmin hCV_pos.le
    _ = (CV * max C_g (C_g ^ 2)) * min (estigVarsigma P h D.ϕ D.RExact ϕHat R n)
          (estigVarsigma P h D.ϕ D.RExact ϕHat R n ^ 2) := by ring

end EstiG

end Papers.arxiv_2502_04616
