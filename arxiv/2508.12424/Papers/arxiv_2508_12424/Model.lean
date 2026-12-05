module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Analysis.Convex.StdSimplex

import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Generalized Delayed Quasispecies Model and Core Simplex Invariance

Formalization of the model formulation and core forward simplex invariance in Section 2
(`\label{sec:model}`) of Nolbert Morales and Edward A. Turner, *Generalized Quasispecies Model with
Time Delays and Periodic Fluctuations in Replication* (`arXiv:2508.12424v1`):

1. Using Mathlib's canonical standard probability simplex
   $\Sigma_{n+1} = \mathrm{range}(t \mapsto t.\mathrm{weights})$ for
   `Convexity.StdSimplex ℝ (Fin (n + 1))` (`\label{eq:CP}`) and time-dependent row-stochastic
   mutation matrices $Q : \mathbb{R} \to \mathrm{Matrix}\,(\mathrm{Fin}\,(n+1))\,
   (\mathrm{Fin}\,(n+1))\,\mathbb{R}$ in `Matrix.rowStochastic ℝ (Fin (n + 1))`, we define the
   delayed nonlinear outflow $\Phi_{n+1}$ (`outflowPhi`), the generalized delayed quasispecies
   vector field (`quasispeciesRhs`), and solution predicates on subsets and on $\mathbb{R}$
   (`IsQuasispeciesSolOn`, `IsQuasispeciesSol`, `\label{eq:SistPrincipal}`).
2. Total-mass conservation (`sum_quasispeciesRhs_eq`, `sum_eq_one_on_of_isQuasispeciesSolOn`,
   `sum_eq_one_on_Ici_of_isQuasispeciesSolOn`) and forward invariance of $\Sigma_{n+1}$ under
   nonnegativity (`stdSimplex_invariant_of_nonneg`), `[0, 1]`-clamping
   (`stdSimplex_invariant_projIcc`), and a priori `[0, 1]` coordinate bounds
   (`stdSimplex_invariant_of_mem_Icc`, `\label{vari_inva}`).

## Main declarations

- `Papers.arxiv_2508_12424.outflowPhi`, `Papers.arxiv_2508_12424.outflowPhi_def`,
  `Papers.arxiv_2508_12424.outflowPhi_apply`
- `Papers.arxiv_2508_12424.quasispeciesRhs`, `Papers.arxiv_2508_12424.quasispeciesRhs_def`,
  `Papers.arxiv_2508_12424.quasispeciesRhs_apply`
- `Papers.arxiv_2508_12424.IsQuasispeciesSolOn`,
  `Papers.arxiv_2508_12424.isQuasispeciesSolOn_def`,
  `Papers.arxiv_2508_12424.isQuasispeciesSolOn_iff`
- `Papers.arxiv_2508_12424.IsQuasispeciesSol`, `Papers.arxiv_2508_12424.isQuasispeciesSol_def`,
  `Papers.arxiv_2508_12424.isQuasispeciesSol_iff`,
  `Papers.arxiv_2508_12424.IsQuasispeciesSol.on`,
  `Papers.arxiv_2508_12424.IsQuasispeciesSolOn.mono`,
  `Papers.arxiv_2508_12424.IsQuasispeciesSolOn.continuousOn`
- `Papers.arxiv_2508_12424.sum_quasispeciesRhs_eq`
- `Papers.arxiv_2508_12424.sum_eq_one_on_of_isQuasispeciesSolOn`,
  `Papers.arxiv_2508_12424.sum_eq_one_on_Ici_of_isQuasispeciesSolOn`
- `Papers.arxiv_2508_12424.stdSimplex_invariant_of_nonneg`,
  `Papers.arxiv_2508_12424.stdSimplex_invariant_projIcc`,
  `Papers.arxiv_2508_12424.stdSimplex_invariant_of_mem_Icc`

## Source correspondence

- `main.tex` (`arXiv:2508.12424v1`), Section `\label{sec:model}`:
  - `\label{eq:CP}`: canonical standard simplex
    `Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights`.
  - `\label{eq:SistPrincipal}`: `Papers.arxiv_2508_12424.outflowPhi`,
    `Papers.arxiv_2508_12424.quasispeciesRhs`, `Papers.arxiv_2508_12424.IsQuasispeciesSolOn`,
    `Papers.arxiv_2508_12424.IsQuasispeciesSol`.
  - `\label{vari_inva}`: `Papers.arxiv_2508_12424.sum_eq_one_on_of_isQuasispeciesSolOn`,
    `Papers.arxiv_2508_12424.sum_eq_one_on_Ici_of_isQuasispeciesSolOn`,
    `Papers.arxiv_2508_12424.stdSimplex_invariant_of_nonneg`,
    `Papers.arxiv_2508_12424.stdSimplex_invariant_projIcc`,
    `Papers.arxiv_2508_12424.stdSimplex_invariant_of_mem_Icc`.

## Formalization notes

- In `arXiv:2508.12424v1`, the proof of Proposition `\label{vari_inva}` applies the method of steps
  on intervals `[t₀ + k * γ_n, t₀ + (k + 1) * γ_n]` with `γ_n = max τ_j` to solve the linear
  total-mass ODE `z'(t) = (1 - z(t)) * Φ_{n+1}(x)(t)`. When some delay `τ_k` is strictly smaller
  than `γ_n` or vanishes, `t - τ_k(t)` may exceed `t₀` before `t` reaches `t₀ + γ_n`, so the
  fixed-step reduction does not apply directly across `[t₀, t₀ + γ_n]`. Using an integrating factor
  (`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`), total-mass preservation
  `sum_eq_one_on_Ici_of_isQuasispeciesSolOn` holds unconditionally without stepping on `τ_j`.
- Likewise, Proposition `\label{vari_inva}` assumes only `φ(t₀) ∈ Σ_{n+1}` without constraining the
  initial history `φ` on `[t₀ - γ_n, t₀)` or extending `ψ` outside `[0, 1]`. Nonnegativity of `ψ`
  on `ℝ` (`stdSimplex_invariant_of_nonneg`) or clamping `ψ ∈ C([0, 1], [0, 1])` via `Set.projIcc`
  (`stdSimplex_invariant_projIcc`) yields forward invariance of `Σ_{n+1}` directly.
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Outflow `Φ_{n+1}`, delayed quasispecies RHS, and solution predicates -/

/-- The total delayed replication outflow
`Φ_{n+1}(x)(t) = ∑ j, f j t * ψ (x j (t - τ j t))`. -/
@[expose] def outflowPhi (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, f j t * ψ (x j (t - τ j t))

/-- Definitional unfolding of `Papers.arxiv_2508_12424.outflowPhi`. -/
theorem outflowPhi_def (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    outflowPhi n f τ ψ x = fun t ↦ ∑ j, f j t * ψ (x j (t - τ j t)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_12424.outflowPhi`. -/
@[simp, grind =]
theorem outflowPhi_apply (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    outflowPhi n f τ ψ x t = ∑ j, f j t * ψ (x j (t - τ j t)) := rfl

/-- The right-hand side of the generalized delayed quasispecies system for species `i` at time `t`:
`∑ j, f j t * Q t j i * ψ (x j (t - τ j t)) - x i t * outflowPhi n f τ ψ x t`. -/
@[expose] def quasispeciesRhs (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j, f j t * Q t j i * ψ (x j (t - τ j t)) - x i t * outflowPhi n f τ ψ x t

/-- Definitional unfolding of `Papers.arxiv_2508_12424.quasispeciesRhs`. -/
theorem quasispeciesRhs_def (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    quasispeciesRhs n f τ Q ψ x = fun t i ↦
      ∑ j, f j t * Q t j i * ψ (x j (t - τ j t)) - x i t * outflowPhi n f τ ψ x t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_12424.quasispeciesRhs`. -/
@[simp, grind =]
theorem quasispeciesRhs_apply (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) (i : Fin (n + 1)) :
    quasispeciesRhs n f τ Q ψ x t i =
      ∑ j, f j t * Q t j i * ψ (x j (t - τ j t)) - x i t * outflowPhi n f τ ψ x t := rfl

/-- A curve `x : Fin (n + 1) → ℝ → ℝ` is a solution of the generalized delayed quasispecies
system within `S ⊆ ℝ` if each coordinate satisfies `HasDerivWithinAt` with derivative
`quasispeciesRhs` at every `t ∈ S`. -/
@[expose] def IsQuasispeciesSolOn (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i, HasDerivWithinAt (x i) (quasispeciesRhs n f τ Q ψ x t i) S t

/-- Definitional unfolding of `Papers.arxiv_2508_12424.IsQuasispeciesSolOn`. -/
theorem isQuasispeciesSolOn_def (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsQuasispeciesSolOn n f τ Q ψ x = fun S ↦
      ∀ t ∈ S, ∀ i, HasDerivWithinAt (x i) (quasispeciesRhs n f τ Q ψ x t i) S t := rfl

/-- Definitional characterization of `Papers.arxiv_2508_12424.IsQuasispeciesSolOn`. -/
@[simp, grind =]
theorem isQuasispeciesSolOn_iff (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) (S : Set ℝ) :
    IsQuasispeciesSolOn n f τ Q ψ x S ↔
      ∀ t ∈ S, ∀ i, HasDerivWithinAt (x i) (quasispeciesRhs n f τ Q ψ x t i) S t := Iff.rfl

/-- A curve `x : Fin (n + 1) → ℝ → ℝ` is a global solution of the generalized delayed quasispecies
system on `ℝ` if each coordinate satisfies `HasDerivAt` with derivative `quasispeciesRhs` at every
`t : ℝ`. -/
@[expose] def IsQuasispeciesSol (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i, HasDerivAt (x i) (quasispeciesRhs n f τ Q ψ x t i) t

/-- Definitional unfolding of `Papers.arxiv_2508_12424.IsQuasispeciesSol`. -/
theorem isQuasispeciesSol_def (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsQuasispeciesSol n f τ Q ψ x =
      ∀ t : ℝ, ∀ i, HasDerivAt (x i) (quasispeciesRhs n f τ Q ψ x t i) t := rfl

/-- Definitional characterization of `Papers.arxiv_2508_12424.IsQuasispeciesSol`. -/
@[simp, grind =]
theorem isQuasispeciesSol_iff (n : ℕ) (f τ : Fin (n + 1) → ℝ → ℝ)
    (Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ψ : ℝ → ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsQuasispeciesSol n f τ Q ψ x ↔
      ∀ t : ℝ, ∀ i, HasDerivAt (x i) (quasispeciesRhs n f τ Q ψ x t i) t := Iff.rfl

/-- Restrict a global solution of the delayed quasispecies system to any subset `S ⊆ ℝ`. -/
theorem IsQuasispeciesSol.on {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ}
    (hx : IsQuasispeciesSol n f τ Q ψ x) (S : Set ℝ) :
    IsQuasispeciesSolOn n f τ Q ψ x S :=
  fun t _ i ↦ (hx t i).hasDerivWithinAt

/-- Restrict a solution on `T` to any subset `S ⊆ T`. -/
theorem IsQuasispeciesSolOn.mono {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ}
    {S T : Set ℝ} (hx : IsQuasispeciesSolOn n f τ Q ψ x T) (hST : S ⊆ T) :
    IsQuasispeciesSolOn n f τ Q ψ x S :=
  fun t ht i ↦ (hx t (hST ht) i).mono hST

/-- Each coordinate of a solution on `S` is continuous on `S`. -/
theorem IsQuasispeciesSolOn.continuousOn {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ}
    {S : Set ℝ} (hx : IsQuasispeciesSolOn n f τ Q ψ x S) (i : Fin (n + 1)) :
    ContinuousOn (x i) S :=
  fun t ht ↦ (hx t ht i).continuousWithinAt

/-- Under row-stochastic mutation `Q`, summing `quasispeciesRhs` over all species `i` yields
`(1 - ∑ i, x i t) * outflowPhi n f τ ψ x t`. -/
theorem sum_quasispeciesRhs_eq {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (t : ℝ) :
    ∑ i, quasispeciesRhs n f τ Q ψ x t i =
      (1 - ∑ i, x i t) * outflowPhi n f τ ψ x t := by
  simp only [quasispeciesRhs_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hswap : ∑ i, ∑ j, f j t * Q t j i * ψ (x j (t - τ j t)) =
      outflowPhi n f τ ψ x t := by
    rw [Finset.sum_comm, outflowPhi_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i, f j t * Q t j i * ψ (x j (t - τ j t))
        = f j t * (∑ i, Q t j i) * ψ (x j (t - τ j t)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = f j t * ψ (x j (t - τ j t)) := by
          rw [Matrix.sum_row_of_mem_rowStochastic (hQ t) j, mul_one]
  rw [hswap]
  ring

/-! ### 2. Total-mass conservation and core forward simplex invariance -/

/-- Total-mass preservation on an order-connected set `J ⊆ ℝ`: if `Q` is row-stochastic,
`outflowPhi` is continuous on `J`, and `∑ i, x i t₀ = 1` at some `t₀ ∈ J`, then `∑ i, x i t = 1`
for all `t ∈ J`. -/
theorem sum_eq_one_on_of_isQuasispeciesSolOn {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {J : Set ℝ} (hJc : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hphi : ContinuousOn (outflowPhi n f τ ψ x) J)
    (hx : IsQuasispeciesSolOn n f τ Q ψ x J) (hsum₀ : ∑ i, x i t₀ = 1) :
    ∀ t ∈ J, ∑ i, x i t = 1 := by
  intro t ht
  let P : ℝ → ℝ := fun s ↦ 1 - ∑ i, x i s
  have hP_deriv : ∀ u ∈ J,
      HasDerivWithinAt P ((-outflowPhi n f τ ψ x u) • P u) J u := by
    intro u hu
    have hsum_d : HasDerivWithinAt (fun s ↦ ∑ i, x i s)
        (∑ i, quasispeciesRhs n f τ Q ψ x u i) J u :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hx u hu i
    refine ((hasDerivWithinAt_const u J (1 : ℝ)).fun_sub hsum_d).congr_deriv ?_
    rw [zero_sub, sum_quasispeciesRhs_eq hQ u, smul_eq_mul]
    simp only [P]
    ring
  have hP_eq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hphi.neg hP_deriv ht₀ ht
  have hP0 : P t₀ = 0 := by simp [P, hsum₀]
  rw [hP0, smul_zero] at hP_eq
  linarith [show 1 - ∑ i, x i t = 0 from hP_eq]

/-- Total-mass preservation on `[t₀, ∞)`: if `Q` is row-stochastic, `outflowPhi` is continuous on
`[t₀, ∞)`, and `∑ i, x i t₀ = 1`, then `∑ i, x i t = 1` for all `t ∈ [t₀, ∞)`. -/
theorem sum_eq_one_on_Ici_of_isQuasispeciesSolOn {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hphi : ContinuousOn (outflowPhi n f τ ψ x) (Ici t₀))
    (hx : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀)) (hsum₀ : ∑ i, x i t₀ = 1) :
    ∀ t ∈ Ici t₀, ∑ i, x i t = 1 :=
  sum_eq_one_on_of_isQuasispeciesSolOn ordConnected_Ici self_mem_Ici hQ hphi hx hsum₀

/-- Forward simplex invariance for nonnegative `ψ` (for instance, `ψ ∈ C([0,1],[0,1])` clamped
to `ℝ` via `Set.projIcc`): if `ψ ≥ 0`, `f ≥ 0`, `Q` is row-stochastic, `outflowPhi` is continuous
on `[t₀, ∞)`, and `x(t₀) ∈ Σ_{n+1}`, then `x(t) ∈ Σ_{n+1}` for all `t ∈ [t₀, ∞)`. -/
theorem stdSimplex_invariant_of_nonneg {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ : ℝ} (hpsi_nn : ∀ u, 0 ≤ ψ u)
    (hf_nn : ∀ t j, 0 ≤ f j t) (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hphi : ContinuousOn (outflowPhi n f τ ψ x) (Ici t₀))
    (hx : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights := by
  intro t ht
  obtain ⟨hx₀_nn, hx₀_sum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx₀
  refine Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i ↦ ?_, sum_eq_one_on_Ici_of_isQuasispeciesSolOn hQ hphi hx hx₀_sum t ht⟩
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
    ((hx.continuousOn i).mono Icc_subset_Ici_self)
    (hphi.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
        exact (hphi.mono Icc_subset_Ici_self).integrableOn_Icc)
    (fun s hs ↦ (hx s hs.1.le i).hasDerivAt (Ici_mem_nhds hs.1))
    (fun s hs ↦ by
      have hrew : quasispeciesRhs n f τ Q ψ x s i + outflowPhi n f τ ψ x s * x i s =
          ∑ j, f j s * Q s j i * ψ (x j (s - τ j s)) := by
        rw [quasispeciesRhs_apply]
        ring
      rw [hrew]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hf_nn s j) (Matrix.nonneg_of_mem_rowStochastic (hQ s)))
          (hpsi_nn _))
  exact (mul_nonneg (hx₀_nn i) (Real.exp_pos _).le).trans hcomp

/-- Forward simplex invariance for a nonlinearity `ψ` that is nonnegative on `[0, 1]` and clamped
to `[0, 1]` via `Set.projIcc 0 1 zero_le_one`. -/
theorem stdSimplex_invariant_projIcc {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ : ℝ} (hpsi_nn : ∀ u ∈ Icc 0 1, 0 ≤ ψ u)
    (hf_nn : ∀ t j, 0 ≤ f j t) (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hphi : ContinuousOn (outflowPhi n f τ (fun u ↦ ψ (projIcc 0 1 zero_le_one u)) x) (Ici t₀))
    (hx : IsQuasispeciesSolOn n f τ Q (fun u ↦ ψ (projIcc 0 1 zero_le_one u)) x (Ici t₀))
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights :=
  stdSimplex_invariant_of_nonneg (fun u ↦ hpsi_nn _ (projIcc 0 1 zero_le_one u).2)
    hf_nn hQ hphi hx hx₀

/-- Forward simplex invariance when each coordinate stays in `[0, 1]` on `[t₀, ∞)`:
total-mass preservation upgrades coordinate bounds in `[0, 1]` to membership in `Σ_{n+1}`. -/
theorem stdSimplex_invariant_of_mem_Icc {n : ℕ} {f τ : Fin (n + 1) → ℝ → ℝ}
    {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {ψ : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ → ℝ} {t₀ : ℝ}
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hphi : ContinuousOn (outflowPhi n f τ ψ x) (Ici t₀))
    (hx : IsQuasispeciesSolOn n f τ Q ψ x (Ici t₀))
    (hIcc : ∀ t ∈ Ici t₀, ∀ i, x i t ∈ Icc 0 1)
    (hx₀ : (fun i ↦ x i t₀) ∈
      Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑t.weights) :
    ∀ t ∈ Ici t₀,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights :=
  fun t ht ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i ↦ (hIcc t ht i).1, sum_eq_one_on_Ici_of_isQuasispeciesSolOn hQ hphi hx
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx₀).2 t ht⟩

end Papers.arxiv_2508_12424
