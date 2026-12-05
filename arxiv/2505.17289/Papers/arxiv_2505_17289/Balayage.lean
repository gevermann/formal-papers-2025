module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alexander Castro Guevara, "The
   Poisson's Problems on graphs", arXiv:2505.17289, https://arxiv.org/abs/2505.17289. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2505_17289.Calculus
public import Papers.arxiv_2505_17289.FundamentalSolution
public import Papers.arxiv_2505_17289.Perron

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Balayage and Poisson's Problem on Finite Simple Graphs

This module formalizes the classical discrete balayage process and the existence and uniqueness of
solutions to Poisson's problem $-\Delta u = \mu_0$ on $D$, $u = 0$ on $\partial D$ for finite
connected simple graphs from Section 3.2 (and Eq. (1)) of
*The Poisson's Problems on graphs* (`arXiv:2505.17289`).

## Main declarations

- **Laplacian of point mass**: `laplacian_delta_self`, `laplacian_delta_of_degree_zero`,
  `laplacian_delta_of_adj`, `laplacian_delta_of_not_adj`, `laplacian_delta_eq`,
  `laplacian_delta_nonneg_of_ne`, `sum_degree_mul_laplacian_delta`.
- **Balayage sequences and invariants**: `balayageMeasure`, `balayageMeasure_zero`,
  `balayageMeasure_succ`, `balayageMeasure_succ_self`, `balayageMeasure_succ_of_adj`,
  `balayageMeasure_succ_of_ne_not_adj`, `balayagePotential`, `balayagePotential_zero`,
  `balayagePotential_succ`, `balayagePotential_succ_self`, `balayagePotential_succ_of_ne`,
  `balayageMeasure_nonneg`, `balayagePotential_eq_zero_of_notMem`,
  `balayagePotential_eq_zero_on_boundary`, `balayageMeasure_eq_zero_of_notMem_closure`,
  `neg_laplacian_balayagePotential`, `sum_degree_mul_balayageMeasure`,
  `sum_closure_degree_mul_balayageMeasure`, `balayagePotential_monotone`,
  `balayagePotential_eq_newtonian_diff_add_perron`, `perron_sub_newtonian_nonpos`,
  `balayagePotential_le_newtonianPotential`.
- **Convergence and Poisson problem**: `balayageLimit`, `balayageLimit_nonneg`,
  `balayageLimit_eq_zero_of_notMem`, `balayageLimit_eq_zero_on_boundary`,
  `balayageLimit_le_newtonianPotential`, `tendsto_balayagePotential`,
  `tendsto_laplacian_balayagePotential`, `tendsto_balayageMeasure`,
  `tendsto_balayageMeasure_zero_of_sweep`, `tendsto_boundary_weighted_mass`,
  `balayage_solves_poisson`, `canonicalSweep`, `canonicalSweep_mem`,
  `canonicalSweep_iUnion_eq`, `balayage_existsUnique_poisson_solution`,
  `existsUnique_poisson_solution`, `poisson_solution_eq_newtonian_add_perron`.
- **Witness and counterexample**: `pathGraph_three_balayage_witness`,
  `pathGraph_three_balayage_denominator_counterexample`.

## Source correspondence

Corresponds to Section 3.2 (The Poisson's Problem / Classic Balayage Process, where the
convergence and Poisson-equation conclusions of the sweeping theorem appear at the end of its
proof and the upper-bound argument uses the identity $u_i = \phi_i + \psi_i$ formalized in
`balayagePotential_eq_newtonian_diff_add_perron`, `perron_sub_newtonian_nonpos`, and
`balayagePotential_le_newtonianPotential`) and the principal Poisson problem
(Eq. (1)) in Section 2 of `arXiv:2505.17289`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17289

/-! ### Discrete Laplacian of the Point-Mass Delta Function -/

section LaplacianDelta

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma degree_pos_of_mem_of_notMem' (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {x : V}
    (hx : x ∈ D) : 0 < G.degree x := by
  have hne : x ≠ infty := fun h => hinfty (h ▸ hx)
  exact (hconn.preconnected x infty).degree_pos_left hne

/-- At a non-isolated vertex `y`, `laplacian G (delta y) y = -1`. -/
theorem laplacian_delta_self (G : SimpleGraph V) [DecidableRel G.Adj] {y : V}
    (hdeg : 0 < G.degree y) :
    laplacian G (delta y) y = -1 := by
  rw [laplacian_eq_neighbor_avg_sub G (delta y) hdeg, delta_self]
  have hsum : ∑ w ∈ G.neighborFinset y, delta y w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ y := ((G.mem_neighborFinset y w).mp hw).ne.symm
    exact delta_of_ne hne
  rw [hsum, zero_div, zero_sub]

/-- At an isolated vertex `y` (`G.degree y = 0`), `laplacian G (delta y) y = 0`. -/
theorem laplacian_delta_of_degree_zero (G : SimpleGraph V) [DecidableRel G.Adj] {y : V}
    (hdeg : G.degree y = 0) :
    laplacian G (delta y) y = 0 := by
  simp [laplacian_def, hdeg]

/-- At any neighbor `x` of `y`, `laplacian G (delta y) x = 1 / (G.degree x : ℝ)`. Note that the
denominator is the degree of `x`, not the degree of `y`. -/
theorem laplacian_delta_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {y x : V}
    (hadj : G.Adj x y) :
    laplacian G (delta y) x = 1 / (G.degree x : ℝ) := by
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
  have hdeg : 0 < G.degree x := by
    rw [← G.card_neighborFinset_eq_degree x]
    exact Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hne : x ≠ y := hadj.ne
  rw [laplacian_eq_neighbor_avg_sub G (delta y) hdeg, delta_of_ne hne, sub_zero]
  have hsum : ∑ w ∈ G.neighborFinset x, delta y w = 1 := by
    rw [← Finset.add_sum_erase (G.neighborFinset x) (delta y) hy_mem, delta_self]
    have hrest : ∑ w ∈ (G.neighborFinset x).erase y, delta y w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      exact delta_of_ne (Finset.ne_of_mem_erase hw)
    rw [hrest, add_zero]
  rw [hsum]

/-- At any vertex `x ≠ y` not adjacent to `y`, `laplacian G (delta y) x = 0`. -/
theorem laplacian_delta_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] {y x : V}
    (hne : x ≠ y) (hnadj : ¬G.Adj x y) :
    laplacian G (delta y) x = 0 := by
  rw [laplacian_def, delta_of_ne hne]
  have hsum : ∑ w ∈ G.neighborFinset x, (delta y w - 0) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwy : w ≠ y := fun h => hnadj (h ▸ (G.mem_neighborFinset x w).mp hw)
    rw [sub_zero, delta_of_ne hwy]
  rw [hsum, zero_div]

/-- Complete piecewise characterization of `laplacian G (delta y) x`. -/
theorem laplacian_delta_eq (G : SimpleGraph V) [DecidableRel G.Adj] (y x : V) :
    laplacian G (delta y) x =
      if x = y then (if 0 < G.degree y then -1 else 0)
      else if G.Adj x y then 1 / (G.degree x : ℝ)
      else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hdeg : 0 < G.degree x
    · simp [hdeg, laplacian_delta_self G hdeg]
    · have hzero : G.degree x = 0 := Nat.eq_zero_of_not_pos hdeg
      simp [hdeg, laplacian_delta_of_degree_zero G hzero]
  · simp only [hxy, ↓reduceIte]
    by_cases hadj : G.Adj x y
    · simp [hadj, laplacian_delta_of_adj G hadj]
    · simp [hadj, laplacian_delta_of_not_adj G hxy hadj]

/-- Away from the pole `y`, `laplacian G (delta y) x` is nonnegative. -/
theorem laplacian_delta_nonneg_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {y x : V}
    (hne : x ≠ y) :
    0 ≤ laplacian G (delta y) x := by
  by_cases hadj : G.Adj x y
  · rw [laplacian_delta_of_adj G hadj]
    positivity
  · rw [laplacian_delta_of_not_adj G hne hadj]

/-- The degree-weighted sum of `laplacian G (delta y)` over all vertices vanishes. -/
theorem sum_degree_mul_laplacian_delta (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :
    ∑ x : V, (G.degree x : ℝ) * laplacian G (delta y) x = 0 := by
  have h := degIntegral_univ_laplacian G (delta y)
  simp only [degIntegral_def] at h
  simpa [mul_comm] using h

end LaplacianDelta

/-! ### Balayage Measure and Potential Sequences -/

section BalayageSequence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The balayage measure sequence $\mu_n$ starting from `μ₀` along the sweeping sequence `seq`,
defined by $\mu_{n+1}(x) = \mu_n(x) + \mu_n(x_n) \Delta \delta_{x_n}(x)$. -/
noncomputable def balayageMeasure (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) : ℕ → V → ℝ
  | 0 => μ₀
  | n + 1 => fun x =>
    balayageMeasure G μ₀ seq n x +
      balayageMeasure G μ₀ seq n (seq n) * laplacian G (delta (seq n)) x

theorem balayageMeasure_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) :
    balayageMeasure G μ₀ seq 0 = μ₀ ∧
      ∀ n x, balayageMeasure G μ₀ seq (n + 1) x =
        balayageMeasure G μ₀ seq n x +
          balayageMeasure G μ₀ seq n (seq n) * laplacian G (delta (seq n)) x :=
  ⟨rfl, fun _ _ => rfl⟩

@[simp]
theorem balayageMeasure_zero (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) :
    balayageMeasure G μ₀ seq 0 = μ₀ :=
  rfl

theorem balayageMeasure_succ (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) (n : ℕ) (x : V) :
    balayageMeasure G μ₀ seq (n + 1) x =
      balayageMeasure G μ₀ seq n x +
        balayageMeasure G μ₀ seq n (seq n) * laplacian G (delta (seq n)) x :=
  rfl

/-- Sweeping a non-isolated vertex `seq n` clears the measure at `seq n` to `0`. -/
theorem balayageMeasure_succ_self (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) {n : ℕ} (hdeg : 0 < G.degree (seq n)) :
    balayageMeasure G μ₀ seq (n + 1) (seq n) = 0 := by
  rw [balayageMeasure_succ, laplacian_delta_self G hdeg]
  ring

/-- A neighbor `x` of `seq n` receives `(balayageMeasure G μ₀ seq n (seq n)) / G.degree x`. -/
theorem balayageMeasure_succ_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) {n : ℕ} {x : V} (hadj : G.Adj x (seq n)) :
    balayageMeasure G μ₀ seq (n + 1) x =
      balayageMeasure G μ₀ seq n x +
        balayageMeasure G μ₀ seq n (seq n) / (G.degree x : ℝ) := by
  rw [balayageMeasure_succ, laplacian_delta_of_adj G hadj, mul_one_div]

/-- Vertices neither equal nor adjacent to `seq n` keep their measure at step `n + 1`. -/
theorem balayageMeasure_succ_of_ne_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) {n : ℕ} {x : V} (hne : x ≠ seq n) (hnadj : ¬G.Adj x (seq n)) :
    balayageMeasure G μ₀ seq (n + 1) x = balayageMeasure G μ₀ seq n x := by
  rw [balayageMeasure_succ, laplacian_delta_of_not_adj G hne hnadj, mul_zero, add_zero]

/-- The balayage potential sequence $u_n$ starting from `u_0 = 0` along `seq`, defined by
$u_{n+1}(x) = u_n(x) + \mu_n(x_n) \delta_{x_n}(x)$. -/
noncomputable def balayagePotential (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) : ℕ → V → ℝ
  | 0 => 0
  | n + 1 => fun x =>
    balayagePotential G μ₀ seq n x + balayageMeasure G μ₀ seq n (seq n) * delta (seq n) x

theorem balayagePotential_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) :
    balayagePotential G μ₀ seq 0 = 0 ∧
      ∀ n x, balayagePotential G μ₀ seq (n + 1) x =
        balayagePotential G μ₀ seq n x +
          balayageMeasure G μ₀ seq n (seq n) * delta (seq n) x :=
  ⟨rfl, fun _ _ => rfl⟩

@[simp]
theorem balayagePotential_zero (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) :
    balayagePotential G μ₀ seq 0 = 0 :=
  rfl

theorem balayagePotential_succ (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) (n : ℕ) (x : V) :
    balayagePotential G μ₀ seq (n + 1) x =
      balayagePotential G μ₀ seq n x + balayageMeasure G μ₀ seq n (seq n) * delta (seq n) x :=
  rfl

theorem balayagePotential_succ_self (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) (n : ℕ) :
    balayagePotential G μ₀ seq (n + 1) (seq n) =
      balayagePotential G μ₀ seq n (seq n) + balayageMeasure G μ₀ seq n (seq n) := by
  rw [balayagePotential_succ, delta_self, mul_one]

theorem balayagePotential_succ_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) {n : ℕ} {x : V} (hne : x ≠ seq n) :
    balayagePotential G μ₀ seq (n + 1) x = balayagePotential G μ₀ seq n x := by
  rw [balayagePotential_succ, delta_of_ne hne, mul_zero, add_zero]

end BalayageSequence

/-! ### Invariants: Nonnegativity, Poisson Residual, Mass Conservation, and Bounds -/

section BalayageInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Nonnegativity of `balayageMeasure` throughout the sweeping process whenever `0 ≤ μ₀`. -/
theorem balayageMeasure_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) (seq : ℕ → V) (n : ℕ) (v : V) :
    0 ≤ balayageMeasure G μ₀ seq n v := by
  induction n generalizing v with
  | zero => exact hμ₀ v
  | succ n ih =>
    rw [balayageMeasure_succ]
    by_cases hv : v = seq n
    · subst hv
      by_cases hdeg : G.degree (seq n) = 0
      · rw [laplacian_delta_of_degree_zero G hdeg, mul_zero, add_zero]
        exact ih (seq n)
      · have hpos : 0 < G.degree (seq n) := Nat.pos_of_ne_zero hdeg
        rw [laplacian_delta_self G hpos]
        linarith
    · exact add_nonneg (ih v) (mul_nonneg (ih (seq n)) (laplacian_delta_nonneg_of_ne G hv))

/-- If every swept vertex lies in `D`, then `balayagePotential` vanishes outside `D`. -/
theorem balayagePotential_eq_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) {D : Finset V} {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (n : ℕ) {v : V}
    (hv : v ∉ D) :
    balayagePotential G μ₀ seq n v = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : v ≠ seq n := fun h => hv (h ▸ hseq n)
    rw [balayagePotential_succ_of_ne G μ₀ seq hne, ih]

/-- If every swept vertex lies in `D`, then `balayagePotential` vanishes on `vertexBoundary G D`. -/
theorem balayagePotential_eq_zero_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) {D : Finset V} {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (n : ℕ) {y : V}
    (hy : y ∈ vertexBoundary G D) :
    balayagePotential G μ₀ seq n y = 0 :=
  balayagePotential_eq_zero_of_notMem G μ₀ hseq n (notMem_of_mem_vertexBoundary hy)

/-- If `μ₀` is supported in `D` and every swept vertex lies in `D`, then `balayageMeasure` is
supported in `D ∪ vertexBoundary G D` at every step. -/
theorem balayageMeasure_eq_zero_of_notMem_closure (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ₀ : V → ℝ} {D : Finset V} (hsupp : ∀ v ∉ D, μ₀ v = 0) {seq : ℕ → V}
    (hseq : ∀ n, seq n ∈ D) (n : ℕ) {v : V} (hv : v ∉ D ∪ vertexBoundary G D) :
    balayageMeasure G μ₀ seq n v = 0 := by
  have hvD : v ∉ D := fun h => hv (Finset.mem_union_left _ h)
  have hvBdy : v ∉ vertexBoundary G D := fun h => hv (Finset.mem_union_right _ h)
  induction n with
  | zero => exact hsupp v hvD
  | succ n ih =>
    have hne : v ≠ seq n := fun h => hvD (h ▸ hseq n)
    have hnadj : ¬G.Adj v (seq n) := fun hadj =>
      hvBdy ((mem_vertexBoundary_iff G).mpr ⟨hvD, seq n, hseq n, hadj⟩)
    rw [balayageMeasure_succ_of_ne_not_adj G μ₀ seq hne hnadj, ih]

/-- Exact Poisson residual identity at every step `n` and every vertex `v`:
`-laplacian G (balayagePotential G μ₀ seq n) v = μ₀ v - balayageMeasure G μ₀ seq n v`. -/
theorem neg_laplacian_balayagePotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) (seq : ℕ → V) (n : ℕ) (v : V) :
    -laplacian G (balayagePotential G μ₀ seq n) v =
      μ₀ v - balayageMeasure G μ₀ seq n v := by
  induction n with
  | zero => simp [laplacian_def]
  | succ n ih =>
    have hfun : balayagePotential G μ₀ seq (n + 1) =
        balayagePotential G μ₀ seq n +
          balayageMeasure G μ₀ seq n (seq n) • delta (seq n) := by
      ext w
      simp [balayagePotential_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, laplacian_add, laplacian_smul, balayageMeasure_succ]
    linarith

/-- Conservation of the degree-weighted total mass at every balayage step. -/
theorem sum_degree_mul_balayageMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) (seq : ℕ → V) (n : ℕ) :
    ∑ v : V, (G.degree v : ℝ) * balayageMeasure G μ₀ seq n v =
      ∑ v : V, (G.degree v : ℝ) * μ₀ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∑ v : V, (G.degree v : ℝ) * balayageMeasure G μ₀ seq (n + 1) v =
        (∑ v : V, (G.degree v : ℝ) * balayageMeasure G μ₀ seq n v) +
          balayageMeasure G μ₀ seq n (seq n) *
            ∑ v : V, (G.degree v : ℝ) * laplacian G (delta (seq n)) v := by
      simp_rw [balayageMeasure_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hstep, sum_degree_mul_laplacian_delta G (seq n), mul_zero, add_zero, ih]

/-- Splitting the conserved degree-weighted mass across `D` and `vertexBoundary G D` when `μ₀` is
supported in `D` and `seq` stays in `D`. -/
theorem sum_closure_degree_mul_balayageMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ₀ : V → ℝ} {D : Finset V} (hsupp : ∀ v ∉ D, μ₀ v = 0) {seq : ℕ → V}
    (hseq : ∀ n, seq n ∈ D) (n : ℕ) :
    (∑ x ∈ D, (G.degree x : ℝ) * balayageMeasure G μ₀ seq n x) +
        (∑ y ∈ vertexBoundary G D, (G.degree y : ℝ) * balayageMeasure G μ₀ seq n y) =
      ∑ x ∈ D, (G.degree x : ℝ) * μ₀ x := by
  have hdisj : Disjoint D (vertexBoundary G D) := disjoint_vertexBoundary G D
  have hcl : ∑ v : V, (G.degree v : ℝ) * balayageMeasure G μ₀ seq n v =
      ∑ v ∈ D ∪ vertexBoundary G D, (G.degree v : ℝ) * balayageMeasure G μ₀ seq n v := by
    rw [← Finset.sum_subset (Finset.subset_univ (D ∪ vertexBoundary G D))]
    intro v _ hv
    rw [balayageMeasure_eq_zero_of_notMem_closure G hsupp hseq n hv, mul_zero]
  have hinit : ∑ v : V, (G.degree v : ℝ) * μ₀ v = ∑ x ∈ D, (G.degree x : ℝ) * μ₀ x := by
    rw [← Finset.sum_subset (Finset.subset_univ D)]
    intro v _ hv
    rw [hsupp v hv, mul_zero]
  have htotal := sum_degree_mul_balayageMeasure G μ₀ seq n
  rw [hcl, Finset.sum_union hdisj, hinit] at htotal
  exact htotal

/-- Pointwise monotonicity of `balayagePotential` when `0 ≤ μ₀`. -/
theorem balayagePotential_monotone (G : SimpleGraph V) [DecidableRel G.Adj] {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) (seq : ℕ → V) (v : V) :
    Monotone (fun n => balayagePotential G μ₀ seq n v) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [balayagePotential_succ]
  have hnn : 0 ≤ balayageMeasure G μ₀ seq n (seq n) * delta (seq n) v :=
    mul_nonneg (balayageMeasure_nonneg G hμ₀ seq n (seq n)) (delta_nonneg (seq n) v)
  linarith

/-- Decomposition `u_n = ϕ_n + ψ_n` on `D ∪ vertexBoundary G D`, where
`ϕ_n = Φ^{μ₀} - Φ^{μ_n}` and `ψ_n` is the Perron harmonic extension of `-ϕ_n` on `D`. -/
theorem balayagePotential_eq_newtonian_diff_add_perron (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    (μ₀ : V → ℝ) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (n : ℕ) :
    let φ : V → ℝ := fun w =>
      newtonianPotential G infty μ₀ w -
        newtonianPotential G infty (balayageMeasure G μ₀ seq n) w
    ∀ v ∈ D ∪ vertexBoundary G D,
      balayagePotential G μ₀ seq n v = φ v + perronSolution G D (fun y => -φ y) v := by
  intro φ v hv
  let ψ : V → ℝ := perronSolution G D (fun y => -φ y)
  have hlap : ∀ z ∈ D,
      laplacian G (balayagePotential G μ₀ seq n) z = laplacian G (φ + ψ) z := by
    intro z hz
    have hz_ne : z ≠ infty := fun h => hinfty (h ▸ hz)
    have hφ_eq : φ = newtonianPotential G infty μ₀ -
        newtonianPotential G infty (balayageMeasure G μ₀ seq n) := rfl
    have hlap_φ : laplacian G φ z = balayageMeasure G μ₀ seq n z - μ₀ z := by
      rw [hφ_eq, laplacian_sub]
      have h1 := neg_laplacian_newtonianPotential hconn μ₀ hz_ne
      have h2 := neg_laplacian_newtonianPotential hconn (balayageMeasure G μ₀ seq n) hz_ne
      linarith
    have hlap_ψ : laplacian G ψ z = 0 :=
      isHarmonicOn_perronSolution G hconn infty hD_ne hinfty (fun y => -φ y) z hz
    have hlap_u := neg_laplacian_balayagePotential G μ₀ seq n z
    rw [laplacian_add, hlap_φ, hlap_ψ]
    linarith
  have hbdy : ∀ y ∈ vertexBoundary G D,
      balayagePotential G μ₀ seq n y = (φ + ψ) y := by
    intro y hy
    have hψ_y : ψ y = -φ y :=
      perronSolution_eq_on_boundary G hconn infty hD_ne hinfty (fun z => -φ z) y hy
    rw [balayagePotential_eq_zero_on_boundary G μ₀ hseq n hy, Pi.add_apply, hψ_y, add_neg_cancel]
  exact eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty hlap hbdy v hv

/-- In the decomposition `u_n = Φ^{μ₀} - Φ^{μ_n} + ψ_n`, the Perron harmonic term satisfies
`ψ_n ≤ Φ^{μ_n}` on `D ∪ vertexBoundary G D` whenever `0 ≤ μ₀`. -/
theorem perron_sub_newtonian_nonpos (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    {μ₀ : V → ℝ} (hμ₀ : ∀ v, 0 ≤ μ₀ v) (seq : ℕ → V) (n : ℕ) :
    let φ : V → ℝ := fun w =>
      newtonianPotential G infty μ₀ w -
        newtonianPotential G infty (balayageMeasure G μ₀ seq n) w
    ∀ v ∈ D ∪ vertexBoundary G D,
      perronSolution G D (fun y => -φ y) v ≤
        newtonianPotential G infty (balayageMeasure G μ₀ seq n) v := by
  intro φ v hv
  let ψ : V → ℝ := perronSolution G D (fun y => -φ y)
  have hsub :
      IsSubharmonicOn G D (ψ - newtonianPotential G infty (balayageMeasure G μ₀ seq n)) := by
    intro z hz
    have hz_ne : z ≠ infty := fun h => hinfty (h ▸ hz)
    have hlap_ψ : laplacian G ψ z = 0 :=
      isHarmonicOn_perronSolution G hconn infty hD_ne hinfty (fun y => -φ y) z hz
    have hlap_Φ := neg_laplacian_newtonianPotential hconn (balayageMeasure G μ₀ seq n) hz_ne
    have hnn := balayageMeasure_nonneg G hμ₀ seq n z
    rw [laplacian_sub, hlap_ψ]
    linarith
  have hbdy : ∀ y ∈ vertexBoundary G D,
      (ψ - newtonianPotential G infty (balayageMeasure G μ₀ seq n)) y ≤ 0 := by
    intro y hy
    have hψ_y : ψ y = -φ y :=
      perronSolution_eq_on_boundary G hconn infty hD_ne hinfty (fun z => -φ z) y hy
    have hΦ_nn : 0 ≤ newtonianPotential G infty μ₀ y :=
      newtonianPotential_nonneg G infty (fun x _ => hμ₀ x) y
    simp only [Pi.sub_apply, hψ_y, φ]
    linarith
  have hnp := nonpos_of_subharmonic_of_boundary_nonpos G hconn infty hinfty hsub hbdy v hv
  simp only [Pi.sub_apply] at hnp
  linarith

/-- Uniform upper bound `balayagePotential G μ₀ seq n v ≤ newtonianPotential G infty μ₀ v`
for all `n` and `v`. -/
theorem balayagePotential_le_newtonianPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (n : ℕ) (v : V) :
    balayagePotential G μ₀ seq n v ≤ newtonianPotential G infty μ₀ v := by
  by_cases hv : v ∈ D ∪ vertexBoundary G D
  · refine le_on_closure_of_laplacian_ge_of_le_on_boundary G hconn infty hinfty
      (fun z hz => ?_) (fun y hy => ?_) v hv
    · have hz_ne : z ≠ infty := fun h => hinfty (h ▸ hz)
      have h1 := neg_laplacian_balayagePotential G μ₀ seq n z
      have h2 := neg_laplacian_newtonianPotential hconn μ₀ hz_ne
      have hnn := balayageMeasure_nonneg G hμ₀ seq n z
      linarith
    · rw [balayagePotential_eq_zero_on_boundary G μ₀ hseq n hy]
      exact newtonianPotential_nonneg G infty (fun x _ => hμ₀ x) y
  · have hvD : v ∉ D := fun h => hv (Finset.mem_union_left _ h)
    rw [balayagePotential_eq_zero_of_notMem G μ₀ hseq n hvD]
    exact newtonianPotential_nonneg G infty (fun x _ => hμ₀ x) v

end BalayageInvariants

/-! ### Canonical Sweeping Sequence and Monotone Convergence -/

section CanonicalSweep

variable {V : Type*}

private lemma iUnion_ge_singleton_eq_iff (D : Finset V) (seq : ℕ → V) :
    (∀ N : ℕ, (⋃ i ≥ N, ({seq i} : Set V)) = (D : Set V)) ↔
      (∀ n : ℕ, seq n ∈ D) ∧ (∀ N : ℕ, ∀ x ∈ D, ∃ i ≥ N, seq i = x) := by
  constructor
  · intro hsweep
    refine ⟨fun n => ?_, fun N x hx => ?_⟩
    · have hmem : seq n ∈ (⋃ i ≥ n, ({seq i} : Set V)) :=
        Set.mem_iUnion₂.mpr ⟨n, le_rfl, Set.mem_singleton (seq n)⟩
      rw [hsweep n] at hmem
      exact Finset.mem_coe.mp hmem
    · have hmem : x ∈ (D : Set V) := Finset.mem_coe.mpr hx
      rw [← hsweep N] at hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hix⟩
      exact ⟨i, hi, (Set.mem_singleton_iff.mp hix).symm⟩
  · rintro ⟨hmem, hfair⟩ N
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Finset.mem_coe]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact hmem i
    · intro hx
      obtain ⟨i, hi, hix⟩ := hfair N x hx
      exact ⟨i, hi, hix.symm⟩

/-- Canonical cyclic enumeration of a nonempty finset `D : Finset V`, visiting every vertex of
`D` infinitely often. -/
noncomputable def canonicalSweep (D : Finset V) (hD_ne : D.Nonempty) (n : ℕ) : V :=
  D.toList[n % D.toList.length]'(Nat.mod_lt n
    (by rw [Finset.length_toList]; exact hD_ne.card_pos))

/-- Every term of `canonicalSweep D hD_ne` belongs to `D`. -/
theorem canonicalSweep_mem (D : Finset V) (hD_ne : D.Nonempty) (n : ℕ) :
    canonicalSweep D hD_ne n ∈ D := by
  rw [← Finset.mem_toList]
  exact List.getElem_mem _

/-- Every tail `(⋃ i ≥ N, {canonicalSweep D hD_ne i})` covers the entire finset `D`. -/
theorem canonicalSweep_iUnion_eq (D : Finset V) (hD_ne : D.Nonempty) (N : ℕ) :
    (⋃ i ≥ N, ({canonicalSweep D hD_ne i} : Set V)) = (D : Set V) := by
  refine ((iUnion_ge_singleton_eq_iff D (canonicalSweep D hD_ne)).mpr
    ⟨canonicalSweep_mem D hD_ne, fun M x hx => ?_⟩) N
  have hx_list : x ∈ D.toList := Finset.mem_toList.mpr hx
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx_list
  have hlen : 0 < D.toList.length := by
    rw [Finset.length_toList]
    exact hD_ne.card_pos
  refine ⟨M * D.toList.length + k, ?_, ?_⟩
  · have hmul : M ≤ M * D.toList.length := Nat.le_mul_of_pos_right M hlen
    omega
  · simp only [canonicalSweep]
    have hmod : (M * D.toList.length + k) % D.toList.length = k := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hk
    simp_rw [hmod]
    exact hkx

end CanonicalSweep

section BalayageConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pointwise supremum limit $u(v) = \sup_n u_n(v)$ of the balayage potential sequence. -/
noncomputable def balayageLimit (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) (v : V) : ℝ :=
  ⨆ n : ℕ, balayagePotential G μ₀ seq n v

theorem balayageLimit_def (G : SimpleGraph V) [DecidableRel G.Adj] (μ₀ : V → ℝ)
    (seq : ℕ → V) (v : V) :
    balayageLimit G μ₀ seq v = ⨆ n : ℕ, balayagePotential G μ₀ seq n v :=
  rfl

private lemma bddAbove_balayagePotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    BddAbove (Set.range fun n => balayagePotential G μ₀ seq n v) := by
  refine ⟨newtonianPotential G infty μ₀ v, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact balayagePotential_le_newtonianPotential G hconn infty hinfty hμ₀ hseq n v

/-- Pointwise convergence of `balayagePotential` to `balayageLimit`. -/
theorem tendsto_balayagePotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    Filter.Tendsto (fun n => balayagePotential G μ₀ seq n v) Filter.atTop
      (nhds (balayageLimit G μ₀ seq v)) :=
  tendsto_atTop_ciSup (balayagePotential_monotone G hμ₀ seq v)
    (bddAbove_balayagePotential G hconn infty hinfty hμ₀ hseq v)

/-- Nonnegativity of `balayageLimit` when `0 ≤ μ₀`. -/
theorem balayageLimit_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    0 ≤ balayageLimit G μ₀ seq v := by
  have hle : balayagePotential G μ₀ seq 0 v ≤ balayageLimit G μ₀ seq v :=
    le_ciSup (bddAbove_balayagePotential G hconn infty hinfty hμ₀ hseq v) 0
  simpa using hle

/-- If every swept vertex lies in `D`, then `balayageLimit` vanishes outside `D`. -/
theorem balayageLimit_eq_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) {D : Finset V} {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) {v : V}
    (hv : v ∉ D) :
    balayageLimit G μ₀ seq v = 0 := by
  have hfun : (fun n => balayagePotential G μ₀ seq n v) = fun _ => 0 := by
    ext n
    exact balayagePotential_eq_zero_of_notMem G μ₀ hseq n hv
  rw [balayageLimit, hfun, ciSup_const]

/-- If every swept vertex lies in `D`, then `balayageLimit` vanishes on `vertexBoundary G D`. -/
theorem balayageLimit_eq_zero_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ₀ : V → ℝ) {D : Finset V} {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) {y : V}
    (hy : y ∈ vertexBoundary G D) :
    balayageLimit G μ₀ seq y = 0 :=
  balayageLimit_eq_zero_of_notMem G μ₀ hseq (notMem_of_mem_vertexBoundary hy)

/-- `balayageLimit` is bounded above by the Newtonian potential `Φ^{μ₀}`. -/
theorem balayageLimit_le_newtonianPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    balayageLimit G μ₀ seq v ≤ newtonianPotential G infty μ₀ v :=
  ciSup_le fun n => balayagePotential_le_newtonianPotential G hconn infty hinfty hμ₀ hseq n v

/-- Convergence of the discrete Laplacian along the balayage potential sequence. -/
theorem tendsto_laplacian_balayagePotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    Filter.Tendsto (fun n => laplacian G (balayagePotential G μ₀ seq n) v) Filter.atTop
      (nhds (laplacian G (balayageLimit G μ₀ seq) v)) := by
  simp_rw [laplacian_def]
  have hterm : ∀ w ∈ G.neighborFinset v,
      Filter.Tendsto (fun n => balayagePotential G μ₀ seq n w - balayagePotential G μ₀ seq n v)
        Filter.atTop (nhds (balayageLimit G μ₀ seq w - balayageLimit G μ₀ seq v)) := fun w _ =>
    (tendsto_balayagePotential G hconn infty hinfty hμ₀ hseq w).sub
      (tendsto_balayagePotential G hconn infty hinfty hμ₀ hseq v)
  exact (tendsto_finsetSum _ hterm).div_const (G.degree v : ℝ)

/-- Convergence of `balayageMeasure G μ₀ seq n v` to `μ₀ v + laplacian G (balayageLimit ...) v`. -/
theorem tendsto_balayageMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) (v : V) :
    Filter.Tendsto (fun n => balayageMeasure G μ₀ seq n v) Filter.atTop
      (nhds (μ₀ v + laplacian G (balayageLimit G μ₀ seq) v)) := by
  have heq : (fun n => balayageMeasure G μ₀ seq n v) =
      fun n => μ₀ v + laplacian G (balayagePotential G μ₀ seq n) v := by
    ext n
    linarith [neg_laplacian_balayagePotential G μ₀ seq n v]
  rw [heq]
  exact tendsto_const_nhds.add
    (tendsto_laplacian_balayagePotential G hconn infty hinfty hμ₀ hseq v)

/-- If vertex `x ∈ D` is visited infinitely often by `seq`, then `balayageMeasure G μ₀ seq n x`
converges to `0`. -/
theorem tendsto_balayageMeasure_zero_of_sweep (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) {seq : ℕ → V} (hseq : ∀ n, seq n ∈ D) {x : V} (hx : x ∈ D)
    (hfair : ∀ N : ℕ, ∃ i ≥ N, seq i = x) :
    Filter.Tendsto (fun n => balayageMeasure G μ₀ seq n x) Filter.atTop (nhds 0) := by
  have hdeg : 0 < G.degree x := degree_pos_of_mem_of_notMem' G hconn infty hinfty hx
  have ht := tendsto_balayageMeasure G hconn infty hinfty hμ₀ hseq x
  suffices hlim : μ₀ x + laplacian G (balayageLimit G μ₀ seq) x = 0 by
    rwa [hlim] at ht
  by_contra hne
  have hpos : 0 < |μ₀ x + laplacian G (balayageLimit G μ₀ seq) x| := abs_pos.mpr hne
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht _ hpos
  obtain ⟨i, hiN, hix⟩ := hfair N
  have hi1 : N ≤ i + 1 := Nat.le_succ_of_le hiN
  have hzero : balayageMeasure G μ₀ seq (i + 1) x = 0 := by
    have hdeg_i : 0 < G.degree (seq i) := hix ▸ hdeg
    simpa [hix] using balayageMeasure_succ_self G μ₀ seq hdeg_i
  have hdist := hN (i + 1) hi1
  rw [hzero, Real.dist_eq, zero_sub, abs_neg] at hdist
  exact lt_irrefl _ hdist

/-- Under fair sweeping of `D` and `support μ₀ ⊆ D`, the degree-weighted boundary mass
`∑ y ∈ vertexBoundary G D, (G.degree y : ℝ) * balayageMeasure G μ₀ seq n y` converges to
`∑ x ∈ D, (G.degree x : ℝ) * μ₀ x`. -/
theorem tendsto_boundary_weighted_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) (hsupp : ∀ v ∉ D, μ₀ v = 0) {seq : ℕ → V}
    (hsweep : ∀ N : ℕ, (⋃ i ≥ N, ({seq i} : Set V)) = (D : Set V)) :
    Filter.Tendsto
      (fun n => ∑ y ∈ vertexBoundary G D, (G.degree y : ℝ) * balayageMeasure G μ₀ seq n y)
      Filter.atTop (nhds (∑ x ∈ D, (G.degree x : ℝ) * μ₀ x)) := by
  obtain ⟨hseq, hfair⟩ := (iUnion_ge_singleton_eq_iff D seq).mp hsweep
  have heq : (fun n =>
        ∑ y ∈ vertexBoundary G D, (G.degree y : ℝ) * balayageMeasure G μ₀ seq n y) =
      fun n => (∑ x ∈ D, (G.degree x : ℝ) * μ₀ x) -
        ∑ x ∈ D, (G.degree x : ℝ) * balayageMeasure G μ₀ seq n x := by
    ext n
    linarith [sum_closure_degree_mul_balayageMeasure G hsupp hseq n]
  rw [heq]
  have hD_zero : Filter.Tendsto
      (fun n => ∑ x ∈ D, (G.degree x : ℝ) * balayageMeasure G μ₀ seq n x)
      Filter.atTop (nhds 0) := by
    have hsum : (∑ x ∈ D, (G.degree x : ℝ) * (0 : ℝ)) = 0 := by simp
    rw [← hsum]
    refine tendsto_finsetSum D fun x hx => ?_
    exact (tendsto_balayageMeasure_zero_of_sweep G hconn infty hinfty hμ₀ hseq hx
      (fun N => hfair N x hx)).const_mul _
  simpa using tendsto_const_nhds.sub hD_zero

/-- **Classical Balayage Theorem**: on a finite connected simple graph with reference vertex
`infty ∉ D`, for any nonnegative weight `μ₀` supported in `D` and any fair sweeping sequence
`seq` satisfying `∀ N, (⋃ i ≥ N, {seq i}) = D`, the balayage potential sequence converges pointwise
to `balayageLimit G μ₀ seq`, which uniquely solves `-Δ u = μ₀` on `D` with `u = 0` on
`vertexBoundary G D` (and off `D`), while the degree-weighted mass on `vertexBoundary G D`
converges to `∑ x ∈ D, deg x * μ₀ x`. -/
theorem balayage_solves_poisson (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D) {μ₀ : V → ℝ}
    (hμ₀ : ∀ v, 0 ≤ μ₀ v) (hsupp : ∀ v ∉ D, μ₀ v = 0) {seq : ℕ → V}
    (hsweep : ∀ N : ℕ, (⋃ i ≥ N, ({seq i} : Set V)) = (D : Set V)) :
    (∀ v : V, Filter.Tendsto (fun n => balayagePotential G μ₀ seq n v) Filter.atTop
      (nhds (balayageLimit G μ₀ seq v))) ∧
      (∀ v ∈ D, -laplacian G (balayageLimit G μ₀ seq) v = μ₀ v) ∧
      (∀ y ∈ vertexBoundary G D, balayageLimit G μ₀ seq y = 0) ∧
      (∀ v ∉ D, balayageLimit G μ₀ seq v = 0) ∧
      (∀ w : V → ℝ, (∀ v ∈ D, -laplacian G w v = μ₀ v) →
        (∀ y ∈ vertexBoundary G D, w y = 0) →
        ∀ v ∈ D ∪ vertexBoundary G D, w v = balayageLimit G μ₀ seq v) ∧
      Filter.Tendsto
        (fun n => ∑ y ∈ vertexBoundary G D, (G.degree y : ℝ) * balayageMeasure G μ₀ seq n y)
        Filter.atTop (nhds (∑ x ∈ D, (G.degree x : ℝ) * μ₀ x)) := by
  obtain ⟨hseq, hfair⟩ := (iUnion_ge_singleton_eq_iff D seq).mp hsweep
  have hD_ne : D.Nonempty := ⟨seq 0, hseq 0⟩
  have hpde : ∀ v ∈ D, -laplacian G (balayageLimit G μ₀ seq) v = μ₀ v := by
    intro v hv
    have ht1 := tendsto_balayageMeasure G hconn infty hinfty hμ₀ hseq v
    have ht2 := tendsto_balayageMeasure_zero_of_sweep G hconn infty hinfty hμ₀ hseq hv
      (fun N => hfair N v hv)
    have hzero := tendsto_nhds_unique ht1 ht2
    linarith
  have hbdy : ∀ y ∈ vertexBoundary G D, balayageLimit G μ₀ seq y = 0 := fun y hy =>
    balayageLimit_eq_zero_on_boundary G μ₀ hseq hy
  have hout : ∀ v ∉ D, balayageLimit G μ₀ seq v = 0 := fun v hv =>
    balayageLimit_eq_zero_of_notMem G μ₀ hseq hv
  have huniq : ∀ w : V → ℝ, (∀ v ∈ D, -laplacian G w v = μ₀ v) →
      (∀ y ∈ vertexBoundary G D, w y = 0) →
      ∀ v ∈ D ∪ vertexBoundary G D, w v = balayageLimit G μ₀ seq v := by
    intro w hw_pde hw_bdy
    refine eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty
      (fun v hv => ?_) (fun y hy => ?_)
    · linarith [hw_pde v hv, hpde v hv]
    · rw [hw_bdy y hy, hbdy y hy]
  exact ⟨tendsto_balayagePotential G hconn infty hinfty hμ₀ hseq,
    hpde, hbdy, hout, huniq,
    tendsto_boundary_weighted_mass G hconn infty hinfty hμ₀ hsupp hsweep⟩

end BalayageConvergence

/-! ### Existence and Uniqueness for Poisson's Problem -/

section PoissonProblem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Constructive existence and uniqueness of the discrete Poisson problem via balayage for any
nonnegative source `μ₀` on `D`. -/
theorem balayage_existsUnique_poisson_solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    {μ₀ : V → ℝ} (hμ₀ : ∀ v ∈ D, 0 ≤ μ₀ v) :
    let μ₀' : V → ℝ := fun v => if v ∈ D then μ₀ v else 0
    let u : V → ℝ := balayageLimit G μ₀' (canonicalSweep D hD_ne)
    ((∀ v ∈ D, -laplacian G u v = μ₀ v) ∧
      (∀ y ∈ vertexBoundary G D, u y = 0) ∧
      (∀ v ∉ D, u v = 0)) ∧
      ∀ w : V → ℝ, (∀ v ∈ D, -laplacian G w v = μ₀ v) →
        (∀ y ∈ vertexBoundary G D, w y = 0) →
        ∀ v ∈ D ∪ vertexBoundary G D, w v = u v := by
  intro μ₀' u
  have hnn : ∀ v, 0 ≤ μ₀' v := by
    intro v
    by_cases hv : v ∈ D
    · simp [μ₀', hv, hμ₀ v hv]
    · simp [μ₀', hv]
  have hsupp : ∀ v ∉ D, μ₀' v = 0 := fun v hv => by simp [μ₀', hv]
  have hbal := balayage_solves_poisson G hconn infty hinfty hnn hsupp
    (canonicalSweep_iUnion_eq D hD_ne)
  refine ⟨⟨fun v hv => ?_, hbal.2.2.1, hbal.2.2.2.1⟩, fun w hw_pde hw_bdy => ?_⟩
  · have heq := hbal.2.1 v hv
    simpa [μ₀', hv] using heq
  · refine hbal.2.2.2.2.1 w (fun v hv => ?_) hw_bdy
    simpa [μ₀', hv] using hw_pde v hv

/-- **Existence and uniqueness for Poisson's problem on finite connected graphs**: on any nonempty
proper subset `D` (avoiding `infty`) and for any source `μ₀ : V → ℝ`, there exists a function
`u : V → ℝ` solving `-laplacian G u = μ₀` on `D` and vanishing on `vertexBoundary G D` (and off
`D`), and any two solutions agree on `D ∪ vertexBoundary G D`. -/
theorem existsUnique_poisson_solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    (μ₀ : V → ℝ) :
    ∃ u : V → ℝ,
      ((∀ v ∈ D, -laplacian G u v = μ₀ v) ∧
        (∀ y ∈ vertexBoundary G D, u y = 0) ∧
        (∀ v ∉ D, u v = 0)) ∧
      ∀ w : V → ℝ, (∀ v ∈ D, -laplacian G w v = μ₀ v) →
        (∀ y ∈ vertexBoundary G D, w y = 0) →
        ∀ v ∈ D ∪ vertexBoundary G D, w v = u v := by
  let μPos : V → ℝ := fun v => if v ∈ D then max (μ₀ v) 0 else 0
  let μNeg : V → ℝ := fun v => if v ∈ D then max (-μ₀ v) 0 else 0
  have hPos : ∀ v ∈ D, 0 ≤ μPos v := fun v hv => by simp [μPos, hv]
  have hNeg : ∀ v ∈ D, 0 ≤ μNeg v := fun v hv => by simp [μNeg, hv]
  obtain ⟨⟨hPos_pde, hPos_bdy, hPos_out⟩, _⟩ :=
    balayage_existsUnique_poisson_solution G hconn infty hD_ne hinfty hPos
  obtain ⟨⟨hNeg_pde, hNeg_bdy, hNeg_out⟩, _⟩ :=
    balayage_existsUnique_poisson_solution G hconn infty hD_ne hinfty hNeg
  let uPos : V → ℝ := balayageLimit G (fun v => if v ∈ D then μPos v else 0)
    (canonicalSweep D hD_ne)
  let uNeg : V → ℝ := balayageLimit G (fun v => if v ∈ D then μNeg v else 0)
    (canonicalSweep D hD_ne)
  let u : V → ℝ := uPos - uNeg
  have hu_pde : ∀ v ∈ D, -laplacian G u v = μ₀ v := by
    intro v hv
    have hdiff : μPos v - μNeg v = μ₀ v := by
      simp only [μPos, μNeg, hv, ↓reduceIte]
      rcases le_total 0 (μ₀ v) with hle | hle
      · simp [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
      · have hneg : 0 ≤ -μ₀ v := neg_nonneg.mpr hle
        simp [max_eq_right hle, max_eq_left hneg]
    have h1 := hPos_pde v hv
    have h2 := hNeg_pde v hv
    change -(laplacian G (uPos - uNeg) v) = μ₀ v
    rw [laplacian_sub]
    linarith
  have hu_bdy : ∀ y ∈ vertexBoundary G D, u y = 0 := fun y hy => by
    change uPos y - uNeg y = 0
    dsimp only [uPos, uNeg]
    rw [hPos_bdy y hy, hNeg_bdy y hy, sub_zero]
  have hu_out : ∀ v ∉ D, u v = 0 := fun v hv => by
    change uPos v - uNeg v = 0
    dsimp only [uPos, uNeg]
    rw [hPos_out v hv, hNeg_out v hv, sub_zero]
  refine ⟨u, ⟨hu_pde, hu_bdy, hu_out⟩, fun w hw_pde hw_bdy => ?_⟩
  refine eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty
    (fun v hv => ?_) (fun y hy => ?_)
  · linarith [hw_pde v hv, hu_pde v hv]
  · rw [hw_bdy y hy, hu_bdy y hy]

/-- On `D ∪ vertexBoundary G D`, any solution `u` to the discrete Poisson problem equals the
Newtonian potential minus the Perron harmonic extension of its boundary trace. -/
theorem poisson_solution_eq_newtonian_add_perron (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty) (hinfty : infty ∉ D)
    {μ₀ u : V → ℝ} (hu_pde : ∀ v ∈ D, -laplacian G u v = μ₀ v)
    (hu_bdy : ∀ y ∈ vertexBoundary G D, u y = 0) :
    ∀ v ∈ D ∪ vertexBoundary G D,
      u v = newtonianPotential G infty μ₀ v +
        perronSolution G D (fun y => -newtonianPotential G infty μ₀ y) v := by
  let Φ := newtonianPotential G infty μ₀
  let ψ := perronSolution G D (fun y => -Φ y)
  refine eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty
    (fun v hv => ?_) (fun y hy => ?_)
  · have hv_ne : v ≠ infty := fun h => hinfty (h ▸ hv)
    have hΦ := neg_laplacian_newtonianPotential hconn μ₀ hv_ne
    have hψ : laplacian G ψ v = 0 :=
      isHarmonicOn_perronSolution G hconn infty hD_ne hinfty (fun y => -Φ y) v hv
    change laplacian G u v = laplacian G (Φ + ψ) v
    rw [laplacian_add]
    linarith [hu_pde v hv]
  · have hψ : ψ y = -Φ y :=
      perronSolution_eq_on_boundary G hconn infty hD_ne hinfty (fun z => -Φ z) y hy
    change u y = (Φ + ψ) y
    rw [hu_bdy y hy, Pi.add_apply, hψ, add_neg_cancel]

end PoissonProblem

/-! ### Non-Vacuity Witness and Erratum Counterexample -/

section Examples

private lemma pathGraph_three_neighborFinset_zero :
    (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
  ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]

private lemma pathGraph_three_neighborFinset_one :
    (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]

private lemma pathGraph_three_degree_zero : (SimpleGraph.pathGraph 3).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_three_neighborFinset_zero]; simp

private lemma pathGraph_three_degree_one : (SimpleGraph.pathGraph 3).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_three_neighborFinset_one]; simp

/-- Non-vacuity witness for `balayage_solves_poisson` on `SimpleGraph.pathGraph 3` with interior
`D = {0, 1}`, exterior vertex `infty = 2`, source `μ₀ = delta 0`, and alternating sweep
`seq n = n % 2`: the balayage limit equals `(2, 1, 0) = fundamentalSolution G 2 0`. -/
theorem pathGraph_three_balayage_witness :
    let G := SimpleGraph.pathGraph 3
    let D : Finset (Fin 3) := {0, 1}
    let μ₀ : Fin 3 → ℝ := delta 0
    let seq : ℕ → Fin 3 := fun n => if n % 2 = 0 then 0 else 1
    G.Connected ∧ (2 : Fin 3) ∉ D ∧ (∀ v, 0 ≤ μ₀ v) ∧ (∀ v ∉ D, μ₀ v = 0) ∧
      (∀ N : ℕ, (⋃ i ≥ N, ({seq i} : Set (Fin 3))) = (D : Set (Fin 3))) ∧
      balayageLimit G μ₀ seq 0 = 2 ∧
      balayageLimit G μ₀ seq 1 = 1 ∧
      balayageLimit G μ₀ seq 2 = 0 ∧
      balayageLimit G μ₀ seq = fundamentalSolution G 2 0 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  let D : Finset (Fin 3) := {0, 1}
  let seq : ℕ → Fin 3 := fun n => if n % 2 = 0 then 0 else 1
  have hinfty : (2 : Fin 3) ∉ D := by decide
  have hμ₀ : ∀ v : Fin 3, 0 ≤ delta 0 v := fun v => delta_nonneg 0 v
  have hsupp : ∀ v ∉ D, delta 0 v = 0 := fun v hv => by
    fin_cases v <;> simp_all [D]
  have hsweep : ∀ N : ℕ, (⋃ i ≥ N, ({seq i} : Set (Fin 3))) = (D : Set (Fin 3)) := by
    refine (iUnion_ge_singleton_eq_iff D seq).mpr ⟨fun n => ?_, fun N x hx => ?_⟩
    · dsimp [seq]
      split_ifs <;> simp [D]
    · have hx' : x = 0 ∨ x = 1 := by simpa [D] using hx
      rcases hx' with rfl | rfl
      · refine ⟨2 * N, by omega, ?_⟩
        simp [seq]
      · refine ⟨2 * N + 1, by omega, ?_⟩
        simp [seq]
  have hbal := balayage_solves_poisson (SimpleGraph.pathGraph 3) hconn 2 hinfty hμ₀ hsupp hsweep
  have hbdy : vertexBoundary (SimpleGraph.pathGraph 3) D = {2} := by
    ext w
    rw [mem_vertexBoundary_iff]
    fin_cases w <;> simp [D, SimpleGraph.pathGraph_adj]
  have hΦ_pde : ∀ v ∈ D, -laplacian (SimpleGraph.pathGraph 3)
      (fundamentalSolution (SimpleGraph.pathGraph 3) 2 0) v = delta 0 v := fun v hv =>
    neg_laplacian_fundamentalSolution hconn (by decide) (fun h => hinfty (h ▸ hv))
  have hΦ_bdy : ∀ y ∈ vertexBoundary (SimpleGraph.pathGraph 3) D,
      fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 y = 0 := fun y hy => by
    rw [hbdy, Finset.mem_singleton] at hy
    rw [hy, fundamentalSolution_infty]
  have huniq := hbal.2.2.2.2.1 (fundamentalSolution (SimpleGraph.pathGraph 3) 2 0) hΦ_pde hΦ_bdy
  have hlim_eq : balayageLimit (SimpleGraph.pathGraph 3) (delta 0) seq =
      fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 := by
    ext v
    fin_cases v
    · exact (huniq 0 (by simp [D])).symm
    · exact (huniq 1 (by simp [D])).symm
    · change balayageLimit (SimpleGraph.pathGraph 3) (delta 0) seq 2 =
        fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 2
      rw [hbal.2.2.2.1 2 hinfty, fundamentalSolution_infty]
  have h210 : IsFundamentalSolution (SimpleGraph.pathGraph 3) 2 0 ![2, 1, 0] := by
    refine ⟨rfl, fun v hv => ?_⟩
    fin_cases v
    · simp [laplacian_def, pathGraph_three_neighborFinset_zero, pathGraph_three_degree_zero]
      norm_num
    · simp [laplacian_def, pathGraph_three_neighborFinset_one, pathGraph_three_degree_one]
    · exact False.elim (hv rfl)
  have hΦ_vec : fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 = ![2, 1, 0] :=
    (eq_fundamentalSolution_of_isFundamentalSolution hconn (by decide) h210).symm
  refine ⟨hconn, hinfty, hμ₀, hsupp, hsweep, ?_, ?_, ?_, hlim_eq⟩
  · rw [hlim_eq, hΦ_vec]; rfl
  · rw [hlim_eq, hΦ_vec]; rfl
  · rw [hlim_eq, hΦ_vec]; rfl

private noncomputable def buggyMeasure : ℕ → Fin 3 → ℝ
  | 0 => delta 0
  | n + 1 => fun x =>
    let y : Fin 3 := if n % 2 = 0 then 0 else 1
    buggyMeasure n x + buggyMeasure n y *
      (if x = y then (-1 : ℝ)
        else if (SimpleGraph.pathGraph 3).Adj x y then
          1 / ((SimpleGraph.pathGraph 3).degree y : ℝ)
        else 0)

private noncomputable def buggyPotential : ℕ → Fin 3 → ℝ
  | 0 => 0
  | n + 1 => fun x =>
    let y : Fin 3 := if n % 2 = 0 then 0 else 1
    buggyPotential n x + buggyMeasure n y * delta y x

private lemma buggyMeasure_succ_even {n : ℕ} (hn : n % 2 = 0) (x : Fin 3) :
    buggyMeasure (n + 1) x = buggyMeasure n x + buggyMeasure n 0 *
      (if x = 0 then -1 else if (SimpleGraph.pathGraph 3).Adj x 0 then 1 else 0) := by
  have hy : (if n % 2 = 0 then (0 : Fin 3) else 1) = 0 :=
    ite_eq_left_iff.mpr fun h => False.elim (h hn)
  dsimp only [buggyMeasure]
  rw [hy, pathGraph_three_degree_zero]
  simp

private lemma buggyMeasure_succ_odd {n : ℕ} (hn : n % 2 ≠ 0) (x : Fin 3) :
    buggyMeasure (n + 1) x = buggyMeasure n x + buggyMeasure n 1 *
      (if x = 1 then -1 else if (SimpleGraph.pathGraph 3).Adj x 1 then (1 / 2 : ℝ) else 0) := by
  have hy : (if n % 2 = 0 then (0 : Fin 3) else 1) = 1 :=
    ite_eq_right_iff.mpr fun h => False.elim (hn h)
  dsimp only [buggyMeasure]
  rw [hy, pathGraph_three_degree_one]
  simp

private lemma buggyPotential_succ_even {n : ℕ} (hn : n % 2 = 0) (x : Fin 3) :
    buggyPotential (n + 1) x = buggyPotential n x + buggyMeasure n 0 * delta 0 x := by
  dsimp only [buggyPotential]
  simp [hn]

private lemma buggyPotential_succ_odd {n : ℕ} (hn : n % 2 ≠ 0) (x : Fin 3) :
    buggyPotential (n + 1) x = buggyPotential n x + buggyMeasure n 1 * delta 1 x := by
  dsimp only [buggyPotential]
  simp [hn]

private lemma buggy_even_odd (k : ℕ) :
    (buggyMeasure (2 * k) 0 = (1 / 2 : ℝ) ^ k ∧
      buggyMeasure (2 * k) 1 = 0 ∧
      buggyMeasure (2 * k) 2 = 1 - (1 / 2 : ℝ) ^ k ∧
      buggyMeasure (2 * k + 1) 0 = 0 ∧
      buggyMeasure (2 * k + 1) 1 = (1 / 2 : ℝ) ^ k ∧
      buggyMeasure (2 * k + 1) 2 = 1 - (1 / 2 : ℝ) ^ k) ∧
    (buggyPotential (2 * k) 0 = 2 - 2 * (1 / 2 : ℝ) ^ k ∧
      buggyPotential (2 * k) 1 = 2 - 2 * (1 / 2 : ℝ) ^ k ∧
      buggyPotential (2 * k) 2 = 0 ∧
      buggyPotential (2 * k + 1) 0 = 2 - (1 / 2 : ℝ) ^ k ∧
      buggyPotential (2 * k + 1) 1 = 2 - 2 * (1 / 2 : ℝ) ^ k ∧
      buggyPotential (2 * k + 1) 2 = 0) := by
  induction k with
  | zero =>
    have hμ00 : buggyMeasure 0 0 = 1 := delta_self 0
    have hμ01 : buggyMeasure 0 1 = 0 := delta_of_ne (by decide)
    have hμ02 : buggyMeasure 0 2 = 0 := delta_of_ne (by decide)
    have hμ10 : buggyMeasure 1 0 = 0 := by
      rw [buggyMeasure_succ_even (by norm_num)]; simp [hμ00]
    have hμ11 : buggyMeasure 1 1 = 1 := by
      rw [buggyMeasure_succ_even (by norm_num)]
      simp [hμ00, hμ01, SimpleGraph.pathGraph_adj]
    have hμ12 : buggyMeasure 1 2 = 0 := by
      rw [buggyMeasure_succ_even (by norm_num)]
      simp [hμ00, hμ02, SimpleGraph.pathGraph_adj]
    have hu00 : buggyPotential 0 0 = 0 := rfl
    have hu01 : buggyPotential 0 1 = 0 := rfl
    have hu02 : buggyPotential 0 2 = 0 := rfl
    have hu10 : buggyPotential 1 0 = 1 := by
      rw [buggyPotential_succ_even (by norm_num), hu00, hμ00, delta_self]; norm_num
    have hu11 : buggyPotential 1 1 = 0 := by
      rw [buggyPotential_succ_even (by norm_num), hu01, delta_of_ne (by decide)]; norm_num
    have hu12 : buggyPotential 1 2 = 0 := by
      rw [buggyPotential_succ_even (by norm_num), hu02, delta_of_ne (by decide)]; norm_num
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp_all
    norm_num
  | succ k ih =>
    rcases ih with ⟨⟨hμe0, hμe1, hμe2, hμo0, hμo1, hμo2⟩, ⟨hue0, hue1, hue2, huo0, huo1, huo2⟩⟩
    have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have heven : (2 * (k + 1)) % 2 = 0 := by omega
    have hμe0' : buggyMeasure (2 * (k + 1)) 0 = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hsucc, buggyMeasure_succ_odd hodd 0, hμo0, hμo1]
      simp [SimpleGraph.pathGraph_adj, pow_succ]
    have hμe1' : buggyMeasure (2 * (k + 1)) 1 = 0 := by
      rw [hsucc, buggyMeasure_succ_odd hodd 1, hμo1]
      norm_num
    have hμe2' : buggyMeasure (2 * (k + 1)) 2 = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hsucc, buggyMeasure_succ_odd hodd 2, hμo1, hμo2]
      simp [SimpleGraph.pathGraph_adj, pow_succ]
      ring
    have hue0' : buggyPotential (2 * (k + 1)) 0 = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hsucc, buggyPotential_succ_odd hodd 0, huo0, delta_of_ne (by decide), pow_succ]
      ring
    have hue1' : buggyPotential (2 * (k + 1)) 1 = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hsucc, buggyPotential_succ_odd hodd 1, huo1, hμo1, delta_self, pow_succ]
      ring
    have hue2' : buggyPotential (2 * (k + 1)) 2 = 0 := by
      rw [hsucc, buggyPotential_succ_odd hodd 2, huo2, delta_of_ne (by decide), mul_zero, add_zero]
    have hμo0' : buggyMeasure (2 * (k + 1) + 1) 0 = 0 := by
      rw [buggyMeasure_succ_even heven 0, hμe0']
      norm_num
    have hμo1' : buggyMeasure (2 * (k + 1) + 1) 1 = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [buggyMeasure_succ_even heven 1, hμe0', hμe1']
      simp [SimpleGraph.pathGraph_adj]
    have hμo2' : buggyMeasure (2 * (k + 1) + 1) 2 = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
      rw [buggyMeasure_succ_even heven 2, hμe0', hμe2']
      simp [SimpleGraph.pathGraph_adj]
    have huo0' : buggyPotential (2 * (k + 1) + 1) 0 = 2 - (1 / 2 : ℝ) ^ (k + 1) := by
      rw [buggyPotential_succ_even heven 0, hue0', hμe0', delta_self]
      ring
    have huo1' : buggyPotential (2 * (k + 1) + 1) 1 = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [buggyPotential_succ_even heven 1, hue1', delta_of_ne (by decide), mul_zero, add_zero]
    have huo2' : buggyPotential (2 * (k + 1) + 1) 2 = 0 := by
      rw [buggyPotential_succ_even heven 2, hue2', delta_of_ne (by decide), mul_zero, add_zero]
    exact ⟨⟨hμe0', hμe1', hμe2', hμo0', hμo1', hμo2'⟩, ⟨hue0', hue1', hue2', huo0', huo1', huo2'⟩⟩

/-- Explicit counterexample on `SimpleGraph.pathGraph 3` showing that replacing
`laplacian G (delta (seq n)) x` (`1 / #∂{x}`) by `1 / #∂{seq n}` in the balayage recursion
violates `-Δ u_1 = μ_0 - μ_1` at step `1` and causes `u_n` to converge to `![2, 2, 0]` (solving
`-Δ u = δ_1`) rather than the true Poisson solution `![2, 1, 0]` (solving `-Δ u = δ_0`). -/
theorem pathGraph_three_balayage_denominator_counterexample :
    let G := SimpleGraph.pathGraph 3
    let seq : ℕ → Fin 3 := fun n => if n % 2 = 0 then 0 else 1
    let μ' : ℕ → Fin 3 → ℝ := Nat.rec (delta 0) fun n μ x =>
      μ x + μ (seq n) * (if x = seq n then -1
        else if G.Adj x (seq n) then 1 / (G.degree (seq n) : ℝ)
        else 0)
    let u' : ℕ → Fin 3 → ℝ := Nat.rec 0 fun n u x =>
      u x + μ' n (seq n) * delta (seq n) x
    laplacian G (delta 0) 1 ≠ 1 / (G.degree 0 : ℝ) ∧
      -laplacian G (u' 1) 1 ≠ delta 0 1 - μ' 1 1 ∧
      (∀ v : Fin 3, Filter.Tendsto (fun n => u' n v) Filter.atTop
        (nhds ((![2, 2, 0] : Fin 3 → ℝ) v))) ∧
      -laplacian G (![2, 2, 0] : Fin 3 → ℝ) 0 ≠ delta 0 0 := by
  intro G seq μ' u'
  have hμ'_eq : μ' = buggyMeasure := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext x
      change μ' n x + μ' n (seq n) * _ = buggyMeasure (n + 1) x
      rw [ih]
      rfl
  have hu'_eq : u' = buggyPotential := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      ext x
      change u' n x + μ' n (seq n) * delta (seq n) x = buggyPotential (n + 1) x
      rw [ih, hμ'_eq]
      rfl
  have h1 : laplacian G (delta 0) 1 ≠ 1 / (G.degree 0 : ℝ) := by
    rw [laplacian_delta_of_adj G (by simp [G, SimpleGraph.pathGraph_adj]),
      pathGraph_three_degree_zero, pathGraph_three_degree_one]
    norm_num
  have h2 : -laplacian G (u' 1) 1 ≠ delta 0 1 - μ' 1 1 := by
    rw [hu'_eq, hμ'_eq]
    obtain ⟨⟨_, _, _, _, hμ11, _⟩, ⟨_, _, _, hu10, hu11, hu12⟩⟩ := buggy_even_odd 0
    have hμ11' : buggyMeasure 1 1 = 1 := by simpa using hμ11
    have hu10' : buggyPotential 1 0 = 1 := by
      have hu10'' : buggyPotential 1 0 = 2 - 1 := by simpa using hu10
      linarith
    have hu11' : buggyPotential 1 1 = 0 := by simpa using hu11
    have hu12' : buggyPotential 1 2 = 0 := hu12
    rw [laplacian_def, pathGraph_three_neighborFinset_one, pathGraph_three_degree_one,
      delta_of_ne (by decide)]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hu10', hu11', hu12', hμ11']
    norm_num
  have h3 : ∀ v : Fin 3, Filter.Tendsto (fun n => u' n v) Filter.atTop
      (nhds ((![2, 2, 0] : Fin 3 → ℝ) v)) := by
    rw [hu'_eq]
    have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n / 2)) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hdiv : Filter.Tendsto (fun n : ℕ => n / 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
      exact hpow.comp hdiv
    have hlow : Filter.Tendsto (fun n : ℕ => 2 - 2 * (1 / 2 : ℝ) ^ (n / 2))
        Filter.atTop (nhds 2) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hhalf.const_mul (2 : ℝ))
      simpa using h
    intro v
    fin_cases v
    · change Filter.Tendsto (fun n => buggyPotential n 0) Filter.atTop (nhds 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro n
        dsimp only
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · have hk : (2 * k) / 2 = k := by omega
          rw [hk, (buggy_even_odd k).2.1]
        · have hk : (2 * k + 1) / 2 = k := by omega
          rw [hk, (buggy_even_odd k).2.2.2.2.1]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
      · intro n
        dsimp only
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [(buggy_even_odd k).2.1]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
        · rw [(buggy_even_odd k).2.2.2.2.1]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
    · change Filter.Tendsto (fun n => buggyPotential n 1) Filter.atTop (nhds 2)
      have hfun : (fun n : ℕ => buggyPotential n 1) =
          fun n : ℕ => 2 - 2 * (1 / 2 : ℝ) ^ (n / 2) := by
        ext n
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · have hk : (2 * k) / 2 = k := by omega
          rw [hk, (buggy_even_odd k).2.2.1]
        · have hk : (2 * k + 1) / 2 = k := by omega
          rw [hk, (buggy_even_odd k).2.2.2.2.2.1]
      rw [hfun]
      exact hlow
    · change Filter.Tendsto (fun n => buggyPotential n 2) Filter.atTop (nhds 0)
      have hfun : (fun n : ℕ => buggyPotential n 2) = fun _ => 0 := by
        ext n
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact (buggy_even_odd k).2.2.2.1
        · exact (buggy_even_odd k).2.2.2.2.2.2
      rw [hfun]
      exact tendsto_const_nhds
  have h4 : -laplacian G (![2, 2, 0] : Fin 3 → ℝ) 0 ≠ delta 0 0 := by
    simp [G, laplacian_def, pathGraph_three_neighborFinset_zero, pathGraph_three_degree_zero]
  exact ⟨h1, h2, h3, h4⟩

end Examples

end Papers.arxiv_2505_17289
