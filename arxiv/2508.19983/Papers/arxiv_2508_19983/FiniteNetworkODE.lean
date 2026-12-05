module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_19983.Parameters

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-State Kinetic Proofreading ODE Dynamics and Conservation

This module formalizes the finite-$N$ chemical reaction network ODE dynamics, nonnegative orthant
invariance, mass dissipation, repaired cumulative probability conservation law, and Section 2.1
erratum counterexample from E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in
stochastic kinetic proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.StateN`, `Papers.arxiv_2508_19983.stateS`,
  `Papers.arxiv_2508_19983.stateC`, `Papers.arxiv_2508_19983.totalMassN`,
  `Papers.arxiv_2508_19983.initStateN`: state space $\mathbb{R}^{N+2}$ indexed by free ligand
  $S$ and complexes $C_0, \dots, C_N$, total mass $M(t)$, and initial state $(1, 0, \dots, 0)$.
- `Papers.arxiv_2508_19983.kineticFieldN`, `Papers.arxiv_2508_19983.solN`: bounded linear ODE
  vector field and global unique solution on $[0, \infty)$.
- `Papers.arxiv_2508_19983.solN_mem_nonnegOrthant`: forward invariance of the nonnegative orthant
  for $\alpha \ge 0$.
- `Papers.arxiv_2508_19983.hasDerivAt_totalMassN`,
  `Papers.arxiv_2508_19983.totalMassN_solN_le_exp`,
  `Papers.arxiv_2508_19983.probConservationN`,
  `Papers.arxiv_2508_19983.writtenProbConservation_erratum`: mass dissipation ODE, exponential
  bound $0 \le M(t) \le e^{-\mu t}$, cumulative probability conservation on $[0, t]$, and
  counterexample to the written instantaneous identity.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 2.1: ODE system `\eqref{ODEs}` (`kineticFieldN`, `solN`), total
  mass `\eqref{def M}` (`totalMassN`), and mass dissipation `\eqref{mass}`
  (`hasDerivAt_totalMassN`).

## Formalization Notes

In Section 2.1 (lines 358–374 of `main.tex`), the instantaneous output flux
$R(t) = \alpha e^\Delta n_N(t)$ and signed degradation rate $p_{\mathrm{deg}}(t) = -\mu M(t)$
are summed with $M(t)$ as $p_{\mathrm{deg}}(t) + R(t) + M(t) = 1$, which fails already at $t = 0$
whenever $\mu > 0$ (`writtenProbConservation_erratum`). Integrating `\eqref{mass}` gives the true
cumulative probability conservation identity
$\mu \int_0^t M(s)\,ds + \alpha e^\Delta \int_0^t n_N(s)\,ds + M(t) = 1$ (`probConservationN`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2508_19983

/-! ### State Space, Coordinates, and Total Mass -/

section StateSpace

/-- State space $\mathbb{R}^{N+2}$ for the $N$-step proofreading network, with `none` indexing
free ligand $S$ and `some k` indexing phosphorylated complex $C_k$ ($0 \le k \le N$). -/
abbrev StateN (N : ℕ) := EuclideanSpace ℝ (Option (Fin (N + 1)))

/-- Free ligand probability/concentration $n_S$ of a state vector `x : StateN N`. -/
@[expose] def stateS {N : ℕ} (x : StateN N) : ℝ := x none

/-- Defining equality for `stateS`. -/
theorem stateS_def {N : ℕ} (x : StateN N) : stateS x = x none := rfl

@[simp, grind =]
theorem stateS_apply {N : ℕ} (f : Option (Fin (N + 1)) → ℝ) :
    stateS (WithLp.toLp 2 f : StateN N) = f none := rfl

/-- Complex concentration $n_k$ ($0 \le k \le N$) of a state vector `x : StateN N`. -/
@[expose] def stateC {N : ℕ} (x : StateN N) (k : Fin (N + 1)) : ℝ := x (some k)

/-- Defining equality for `stateC`. -/
theorem stateC_def {N : ℕ} (x : StateN N) (k : Fin (N + 1)) : stateC x k = x (some k) := rfl

@[simp, grind =]
theorem stateC_apply {N : ℕ} (f : Option (Fin (N + 1)) → ℝ) (k : Fin (N + 1)) :
    stateC (WithLp.toLp 2 f : StateN N) k = f (some k) := rfl

/-- Extensionality characterization on `StateN N` in terms of `stateS` and `stateC`. -/
theorem stateN_ext_iff {N : ℕ} {x y : StateN N} :
    x = y ↔ stateS x = stateS y ∧ ∀ k : Fin (N + 1), stateC x k = stateC y k := by
  rw [PiLp.ext_iff, Option.forall]; rfl

/-- Total ligand mass $M = n_S + \sum_{k=0}^N n_k$ in the finite-$N$ network. -/
@[expose] def totalMassN {N : ℕ} (x : StateN N) : ℝ :=
  stateS x + ∑ k : Fin (N + 1), stateC x k

/-- Defining equality for `totalMassN`. -/
theorem totalMassN_def {N : ℕ} (x : StateN N) :
    totalMassN x = stateS x + ∑ k : Fin (N + 1), stateC x k := rfl

/-- `totalMassN x` equals the sum of all coordinates of `x`. -/
theorem totalMassN_eq_sum {N : ℕ} (x : StateN N) :
    totalMassN x = ∑ i : Option (Fin (N + 1)), x i := by
  rw [totalMassN_def, Fintype.sum_option]; rfl

/-- Total mass is nonnegative on the nonnegative orthant. -/
theorem totalMassN_nonneg_of_mem_nonnegOrthant {N : ℕ} {x : StateN N}
    (hx : x ∈ ODE.nonnegOrthant (Option (Fin (N + 1)))) : 0 ≤ totalMassN x := by
  rw [totalMassN_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hx i

/-- On the nonnegative orthant, Euclidean norm is bounded by total mass. -/
theorem norm_le_totalMassN_of_mem_nonnegOrthant {N : ℕ} {x : StateN N}
    (hx : x ∈ ODE.nonnegOrthant (Option (Fin (N + 1)))) : ‖x‖ ≤ totalMassN x :=
  ODE.norm_le_of_mem_massSimplex (totalMassN_nonneg_of_mem_nonnegOrthant hx)
    ⟨hx, (totalMassN_eq_sum x).symm⟩

/-- Initial state $n(0) = (1, 0, \dots, 0)$ with unit free ligand and zero complexes. -/
@[expose] def initStateN (N : ℕ) : StateN N :=
  WithLp.toLp 2 (fun i ↦ Option.elim i (1 : ℝ) (fun _ ↦ 0))

/-- Defining equality for `initStateN`. -/
theorem initStateN_def (N : ℕ) :
    initStateN N = WithLp.toLp 2 (fun i ↦ Option.elim i (1 : ℝ) (fun _ ↦ 0)) := rfl

@[simp, grind =]
theorem stateS_initStateN (N : ℕ) : stateS (initStateN N) = 1 := rfl

@[simp, grind =]
theorem stateC_initStateN (N : ℕ) (k : Fin (N + 1)) : stateC (initStateN N) k = 0 := rfl

@[simp, grind =]
theorem totalMassN_initStateN (N : ℕ) : totalMassN (initStateN N) = 1 := by
  simp [totalMassN_def]

/-- The initial state lies in the nonnegative orthant. -/
theorem initStateN_mem_nonnegOrthant (N : ℕ) :
    initStateN N ∈ ODE.nonnegOrthant (Option (Fin (N + 1))) := by
  intro i; cases i <;> simp [initStateN_def]

end StateSpace

/-! ### Kinetic Proofreading ODE Operator -/

section KineticOperator

/-- Bounded linear ODE operator on `StateN N` defining the finite-$N$ kinetic proofreading
system. -/
@[expose] noncomputable def kineticFieldN (N : ℕ) (α E Δ σ μ : ℝ) : StateN N →L[ℝ] StateN N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ match i with
        | none => -(1 + seriesSN E N + μ) * stateS x + Real.exp σ * ∑ k : Fin (N + 1), stateC x k
        | some k => stateS x * Real.exp (-(k : ℝ) * E) -
            (Real.exp σ + α * Real.exp Δ + μ) * stateC x k +
            (if hk : 0 < (k : ℕ) then
              α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - α * Real.exp E * stateC x k
            else 0) +
            (if hkN : (k : ℕ) < N then
              α * Real.exp E * stateC x ⟨(k : ℕ) + 1, by omega⟩ else 0)
      map_add' := fun x y ↦ by
        ext i; cases i with
        | none => simp [stateS_def, stateC_def, Finset.sum_add_distrib]; ring
        | some k => simp only [PiLp.add_apply, stateS_def, stateC_def]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i; cases i with
        | none => simp [stateS_def, stateC_def, ← Finset.mul_sum]; ring
        | some k =>
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, stateS_def, stateC_def]
          split_ifs <;> ring }

@[simp, grind =]
theorem stateS_kineticFieldN (N : ℕ) (α E Δ σ μ : ℝ) (x : StateN N) :
    stateS (kineticFieldN N α E Δ σ μ x) =
      -(1 + seriesSN E N + μ) * stateS x + Real.exp σ * ∑ k : Fin (N + 1), stateC x k := rfl

theorem stateC_kineticFieldN (N : ℕ) (α E Δ σ μ : ℝ) (x : StateN N) (k : Fin (N + 1)) :
    stateC (kineticFieldN N α E Δ σ μ x) k =
      stateS x * Real.exp (-(k : ℝ) * E) - (Real.exp σ + α * Real.exp Δ + μ) * stateC x k +
        (if hk : 0 < (k : ℕ) then
          α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - α * Real.exp E * stateC x k
        else 0) +
        (if hkN : (k : ℕ) < N then
          α * Real.exp E * stateC x ⟨(k : ℕ) + 1, by omega⟩
        else 0) := rfl

/-- Complex $C_0$ component of `kineticFieldN` when $N > 0$. -/
theorem stateC_kineticFieldN_zero {N : ℕ} (hN : 0 < N) (α E Δ σ μ : ℝ) (x : StateN N) :
    stateC (kineticFieldN N α E Δ σ μ x) ⟨0, Nat.succ_pos N⟩ =
      stateS x - Real.exp σ * stateC x ⟨0, Nat.succ_pos N⟩ +
        α * Real.exp E * stateC x ⟨1, Nat.succ_lt_succ hN⟩ -
        α * Real.exp Δ * stateC x ⟨0, Nat.succ_pos N⟩ - μ * stateC x ⟨0, Nat.succ_pos N⟩ := by
  rw [stateC_kineticFieldN]
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, lt_self_iff_false,
    ↓reduceDIte, hN, zero_add]
  ring

/-- Interior complex $C_k$ ($1 \le k < N$) component of `kineticFieldN`. -/
theorem stateC_kineticFieldN_interior {N : ℕ} (α E Δ σ μ : ℝ) (x : StateN N)
    {k : Fin (N + 1)} (hk0 : 0 < (k : ℕ)) (hkN : (k : ℕ) < N) :
    stateC (kineticFieldN N α E Δ σ μ x) k =
      stateS x * Real.exp (-(k : ℝ) * E) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * stateC x k +
        α * Real.exp E * stateC x ⟨(k : ℕ) + 1, by omega⟩ +
        α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - μ * stateC x k := by
  rw [stateC_kineticFieldN]; simp only [hk0, ↓reduceDIte, hkN]; ring

/-- Terminal complex $C_N$ component of `kineticFieldN` when $N > 0$. -/
theorem stateC_kineticFieldN_last {N : ℕ} (hN : 0 < N) (α E Δ σ μ : ℝ) (x : StateN N) :
    stateC (kineticFieldN N α E Δ σ μ x) ⟨N, Nat.lt_succ_self N⟩ =
      stateS x * Real.exp (-(N : ℝ) * E) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * stateC x ⟨N, Nat.lt_succ_self N⟩ +
        α * Real.exp Δ * stateC x ⟨N - 1, by omega⟩ - μ * stateC x ⟨N, Nat.lt_succ_self N⟩ := by
  rw [stateC_kineticFieldN]; simp only [hN, ↓reduceDIte, lt_self_iff_false, add_zero]; ring

private lemma sum_attachment_eq (N : ℕ) (E : ℝ) :
    ∑ k : Fin (N + 1), Real.exp (-(k : ℝ) * E) = 1 + seriesSN E N := by
  rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero,
    seriesSN_def]
  congr 1
  refine Finset.sum_bij' (fun (k : Fin N) _ ↦ (k : ℕ) + 1)
    (fun m hm ↦ (⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin N)) ?_ ?_ ?_ ?_ ?_
  · intro k _; rw [Finset.mem_Icc]; exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt k.isLt⟩
  · intro m _; exact Finset.mem_univ _
  · intro k _; ext; simp
  · intro m hm; rw [Finset.mem_Icc] at hm; dsimp; omega
  · intro k _; simp

private lemma sum_dite_prev_eq (N : ℕ) (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), (if hk : 0 < (k : ℕ) then f ⟨(k : ℕ) - 1, by omega⟩ else 0) =
      ∑ k : Fin (N + 1), f k - f ⟨N, Nat.lt_succ_self N⟩ := by
  rw [Fin.sum_univ_castSucc (n := N) (fun k ↦ f k)]
  have h1 : ∑ k : Fin (N + 1), (if hk : 0 < (k : ℕ) then f ⟨(k : ℕ) - 1, by omega⟩ else 0) =
      ∑ k : Fin N, f k.castSucc := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
  rw [h1]; exact (add_sub_cancel_right _ _).symm

private lemma sum_dite_next_eq (N : ℕ) (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin (N + 1), (if hkN : (k : ℕ) < N then f ⟨(k : ℕ) + 1, by omega⟩ else 0) =
      ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then f k else 0) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, add_zero,
    Fin.val_zero, ite_false, zero_add, Fin.val_succ, Nat.succ_pos, ite_true]
  exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- Exact total-mass dissipation identity for the ODE vector field `kineticFieldN`. -/
theorem totalMassN_kineticFieldN (N : ℕ) (α E Δ σ μ : ℝ) (x : StateN N) :
    totalMassN (kineticFieldN N α E Δ σ μ x) =
      -α * Real.exp Δ * stateC x ⟨N, Nat.lt_succ_self N⟩ - μ * totalMassN x := by
  rw [totalMassN_def, stateS_kineticFieldN]
  have hp : (∑ k : Fin (N + 1), (if hk : 0 < (k : ℕ) then
      α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - α * Real.exp E * stateC x k else 0)) =
      α * Real.exp Δ * (∑ k : Fin (N + 1), stateC x k - stateC x ⟨N, Nat.lt_succ_self N⟩) -
        α * Real.exp E * ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then stateC x k else 0) := by
    rw [show (∑ k : Fin (N + 1), (if hk : 0 < (k : ℕ) then
        α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - α * Real.exp E * stateC x k else 0)) =
        (∑ k : Fin (N + 1),
          if hk : 0 < (k : ℕ) then α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ else 0) -
        (∑ k : Fin (N + 1), if 0 < (k : ℕ) then α * Real.exp E * stateC x k else 0) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring,
      show (∑ k : Fin (N + 1),
        if hk : 0 < (k : ℕ) then α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ else 0) =
        α * Real.exp Δ * (∑ k : Fin (N + 1), stateC x k - stateC x ⟨N, Nat.lt_succ_self N⟩) from by
        rw [← sum_dite_prev_eq N (fun k ↦ stateC x k), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring,
      show (∑ k : Fin (N + 1), if 0 < (k : ℕ) then α * Real.exp E * stateC x k else 0) =
        α * Real.exp E * ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then stateC x k else 0) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring]
  have hn : (∑ k : Fin (N + 1),
      if hkN : (k : ℕ) < N then α * Real.exp E * stateC x ⟨(k : ℕ) + 1, by omega⟩ else 0) =
      α * Real.exp E * ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then stateC x k else 0) := by
    rw [← sum_dite_next_eq N (fun k ↦ stateC x k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hC : ∑ k : Fin (N + 1), stateC (kineticFieldN N α E Δ σ μ x) k =
      stateS x * (1 + seriesSN E N) -
        (Real.exp σ + α * Real.exp Δ + μ) * ∑ k : Fin (N + 1), stateC x k +
        (α * Real.exp Δ * (∑ k : Fin (N + 1), stateC x k - stateC x ⟨N, Nat.lt_succ_self N⟩) -
          α * Real.exp E * ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then stateC x k else 0)) +
        α * Real.exp E * ∑ k : Fin (N + 1), (if 0 < (k : ℕ) then stateC x k else 0) := by
    simp_rw [stateC_kineticFieldN, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_attachment_eq]
    rw [hp, hn]
  rw [hC, totalMassN_def]; ring

/-- `kineticFieldN` points inward on every boundary face of `ODE.nonnegOrthant` when
$\alpha \ge 0$. -/
theorem kineticFieldN_inward {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ) :
    ∀ x ∈ ODE.nonnegOrthant (Option (Fin (N + 1))),
      ∀ i : Option (Fin (N + 1)), x i = 0 → 0 ≤ kineticFieldN N α E Δ σ μ x i := by
  intro x hx i hxi
  cases i with
  | none =>
    change 0 ≤ stateS (kineticFieldN N α E Δ σ μ x)
    have hxs : stateS x = 0 := hxi
    rw [stateS_kineticFieldN, hxs, mul_zero, zero_add]
    exact mul_nonneg (Real.exp_pos σ).le (Finset.sum_nonneg fun k _ ↦ hx (some k))
  | some k =>
    change 0 ≤ stateC (kineticFieldN N α E Δ σ μ x) k
    have hxk : stateC x k = 0 := hxi
    rw [stateC_kineticFieldN]
    have h1 : 0 ≤ stateS x * Real.exp (-(k : ℝ) * E) := mul_nonneg (hx none) (Real.exp_pos _).le
    have h2 : 0 ≤ (if hk : 0 < (k : ℕ) then
        α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ -
          α * Real.exp E * stateC x k else 0) := by
      split_ifs
      · rw [hxk, mul_zero, sub_zero]
        exact mul_nonneg (mul_nonneg hα (Real.exp_pos Δ).le) (hx (some _))
      · exact le_rfl
    have h3 : 0 ≤ (if hkN : (k : ℕ) < N then
        α * Real.exp E * stateC x ⟨(k : ℕ) + 1, by omega⟩ else 0) := by
      split_ifs
      · exact mul_nonneg (mul_nonneg hα (Real.exp_pos E).le) (hx (some _))
      · exact le_rfl
    have h2' : 0 ≤ (if hk : 0 < (k : ℕ) then
        α * Real.exp Δ * stateC x ⟨(k : ℕ) - 1, by omega⟩ - α * Real.exp E * 0 else 0) := by
      simpa [hxk] using h2
    rw [hxk, mul_zero, sub_zero]
    exact add_nonneg (add_nonneg h1 h2') h3

/-- M-matrix injectivity: `kineticFieldN N α E Δ σ μ` is injective whenever $\alpha \ge 0$ and
$\mu > 0$. -/
theorem kineticFieldN_injective {N : ℕ} {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (E Δ σ : ℝ) :
    Function.Injective (kineticFieldN N α E Δ σ μ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  let vAbs : StateN N := WithLp.toLp 2 (fun i ↦ |v i|)
  have hvAbs_mem : vAbs ∈ ODE.nonnegOrthant (Option (Fin (N + 1))) := fun i ↦ abs_nonneg (v i)
  have hS0 : stateS (kineticFieldN N α E Δ σ μ v) = 0 := by rw [hv]; rfl
  have hC0 : ∀ k : Fin (N + 1), stateC (kineticFieldN N α E Δ σ μ v) k = 0 := fun k ↦ by
    rw [hv]; rfl
  have hS_nonneg : 0 ≤ stateS (kineticFieldN N α E Δ σ μ vAbs) := by
    rw [stateS_kineticFieldN]
    have hS_eq : (1 + seriesSN E N + μ) * stateS v =
        Real.exp σ * ∑ k : Fin (N + 1), stateC v k := by
      rw [stateS_kineticFieldN] at hS0; linarith
    have h1 : 0 ≤ 1 + seriesSN E N + μ := by linarith [seriesSN_nonneg E N]
    have h2 : (1 + seriesSN E N + μ) * |stateS v| ≤
        Real.exp σ * ∑ k : Fin (N + 1), |stateC v k| := by
      calc
        (1 + seriesSN E N + μ) * |stateS v|
        _ = |(1 + seriesSN E N + μ) * stateS v| := by rw [abs_mul, abs_of_nonneg h1]
        _ = |Real.exp σ * ∑ k : Fin (N + 1), stateC v k| := by rw [hS_eq]
        _ = Real.exp σ * |∑ k : Fin (N + 1), stateC v k| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos σ)]
        _ ≤ Real.exp σ * ∑ k : Fin (N + 1), |stateC v k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos σ).le
    have hSA : stateS vAbs = |stateS v| := rfl
    have hCA : ∀ k, stateC vAbs k = |stateC v k| := fun _ ↦ rfl
    simp_rw [hSA, hCA]; linarith
  have hC_nonneg : ∀ k : Fin (N + 1), 0 ≤ stateC (kineticFieldN N α E Δ σ μ vAbs) k := by
    intro k
    have hk0 := hC0 k
    rw [stateC_kineticFieldN] at hk0 ⊢
    let diag : ℝ := Real.exp σ + α * Real.exp Δ + μ +
      (if 0 < (k : ℕ) then α * Real.exp E else 0)
    have hdiag : 0 ≤ diag := by dsimp [diag]; split_ifs <;> positivity
    let off : ℝ := stateS v * Real.exp (-(k : ℝ) * E) +
      (if hk : 0 < (k : ℕ) then α * Real.exp Δ * stateC v ⟨(k : ℕ) - 1, by omega⟩ else 0) +
      (if hkN : (k : ℕ) < N then α * Real.exp E * stateC v ⟨(k : ℕ) + 1, by omega⟩ else 0)
    have hoff_eq : diag * stateC v k = off := by
      dsimp [diag, off] at hk0 ⊢; split_ifs at hk0 ⊢ <;> linarith
    have hSA : stateS vAbs = |stateS v| := rfl
    have hCA : ∀ j, stateC vAbs j = |stateC v j| := fun _ ↦ rfl
    have hoff_le : |off| ≤ stateS vAbs * Real.exp (-(k : ℝ) * E) +
        (if hk : 0 < (k : ℕ) then α * Real.exp Δ * stateC vAbs ⟨(k : ℕ) - 1, by omega⟩ else 0) +
        (if hkN : (k : ℕ) < N then
          α * Real.exp E * stateC vAbs ⟨(k : ℕ) + 1, by omega⟩ else 0) := by
      dsimp [off]; simp_rw [hSA, hCA]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      · split_ifs
        · rw [abs_mul, abs_of_nonneg (mul_nonneg hα (Real.exp_pos Δ).le)]
        · simp
      · split_ifs
        · rw [abs_mul, abs_of_nonneg (mul_nonneg hα (Real.exp_pos E).le)]
        · simp
    have hdiag_le : diag * stateC vAbs k ≤
        stateS vAbs * Real.exp (-(k : ℝ) * E) +
        (if hk : 0 < (k : ℕ) then α * Real.exp Δ * stateC vAbs ⟨(k : ℕ) - 1, by omega⟩ else 0) +
        (if hkN : (k : ℕ) < N then
          α * Real.exp E * stateC vAbs ⟨(k : ℕ) + 1, by omega⟩ else 0) := by
      calc
        diag * stateC vAbs k
        _ = |diag * stateC v k| := by
            change diag * |stateC v k| = _; rw [abs_mul, abs_of_nonneg hdiag]
        _ = |off| := by rw [hoff_eq]
        _ ≤ _ := hoff_le
    dsimp [diag] at hdiag_le; split_ifs at hdiag_le ⊢ <;> linarith
  have hmass_nonneg : 0 ≤ totalMassN (kineticFieldN N α E Δ σ μ vAbs) :=
    add_nonneg hS_nonneg (Finset.sum_nonneg fun k _ ↦ hC_nonneg k)
  rw [totalMassN_kineticFieldN] at hmass_nonneg
  have hN_nonneg : 0 ≤ α * Real.exp Δ * stateC vAbs ⟨N, Nat.lt_succ_self N⟩ :=
    mul_nonneg (mul_nonneg hα (Real.exp_pos Δ).le) (hvAbs_mem (some _))
  have hmass_zero : totalMassN vAbs = 0 :=
    le_antisymm (by nlinarith) (totalMassN_nonneg_of_mem_nonnegOrthant hvAbs_mem)
  have hvAbs_zero : vAbs = 0 := norm_eq_zero.mp <|
    le_antisymm ((norm_le_totalMassN_of_mem_nonnegOrthant hvAbs_mem).trans hmass_zero.le)
      (norm_nonneg _)
  ext i
  exact abs_eq_zero.mp (by simpa [vAbs] using PiLp.ext_iff.mp hvAbs_zero i)

end KineticOperator

/-! ### Global Solution, Orthant Invariance, and Mass Dissipation -/

section GlobalDynamics

private lemma exists_solOn_Icc (N : ℕ) (α E Δ σ μ : ℝ) (m : ℕ) :
    ∃ x : ℝ → StateN N,
      ContinuousOn x (Icc 0 (m : ℝ)) ∧ x 0 = initStateN N ∧
      (∀ t ∈ Icc 0 (m : ℝ),
        HasDerivWithinAt x (kineticFieldN N α E Δ σ μ (x t)) (Icc 0 (m : ℝ)) t) ∧
      (∀ t ∈ Ioo 0 (m : ℝ), HasDerivAt x (kineticFieldN N α E Δ σ μ (x t)) t) ∧
      ∀ y : ℝ → StateN N, ContinuousOn y (Icc 0 (m : ℝ)) → y 0 = initStateN N →
        (∀ t ∈ Ioo 0 (m : ℝ), HasDerivAt y (kineticFieldN N α E Δ σ μ (y t)) t) →
        EqOn y x (Icc 0 (m : ℝ)) := by
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, -, hx_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz
      (v := fun _ ↦ (kineticFieldN N α E Δ σ μ : StateN N → StateN N))
      (a := (0 : ℝ)) (b := (m : ℝ)) (Nat.cast_nonneg m)
      (L := ‖kineticFieldN N α E Δ σ μ‖₊)
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ (kineticFieldN N α E Δ σ μ).lipschitzWith)
      (initStateN N)
  exact ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, hx_uniq⟩

/-- Global unique solution $t \mapsto (n_S(t), n_0(t), \dots, n_N(t))$ on $[0, \infty)$ to the
finite-$N$ kinetic proofreading ODE system with initial state `initStateN N`. -/
noncomputable def solN (N : ℕ) (α E Δ σ μ : ℝ) (t : ℝ) : StateN N :=
  if 0 ≤ t then Classical.choose (exists_solOn_Icc N α E Δ σ μ (Nat.ceil t)) t else initStateN N

private lemma solN_eqOn_Icc (N : ℕ) (α E Δ σ μ : ℝ) (m : ℕ) :
    EqOn (solN N α E Δ σ μ) (Classical.choose (exists_solOn_Icc N α E Δ σ μ m))
      (Icc 0 (m : ℝ)) := by
  intro t ht
  rw [solN]
  split_ifs with h0
  · let M := max (Nat.ceil t) m
    let xM := Classical.choose (exists_solOn_Icc N α E Δ σ μ M)
    have hxM := Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ M)
    have hxC := Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ (Nat.ceil t))
    have hxm := Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ m)
    have h1 : xM t = Classical.choose (exists_solOn_Icc N α E Δ σ μ (Nat.ceil t)) t :=
      hxC.2.2.2.2 xM
        (hxM.1.mono (Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_left _ _)))) hxM.2.1
        (fun s hs ↦ hxM.2.2.2.1 s (Ioo_subset_Ioo_right (Nat.cast_le.mpr (le_max_left _ _)) hs))
        ⟨ht.1, Nat.le_ceil t⟩
    have h2 : xM t = Classical.choose (exists_solOn_Icc N α E Δ σ μ m) t :=
      hxm.2.2.2.2 xM
        (hxM.1.mono (Icc_subset_Icc_right (Nat.cast_le.mpr (le_max_right _ _)))) hxM.2.1
        (fun s hs ↦ hxM.2.2.2.1 s (Ioo_subset_Ioo_right (Nat.cast_le.mpr (le_max_right _ _)) hs))
        ht
    exact h1.symm.trans h2
  · exact False.elim (h0 ht.1)

@[simp, grind =]
theorem solN_zero (N : ℕ) (α E Δ σ μ : ℝ) :
    solN N α E Δ σ μ 0 = initStateN N :=
  (solN_eqOn_Icc N α E Δ σ μ 0 ⟨le_rfl, Nat.cast_nonneg 0⟩).trans
    (Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ 0)).2.1

private lemma ico_mem_nhdsWithin_Ici {t : ℝ} (m : ℕ) (htm : t < (m : ℝ)) :
    Ico (0 : ℝ) m ∈ 𝓝[Ici 0] t := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (m : ℝ), Iio_mem_nhds htm, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩

/-- `solN` is continuous on $[0, \infty)$. -/
theorem continuousOn_solN (N : ℕ) (α E Δ σ μ : ℝ) :
    ContinuousOn (solN N α E Δ σ μ) (Ici 0) := by
  intro t ht
  let m := Nat.floor t + 1
  have htm : t < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
  have hsub : Ico (0 : ℝ) m ⊆ Icc (0 : ℝ) m := Ico_subset_Icc_self
  have hcont_m := ((Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ m)).1.mono hsub) t
    ⟨ht, htm⟩
  have hcont_eq : ContinuousWithinAt (solN N α E Δ σ μ) (Ico 0 (m : ℝ)) t :=
    hcont_m.congr (fun s hs ↦ solN_eqOn_Icc N α E Δ σ μ m (hsub hs))
      (solN_eqOn_Icc N α E Δ σ μ m ⟨ht, htm.le⟩)
  exact (continuousWithinAt_inter' (ico_mem_nhdsWithin_Ici m htm)).mp
    (hcont_eq.mono inter_subset_right)

/-- `solN` has right derivative `kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)` on
$[0, \infty)$. -/
theorem hasDerivWithinAt_solN (N : ℕ) (α E Δ σ μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (solN N α E Δ σ μ)
      (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) (Ici 0) t := by
  let m := Nat.floor t + 1
  have htm : t < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
  have hsub : Ico (0 : ℝ) m ⊆ Icc (0 : ℝ) m := Ico_subset_Icc_self
  have hd_m := ((Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ m)).2.2.1 t
    ⟨ht, htm.le⟩).mono hsub
  have heq_t := solN_eqOn_Icc N α E Δ σ μ m ⟨ht, htm.le⟩
  have hd_eq : HasDerivWithinAt (solN N α E Δ σ μ)
      (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) (Ico 0 (m : ℝ)) t := by
    rw [heq_t]
    exact hd_m.congr (fun s hs ↦ solN_eqOn_Icc N α E Δ σ μ m (hsub hs)) heq_t
  exact (hasDerivWithinAt_inter' (ico_mem_nhdsWithin_Ici m htm)).mp
    (hd_eq.mono inter_subset_right)

/-- `solN` is differentiable on $(0, \infty)$ with derivative `kineticFieldN ... (solN ... t)`. -/
theorem hasDerivAt_solN (N : ℕ) (α E Δ σ μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (solN N α E Δ σ μ)
      (kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t)) t :=
  (hasDerivWithinAt_solN N α E Δ σ μ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Global uniqueness on $[0, \infty)$: any continuous curve starting at `initStateN N` and
solving `y'(t) = kineticFieldN N α E Δ σ μ (y t)` on $(0, \infty)$ coincides with `solN`. -/
theorem eq_solN_of_hasDerivAt (N : ℕ) (α E Δ σ μ : ℝ) {y : ℝ → StateN N}
    (hy_cont : ContinuousOn y (Ici 0)) (hy_zero : y 0 = initStateN N)
    (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (kineticFieldN N α E Δ σ μ (y t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    y t = solN N α E Δ σ μ t := by
  let m := Nat.ceil t
  have htm : t ∈ Icc 0 (m : ℝ) := ⟨ht, Nat.le_ceil t⟩
  exact ((Classical.choose_spec (exists_solOn_Icc N α E Δ σ μ m)).2.2.2.2 y
    (hy_cont.mono Icc_subset_Ici_self) hy_zero (fun s hs ↦ hy_deriv s hs.1) htm).trans
    (solN_eqOn_Icc N α E Δ σ μ m htm).symm

/-- Nonnegative orthant invariance: when $\alpha \ge 0$, `solN` stays in `ODE.nonnegOrthant` for
all $t \ge 0$. -/
theorem solN_mem_nonnegOrthant {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    solN N α E Δ σ μ t ∈ ODE.nonnegOrthant (Option (Fin (N + 1))) :=
  ODE.mem_nonnegOrthant_of_inward
    ((continuousOn_solN N α E Δ σ μ).mono Icc_subset_Ici_self)
    (fun s hs ↦ hasDerivAt_solN N α E Δ σ μ hs.1)
    (by rw [solN_zero]; exact initStateN_mem_nonnegOrthant N)
    (fun _ _ y z ↦ (kineticFieldN N α E Δ σ μ).lipschitzWith.norm_sub_le y z)
    (fun _ _ y hy i hiy ↦ kineticFieldN_inward hα E Δ σ μ y hy i hiy)
    t ⟨ht, Nat.le_ceil t⟩

/-- Nonnegativity of free ligand concentration $n_S(t) \ge 0$ for $t \ge 0$ when $\alpha \ge 0$. -/
theorem stateS_solN_nonneg {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ stateS (solN N α E Δ σ μ t) :=
  solN_mem_nonnegOrthant hα E Δ σ μ ht none

/-- Nonnegativity of complex concentration $n_k(t) \ge 0$ for $t \ge 0$ when $\alpha \ge 0$. -/
theorem stateC_solN_nonneg {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    (k : Fin (N + 1)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ stateC (solN N α E Δ σ μ t) k :=
  solN_mem_nonnegOrthant hα E Δ σ μ ht (some k)

private noncomputable def totalMassCLM (N : ℕ) : StateN N →L[ℝ] ℝ :=
  EuclideanSpace.proj none + ∑ k : Fin (N + 1), EuclideanSpace.proj (some k)

private lemma totalMassCLM_apply {N : ℕ} (x : StateN N) :
    totalMassCLM N x = totalMassN x := by
  simp [totalMassCLM, sum_apply, totalMassN_def, stateS_def, stateC_def]

/-- Right-derivative mass dissipation law on $[0, \infty)$:
$\frac{d}{dt} M(t) = -\alpha e^\Delta n_N(t) - \mu M(t)$. -/
theorem hasDerivWithinAt_totalMassN (N : ℕ) (α E Δ σ μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ totalMassN (solN N α E Δ σ μ s))
      (-α * Real.exp Δ * stateC (solN N α E Δ σ μ t) ⟨N, Nat.lt_succ_self N⟩ -
        μ * totalMassN (solN N α E Δ σ μ t)) (Ici 0) t := by
  have hcongr : (fun s ↦ totalMassN (solN N α E Δ σ μ s)) =
      totalMassCLM N ∘ solN N α E Δ σ μ := by ext s; exact (totalMassCLM_apply _).symm
  rw [hcongr, ← totalMassN_kineticFieldN N α E Δ σ μ (solN N α E Δ σ μ t), ← totalMassCLM_apply]
  exact (totalMassCLM N).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_solN N α E Δ σ μ ht)

/-- Exact mass dissipation ODE on $(0, \infty)$:
$\frac{d}{dt} M(t) = -\alpha e^\Delta n_N(t) - \mu M(t)$. -/
theorem hasDerivAt_totalMassN (N : ℕ) (α E Δ σ μ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ totalMassN (solN N α E Δ σ μ s))
      (-α * Real.exp Δ * stateC (solN N α E Δ σ μ t) ⟨N, Nat.lt_succ_self N⟩ -
        μ * totalMassN (solN N α E Δ σ μ t)) t :=
  (hasDerivWithinAt_totalMassN N α E Δ σ μ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Total mass is nonnegative for all $t \ge 0$ when $\alpha \ge 0$. -/
theorem totalMassN_solN_nonneg {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ totalMassN (solN N α E Δ σ μ t) :=
  totalMassN_nonneg_of_mem_nonnegOrthant (solN_mem_nonnegOrthant hα E Δ σ μ ht)

/-- Exponential mass decay bound $M(t) \le e^{-\mu t}$ for all $t \ge 0$ when $\alpha \ge 0$. -/
theorem totalMassN_solN_le_exp {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    totalMassN (solN N α E Δ σ μ t) ≤ Real.exp (-μ * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * totalMassN (solN N α E Δ σ μ s)
  have hm_cont : ContinuousOn (fun s ↦ totalMassN (solN N α E Δ σ μ s)) (Icc 0 t) := by
    simp_rw [← totalMassCLM_apply]
    exact (totalMassCLM N).continuous.comp_continuousOn
      ((continuousOn_solN N α E Δ σ μ).mono Icc_subset_Ici_self)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.exp (μ * s)) (Icc 0 t)).mul hm_cont
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ -α * Real.exp (μ * s + Δ) *
        stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩)
      (convex_Icc 0 t) hg_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := by
        simpa [mul_comm] using (hasDerivAt_id' s |>.const_mul μ).exp
      refine (hexp.mul (hasDerivAt_totalMassN N α E Δ σ μ hs.1)).hasDerivWithinAt.congr_deriv ?_
      rw [Real.exp_add]; ring
    · rw [interior_Icc] at hs
      have hpos : 0 ≤ α * Real.exp (μ * s + Δ) *
          stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩ :=
        mul_nonneg (mul_nonneg hα (Real.exp_pos _).le)
          (stateC_solN_nonneg hα E Δ σ μ _ hs.1.le)
      linarith
  have hle : g t ≤ 1 := by simpa [g] using hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  calc
    totalMassN (solN N α E Δ σ μ t)
    _ = Real.exp (-μ * t) * g t := by dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-μ * t) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-μ * t) := mul_one _

/-- Euclidean norm decay bound `‖solN N α E Δ σ μ t‖ ≤ Real.exp (-μ * t)` for $t \ge 0$ when
$\alpha \ge 0$. -/
theorem norm_solN_le_exp {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖solN N α E Δ σ μ t‖ ≤ Real.exp (-μ * t) :=
  (norm_le_totalMassN_of_mem_nonnegOrthant (solN_mem_nonnegOrthant hα E Δ σ μ ht)).trans
    (totalMassN_solN_le_exp hα E Δ σ μ ht)

/-- Coordinatewise exponential decay bound for free ligand $n_S(t) \le e^{-\mu t}$ ($t \ge 0$). -/
theorem stateS_solN_le_exp {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    stateS (solN N α E Δ σ μ t) ≤ Real.exp (-μ * t) := by
  have h1 : stateS (solN N α E Δ σ μ t) ≤ totalMassN (solN N α E Δ σ μ t) := by
    rw [totalMassN_def]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (N + 1))))
      fun k _ ↦ stateC_solN_nonneg hα E Δ σ μ k ht]
  exact h1.trans (totalMassN_solN_le_exp hα E Δ σ μ ht)

/-- Coordinatewise exponential decay bound for complex $n_k(t) \le e^{-\mu t}$ ($t \ge 0$). -/
theorem stateC_solN_le_exp {N : ℕ} {α : ℝ} (hα : 0 ≤ α) (E Δ σ μ : ℝ)
    (k : Fin (N + 1)) {t : ℝ} (ht : 0 ≤ t) :
    stateC (solN N α E Δ σ μ t) k ≤ Real.exp (-μ * t) := by
  have h1 : stateC (solN N α E Δ σ μ t) k ≤ totalMassN (solN N α E Δ σ μ t) := by
    rw [totalMassN_def]
    have hle := Finset.single_le_sum (fun j _ ↦ stateC_solN_nonneg hα E Δ σ μ j ht)
      (Finset.mem_univ k)
    have hS0 : 0 ≤ stateS (solN N α E Δ σ μ t) := stateS_solN_nonneg hα E Δ σ μ ht
    linarith
  exact h1.trans (totalMassN_solN_le_exp hα E Δ σ μ ht)

/-- Repaired cumulative probability conservation law on $[0, t]$:
$\mu \int_0^t M(s)\,ds + \alpha e^\Delta \int_0^t n_N(s)\,ds + M(t) = 1$ for all $t \ge 0$. -/
theorem probConservationN (N : ℕ) (α E Δ σ μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ * (∫ s in (0 : ℝ)..t, totalMassN (solN N α E Δ σ μ s)) +
      α * Real.exp Δ * (∫ s in (0 : ℝ)..t,
        stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩) +
      totalMassN (solN N α E Δ σ μ t) = 1 := by
  have hsol_cont : ContinuousOn (solN N α E Δ σ μ) (Icc 0 t) :=
    (continuousOn_solN N α E Δ σ μ).mono Icc_subset_Ici_self
  have hm_cont : ContinuousOn (fun s ↦ totalMassN (solN N α E Δ σ μ s)) (Icc 0 t) := by
    simp_rw [← totalMassCLM_apply]
    exact (totalMassCLM N).continuous.comp_continuousOn hsol_cont
  have hnN_cont : ContinuousOn
      (fun s ↦ stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩) (Icc 0 t) := by
    change ContinuousOn
      (EuclideanSpace.proj (some ⟨N, Nat.lt_succ_self N⟩) ∘ solN N α E Δ σ μ) (Icc 0 t)
    exact (EuclideanSpace.proj (some ⟨N, Nat.lt_succ_self N⟩)).continuous.comp_continuousOn
      hsol_cont
  have hint_deriv : IntervalIntegrable
      (fun s ↦ -α * Real.exp Δ * stateC (solN N α E Δ σ μ s) ⟨N, Nat.lt_succ_self N⟩ -
        μ * totalMassN (solN N α E Δ σ μ s)) volume 0 t :=
    ((continuousOn_const.mul hnN_cont).sub
      (continuousOn_const.mul hm_cont)).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hm_cont
    (fun s hs ↦ hasDerivAt_totalMassN N α E Δ σ μ hs.1) hint_deriv
  rw [intervalIntegral.integral_sub
      ((hnN_cont.intervalIntegrable_of_Icc ht).const_mul (-α * Real.exp Δ))
      ((hm_cont.intervalIntegrable_of_Icc ht).const_mul μ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    solN_zero, totalMassN_initStateN] at hftc
  linarith

/-- Erratum counterexample for the written instantaneous identity in Section 2.1 (lines 358–374 of
`main.tex`): evaluating $p_{\mathrm{deg}}(t) + R(t) + M(t) = -\mu M(t) + \alpha e^\Delta n_N(t) +
M(t)$ at $t = 0$ on `solN N α E Δ σ μ` yields $1 - \mu \neq 1$ whenever $\mu > 0$, whereas the
integrated conservation law `probConservationN` holds for all $t \ge 0$. -/
theorem writtenProbConservation_erratum (N : ℕ) (α E Δ σ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    -μ * totalMassN (solN N α E Δ σ μ 0) +
      α * Real.exp Δ * stateC (solN N α E Δ σ μ 0) ⟨N, Nat.lt_succ_self N⟩ +
      totalMassN (solN N α E Δ σ μ 0) ≠ 1 := by
  rw [solN_zero, totalMassN_initStateN, stateC_initStateN]
  linarith

end GlobalDynamics

end Papers.arxiv_2508_19983
