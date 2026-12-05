module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, Kimser Lor,
   "Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution
   Method", arXiv:2508.04706 (v1), https://arxiv.org/abs/2508.04706. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2508_04706.AuxiliaryNonlinearity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Solution Operator and Summation Representations

This module formalizes the discrete solution operator `T` for the auxiliary clamped boundary
value problem on non-uniform time grids (`arXiv:2508.04706v1`).

## Main declarations

- `Papers.arxiv_2508_04706.innerAuxSum`, `innerAuxSum_def`, `innerAuxSum_zero`,
  `innerAuxSum_succ`: partial step-weighted sum of the auxiliary nonlinearity.
- `Papers.arxiv_2508_04706.solutionOp`, `solutionOp_def`, `solutionOp_last`,
  `deltaDeriv_solutionOp`, `secondDeltaDeriv_solutionOp`: discrete solution operator `T` and
  its first and second forward delta derivatives.
- `Papers.arxiv_2508_04706.not_lem_delta_formula_mainProblem`,
  `not_lem_solution_formula_mainProblem`, `not_lem_delta_formula_mainProblem_nonuniform`,
  `not_lem_solution_formula_mainProblem_nonuniform`,
  `Papers.arxiv_2508_04706.not_lem_delta_formula_mainProblem_of_pos_dim`,
  `Papers.arxiv_2508_04706.not_lem_solution_formula_mainProblem_of_pos_dim`: counterexamples
  (including on non-uniform grids for `n = 0` and `n = 1` with strictly antitone third-variable
  dependence) showing that `lem:delta_formula` and `lem:solution_formula` fail under `IsSolution`
  when `u` leaves `[α, β]`.
- `Papers.arxiv_2508_04706.deltaDeriv_eq_of_isAuxSolution`,
  `eq_solutionOp_of_isAuxSolution`, `isAuxSolution_of_isFixedPt_solutionOp`,
  `isAuxSolution_iff_isFixedPt_solutionOp`: repaired summation formulas and fixed-point
  characterization of `IsAuxSolution`.
- `Papers.arxiv_2508_04706.continuous_solutionOp`, `abs_solutionOp_le`: continuity of `T` and
  uniform sup-norm bound.

## Source correspondence

- `FirstDraft.tex` (Section 3.2–3.3).

## Formalization notes

- In `FirstDraft.tex` (`arXiv:2508.04706v1`, Section 3.2,
  `\label{lem:delta_formula}` and `\label{lem:solution_formula}`), both lemmas assume `u` solves
  `\eqref{eq:main_problem}` while stating formulas with `\widetilde{f}` from
  `\eqref{eq:aux_problem}`. See `not_lem_delta_formula_mainProblem*`,
  `not_lem_solution_formula_mainProblem*`, `deltaDeriv_eq_of_isAuxSolution`, and
  `eq_solutionOp_of_isAuxSolution`.
-/

public section

namespace Papers.arxiv_2508_04706

/-- Step-weighted partial sum `∑_{m < k} h_m f̃(t_{m+1}, u(t_{m+1}), u^Δ(t_m))` appearing in
the first delta derivative and solution operator formulas. -/
@[expose] noncomputable def innerAuxSum {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β u : Fin (n + 3) → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin (n + 1) with m.1 < k,
    grid.stepSize m.castSucc *
      tildeF grid f α β m (u m.succ.castSucc) (deltaDeriv grid u m.castSucc)

/-- Definitional unfolding of `innerAuxSum`. -/
lemma innerAuxSum_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β u : Fin (n + 3) → ℝ) (k : ℕ) :
    innerAuxSum grid f α β u k =
      ∑ m : Fin (n + 1) with m.1 < k,
        grid.stepSize m.castSucc *
          tildeF grid f α β m (u m.succ.castSucc) (deltaDeriv grid u m.castSucc) :=
  rfl

/-- At `k = 0`, the empty partial sum `innerAuxSum` vanishes. -/
@[simp]
lemma innerAuxSum_zero {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β u : Fin (n + 3) → ℝ) :
    innerAuxSum grid f α β u 0 = 0 := by
  rw [innerAuxSum_def]
  have hEmpty : (Finset.univ.filter (fun m : Fin (n + 1) ↦ m.1 < 0)) = ∅ := by
    ext m
    simp
  rw [hEmpty, Finset.sum_empty]

/-- Step recurrence for `innerAuxSum` from `k` to `k + 1`. -/
lemma innerAuxSum_succ {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (α β u : Fin (n + 3) → ℝ) (k : Fin (n + 1)) :
    innerAuxSum grid f α β u (k.1 + 1) =
      innerAuxSum grid f α β u k.1 +
        grid.stepSize k.castSucc *
          tildeF grid f α β k (u k.succ.castSucc) (deltaDeriv grid u k.castSucc) := by
  rw [innerAuxSum_def, innerAuxSum_def]
  have hIns :
      Finset.univ.filter (fun m : Fin (n + 1) ↦ m.1 < k.1 + 1) =
        insert k (Finset.univ.filter (fun m : Fin (n + 1) ↦ m.1 < k.1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hkNotMem : k ∉ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.1 < k.1) := by
    simp
  rw [hIns, Finset.sum_insert hkNotMem, add_comm]

/-- Discrete solution operator `T` mapping `u` to
`g(t_{n+2}) + ∑_{j = k}^{n+1} h_j ∑_{m = 0}^{j - 1} h_m f̃(t_{m+1}, u(t_{m+1}), u^Δ(t_m))`. -/
@[expose] noncomputable def solutionOp {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (k : Fin (n + 3)) : ℝ :=
  g (Fin.last (n + 2)) +
    ∑ j : Fin (n + 2) with k.1 ≤ j.1, grid.stepSize j * innerAuxSum grid f α β u j.1

/-- Definitional unfolding of `solutionOp`. -/
lemma solutionOp_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (k : Fin (n + 3)) :
    solutionOp grid f g α β u k =
      g (Fin.last (n + 2)) +
        ∑ j : Fin (n + 2) with k.1 ≤ j.1, grid.stepSize j * innerAuxSum grid f α β u j.1 :=
  rfl

/-- At the right endpoint `t_{n+2}`, `solutionOp` evaluates to `g(t_{n+2})`. -/
@[simp]
lemma solutionOp_last {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) :
    solutionOp grid f g α β u (Fin.last (n + 2)) = g (Fin.last (n + 2)) := by
  rw [solutionOp_def]
  have hEmpty :
      (Finset.univ.filter (fun j : Fin (n + 2) ↦ (Fin.last (n + 2)).1 ≤ j.1)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.notMem_empty,
      iff_false, not_le]
    exact j.isLt
  rw [hEmpty, Finset.sum_empty, add_zero]

/-- First forward delta derivative of `solutionOp grid f g α β u` at `k : Fin (n + 2)`. -/
lemma deltaDeriv_solutionOp {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (k : Fin (n + 2)) :
    deltaDeriv grid (solutionOp grid f g α β u) k = -innerAuxSum grid f α β u k.1 := by
  rw [deltaDeriv_def, solutionOp_def, solutionOp_def]
  have hIns :
      Finset.univ.filter (fun j : Fin (n + 2) ↦ k.castSucc.1 ≤ j.1) =
        insert k (Finset.univ.filter (fun j : Fin (n + 2) ↦ k.succ.1 ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_castSucc,
      Fin.val_succ, Fin.ext_iff]
    omega
  have hkNotMem : k ∉ Finset.univ.filter (fun j : Fin (n + 2) ↦ k.succ.1 ≤ j.1) := by
    simp
  rw [hIns, Finset.sum_insert hkNotMem]
  have hnum :
      (g (Fin.last (n + 2)) +
          ∑ j : Fin (n + 2) with k.succ.1 ≤ j.1,
            grid.stepSize j * innerAuxSum grid f α β u j.1) -
        (g (Fin.last (n + 2)) +
          (grid.stepSize k * innerAuxSum grid f α β u k.1 +
            ∑ j : Fin (n + 2) with k.succ.1 ≤ j.1,
              grid.stepSize j * innerAuxSum grid f α β u j.1)) =
        -(grid.stepSize k * innerAuxSum grid f α β u k.1) := by
    ring
  rw [hnum, neg_div, mul_div_cancel_left₀ _ (grid.stepSize_ne_zero k)]

/-- Second forward delta derivative of `solutionOp grid f g α β u` at `j : Fin (n + 1)`. -/
lemma secondDeltaDeriv_solutionOp {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (j : Fin (n + 1)) :
    secondDeltaDeriv grid (solutionOp grid f g α β u) j =
      -tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) := by
  rw [secondDeltaDeriv_def, deltaDeriv_solutionOp, deltaDeriv_solutionOp]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [innerAuxSum_succ grid f α β u j]
  have hnum :
      -(innerAuxSum grid f α β u j.1 +
          grid.stepSize j.castSucc *
            tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc)) -
        -innerAuxSum grid f α β u j.1 =
        -(grid.stepSize j.castSucc *
          tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc)) := by
    ring
  rw [hnum, neg_div, mul_div_cancel_left₀ _ (grid.stepSize_ne_zero j.castSucc)]

private lemma lem_formula_counterexample_setup :
    let grid := quadraticTimeGrid 0
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ (x - 1) * (x - 2) / 3 - y
    let g : Fin 3 → ℝ := fun _ ↦ 1
    let α : Fin 3 → ℝ := fun _ ↦ 1
    let β : Fin 3 → ℝ := fun _ ↦ 2
    let u : Fin 3 → ℝ := ![3, 3, 1]
    grid.stepSize 0 ≠ grid.stepSize 1 ∧
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, StrictAnti (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 3, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      deltaDeriv grid u 1 = -2 / 3 ∧
      innerAuxSum grid f α β u 1 = -1 / 2 ∧
      solutionOp grid f g α β u 1 = -1 / 2 ∧
      u 1 = 3 := by
  dsimp only
  set grid := quadraticTimeGrid 0
  set f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ (x - 1) * (x - 2) / 3 - y
  set g : Fin 3 → ℝ := fun _ ↦ 1
  set α : Fin 3 → ℝ := fun _ ↦ 1
  set β : Fin 3 → ℝ := fun _ ↦ 2
  set u : Fin 3 → ℝ := ![3, 3, 1]
  have hstep0 : grid.stepSize 0 = 1 := by
    simp [grid, TimeGrid.stepSize_def]
  have hstep1 : grid.stepSize 1 = 3 := by
    simp [grid, TimeGrid.stepSize_def]
    norm_num
  have hstepNe : grid.stepSize 0 ≠ grid.stepSize 1 := by rw [hstep0, hstep1]; norm_num
  have hfCont : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2) :=
    fun _ ↦ by fun_prop
  have hfStrict : ∀ i : Fin 3, ∀ x : ℝ, StrictAnti (f (grid i) x) :=
    fun _ x _ _ hy ↦ sub_lt_sub_left hy ((x - 1) * (x - 2) / 3)
  have hgPos : ∀ i : Fin 3, 0 < g i := fun _ ↦ zero_lt_one
  have hLow : IsLowerSolution grid f g α :=
    const_isLowerSolution grid f g 1 (fun _ ↦ by norm_num [f]) (by norm_num [g])
  have hUpp : IsUpperSolution grid f g β :=
    const_isUpperSolution grid f g 2 (fun _ ↦ by norm_num [f]) (by norm_num [g])
  have hαβ : ∀ i : Fin 3, α i ≤ β i := fun _ ↦ by norm_num [α, β]
  have hdu0 : deltaDeriv grid u 0 = 0 := by rw [deltaDeriv_def, hstep0]; norm_num [u]
  have hdu1 : deltaDeriv grid u 1 = -2 / 3 := by rw [deltaDeriv_def, hstep1]; norm_num [u]
  have hSol : IsSolution grid f g u := by
    rw [isSolution_iff]
    refine ⟨Fin.forall_fin_one.mpr ?_, hdu0, rfl⟩
    rw [secondDeltaDeriv_def, Fin.succ_zero_eq_one, Fin.castSucc_zero, hdu1, hdu0, hstep0]
    norm_num [f, u]
  have htilde0 :
      tildeF grid f α β 0 (u (0 : Fin 1).succ.castSucc)
        (deltaDeriv grid u (0 : Fin 1).castSucc) = -1 / 2 := by
    have hgt : β (0 : Fin 1).succ.castSucc < u (0 : Fin 1).succ.castSucc := by norm_num [β, u]
    rw [tildeF_of_gt_upper grid f α β 0 _ _ hgt, Fin.castSucc_zero, hstep0, hdu0]
    have hsig : sigma α β 0 (u (0 : Fin 1).succ.castSucc - 1 * 0) = 2 := by
      have ha : α (0 : Fin 1).castSucc.castSucc = 1 := rfl
      have hb : β (0 : Fin 1).castSucc.castSucc = 2 := rfl
      have hu1 : u (0 : Fin 1).succ.castSucc = 3 := rfl
      rw [sigma_def, ha, hb, hu1]
      split_ifs <;> first | rfl | linarith
    rw [hsig]
    norm_num [f, β, u]
  have hInner1 : innerAuxSum grid f α β u 1 = -1 / 2 := by
    rw [innerAuxSum_def]
    have hFilt : (Finset.univ.filter (fun m : Fin 1 ↦ m.1 < 1)) = Finset.univ := by
      ext m; simp
    rw [hFilt, Fin.sum_univ_one, htilde0, Fin.castSucc_zero, hstep0, one_mul]
  have hOp1 : solutionOp grid f g α β u 1 = -1 / 2 := by
    rw [solutionOp_def]
    have hFilt : (Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 3).1 ≤ j.1)) = {1} := by
      ext j; fin_cases j <;> simp
    rw [hFilt, Finset.sum_singleton, Fin.val_one, hInner1, hstep1]
    norm_num [g]
  exact ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, hdu1, hInner1, hOp1, rfl⟩

/-- Non-uniform counterexample with strictly antitone third-variable dependence showing that if
`u` only satisfies `IsSolution` (rather than `IsAuxSolution`), the first delta derivative
formula with `innerAuxSum` can fail when `u` leaves `[α, β]`. -/
theorem not_lem_delta_formula_mainProblem_nonuniform :
    ∃ (grid : TimeGrid 0) (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 3 → ℝ),
      grid.stepSize 0 ≠ grid.stepSize 1 ∧
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, StrictAnti (f (grid i) x)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, Antitone (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 3, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      deltaDeriv grid u 1 ≠ -innerAuxSum grid f α β u 1 := by
  obtain ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, hdu1, hInner1, _, _⟩ :=
    lem_formula_counterexample_setup
  refine ⟨quadraticTimeGrid 0, fun _ x y ↦ (x - 1) * (x - 2) / 3 - y, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 2, ![3, 3, 1], hstepNe, hfCont, hfStrict, fun i x ↦ (hfStrict i x).antitone,
    hgPos, hLow, hUpp, hαβ, hSol, ?_⟩
  rw [hdu1, hInner1]
  norm_num

/-- Non-uniform counterexample with strictly antitone third-variable dependence showing that if
`u` only satisfies `IsSolution` (rather than `IsAuxSolution`), the solution representation
`u = solutionOp grid f g α β u` can fail when `u` leaves `[α, β]`. -/
theorem not_lem_solution_formula_mainProblem_nonuniform :
    ∃ (grid : TimeGrid 0) (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 3 → ℝ),
      grid.stepSize 0 ≠ grid.stepSize 1 ∧
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, StrictAnti (f (grid i) x)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, Antitone (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 3, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      u 1 ≠ solutionOp grid f g α β u 1 := by
  obtain ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, _, _, hOp1, hu1⟩ :=
    lem_formula_counterexample_setup
  refine ⟨quadraticTimeGrid 0, fun _ x y ↦ (x - 1) * (x - 2) / 3 - y, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 2, ![3, 3, 1], hstepNe, hfCont, hfStrict, fun i x ↦ (hfStrict i x).antitone,
    hgPos, hLow, hUpp, hαβ, hSol, ?_⟩
  rw [hu1, hOp1]
  norm_num

private lemma lem_formula_counterexample_pos_dim_setup :
    let grid := quadraticTimeGrid 1
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ 49 / 90 * (x - 1) * (x - 2) - 17 / 45 * (x - 1) - y
    let g : Fin 4 → ℝ := fun _ ↦ 1
    let α : Fin 4 → ℝ := fun _ ↦ 1
    let β : Fin 4 → ℝ := fun _ ↦ 2
    let u : Fin 4 → ℝ := ![3, 3, 2, 1]
    grid.stepSize 0 ≠ grid.stepSize 1 ∧
      (∀ i : Fin 4, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, StrictAnti (f (grid i) x)) ∧
      (∀ i : Fin 4, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 4, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      deltaDeriv grid u 1 = -1 / 3 ∧
      innerAuxSum grid f α β u 1 = -79 / 90 ∧
      solutionOp grid f g α β u 1 = -526 / 45 ∧
      u 1 = 3 := by
  dsimp only
  set grid := quadraticTimeGrid 1
  set f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ 49 / 90 * (x - 1) * (x - 2) - 17 / 45 * (x - 1) - y
  set g : Fin 4 → ℝ := fun _ ↦ 1
  set α : Fin 4 → ℝ := fun _ ↦ 1
  set β : Fin 4 → ℝ := fun _ ↦ 2
  set u : Fin 4 → ℝ := ![3, 3, 2, 1]
  have hstep0 : grid.stepSize 0 = 1 := by
    simp [grid, TimeGrid.stepSize_def]
  have hstep1 : grid.stepSize 1 = 3 := by
    simp [grid, TimeGrid.stepSize_def]
    norm_num
  have hstep2 : grid.stepSize 2 = 5 := by
    simp [grid, TimeGrid.stepSize_def]
    norm_num
  have hstepNe : grid.stepSize 0 ≠ grid.stepSize 1 := by rw [hstep0, hstep1]; norm_num
  have hfCont : ∀ i : Fin 4, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2) :=
    fun _ ↦ by fun_prop
  have hfStrict : ∀ i : Fin 4, ∀ x : ℝ, StrictAnti (f (grid i) x) :=
    fun _ x _ _ hy ↦ sub_lt_sub_left hy (49 / 90 * (x - 1) * (x - 2) - 17 / 45 * (x - 1))
  have hgPos : ∀ i : Fin 4, 0 < g i := fun _ ↦ zero_lt_one
  have hLow : IsLowerSolution grid f g α :=
    const_isLowerSolution grid f g 1 (fun _ ↦ by norm_num [f]) (by norm_num [g])
  have hUpp : IsUpperSolution grid f g β :=
    const_isUpperSolution grid f g 2 (fun _ ↦ by norm_num [f]) (by norm_num [g])
  have hαβ : ∀ i : Fin 4, α i ≤ β i := fun _ ↦ by norm_num [α, β]
  have hdu0 : deltaDeriv grid u 0 = 0 := by rw [deltaDeriv_def, hstep0]; norm_num [u]
  have hdu1 : deltaDeriv grid u 1 = -1 / 3 := by rw [deltaDeriv_def, hstep1]; norm_num [u]
  have hdu2 : deltaDeriv grid u 2 = -1 / 5 := by rw [deltaDeriv_def, hstep2]; norm_num [u]
  have hSol : IsSolution grid f g u := by
    rw [isSolution_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hdu0, rfl⟩
    · rw [secondDeltaDeriv_def, Fin.succ_zero_eq_one, Fin.castSucc_zero, hdu1, hdu0, hstep0]
      norm_num [f, u]
    · rw [secondDeltaDeriv_def, Fin.succ_one_eq_two, Fin.castSucc_one, hdu2, hdu1, hstep1]
      norm_num [f, u]
  have htilde0 :
      tildeF grid f α β 0 (u (0 : Fin 2).succ.castSucc)
        (deltaDeriv grid u (0 : Fin 2).castSucc) = -79 / 90 := by
    have hgt : β (0 : Fin 2).succ.castSucc < u (0 : Fin 2).succ.castSucc := by norm_num [β, u]
    rw [tildeF_of_gt_upper grid f α β 0 _ _ hgt, Fin.castSucc_zero, hstep0, hdu0]
    have hsig : sigma α β 0 (u (0 : Fin 2).succ.castSucc - 1 * 0) = 2 := by
      have ha : α (0 : Fin 2).castSucc.castSucc = 1 := rfl
      have hb : β (0 : Fin 2).castSucc.castSucc = 2 := rfl
      have hu1 : u (0 : Fin 2).succ.castSucc = 3 := rfl
      rw [sigma_def, ha, hb, hu1]
      split_ifs <;> first | rfl | linarith
    rw [hsig]
    norm_num [f, β, u]
  have htilde1 :
      tildeF grid f α β 1 (u (1 : Fin 2).succ.castSucc)
        (deltaDeriv grid u (1 : Fin 2).castSucc) = -17 / 45 := by
    have hlo : α (1 : Fin 2).succ.castSucc ≤ u (1 : Fin 2).succ.castSucc := by norm_num [α, u]
    have hhi : u (1 : Fin 2).succ.castSucc ≤ β (1 : Fin 2).succ.castSucc := by norm_num [β, u]
    rw [tildeF_of_between grid f α β 1 _ _ hlo hhi, Fin.castSucc_one, hstep1, hdu1]
    have hsig : sigma α β 1 (u (1 : Fin 2).succ.castSucc - 3 * (-1 / 3)) = 2 := by
      have ha : α (1 : Fin 2).castSucc.castSucc = 1 := rfl
      have hb : β (1 : Fin 2).castSucc.castSucc = 2 := rfl
      have hu2 : u (1 : Fin 2).succ.castSucc = 2 := rfl
      rw [sigma_def, ha, hb, hu2]
      split_ifs <;> first | rfl | linarith
    rw [hsig]
    norm_num [f, u]
  have hInner1 : innerAuxSum grid f α β u 1 = -79 / 90 := by
    rw [innerAuxSum_def]
    have hFilt : (Finset.univ.filter (fun m : Fin 2 ↦ m.1 < 1)) = {0} := by
      ext m; fin_cases m <;> simp
    rw [hFilt, Finset.sum_singleton, htilde0, Fin.castSucc_zero, hstep0, one_mul]
  have hInner2 : innerAuxSum grid f α β u 2 = -181 / 90 := by
    have h2 : (2 : ℕ) = (1 : Fin 2).1 + 1 := rfl
    rw [h2, innerAuxSum_succ, Fin.val_one, hInner1, htilde1, Fin.castSucc_one, hstep1]
    norm_num
  have hOp1 : solutionOp grid f g α β u 1 = -526 / 45 := by
    rw [solutionOp_def]
    have hFilt : (Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 4).1 ≤ j.1)) = {1, 2} := by
      ext j; fin_cases j <;> simp
    rw [hFilt, Finset.sum_pair (by decide), Fin.val_one, Fin.val_two, hInner1, hInner2,
      hstep1, hstep2]
    norm_num [g]
  exact ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, hdu1, hInner1, hOp1, rfl⟩

/-- Non-uniform counterexample on `quadraticTimeGrid 1` (`n = 1`, 4 nodes) with strictly antitone
third-variable dependence showing that if `u` only satisfies `IsSolution` (rather than
`IsAuxSolution`), the first delta derivative formula with `innerAuxSum` can fail when `u` leaves
`[α, β]`. -/
theorem not_lem_delta_formula_mainProblem_of_pos_dim :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 4 → ℝ),
      (quadraticTimeGrid 1).stepSize 0 ≠ (quadraticTimeGrid 1).stepSize 1 ∧
      (∀ i : Fin 4, Continuous (fun p : ℝ × ℝ ↦ f (quadraticTimeGrid 1 i) p.1 p.2)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, StrictAnti (f (quadraticTimeGrid 1 i) x)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, Antitone (f (quadraticTimeGrid 1 i) x)) ∧
      (∀ i : Fin 4, 0 < g i) ∧
      IsLowerSolution (quadraticTimeGrid 1) f g α ∧
      IsUpperSolution (quadraticTimeGrid 1) f g β ∧
      (∀ i : Fin 4, α i ≤ β i) ∧
      IsSolution (quadraticTimeGrid 1) f g u ∧
      deltaDeriv (quadraticTimeGrid 1) u 1 ≠
        -innerAuxSum (quadraticTimeGrid 1) f α β u 1 := by
  obtain ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, hdu1, hInner1, _, _⟩ :=
    lem_formula_counterexample_pos_dim_setup
  refine ⟨fun _ x y ↦ 49 / 90 * (x - 1) * (x - 2) - 17 / 45 * (x - 1) - y, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 2, ![3, 3, 2, 1], hstepNe, hfCont, hfStrict,
    fun i x ↦ (hfStrict i x).antitone, hgPos, hLow, hUpp, hαβ, hSol, ?_⟩
  rw [hdu1, hInner1]
  norm_num

/-- Non-uniform counterexample on `quadraticTimeGrid 1` (`n = 1`, 4 nodes) with strictly antitone
third-variable dependence showing that if `u` only satisfies `IsSolution` (rather than
`IsAuxSolution`), the solution representation `u = solutionOp grid f g α β u` can fail when `u`
leaves `[α, β]`. -/
theorem not_lem_solution_formula_mainProblem_of_pos_dim :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 4 → ℝ),
      (quadraticTimeGrid 1).stepSize 0 ≠ (quadraticTimeGrid 1).stepSize 1 ∧
      (∀ i : Fin 4, Continuous (fun p : ℝ × ℝ ↦ f (quadraticTimeGrid 1 i) p.1 p.2)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, StrictAnti (f (quadraticTimeGrid 1 i) x)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, Antitone (f (quadraticTimeGrid 1 i) x)) ∧
      (∀ i : Fin 4, 0 < g i) ∧
      IsLowerSolution (quadraticTimeGrid 1) f g α ∧
      IsUpperSolution (quadraticTimeGrid 1) f g β ∧
      (∀ i : Fin 4, α i ≤ β i) ∧
      IsSolution (quadraticTimeGrid 1) f g u ∧
      u 1 ≠ solutionOp (quadraticTimeGrid 1) f g α β u 1 := by
  obtain ⟨hstepNe, hfCont, hfStrict, hgPos, hLow, hUpp, hαβ, hSol, _, _, hOp1, hu1⟩ :=
    lem_formula_counterexample_pos_dim_setup
  refine ⟨fun _ x y ↦ 49 / 90 * (x - 1) * (x - 2) - 17 / 45 * (x - 1) - y, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 2, ![3, 3, 2, 1], hstepNe, hfCont, hfStrict,
    fun i x ↦ (hfStrict i x).antitone, hgPos, hLow, hUpp, hαβ, hSol, ?_⟩
  rw [hu1, hOp1]
  norm_num

/-- Counterexample showing that if `u` only satisfies `IsSolution` (rather than `IsAuxSolution`),
the first delta derivative formula with `innerAuxSum` can fail when `u` leaves `[α, β]`. -/
theorem not_lem_delta_formula_mainProblem :
    ∃ (grid : TimeGrid 0) (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 3 → ℝ),
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, Antitone (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 3, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      deltaDeriv grid u 1 ≠ -innerAuxSum grid f α β u 1 := by
  obtain ⟨grid, f, g, α, β, u, _, hfCont, _, hfAnti, hgPos, hLow, hUpp, hαβ, hSol, hne⟩ :=
    not_lem_delta_formula_mainProblem_nonuniform
  exact ⟨grid, f, g, α, β, u, hfCont, hfAnti, hgPos, hLow, hUpp, hαβ, hSol, hne⟩

/-- Counterexample showing that if `u` only satisfies `IsSolution` (rather than `IsAuxSolution`),
the solution representation `u = solutionOp grid f g α β u` can fail when `u` leaves
`[α, β]`. -/
theorem not_lem_solution_formula_mainProblem :
    ∃ (grid : TimeGrid 0) (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin 3 → ℝ),
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, Antitone (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      IsLowerSolution grid f g α ∧
      IsUpperSolution grid f g β ∧
      (∀ i : Fin 3, α i ≤ β i) ∧
      IsSolution grid f g u ∧
      u 1 ≠ solutionOp grid f g α β u 1 := by
  obtain ⟨grid, f, g, α, β, u, _, hfCont, _, hfAnti, hgPos, hLow, hUpp, hαβ, hSol, hne⟩ :=
    not_lem_solution_formula_mainProblem_nonuniform
  exact ⟨grid, f, g, α, β, u, hfCont, hfAnti, hgPos, hLow, hUpp, hαβ, hSol, hne⟩

/-- Repaired first delta derivative formula: every solution `u` of the auxiliary BVP satisfies
`u^Δ(t_k) = -innerAuxSum grid f α β u k.1` for all `k : Fin (n + 2)`. -/
theorem deltaDeriv_eq_of_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (hu : IsAuxSolution grid f g α β u) (k : Fin (n + 2)) :
    deltaDeriv grid u k = -innerAuxSum grid f α β u k.1 := by
  rw [isAuxSolution_iff] at hu
  rcases hu with ⟨hEq, h0, _⟩
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    have hk0 : (⟨0, hm⟩ : Fin (n + 2)) = 0 := rfl
    rw [hk0, h0, Fin.val_zero, innerAuxSum_zero, neg_zero]
  | succ m ih =>
    have hm1 : m < n + 1 := Nat.lt_of_succ_lt_succ hm
    let j : Fin (n + 1) := ⟨m, hm1⟩
    have hjSucc : j.succ = ⟨m + 1, hm⟩ := rfl
    have hjCast : j.castSucc = ⟨m, Nat.lt_succ_of_lt hm1⟩ := rfl
    have hSecond := hEq j
    rw [secondDeltaDeriv_def] at hSecond
    have hStep :
        deltaDeriv grid u j.succ =
          deltaDeriv grid u j.castSucc -
            grid.stepSize j.castSucc *
              tildeF grid f α β j (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) := by
      have hne := grid.stepSize_ne_zero j.castSucc
      field_simp at hSecond
      linarith
    have hIH : deltaDeriv grid u j.castSucc = -innerAuxSum grid f α β u j.1 := by
      rw [hjCast]
      exact ih (Nat.lt_succ_of_lt hm1)
    have hSucc := innerAuxSum_succ grid f α β u j
    have hVal : (⟨m + 1, hm⟩ : Fin (n + 2)).1 = j.1 + 1 := rfl
    rw [hVal, hSucc, ← hjSucc, hStep, hIH]
    ring

private lemma eq_last_of_deltaDeriv_eq_zero {n : ℕ} (grid : TimeGrid n) (w : Fin (n + 3) → ℝ)
    (hw : ∀ m : Fin (n + 2), deltaDeriv grid w m = 0) (k : Fin (n + 3)) :
    w k = w (Fin.last (n + 2)) := by
  have hDist : ∀ d : ℕ, ∀ i : Fin (n + 3), n + 2 - i.1 = d → w i = w (Fin.last (n + 2)) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hilast : i = Fin.last (n + 2) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hilast]
    | succ d ih =>
      intro i hi
      have hilt : i.1 < n + 2 := by omega
      let m : Fin (n + 2) := ⟨i.1, hilt⟩
      have hmCast : m.castSucc = i := rfl
      have hmSucc : n + 2 - m.succ.1 = d := by
        simp only [Fin.val_succ, m]
        omega
      rw [← hmCast, ← eq_succ_of_deltaDeriv_zero grid w m (hw m), ih m.succ hmSucc]
  exact hDist (n + 2 - k.1) k rfl

/-- Repaired solution representation: every solution `u` of the auxiliary BVP satisfies
`u k = solutionOp grid f g α β u k` for all `k : Fin (n + 3)`. -/
theorem eq_solutionOp_of_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) (hu : IsAuxSolution grid f g α β u) (k : Fin (n + 3)) :
    u k = solutionOp grid f g α β u k := by
  have hDiff : ∀ m : Fin (n + 2), deltaDeriv grid (u - solutionOp grid f g α β u) m = 0 := by
    intro m
    rw [deltaDeriv_sub, deltaDeriv_eq_of_isAuxSolution grid f g α β u hu m,
      deltaDeriv_solutionOp, sub_self]
  have hEqLast := eq_last_of_deltaDeriv_eq_zero grid (u - solutionOp grid f g α β u) hDiff k
  rw [Pi.sub_apply, Pi.sub_apply, solutionOp_last] at hEqLast
  rw [isAuxSolution_iff] at hu
  linarith [hu.2.2]

/-- Every fixed point of `solutionOp grid f g α β` is a solution of the auxiliary BVP. -/
theorem isAuxSolution_of_isFixedPt_solutionOp {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin (n + 3) → ℝ)
    (hfix : Function.IsFixedPt (solutionOp grid f g α β) u) :
    IsAuxSolution grid f g α β u := by
  change solutionOp grid f g α β u = u at hfix
  rw [isAuxSolution_iff]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · conv_lhs => lhs; rw [← hfix]
    rw [secondDeltaDeriv_solutionOp, neg_add_cancel]
  · rw [← hfix, deltaDeriv_solutionOp, Fin.val_zero, innerAuxSum_zero, neg_zero]
  · rw [← hfix, solutionOp_last]

/-- Fixed-point characterization: `u` solves the auxiliary BVP if and only if `u` is a fixed
point of `solutionOp grid f g α β`. -/
theorem isAuxSolution_iff_isFixedPt_solutionOp {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g α β u : Fin (n + 3) → ℝ) :
    IsAuxSolution grid f g α β u ↔ Function.IsFixedPt (solutionOp grid f g α β) u :=
  ⟨fun hu ↦ funext fun k ↦ (eq_solutionOp_of_isAuxSolution grid f g α β u hu k).symm,
    isAuxSolution_of_isFixedPt_solutionOp grid f g α β u⟩

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (φ : ι → X → ℝ) (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, φ i x) = fun x ↦ φ a x + ∑ i ∈ s, φ i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hEq]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Continuity of the solution operator `solutionOp grid f g α β` on `Fin (n + 3) → ℝ`. -/
theorem continuous_solutionOp {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β : Fin (n + 3) → ℝ)
    (hf : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) :
    Continuous (solutionOp grid f g α β) := by
  rw [continuous_pi_iff]
  intro k
  simp only [solutionOp_def, innerAuxSum_def]
  refine Continuous.add continuous_const ?_
  refine continuous_finset_sum' _ _ fun j _ ↦ Continuous.mul continuous_const ?_
  refine continuous_finset_sum' _ _ fun m _ ↦ Continuous.mul continuous_const ?_
  exact (continuous_tildeF grid f α β m (hf m.succ.castSucc) (hαβ m.castSucc.castSucc)
    (hαβ m.succ.castSucc)).comp
    ((continuous_apply m.succ.castSucc).prodMk (continuous_deltaDeriv grid m.castSucc))

/-- Uniform pointwise bound on `|solutionOp grid f g α β u k|` in terms of `|g(t_{n+2})|`, a
uniform bound `M` on `|tildeF|`, and `(t_{n+2} - t_0)^2`. -/
theorem abs_solutionOp_le {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ (m : Fin (n + 1)) (x y : ℝ), |tildeF grid f α β m x y| ≤ M)
    (k : Fin (n + 3)) :
    |solutionOp grid f g α β u k| ≤
      |g (Fin.last (n + 2))| + M * (grid.rightEndpoint - grid.leftEndpoint) ^ 2 := by
  have hLenNonneg : 0 ≤ grid.rightEndpoint - grid.leftEndpoint :=
    sub_nonneg.mpr grid.leftEndpoint_lt_rightEndpoint.le
  have hCastSumLe :
      ∑ m : Fin (n + 1), grid.stepSize m.castSucc ≤ grid.rightEndpoint - grid.leftEndpoint := by
    have hSum := grid.sum_stepSize
    rw [Fin.sum_univ_castSucc] at hSum
    linarith [grid.stepSize_pos (Fin.last (n + 1))]
  have hInnerLe :
      ∀ j : Fin (n + 2),
        |innerAuxSum grid f α β u j.1| ≤ (grid.rightEndpoint - grid.leftEndpoint) * M := by
    intro j
    rw [innerAuxSum_def]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hTerm :
        ∀ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ m.1 < j.1),
          |grid.stepSize m.castSucc *
            tildeF grid f α β m (u m.succ.castSucc) (deltaDeriv grid u m.castSucc)| ≤
            grid.stepSize m.castSucc * M := by
      intro m _
      rw [abs_mul, abs_of_pos (grid.stepSize_pos m.castSucc)]
      exact mul_le_mul_of_nonneg_left (hfM m _ _) (grid.stepSize_pos m.castSucc).le
    refine le_trans (Finset.sum_le_sum hTerm) ?_
    rw [← Finset.sum_mul]
    have hSub : ∑ m : Fin (n + 1) with m.1 < j.1, grid.stepSize m.castSucc ≤
        ∑ m : Fin (n + 1), grid.stepSize m.castSucc :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun m _ _ ↦ (grid.stepSize_pos m.castSucc).le
    exact mul_le_mul_of_nonneg_right (le_trans hSub hCastSumLe) hM
  rw [solutionOp_def]
  refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hOuterTerm :
      ∀ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ k.1 ≤ j.1),
        |grid.stepSize j * innerAuxSum grid f α β u j.1| ≤
          grid.stepSize j * ((grid.rightEndpoint - grid.leftEndpoint) * M) := by
    intro j _
    rw [abs_mul, abs_of_pos (grid.stepSize_pos j)]
    exact mul_le_mul_of_nonneg_left (hInnerLe j) (grid.stepSize_pos j).le
  refine le_trans (Finset.sum_le_sum hOuterTerm) ?_
  rw [← Finset.sum_mul]
  have hOuterLe : ∑ j : Fin (n + 2) with k.1 ≤ j.1, grid.stepSize j ≤
      grid.rightEndpoint - grid.leftEndpoint :=
    grid.sum_filter_stepSize_le (fun j ↦ k.1 ≤ j.1)
  have hProd := mul_le_mul_of_nonneg_right hOuterLe (mul_nonneg hLenNonneg hM)
  linarith [show (grid.rightEndpoint - grid.leftEndpoint) *
      ((grid.rightEndpoint - grid.leftEndpoint) * M) =
      M * (grid.rightEndpoint - grid.leftEndpoint) ^ 2 by ring]

end Papers.arxiv_2508_04706
