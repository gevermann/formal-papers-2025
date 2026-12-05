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

public import Papers.arxiv_2508_04706.AuxiliaryNonlinearity
public import Papers.arxiv_2508_04706.FunctionSpaces
public import Papers.arxiv_2508_04706.SolutionOperator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence Result via Upper and Lower Solutions

This module completes the existence theory for second-order mixed boundary value problems on
non-uniform discrete time grids (`arXiv:2508.04706v1`) under standard Lean axioms: ball
invariance for the discrete solution operator `T`, existence of an auxiliary solution via Brouwer's
fixed point theorem, verification of the upper and lower solution bounds via the discrete
second-derivative maximum principle, the main existence theorem between ordered lower and upper
solutions, and a concrete non-degenerate witness on a quadratic non-uniform grid.

## Main declarations

- `Papers.arxiv_2508_04706.solutionOp_mem_affineSpace`,
  `Papers.arxiv_2508_04706.continuous_solutionOp_affineSpace`,
  `Papers.arxiv_2508_04706.mapsTo_solutionOp_closedBall`,
  `Papers.arxiv_2508_04706.exists_isAuxSolution`: affine-space invariance and continuity,
  closed-ball self-mapping under `g(t_{n+2}) + M (t_{n+2} - t_0)^2 ≤ r`, and existence of an
  auxiliary solution.
- `Papers.arxiv_2508_04706.le_upperSolution_of_isAuxSolution`,
  `Papers.arxiv_2508_04706.lowerSolution_le_of_isAuxSolution`,
  `Papers.arxiv_2508_04706.between_of_isAuxSolution`: verification that every auxiliary solution
  satisfies `α ≤ u ≤ β` at every grid node.
- `Papers.arxiv_2508_04706.exists_solution_between`: main existence theorem yielding a solution
  `u` of the mixed boundary value problem with `α ≤ u ≤ β` on the entire grid.
- `Papers.arxiv_2508_04706.sampleNonUniformGrid`,
  `Papers.arxiv_2508_04706.sampleNonUniformGrid_def`,
  `Papers.arxiv_2508_04706.sampleNonUniformGrid_apply`,
  `Papers.arxiv_2508_04706.sampleNonlinearity`,
  `Papers.arxiv_2508_04706.sampleNonlinearity_def`,
  `Papers.arxiv_2508_04706.sampleNonlinearity_apply`,
  `Papers.arxiv_2508_04706.sampleBoundary`,
  `Papers.arxiv_2508_04706.sampleBoundary_def`,
  `Papers.arxiv_2508_04706.sampleBoundary_apply`,
  `Papers.arxiv_2508_04706.sampleLower`,
  `Papers.arxiv_2508_04706.sampleLower_def`,
  `Papers.arxiv_2508_04706.sampleLower_apply`,
  `Papers.arxiv_2508_04706.sampleUpper`,
  `Papers.arxiv_2508_04706.sampleUpper_def`,
  `Papers.arxiv_2508_04706.sampleUpper_apply`,
  `Papers.arxiv_2508_04706.sampleLower_isLowerSolution`,
  `Papers.arxiv_2508_04706.sampleUpper_isUpperSolution`,
  `Papers.arxiv_2508_04706.intended_domain_joint_witness`: concrete non-degenerate witness
  instantiating all hypotheses and concluding existence of a bounded solution.

## Source correspondence

- `FirstDraft.tex` (Section 1; Section 3.3,
  Invariance of Ball; Section 4).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_04706

/-- For any grid function `u`, the image `solutionOp grid f g α β u` belongs to the affine
boundary-condition space `affineSpace grid g`. -/
theorem solutionOp_mem_affineSpace {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ) :
    solutionOp grid f g α β u ∈ affineSpace grid g := by
  rw [mem_affineSpace_iff, deltaDeriv_solutionOp, Fin.val_zero, innerAuxSum_zero, neg_zero,
    solutionOp_last]
  exact ⟨rfl, rfl⟩

/-- Continuity of the restricted solution operator `solutionOp grid f g α β` as a self-map
on the affine boundary-condition space `affineSpace grid g`. -/
theorem continuous_solutionOp_affineSpace {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g α β : Fin (n + 3) → ℝ)
    (hf : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) :
    Continuous (fun u : affineSpace grid g ↦
      (⟨solutionOp grid f g α β u.1, solutionOp_mem_affineSpace grid f g α β u.1⟩ :
        affineSpace grid g)) :=
  Continuous.subtype_mk
    ((continuous_solutionOp grid f g α β hf hαβ).comp continuous_subtype_val) _

/-- If `0 ≤ g(t_{n+2})`, `|tildeF| ≤ M` everywhere, and
`g(t_{n+2}) + M (t_{n+2} - t_0)^2 ≤ r`, then `solutionOp` maps `closedBall 0 r ∩ affineSpace` into
itself. -/
theorem mapsTo_solutionOp_closedBall {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β : Fin (n + 3) → ℝ) (M r : ℝ) (hg : 0 ≤ g (Fin.last (n + 2)))
    (hfM : ∀ (m : Fin (n + 1)) (x y : ℝ), |tildeF grid f α β m x y| ≤ M)
    (hr : g (Fin.last (n + 2)) + M * (grid.rightEndpoint - grid.leftEndpoint) ^ 2 ≤ r) :
    Set.MapsTo (solutionOp grid f g α β)
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ)))
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) := by
  intro u _
  refine ⟨?_, solutionOp_mem_affineSpace grid f g α β u⟩
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hfM 0 0 0)
  have hr_nonneg : 0 ≤ r := by
    have hnonneg :
        0 ≤ g (Fin.last (n + 2)) + M * (grid.rightEndpoint - grid.leftEndpoint) ^ 2 := by
      positivity
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_nonneg]
  intro k
  rw [Real.norm_eq_abs]
  have habs := abs_solutionOp_le grid f g α β u hM hfM k
  rw [abs_of_nonneg hg] at habs
  exact habs.trans hr

/-- Under continuity of `f` in `(x, y)`, nonnegativity of `g`, and `α ≤ β` on the grid, the
auxiliary modified boundary value problem admits at least one solution `u`. -/
theorem exists_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β : Fin (n + 3) → ℝ)
    (hf_cont : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hg_nonneg : ∀ i : Fin (n + 3), 0 ≤ g i) (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) :
    ∃ u : Fin (n + 3) → ℝ, IsAuxSolution grid f g α β u := by
  obtain ⟨M, hM_pos, hfM⟩ := exists_bound_tildeF grid f α β hf_cont hαβ
  let r : ℝ := g (Fin.last (n + 2)) + M * (grid.rightEndpoint - grid.leftEndpoint) ^ 2
  have hg_last : 0 ≤ g (Fin.last (n + 2)) := hg_nonneg (Fin.last (n + 2))
  have hr : |g (Fin.last (n + 2))| ≤ r := by
    rw [abs_of_nonneg hg_last]
    exact le_add_of_nonneg_right (mul_nonneg hM_pos.le (sq_nonneg _))
  have hcont : ContinuousOn (solutionOp grid f g α β)
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) :=
    (continuous_solutionOp grid f g α β hf_cont hαβ).continuousOn
  have hmap := mapsTo_solutionOp_closedBall grid f g α β M r hg_last hfM le_rfl
  obtain ⟨u, _, hu_fix⟩ := exists_isFixedPt_closedBall_affineSpace grid g hr hcont hmap
  exact ⟨u, isAuxSolution_of_isFixedPt_solutionOp grid f g α β u hu_fix⟩

private lemma sub_stepSize_mul_deltaDeriv {n : ℕ} (grid : TimeGrid n)
    (u : Fin (n + 3) → ℝ) (m : Fin (n + 1)) :
    u m.succ.castSucc - grid.stepSize m.castSucc * deltaDeriv grid u m.castSucc =
      u m.castSucc.castSucc := by
  rw [deltaDeriv_def, Fin.succ_castSucc, mul_div_cancel₀ _ (grid.stepSize_ne_zero m.castSucc)]
  ring

/-- Upper bound verification: if `f` is antitone in its third argument, `β` is an upper solution,
and `α ≤ β`, then any solution `u` of the auxiliary problem satisfies `u ≤ β` at every node. -/
theorem le_upperSolution_of_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ)
    (hf_mono : ∀ i : Fin (n + 3), ∀ x : ℝ, Antitone (f (grid i) x))
    (hβ : IsUpperSolution grid f g β) (hαβ : ∀ i : Fin (n + 3), α i ≤ β i)
    (hu : IsAuxSolution grid f g α β u) :
    ∀ i : Fin (n + 3), u i ≤ β i := by
  by_contra! hnot
  let w : Fin (n + 3) → ℝ := u - β
  have hpos : ∃ k : Fin (n + 3), 0 < w k := by
    obtain ⟨k, hk⟩ := hnot
    exact ⟨k, sub_pos.mpr hk⟩
  rw [isAuxSolution_iff] at hu
  rw [isUpperSolution_iff] at hβ
  have h0 : 0 ≤ deltaDeriv grid w 0 := by
    rw [deltaDeriv_sub, hu.2.1, zero_sub]
    exact neg_nonneg.mpr hβ.2.1
  have hlast : w (Fin.last (n + 2)) ≤ 0 := by
    change u (Fin.last (n + 2)) - β (Fin.last (n + 2)) ≤ 0
    rw [hu.2.2]
    exact sub_nonpos.mpr hβ.2.2
  obtain ⟨m, hm_pos, hm_max⟩ := exists_interior_max_of_boundary_le grid w h0 hlast hpos
  have hmax_dd : secondDeltaDeriv grid w m ≤ 0 := secondDeltaDeriv_nonpos_of_isMax grid w m hm_max
  have hm_gt : β m.succ.castSucc < u m.succ.castSucc := sub_pos.mp hm_pos
  have hu_eq := hu.1 m
  have hβ_le := hβ.1 m
  rw [tildeF_of_gt_upper grid f α β m _ _ hm_gt, sub_stepSize_mul_deltaDeriv] at hu_eq
  have hsig : sigma α β m (u m.castSucc.castSucc) ≤ β m.castSucc.castSucc :=
    sigma_le_upper α β m (u m.castSucc.castSucc) (hαβ m.castSucc.castSucc)
  have hslope :
      deltaDeriv grid β m.castSucc ≤
        (β m.succ.castSucc - sigma α β m (u m.castSucc.castSucc)) / grid.stepSize m.castSucc := by
    rw [deltaDeriv_def, Fin.succ_castSucc]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hsig _) (grid.stepSize_pos m.castSucc).le
  have hf_le := hf_mono m.succ.castSucc (β m.succ.castSucc) hslope
  have hgap_pos :
      0 < (u m.succ.castSucc - β m.succ.castSucc) /
        (u m.succ.castSucc - β m.succ.castSucc + 1) :=
    div_pos hm_pos (by linarith)
  have hdd_pos : 0 < secondDeltaDeriv grid w m := by
    rw [secondDeltaDeriv_sub]
    linarith
  exact not_lt_of_ge hmax_dd hdd_pos

/-- Lower bound verification: if `f` is antitone in its third argument, `α` is a lower solution,
and `α ≤ β`, then any solution `u` of the auxiliary problem satisfies `α ≤ u` at every node. -/
theorem lowerSolution_le_of_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ)
    (hf_mono : ∀ i : Fin (n + 3), ∀ x : ℝ, Antitone (f (grid i) x))
    (hα : IsLowerSolution grid f g α) (hαβ : ∀ i : Fin (n + 3), α i ≤ β i)
    (hu : IsAuxSolution grid f g α β u) :
    ∀ i : Fin (n + 3), α i ≤ u i := by
  by_contra! hnot
  let w : Fin (n + 3) → ℝ := α - u
  have hpos : ∃ k : Fin (n + 3), 0 < w k := by
    obtain ⟨k, hk⟩ := hnot
    exact ⟨k, sub_pos.mpr hk⟩
  rw [isAuxSolution_iff] at hu
  rw [isLowerSolution_iff] at hα
  have h0 : 0 ≤ deltaDeriv grid w 0 := by
    rw [deltaDeriv_sub, hu.2.1, sub_zero]
    exact hα.2.1
  have hlast : w (Fin.last (n + 2)) ≤ 0 := by
    change α (Fin.last (n + 2)) - u (Fin.last (n + 2)) ≤ 0
    rw [hu.2.2]
    exact sub_nonpos.mpr hα.2.2
  obtain ⟨m, hm_pos, hm_max⟩ := exists_interior_max_of_boundary_le grid w h0 hlast hpos
  have hmax_dd : secondDeltaDeriv grid w m ≤ 0 := secondDeltaDeriv_nonpos_of_isMax grid w m hm_max
  have hm_lt : u m.succ.castSucc < α m.succ.castSucc := sub_pos.mp hm_pos
  have hu_eq := hu.1 m
  have hα_ge := hα.1 m
  rw [tildeF_of_lt_lower grid f α β m _ _ (hαβ m.succ.castSucc) hm_lt,
    sub_stepSize_mul_deltaDeriv] at hu_eq
  have hsig : α m.castSucc.castSucc ≤ sigma α β m (u m.castSucc.castSucc) :=
    lower_le_sigma α β m (u m.castSucc.castSucc) (hαβ m.castSucc.castSucc)
  have hslope :
      (α m.succ.castSucc - sigma α β m (u m.castSucc.castSucc)) / grid.stepSize m.castSucc ≤
        deltaDeriv grid α m.castSucc := by
    rw [deltaDeriv_def, Fin.succ_castSucc]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hsig _) (grid.stepSize_pos m.castSucc).le
  have hf_le := hf_mono m.succ.castSucc (α m.succ.castSucc) hslope
  have hgap_pos :
      0 < (α m.succ.castSucc - u m.succ.castSucc) /
        (α m.succ.castSucc - u m.succ.castSucc + 1) :=
    div_pos hm_pos (by linarith)
  have hdd_pos : 0 < secondDeltaDeriv grid w m := by
    rw [secondDeltaDeriv_sub]
    linarith
  exact not_lt_of_ge hmax_dd hdd_pos

/-- Combined enclosure theorem: every solution `u` of the auxiliary boundary value problem lies
between `α` and `β` at every grid node. -/
theorem between_of_isAuxSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β u : Fin (n + 3) → ℝ)
    (hf_mono : ∀ i : Fin (n + 3), ∀ x : ℝ, Antitone (f (grid i) x))
    (hα : IsLowerSolution grid f g α) (hβ : IsUpperSolution grid f g β)
    (hαβ : ∀ i : Fin (n + 3), α i ≤ β i) (hu : IsAuxSolution grid f g α β u) :
    ∀ i : Fin (n + 3), α i ≤ u i ∧ u i ≤ β i := fun i ↦
  ⟨lowerSolution_le_of_isAuxSolution grid f g α β u hf_mono hα hαβ hu i,
    le_upperSolution_of_isAuxSolution grid f g α β u hf_mono hβ hαβ hu i⟩

/-- Main existence theorem: given ordered lower and upper solutions `α` and `β` on
`{0, ..., n + 1}`, a continuous nonlinearity `f` antitone in its third variable, and nonnegative
boundary data `g`, there exists a solution `u` of the discrete mixed boundary value problem
satisfying `α(t_i) ≤ u(t_i) ≤ β(t_i)` for all `i ∈ {0, ..., n + 2}`. -/
theorem exists_solution_between {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α β : Fin (n + 3) → ℝ) (hα : IsLowerSolution grid f g α)
    (hβ : IsUpperSolution grid f g β)
    (hαβ : ∀ i : Fin (n + 2), α i.castSucc ≤ β i.castSucc)
    (hf_cont : ∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2))
    (hf_mono : ∀ i : Fin (n + 3), ∀ x : ℝ, Antitone (f (grid i) x))
    (hg_nonneg : ∀ i : Fin (n + 3), 0 ≤ g i) :
    ∃ u : Fin (n + 3) → ℝ, IsSolution grid f g u ∧ ∀ i : Fin (n + 3), α i ≤ u i ∧ u i ≤ β i := by
  have hα_last : α (Fin.last (n + 2)) ≤ g (Fin.last (n + 2)) :=
    ((isLowerSolution_iff grid f g α).mp hα).2.2
  have hβ_last : g (Fin.last (n + 2)) ≤ β (Fin.last (n + 2)) :=
    ((isUpperSolution_iff grid f g β).mp hβ).2.2
  have hαβ_all : ∀ i : Fin (n + 3), α i ≤ β i :=
    Fin.lastCases (le_trans hα_last hβ_last) hαβ
  obtain ⟨u, hu_aux⟩ := exists_isAuxSolution grid f g α β hf_cont hg_nonneg hαβ_all
  have hbetw := between_of_isAuxSolution grid f g α β u hf_mono hα hβ hαβ_all hu_aux
  exact ⟨u, (isAuxSolution_iff_isSolution_of_between grid f g α β u hbetw).mp hu_aux, hbetw⟩

/-- Sample non-uniform quadratic time grid with `5` nodes (`n = 2`). -/
def sampleNonUniformGrid : TimeGrid 2 :=
  quadraticTimeGrid 2

/-- Definitional unfolding of `sampleNonUniformGrid`. -/
lemma sampleNonUniformGrid_def : sampleNonUniformGrid = quadraticTimeGrid 2 :=
  rfl

/-- Pointwise evaluation of `sampleNonUniformGrid`. -/
@[simp, grind =]
lemma sampleNonUniformGrid_apply (i : Fin 5) : sampleNonUniformGrid i = (i.val : ℝ) ^ 2 :=
  rfl

/-- Sample nonlinearity `f(t, x, y) = (1 + t / 10) (4 - x^2) / 20 - y^3`, continuous in `(x, y)`
and antitone in `y`. -/
noncomputable def sampleNonlinearity (t x y : ℝ) : ℝ :=
  (1 + t / 10) * (4 - x ^ 2) / 20 - y ^ 3

/-- Definitional unfolding of `sampleNonlinearity`. -/
lemma sampleNonlinearity_def :
    sampleNonlinearity = fun t x y ↦ (1 + t / 10) * (4 - x ^ 2) / 20 - y ^ 3 :=
  rfl

/-- Pointwise evaluation of `sampleNonlinearity`. -/
@[simp, grind =]
lemma sampleNonlinearity_apply (t x y : ℝ) :
    sampleNonlinearity t x y = (1 + t / 10) * (4 - x ^ 2) / 20 - y ^ 3 :=
  rfl

/-- Sample strictly positive boundary data `g` on the `5`-node grid. -/
noncomputable def sampleBoundary : Fin 5 → ℝ :=
  ![1, 6 / 5, 7 / 5, 8 / 5, 2]

/-- Definitional unfolding of `sampleBoundary`. -/
lemma sampleBoundary_def : sampleBoundary = ![1, 6 / 5, 7 / 5, 8 / 5, 2] :=
  rfl

/-- Pointwise evaluation of `sampleBoundary`. -/
@[simp, grind =]
lemma sampleBoundary_apply (i : Fin 5) :
    sampleBoundary i = (![1, 6 / 5, 7 / 5, 8 / 5, 2] : Fin 5 → ℝ) i :=
  rfl

/-- Sample constant lower solution `α ≡ 0`. -/
def sampleLower : Fin 5 → ℝ :=
  fun _ ↦ 0

/-- Definitional unfolding of `sampleLower`. -/
lemma sampleLower_def : sampleLower = fun _ ↦ 0 :=
  rfl

/-- Pointwise evaluation of `sampleLower`. -/
@[simp, grind =]
lemma sampleLower_apply (i : Fin 5) : sampleLower i = 0 :=
  rfl

/-- Sample constant upper solution `β ≡ 2`. -/
def sampleUpper : Fin 5 → ℝ :=
  fun _ ↦ 2

/-- Definitional unfolding of `sampleUpper`. -/
lemma sampleUpper_def : sampleUpper = fun _ ↦ 2 :=
  rfl

/-- Pointwise evaluation of `sampleUpper`. -/
@[simp, grind =]
lemma sampleUpper_apply (i : Fin 5) : sampleUpper i = 2 :=
  rfl

/-- `sampleLower ≡ 0` is a lower solution for the sample boundary value problem. -/
theorem sampleLower_isLowerSolution :
    IsLowerSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleLower := by
  rw [sampleLower_def]
  refine const_isLowerSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary 0
    (fun j ↦ ?_) ?_
  · rw [sampleNonlinearity_apply, sampleNonUniformGrid_apply]
    have hsq : (0 : ℝ) ≤ ((j.succ.castSucc : Fin 5).val : ℝ) ^ 2 := sq_nonneg _
    linarith
  · have hlast4 : (Fin.last (2 + 2) : Fin 5) = 4 := rfl
    rw [sampleBoundary_apply, hlast4]
    norm_num

/-- `sampleUpper ≡ 2` is an upper solution for the sample boundary value problem. -/
theorem sampleUpper_isUpperSolution :
    IsUpperSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleUpper := by
  rw [sampleUpper_def]
  refine const_isUpperSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary 2
    (fun j ↦ ?_) ?_
  · rw [sampleNonlinearity_apply]
    norm_num
  · have hlast4 : (Fin.last (2 + 2) : Fin 5) = 4 := rfl
    rw [sampleBoundary_apply, hlast4]
    norm_num

/-- Intended-domain joint non-vacuity witness: on `sampleNonUniformGrid` (which has distinct
step sizes), `sampleNonlinearity`, `sampleBoundary`, `sampleLower`, and `sampleUpper` satisfy
all hypotheses of the main existence theorem and admit a solution `u` with
`sampleLower ≤ u ≤ sampleUpper`. -/
theorem intended_domain_joint_witness :
    sampleNonUniformGrid.stepSize 0 ≠ sampleNonUniformGrid.stepSize 1 ∧
      IsLowerSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleLower ∧
      IsUpperSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleUpper ∧
      (∀ i : Fin 4, sampleLower i.castSucc ≤ sampleUpper i.castSucc) ∧
      (∀ i : Fin 5, Continuous (fun p : ℝ × ℝ ↦
        sampleNonlinearity (sampleNonUniformGrid i) p.1 p.2)) ∧
      (∀ i : Fin 5, ∀ x : ℝ, Antitone (sampleNonlinearity (sampleNonUniformGrid i) x)) ∧
      (∀ i : Fin 5, 0 < sampleBoundary i) ∧
      (∀ i : Fin 5, 0 ≤ sampleBoundary i) ∧
      ∃ u : Fin 5 → ℝ,
        IsSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary u ∧
          ∀ i : Fin 5, sampleLower i ≤ u i ∧ u i ≤ sampleUpper i := by
  have hstep : sampleNonUniformGrid.stepSize 0 ≠ sampleNonUniformGrid.stepSize 1 := by
    simp only [TimeGrid.stepSize_def, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      sampleNonUniformGrid_apply, Fin.val_one, Fin.val_zero, Fin.succ_one_eq_two,
      Fin.castSucc_one, Fin.val_two]
    norm_num
  have hLow :
      IsLowerSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleLower :=
    sampleLower_isLowerSolution
  have hUpp :
      IsUpperSolution sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleUpper :=
    sampleUpper_isUpperSolution
  have hord : ∀ i : Fin 4, sampleLower i.castSucc ≤ sampleUpper i.castSucc := fun i ↦ by
    rw [sampleLower_apply, sampleUpper_apply]
    norm_num
  have hfCont :
      ∀ i : Fin 5,
        Continuous (fun p : ℝ × ℝ ↦ sampleNonlinearity (sampleNonUniformGrid i) p.1 p.2) := by
    intro i
    simp_rw [sampleNonlinearity_apply]
    fun_prop
  have hfMono :
      ∀ i : Fin 5, ∀ x : ℝ, Antitone (sampleNonlinearity (sampleNonUniformGrid i) x) := by
    intro i x y₁ y₂ hy
    rw [sampleNonlinearity_apply, sampleNonlinearity_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (add_nonneg (sq_nonneg (2 * y₁ + y₂))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg y₂)))]
  have hgPos : ∀ i : Fin 5, 0 < sampleBoundary i := by
    intro i
    rw [sampleBoundary_apply]
    fin_cases i <;> norm_num
  have hgNonneg : ∀ i : Fin 5, 0 ≤ sampleBoundary i := fun i ↦ (hgPos i).le
  have hEx :=
    exists_solution_between sampleNonUniformGrid sampleNonlinearity sampleBoundary sampleLower
      sampleUpper hLow hUpp hord hfCont hfMono hgNonneg
  exact ⟨hstep, hLow, hUpp, hord, hfCont, hfMono, hgPos, hgNonneg, hEx⟩

end Papers.arxiv_2508_04706
