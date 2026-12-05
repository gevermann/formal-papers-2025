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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Basic

/-!
# Non-Uniform Time Grids and Discrete Delta Calculus

This module formalizes non-uniform discrete time grids, first- and second-order forward delta
derivatives, the discrete second-derivative maximum principle, and the boundary value problem,
lower solution, and upper solution predicates for second-order difference equations on non-uniform
grids (`arXiv:2508.04706v1`).

## Main declarations

- `Papers.arxiv_2508_04706.TimeGrid`: non-uniform time grid `t₀ < t₁ < ... < t_{n+2}` indexed by
  `Fin (n + 3)`, with `CoeFun` coercion, `TimeGrid.leftEndpoint`,
  `TimeGrid.leftEndpoint_def`, `TimeGrid.rightEndpoint`, `TimeGrid.rightEndpoint_def`,
  `TimeGrid.leftEndpoint_lt_rightEndpoint`, `TimeGrid.stepSize`, `TimeGrid.stepSize_def`,
  `TimeGrid.stepSize_pos`, `TimeGrid.stepSize_ne_zero`, `TimeGrid.exists_stepSize_bounds`,
  `TimeGrid.sum_stepSize`, `TimeGrid.sum_filter_stepSize_le`, `TimeGrid.continuous_on_range`, and
  `TimeGrid.continuousOnGrid_iff_continuous_prod`.
- `Papers.arxiv_2508_04706.deltaDeriv`, `Papers.arxiv_2508_04706.deltaDeriv_def`: first forward
  delta derivative on a non-uniform grid, with linearity, constant/zero, continuity
  (`continuous_deltaDeriv`), and constancy (`eq_succ_of_deltaDeriv_zero`) lemmas.
- `Papers.arxiv_2508_04706.secondDeltaDeriv`, `Papers.arxiv_2508_04706.secondDeltaDeriv_def`:
  second forward delta derivative on a non-uniform grid, with linearity and constant/zero lemmas.
- `Papers.arxiv_2508_04706.secondDeltaDeriv_nonpos_of_isMax`,
  `Papers.arxiv_2508_04706.exists_interior_max_of_boundary_le`: discrete second-derivative
  maximum principle and interior maximum localization under boundary conditions.
- `Papers.arxiv_2508_04706.IsSolution`, `Papers.arxiv_2508_04706.isSolution_def`,
  `Papers.arxiv_2508_04706.isSolution_iff`,
  `Papers.arxiv_2508_04706.IsLowerSolution`, `Papers.arxiv_2508_04706.isLowerSolution_def`,
  `Papers.arxiv_2508_04706.isLowerSolution_iff`,
  `Papers.arxiv_2508_04706.IsUpperSolution`, `Papers.arxiv_2508_04706.isUpperSolution_def`,
  `Papers.arxiv_2508_04706.isUpperSolution_iff`,
  `Papers.arxiv_2508_04706.const_isLowerSolution`,
  `Papers.arxiv_2508_04706.const_isUpperSolution`: solution, lower solution, and upper solution
  predicates and constant-function criteria for the second-order discrete boundary value problem.
- `Papers.arxiv_2508_04706.quadraticTimeGrid`,
  `Papers.arxiv_2508_04706.quadraticTimeGrid_def`,
  `Papers.arxiv_2508_04706.quadraticTimeGrid_apply`,
  `Papers.arxiv_2508_04706.exists_nonuniform_timeGrid`: non-uniform grid witness verifying
  distinct step sizes.

## Source correspondence

- `FirstDraft.tex` (Section 1; Section 4).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_04706

/-- A non-uniform time grid `t₀ < t₁ < ... < t_{n+2}` consisting of `n + 3` strictly increasing
real nodes. -/
@[ext]
structure TimeGrid (n : ℕ) where
  /-- Strictly increasing grid nodes indexed by `Fin (n + 3)`. -/
  points : Fin (n + 3) → ℝ
  /-- Strict monotonicity of the grid nodes. -/
  strictMono : StrictMono points

/-- Coercion from a non-uniform time grid to its underlying node function. -/
instance (n : ℕ) : CoeFun (TimeGrid n) (fun _ ↦ Fin (n + 3) → ℝ) :=
  ⟨TimeGrid.points⟩

/-- The left endpoint `t₀` of a non-uniform time grid. -/
def TimeGrid.leftEndpoint {n : ℕ} (grid : TimeGrid n) : ℝ :=
  grid 0

/-- Definitional unfolding of `TimeGrid.leftEndpoint`. -/
@[simp]
lemma TimeGrid.leftEndpoint_def {n : ℕ} (grid : TimeGrid n) :
    grid.leftEndpoint = grid 0 :=
  rfl

/-- The right endpoint `t_{n+2}` of a non-uniform time grid. -/
def TimeGrid.rightEndpoint {n : ℕ} (grid : TimeGrid n) : ℝ :=
  grid (Fin.last (n + 2))

/-- Definitional unfolding of `TimeGrid.rightEndpoint`. -/
@[simp]
lemma TimeGrid.rightEndpoint_def {n : ℕ} (grid : TimeGrid n) :
    grid.rightEndpoint = grid (Fin.last (n + 2)) :=
  rfl

/-- The left endpoint of a non-uniform time grid is strictly less than its right endpoint. -/
theorem TimeGrid.leftEndpoint_lt_rightEndpoint {n : ℕ} (grid : TimeGrid n) :
    grid.leftEndpoint < grid.rightEndpoint :=
  grid.strictMono (Nat.zero_lt_succ (n + 1))

/-- The `i`-th step size `h_i = t_{i+1} - t_i` of a non-uniform time grid. -/
def TimeGrid.stepSize {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) : ℝ :=
  grid i.succ - grid i.castSucc

/-- Definitional unfolding of `TimeGrid.stepSize`. -/
lemma TimeGrid.stepSize_def {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) :
    grid.stepSize i = grid i.succ - grid i.castSucc :=
  rfl

/-- Every step size `h_i` of a non-uniform time grid is strictly positive. -/
theorem TimeGrid.stepSize_pos {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) :
    0 < grid.stepSize i :=
  sub_pos.mpr (grid.strictMono Fin.castSucc_lt_succ)

/-- Every step size `h_i` of a non-uniform time grid is nonzero. -/
lemma TimeGrid.stepSize_ne_zero {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) :
    grid.stepSize i ≠ 0 :=
  (grid.stepSize_pos i).ne'

/-- Every non-uniform time grid admits positive uniform lower and upper bounds
`0 < hMin ≤ h_i ≤ hMax` on its step sizes. -/
theorem TimeGrid.exists_stepSize_bounds {n : ℕ} (grid : TimeGrid n) :
    ∃ hMin hMax : ℝ, 0 < hMin ∧
      ∀ i : Fin (n + 2), hMin ≤ grid.stepSize i ∧ grid.stepSize i ≤ hMax := by
  let S : Finset ℝ := Finset.univ.image grid.stepSize
  have hS : S.Nonempty := Finset.univ_nonempty.image grid.stepSize
  refine ⟨S.min' hS, S.max' hS, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact grid.stepSize_pos i
  · exact Finset.min'_le S (grid.stepSize i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.le_max' S (grid.stepSize i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma fin_sum_sub_succ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin m, (f (Fin.castSucc i).succ - f (Fin.castSucc i).castSucc) =
        f (Fin.last m).castSucc - f 0 := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih (fun k ↦ f k.castSucc)
    rw [h1, Fin.succ_last]
    ring

/-- The sum of all step sizes of a non-uniform time grid telescopes to `t_{n+2} - t_0`. -/
theorem TimeGrid.sum_stepSize {n : ℕ} (grid : TimeGrid n) :
    ∑ i : Fin (n + 2), grid.stepSize i = grid.rightEndpoint - grid.leftEndpoint :=
  fin_sum_sub_succ grid

/-- Any partial sum of step sizes over a filtered index set is bounded above by `t_{n+2} - t_0`. -/
theorem TimeGrid.sum_filter_stepSize_le {n : ℕ} (grid : TimeGrid n)
    (p : Fin (n + 2) → Prop) [DecidablePred p] :
    ∑ i : Fin (n + 2) with p i, grid.stepSize i ≤ grid.rightEndpoint - grid.leftEndpoint := by
  rw [← grid.sum_stepSize]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset p Finset.univ)
    fun i _ _ ↦ (grid.stepSize_pos i).le

/-- Every real-valued function restricted to the finite grid range `Set.range grid.points` is
continuous in the subspace topology. -/
theorem TimeGrid.continuous_on_range {n : ℕ} (grid : TimeGrid n) (φ : ℝ → ℝ) :
    Continuous (fun t : Set.range grid.points ↦ φ t.1) := by
  have hdisc : DiscreteTopology (Set.range grid.points) :=
    @Finite.instDiscreteTopology _ _ _ (Set.finite_range grid.points).to_subtype
  exact continuous_of_discreteTopology

/-- Joint continuity of `f` on `Set.range grid.points × ℝ × ℝ` is equivalent to continuity of
`(x, y) ↦ f (grid i) x y` at each grid node `i`. -/
theorem TimeGrid.continuousOnGrid_iff_continuous_prod {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) :
    (∀ i : Fin (n + 3), Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ↔
      Continuous (fun p : Set.range grid.points × ℝ × ℝ ↦ f p.1.1 p.2.1 p.2.2) := by
  have hdisc : DiscreteTopology (Set.range grid.points) :=
    @Finite.instDiscreteTopology _ _ _ (Set.finite_range grid.points).to_subtype
  rw [continuous_prod_of_discrete_left]
  constructor
  · intro h t
    rcases t.2 with ⟨i, hi⟩
    simpa only [← hi] using h i
  · intro h i
    exact h ⟨grid i, ⟨i, rfl⟩⟩

/-- First forward delta derivative `(u (i + 1) - u i) / h_i` of a grid function `u`. -/
noncomputable def deltaDeriv {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 2)) : ℝ :=
  (u i.succ - u i.castSucc) / grid.stepSize i

/-- Definitional unfolding of `deltaDeriv`. -/
lemma deltaDeriv_def {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    deltaDeriv grid u i = (u i.succ - u i.castSucc) / grid.stepSize i :=
  rfl

/-- Additivity of the first forward delta derivative. -/
@[simp]
lemma deltaDeriv_add {n : ℕ} (grid : TimeGrid n) (u v : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    deltaDeriv grid (u + v) i = deltaDeriv grid u i + deltaDeriv grid v i := by
  simp only [deltaDeriv, Pi.add_apply]
  ring

/-- Difference rule for the first forward delta derivative. -/
@[simp]
lemma deltaDeriv_sub {n : ℕ} (grid : TimeGrid n) (u v : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    deltaDeriv grid (u - v) i = deltaDeriv grid u i - deltaDeriv grid v i := by
  simp only [deltaDeriv, Pi.sub_apply]
  ring

/-- Negation rule for the first forward delta derivative. -/
@[simp]
lemma deltaDeriv_neg {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    deltaDeriv grid (-u) i = -deltaDeriv grid u i := by
  simp only [deltaDeriv, Pi.neg_apply]
  ring

/-- Scalar multiplication rule for the first forward delta derivative. -/
@[simp]
lemma deltaDeriv_smul {n : ℕ} (grid : TimeGrid n) (c : ℝ) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 2)) :
    deltaDeriv grid (c • u) i = c * deltaDeriv grid u i := by
  simp only [deltaDeriv, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first forward delta derivative of a constant grid function vanishes. -/
@[simp]
lemma deltaDeriv_const {n : ℕ} (grid : TimeGrid n) (c : ℝ) (i : Fin (n + 2)) :
    deltaDeriv grid (fun _ ↦ c) i = 0 := by
  simp only [deltaDeriv, sub_self, zero_div]

/-- The first forward delta derivative of the zero grid function vanishes. -/
@[simp]
lemma deltaDeriv_zero {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) :
    deltaDeriv grid 0 i = 0 := by
  simp only [deltaDeriv, Pi.zero_apply, sub_self, zero_div]

/-- Continuity of the map `u ↦ deltaDeriv grid u i` on the space of grid functions. -/
theorem continuous_deltaDeriv {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 2)) :
    Continuous (fun u : Fin (n + 3) → ℝ ↦ deltaDeriv grid u i) := by
  simp only [deltaDeriv_def]
  fun_prop

/-- Vanishing of `deltaDeriv grid u i` implies `u (i + 1) = u i`. -/
theorem eq_succ_of_deltaDeriv_zero {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 2)) (h : deltaDeriv grid u i = 0) : u i.succ = u i.castSucc := by
  rw [deltaDeriv, div_eq_zero_iff] at h
  rcases h with hsub | hstep
  · exact sub_eq_zero.mp hsub
  · exact absurd hstep (grid.stepSize_ne_zero i)

/-- Second forward delta derivative `(u^Δ (i + 1) - u^Δ i) / h_i` of a grid function `u`. -/
noncomputable def secondDeltaDeriv {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  (deltaDeriv grid u i.succ - deltaDeriv grid u i.castSucc) / grid.stepSize i.castSucc

/-- Definitional unfolding of `secondDeltaDeriv`. -/
lemma secondDeltaDeriv_def {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) :
    secondDeltaDeriv grid u i =
      (deltaDeriv grid u i.succ - deltaDeriv grid u i.castSucc) / grid.stepSize i.castSucc :=
  rfl

/-- Additivity of the second forward delta derivative. -/
@[simp]
lemma secondDeltaDeriv_add {n : ℕ} (grid : TimeGrid n) (u v : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) :
    secondDeltaDeriv grid (u + v) i = secondDeltaDeriv grid u i + secondDeltaDeriv grid v i := by
  simp only [secondDeltaDeriv, deltaDeriv_add]
  ring

/-- Difference rule for the second forward delta derivative. -/
@[simp]
lemma secondDeltaDeriv_sub {n : ℕ} (grid : TimeGrid n) (u v : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) :
    secondDeltaDeriv grid (u - v) i = secondDeltaDeriv grid u i - secondDeltaDeriv grid v i := by
  simp only [secondDeltaDeriv, deltaDeriv_sub]
  ring

/-- Negation rule for the second forward delta derivative. -/
@[simp]
lemma secondDeltaDeriv_neg {n : ℕ} (grid : TimeGrid n) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) :
    secondDeltaDeriv grid (-u) i = -secondDeltaDeriv grid u i := by
  simp only [secondDeltaDeriv, deltaDeriv_neg]
  ring

/-- Scalar multiplication rule for the second forward delta derivative. -/
@[simp]
lemma secondDeltaDeriv_smul {n : ℕ} (grid : TimeGrid n) (c : ℝ) (u : Fin (n + 3) → ℝ)
    (i : Fin (n + 1)) :
    secondDeltaDeriv grid (c • u) i = c * secondDeltaDeriv grid u i := by
  simp only [secondDeltaDeriv, deltaDeriv_smul]
  ring

/-- The second forward delta derivative of a constant grid function vanishes. -/
@[simp]
lemma secondDeltaDeriv_const {n : ℕ} (grid : TimeGrid n) (c : ℝ) (i : Fin (n + 1)) :
    secondDeltaDeriv grid (fun _ ↦ c) i = 0 := by
  simp only [secondDeltaDeriv, deltaDeriv_const, sub_self, zero_div]

/-- The second forward delta derivative of the zero grid function vanishes. -/
@[simp]
lemma secondDeltaDeriv_zero {n : ℕ} (grid : TimeGrid n) (i : Fin (n + 1)) :
    secondDeltaDeriv grid 0 i = 0 := by
  simp only [secondDeltaDeriv, deltaDeriv_zero, sub_self, zero_div]

/-- Discrete second-derivative test at an interior maximum: if `w` attains its global maximum
at the interior index `m + 1`, then `w^{ΔΔ}(t_m) ≤ 0`. -/
theorem secondDeltaDeriv_nonpos_of_isMax {n : ℕ} (grid : TimeGrid n) (w : Fin (n + 3) → ℝ)
    (m : Fin (n + 1)) (hmax : ∀ k : Fin (n + 3), w k ≤ w m.succ.castSucc) :
    secondDeltaDeriv grid w m ≤ 0 := by
  have hsucc : deltaDeriv grid w m.succ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax m.succ.succ))
      (grid.stepSize_pos m.succ).le
  have hcast : 0 ≤ deltaDeriv grid w m.castSucc := by
    refine div_nonneg (sub_nonneg.mpr ?_) (grid.stepSize_pos m.castSucc).le
    rw [Fin.succ_castSucc]
    exact hmax m.castSucc.castSucc
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans hsucc hcast))
    (grid.stepSize_pos m.castSucc).le

/-- If `w` satisfies `0 ≤ w^Δ(t_0)`, `w(t_{n+2}) ≤ 0`, and `0 < w(t_k)` for some `k`, then `w`
attains a strictly positive global maximum at an interior node `t_{m+1}` (`m : Fin (n + 1)`). -/
theorem exists_interior_max_of_boundary_le {n : ℕ} (grid : TimeGrid n) (w : Fin (n + 3) → ℝ)
    (h0 : 0 ≤ deltaDeriv grid w 0) (hlast : w (Fin.last (n + 2)) ≤ 0)
    (hpos : ∃ k : Fin (n + 3), 0 < w k) :
    ∃ m : Fin (n + 1), 0 < w m.succ.castSucc ∧ ∀ k : Fin (n + 3), w k ≤ w m.succ.castSucc := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨kPos, hkPos⟩ := hpos
  have hk₀_pos : 0 < w k₀ := lt_of_lt_of_le hkPos (hk₀ kPos (Finset.mem_univ kPos))
  have hk₀_ne_last : k₀ ≠ Fin.last (n + 2) := by
    rintro rfl
    exact not_lt_of_ge hlast hk₀_pos
  by_cases hk₀_zero : k₀ = 0
  · subst hk₀_zero
    have h0_le_1 : w 0 ≤ w (0 : Fin (n + 1)).succ.castSucc := by
      have hnum : 0 ≤ w (0 : Fin (n + 2)).succ - w (0 : Fin (n + 2)).castSucc := by
        by_contra! hlt
        have hneg : deltaDeriv grid w 0 < 0 :=
          div_neg_of_neg_of_pos hlt (grid.stepSize_pos 0)
        exact not_lt_of_ge h0 hneg
      have h01 : w 0 ≤ w 1 := by
        simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, sub_nonneg] using hnum
      simpa only [Fin.succ_zero_eq_one, Fin.castSucc_one] using h01
    refine ⟨0, lt_of_lt_of_le hk₀_pos h0_le_1, fun k ↦ ?_⟩
    exact le_trans (hk₀ k (Finset.mem_univ k)) h0_le_1
  · have hk₀_val_pos : 0 < k₀.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk₀_zero)
    have hk₀_val_lt : k₀.val < n + 2 :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp k₀.isLt) (Fin.val_ne_of_ne hk₀_ne_last)
    let m : Fin (n + 1) := ⟨k₀.val - 1, by omega⟩
    have hidx : m.succ.castSucc = k₀ := Fin.ext (by simp [m]; omega)
    refine ⟨m, ?_, fun k ↦ ?_⟩
    · simpa only [hidx] using hk₀_pos
    · simpa only [hidx] using hk₀ k (Finset.mem_univ k)

/-- A grid function `u` is a solution of the mixed boundary value problem
`u^{ΔΔ}(t_j) + f(t_{j+1}, u(t_{j+1}), u^Δ(t_j)) = 0` with `u^Δ(t_0) = 0` and
`u(t_{n+2}) = g(t_{n+2})`. -/
def IsSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g u : Fin (n + 3) → ℝ) : Prop :=
  (∀ j : Fin (n + 1),
    secondDeltaDeriv grid u j +
      f (grid j.succ.castSucc) (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
    deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2))

/-- Definitional unfolding of `IsSolution`. -/
lemma isSolution_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g u : Fin (n + 3) → ℝ) :
    IsSolution grid f g u =
      ((∀ j : Fin (n + 1),
          secondDeltaDeriv grid u j +
            f (grid j.succ.castSucc) (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
        deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2))) :=
  rfl

/-- Characterization of `IsSolution` by the interior difference equation and boundary
conditions. -/
@[simp, grind =]
lemma isSolution_iff {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g u : Fin (n + 3) → ℝ) :
    IsSolution grid f g u ↔
      (∀ j : Fin (n + 1),
          secondDeltaDeriv grid u j +
            f (grid j.succ.castSucc) (u j.succ.castSucc) (deltaDeriv grid u j.castSucc) = 0) ∧
        deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2)) :=
  Iff.rfl

/-- A grid function `α` is a lower solution of the mixed boundary value problem if
`0 ≤ α^{ΔΔ}(t_j) + f(t_{j+1}, α(t_{j+1}), α^Δ(t_j))`, `0 ≤ α^Δ(t_0)`, and
`α(t_{n+2}) ≤ g(t_{n+2})`. -/
def IsLowerSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α : Fin (n + 3) → ℝ) : Prop :=
  (∀ j : Fin (n + 1),
    0 ≤ secondDeltaDeriv grid α j +
      f (grid j.succ.castSucc) (α j.succ.castSucc) (deltaDeriv grid α j.castSucc)) ∧
    0 ≤ deltaDeriv grid α 0 ∧ α (Fin.last (n + 2)) ≤ g (Fin.last (n + 2))

/-- Definitional unfolding of `IsLowerSolution`. -/
lemma isLowerSolution_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α : Fin (n + 3) → ℝ) :
    IsLowerSolution grid f g α =
      ((∀ j : Fin (n + 1),
          0 ≤ secondDeltaDeriv grid α j +
            f (grid j.succ.castSucc) (α j.succ.castSucc) (deltaDeriv grid α j.castSucc)) ∧
        0 ≤ deltaDeriv grid α 0 ∧ α (Fin.last (n + 2)) ≤ g (Fin.last (n + 2))) :=
  rfl

/-- Characterization of `IsLowerSolution` by the interior difference inequalities and boundary
conditions. -/
@[simp, grind =]
lemma isLowerSolution_iff {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g α : Fin (n + 3) → ℝ) :
    IsLowerSolution grid f g α ↔
      (∀ j : Fin (n + 1),
          0 ≤ secondDeltaDeriv grid α j +
            f (grid j.succ.castSucc) (α j.succ.castSucc) (deltaDeriv grid α j.castSucc)) ∧
        0 ≤ deltaDeriv grid α 0 ∧ α (Fin.last (n + 2)) ≤ g (Fin.last (n + 2)) :=
  Iff.rfl

/-- A grid function `β` is an upper solution of the mixed boundary value problem if
`β^{ΔΔ}(t_j) + f(t_{j+1}, β(t_{j+1}), β^Δ(t_j)) ≤ 0`, `β^Δ(t_0) ≤ 0`, and
`g(t_{n+2}) ≤ β(t_{n+2})`. -/
def IsUpperSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g β : Fin (n + 3) → ℝ) : Prop :=
  (∀ j : Fin (n + 1),
    secondDeltaDeriv grid β j +
      f (grid j.succ.castSucc) (β j.succ.castSucc) (deltaDeriv grid β j.castSucc) ≤ 0) ∧
    deltaDeriv grid β 0 ≤ 0 ∧ g (Fin.last (n + 2)) ≤ β (Fin.last (n + 2))

/-- Definitional unfolding of `IsUpperSolution`. -/
lemma isUpperSolution_def {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g β : Fin (n + 3) → ℝ) :
    IsUpperSolution grid f g β =
      ((∀ j : Fin (n + 1),
          secondDeltaDeriv grid β j +
            f (grid j.succ.castSucc) (β j.succ.castSucc) (deltaDeriv grid β j.castSucc) ≤ 0) ∧
        deltaDeriv grid β 0 ≤ 0 ∧ g (Fin.last (n + 2)) ≤ β (Fin.last (n + 2))) :=
  rfl

/-- Characterization of `IsUpperSolution` by the interior difference inequalities and boundary
conditions. -/
@[simp, grind =]
lemma isUpperSolution_iff {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g β : Fin (n + 3) → ℝ) :
    IsUpperSolution grid f g β ↔
      (∀ j : Fin (n + 1),
          secondDeltaDeriv grid β j +
            f (grid j.succ.castSucc) (β j.succ.castSucc) (deltaDeriv grid β j.castSucc) ≤ 0) ∧
        deltaDeriv grid β 0 ≤ 0 ∧ g (Fin.last (n + 2)) ≤ β (Fin.last (n + 2)) :=
  Iff.rfl

/-- Constant lower solution criterion: if `0 ≤ f(t_{j+1}, c, 0)` for all interior nodes
`j : Fin (n + 1)` and `c ≤ g(t_{n+2})`, then the constant function `c` is a lower
solution. -/
theorem const_isLowerSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g : Fin (n + 3) → ℝ) (c : ℝ)
    (hf : ∀ j : Fin (n + 1), 0 ≤ f (grid j.succ.castSucc) c 0)
    (hg : c ≤ g (Fin.last (n + 2))) :
    IsLowerSolution grid f g (fun _ ↦ c) := by
  rw [isLowerSolution_iff]
  refine ⟨fun j ↦ ?_, ?_, hg⟩
  · rw [secondDeltaDeriv_const, deltaDeriv_const, zero_add]
    exact hf j
  · rw [deltaDeriv_const]

/-- Constant upper solution criterion: if `f(t_{j+1}, c, 0) ≤ 0` for all interior nodes
`j : Fin (n + 1)` and `g(t_{n+2}) ≤ c`, then the constant function `c` is an upper
solution. -/
theorem const_isUpperSolution {n : ℕ} (grid : TimeGrid n) (f : ℝ → ℝ → ℝ → ℝ)
    (g : Fin (n + 3) → ℝ) (c : ℝ)
    (hf : ∀ j : Fin (n + 1), f (grid j.succ.castSucc) c 0 ≤ 0)
    (hg : g (Fin.last (n + 2)) ≤ c) :
    IsUpperSolution grid f g (fun _ ↦ c) := by
  rw [isUpperSolution_iff]
  refine ⟨fun j ↦ ?_, ?_, hg⟩
  · rw [secondDeltaDeriv_const, deltaDeriv_const, zero_add]
    exact hf j
  · rw [deltaDeriv_const]

/-- Canonical quadratic non-uniform time grid `t_i = i^2` on `Fin (n + 3)`. -/
def quadraticTimeGrid (n : ℕ) : TimeGrid n where
  points (i : Fin (n + 3)) := (i.val : ℝ) ^ 2
  strictMono i j hij := by
    have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    nlinarith

/-- Definitional unfolding of `quadraticTimeGrid`. -/
lemma quadraticTimeGrid_def (n : ℕ) :
    quadraticTimeGrid n =
      ⟨fun i : Fin (n + 3) ↦ (i.val : ℝ) ^ 2, fun _ _ hij ↦ by
        have hij' : (_ : ℝ) < _ := Nat.cast_lt.mpr hij
        nlinarith⟩ :=
  rfl

/-- Pointwise evaluation of `quadraticTimeGrid`. -/
@[simp, grind =]
lemma quadraticTimeGrid_apply (n : ℕ) (i : Fin (n + 3)) :
    quadraticTimeGrid n i = (i.val : ℝ) ^ 2 :=
  rfl

/-- Existence of a genuinely non-uniform time grid with distinct step sizes. -/
theorem exists_nonuniform_timeGrid :
    ∃ grid : TimeGrid 2, grid.stepSize 0 ≠ grid.stepSize 1 := by
  refine ⟨quadraticTimeGrid 2, ?_⟩
  simp only [TimeGrid.stepSize_def, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    quadraticTimeGrid_apply, Fin.val_one, Fin.val_zero, Fin.succ_one_eq_two, Fin.castSucc_one,
    Fin.val_two]
  norm_num

end Papers.arxiv_2508_04706
