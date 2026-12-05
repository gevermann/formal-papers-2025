module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2509_08990.Admissibility
public import Papers.arxiv_2509_08990.Qualitative
public import Papers.arxiv_2509_08990.Discretization1D

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Instantiations, Cutoff Counterexamples, and Diagonal Symmetrization

This module provides concrete non-degenerate intended-domain instantiations of the admissibility,
positivity, discrete maximum principle, and a priori stability theorems on both the 101-node 1D
benchmark grid `(0, 1)` and a 2D non-uniform rectangular grid `(0, 1) × (0, 2)` with inactive
corners. It also formalizes two statement-level counterexamples on genuine `RectGrid` instances
corresponding to Section 2.2 of the source preprint, together with the positive diagonal row
scaling that symmetrizes `fdMatrix`.

## Main declarations

* `Papers.arxiv_2509_08990.nonuniformRectGrid2D`,
  `nonuniformRectGrid2D_step_zero`, `nonuniformRectGrid2D_step_one`,
  `nonuniformRectGrid2D_hMin`, `nonuniformRectGrid2D_hMax`,
  `exists_not_isActive_nonuniformRectGrid2D`: concrete 2D non-uniform rectangular grid on
  `(0, 1) × (0, 2)` with mesh widths `1 / 3` and `2 / 3` and inactive corner nodes.
* `Papers.arxiv_2509_08990.exists_positive_modified_solution_cubic_1D`,
  `exists_positive_modified_solution_2D`,
  `exists_positive_modified_coupled_solution_2D`,
  `exists_apriori_and_cor_stability_cubic_1D`,
  `exists_pos_isSingleFDSolution_and_singleResidual1D`,
  `exists_pos_isCoupledFDSolution_and_coupledResidual1D`: joint intended-domain non-vacuity
  instantiations of modified and unmodified single-equation and coupled-system admissibility,
  strict positivity, boundary maxima, 1D algebraic residual systems, and a priori stability
  bounds.
* `Papers.arxiv_2509_08990.counterexample_cutoff_hMin_vs_hMax`: counterexample on
  `nonuniformRectGrid2D` showing that under the condition $\rho < K / h_*$ (with
  $\rho > K / h^*$), the interval $[\rho / \lambda, K / (\lambda h^*)]$ is empty and `cutoffFun`
  can violate either the upper supersolution bound $\lambda \widetilde{f} \le K / h^*$ or the
  lower subsolution/positivity bound $\lambda \widetilde{f}(0) \ge \rho$.
* `Papers.arxiv_2509_08990.fdMatrix_not_isSymm_unitIntervalGrid`,
  `symmRowScale`, `symmRowScale_pos`, `diagonal_symmRowScale_mul_fdMatrix_isSymm`: asymmetry of
  the unscaled finite-difference matrix `fdMatrix` on `unitIntervalGrid m hm` ($m \ge 4$), and
  positive diagonal row scaling `symmRowScale` whose product with `fdMatrix` is symmetric on every
  `RectGrid N`.

## Source correspondence

`3-main-arXiv.tex`:
* Section 2.2 (`\eqref{f_tilde}`):
  `exists_positive_modified_solution_cubic_1D`, `exists_positive_modified_solution_2D`,
  `exists_apriori_and_cor_stability_cubic_1D`,
  `exists_pos_isSingleFDSolution_and_singleResidual1D`,
  `counterexample_cutoff_hMin_vs_hMax`, `fdMatrix_not_isSymm_unitIntervalGrid`, `symmRowScale`,
  `symmRowScale_pos`, `diagonal_symmRowScale_mul_fdMatrix_isSymm`.
* Section 3.2, Section 3.3, Section 4 (`\eqref{d_sol}`), and Section 4.2:
  `exists_positive_modified_solution_cubic_1D`, `exists_positive_modified_coupled_solution_2D`,
  `exists_pos_isSingleFDSolution_and_singleResidual1D`,
  `exists_pos_isCoupledFDSolution_and_coupledResidual1D`.

## Formalization Notes

* In Section 2.2 (lines 227–235, 308, 370, 400 of `3-main-arXiv.tex`), the cutoff parameter
  condition is written $\rho < K / h_*$ rather than $\rho \le K / h^*$; on non-uniform grids with
  $h_* < h^*$, choosing $K / h^* < \rho < K / h_*$ makes $[\rho / \lambda, K / (\lambda h^*)]$
  empty and invalidates the cutoff bounds (`counterexample_cutoff_hMin_vs_hMax`).
* In Section 2.2 (proof of `\label{thm:admissibile}`, line 342 of `3-main-arXiv.tex`), the
  unscaled active-node system matrix $A$ (`fdMatrix`) is described as symmetric; interior rows
  carry off-diagonal entries $-1 / h_i^2$ while smooth boundary rows carry $-1 / h_i$, so $A$ is
  asymmetric whenever $h_i \ne 1$ (`fdMatrix_not_isSymm_unitIntervalGrid`), whereas left
  multiplication by the positive diagonal matrix `Matrix.diagonal (symmRowScale G)` restores
  symmetry (`diagonal_symmRowScale_mul_fdMatrix_isSymm`).
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

open scoped Matrix

section NonuniformGrid2D

/-- Concrete non-uniform two-dimensional rectangular grid on $\Omega = (0, 1) \times (0, 2)$ with
$4 \times 4$ nodes, coordinate step sizes $h_0 = 1 / 3$ and $h_1 = 2 / 3$, $h_* = 1 / 3$, and
$h^* = 2 / 3$. -/
def nonuniformRectGrid2D : RectGrid 2 where
  a := ![0, 0]
  b := ![1, 2]
  ab_lt := fun i ↦ by fin_cases i <;> norm_num
  m := ![4, 4]
  four_le_m := fun i ↦ by fin_cases i <;> norm_num

@[simp]
lemma nonuniformRectGrid2D_a (i : Fin 2) : nonuniformRectGrid2D.a i = (![0, 0] : Fin 2 → ℝ) i :=
  rfl

@[simp]
lemma nonuniformRectGrid2D_b (i : Fin 2) : nonuniformRectGrid2D.b i = (![1, 2] : Fin 2 → ℝ) i :=
  rfl

@[simp]
lemma nonuniformRectGrid2D_m (i : Fin 2) : nonuniformRectGrid2D.m i = (![4, 4] : Fin 2 → ℕ) i :=
  rfl

/-- Horizontal step width of `nonuniformRectGrid2D` is `1 / 3`. -/
theorem nonuniformRectGrid2D_step_zero : nonuniformRectGrid2D.step 0 = 1 / 3 := by
  rw [RectGrid.step_def]
  norm_num

/-- Vertical step width of `nonuniformRectGrid2D` is `2 / 3`. -/
theorem nonuniformRectGrid2D_step_one : nonuniformRectGrid2D.step 1 = 2 / 3 := by
  rw [RectGrid.step_def]
  norm_num

/-- Minimum mesh spacing $h_*$ of `nonuniformRectGrid2D` is `1 / 3`. -/
theorem nonuniformRectGrid2D_hMin : nonuniformRectGrid2D.hMin = 1 / 3 := by
  apply le_antisymm
  · calc
      nonuniformRectGrid2D.hMin ≤ nonuniformRectGrid2D.step 0 :=
        nonuniformRectGrid2D.hMin_le_step 0
      _ = 1 / 3 := nonuniformRectGrid2D_step_zero
  · obtain ⟨i, hi⟩ := nonuniformRectGrid2D.exists_step_eq_hMin
    rw [← hi]
    fin_cases i
    · change 1 / 3 ≤ nonuniformRectGrid2D.step 0
      rw [nonuniformRectGrid2D_step_zero]
    · change 1 / 3 ≤ nonuniformRectGrid2D.step 1
      rw [nonuniformRectGrid2D_step_one]
      norm_num

/-- Maximum mesh spacing $h^*$ of `nonuniformRectGrid2D` is `2 / 3`. -/
theorem nonuniformRectGrid2D_hMax : nonuniformRectGrid2D.hMax = 2 / 3 := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := nonuniformRectGrid2D.exists_step_eq_hMax
    rw [← hi]
    fin_cases i
    · change nonuniformRectGrid2D.step 0 ≤ 2 / 3
      rw [nonuniformRectGrid2D_step_zero]
      norm_num
    · change nonuniformRectGrid2D.step 1 ≤ 2 / 3
      rw [nonuniformRectGrid2D_step_one]
  · calc
      (2 / 3 : ℝ) = nonuniformRectGrid2D.step 1 := nonuniformRectGrid2D_step_one.symm
      _ ≤ nonuniformRectGrid2D.hMax := nonuniformRectGrid2D.step_le_hMax 1

/-- The 2D rectangular grid `nonuniformRectGrid2D` possesses inactive corner nodes (for example,
the lower-left corner `(0, 0)`). -/
theorem exists_not_isActive_nonuniformRectGrid2D :
    ∃ α : nonuniformRectGrid2D.Node, ¬ nonuniformRectGrid2D.IsActive α := by
  let α : nonuniformRectGrid2D.Node := fun i ↦
    ⟨0, by have hm := nonuniformRectGrid2D.four_le_m i; omega⟩
  refine ⟨α, ?_⟩
  rw [RectGrid.isActive_iff]
  rintro (hint | ⟨k, _, hk_uniq⟩)
  · have h0 := (hint 0).1
    simp [α] at h0
  · have h0 : (0 : Fin 2) = k := hk_uniq 0 (Or.inl rfl)
    have h1 : (1 : Fin 2) = k := hk_uniq 1 (Or.inl rfl)
    have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)

end NonuniformGrid2D

section IntendedDomainWitnesses

/-- Joint intended-domain instantiation on the 101-node 1D benchmark grid `unitIntervalGrid 101`
for the cubic nonlinearity $f(s) = \frac{1}{10} s - \frac{1}{10} s^2 + s^3$ at $\lambda = 1$,
$\rho = 1 / 2$, and $K = 1$: there exists a solution in `orderBox G 1` that is strictly positive
at every active node and attains its active maximum on the smooth boundary. -/
theorem exists_positive_modified_solution_cubic_1D :
    let G := unitIntervalGrid 101 (by omega)
    let f : ℝ → ℝ := fun s ↦ (1 / 10) * s - (1 / 10) * s ^ 2 + s ^ 3
    ∃ u : G.Node → ℝ,
      u ∈ orderBox G 1 ∧
      IsModifiedSingleFDSolution G 1 (1 / 2) 1 f u ∧
      (∀ α, G.IsActive α → 0 < u α) ∧
      (∃ α₀, G.IsSmoothBoundary α₀ ∧ ∀ β, G.IsActive β → u β ≤ u α₀) := by
  intro G f
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρK : (1 / 2 : ℝ) ≤ 1 / G.hMax := by
    rw [unitIntervalGrid_hMax 101 (by omega)]
    norm_num
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    dsimp only [f]
    fun_prop
  obtain ⟨u, hu_nonneg, hu_box, hu_sol⟩ :=
    exists_nonneg_isModifiedSingleFDSolution G hlam hK hρ.le hρK hf_cont
  have hu_act_nonneg : ∀ α, G.IsActive α → 0 ≤ u α := fun α _ ↦ hu_nonneg α
  exact ⟨u, hu_box, hu_sol,
    pos_of_isModifiedSingleFDSolution G hlam hρ hρK hu_act_nonneg hu_sol,
    exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution G hlam hρ hρK hu_act_nonneg hu_sol⟩

/-- Joint intended-domain instantiation on the 2D non-uniform rectangular grid
`nonuniformRectGrid2D` for $f(s) = s^2$ at $\lambda = 1$, $\rho = 1$, and $K = 1$ (with
$\rho = 1 \le 3 / 2 = K / h^*$): there exists a modified discrete solution in `orderBox G 1` that
is strictly positive on all active nodes and attains its active maximum on the smooth boundary. -/
theorem exists_positive_modified_solution_2D :
    let G := nonuniformRectGrid2D
    let f : ℝ → ℝ := fun s ↦ s ^ 2
    ∃ u : G.Node → ℝ,
      u ∈ orderBox G 1 ∧
      IsModifiedSingleFDSolution G 1 1 1 f u ∧
      (∀ α, G.IsActive α → 0 < u α) ∧
      (∃ α₀, G.IsSmoothBoundary α₀ ∧ ∀ β, G.IsActive β → u β ≤ u α₀) := by
  intro G f
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  have hρK : (1 : ℝ) ≤ 1 / G.hMax := by
    rw [nonuniformRectGrid2D_hMax]
    norm_num
  have hf_cont : ContinuousOn f (Set.Ici 0) := (continuous_pow 2).continuousOn
  obtain ⟨u, hu_nonneg, hu_box, hu_sol⟩ :=
    exists_nonneg_isModifiedSingleFDSolution G hlam hK hρ.le hρK hf_cont
  have hu_act_nonneg : ∀ α, G.IsActive α → 0 ≤ u α := fun α _ ↦ hu_nonneg α
  exact ⟨u, hu_box, hu_sol,
    pos_of_isModifiedSingleFDSolution G hlam hρ hρK hu_act_nonneg hu_sol,
    exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution G hlam hρ hρK hu_act_nonneg hu_sol⟩

/-- Joint intended-domain instantiation on `nonuniformRectGrid2D` for the modified coupled elliptic
system with $f(s) = s + s^2$, $g(s) = s^2$, $\lambda = 1$, $\rho = 1$, and $K = 1$: there exist
solutions $u_1, u_2 \in \mathrm{orderBox}(G, 1)$ that are strictly positive at every active node. -/
theorem exists_positive_modified_coupled_solution_2D :
    let G := nonuniformRectGrid2D
    let f : ℝ → ℝ := fun s ↦ s + s ^ 2
    let g : ℝ → ℝ := fun s ↦ s ^ 2
    ∃ u₁ u₂ : G.Node → ℝ,
      u₁ ∈ orderBox G 1 ∧
      u₂ ∈ orderBox G 1 ∧
      IsModifiedCoupledFDSolution G 1 1 1 f g u₁ u₂ ∧
      (∀ α, G.IsActive α → 0 < u₁ α ∧ 0 < u₂ α) := by
  intro G f g
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  have hρK : (1 : ℝ) ≤ 1 / G.hMax := by
    rw [nonuniformRectGrid2D_hMax]
    norm_num
  have hf_cont : ContinuousOn f (Set.Ici 0) := (continuous_id.add (continuous_pow 2)).continuousOn
  have hg_cont : ContinuousOn g (Set.Ici 0) := (continuous_pow 2).continuousOn
  obtain ⟨u₁, u₂, hu₁_nonneg, hu₂_nonneg, hu₁_box, hu₂_box, hsol⟩ :=
    exists_nonneg_isModifiedCoupledFDSolution G hlam hK hρ.le hρK hf_cont hg_cont
  obtain ⟨hpos₁, hpos₂⟩ := pos_of_isModifiedCoupledFDSolution G hlam hρ hρK
    (fun α _ ↦ hu₁_nonneg α) (fun α _ ↦ hu₂_nonneg α) hsol
  exact ⟨u₁, u₂, hu₁_box, hu₂_box, hsol, fun α hα ↦ ⟨hpos₁ α hα, hpos₂ α hα⟩⟩

/-- Joint intended-domain instantiation of the a priori stability bound and `cor_stability` on the
101-node 1D benchmark grid `unitIntervalGrid 101` for the cubic nonlinearity
$f(s) = \frac{1}{10} s - \frac{1}{10} s^2 + s^3$ at $\lambda = 1$. -/
theorem exists_apriori_and_cor_stability_cubic_1D :
    let G := unitIntervalGrid 101 (by omega)
    let f : ℝ → ℝ := fun s ↦ (1 / 10) * s - (1 / 10) * s ^ 2 + s ^ 3
    ∃ C K : ℝ,
      0 < C ∧
      C * G.hMax / G.hMin ≤ K ∧
      C ≤ superBoundM G K ∧
      (∀ u : G.Node → ℝ,
        (∀ α, G.IsActive α → 0 ≤ u α) →
        IsSingleFDSolution G 1 f u →
        (∀ α, G.IsActive α → u α ≤ C) ∧ IsModifiedSingleFDSolution G 1 0 K f u) ∧
      (∃ u : G.Node → ℝ,
        (∀ α, 0 ≤ u α) ∧ u ∈ orderBox G K ∧
        IsModifiedSingleFDSolution G 1 0 K f u ∧ IsSingleFDSolution G 1 f u) := by
  intro G f
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hf_bench := benchmark_cubic
  have hf_growth : SatisfiesGrowthInfty 1 f 3 1 := hf_bench.1
  have hf0 : f 0 = 0 := hf_bench.2.1
  have hf_nonneg : ∀ s, 0 ≤ s → 0 ≤ f s := hf_bench.2.2.1
  obtain ⟨C, hC, hf_bound⟩ :=
    exists_apriori_const_of_satisfiesGrowthInfty hf_growth (1 / (1 * G.hMin))
  let K : ℝ := C
  have hhMax : G.hMax = 1 / 100 := by
    rw [unitIntervalGrid_hMax 101 (by omega)]
    norm_num
  have hhMin : G.hMin = 1 / 100 := by
    rw [unitIntervalGrid_hMin 101 (by omega)]
    norm_num
  have hCK : C * G.hMax / G.hMin ≤ K := by
    rw [hhMax, hhMin]
    dsimp only [K]
    linarith
  have hMK : C ≤ superBoundM G K := by
    rw [superBoundM_def, hhMin]
    dsimp only [K]
    norm_num
    linarith
  have hex : ∃ u : G.Node → ℝ, (∀ α, G.IsActive α → 0 ≤ u α) ∧ IsSingleFDSolution G 1 f u :=
    ⟨0, fun _ _ ↦ le_rfl, isSingleFDSolution_zero_of_map_zero G 1 hf0⟩
  refine ⟨C, K, hC, hCK, hMK, fun u hu_nonneg hu_sol ↦ ?_,
    cor_stability G hlam hC hf_nonneg (fun s hs ↦ hf_bound s hs) hCK hMK hex⟩
  exact ⟨le_apriori_const_of_isSingleFDSolution G hlam hC (fun s hs ↦ hf_bound s hs)
      hu_nonneg hu_sol,
    isModifiedSingleFDSolution_zero_of_isSingleFDSolution G hlam hC hf_nonneg
      (fun s hs ↦ hf_bound s hs) hCK hu_nonneg hu_sol⟩

/-- Joint intended-domain instantiation producing a strictly positive nontrivial solution to the
unmodified discrete single-equation problem `IsSingleFDSolution` and the explicit 1D algebraic
residual system `singleResidual1D = 0` on `unitIntervalGrid 4` with $f(s) = 1 + s^2$ and
$\lambda = 1 / 200$. -/
theorem exists_pos_isSingleFDSolution_and_singleResidual1D :
    let G := unitIntervalGrid 4 (by omega)
    let lam : ℝ := 1 / 200
    let f : ℝ → ℝ := fun s ↦ 1 + s ^ 2
    ∃ u : G.Node → ℝ, ∃ u₁ : Fin 4 → ℝ,
      u ∈ orderBox G 1 ∧
      IsSingleFDSolution G lam f u ∧
      (∀ α, G.IsActive α → 0 < u α) ∧
      singleResidual1D 4 (by omega) lam f u₁ = 0 ∧
      (∀ i : Fin 4, 0 < u₁ i) := by
  intro G lam f
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hρ : (0 : ℝ) ≤ 0 := le_rfl
  have hρK : (0 : ℝ) ≤ 1 / G.hMax := div_nonneg zero_le_one G.hMax_pos.le
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_const.add (continuous_pow 2)).continuousOn
  obtain ⟨u, hu_nonneg, hu_box, hu_mod⟩ :=
    exists_nonneg_isModifiedSingleFDSolution G hlam hK hρ hρK hf_cont
  have hhMin : G.hMin = 1 / 3 := by
    rw [unitIntervalGrid_hMin 4 (by omega)]
    norm_num
  have hhMax : G.hMax = 1 / 3 := by
    rw [unitIntervalGrid_hMax 4 (by omega)]
    norm_num
  have hM : superBoundM G 1 = 18 := by
    rw [superBoundM_def, hhMin]
    norm_num
  have hu_le : ∀ α, u α ≤ 19 := by
    intro α
    have h1 := (hu_box α).2
    rw [superSol_def, hM] at h1
    split_ifs at h1 <;> linarith
  have hcut_eq : ∀ α, G.IsSmoothBoundary α → f (u α) = cutoffFun lam G.hMax 0 1 f (u α) := by
    intro α _
    have hu0 : 0 ≤ u α := hu_nonneg α
    have hu19 : u α ≤ 19 := hu_le α
    have hlo : (0 : ℝ) / lam ≤ f (u α) := by
      rw [zero_div]
      dsimp only [f]
      positivity
    have hhi : f (u α) ≤ 1 / (lam * G.hMax) := by
      rw [hhMax]
      dsimp only [lam, f]
      nlinarith
    exact (cutoffFun_eq_self_of_mem_Icc hlo hhi).symm
  have hu_sol : IsSingleFDSolution G lam f u :=
    (isSingleFDSolution_iff_of_cutoffFun_eq G lam 0 1 f u hcut_eq).mpr hu_mod
  have hf0 : 0 < f 0 := by norm_num [f]
  have hu_pos : ∀ α, G.IsActive α → 0 < u α :=
    pos_of_isSingleFDSolution_of_pos_zero G hlam hf0 (fun α _ ↦ hu_nonneg α) hu_sol
  let u₁ : Fin 4 → ℝ := u ∘ (node1DEquiv 4 (by omega)).symm
  have hu_comp : u₁ ∘ node1DEquiv 4 (by omega) = u := by
    funext α
    exact congrArg u ((node1DEquiv 4 (by omega)).symm_apply_apply α)
  have hres : singleResidual1D 4 (by omega) lam f u₁ = 0 :=
    (singleResidual1D_eq_zero_iff_isSingleFDSolution 4 (by omega) lam f u₁).mpr
      (hu_comp ▸ hu_sol)
  have hu₁_pos : ∀ i : Fin 4, 0 < u₁ i := fun i ↦
    hu_pos ((node1DEquiv 4 (by omega)).symm i) (isActive_unitIntervalGrid 4 (by omega) _)
  exact ⟨u, u₁, hu_box, hu_sol, hu_pos, hres, hu₁_pos⟩

/-- Joint intended-domain instantiation producing strictly positive nontrivial solutions to the
unmodified discrete coupled system `IsCoupledFDSolution` and the explicit 1D coupled residual
system `coupledResidual1D = 0` on `unitIntervalGrid 4` with $f(s) = 1 + s^2$,
$g(s) = 1 + s + s^2$, and $\lambda = 1 / 200$. -/
theorem exists_pos_isCoupledFDSolution_and_coupledResidual1D :
    let G := unitIntervalGrid 4 (by omega)
    let lam : ℝ := 1 / 200
    let f : ℝ → ℝ := fun s ↦ 1 + s ^ 2
    let g : ℝ → ℝ := fun s ↦ 1 + s + s ^ 2
    ∃ u₁ u₂ : G.Node → ℝ, ∃ v₁ v₂ : Fin 4 → ℝ,
      u₁ ∈ orderBox G 1 ∧
      u₂ ∈ orderBox G 1 ∧
      IsCoupledFDSolution G lam f g u₁ u₂ ∧
      (∀ α, G.IsActive α → 0 < u₁ α ∧ 0 < u₂ α) ∧
      coupledResidual1D 4 (by omega) lam f g (concatVec v₁ v₂) = 0 ∧
      (∀ i : Fin 4, 0 < v₁ i ∧ 0 < v₂ i) := by
  intro G lam f g
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hK : (0 : ℝ) < 1 := zero_lt_one
  have hhMin : G.hMin = 1 / 3 := by
    rw [unitIntervalGrid_hMin 4 (by omega)]
    norm_num
  have hhMax : G.hMax = 1 / 3 := by
    rw [unitIntervalGrid_hMax 4 (by omega)]
    norm_num
  have hρK : lam ≤ 1 / G.hMax := by
    rw [hhMax]
    norm_num [lam]
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_const.add (continuous_pow 2)).continuousOn
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_const.add continuous_id).add (continuous_pow 2)).continuousOn
  obtain ⟨u₁, u₂, hu₁_nonneg, hu₂_nonneg, hu₁_box, hu₂_box, hmod⟩ :=
    exists_nonneg_isModifiedCoupledFDSolution G hlam hK hlam.le hρK hf_cont hg_cont
  have hM : superBoundM G 1 = 18 := by
    rw [superBoundM_def, hhMin]
    norm_num
  have hu₁_le : ∀ α, u₁ α ≤ 19 := by
    intro α
    have h1 := (hu₁_box α).2
    rw [superSol_def, hM] at h1
    split_ifs at h1 <;> linarith
  have hu₂_le : ∀ α, u₂ α ≤ 19 := by
    intro α
    have h1 := (hu₂_box α).2
    rw [superSol_def, hM] at h1
    split_ifs at h1 <;> linarith
  have hf_eq : ∀ α, G.IsSmoothBoundary α →
      f (u₂ α) = cutoffFun lam G.hMax lam 1 f (u₂ α) := by
    intro α _
    have h0 : 0 ≤ u₂ α := hu₂_nonneg α
    have h19 : u₂ α ≤ 19 := hu₂_le α
    have hlo : lam / lam ≤ f (u₂ α) := by
      rw [div_self hlam.ne']
      dsimp only [f]
      nlinarith
    have hhi : f (u₂ α) ≤ 1 / (lam * G.hMax) := by
      rw [hhMax]
      dsimp only [lam, f]
      nlinarith
    exact (cutoffFun_eq_self_of_mem_Icc hlo hhi).symm
  have hg_eq : ∀ α, G.IsSmoothBoundary α →
      g (u₁ α) = cutoffFun lam G.hMax lam 1 g (u₁ α) := by
    intro α _
    have h0 : 0 ≤ u₁ α := hu₁_nonneg α
    have h19 : u₁ α ≤ 19 := hu₁_le α
    have hlo : lam / lam ≤ g (u₁ α) := by
      rw [div_self hlam.ne']
      dsimp only [g]
      nlinarith
    have hhi : g (u₁ α) ≤ 1 / (lam * G.hMax) := by
      rw [hhMax]
      dsimp only [lam, g]
      nlinarith
    exact (cutoffFun_eq_self_of_mem_Icc hlo hhi).symm
  have hsol : IsCoupledFDSolution G lam f g u₁ u₂ :=
    (isCoupledFDSolution_iff_of_cutoffFun_eq G lam lam 1 f g u₁ u₂ hf_eq hg_eq).mpr hmod
  obtain ⟨hpos₁, hpos₂⟩ := pos_of_isModifiedCoupledFDSolution G hlam hlam hρK
    (fun α _ ↦ hu₁_nonneg α) (fun α _ ↦ hu₂_nonneg α) hmod
  let v₁ : Fin 4 → ℝ := u₁ ∘ (node1DEquiv 4 (by omega)).symm
  let v₂ : Fin 4 → ℝ := u₂ ∘ (node1DEquiv 4 (by omega)).symm
  have hv₁_comp : v₁ ∘ node1DEquiv 4 (by omega) = u₁ := by
    funext α
    exact congrArg u₁ ((node1DEquiv 4 (by omega)).symm_apply_apply α)
  have hv₂_comp : v₂ ∘ node1DEquiv 4 (by omega) = u₂ := by
    funext α
    exact congrArg u₂ ((node1DEquiv 4 (by omega)).symm_apply_apply α)
  have hres : coupledResidual1D 4 (by omega) lam f g (concatVec v₁ v₂) = 0 :=
    (coupledResidual1D_eq_zero_iff_isCoupledFDSolution 4 (by omega) lam f g v₁ v₂).mpr
      (hv₁_comp ▸ hv₂_comp ▸ hsol)
  have hv_pos : ∀ i : Fin 4, 0 < v₁ i ∧ 0 < v₂ i := fun i ↦
    ⟨hpos₁ ((node1DEquiv 4 (by omega)).symm i) (isActive_unitIntervalGrid 4 (by omega) _),
     hpos₂ ((node1DEquiv 4 (by omega)).symm i) (isActive_unitIntervalGrid 4 (by omega) _)⟩
  exact ⟨u₁, u₂, v₁, v₂, hu₁_box, hu₂_box, hsol,
    fun α hα ↦ ⟨hpos₁ α hα, hpos₂ α hα⟩, hres, hv_pos⟩

end IntendedDomainWitnesses

section CutoffCounterexample

private lemma isSubcriticalExp_two {p : ℝ} (hp : 1 < p) : IsSubcriticalExp 2 p :=
  ⟨by omega, hp, fun h ↦ absurd h (by omega)⟩

private lemma satisfiesGrowthInfty_two_sq :
    SatisfiesGrowthInfty 2 (fun s : ℝ ↦ s ^ 2) 2 1 := by
  refine ⟨isSubcriticalExp_two (by norm_num), zero_lt_one, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_two]
  have hs2 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'
  exact (div_self hs2).symm

private lemma satisfiesGrowthInfty_two_four_add_sq :
    SatisfiesGrowthInfty 2 (fun s : ℝ ↦ 4 + s ^ 2) 2 1 := by
  refine ⟨isSubcriticalExp_two (by norm_num), zero_lt_one, ?_⟩
  have hinv2 : Filter.Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2) Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
    tendsto_inv_atTop_zero.pow 2
  have hlim : Filter.Tendsto (fun s : ℝ ↦ 4 * (s⁻¹) ^ 2 + 1) Filter.atTop
      (nhds (4 * (0 : ℝ) ^ 2 + 1)) :=
    (hinv2.const_mul 4).add tendsto_const_nhds
  have hval : 4 * (0 : ℝ) ^ 2 + 1 = (1 : ℝ) := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.rpow_two]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Counterexample on `nonuniformRectGrid2D` demonstrating that the condition $\rho < K / h_*$
alone (without $\rho \le K / h^*$) allows $K / h^* < \rho < K / h_*$: for $\lambda = 1$, $K = 2$,
and $\rho = 4$ (so $K / h^* = 3 < 4 < 6 = K / h_*$), the target cutoff interval
$[\rho / \lambda, K / (\lambda h^*)]$ is empty, the smooth superlinear nonlinearity $f_1(s) = s^2$
violates the upper bound $\lambda \widetilde{f}_1(0) \le K / h^*$, and $f_2(s) = 4 + s^2$ violates
the lower bound $\lambda \widetilde{f}_2(0) \ge \rho$. -/
theorem counterexample_cutoff_hMin_vs_hMax :
    let G := nonuniformRectGrid2D
    let lam : ℝ := 1
    let K : ℝ := 2
    let ρ : ℝ := 4
    let f₁ : ℝ → ℝ := fun s ↦ s ^ 2
    let f₂ : ℝ → ℝ := fun s ↦ 4 + s ^ 2
    (0 < lam ∧ 0 < ρ ∧ 0 < K ∧ ρ < K / G.hMin) ∧
    (SatisfiesGrowthInfty 2 f₁ 2 1 ∧ SatisfiesGrowthInfty 2 f₂ 2 1) ∧
    Set.Icc (ρ / lam) (K / (lam * G.hMax)) = ∅ ∧
    K / G.hMax < lam * cutoffFun lam G.hMax ρ K f₁ 0 ∧
    lam * cutoffFun lam G.hMax ρ K f₂ 0 < ρ := by
  intro G lam K ρ f₁ f₂
  have hhMin : G.hMin = 1 / 3 := nonuniformRectGrid2D_hMin
  have hhMax : G.hMax = 2 / 3 := nonuniformRectGrid2D_hMax
  refine ⟨?_, ⟨satisfiesGrowthInfty_two_sq, satisfiesGrowthInfty_two_four_add_sq⟩, ?_, ?_, ?_⟩
  · rw [hhMin]
    norm_num [lam, K, ρ]
  · rw [Set.Icc_eq_empty_iff, hhMax]
    norm_num [lam, K, ρ]
  · rw [cutoffFun_def, hhMax]
    norm_num [lam, K, ρ, f₁]
  · rw [cutoffFun_def, hhMax]
    norm_num [lam, K, ρ, f₂]

end CutoffCounterexample

section Symmetrization

variable {N : ℕ}

/-- Positive diagonal row-scaling weights on `G.ActiveNode` that symmetrize `fdMatrix G`: equal to
`1` on interior nodes and `1 / G.step i` on smooth boundary nodes lying on coordinate face `i`. -/
noncomputable def symmRowScale (G : RectGrid N) (p : G.ActiveNode) : ℝ :=
  if G.IsInterior p.1 then 1
  else ∑ i : Fin N, if (p.1 i : ℕ) = 0 ∨ (p.1 i : ℕ) + 1 = G.m i then 1 / G.step i else 0

lemma symmRowScale_def (G : RectGrid N) (p : G.ActiveNode) :
    symmRowScale G p =
      if G.IsInterior p.1 then 1
      else ∑ i : Fin N,
        if (p.1 i : ℕ) = 0 ∨ (p.1 i : ℕ) + 1 = G.m i then 1 / G.step i else 0 := rfl

private lemma symmRowScale_of_isInterior (G : RectGrid N) {p : G.ActiveNode}
    (hp : G.IsInterior p.1) : symmRowScale G p = 1 := by
  rw [symmRowScale_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

private lemma symmRowScale_of_isSmoothBoundary (G : RectGrid N) {p : G.ActiveNode}
    (hp : G.IsSmoothBoundary p.1) {i : Fin N}
    (hi : (p.1 i : ℕ) = 0 ∨ (p.1 i : ℕ) + 1 = G.m i) :
    symmRowScale G p = 1 / G.step i := by
  rw [symmRowScale_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_isInterior,
    Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    have hj := hp.interior_of_ne hi hji
    have hj0 : (p.1 j : ℕ) ≠ 0 := by omega
    have hj1 : (p.1 j : ℕ) + 1 ≠ G.m j := by omega
    simp [hj0, hj1]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Every diagonal row-scaling weight `symmRowScale G p` is strictly positive. -/
theorem symmRowScale_pos (G : RectGrid N) (p : G.ActiveNode) : 0 < symmRowScale G p := by
  rcases p.2 with hint | hsb
  · rw [symmRowScale_of_isInterior G hint]
    exact zero_lt_one
  · have ⟨i, hi, _⟩ := hsb
    rw [symmRowScale_of_isSmoothBoundary G hsb hi]
    exact div_pos zero_lt_one (G.step_pos i)

private lemma fdMatrix_offDiag_of_isInterior (G : RectGrid N) {p q : G.ActiveNode}
    (hp : G.IsInterior p.1) (hpq : p ≠ q) :
    fdMatrix G p q =
      ∑ i : Fin N,
        ((if q.1 = G.shiftPos p.1 i (hp i).2 then -1 / G.step i ^ 2 else 0) +
          (if q.1 = G.shiftNeg p.1 i (hp i).1 then -1 / G.step i ^ 2 else 0)) := by
  have hqp : q ≠ p := hpq.symm
  simp only [fdMatrix_def, Matrix.of_apply, hp, ↓reduceDIte, hqp, ↓reduceIte, zero_add]

private lemma fdMatrix_offDiag_of_isSmoothBoundary_left (G : RectGrid N) {p q : G.ActiveNode}
    (hp : G.IsSmoothBoundary p.1) {i : Fin N} (hi : (p.1 i : ℕ) = 0) (hpq : p ≠ q) :
    fdMatrix G p q =
      if q.1 = G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero hi) then -1 / G.step i else 0 := by
  have hqp : q ≠ p := hpq.symm
  have hnot : ¬ G.IsInterior p.1 := hp.not_isInterior
  simp only [fdMatrix_def, Matrix.of_apply, hnot, ↓reduceDIte]
  rw [Finset.sum_eq_single i]
  · simp [hi, hqp]
  · intro j _ hji
    have hj := hp.interior_of_ne (Or.inl hi) hji
    have hj0 : (p.1 j : ℕ) ≠ 0 := by omega
    have hj1 : (p.1 j : ℕ) + 1 ≠ G.m j := by omega
    simp [hj0, hj1]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

private lemma fdMatrix_offDiag_of_isSmoothBoundary_right (G : RectGrid N) {p q : G.ActiveNode}
    (hp : G.IsSmoothBoundary p.1) {i : Fin N} (hi : (p.1 i : ℕ) + 1 = G.m i) (hpq : p ≠ q) :
    fdMatrix G p q =
      if q.1 = G.shiftNeg p.1 i (G.pos_of_succ_eq_m hi) then -1 / G.step i else 0 := by
  have hqp : q ≠ p := hpq.symm
  have hnot : ¬ G.IsInterior p.1 := hp.not_isInterior
  have hne0 : (p.1 i : ℕ) ≠ 0 := fun h0 ↦ G.not_zero_and_last p.1 i ⟨h0, hi⟩
  simp only [fdMatrix_def, Matrix.of_apply, hnot, ↓reduceDIte]
  rw [Finset.sum_eq_single i]
  · simp [hne0, hi, hqp]
  · intro j _ hji
    have hj := hp.interior_of_ne (Or.inr hi) hji
    have hj0 : (p.1 j : ℕ) ≠ 0 := by omega
    have hj1 : (p.1 j : ℕ) + 1 ≠ G.m j := by omega
    simp [hj0, hj1]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- On `unitIntervalGrid m hm` with $m \ge 4$, the unscaled finite-difference system matrix
`fdMatrix` is not symmetric because its boundary-to-interior off-diagonal entry is $-(m - 1)$
whereas its interior-to-boundary off-diagonal entry is $-(m - 1)^2$. -/
theorem fdMatrix_not_isSymm_unitIntervalGrid (m : ℕ) (hm : 4 ≤ m) :
    ¬ (fdMatrix (unitIntervalGrid m hm)).IsSymm := by
  let G := unitIntervalGrid m hm
  let α₀ : G.Node := fun _ ↦ ⟨0, by simp [G]; omega⟩
  let α₁ : G.Node := fun _ ↦ ⟨1, by simp [G]; omega⟩
  have hα₀_sb : G.IsSmoothBoundary α₀ := by
    rw [isSmoothBoundary_unitIntervalGrid_iff m hm α₀]
    exact Or.inl rfl
  have hα₁_int : G.IsInterior α₁ := by
    rw [isInterior_unitIntervalGrid_iff m hm α₁]
    simp [α₁]
    omega
  let p₀ : G.ActiveNode := ⟨α₀, Or.inr hα₀_sb⟩
  let p₁ : G.ActiveNode := ⟨α₁, Or.inl hα₁_int⟩
  have hp₀_ne_p₁ : p₀ ≠ p₁ := by
    intro heq
    have hval := congrArg (fun p : G.ActiveNode ↦ (p.1 0 : ℕ)) heq
    simp [p₀, p₁, α₀, α₁] at hval
  have hshift_pos : G.shiftPos α₀ 0 (G.succ_lt_m_of_eq_zero (i := 0) rfl) = α₁ := by
    funext i
    rw [Fin.eq_zero i]
    exact Fin.ext (by simp [α₀, α₁])
  have hshift_neg : G.shiftNeg α₁ 0 (hα₁_int 0).1 = α₀ := by
    funext i
    rw [Fin.eq_zero i]
    exact Fin.ext (by simp [α₀, α₁])
  have hshift_pos_α₁_ne : G.shiftPos α₁ 0 (hα₁_int 0).2 ≠ α₀ := by
    intro heq
    have hval := congrArg (fun β : G.Node ↦ (β 0 : ℕ)) heq
    simp [α₀, α₁] at hval
  have h01 : fdMatrix G p₀ p₁ = -1 / G.step 0 := by
    rw [fdMatrix_offDiag_of_isSmoothBoundary_left G (p := p₀) (q := p₁) hα₀_sb (i := 0) rfl
      hp₀_ne_p₁]
    have heq : p₁.1 = G.shiftPos p₀.1 0 (G.succ_lt_m_of_eq_zero (i := 0) rfl) := hshift_pos.symm
    simp [heq]
  have h10 : fdMatrix G p₁ p₀ = -1 / G.step 0 ^ 2 := by
    rw [fdMatrix_offDiag_of_isInterior G (p := p₁) (q := p₀) hα₁_int hp₀_ne_p₁.symm,
      Fin.sum_univ_one]
    have hne_pos : p₀.1 ≠ G.shiftPos p₁.1 0 (hα₁_int 0).2 := fun h ↦ hshift_pos_α₁_ne h.symm
    have heq_neg : p₀.1 = G.shiftNeg p₁.1 0 (hα₁_int 0).1 := hshift_neg.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_pos, zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd heq_neg h]
  intro hsymm
  have heq : fdMatrix G p₁ p₀ = fdMatrix G p₀ p₁ := hsymm.apply p₀ p₁
  rw [h10, h01, unitIntervalGrid_step m hm 0] at heq
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := hm_sub_pos.ne'
  have hsimp1 : -1 / (1 / ((m : ℝ) - 1)) ^ 2 = -(((m : ℝ) - 1) ^ 2) := by
    field_simp [hm_sub_ne]
  have hsimp2 : -1 / (1 / ((m : ℝ) - 1)) = -((m : ℝ) - 1) := by
    field_simp [hm_sub_ne]
  rw [hsimp1, hsimp2] at heq
  nlinarith

private lemma shiftPos_eq_iff_shiftNeg_eq (G : RectGrid N) {α β : G.Node} {i : Fin N}
    (hα : (α i : ℕ) + 1 < G.m i) (hβ : 0 < (β i : ℕ)) :
    β = G.shiftPos α i hα ↔ α = G.shiftNeg β i hβ := by
  constructor
  · intro h
    subst h
    exact (G.shiftNeg_shiftPos α i hα hβ).symm
  · intro h
    subst h
    exact (G.shiftPos_shiftNeg β i hβ hα).symm

private lemma shift_recip_iff_of_isInterior (G : RectGrid N) {α β : G.Node}
    (hα : G.IsInterior α) (hβ : G.IsInterior β) (i : Fin N) :
    (β = G.shiftPos α i (hα i).2 ↔ α = G.shiftNeg β i (hβ i).1) ∧
      (β = G.shiftNeg α i (hα i).1 ↔ α = G.shiftPos β i (hβ i).2) :=
  ⟨shiftPos_eq_iff_shiftNeg_eq G (hα i).2 (hβ i).1,
    (shiftPos_eq_iff_shiftNeg_eq G (hβ i).2 (hα i).1).symm⟩

private lemma scaled_entry_symm_int_sb (G : RectGrid N) {p q : G.ActiveNode}
    (hp : G.IsInterior p.1) (hq : G.IsSmoothBoundary q.1) (hpq : p ≠ q) :
    symmRowScale G p * fdMatrix G p q = symmRowScale G q * fdMatrix G q p := by
  have ⟨i, hi, _⟩ := hq
  rw [symmRowScale_of_isInterior G hp, one_mul, symmRowScale_of_isSmoothBoundary G hq hi,
    fdMatrix_offDiag_of_isInterior G hp hpq]
  rcases hi with hi | hi
  · rw [fdMatrix_offDiag_of_isSmoothBoundary_left G hq hi hpq.symm]
    rw [Finset.sum_eq_single i]
    · have hnot_pos : q.1 ≠ G.shiftPos p.1 i (hp i).2 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        simp [hi] at hval
      have hiff : q.1 = G.shiftNeg p.1 i (hp i).1 ↔
          p.1 = G.shiftPos q.1 i (G.succ_lt_m_of_eq_zero hi) :=
        (shiftPos_eq_iff_shiftNeg_eq G (G.succ_lt_m_of_eq_zero hi) (hp i).1).symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pos, zero_add]
      by_cases hmatch : p.1 = G.shiftPos q.1 i (G.succ_lt_m_of_eq_zero hi)
      · have hmatch' : q.1 = G.shiftNeg p.1 i (hp i).1 := hiff.mpr hmatch
        simp only [hmatch', hmatch, ↓reduceIte]
        ring
      · have hmatch' : q.1 ≠ G.shiftNeg p.1 i (hp i).1 := fun h ↦ hmatch (hiff.mp h)
        simp [hmatch, hmatch']
    · intro j _ hji
      have h1 : q.1 ≠ G.shiftPos p.1 j (hp j).2 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        rw [G.shiftPos_apply_ne p.1 (hp j).2 hji.symm] at hval
        have hpi := (hp i).1
        omega
      have h2 : q.1 ≠ G.shiftNeg p.1 j (hp j).1 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        rw [G.shiftNeg_apply_ne p.1 (hp j).1 hji.symm] at hval
        have hpi := (hp i).1
        omega
      simp [h1, h2]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · rw [fdMatrix_offDiag_of_isSmoothBoundary_right G hq hi hpq.symm]
    rw [Finset.sum_eq_single i]
    · have hnot_neg : q.1 ≠ G.shiftNeg p.1 i (hp i).1 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        simp only [RectGrid.shiftNeg_apply_same] at hval
        have hpi := (hp i).2
        omega
      have hiff : q.1 = G.shiftPos p.1 i (hp i).2 ↔
          p.1 = G.shiftNeg q.1 i (G.pos_of_succ_eq_m hi) :=
        shiftPos_eq_iff_shiftNeg_eq G (hp i).2 (G.pos_of_succ_eq_m hi)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_neg, add_zero]
      by_cases hmatch : p.1 = G.shiftNeg q.1 i (G.pos_of_succ_eq_m hi)
      · have hmatch' : q.1 = G.shiftPos p.1 i (hp i).2 := hiff.mpr hmatch
        simp only [hmatch', hmatch, ↓reduceIte]
        ring
      · have hmatch' : q.1 ≠ G.shiftPos p.1 i (hp i).2 := fun h ↦ hmatch (hiff.mp h)
        simp [hmatch, hmatch']
    · intro j _ hji
      have h1 : q.1 ≠ G.shiftPos p.1 j (hp j).2 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        rw [G.shiftPos_apply_ne p.1 (hp j).2 hji.symm] at hval
        have hpi := (hp i).2
        omega
      have h2 : q.1 ≠ G.shiftNeg p.1 j (hp j).1 := by
        intro heq
        have hval := congrArg (fun γ : G.Node ↦ (γ i : ℕ)) heq
        rw [G.shiftNeg_apply_ne p.1 (hp j).1 hji.symm] at hval
        have hpi := (hp i).2
        omega
      simp [h1, h2]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

private lemma fdMatrix_offDiag_of_isSmoothBoundary_both (G : RectGrid N) {p q : G.ActiveNode}
    (hp : G.IsSmoothBoundary p.1) (hq : G.IsSmoothBoundary q.1) (hpq : p ≠ q) :
    fdMatrix G p q = 0 := by
  have ⟨i, hi, _⟩ := hp
  rcases hi with hi | hi
  · rw [fdMatrix_offDiag_of_isSmoothBoundary_left G hp hi hpq]
    have hint := G.isInterior_shiftPos_of_isSmoothBoundary_left hp hi
    have hne : q.1 ≠ G.shiftPos p.1 i (G.succ_lt_m_of_eq_zero hi) :=
      fun h ↦ hq.not_isInterior (h ▸ hint)
    simp [hne]
  · rw [fdMatrix_offDiag_of_isSmoothBoundary_right G hp hi hpq]
    have hint := G.isInterior_shiftNeg_of_isSmoothBoundary_right hp hi
    have hne : q.1 ≠ G.shiftNeg p.1 i (G.pos_of_succ_eq_m hi) :=
      fun h ↦ hq.not_isInterior (h ▸ hint)
    simp [hne]

/-- Left-multiplying `fdMatrix G` by the positive diagonal matrix `Matrix.diagonal (symmRowScale G)`
produces a symmetric matrix on every rectangular grid `G : RectGrid N` (scaling each smooth
boundary row on coordinate face `i` by `1 / G.step i` so that both the boundary-to-interior and
interior-to-boundary off-diagonal entries equal `-1 / G.step i ^ 2`). -/
theorem diagonal_symmRowScale_mul_fdMatrix_isSymm (G : RectGrid N) :
    (Matrix.diagonal (symmRowScale G) * fdMatrix G).IsSymm := by
  classical
  rw [Matrix.IsSymm.ext_iff]
  intro p q
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]
  by_cases hpq : p = q
  · subst hpq
    rfl
  · have hne : p ≠ q := hpq
    have hqp : q ≠ p := hne.symm
    rcases p.2 with hp | hp <;> rcases q.2 with hq | hq
    · rw [symmRowScale_of_isInterior G hp, symmRowScale_of_isInterior G hq, one_mul, one_mul,
        fdMatrix_offDiag_of_isInterior G hp hne, fdMatrix_offDiag_of_isInterior G hq hqp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨h1, h2⟩ := shift_recip_iff_of_isInterior G hq hp i
      have heq1 : (if p.1 = G.shiftPos q.1 i (hq i).2 then -1 / G.step i ^ 2 else 0) =
          (if q.1 = G.shiftNeg p.1 i (hp i).1 then -1 / G.step i ^ 2 else 0) := by
        simp [h1]
      have heq2 : (if p.1 = G.shiftNeg q.1 i (hq i).1 then -1 / G.step i ^ 2 else 0) =
          (if q.1 = G.shiftPos p.1 i (hp i).2 then -1 / G.step i ^ 2 else 0) := by
        simp [h2]
      rw [heq1, heq2, add_comm]
    · exact (scaled_entry_symm_int_sb G hp hq hne).symm
    · exact scaled_entry_symm_int_sb G hq hp hqp
    · rw [fdMatrix_offDiag_of_isSmoothBoundary_both G hq hp hqp,
        fdMatrix_offDiag_of_isSmoothBoundary_both G hp hq hne, mul_zero, mul_zero]

end Symmetrization

end Papers.arxiv_2509_08990
