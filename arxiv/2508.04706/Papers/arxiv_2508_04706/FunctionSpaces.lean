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

public import Papers.arxiv_2508_04706.GridCalculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Function Spaces, Solution Decomposition, and Brouwer Fixed Point

This module formalizes the homogeneous and affine grid function spaces `E₀` and `E`, the
constant particular solution `w_p`, the unique solution decomposition `u = v + w_p`, Brouwer's
fixed point theorem on compact convex subsets and `[0, 1]`, and the sharp fixed-point principle on
closed balls in `E` (`arXiv:2508.04706v1`).

## Main declarations

- `Papers.arxiv_2508_04706.particularSol`, `Papers.arxiv_2508_04706.particularSol_def`,
  `Papers.arxiv_2508_04706.particularSol_apply`,
  `Papers.arxiv_2508_04706.deltaDeriv_particularSol_zero`,
  `Papers.arxiv_2508_04706.particularSol_last`,
  `Papers.arxiv_2508_04706.norm_particularSol`: constant particular solution
  `w_p(t_k) = g(t_{n+2})` and its boundary and norm properties.
- `Papers.arxiv_2508_04706.homogeneousSpace`,
  `Papers.arxiv_2508_04706.mem_homogeneousSpace_iff`,
  `Papers.arxiv_2508_04706.norm_homogeneousSpace_eq_sup`,
  `Papers.arxiv_2508_04706.homogeneousSpaceEquiv`,
  `Papers.arxiv_2508_04706.finrank_homogeneousSpace`: homogeneous linear subspace `E₀` with
  supremum norm, linear isomorphism `E₀ ≃ₗ[ℝ] (Fin (n + 1) → ℝ)`, and dimension `n + 1`.
- `Papers.arxiv_2508_04706.affineSpace`, `Papers.arxiv_2508_04706.mem_affineSpace_iff`,
  `Papers.arxiv_2508_04706.particularSol_mem_affineSpace`,
  `Papers.arxiv_2508_04706.existsUnique_decomp_affineSpace`,
  `Papers.arxiv_2508_04706.affineSpaceEquiv`, `Papers.arxiv_2508_04706.affineSpaceEquiv_apply`,
  `Papers.arxiv_2508_04706.coe_affineSpaceEquiv_symm`: affine solution space `E`, unique
  decomposition `u = v + w_p` with `v ∈ E₀`, and affine isomorphism `E ≃ᵃ[ℝ] (Fin (n + 1) → ℝ)`.
- `Papers.arxiv_2508_04706.not_corollary_2_7_unshifted`,
  `Papers.arxiv_2508_04706.not_corollary_2_7_unshifted_with_bounds`,
  `Papers.arxiv_2508_04706.mem_affineSpace_isSolution_iff_shifted`,
  `Papers.arxiv_2508_04706.isSolution_add_particularSol_of_shift_invariant`: counterexamples to
  unshifted solution transfer (with and without bounds) and the sharp shifted equivalence.
- `Papers.arxiv_2508_04706.brouwer_fixed_point`,
  `Papers.arxiv_2508_04706.exists_isFixedPt_unitInterval`,
  `Papers.arxiv_2508_04706.not_cor_Brouwer_without_nonempty`,
  `Papers.arxiv_2508_04706.not_cor_Brouwer_without_nonempty_of_pos_dim`,
  `Papers.arxiv_2508_04706.exists_isFixedPt_closedBall_affineSpace`,
  `Papers.arxiv_2508_04706.exists_isFixedPt_closedBall_subtype_affineSpace`: Brouwer's fixed
  point theorem, the interval case, empty-ball counterexamples for `r < |g(t_{n+2})|`, and the
  sharp fixed-point theorems on closed balls in `E` for `|g(t_{n+2})| ≤ r`.

## Source correspondence

- `FirstDraft.tex` (Section 2, Corollary 2.11).

## Formalization notes

1. Section 2, Corollary 2.7 (`arXiv:2508.04706v1`): claims that if `v ∈ E₀` satisfies the
   unshifted difference equation `v^{ΔΔ}(t_{i-1}) + f(t_i, v(t_i), v^Δ(t_{i-1})) = 0`, then
   `u = v + w_p ∈ E` solves the non-homogeneous boundary value problem because `v^{ΔΔ} = u^{ΔΔ}`.
   Since `u(t_i) = v(t_i) + g(t_{n+2})` shifts the second argument of `f`, this fails when `f`
   depends on its second variable and `g(t_{n+2}) ≠ 0` (`not_corollary_2_7_unshifted`). The sharp
   equivalence (`mem_affineSpace_isSolution_iff_shifted`) evaluates `f` at
   `v(t_i) + g(t_{n+2})`, and the unshifted transfer holds when `f` is invariant under
   translation by `g(t_{n+2})` in its second argument
   (`isSolution_add_particularSol_of_shift_invariant`).
2. Section 2, Corollary 2.11 (`arXiv:2508.04706v1`): assumes only `r > 0`
   for `B̄_r = {u ∈ E : ‖u‖_∞ ≤ r}`. When `0 < r < |g(t_{n+2})|`, `B̄_r` is empty so
   `T(B̄_r) ⊆ B̄_r` holds vacuously without a fixed point (`not_cor_Brouwer_without_nonempty`).
   Adding `|g(t_{n+2})| ≤ r` ensures `w_p ∈ B̄_r` and yields the fixed point
   (`exists_isFixedPt_closedBall_affineSpace`).
-/

@[expose] public section

namespace Papers.arxiv_2508_04706

/-- The constant particular solution `w_p(t_k) = g(t_{n+2})` matching the right-hand boundary
value of the discrete boundary value problem. -/
def particularSol {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) : Fin (n + 3) → ℝ :=
  fun _ ↦ let _ := grid; g (Fin.last (n + 2))

/-- Definitional unfolding of `particularSol`. -/
lemma particularSol_def {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    particularSol grid g = fun _ ↦ g (Fin.last (n + 2)) :=
  rfl

/-- Pointwise evaluation of the constant particular solution `particularSol`. -/
@[simp, grind =]
lemma particularSol_apply {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) (i : Fin (n + 3)) :
    particularSol grid g i = g (Fin.last (n + 2)) :=
  rfl

/-- The first forward delta derivative of `particularSol` vanishes at the left endpoint `t_0`. -/
theorem deltaDeriv_particularSol_zero {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    deltaDeriv grid (particularSol grid g) 0 = 0 :=
  deltaDeriv_const grid (g (Fin.last (n + 2))) 0

/-- At the right endpoint `t_{n+2}`, `particularSol` equals `g(t_{n+2})`. -/
theorem particularSol_last {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    particularSol grid g (Fin.last (n + 2)) = g (Fin.last (n + 2)) :=
  rfl

/-- The homogeneous linear space `E₀` of grid functions satisfying `v^Δ(t_0) = 0` and
`v(t_{n+2}) = 0`, equipped with the subspace structure from `Fin (n + 3) → ℝ`. -/
noncomputable def homogeneousSpace {n : ℕ} (grid : TimeGrid n) :
    Submodule ℝ (Fin (n + 3) → ℝ) where
  carrier := {v | deltaDeriv grid v 0 = 0 ∧ v (Fin.last (n + 2)) = 0}
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  zero_mem' := ⟨deltaDeriv_zero grid 0, rfl⟩
  smul_mem' c v hv := ⟨by simp [hv.1], by simp [hv.2]⟩

/-- Membership characterization for the homogeneous linear subspace `homogeneousSpace`. -/
@[simp, grind =]
theorem mem_homogeneousSpace_iff {n : ℕ} (grid : TimeGrid n) (v : Fin (n + 3) → ℝ) :
    v ∈ homogeneousSpace grid ↔ deltaDeriv grid v 0 = 0 ∧ v (Fin.last (n + 2)) = 0 :=
  Iff.rfl

/-- The inherited norm on `homogeneousSpace` equals the supremum of `|v(t_i)|` over all grid
nodes. -/
theorem norm_homogeneousSpace_eq_sup {n : ℕ} (grid : TimeGrid n) (v : homogeneousSpace grid) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 3) ↦ |v.1 i|) := by
  change ‖v.1‖ = _
  refine le_antisymm ?_ ?_
  · have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 3) ↦ |v.1 i|) :=
      Finset.le_sup'_of_le _ (Finset.mem_univ 0) (abs_nonneg _)
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j : Fin (n + 3) ↦ |v.1 j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v.1 i

/-- Explicit linear isomorphism between the homogeneous subspace `E₀` and `Fin (n + 1) → ℝ`
given by restricting `v` to the interior nodes `(v(t_1), ..., v(t_{n+1}))`. -/
noncomputable def homogeneousSpaceEquiv {n : ℕ} (grid : TimeGrid n) :
    homogeneousSpace grid ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun v j := v.1 j.succ.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x :=
    { val := Fin.lastCases (0 : ℝ) (Fin.cases (x 0) x)
      property := by
        rw [mem_homogeneousSpace_iff]
        refine ⟨?_, Fin.lastCases_last⟩
        rw [deltaDeriv_def]
        have h0 : Fin.lastCases (0 : ℝ) (Fin.cases (x 0) x) (0 : Fin (n + 2)).castSucc =
            x 0 := by
          rw [Fin.lastCases_castSucc, Fin.cases_zero]
        have h1 : Fin.lastCases (0 : ℝ) (Fin.cases (x 0) x) (0 : Fin (n + 2)).succ = x 0 := by
          have hidx : (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).succ.castSucc :=
            Fin.ext (by simp)
          rw [hidx, Fin.lastCases_castSucc, Fin.cases_succ]
        rw [h0, h1, sub_self, zero_div] }
  left_inv v := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      change Fin.lastCases (0 : ℝ) (Fin.cases (v.1 (0 : Fin (n + 1)).succ.castSucc)
        (fun j ↦ v.1 j.succ.castSucc)) (Fin.last (n + 2)) = v.1 (Fin.last (n + 2))
      rw [Fin.lastCases_last]
      exact v.2.2.symm
    | cast k =>
      induction k using Fin.cases with
      | zero =>
        have h0 : Fin.lastCases (0 : ℝ) (Fin.cases (v.1 (0 : Fin (n + 1)).succ.castSucc)
            (fun j ↦ v.1 j.succ.castSucc)) (0 : Fin (n + 2)).castSucc =
            v.1 (0 : Fin (n + 1)).succ.castSucc := by
          rw [Fin.lastCases_castSucc, Fin.cases_zero]
        have h1 : (0 : Fin (n + 1)).succ.castSucc = (0 : Fin (n + 2)).succ :=
          Fin.ext (by simp)
        change Fin.lastCases (0 : ℝ) (Fin.cases (v.1 (0 : Fin (n + 1)).succ.castSucc)
          (fun j ↦ v.1 j.succ.castSucc)) (0 : Fin (n + 2)).castSucc =
          v.1 (0 : Fin (n + 2)).castSucc
        rw [h0, h1]
        exact eq_succ_of_deltaDeriv_zero grid v.1 0 v.2.1
      | succ j =>
        change Fin.lastCases (0 : ℝ) (Fin.cases (v.1 (0 : Fin (n + 1)).succ.castSucc)
          (fun m ↦ v.1 m.succ.castSucc)) j.succ.castSucc = v.1 j.succ.castSucc
        rw [Fin.lastCases_castSucc, Fin.cases_succ]
  right_inv x := by
    ext j
    change Fin.lastCases (0 : ℝ) (Fin.cases (x 0) x) j.succ.castSucc = x j
    rw [Fin.lastCases_castSucc, Fin.cases_succ]

/-- Pointwise forward evaluation of `homogeneousSpaceEquiv`. -/
@[simp, grind =]
lemma homogeneousSpaceEquiv_apply {n : ℕ} (grid : TimeGrid n) (v : homogeneousSpace grid)
    (j : Fin (n + 1)) :
    homogeneousSpaceEquiv grid v j = v.1 j.succ.castSucc :=
  rfl

/-- Inverse evaluation of `homogeneousSpaceEquiv` as a grid function. -/
@[simp, grind =]
lemma coe_homogeneousSpaceEquiv_symm {n : ℕ} (grid : TimeGrid n) (x : Fin (n + 1) → ℝ) :
    ((homogeneousSpaceEquiv grid).symm x : Fin (n + 3) → ℝ) =
      Fin.lastCases (0 : ℝ) (Fin.cases (x 0) x) :=
  rfl

/-- The homogeneous linear space `E₀` has real dimension `n + 1`. -/
theorem finrank_homogeneousSpace {n : ℕ} (grid : TimeGrid n) :
    Module.finrank ℝ (homogeneousSpace grid) = n + 1 := by
  rw [(homogeneousSpaceEquiv grid).finrank_eq, Module.finrank_fin_fun]

/-- The affine space `E` of grid functions satisfying the boundary conditions `u^Δ(t_0) = 0`
and `u(t_{n+2}) = g(t_{n+2})`, defined as the translate `w_p +ᵥ E₀`. -/
noncomputable def affineSpace {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    AffineSubspace ℝ (Fin (n + 3) → ℝ) :=
  AffineSubspace.mk' (particularSol grid g) (homogeneousSpace grid)

/-- Definitional unfolding of `affineSpace`. -/
lemma affineSpace_def {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    affineSpace grid g = AffineSubspace.mk' (particularSol grid g) (homogeneousSpace grid) :=
  rfl

/-- Membership characterization for the affine boundary-condition space `affineSpace`. -/
@[simp, grind =]
theorem mem_affineSpace_iff {n : ℕ} (grid : TimeGrid n) (g u : Fin (n + 3) → ℝ) :
    u ∈ affineSpace grid g ↔
      deltaDeriv grid u 0 = 0 ∧ u (Fin.last (n + 2)) = g (Fin.last (n + 2)) := by
  rw [affineSpace_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_homogeneousSpace_iff,
    deltaDeriv_sub, deltaDeriv_particularSol_zero, sub_zero, Pi.sub_apply, particularSol_last,
    sub_eq_zero]

/-- The constant particular solution `particularSol` lies in `affineSpace`. -/
theorem particularSol_mem_affineSpace {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    particularSol grid g ∈ affineSpace grid g :=
  AffineSubspace.self_mem_mk' (particularSol grid g) (homogeneousSpace grid)

/-- The supremum norm of `particularSol` equals `|g(t_{n+2})|`. -/
theorem norm_particularSol {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    ‖particularSol grid g‖ = |g (Fin.last (n + 2))| := by
  rw [particularSol_def, pi_norm_const, Real.norm_eq_abs]

/-- Every element `u` of the affine space `E` decomposes uniquely as `u = v + w_p` with
`v` in the homogeneous space `E₀`. -/
theorem existsUnique_decomp_affineSpace {n : ℕ} (grid : TimeGrid n) (g u : Fin (n + 3) → ℝ)
    (hu : u ∈ affineSpace grid g) :
    ∃! v : homogeneousSpace grid, u = v.1 + particularSol grid g := by
  rw [mem_affineSpace_iff] at hu
  refine ⟨⟨u - particularSol grid g, ?_⟩, (sub_add_cancel u (particularSol grid g)).symm, ?_⟩
  · rw [mem_homogeneousSpace_iff, deltaDeriv_sub, deltaDeriv_particularSol_zero, sub_zero,
      Pi.sub_apply, particularSol_last, sub_eq_zero]
    exact hu
  · intro v hv
    ext i
    have hval : u i = v.1 i + particularSol grid g i := congrFun hv i
    simp only [Pi.sub_apply]
    linarith

/-- Nonemptiness of `affineSpace grid g`, witnessed by `particularSol grid g`. -/
instance instNonemptyAffineSpace {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    Nonempty (affineSpace grid g) :=
  ⟨⟨particularSol grid g, particularSol_mem_affineSpace grid g⟩⟩

/-- Explicit affine isomorphism between the affine solution space `E` and `Fin (n + 1) → ℝ`
given by restricting `u` to the interior nodes `(u(t_1), ..., u(t_{n+1}))`. -/
noncomputable def affineSpaceEquiv {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ) :
    affineSpace grid g ≃ᵃ[ℝ] (Fin (n + 1) → ℝ) where
  toFun u j := u.1 j.succ.castSucc
  invFun x :=
    ⟨((homogeneousSpaceEquiv grid).symm (x - fun _ ↦ g (Fin.last (n + 2)))).1 +
      particularSol grid g, by
      rw [mem_affineSpace_iff, deltaDeriv_add, deltaDeriv_particularSol_zero, add_zero,
        Pi.add_apply, particularSol_last]
      exact ⟨((homogeneousSpaceEquiv grid).symm _).2.1,
        by rw [((homogeneousSpaceEquiv grid).symm _).2.2, zero_add]⟩⟩
  left_inv u := by
    have hinv := congrArg Subtype.val ((homogeneousSpaceEquiv grid).left_inv
      ⟨u.1 - particularSol grid g, by
        rw [mem_homogeneousSpace_iff, deltaDeriv_sub, deltaDeriv_particularSol_zero, sub_zero,
          Pi.sub_apply, particularSol_last, sub_eq_zero]
        exact (mem_affineSpace_iff grid g u.1).mp u.2⟩)
    exact Subtype.ext (add_eq_of_eq_sub hinv)
  right_inv x := by
    ext j
    have h : ((homogeneousSpaceEquiv grid).symm (x - fun _ ↦ g (Fin.last (n + 2)))).1
        j.succ.castSucc = x j - g (Fin.last (n + 2)) :=
      congrFun ((homogeneousSpaceEquiv grid).right_inv (x - fun _ ↦ g (Fin.last (n + 2)))) j
    exact add_eq_of_eq_sub h
  linear :=
    (LinearEquiv.ofEq _ _ (AffineSubspace.direction_mk' _ _)).trans (homogeneousSpaceEquiv grid)
  map_vadd' _ _ := rfl

/-- Pointwise forward evaluation of `affineSpaceEquiv`. -/
@[simp, grind =]
lemma affineSpaceEquiv_apply {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ)
    (u : affineSpace grid g) (j : Fin (n + 1)) :
    affineSpaceEquiv grid g u j = u.1 j.succ.castSucc :=
  rfl

/-- Inverse evaluation of `affineSpaceEquiv` as a grid function. -/
@[simp, grind =]
lemma coe_affineSpaceEquiv_symm {n : ℕ} (grid : TimeGrid n) (g : Fin (n + 3) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    ((affineSpaceEquiv grid g).symm x : Fin (n + 3) → ℝ) =
      Fin.lastCases (0 : ℝ) (Fin.cases (x 0 - g (Fin.last (n + 2)))
        (x - fun _ ↦ g (Fin.last (n + 2)))) + particularSol grid g :=
  rfl

/-- Counterexample showing that a function `v ∈ E₀` solving the unshifted difference equation
does not in general make `v + w_p` a solution of the non-homogeneous boundary value problem when
`f` depends on its second argument and `g(t_{n+2}) ≠ 0`. -/
theorem not_corollary_2_7_unshifted :
    ∃ (grid : TimeGrid 0) (f : ℝ → ℝ → ℝ → ℝ) (g : Fin 3 → ℝ)
      (v : homogeneousSpace grid),
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ ↦ f (grid i) p.1 p.2)) ∧
      (∀ i : Fin 3, ∀ x : ℝ, Antitone (f (grid i) x)) ∧
      (∀ i : Fin 3, 0 < g i) ∧
      (∀ j : Fin 1,
        secondDeltaDeriv grid v.1 j +
          f (grid j.succ.castSucc) (v.1 j.succ.castSucc) (deltaDeriv grid v.1 j.castSucc) = 0) ∧
      ¬ IsSolution grid f g (v.1 + particularSol grid g) ∧
      ¬ ∃ u ∈ affineSpace grid g, IsSolution grid f g u := by
  have hno : ¬ ∃ u ∈ affineSpace (quadraticTimeGrid 0) (fun _ ↦ 1),
      IsSolution (quadraticTimeGrid 0) (fun _ x _ ↦ x ^ 2 + x) (fun _ ↦ 1) u := by
    rintro ⟨u, _, hsol⟩
    rw [isSolution_iff] at hsol
    rcases hsol with ⟨heq, h0, hlast⟩
    have hu01 : u 1 = u 0 := by
      simpa using eq_succ_of_deltaDeriv_zero (quadraticTimeGrid 0) u 0 h0
    have hu2 : u 2 = 1 := hlast
    have heq0 := heq 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, secondDeltaDeriv_def, deltaDeriv_def,
      TimeGrid.stepSize_def, quadraticTimeGrid_apply, Fin.val_zero, Fin.val_one,
      Fin.succ_one_eq_two, Fin.castSucc_one, Fin.val_two] at heq0
    rw [hu01, hu2] at heq0
    nlinarith [sq_nonneg (3 * u 0 + 1)]
  refine ⟨quadraticTimeGrid 0, fun _ x _ ↦ x ^ 2 + x, fun _ ↦ 1, 0,
    fun _ ↦ by fun_prop, fun _ _ ↦ antitone_const, fun _ ↦ by norm_num,
    fun _ ↦ by simp, fun hsol ↦ hno ⟨_, ?_, hsol⟩, hno⟩
  rw [mem_affineSpace_iff]
  simp [deltaDeriv_particularSol_zero]

private lemma quadraticTimeGrid_one_stepSize_ne :
    (quadraticTimeGrid 1).stepSize 0 ≠ (quadraticTimeGrid 1).stepSize 1 := by
  simp only [TimeGrid.stepSize_def, Fin.succ_zero_eq_one, Fin.castSucc_zero,
    quadraticTimeGrid_apply, Fin.val_one, Fin.val_zero, Fin.succ_one_eq_two, Fin.castSucc_one,
    Fin.val_two]
  norm_num

/-- Counterexample on `quadraticTimeGrid 1` (`n = 1`, 4 nodes) showing that even with distinct
step sizes, `f` strictly antitone in its third variable, `0 < g`, and ordered constant lower and
upper solutions `α ≤ β`, a homogeneous solution `v ∈ E₀` need not yield `v + w_p` solving the
BVP. -/
theorem not_corollary_2_7_unshifted_with_bounds :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (g α β : Fin 4 → ℝ)
      (v : homogeneousSpace (quadraticTimeGrid 1)),
      (quadraticTimeGrid 1).stepSize 0 ≠ (quadraticTimeGrid 1).stepSize 1 ∧
      (∀ i : Fin 4, Continuous (fun p : ℝ × ℝ ↦ f (quadraticTimeGrid 1 i) p.1 p.2)) ∧
      (∀ i : Fin 4, ∀ x : ℝ, StrictAnti (f (quadraticTimeGrid 1 i) x)) ∧
      (∀ i : Fin 4, 0 < g i) ∧
      IsLowerSolution (quadraticTimeGrid 1) f g α ∧
      IsUpperSolution (quadraticTimeGrid 1) f g β ∧
      (∀ i : Fin 4, α i ≤ β i) ∧
      (∀ j : Fin 2,
        secondDeltaDeriv (quadraticTimeGrid 1) v.1 j +
          f (quadraticTimeGrid 1 j.succ.castSucc) (v.1 j.succ.castSucc)
            (deltaDeriv (quadraticTimeGrid 1) v.1 j.castSucc) = 0) ∧
      ¬ IsSolution (quadraticTimeGrid 1) f g (v.1 + particularSol (quadraticTimeGrid 1) g) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ -x - y
  let g : Fin 4 → ℝ := fun _ ↦ 1
  refine ⟨f, g, fun _ ↦ 0, fun _ ↦ 1, 0, quadraticTimeGrid_one_stepSize_ne,
    fun _ ↦ by fun_prop, fun _ _ _ _ h ↦ by dsimp [f]; linarith, fun _ ↦ by norm_num,
    const_isLowerSolution _ f g 0 (fun _ ↦ by simp [f]) (by simp [g]),
    const_isUpperSolution _ f g 1 (fun _ ↦ by simp [f]) (by simp [g]),
    fun _ ↦ by norm_num, fun _ ↦ by simp [f], fun hsol ↦ ?_⟩
  have h0 := ((isSolution_iff _ _ _ _).mp hsol).1 0
  simp [f, g, particularSol_def] at h0

/-- Sharp equivalence for the solution decomposition: `v + w_p` solves the non-homogeneous
boundary value problem if and only if `v ∈ E₀` satisfies the difference equation with second
argument shifted by `g(t_{n+2})`. -/
theorem mem_affineSpace_isSolution_iff_shifted {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g : Fin (n + 3) → ℝ) (v : homogeneousSpace grid) :
    IsSolution grid f g (v.1 + particularSol grid g) ↔
      ∀ j : Fin (n + 1),
        secondDeltaDeriv grid v.1 j +
          f (grid j.succ.castSucc) (v.1 j.succ.castSucc + g (Fin.last (n + 2)))
            (deltaDeriv grid v.1 j.castSucc) = 0 := by
  rw [isSolution_iff]
  have hbc0 : deltaDeriv grid (v.1 + particularSol grid g) 0 = 0 := by
    rw [deltaDeriv_add, deltaDeriv_particularSol_zero, add_zero]
    exact v.2.1
  have hbclast : (v.1 + particularSol grid g) (Fin.last (n + 2)) = g (Fin.last (n + 2)) := by
    rw [Pi.add_apply, particularSol_last, v.2.2, zero_add]
  refine ⟨fun ⟨heq, _, _⟩ j ↦ ?_, fun heq ↦ ⟨fun j ↦ ?_, hbc0, hbclast⟩⟩
  · have hj := heq j
    rwa [secondDeltaDeriv_add, deltaDeriv_add, Pi.add_apply, particularSol_apply,
      particularSol_def, secondDeltaDeriv_const, deltaDeriv_const, add_zero, add_zero] at hj
  · have hj := heq j
    rwa [secondDeltaDeriv_add, deltaDeriv_add, Pi.add_apply, particularSol_apply,
      particularSol_def, secondDeltaDeriv_const, deltaDeriv_const, add_zero, add_zero]

/-- When `f` is invariant under translation by `g(t_{n+2})` in its second argument, any `v ∈ E₀`
solving the unshifted difference equation yields a solution `v + w_p` of the non-homogeneous
boundary value problem. -/
theorem isSolution_add_particularSol_of_shift_invariant {n : ℕ} (grid : TimeGrid n)
    (f : ℝ → ℝ → ℝ → ℝ) (g : Fin (n + 3) → ℝ) (v : homogeneousSpace grid)
    (hshift : ∀ t x y : ℝ, f t (x + g (Fin.last (n + 2))) y = f t x y)
    (hv : ∀ j : Fin (n + 1),
      secondDeltaDeriv grid v.1 j +
        f (grid j.succ.castSucc) (v.1 j.succ.castSucc) (deltaDeriv grid v.1 j.castSucc) = 0) :
    IsSolution grid f g (v.1 + particularSol grid g) := by
  rw [mem_affineSpace_isSolution_iff_shifted]
  intro j
  rw [hshift]
  exact hv j

/-- Brouwer's fixed point theorem for a continuous self-map of a nonempty compact convex subset
of a finite-dimensional real normed space. -/
theorem brouwer_fixed_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (T : C(K, K)) : ∃ x, Function.IsFixedPt T x :=
  TauCeti.brouwerFixedPoint_compactConvex hK hconv hne T

/-- One-dimensional fixed point property on `[0, 1]`: every continuous map `f : [0, 1] → [0, 1]`
admits a fixed point in `[0, 1]`. -/
theorem exists_isFixedPt_unitInterval {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, Function.IsFixedPt f x := by
  have hg : ContinuousOn (fun x : ℝ ↦ f x - x) (Set.Icc 0 1) := hf.sub continuousOn_id
  have h0 : 0 ≤ f 0 - 0 := sub_nonneg.mpr (hmap (by norm_num)).1
  have h1 : f 1 - 1 ≤ 0 := sub_nonpos.mpr (hmap (by norm_num)).2
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg ⟨h1, h0⟩
  exact ⟨x, hx, sub_eq_zero.mp hfx⟩

/-- Counterexample showing that a continuous self-map of the closed `r`-ball in the affine
solution space `E` need not have a fixed point when `0 < r < |g(t_{n+2})|`, since the
intersection `closedBall 0 r ∩ E` can be empty. -/
theorem not_cor_Brouwer_without_nonempty :
    ∃ (grid : TimeGrid 0) (g : Fin 3 → ℝ) (r : ℝ) (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      (∀ i : Fin 3, 0 < g i) ∧
      0 < r ∧
      Continuous T ∧
      Set.MapsTo T
        (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin 3 → ℝ)))
        (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin 3 → ℝ))) ∧
      ¬ ∃ u ∈ Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin 3 → ℝ)),
        Function.IsFixedPt T u := by
  refine ⟨quadraticTimeGrid 0, fun _ ↦ 2, 1, id, fun _ ↦ by norm_num, by norm_num,
    continuous_id, Set.mapsTo_id _, ?_⟩
  rintro ⟨u, ⟨hball, haff⟩, _⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  rw [SetLike.mem_coe, mem_affineSpace_iff] at haff
  have hle : |u (Fin.last 2)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm u (Fin.last 2)).trans hball
  rw [haff.2] at hle
  norm_num at hle

/-- Counterexample on `quadraticTimeGrid 1` (`n = 1`, dimension `2`) showing that even with
distinct step sizes, `closedBall 0 r ∩ E` is empty when `0 < r < |g(t_3)|`. -/
theorem not_cor_Brouwer_without_nonempty_of_pos_dim :
    ∃ (g : Fin 4 → ℝ) (r : ℝ) (T : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      (quadraticTimeGrid 1).stepSize 0 ≠ (quadraticTimeGrid 1).stepSize 1 ∧
      0 < Module.finrank ℝ (homogeneousSpace (quadraticTimeGrid 1)) ∧
      (∀ i : Fin 4, 0 < g i) ∧ 0 < r ∧ Continuous T ∧
      Set.MapsTo T (affineSpace (quadraticTimeGrid 1) g : Set _)
        (affineSpace (quadraticTimeGrid 1) g : Set _) ∧
      Set.MapsTo T (Metric.closedBall 0 r ∩ (affineSpace (quadraticTimeGrid 1) g : Set _))
        (Metric.closedBall 0 r ∩ (affineSpace (quadraticTimeGrid 1) g : Set _)) ∧
      ¬ ∃ u ∈ Metric.closedBall 0 r ∩ (affineSpace (quadraticTimeGrid 1) g : Set _),
        Function.IsFixedPt T u := by
  refine ⟨fun _ ↦ 2, 1, id, quadraticTimeGrid_one_stepSize_ne,
    by rw [finrank_homogeneousSpace]; norm_num, fun _ ↦ by norm_num, by norm_num, continuous_id,
    Set.mapsTo_id _, Set.mapsTo_id _, ?_⟩
  rintro ⟨u, ⟨hball, haff⟩, _⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  rw [SetLike.mem_coe, mem_affineSpace_iff] at haff
  have hle : |u (Fin.last 3)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm u (Fin.last 3)).trans hball
  rw [haff.2] at hle; norm_num at hle

/-- Sharp fixed-point theorem on closed balls in the affine solution space `E`: when
`|g(t_{n+2})| ≤ r`, the intersection `closedBall 0 r ∩ E` is nonempty (containing `w_p`),
compact, and convex, so any continuous map `T` mapping it into itself has a fixed point. -/
theorem exists_isFixedPt_closedBall_affineSpace {n : ℕ} (grid : TimeGrid n)
    (g : Fin (n + 3) → ℝ) {r : ℝ} (hr : |g (Fin.last (n + 2))| ≤ r)
    {T : (Fin (n + 3) → ℝ) → (Fin (n + 3) → ℝ)}
    (hcont : ContinuousOn T
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))))
    (hmap : Set.MapsTo T
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ)))
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ)))) :
    ∃ u ∈ Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ)),
      Function.IsFixedPt T u := by
  have hclosed_aff : IsClosed (affineSpace grid g : Set (Fin (n + 3) → ℝ)) := by
    have heq : (affineSpace grid g : Set (Fin (n + 3) → ℝ)) =
        {u | deltaDeriv grid u 0 = 0} ∩ {u | u (Fin.last (n + 2)) = g (Fin.last (n + 2))} := by
      ext u
      simp
    rw [heq]
    exact (isClosed_singleton.preimage (continuous_deltaDeriv grid 0)).inter
      (isClosed_singleton.preimage (continuous_apply (Fin.last (n + 2))))
  have hK : IsCompact (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) :=
    (isCompact_closedBall 0 r).inter_right hclosed_aff
  have hconv : Convex ℝ (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) :=
    (convex_closedBall 0 r).inter (affineSpace grid g).convex
  have hne : (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))).Nonempty := by
    refine ⟨particularSol grid g, ?_, particularSol_mem_affineSpace grid g⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_particularSol]
    exact hr
  exact TauCeti.brouwerFixedPoint_compactConvex_continuousOn hK hconv hne hcont hmap

/-- Sharp fixed-point theorem on closed balls for a continuous self-map `T : E → E` of the affine
solution space `E`: when `|g(t_{n+2})| ≤ r` and `T` maps `{u : E | ‖u.1‖ ≤ r}` into itself, `T`
admits a fixed point in `{u : E | ‖u.1‖ ≤ r}`. -/
theorem exists_isFixedPt_closedBall_subtype_affineSpace {n : ℕ} (grid : TimeGrid n)
    (g : Fin (n + 3) → ℝ) {r : ℝ} (hr : |g (Fin.last (n + 2))| ≤ r)
    {T : affineSpace grid g → affineSpace grid g} (hcont : Continuous T)
    (hmap : Set.MapsTo T {u : affineSpace grid g | ‖u.1‖ ≤ r}
      {u : affineSpace grid g | ‖u.1‖ ≤ r}) :
    ∃ u : affineSpace grid g, ‖u.1‖ ≤ r ∧ Function.IsFixedPt T u := by
  let retract : (Fin (n + 3) → ℝ) → affineSpace grid g :=
    fun x ↦ (affineSpaceEquiv grid g).symm (fun j ↦ x j.succ.castSucc)
  have hretract_mem : ∀ {x : Fin (n + 3) → ℝ} (hx : x ∈ affineSpace grid g),
      retract x = ⟨x, hx⟩ := by
    intro x hx
    exact (affineSpaceEquiv grid g).symm_apply_apply ⟨x, hx⟩
  have hretract_cont : Continuous retract := by
    rw [continuous_induced_rng]
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : Fin (n + 3) → ℝ ↦ (retract x).1 i
    simp only [retract, coe_affineSpaceEquiv_symm, Pi.add_apply, particularSol_apply]
    induction i using Fin.lastCases with
    | last =>
      simpa only [Fin.lastCases_last, zero_add] using continuous_const
    | cast k =>
      induction k using Fin.cases with
      | zero =>
        simpa only [Fin.lastCases_castSucc, Fin.cases_zero, sub_add_cancel] using
          continuous_apply _
      | succ j =>
        simpa only [Fin.lastCases_castSucc, Fin.cases_succ, Pi.sub_apply, sub_add_cancel] using
          continuous_apply _
  have hcont' : ContinuousOn (fun x ↦ (T (retract x)).1)
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) :=
    (continuous_subtype_val.comp (hcont.comp hretract_cont)).continuousOn
  have hmap' : Set.MapsTo (fun x ↦ (T (retract x)).1)
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ)))
      (Metric.closedBall 0 r ∩ (affineSpace grid g : Set (Fin (n + 3) → ℝ))) := by
    intro x ⟨hball, haff⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    dsimp only
    rw [hretract_mem haff]
    refine ⟨?_, (T ⟨x, haff⟩).2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hmap hball
  obtain ⟨u, ⟨hball, haff⟩, hfix⟩ := exists_isFixedPt_closedBall_affineSpace grid g hr hcont' hmap'
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  refine ⟨⟨u, haff⟩, hball, Subtype.ext ?_⟩
  simpa [Function.IsFixedPt, hretract_mem haff] using hfix

end Papers.arxiv_2508_04706
