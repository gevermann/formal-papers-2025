module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Benjamin Shaffer, Elizabeth
   Armstrong, Michael Meehan, John Hewson, Nathaniel Trask, "Structure-Preserving Digital Twins
   via Conditional Neural Whitney Forms", arXiv:2508.06981 (v1),
   https://arxiv.org/abs/2508.06981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06981.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Order Whitney Forms, Discrete de Rham Complex, and Coarse-Graining (`arXiv:2508.06981v1`)

Algebraic, differential, conservation, and multiscale coarsening properties of low-order Whitney
forms for conditional neural finite element exterior calculus (`arXiv:2508.06981v1`).

## Main declarations

- Antisymmetry of low-order Whitney generators: `whitneyGen1_self`, `whitneyGen1_swap`,
  `whitneyGen2_swap_12`, `whitneyGen2_swap_23`, `whitneyGen2_swap_13`, `whitneyGen2_cyclic`,
  `whitneyGen3_swap_12`, `whitneyGen3_swap_23`, `whitneyGen3_swap_34`, and repeated-index vanishing.
- Discrete exterior derivatives, surjectivity, and exact complex identities:
  `sum_whitneyGen1_right_eq_grad`, `sum_whitneyGen1_left_eq_neg_grad`,
  `expandGradW0_eq_half_sum_sub_whitneyGen1`, `expandGradW0_mem_whitneySpace1`,
  `hasZeroGradSum_grad3_of_sum_eq_one`, `grad3_mem_whitneySpace1`, `eq_of_galerkin_grad_proj`,
  `curl3_grad3`, `div3_curl3`, `curl3_whitneyGen1`, `curl3_mem_whitneySpace2`, `div3_whitneyGen2`,
  `div3_mem_whitneySpace3`, `div3_curl3_eq_zero_on_whitneySpace1`.
- Antisymmetric pairwise flux exchange and telescoping conservation: `pairwiseFlux_self`,
  `pairwiseFlux_swap`, `inner_grad_eq_sum_pairwiseFlux`, `inner_grad_eq_neg_sum_pairwiseFlux_left`,
  `sum_pairwiseFlux_finset_eq_zero`, `sum_pairwiseFlux_eq_zero`,
  `sum_pairwiseFlux_cluster_conservation`.
- Coarse-grained partition of unity, Kronecker mass-matrix coarsening, and Dirichlet lift:
  `isPartitionOfUnityOn_coarseBasis0`, `isPartitionOfUnityOn_coarseBasis0_of_pos`,
  `isStrictlyPositivePOUOn_coarseBasis0`, `hasZeroGradSum_coarseGrad0`, `grad3_coarseBasis0`,
  `whitneySpace0_coarseBasis0_le`–`whitneySpace3_coarseBasis0_le`, `massMatrix0_coarseBasis0`,
  `massMatrix1_coarseBasis0`, `isNonnegColStochastic_dirichletBlockMatrix`,
  `dirichletLiftField_eq_add`, `dirichletLiftField_eq_boundary_on_gammaD`.

## Source correspondence

- `overview.tex` lines 77–128 (`whitneyspaces`, `antisymmflux`).
- `overview.tex` lines 180–189 (`convexpouthm`).
- `method.tex` lines 70–102 (`liftingsection`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06981

open Matrix
open scoped BigOperators Kronecker

/-! ### 1. Antisymmetry of Low-Order Whitney Form Generators -/

section Antisymmetry

variable {ι X : Type*}

/-- Diagonal Whitney 1-form generators vanish pointwise: $\psi^1_{ii}(x) = 0$. -/
theorem whitneyGen1_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i : ι) (x : X) :
    whitneyGen1 lam grad i i x = 0 := by rw [whitneyGen1_apply, sub_self]

/-- Diagonal Whitney 1-form generators vanish identically: $\psi^1_{ii} = 0$. -/
@[simp]
theorem whitneyGen1_self_fun {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i : ι) :
    whitneyGen1 lam grad i i = 0 := funext (whitneyGen1_self lam grad i)

/-- Whitney 1-form generators are antisymmetric: $\psi^1_{ji}(x) = -\psi^1_{ij}(x)$. -/
theorem whitneyGen1_swap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) (x : X) :
    whitneyGen1 lam grad j i x = -whitneyGen1 lam grad i j x := by
  rw [whitneyGen1_apply, whitneyGen1_apply, neg_sub]

/-- Function-level antisymmetry of Whitney 1-form generators: $\psi^1_{ji} = -\psi^1_{ij}$. -/
theorem whitneyGen1_swap_fun {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) :
    whitneyGen1 lam grad j i = -whitneyGen1 lam grad i j := funext (whitneyGen1_swap lam grad i j)

private lemma eq_zero_of_eq_neg_vec3 {v : Fin 3 → ℝ} (h : v = -v) : v = 0 := by
  ext c; have hc := congr_fun h c; rw [Pi.neg_apply] at hc; simp only [Pi.zero_apply]; linarith

/-- Whitney 2-form generators change sign when swapping the first two indices. -/
theorem whitneyGen2_swap_12 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen2 lam grad j i k x = -whitneyGen2 lam grad i j k x := by
  ext c; rw [Pi.neg_apply, whitneyGen2_apply, whitneyGen2_apply]
  fin_cases c <;> simp [cross_apply] <;> ring

/-- Whitney 2-form generators change sign when swapping the last two indices. -/
theorem whitneyGen2_swap_23 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen2 lam grad i k j x = -whitneyGen2 lam grad i j k x := by
  ext c; rw [Pi.neg_apply, whitneyGen2_apply, whitneyGen2_apply]
  fin_cases c <;> simp [cross_apply] <;> ring

/-- Whitney 2-form generators change sign when swapping the first and third indices. -/
theorem whitneyGen2_swap_13 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen2 lam grad k j i x = -whitneyGen2 lam grad i j k x := by
  ext c; rw [Pi.neg_apply, whitneyGen2_apply, whitneyGen2_apply]
  fin_cases c <;> simp [cross_apply] <;> ring

/-- Whitney 2-form generators are invariant under cyclic index permutation. -/
theorem whitneyGen2_cyclic (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen2 lam grad j k i x = whitneyGen2 lam grad i j k x := by
  rw [whitneyGen2_swap_12, whitneyGen2_swap_13, neg_neg]

/-- Whitney 2-form generators vanish when the first two indices coincide. -/
@[simp]
theorem whitneyGen2_self_12 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i k : ι) (x : X) :
    whitneyGen2 lam grad i i k x = 0 :=
  eq_zero_of_eq_neg_vec3 (whitneyGen2_swap_12 lam grad i i k x)

/-- Whitney 2-form generators vanish when the last two indices coincide. -/
@[simp]
theorem whitneyGen2_self_23 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j : ι) (x : X) :
    whitneyGen2 lam grad i j j x = 0 :=
  eq_zero_of_eq_neg_vec3 (whitneyGen2_swap_23 lam grad i j j x)

/-- Whitney 2-form generators vanish when the first and third indices coincide. -/
@[simp]
theorem whitneyGen2_self_13 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j : ι) (x : X) :
    whitneyGen2 lam grad i j i x = 0 :=
  eq_zero_of_eq_neg_vec3 (whitneyGen2_swap_13 lam grad i j i x)

private lemma scalarTriple_expand (a b c : Fin 3 → ℝ) :
    a ⬝ᵥ (b ⨯₃ c) = a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]

/-- Whitney 3-form generators change sign when swapping the first and second indices. -/
theorem whitneyGen3_swap_12 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad j i k l x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_apply, whitneyGen3_apply]; simp only [scalarTriple_expand]; ring

/-- Whitney 3-form generators change sign when swapping the second and third indices. -/
theorem whitneyGen3_swap_23 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad i k j l x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_apply, whitneyGen3_apply]; simp only [scalarTriple_expand]; ring

/-- Whitney 3-form generators change sign when swapping the third and fourth indices. -/
theorem whitneyGen3_swap_34 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad i j l k x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_apply, whitneyGen3_apply]; simp only [scalarTriple_expand]; ring

/-- Whitney 3-form generators change sign when swapping the first and third indices. -/
theorem whitneyGen3_swap_13 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad k j i l x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_swap_12, whitneyGen3_swap_23, whitneyGen3_swap_12, neg_neg]

/-- Whitney 3-form generators change sign when swapping the second and fourth indices. -/
theorem whitneyGen3_swap_24 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad i l k j x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_swap_23, whitneyGen3_swap_34, whitneyGen3_swap_23, neg_neg]

/-- Whitney 3-form generators change sign when swapping the first and fourth indices. -/
theorem whitneyGen3_swap_14 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) :
    whitneyGen3 lam grad l j k i x = -whitneyGen3 lam grad i j k l x := by
  rw [whitneyGen3_swap_13, whitneyGen3_swap_34, whitneyGen3_swap_13, neg_neg]

/-- Whitney 3-form generators vanish when the first and second indices coincide. -/
theorem whitneyGen3_self_12 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i k l : ι) (x : X) :
    whitneyGen3 lam grad i i k l x = 0 := by linarith [whitneyGen3_swap_12 lam grad i i k l x]

/-- Whitney 3-form generators vanish when the second and third indices coincide. -/
theorem whitneyGen3_self_23 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j l : ι) (x : X) :
    whitneyGen3 lam grad i j j l x = 0 := by linarith [whitneyGen3_swap_23 lam grad i j j l x]

/-- Whitney 3-form generators vanish when the third and fourth indices coincide. -/
theorem whitneyGen3_self_34 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen3 lam grad i j k k x = 0 := by linarith [whitneyGen3_swap_34 lam grad i j k k x]

/-- Whitney 3-form generators vanish when the first and third indices coincide. -/
theorem whitneyGen3_self_13 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j l : ι) (x : X) :
    whitneyGen3 lam grad i j i l x = 0 := by linarith [whitneyGen3_swap_13 lam grad i j i l x]

/-- Whitney 3-form generators vanish when the second and fourth indices coincide. -/
theorem whitneyGen3_self_24 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen3 lam grad i j k j x = 0 := by linarith [whitneyGen3_swap_24 lam grad i j k j x]

/-- Whitney 3-form generators vanish when the first and fourth indices coincide. -/
theorem whitneyGen3_self_14 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen3 lam grad i j k i x = 0 := by linarith [whitneyGen3_swap_14 lam grad i j k i x]

end Antisymmetry

/-! ### 2. Discrete Exterior Derivatives, Surjectivity, and Exact Complex Identities -/

section DiscreteExteriorCalculus

variable {ι X : Type*}

/-- Every 0-form generator belongs to $\mathcal{W}_0$. -/
theorem whitneyGen0_mem_whitneySpace0 (lam : ι → X → ℝ) (i : ι) : lam i ∈ whitneySpace0 lam := by
  rw [whitneySpace0_def, ← whitneyGen0_def lam i]; exact Submodule.subset_span ⟨i, rfl⟩

/-- Every 1-form generator belongs to $\mathcal{W}_1$. -/
theorem whitneyGen1_mem_whitneySpace1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) :
    whitneyGen1 lam grad i j ∈ whitneySpace1 lam grad := by
  rw [whitneySpace1_def]; exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Every 2-form generator belongs to $\mathcal{W}_2$. -/
theorem whitneyGen2_mem_whitneySpace2 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j k : ι) : whitneyGen2 lam grad i j k ∈ whitneySpace2 lam grad := by
  rw [whitneySpace2_def]; exact Submodule.subset_span ⟨(i, j, k), rfl⟩

/-- Every 3-form generator belongs to $\mathcal{W}_3$. -/
theorem whitneyGen3_mem_whitneySpace3 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j k l : ι) : whitneyGen3 lam grad i j k l ∈ whitneySpace3 lam grad := by
  rw [whitneySpace3_def]; exact Submodule.subset_span ⟨(i, j, k, l), rfl⟩

/-- Every basis expansion `expandW0 lam uHat` belongs to $\mathcal{W}_0$. -/
theorem expandW0_mem_whitneySpace0 [Fintype ι] (lam : ι → X → ℝ) (uHat : ι → ℝ) :
    expandW0 lam uHat ∈ whitneySpace0 lam := by
  rw [expandW0_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (whitneyGen0_mem_whitneySpace0 lam i)

/-- On a finite index set, membership in $\mathcal{W}_0$ is equivalent to admitting a coefficient
expansion `expandW0 lam uHat`. -/
theorem mem_whitneySpace0_iff_exists_expandW0 [Fintype ι] (lam : ι → X → ℝ) (u : X → ℝ) :
    u ∈ whitneySpace0 lam ↔ ∃ uHat : ι → ℝ, u = expandW0 lam uHat := by
  refine ⟨fun hu ↦ ?_, fun ⟨uHat, h⟩ ↦ h ▸ expandW0_mem_whitneySpace0 lam uHat⟩
  rw [whitneySpace0_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩; classical
    exact ⟨fun j ↦ if j = i then 1 else 0, by ext x; simp [expandW0_apply]⟩
  · exact ⟨0, by ext x; simp [expandW0_apply]⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by ext x; simp [expandW0_apply, add_mul, Finset.sum_add_distrib]⟩
  · rintro r _ _ ⟨c, rfl⟩
    exact ⟨r • c, by ext x; simp [expandW0_apply, mul_assoc, Finset.mul_sum]⟩

/-- Summing $\psi^1_{ji}(x)$ over $j$ reproduces $\nabla\lambda_i(x)$ when $\sum_j \lambda_j(x) = 1$
and $\sum_j \nabla\lambda_j(x) = 0$. -/
theorem sum_whitneyGen1_right_eq_grad [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ j : ι, lam j x = 1) (hgrad : ∑ j : ι, grad j x = 0) (i : ι) :
    ∑ j : ι, whitneyGen1 lam grad j i x = grad i x := by
  simp_rw [whitneyGen1_apply]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hlam, hgrad, one_smul,
    smul_zero, sub_zero]

/-- Summing $\psi^1_{ij}(x)$ over $j$ yields $-\nabla\lambda_i(x)$ when $\sum_j \lambda_j(x) = 1$
and $\sum_j \nabla\lambda_j(x) = 0$. -/
theorem sum_whitneyGen1_left_eq_neg_grad [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ j : ι, lam j x = 1) (hgrad : ∑ j : ι, grad j x = 0) (i : ι) :
    ∑ j : ι, whitneyGen1 lam grad i j x = -grad i x := by
  simp_rw [whitneyGen1_apply]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hlam, hgrad, one_smul,
    smul_zero, zero_sub]

/-- On $s \subseteq X$ where `lam` is a partition of unity and `grad` has zero sum, summing
$\psi^1_{ij}(x)$ over $i$ reproduces $\nabla\lambda_j(x)$. -/
theorem grad_eq_sum_whitneyGen1_on [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set X} {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : IsPartitionOfUnityOn s lam) (hgrad : HasZeroGradSum s grad)
    (j : ι) {x : X} (hx : x ∈ s) : grad j x = ∑ i : ι, whitneyGen1 lam grad i j x := by
  rw [isPartitionOfUnityOn_iff] at hlam; rw [hasZeroGradSum_iff] at hgrad
  exact (sum_whitneyGen1_right_eq_grad (hlam.2 x hx) (hgrad x hx) j).symm

/-- Unsymmetrized expansion $\sum_{i, j} \hat{u}_j \psi^1_{ij}(x) = \sum_j \hat{u}_j
\nabla\lambda_j(x)$. -/
theorem sum_smul_whitneyGen1_eq_expandGradW0 [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ i : ι, lam i x = 1) (hgrad : ∑ i : ι, grad i x = 0) (uHat : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, uHat j • whitneyGen1 lam grad i j x = expandGradW0 grad uHat x := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_whitneyGen1_right_eq_grad hlam hgrad, expandGradW0_apply]

/-- Antisymmetrized graph-gradient expansion $\sum_j \hat{u}_j \nabla\lambda_j(x) =
\frac{1}{2} \sum_{i, j} (\hat{u}_j - \hat{u}_i) \psi^1_{ij}(x)$. -/
theorem expandGradW0_eq_half_sum_sub_whitneyGen1 [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ i : ι, lam i x = 1) (hgrad : ∑ i : ι, grad i x = 0) (uHat : ι → ℝ) :
    expandGradW0 grad uHat x =
      (1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι, (uHat j - uHat i) • whitneyGen1 lam grad i j x := by
  have h1 := sum_smul_whitneyGen1_eq_expandGradW0 hlam hgrad uHat
  have h2 : ∑ i : ι, ∑ j : ι, uHat i • whitneyGen1 lam grad i j x =
      -expandGradW0 grad uHat x := by
    calc
      ∑ i : ι, ∑ j : ι, uHat i • whitneyGen1 lam grad i j x
        = ∑ j : ι, ∑ i : ι, uHat j • whitneyGen1 lam grad j i x := by rw [Finset.sum_comm]
      _ = ∑ j : ι, ∑ i : ι, -(uHat j • whitneyGen1 lam grad i j x) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [whitneyGen1_swap, smul_neg]
      _ = -expandGradW0 grad uHat x := by
          simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm, h1]
  have hsub : ∑ i : ι, ∑ j : ι, (uHat j - uHat i) • whitneyGen1 lam grad i j x =
      (2 : ℝ) • expandGradW0 grad uHat x := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [h1, h2, sub_neg_eq_add, two_smul]
  rw [hsub, smul_smul]; norm_num

/-- Under global unity-sum and zero-gradient-sum hypotheses, each $\nabla\lambda_j$ lies in
$\mathcal{W}_1$. -/
theorem grad_mem_whitneySpace1 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : ∀ x : X, ∑ i : ι, lam i x = 1) (hgrad : ∀ x : X, ∑ i : ι, grad i x = 0) (j : ι) :
    grad j ∈ whitneySpace1 lam grad := by
  have hrepr : grad j = ∑ i : ι, whitneyGen1 lam grad i j :=
    funext fun x ↦ by rw [Finset.sum_apply, sum_whitneyGen1_right_eq_grad (hlam x) (hgrad x) j]
  rw [hrepr]; exact Submodule.sum_mem _ fun i _ ↦ whitneyGen1_mem_whitneySpace1 lam grad i j

/-- Formal gradient inclusion $d_0(\mathcal{W}_0) \subseteq \mathcal{W}_1$. -/
theorem expandGradW0_mem_whitneySpace1 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : ∀ x : X, ∑ i : ι, lam i x = 1) (hgrad : ∀ x : X, ∑ i : ι, grad i x = 0)
    (uHat : ι → ℝ) : expandGradW0 grad uHat ∈ whitneySpace1 lam grad := by
  rw [expandGradW0_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (grad_mem_whitneySpace1 hlam hgrad j)

/-- Exact Galerkin gradient projection: if `ip` is positive definite on $\mathcal{W}_1$,
`grad_u ∈ whitneySpace1 lam grad`, and `J ∈ whitneySpace1 lam grad` satisfies
`(J, v) = (grad_u, v)` for all $v \in \mathcal{W}_1$, then `J = grad_u` identically. -/
theorem eq_of_galerkin_grad_proj {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V} (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (hpd : ∀ w ∈ whitneySpace1 lam grad, ip w w = 0 → w = 0)
    {J grad_u : X → V} (hJ : J ∈ whitneySpace1 lam grad)
    (hgrad_u : grad_u ∈ whitneySpace1 lam grad)
    (hproj : ∀ v ∈ whitneySpace1 lam grad, ip J v = ip grad_u v) : J = grad_u := by
  have hw : J - grad_u ∈ whitneySpace1 lam grad := Submodule.sub_mem _ hJ hgrad_u
  have hsub : ip (J - grad_u) = ip J - ip grad_u := map_sub ip J grad_u
  have hzero : ip (J - grad_u) (J - grad_u) = 0 := by
    rw [hsub, LinearMap.sub_apply, hproj (J - grad_u) hw, sub_self]
  exact sub_eq_zero.mp (hpd (J - grad_u) hw hzero)

/-- Pointwise exactness of Galerkin gradient projection for `expandGradW0 grad uHat`. -/
theorem eq_expandGradW0_of_galerkin_proj [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : ∀ x : X, ∑ i : ι, lam i x = 1) (hgrad : ∀ x : X, ∑ i : ι, grad i x = 0)
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (hpd : ∀ w ∈ whitneySpace1 lam grad, ip w w = 0 → w = 0)
    {J : X → V} (hJ : J ∈ whitneySpace1 lam grad) (uHat : ι → ℝ)
    (hproj : ∀ v ∈ whitneySpace1 lam grad, ip J v = ip (expandGradW0 grad uHat) v) :
    J = expandGradW0 grad uHat :=
  eq_of_galerkin_grad_proj ip hpd hJ (expandGradW0_mem_whitneySpace1 hlam hgrad uHat) hproj

/-! #### 3D Differential Operators on `EuclideanSpace ℝ (Fin 3)` -/

private def DiffVec3 (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) : Prop :=
  ∀ c : Fin 3, Differentiable ℝ (fun y ↦ u y c)

private lemma partialDeriv3_const (c : Fin 3) (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 c (fun _ ↦ r) x = 0 := by
  rw [partialDeriv3_apply, fderiv_const_apply, zero_apply]

private lemma partialDeriv3_add (c : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3 c (fun y ↦ f y + g y) x = partialDeriv3 c f x + partialDeriv3 c g x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, partialDeriv3_apply]
  change fderiv ℝ (f + g) x (EuclideanSpace.single c 1) = _
  rw [fderiv_add hf hg, add_apply]

private lemma partialDeriv3_sub (c : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3 c (fun y ↦ f y - g y) x = partialDeriv3 c f x - partialDeriv3 c g x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, partialDeriv3_apply]
  change fderiv ℝ (f - g) x (EuclideanSpace.single c 1) = _
  rw [fderiv_sub hf hg, sub_apply]

private lemma partialDeriv3_const_mul (c : Fin 3) (r : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) :
    partialDeriv3 c (fun y ↦ r * f y) x = r * partialDeriv3 c f x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma partialDeriv3_mul (c : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv3 c (fun y ↦ f y * g y) x =
      f x * partialDeriv3 c g x + g x * partialDeriv3 c f x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, partialDeriv3_apply]
  change fderiv ℝ (f * g) x (EuclideanSpace.single c 1) = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma partialDeriv3_sum {α : Type*} (s : Finset α) (c : Fin 3)
    {f : α → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialDeriv3 c (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDeriv3 c (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ b ∈ s, DifferentiableAt ℝ (f b) x := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [partialDeriv3_add c (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hfs),
      ih hfs]

private lemma differentiableAt_partialDeriv3_of_contDiffAt (c : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partialDeriv3 c f) x := by
  rw [partialDeriv3_def]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c 1)).differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

private lemma diffVec3_grad3 {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 2 f) :
    DiffVec3 (grad3 f) := fun c ↦ by
  rw [show (fun y ↦ grad3 f y c) = partialDeriv3 c f from funext fun y ↦ grad3_apply f y c]
  exact fun x ↦ differentiableAt_partialDeriv3_of_contDiffAt c (hf.contDiffAt (x := x))

private lemma diffVec3_cross {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : DiffVec3 (fun y ↦ u y ⨯₃ v y) := by
  intro c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply] <;>
    exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

private lemma diffVec3_smul_fn {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hf : Differentiable ℝ f) (hu : DiffVec3 u) : DiffVec3 (fun y ↦ f y • u y) :=
  fun c ↦ hf.mul (hu c)

private lemma diffVec3_add {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : DiffVec3 (u + v) := fun c ↦ (hu c).add (hv c)

private lemma diffVec3_sub {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : DiffVec3 (u - v) := fun c ↦ (hu c).sub (hv c)

private lemma diffVec3_const_smul (r : ℝ) {v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hv : DiffVec3 v) : DiffVec3 (r • v) := fun c ↦ (hv c).const_smul r

private lemma partialDeriv3_comm_of_contDiffAt {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDeriv3 i (partialDeriv3 j f) x = partialDeriv3 j (partialDeriv3 i f) x := by
  rw [partialDeriv3_apply, partialDeriv3_apply, partialDeriv3_def, partialDeriv3_def]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- The classical gradient of a constant-sum family vanishes when $\sum_i \lambda_i = 1$. -/
theorem grad3_sum_eq_zero_of_sum_eq_one [Fintype ι]
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ} (hsum : ∀ x, ∑ i : ι, lam i x = 1) :
    grad3 (fun x ↦ ∑ i : ι, lam i x) = 0 := by
  ext x c; rw [funext hsum, grad3_apply, partialDeriv3_const, Pi.zero_apply, Pi.zero_apply]

/-- Differentiating a differentiable partition of unity yields zero gradient sum. -/
theorem hasZeroGradSum_grad3_of_sum_eq_one [Fintype ι]
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ i : ι, Differentiable ℝ (lam i)) (hsum : ∀ x, ∑ i : ι, lam i x = 1) :
    HasZeroGradSum Set.univ (fun i ↦ grad3 (lam i)) := by
  rw [hasZeroGradSum_iff]; intro x _; ext c
  rw [Finset.sum_apply, Pi.zero_apply]; simp_rw [grad3_apply]
  rw [← partialDeriv3_sum Finset.univ c (fun i _ ↦ (hdiff i).differentiableAt)]
  have h0 := congr_fun (congr_fun (grad3_sum_eq_zero_of_sum_eq_one hsum) x) c
  rwa [grad3_apply] at h0

/-- Linearity of `grad3` on a 0-form basis expansion `expandW0 lam uHat`. -/
theorem grad3_expandW0 [Fintype ι] {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ i : ι, Differentiable ℝ (lam i)) (uHat : ι → ℝ) :
    grad3 (expandW0 lam uHat) = expandGradW0 (fun i ↦ grad3 (lam i)) uHat := by
  ext x c
  rw [grad3_apply, expandGradW0_apply, Finset.sum_apply, funext (expandW0_apply lam uHat),
    partialDeriv3_sum Finset.univ c (fun i _ ↦ (hdiff i).differentiableAt.const_mul (uHat i))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, grad3_apply,
      partialDeriv3_const_mul c (uHat i) (hdiff i).differentiableAt]

/-- Discrete exterior derivative inclusion $d_0(\mathcal{W}_0) \subseteq \mathcal{W}_1$: for every
$u \in \mathcal{W}_0$, $\nabla u \in \mathcal{W}_1$. -/
theorem grad3_mem_whitneySpace1 [Fintype ι] {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ i : ι, Differentiable ℝ (lam i)) (hsum : ∀ x, ∑ i : ι, lam i x = 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : u ∈ whitneySpace0 lam) :
    grad3 u ∈ whitneySpace1 lam (fun i ↦ grad3 (lam i)) := by
  rcases (mem_whitneySpace0_iff_exists_expandW0 lam u).mp hu with ⟨uHat, rfl⟩
  rw [grad3_expandW0 hdiff uHat]
  have hz := hasZeroGradSum_grad3_of_sum_eq_one hdiff hsum; rw [hasZeroGradSum_iff] at hz
  exact expandGradW0_mem_whitneySpace1 hsum (fun x ↦ hz x trivial) uHat

/-- Vector-calculus exactness $\nabla \times (\nabla \varphi) = 0$ for $C^2$ scalar potentials. -/
theorem curl3_grad3 {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    curl3 (grad3 φ) = 0 := by
  ext x c
  have hcomm := partialDeriv3_comm_of_contDiffAt (hφ.contDiffAt (x := x))
  have hg : ∀ d : Fin 3, (fun y ↦ grad3 φ y d) = partialDeriv3 d φ :=
    fun d ↦ funext fun y ↦ grad3_apply φ y d
  fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
    curl3_apply_zero, curl3_apply_one, curl3_apply_two, hg, hcomm 1 2, hcomm 2 0, hcomm 0 1,
    sub_self]

/-- Vector-calculus exactness $\nabla \cdot (\nabla \times \mathbf{u}) = 0$ for $C^2$ fields. -/
theorem div3_curl3 {u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : ∀ c : Fin 3, ContDiff ℝ 2 (fun x ↦ u x c)) : div3 (curl3 u) = 0 := by
  ext x; rw [Pi.zero_apply, div3_apply, Fin.sum_univ_three]
  have hd (i m : Fin 3) :=
    differentiableAt_partialDeriv3_of_contDiffAt i ((hu m).contDiffAt (x := x))
  have hcomm (m i j : Fin 3) := partialDeriv3_comm_of_contDiffAt ((hu m).contDiffAt (x := x)) i j
  rw [funext (curl3_apply_zero u), funext (curl3_apply_one u), funext (curl3_apply_two u),
    partialDeriv3_sub 0 (hd 1 2) (hd 2 1), partialDeriv3_sub 1 (hd 2 0) (hd 0 2),
    partialDeriv3_sub 2 (hd 0 1) (hd 1 0), hcomm 2 0 1, hcomm 0 1 2, hcomm 1 2 0]; ring

private lemma curl3_add {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : curl3 (u + v) = curl3 u + curl3 v := by
  ext x c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
    curl3_apply_zero, curl3_apply_one, curl3_apply_two]
  · rw [partialDeriv3_add 1 (hu 2).differentiableAt (hv 2).differentiableAt,
      partialDeriv3_add 2 (hu 1).differentiableAt (hv 1).differentiableAt]; ring
  · rw [partialDeriv3_add 2 (hu 0).differentiableAt (hv 0).differentiableAt,
      partialDeriv3_add 0 (hu 2).differentiableAt (hv 2).differentiableAt]; ring
  · rw [partialDeriv3_add 0 (hu 1).differentiableAt (hv 1).differentiableAt,
      partialDeriv3_add 1 (hu 0).differentiableAt (hv 0).differentiableAt]; ring

private lemma curl3_const_smul (r : ℝ) {u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) : curl3 (r • u) = r • curl3 u := by
  ext x c; fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
    smul_eq_mul, curl3_apply_zero, curl3_apply_one, curl3_apply_two]
  · rw [partialDeriv3_const_mul 1 r (hu 2).differentiableAt,
      partialDeriv3_const_mul 2 r (hu 1).differentiableAt]; ring
  · rw [partialDeriv3_const_mul 2 r (hu 0).differentiableAt,
      partialDeriv3_const_mul 0 r (hu 2).differentiableAt]; ring
  · rw [partialDeriv3_const_mul 0 r (hu 1).differentiableAt,
      partialDeriv3_const_mul 1 r (hu 0).differentiableAt]; ring

private lemma curl3_sub {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : curl3 (u - v) = curl3 u - curl3 v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, curl3_add hu (diffVec3_const_smul (-1) hv),
    curl3_const_smul (-1) hv, neg_one_smul, ← sub_eq_add_neg]

private lemma curl3_smul_grad3 {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Differentiable ℝ f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 (fun y ↦ f y • grad3 g y) x = grad3 f x ⨯₃ grad3 g x := by
  have hgd := diffVec3_grad3 hg
  have hcomp (c : Fin 3) : (fun y ↦ (f y • grad3 g y) c) = fun y ↦ f y * grad3 g y c :=
    funext fun _ ↦ rfl
  have hcg := congr_fun (curl3_grad3 hg) x
  have hcg0 := congr_fun hcg 0; rw [curl3_apply_zero, Pi.zero_apply, Pi.zero_apply] at hcg0
  have hcg1 := congr_fun hcg 1; rw [curl3_apply_one, Pi.zero_apply, Pi.zero_apply] at hcg1
  have hcg2 := congr_fun hcg 2; rw [curl3_apply_two, Pi.zero_apply, Pi.zero_apply] at hcg2
  ext c; fin_cases c
  · simp only [Fin.zero_eta, curl3_apply_zero, hcomp, cross_apply, Matrix.cons_val_zero]
    rw [partialDeriv3_mul 1 hf.differentiableAt (hgd 2).differentiableAt,
      partialDeriv3_mul 2 hf.differentiableAt (hgd 1).differentiableAt]
    simp only [grad3_apply] at hcg0 ⊢; rw [sub_eq_zero.mp hcg0]; ring
  · simp only [Fin.mk_one, curl3_apply_one, hcomp, cross_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv3_mul 2 hf.differentiableAt (hgd 0).differentiableAt,
      partialDeriv3_mul 0 hf.differentiableAt (hgd 2).differentiableAt]
    simp only [grad3_apply] at hcg1 ⊢; rw [sub_eq_zero.mp hcg1]; ring
  · simp only [Fin.reduceFinMk, curl3_apply_two, hcomp, cross_apply]; dsimp only [Matrix.cons_val]
    rw [partialDeriv3_mul 0 hf.differentiableAt (hgd 1).differentiableAt,
      partialDeriv3_mul 1 hf.differentiableAt (hgd 0).differentiableAt]
    simp only [grad3_apply] at hcg2 ⊢; rw [sub_eq_zero.mp hcg2]; ring

/-- Classical curl of a Whitney 1-form generator:
$\nabla \times \psi^1_{ij} = 2 (\nabla\lambda_i \times \nabla\lambda_j)$. -/
theorem curl3_whitneyGen1 {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {i j : ι}
    (hi : ContDiff ℝ 2 (lam i)) (hj : ContDiff ℝ 2 (lam j)) (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 (whitneyGen1 lam (fun a ↦ grad3 (lam a)) i j) x =
      (2 : ℝ) • (grad3 (lam i) x ⨯₃ grad3 (lam j) x) := by
  have hdi := hi.differentiable (by norm_num); have hdj := hj.differentiable (by norm_num)
  rw [whitneyGen1_def]
  change curl3 ((fun y ↦ lam i y • grad3 (lam j) y) - (fun y ↦ lam j y • grad3 (lam i) y)) x = _
  rw [congr_fun (curl3_sub (diffVec3_smul_fn hdi (diffVec3_grad3 hj))
    (diffVec3_smul_fn hdj (diffVec3_grad3 hi))) x, Pi.sub_apply,
    curl3_smul_grad3 hdi hj x, curl3_smul_grad3 hdj hi x]
  ext c; fin_cases c <;> simp [cross_apply] <;> ring

/-- Summing $\psi^2_{ijr}(x)$ over $r \in \iota$ yields $\nabla\lambda_i(x) \times
\nabla\lambda_j(x)$ when $\sum_r \lambda_r(x) = 1$ and $\sum_r \nabla\lambda_r(x) = 0$. -/
theorem sum_whitneyGen2_eq_cross [Fintype ι]
    {lam : ι → X → ℝ} {grad : ι → X → (Fin 3 → ℝ)} {x : X}
    (hlam : ∑ r : ι, lam r x = 1) (hgrad : ∑ r : ι, grad r x = 0) (i j : ι) :
    ∑ r : ι, whitneyGen2 lam grad i j r x = grad i x ⨯₃ grad j x := by
  simp_rw [whitneyGen2_def]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
    ← Finset.sum_smul, ← map_sum (crossProduct (grad j x)), ← LinearMap.sum_apply,
    ← map_sum crossProduct, hgrad, hlam, map_zero, map_zero, LinearMap.zero_apply, smul_zero,
    smul_zero, one_smul, add_zero, zero_add]

private lemma whitneySpace1_curl3_induction
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ} (hlam : ∀ a : ι, ContDiff ℝ 2 (lam a))
    {P : (EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) → Prop}
    (hgen : ∀ i j : ι, P (curl3 (whitneyGen1 lam (fun a ↦ grad3 (lam a)) i j)))
    (h0 : P 0) (hadd : ∀ {u v}, P u → P v → P (u + v))
    (hsmul : ∀ {u} (r : ℝ), P u → P (r • u))
    {w : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hw : w ∈ whitneySpace1 lam (fun a ↦ grad3 (lam a))) : P (curl3 w) := by
  have hdiff_all : ∀ a : ι, Differentiable ℝ (lam a) :=
    fun a ↦ (hlam a).differentiable (by norm_num)
  suffices hQ : ∀ u ∈ whitneySpace1 lam (fun a ↦ grad3 (lam a)), DiffVec3 u ∧ P (curl3 u) from
    (hQ w hw).2
  intro u hu; rw [whitneySpace1_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨i, j⟩, rfl⟩; dsimp only
    refine ⟨?_, hgen i j⟩
    rw [whitneyGen1_def]
    exact diffVec3_sub (diffVec3_smul_fn (hdiff_all i) (diffVec3_grad3 (hlam j)))
      (diffVec3_smul_fn (hdiff_all j) (diffVec3_grad3 (hlam i)))
  · refine ⟨fun _ ↦ differentiable_const 0, ?_⟩
    have hc0 : curl3 0 = 0 := by
      ext x c; fin_cases c <;> simp [curl3_apply_zero, curl3_apply_one, curl3_apply_two]
    rwa [hc0]
  · intro u v _ _ ihu ihv
    exact ⟨diffVec3_add ihu.1 ihv.1, by rw [curl3_add ihu.1 ihv.1]; exact hadd ihu.2 ihv.2⟩
  · intro r u _ ihu
    exact ⟨diffVec3_const_smul r ihu.1,
      by rw [curl3_const_smul r ihu.1]; exact hsmul r ihu.2⟩

/-- Discrete exterior derivative inclusion $d_1(\mathcal{W}_1) \subseteq \mathcal{W}_2$. -/
theorem curl3_mem_whitneySpace2 [Fintype ι]
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hlam : ∀ a : ι, ContDiff ℝ 2 (lam a)) (hsum : ∀ x, ∑ a : ι, lam a x = 1)
    {w : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hw : w ∈ whitneySpace1 lam (fun a ↦ grad3 (lam a))) :
    curl3 w ∈ whitneySpace2 lam (fun a ↦ grad3 (lam a)) := by
  have hz := hasZeroGradSum_grad3_of_sum_eq_one
    (fun a ↦ (hlam a).differentiable (by norm_num)) hsum
  rw [hasZeroGradSum_iff] at hz
  refine whitneySpace1_curl3_induction hlam (fun i j ↦ ?_) (Submodule.zero_mem _)
    (fun ha hb ↦ Submodule.add_mem _ ha hb) (fun r ha ↦ Submodule.smul_mem _ r ha) hw
  have hcurl_eq : curl3 (whitneyGen1 lam (fun a ↦ grad3 (lam a)) i j) =
      (2 : ℝ) • ∑ r : ι, whitneyGen2 lam (fun a ↦ grad3 (lam a)) i j r := by
    ext x c
    rw [curl3_whitneyGen1 (hlam i) (hlam j) x, ← sum_whitneyGen2_eq_cross (hsum x) (hz x trivial)]
    simp [Finset.sum_apply]
  rw [hcurl_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun r _ ↦ whitneyGen2_mem_whitneySpace2 _ _ i j r)

private lemma div3_add {u v : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) (hv : DiffVec3 v) : div3 (u + v) = div3 u + div3 v := by
  ext x; rw [Pi.add_apply, div3_apply, div3_apply, div3_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦
    partialDeriv3_add c (hu c).differentiableAt (hv c).differentiableAt

private lemma div3_const_smul (r : ℝ) {u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hu : DiffVec3 u) : div3 (r • u) = r • div3 u := by
  ext x; rw [Pi.smul_apply, smul_eq_mul, div3_apply, div3_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ partialDeriv3_const_mul c r (hu c).differentiableAt

private lemma div3_cross_grad3_eq_zero {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 3)) :
    div3 (fun y ↦ grad3 f y ⨯₃ grad3 g y) x = 0 := by
  have hdf (c : Fin 3) := differentiableAt_partialDeriv3_of_contDiffAt c (hf.contDiffAt (x := x))
  have hdg (c : Fin 3) := differentiableAt_partialDeriv3_of_contDiffAt c (hg.contDiffAt (x := x))
  have hcf := partialDeriv3_comm_of_contDiffAt (hf.contDiffAt (x := x))
  have hcg := partialDeriv3_comm_of_contDiffAt (hg.contDiffAt (x := x))
  have hmul (a b : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ partialDeriv3 a f y * partialDeriv3 b g y) x :=
    (hdf a).mul (hdg b)
  rw [div3_apply, Fin.sum_univ_three]
  have h0 : (fun y ↦ (grad3 f y ⨯₃ grad3 g y) 0) =
      fun y ↦ partialDeriv3 1 f y * partialDeriv3 2 g y -
        partialDeriv3 2 f y * partialDeriv3 1 g y := by ext y; simp [cross_apply, grad3_apply]
  have h1 : (fun y ↦ (grad3 f y ⨯₃ grad3 g y) 1) =
      fun y ↦ partialDeriv3 2 f y * partialDeriv3 0 g y -
        partialDeriv3 0 f y * partialDeriv3 2 g y := by ext y; simp [cross_apply, grad3_apply]
  have h2 : (fun y ↦ (grad3 f y ⨯₃ grad3 g y) 2) =
      fun y ↦ partialDeriv3 0 f y * partialDeriv3 1 g y -
        partialDeriv3 1 f y * partialDeriv3 0 g y := by ext y; simp [cross_apply, grad3_apply]
  rw [h0, h1, h2, partialDeriv3_sub 0 (hmul 1 2) (hmul 2 1),
    partialDeriv3_sub 1 (hmul 2 0) (hmul 0 2), partialDeriv3_sub 2 (hmul 0 1) (hmul 1 0),
    partialDeriv3_mul 0 (hdf 1) (hdg 2), partialDeriv3_mul 0 (hdf 2) (hdg 1),
    partialDeriv3_mul 1 (hdf 2) (hdg 0), partialDeriv3_mul 1 (hdf 0) (hdg 2),
    partialDeriv3_mul 2 (hdf 0) (hdg 1), partialDeriv3_mul 2 (hdf 1) (hdg 0),
    hcf 1 0, hcf 2 0, hcf 2 1, hcg 1 0, hcg 2 0, hcg 2 1]; ring

private lemma div3_smul_cross_grad3 {h f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : Differentiable ℝ h) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 3)) :
    div3 (fun y ↦ h y • (grad3 f y ⨯₃ grad3 g y)) x =
      grad3 h x ⬝ᵥ (grad3 f x ⨯₃ grad3 g x) := by
  have hcross := diffVec3_cross (diffVec3_grad3 hf) (diffVec3_grad3 hg)
  have hdiv0 := div3_cross_grad3_eq_zero hf hg x; rw [div3_apply] at hdiv0; rw [div3_apply]
  have hterm (c : Fin 3) :
      partialDeriv3 c (fun y ↦ (h y • (grad3 f y ⨯₃ grad3 g y)) c) x =
        h x * partialDeriv3 c (fun y ↦ (grad3 f y ⨯₃ grad3 g y) c) x +
          grad3 h x c * (grad3 f x ⨯₃ grad3 g x) c := by
    change partialDeriv3 c (fun y ↦ h y * (grad3 f y ⨯₃ grad3 g y) c) x = _
    rw [partialDeriv3_mul c hh.differentiableAt (hcross c).differentiableAt, grad3_apply]; ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiv0, mul_zero, zero_add]; rfl

/-- Discrete cochain exactness $d_2 \circ d_1 = 0$ on $\mathcal{W}_1$ under $C^2$ regularity:
$\nabla \cdot (\nabla \times \mathbf{w}) = 0$ for all $\mathbf{w} \in \mathcal{W}_1$. -/
theorem div3_curl3_eq_zero_on_whitneySpace1
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ} (hlam : ∀ a : ι, ContDiff ℝ 2 (lam a))
    {w : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hw : w ∈ whitneySpace1 lam (fun a ↦ grad3 (lam a))) : div3 (curl3 w) = 0 := by
  refine (whitneySpace1_curl3_induction (P := fun u ↦ DiffVec3 u ∧ div3 u = 0) hlam
    (fun i j ↦ ?_) ⟨fun _ ↦ differentiable_const 0, by ext x; simp [div3_apply]⟩
    (fun hu hv ↦ ⟨diffVec3_add hu.1 hv.1, by rw [div3_add hu.1 hv.1, hu.2, hv.2, add_zero]⟩)
    (fun r hu ↦ ⟨diffVec3_const_smul r hu.1,
      by rw [div3_const_smul r hu.1, hu.2, smul_zero]⟩) hw).2
  have hcurl_eq : curl3 (whitneyGen1 lam (fun a ↦ grad3 (lam a)) i j) =
      (2 : ℝ) • fun x ↦ grad3 (lam i) x ⨯₃ grad3 (lam j) x :=
    funext (curl3_whitneyGen1 (hlam i) (hlam j))
  have hcd := diffVec3_cross (diffVec3_grad3 (hlam i)) (diffVec3_grad3 (hlam j))
  rw [hcurl_eq]
  refine ⟨diffVec3_const_smul 2 hcd, ?_⟩
  rw [div3_const_smul 2 hcd]; ext x
  rw [Pi.smul_apply, Pi.zero_apply, div3_cross_grad3_eq_zero (hlam i) (hlam j) x, smul_zero]

/-- Classical divergence of a Whitney 2-form generator:
$\nabla \cdot \psi^2_{ijk} = 3 \, \nabla\lambda_i \cdot (\nabla\lambda_j \times \nabla\lambda_k)$.
-/
theorem div3_whitneyGen2 {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {i j k : ι}
    (hi : ContDiff ℝ 2 (lam i)) (hj : ContDiff ℝ 2 (lam j)) (hk : ContDiff ℝ 2 (lam k))
    (x : EuclideanSpace ℝ (Fin 3)) :
    div3 (whitneyGen2 lam (fun a ↦ grad3 (lam a)) i j k) x =
      3 * (grad3 (lam i) x ⬝ᵥ (grad3 (lam j) x ⨯₃ grad3 (lam k) x)) := by
  have hdi := hi.differentiable (by norm_num)
  have hdj := hj.differentiable (by norm_num)
  have hdk := hk.differentiable (by norm_num)
  have hd1 := diffVec3_smul_fn hdi (diffVec3_cross (diffVec3_grad3 hj) (diffVec3_grad3 hk))
  have hd2 := diffVec3_smul_fn hdj (diffVec3_cross (diffVec3_grad3 hk) (diffVec3_grad3 hi))
  have hd3 := diffVec3_smul_fn hdk (diffVec3_cross (diffVec3_grad3 hi) (diffVec3_grad3 hj))
  have hfun : whitneyGen2 lam (fun a ↦ grad3 (lam a)) i j k =
      (fun y ↦ lam i y • (grad3 (lam j) y ⨯₃ grad3 (lam k) y)) +
        (fun y ↦ lam j y • (grad3 (lam k) y ⨯₃ grad3 (lam i) y)) +
        (fun y ↦ lam k y • (grad3 (lam i) y ⨯₃ grad3 (lam j) y)) :=
    funext (whitneyGen2_def lam (fun a ↦ grad3 (lam a)) i j k)
  rw [hfun, congr_fun (div3_add (diffVec3_add hd1 hd2) hd3) x, Pi.add_apply,
    congr_fun (div3_add hd1 hd2) x, Pi.add_apply, div3_smul_cross_grad3 hdi hj hk x,
    div3_smul_cross_grad3 hdj hk hi x, div3_smul_cross_grad3 hdk hi hj x]
  simp only [scalarTriple_expand]; ring

/-- Summing $\psi^3_{rijk}(x)$ over $r \in \iota$ yields the scalar triple product
$\nabla\lambda_i(x) \cdot (\nabla\lambda_j(x) \times \nabla\lambda_k(x))$. -/
theorem sum_whitneyGen3_eq_scalarTriple [Fintype ι]
    {lam : ι → X → ℝ} {grad : ι → X → (Fin 3 → ℝ)} {x : X}
    (hlam : ∑ r : ι, lam r x = 1) (hgrad : ∑ r : ι, grad r x = 0) (i j k : ι) :
    ∑ r : ι, whitneyGen3 lam grad r i j k x = grad i x ⬝ᵥ (grad j x ⨯₃ grad k x) := by
  have hsum_dot (v : Fin 3 → ℝ) : ∑ r : ι, grad r x ⬝ᵥ v = 0 := by
    rw [← sum_dotProduct, hgrad, zero_dotProduct]
  simp_rw [whitneyGen3_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hlam, hsum_dot, mul_zero, one_mul, sub_zero, add_zero]

/-- Discrete exterior derivative inclusion $d_2(\mathcal{W}_2) \subseteq \mathcal{W}_3$. -/
theorem div3_mem_whitneySpace3 [Fintype ι]
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hlam : ∀ a : ι, ContDiff ℝ 2 (lam a)) (hsum : ∀ x, ∑ a : ι, lam a x = 1)
    {w : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    (hw : w ∈ whitneySpace2 lam (fun a ↦ grad3 (lam a))) :
    div3 w ∈ whitneySpace3 lam (fun a ↦ grad3 (lam a)) := by
  have hdiff_all : ∀ a : ι, Differentiable ℝ (lam a) :=
    fun a ↦ (hlam a).differentiable (by norm_num)
  have hz := hasZeroGradSum_grad3_of_sum_eq_one hdiff_all hsum; rw [hasZeroGradSum_iff] at hz
  suffices hP : ∀ u ∈ whitneySpace2 lam (fun a ↦ grad3 (lam a)),
      DiffVec3 u ∧ div3 u ∈ whitneySpace3 lam (fun a ↦ grad3 (lam a)) from (hP w hw).2
  intro u hu; rw [whitneySpace2_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨i, j, k⟩, rfl⟩; dsimp only
    have hdu : DiffVec3 (whitneyGen2 lam (fun a ↦ grad3 (lam a)) i j k) := by
      rw [funext (whitneyGen2_def lam (fun a ↦ grad3 (lam a)) i j k)]
      exact diffVec3_add
        (diffVec3_add
          (diffVec3_smul_fn (hdiff_all i)
            (diffVec3_cross (diffVec3_grad3 (hlam j)) (diffVec3_grad3 (hlam k))))
          (diffVec3_smul_fn (hdiff_all j)
            (diffVec3_cross (diffVec3_grad3 (hlam k)) (diffVec3_grad3 (hlam i)))))
        (diffVec3_smul_fn (hdiff_all k)
          (diffVec3_cross (diffVec3_grad3 (hlam i)) (diffVec3_grad3 (hlam j))))
    have hdiv_eq : div3 (whitneyGen2 lam (fun a ↦ grad3 (lam a)) i j k) =
        (3 : ℝ) • ∑ r : ι, whitneyGen3 lam (fun a ↦ grad3 (lam a)) r i j k := by
      ext x; rw [div3_whitneyGen2 (hlam i) (hlam j) (hlam k) x,
        ← sum_whitneyGen3_eq_scalarTriple (hsum x) (hz x trivial) i j k]
      simp [Finset.sum_apply]
    refine ⟨hdu, ?_⟩; rw [hdiv_eq]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun r _ ↦ whitneyGen3_mem_whitneySpace3 _ _ r i j k)
  · refine ⟨fun _ ↦ differentiable_const 0, ?_⟩
    have h0 : div3 0 = 0 := by ext x; simp [div3_apply]
    rw [h0]; exact Submodule.zero_mem _
  · intro u v _ _ ihu ihv
    exact ⟨diffVec3_add ihu.1 ihv.1,
      by rw [div3_add ihu.1 ihv.1]; exact Submodule.add_mem _ ihu.2 ihv.2⟩
  · intro r u _ ihu
    exact ⟨fun c ↦ (ihu.1 c).const_smul r,
      by rw [div3_const_smul r ihu.1]; exact Submodule.smul_mem _ r ihu.2⟩

end DiscreteExteriorCalculus

/-! ### 3. Antisymmetric Flux Exchange and Telescoping Conservation -/

section AntisymmetricFlux

variable {ι X V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Diagonal pairwise flux vanishes: $\Phi_{ii}(J) = 0$. -/
theorem pairwiseFlux_self (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (i : ι) :
    pairwiseFlux ip lam grad J i i = 0 := by
  rw [pairwiseFlux_apply, whitneyGen1_self_fun, map_zero, LinearMap.zero_apply]

/-- Pairwise discrete fluxes are antisymmetric: $\Phi_{ji}(J) = -\Phi_{ij}(J)$. -/
theorem pairwiseFlux_swap (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (i j : ι) :
    pairwiseFlux ip lam grad J j i = -pairwiseFlux ip lam grad J i j := by
  rw [pairwiseFlux_apply, pairwiseFlux_apply, whitneyGen1_swap_fun, map_neg, LinearMap.neg_apply]

/-- Discrete divergence decomposition $(\nabla\lambda_i, J) = \sum_j \Phi_{ji}(J)$ when
$\sum_j \lambda_j = 1$ and $\sum_j \nabla\lambda_j = 0$. -/
theorem inner_grad_eq_sum_pairwiseFlux [Fintype ι]
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ) {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : ∀ x : X, ∑ j : ι, lam j x = 1) (hgrad : ∀ x : X, ∑ j : ι, grad j x = 0)
    (J : X → V) (i : ι) : ip (grad i) J = ∑ j : ι, pairwiseFlux ip lam grad J j i := by
  have hgi : grad i = ∑ j : ι, whitneyGen1 lam grad j i :=
    funext fun x ↦ by rw [Finset.sum_apply, sum_whitneyGen1_right_eq_grad (hlam x) (hgrad x) i]
  have hsum : ip (∑ j : ι, whitneyGen1 lam grad j i) = ∑ j : ι, ip (whitneyGen1 lam grad j i) :=
    map_sum ip _ _
  rw [hgi, hsum, LinearMap.sum_apply]; simp_rw [pairwiseFlux_apply]

/-- Companion sign form $(\nabla\lambda_i, J) = -\sum_j \Phi_{ij}(J)$. -/
theorem inner_grad_eq_neg_sum_pairwiseFlux_left [Fintype ι]
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ) {lam : ι → X → ℝ} {grad : ι → X → V}
    (hlam : ∀ x : X, ∑ j : ι, lam j x = 1) (hgrad : ∀ x : X, ∑ j : ι, grad j x = 0)
    (J : X → V) (i : ι) : ip (grad i) J = -∑ j : ι, pairwiseFlux ip lam grad J i j := by
  rw [inner_grad_eq_sum_pairwiseFlux ip hlam hgrad J i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ pairwiseFlux_swap ip lam grad J i j

/-- Internal pairwise fluxes across any finite subset $S \subseteq \iota$ telescope to zero. -/
theorem sum_pairwiseFlux_finset_eq_zero (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, pairwiseFlux ip lam grad J i j = 0 := by
  have hswap : ∑ i ∈ S, ∑ j ∈ S, pairwiseFlux ip lam grad J i j =
      -∑ i ∈ S, ∑ j ∈ S, pairwiseFlux ip lam grad J i j := by
    calc
      ∑ i ∈ S, ∑ j ∈ S, pairwiseFlux ip lam grad J i j
        = ∑ j ∈ S, ∑ i ∈ S, pairwiseFlux ip lam grad J i j := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ S, -pairwiseFlux ip lam grad J j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            pairwiseFlux_swap ip lam grad J j i
      _ = -∑ j ∈ S, ∑ i ∈ S, pairwiseFlux ip lam grad J j i := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Global telescoping conservation: $\sum_i \sum_j \Phi_{ij}(J) = 0$. -/
theorem sum_pairwiseFlux_eq_zero [Fintype ι] (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) :
    ∑ i : ι, ∑ j : ι, pairwiseFlux ip lam grad J i j = 0 :=
  sum_pairwiseFlux_finset_eq_zero ip lam grad J Finset.univ

/-- Cluster conservation law: total net flux out of $S \subseteq \iota$ equals the boundary flux
across $S \times S^c$. -/
theorem sum_pairwiseFlux_cluster_conservation [Fintype ι] [DecidableEq ι]
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (S : Finset ι) :
    ∑ i ∈ S, ∑ j : ι, pairwiseFlux ip lam grad J i j =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, pairwiseFlux ip lam grad J i j := by
  have hsplit : ∀ i ∈ S, ∑ j : ι, pairwiseFlux ip lam grad J i j =
      (∑ j ∈ S, pairwiseFlux ip lam grad J i j) + ∑ j ∈ Sᶜ, pairwiseFlux ip lam grad J i j :=
    fun _ _ ↦ (Finset.sum_add_sum_compl S _).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    sum_pairwiseFlux_finset_eq_zero ip lam grad J S, zero_add]

end AntisymmetricFlux

/-! ### 4. Coarse-Grained Partition of Unity and Conforming Subspaces -/

section CoarseGrainedPOU

variable {κ ι X : Type*}

/-- Every strictly positive column-stochastic matrix is non-negative column-stochastic. -/
theorem IsPositiveColStochastic.isNonnegColStochastic [Fintype κ] {W : Matrix κ ι ℝ}
    (hW : IsPositiveColStochastic W) : IsNonnegColStochastic W := by
  rw [isPositiveColStochastic_iff] at hW; rw [isNonnegColStochastic_iff]
  exact ⟨fun i a ↦ le_of_lt (hW.1 i a), hW.2⟩

/-- Partitions of unity are closed under non-negative column-stochastic convex combinations. -/
theorem isPartitionOfUnityOn_coarseBasis0 [Fintype κ] [Fintype ι]
    {s : Set X} {lam : ι → X → ℝ} {W : Matrix κ ι ℝ}
    (hlam : IsPartitionOfUnityOn s lam) (hW : IsNonnegColStochastic W) :
    IsPartitionOfUnityOn s (coarseBasis0 W lam) := by
  rw [isPartitionOfUnityOn_iff] at hlam ⊢; rw [isNonnegColStochastic_iff] at hW
  refine ⟨fun i x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coarseBasis0_apply]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hW.1 i a) (hlam.1 a x hx)
  · simp_rw [coarseBasis0_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hW.2, one_mul]; exact hlam.2 x hx

/-- Coarse-grained partition-of-unity closure under strictly positive column-stochastic weights. -/
theorem isPartitionOfUnityOn_coarseBasis0_of_pos [Fintype κ] [Fintype ι]
    {s : Set X} {lam : ι → X → ℝ} {W : Matrix κ ι ℝ}
    (hlam : IsPartitionOfUnityOn s lam) (hW : IsPositiveColStochastic W) :
    IsPartitionOfUnityOn s (coarseBasis0 W lam) :=
  isPartitionOfUnityOn_coarseBasis0 hlam hW.isNonnegColStochastic

/-- Strictly positive column-stochastic weights turn any fine-scale partition of unity on $s$ into
a strictly positive coarse partition of unity on $s$. -/
theorem isStrictlyPositivePOUOn_coarseBasis0 [Fintype κ] [Fintype ι]
    {s : Set X} {lam : ι → X → ℝ} {W : Matrix κ ι ℝ}
    (hlam : IsPartitionOfUnityOn s lam) (hW : IsPositiveColStochastic W) :
    IsStrictlyPositivePOUOn s (coarseBasis0 W lam) := by
  have hpou := isPartitionOfUnityOn_coarseBasis0_of_pos hlam hW
  rw [isPartitionOfUnityOn_iff] at hlam hpou; rw [isPositiveColStochastic_iff] at hW
  rw [isStrictlyPositivePOUOn_iff]; refine ⟨fun i x hx ↦ ?_, hpou.2⟩; rw [coarseBasis0_apply]
  have hex : ∃ a : ι, 0 < lam a x := by
    by_contra hnot; push Not at hnot
    have hall0 : ∀ a : ι, lam a x = 0 := fun a ↦ le_antisymm (hnot a) (hlam.1 a x hx)
    have hsum0 : ∑ a : ι, lam a x = 0 := by simp [hall0]
    linarith [hlam.2 x hx]
  rcases hex with ⟨a₀, ha₀⟩
  exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (le_of_lt (hW.1 i a)) (hlam.1 a x hx))
    ⟨a₀, Finset.mem_univ a₀, mul_pos (hW.1 i a₀) ha₀⟩

/-- Column-unity weights preserve the zero-gradient-sum property. -/
theorem hasZeroGradSum_coarseGrad0 [Fintype κ] [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set X} {grad : ι → X → V} {W : Matrix κ ι ℝ}
    (hgrad : HasZeroGradSum s grad) (hW : ∀ a : ι, ∑ i : κ, W i a = 1) :
    HasZeroGradSum s (coarseGrad0 W grad) := by
  rw [hasZeroGradSum_iff] at hgrad ⊢; intro x hx
  simp_rw [coarseGrad0_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hW, one_smul]; exact hgrad x hx

/-- Function-level representation of `coarseBasis0` as a linear combination of fine 0-forms. -/
theorem coarseBasis0_eq_sum_smul [Fintype ι] (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (i : κ) :
    coarseBasis0 W lam i = ∑ a : ι, W i a • lam a := by
  ext x; simp [coarseBasis0_apply, Finset.sum_apply, smul_eq_mul]

/-- Differentiating the coarse 0-form basis commutes with the convex-combination weights $W$. -/
theorem grad3_coarseBasis0 [Fintype ι] (W : Matrix κ ι ℝ)
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ a : ι, Differentiable ℝ (lam a)) (i : κ) :
    grad3 (coarseBasis0 W lam i) = coarseGrad0 W (fun a ↦ grad3 (lam a)) i := by
  have heq : coarseBasis0 W lam i = expandW0 lam (fun a ↦ W i a) :=
    funext fun x ↦ by rw [coarseBasis0_apply, expandW0_apply]
  rw [heq, grad3_expandW0 hdiff]; ext x c; rw [expandGradW0_apply, coarseGrad0_apply]

/-- Pointwise form of `grad3_coarseBasis0`. -/
theorem grad3_coarseBasis0_apply [Fintype ι] (W : Matrix κ ι ℝ)
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hdiff : ∀ a : ι, Differentiable ℝ (lam a)) (i : κ) (x : EuclideanSpace ℝ (Fin 3)) :
    grad3 (coarseBasis0 W lam i) x = coarseGrad0 W (fun a ↦ grad3 (lam a)) i x :=
  congr_fun (grad3_coarseBasis0 W hdiff i) x

/-- Subspace inclusion $\mathcal{W}_0^{\mathrm{coarse}} \le \mathcal{W}_0^{\mathrm{fine}}$. -/
theorem whitneySpace0_coarseBasis0_le [Fintype ι] (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) :
    whitneySpace0 (coarseBasis0 W lam) ≤ whitneySpace0 lam := by
  rw [whitneySpace0_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
  rw [whitneyGen0_def, coarseBasis0_eq_sum_smul]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (whitneyGen0_mem_whitneySpace0 lam a)

/-- Kronecker expansion of coarse Whitney 1-form generators:
$\psi^{1,\mathrm{coarse}}_{pq} = \sum_{a, b} W_{pa} W_{qb} \psi^{1,\mathrm{fine}}_{ab}$. -/
theorem whitneyGen1_coarseBasis0 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → V) (p q : κ) (x : X) :
    whitneyGen1 (coarseBasis0 W lam) (coarseGrad0 W grad) p q x =
      ∑ a : ι, ∑ b : ι, (W p a * W q b) • whitneyGen1 lam grad a b x := by
  rw [whitneyGen1_apply, coarseBasis0_apply, coarseBasis0_apply, coarseGrad0_apply,
    coarseGrad0_apply]
  have h1 : (∑ a : ι, W p a * lam a x) • ∑ b : ι, W q b • grad b x =
      ∑ a : ι, ∑ b : ι, (W p a * W q b) • (lam a x • grad b x) := by
    rw [Finset.sum_smul]; simp_rw [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      congrArg (· • grad b x) (by ring)
  have h2 : (∑ b : ι, W q b * lam b x) • ∑ a : ι, W p a • grad a x =
      ∑ a : ι, ∑ b : ι, (W p a * W q b) • (lam b x • grad a x) := by
    rw [Finset.smul_sum]; simp_rw [Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      congrArg (· • grad a x) (by ring)
  rw [h1, h2]; simp_rw [← Finset.sum_sub_distrib, ← smul_sub, ← whitneyGen1_apply]

/-- Function-level Kronecker expansion of coarse Whitney 1-form generators. -/
theorem whitneyGen1_coarseBasis0_fun [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → V) (p q : κ) :
    whitneyGen1 (coarseBasis0 W lam) (coarseGrad0 W grad) p q =
      ∑ a : ι, ∑ b : ι, (W p a * W q b) • whitneyGen1 lam grad a b := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply]
  exact whitneyGen1_coarseBasis0 W lam grad p q x

/-- Subspace inclusion $\mathcal{W}_1^{\mathrm{coarse}} \le \mathcal{W}_1^{\mathrm{fine}}$. -/
theorem whitneySpace1_coarseBasis0_le [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → V) :
    whitneySpace1 (coarseBasis0 W lam) (coarseGrad0 W grad) ≤ whitneySpace1 lam grad := by
  rw [whitneySpace1_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨p, q⟩, rfl⟩; dsimp only
  rw [whitneyGen1_coarseBasis0_fun]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (whitneyGen1_mem_whitneySpace1 lam grad a b)

private lemma bililin_sum_apply {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [Fintype ι]
    (L : A →ₗ[ℝ] B →ₗ[ℝ] C) (f : ι → ℝ) (u : ι → A) (g : ι → ℝ) (v : ι → B) :
    L (∑ a : ι, f a • u a) (∑ b : ι, g b • v b) =
      ∑ a : ι, ∑ b : ι, (f a * g b) • L (u a) (v b) := by
  have hL : L (∑ a : ι, f a • u a) = ∑ a : ι, f a • L (u a) := by rw [map_sum]; simp_rw [map_smul]
  rw [hL, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.smul_apply, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, smul_smul]

/-- Three-fold Kronecker expansion of coarse Whitney 2-form generators. -/
theorem whitneyGen2_coarseBasis0 [Fintype ι]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (p q r : κ) (x : X) :
    whitneyGen2 (coarseBasis0 W lam) (coarseGrad0 W grad) p q r x =
      ∑ a : ι, ∑ b : ι, ∑ d : ι, (W p a * W q b * W r d) • whitneyGen2 lam grad a b d x := by
  have hcr (u v : κ) : coarseGrad0 W grad u x ⨯₃ coarseGrad0 W grad v x =
      ∑ b : ι, ∑ d : ι, (W u b * W v d) • (grad b x ⨯₃ grad d x) := by
    rw [coarseGrad0_apply, coarseGrad0_apply]
    exact bililin_sum_apply crossProduct (W u) (fun b ↦ grad b x) (W v) (fun d ↦ grad d x)
  have ht1 : coarseBasis0 W lam p x • (coarseGrad0 W grad q x ⨯₃ coarseGrad0 W grad r x) =
      ∑ a : ι, ∑ b : ι, ∑ d : ι,
        (W p a * W q b * W r d) • (lam a x • (grad b x ⨯₃ grad d x)) := by
    rw [coarseBasis0_apply, hcr q r, Finset.sum_smul]; simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul, ← smul_assoc, smul_eq_mul]; exact congrArg (· • _) (by ring)
  have ht2 : coarseBasis0 W lam q x • (coarseGrad0 W grad r x ⨯₃ coarseGrad0 W grad p x) =
      ∑ a : ι, ∑ b : ι, ∑ d : ι,
        (W p a * W q b * W r d) • (lam b x • (grad d x ⨯₃ grad a x)) := by
    rw [coarseBasis0_apply, hcr r p, Finset.sum_smul]; simp_rw [Finset.smul_sum]
    rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul, ← smul_assoc, smul_eq_mul]; exact congrArg (· • _) (by ring)
  have ht3 : coarseBasis0 W lam r x • (coarseGrad0 W grad p x ⨯₃ coarseGrad0 W grad q x) =
      ∑ a : ι, ∑ b : ι, ∑ d : ι,
        (W p a * W q b * W r d) • (lam d x • (grad a x ⨯₃ grad b x)) := by
    rw [coarseBasis0_apply, hcr p q, Finset.sum_smul]; simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul, ← smul_assoc, smul_eq_mul]; exact congrArg (· • _) (by ring)
  rw [whitneyGen2_def, ht1, ht2, ht3]
  simp_rw [← Finset.sum_add_distrib, ← smul_add, ← whitneyGen2_def]

/-- Subspace inclusion $\mathcal{W}_2^{\mathrm{coarse}} \le \mathcal{W}_2^{\mathrm{fine}}$. -/
theorem whitneySpace2_coarseBasis0_le [Fintype ι]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) :
    whitneySpace2 (coarseBasis0 W lam) (coarseGrad0 W grad) ≤ whitneySpace2 lam grad := by
  rw [whitneySpace2_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨p, q, r⟩, rfl⟩; dsimp only
  have hfun : whitneyGen2 (coarseBasis0 W lam) (coarseGrad0 W grad) p q r =
      ∑ a : ι, ∑ b : ι, ∑ d : ι, (W p a * W q b * W r d) • whitneyGen2 lam grad a b d := by
    ext x c; simpa [Finset.sum_apply, smul_eq_mul] using
      congr_fun (whitneyGen2_coarseBasis0 W lam grad p q r x) c
  rw [hfun]; exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (whitneyGen2_mem_whitneySpace2 _ _ a b d)

/-- Four-fold Kronecker expansion of coarse Whitney 3-form generators. -/
theorem whitneyGen3_coarseBasis0 [Fintype ι]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (p q r s : κ) (x : X) :
    whitneyGen3 (coarseBasis0 W lam) (coarseGrad0 W grad) p q r s x =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) * whitneyGen3 lam grad a b c d x := by
  have hcr (u v : κ) : coarseGrad0 W grad u x ⨯₃ coarseGrad0 W grad v x =
      ∑ c : ι, ∑ d : ι, (W u c * W v d) • (grad c x ⨯₃ grad d x) := by
    rw [coarseGrad0_apply, coarseGrad0_apply]
    exact bililin_sum_apply crossProduct (W u) (fun c ↦ grad c x) (W v) (fun d ↦ grad d x)
  have htr (u v w : κ) :
      coarseGrad0 W grad u x ⬝ᵥ (coarseGrad0 W grad v x ⨯₃ coarseGrad0 W grad w x) =
        ∑ b : ι, ∑ c : ι, ∑ d : ι,
          (W u b * W v c * W w d) * (grad b x ⬝ᵥ (grad c x ⨯₃ grad d x)) := by
    rw [coarseGrad0_apply, hcr v w, sum_dotProduct]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [dotProduct_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring
  have ht1 : coarseBasis0 W lam p x *
      (coarseGrad0 W grad q x ⬝ᵥ (coarseGrad0 W grad r x ⨯₃ coarseGrad0 W grad s x)) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) * (lam a x * (grad b x ⬝ᵥ (grad c x ⨯₃ grad d x))) := by
    rw [coarseBasis0_apply, htr q r s, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have ht2 : coarseBasis0 W lam q x *
      (coarseGrad0 W grad p x ⬝ᵥ (coarseGrad0 W grad r x ⨯₃ coarseGrad0 W grad s x)) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) * (lam b x * (grad a x ⬝ᵥ (grad c x ⨯₃ grad d x))) := by
    rw [coarseBasis0_apply, htr p r s, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have ht3 : coarseBasis0 W lam r x *
      (coarseGrad0 W grad p x ⬝ᵥ (coarseGrad0 W grad q x ⨯₃ coarseGrad0 W grad s x)) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) * (lam c x * (grad a x ⬝ᵥ (grad b x ⨯₃ grad d x))) := by
    rw [coarseBasis0_apply, htr p q s, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have ht4 : coarseBasis0 W lam s x *
      (coarseGrad0 W grad p x ⬝ᵥ (coarseGrad0 W grad q x ⨯₃ coarseGrad0 W grad r x)) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) * (lam d x * (grad a x ⬝ᵥ (grad b x ⨯₃ grad c x))) := by
    rw [coarseBasis0_apply, htr p q r, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [whitneyGen3_apply, ht1, ht2, ht3, ht4]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [whitneyGen3_apply]; ring

/-- Subspace inclusion $\mathcal{W}_3^{\mathrm{coarse}} \le \mathcal{W}_3^{\mathrm{fine}}$. -/
theorem whitneySpace3_coarseBasis0_le [Fintype ι]
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) :
    whitneySpace3 (coarseBasis0 W lam) (coarseGrad0 W grad) ≤ whitneySpace3 lam grad := by
  rw [whitneySpace3_def]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨p, q, r, s⟩, rfl⟩; dsimp only
  have hfun : whitneyGen3 (coarseBasis0 W lam) (coarseGrad0 W grad) p q r s =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (W p a * W q b * W r c * W s d) • whitneyGen3 lam grad a b c d := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact whitneyGen3_coarseBasis0 W lam grad p q r s x
  rw [hfun]; exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.sum_mem _ fun c _ ↦ Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (whitneyGen3_mem_whitneySpace3 lam grad a b c d)

end CoarseGrainedPOU

/-! ### 5. Non-Invasive Mass Matrix Coarsening -/

section MassMatrixCoarsening

variable {κ ι X : Type*}

/-- Entrywise expansion $(W \mathbf{M}_{P_1} W^\top)_{ij} = \sum_{a, b} W_{ia}
(\mathbf{M}_{P_1})_{ab} W_{jb}$. -/
theorem coarsenMass0_apply [Fintype ι] (W : Matrix κ ι ℝ) (MP1 : Matrix ι ι ℝ) (i j : κ) :
    coarsenMass0 W MP1 i j = ∑ a : ι, ∑ b : ι, W i a * MP1 a b * W j b := by
  rw [coarsenMass0_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Non-invasive 0-form mass matrix coarsening: $\mathbf{M}_0^{\mathrm{coarse}} =
W \mathbf{M}_{P_1} W^\top$. -/
theorem massMatrix0_coarseBasis0 [Fintype ι]
    (ip0 : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ) (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) :
    massMatrix0 ip0 (coarseBasis0 W lam) = coarsenMass0 W (massMatrix0 ip0 lam) := by
  ext i j
  rw [massMatrix0_apply, coarsenMass0_apply, coarseBasis0_eq_sum_smul, coarseBasis0_eq_sum_smul,
    bililin_sum_apply ip0 (W i) lam (W j) lam]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [smul_eq_mul, massMatrix0_apply]; ring

/-- Entrywise Kronecker expansion of the coarsened 1-form mass matrix. -/
theorem coarsenMass1_apply [Fintype ι] (W : Matrix κ ι ℝ)
    (MNed : Matrix (ι × ι) (ι × ι) ℝ) (e₁ e₂ : κ × κ) :
    coarsenMass1 W MNed e₁ e₂ =
      ∑ a : ι × ι, ∑ b : ι × ι,
        (W e₁.1 a.1 * W e₁.2 a.2) * MNed a b * (W e₂.1 b.1 * W e₂.2 b.2) := by
  rw [coarsenMass1_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Non-invasive 1-form mass matrix coarsening: $\mathbf{M}_1^{\mathrm{coarse}} =
(W \otimes W) \mathbf{M}_{\mathrm{Ned}} (W \otimes W)^\top$. -/
theorem massMatrix1_coarseBasis0 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ip1 : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (grad : ι → X → V) :
    massMatrix1 ip1
      (fun e : κ × κ ↦ whitneyGen1 (coarseBasis0 W lam) (coarseGrad0 W grad) e.1 e.2) =
      coarsenMass1 W (massMatrix1 ip1 (fun e : ι × ι ↦ whitneyGen1 lam grad e.1 e.2)) := by
  ext e₁ e₂; rw [massMatrix1_apply, coarsenMass1_apply]
  have hexp (e : κ × κ) : whitneyGen1 (coarseBasis0 W lam) (coarseGrad0 W grad) e.1 e.2 =
      ∑ a : ι × ι, (W e.1 a.1 * W e.2 a.2) • whitneyGen1 lam grad a.1 a.2 := by
    rw [whitneyGen1_coarseBasis0_fun, ← Fintype.sum_prod_type']
  rw [hexp e₁, hexp e₂,
    bililin_sum_apply ip1 (fun a : ι × ι ↦ W e₁.1 a.1 * W e₁.2 a.2)
      (fun a : ι × ι ↦ whitneyGen1 lam grad a.1 a.2)
      (fun b : ι × ι ↦ W e₂.1 b.1 * W e₂.2 b.2)
      (fun b : ι × ι ↦ whitneyGen1 lam grad b.1 b.2)]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [smul_eq_mul, massMatrix1_apply]; ring

end MassMatrixCoarsening

/-! ### 6. Block-Diagonal Dirichlet Boundary Condition Lift -/

section DirichletBoundaryLift

variable {κInt κBnd ιInt ιBnd X : Type*}

/-- Block-diagonal assembly preserves non-negative column stochasticity. -/
theorem isNonnegColStochastic_dirichletBlockMatrix [Fintype κInt] [Fintype κBnd]
    {WInt : Matrix κInt ιInt ℝ} {WBnd : Matrix κBnd ιBnd ℝ}
    (hInt : IsNonnegColStochastic WInt) (hBnd : IsNonnegColStochastic WBnd) :
    IsNonnegColStochastic (dirichletBlockMatrix WInt WBnd) := by
  rw [isNonnegColStochastic_iff] at hInt hBnd ⊢; rw [dirichletBlockMatrix_def]
  refine ⟨fun i a ↦ ?_, fun a ↦ ?_⟩
  · rcases i with i | j <;> rcases a with a | b <;> simp [hInt.1, hBnd.1]
  · rcases a with a | b <;> rw [Fintype.sum_sum_type] <;> simp [hInt.2, hBnd.2]

/-- Block-diagonal assembly preserves the partition-of-unity property on $s \subseteq X$. -/
theorem isPartitionOfUnityOn_dirichletBlockMatrix
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    {s : Set X} {lam : ιInt ⊕ ιBnd → X → ℝ}
    {WInt : Matrix κInt ιInt ℝ} {WBnd : Matrix κBnd ιBnd ℝ}
    (hlam : IsPartitionOfUnityOn s lam)
    (hInt : IsNonnegColStochastic WInt) (hBnd : IsNonnegColStochastic WBnd) :
    IsPartitionOfUnityOn s (coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam) :=
  isPartitionOfUnityOn_coarseBasis0 hlam (isNonnegColStochastic_dirichletBlockMatrix hInt hBnd)

/-- Interior rows of `dirichletBlockMatrix` depend exclusively on interior fine shape functions. -/
theorem coarseBasis0_dirichletBlockMatrix_inl [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    (lam : ιInt ⊕ ιBnd → X → ℝ) (i : κInt) (x : X) :
    coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam (Sum.inl i) x =
      coarseBasis0 WInt (fun a ↦ lam (Sum.inl a)) i x := by
  rw [coarseBasis0_apply, coarseBasis0_apply, dirichletBlockMatrix_def, Fintype.sum_sum_type]; simp

/-- Boundary rows of `dirichletBlockMatrix` depend exclusively on boundary fine shape functions. -/
theorem coarseBasis0_dirichletBlockMatrix_inr [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    (lam : ιInt ⊕ ιBnd → X → ℝ) (j : κBnd) (x : X) :
    coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam (Sum.inr j) x =
      coarseBasis0 WBnd (fun b ↦ lam (Sum.inr b)) j x := by
  rw [coarseBasis0_apply, coarseBasis0_apply, dirichletBlockMatrix_def, Fintype.sum_sum_type]; simp

/-- Additive interior-plus-boundary decomposition $u(x) = u_0(x) + u_D(x)$ of
`dirichletLiftField`. -/
theorem dirichletLiftField_eq_add
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    (lam : ιInt ⊕ ιBnd → X → ℝ) (u0 : κInt → ℝ) (uD : κBnd → ℝ) (x : X) :
    dirichletLiftField WInt WBnd lam u0 uD x =
      expandW0 (coarseBasis0 WInt (fun a ↦ lam (Sum.inl a))) u0 x +
        expandW0 (coarseBasis0 WBnd (fun b ↦ lam (Sum.inr b))) uD x := by
  rw [dirichletLiftField_apply, expandW0_apply, Fintype.sum_sum_type, expandW0_apply,
    expandW0_apply]; simp

/-- Every interior coarse basis function vanishes on $\Gamma_D$ when all interior fine nodal shape
functions vanish on $\Gamma_D$. -/
theorem coarseBasis0_interior_eq_zero_on_gammaD [Fintype ιInt]
    (WInt : Matrix κInt ιInt ℝ) {lam : ιInt ⊕ ιBnd → X → ℝ} {GammaD : Set X}
    (hGamma : ∀ a : ιInt, ∀ x ∈ GammaD, lam (Sum.inl a) x = 0)
    (i : κInt) {x : X} (hx : x ∈ GammaD) :
    coarseBasis0 WInt (fun a ↦ lam (Sum.inl a)) i x = 0 := by
  rw [coarseBasis0_apply]; exact Finset.sum_eq_zero fun a _ ↦ by rw [hGamma a x hx, mul_zero]

/-- Every interior block-diagonal coarse basis function $\psi^0_{\mathrm{inl}(i)}$ vanishes on
$\Gamma_D$. -/
theorem coarseBasis0_dirichletBlockMatrix_inl_eq_zero_on_gammaD [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    {lam : ιInt ⊕ ιBnd → X → ℝ} {GammaD : Set X}
    (hGamma : ∀ a : ιInt, ∀ x ∈ GammaD, lam (Sum.inl a) x = 0)
    (i : κInt) {x : X} (hx : x ∈ GammaD) :
    coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam (Sum.inl i) x = 0 := by
  rw [coarseBasis0_dirichletBlockMatrix_inl]
  exact coarseBasis0_interior_eq_zero_on_gammaD WInt hGamma i hx

/-- The homogeneous interior expansion $u_0(x)$ vanishes identically on $\Gamma_D$. -/
theorem expandW0_interior_eq_zero_on_gammaD [Fintype κInt] [Fintype ιInt]
    (WInt : Matrix κInt ιInt ℝ) {lam : ιInt ⊕ ιBnd → X → ℝ} {GammaD : Set X}
    (hGamma : ∀ a : ιInt, ∀ x ∈ GammaD, lam (Sum.inl a) x = 0)
    (u0 : κInt → ℝ) {x : X} (hx : x ∈ GammaD) :
    expandW0 (coarseBasis0 WInt (fun a ↦ lam (Sum.inl a))) u0 x = 0 := by
  rw [expandW0_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [coarseBasis0_interior_eq_zero_on_gammaD WInt hGamma i hx, mul_zero]

/-- Exact Dirichlet boundary trace: on $\Gamma_D$, `dirichletLiftField` coincides pointwise with
the boundary lift $u_D(x)$ independently of the interior degrees of freedom $\hat{u}_0$. -/
theorem dirichletLiftField_eq_boundary_on_gammaD
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    {lam : ιInt ⊕ ιBnd → X → ℝ} {GammaD : Set X}
    (hGamma : ∀ a : ιInt, ∀ x ∈ GammaD, lam (Sum.inl a) x = 0)
    (u0 : κInt → ℝ) (uD : κBnd → ℝ) {x : X} (hx : x ∈ GammaD) :
    dirichletLiftField WInt WBnd lam u0 uD x =
      expandW0 (coarseBasis0 WBnd (fun b ↦ lam (Sum.inr b))) uD x := by
  rw [dirichletLiftField_eq_add, expandW0_interior_eq_zero_on_gammaD WInt hGamma u0 hx, zero_add]

/-- Constant Dirichlet data reproduction on $\Gamma_D$: constant boundary coefficients
$\hat{u}_D \equiv c$ lift to the exact constant trace $c$ on $\Gamma_D$. -/
theorem dirichletLiftField_const_boundary_on_gammaD
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) {WBnd : Matrix κBnd ιBnd ℝ}
    {lam : ιInt ⊕ ιBnd → X → ℝ} {GammaD : Set X}
    (hGamma : ∀ a : ιInt, ∀ x ∈ GammaD, lam (Sum.inl a) x = 0)
    (hBndPOU : IsPartitionOfUnityOn GammaD (fun b ↦ lam (Sum.inr b)))
    (hWBnd : IsNonnegColStochastic WBnd)
    (u0 : κInt → ℝ) (c : ℝ) {x : X} (hx : x ∈ GammaD) :
    dirichletLiftField WInt WBnd lam u0 (fun _ ↦ c) x = c := by
  have hcBnd := isPartitionOfUnityOn_coarseBasis0 hBndPOU hWBnd
  rw [isPartitionOfUnityOn_iff] at hcBnd
  rw [dirichletLiftField_eq_boundary_on_gammaD WInt WBnd hGamma u0 (fun _ ↦ c) hx,
    expandW0_apply, ← Finset.mul_sum, hcBnd.2 x hx, mul_one]

end DirichletBoundaryLift

end Papers.arxiv_2508_06981

end
