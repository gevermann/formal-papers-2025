module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Konstantin Storozhuk,
"Disjointly almost trivial unbounded functionals", arXiv:2512.07227 (2025-12-08),
https://arxiv.org/abs/2512.07227. Original paper copyright (c) 2025 Konstantin Storozhuk,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Algebra.VectorLattice.Fragment
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Order.Filter.BoundedUltralimit
public import TauCeti.Analysis.Normed.Lp.Basic

import PaperLib.Topology.Connected.UltrafilterTree

/-!
# Ultrafilter Zero-Set Subspaces of `ℓ^p`

This module formalizes the ultrafilter zero-set subspace `V_F` of the real sequence space
`ℓ^p(α, ℝ)` (`lp (fun _ : α ↦ ℝ) p`) consisting of all elements whose zero set `{i : α | x i = 0}`
belongs to an ultrafilter `F : Ultrafilter α`, together with its lattice disjointness, density,
closedness, and codimension properties:

1. **The subspace `V_F`**: `lp.ultrafilterZeroSubmodule`, membership characterization via both zero
   sets (`lp.mem_ultrafilterZeroSubmodule_iff`) and supports
   (`lp.mem_ultrafilterZeroSubmodule_iff_support_notMem`), and order solidity
   (`lp.mem_ultrafilterZeroSubmodule_of_abs_le`).
2. **Disjointness**: equivalence between Riesz-space disjointness `VectorLattice.Disjoint x y` on
   `ℓ^p(α, ℝ)` and coordinatewise / support disjointness, showing that any disjoint pair has at
   least one member in `V_F` and any pairwise disjoint family has at most one element outside `V_F`.
3. **Free-ultrafilter density**: when `F` is free, `V_F` contains all finitely supported elements of
   `ℓ^p(α, ℝ)` and is therefore norm-dense whenever `1 ≤ p < ∞`.
4. **Principal-ultrafilter closedness and codimension one**: when `F` is not free, `F = pure n₀`
   for some `n₀ : α`, so `V_F` coincides with the kernel of coordinate evaluation at `n₀`, is closed
   for `1 ≤ p ≤ ∞`, and has quotient linearly equivalent to `ℝ` (codimension `1`).

## Main declarations

- `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule`,
  `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_def`,
  `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff`,
  `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff_support_notMem`,
  `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_of_abs_le`
- `Papers.arxiv_2512_07227.lp.disjoint_iff_forall_eq_zero`,
  `Papers.arxiv_2512_07227.lp.disjoint_iff_disjoint_support`,
  `Papers.arxiv_2512_07227.lp.disjoint_iff_zeroSet_union_eq_univ`
- `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_or_of_disjoint`,
  `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule`,
  `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule_of_support`,
  `Papers.arxiv_2512_07227.lp.subsingleton_notMem_ultrafilterZeroSubmodule_indexed`
- `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_of_finite_support`,
  `Papers.arxiv_2512_07227.lp.single_mem_ultrafilterZeroSubmodule`,
  `Papers.arxiv_2512_07227.lp.dense_ultrafilterZeroSubmodule`
- `Papers.arxiv_2512_07227.lp.exists_eq_pure_of_not_isFree`,
  `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_pure_eq_ker`,
  `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_pure_iff`,
  `Papers.arxiv_2512_07227.lp.isClosed_ultrafilterZeroSubmodule_of_not_isFree`,
  `Papers.arxiv_2512_07227.lp.quotientUltrafilterZeroSubmodulePureEquiv`,
  `Papers.arxiv_2512_07227.lp.quotientUltrafilterZeroSubmodulePureEquiv_apply_mk`,
  `Papers.arxiv_2512_07227.lp.quotientUltrafilterZeroSubmodulePureEquiv_symm_apply`,
  `Papers.arxiv_2512_07227.lp.rank_quotient_ultrafilterZeroSubmodule_of_not_isFree`,
  `Papers.arxiv_2512_07227.lp.finrank_quotient_ultrafilterZeroSubmodule_of_not_isFree`

## Source correspondence

- `main.tex` (`arXiv:2512.07227`, 2025-12-08):
  - Proof of Theorem 1 (definition of $V_{\mathcal{F}}$, subspace axioms, and exception-one
    disjointness): `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule`,
    `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff`,
    `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_iff_support_notMem`,
    `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_or_of_disjoint`,
    `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule`,
    `Papers.arxiv_2512_07227.lp.subsingleton_diff_ultrafilterZeroSubmodule_of_support`,
    `Papers.arxiv_2512_07227.lp.subsingleton_notMem_ultrafilterZeroSubmodule_indexed`.
  - Remark 1 (finite-support containment and density for $p < \infty$):
    `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_of_finite_support`,
    `Papers.arxiv_2512_07227.lp.single_mem_ultrafilterZeroSubmodule`,
    `Papers.arxiv_2512_07227.lp.dense_ultrafilterZeroSubmodule`.
  - Remark 3 (non-free ultrafilter case: principal kernel, closedness, codimension $1$):
    `Papers.arxiv_2512_07227.lp.exists_eq_pure_of_not_isFree`,
    `Papers.arxiv_2512_07227.lp.ultrafilterZeroSubmodule_pure_eq_ker`,
    `Papers.arxiv_2512_07227.lp.mem_ultrafilterZeroSubmodule_pure_iff`,
    `Papers.arxiv_2512_07227.lp.isClosed_ultrafilterZeroSubmodule_of_not_isFree`,
    `Papers.arxiv_2512_07227.lp.quotientUltrafilterZeroSubmodulePureEquiv`,
    `Papers.arxiv_2512_07227.lp.rank_quotient_ultrafilterZeroSubmodule_of_not_isFree`,
    `Papers.arxiv_2512_07227.lp.finrank_quotient_ultrafilterZeroSubmodule_of_not_isFree`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal lp

namespace Papers.arxiv_2512_07227

namespace lp

section Subspace

/-- The real vector subspace of `ℓ^p(α, ℝ)` consisting of sequences whose zero set `{i | x i = 0}`
belongs to the ultrafilter `F`. -/
def ultrafilterZeroSubmodule (α : Type*) (p : ℝ≥0∞) (F : Ultrafilter α) :
    Submodule ℝ ℓ^p(α, ℝ) where
  carrier := {x : ℓ^p(α, ℝ) | {i : α | x i = 0} ∈ (F : Filter α)}
  zero_mem' := by
    change {i : α | (0 : ℓ^p(α, ℝ)) i = 0} ∈ (F : Filter α)
    simp
  add_mem' {x y} hx hy := by
    refine Filter.mem_of_superset (Filter.inter_mem hx hy) ?_
    intro i ⟨(hxi : x i = 0), (hyi : y i = 0)⟩
    change x i + y i = 0
    rw [hxi, hyi, add_zero]
  smul_mem' c {x} hx := by
    refine Filter.mem_of_superset hx ?_
    intro i (hxi : x i = 0)
    change c * x i = 0
    rw [hxi, mul_zero]

/-- Definitional unfolding of `lp.ultrafilterZeroSubmodule`. -/
theorem ultrafilterZeroSubmodule_def (α : Type*) (p : ℝ≥0∞) (F : Ultrafilter α) :
    (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ)) =
      {x : ℓ^p(α, ℝ) | {i : α | x i = 0} ∈ (F : Filter α)} :=
  rfl

/-- An element `x : ℓ^p(α, ℝ)` lies in `ultrafilterZeroSubmodule α p F` if and only if its zero
set `{i : α | x i = 0}` belongs to `F`. -/
@[simp, grind =]
theorem mem_ultrafilterZeroSubmodule_iff {α : Type*} {p : ℝ≥0∞} {F : Ultrafilter α}
    {x : ℓ^p(α, ℝ)} :
    x ∈ ultrafilterZeroSubmodule α p F ↔ {i : α | x i = 0} ∈ (F : Filter α) :=
  Iff.rfl

/-- An element `x : ℓ^p(α, ℝ)` lies in `ultrafilterZeroSubmodule α p F` if and only if its
coordinate support `Function.support (x : α → ℝ)` does not belong to `F`. -/
theorem mem_ultrafilterZeroSubmodule_iff_support_notMem {α : Type*} {p : ℝ≥0∞} {F : Ultrafilter α}
    {x : ℓ^p(α, ℝ)} :
    x ∈ ultrafilterZeroSubmodule α p F ↔ Function.support (x : α → ℝ) ∉ (F : Filter α) := by
  have hcompl : {i : α | x i = 0} = (Function.support (x : α → ℝ))ᶜ := by
    ext i
    simp [Function.mem_support]
  rw [mem_ultrafilterZeroSubmodule_iff, hcompl]
  exact Ultrafilter.compl_mem_iff_notMem

/-- The subspace `ultrafilterZeroSubmodule α p F` is order-solid in `ℓ^p(α, ℝ)`: if `|y| ≤ |x|`
and `x ∈ ultrafilterZeroSubmodule α p F`, then `y ∈ ultrafilterZeroSubmodule α p F`. -/
theorem mem_ultrafilterZeroSubmodule_of_abs_le {α : Type*} {p : ℝ≥0∞} {F : Ultrafilter α}
    {x y : ℓ^p(α, ℝ)} (hxy : |y| ≤ |x|) (hx : x ∈ ultrafilterZeroSubmodule α p F) :
    y ∈ ultrafilterZeroSubmodule α p F := by
  rw [mem_ultrafilterZeroSubmodule_iff] at hx ⊢
  refine Filter.mem_of_superset hx fun i hxi ↦ ?_
  have hi : |y i| ≤ |x i| := by simpa only [lp.abs_apply] using hxy i
  rw [hxi, abs_zero] at hi
  exact abs_nonpos_iff.mp hi

end Subspace

section Disjointness

variable {α : Type*} {p : ℝ≥0∞}

/-- Vector-lattice disjointness in `ℓ^p(α, ℝ)` holds if and only if at every coordinate at least
one of the two elements vanishes. -/
theorem disjoint_iff_forall_eq_zero {x y : ℓ^p(α, ℝ)} :
    VectorLattice.Disjoint x y ↔ ∀ i : α, x i = 0 ∨ y i = 0 := by
  rw [VectorLattice.disjoint_iff, lp.ext_iff]
  constructor
  · intro h i
    have hi : min |x i| |y i| = 0 := by
      simpa only [lp.inf_apply, lp.abs_apply, lp.coeFn_zero, Pi.zero_apply] using congr_fun h i
    rcases min_choice |x i| |y i| with hmin | hmin
    · left; exact abs_eq_zero.mp (hmin.symm.trans hi)
    · right; exact abs_eq_zero.mp (hmin.symm.trans hi)
  · intro h
    ext i
    change (|x| ⊓ |y|) i = (0 : ℓ^p(α, ℝ)) i
    rw [lp.inf_apply, lp.abs_apply, lp.abs_apply, lp.coeFn_zero, Pi.zero_apply]
    rcases h i with hx | hy
    · simp [hx]
    · simp [hy]

/-- Vector-lattice disjointness in `ℓ^p(α, ℝ)` is equivalent to disjointness of coordinate
supports. -/
theorem disjoint_iff_disjoint_support {x y : ℓ^p(α, ℝ)} :
    VectorLattice.Disjoint x y ↔
      Disjoint (Function.support (x : α → ℝ)) (Function.support (y : α → ℝ)) := by
  rw [disjoint_iff_forall_eq_zero, Set.disjoint_left]
  refine ⟨fun h i hxi hyi ↦ ?_, fun h i ↦ ?_⟩
  · exact (h i).elim hxi hyi
  · by_contra hnot
    push Not at hnot
    exact h hnot.1 hnot.2

/-- Vector-lattice disjointness in `ℓ^p(α, ℝ)` holds if and only if the zero sets of `x` and `y`
cover `α`. -/
theorem disjoint_iff_zeroSet_union_eq_univ {x y : ℓ^p(α, ℝ)} :
    VectorLattice.Disjoint x y ↔ {i : α | x i = 0} ∪ {i : α | y i = 0} = Set.univ := by
  rw [disjoint_iff_forall_eq_zero, Set.eq_univ_iff_forall]
  rfl

/-- For any two disjoint elements of `ℓ^p(α, ℝ)`, at least one belongs to
`ultrafilterZeroSubmodule α p F`. -/
theorem mem_ultrafilterZeroSubmodule_or_of_disjoint {F : Ultrafilter α} {a b : ℓ^p(α, ℝ)}
    (hab : VectorLattice.Disjoint a b) :
    a ∈ ultrafilterZeroSubmodule α p F ∨ b ∈ ultrafilterZeroSubmodule α p F := by
  rcases F.mem_or_compl_mem {i : α | a i = 0} with ha | hac
  · exact Or.inl ((mem_ultrafilterZeroSubmodule_iff).mpr ha)
  · refine Or.inr ((mem_ultrafilterZeroSubmodule_iff).mpr ?_)
    refine Filter.mem_of_superset hac fun i hi ↦ ?_
    exact ((disjoint_iff_forall_eq_zero.mp hab) i).resolve_left hi

/-- For any pairwise disjoint subset `A ⊆ ℓ^p(α, ℝ)`, all elements of `A` except at most one
belong to `ultrafilterZeroSubmodule α p F`. -/
theorem subsingleton_diff_ultrafilterZeroSubmodule {F : Ultrafilter α} {A : Set ℓ^p(α, ℝ)}
    (hA : A.Pairwise VectorLattice.Disjoint) :
    (A \ (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ))).Subsingleton := by
  intro a ⟨haA, haV⟩ b ⟨hbA, hbV⟩
  by_contra hab
  exact (mem_ultrafilterZeroSubmodule_or_of_disjoint (hA haA hbA hab)).elim haV hbV

/-- Support-disjointness formulation: for any subset `A ⊆ ℓ^p(α, ℝ)` whose elements have pairwise
disjoint supports, all elements of `A` except at most one belong to
`ultrafilterZeroSubmodule α p F`. -/
theorem subsingleton_diff_ultrafilterZeroSubmodule_of_support {F : Ultrafilter α}
    {A : Set ℓ^p(α, ℝ)}
    (hA : A.Pairwise fun x y ↦
      Disjoint (Function.support (x : α → ℝ)) (Function.support (y : α → ℝ))) :
    (A \ (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ))).Subsingleton :=
  subsingleton_diff_ultrafilterZeroSubmodule
    (hA.imp fun _ _ h ↦ disjoint_iff_disjoint_support.mpr h)

/-- Indexed-family formulation: for any pairwise disjoint family `f : ι → ℓ^p(α, ℝ)`, at most one
index `i` satisfies `f i ∉ ultrafilterZeroSubmodule α p F`. -/
theorem subsingleton_notMem_ultrafilterZeroSubmodule_indexed {ι : Type*} {F : Ultrafilter α}
    {f : ι → ℓ^p(α, ℝ)} (hf : Pairwise fun i j ↦ VectorLattice.Disjoint (f i) (f j)) :
    {i : ι | f i ∉ ultrafilterZeroSubmodule α p F}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  exact (mem_ultrafilterZeroSubmodule_or_of_disjoint (hf hij)).elim hi hj

end Disjointness

section FreeDensity

variable {α : Type*} {p : ℝ≥0∞}

/-- When `F` is a free ultrafilter, every finitely supported element of `ℓ^p(α, ℝ)` belongs to
`ultrafilterZeroSubmodule α p F`. -/
theorem mem_ultrafilterZeroSubmodule_of_finite_support {F : Ultrafilter α} (hF : F.IsFree)
    {x : ℓ^p(α, ℝ)} (hx : (Function.support (x : α → ℝ)).Finite) :
    x ∈ ultrafilterZeroSubmodule α p F :=
  mem_ultrafilterZeroSubmodule_iff_support_notMem.mpr
    ((Ultrafilter.isFree_iff_notMem_of_finite F).mp hF _ hx)

/-- When `F` is a free ultrafilter, every single-coordinate vector `lp.single p i r` belongs to
`ultrafilterZeroSubmodule α p F`. -/
theorem single_mem_ultrafilterZeroSubmodule [DecidableEq α] {F : Ultrafilter α} (hF : F.IsFree)
    (i : α) (r : ℝ) : lp.single p i r ∈ ultrafilterZeroSubmodule α p F := by
  refine mem_ultrafilterZeroSubmodule_of_finite_support hF ?_
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  by_contra hji
  exact hj (lp.single_apply_ne (E := fun _ : α ↦ ℝ) p i r hji)

/-- When `F` is a free ultrafilter and `1 ≤ p < ∞`, the subspace `ultrafilterZeroSubmodule α p F`
is norm-dense in `ℓ^p(α, ℝ)`. -/
theorem dense_ultrafilterZeroSubmodule [Fact (1 ≤ p)] (hp : p ≠ ⊤) {F : Ultrafilter α}
    (hF : F.IsFree) :
    Dense (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ)) := by
  classical
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single hp x) (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (ultrafilterZeroSubmodule α p F).sum_mem
    fun i _ ↦ single_mem_ultrafilterZeroSubmodule hF i (x i)

end FreeDensity

section PrincipalCase

variable {α : Type*} {p : ℝ≥0∞}

/-- Every non-free ultrafilter `F : Ultrafilter α` is a principal ultrafilter `pure n₀` for some
`n₀ : α`. -/
theorem exists_eq_pure_of_not_isFree {F : Ultrafilter α} (hF : ¬ F.IsFree) :
    ∃ n₀ : α, F = pure n₀ := by
  have hmem : F ∈ Set.range (pure : α → Ultrafilter α) := by
    by_contra hnot
    exact hF ((Ultrafilter.isFree_iff_notMem_range_pure F).mpr hnot)
  obtain ⟨n₀, hn₀⟩ := hmem
  exact ⟨n₀, hn₀.symm⟩

/-- For a principal ultrafilter `pure n₀`, `ultrafilterZeroSubmodule α p (pure n₀)` equals the
kernel of coordinate evaluation at `n₀`. -/
theorem ultrafilterZeroSubmodule_pure_eq_ker (α : Type*) (p : ℝ≥0∞) (n₀ : α) :
    ultrafilterZeroSubmodule α p (pure n₀) =
      LinearMap.ker (lp.evalₗ (𝕜 := ℝ) (fun _ : α ↦ ℝ) p n₀) := by
  ext x
  simp [lp.evalₗ_apply]

/-- An element `x : ℓ^p(α, ℝ)` lies in `ultrafilterZeroSubmodule α p (pure n₀)` if and only if
`x n₀ = 0`. -/
theorem mem_ultrafilterZeroSubmodule_pure_iff {n₀ : α} {x : ℓ^p(α, ℝ)} :
    x ∈ ultrafilterZeroSubmodule α p (pure n₀) ↔ x n₀ = 0 := by
  simp

/-- When `1 ≤ p ≤ ∞` and `F` is not free, `ultrafilterZeroSubmodule α p F` is a closed subspace
of `ℓ^p(α, ℝ)`. -/
theorem isClosed_ultrafilterZeroSubmodule_of_not_isFree [Fact (1 ≤ p)] {F : Ultrafilter α}
    (hF : ¬ F.IsFree) :
    IsClosed (ultrafilterZeroSubmodule α p F : Set ℓ^p(α, ℝ)) := by
  obtain ⟨n₀, rfl⟩ := exists_eq_pure_of_not_isFree hF
  have hset : (ultrafilterZeroSubmodule α p (pure n₀) : Set ℓ^p(α, ℝ)) =
      lp.evalCLM ℝ (fun _ : α ↦ ℝ) p n₀ ⁻¹' {0} := by
    ext x
    simp [lp.evalCLM_apply]
  rw [hset]
  exact isClosed_singleton.preimage (lp.evalCLM ℝ (fun _ : α ↦ ℝ) p n₀).continuous

/-- For a principal ultrafilter `pure n₀`, the quotient `ℓ^p(α, ℝ) ⧸ V_{pure n₀}` is canonically
linearly equivalent to `ℝ` via coordinate evaluation at `n₀`. -/
noncomputable def quotientUltrafilterZeroSubmodulePureEquiv (α : Type*) (p : ℝ≥0∞) (n₀ : α) :
    (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p (pure n₀)) ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEq _ _ (ultrafilterZeroSubmodule_pure_eq_ker α p n₀)).trans
    (LinearMap.quotKerEquivOfSurjective (lp.evalₗ (𝕜 := ℝ) (fun _ : α ↦ ℝ) p n₀) fun r ↦ by
      classical
      exact ⟨lp.single p n₀ r, by simp⟩)

/-- Evaluating `quotientUltrafilterZeroSubmodulePureEquiv` on `Submodule.Quotient.mk x` yields
the `n₀`-th coordinate `x n₀`. -/
@[simp]
theorem quotientUltrafilterZeroSubmodulePureEquiv_apply_mk (α : Type*) (p : ℝ≥0∞) (n₀ : α)
    (x : ℓ^p(α, ℝ)) :
    quotientUltrafilterZeroSubmodulePureEquiv α p n₀ (Submodule.Quotient.mk x) = x n₀ :=
  rfl

/-- Applying the inverse of `quotientUltrafilterZeroSubmodulePureEquiv` to `r : ℝ` yields the
quotient class of `lp.single p n₀ r`. -/
@[simp]
theorem quotientUltrafilterZeroSubmodulePureEquiv_symm_apply (α : Type*) [DecidableEq α]
    (p : ℝ≥0∞) (n₀ : α) (r : ℝ) :
    (quotientUltrafilterZeroSubmodulePureEquiv α p n₀).symm r =
      Submodule.Quotient.mk (lp.single p n₀ r) := by
  apply (quotientUltrafilterZeroSubmodulePureEquiv α p n₀).injective
  simp

/-- When `F` is not free, the quotient `ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F` has
`ℝ`-rank `1`. -/
theorem rank_quotient_ultrafilterZeroSubmodule_of_not_isFree {F : Ultrafilter α} (hF : ¬ F.IsFree) :
    Module.rank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) = 1 := by
  obtain ⟨n₀, rfl⟩ := exists_eq_pure_of_not_isFree hF
  have h := (quotientUltrafilterZeroSubmodulePureEquiv α p n₀).lift_rank_eq
  simpa [Module.rank_self] using h

/-- When `F` is not free, the quotient `ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F` has
`ℝ`-finrank `1` (codimension `1`). -/
theorem finrank_quotient_ultrafilterZeroSubmodule_of_not_isFree {F : Ultrafilter α}
    (hF : ¬ F.IsFree) :
    Module.finrank ℝ (ℓ^p(α, ℝ) ⧸ ultrafilterZeroSubmodule α p F) = 1 := by
  obtain ⟨n₀, rfl⟩ := exists_eq_pure_of_not_isFree hF
  rw [(quotientUltrafilterZeroSubmodulePureEquiv α p n₀).finrank_eq, Module.finrank_self]

end PrincipalCase

end lp

end Papers.arxiv_2512_07227
