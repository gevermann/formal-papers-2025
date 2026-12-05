module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye-Chao Liu, Jannis Halbey, Sebastian
   Pokutta, Sébastien Designolle, "Unified Toolbox for Multipartite Entanglement Certification",
   arXiv:2507.17435 (v3), https://arxiv.org/abs/2507.17435, DOI:
   https://doi.org/10.1103/tfsh-lwdj. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2507_17435.FrankWolfeCriterion

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Corrective Frank-Wolfe: Lazified BPCG with Quadratic Correction and MNP Ratio Test

Active-set barycentric representations, local Frank-Wolfe and away vertices, local pairwise
descent and drop updates, quadratic correction over active-set affine hulls with the Minimum Norm
Point (MNP) ratio test, and the Lazified Blended Pairwise Conditional Gradients (BPCG) algorithm
with QC-MNP (`arXiv:2507.17435v3`, Appendix A), proved under standard Lean axioms.

## Main declarations

- **Active-set convex and affine combinations**: `IsActiveCombination`,
  `IsStrictActiveCombination`, `IsActiveCombination.mem_convexHull`,
  `IsStrictActiveCombination.of_filter_pos`, `IsAffineCombination`, and
  `mem_affineSpan_iff_exists_isAffineCombination`.
- **Local FW / away vertices and pairwise updates**: `IsLocalFWVertex`, `IsAwayVertex`,
  `localPairwiseGap`, `localPairwiseStep`, `isMinOn_localPairwiseStep`,
  `stateDistSq_localPairwiseStep_le`, `exists_isActiveCombination_pairwise_descent`, and
  `exists_isActiveCombination_pairwise_drop`.
- **Quadratic correction and MNP ratio test (QC-MNP)**:
  `isMinOn_affineSpan_iff_forall_erase_eq_zero`, `isMinOn_affineSpan_iff_linear_system`,
  `mem_convexHull_iff_nonneg_of_affineIndependent`, `existsUnique_affineMinimizer`,
  `mnpStepSize`, `mnpWeights`, `mnpActiveSet`, `isStrictActiveCombination_mnp`, and
  `stateDistSq_mnp_le`.
- **Algorithm 2 (`LazifiedBPCGStep` and `IsLazifiedBPCGSeq`)**:
  `LazifiedBPCGStep`, `IsLazifiedBPCGSeq`, `IsLazifiedBPCGSeq.invariants`,
  `IsLazifiedBPCGSeq.mem_kSeparableStates`, `IsLazifiedBPCGSeq.stateDistSq_succ_le`,
  `IsLazifiedBPCGSeq.antitone_stateDistSq`, `exists_isLazifiedBPCGSeq`, and
  `IsLazifiedBPCGSeq.isKEntangled_of_gap_step`.

## Source correspondence

Read against `LHPD25_v3.tex` (`arXiv:2507.17435v3`, Appendix A
`\label{app:fw}`):
- Lines 1054-1071 and 1112-1123: `IsActiveCombination`, `IsStrictActiveCombination`,
  `IsLocalFWVertex`, `IsAwayVertex`, `localPairwiseGap`, `localPairwiseStep`,
  `isMinOn_localPairwiseStep`, `exists_isActiveCombination_pairwise_descent`, and
  `exists_isActiveCombination_pairwise_drop`.
- Lines 1076-1092: `IsAffineCombination`, `isMinOn_affineSpan_iff_forall_erase_eq_zero`,
  `isMinOn_affineSpan_iff_linear_system`, `mem_convexHull_iff_nonneg_of_affineIndependent`,
  `existsUnique_affineMinimizer`, `mnpStepSize`, `mnpWeights`, `mnpActiveSet`,
  `isStrictActiveCombination_mnp`, and `stateDistSq_mnp_le`.
- Lines 1094-1142: `LazifiedBPCGStep`, `IsLazifiedBPCGSeq`,
  `IsLazifiedBPCGSeq.invariants`, `IsLazifiedBPCGSeq.stateDistSq_succ_le`,
  `exists_isLazifiedBPCGSeq`, and `IsLazifiedBPCGSeq.isKEntangled_of_gap_step`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_17435

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Active-set convex and affine combinations -/

section ActiveCombinations

variable {m : Type*}

/-- Nonnegative barycentric representation `x = ∑ u ∈ A, w u • u` of an iterate `x` over a
nonempty finite active set `A` with `∀ u ∈ A, 0 ≤ w u` and `∑ u ∈ A, w u = 1`. -/
def IsActiveCombination (A : Finset (Matrix m m ℂ)) (w : Matrix m m ℂ → ℝ)
    (x : Matrix m m ℂ) : Prop :=
  A.Nonempty ∧ (∀ u ∈ A, 0 ≤ w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u

/-- Definitional equation for `IsActiveCombination`. -/
theorem isActiveCombination_def (A : Finset (Matrix m m ℂ)) (w : Matrix m m ℂ → ℝ)
    (x : Matrix m m ℂ) :
    IsActiveCombination A w x =
      (A.Nonempty ∧ (∀ u ∈ A, 0 ≤ w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u) := by rfl

/-- Characterization of `IsActiveCombination`. -/
@[simp] theorem isActiveCombination_iff {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    {x : Matrix m m ℂ} :
    IsActiveCombination A w x ↔
      A.Nonempty ∧ (∀ u ∈ A, 0 ≤ w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u := by rfl

/-- Strictly positive barycentric representation `x = ∑ u ∈ A, w u • u` with `∀ u ∈ A, 0 < w u`
and `∑ u ∈ A, w u = 1`. -/
def IsStrictActiveCombination (A : Finset (Matrix m m ℂ)) (w : Matrix m m ℂ → ℝ)
    (x : Matrix m m ℂ) : Prop :=
  A.Nonempty ∧ (∀ u ∈ A, 0 < w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u

/-- Definitional equation for `IsStrictActiveCombination`. -/
theorem isStrictActiveCombination_def (A : Finset (Matrix m m ℂ)) (w : Matrix m m ℂ → ℝ)
    (x : Matrix m m ℂ) :
    IsStrictActiveCombination A w x =
      (A.Nonempty ∧ (∀ u ∈ A, 0 < w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u) := by rfl

/-- Characterization of `IsStrictActiveCombination`. -/
@[simp] theorem isStrictActiveCombination_iff {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    {x : Matrix m m ℂ} :
    IsStrictActiveCombination A w x ↔
      A.Nonempty ∧ (∀ u ∈ A, 0 < w u) ∧ (∑ u ∈ A, w u = 1) ∧ x = ∑ u ∈ A, w u • u := by rfl

/-- Every strict active combination is an active combination. -/
theorem IsStrictActiveCombination.isActiveCombination {A : Finset (Matrix m m ℂ)}
    {w : Matrix m m ℂ → ℝ} {x : Matrix m m ℂ} (h : IsStrictActiveCombination A w x) :
    IsActiveCombination A w x :=
  ⟨h.1, fun u hu ↦ (h.2.1 u hu).le, h.2.2.1, h.2.2.2⟩

/-- Singleton active-set representation `A = {x₀}` with unit weight. -/
theorem isStrictActiveCombination_singleton [DecidableEq (Matrix m m ℂ)] (x₀ : Matrix m m ℂ) :
    IsStrictActiveCombination {x₀} (fun u ↦ if u = x₀ then 1 else 0) x₀ := by
  refine ⟨Finset.singleton_nonempty x₀, ?_, by simp, by simp⟩
  intro u hu
  rw [Finset.mem_singleton.mp hu]; simp

/-- Singleton active-set representation as an `IsActiveCombination`. -/
theorem isActiveCombination_singleton [DecidableEq (Matrix m m ℂ)] (x₀ : Matrix m m ℂ) :
    IsActiveCombination {x₀} (fun u ↦ if u = x₀ then 1 else 0) x₀ :=
  (isStrictActiveCombination_singleton x₀).isActiveCombination

/-- Every active-set combination belongs to `convexHull ℝ (A : Set (Matrix m m ℂ))`. -/
theorem IsActiveCombination.mem_convexHull {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    {x : Matrix m m ℂ} (h : IsActiveCombination A w x) :
    x ∈ convexHull ℝ (A : Set (Matrix m m ℂ)) := by
  rw [h.2.2.2]
  exact (convex_convexHull ℝ (A : Set (Matrix m m ℂ))).sum_mem h.2.1 h.2.2.1
    fun u hu ↦ subset_convexHull ℝ (A : Set (Matrix m m ℂ)) hu

/-- Pruning zero-weight vertices from an `IsActiveCombination` yields an
`IsStrictActiveCombination` on `A.filter (fun u ↦ 0 < w u)`. -/
theorem IsStrictActiveCombination.of_filter_pos {A : Finset (Matrix m m ℂ)}
    {w : Matrix m m ℂ → ℝ} {x : Matrix m m ℂ} (h : IsActiveCombination A w x) :
    IsStrictActiveCombination (A.filter fun u ↦ 0 < w u) w x := by
  rcases h with ⟨-, hw_nn, hw_sum, rfl⟩
  have hsum_eq : ∑ u ∈ A.filter (fun u ↦ 0 < w u), w u = ∑ u ∈ A, w u := by
    refine Finset.sum_subset (Finset.filter_subset _ A) fun u hu hnot ↦ ?_
    simp only [Finset.mem_filter, hu, true_and, not_lt] at hnot
    exact le_antisymm hnot (hw_nn u hu)
  have hvec_eq : ∑ u ∈ A, w u • u = ∑ u ∈ A.filter (fun u ↦ 0 < w u), w u • u := by
    refine (Finset.sum_subset (Finset.filter_subset _ A) fun u hu hnot ↦ ?_).symm
    simp only [Finset.mem_filter, hu, true_and, not_lt] at hnot
    have hw0 : w u = 0 := le_antisymm hnot (hw_nn u hu)
    simp [hw0]
  have hsum1 : ∑ u ∈ A.filter (fun u ↦ 0 < w u), w u = 1 := hsum_eq.trans hw_sum
  have hne : (A.filter fun u ↦ 0 < w u).Nonempty :=
    Finset.nonempty_of_sum_ne_zero (hsum1.symm ▸ one_ne_zero)
  exact ⟨hne, fun u hu ↦ (Finset.mem_filter.mp hu).2, hsum1, hvec_eq⟩

/-- Affine barycentric combination `y = ∑ u ∈ A, μ u • u` with `∑ u ∈ A, μ u = 1` (allowing
negative weights). -/
def IsAffineCombination (A : Finset (Matrix m m ℂ)) (μ : Matrix m m ℂ → ℝ)
    (y : Matrix m m ℂ) : Prop :=
  (∑ u ∈ A, μ u = 1) ∧ y = ∑ u ∈ A, μ u • u

/-- Definitional equation for `IsAffineCombination`. -/
theorem isAffineCombination_def (A : Finset (Matrix m m ℂ)) (μ : Matrix m m ℂ → ℝ)
    (y : Matrix m m ℂ) :
    IsAffineCombination A μ y = ((∑ u ∈ A, μ u = 1) ∧ y = ∑ u ∈ A, μ u • u) := by rfl

/-- Characterization of `IsAffineCombination`. -/
@[simp] theorem isAffineCombination_iff {A : Finset (Matrix m m ℂ)} {μ : Matrix m m ℂ → ℝ}
    {y : Matrix m m ℂ} :
    IsAffineCombination A μ y ↔ (∑ u ∈ A, μ u = 1) ∧ y = ∑ u ∈ A, μ u • u := by rfl

/-- Every `IsActiveCombination` is an `IsAffineCombination`. -/
theorem IsActiveCombination.isAffineCombination {A : Finset (Matrix m m ℂ)}
    {w : Matrix m m ℂ → ℝ} {x : Matrix m m ℂ} (h : IsActiveCombination A w x) :
    IsAffineCombination A w x :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- Membership in `affineSpan ℝ (A : Set (Matrix m m ℂ))` is equivalent to the existence of
barycentric coordinates `μ` satisfying `IsAffineCombination A μ y`. -/
theorem mem_affineSpan_iff_exists_isAffineCombination {A : Finset (Matrix m m ℂ)}
    {y : Matrix m m ℂ} :
    y ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) ↔ ∃ μ, IsAffineCombination A μ y := by
  classical
  have hrange : Set.range ((↑) : A → Matrix m m ℂ) = (A : Set (Matrix m m ℂ)) := Subtype.range_coe
  rw [← hrange]
  refine ⟨fun hy ↦ ?_, fun ⟨μ, hsum, hy⟩ ↦ ?_⟩
  · obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hy
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    refine ⟨fun u ↦ if hu : u ∈ A then w ⟨u, hu⟩ else 0, ?_, ?_⟩
    · rw [← Finset.sum_attach A]
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hw1
      simp
    · rw [← Finset.sum_attach A]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp
  · let w : A → ℝ := fun u ↦ μ u.1
    have hw1 : ∑ u : A, w u = 1 := by
      simpa [w, Finset.univ_eq_attach] using (Finset.sum_attach A μ).trans hsum
    have hcomb : (Finset.univ : Finset A).affineCombination ℝ ((↑) : A → Matrix m m ℂ) w = y := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hy, ← Finset.sum_attach A]
      rfl
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw1 ((↑) : A → Matrix m m ℂ)

/-- Every `IsAffineCombination` lies in `affineSpan ℝ (A : Set _)`. -/
theorem IsAffineCombination.mem_affineSpan {A : Finset (Matrix m m ℂ)} {μ : Matrix m m ℂ → ℝ}
    {y : Matrix m m ℂ} (h : IsAffineCombination A μ y) :
    y ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) :=
  mem_affineSpan_iff_exists_isAffineCombination.mpr ⟨μ, h⟩

/-- Every `IsActiveCombination` lies in `affineSpan ℝ (A : Set _)`. -/
theorem IsActiveCombination.mem_affineSpan {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    {x : Matrix m m ℂ} (h : IsActiveCombination A w x) :
    x ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) :=
  h.isAffineCombination.mem_affineSpan

end ActiveCombinations

/-! ### 2. Local FW vertex, away vertex, and local pairwise descent / drop updates -/

section LocalPairwise

variable {m : Type*} [Fintype m]

/-- Local Frank-Wolfe vertex `s_t ∈ A` minimizing `v ↦ Re Tr((x - ρ)ᴴ v)` over `A`. -/
def IsLocalFWVertex (ρ x : Matrix m m ℂ) (A : Finset (Matrix m m ℂ))
    (s : Matrix m m ℂ) : Prop :=
  s ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * s).trace).re ≤ (((x - ρ)ᴴ * u).trace).re

/-- Definitional equation for `IsLocalFWVertex`. -/
theorem isLocalFWVertex_def (ρ x : Matrix m m ℂ) (A : Finset (Matrix m m ℂ))
    (s : Matrix m m ℂ) :
    IsLocalFWVertex ρ x A s =
      (s ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * s).trace).re ≤ (((x - ρ)ᴴ * u).trace).re) := by rfl

/-- Characterization of `IsLocalFWVertex`. -/
@[simp] theorem isLocalFWVertex_iff {ρ x : Matrix m m ℂ} {A : Finset (Matrix m m ℂ)}
    {s : Matrix m m ℂ} :
    IsLocalFWVertex ρ x A s ↔
      s ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * s).trace).re ≤ (((x - ρ)ᴴ * u).trace).re := by rfl

/-- Away vertex `a_t ∈ A` maximizing `v ↦ Re Tr((x - ρ)ᴴ v)` over `A`. -/
def IsAwayVertex (ρ x : Matrix m m ℂ) (A : Finset (Matrix m m ℂ))
    (a : Matrix m m ℂ) : Prop :=
  a ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * u).trace).re ≤ (((x - ρ)ᴴ * a).trace).re

/-- Definitional equation for `IsAwayVertex`. -/
theorem isAwayVertex_def (ρ x : Matrix m m ℂ) (A : Finset (Matrix m m ℂ))
    (a : Matrix m m ℂ) :
    IsAwayVertex ρ x A a =
      (a ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * u).trace).re ≤ (((x - ρ)ᴴ * a).trace).re) := by rfl

/-- Characterization of `IsAwayVertex`. -/
@[simp] theorem isAwayVertex_iff {ρ x : Matrix m m ℂ} {A : Finset (Matrix m m ℂ)}
    {a : Matrix m m ℂ} :
    IsAwayVertex ρ x A a ↔
      a ∈ A ∧ ∀ u ∈ A, (((x - ρ)ᴴ * u).trace).re ≤ (((x - ρ)ᴴ * a).trace).re := by rfl

/-- Every nonempty finite active set `A` admits a local Frank-Wolfe vertex. -/
theorem exists_isLocalFWVertex (ρ x : Matrix m m ℂ) {A : Finset (Matrix m m ℂ)}
    (hA : A.Nonempty) :
    ∃ s, IsLocalFWVertex ρ x A s :=
  Finset.exists_min_image A (fun u ↦ (((x - ρ)ᴴ * u).trace).re) hA

/-- Every nonempty finite active set `A` admits an away vertex. -/
theorem exists_isAwayVertex (ρ x : Matrix m m ℂ) {A : Finset (Matrix m m ℂ)}
    (hA : A.Nonempty) :
    ∃ a, IsAwayVertex ρ x A a :=
  Finset.exists_max_image A (fun u ↦ (((x - ρ)ᴴ * u).trace).re) hA

/-- Local pairwise gap `g_t^{LPW} = Re Tr((x_t - ρ)ᴴ (a_t - s_t))`. -/
def localPairwiseGap (ρ x a s : Matrix m m ℂ) : ℝ :=
  (((x - ρ)ᴴ * (a - s)).trace).re

/-- Definitional equation for `localPairwiseGap`. -/
theorem localPairwiseGap_def (ρ x a s : Matrix m m ℂ) :
    localPairwiseGap ρ x a s = (((x - ρ)ᴴ * (a - s)).trace).re := by rfl

/-- Real inner-product representation `localPairwiseGap ρ x a s = ⟪x - ρ, a - s⟫_ℝ`. -/
theorem localPairwiseGap_eq_inner (ρ x a s : Matrix m m ℂ) :
    localPairwiseGap ρ x a s = ⟪x - ρ, a - s⟫_ℝ := by
  rw [localPairwiseGap_def, frobenius_real_inner_eq_re_trace_conjTranspose_mul]

/-- `localPairwiseGap ρ x a a` vanishes. -/
@[simp] theorem localPairwiseGap_self (ρ x a : Matrix m m ℂ) :
    localPairwiseGap ρ x a a = 0 := by
  simp [localPairwiseGap_def]

/-- Nonnegativity of `localPairwiseGap ρ x a s` for an away vertex `a` and local FW vertex `s`. -/
theorem localPairwiseGap_nonneg {ρ x : Matrix m m ℂ} {A : Finset (Matrix m m ℂ)}
    {a s : Matrix m m ℂ} (ha : IsAwayVertex ρ x A a) (hs : IsLocalFWVertex ρ x A s) :
    0 ≤ localPairwiseGap ρ x a s := by
  have hle := ha.2 s hs.1
  simp only [localPairwiseGap_def, mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Closed-form exact line-search step size on `[0, γMax]` along the pairwise direction `a - s`. -/
def localPairwiseStep (ρ x : Matrix m m ℂ) (γMax : ℝ) (a s : Matrix m m ℂ) : ℝ :=
  min γMax (max 0 (localPairwiseGap ρ x a s / ‖a - s‖ ^ 2))

/-- Definitional equation for `localPairwiseStep`. -/
theorem localPairwiseStep_def (ρ x : Matrix m m ℂ) (γMax : ℝ) (a s : Matrix m m ℂ) :
    localPairwiseStep ρ x γMax a s =
      min γMax (max 0 (localPairwiseGap ρ x a s / ‖a - s‖ ^ 2)) := by rfl

/-- When `0 ≤ γMax`, `localPairwiseStep ρ x γMax a a = 0`. -/
theorem localPairwiseStep_self {ρ x : Matrix m m ℂ} {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (a : Matrix m m ℂ) :
    localPairwiseStep ρ x γMax a a = 0 := by
  simp [localPairwiseStep_def, min_eq_right hγMax]

/-- For `0 ≤ γMax`, `localPairwiseStep ρ x γMax a s ∈ Set.Icc 0 γMax`. -/
theorem localPairwiseStep_mem_Icc (ρ x : Matrix m m ℂ) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (a s : Matrix m m ℂ) :
    localPairwiseStep ρ x γMax a s ∈ Set.Icc 0 γMax := by
  rw [localPairwiseStep_def]
  exact ⟨le_min hγMax (le_max_left _ _), min_le_left _ _⟩

/-- Exact quadratic expansion of `stateDistSq ρ (x - γ • (a - s))`. -/
theorem stateDistSq_pairwise_eq (ρ x a s : Matrix m m ℂ) (γ : ℝ) :
    stateDistSq ρ (x - γ • (a - s)) =
      stateDistSq ρ x - γ * localPairwiseGap ρ x a s + (1 / 2 : ℝ) * ‖a - s‖ ^ 2 * γ ^ 2 := by
  have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ x (x - γ • (a - s))
  have hsub : x - (x - γ • (a - s)) = γ • (a - s) := by abel
  have hlhs : (((x - ρ)ᴴ * (x - (x - γ • (a - s)))).trace).re = γ * localPairwiseGap ρ x a s := by
    rw [hsub, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      localPairwiseGap_def]
  have hstep : stateDistSq x (x - γ • (a - s)) = (1 / 2 : ℝ) * ‖a - s‖ ^ 2 * γ ^ 2 := by
    rw [stateDistSq_def, hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  linarith

/-- Closed-form exact line search optimality of `localPairwiseStep` on `Set.Icc 0 γMax`. -/
theorem isMinOn_localPairwiseStep (ρ x : Matrix m m ℂ) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (a s : Matrix m m ℂ) :
    IsMinOn (fun γ : ℝ ↦ stateDistSq ρ (x - γ • (a - s))) (Set.Icc 0 γMax)
      (localPairwiseStep ρ x γMax a s) := by
  intro γ hγ
  simp only [Set.mem_ofPred_eq]
  by_cases has : a = s
  · subst has; simp
  · set d : ℝ := ‖a - s‖ ^ 2
    have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr has))
    set g : ℝ := localPairwiseGap ρ x a s
    set γStar : ℝ := localPairwiseStep ρ x γMax a s
    rw [stateDistSq_pairwise_eq ρ x a s γStar, stateDistSq_pairwise_eq ρ x a s γ]
    have hsq : (γStar - g / d) ^ 2 ≤ (γ - g / d) ^ 2 := by
      rcases hγ with ⟨hγ0, hγc⟩
      change (min γMax (max 0 (g / d)) - g / d) ^ 2 ≤ (γ - g / d) ^ 2
      by_cases hq0 : g / d ≤ 0
      · rw [max_eq_left hq0, min_eq_right hγMax]; nlinarith
      · push Not at hq0
        rw [max_eq_right hq0.le]
        by_cases hqc : g / d ≤ γMax
        · rw [min_eq_right hqc, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
        · push Not at hqc
          rw [min_eq_left hqc.le]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 2 : ℝ) * d by positivity)
    have hid1 : (1 / 2 : ℝ) * d * (γStar - g / d) ^ 2 =
        -γStar * g + (1 / 2 : ℝ) * d * γStar ^ 2 + g ^ 2 / (2 * d) := by
      field_simp [hd_pos.ne']; ring
    have hid2 : (1 / 2 : ℝ) * d * (γ - g / d) ^ 2 =
        -γ * g + (1 / 2 : ℝ) * d * γ ^ 2 + g ^ 2 / (2 * d) := by
      field_simp [hd_pos.ne']; ring
    rw [hid1, hid2] at hmul
    linarith

/-- Monotone objective decrease under `localPairwiseStep` for `0 ≤ γMax`. -/
theorem stateDistSq_localPairwiseStep_le (ρ x : Matrix m m ℂ) {γMax : ℝ} (hγMax : 0 ≤ γMax)
    (a s : Matrix m m ℂ) :
    stateDistSq ρ (x - localPairwiseStep ρ x γMax a s • (a - s)) ≤ stateDistSq ρ x := by
  have hmin := isMinOn_localPairwiseStep ρ x hγMax a s ⟨le_rfl, hγMax⟩
  simpa using hmin

omit [Fintype m] in
/-- Local pairwise **descent step** (`γ < w a`): preserves the active set `A` and
`IsActiveCombination`. -/
theorem exists_isActiveCombination_pairwise_descent {A : Finset (Matrix m m ℂ)}
    {w : Matrix m m ℂ → ℝ} {x a s : Matrix m m ℂ} {γ : ℝ}
    (hx : IsActiveCombination A w x) (ha : a ∈ A) (hs : s ∈ A)
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < w a) :
    ∃ w', IsActiveCombination A w' (x - γ • (a - s)) := by
  classical
  by_cases has : a = s
  · subst has; simp only [sub_self, smul_zero, sub_zero]; exact ⟨w, hx⟩
  · let w' : Matrix m m ℂ → ℝ :=
      fun u ↦ w u - (if u = a then γ else 0) + (if u = s then γ else 0)
    refine ⟨w', hx.1, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hua : u = a
      · subst hua; simp [w', has, hγ_lt.le]
      · by_cases hus : u = s
        · subst hus; simp only [w', Ne.symm has, ↓reduceIte, sub_zero]
          linarith [hx.2.1 u hu]
        · simp [w', hua, hus, hx.2.1 u hu]
    · simp only [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ha, hs,
        ↓reduceIte, hx.2.2.1]
      ring
    · have hsum_u : ∑ u ∈ A, w' u • u =
          (∑ u ∈ A, w u • u) - (∑ u ∈ A, (if u = a then γ else 0) • u) +
            ∑ u ∈ A, (if u = s then γ else 0) • u := by
        simp only [w', sub_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hite_a : ∑ u ∈ A, (if u = a then γ else 0) • u = γ • a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro u _ hua; simp [hua]
        · intro hnot; exact False.elim (hnot ha)
      have hite_s : ∑ u ∈ A, (if u = s then γ else 0) • u = γ • s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hus; simp [hus]
        · intro hnot; exact False.elim (hnot hs)
      rw [hsum_u, hite_a, hite_s, ← hx.2.2.2, smul_sub]
      abel

/-- Local pairwise **drop step** (`γ = w a` from `localPairwiseStep`): shrinks the active set to
`A.erase a` while preserving `IsActiveCombination` (hence `x' ∈ convexHull ℝ (A.erase a)`). -/
theorem exists_isActiveCombination_pairwise_drop {ρ : Matrix m m ℂ}
    {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ} {x a s : Matrix m m ℂ}
    (hx : IsActiveCombination A w x) (ha : a ∈ A) (hs : s ∈ A)
    (hdrop : localPairwiseStep ρ x (w a) a s = w a) :
    ∃ w', IsActiveCombination (A.erase a) w' (x - w a • (a - s)) := by
  by_cases has : a = s
  · subst has
    have hw0 : w a = 0 := by
      rw [← hdrop, localPairwiseStep_self (hx.2.1 a ha) a]
    have hsum_erase : ∑ u ∈ A.erase a, w u = 1 := by
      have h1 := Finset.add_sum_erase A w ha
      linarith [hx.2.2.1, hw0]
    have hne : (A.erase a).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (hsum_erase.symm ▸ one_ne_zero)
    refine ⟨w, hne, fun u hu ↦ hx.2.1 u (Finset.mem_of_mem_erase hu), hsum_erase, ?_⟩
    have hvec := Finset.add_sum_erase A (fun u ↦ w u • u) ha
    rw [hw0, zero_smul, zero_add] at hvec
    simp [hw0, hx.2.2.2, hvec]
  · have hs_erase : s ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm has, hs⟩
    let w' : Matrix m m ℂ → ℝ := fun u ↦ w u + if u = s then w a else 0
    refine ⟨w', ⟨s, hs_erase⟩, ?_, ?_, ?_⟩
    · intro u hu
      have huA := Finset.mem_of_mem_erase hu
      by_cases hus : u = s
      · subst hus; simp only [w', ↓reduceIte]; linarith [hx.2.1 u huA, hx.2.1 a ha]
      · simp [w', hus, hx.2.1 u huA]
    · simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', hs_erase, ↓reduceIte]
      have h1 := Finset.add_sum_erase A w ha
      linarith [hx.2.2.1]
    · have hsum_u : ∑ u ∈ A.erase a, w' u • u =
          (∑ u ∈ A.erase a, w u • u) + ∑ u ∈ A.erase a, (if u = s then w a else 0) • u := by
        simp only [w', add_smul, Finset.sum_add_distrib]
      have hite_s : ∑ u ∈ A.erase a, (if u = s then w a else 0) • u = w a • s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro u _ hus; simp [hus]
        · intro hnot; exact False.elim (hnot hs_erase)
      have hvec := Finset.add_sum_erase A (fun u ↦ w u • u) ha
      rw [hsum_u, hite_s, hx.2.2.2, ← hvec, smul_sub]
      abel

end LocalPairwise

/-! ### 3. Quadratic correction over affine hulls and MNP ratio test (QC-MNP) -/

section QCMNP

variable {m : Type*} [Fintype m]

private lemma IsAffineCombination.sub_mem_eq_sum_erase {A : Finset (Matrix m m ℂ)}
    {μ : Matrix m m ℂ → ℝ} {y w : Matrix m m ℂ} (hy : IsAffineCombination A μ y) (hw : w ∈ A) :
    y - w = ∑ v ∈ A.erase w, μ v • (v - w) := by
  have hyw : y - w = ∑ v ∈ A, μ v • (v - w) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy.1, one_smul, hy.2]
  rw [hyw, ← Finset.add_sum_erase A (fun v ↦ μ v • (v - w)) hw, sub_self, smul_zero, zero_add]

/-- First-order orthogonality characterization of minimizing `stateDistSq ρ` on
`affineSpan ℝ (A : Set _)`: for `IsAffineCombination A μ y` and fixed `w ∈ A`, `y` minimizes
`stateDistSq ρ` over `affineSpan ℝ (A : Set _)` iff `Re Tr((y - ρ)ᴴ (v - w)) = 0` for all
`v ∈ A.erase w`. -/
theorem isMinOn_affineSpan_iff_forall_erase_eq_zero (ρ : Matrix m m ℂ)
    {A : Finset (Matrix m m ℂ)} {μ : Matrix m m ℂ → ℝ} {y w : Matrix m m ℂ}
    (hy : IsAffineCombination A μ y) (hw : w ∈ A) :
    IsMinOn (stateDistSq ρ) (affineSpan ℝ (A : Set (Matrix m m ℂ))) y ↔
      ∀ v ∈ A.erase w, (((y - ρ)ᴴ * (v - w)).trace).re = 0 := by
  refine ⟨fun hmin v hv ↦ ?_, fun horth z hz ↦ ?_⟩
  · have hvA : v ∈ A := Finset.mem_of_mem_erase hv
    have hvw_ne : v ≠ w := (Finset.mem_erase.mp hv).1
    set p : ℝ := (((y - ρ)ᴴ * (v - w)).trace).re
    by_contra hp
    set d : ℝ := ‖v - w‖ ^ 2
    have hd_pos : 0 < d := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvw_ne))
    set t : ℝ := -p / d
    let ν : Matrix m m ℂ → ℝ :=
      fun u ↦ μ u + (if u = v then t else 0) - (if u = w then t else 0)
    have hν : IsAffineCombination A ν (y + t • (v - w)) := by
      refine ⟨?_, ?_⟩
      · simp only [ν, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', hvA, hw,
          ↓reduceIte, hy.1]
        ring
      · have hsum_u : ∑ u ∈ A, ν u • u =
            (∑ u ∈ A, μ u • u) + (∑ u ∈ A, (if u = v then t else 0) • u) -
              ∑ u ∈ A, (if u = w then t else 0) • u := by
          simp only [ν, add_smul, sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hite_v : ∑ u ∈ A, (if u = v then t else 0) • u = t • v := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro u _ huv; simp [huv]
          · intro hnot; exact False.elim (hnot hvA)
        have hite_w : ∑ u ∈ A, (if u = w then t else 0) • u = t • w := by
          rw [Finset.sum_eq_single w]
          · simp
          · intro u _ huw; simp [huw]
          · intro hnot; exact False.elim (hnot hw)
        rw [hsum_u, hite_v, hite_w, ← hy.2, smul_sub]
        abel
    have hle : stateDistSq ρ y ≤ stateDistSq ρ (y + t • (v - w)) := hmin hν.mem_affineSpan
    have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ y (y + t • (v - w))
    have hsub : y - (y + t • (v - w)) = (-t) • (v - w) := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    have hlhs : (((y - ρ)ᴴ * (y - (y + t • (v - w)))).trace).re = -t * p := by
      rw [hsub, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    have hstep : stateDistSq y (y + t • (v - w)) = (1 / 2 : ℝ) * d * t ^ 2 := by
      rw [stateDistSq_def, hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hval : t * p + (1 / 2 : ℝ) * d * t ^ 2 = -p ^ 2 / (2 * d) := by
      simp only [t]; field_simp [hd_pos.ne']; ring
    have hneg : -p ^ 2 / (2 * d) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hp)) (by positivity)
    linarith
  · simp only [Set.mem_ofPred_eq]
    obtain ⟨ν, hν⟩ := mem_affineSpan_iff_exists_isAffineCombination.mp hz
    have hyz : y - z = ∑ v ∈ A.erase w, (μ v - ν v) • (v - w) := by
      calc
        y - z = (y - w) - (z - w) := by abel
        _ = (∑ v ∈ A.erase w, μ v • (v - w)) - ∑ v ∈ A.erase w, ν v • (v - w) := by
          rw [hy.sub_mem_eq_sum_erase hw, hν.sub_mem_eq_sum_erase hw]
        _ = ∑ v ∈ A.erase w, (μ v - ν v) • (v - w) := by
          simp only [sub_smul, Finset.sum_sub_distrib]
    have horth_yz : (((y - ρ)ᴴ * (y - z)).trace).re = 0 := by
      rw [hyz, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
        horth v hv, mul_zero]
    have hpol := re_trace_conjTranspose_sub_mul_sub_eq_stateDistSq ρ y z
    linarith [stateDistSq_nonneg y z]

/-- Explicit barycentric linear-system form of the QC affine minimizer equations
`∑ u ∈ A, μ u * Re Tr((u - ρ)ᴴ (v - w)) = 0` for all `v ∈ A.erase w`. -/
theorem isMinOn_affineSpan_iff_linear_system (ρ : Matrix m m ℂ)
    {A : Finset (Matrix m m ℂ)} {μ : Matrix m m ℂ → ℝ} {y w : Matrix m m ℂ}
    (hy : IsAffineCombination A μ y) (hw : w ∈ A) :
    IsMinOn (stateDistSq ρ) (affineSpan ℝ (A : Set (Matrix m m ℂ))) y ↔
      ∀ v ∈ A.erase w, ∑ u ∈ A, μ u * (((u - ρ)ᴴ * (v - w)).trace).re = 0 := by
  rw [isMinOn_affineSpan_iff_forall_erase_eq_zero ρ hy hw]
  have hy_sub : y - ρ = ∑ u ∈ A, μ u • (u - ρ) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy.1, one_smul, hy.2]
  have hterm : ∀ v, (((y - ρ)ᴴ * (v - w)).trace).re =
      ∑ u ∈ A, μ u * (((u - ρ)ᴴ * (v - w)).trace).re := by
    intro v
    rw [hy_sub, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, starRingEnd_apply, star_trivial,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  simp_rw [hterm]

/-- An affine combination `y = ∑ u ∈ A, μ u • u` over an affinely independent active set `A` lies in
`convexHull ℝ (A : Set _)` if and only if all barycentric coordinates `μ u` (`u ∈ A`) are
nonnegative. -/
theorem mem_convexHull_iff_nonneg_of_affineIndependent {A : Finset (Matrix m m ℂ)}
    {μ : Matrix m m ℂ → ℝ} {y : Matrix m m ℂ}
    (hA_ind : AffineIndependent ℝ ((↑) : A → Matrix m m ℂ))
    (hy : IsAffineCombination A μ y) :
    y ∈ convexHull ℝ (A : Set (Matrix m m ℂ)) ↔ ∀ u ∈ A, 0 ≤ μ u := by
  refine ⟨fun hmem u hu ↦ ?_, fun hnn ↦ ?_⟩
  · rw [Finset.convexHull_eq] at hmem
    obtain ⟨w, hw_nn, hw_sum, hw_cm⟩ := hmem
    rw [Finset.centerMass_eq_of_sum_1 A id hw_sum] at hw_cm
    let μSub : A → ℝ := fun x ↦ μ x.1
    let wSub : A → ℝ := fun x ↦ w x.1
    have hμ1 : ∑ x : A, μSub x = 1 := by
      simpa [μSub, Finset.univ_eq_attach] using (Finset.sum_attach A μ).trans hy.1
    have hw1 : ∑ x : A, wSub x = 1 := by
      simpa [wSub, Finset.univ_eq_attach] using (Finset.sum_attach A w).trans hw_sum
    have heq_comb :
        (Finset.univ : Finset A).affineCombination ℝ ((↑) : A → Matrix m m ℂ) μSub =
          (Finset.univ : Finset A).affineCombination ℝ ((↑) : A → Matrix m m ℂ) wSub := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      have h1 : (∑ x : A, μSub x • (x : Matrix m m ℂ)) = y := by
        simpa [μSub, Finset.univ_eq_attach] using
          (Finset.sum_attach A fun z ↦ μ z • z).trans hy.2.symm
      have h2 : (∑ x : A, wSub x • (x : Matrix m m ℂ)) = y := by
        simpa [wSub, Finset.univ_eq_attach] using
          (Finset.sum_attach A fun z ↦ w z • z).trans hw_cm
      rw [h1, h2]
    have hfun_eq : μSub = wSub :=
      (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
        ((↑) : A → Matrix m m ℂ)).mp hA_ind μSub wSub hμ1 hw1 heq_comb
    have hu_eq : μ u = w u := congrFun hfun_eq ⟨u, hu⟩
    rw [hu_eq]
    exact hw_nn u hu
  · have hne : A.Nonempty := Finset.nonempty_of_sum_ne_zero (hy.1.symm ▸ one_ne_zero)
    exact IsActiveCombination.mem_convexHull ⟨hne, hnn, hy.1, hy.2⟩

/-- Existence and uniqueness of the quadratic-correction affine minimizer on
`affineSpan ℝ (A : Set _)` for any nonempty finite active set `A`. -/
theorem existsUnique_affineMinimizer (ρ : Matrix m m ℂ) {A : Finset (Matrix m m ℂ)}
    (hA : A.Nonempty) :
    ∃! y, y ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) ∧
      IsMinOn (stateDistSq ρ) (affineSpan ℝ (A : Set (Matrix m m ℂ))) y := by
  obtain ⟨x₀, hx₀A⟩ := hA
  have hx₀_aff : x₀ ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) :=
    mem_affineSpan ℝ (Finset.mem_coe.mpr hx₀A)
  set R : ℝ := ‖x₀ - ρ‖
  set K : Set (Matrix m m ℂ) :=
    (affineSpan ℝ (A : Set (Matrix m m ℂ)) : Set (Matrix m m ℂ)) ∩ Metric.closedBall ρ R
  have hproper : ProperSpace (Matrix m m ℂ) := FiniteDimensional.proper ℝ (Matrix m m ℂ)
  have hclosed_aff : IsClosed (affineSpan ℝ (A : Set (Matrix m m ℂ)) : Set (Matrix m m ℂ)) :=
    AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ (A : Set (Matrix m m ℂ)))
  have hcomp_K : IsCompact K := (isCompact_closedBall ρ R).inter_left hclosed_aff
  have hx₀_K : x₀ ∈ K := ⟨hx₀_aff, by simp [Metric.mem_closedBall, dist_eq_norm, R]⟩
  obtain ⟨y, ⟨hy_aff, -⟩, hy_minK⟩ :=
    hcomp_K.exists_isMinOn ⟨x₀, hx₀_K⟩
      (show ContinuousOn (stateDistSq ρ) K by
        rw [show stateDistSq ρ = fun z ↦ (1 / 2 : ℝ) * ‖ρ - z‖ ^ 2 from
          funext fun z ↦ stateDistSq_def ρ z]
        fun_prop)
  have hy_min : IsMinOn (stateDistSq ρ) (affineSpan ℝ (A : Set (Matrix m m ℂ))) y := by
    intro z hz
    simp only [Set.mem_ofPred_eq]
    by_cases hzB : z ∈ Metric.closedBall ρ R
    · exact hy_minK ⟨hz, hzB⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzB
      have hy_le_x₀ : stateDistSq ρ y ≤ stateDistSq ρ x₀ := hy_minK hx₀_K
      have hx₀_lt_z : stateDistSq ρ x₀ < stateDistSq ρ z := by
        rw [stateDistSq_def, stateDistSq_def, norm_sub_rev ρ x₀, norm_sub_rev ρ z]
        have hR_nn : 0 ≤ R := norm_nonneg _
        have hsq : R ^ 2 < ‖z - ρ‖ ^ 2 :=
          (sq_lt_sq₀ hR_nn (norm_nonneg _)).mpr hzB
        linarith
      exact hy_le_x₀.trans hx₀_lt_z.le
  refine ⟨y, ⟨hy_aff, hy_min⟩, ?_⟩
  rintro y' ⟨hy'_aff, hy'_min⟩
  by_contra hne
  have heq_f : stateDistSq ρ y' = stateDistSq ρ y :=
    le_antisymm (hy'_min hy_aff) (hy_min hy'_aff)
  set mid := AffineMap.lineMap y' y (1 / 2 : ℝ)
  have hmid_aff : mid ∈ affineSpan ℝ (A : Set (Matrix m m ℂ)) :=
    AffineMap.lineMap_mem (1 / 2 : ℝ) hy'_aff hy_aff
  have hmid_eq : mid = (1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • y := by
    dsimp [mid]; rw [AffineMap.lineMap_apply_module]; norm_num
  have hstrict : stateDistSq ρ mid <
      (1 / 2 : ℝ) • stateDistSq ρ y' + (1 / 2 : ℝ) • stateDistSq ρ y := by
    rw [hmid_eq]
    exact (strictConvexOn_stateDistSq ρ).2 (Set.mem_univ y') (Set.mem_univ y) hne
      (by norm_num) (by norm_num) (by norm_num)
  have hle_mid : stateDistSq ρ y ≤ stateDistSq ρ mid := hy_min hmid_aff
  simp only [smul_eq_mul, heq_f] at hstrict
  linarith

end QCMNP

section MNP

variable {m : Type*}

/-- Minimum Norm Point (MNP) line-segment ratio-test step size
`α* = min(1, min_{u ∈ A : μ u < 0} w u / (w u - μ u))` between current weights `w` and affine
weights `μ`. -/
def mnpStepSize (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) : ℝ :=
  (insert (1 : ℝ)
    ((A.filter fun u ↦ μ u < 0).image fun u ↦ w u / (w u - μ u))).min'
      (Finset.insert_nonempty _ _)

/-- Definitional equation for `mnpStepSize`. -/
theorem mnpStepSize_def (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) :
    mnpStepSize A w μ =
      (insert (1 : ℝ)
        ((A.filter fun u ↦ μ u < 0).image fun u ↦ w u / (w u - μ u))).min'
          (Finset.insert_nonempty _ _) := by rfl

/-- Updated barycentric weights `(1 - α) * w u + α * μ u` along the MNP segment. -/
def mnpWeights (w μ : Matrix m m ℂ → ℝ) (α : ℝ) : Matrix m m ℂ → ℝ :=
  fun u ↦ (1 - α) * w u + α * μ u

/-- Definitional equation for `mnpWeights`. -/
theorem mnpWeights_def (w μ : Matrix m m ℂ → ℝ) (α : ℝ) :
    mnpWeights w μ α = fun u ↦ (1 - α) * w u + α * μ u := by rfl

/-- Evaluation of `mnpWeights`. -/
@[simp] theorem mnpWeights_apply (w μ : Matrix m m ℂ → ℝ) (α : ℝ) (u : Matrix m m ℂ) :
    mnpWeights w μ α u = (1 - α) * w u + α * μ u := by rfl

/-- Pruned active set `{u ∈ A | 0 < mnpWeights w μ (mnpStepSize A w μ) u}` after an MNP step. -/
def mnpActiveSet (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) :
    Finset (Matrix m m ℂ) :=
  A.filter fun u ↦ 0 < mnpWeights w μ (mnpStepSize A w μ) u

/-- Definitional equation for `mnpActiveSet`. -/
theorem mnpActiveSet_def (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) :
    mnpActiveSet A w μ = A.filter fun u ↦ 0 < mnpWeights w μ (mnpStepSize A w μ) u := by rfl

/-- `mnpActiveSet A w μ` is always a subset of `A`. -/
theorem mnpActiveSet_subset (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) :
    mnpActiveSet A w μ ⊆ A :=
  Finset.filter_subset _ A

/-- `mnpStepSize A w μ ≤ 1`. -/
theorem mnpStepSize_le_one (A : Finset (Matrix m m ℂ)) (w μ : Matrix m m ℂ → ℝ) :
    mnpStepSize A w μ ≤ 1 := by
  rw [mnpStepSize_def]
  exact Finset.min'_le _ 1 (Finset.mem_insert_self 1 _)

/-- When `∀ u ∈ A, 0 ≤ w u`, `mnpStepSize A w μ ∈ Set.Icc 0 1`. -/
theorem mnpStepSize_mem_Icc {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    (hw : ∀ u ∈ A, 0 ≤ w u) (μ : Matrix m m ℂ → ℝ) :
    mnpStepSize A w μ ∈ Set.Icc 0 1 := by
  refine ⟨?_, mnpStepSize_le_one A w μ⟩
  rw [mnpStepSize_def]
  refine Finset.le_min' _ _ _ fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hr_img
  · exact zero_le_one
  · obtain ⟨u, hu_filt, rfl⟩ := Finset.mem_image.mp hr_img
    obtain ⟨huA, hμ_neg⟩ := Finset.mem_filter.mp hu_filt
    have hwu : 0 ≤ w u := hw u huA
    exact div_nonneg hwu (by linarith)

/-- When `∀ u ∈ A, 0 < w u`, `0 < mnpStepSize A w μ`. -/
theorem mnpStepSize_pos {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ}
    (hw : ∀ u ∈ A, 0 < w u) (μ : Matrix m m ℂ → ℝ) :
    0 < mnpStepSize A w μ := by
  rw [mnpStepSize_def]
  refine (Finset.lt_min'_iff _ _).mpr fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hr_img
  · exact zero_lt_one
  · obtain ⟨u, hu_filt, rfl⟩ := Finset.mem_image.mp hr_img
    obtain ⟨huA, hμ_neg⟩ := Finset.mem_filter.mp hu_filt
    have hwu : 0 < w u := hw u huA
    exact div_pos hwu (by linarith)

/-- When `∀ u ∈ A, 0 ≤ μ u`, the MNP ratio test takes a full step `mnpStepSize A w μ = 1`. -/
theorem mnpStepSize_eq_one_of_nonneg {A : Finset (Matrix m m ℂ)} (w : Matrix m m ℂ → ℝ)
    {μ : Matrix m m ℂ → ℝ} (hμ : ∀ u ∈ A, 0 ≤ μ u) :
    mnpStepSize A w μ = 1 := by
  refine le_antisymm (mnpStepSize_le_one A w μ) ?_
  rw [mnpStepSize_def]
  refine Finset.le_min' _ _ _ fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hr_img
  · exact le_rfl
  · obtain ⟨u, hu_filt, rfl⟩ := Finset.mem_image.mp hr_img
    obtain ⟨huA, hμ_neg⟩ := Finset.mem_filter.mp hu_filt
    exact False.elim ((hμ u huA).not_gt hμ_neg)

/-- Feasibility of the MNP ratio-test update: `x_next = (1 - α*) • x + α* • y` satisfies
`IsStrictActiveCombination (mnpActiveSet A w μ) (mnpWeights w μ α*) x_next` (hence belongs to
`convexHull ℝ (mnpActiveSet A w μ : Set _)`). -/
theorem isStrictActiveCombination_mnp {A : Finset (Matrix m m ℂ)}
    {w μ : Matrix m m ℂ → ℝ} {x y : Matrix m m ℂ}
    (hx : IsActiveCombination A w x) (hy : IsAffineCombination A μ y) :
    IsStrictActiveCombination (mnpActiveSet A w μ)
      (mnpWeights w μ (mnpStepSize A w μ))
      ((1 - mnpStepSize A w μ) • x + mnpStepSize A w μ • y) := by
  set αStar := mnpStepSize A w μ
  have hα_mem := mnpStepSize_mem_Icc hx.2.1 μ
  have hcomb : IsActiveCombination A (mnpWeights w μ αStar)
      ((1 - αStar) • x + αStar • y) := by
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · intro u huA
      simp only [mnpWeights_apply]
      by_cases hμ_neg : μ u < 0
      · have hmem_S : w u / (w u - μ u) ∈
            insert (1 : ℝ) ((A.filter fun v ↦ μ v < 0).image fun v ↦ w v / (w v - μ v)) :=
          Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huA, hμ_neg⟩))
        have hα_le : αStar ≤ w u / (w u - μ u) := Finset.min'_le _ _ hmem_S
        have hden : 0 < w u - μ u := by linarith [hx.2.1 u huA]
        have hmul : αStar * (w u - μ u) ≤ w u := (le_div_iff₀ hden).mp hα_le
        linarith
      · push Not at hμ_neg
        have h1mα : 0 ≤ 1 - αStar := sub_nonneg.mpr hα_mem.2
        have hα_nn : 0 ≤ αStar := hα_mem.1
        have hwu : 0 ≤ w u := hx.2.1 u huA
        positivity
    · simp only [mnpWeights_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.1, hy.1]
      ring
    · simp only [mnpWeights_apply, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← hx.2.2.2, ← hy.2]
  rw [mnpActiveSet_def]
  exact IsStrictActiveCombination.of_filter_pos hcomb

/-- Objective decrease of the MNP ratio-test update whenever `stateDistSq ρ y ≤ stateDistSq ρ x`
(which holds in particular when `y` is the affine minimizer on `affineSpan ℝ (A : Set _)`). -/
theorem stateDistSq_mnp_le [Fintype m] (ρ : Matrix m m ℂ) {A : Finset (Matrix m m ℂ)}
    {w μ : Matrix m m ℂ → ℝ} {x y : Matrix m m ℂ}
    (hx : IsActiveCombination A w x) (hy_le : stateDistSq ρ y ≤ stateDistSq ρ x) :
    stateDistSq ρ ((1 - mnpStepSize A w μ) • x + mnpStepSize A w μ • y) ≤
      stateDistSq ρ x := by
  have hα := mnpStepSize_mem_Icc hx.2.1 μ
  have hconv := (convexOn_stateDistSq ρ).2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at hconv
  nlinarith [hα.1, hα.2]

end MNP

/-! ### 4. Algorithm 2: Lazified BPCG with QC-MNP -/

section LazifiedBPCG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single iteration transition relation of Algorithm 2 (`Lazified BPCG with QC-MNP`, lines
1105-1138), covering all four algorithmic branches:
1. QC-MNP step (`Φ ≤ g_t^{LPW}` and `b = true`),
2. Local pairwise descent / drop step (`Φ ≤ g_t^{LPW}` and `b = false`),
3. Global Frank-Wolfe active-set expansion step (`g_t^{LPW} < Φ` and `Φ / 2 ≤ g_t^{FW}`),
4. Lazy gap-halving step (`g_t^{LPW} < Φ` and `g_t^{FW} < Φ / 2`). -/
def LazifiedBPCGStep (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ) (Φ : ℝ) (b : Bool)
    (x' : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A' : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w' : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ) (Φ' : ℝ) (b' : Bool) : Prop :=
  ∃ a s, IsAwayVertex ρ x A a ∧ IsLocalFWVertex ρ x A s ∧
    ((Φ ≤ localPairwiseGap ρ x a s ∧
        ((b = true ∧ Φ' = Φ ∧ b' = false ∧
            ∃ μ y, IsAffineCombination A μ y ∧
              IsMinOn (stateDistSq ρ)
                (affineSpan ℝ (A : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) :
                  Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) y ∧
              x' = (1 - mnpStepSize A w μ) • x + mnpStepSize A w μ • y ∧
              w' = mnpWeights w μ (mnpStepSize A w μ) ∧
              A' = mnpActiveSet A w μ) ∨
         (b = false ∧ Φ' = Φ ∧ b' = false ∧
            let γ := localPairwiseStep ρ x (w a) a s
            x' = x - γ • (a - s) ∧
            ((γ < w a ∧ A' = A ∧ IsActiveCombination A' w' x') ∨
             (γ = w a ∧ A' = A.erase a ∧ IsActiveCombination A' w' x'))))) ∨
     (localPairwiseGap ρ x a s < Φ ∧
        ∃ v ∈ kSeparablePureStates α k, IsSeparableLMO α k ρ x v ∧
          b' = @decide (v ∈ A) (Classical.propDecidable _) ∧
          ((Φ / 2 ≤ fwDualGapPair ρ x v ∧
              ∃ γ ∈ Set.Icc (0 : ℝ) 1,
                IsMinOn (fun η : ℝ ↦ stateDistSq ρ (x - η • (x - v))) (Set.Icc 0 1) γ ∧
                x' = x - γ • (x - v) ∧ Φ' = Φ ∧ A' = insert v A ∧
                IsActiveCombination A' w' x') ∨
           (fwDualGapPair ρ x v < Φ / 2 ∧
              x' = x ∧ Φ' = Φ / 2 ∧ A' = A ∧ w' = w))))

/-- Definitional equation for `LazifiedBPCGStep`. -/
theorem lazifiedBPCGStep_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ) (Φ : ℝ) (b : Bool)
    (x' : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A' : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w' : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ) (Φ' : ℝ) (b' : Bool) :
    LazifiedBPCGStep α k ρ x A w Φ b x' A' w' Φ' b' =
      (∃ a s, IsAwayVertex ρ x A a ∧ IsLocalFWVertex ρ x A s ∧
        ((Φ ≤ localPairwiseGap ρ x a s ∧
            ((b = true ∧ Φ' = Φ ∧ b' = false ∧
                ∃ μ y, IsAffineCombination A μ y ∧
                  IsMinOn (stateDistSq ρ)
                    (affineSpan ℝ (A : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) :
                      Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) y ∧
                  x' = (1 - mnpStepSize A w μ) • x + mnpStepSize A w μ • y ∧
                  w' = mnpWeights w μ (mnpStepSize A w μ) ∧
                  A' = mnpActiveSet A w μ) ∨
             (b = false ∧ Φ' = Φ ∧ b' = false ∧
                let γ := localPairwiseStep ρ x (w a) a s
                x' = x - γ • (a - s) ∧
                ((γ < w a ∧ A' = A ∧ IsActiveCombination A' w' x') ∨
                 (γ = w a ∧ A' = A.erase a ∧ IsActiveCombination A' w' x'))))) ∨
         (localPairwiseGap ρ x a s < Φ ∧
            ∃ v ∈ kSeparablePureStates α k, IsSeparableLMO α k ρ x v ∧
              b' = @decide (v ∈ A) (Classical.propDecidable _) ∧
              ((Φ / 2 ≤ fwDualGapPair ρ x v ∧
                  ∃ γ ∈ Set.Icc (0 : ℝ) 1,
                    IsMinOn (fun η : ℝ ↦ stateDistSq ρ (x - η • (x - v))) (Set.Icc 0 1) γ ∧
                    x' = x - γ • (x - v) ∧ Φ' = Φ ∧ A' = insert v A ∧
                    IsActiveCombination A' w' x') ∨
               (fwDualGapPair ρ x v < Φ / 2 ∧
                  x' = x ∧ Φ' = Φ / 2 ∧ A' = A ∧ w' = w))))) := by rfl

/-- Multi-step trajectory of Algorithm 2 (`Lazified BPCG with QC-MNP`, lines 1100-1141)
initialized at `x 0 ∈ kSeparablePureStates α k`, `A 0 = {x 0}`, `Φ 0 = fwDualGap α k ρ (x 0) / 2`,
and `b 0 = false`. -/
def IsLazifiedBPCGSeq (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ)
    (Φ : ℕ → ℝ) (b : ℕ → Bool) : Prop :=
  x 0 ∈ kSeparablePureStates α k ∧
    A 0 = {x 0} ∧
    IsActiveCombination (A 0) (w 0) (x 0) ∧
    Φ 0 = fwDualGap α k ρ (x 0) / 2 ∧
    b 0 = false ∧
    ∀ t : ℕ, LazifiedBPCGStep α k ρ (x t) (A t) (w t) (Φ t) (b t)
      (x (t + 1)) (A (t + 1)) (w (t + 1)) (Φ (t + 1)) (b (t + 1))

/-- Definitional equation for `IsLazifiedBPCGSeq`. -/
theorem isLazifiedBPCGSeq_def (α : ι → Type*) [∀ i, Fintype (α i)] (k : ℕ)
    (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ)
    (A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
    (w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ)
    (Φ : ℕ → ℝ) (b : ℕ → Bool) :
    IsLazifiedBPCGSeq α k ρ x A w Φ b =
      (x 0 ∈ kSeparablePureStates α k ∧
        A 0 = {x 0} ∧
        IsActiveCombination (A 0) (w 0) (x 0) ∧
        Φ 0 = fwDualGap α k ρ (x 0) / 2 ∧
        b 0 = false ∧
        ∀ t : ℕ, LazifiedBPCGStep α k ρ (x t) (A t) (w t) (Φ t) (b t)
          (x (t + 1)) (A (t + 1)) (w (t + 1)) (Φ (t + 1)) (b (t + 1))) := by rfl

/-- Single-step preservation of active-set purity, convex-combination feasibility, `0 ≤ Φ`, and
monotone objective decrease across `LazifiedBPCGStep`. -/
theorem LazifiedBPCGStep.preserve {α : ι → Type*} [∀ i, Fintype (α i)] {k : ℕ}
    {ρ x x' : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A A' : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w w' : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ} {Φ Φ' : ℝ} {b b' : Bool}
    (hx : IsActiveCombination A w x)
    (hA_pure : (A : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) ⊆ kSeparablePureStates α k)
    (hΦ : 0 ≤ Φ)
    (hstep : LazifiedBPCGStep α k ρ x A w Φ b x' A' w' Φ' b') :
    IsActiveCombination A' w' x' ∧
      (A' : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) ⊆ kSeparablePureStates α k ∧
      0 ≤ Φ' ∧
      stateDistSq ρ x' ≤ stateDistSq ρ x := by
  classical
  obtain ⟨a, s, ha, hs, hbranch⟩ := hstep
  rcases hbranch with ⟨_, hqc_or_pw⟩ | ⟨_, v, hv_pure, _, _, hfw_or_gap⟩
  · rcases hqc_or_pw with ⟨_, rfl, _, μ, y, hy_aff, hy_min, rfl, rfl, rfl⟩ |
      ⟨_, rfl, _, hx'_eq, hdesc_or_drop⟩
    · have hstrict := isStrictActiveCombination_mnp hx hy_aff
      have hy_le : stateDistSq ρ y ≤ stateDistSq ρ x := hy_min hx.mem_affineSpan
      refine ⟨hstrict.isActiveCombination, ?_, hΦ, stateDistSq_mnp_le ρ hx hy_le⟩
      exact (Finset.coe_subset.mpr (mnpActiveSet_subset A w μ)).trans hA_pure
    · have hwa : 0 ≤ w a := hx.2.1 a ha.1
      have hdec : stateDistSq ρ x' ≤ stateDistSq ρ x := by
        rw [hx'_eq]; exact stateDistSq_localPairwiseStep_le ρ x hwa a s
      rcases hdesc_or_drop with ⟨_, rfl, hx'⟩ | ⟨_, rfl, hx'⟩
      · exact ⟨hx', hA_pure, hΦ, hdec⟩
      · refine ⟨hx', ?_, hΦ, hdec⟩
        exact (Finset.coe_subset.mpr (Finset.erase_subset a A)).trans hA_pure
  · rcases hfw_or_gap with ⟨_, γ, _, hγ_min, rfl, rfl, rfl, hx'⟩ |
      ⟨_, rfl, rfl, rfl, rfl⟩
    · have hdec : stateDistSq ρ (x - γ • (x - v)) ≤ stateDistSq ρ x := by
        simpa using hγ_min ⟨le_rfl, zero_le_one⟩
      have hA'_pure : ((insert v A : Finset _) : Set _) ⊆ kSeparablePureStates α k := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hv_pure, hA_pure⟩
      exact ⟨hx', hA'_pure, hΦ, hdec⟩
    · exact ⟨hx, hA_pure, by positivity, le_rfl⟩

/-- Complete trajectory invariants of Algorithm 2 (`IsLazifiedBPCGSeq`): active-set vertices remain
in `kSeparablePureStates α k`, `IsActiveCombination (A t) (w t) (x t)` holds, and `0 ≤ Φ t`. -/
theorem IsLazifiedBPCGSeq.invariants {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) (t : ℕ) :
    IsActiveCombination (A t) (w t) (x t) ∧
      (A t : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) ⊆ kSeparablePureStates α k ∧
      0 ≤ Φ t := by
  obtain ⟨hx0_pure, hA0, hw0, hΦ0, -, hsteps⟩ := hseq
  obtain ⟨y₀⟩ := (isDensityMatrix_of_mem_kSeparablePureStates hx0_pure).nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨y₀ i⟩
  induction t with
  | zero =>
    refine ⟨hw0, ?_, ?_⟩
    · rw [hA0, Finset.coe_singleton, Set.singleton_subset_iff]
      exact hx0_pure
    · rw [hΦ0]
      have hnn := fwDualGap_nonneg_of_mem hk ρ
        (kSeparablePureStates_subset_kSeparableStates α k hx0_pure)
      linarith
  | succ t ih =>
    have hp := (hsteps t).preserve ih.1 ih.2.1 ih.2.2
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Convex-hull feasibility `x t ∈ convexHull ℝ (A t : Set _)` along `IsLazifiedBPCGSeq`. -/
theorem IsLazifiedBPCGSeq.mem_convexHull_activeSet {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) (t : ℕ) :
    x t ∈ convexHull ℝ (A t : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) :=
  (hseq.invariants hk t).1.mem_convexHull

/-- Separable-state feasibility `x t ∈ kSeparableStates α k` along `IsLazifiedBPCGSeq`. -/
theorem IsLazifiedBPCGSeq.mem_kSeparableStates {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) (t : ℕ) :
    x t ∈ kSeparableStates α k := by
  rw [mem_kSeparableStates_iff]
  exact convexHull_mono (hseq.invariants hk t).2.1 (hseq.mem_convexHull_activeSet hk t)

/-- Monotone single-step objective decrease `stateDistSq ρ (x (t + 1)) ≤ stateDistSq ρ (x t)`
along `IsLazifiedBPCGSeq`. -/
theorem IsLazifiedBPCGSeq.stateDistSq_succ_le {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) (t : ℕ) :
    stateDistSq ρ (x (t + 1)) ≤ stateDistSq ρ (x t) := by
  have hinv := hseq.invariants hk t
  exact ((hseq.2.2.2.2.2 t).preserve hinv.1 hinv.2.1 hinv.2.2).2.2.2

/-- Antitonicity of `t ↦ stateDistSq ρ (x t)` along `IsLazifiedBPCGSeq`. -/
theorem IsLazifiedBPCGSeq.antitone_stateDistSq {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) :
    Antitone (fun t ↦ stateDistSq ρ (x t)) :=
  antitone_nat_of_succ_le (hseq.stateDistSq_succ_le hk)

private lemma exists_isActiveCombination_insert_fw {m : Type*} [DecidableEq (Matrix m m ℂ)]
    {A : Finset (Matrix m m ℂ)} {w : Matrix m m ℂ → ℝ} {x v : Matrix m m ℂ} {γ : ℝ}
    (hx : IsActiveCombination A w x) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w', IsActiveCombination (insert v A) w' (x - γ • (x - v)) := by
  classical
  let w' : Matrix m m ℂ → ℝ :=
    fun u ↦ (if u ∈ A then (1 - γ) * w u else 0) + (if u = v then γ else 0)
  have h1mγ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  refine ⟨w', Finset.insert_nonempty v A, ?_, ?_, ?_⟩
  · intro u _
    simp only [w']
    have h1 : 0 ≤ if u ∈ A then (1 - γ) * w u else 0 := by
      split_ifs with huA
      · exact mul_nonneg h1mγ (hx.2.1 u huA)
      · exact le_rfl
    have h2 : 0 ≤ if u = v then γ else 0 := by
      split_ifs
      · exact hγ.1
      · exact le_rfl
    linarith
  · have hsum1 : ∑ u ∈ insert v A, (if u ∈ A then (1 - γ) * w u else 0) = 1 - γ := by
      have hsub : ∑ u ∈ A, (if u ∈ A then (1 - γ) * w u else 0) =
          ∑ u ∈ insert v A, (if u ∈ A then (1 - γ) * w u else 0) := by
        refine Finset.sum_subset (Finset.subset_insert v A) fun u _ huA ↦ by simp [huA]
      rw [← hsub]
      calc
        ∑ u ∈ A, (if u ∈ A then (1 - γ) * w u else 0) = ∑ u ∈ A, (1 - γ) * w u :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hu]
        _ = (1 - γ) * ∑ u ∈ A, w u := (Finset.mul_sum _ _ _).symm
        _ = 1 - γ := by rw [hx.2.2.1, mul_one]
    have hsum2 : ∑ u ∈ insert v A, (if u = v then γ else 0) = γ := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot (Finset.mem_insert_self v A))]
    simp only [w', Finset.sum_add_distrib, hsum1, hsum2, sub_add_cancel]
  · have hvec1 : ∑ u ∈ insert v A, (if u ∈ A then (1 - γ) * w u else 0) • u = (1 - γ) • x := by
      have hsub : ∑ u ∈ A, (if u ∈ A then (1 - γ) * w u else 0) • u =
          ∑ u ∈ insert v A, (if u ∈ A then (1 - γ) * w u else 0) • u := by
        refine Finset.sum_subset (Finset.subset_insert v A) fun u _ huA ↦ by simp [huA]
      rw [← hsub]
      calc
        ∑ u ∈ A, (if u ∈ A then (1 - γ) * w u else 0) • u = ∑ u ∈ A, ((1 - γ) * w u) • u :=
          Finset.sum_congr rfl fun u hu ↦ by simp [hu]
        _ = (1 - γ) • ∑ u ∈ A, w u • u := by simp only [mul_smul, Finset.smul_sum]
        _ = (1 - γ) • x := by rw [hx.2.2.2]
    have hvec2 : ∑ u ∈ insert v A, (if u = v then γ else 0) • u = γ • v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv]
      · intro hnot; exact False.elim (hnot (Finset.mem_insert_self v A))
    simp only [w', add_smul, Finset.sum_add_distrib, hvec1, hvec2]
    rw [sub_smul, one_smul, smul_sub]
    abel

/-- Every valid intermediate state `(x, A, w, Φ, b)` admits a valid successor under
`LazifiedBPCGStep`. -/
theorem exists_lazifiedBPCGStep (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {x : Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ} (hx : IsActiveCombination A w x)
    (Φ : ℝ) (b : Bool) :
    ∃ x' A' w' Φ' b', LazifiedBPCGStep α k ρ x A w Φ b x' A' w' Φ' b' := by
  classical
  obtain ⟨a, ha⟩ := exists_isAwayVertex ρ x hx.1
  obtain ⟨s, hs⟩ := exists_isLocalFWVertex ρ x hx.1
  by_cases hlpw : Φ ≤ localPairwiseGap ρ x a s
  · cases b with
    | true =>
      obtain ⟨y, ⟨hy_aff, hy_min⟩, -⟩ := existsUnique_affineMinimizer ρ hx.1
      obtain ⟨μ, hμ⟩ := mem_affineSpan_iff_exists_isAffineCombination.mp hy_aff
      refine ⟨(1 - mnpStepSize A w μ) • x + mnpStepSize A w μ • y,
        mnpActiveSet A w μ, mnpWeights w μ (mnpStepSize A w μ), Φ, false,
        a, s, ha, hs, Or.inl ⟨hlpw, Or.inl ⟨rfl, rfl, rfl, μ, y, hμ, hy_min, rfl, rfl, rfl⟩⟩⟩
    | false =>
      set γ := localPairwiseStep ρ x (w a) a s
      have hγ_mem := localPairwiseStep_mem_Icc ρ x (hx.2.1 a ha.1) a s
      rcases hγ_mem.2.lt_or_eq with hγ_lt | hγ_eq
      · obtain ⟨w', hw'⟩ := exists_isActiveCombination_pairwise_descent hx ha.1 hs.1 hγ_mem.1 hγ_lt
        exact ⟨x - γ • (a - s), A, w', Φ, false,
          a, s, ha, hs, Or.inl ⟨hlpw, Or.inr ⟨rfl, rfl, rfl, rfl, Or.inl ⟨hγ_lt, rfl, hw'⟩⟩⟩⟩
      · obtain ⟨w', hw'⟩ := exists_isActiveCombination_pairwise_drop hx ha.1 hs.1 hγ_eq
        refine ⟨x - γ • (a - s), A.erase a, w', Φ, false,
          a, s, ha, hs, Or.inl ⟨hlpw, Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr ⟨hγ_eq, rfl, ?_⟩⟩⟩⟩
        rw [show γ = w a from hγ_eq]; exact hw'
  · push Not at hlpw
    obtain ⟨v, hv_pure, hv_lmo⟩ := exists_pure_isSeparableLMO α hk ρ x
    by_cases hfw : Φ / 2 ≤ fwDualGapPair ρ x v
    · set γ := vanillaFWStep ρ x v
      have hγ_mem := vanillaFWStep_mem_Icc ρ x v
      have hγ_min : IsMinOn (fun η : ℝ ↦ stateDistSq ρ (x - η • (x - v))) (Set.Icc 0 1) γ := by
        have heq_fn : (fun η : ℝ ↦ stateDistSq ρ (x - η • (x - v))) =
            (fun η : ℝ ↦ stateDistSq ρ (x + η • (v - x))) := by
          funext η; congr 1; rw [smul_sub, smul_sub]; abel
        rw [heq_fn]
        exact isMinOn_vanillaFWStep ρ x v
      obtain ⟨w', hw'⟩ := exists_isActiveCombination_insert_fw hx hγ_mem
      exact ⟨x - γ • (x - v), insert v A, w', Φ, @decide (v ∈ A) (Classical.propDecidable _),
        a, s, ha, hs, Or.inr ⟨hlpw, v, hv_pure, hv_lmo, rfl,
          Or.inl ⟨hfw, γ, hγ_mem, hγ_min, rfl, rfl, rfl, hw'⟩⟩⟩
    · push Not at hfw
      exact ⟨x, A, w, Φ / 2, @decide (v ∈ A) (Classical.propDecidable _),
        a, s, ha, hs, Or.inr ⟨hlpw, v, hv_pure, hv_lmo, rfl,
          Or.inr ⟨hfw, rfl, rfl, rfl, rfl⟩⟩⟩

/-- Existence of an infinite Lazified BPCG with QC-MNP trajectory starting from any pure
`k`-separable state `x₀ ∈ kSeparablePureStates α k` (`k ≤ Fintype.card ι`). -/
theorem exists_isLazifiedBPCGSeq (α : ι → Type*) [∀ i, Fintype (α i)]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ)
    {x₀ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hx₀ : x₀ ∈ kSeparablePureStates α k) :
    ∃ (x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ)
      (A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ))
      (w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ)
      (Φ : ℕ → ℝ) (b : ℕ → Bool),
      x 0 = x₀ ∧ IsLazifiedBPCGSeq α k ρ x A w Φ b := by
  classical
  obtain ⟨y₀⟩ := (isDensityMatrix_of_mem_kSeparablePureStates hx₀).nonempty
  have : ∀ i, Nonempty (α i) := fun i ↦ ⟨y₀ i⟩
  let State :=
    { s : Matrix (∀ i, α i) (∀ i, α i) ℂ ×
          Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ) ×
          (Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ) × ℝ × Bool //
      IsActiveCombination s.2.1 s.2.2.1 s.1 ∧
        (s.2.1 : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) ⊆ kSeparablePureStates α k ∧
        0 ≤ s.2.2.2.1 }
  have hinit_pure : ({x₀} : Set (Matrix (∀ i, α i) (∀ i, α i) ℂ)) ⊆ kSeparablePureStates α k :=
    Set.singleton_subset_iff.mpr hx₀
  have hinit_Φ : 0 ≤ fwDualGap α k ρ x₀ / 2 := by
    have hnn := fwDualGap_nonneg_of_mem hk ρ
      (kSeparablePureStates_subset_kSeparableStates α k hx₀)
    linarith
  let s₀ : State := ⟨(x₀, {x₀}, fun u ↦ if u = x₀ then 1 else 0, fwDualGap α k ρ x₀ / 2, false),
    ⟨isActiveCombination_singleton x₀, by simpa using hinit_pure, hinit_Φ⟩⟩
  have hnext : ∀ s : State, ∃ s' : State,
      LazifiedBPCGStep α k ρ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2
        s'.1.1 s'.1.2.1 s'.1.2.2.1 s'.1.2.2.2.1 s'.1.2.2.2.2 := by
    intro s
    obtain ⟨x', A', w', Φ', b', hstep⟩ :=
      exists_lazifiedBPCGStep α hk ρ s.2.1 s.1.2.2.2.1 s.1.2.2.2.2
    have hp := hstep.preserve s.2.1 s.2.2.1 s.2.2.2
    exact ⟨⟨(x', A', w', Φ', b'), hp.1, hp.2.1, hp.2.2.1⟩, hstep⟩
  choose nextFn hnextFn using hnext
  let traj : ℕ → State := Nat.rec s₀ fun _ st ↦ nextFn st
  refine ⟨fun t ↦ (traj t).1.1, fun t ↦ (traj t).1.2.1, fun t ↦ (traj t).1.2.2.1,
    fun t ↦ (traj t).1.2.2.2.1, fun t ↦ (traj t).1.2.2.2.2, rfl,
    hx₀, rfl, isActiveCombination_singleton x₀, rfl, rfl, fun t ↦ hnextFn (traj t)⟩

/-- Sound `k`-entanglement certification at any lazy gap-halving step (`Φ (t + 1) < Φ t`) of
Algorithm 2 whenever `Φ (t + 1) ≤ stateDistSq ρ (x t)`. -/
theorem IsLazifiedBPCGSeq.isKEntangled_of_gap_step {α : ι → Type*} [∀ i, Fintype (α i)]
    {k : ℕ} {ρ : Matrix (∀ i, α i) (∀ i, α i) ℂ} (hρ : ρ.IsDensityMatrix)
    {x : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ}
    {A : ℕ → Finset (Matrix (∀ i, α i) (∀ i, α i) ℂ)}
    {w : ℕ → Matrix (∀ i, α i) (∀ i, α i) ℂ → ℝ}
    {Φ : ℕ → ℝ} {b : ℕ → Bool}
    (hseq : IsLazifiedBPCGSeq α k ρ x A w Φ b) (t : ℕ)
    (hgapStep : Φ (t + 1) < Φ t) (hle : Φ (t + 1) ≤ stateDistSq ρ (x t)) :
    IsKEntangled α k ρ := by
  obtain ⟨_, _, _, _, hbranch⟩ := hseq.2.2.2.2.2 t
  rcases hbranch with ⟨_, hqc_or_pw⟩ | ⟨_, v, _, hv_lmo, _, hfw_or_gap⟩
  · rcases hqc_or_pw with ⟨_, hΦ, _⟩ | ⟨_, hΦ, _⟩ <;> linarith
  · rcases hfw_or_gap with ⟨_, _, _, _, _, hΦ, _⟩ | ⟨hgap, _, hΦ, _⟩
    · linarith
    · exact isKEntangled_of_fwDualGapPair_lt_stateDistSq hρ hv_lmo (by linarith)

end LazifiedBPCG

end Papers.arxiv_2507_17435
