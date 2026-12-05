module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2506_14620.Defs
public import Papers.arxiv_2506_14620.LaplaceGeneral

/-!
# Extremal Points of the Laplace Density Ratio (Section 2.2, Result 7)

Formalization of Section 2.2, Result 7 of Bonnéry and Jamme (*Differential Privacy and Survey
Sampling*, `arXiv:2506.14620`): the five-set sample partition, the cross-multiplication identity,
the 15-case sign analysis of the symmetrized cross-kernel, global maximizers in the monotone
regimes (`x'_i ≤ x_i` and `x_i ≤ x'_i`) for both the unconditional density and the conditional
density given `i ∈ S`, the order-reversal counterexample for `x_i ≤ x'_i`, and the missing-shift
counterexample for the conditional ratio.

## Main declarations

* `Papers.arxiv_2506_14620.sampleNotMemLt`, `Papers.arxiv_2506_14620.sampleNotMemGe`,
  `Papers.arxiv_2506_14620.sampleMemGt`, `Papers.arxiv_2506_14620.sampleMemBetween`,
  `Papers.arxiv_2506_14620.sampleMemLt`,
  `Papers.arxiv_2506_14620.samplePartition_pairwiseDisjoint`,
  `Papers.arxiv_2506_14620.samplePartition_union_eq`.
* `Papers.arxiv_2506_14620.crossKernelA`, `Papers.arxiv_2506_14620.symCrossKernelD`,
  `Papers.arxiv_2506_14620.perturbedHTDensity_cross_sub`,
  `Papers.arxiv_2506_14620.two_mul_sum_crossKernelA_sub_eq_sum_symCrossKernelD`.
* `Papers.arxiv_2506_14620.symCrossKernelD_nonneg_notMemLt_notMemLt` through
  `Papers.arxiv_2506_14620.symCrossKernelD_nonneg_memBetween_memLt`.
* `Papers.arxiv_2506_14620.result7_density_ratio_le_of_disjoint`,
  `Papers.arxiv_2506_14620.result7_global_max_of_le`,
  `Papers.arxiv_2506_14620.result7_global_max_of_ge`,
  `Papers.arxiv_2506_14620.counterexample_result7_swapped_order`.
* `Papers.arxiv_2506_14620.perturbedHTDensityGivenMem`,
  `Papers.arxiv_2506_14620.perturbedHTDensityGivenMem_def`,
  `Papers.arxiv_2506_14620.result7_cond_global_max_of_le`,
  `Papers.arxiv_2506_14620.result7_cond_global_max_of_ge`,
  `Papers.arxiv_2506_14620.counterexample_result7_missing_shift`.
-/

public section

open Filter Finset MeasureTheory Real Set

namespace Papers.arxiv_2506_14620

/-! ### 1. Five-set sample partition -/

/-- Sample subset `S_{-i}^+(z) = {s : p(s) > 0, i ∉ s, t̂(x, s) < z}`. -/
@[expose] def sampleNotMemLt {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U)
    (z : ℝ) : Set (Finset U) :=
  {s : Finset U | 0 < p s ∧ i ∉ s ∧ htEstimator p x s < z}

theorem sampleNotMemLt_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U) (z : ℝ) :
    sampleNotMemLt p x i z = {s : Finset U | 0 < p s ∧ i ∉ s ∧ htEstimator p x s < z} := rfl

@[simp, grind =]
theorem mem_sampleNotMemLt_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x : U → ℝ} {i : U}
    {z : ℝ} {s : Finset U} :
    s ∈ sampleNotMemLt p x i z ↔ 0 < p s ∧ i ∉ s ∧ htEstimator p x s < z := Iff.rfl

/-- Sample subset `S_{-i}^-(z) = {s : p(s) > 0, i ∉ s, z ≤ t̂(x, s)}`. -/
@[expose] def sampleNotMemGe {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U)
    (z : ℝ) : Set (Finset U) :=
  {s : Finset U | 0 < p s ∧ i ∉ s ∧ z ≤ htEstimator p x s}

theorem sampleNotMemGe_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U) (z : ℝ) :
    sampleNotMemGe p x i z = {s : Finset U | 0 < p s ∧ i ∉ s ∧ z ≤ htEstimator p x s} := rfl

@[simp, grind =]
theorem mem_sampleNotMemGe_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x : U → ℝ} {i : U}
    {z : ℝ} {s : Finset U} :
    s ∈ sampleNotMemGe p x i z ↔ 0 < p s ∧ i ∉ s ∧ z ≤ htEstimator p x s := Iff.rfl

/-- Sample subset `S_i^-(z) = {s : p(s) > 0, i ∈ s, z < t̂(x', s)}`. -/
@[expose] def sampleMemGt {U : Type*} [Fintype U] (p : Finset U → ℝ) (x' : U → ℝ) (i : U)
    (z : ℝ) : Set (Finset U) :=
  {s : Finset U | 0 < p s ∧ i ∈ s ∧ z < htEstimator p x' s}

theorem sampleMemGt_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x' : U → ℝ) (i : U) (z : ℝ) :
    sampleMemGt p x' i z = {s : Finset U | 0 < p s ∧ i ∈ s ∧ z < htEstimator p x' s} := rfl

@[simp, grind =]
theorem mem_sampleMemGt_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x' : U → ℝ} {i : U}
    {z : ℝ} {s : Finset U} :
    s ∈ sampleMemGt p x' i z ↔ 0 < p s ∧ i ∈ s ∧ z < htEstimator p x' s := Iff.rfl

/-- Sample subset `S_i^{\mp}(z) = {s : p(s) > 0, i ∈ s, t̂(x', s) ≤ z ≤ t̂(x, s)}`. -/
@[expose] def sampleMemBetween {U : Type*} [Fintype U] (p : Finset U → ℝ) (x x' : U → ℝ) (i : U)
    (z : ℝ) : Set (Finset U) :=
  {s : Finset U | 0 < p s ∧ i ∈ s ∧ htEstimator p x' s ≤ z ∧ z ≤ htEstimator p x s}

theorem sampleMemBetween_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x x' : U → ℝ) (i : U)
    (z : ℝ) :
    sampleMemBetween p x x' i z =
      {s : Finset U | 0 < p s ∧ i ∈ s ∧ htEstimator p x' s ≤ z ∧ z ≤ htEstimator p x s} := rfl

@[simp, grind =]
theorem mem_sampleMemBetween_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x x' : U → ℝ} {i : U}
    {z : ℝ} {s : Finset U} :
    s ∈ sampleMemBetween p x x' i z ↔
      0 < p s ∧ i ∈ s ∧ htEstimator p x' s ≤ z ∧ z ≤ htEstimator p x s := Iff.rfl

/-- Sample subset `S_i^+(z) = {s : p(s) > 0, i ∈ s, t̂(x, s) < z}`. -/
@[expose] def sampleMemLt {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U)
    (z : ℝ) : Set (Finset U) :=
  {s : Finset U | 0 < p s ∧ i ∈ s ∧ htEstimator p x s < z}

theorem sampleMemLt_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (i : U) (z : ℝ) :
    sampleMemLt p x i z = {s : Finset U | 0 < p s ∧ i ∈ s ∧ htEstimator p x s < z} := rfl

@[simp, grind =]
theorem mem_sampleMemLt_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x : U → ℝ} {i : U}
    {z : ℝ} {s : Finset U} :
    s ∈ sampleMemLt p x i z ↔ 0 < p s ∧ i ∈ s ∧ htEstimator p x s < z := Iff.rfl

private theorem htEstimator_update_le_of_mem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i)
    {s : Finset U} (hs : i ∈ s) :
    htEstimator p (Function.update x i v) s ≤ htEstimator p x s := by
  rw [htEstimator_eq_add_of_mem p _ hs, htEstimator_eq_add_of_mem p _ hs,
    htEstimatorLeaveOne_update_self, Function.update_self]
  gcongr

private theorem htEstimator_sub_update_eq {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) (v : ℝ) {s s' : Finset U}
    (hs : i ∈ s) (hs' : i ∈ s') :
    htEstimator p x s - htEstimator p (Function.update x i v) s =
      htEstimator p x s' - htEstimator p (Function.update x i v) s' := by
  rw [htEstimator_eq_add_of_mem p _ hs, htEstimator_eq_add_of_mem p _ hs,
    htEstimator_eq_add_of_mem p _ hs', htEstimator_eq_add_of_mem p _ hs',
    htEstimatorLeaveOne_update_self, htEstimatorLeaveOne_update_self]
  ring

/-- The five sample subsets `S_{-i}^+(z)`, `S_{-i}^-(z)`, `S_i^-(z)`, `S_i^{\mp}(z)`, and
`S_i^+(z)` are pairwise disjoint when `x' = Function.update x i v` with `v ≤ x i` and
`0 < inclProb₁ p i`. -/
theorem samplePartition_pairwiseDisjoint {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i)
    (z : ℝ) :
    let x' := Function.update x i v
    Pairwise (Function.onFun Disjoint ![sampleNotMemLt p x i z, sampleNotMemGe p x i z,
      sampleMemGt p x' i z, sampleMemBetween p x x' i z, sampleMemLt p x i z]) := by
  intro x' a b hab
  rw [Function.onFun, Set.disjoint_left]
  fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab)
  all_goals
    intro s ⟨_, hi1, h1⟩ ⟨_, hi2, h2⟩
    first
    | exact absurd hi2 hi1
    | exact absurd hi1 hi2
    | (try have := htEstimator_update_le_of_mem hpi hv hi1); linarith

/-- The five sample subsets partition `{s : Finset U | 0 < p s}`. -/
theorem samplePartition_union_eq {U : Type*} [Fintype U] [DecidableEq U] {p : Finset U → ℝ}
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) (z : ℝ) :
    let x' := Function.update x i v
    sampleNotMemLt p x i z ∪ sampleNotMemGe p x i z ∪ sampleMemGt p x' i z ∪
      sampleMemBetween p x x' i z ∪ sampleMemLt p x i z = {s : Finset U | 0 < p s} := by
  intro x'; ext s
  simp only [Set.mem_union, mem_sampleNotMemLt_iff, mem_sampleNotMemGe_iff, mem_sampleMemGt_iff,
    mem_sampleMemBetween_iff, mem_sampleMemLt_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by
    rcases h with ((((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp, fun hp ↦ ?_⟩
  by_cases his : i ∈ s
  · have hle := htEstimator_update_le_of_mem hpi hv his
    by_cases h1 : z < htEstimator p x' s
    · exact Or.inl (Or.inl (Or.inr ⟨hp, his, h1⟩))
    · push Not at h1
      by_cases h2 : z ≤ htEstimator p x s
      · exact Or.inl (Or.inr ⟨hp, his, h1, h2⟩)
      · push Not at h2; exact Or.inr ⟨hp, his, h2⟩
  · by_cases h1 : htEstimator p x s < z
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, his, h1⟩)))
    · push Not at h1; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, his, h1⟩)))

/-! ### 2. Cross-kernels and cross-multiplication identity -/

/-- Asymmetric cross-kernel `a(x, x', s, s') = exp((t̂(x, s) - |z - t̂(x', s')|) / b)`. -/
@[expose] noncomputable def crossKernelA {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) : ℝ :=
  Real.exp ((htEstimator p x s - |z - htEstimator p x' s'|) / b)

theorem crossKernelA_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) :
    crossKernelA p b x x' z s s' =
      Real.exp ((htEstimator p x s - |z - htEstimator p x' s'|) / b) := rfl

@[simp, grind =]
theorem crossKernelA_apply {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) :
    crossKernelA p b x x' z s s' =
      Real.exp ((htEstimator p x s - |z - htEstimator p x' s'|) / b) := rfl

/-- Symmetrized cross-kernel
`d(x, x', s, s') = (a(x, x', s, s') - a(x', x, s, s')) + (a(x, x', s', s) - a(x', x, s', s))`. -/
@[expose] noncomputable def symCrossKernelD {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) : ℝ :=
  (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') +
    (crossKernelA p b x x' z s' s - crossKernelA p b x' x z s' s)

theorem symCrossKernelD_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) :
    symCrossKernelD p b x x' z s s' =
      (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') +
        (crossKernelA p b x x' z s' s - crossKernelA p b x' x z s' s) := rfl

@[simp, grind =]
theorem symCrossKernelD_apply {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) :
    symCrossKernelD p b x x' z s s' =
      (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') +
        (crossKernelA p b x x' z s' s - crossKernelA p b x' x z s' s) := rfl

/-- Symmetry of `symCrossKernelD` in the sample pair `(s, s')`. -/
theorem symCrossKernelD_comm {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x x' : U → ℝ) (z : ℝ) (s s' : Finset U) :
    symCrossKernelD p b x x' z s s' = symCrossKernelD p b x x' z s' s := by
  rw [symCrossKernelD_def, symCrossKernelD_def, add_comm]

private theorem perturbedHTDensity_eq_of_upper {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) {y : U → ℝ} {z_J : ℝ}
    (hzJ : ∀ s : Finset U, 0 < p s → htEstimator p y s ≤ z_J) :
    perturbedHTDensity p b y z_J =
      (2 * b)⁻¹ * Real.exp (-z_J / b) * ∑ s : Finset U, p s * Real.exp (htEstimator p y s / b) := by
  rw [perturbedHTDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases eq_or_lt_of_le (hp.1 s) with h0 | hpos
  · simp [← h0]
  · rw [laplaceKernelDensity_def, ite_eq_left_iff.mpr (fun h ↦ (h hb).elim),
      abs_of_nonneg (sub_nonneg.mpr (hzJ s hpos))]
    have hexp : Real.exp (-(z_J - htEstimator p y s) / b) =
        Real.exp (-z_J / b) * Real.exp (htEstimator p y s / b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring

private theorem perturbedHTDensity_eq_general {U : Type*} [Fintype U] (p : Finset U → ℝ)
    {b : ℝ} (hb : 0 < b) (y : U → ℝ) (z : ℝ) :
    perturbedHTDensity p b y z =
      (2 * b)⁻¹ * ∑ s : Finset U, p s * Real.exp (-|z - htEstimator p y s| / b) := by
  rw [perturbedHTDensity_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [laplaceKernelDensity_def, ite_eq_left_iff.mpr (fun h ↦ (h hb).elim)]; ring

private theorem perturbedHTDensity_prod_eq {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (y₁ y₂ : U → ℝ) (z z_J : ℝ)
    (hzJ : ∀ s : Finset U, 0 < p s → htEstimator p y₁ s ≤ z_J) :
    perturbedHTDensity p b y₁ z_J * perturbedHTDensity p b y₂ z =
      (2 * b)⁻¹ ^ 2 * Real.exp (-z_J / b) *
        ∑ s : Finset U, ∑ s' : Finset U, p s * p s' * crossKernelA p b y₁ y₂ z s s' := by
  rw [perturbedHTDensity_eq_of_upper hp hb hzJ, perturbedHTDensity_eq_general p hb y₂ z]
  have hprod : ∀ (A B : ℝ) (f g : Finset U → ℝ),
      (A * ∑ s : Finset U, f s) * (B * ∑ s' : Finset U, g s') =
        (A * B) * ∑ s : Finset U, ∑ s' : Finset U, f s * g s' := by
    intro A B f g
    calc (A * ∑ s : Finset U, f s) * (B * ∑ s' : Finset U, g s')
      _ = (A * B) * ((∑ s : Finset U, f s) * ∑ s' : Finset U, g s') := by ring
      _ = (A * B) * ∑ s : Finset U, ∑ s' : Finset U, f s * g s' := by
          rw [Finset.sum_mul_sum]
  rw [hprod]; congr 1
  · ring
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    have hmul :
        p s * Real.exp (htEstimator p y₁ s / b) *
          (p s' * Real.exp (-|z - htEstimator p y₂ s'| / b)) =
        p s * p s' * (Real.exp (htEstimator p y₁ s / b) *
          Real.exp (-|z - htEstimator p y₂ s'| / b)) := by ring
    rw [hmul, ← Real.exp_add, crossKernelA_apply]; congr 3; ring

/-- Cross-multiplication identity (Section 2.2, lines 537–556). -/
theorem perturbedHTDensity_cross_sub {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x x' : U → ℝ) (z z_J : ℝ)
    (hzJ : ∀ s : Finset U, 0 < p s → htEstimator p x s ≤ z_J ∧ htEstimator p x' s ≤ z_J) :
    perturbedHTDensity p b x z_J * perturbedHTDensity p b x' z -
        perturbedHTDensity p b x z * perturbedHTDensity p b x' z_J =
      (2 * b)⁻¹ ^ 2 * Real.exp (-z_J / b) *
        ∑ s : Finset U, ∑ s' : Finset U,
          p s * p s' * (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') := by
  rw [perturbedHTDensity_prod_eq hp hb x x' z z_J fun s hs ↦ (hzJ s hs).1,
    mul_comm (perturbedHTDensity p b x z),
    perturbedHTDensity_prod_eq hp hb x' x z z_J fun s hs ↦ (hzJ s hs).2, ← mul_sub]
  congr 1; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Symmetrization of the double sum in `perturbedHTDensity_cross_sub`. -/
theorem two_mul_sum_crossKernelA_sub_eq_sum_symCrossKernelD {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (b : ℝ) (x x' : U → ℝ) (z : ℝ) :
    2 * ∑ s : Finset U, ∑ s' : Finset U,
          p s * p s' * (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') =
      ∑ s : Finset U, ∑ s' : Finset U, p s * p s' * symCrossKernelD p b x x' z s s' := by
  have hcomm :
      ∑ s : Finset U, ∑ s' : Finset U,
          p s * p s' * (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s') =
        ∑ s : Finset U, ∑ s' : Finset U,
          p s * p s' * (crossKernelA p b x x' z s' s - crossKernelA p b x' x z s' s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [two_mul]; nth_rw 2 [hcomm]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [symCrossKernelD_def]; ring

/-! ### 3. Fifteen-case sign analysis of `symCrossKernelD` -/

private theorem exp_div_le_exp_div {a c b : ℝ} (hb : 0 < b) (hac : a ≤ c) :
    Real.exp (a / b) ≤ Real.exp (c / b) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hac hb.le)

/-- Case 1 of 15: `(s, s') ∈ S_{-i}^+(z) × S_{-i}^+(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemLt_notMemLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemLt p x i z) (hs' : s' ∈ sampleNotMemLt p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemLt_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1, htEstimator_eq_of_notMem_update p x v hs'.2.1]
  linarith

/-- Case 2 of 15: `(s, s') ∈ S_{-i}^-(z) × S_{-i}^-(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemGe_notMemGe {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemGe p x i z) (hs' : s' ∈ sampleNotMemGe p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemGe_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1, htEstimator_eq_of_notMem_update p x v hs'.2.1]
  linarith

/-- Case 3 of 15: `(s, s') ∈ S_i^-(z) × S_i^-(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memGt_memGt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemGt p (Function.update x i v) i z)
    (hs' : s' ∈ sampleMemGt p (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemGt_iff] at hs hs'
  have hs_le := htEstimator_update_le_of_mem hpi hv hs.2.1
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2.le), abs_of_nonpos (sub_nonpos.mpr hs'.2.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hs.2.2.le.trans hs_le)),
    abs_of_nonpos (sub_nonpos.mpr (hs'.2.2.le.trans hs'_le))]
  linarith [exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s -
    -(z - htEstimator p x s')) (c := htEstimator p x s -
    -(z - htEstimator p (Function.update x i v) s')) (by linarith),
    exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' -
    -(z - htEstimator p x s)) (c := htEstimator p x s' -
    -(z - htEstimator p (Function.update x i v) s)) (by linarith)]

/-- Case 4 of 15: `(s, s') ∈ S_i^{\mp}(z) × S_i^{\mp}(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memBetween_memBetween {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemBetween p x (Function.update x i v) i z)
    (hs' : s' ∈ sampleMemBetween p x (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemBetween_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.1), abs_of_nonpos (sub_nonpos.mpr hs.2.2.2),
    abs_of_nonneg (sub_nonneg.mpr hs'.2.2.1), abs_of_nonpos (sub_nonpos.mpr hs'.2.2.2)]
  linarith [exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' -
    -(z - htEstimator p x s)) (c := htEstimator p x s -
    (z - htEstimator p (Function.update x i v) s')) (by linarith [hs.2.2.2]),
    exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s -
    -(z - htEstimator p x s')) (c := htEstimator p x s' -
    (z - htEstimator p (Function.update x i v) s)) (by linarith [hs'.2.2.2])]

/-- Case 5 of 15: `(s, s') ∈ S_i^+(z) × S_i^+(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memLt_memLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemLt p x i z) (hs' : s' ∈ sampleMemLt p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemLt_iff] at hs hs'
  have hs_le := htEstimator_update_le_of_mem hpi hv hs.2.1
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  have hdiff := htEstimator_sub_update_eq p x i v hs.2.1 hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.le), abs_of_nonneg (sub_nonneg.mpr hs'.2.2.le),
    abs_of_nonneg (sub_nonneg.mpr (hs_le.trans hs.2.2.le)),
    abs_of_nonneg (sub_nonneg.mpr (hs'_le.trans hs'.2.2.le))]
  have h1 : Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s - (z - htEstimator p x s')) / b) := by
    congr 2; linarith
  have h2 : Real.exp ((htEstimator p x s' - (z - htEstimator p (Function.update x i v) s)) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s' - (z - htEstimator p x s)) / b) := by
    congr 2; linarith
  linarith

/-- Case 6 of 15: `(s, s') ∈ S_{-i}^+(z) × S_{-i}^-(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemLt_notMemGe {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemLt p x i z) (hs' : s' ∈ sampleNotMemGe p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemLt_iff, mem_sampleNotMemGe_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1, htEstimator_eq_of_notMem_update p x v hs'.2.1]
  linarith

/-- Case 7 of 15: `(s, s') ∈ S_{-i}^+(z) × S_i^-(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemLt_memGt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemLt p x i z) (hs' : s' ∈ sampleMemGt p (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemLt_iff, mem_sampleMemGt_iff] at hs hs'
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.le), abs_of_nonpos (sub_nonpos.mpr hs'.2.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hs'.2.2.le.trans hs'_le))]
  linarith [exp_div_le_exp_div hb (a := htEstimator p x s - -(z - htEstimator p x s'))
    (c := htEstimator p x s - -(z - htEstimator p (Function.update x i v) s')) (by linarith),
    exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' - (z - htEstimator p x s))
    (c := htEstimator p x s' - (z - htEstimator p x s)) (by linarith)]

/-- Case 8 of 15: `(s, s') ∈ S_{-i}^+(z) × S_i^{\mp}(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemLt_memBetween {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemLt p x i z)
    (hs' : s' ∈ sampleMemBetween p x (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemLt_iff, mem_sampleMemBetween_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.le), abs_of_nonneg (sub_nonneg.mpr hs'.2.2.1),
    abs_of_nonpos (sub_nonpos.mpr hs'.2.2.2)]
  have heq : Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s' - (z - htEstimator p x s)) / b) := by
    congr 2; ring
  linarith [exp_div_le_exp_div hb (a := htEstimator p x s - -(z - htEstimator p x s'))
    (c := htEstimator p x s' - (z - htEstimator p x s)) (by linarith [hs'.2.2.2])]

/-- Case 9 of 15: `(s, s') ∈ S_{-i}^+(z) × S_i^+(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemLt_memLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemLt p x i z) (hs' : s' ∈ sampleMemLt p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemLt_iff, mem_sampleMemLt_iff] at hs hs'
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.le), abs_of_nonneg (sub_nonneg.mpr hs'.2.2.le),
    abs_of_nonneg (sub_nonneg.mpr (hs'_le.trans hs'.2.2.le))]
  have h1 : Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s' - (z - htEstimator p x s)) / b) := by
    congr 2; ring
  have h2 : Real.exp ((htEstimator p x s - (z - htEstimator p x s')) / b) =
      Real.exp ((htEstimator p x s' - (z - htEstimator p x s)) / b) := by
    congr 2; ring
  linarith

/-- Case 10 of 15: `(s, s') ∈ S_{-i}^-(z) × S_i^-(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_notMemGe_memGt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemGe p x i z) (hs' : s' ∈ sampleMemGt p (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemGe_iff, mem_sampleMemGt_iff] at hs hs'
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2), abs_of_nonpos (sub_nonpos.mpr hs'.2.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hs'.2.2.le.trans hs'_le))]
  linarith [exp_div_le_exp_div hb (a := htEstimator p x s - -(z - htEstimator p x s'))
    (c := htEstimator p x s - -(z - htEstimator p (Function.update x i v) s')) (by linarith),
    exp_div_le_exp_div hb
    (a := htEstimator p (Function.update x i v) s' - -(z - htEstimator p x s))
    (c := htEstimator p x s' - -(z - htEstimator p x s)) (by linarith)]

/-- Case 11 of 15: `(s, s') ∈ S_{-i}^-(z) × S_i^{\mp}(z)` gives `d(x, x', s, s') ≥ 0` whenever
`t̂(x, s) ≤ t̂(x, s')`. -/
theorem symCrossKernelD_nonneg_notMemGe_memBetween {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} {x : U → ℝ} {v z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemGe p x i z)
    (hs' : s' ∈ sampleMemBetween p x (Function.update x i v) i z)
    (hord : htEstimator p x s ≤ htEstimator p x s') :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleNotMemGe_iff, mem_sampleMemBetween_iff] at hs hs'
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2), abs_of_nonneg (sub_nonneg.mpr hs'.2.2.1),
    abs_of_nonpos (sub_nonpos.mpr hs'.2.2.2)]
  have hfac :
      (Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) -
          Real.exp ((htEstimator p x s - -(z - htEstimator p x s')) / b)) +
        (Real.exp ((htEstimator p x s' - -(z - htEstimator p x s)) / b) -
          Real.exp ((htEstimator p (Function.update x i v) s' - -(z - htEstimator p x s)) / b)) =
      Real.exp (htEstimator p (Function.update x i v) s' / b) *
          (Real.exp ((htEstimator p x s - z) / b) - Real.exp ((z - htEstimator p x s) / b)) +
        Real.exp (z / b) *
          (Real.exp ((htEstimator p x s' - htEstimator p x s) / b) -
            Real.exp ((htEstimator p x s - htEstimator p x s') / b)) := by
    simp only [mul_sub, ← Real.exp_add]
    have e1 : htEstimator p (Function.update x i v) s' / b + (htEstimator p x s - z) / b =
        (htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b := by ring
    have e2 : htEstimator p (Function.update x i v) s' / b + (z - htEstimator p x s) / b =
        (htEstimator p (Function.update x i v) s' - -(z - htEstimator p x s)) / b := by ring
    have e3 : z / b + (htEstimator p x s' - htEstimator p x s) / b =
        (htEstimator p x s' - -(z - htEstimator p x s)) / b := by ring
    have e4 : z / b + (htEstimator p x s - htEstimator p x s') / b =
        (htEstimator p x s - -(z - htEstimator p x s')) / b := by ring
    rw [e1, e2, e3, e4]; ring
  rw [hfac]
  exact add_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (sub_nonneg.mpr (exp_div_le_exp_div hb (by linarith [hs.2.2]))))
    (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (exp_div_le_exp_div hb (by linarith))))

/-- Case 12 of 15 (the unique non-positive pair): `(s, s') ∈ S_{-i}^-(z) × S_i^+(z)` gives
`d(x, x', s, s') ≤ 0`. -/
theorem symCrossKernelD_nonpos_notMemGe_memLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleNotMemGe p x i z) (hs' : s' ∈ sampleMemLt p x i z) :
    symCrossKernelD p b x (Function.update x i v) z s s' ≤ 0 := by
  simp only [mem_sampleNotMemGe_iff, mem_sampleMemLt_iff] at hs hs'
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    htEstimator_eq_of_notMem_update p x v hs.2.1,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2), abs_of_nonneg (sub_nonneg.mpr hs'.2.2.le),
    abs_of_nonneg (sub_nonneg.mpr (hs'_le.trans hs'.2.2.le))]
  have hfac :
      (Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) -
          Real.exp ((htEstimator p x s - (z - htEstimator p x s')) / b)) +
        (Real.exp ((htEstimator p x s' - -(z - htEstimator p x s)) / b) -
          Real.exp ((htEstimator p (Function.update x i v) s' - -(z - htEstimator p x s)) / b)) =
      (Real.exp (htEstimator p x s' / b) -
          Real.exp (htEstimator p (Function.update x i v) s' / b)) *
        (Real.exp ((z - htEstimator p x s) / b) - Real.exp ((htEstimator p x s - z) / b)) := by
    simp only [sub_mul, mul_sub, ← Real.exp_add]
    have e1 : htEstimator p x s' / b + (z - htEstimator p x s) / b =
        (htEstimator p x s' - -(z - htEstimator p x s)) / b := by ring
    have e2 : htEstimator p x s' / b + (htEstimator p x s - z) / b =
        (htEstimator p x s - (z - htEstimator p x s')) / b := by ring
    have e3 : htEstimator p (Function.update x i v) s' / b + (z - htEstimator p x s) / b =
        (htEstimator p (Function.update x i v) s' - -(z - htEstimator p x s)) / b := by ring
    have e4 : htEstimator p (Function.update x i v) s' / b + (htEstimator p x s - z) / b =
        (htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b := by ring
    rw [e1, e2, e3, e4]; ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (exp_div_le_exp_div hb hs'_le))
    (sub_nonpos.mpr (exp_div_le_exp_div hb (by linarith [hs.2.2])))

/-- Case 13 of 15: `(s, s') ∈ S_i^-(z) × S_i^{\mp}(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memGt_memBetween {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemGt p (Function.update x i v) i z)
    (hs' : s' ∈ sampleMemBetween p x (Function.update x i v) i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemGt_iff, mem_sampleMemBetween_iff] at hs hs'
  have hs_le := htEstimator_update_le_of_mem hpi hv hs.2.1
  have hdiff := htEstimator_sub_update_eq p x i v hs.2.1 hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hs.2.2.le.trans hs_le)),
    abs_of_nonneg (sub_nonneg.mpr hs'.2.2.1), abs_of_nonpos (sub_nonpos.mpr hs'.2.2.2)]
  linarith [exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s -
    -(z - htEstimator p x s')) (c := htEstimator p x s -
    (z - htEstimator p (Function.update x i v) s')) (by linarith [hs'.2.2.2]),
    exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' -
    -(z - htEstimator p x s)) (c := htEstimator p x s' -
    -(z - htEstimator p (Function.update x i v) s)) (by linarith)]

/-- Case 14 of 15: `(s, s') ∈ S_i^-(z) × S_i^+(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memGt_memLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemGt p (Function.update x i v) i z)
    (hs' : s' ∈ sampleMemLt p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemGt_iff, mem_sampleMemLt_iff] at hs hs'
  have hs_le := htEstimator_update_le_of_mem hpi hv hs.2.1
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  have hdiff := htEstimator_sub_update_eq p x i v hs.2.1 hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonpos (sub_nonpos.mpr hs.2.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hs.2.2.le.trans hs_le)),
    abs_of_nonneg (sub_nonneg.mpr hs'.2.2.le),
    abs_of_nonneg (sub_nonneg.mpr (hs'_le.trans hs'.2.2.le))]
  have heq : Real.exp ((htEstimator p x s - (z - htEstimator p (Function.update x i v) s')) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s - (z - htEstimator p x s')) / b) := by
    congr 2; linarith
  linarith [exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' -
    -(z - htEstimator p x s)) (c := htEstimator p x s' -
    -(z - htEstimator p (Function.update x i v) s)) (by linarith)]

/-- Case 15 of 15: `(s, s') ∈ S_i^{\mp}(z) × S_i^+(z)` gives `d(x, x', s, s') ≥ 0`. -/
theorem symCrossKernelD_nonneg_memBetween_memLt {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} {b : ℝ} (hb : 0 < b) {i : U} (hpi : 0 < inclProb₁ p i)
    {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z : ℝ} {s s' : Finset U}
    (hs : s ∈ sampleMemBetween p x (Function.update x i v) i z)
    (hs' : s' ∈ sampleMemLt p x i z) :
    0 ≤ symCrossKernelD p b x (Function.update x i v) z s s' := by
  simp only [mem_sampleMemBetween_iff, mem_sampleMemLt_iff] at hs hs'
  have hs'_le := htEstimator_update_le_of_mem hpi hv hs'.2.1
  have hdiff := htEstimator_sub_update_eq p x i v hs.2.1 hs'.2.1
  simp only [symCrossKernelD_apply, crossKernelA_apply,
    abs_of_nonneg (sub_nonneg.mpr hs.2.2.1), abs_of_nonpos (sub_nonpos.mpr hs.2.2.2),
    abs_of_nonneg (sub_nonneg.mpr hs'.2.2.le),
    abs_of_nonneg (sub_nonneg.mpr (hs'_le.trans hs'.2.2.le))]
  have heq : Real.exp ((htEstimator p x s' - (z - htEstimator p (Function.update x i v) s)) / b) =
      Real.exp ((htEstimator p (Function.update x i v) s - (z - htEstimator p x s')) / b) := by
    congr 2; linarith
  linarith [exp_div_le_exp_div hb (a := htEstimator p (Function.update x i v) s' -
    -(z - htEstimator p x s)) (c := htEstimator p x s -
    (z - htEstimator p (Function.update x i v) s')) (by linarith [hs.2.2.2])]

/-! ### 4. Result 7 extremal theorems and counterexample -/

private theorem mem_jointHTSupport_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {x x' : U → ℝ}
    {z : ℝ} :
    z ∈ jointHTSupport p x x' ↔
      (∃ s : Finset U, 0 < p s ∧ htEstimator p x s = z) ∨
        (∃ s : Finset U, 0 < p s ∧ htEstimator p x' s = z) := by
  classical
  simp [jointHTSupport_def]

private theorem sum_five_partition {U : Type*} [Fintype U] [DecidableEq U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i)
    (z : ℝ) (g : Finset U → ℝ) (hg0 : ∀ s : Finset U, p s = 0 → g s = 0) :
    let S_pos := Finset.univ.filter fun s : Finset U ↦ (0 : ℝ) < p s
    let F₁ := S_pos.filter fun s ↦ i ∉ s ∧ htEstimator p x s < z
    let F₂ := S_pos.filter fun s ↦ i ∉ s ∧ z ≤ htEstimator p x s
    let F₃ := S_pos.filter fun s ↦ i ∈ s ∧ z < htEstimator p (Function.update x i v) s
    let F₄ := S_pos.filter fun s ↦
      i ∈ s ∧ htEstimator p (Function.update x i v) s ≤ z ∧ z ≤ htEstimator p x s
    let F₅ := S_pos.filter fun s ↦ i ∈ s ∧ htEstimator p x s < z
    ∑ s : Finset U, g s =
      (∑ s ∈ F₁, g s) + (∑ s ∈ F₂, g s) + (∑ s ∈ F₃, g s) + (∑ s ∈ F₄, g s) + (∑ s ∈ F₅, g s) := by
  intro S_pos F₁ F₂ F₃ F₄ F₅
  have hpos : ∑ s : Finset U, g s = ∑ s ∈ S_pos, g s := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s : Finset U ↦ (0 : ℝ) < p s) Finset.univ)]
    exact fun s _ hs ↦ hg0 s (le_antisymm (not_lt.mp (by simpa [S_pos] using hs)) (hp.1 s))
  rw [hpos, ← Finset.sum_filter_add_sum_filter_not S_pos (fun s ↦ i ∉ s)]
  have hnot : ∑ s ∈ S_pos.filter (fun s ↦ i ∉ s), g s = (∑ s ∈ F₁, g s) + (∑ s ∈ F₂, g s) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (S_pos.filter fun s ↦ i ∉ s) (fun s ↦ htEstimator p x s < z)]
    congr 1
    · exact Finset.sum_congr (by ext s; simp [F₁, and_assoc]) fun _ _ ↦ rfl
    · exact Finset.sum_congr (by ext s; simp [F₂, not_lt, and_assoc]) fun _ _ ↦ rfl
  have hmem1 : ∑ s ∈ S_pos.filter (fun s ↦ ¬ i ∉ s), g s =
      (∑ s ∈ F₃, g s) +
        ∑ s ∈ S_pos.filter (fun s ↦ i ∈ s ∧ htEstimator p (Function.update x i v) s ≤ z), g s := by
    have hrew : S_pos.filter (fun s ↦ ¬ i ∉ s) = S_pos.filter (fun s ↦ i ∈ s) := by ext s; simp
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not
      (S_pos.filter fun s ↦ i ∈ s) (fun s ↦ z < htEstimator p (Function.update x i v) s)]
    congr 1
    · exact Finset.sum_congr (by ext s; simp [F₃, and_assoc]) fun _ _ ↦ rfl
    · exact Finset.sum_congr (by ext s; simp [not_lt, and_assoc]) fun _ _ ↦ rfl
  have hmem2 : ∑ s ∈ S_pos.filter (fun s ↦ i ∈ s ∧ htEstimator p (Function.update x i v) s ≤ z),
      g s = (∑ s ∈ F₄, g s) + (∑ s ∈ F₅, g s) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (S_pos.filter fun s ↦ i ∈ s ∧ htEstimator p (Function.update x i v) s ≤ z)
      (fun s ↦ z ≤ htEstimator p x s)]
    congr 1
    · exact Finset.sum_congr (by ext s; simp [F₄, and_assoc]) fun _ _ ↦ rfl
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Finset.mem_filter, S_pos, Finset.mem_univ, true_and, not_le, F₅]
      exact ⟨fun ⟨⟨hp', his, _⟩, hlt⟩ ↦ ⟨hp', his, hlt⟩, fun ⟨hp', his, hlt⟩ ↦
        ⟨⟨hp', his, (htEstimator_update_le_of_mem hpi hv his).trans hlt.le⟩, hlt⟩⟩
  rw [hnot, hmem1, hmem2]; ring

/-- Result 7 (pointwise upper bound at `z_J`). -/
theorem result7_density_ratio_le_of_disjoint {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b)
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) {z z_J : ℝ}
    (hdisj : sampleNotMemGe p x i z = ∅ ∨
      (sampleMemLt p x i z = ∅ ∧
        ∀ s₁ ∈ sampleNotMemGe p x i z, ∀ s₂ ∈ sampleMemBetween p x (Function.update x i v) i z,
          htEstimator p x s₁ ≤ htEstimator p x s₂))
    (hzJ : ∀ y ∈ ({x, Function.update x i v} : Set (U → ℝ)),
      ∀ s : Finset U, 0 < p s → htEstimator p y s ≤ z_J) :
    let x' := Function.update x i v
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z ≤
      perturbedHTDensity p b x z_J / perturbedHTDensity p b x' z_J := by
  classical
  intro x'
  have hzJ' : ∀ s : Finset U, 0 < p s → htEstimator p x s ≤ z_J ∧ htEstimator p x' s ≤ z_J :=
    fun s hs ↦ ⟨hzJ x (by simp) s hs, hzJ x' (by simp [x']) s hs⟩
  have hsum_nonneg :
      0 ≤ ∑ s : Finset U, ∑ s' : Finset U, p s * p s' * symCrossKernelD p b x x' z s s' := by
    let S_pos := Finset.univ.filter fun s : Finset U ↦ (0 : ℝ) < p s
    let F : Fin 5 → Finset (Finset U) := ![
      S_pos.filter fun s ↦ i ∉ s ∧ htEstimator p x s < z,
      S_pos.filter fun s ↦ i ∉ s ∧ z ≤ htEstimator p x s,
      S_pos.filter fun s ↦ i ∈ s ∧ z < htEstimator p x' s,
      S_pos.filter fun s ↦ i ∈ s ∧ htEstimator p x' s ≤ z ∧ z ≤ htEstimator p x s,
      S_pos.filter fun s ↦ i ∈ s ∧ htEstimator p x s < z]
    have hF0 : ∀ s ∈ F 0, s ∈ sampleNotMemLt p x i z := fun s hs ↦ by
      simpa [F, S_pos, and_assoc] using hs
    have hF1 : ∀ s ∈ F 1, s ∈ sampleNotMemGe p x i z := fun s hs ↦ by
      simpa [F, S_pos, and_assoc] using hs
    have hF2 : ∀ s ∈ F 2, s ∈ sampleMemGt p x' i z := fun s hs ↦ by
      simpa [F, S_pos, and_assoc] using hs
    have hF3 : ∀ s ∈ F 3, s ∈ sampleMemBetween p x x' i z := fun s hs ↦ by
      simpa [F, S_pos, and_assoc] using hs
    have hF4 : ∀ s ∈ F 4, s ∈ sampleMemLt p x i z := fun s hs ↦ by
      simpa [F, S_pos, and_assoc] using hs
    have hblock : ∀ (A B : Finset (Finset U)),
        (∀ s ∈ A, ∀ s' ∈ B, 0 ≤ symCrossKernelD p b x x' z s s') →
        0 ≤ ∑ s ∈ A, ∑ s' ∈ B, p s * p s' * symCrossKernelD p b x x' z s s' := fun A B hAB ↦
      Finset.sum_nonneg fun s hs ↦ Finset.sum_nonneg fun s' hs' ↦
        mul_nonneg (mul_nonneg (hp.1 s) (hp.1 s')) (hAB s hs s' hs')
    let term : Fin 5 → Fin 5 → ℝ := fun a c ↦
      ∑ s ∈ F a, ∑ s' ∈ F c, p s * p s' * symCrossKernelD p b x x' z s s'
    have hswap : ∀ a c : Fin 5, term c a = term a c := by
      intro a c; dsimp only [term]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by
        rw [symCrossKernelD_comm, mul_comm (p s') (p s)]
    have hF1_empty : sampleNotMemGe p x i z = ∅ → F 1 = ∅ := fun h1 ↦ by
      ext s; simp only [Finset.notMem_empty, iff_false]
      intro hs; have hm := hF1 s hs; rw [h1] at hm; exact hm
    have hF4_empty : sampleMemLt p x i z = ∅ → F 4 = ∅ := fun h4 ↦ by
      ext s'; simp only [Finset.notMem_empty, iff_false]
      intro hs'; have hm := hF4 s' hs'; rw [h4] at hm; exact hm
    have hpart_fn : ∀ (g : Finset U → ℝ), (∀ s : Finset U, p s = 0 → g s = 0) →
        ∑ s : Finset U, g s = ∑ k : Fin 5, ∑ s ∈ F k, g s := fun g hg0 ↦ by
      rw [sum_five_partition hp hpi hv z g hg0, Fin.sum_univ_five]
      dsimp only [F, S_pos, x']; rfl
    rw [hpart_fn (fun s ↦ ∑ s' : Finset U, p s * p s' * symCrossKernelD p b x x' z s s')
      (fun s hs ↦ by simp [hs])]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hinner :
        (∑ s ∈ F a, ∑ s' : Finset U, p s * p s' * symCrossKernelD p b x x' z s s') =
          ∑ c : Fin 5, term a c := by
      have h1 :
          (∑ s ∈ F a, ∑ s' : Finset U, p s * p s' * symCrossKernelD p b x x' z s s') =
            ∑ s ∈ F a, ∑ c : Fin 5, ∑ s' ∈ F c, p s * p s' * symCrossKernelD p b x x' z s s' :=
        Finset.sum_congr rfl fun s _ ↦
          hpart_fn (fun s' ↦ p s * p s' * symCrossKernelD p b x x' z s s')
            (fun s' hs' ↦ by simp [hs'])
      rw [h1, Finset.sum_comm]
    rw [hinner]
    have h11 : 0 ≤ term 1 1 := by
      rcases hdisj with h1 | _; · simp [term, hF1_empty h1]
      · exact hblock _ _ fun s hs s' hs' ↦
          symCrossKernelD_nonneg_notMemGe_notMemGe (hF1 s hs) (hF1 s' hs')
    have h12 : 0 ≤ term 1 2 := by
      rcases hdisj with h1 | _; · simp [term, hF1_empty h1]
      · exact hblock _ _ fun s hs s' hs' ↦
          symCrossKernelD_nonneg_notMemGe_memGt hb hpi hv (hF1 s hs) (hF2 s' hs')
    have h13 : 0 ≤ term 1 3 := by
      rcases hdisj with h1 | ⟨_, hord⟩; · simp [term, hF1_empty h1]
      · exact hblock _ _ fun s hs s' hs' ↦
          symCrossKernelD_nonneg_notMemGe_memBetween hb (hF1 s hs) (hF3 s' hs')
            (hord s (hF1 s hs) s' (hF3 s' hs'))
    have h14 : 0 ≤ term 1 4 := by
      rcases hdisj with h1 | ⟨h4, _⟩; · simp [term, hF1_empty h1]
      · simp [term, hF4_empty h4]
    have h24 : 0 ≤ term 2 4 := by
      rcases hdisj with _ | ⟨h4, _⟩
      · exact hblock _ _ fun s hs s' hs' ↦
          symCrossKernelD_nonneg_memGt_memLt hb hpi hv (hF2 s hs) (hF4 s' hs')
      · simp [term, hF4_empty h4]
    have h34 : 0 ≤ term 3 4 := by
      rcases hdisj with _ | ⟨h4, _⟩
      · exact hblock _ _ fun s hs s' hs' ↦
          symCrossKernelD_nonneg_memBetween_memLt hb hpi hv (hF3 s hs) (hF4 s' hs')
      · simp [term, hF4_empty h4]
    refine Finset.sum_nonneg fun c _ ↦ ?_
    fin_cases a <;> fin_cases c
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_notMemLt (hF0 s hs) (hF0 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_notMemGe (hF0 s hs) (hF1 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memGt hb hpi hv (hF0 s hs) (hF2 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memBetween hb (hF0 s hs) (hF3 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memLt hpi hv (hF0 s hs) (hF4 s' hs')
    · rw [hswap]; exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_notMemGe (hF0 s hs) (hF1 s' hs')
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · rw [hswap]; exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memGt hb hpi hv (hF0 s hs) (hF2 s' hs')
    · rw [hswap]; exact h12
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_memGt_memGt hb hpi hv (hF2 s hs) (hF2 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_memGt_memBetween hb hpi hv (hF2 s hs) (hF3 s' hs')
    · exact h24
    · rw [hswap]; exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memBetween hb (hF0 s hs) (hF3 s' hs')
    · rw [hswap]; exact h13
    · rw [hswap]; exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_memGt_memBetween hb hpi hv (hF2 s hs) (hF3 s' hs')
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_memBetween_memBetween hb (hF3 s hs) (hF3 s' hs')
    · exact h34
    · rw [hswap]; exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_notMemLt_memLt hpi hv (hF0 s hs) (hF4 s' hs')
    · rw [hswap]; exact h14
    · rw [hswap]; exact h24
    · rw [hswap]; exact h34
    · exact hblock _ _ fun s hs s' hs' ↦
        symCrossKernelD_nonneg_memLt_memLt hpi hv (hF4 s hs) (hF4 s' hs')
  have h2 : 0 ≤ 2 * (perturbedHTDensity p b x z_J * perturbedHTDensity p b x' z -
      perturbedHTDensity p b x z * perturbedHTDensity p b x' z_J) := by
    rw [perturbedHTDensity_cross_sub hp hb x x' z z_J hzJ']
    have hassoc : 2 * ((2 * b)⁻¹ ^ 2 * Real.exp (-z_J / b) *
        ∑ s : Finset U, ∑ s' : Finset U,
          p s * p s' * (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s')) =
        ((2 * b)⁻¹ ^ 2 * Real.exp (-z_J / b)) *
          (2 * ∑ s : Finset U, ∑ s' : Finset U,
            p s * p s' * (crossKernelA p b x x' z s s' - crossKernelA p b x' x z s s')) := by ring
    rw [hassoc, two_mul_sum_crossKernelA_sub_eq_sum_symCrossKernelD]
    exact mul_nonneg (by positivity) hsum_nonneg
  rw [div_le_div_iff₀ (perturbedHTDensity_pos_of_pos hp hb x' z)
    (perturbedHTDensity_pos_of_pos hp hb x' z_J)]
  linarith

/-- Result 7 (global maximizer when `x'_i ≤ x_i`). -/
theorem result7_global_max_of_le {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b)
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i)
    (hsep : ∀ s₁ s₂ : Finset U, 0 < p s₁ → i ∉ s₁ → 0 < p s₂ → i ∈ s₂ →
      htEstimator p x s₁ ≤ htEstimator p x s₂) (z : ℝ) :
    let x' := Function.update x i v
    let z_J := (jointHTSupport p x x').sup' (jointHTSupport_nonempty hp x x') id
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z ≤
      perturbedHTDensity p b x z_J / perturbedHTDensity p b x' z_J := by
  intro x' z_J
  refine result7_density_ratio_le_of_disjoint hp hb hpi hv ?_ ?_
  · by_cases hlt : ∀ s₁ : Finset U, 0 < p s₁ → i ∉ s₁ → htEstimator p x s₁ < z
    · left; ext s
      simp only [mem_sampleNotMemGe_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hp' his ↦ hlt s hp' his
    · right; push Not at hlt
      obtain ⟨s₁, hps₁, his₁, hzle⟩ := hlt
      refine ⟨?_, fun s₁' hs₁' s₂' hs₂' ↦ hsep s₁' s₂' hs₁'.1 hs₁'.2.1 hs₂'.1 hs₂'.2.1⟩
      ext s₂; simp only [mem_sampleMemLt_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun hps₂ his₂ ↦ hzle.trans (hsep s₁ s₂ hps₁ his₁ hps₂ his₂)
  · intro y hy s hps
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact Finset.le_sup' (f := id) (mem_jointHTSupport_iff.mpr (Or.inl ⟨s, hps, rfl⟩))
    · exact Finset.le_sup' (f := id) (mem_jointHTSupport_iff.mpr (Or.inr ⟨s, hps, rfl⟩))

private theorem htEstimator_neg {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ)
    (s : Finset U) :
    htEstimator p (-x) s = -htEstimator p x s := by
  simp [htEstimator_def, neg_div, Finset.sum_neg_distrib]

private theorem perturbedHTDensity_neg {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ)
    (x : U → ℝ) (z : ℝ) :
    perturbedHTDensity p b (-x) (-z) = perturbedHTDensity p b x z := by
  simp only [perturbedHTDensity_def, laplaceKernelDensity_def, htEstimator_neg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have habs : |-z - -htEstimator p x s| = |z - htEstimator p x s| := by
    rw [← abs_neg (-z - -htEstimator p x s)]; congr 1; ring
  have hzero : (-z - -htEstimator p x s = 0) ↔ (z - htEstimator p x s = 0) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [habs, hzero]

/-- Result 7 (global maximizer when `x_i ≤ x'_i`). -/
theorem result7_global_max_of_ge {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b)
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : x i ≤ v)
    (hsep : ∀ s₁ s₂ : Finset U, 0 < p s₁ → i ∈ s₁ → 0 < p s₂ → i ∉ s₂ →
      htEstimator p x s₁ ≤ htEstimator p x s₂) (z : ℝ) :
    let x' := Function.update x i v
    let z_1 := (jointHTSupport p x x').inf' (jointHTSupport_nonempty hp x x') id
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z ≤
      perturbedHTDensity p b x z_1 / perturbedHTDensity p b x' z_1 := by
  intro x' z_1
  have hneg_upd : -x' = Function.update (-x) i (-v) := by
    ext j; by_cases hj : j = i <;> simp [x', hj]
  have hneg_sep : ∀ s₁ s₂ : Finset U, 0 < p s₁ → i ∉ s₁ → 0 < p s₂ → i ∈ s₂ →
      htEstimator p (-x) s₁ ≤ htEstimator p (-x) s₂ := fun s₁ s₂ hps₁ his₁ hps₂ his₂ ↦ by
    rw [htEstimator_neg, htEstimator_neg, neg_le_neg_iff]
    exact hsep s₂ s₁ hps₂ his₂ hps₁ his₁
  have hle_neg :
      perturbedHTDensity p b (-x) (-z) / perturbedHTDensity p b (-x') (-z) ≤
        perturbedHTDensity p b (-x) (-z_1) / perturbedHTDensity p b (-x') (-z_1) := by
    rw [hneg_upd]
    refine result7_density_ratio_le_of_disjoint hp hb hpi (neg_le_neg hv) ?_ ?_
    · by_cases hlt : ∀ s₁ : Finset U, 0 < p s₁ → i ∉ s₁ → htEstimator p (-x) s₁ < -z
      · left; ext s
        simp only [mem_sampleNotMemGe_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        exact fun hp' his ↦ hlt s hp' his
      · right; push Not at hlt
        obtain ⟨s₁, hps₁, his₁, hzle⟩ := hlt
        refine ⟨?_, fun s₁' hs₁' s₂' hs₂' ↦ hneg_sep s₁' s₂' hs₁'.1 hs₁'.2.1 hs₂'.1 hs₂'.2.1⟩
        ext s₂; simp only [mem_sampleMemLt_iff, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hps₂ his₂ ↦ hzle.trans (hneg_sep s₁ s₂ hps₁ his₁ hps₂ his₂)
    · intro y hy s hps
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · rw [htEstimator_neg, neg_le_neg_iff]
        exact Finset.inf'_le (f := id) (mem_jointHTSupport_iff.mpr (Or.inl ⟨s, hps, rfl⟩))
      · rw [← hneg_upd, htEstimator_neg, neg_le_neg_iff]
        exact Finset.inf'_le (f := id) (mem_jointHTSupport_iff.mpr (Or.inr ⟨s, hps, rfl⟩))
  simpa only [perturbedHTDensity_neg] using hle_neg

/-- Counterexample showing that when `x_i ≤ x'_i` (the second display of Result 7), the ratio is
maximized at the minimum `z_1 = 5` (`exp 1`) rather than the maximum `z_J = 6` (`exp (-1)`). -/
theorem counterexample_result7_swapped_order :
    let p : Finset (Fin 2) → ℝ := fun s ↦ if s = ({0, 1} : Finset (Fin 2)) then 1 else 0
    let x : Fin 2 → ℝ := ![0, 5]
    let x' : Fin 2 → ℝ := ![1, 5]
    IsSamplingPlan p ∧
      x' = Function.update x 0 1 ∧
      x 0 ≤ x' 0 ∧
      perturbedHTDensity p 1 x 5 / perturbedHTDensity p 1 x' 5 = Real.exp 1 ∧
      perturbedHTDensity p 1 x 6 / perturbedHTDensity p 1 x' 6 = Real.exp (-1) ∧
      perturbedHTDensity p 1 x 6 / perturbedHTDensity p 1 x' 6 <
        perturbedHTDensity p 1 x 5 / perturbedHTDensity p 1 x' 5 := by
  intro p x x'
  have hp : IsSamplingPlan p := by
    refine ⟨fun s ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single ({0, 1} : Finset (Fin 2))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [p]
  have hpi0 : inclProb₁ p 0 = 1 := by
    rw [inclProb₁_def, Finset.sum_eq_single ({0, 1} : Finset (Fin 2))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ by simp at h)]
    simp [p]
  have hpi1 : inclProb₁ p 1 = 1 := by
    rw [inclProb₁_def, Finset.sum_eq_single ({0, 1} : Finset (Fin 2))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ by simp at h)]
    simp [p]
  have htx : htEstimator p x {0, 1} = 5 := by simp [htEstimator_def, x, hpi0, hpi1]
  have htx' : htEstimator p x' {0, 1} = 6 := by
    simp only [htEstimator_def, x', hpi0, hpi1, div_one,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdens : ∀ (y : Fin 2 → ℝ) (z : ℝ),
      perturbedHTDensity p 1 y z = 2⁻¹ * Real.exp (-|z - htEstimator p y {0, 1}|) := by
    intro y z
    rw [perturbedHTDensity_def, Finset.sum_eq_single ({0, 1} : Finset (Fin 2))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      laplaceKernelDensity_def, ite_eq_left_iff.mpr (by norm_num)]
    simp [p]
  have hr5 : perturbedHTDensity p 1 x 5 / perturbedHTDensity p 1 x' 5 = Real.exp 1 := by
    rw [hdens x 5, hdens x' 5, htx, htx']
    have ha1 : |5 - (5 : ℝ)| = 0 := by norm_num
    have ha2 : |5 - (6 : ℝ)| = 1 := by norm_num
    rw [ha1, ha2, neg_zero, Real.exp_zero, mul_one, div_mul_eq_div_div, div_self (by norm_num),
      one_div, Real.exp_neg, inv_inv]
  have hr6 : perturbedHTDensity p 1 x 6 / perturbedHTDensity p 1 x' 6 = Real.exp (-1) := by
    rw [hdens x 6, hdens x' 6, htx, htx']
    have ha1 : |6 - (5 : ℝ)| = 1 := by norm_num
    have ha2 : |6 - (6 : ℝ)| = 0 := by norm_num
    rw [ha1, ha2, neg_zero, Real.exp_zero, mul_one, mul_div_cancel_left₀ _ (by norm_num)]
  refine ⟨hp, ?_, ?_, hr5, hr6, ?_⟩
  · ext j; fin_cases j <;> simp [x, x']
  · simp [x, x']
  · rw [hr5, hr6]
    exact Real.exp_lt_exp.mpr (by norm_num)

/-! ### 5. Conditional density given `i ∈ S` and shifted maximizers -/

/-- Conditional density
`f_{Z_b | X = x, S ∋ i}(z) = ∑_{s ∋ i} (p(s) / p_i) f_{bW}(z - t̂(x, s))`
given `X = x` and `i ∈ S`. -/
@[expose] noncomputable def perturbedHTDensityGivenMem {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (i : U) (b : ℝ) (x : U → ℝ) (z : ℝ) : ℝ :=
  ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s) (Classical.decPred _) Finset.univ,
    (p s / inclProb₁ p i) * laplaceKernelDensity b (z - htEstimator p x s)

/-- Definitional unfolding of `perturbedHTDensityGivenMem`. -/
theorem perturbedHTDensityGivenMem_def {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (i : U) (b : ℝ) (x : U → ℝ) (z : ℝ) :
    perturbedHTDensityGivenMem p i b x z =
      ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s) (Classical.decPred _) Finset.univ,
        (p s / inclProb₁ p i) * laplaceKernelDensity b (z - htEstimator p x s) := rfl

private theorem inclProb₁_eq_sum_filter {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (i : U) :
    inclProb₁ p i = ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s := by
  rw [inclProb₁_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _), Finset.mem_filter]

private theorem perturbedHTDensityGivenMem_eq_sum_filter {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (i : U) (b : ℝ) (x : U → ℝ) (z : ℝ) :
    perturbedHTDensityGivenMem p i b x z =
      ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
        (p s / inclProb₁ p i) * laplaceKernelDensity b (z - htEstimator p x s) := by
  rw [perturbedHTDensityGivenMem_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _), Finset.mem_filter]

private noncomputable def condPlanGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (i : U) (s : Finset U) : ℝ :=
  if i ∈ s then p s / inclProb₁ p i else 0

private theorem isSamplingPlan_condPlanGivenMem {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {i : U} (hpi : 0 < inclProb₁ p i) :
    IsSamplingPlan (condPlanGivenMem p i) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · dsimp only [condPlanGivenMem]
    split_ifs
    · exact div_nonneg (hp.1 s) hpi.le
    · exact le_rfl
  · have hsum : (∑ s : Finset U, condPlanGivenMem p i s) =
        (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s) / inclProb₁ p i := by
      rw [Finset.sum_div]
      have h1 : (∑ s : Finset U, condPlanGivenMem p i s) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), condPlanGivenMem p i s := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun s ↦ i ∈ s) Finset.univ)]
        intro s _ hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp [condPlanGivenMem, hs]
      rw [h1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [condPlanGivenMem, hs]
    rw [hsum, ← inclProb₁_eq_sum_filter, div_self hpi.ne']

private theorem inclProb₁_condPlanGivenMem_self {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) {i : U} (hpi : 0 < inclProb₁ p i) :
    inclProb₁ (condPlanGivenMem p i) i = 1 := by
  rw [inclProb₁_eq_sum_filter]
  have h1 : (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), condPlanGivenMem p i s) =
      (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s) / inclProb₁ p i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp [condPlanGivenMem, hs]
  rw [h1, ← inclProb₁_eq_sum_filter, div_self hpi.ne']

private noncomputable def rescaledVec {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (i : U) (y : U → ℝ) (j : U) : ℝ :=
  y j * (inclProb₁ (condPlanGivenMem p i) j / inclProb₁ p j)

private theorem htEstimator_condPlanGivenMem_rescaledVec {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {i : U} (hpi : 0 < inclProb₁ p i)
    (y : U → ℝ) {s : Finset U} (hps : 0 < condPlanGivenMem p i s) :
    htEstimator (condPlanGivenMem p i) (rescaledVec p i y) s = htEstimator p y s := by
  have hp_mem := isSamplingPlan_condPlanGivenMem hp hpi
  have hpj : ∀ j ∈ s, 0 < inclProb₁ (condPlanGivenMem p i) j := fun j hj ↦ by
    rw [inclProb₁_eq_sum_filter]
    exact lt_of_lt_of_le hps (Finset.single_le_sum (fun t _ ↦ hp_mem.1 t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hj⟩))
  rw [htEstimator_def, htEstimator_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only [rescaledVec]
  have hne : inclProb₁ (condPlanGivenMem p i) j ≠ 0 := (hpj j hj).ne'
  calc y j * (inclProb₁ (condPlanGivenMem p i) j / inclProb₁ p j) /
        inclProb₁ (condPlanGivenMem p i) j
      = (y j / inclProb₁ p j) *
          (inclProb₁ (condPlanGivenMem p i) j / inclProb₁ (condPlanGivenMem p i) j) := by
        ring
    _ = y j / inclProb₁ p j := by rw [div_self hne, mul_one]

private theorem perturbedHTDensityGivenMem_eq_perturbedHTDensity {U : Type*} [Fintype U]
    [DecidableEq U] {p : Finset U → ℝ} (hp : IsSamplingPlan p) {i : U} (hpi : 0 < inclProb₁ p i)
    (b : ℝ) (y : U → ℝ) (ζ : ℝ) :
    perturbedHTDensityGivenMem p i b y ζ =
      perturbedHTDensity (condPlanGivenMem p i) b (rescaledVec p i y) ζ := by
  rw [perturbedHTDensityGivenMem_eq_sum_filter, perturbedHTDensity_def]
  have hsub :
      (∑ s : Finset U, condPlanGivenMem p i s *
          laplaceKernelDensity b
            (ζ - htEstimator (condPlanGivenMem p i) (rescaledVec p i y) s)) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
          condPlanGivenMem p i s *
            laplaceKernelDensity b
              (ζ - htEstimator (condPlanGivenMem p i) (rescaledVec p i y) s) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun s ↦ i ∈ s) Finset.univ)]
    intro s _ hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp [condPlanGivenMem, hs]
  rw [hsub]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  by_cases hps : 0 < condPlanGivenMem p i s
  · rw [htEstimator_condPlanGivenMem_rescaledVec hp hpi y hps]
    simp [condPlanGivenMem, hs]
  · have hp_mem := isSamplingPlan_condPlanGivenMem hp hpi
    have h0 : condPlanGivenMem p i s = 0 := le_antisymm (not_lt.mp hps) (hp_mem.1 s)
    have hp0 : p s / inclProb₁ p i = 0 := by simpa [condPlanGivenMem, hs] using h0
    rw [h0, hp0, zero_mul, zero_mul]

private theorem rescaledVec_update {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) {i : U} (hpi : 0 < inclProb₁ p i) (x : U → ℝ) (v : ℝ) :
    rescaledVec p i (Function.update x i v) =
      Function.update (rescaledVec p i x) i (v / inclProb₁ p i) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [rescaledVec, Function.update_self, inclProb₁_condPlanGivenMem_self p hpi]
    ring
  · simp [rescaledVec, hj]

/-- Result 7 (conditional global maximizer given `i ∈ S` when `x'_i ≤ x_i`): the conditional
density ratio `f_{Z_b | X = x, S ∋ i}(z) / f_{Z_b | X = x', S ∋ i}(z)` is maximized at
`z_max = max_{s : p(s) > 0, i ∈ s} t̂_{-i}(x, s) + x_i / p_i`. -/
theorem result7_cond_global_max_of_le {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b)
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : v ≤ x i) (z : ℝ) :
    let x' := Function.update x i v
    let S_mem := @Finset.filter (Finset U) (fun s ↦ 0 < p s ∧ i ∈ s) (Classical.decPred _)
      Finset.univ
    have hS_mem : S_mem.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : inclProb₁ p i = 0 := by
        rw [inclProb₁_def]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _)] at hs
        have hnot : s ∉ S_mem := h ▸ Finset.notMem_empty s
        dsimp only [S_mem] at hnot
        rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _)] at hnot
        simp only [Finset.mem_univ, true_and, not_and'] at hnot
        exact le_antisymm (not_lt.mp (hnot hs.2)) (hp.1 s)
      linarith
    let z_max := S_mem.sup' hS_mem (htEstimatorLeaveOne p x i) + x i / inclProb₁ p i
    perturbedHTDensityGivenMem p i b x z / perturbedHTDensityGivenMem p i b x' z ≤
      perturbedHTDensityGivenMem p i b x z_max / perturbedHTDensityGivenMem p i b x' z_max := by
  intro x' S_mem hS_mem z_max
  have hp_mem := isSamplingPlan_condPlanGivenMem hp hpi
  have hpi_mem : 0 < inclProb₁ (condPlanGivenMem p i) i := by
    rw [inclProb₁_condPlanGivenMem_self p hpi]; exact zero_lt_one
  have hv_res : v / inclProb₁ p i ≤ rescaledVec p i x i := by
    have hxi : rescaledVec p i x i = x i / inclProb₁ p i := by
      simp only [rescaledVec, inclProb₁_condPlanGivenMem_self p hpi]
      ring
    rw [hxi]
    exact div_le_div_of_nonneg_right hv hpi.le
  have hdisj : sampleNotMemGe (condPlanGivenMem p i) (rescaledVec p i x) i z = ∅ := by
    ext s
    simp only [mem_sampleNotMemGe_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpos his _
    simp [condPlanGivenMem, his] at hpos
  have hzJ :
      ∀ y ∈ ({rescaledVec p i x,
          Function.update (rescaledVec p i x) i (v / inclProb₁ p i)} : Set (U → ℝ)),
        ∀ s : Finset U, 0 < condPlanGivenMem p i s →
          htEstimator (condPlanGivenMem p i) y s ≤ z_max := by
    intro y hy s hpos
    have his : i ∈ s := by
      by_contra h
      simp [condPlanGivenMem, h] at hpos
    have hps : 0 < p s := by
      have hdiv : 0 < p s / inclProb₁ p i := by simpa [condPlanGivenMem, his] using hpos
      exact (div_pos_iff_of_pos_right hpi).mp hdiv
    have hs_mem : s ∈ S_mem := by
      dsimp only [S_mem]
      rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ s, hps, his⟩
    have hle_max : htEstimator p x s ≤ z_max := by
      rw [htEstimator_eq_add_of_mem p x his]
      dsimp only [z_max]
      gcongr
      exact Finset.le_sup' (htEstimatorLeaveOne p x i) hs_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [htEstimator_condPlanGivenMem_rescaledVec hp hpi x hpos]
      exact hle_max
    · rw [← rescaledVec_update p hpi x v,
        htEstimator_condPlanGivenMem_rescaledVec hp hpi (Function.update x i v) hpos]
      exact (htEstimator_update_le_of_mem hpi hv his).trans hle_max
  have hmain :=
    result7_density_ratio_le_of_disjoint hp_mem hb hpi_mem hv_res (Or.inl hdisj) hzJ
  dsimp only at hmain
  rw [← rescaledVec_update p hpi x v,
    ← perturbedHTDensityGivenMem_eq_perturbedHTDensity hp hpi b x z,
    ← perturbedHTDensityGivenMem_eq_perturbedHTDensity hp hpi b (Function.update x i v) z,
    ← perturbedHTDensityGivenMem_eq_perturbedHTDensity hp hpi b x z_max,
    ← perturbedHTDensityGivenMem_eq_perturbedHTDensity hp hpi b (Function.update x i v) z_max]
    at hmain
  exact hmain

private theorem htEstimatorLeaveOne_neg {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) (s : Finset U) :
    htEstimatorLeaveOne p (-x) i s = -htEstimatorLeaveOne p x i s := by
  simp [htEstimatorLeaveOne_def, neg_div, Finset.sum_neg_distrib]

private theorem perturbedHTDensityGivenMem_neg {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (i : U) (b : ℝ) (x : U → ℝ) (z : ℝ) :
    perturbedHTDensityGivenMem p i b (-x) (-z) = perturbedHTDensityGivenMem p i b x z := by
  simp only [perturbedHTDensityGivenMem_def, laplaceKernelDensity_def, htEstimator_neg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have habs : |-z - -htEstimator p x s| = |z - htEstimator p x s| := by
    rw [← abs_neg (-z - -htEstimator p x s)]; congr 1; ring
  have hzero : (-z - -htEstimator p x s = 0) ↔ (z - htEstimator p x s = 0) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [habs, hzero]

/-- Result 7 (conditional global maximizer given `i ∈ S` when `x_i ≤ x'_i`): the conditional
density ratio `f_{Z_b | X = x, S ∋ i}(z) / f_{Z_b | X = x', S ∋ i}(z)` is maximized at
`z_min = min_{s : p(s) > 0, i ∈ s} t̂_{-i}(x, s) + x_i / p_i`. -/
theorem result7_cond_global_max_of_ge {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b)
    {i : U} (hpi : 0 < inclProb₁ p i) {x : U → ℝ} {v : ℝ} (hv : x i ≤ v) (z : ℝ) :
    let x' := Function.update x i v
    let S_mem := @Finset.filter (Finset U) (fun s ↦ 0 < p s ∧ i ∈ s) (Classical.decPred _)
      Finset.univ
    have hS_mem : S_mem.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : inclProb₁ p i = 0 := by
        rw [inclProb₁_def]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _)] at hs
        have hnot : s ∉ S_mem := h ▸ Finset.notMem_empty s
        dsimp only [S_mem] at hnot
        rw [@Finset.mem_filter (Finset U) _ (Classical.decPred _)] at hnot
        simp only [Finset.mem_univ, true_and, not_and'] at hnot
        exact le_antisymm (not_lt.mp (hnot hs.2)) (hp.1 s)
      linarith
    let z_min := S_mem.inf' hS_mem (htEstimatorLeaveOne p x i) + x i / inclProb₁ p i
    perturbedHTDensityGivenMem p i b x z / perturbedHTDensityGivenMem p i b x' z ≤
      perturbedHTDensityGivenMem p i b x z_min / perturbedHTDensityGivenMem p i b x' z_min := by
  intro x' S_mem hS_mem z_min
  have hneg_upd : -x' = Function.update (-x) i (-v) := by
    ext j; by_cases hj : j = i <;> simp [x', hj]
  have hsup_neg :
      S_mem.sup' hS_mem (htEstimatorLeaveOne p (-x) i) + (-x) i / inclProb₁ p i = -z_min := by
    have hsup : S_mem.sup' hS_mem (htEstimatorLeaveOne p (-x) i) =
        -S_mem.inf' hS_mem (htEstimatorLeaveOne p x i) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hS_mem _ fun s hs ↦ ?_
        rw [htEstimatorLeaveOne_neg]
        exact neg_le_neg (Finset.inf'_le (htEstimatorLeaveOne p x i) hs)
      · refine neg_le.mp (Finset.le_inf' hS_mem _ fun s hs ↦ neg_le.mp ?_)
        rw [← htEstimatorLeaveOne_neg]
        exact Finset.le_sup' (htEstimatorLeaveOne p (-x) i) hs
    rw [hsup]
    dsimp only [z_min]
    simp only [Pi.neg_apply]
    ring
  have hle_neg := result7_cond_global_max_of_le hp hb hpi (x := -x) (v := -v) (neg_le_neg hv) (-z)
  dsimp only at hle_neg
  rw [← hneg_upd, hsup_neg, perturbedHTDensityGivenMem_neg, perturbedHTDensityGivenMem_neg,
    perturbedHTDensityGivenMem_neg, perturbedHTDensityGivenMem_neg] at hle_neg
  exact hle_neg

/-- Counterexample showing that for the conditional density ratio given `i ∈ S`, omitting the
shift `+ x_i / p_i` from `max_{s ∋ i} t̂_{-i}(x, s)` fails to maximize the ratio: for `U = Fin 1`,
`p {0} = 1`, `b = 1`, `x = ![2]`, `x' = ![0]`, and `i = 0`, the unshifted candidate
`t̂_{-0}(x, {0}) = 0` yields ratio `exp (-2)` whereas the shifted maximizer `0 + 2 / 1 = 2` yields
`exp 2 > exp (-2)`. -/
theorem counterexample_result7_missing_shift :
    let p : Finset (Fin 1) → ℝ := fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0
    let x : Fin 1 → ℝ := ![2]
    let x' : Fin 1 → ℝ := ![0]
    IsSamplingPlan p ∧
      inclProb₁ p 0 = 1 ∧
      x' = Function.update x 0 0 ∧
      x' 0 ≤ x 0 ∧
      htEstimatorLeaveOne p x 0 {0} = 0 ∧
      htEstimatorLeaveOne p x 0 {0} + x 0 / inclProb₁ p 0 = 2 ∧
      perturbedHTDensityGivenMem p 0 1 x 0 / perturbedHTDensityGivenMem p 0 1 x' 0 =
        Real.exp (-2) ∧
      perturbedHTDensityGivenMem p 0 1 x 2 / perturbedHTDensityGivenMem p 0 1 x' 2 = Real.exp 2 ∧
      perturbedHTDensityGivenMem p 0 1 x 0 / perturbedHTDensityGivenMem p 0 1 x' 0 <
        perturbedHTDensityGivenMem p 0 1 x 2 / perturbedHTDensityGivenMem p 0 1 x' 2 := by
  intro p x x'
  have hp : IsSamplingPlan p := by
    refine ⟨fun s ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single ({0} : Finset (Fin 1))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [p]
  have hpi : inclProb₁ p 0 = 1 := by
    rw [inclProb₁_eq_sum_filter, Finset.sum_eq_single ({0} : Finset (Fin 1))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ by simp at h)]
    simp [p]
  have hleave : htEstimatorLeaveOne p x 0 {0} = 0 := by
    simp [htEstimatorLeaveOne_def]
  have hshift : htEstimatorLeaveOne p x 0 {0} + x 0 / inclProb₁ p 0 = 2 := by
    simp [hleave, x, hpi]
  have htx : htEstimator p x {0} = 2 := by
    simp [htEstimator_def, x, hpi]
  have htx' : htEstimator p x' {0} = 0 := by
    simp [htEstimator_def, x']
  have hdens : ∀ (y : Fin 1 → ℝ) (z : ℝ),
      perturbedHTDensityGivenMem p 0 1 y z = 2⁻¹ * Real.exp (-|z - htEstimator p y {0}|) := by
    intro y z
    rw [perturbedHTDensityGivenMem_eq_sum_filter, Finset.sum_eq_single ({0} : Finset (Fin 1))
      (fun s _ hs ↦ by simp [p, hs]) (fun h ↦ by simp at h),
      laplaceKernelDensity_def, ite_eq_left_iff.mpr (by norm_num)]
    simp [p, hpi]
  have hr0 : perturbedHTDensityGivenMem p 0 1 x 0 / perturbedHTDensityGivenMem p 0 1 x' 0 =
      Real.exp (-2) := by
    rw [hdens x 0, hdens x' 0, htx, htx']
    have ha1 : |0 - (2 : ℝ)| = 2 := by norm_num
    have ha2 : |0 - (0 : ℝ)| = 0 := by norm_num
    rw [ha1, ha2, neg_zero, Real.exp_zero, mul_one, mul_div_cancel_left₀ _ (by norm_num)]
  have hr2 : perturbedHTDensityGivenMem p 0 1 x 2 / perturbedHTDensityGivenMem p 0 1 x' 2 =
      Real.exp 2 := by
    rw [hdens x 2, hdens x' 2, htx, htx']
    have ha1 : |2 - (2 : ℝ)| = 0 := by norm_num
    have ha2 : |2 - (0 : ℝ)| = 2 := by norm_num
    rw [ha1, ha2, neg_zero, Real.exp_zero, mul_one, div_mul_eq_div_div, div_self (by norm_num),
      one_div, Real.exp_neg, inv_inv]
  refine ⟨hp, hpi, ?_, ?_, hleave, hshift, hr0, hr2, ?_⟩
  · ext j; fin_cases j; simp [x, x']
  · simp [x, x']
  · rw [hr0, hr2]
    exact Real.exp_lt_exp.mpr (by norm_num)

end Papers.arxiv_2506_14620
