/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving the
   Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
   Tensor", arXiv:2503.22816, https://arxiv.org/abs/2503.22816, DOI:
   https://doi.org/10.1137/25m1746318. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteHaar
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Invertible Simplex-to-Hypercube Wavelet Pipeline and FHT-W Tree Graph

This module formalizes the invertible coordinate transformation pipeline $\pi \mapsto s \mapsto y
\mapsto c$ from the open probability simplex to a normalized Euclidean hypercube in 1D and 2D, its
empirical pushforward distributions, and the dyadic tree graph $T = (V, E)$ of the functional
hierarchical tensor over a wavelet basis (FHT-W) ansatz from Tang and Ying,
*Solving the Fokker-Planck Equation of Discretized Dean-Kawasaki Models with Functional Hierarchical
Tensor* (`main.tex`, Sections 3.1, 3.2, and 4.1):

1. **Affine hypercube normalization**: `affineNormalize`,
   `affineUnnormalize`, `affineNormalizeEquiv`,
   `affineNormalizeHomeomorph`, exact box characterization
   $[-\alpha, \alpha]^\iota \subseteq [-1, 1]^\iota$, and symmetric scaling homeomorphism
   `symmBoxHomeomorph` onto $[-9/10, 9/10]^\iota \subset [-1, 1]^\iota$.
2. **1D simplex-to-wavelet-to-hypercube pipeline** ($d = 2^L$): `simplexToWavelet1D`,
   `waveletToSimplex1D`, `simplexToWaveletHomeomorph1D`, uniform
   barycenter vanishing, Parseval conservation, truncated-simplex bound
   $\|y\| \le \sqrt{2^L}(-\log \varepsilon)$, boundary divergence for $1 \le L$, and the full
   normalized homeomorphism `simplexToNormWaveletHomeomorph1D` into
   $[-9/10, 9/10]^{2^L - 1} \subset [-1, 1]^{2^L - 1}$.
3. **2D simplex-to-wavelet-to-hypercube pipeline** ($m = 2^k$, $d = m^2 = 2^{2k}$):
   `simplexToWavelet2D`, `waveletToSimplex2D`,
   `simplexToWaveletHomeomorph2D` landing in `Fourier.HaarDetailIdx (2 * k) → ℝ`
   (the exact same codomain as 1D at $L = 2k$), uniform barycenter vanishing, Parseval
   conservation, truncated-simplex bound $\|y\| \le 2^k(-\log \varepsilon)$, boundary divergence
   for $1 \le k$, full normalized homeomorphism `simplexToNormWaveletHomeomorph2D`,
   and codomain unification `simplex1DEquiv2DHomeomorph`.
4. **Empirical pushforward distributions**: reusing `TauCeti.Probability.empiricalMeasureOfFintype`,
   we construct `empiricalNormWavelet1D` and `empiricalNormWavelet2D`,
   prove pushforward commutation with sample transformation, total mass $1$, and observable
   expectation identities.
5. **FHT-W dyadic tree graph** ($T = (V, E)$): `FHTWVertex`,
   `fhtwExtFinset`, `fhtwIntFinset`, `fhtwTreeGraph`, exact
   degrees ($3$ internal, $1$ root/leaf for $2 \le L$, $2$ intermediate external), explicit edge
   bijection `fhtwEdgeEquiv`, edge count $3(2^{L-1} - 1)$, connectedness, acyclicity,
   sharp characterization `(fhtwTreeGraph L).IsTree ↔ 1 ≤ L`, and `SimpleGraph.edgeSide` partitions.
6. **Concrete nontrivial witnesses**: affine box containment, explicit 1D ($L = 1$) and 2D ($k = 1$)
   pipeline witnesses, and FHT-W tree statistics for $L = 0, 3, 4, 6$ ($d = 64$ experiments).

## Main declarations

`affineNormalize`, `affineUnnormalize`, `affineNormalizeEquiv`, `affineNormalizeHomeomorph`,
`affineNormalize_mem_pi_Icc_iff`, `symmBoxHomeomorph`, `uniformSimplex1D`, `simplexToWavelet1D`,
`waveletToSimplex1D`, `simplexToWaveletEquiv1D`, `simplexToWaveletHomeomorph1D`,
`simplexToWavelet1D_uniform`, `simplexToWavelet1D_eq_zero_iff`, `parseval_simplexToWavelet1D`,
`norm_simplexToWavelet1D_le_of_mem_truncatedSimplex`, `tendsto_norm_simplexToWavelet1D_atTop`,
`simplexToNormWavelet1D`, `normWaveletToSimplex1D`, `simplexToNormWaveletHomeomorph1D`,
`simplexToNormWavelet1D_mem_nine_tenths_box`, `haarDetail2DTo1DHomeomorph`, `uniformSimplex2D`,
`simplexToWavelet2D`, `waveletToSimplex2D`, `simplexToWaveletEquiv2D`,
`simplexToWaveletHomeomorph2D`, `simplexToWavelet2D_uniform`, `simplexToWavelet2D_eq_zero_iff`,
`parseval_simplexToWavelet2D`, `norm_simplexToWavelet2D_le_of_mem_truncatedSimplex`,
`tendsto_norm_simplexToWavelet2D_atTop`, `simplexToNormWavelet2D`, `normWaveletToSimplex2D`,
`simplexToNormWaveletHomeomorph2D`, `simplexToNormWavelet2D_mem_nine_tenths_box`,
`simplex1DEquiv2DHomeomorph`, `empiricalNormWavelet1D`, `empiricalNormWavelet2D`,
`map_empiricalMeasure_simplexToNormWavelet1D`, `map_empiricalMeasure_simplexToNormWavelet2D`,
`integral_empiricalNormWavelet1D`, `integral_empiricalNormWavelet2D`, `FHTWVertex`,
`fhtwExtFinset`, `fhtwIntFinset`, `fhtwParentExt`, `fhtwLeftChildExt`, `fhtwRightChildExt`,
`fhtwTreeGraph`, `degree_fhtwTreeGraph_inr`, `degree_fhtwTreeGraph_inl_root`,
`degree_fhtwTreeGraph_inl_mid`, `degree_fhtwTreeGraph_inl_leaf`, `fhtwEdgeEquiv`,
`card_edgeFinset_fhtwTreeGraph`, `connected_fhtwTreeGraph`, `isTree_fhtwTreeGraph`,
`isTree_fhtwTreeGraph_iff`, `isAcyclic_fhtwTreeGraph`, `fhtwTreeGraph_edgeSide_partition`.

## Source correspondence

Read against `main.tex`:
- `\label{sec: mapping simplex to euclidean}`, `\label{eqn: transform}`:
  1D and 2D pipelines, bounds, blowup, and empirical pushforwards.
- `\label{sec: protocol}`, `\label{tab:parameters}`:
  affine normalization to $[-0.9, 0.9]^d \subset [-1, 1]^d$ and $L = 6$ / $d = 64$ architecture.
- `\label{sec: ansatz}`, `\label{fig:wavelet_FHT_L_3}`:
  FHT-W dyadic tree graph `fhtwTreeGraph`, degrees, edge bijection, `IsTree`, and
  `SimpleGraph.edgeSide` partitions.

## Formalization Notes

Two minor notational edge cases in `main.tex` are noted and handled
faithfully at full generality:

1. In Section 3.2, the internal node index set is written as $\{w_{k,l}\}_{l \in [L-2] \cup \{0\},
   k \in [2^l]}$, which presupposes $L \ge 2$. Parameterizing internal nodes by
   `Fourier.HaarDetailIdx (L - 1)` coincides with $\{0, \ldots, L - 2\}$ for all $L \ge 2$ and
   yields the empty internal set at $L = 1$, making `fhtwTreeGraph L` a tree for
   every $L \ge 1$.
2. The caption of Figure 1 illustrates the unprojected $d = 2^L$
   wavelet diagram starting at $l = -1$, whereas Section 3.2 drops the vanishing coarsest scaling
   mode $y_0 = 0$ on the zero-sum hyperplane and indexes $V_{\mathrm{ext}}$ over $l \in
   \{0, \ldots, L - 1\}$ with $|V_{\mathrm{ext}}| = 2^L - 1$ external nodes. We follow the
   zero-sum-projected Section 3.2 specification, which aligns with `Fourier.HaarDetailIdx L → ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2503_22816

open Set Finset MeasureTheory
open scoped BigOperators ENNReal Topology

/-! ### 1. Affine Hypercube Normalization -/

section AffineNormalization

variable {ι : Type*}

/-- Coordinatewise affine normalization `i ↦ α * (y i - μ i) / σ i`. -/
noncomputable def affineNormalize (μ σ : ι → ℝ) (α : ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ α * (y i - μ i) / σ i

/-- Coordinatewise inverse affine map `i ↦ μ i + (σ i / α) * c i`. -/
noncomputable def affineUnnormalize (μ σ : ι → ℝ) (α : ℝ) (c : ι → ℝ) : ι → ℝ :=
  fun i ↦ μ i + (σ i / α) * c i

lemma affineNormalize_def (μ σ : ι → ℝ) (α : ℝ) (y : ι → ℝ) :
    affineNormalize μ σ α y = fun i ↦ α * (y i - μ i) / σ i := rfl
@[simp, grind =] lemma affineNormalize_apply (μ σ : ι → ℝ) (α : ℝ) (y : ι → ℝ) (i : ι) :
    affineNormalize μ σ α y i = α * (y i - μ i) / σ i := rfl
lemma affineUnnormalize_def (μ σ : ι → ℝ) (α : ℝ) (c : ι → ℝ) :
    affineUnnormalize μ σ α c = fun i ↦ μ i + (σ i / α) * c i := rfl
@[simp, grind =] lemma affineUnnormalize_apply (μ σ : ι → ℝ) (α : ℝ) (c : ι → ℝ) (i : ι) :
    affineUnnormalize μ σ α c i = μ i + (σ i / α) * c i := rfl
@[simp] theorem affineNormalize_self (μ σ : ι → ℝ) (α : ℝ) : affineNormalize μ σ α μ = 0 := by
  ext i; simp
@[simp] theorem affineUnnormalize_zero (μ σ : ι → ℝ) (α : ℝ) : affineUnnormalize μ σ α 0 = μ := by
  ext i; simp

/-- Left-inverse identity for `affineNormalize`. -/
@[simp] theorem affineUnnormalize_affineNormalize {μ σ : ι → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (y : ι → ℝ) : affineUnnormalize μ σ α (affineNormalize μ σ α y) = y := by
  ext i; simp only [affineUnnormalize_apply, affineNormalize_apply]
  have hσi : σ i ≠ 0 := hσ i; field_simp [hα, hσi]; ring

/-- Right-inverse identity for `affineNormalize`. -/
@[simp] theorem affineNormalize_affineUnnormalize {μ σ : ι → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (c : ι → ℝ) : affineNormalize μ σ α (affineUnnormalize μ σ α c) = c := by
  ext i; simp only [affineNormalize_apply, affineUnnormalize_apply]
  have hσi : σ i ≠ 0 := hσ i; field_simp [hα, hσi]; ring

/-- Continuity of `affineNormalize μ σ α`. -/
theorem continuous_affineNormalize (μ σ : ι → ℝ) (α : ℝ) : Continuous (affineNormalize μ σ α) :=
  continuous_pi fun i ↦
    ((continuous_const (y := α)).mul ((continuous_apply i).sub continuous_const)).div_const (σ i)

/-- Continuity of `affineUnnormalize μ σ α`. -/
theorem continuous_affineUnnormalize (μ σ : ι → ℝ) (α : ℝ) :
    Continuous (affineUnnormalize μ σ α) :=
  continuous_pi fun i ↦
    (continuous_const (y := μ i)).add ((continuous_const (y := σ i / α)).mul (continuous_apply i))

/-- Explicit equivalence on `ι → ℝ` induced by `affineNormalize`. -/
noncomputable def affineNormalizeEquiv (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ i, σ i ≠ 0) :
    (ι → ℝ) ≃ (ι → ℝ) where
  toFun := affineNormalize μ σ α; invFun := affineUnnormalize μ σ α
  left_inv := affineUnnormalize_affineNormalize hα hσ
  right_inv := affineNormalize_affineUnnormalize hα hσ

lemma affineNormalizeEquiv_def (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ i, σ i ≠ 0) :
    affineNormalizeEquiv μ σ α hα hσ =
      { toFun := affineNormalize μ σ α, invFun := affineUnnormalize μ σ α,
        left_inv := affineUnnormalize_affineNormalize hα hσ,
        right_inv := affineNormalize_affineUnnormalize hα hσ } := rfl
@[simp, grind =] lemma affineNormalizeEquiv_apply (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (y : ι → ℝ) :
    affineNormalizeEquiv μ σ α hα hσ y = affineNormalize μ σ α y := rfl
@[simp, grind =] lemma affineNormalizeEquiv_symm_apply (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (c : ι → ℝ) :
    (affineNormalizeEquiv μ σ α hα hσ).symm c = affineUnnormalize μ σ α c := rfl

/-- Explicit homeomorphism on `ι → ℝ` induced by `affineNormalize`. -/
noncomputable def affineNormalizeHomeomorph (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toEquiv := affineNormalizeEquiv μ σ α hα hσ
  continuous_toFun := continuous_affineNormalize μ σ α
  continuous_invFun := continuous_affineUnnormalize μ σ α

lemma affineNormalizeHomeomorph_toEquiv (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ i, σ i ≠ 0) :
    (affineNormalizeHomeomorph μ σ α hα hσ).toEquiv = affineNormalizeEquiv μ σ α hα hσ := rfl
@[simp, grind =] lemma affineNormalizeHomeomorph_apply (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (y : ι → ℝ) :
    affineNormalizeHomeomorph μ σ α hα hσ y = affineNormalize μ σ α y := rfl
@[simp, grind =] lemma affineNormalizeHomeomorph_symm_apply (μ σ : ι → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (c : ι → ℝ) :
    (affineNormalizeHomeomorph μ σ α hα hσ).symm c = affineUnnormalize μ σ α c := rfl

/-- Exact coordinatewise bound characterization for `affineNormalize`. -/
theorem abs_affineNormalize_le_iff {μ σ : ι → ℝ} {α : ℝ} (hα : 0 < α) {i : ι} (hσi : 0 < σ i)
    (y : ι → ℝ) : |affineNormalize μ σ α y i| ≤ α ↔ |y i - μ i| ≤ σ i := by
  rw [affineNormalize_apply, abs_div, abs_mul, abs_of_pos hα, abs_of_pos hσi, div_le_iff₀ hσi]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h hα, fun h ↦ mul_le_mul_of_nonneg_left h hα.le⟩

/-- Exact coordinatewise interval characterization into `Set.Icc (-α) α`. -/
theorem affineNormalize_mem_Icc_iff {μ σ : ι → ℝ} {α : ℝ} (hα : 0 < α) {i : ι} (hσi : 0 < σ i)
    (y : ι → ℝ) : affineNormalize μ σ α y i ∈ Set.Icc (-α) α ↔ |y i - μ i| ≤ σ i := by
  rw [Set.mem_Icc, ← abs_le, abs_affineNormalize_le_iff hα hσi]

/-- Coordinatewise containment in `Set.Icc (-α) α` for `0 ≤ α` and `0 < σ i`. -/
theorem affineNormalize_mem_Icc {μ σ : ι → ℝ} {α : ℝ} (hα : 0 ≤ α) {i : ι} (hσi : 0 < σ i)
    {y : ι → ℝ} (hy : |y i - μ i| ≤ σ i) : affineNormalize μ σ α y i ∈ Set.Icc (-α) α := by
  rw [Set.mem_Icc, ← abs_le, affineNormalize_apply, abs_div, abs_mul, abs_of_nonneg hα,
    abs_of_pos hσi, div_le_iff₀ hσi]
  exact mul_le_mul_of_nonneg_left hy hα

/-- Exact product-hypercube characterization for `affineNormalize`. -/
theorem affineNormalize_mem_pi_Icc_iff {μ σ : ι → ℝ} {α : ℝ} (hα : 0 < α) (hσ : ∀ i, 0 < σ i)
    (y : ι → ℝ) :
    affineNormalize μ σ α y ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-α) α) ↔
      ∀ i, |y i - μ i| ≤ σ i := by
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, affineNormalize_mem_Icc_iff hα (hσ _)]

/-- Inclusion of `[-α, α]^ι` into `[-1, 1]^ι` whenever `α ≤ 1`. -/
theorem pi_Icc_subset_pi_Icc_one {α : ℝ} (hα : α ≤ 1) :
    Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-α) α) ⊆
      Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) :=
  fun _ hc i _ ↦ ⟨by linarith [(hc i (Set.mem_univ i)).1], (hc i (Set.mem_univ i)).2.trans hα⟩

/-- Unit-hypercube containment for `affineNormalize` when `0 ≤ α ≤ 1`. -/
theorem affineNormalize_mem_pi_Icc_one {μ σ : ι → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hσ : ∀ i, 0 < σ i) {y : ι → ℝ} (hy : ∀ i, |y i - μ i| ≤ σ i) :
    affineNormalize μ σ α y ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) :=
  pi_Icc_subset_pi_Icc_one hα1 fun i _ ↦ affineNormalize_mem_Icc hα0 (hσ i) (hy i)

/-- Strict containment `[-9/10, 9/10]^ι ⊂ [-1, 1]^ι` on any nonempty index type `ι`. -/
theorem pi_Icc_nine_tenths_ssubset_one [Nonempty ι] :
    Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) ⊂
      Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) := by
  have hsub1 : Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) ⊆
      Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring]
    exact pi_Icc_subset_pi_Icc_one (α := (9 / 10 : ℝ)) (by norm_num)
  refine ⟨hsub1, fun hsub ↦ ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have h1 : (fun _ : ι ↦ (1 : ℝ)) ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) :=
    fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hle : (1 : ℝ) ≤ 9 / 10 := (hsub h1 i₀ (Set.mem_univ i₀)).2
  norm_num at hle

/-- Symmetric scaling characterization: `affineNormalize 0 (fun _ ↦ R) (9/10) y ∈ [-9/10, 9/10]^ι`
iff `‖y‖ ≤ R` (for `0 < R`). -/
theorem affineNormalize_symm_mem_iff [Fintype ι] {R : ℝ} (hR : 0 < R) (y : ι → ℝ) :
    affineNormalize 0 (fun _ ↦ R) (9 / 10) y ∈
        Set.pi Set.univ (fun _ ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) ↔ ‖y‖ ≤ R := by
  have h910 : (0 : ℝ) < 9 / 10 := by norm_num
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring,
    affineNormalize_mem_pi_Icc_iff h910 (fun _ ↦ hR) y, pi_norm_le_iff_of_nonneg hR.le]
  simp [Real.norm_eq_abs]

/-- Exact image of `{y : ι → ℝ | ‖y‖ ≤ R}` under symmetric affine normalization to
`[-9/10, 9/10]^ι`. -/
theorem affineNormalize_symm_image_closedBall [Fintype ι] {R : ℝ} (hR : 0 < R) :
    affineNormalize 0 (fun _ ↦ R) (9 / 10) '' {y : ι → ℝ | ‖y‖ ≤ R} =
      Set.pi Set.univ (fun _ ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) := by
  have hα : (9 / 10 : ℝ) ≠ 0 := by norm_num
  ext c; constructor
  · rintro ⟨y, hy, rfl⟩; exact (affineNormalize_symm_mem_iff hR y).mpr hy
  · intro hc
    refine ⟨affineUnnormalize 0 (fun _ ↦ R) (9 / 10) c, ?_,
      affineNormalize_affineUnnormalize hα (fun _ ↦ hR.ne') c⟩
    rw [Set.mem_ofPred_eq, ← affineNormalize_symm_mem_iff hR,
      affineNormalize_affineUnnormalize hα (fun _ ↦ hR.ne') c]; exact hc

/-- Homeomorphism mapping `{y : ι → ℝ | ‖y‖ ≤ R}` (`0 < R`) onto `[-9/10, 9/10]^ι`. -/
noncomputable def symmBoxHomeomorph (ι : Type*) [Fintype ι] {R : ℝ} (hR : 0 < R) :
    {y : ι → ℝ | ‖y‖ ≤ R} ≃ₜ
      Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) where
  toFun y := ⟨affineNormalize 0 (fun _ ↦ R) (9 / 10) y.1,
    (affineNormalize_symm_mem_iff hR y.1).mpr y.2⟩
  invFun c := ⟨affineUnnormalize 0 (fun _ ↦ R) (9 / 10) c.1, by
    rw [Set.mem_ofPred_eq, ← affineNormalize_symm_mem_iff hR,
      affineNormalize_affineUnnormalize (by norm_num) (fun _ ↦ hR.ne') c.1]; exact c.2⟩
  left_inv y := Subtype.ext (affineUnnormalize_affineNormalize (by norm_num) (fun _ ↦ hR.ne') y.1)
  right_inv c := Subtype.ext (affineNormalize_affineUnnormalize (by norm_num) (fun _ ↦ hR.ne') c.1)
  continuous_toFun :=
    ((continuous_affineNormalize 0 (fun _ ↦ R) (9 / 10)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_affineUnnormalize 0 (fun _ ↦ R) (9 / 10)).comp continuous_subtype_val).subtype_mk _

@[simp, grind =] lemma symmBoxHomeomorph_apply [Fintype ι] {R : ℝ} (hR : 0 < R)
    (y : {y : ι → ℝ | ‖y‖ ≤ R}) :
    (symmBoxHomeomorph ι hR y : ι → ℝ) = affineNormalize 0 (fun _ ↦ R) (9 / 10) y.1 := rfl
@[simp, grind =] lemma symmBoxHomeomorph_symm_apply [Fintype ι] {R : ℝ} (hR : 0 < R)
    (c : Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10))) :
    ((symmBoxHomeomorph ι hR).symm c : ι → ℝ) =
      affineUnnormalize 0 (fun _ ↦ R) (9 / 10) c.1 := rfl

end AffineNormalization

private lemma tendsto_norm_atTop_of_clr_blowup {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : 2 ≤ Fintype.card ι) {i₀ : ι} {π : ℕ → ι → ℝ}
    (hπ : ∀ n, π n ∈ Convexity.openSimplex ι)
    (hlim : Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (𝓝 0))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hother : ∀ n, ∀ j ≠ i₀, c ≤ π n j)
    {f : Convexity.openSimplex ι → κ → ℝ}
    (hle : ∀ x : Convexity.openSimplex ι, ‖Convexity.centeredLogRatio x.1‖ ≤ C * ‖f x‖) :
    Filter.Tendsto (fun n ↦ ‖f ⟨π n, hπ n⟩‖) Filter.atTop Filter.atTop := by
  have hclr : Filter.Tendsto (fun n ↦ ‖Convexity.centeredLogRatio (π n)‖)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) (Filter.tendsto_neg_atBot_atTop.comp
      (Convexity.tendsto_centeredLogRatio_atBot hcard hπ hlim hc hother))
    calc -Convexity.centeredLogRatio (π n) i₀
        ≤ |Convexity.centeredLogRatio (π n) i₀| := neg_le_abs _
      _ = ‖Convexity.centeredLogRatio (π n) i₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Convexity.centeredLogRatio (π n)‖ := norm_le_pi_norm _ i₀
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) (hclr.const_mul_atTop (inv_pos.mpr hC))
  rw [inv_mul_le_iff₀ hC]; exact hle ⟨π n, hπ n⟩

/-! ### 2. Complete 1D Simplex → Wavelet → Normalized Coordinate Pipeline -/

section Pipeline1D

/-- Uniform barycenter `(2⁻ᴸ, ..., 2⁻ᴸ)` in `Convexity.openSimplex (Fin (2 ^ L))`. -/
noncomputable def uniformSimplex1D (L : ℕ) : Convexity.openSimplex (Fin (2 ^ L)) :=
  ⟨fun _ ↦ ((2 : ℝ) ^ L)⁻¹, by
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      Convexity.uniform_mem_openSimplex (ι := Fin (2 ^ L))⟩
@[simp, grind =] lemma uniformSimplex1D_apply (L : ℕ) (i : Fin (2 ^ L)) :
    (uniformSimplex1D L : Fin (2 ^ L) → ℝ) i = ((2 : ℝ) ^ L)⁻¹ := rfl

/-- Forward 1D simplex-to-wavelet map composing `Convexity.centeredLogRatioEquiv` with
`Fourier.haarDWT1DDetail`. -/
noncomputable def simplexToWavelet1D (L : ℕ) (π : Convexity.openSimplex (Fin (2 ^ L))) :
    Fourier.HaarDetailIdx L → ℝ :=
  Fourier.haarDWT1DDetail L (Convexity.centeredLogRatioEquiv (Fin (2 ^ L)) π).1

/-- Inverse 1D wavelet-to-simplex map composing `(Fourier.haarDWT1DZeroSumLinearEquiv L).symm`
with `Convexity.centeredLogRatioEquiv.symm`. -/
noncomputable def waveletToSimplex1D (L : ℕ) (y : Fourier.HaarDetailIdx L → ℝ) :
    Convexity.openSimplex (Fin (2 ^ L)) :=
  (Convexity.centeredLogRatioEquiv (Fin (2 ^ L))).symm
    ((Fourier.haarDWT1DZeroSumLinearEquiv L).symm y)

lemma simplexToWavelet1D_def (L : ℕ) (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToWavelet1D L π =
      Fourier.haarDWT1DDetail L (Convexity.centeredLogRatioEquiv (Fin (2 ^ L)) π).1 := rfl
lemma waveletToSimplex1D_def (L : ℕ) (y : Fourier.HaarDetailIdx L → ℝ) :
    waveletToSimplex1D L y = (Convexity.centeredLogRatioEquiv (Fin (2 ^ L))).symm
      ((Fourier.haarDWT1DZeroSumLinearEquiv L).symm y) := rfl
lemma simplexToWavelet1D_eq_haarDWT1DDetail (L : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToWavelet1D L π = Fourier.haarDWT1DDetail L (Convexity.centeredLogRatio π.1) := rfl
@[simp, grind =] lemma waveletToSimplex1D_coe (L : ℕ) (y : Fourier.HaarDetailIdx L → ℝ) :
    (waveletToSimplex1D L y : Fin (2 ^ L) → ℝ) =
      Finset.univ.softmax (Fourier.haarIDWT1D L (0, y)) := rfl

@[simp] theorem waveletToSimplex1D_simplexToWavelet1D (L : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    waveletToSimplex1D L (simplexToWavelet1D L π) = π := by
  rw [waveletToSimplex1D_def, simplexToWavelet1D_def, ← Fourier.haarDWT1DZeroSumLinearEquiv_apply,
    LinearEquiv.symm_apply_apply, Equiv.symm_apply_apply]
@[simp] theorem simplexToWavelet1D_waveletToSimplex1D (L : ℕ) (y : Fourier.HaarDetailIdx L → ℝ) :
    simplexToWavelet1D L (waveletToSimplex1D L y) = y := by
  rw [simplexToWavelet1D_def, waveletToSimplex1D_def, Equiv.apply_symm_apply,
    ← Fourier.haarDWT1DZeroSumLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Explicit bijection between `Convexity.openSimplex (Fin (2 ^ L))` and
`Fourier.HaarDetailIdx L → ℝ`. -/
noncomputable def simplexToWaveletEquiv1D (L : ℕ) :
    Convexity.openSimplex (Fin (2 ^ L)) ≃ (Fourier.HaarDetailIdx L → ℝ) :=
  (Convexity.centeredLogRatioEquiv (Fin (2 ^ L))).trans
    (Fourier.haarDWT1DZeroSumLinearEquiv L).toEquiv
@[simp, grind =] lemma simplexToWaveletEquiv1D_apply (L : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToWaveletEquiv1D L π = simplexToWavelet1D L π := rfl
@[simp, grind =] lemma simplexToWaveletEquiv1D_symm_apply (L : ℕ)
    (y : Fourier.HaarDetailIdx L → ℝ) :
    (simplexToWaveletEquiv1D L).symm y = waveletToSimplex1D L y := rfl

/-- Explicit homeomorphism between `Convexity.openSimplex (Fin (2 ^ L))` and
`Fourier.HaarDetailIdx L → ℝ`. -/
noncomputable def simplexToWaveletHomeomorph1D (L : ℕ) :
    Convexity.openSimplex (Fin (2 ^ L)) ≃ₜ (Fourier.HaarDetailIdx L → ℝ) :=
  (Convexity.centeredLogRatioHomeomorph (Fin (2 ^ L))).trans (Fourier.haarDWT1DZeroSumHomeomorph L)
lemma simplexToWaveletHomeomorph1D_toEquiv (L : ℕ) :
    (simplexToWaveletHomeomorph1D L).toEquiv = simplexToWaveletEquiv1D L := rfl
@[simp, grind =] lemma simplexToWaveletHomeomorph1D_apply (L : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToWaveletHomeomorph1D L π = simplexToWavelet1D L π := rfl
@[simp, grind =] lemma simplexToWaveletHomeomorph1D_symm_apply (L : ℕ)
    (y : Fourier.HaarDetailIdx L → ℝ) :
    (simplexToWaveletHomeomorph1D L).symm y = waveletToSimplex1D L y := rfl

/-- The uniform barycenter maps to `0` under `simplexToWavelet1D`. -/
@[simp] theorem simplexToWavelet1D_uniform (L : ℕ) :
    simplexToWavelet1D L (uniformSimplex1D L) = 0 := by
  rw [simplexToWavelet1D_eq_haarDWT1DDetail]
  have hclr : Convexity.centeredLogRatio (uniformSimplex1D L).1 = 0 :=
    Convexity.centeredLogRatio_const (((2 : ℝ) ^ L)⁻¹)
  rw [hclr, Fourier.haarDWT1DDetail_zero_vec]
@[simp] theorem waveletToSimplex1D_zero (L : ℕ) : waveletToSimplex1D L 0 = uniformSimplex1D L := by
  rw [← simplexToWavelet1D_uniform L, waveletToSimplex1D_simplexToWavelet1D]

/-- A point in `Convexity.openSimplex (Fin (2 ^ L))` has vanishing 1D wavelet detail vector iff it
is `uniformSimplex1D L`. -/
theorem simplexToWavelet1D_eq_zero_iff (L : ℕ) (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToWavelet1D L π = 0 ↔ π = uniformSimplex1D L :=
  ⟨fun h ↦ by rw [← waveletToSimplex1D_simplexToWavelet1D L π, h, waveletToSimplex1D_zero],
    fun h ↦ h ▸ simplexToWavelet1D_uniform L⟩

/-- Exact Parseval energy conservation between CLR and 1D wavelet coordinates. -/
theorem parseval_simplexToWavelet1D (L : ℕ) (π : Convexity.openSimplex (Fin (2 ^ L))) :
    ∑ idx : Fourier.HaarDetailIdx L, simplexToWavelet1D L π idx ^ 2 =
      ∑ i : Fin (2 ^ L), Convexity.centeredLogRatio π.1 i ^ 2 := by
  rw [simplexToWavelet1D_eq_haarDWT1DDetail]
  exact Fourier.parseval_haarDWT1D_of_mem_zeroSumHyperplane L
    (Convexity.centeredLogRatio_mem_zeroSumHyperplane π.1)

/-- Uniform `L^∞` wavelet bound on `Convexity.truncatedSimplex (Fin (2 ^ L)) ε`. -/
theorem norm_simplexToWavelet1D_le_of_mem_truncatedSimplex (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    {π : Fin (2 ^ L) → ℝ} (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ L)) ε) :
    ‖simplexToWavelet1D L ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩‖ ≤
      Real.sqrt ((2 : ℝ) ^ L) * (-Real.log ε) := by
  rw [simplexToWavelet1D_eq_haarDWT1DDetail]
  exact (Fourier.norm_haarDWT1DDetail_le L _).trans <|
    mul_le_mul_of_nonneg_left
      (Convexity.norm_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ)
      (Real.sqrt_nonneg _)

/-- Lower norm comparison `‖centeredLogRatio π.1‖ ≤ √(2^L) * ‖simplexToWavelet1D L π‖`. -/
theorem norm_centeredLogRatio_le_sqrt_mul_norm_simplexToWavelet1D (L : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    ‖Convexity.centeredLogRatio π.1‖ ≤ Real.sqrt ((2 : ℝ) ^ L) * ‖simplexToWavelet1D L π‖ := by
  have hid : Fourier.haarIDWT1D L (0, simplexToWavelet1D L π) = Convexity.centeredLogRatio π.1 := by
    have h := congrArg Subtype.val ((Fourier.haarDWT1DZeroSumLinearEquiv L).symm_apply_apply
      (Convexity.centeredLogRatioEquiv (Fin (2 ^ L)) π))
    rw [simplexToWavelet1D_eq_haarDWT1DDetail]
    simpa only [Fourier.haarDWT1DZeroSumLinearEquiv_symm_apply,
      Fourier.haarDWT1DZeroSumLinearEquiv_apply, Convexity.centeredLogRatioEquiv_apply] using h
  rw [← hid]
  have hle := Fourier.norm_haarIDWT1D_le L (0, simplexToWavelet1D L π)
  have hnorm : ‖((0 : ℝ), simplexToWavelet1D L π)‖ = ‖simplexToWavelet1D L π‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rwa [hnorm] at hle

/-- Boundary blowup in 1D wavelet coordinates when `1 ≤ L`. -/
theorem tendsto_norm_simplexToWavelet1D_atTop {L : ℕ} (hL : 1 ≤ L) {i₀ : Fin (2 ^ L)}
    {π : ℕ → Fin (2 ^ L) → ℝ} (hπ : ∀ n, π n ∈ Convexity.openSimplex (Fin (2 ^ L)))
    (hlim : Filter.Tendsto (fun n ↦ π n i₀) Filter.atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hother : ∀ n, ∀ j ≠ i₀, c ≤ π n j) :
    Filter.Tendsto (fun n ↦ ‖simplexToWavelet1D L ⟨π n, hπ n⟩‖) Filter.atTop Filter.atTop := by
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ L)) := by
    rw [Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hL)
  exact tendsto_norm_atTop_of_clr_blowup hcard hπ hlim hc (Real.sqrt_pos.mpr (by positivity)) hother
    (norm_centeredLogRatio_le_sqrt_mul_norm_simplexToWavelet1D L)

/-- When `1 ≤ L`, the 1D wavelet image of the open simplex is unbounded in `L^∞` norm. -/
theorem not_bddAbove_norm_simplexToWavelet1D {L : ℕ} (hL : 1 ≤ L) :
    ¬ BddAbove (Set.range fun π : Convexity.openSimplex (Fin (2 ^ L)) ↦
      ‖simplexToWavelet1D L π‖) := by
  rintro ⟨B, hB⟩
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ L)) := by
    rw [Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hL)
  obtain ⟨π, c, hc, hmem, hother, hlim, _⟩ :=
    Convexity.exists_mem_openSimplex_tendsto_centeredLogRatio_atBot hcard ⟨0, Nat.two_pow_pos L⟩
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_norm_simplexToWavelet1D_atTop hL hmem hlim hc hother) (B + 1)).exists
  have hle : ‖simplexToWavelet1D L ⟨π N, hmem N⟩‖ ≤ B := hB ⟨⟨π N, hmem N⟩, rfl⟩
  linarith

/-- Full affine-normalized 1D pipeline `π ↦ s ↦ y ↦ c`. -/
noncomputable def simplexToNormWavelet1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) : Fourier.HaarDetailIdx L → ℝ :=
  affineNormalize μ σ α (simplexToWavelet1D L π)

/-- Inverse of the full affine-normalized 1D pipeline `c ↦ y ↦ s ↦ π`. -/
noncomputable def normWaveletToSimplex1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (c : Fourier.HaarDetailIdx L → ℝ) : Convexity.openSimplex (Fin (2 ^ L)) :=
  waveletToSimplex1D L (affineUnnormalize μ σ α c)

lemma simplexToNormWavelet1D_def (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToNormWavelet1D L μ σ α π = affineNormalize μ σ α (simplexToWavelet1D L π) := rfl
lemma normWaveletToSimplex1D_def (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (c : Fourier.HaarDetailIdx L → ℝ) :
    normWaveletToSimplex1D L μ σ α c = waveletToSimplex1D L (affineUnnormalize μ σ α c) := rfl
/-- Continuity of the forward 1D simplex-to-normalized-wavelet map. -/
theorem continuous_simplexToNormWavelet1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ) :
    Continuous (simplexToNormWavelet1D L μ σ α) :=
  (continuous_affineNormalize μ σ α).comp (simplexToWaveletHomeomorph1D L).continuous
/-- Continuity of the inverse 1D normalized-wavelet-to-simplex map. -/
theorem continuous_normWaveletToSimplex1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ) :
    Continuous (normWaveletToSimplex1D L μ σ α) :=
  (simplexToWaveletHomeomorph1D L).symm.continuous.comp (continuous_affineUnnormalize μ σ α)

@[simp] theorem normWaveletToSimplex1D_simplexToNormWavelet1D (L : ℕ)
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    normWaveletToSimplex1D L μ σ α (simplexToNormWavelet1D L μ σ α π) = π := by
  rw [normWaveletToSimplex1D_def, simplexToNormWavelet1D_def,
    affineUnnormalize_affineNormalize hα hσ, waveletToSimplex1D_simplexToWavelet1D]
@[simp] theorem simplexToNormWavelet1D_normWaveletToSimplex1D (L : ℕ)
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (c : Fourier.HaarDetailIdx L → ℝ) :
    simplexToNormWavelet1D L μ σ α (normWaveletToSimplex1D L μ σ α c) = c := by
  rw [simplexToNormWavelet1D_def, normWaveletToSimplex1D_def,
    simplexToWavelet1D_waveletToSimplex1D, affineNormalize_affineUnnormalize hα hσ]

/-- Full affine-normalized 1D pipeline as an explicit homeomorphism. -/
noncomputable def simplexToNormWaveletHomeomorph1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0) :
    Convexity.openSimplex (Fin (2 ^ L)) ≃ₜ (Fourier.HaarDetailIdx L → ℝ) :=
  (simplexToWaveletHomeomorph1D L).trans (affineNormalizeHomeomorph μ σ α hα hσ)
@[simp, grind =] lemma simplexToNormWaveletHomeomorph1D_apply (L : ℕ)
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    simplexToNormWaveletHomeomorph1D L μ σ α hα hσ π = simplexToNormWavelet1D L μ σ α π := rfl
@[simp, grind =] lemma simplexToNormWaveletHomeomorph1D_symm_apply (L : ℕ)
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (c : Fourier.HaarDetailIdx L → ℝ) :
    (simplexToNormWaveletHomeomorph1D L μ σ α hα hσ).symm c =
      normWaveletToSimplex1D L μ σ α c := rfl

/-- Certified containment in `[-9/10, 9/10]^{HaarDetailIdx L}` for the 1D pipeline on
`Convexity.truncatedSimplex (Fin (2 ^ L)) ε` when `√(2^L) * (-Real.log ε) ≤ R`. -/
theorem simplexToNormWavelet1D_mem_nine_tenths_box (L : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hbound : Real.sqrt ((2 : ℝ) ^ L) * (-Real.log ε) ≤ R)
    {π : Fin (2 ^ L) → ℝ} (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ L)) ε) :
    simplexToNormWavelet1D L 0 (fun _ ↦ R) (9 / 10)
        ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩ ∈
      Set.pi Set.univ (fun _ ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) := by
  rw [simplexToNormWavelet1D_def, affineNormalize_symm_mem_iff hR]
  exact (norm_simplexToWavelet1D_le_of_mem_truncatedSimplex L hε hπ).trans hbound

/-- Certified containment in `[-1, 1]^{HaarDetailIdx L}` for the 1D pipeline on
`Convexity.truncatedSimplex (Fin (2 ^ L)) ε`. -/
theorem simplexToNormWavelet1D_mem_unit_box (L : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hbound : Real.sqrt ((2 : ℝ) ^ L) * (-Real.log ε) ≤ R)
    {π : Fin (2 ^ L) → ℝ} (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ L)) ε) :
    simplexToNormWavelet1D L 0 (fun _ ↦ R) (9 / 10)
        ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩ ∈
      Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
  have hmem := simplexToNormWavelet1D_mem_nine_tenths_box L hε hR hbound hπ
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring] at hmem
  exact pi_Icc_subset_pi_Icc_one (α := (9 / 10 : ℝ)) (by norm_num) hmem

end Pipeline1D

/-! ### 3. Complete 2D Simplex → Wavelet → Normalized Coordinate Pipeline -/

section Pipeline2D

/-- Homeomorphism reindexing `Fourier.HaarDetailIdx2D k → ℝ` into
`Fourier.HaarDetailIdx (2 * k) → ℝ` along `Fourier.haarDetailIdx2DEquiv1D k`. -/
def haarDetail2DTo1DHomeomorph (k : ℕ) :
    (Fourier.HaarDetailIdx2D k → ℝ) ≃ₜ (Fourier.HaarDetailIdx (2 * k) → ℝ) where
  toFun f idx := f ((Fourier.haarDetailIdx2DEquiv1D k).symm idx)
  invFun g idx2 := g (Fourier.haarDetailIdx2DEquiv1D k idx2)
  left_inv f := funext fun _ ↦ congrArg f ((Fourier.haarDetailIdx2DEquiv1D k).symm_apply_apply _)
  right_inv g := funext fun _ ↦ congrArg g ((Fourier.haarDetailIdx2DEquiv1D k).apply_symm_apply _)
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _
@[simp, grind =] lemma haarDetail2DTo1DHomeomorph_apply (k : ℕ)
    (f : Fourier.HaarDetailIdx2D k → ℝ) (idx : Fourier.HaarDetailIdx (2 * k)) :
    haarDetail2DTo1DHomeomorph k f idx = f ((Fourier.haarDetailIdx2DEquiv1D k).symm idx) := rfl
@[simp, grind =] lemma haarDetail2DTo1DHomeomorph_symm_apply (k : ℕ)
    (g : Fourier.HaarDetailIdx (2 * k) → ℝ) (idx2 : Fourier.HaarDetailIdx2D k) :
    (haarDetail2DTo1DHomeomorph k).symm g idx2 = g (Fourier.haarDetailIdx2DEquiv1D k idx2) := rfl

/-- Reindexing along `haarDetail2DTo1DHomeomorph` preserves the `L^∞` norm. -/
@[simp] theorem norm_haarDetail2DTo1DHomeomorph (k : ℕ) (f : Fourier.HaarDetailIdx2D k → ℝ) :
    ‖haarDetail2DTo1DHomeomorph k f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    exact fun idx ↦ norm_le_pi_norm f ((Fourier.haarDetailIdx2DEquiv1D k).symm idx)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro idx2
    have h := norm_le_pi_norm (haarDetail2DTo1DHomeomorph k f)
      (Fourier.haarDetailIdx2DEquiv1D k idx2)
    simpa only [haarDetail2DTo1DHomeomorph_apply, Equiv.symm_apply_apply] using h

/-- Uniform barycenter `((4^k)⁻¹, ...)` in `Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))`. -/
noncomputable def uniformSimplex2D (k : ℕ) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) :=
  ⟨fun _ ↦ ((4 : ℝ) ^ k)⁻¹, by
    have hcard : (Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) : ℝ) = (4 : ℝ) ^ k := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow]; norm_num
    simpa only [hcard] using Convexity.uniform_mem_openSimplex (ι := Fin (2 ^ k) × Fin (2 ^ k))⟩
@[simp, grind =] lemma uniformSimplex2D_apply (k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (uniformSimplex2D k : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) p = ((4 : ℝ) ^ k)⁻¹ := rfl

/-- Forward 2D simplex-to-wavelet map landing in `Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def simplexToWavelet2D (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    Fourier.HaarDetailIdx (2 * k) → ℝ :=
  haarDetail2DTo1DHomeomorph k
    (Fourier.haarDWT2DDetail k (Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k)) π).1)

/-- Inverse 2D wavelet-to-simplex map from `Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def waveletToSimplex2D (k : ℕ) (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) :=
  (Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k))).symm
    ((Fourier.haarDWT2DZeroSumLinearEquiv k).symm ((haarDetail2DTo1DHomeomorph k).symm y))

lemma simplexToWavelet2D_def (k : ℕ) (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToWavelet2D k π = haarDetail2DTo1DHomeomorph k
      (Fourier.haarDWT2DDetail k
        (Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k)) π).1) := rfl
lemma waveletToSimplex2D_def (k : ℕ) (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    waveletToSimplex2D k y = (Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k))).symm
      ((Fourier.haarDWT2DZeroSumLinearEquiv k).symm ((haarDetail2DTo1DHomeomorph k).symm y)) := rfl
@[simp, grind =] lemma simplexToWavelet2D_apply (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)))
    (idx : Fourier.HaarDetailIdx (2 * k)) :
    simplexToWavelet2D k π idx = Fourier.haarDWT2DDetail k (Convexity.centeredLogRatio π.1)
      ((Fourier.haarDetailIdx2DEquiv1D k).symm idx) := rfl
@[simp, grind =] lemma waveletToSimplex2D_coe (k : ℕ) (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    (waveletToSimplex2D k y : Fin (2 ^ k) × Fin (2 ^ k) → ℝ) =
      Finset.univ.softmax (Fourier.haarIDWT2D k (0, (haarDetail2DTo1DHomeomorph k).symm y)) := rfl

@[simp] theorem waveletToSimplex2D_simplexToWavelet2D (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    waveletToSimplex2D k (simplexToWavelet2D k π) = π := by
  rw [waveletToSimplex2D_def, simplexToWavelet2D_def, Homeomorph.symm_apply_apply,
    ← Fourier.haarDWT2DZeroSumLinearEquiv_apply, LinearEquiv.symm_apply_apply,
    Equiv.symm_apply_apply]
@[simp] theorem simplexToWavelet2D_waveletToSimplex2D (k : ℕ)
    (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    simplexToWavelet2D k (waveletToSimplex2D k y) = y := by
  rw [simplexToWavelet2D_def, waveletToSimplex2D_def, Equiv.apply_symm_apply,
    ← Fourier.haarDWT2DZeroSumLinearEquiv_apply, LinearEquiv.apply_symm_apply,
    Homeomorph.apply_symm_apply]

/-- Explicit bijection between `Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))` and
`Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def simplexToWaveletEquiv2D (k : ℕ) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ≃ (Fourier.HaarDetailIdx (2 * k) → ℝ) :=
  ((Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k))).trans
    (Fourier.haarDWT2DZeroSumLinearEquiv k).toEquiv).trans (haarDetail2DTo1DHomeomorph k).toEquiv
@[simp, grind =] lemma simplexToWaveletEquiv2D_apply (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToWaveletEquiv2D k π = simplexToWavelet2D k π := rfl
@[simp, grind =] lemma simplexToWaveletEquiv2D_symm_apply (k : ℕ)
    (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    (simplexToWaveletEquiv2D k).symm y = waveletToSimplex2D k y := rfl

/-- Explicit homeomorphism between `Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))` and
`Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def simplexToWaveletHomeomorph2D (k : ℕ) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ≃ₜ (Fourier.HaarDetailIdx (2 * k) → ℝ) :=
  ((Convexity.centeredLogRatioHomeomorph (Fin (2 ^ k) × Fin (2 ^ k))).trans
    (Fourier.haarDWT2DZeroSumHomeomorph k)).trans (haarDetail2DTo1DHomeomorph k)
lemma simplexToWaveletHomeomorph2D_toEquiv (k : ℕ) :
    (simplexToWaveletHomeomorph2D k).toEquiv = simplexToWaveletEquiv2D k := rfl
@[simp, grind =] lemma simplexToWaveletHomeomorph2D_apply (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToWaveletHomeomorph2D k π = simplexToWavelet2D k π := rfl
@[simp, grind =] lemma simplexToWaveletHomeomorph2D_symm_apply (k : ℕ)
    (y : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    (simplexToWaveletHomeomorph2D k).symm y = waveletToSimplex2D k y := rfl

/-- The 2D uniform barycenter maps to `0` under `simplexToWavelet2D`. -/
@[simp] theorem simplexToWavelet2D_uniform (k : ℕ) :
    simplexToWavelet2D k (uniformSimplex2D k) = 0 := by
  ext idx; rw [simplexToWavelet2D_apply, Pi.zero_apply]
  have hclr : Convexity.centeredLogRatio (uniformSimplex2D k).1 = fun _ ↦ 0 :=
    Convexity.centeredLogRatio_const (((4 : ℝ) ^ k)⁻¹)
  rw [hclr, Fourier.haarDWT2DDetail_const k 0, Pi.zero_apply]
@[simp] theorem waveletToSimplex2D_zero (k : ℕ) : waveletToSimplex2D k 0 = uniformSimplex2D k := by
  rw [← simplexToWavelet2D_uniform k, waveletToSimplex2D_simplexToWavelet2D]

/-- A point in `Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))` has vanishing 2D wavelet
detail vector iff it is `uniformSimplex2D k`. -/
theorem simplexToWavelet2D_eq_zero_iff (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToWavelet2D k π = 0 ↔ π = uniformSimplex2D k :=
  ⟨fun h ↦ by rw [← waveletToSimplex2D_simplexToWavelet2D k π, h, waveletToSimplex2D_zero],
    fun h ↦ h ▸ simplexToWavelet2D_uniform k⟩

/-- Exact Parseval energy conservation between 2D CLR and unified dyadic wavelet coordinates. -/
theorem parseval_simplexToWavelet2D (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    ∑ idx : Fourier.HaarDetailIdx (2 * k), simplexToWavelet2D k π idx ^ 2 =
      ∑ p : Fin (2 ^ k) × Fin (2 ^ k), Convexity.centeredLogRatio π.1 p ^ 2 := by
  rw [← Fourier.sum_comp_haarDetailIdx2DEquiv1D k]
  have hcongr :
      (∑ p : Fourier.HaarDetailIdx2D k,
          simplexToWavelet2D k π (Fourier.haarDetailIdx2DEquiv1D k p) ^ 2) =
        ∑ p : Fourier.HaarDetailIdx2D k,
          Fourier.haarDWT2DDetail k (Convexity.centeredLogRatio π.1) p ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [simplexToWavelet2D_apply, Equiv.symm_apply_apply]
  rw [hcongr]
  have hcoarse : Fourier.haarDWT2DCoarse k (Convexity.centeredLogRatio π.1) = 0 :=
    (Fourier.haarDWT2DCoarse_eq_zero_iff_mem_zeroSumHyperplane k _).mpr
      (Convexity.centeredLogRatio_mem_zeroSumHyperplane π.1)
  simpa [hcoarse] using Fourier.parseval_haarDWT2D k (Convexity.centeredLogRatio π.1)

/-- Uniform `L^∞` wavelet bound on the 2D truncated simplex. -/
theorem norm_simplexToWavelet2D_le_of_mem_truncatedSimplex (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    {π : Fin (2 ^ k) × Fin (2 ^ k) → ℝ}
    (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ε) :
    ‖simplexToWavelet2D k ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩‖ ≤
      (2 : ℝ) ^ k * (-Real.log ε) := by
  rw [simplexToWavelet2D_def, norm_haarDetail2DTo1DHomeomorph,
    Convexity.centeredLogRatioEquiv_apply]
  exact (Fourier.norm_haarDWT2DDetail_le k _).trans <|
    mul_le_mul_of_nonneg_left
      (Convexity.norm_centeredLogRatio_le_neg_log_of_mem_truncatedSimplex hε hπ) (by positivity)

/-- Lower norm comparison `‖centeredLogRatio π.1‖ ≤ 2^k * ‖simplexToWavelet2D k π‖`. -/
theorem norm_centeredLogRatio_le_two_pow_mul_norm_simplexToWavelet2D (k : ℕ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    ‖Convexity.centeredLogRatio π.1‖ ≤ (2 : ℝ) ^ k * ‖simplexToWavelet2D k π‖ := by
  have hid :
      Fourier.haarIDWT2D k (0, (haarDetail2DTo1DHomeomorph k).symm (simplexToWavelet2D k π)) =
        Convexity.centeredLogRatio π.1 := by
    have h := congrArg Subtype.val ((Fourier.haarDWT2DZeroSumLinearEquiv k).symm_apply_apply
      (Convexity.centeredLogRatioEquiv (Fin (2 ^ k) × Fin (2 ^ k)) π))
    simpa only [simplexToWavelet2D_def, Homeomorph.symm_apply_apply,
      Fourier.haarDWT2DZeroSumLinearEquiv_symm_apply,
      Fourier.haarDWT2DZeroSumLinearEquiv_apply, Convexity.centeredLogRatioEquiv_apply] using h
  rw [← hid]
  have hle := Fourier.norm_haarIDWT2D_le k
    (0, (haarDetail2DTo1DHomeomorph k).symm (simplexToWavelet2D k π))
  have hnorm :
      ‖((0 : ℝ), (haarDetail2DTo1DHomeomorph k).symm (simplexToWavelet2D k π))‖ =
        ‖simplexToWavelet2D k π‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      ← norm_haarDetail2DTo1DHomeomorph k, Homeomorph.apply_symm_apply]
  rwa [hnorm] at hle

/-- Boundary blowup in 2D wavelet coordinates when `1 ≤ k`. -/
theorem tendsto_norm_simplexToWavelet2D_atTop {k : ℕ} (hk : 1 ≤ k)
    {p₀ : Fin (2 ^ k) × Fin (2 ^ k)} {π : ℕ → Fin (2 ^ k) × Fin (2 ^ k) → ℝ}
    (hπ : ∀ n, π n ∈ Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)))
    (hlim : Filter.Tendsto (fun n ↦ π n p₀) Filter.atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hother : ∀ n, ∀ q ≠ p₀, c ≤ π n q) :
    Filter.Tendsto (fun n ↦ ‖simplexToWavelet2D k ⟨π n, hπ n⟩‖) Filter.atTop Filter.atTop := by
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ k :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
    nlinarith
  exact tendsto_norm_atTop_of_clr_blowup hcard hπ hlim hc (by positivity) hother
    (norm_centeredLogRatio_le_two_pow_mul_norm_simplexToWavelet2D k)

/-- When `1 ≤ k`, the 2D wavelet image of the open simplex is unbounded in `L^∞` norm. -/
theorem not_bddAbove_norm_simplexToWavelet2D {k : ℕ} (hk : 1 ≤ k) :
    ¬ BddAbove (Set.range fun π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ↦
      ‖simplexToWavelet2D k π‖) := by
  rintro ⟨B, hB⟩
  have hcard : 2 ≤ Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ k :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk)
    nlinarith
  obtain ⟨π, c, hc, hmem, hother, hlim, _⟩ :=
    Convexity.exists_mem_openSimplex_tendsto_centeredLogRatio_atBot hcard
      (⟨0, Nat.two_pow_pos k⟩, ⟨0, Nat.two_pow_pos k⟩)
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_norm_simplexToWavelet2D_atTop hk hmem hlim hc hother) (B + 1)).exists
  have hle : ‖simplexToWavelet2D k ⟨π N, hmem N⟩‖ ≤ B := hB ⟨⟨π N, hmem N⟩, rfl⟩
  linarith

/-- Full affine-normalized 2D pipeline `π ↦ s ↦ y ↦ c` into `Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def simplexToNormWavelet2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    Fourier.HaarDetailIdx (2 * k) → ℝ :=
  affineNormalize μ σ α (simplexToWavelet2D k π)

/-- Inverse of the full affine-normalized 2D pipeline `c ↦ y ↦ s ↦ π`. -/
noncomputable def normWaveletToSimplex2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) :=
  waveletToSimplex2D k (affineUnnormalize μ σ α c)

lemma simplexToNormWavelet2D_def (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToNormWavelet2D k μ σ α π = affineNormalize μ σ α (simplexToWavelet2D k π) := rfl
lemma normWaveletToSimplex2D_def (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    normWaveletToSimplex2D k μ σ α c = waveletToSimplex2D k (affineUnnormalize μ σ α c) := rfl
/-- Continuity of the forward 2D simplex-to-normalized-wavelet map. -/
theorem continuous_simplexToNormWavelet2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) : Continuous (simplexToNormWavelet2D k μ σ α) :=
  (continuous_affineNormalize μ σ α).comp (simplexToWaveletHomeomorph2D k).continuous
/-- Continuity of the inverse 2D normalized-wavelet-to-simplex map. -/
theorem continuous_normWaveletToSimplex2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) : Continuous (normWaveletToSimplex2D k μ σ α) :=
  (simplexToWaveletHomeomorph2D k).symm.continuous.comp (continuous_affineUnnormalize μ σ α)

@[simp] theorem normWaveletToSimplex2D_simplexToNormWavelet2D (k : ℕ)
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    normWaveletToSimplex2D k μ σ α (simplexToNormWavelet2D k μ σ α π) = π := by
  rw [normWaveletToSimplex2D_def, simplexToNormWavelet2D_def,
    affineUnnormalize_affineNormalize hα hσ, waveletToSimplex2D_simplexToWavelet2D]
@[simp] theorem simplexToNormWavelet2D_normWaveletToSimplex2D (k : ℕ)
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    simplexToNormWavelet2D k μ σ α (normWaveletToSimplex2D k μ σ α c) = c := by
  rw [simplexToNormWavelet2D_def, normWaveletToSimplex2D_def,
    simplexToWavelet2D_waveletToSimplex2D, affineNormalize_affineUnnormalize hα hσ]

/-- Full affine-normalized 2D pipeline as an explicit homeomorphism. -/
noncomputable def simplexToNormWaveletHomeomorph2D (k : ℕ)
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0) :
    Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ≃ₜ (Fourier.HaarDetailIdx (2 * k) → ℝ) :=
  (simplexToWaveletHomeomorph2D k).trans (affineNormalizeHomeomorph μ σ α hα hσ)
@[simp, grind =] lemma simplexToNormWaveletHomeomorph2D_apply (k : ℕ)
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    simplexToNormWaveletHomeomorph2D k μ σ α hα hσ π = simplexToNormWavelet2D k μ σ α π := rfl
@[simp, grind =] lemma simplexToNormWaveletHomeomorph2D_symm_apply (k : ℕ)
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ) (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    (simplexToNormWaveletHomeomorph2D k μ σ α hα hσ).symm c =
      normWaveletToSimplex2D k μ σ α c := rfl

/-- Certified containment in `[-9/10, 9/10]^{HaarDetailIdx (2 * k)}` for the 2D pipeline on
`Convexity.truncatedSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ε` when `2^k * (-Real.log ε) ≤ R`. -/
theorem simplexToNormWavelet2D_mem_nine_tenths_box (k : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hbound : (2 : ℝ) ^ k * (-Real.log ε) ≤ R)
    {π : Fin (2 ^ k) × Fin (2 ^ k) → ℝ}
    (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ε) :
    simplexToNormWavelet2D k 0 (fun _ ↦ R) (9 / 10)
        ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩ ∈
      Set.pi Set.univ (fun _ ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) := by
  rw [simplexToNormWavelet2D_def, affineNormalize_symm_mem_iff hR]
  exact (norm_simplexToWavelet2D_le_of_mem_truncatedSimplex k hε hπ).trans hbound

/-- Certified containment in `[-1, 1]^{HaarDetailIdx (2 * k)}` for the 2D pipeline on
`Convexity.truncatedSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ε`. -/
theorem simplexToNormWavelet2D_mem_unit_box (k : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hbound : (2 : ℝ) ^ k * (-Real.log ε) ≤ R)
    {π : Fin (2 ^ k) × Fin (2 ^ k) → ℝ}
    (hπ : π ∈ Convexity.truncatedSimplex (Fin (2 ^ k) × Fin (2 ^ k)) ε) :
    simplexToNormWavelet2D k 0 (fun _ ↦ R) (9 / 10)
        ⟨π, Convexity.truncatedSimplex_subset_openSimplex _ _ hπ⟩ ∈
      Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
  have hmem := simplexToNormWavelet2D_mem_nine_tenths_box k hε hR hbound hπ
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring] at hmem
  exact pi_Icc_subset_pi_Icc_one (α := (9 / 10 : ℝ)) (by norm_num) hmem

/-- Canonical homeomorphism between the 1D open simplex of size `2^(2*k)` and the 2D open simplex
of size `2^k × 2^k` via their shared codomain `Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def simplex1DEquiv2DHomeomorph (k : ℕ) :
    Convexity.openSimplex (Fin (2 ^ (2 * k))) ≃ₜ
      Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) :=
  (simplexToWaveletHomeomorph1D (2 * k)).trans (simplexToWaveletHomeomorph2D k).symm

@[simp] theorem simplex1DEquiv2DHomeomorph_uniform (k : ℕ) :
    simplex1DEquiv2DHomeomorph k (uniformSimplex1D (2 * k)) = uniformSimplex2D k := by
  change waveletToSimplex2D k (simplexToWavelet1D (2 * k) (uniformSimplex1D (2 * k))) = _
  rw [simplexToWavelet1D_uniform, waveletToSimplex2D_zero]

end Pipeline2D

/-! ### 4. Empirical Pushforward Distributions -/

section EmpiricalPushforward

/-- Empirical probability measure of `B` normalized 1D wavelet samples pushed forward along
`simplexToNormWavelet1D L μ σ α`. -/
noncomputable def empiricalNormWavelet1D (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L))) :
    ProbabilityMeasure (Fourier.HaarDetailIdx L → ℝ) :=
  (TauCeti.Probability.empiricalMeasureOfFintype samples).map (simplexToNormWavelet1D L μ σ α)

/-- Empirical probability measure of `B` normalized 2D wavelet samples pushed forward along
`simplexToNormWavelet2D k μ σ α`. -/
noncomputable def empiricalNormWavelet2D (k : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    ProbabilityMeasure (Fourier.HaarDetailIdx (2 * k) → ℝ) :=
  (TauCeti.Probability.empiricalMeasureOfFintype samples).map (simplexToNormWavelet2D k μ σ α)

lemma empiricalNormWavelet1D_def (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L))) :
    empiricalNormWavelet1D L μ σ α samples =
      (TauCeti.Probability.empiricalMeasureOfFintype samples).map
        (simplexToNormWavelet1D L μ σ α) := rfl
lemma empiricalNormWavelet2D_def (k : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    empiricalNormWavelet2D k μ σ α samples =
      (TauCeti.Probability.empiricalMeasureOfFintype samples).map
        (simplexToNormWavelet2D k μ σ α) := rfl

/-- Pushforward commutation in 1D. -/
theorem empiricalNormWavelet1D_eq_empiricalMeasure (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L))) :
    empiricalNormWavelet1D L μ σ α samples =
      TauCeti.Probability.empiricalMeasureOfFintype
        (simplexToNormWavelet1D L μ σ α ∘ samples) :=
  TauCeti.Probability.map_empiricalMeasureOfFintype
    (continuous_simplexToNormWavelet1D L μ σ α).measurable samples

/-- Measure-level pushforward commutation in 1D via `Measure.map`. -/
theorem map_empiricalMeasure_simplexToNormWavelet1D (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L))) :
    Measure.map (simplexToNormWavelet1D L μ σ α)
        (TauCeti.Probability.empiricalMeasureOfFintype samples :
          Measure (Convexity.openSimplex (Fin (2 ^ L)))) =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (simplexToNormWavelet1D L μ σ α ∘ samples) :
        Measure (Fourier.HaarDetailIdx L → ℝ)) := by
  rw [← ProbabilityMeasure.toMeasure_map, ← empiricalNormWavelet1D_def]
  exact congrArg ProbabilityMeasure.toMeasure
    (empiricalNormWavelet1D_eq_empiricalMeasure L μ σ α samples)

/-- Total mass of `empiricalNormWavelet1D` on `Set.univ` equals `1`. -/
theorem empiricalNormWavelet1D_univ (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L))) :
    (empiricalNormWavelet1D L μ σ α samples : Measure (Fourier.HaarDetailIdx L → ℝ)) Set.univ =
      1 := measure_univ

/-- Exact observable expectation identity in 1D. -/
theorem integral_empiricalNormWavelet1D (L : ℕ) {B : ℕ} [NeZero B]
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L)))
    {M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ}
    (hM : StronglyMeasurable (M ∘ normWaveletToSimplex1D L μ σ α)) :
    ∫ c, M (normWaveletToSimplex1D L μ σ α c)
        ∂(empiricalNormWavelet1D L μ σ α samples : Measure (Fourier.HaarDetailIdx L → ℝ)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B, M (samples b) := by
  rw [empiricalNormWavelet1D_eq_empiricalMeasure]
  have hint := TauCeti.Probability.integral_empiricalMeasureOfFintype
    (x := simplexToNormWavelet1D L μ σ α ∘ samples) hM
  simpa only [Function.comp_apply, Fintype.card_fin, smul_eq_mul,
    normWaveletToSimplex1D_simplexToNormWavelet1D L hα hσ] using hint

/-- Pushforward commutation in 2D. -/
theorem empiricalNormWavelet2D_eq_empiricalMeasure (k : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    empiricalNormWavelet2D k μ σ α samples =
      TauCeti.Probability.empiricalMeasureOfFintype
        (simplexToNormWavelet2D k μ σ α ∘ samples) :=
  TauCeti.Probability.map_empiricalMeasureOfFintype
    (continuous_simplexToNormWavelet2D k μ σ α).measurable samples

/-- Measure-level pushforward commutation in 2D via `Measure.map`. -/
theorem map_empiricalMeasure_simplexToNormWavelet2D (k : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    Measure.map (simplexToNormWavelet2D k μ σ α)
        (TauCeti.Probability.empiricalMeasureOfFintype samples :
          Measure (Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)))) =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (simplexToNormWavelet2D k μ σ α ∘ samples) :
        Measure (Fourier.HaarDetailIdx (2 * k) → ℝ)) := by
  rw [← ProbabilityMeasure.toMeasure_map, ← empiricalNormWavelet2D_def]
  exact congrArg ProbabilityMeasure.toMeasure
    (empiricalNormWavelet2D_eq_empiricalMeasure k μ σ α samples)

/-- Total mass of `empiricalNormWavelet2D` on `Set.univ` equals `1`. -/
theorem empiricalNormWavelet2D_univ (k : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    (empiricalNormWavelet2D k μ σ α samples : Measure (Fourier.HaarDetailIdx (2 * k) → ℝ))
      Set.univ = 1 := measure_univ

/-- Exact observable expectation identity in 2D. -/
theorem integral_empiricalNormWavelet2D (k : ℕ) {B : ℕ} [NeZero B]
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)))
    {M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ}
    (hM : StronglyMeasurable (M ∘ normWaveletToSimplex2D k μ σ α)) :
    ∫ c, M (normWaveletToSimplex2D k μ σ α c)
        ∂(empiricalNormWavelet2D k μ σ α samples : Measure (Fourier.HaarDetailIdx (2 * k) → ℝ)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B, M (samples b) := by
  rw [empiricalNormWavelet2D_eq_empiricalMeasure]
  have hint := TauCeti.Probability.integral_empiricalMeasureOfFintype
    (x := simplexToNormWavelet2D k μ σ α ∘ samples) hM
  simpa only [Function.comp_apply, Fintype.card_fin, smul_eq_mul,
    normWaveletToSimplex2D_simplexToNormWavelet2D k hα hσ] using hint

end EmpiricalPushforward

/-! ### 5. FHT-W Dyadic Tree Graph Construction -/

section FHTWTree

/-- Vertex type of the `L`-level FHT-W tree graph: `Sum.inl v` indexes external wavelet nodes
`v_{k, l}` and `Sum.inr w` indexes internal branching nodes `w_{k, l}`. -/
abbrev FHTWVertex (L : ℕ) : Type := Fourier.HaarDetailIdx L ⊕ Fourier.HaarDetailIdx (L - 1)

/-- Finset of all external (physical) vertices `V_ext` in `FHTWVertex L`. -/
def fhtwExtFinset (L : ℕ) : Finset (FHTWVertex L) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Finset of all internal (auxiliary) vertices `V \ V_ext` in `FHTWVertex L`. -/
def fhtwIntFinset (L : ℕ) : Finset (FHTWVertex L) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

lemma fhtwExtFinset_def (L : ℕ) :
    fhtwExtFinset L = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
lemma fhtwIntFinset_def (L : ℕ) :
    fhtwIntFinset L = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl
@[simp, grind =] lemma mem_fhtwExtFinset {L : ℕ} {x : FHTWVertex L} :
    x ∈ fhtwExtFinset L ↔ ∃ v : Fourier.HaarDetailIdx L, x = Sum.inl v := by
  simp [fhtwExtFinset_def, eq_comm]
@[simp, grind =] lemma mem_fhtwIntFinset {L : ℕ} {x : FHTWVertex L} :
    x ∈ fhtwIntFinset L ↔ ∃ w : Fourier.HaarDetailIdx (L - 1), x = Sum.inr w := by
  simp [fhtwIntFinset_def, eq_comm]

/-- Disjointness of external and internal FHT-W vertex sets. -/
theorem disjoint_fhtwExtFinset_fhtwIntFinset (L : ℕ) :
    Disjoint (fhtwExtFinset L) (fhtwIntFinset L) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨v, rfl⟩ := mem_fhtwExtFinset.mp hx1
  obtain ⟨w, h⟩ := mem_fhtwIntFinset.mp hx2
  exact Sum.inl_ne_inr h
/-- Completeness of the external and internal FHT-W vertex partition (`V_ext ∪ V_int = univ`). -/
theorem fhtwExtFinset_union_fhtwIntFinset (L : ℕ) :
    fhtwExtFinset L ∪ fhtwIntFinset L = Finset.univ := by ext x; cases x <;> simp
@[simp] theorem card_fhtwExtFinset (L : ℕ) : (fhtwExtFinset L).card = 2 ^ L - 1 := by
  rw [fhtwExtFinset_def, Finset.card_map, Finset.card_univ, Fourier.card_haarDetailIdx]
@[simp] theorem card_fhtwIntFinset (L : ℕ) : (fhtwIntFinset L).card = 2 ^ (L - 1) - 1 := by
  rw [fhtwIntFinset_def, Finset.card_map, Finset.card_univ, Fourier.card_haarDetailIdx]

/-- Exact vertex count `(2^L - 1) + (2^(L - 1) - 1)` of `FHTWVertex L`. -/
theorem card_fhtwVertex (L : ℕ) :
    Fintype.card (FHTWVertex L) = (2 ^ L - 1) + (2 ^ (L - 1) - 1) := by
  rw [Fintype.card_sum, Fourier.card_haarDetailIdx, Fourier.card_haarDetailIdx]

/-- Exact vertex count `2^L + 2^(L - 1) - 2` of `FHTWVertex L`. -/
theorem card_fhtwVertex_eq_sub_two (L : ℕ) :
    Fintype.card (FHTWVertex L) = 2 ^ L + 2 ^ (L - 1) - 2 := by
  rw [card_fhtwVertex]
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow; omega

/-- The external vertex `v_{k, l}` directly attached above internal node `w_{k, l}` (`E_1`). -/
def fhtwParentExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) : Fourier.HaarDetailIdx L :=
  ⟨⟨w.1.1, by omega⟩, w.2⟩
/-- The left child external vertex `v_{2k, l + 1}` below internal node `w_{k, l}` (`E_2`). -/
def fhtwLeftChildExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) : Fourier.HaarDetailIdx L :=
  ⟨⟨w.1.1 + 1, by omega⟩, ⟨2 * w.2.1, by have := w.2.2; rw [pow_succ']; omega⟩⟩
/-- The right child external vertex `v_{2k + 1, l + 1}` below internal node `w_{k, l}` (`E_2`). -/
def fhtwRightChildExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) : Fourier.HaarDetailIdx L :=
  ⟨⟨w.1.1 + 1, by omega⟩, ⟨2 * w.2.1 + 1, by have := w.2.2; rw [pow_succ']; omega⟩⟩

private lemma haarIdx_ext {n : ℕ} {a b : Fourier.HaarDetailIdx n} (h1 : a.1.1 = b.1.1)
    (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨l₁, k₁⟩; rcases b with ⟨l₂, k₂⟩
  obtain rfl : l₁ = l₂ := Fin.ext h1; exact congrArg (Sigma.mk l₁) (Fin.ext h2)
private lemma haarIdx_snd_lt_one {L : ℕ} (v : Fourier.HaarDetailIdx L) (hv : v.1.1 = 0) :
    v.2.1 < 1 := by
  rcases v with ⟨⟨l, _⟩, ⟨k, hk⟩⟩; dsimp only at hv hk; subst hv; simpa using hk
private lemma div_two_lt_two_pow_sub {L : ℕ} (v : Fourier.HaarDetailIdx L) (hv0 : 0 < v.1.1) :
    v.2.1 / 2 < 2 ^ (v.1.1 - 1) := by
  have hk : v.2.1 < 2 ^ v.1.1 := v.2.2
  have hpow : 2 ^ v.1.1 = 2 * 2 ^ (v.1.1 - 1) := by
    conv_lhs => rw [show v.1.1 = (v.1.1 - 1) + 1 by omega, pow_succ']
  omega

lemma fhtwParentExt_ne_leftChildExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) :
    fhtwParentExt w ≠ fhtwLeftChildExt w := by
  intro h; have := congrArg (fun x ↦ x.1.1) h
  dsimp [fhtwParentExt, fhtwLeftChildExt] at this; omega
lemma fhtwParentExt_ne_rightChildExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) :
    fhtwParentExt w ≠ fhtwRightChildExt w := by
  intro h; have := congrArg (fun x ↦ x.1.1) h
  dsimp [fhtwParentExt, fhtwRightChildExt] at this; omega
lemma fhtwLeftChildExt_ne_rightChildExt {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) :
    fhtwLeftChildExt w ≠ fhtwRightChildExt w := by
  intro h; have := congrArg (fun x ↦ x.2.1) h
  dsimp [fhtwLeftChildExt, fhtwRightChildExt] at this; omega

/-- Incidence predicate between an internal FHT-W node `w` and an external wavelet node `v`. -/
def fhtwInc {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) (v : Fourier.HaarDetailIdx L) : Prop :=
  v = fhtwParentExt w ∨ v = fhtwLeftChildExt w ∨ v = fhtwRightChildExt w
/-- Decidability of the FHT-W internal-to-external incidence relation `fhtwInc`. -/
instance instDecidableFhtwInc {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1))
    (v : Fourier.HaarDetailIdx L) : Decidable (fhtwInc w v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))
lemma fhtwInc_def {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1)) (v : Fourier.HaarDetailIdx L) :
    fhtwInc w v = (v = fhtwParentExt w ∨ v = fhtwLeftChildExt w ∨ v = fhtwRightChildExt w) := rfl

/-- Symmetric bipartite adjacency relation of the `L`-level FHT-W dyadic tree graph. -/
def fhtwAdj (L : ℕ) : FHTWVertex L → FHTWVertex L → Prop
  | Sum.inl v, Sum.inr w => fhtwInc w v
  | Sum.inr w, Sum.inl v => fhtwInc w v
  | _, _ => False
/-- Decidability of the FHT-W bipartite adjacency relation `fhtwAdj L`. -/
instance instDecidableRelFhtwAdj (L : ℕ) : DecidableRel (fhtwAdj L) := fun x y ↦ by
  cases x <;> cases y <;> dsimp [fhtwAdj] <;> infer_instance

/-- The `L`-level FHT-W dyadic tree graph `T = (V, E)` on `FHTWVertex L`. -/
def fhtwTreeGraph (L : ℕ) : SimpleGraph (FHTWVertex L) where
  Adj := fhtwAdj L
  symm := ⟨by rintro (v | w) (v' | w') h <;> exact h⟩
  loopless := ⟨by rintro (v | w) h <;> exact h⟩
/-- Decidability of adjacency in `fhtwTreeGraph L`. -/
instance instDecidableRelFhtwTreeGraphAdj (L : ℕ) : DecidableRel (fhtwTreeGraph L).Adj :=
  instDecidableRelFhtwAdj L

@[simp, grind =] lemma fhtwTreeGraph_adj_inl_inr (L : ℕ) (v : Fourier.HaarDetailIdx L)
    (w : Fourier.HaarDetailIdx (L - 1)) :
    (fhtwTreeGraph L).Adj (Sum.inl v) (Sum.inr w) ↔ fhtwInc w v := Iff.rfl
@[simp, grind =] lemma fhtwTreeGraph_adj_inr_inl (L : ℕ) (w : Fourier.HaarDetailIdx (L - 1))
    (v : Fourier.HaarDetailIdx L) :
    (fhtwTreeGraph L).Adj (Sum.inr w) (Sum.inl v) ↔ fhtwInc w v := Iff.rfl
@[simp] lemma not_fhtwTreeGraph_adj_inl_inl (L : ℕ) (v₁ v₂ : Fourier.HaarDetailIdx L) :
    ¬ (fhtwTreeGraph L).Adj (Sum.inl v₁) (Sum.inl v₂) := id
@[simp] lemma not_fhtwTreeGraph_adj_inr_inr (L : ℕ) (w₁ w₂ : Fourier.HaarDetailIdx (L - 1)) :
    ¬ (fhtwTreeGraph L).Adj (Sum.inr w₁) (Sum.inr w₂) := id

/-- Exact neighbor finset of every internal vertex `Sum.inr w`. -/
theorem neighborFinset_fhtwTreeGraph_inr (L : ℕ) (w : Fourier.HaarDetailIdx (L - 1)) :
    (fhtwTreeGraph L).neighborFinset (Sum.inr w) =
      {Sum.inl (fhtwParentExt w), Sum.inl (fhtwLeftChildExt w), Sum.inl (fhtwRightChildExt w)} := by
  ext x; rw [SimpleGraph.mem_neighborFinset]
  cases x with
  | inl v => simp [fhtwInc_def]
  | inr w' => simp

/-- Every internal vertex `w_{k, l}` in `fhtwTreeGraph L` has degree `3`. -/
@[simp] theorem degree_fhtwTreeGraph_inr (L : ℕ) (w : Fourier.HaarDetailIdx (L - 1)) :
    (fhtwTreeGraph L).degree (Sum.inr w) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_fhtwTreeGraph_inr]
  have h12 : (Sum.inl (fhtwParentExt w) : FHTWVertex L) ≠ Sum.inl (fhtwLeftChildExt w) :=
    fun h ↦ fhtwParentExt_ne_leftChildExt w (Sum.inl.inj h)
  have h13 : (Sum.inl (fhtwParentExt w) : FHTWVertex L) ≠ Sum.inl (fhtwRightChildExt w) :=
    fun h ↦ fhtwParentExt_ne_rightChildExt w (Sum.inl.inj h)
  have h23 : (Sum.inl (fhtwLeftChildExt w) : FHTWVertex L) ≠ Sum.inl (fhtwRightChildExt w) :=
    fun h ↦ fhtwLeftChildExt_ne_rightChildExt w (Sum.inl.inj h)
  simp [h12, h13, h23]

private lemma fhtwInc_iff_cases {L : ℕ} (w : Fourier.HaarDetailIdx (L - 1))
    (v : Fourier.HaarDetailIdx L) :
    fhtwInc w v ↔
      (w.1.1 = v.1.1 ∧ w.2.1 = v.2.1) ∨ (w.1.1 + 1 = v.1.1 ∧ w.2.1 = v.2.1 / 2) := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, by dsimp [fhtwLeftChildExt]; omega⟩
    · exact Or.inr ⟨rfl, by dsimp [fhtwRightChildExt]; omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (haarIdx_ext h1.symm h2.symm)
    · by_cases heven : v.2.1 % 2 = 0
      · exact Or.inr (Or.inl (haarIdx_ext h1.symm (by dsimp [fhtwLeftChildExt]; omega)))
      · exact Or.inr (Or.inr (haarIdx_ext h1.symm (by dsimp [fhtwRightChildExt]; omega)))

/-- For `L = 1`, the unique external vertex has degree `0`. -/
theorem degree_fhtwTreeGraph_one (v : Fourier.HaarDetailIdx 1) :
    (fhtwTreeGraph 1).degree (Sum.inl v) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro (v' | ⟨l, _⟩) h
  · exact not_fhtwTreeGraph_adj_inl_inl 1 v v' ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
  · exact Fin.elim0 l

/-- For `2 ≤ L`, the coarsest external root node `v_{0, 0}` has degree `1`. -/
theorem degree_fhtwTreeGraph_inl_root {L : ℕ} (hL : 2 ≤ L)
    (v : Fourier.HaarDetailIdx L) (hv : v.1.1 = 0) :
    (fhtwTreeGraph L).degree (Sum.inl v) = 1 := by
  let w0 : Fourier.HaarDetailIdx (L - 1) :=
    ⟨⟨0, by omega⟩, ⟨v.2.1, by simpa using haarIdx_snd_lt_one v hv⟩⟩
  have hnb : (fhtwTreeGraph L).neighborFinset (Sum.inl v) = {Sum.inr w0} := by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases x with
    | inl v' => simp
    | inr w =>
      rw [fhtwTreeGraph_adj_inl_inr, fhtwInc_iff_cases]
      refine ⟨?_, fun hx ↦ by
        obtain rfl := Sum.inr.inj hx; exact Or.inl ⟨by dsimp [w0]; omega, rfl⟩⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact congrArg Sum.inr (haarIdx_ext (by dsimp [w0]; omega) h2)
      · omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Every intermediate external vertex (`0 < l < L - 1`) has degree `2`. -/
theorem degree_fhtwTreeGraph_inl_mid {L : ℕ} (v : Fourier.HaarDetailIdx L)
    (hv0 : 0 < v.1.1) (hvtop : v.1.1 + 1 < L) : (fhtwTreeGraph L).degree (Sum.inl v) = 2 := by
  let wDown : Fourier.HaarDetailIdx (L - 1) := ⟨⟨v.1.1, by omega⟩, v.2⟩
  let wUp : Fourier.HaarDetailIdx (L - 1) :=
    ⟨⟨v.1.1 - 1, by omega⟩, ⟨v.2.1 / 2, div_two_lt_two_pow_sub v hv0⟩⟩
  have hne : (Sum.inr wDown : FHTWVertex L) ≠ Sum.inr wUp := by
    intro h; have h1 := congrArg (fun x ↦ x.1.1) (Sum.inr.inj h); dsimp [wDown, wUp] at h1; omega
  have hnb : (fhtwTreeGraph L).neighborFinset (Sum.inl v) = {Sum.inr wDown, Sum.inr wUp} := by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl v' => simp
    | inr w =>
      rw [fhtwTreeGraph_adj_inl_inr, fhtwInc_iff_cases]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl (congrArg Sum.inr (haarIdx_ext h1 h2))
        · exact Or.inr (congrArg Sum.inr (haarIdx_ext (by dsimp [wUp]; omega) h2))
      · rintro (hx | hx)
        · obtain rfl := Sum.inr.inj hx; exact Or.inl ⟨rfl, rfl⟩
        · obtain rfl := Sum.inr.inj hx; exact Or.inr ⟨by dsimp [wUp]; omega, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

/-- For `2 ≤ L`, every finest-scale external leaf vertex (`l = L - 1`) has degree `1`. -/
theorem degree_fhtwTreeGraph_inl_leaf {L : ℕ} (hL : 2 ≤ L) (v : Fourier.HaarDetailIdx L)
    (hv : v.1.1 = L - 1) : (fhtwTreeGraph L).degree (Sum.inl v) = 1 := by
  have hv0 : 0 < v.1.1 := by omega
  let wUp : Fourier.HaarDetailIdx (L - 1) :=
    ⟨⟨v.1.1 - 1, by omega⟩, ⟨v.2.1 / 2, div_two_lt_two_pow_sub v hv0⟩⟩
  have hnb : (fhtwTreeGraph L).neighborFinset (Sum.inl v) = {Sum.inr wUp} := by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases x with
    | inl v' => simp
    | inr w =>
      rw [fhtwTreeGraph_adj_inl_inr, fhtwInc_iff_cases]
      refine ⟨?_, fun hx ↦ by
        obtain rfl := Sum.inr.inj hx; exact Or.inr ⟨by dsimp [wUp]; omega, rfl⟩⟩
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · have := w.1.2; omega
      · exact congrArg Sum.inr (haarIdx_ext (by dsimp [wUp]; omega) h2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Explicit edge constructor pairing each internal node `w` with its `3` incident edges. -/
def fhtwEdgeMap (L : ℕ) (p : Fourier.HaarDetailIdx (L - 1) × Fin 3) :
    (fhtwTreeGraph L).edgeSet :=
  match p.2 with
  | ⟨0, _⟩ => ⟨s(Sum.inr p.1, Sum.inl (fhtwParentExt p.1)),
      (fhtwTreeGraph_adj_inr_inl L p.1 _).mpr (Or.inl rfl)⟩
  | ⟨1, _⟩ => ⟨s(Sum.inr p.1, Sum.inl (fhtwLeftChildExt p.1)),
      (fhtwTreeGraph_adj_inr_inl L p.1 _).mpr (Or.inr (Or.inl rfl))⟩
  | ⟨2, _⟩ => ⟨s(Sum.inr p.1, Sum.inl (fhtwRightChildExt p.1)),
      (fhtwTreeGraph_adj_inr_inl L p.1 _).mpr (Or.inr (Or.inr rfl))⟩

/-- `fhtwEdgeMap L` is injective. -/
theorem fhtwEdgeMap_injective (L : ℕ) : Function.Injective (fhtwEdgeMap L) := by
  rintro ⟨w₁, j₁⟩ ⟨w₂, j₂⟩ h; have hs := congrArg Subtype.val h
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [fhtwEdgeMap, Sym2.eq_iff, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, false_and, or_false] at hs
  · exact Prod.ext hs.1 rfl
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwParentExt_ne_leftChildExt w₁ heq).elim
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwParentExt_ne_rightChildExt w₁ heq).elim
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwParentExt_ne_leftChildExt w₁ heq.symm).elim
  · exact Prod.ext hs.1 rfl
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwLeftChildExt_ne_rightChildExt w₁ heq).elim
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwParentExt_ne_rightChildExt w₁ heq.symm).elim
  · obtain ⟨rfl, heq⟩ := hs; exact (fhtwLeftChildExt_ne_rightChildExt w₁ heq.symm).elim
  · exact Prod.ext hs.1 rfl

/-- `fhtwEdgeMap L` is surjective onto `(fhtwTreeGraph L).edgeSet`. -/
theorem fhtwEdgeMap_surjective (L : ℕ) : Function.Surjective (fhtwEdgeMap L) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    cases x with
    | inl v =>
      cases y with
      | inl v' => exact False.elim (not_fhtwTreeGraph_adj_inl_inl L v v' he)
      | inr w =>
        rcases (fhtwTreeGraph_adj_inl_inr L v w).mp he with rfl | rfl | rfl
        · exact ⟨(w, 0), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(w, 1), Subtype.ext Sym2.eq_swap⟩
        · exact ⟨(w, 2), Subtype.ext Sym2.eq_swap⟩
    | inr w =>
      cases y with
      | inl v =>
        rcases (fhtwTreeGraph_adj_inr_inl L w v).mp he with rfl | rfl | rfl
        · exact ⟨(w, 0), rfl⟩
        · exact ⟨(w, 1), rfl⟩
        · exact ⟨(w, 2), rfl⟩
      | inr w' => exact False.elim (not_fhtwTreeGraph_adj_inr_inr L w w' he)

/-- Explicit bijection between `Fourier.HaarDetailIdx (L - 1) × Fin 3` and
`(fhtwTreeGraph L).edgeSet`. -/
noncomputable def fhtwEdgeEquiv (L : ℕ) :
    Fourier.HaarDetailIdx (L - 1) × Fin 3 ≃ (fhtwTreeGraph L).edgeSet :=
  Equiv.ofBijective (fhtwEdgeMap L) ⟨fhtwEdgeMap_injective L, fhtwEdgeMap_surjective L⟩

/-- Exact edge count of `fhtwTreeGraph L`: `3 * (2^(L - 1) - 1)`. -/
@[simp] theorem card_edgeFinset_fhtwTreeGraph (L : ℕ) :
    (fhtwTreeGraph L).edgeFinset.card = 3 * (2 ^ (L - 1) - 1) := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (fhtwEdgeEquiv L),
    Fintype.card_prod, Fourier.card_haarDetailIdx, Fintype.card_fin, mul_comm]

/-- For every `1 ≤ L`, `(fhtwTreeGraph L).edgeFinset.card + 1 = Fintype.card (FHTWVertex L)`. -/
theorem card_edgeFinset_add_one_fhtwTreeGraph {L : ℕ} (hL : 1 ≤ L) :
    (fhtwTreeGraph L).edgeFinset.card + 1 = Fintype.card (FHTWVertex L) := by
  rw [card_edgeFinset_fhtwTreeGraph, card_fhtwVertex]
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow; omega

/-- Every `L`-level FHT-W graph with `1 ≤ L` is connected. -/
theorem connected_fhtwTreeGraph {L : ℕ} (hL : 1 ≤ L) : (fhtwTreeGraph L).Connected := by
  let rootIdx : Fourier.HaarDetailIdx L := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
  let root : FHTWVertex L := Sum.inl rootIdx
  have hreach_ext : ∀ (n : ℕ) (v : Fourier.HaarDetailIdx L), v.1.1 = n →
      (fhtwTreeGraph L).Reachable root (Sum.inl v) := by
    intro n; induction n with
    | zero =>
      intro v hv
      have hroot : v = rootIdx :=
        haarIdx_ext hv (by have := haarIdx_snd_lt_one v hv; dsimp [rootIdx]; omega)
      rw [hroot]
    | succ n ih =>
      intro v hv; have hnL : n + 1 < L := hv ▸ v.1.2
      have hdiv : v.2.1 / 2 < 2 ^ n := by simpa [hv] using div_two_lt_two_pow_sub v (by omega)
      let w : Fourier.HaarDetailIdx (L - 1) := ⟨⟨n, by omega⟩, ⟨v.2.1 / 2, hdiv⟩⟩
      have h1 := ih (fhtwParentExt w) rfl
      have h2 : (fhtwTreeGraph L).Adj (Sum.inl (fhtwParentExt w)) (Sum.inr w) :=
        (fhtwTreeGraph_adj_inl_inr L _ w).mpr (Or.inl rfl)
      have h3 : (fhtwTreeGraph L).Adj (Sum.inr w) (Sum.inl v) :=
        (fhtwTreeGraph_adj_inr_inl L w v).mpr ((fhtwInc_iff_cases w v).mpr (Or.inr ⟨hv.symm, rfl⟩))
      exact (h1.trans h2.reachable).trans h3.reachable
  have hreach_all : ∀ x : FHTWVertex L, (fhtwTreeGraph L).Reachable root x := by
    rintro (v | w)
    · exact hreach_ext v.1.1 v rfl
    · have h2 : (fhtwTreeGraph L).Adj (Sum.inl (fhtwParentExt w)) (Sum.inr w) :=
        (fhtwTreeGraph_adj_inl_inr L _ w).mpr (Or.inl rfl)
      exact (hreach_ext w.1.1 (fhtwParentExt w) rfl).trans h2.reachable
  have : Nonempty (FHTWVertex L) := ⟨root⟩
  exact ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y)⟩

/-- Every `L`-level FHT-W graph with `1 ≤ L` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_fhtwTreeGraph {L : ℕ} (hL : 1 ≤ L) : (fhtwTreeGraph L).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_fhtwTreeGraph hL, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact card_edgeFinset_add_one_fhtwTreeGraph hL

/-- Sharp characterization: `fhtwTreeGraph L` is a tree iff `1 ≤ L`. -/
@[simp] theorem isTree_fhtwTreeGraph_iff {L : ℕ} : (fhtwTreeGraph L).IsTree ↔ 1 ≤ L := by
  refine ⟨fun h ↦ ?_, isTree_fhtwTreeGraph⟩
  by_contra h0; obtain rfl : L = 0 := by omega
  obtain ⟨x⟩ := h.connected.nonempty; rcases x with ⟨l, _⟩ | ⟨l, _⟩ <;> exact Fin.elim0 l

/-- For every `L : ℕ` (including `L = 0`), `fhtwTreeGraph L` is acyclic. -/
theorem isAcyclic_fhtwTreeGraph (L : ℕ) : (fhtwTreeGraph L).IsAcyclic := by
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · have : IsEmpty (FHTWVertex 0) := ⟨by rintro (⟨l, _⟩ | ⟨l, _⟩) <;> exact Fin.elim0 l⟩
    exact SimpleGraph.IsAcyclic.of_subsingleton
  · exact (isTree_fhtwTreeGraph hpos).isAcyclic

/-- Edge-cut partition of `fhtwTreeGraph L` via `SimpleGraph.edgeSide`. -/
theorem fhtwTreeGraph_edgeSide_partition {L : ℕ} {u v : FHTWVertex L}
    (hadj : (fhtwTreeGraph L).Adj u v) :
    u ∈ (fhtwTreeGraph L).edgeSide u v ∧ v ∉ (fhtwTreeGraph L).edgeSide u v ∧
      Disjoint ((fhtwTreeGraph L).edgeSide u v) ((fhtwTreeGraph L).edgeSide v u) ∧
      ((fhtwTreeGraph L).edgeSide u v)ᶜ = (fhtwTreeGraph L).edgeSide v u := by
  have hL : 1 ≤ L := by
    by_contra h0; obtain rfl : L = 0 := by omega
    rcases u with ⟨l, _⟩ | ⟨l, _⟩ <;> exact Fin.elim0 l
  have htree := isTree_fhtwTreeGraph hL
  have hbr : (fhtwTreeGraph L).IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hadj
  exact ⟨SimpleGraph.self_mem_edgeSide _ u v, hbr.notMem_edgeSide, hbr.disjoint_edgeSide,
    hbr.compl_edgeSide htree.connected.preconnected⟩

end FHTWTree

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `affineNormalize` box containment on
`Fin 2`. -/
theorem witness_affineNormalize_fin2 :
    let μ : Fin 2 → ℝ := ![1, -2]
    let σ : Fin 2 → ℝ := ![2, 4]
    affineNormalize μ σ (9 / 10) ![3, -6] ∈
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) ∧
      affineNormalize μ σ (9 / 10) ![4, -2] ∉
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) := by
  intro μ σ
  have h910 : (0 : ℝ) < 9 / 10 := by norm_num
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  rw [show (-9 / 10 : ℝ) = -(9 / 10) by ring,
    affineNormalize_mem_pi_Icc_iff h910 hσ, affineNormalize_mem_pi_Icc_iff h910 hσ]
  refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> norm_num [μ, σ]
  · have h0 := h 0; norm_num [μ, σ] at h0

/-- Explicit non-uniform 1D pipeline witness at `L = 1` (`Fin 2`). -/
theorem witness_pipeline1D_L1 :
    let π : Convexity.openSimplex (Fin (2 ^ 1)) :=
      ⟨![(2 / 3 : ℝ), 1 / 3], by
        refine Convexity.mem_openSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> norm_num
        · change ∑ i : Fin 2, (![(2 / 3 : ℝ), 1 / 3]) i = 1; rw [Fin.sum_univ_two]; norm_num⟩
    simplexToWavelet1D 1 π ⟨0, ⟨0, by norm_num⟩⟩ = Real.log 2 / Real.sqrt 2 ∧
      simplexToWavelet1D 1 π ≠ 0 ∧
      normWaveletToSimplex1D 1 0 (fun _ ↦ 2) (9 / 10)
        (simplexToNormWavelet1D 1 0 (fun _ ↦ 2) (9 / 10) π) = π := by
  intro π
  have hdet : simplexToWavelet1D 1 π ⟨0, ⟨0, by norm_num⟩⟩ = Real.log 2 / Real.sqrt 2 := by
    rw [simplexToWavelet1D_eq_haarDWT1DDetail]
    change Fourier.haarDWT1DDetail 1 (Convexity.centeredLogRatio π.1)
      ⟨Fin.last 0, ⟨0, by norm_num⟩⟩ = Real.log 2 / Real.sqrt 2
    rw [Fourier.haarDWT1DDetail_last, Fourier.haarStepDetail_apply]
    change (Convexity.centeredLogRatio π.1 0 - Convexity.centeredLogRatio π.1 1) /
      Real.sqrt 2 = Real.log 2 / Real.sqrt 2
    rw [Convexity.centeredLogRatio_apply, Convexity.centeredLogRatio_apply]
    have h0 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h1 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by simp
    change ((Real.log (2 / 3 : ℝ) - _) - (Real.log (1 / 3 : ℝ) - _)) / Real.sqrt 2 = _
    rw [h0, h1]; ring
  refine ⟨hdet, ?_,
    normWaveletToSimplex1D_simplexToNormWavelet1D 1 (by norm_num) (fun _ ↦ by norm_num) π⟩
  intro hzero; have h0 := congr_fun hzero ⟨0, ⟨0, by norm_num⟩⟩; rw [hdet, Pi.zero_apply] at h0
  exact (div_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr two_pos)).ne' h0

/-- Explicit 2D pipeline witness at `k = 1` (`Fin 2 × Fin 2`, `d = 4`). -/
theorem witness_pipeline2D_k1 :
    simplexToWavelet2D 1 (uniformSimplex2D 1) = 0 ∧
      simplexToNormWavelet2D 1 0 (fun _ ↦ 4) (9 / 10) (uniformSimplex2D 1) ∈
        Set.pi Set.univ (fun _ ↦ Set.Icc (-9 / 10 : ℝ) (9 / 10)) ∧
      Fintype.card (Fourier.HaarDetailIdx (2 * 1)) = 3 := by
  refine ⟨simplexToWavelet2D_uniform 1, ?_, by rw [Fourier.card_haarDetailIdx]; norm_num⟩
  rw [simplexToNormWavelet2D_def, simplexToWavelet2D_uniform, affineNormalize_self]
  exact fun _ _ ↦ ⟨by norm_num, by norm_num⟩

/-- Negative witness at `L = 0`: `fhtwTreeGraph 0` is acyclic and not a tree. -/
theorem witness_fhtwTreeGraph_L0 :
    ¬ (fhtwTreeGraph 0).IsTree ∧ (fhtwTreeGraph 0).IsAcyclic ∧
      Fintype.card (FHTWVertex 0) = 0 ∧ (fhtwTreeGraph 0).edgeFinset.card = 0 := by
  refine ⟨by simp, isAcyclic_fhtwTreeGraph 0, ?_, by simp⟩; rw [card_fhtwVertex]; norm_num

/-- Concrete FHT-W tree witness at `L = 3` (`7` external, `3` internal, `10` vertices, `9` edges).
-/
theorem witness_fhtwTreeGraph_L3 :
    (fhtwTreeGraph 3).IsTree ∧ (fhtwExtFinset 3).card = 7 ∧ (fhtwIntFinset 3).card = 3 ∧
      Fintype.card (FHTWVertex 3) = 10 ∧ (fhtwTreeGraph 3).edgeFinset.card = 9 := by
  refine ⟨isTree_fhtwTreeGraph (by norm_num), by simp, by simp, ?_, by simp⟩
  rw [card_fhtwVertex]; norm_num

/-- Concrete FHT-W tree witness at `L = 4` (`15` external, `7` internal, `22` vertices, `21` edges).
-/
theorem witness_fhtwTreeGraph_L4 :
    (fhtwTreeGraph 4).IsTree ∧ (fhtwExtFinset 4).card = 15 ∧ (fhtwIntFinset 4).card = 7 ∧
      Fintype.card (FHTWVertex 4) = 22 ∧ (fhtwTreeGraph 4).edgeFinset.card = 21 := by
  refine ⟨isTree_fhtwTreeGraph (by norm_num), by simp, by simp, ?_, by simp⟩
  rw [card_fhtwVertex]; norm_num

/-- Concrete FHT-W tree witness at `L = 6` matching the `d = 64` 1D (`L = 6`) and 2D (`k = 3`)
experimental architecture (`63` external, `31` internal, `94` vertices, `93` edges). -/
theorem witness_fhtwTreeGraph_L6 :
    (fhtwTreeGraph 6).IsTree ∧ (fhtwExtFinset 6).card = 63 ∧ (fhtwIntFinset 6).card = 31 ∧
      Fintype.card (FHTWVertex 6) = 94 ∧ (fhtwTreeGraph 6).edgeFinset.card = 93 := by
  refine ⟨isTree_fhtwTreeGraph (by norm_num), by simp, by simp, ?_, by simp⟩
  rw [card_fhtwVertex]; norm_num

end Witnesses

end Papers.arxiv_2503_22816
