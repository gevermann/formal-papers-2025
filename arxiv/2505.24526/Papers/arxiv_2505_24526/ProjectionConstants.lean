module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ChalmersMetcalf
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Papers.arxiv_2505_24526.Defs

/-!
# Balanced Zonotopes and Maximal Projection Constant Invariants

This module defines the `𝕜`-balanced zonotope $Z(x_1, \dots, x_N)$, proves the explicit
linear-combination characterization of the absolutely convex hull `convexHull ℝ (balancedHull 𝕜 s)`
over any `RCLike` scalar field `𝕜`, and introduces the maximal absolute, maximal relative, and
quasimaximal relative projection constants $\lambda_{\mathbb{K}}(n)$, $\lambda_{\mathbb{K}}(n, N)$,
and $\mu_{\mathbb{K}}(n, N)$ for Tomasz Kobos, *Spaces with the maximal projection constant
revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms.

The absolutely convex hull $\mathrm{absconv}(C)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is
represented canonically as `convexHull ℝ (balancedHull 𝕜 C)`, which coincides with
`absConvexHull ℝ C` over `ℝ` while avoiding any `[PartialOrder 𝕜]` assumption on complex scalars.

## Main declarations

- `Papers.arxiv_2505_24526.mem_convexHull_balancedHull_fintype_iff`: characterization of
  `convexHull ℝ (balancedHull 𝕜 (Set.range v))` as
  $\{\sum_i \alpha_i v_i : \sum_i |\alpha_i| \le 1\}$.
- `Papers.arxiv_2505_24526.balancedZonotope`: the `𝕜`-balanced zonotope
  $Z(x_1, \dots, x_N) = \{ \sum_{i=1}^N a_i x_i : |a_i| \le 1 \}$, proved compact, convex, and
  `𝕜`-balanced, and bridged to `Convex.zonotope` over `ℝ`.
- `Papers.arxiv_2505_24526.maxProjectionConstant`: maximal absolute projection constant
  $\lambda_{\mathbb{K}}(n)$ across `n`-dimensional normed spaces over `𝕜`.
- `Papers.arxiv_2505_24526.maxRelProjectionConstant`: maximal relative projection constant
  $\lambda_{\mathbb{K}}(n, N)$ across `n`-dimensional subspaces of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)`.
- `Papers.arxiv_2505_24526.quasimaxRelProjectionConstant`: quasimaximal relative projection
  constant $\mu_{\mathbb{K}}(n, N)$ across `1`-tight frames of length `N` in
  `EuclideanSpace 𝕜 (Fin n)`.
- `Papers.arxiv_2505_24526.maxProjectionConstant_real_eq_maxProjConst`,
  `Papers.arxiv_2505_24526.maxRelProjectionConstant_real_eq_maxRelProjConst`: real-scalar
  identifications with `NormedSpace.maxProjConst` and `NormedSpace.maxRelProjConst`.
- `Papers.arxiv_2505_24526.exists_chalmersMetcalf_piLp_top`,
  `Papers.arxiv_2505_24526.norm_trace_le_relativeProjectionConstant_piLp_top`,
  `Papers.arxiv_2505_24526.re_trace_le_relativeProjectionConstant_piLp_top`,
  `Papers.arxiv_2505_24526.norm_trace_le_relativeProjectionConstant_lp_top_of_finset`,
  `Papers.arxiv_2505_24526.trace_mapQ_eq_trace_of_le_ker`: 1-to-1 recalls of Lemma 3.4 and
  Lemma 3.6 from `PaperLib.Analysis.BanachLocalTheory.ChalmersMetcalf`.

## Source correspondence

Corresponds to Section 1, Remark 2.1, Lemma 3.4, and Lemma 3.6 of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`):
- Absolutely convex hull $\mathrm{absconv}(C)$ (lines 87–88):
  `mem_convexHull_balancedHull_fintype_iff`, `convexHull_balancedHull_real_eq_absConvexHull`.
- Balanced zonotope $Z(x_1, \dots, x_N)$ (lines 133–134): `balancedZonotope`,
  `balancedZonotope_real_eq_translate_zonotope`.
- Maximal absolute projection constant $\lambda_{\mathbb{K}}(n)$ (line 72):
  `maxProjectionConstant`, `le_maxProjectionConstant_of_finrank_eq`, `maxProjectionConstant_le_iff`.
- Maximal and quasimaximal relative projection constants $\lambda_{\mathbb{K}}(n, N)$ and
  $\mu_{\mathbb{K}}(n, N)$ (`\label{remprojconst}`, lines 287–303): `maxRelProjectionConstant`,
  `maxRelProjectionConstant_mono`, `quasimaxRelProjectionConstant`.
- Lemma 3.4 (`\label{lemcm}`, lines 429–434) and Lemma 3.6 (`\label{lemtrace}`, lines 491–494):
  `exists_chalmersMetcalf_piLp_top`, `norm_trace_le_relativeProjectionConstant_piLp_top`,
  `re_trace_le_relativeProjectionConstant_piLp_top`,
  `norm_trace_le_relativeProjectionConstant_lp_top_of_finset`, `trace_mapQ_eq_trace_of_le_ker`.

## Formalization notes

None in this module (see `ChalmersMetcalfRemark.lean` for Remark 3.5 on $\ell_\infty(\mathbb{N})$).
-/

public section

namespace Papers.arxiv_2505_24526

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Pointwise

universe u

/-! ### 1. Absolutely Convex Hulls (`convexHull ℝ (balancedHull 𝕜 s)`) and Balanced Zonotopes -/

section BalancedZonotope

/-- Over `ℝ`, `convexHull ℝ (balancedHull ℝ s)` coincides with `absConvexHull ℝ s`. -/
theorem convexHull_balancedHull_real_eq_absConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) :
    convexHull ℝ (balancedHull ℝ s) = absConvexHull ℝ s := by
  rw [absConvexHull_eq_convexHull_balancedHull]

/-- Explicit linear-combination formula for the absolutely convex hull
`convexHull ℝ (balancedHull 𝕜 (Set.range v))` of a nonempty finite family `v : ι → E` over any
`RCLike` scalar field `𝕜`:
$y \in \mathrm{absconv}(v) \iff \exists \alpha : \iota \to \mathbb{K}, \sum_i \|\alpha_i\| \le 1
\wedge \sum_i \alpha_i v_i = y$. -/
theorem mem_convexHull_balancedHull_fintype_iff {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {ι : Type*} [Fintype ι]
    [Nonempty ι] {v : ι → E} {y : E} :
    y ∈ convexHull ℝ (balancedHull 𝕜 (Set.range v)) ↔
      ∃ α : ι → 𝕜, (∑ i : ι, ‖α i‖) ≤ 1 ∧ ∑ i : ι, α i • v i = y := by
  classical
  let T : Set E := {z : E | ∃ α : ι → 𝕜, (∑ i : ι, ‖α i‖) ≤ 1 ∧ ∑ i : ι, α i • v i = z}
  have hT_conv : Convex ℝ T := by
    rintro z₁ ⟨α₁, hα₁, rfl⟩ z₂ ⟨α₂, hα₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ (a : 𝕜) * α₁ i + (b : 𝕜) * α₂ i, ?_, ?_⟩
    · calc ∑ i : ι, ‖(a : 𝕜) * α₁ i + (b : 𝕜) * α₂ i‖
          ≤ ∑ i : ι, (‖(a : 𝕜) * α₁ i‖ + ‖(b : 𝕜) * α₂ i‖) :=
            Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
        _ = a * (∑ i : ι, ‖α₁ i‖) + b * (∑ i : ι, ‖α₂ i‖) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
            · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg ha]
            · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  have hbal_sub : balancedHull 𝕜 (Set.range v) ⊆ T := by
    intro z hz
    rw [balancedHull_eq_iUnion] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨c, hc, _, ⟨i₀, rfl⟩, rfl⟩
    refine ⟨Pi.single i₀ c, ?_, ?_⟩
    · rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
      simpa using hc
    · rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
      simp
  refine ⟨fun hy ↦ convexHull_min hbal_sub hT_conv hy, ?_⟩
  rintro ⟨α, hα, rfl⟩
  let i₀ : ι := Classical.arbitrary ι
  let w : Option ι → ℝ := fun o ↦ match o with
    | none => 1 - ∑ i : ι, ‖α i‖
    | some i => ‖α i‖
  let z : Option ι → E := fun o ↦ match o with
    | none => 0
    | some i => star (scalarSign (α i)) • v i
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w o := by
    rintro (_ | i) _
    · dsimp [w]; linarith
    · exact norm_nonneg (α i)
  have hw1 : ∑ o ∈ (Finset.univ : Finset (Option ι)), w o = 1 := by
    rw [Fintype.sum_option]
    dsimp [w]
    linarith
  have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option ι)),
      z o ∈ convexHull ℝ (balancedHull 𝕜 (Set.range v)) := by
    rintro (_ | i) _ <;> apply subset_convexHull ℝ (balancedHull 𝕜 (Set.range v))
    · rw [balancedHull_eq_iUnion]
      exact Set.mem_iUnion₂.mpr ⟨0, by simp, v i₀, ⟨i₀, rfl⟩, zero_smul 𝕜 (v i₀)⟩
    · rw [balancedHull_eq_iUnion]
      exact Set.mem_iUnion₂.mpr
        ⟨star (scalarSign (α i)), by rw [norm_star]; exact norm_scalarSign_le_one (α i),
          v i, ⟨i, rfl⟩, rfl⟩
  have hcm := (convex_convexHull ℝ (balancedHull 𝕜 (Set.range v))).sum_mem hw0 hw1 hz_mem
  have hsum_eq : ∑ o ∈ (Finset.univ : Finset (Option ι)), w o • z o = ∑ i : ι, α i • v i := by
    rw [Fintype.sum_option]
    dsimp [w, z]
    rw [smul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraMap_smul 𝕜, RCLike.algebraMap_eq_ofReal, smul_smul, ← RCLike.star_def,
      norm_mul_star_scalarSign]
  rwa [hsum_eq] at hcm

/-- Compactness of `convexHull ℝ (balancedHull 𝕜 (Set.range v))` for a finite family in a
`𝕜`-normed space. -/
theorem isCompact_convexHull_balancedHull_range {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ι : Type*} [Finite ι] (v : ι → E) :
    IsCompact (convexHull ℝ (balancedHull 𝕜 (Set.range v))) := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : Set.range v = ∅ := Set.range_eq_empty v
    have hb : balancedHull 𝕜 (∅ : Set E) = ∅ := by
      rw [balancedHull_eq_iUnion]
      simp
    simp [hemp, hb]
  · let D : Set (ι → 𝕜) := {α : ι → 𝕜 | (∑ i : ι, ‖α i‖) ≤ 1}
    have hD_sub : D ⊆ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : 𝕜) 1 := by
      intro α hα i _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (α j)) (Finset.mem_univ i)).trans hα
    have hD_closed : IsClosed D :=
      isClosed_le (by fun_prop) continuous_const
    have hD_comp : IsCompact D :=
      (isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 1).of_isClosed_subset
        hD_closed hD_sub
    have hcont : Continuous (fun α : ι → 𝕜 ↦ ∑ i : ι, α i • v i) := by fun_prop
    have heq : convexHull ℝ (balancedHull 𝕜 (Set.range v)) =
        (fun α : ι → 𝕜 ↦ ∑ i : ι, α i • v i) '' D := by
      ext y
      rw [mem_convexHull_balancedHull_fintype_iff]
      simp [D]
    rw [heq]
    exact hD_comp.image hcont

/-- Every `convexHull ℝ (balancedHull 𝕜 s)` is `Balanced 𝕜`. -/
theorem balanced_convexHull_balancedHull {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (s : Set E) :
    Balanced 𝕜 (convexHull ℝ (balancedHull 𝕜 s)) := by
  intro c hc
  rw [← Set.image_smul]
  have hlin : (LinearMap.lsmul 𝕜 E c).restrictScalars ℝ '' convexHull ℝ (balancedHull 𝕜 s) =
      convexHull ℝ ((LinearMap.lsmul 𝕜 E c).restrictScalars ℝ '' balancedHull 𝕜 s) :=
    LinearMap.image_convexHull _ _
  change (LinearMap.lsmul 𝕜 E c).restrictScalars ℝ '' convexHull ℝ (balancedHull 𝕜 s) ⊆
    convexHull ℝ (balancedHull 𝕜 s)
  rw [hlin]
  refine convexHull_mono ?_
  change (fun x : E ↦ c • x) '' balancedHull 𝕜 s ⊆ balancedHull 𝕜 s
  rw [Set.image_smul]
  exact balancedHull.balanced s c hc

/-- The `𝕜`-balanced zonotope $Z(x_1, \dots, x_N) = \{ \sum_{i} a_i x_i : \|a_i\| \le 1 \}$, equal
to the Minkowski sum of the balanced disks $\mathrm{absconv}\{x_i\}$. -/
def balancedZonotope (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {ι : Type*} [Fintype ι] (x : ι → E) : Set E :=
  {y : E | ∃ a : ι → 𝕜, (∀ i, ‖a i‖ ≤ 1) ∧ ∑ i : ι, a i • x i = y}

theorem balancedZonotope_def (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] {ι : Type*} [Fintype ι] (x : ι → E) :
    balancedZonotope 𝕜 x =
      {y : E | ∃ a : ι → 𝕜, (∀ i, ‖a i‖ ≤ 1) ∧ ∑ i : ι, a i • x i = y} := by rfl

@[simp, grind =]
theorem mem_balancedZonotope_iff {𝕜 : Type*} [SeminormedRing 𝕜] {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] {ι : Type*} [Fintype ι] {x : ι → E} {y : E} :
    y ∈ balancedZonotope 𝕜 x ↔ ∃ a : ι → 𝕜, (∀ i, ‖a i‖ ≤ 1) ∧ ∑ i : ι, a i • x i = y := Iff.rfl

theorem zero_mem_balancedZonotope {𝕜 : Type*} [SeminormedRing 𝕜] {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] {ι : Type*} [Fintype ι] (x : ι → E) :
    (0 : E) ∈ balancedZonotope 𝕜 x :=
  ⟨0, fun _ ↦ by simp, by simp⟩

/-- Every `𝕜`-balanced zonotope is `Balanced 𝕜`. -/
theorem balanced_balancedZonotope {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] {ι : Type*} [Fintype ι] (x : ι → E) :
    Balanced 𝕜 (balancedZonotope 𝕜 x) := by
  rintro c hc _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨fun i ↦ c * a i, fun i ↦ ?_, ?_⟩
  · calc ‖c * a i‖ = ‖c‖ * ‖a i‖ := norm_mul c (a i)
      _ ≤ 1 * 1 := mul_le_mul hc (ha i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · dsimp only
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (a i) (x i)

/-- Every `𝕜`-balanced zonotope over an `RCLike` field is `Convex ℝ`. -/
theorem convex_balancedZonotope {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {ι : Type*} [Fintype ι] (x : ι → E) :
    Convex ℝ (balancedZonotope 𝕜 x) := by
  rintro y₁ ⟨a₁, ha₁, rfl⟩ y₂ ⟨a₂, ha₂, rfl⟩ u v hu hv huv
  refine ⟨fun i ↦ (u : 𝕜) * a₁ i + (v : 𝕜) * a₂ i, fun i ↦ ?_, ?_⟩
  · calc ‖(u : 𝕜) * a₁ i + (v : 𝕜) * a₂ i‖
        ≤ ‖(u : 𝕜) * a₁ i‖ + ‖(v : 𝕜) * a₂ i‖ := norm_add_le _ _
      _ = u * ‖a₁ i‖ + v * ‖a₂ i‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hu,
            abs_of_nonneg hv]
      _ ≤ u * 1 + v * 1 := by gcongr <;> [exact ha₁ i; exact ha₂ i]
      _ = 1 := by linarith
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]

/-- Compactness of `balancedZonotope 𝕜 x` in any topological module over an `RCLike` field. -/
theorem isCompact_balancedZonotope {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]
    {ι : Type*} [Fintype ι] (x : ι → E) :
    IsCompact (balancedZonotope 𝕜 x) := by
  let cube : Set (ι → 𝕜) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : 𝕜) 1
  have hcomp : IsCompact cube := isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 1
  have hcont : Continuous (fun a : ι → 𝕜 ↦ ∑ i : ι, a i • x i) := by fun_prop
  have heq : balancedZonotope 𝕜 x = (fun a : ι → 𝕜 ↦ ∑ i : ι, a i • x i) '' cube := by
    ext y
    simp [cube, Set.mem_pi]
  rw [heq]
  exact hcomp.image hcont

theorem image_linearMap_balancedZonotope {𝕜 : Type*} [SeminormedRing 𝕜] {E F : Type*}
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] {ι : Type*} [Fintype ι]
    (T : E →ₗ[𝕜] F) (x : ι → E) :
    T '' balancedZonotope 𝕜 x = balancedZonotope 𝕜 (T ∘ x) := by
  ext z
  simp only [Set.mem_image, mem_balancedZonotope_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by simp [map_sum]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨∑ i, a i • x i, ⟨a, ha, rfl⟩, by simp [map_sum]⟩

/-- Over `ℝ`, the `0`-symmetric zonotope `balancedZonotope ℝ x` is a translate of
`Convex.zonotope Finset.univ ((2 : ℝ) • x)`. -/
theorem balancedZonotope_real_eq_translate_zonotope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (x : ι → E) :
    balancedZonotope ℝ x =
      (fun y ↦ y - ∑ i : ι, x i) '' Convex.zonotope Finset.univ (fun i ↦ (2 : ℝ) • x i) := by
  ext z
  simp only [Set.mem_image, Convex.mem_zonotope_iff, Finset.mem_univ, forall_true_left,
    mem_balancedZonotope_iff, Real.norm_eq_abs]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨∑ i, ((a i + 1) / 2) • ((2 : ℝ) • x i),
      ⟨fun i ↦ (a i + 1) / 2, fun i ↦ ?_, rfl⟩, ?_⟩
    · have := abs_le.mp (ha i)
      constructor <;> linarith
    · rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      nth_rw 3 [← one_smul ℝ (x i)]
      rw [← add_smul]
      congr 1
      ring
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun i ↦ 2 * c i - 1,
      fun i ↦ abs_le.mpr ⟨by linarith [(hc i).1], by linarith [(hc i).2]⟩, ?_⟩
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [smul_smul]
    nth_rw 2 [← one_smul ℝ (x i)]
    rw [← add_smul]
    congr 1
    ring

end BalancedZonotope

/-! ### 2. Maximal Absolute, Relative, and Quasimaximal Projection Constants -/

section MaximalProjectionConstants

/-- The **maximal absolute projection constant** $\lambda_{\mathbb{K}}(n) \in \mathbb{R}$ among all
`n`-dimensional normed spaces over `𝕜` (canonically realized across `n`-dimensional subspaces of
`lp (fun _ : ℕ ↦ 𝕜) ∞`). -/
noncomputable def maxProjectionConstant (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
    FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
    r = (NormedSpace.projectionConstant 𝕜 Y).toReal}

theorem maxProjectionConstant_def (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    maxProjectionConstant 𝕜 n =
      sSup {r : ℝ | ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
        FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
        r = (NormedSpace.projectionConstant 𝕜 Y).toReal} := by rfl

private lemma nonempty_maxProjectionConstant_set (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    {r : ℝ | ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      r = (NormedSpace.projectionConstant 𝕜 Y).toReal}.Nonempty := by
  let e : Fin n → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun i ↦ lp.single ∞ (i : ℕ) (1 : 𝕜)
  have he_apply (j i : Fin n) : (e j : ℕ → 𝕜) (i : ℕ) = if j = i then 1 else 0 := by
    change Pi.single (M := fun _ : ℕ ↦ 𝕜) (j : ℕ) (1 : 𝕜) (i : ℕ) = if j = i then 1 else 0
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Pi.single_eq_of_ne (Fin.val_injective.ne (Ne.symm hji))]
  have hli : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (fun z : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ (z : ℕ → 𝕜) (i : ℕ)) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply, he_apply] at hi
    simpa using hi
  let Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := Submodule.span 𝕜 (Set.range e)
  have hfd : FiniteDimensional 𝕜 Y := Module.Finite.span_of_finite 𝕜 (Set.finite_range e)
  have hdim : Module.finrank 𝕜 Y = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨(NormedSpace.projectionConstant 𝕜 Y).toReal, Y, hfd, hdim, rfl⟩

private lemma bddAbove_maxProjectionConstant_set (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    BddAbove {r : ℝ | ∃ Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞),
      FiniteDimensional 𝕜 Y ∧ Module.finrank 𝕜 Y = n ∧
      r = (NormedSpace.projectionConstant 𝕜 Y).toReal} := by
  refine ⟨√n, ?_⟩
  rintro r ⟨Y, hfd, hdim, rfl⟩
  have _ : FiniteDimensional 𝕜 Y := hfd
  have hle := NormedSpace.projectionConstant_le_sqrt_finrank (𝕜 := 𝕜) Y
  rw [hdim] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg n))

/-- Every `n`-dimensional normed space `X : Type u` over `𝕜` has absolute projection constant at
most `maxProjectionConstant 𝕜 n`. -/
theorem le_maxProjectionConstant_of_finrank_eq {𝕜 : Type u} [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] {n : ℕ}
    (hdim : Module.finrank 𝕜 X = n) :
    (NormedSpace.projectionConstant 𝕜 X).toReal ≤ maxProjectionConstant 𝕜 n := by
  let j := NormedSpace.toLpNatTopLinearIsometry 𝕜 X
  let Y : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.range j.toLinearMap
  let U : X ≃ₗᵢ[𝕜] Y := j.equivRange
  have hfd : FiniteDimensional 𝕜 Y := Module.Finite.equiv U.toLinearEquiv
  have hdimY : Module.finrank 𝕜 Y = n := U.toLinearEquiv.finrank_eq.symm.trans hdim
  refine le_csSup (bddAbove_maxProjectionConstant_set 𝕜 n) ⟨Y, hfd, hdimY, ?_⟩
  rw [U.projectionConstant_eq]

/-- Universal upper-bound characterization of `maxProjectionConstant 𝕜 n` across all `n`-dimensional
normed spaces over `𝕜`. -/
theorem maxProjectionConstant_le_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} {c : ℝ} :
    maxProjectionConstant 𝕜 n ≤ c ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X],
        Module.finrank 𝕜 X = n → (NormedSpace.projectionConstant 𝕜 X).toReal ≤ c := by
  refine ⟨fun hle X _ _ _ hdim ↦ (le_maxProjectionConstant_of_finrank_eq X hdim).trans hle,
    fun h ↦ csSup_le (nonempty_maxProjectionConstant_set 𝕜 n) ?_⟩
  rintro r ⟨Y, hfd, hdim, rfl⟩
  exact @h Y _ _ hfd hdim

/-- Kadec–Snobar upper bound $\lambda_{\mathbb{K}}(n) \le \sqrt{n}$. -/
theorem maxProjectionConstant_le_sqrt (𝕜 : Type u) [RCLike 𝕜] (n : ℕ) :
    maxProjectionConstant 𝕜 n ≤ √n := by
  rw [maxProjectionConstant_le_iff]
  intro X _ _ _ hdim
  have hle := NormedSpace.projectionConstant_le_sqrt_finrank (𝕜 := 𝕜) X
  rw [hdim] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg n))

@[simp, grind =]
theorem maxProjectionConstant_zero (𝕜 : Type u) [RCLike 𝕜] :
    maxProjectionConstant 𝕜 0 = 0 := by
  refine le_antisymm (by simpa using maxProjectionConstant_le_sqrt 𝕜 0) ?_
  obtain ⟨r, Y, hfd, hdim, rfl⟩ := nonempty_maxProjectionConstant_set 𝕜 0
  have _ : FiniteDimensional 𝕜 Y := hfd
  have _ : Subsingleton Y := Module.finrank_zero_iff.mp hdim
  have h0 : (NormedSpace.projectionConstant 𝕜 Y).toReal = 0 := by simp
  exact h0 ▸ le_csSup (bddAbove_maxProjectionConstant_set 𝕜 0) ⟨Y, hfd, hdim, rfl⟩

theorem one_le_maxProjectionConstant (𝕜 : Type u) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ maxProjectionConstant 𝕜 n := by
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : 1 ≤ (NormedSpace.projectionConstant 𝕜 (EuclideanSpace 𝕜 (Fin n))).toReal := by
    have hlt := NormedSpace.projectionConstant_lt_top_of_finiteDimensional (𝕜 := 𝕜)
      (EuclideanSpace 𝕜 (Fin n))
    have hle := NormedSpace.one_le_projectionConstant (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin n))
    simpa using ENNReal.toReal_mono hlt.ne hle
  exact h1.trans (le_maxProjectionConstant_of_finrank_eq (EuclideanSpace 𝕜 (Fin n)) hdim)

@[simp, grind =]
theorem maxProjectionConstant_one (𝕜 : Type u) [RCLike 𝕜] :
    maxProjectionConstant 𝕜 1 = 1 :=
  le_antisymm (by simpa using maxProjectionConstant_le_sqrt 𝕜 1)
    (one_le_maxProjectionConstant 𝕜 le_rfl)

/-- The **maximal relative projection constant** $\lambda_{\mathbb{K}}(n, N) \in \mathbb{R}$
across all `n`-dimensional subspaces `Y` of `PiLp ∞ (fun _ : Fin N ↦ 𝕜)` (`n ≤ N`). -/
noncomputable def maxRelProjectionConstant (𝕜 : Type u) [RCLike 𝕜] (n N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
    Module.finrank 𝕜 Y = n ∧ r = Y.relativeProjectionConstant.toReal}

theorem maxRelProjectionConstant_def (𝕜 : Type u) [RCLike 𝕜] (n N : ℕ) :
    maxRelProjectionConstant 𝕜 n N =
      sSup {r : ℝ | ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
        Module.finrank 𝕜 Y = n ∧ r = Y.relativeProjectionConstant.toReal} := by rfl

theorem nonempty_maxRelProjectionConstant_set (𝕜 : Type u) [RCLike 𝕜] {n N : ℕ} (hN : n ≤ N) :
    {r : ℝ | ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
      Module.finrank 𝕜 Y = n ∧ r = Y.relativeProjectionConstant.toReal}.Nonempty := by
  let e : Fin n → PiLp ∞ (fun _ : Fin N ↦ 𝕜) :=
    fun i ↦ PiLp.single ∞ (Fin.castLE hN i) (1 : 𝕜)
  have he_apply (j i : Fin n) : (e j).ofLp (Fin.castLE hN i) = if j = i then 1 else 0 := by
    change Pi.single (M := fun _ : Fin N ↦ 𝕜) (Fin.castLE hN j) (1 : 𝕜) (Fin.castLE hN i) =
      if j = i then 1 else 0
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hli : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (fun z : PiLp ∞ (fun _ : Fin N ↦ 𝕜) ↦ z.ofLp (Fin.castLE hN i)) hc
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, he_apply] at hi
    simpa using hi
  let Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)) := Submodule.span 𝕜 (Set.range e)
  have hdim : Module.finrank 𝕜 Y = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨Y.relativeProjectionConstant.toReal, Y, hdim, rfl⟩

theorem bddAbove_maxRelProjectionConstant_set (𝕜 : Type u) [RCLike 𝕜] (n N : ℕ) :
    BddAbove {r : ℝ | ∃ Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜)),
      Module.finrank 𝕜 Y = n ∧ r = Y.relativeProjectionConstant.toReal} := by
  refine ⟨√n, ?_⟩
  rintro r ⟨Y, hdim, rfl⟩
  have hle := Y.relativeProjectionConstant_le_sqrt_finrank
  rw [hdim] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg n))

theorem le_maxRelProjectionConstant {𝕜 : Type u} [RCLike 𝕜] {n N : ℕ}
    (Y : Submodule 𝕜 (PiLp ∞ (fun _ : Fin N ↦ 𝕜))) (hdim : Module.finrank 𝕜 Y = n) :
    Y.relativeProjectionConstant.toReal ≤ maxRelProjectionConstant 𝕜 n N :=
  le_csSup (bddAbove_maxRelProjectionConstant_set 𝕜 n N) ⟨Y, hdim, rfl⟩

/-- Every `n`-dimensional subspace of `PiLp ∞ (Fin N)` has relative projection constant at most
`maxProjectionConstant 𝕜 n`, hence $\lambda_{\mathbb{K}}(n, N) \le \lambda_{\mathbb{K}}(n)$ for
`n ≤ N`. -/
theorem maxRelProjectionConstant_le_maxProjectionConstant (𝕜 : Type u) [RCLike 𝕜] {n N : ℕ}
    (hN : n ≤ N) :
    maxRelProjectionConstant 𝕜 n N ≤ maxProjectionConstant 𝕜 n := by
  refine csSup_le (nonempty_maxRelProjectionConstant_set 𝕜 hN) ?_
  rintro r ⟨Y, hdim, rfl⟩
  have heq : NormedSpace.projectionConstant 𝕜 Y = Y.relativeProjectionConstant := by
    simpa [Submodule.range_subtype] using
      NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top Y.subtypeₗᵢ
  rw [← heq]
  exact le_maxProjectionConstant_of_finrank_eq Y hdim

/-- Monotonicity $\lambda_{\mathbb{K}}(n, N) \le \lambda_{\mathbb{K}}(n, M)$ for `n ≤ N ≤ M`
(Remark 2.1, line 297). -/
theorem maxRelProjectionConstant_mono (𝕜 : Type u) [RCLike 𝕜] {n N M : ℕ} (hN : n ≤ N)
    (hNM : N ≤ M) :
    maxRelProjectionConstant 𝕜 n N ≤ maxRelProjectionConstant 𝕜 n M := by
  refine csSup_le (nonempty_maxRelProjectionConstant_set 𝕜 hN) ?_
  rintro r ⟨Y, hdim, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hn0 : n = 0 := by omega
    subst hn0
    have _ : Subsingleton Y := Module.finrank_zero_iff.mp hdim
    have hbot : Y = ⊥ := (Submodule.eq_bot_iff Y).mpr fun y hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : Y) 0)
    rw [hbot, Submodule.relativeProjectionConstant_bot, ENNReal.toReal_zero]
    have h0 : (⊥ : Submodule 𝕜 (PiLp ∞ (fun _ : Fin M ↦ 𝕜))).relativeProjectionConstant.toReal =
        0 := by simp
    exact h0 ▸ le_maxRelProjectionConstant ⊥ (by simp)
  · let padL : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜) :=
      { toFun := fun z ↦ WithLp.toLp ∞ fun j ↦
          if hj : j.1 < N then z ⟨j.1, hj⟩ else 0
        map_add' := fun x y ↦ by ext j; dsimp; split_ifs <;> simp
        map_smul' := fun c x ↦ by ext j; dsimp; split_ifs <;> simp }
    have hpad_norm : ∀ z : PiLp ∞ (fun _ : Fin N ↦ 𝕜), ‖padL z‖ = ‖z‖ := by
      intro z
      have _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
      have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
      refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun i ↦ ?_)
      · change ‖(if hj : j.1 < N then z.ofLp ⟨j.1, hj⟩ else 0)‖ ≤ ⨆ k : Fin N, ‖z.ofLp k‖
        split_ifs with hj
        · exact le_ciSup (Finite.bddAbove_range fun k : Fin N ↦ ‖z.ofLp k‖) ⟨j.1, hj⟩
        · rw [norm_zero]
          exact Real.iSup_nonneg fun k ↦ norm_nonneg _
      · have hiM : i.1 < M := by omega
        let j : Fin M := ⟨i.1, hiM⟩
        have hj : ‖(padL z).ofLp j‖ = ‖z.ofLp i‖ := by
          change ‖(if h : j.1 < N then z.ofLp ⟨j.1, h⟩ else 0)‖ = ‖z.ofLp i‖
          simp [j, i.2]
        exact hj ▸ le_ciSup (Finite.bddAbove_range fun k : Fin M ↦ ‖(padL z).ofLp k‖) j
    let pad : PiLp ∞ (fun _ : Fin N ↦ 𝕜) →ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜) :=
      { padL with norm_map' := hpad_norm }
    let jY : Y →ₗᵢ[𝕜] PiLp ∞ (fun _ : Fin M ↦ 𝕜) := pad.comp Y.subtypeₗᵢ
    let Y' : Submodule 𝕜 (PiLp ∞ (fun _ : Fin M ↦ 𝕜)) := LinearMap.range jY.toLinearMap
    have hdimY' : Module.finrank 𝕜 Y' = n :=
      jY.equivRange.toLinearEquiv.finrank_eq.symm.trans hdim
    have heqY : NormedSpace.projectionConstant 𝕜 Y = Y.relativeProjectionConstant := by
      simpa [Submodule.range_subtype] using
        NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top Y.subtypeₗᵢ
    have heqY' : NormedSpace.projectionConstant 𝕜 Y = Y'.relativeProjectionConstant :=
      NormedSpace.projectionConstant_eq_relativeProjectionConstant_piLp_top jY
    rw [← heqY, heqY']
    exact le_maxRelProjectionConstant Y' hdimY'

/-- The **quasimaximal relative projection constant** $\mu_{\mathbb{K}}(n, N) \in \mathbb{R}$
(Remark 2.1, lines 305–306):
$\mu_{\mathbb{K}}(n, N) = \sup \frac{1}{N} \sum_{i, j = 1}^N |\langle u_i, u_j \rangle|$ over all
tight frames $u_1, \dots, u_N \in \mathbb{K}^n$ with constant `1`. -/
noncomputable def quasimaxRelProjectionConstant (𝕜 : Type*) [RCLike 𝕜] (n N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
    HasTightFrameConstant 𝕜 1 u ∧
    r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖}

theorem quasimaxRelProjectionConstant_def (𝕜 : Type*) [RCLike 𝕜] (n N : ℕ) :
    quasimaxRelProjectionConstant 𝕜 n N =
      sSup {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
        HasTightFrameConstant 𝕜 1 u ∧
        r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖} := by rfl

theorem nonempty_quasimaxRelProjectionConstant_set (𝕜 : Type*) [RCLike 𝕜] {n N : ℕ}
    (hN : n ≤ N) :
    {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
      HasTightFrameConstant 𝕜 1 u ∧
      r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖}.Nonempty := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let u : Fin N → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    if hi : i.1 < n then b ⟨i.1, hi⟩ else 0
  have hu : HasTightFrameConstant 𝕜 1 u := by
    rw [hasTightFrameConstant_fintype_iff]
    intro x
    let emb : Fin n ↪ Fin N := Fin.castLEEmb hN
    have hsub : (∑ i ∈ Finset.univ.map emb, (1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i) =
        ∑ i : Fin N, (1 : 𝕜) • ⟪u i, x⟫_𝕜 • u i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
      have hge : ¬ i.1 < n := by
        intro hlt
        exact hi_not (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [u, hge]
    rw [← hsub, Finset.sum_map]
    have hcongr : (∑ r : Fin n, (1 : 𝕜) • ⟪u (emb r), x⟫_𝕜 • u (emb r)) =
        ∑ r : Fin n, ⟪b r, x⟫_𝕜 • b r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : u (emb r) = b r := by
        change (if hi : r.1 < n then b ⟨r.1, hi⟩ else 0) = b r
        split_ifs with hi
        · rfl
        · exact (hi r.2).elim
      rw [hr, one_smul]
    rw [hcongr]
    exact b.sum_repr' x
  exact ⟨_, u, hu, rfl⟩

theorem bddAbove_quasimaxRelProjectionConstant_set (𝕜 : Type*) [RCLike 𝕜] (n N : ℕ) :
    BddAbove {r : ℝ | ∃ u : Fin N → EuclideanSpace 𝕜 (Fin n),
      HasTightFrameConstant 𝕜 1 u ∧
      r = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖} := by
  refine ⟨n, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hcs_inner : (∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖) ≤ (∑ i : Fin N, ‖u i‖) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖
          ≤ ∑ i : Fin N, ∑ j : Fin N, ‖u i‖ * ‖u j‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_inner_symm]
            exact norm_inner_le_norm (u i) (u j)
        _ = (∑ i : Fin N, ‖u i‖) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hcs_norm : (∑ i : Fin N, ‖u i‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ ‖u i‖)
    rw [hu.sum_norm_sq] at hcs_norm
    rw [one_div, inv_mul_le_iff₀ hN_pos]
    exact hcs_inner.trans hcs_norm

theorem le_quasimaxRelProjectionConstant {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {u : Fin N → EuclideanSpace 𝕜 (Fin n)} (hu : HasTightFrameConstant 𝕜 1 u) :
    (1 / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, ‖⟪u j, u i⟫_𝕜‖) ≤
      quasimaxRelProjectionConstant 𝕜 n N :=
  le_csSup (bddAbove_quasimaxRelProjectionConstant_set 𝕜 n N) ⟨u, hu, rfl⟩

/-- Real-scalar identification of `maxRelProjectionConstant ℝ n N` with the canonical
`PaperLib` constant `NormedSpace.maxRelProjConst n N`. -/
theorem maxRelProjectionConstant_real_eq_maxRelProjConst (n N : ℕ) :
    maxRelProjectionConstant ℝ n N = NormedSpace.maxRelProjConst n N := by
  rw [maxRelProjectionConstant_def, NormedSpace.maxRelProjConst_def]
  congr 1
  ext r
  simp [eq_comm]

/-- Real-scalar identification of `maxProjectionConstant ℝ n` with the canonical `PaperLib`
constant `NormedSpace.maxProjConst n`. -/
theorem maxProjectionConstant_real_eq_maxProjConst (n : ℕ) :
    maxProjectionConstant ℝ n = NormedSpace.maxProjConst n := by
  refine le_antisymm ?_ ?_
  · rw [maxProjectionConstant_le_iff]
    intro X _ _ _ hdim
    exact NormedSpace.projectionConstant_toReal_le_maxProjConst hdim
  · rw [NormedSpace.maxProjConst_def]
    refine csSup_le ⟨(NormedSpace.projectionConstant ℝ (EuclideanSpace ℝ (Fin n))).toReal,
      EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, inferInstance,
      finrank_euclideanSpace_fin, rfl⟩ ?_
    rintro c ⟨E, _, _, _, hdim, rfl⟩
    exact le_maxProjectionConstant_of_finrank_eq E hdim

end MaximalProjectionConstants

/-! ### 3. 1-to-1 Recalls of Lemma 3.4 and Lemma 3.6 -/

section Lemma3_4_and_3_5_Recalls

/-- **Lemma 3.4 (existence, finite $N$)**: for every nonempty finite index type `ι`
and every subspace `X` of `PiLp ∞ (fun _ : ι ↦ 𝕜)`, there exists an `X`-invariant `𝕜`-linear
Chalmers–Metcalf operator `E` with `∑ i, ‖E (PiLp.single ∞ i 1)‖ = 1` and
`LinearMap.trace 𝕜 X (E.restrict hE) = X.relativeProjectionConstant.toReal`. -/
theorem exists_chalmersMetcalf_piLp_top {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜))) :
    ∃ (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) (hE : ∀ x ∈ X, E x ∈ X),
      (∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ = 1) ∧
        LinearMap.trace 𝕜 X (E.restrict hE) = ((X.relativeProjectionConstant.toReal : ℝ) : 𝕜) :=
  Submodule.exists_chalmersMetcalf_piLp_top X

/-- **Lemma 3.4 (norm trace bound, finite $N$)**: any `X`-invariant `𝕜`-linear
operator `E` on `PiLp ∞ (fun _ : ι ↦ 𝕜)` with `∑ i, ‖E (PiLp.single ∞ i 1)‖ ≤ 1` satisfies
`‖LinearMap.trace 𝕜 X (E.restrict hE)‖ ≤ X.relativeProjectionConstant`. -/
theorem norm_trace_le_relativeProjectionConstant_piLp_top {𝕜 : Type u} [RCLike 𝕜] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)))
    (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) (hE : ∀ x ∈ X, E x ∈ X)
    (hsum : ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1) :
    ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.restrict hE)‖ ≤ X.relativeProjectionConstant :=
  Submodule.norm_trace_le_relativeProjectionConstant_piLp_top X E hE hsum

/-- **Lemma 3.4 (real-part trace bound, finite $N$)**: real-part corollary of
`norm_trace_le_relativeProjectionConstant_piLp_top`. -/
theorem re_trace_le_relativeProjectionConstant_piLp_top {𝕜 : Type u} [RCLike 𝕜] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (X : Submodule 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)))
    (E : PiLp ∞ (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜)) (hE : ∀ x ∈ X, E x ∈ X)
    (hsum : ∑ i : ι, ‖E (PiLp.single ∞ i (1 : 𝕜))‖ ≤ 1) :
    ENNReal.ofReal (RCLike.re (LinearMap.trace 𝕜 X (E.restrict hE))) ≤
      X.relativeProjectionConstant :=
  Submodule.re_trace_le_relativeProjectionConstant_piLp_top X E hE hsum

/-- **Lemma 3.4 (finite-support nuclear trace bound on `lp ∞`)**: for any
finite-dimensional subspace `X` of `lp (fun _ : ι ↦ 𝕜) ∞` and any `X`-invariant finite-rank
coordinate operator `E z = ∑ k ∈ s, z k • y k` with `∑ k ∈ s, ‖y k‖ ≤ 1`,
`‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX)‖ ≤ X.relativeProjectionConstant`. -/
theorem norm_trace_le_relativeProjectionConstant_lp_top_of_finset {𝕜 : Type u} [RCLike 𝕜]
    {ι : Type*} (X : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞)) [FiniteDimensional 𝕜 X] (s : Finset ι)
    (y : ι → lp (fun _ : ι ↦ 𝕜) ∞) (E : lp (fun _ : ι ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞)
    (hE_def : ∀ z, E z = ∑ k ∈ s, (z : ι → 𝕜) k • y k)
    (hEX : ∀ x ∈ X, E x ∈ X) (hsum : ∑ k ∈ s, ‖y k‖ ≤ 1) :
    ENNReal.ofReal ‖LinearMap.trace 𝕜 X (E.toLinearMap.restrict hEX)‖ ≤
      X.relativeProjectionConstant :=
  Submodule.norm_trace_le_relativeProjectionConstant_lp_top_of_finset X s y E hE_def hEX hsum

/-- **Lemma 3.6**: for any finite-dimensional vector space `X`, subspace
`V ⊆ X`, and linear endomorphism `E : X →ₗ[𝕜] X` vanishing on `V`, the induced quotient operator
`V.mapQ V E hV` on `X ⧸ V` has the same trace as `E` on `X`. -/
theorem trace_mapQ_eq_trace_of_le_ker {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [FiniteDimensional 𝕜 X] (V : Submodule 𝕜 X) (E : X →ₗ[𝕜] X) (hE : V ≤ LinearMap.ker E)
    (hV : V ≤ V.comap E) :
    LinearMap.trace 𝕜 (X ⧸ V) (V.mapQ V E hV) = LinearMap.trace 𝕜 X E :=
  LinearMap.trace_mapQ_eq_trace_of_le_ker V E hE hV

end Lemma3_4_and_3_5_Recalls

end Papers.arxiv_2505_24526
