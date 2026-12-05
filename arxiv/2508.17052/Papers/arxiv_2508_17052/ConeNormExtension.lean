module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2508_17052.LinearCones

/-!
# Seminorm Topologies and Cone Norm Extensions

This module develops the uniform and topological structures induced by a real seminorm on a real
vector space together with the canonical cone norm extension $\tilde{\mathbf{n}}$ on the
Grothendieck span of a real linear cone, formalizing Proposition 2.20, Lemma 2.22, and Lemma 3.32
of Ethan Kharitonov and Argam Ohanyan, *Topological cones and positively polarizable hyperbolic
norms* (`arXiv:2508.17052v2`).

Given any real vector space `V` and `n : Seminorm ℝ V`, we package the induced `UniformSpace V`
(`LinearCone.normUniformSpace`) and `TopologicalSpace V` (`LinearCone.normTopology`) and establish
complete neighborhood, openness, interior, sequential convergence, Cauchy sequence, domination, and
Hausdorff criteria so downstream developments never unfold the underlying pseudometric instances.

Given a `Nonneg ℝ`-module `F` and a seminorm `n` on `Algebra.GrothendieckAddGroup F`, we define
the decomposition-cost set `LinearCone.coneDecompCosts n x` and its infimum seminorm
`LinearCone.coneNormExt n`, prove `n ≤ coneNormExt n`, verify definiteness and the bundled
`AddGroupNorm` upgrade when `n` is a norm, prove exact agreement `(coneNormExt n) (toSpan ℝ u) =
n (toSpan ℝ u)` on `F`, and prove at full cone generality that `coneNormExt n` and `n` are
equivalent norms whenever `Set.range (toSpan ℝ)` has nonempty `normTopology n`-interior.

## Main declarations

* Seminorm-induced uniformity and topology:
  `LinearCone.normUniformSpace`, `LinearCone.normTopology`,
  `LinearCone.toTopologicalSpace_normUniformSpace`,
  `LinearCone.isUniformAddGroup_normUniformSpace`,
  `LinearCone.isTopologicalAddGroup_normTopology`,
  `LinearCone.continuousSMul_normTopology`,
  `LinearCone.uniformContinuous_normUniformSpace`,
  `LinearCone.continuous_normTopology`,
  `LinearCone.mem_nhds_normTopology_iff`,
  `LinearCone.mem_nhds_zero_normTopology_iff`,
  `LinearCone.isOpen_normTopology_iff`,
  `LinearCone.isOpen_lt_normTopology`,
  `LinearCone.mem_interior_normTopology_iff`,
  `LinearCone.tendsto_atTop_normTopology_iff`,
  `LinearCone.cauchySeq_normUniformSpace_iff`,
  `LinearCone.normUniformSpace_le_of_le_mul`,
  `LinearCone.normTopology_le_of_le_mul`,
  `LinearCone.normUniformSpace_eq_of_equiv`,
  `LinearCone.normTopology_eq_of_equiv`,
  `LinearCone.t2Space_normTopology_of_eq_zero`.
* Cone norm extension $\tilde{\mathbf{n}}$ and agreement on the cone:
  `LinearCone.coneDecompCosts`, `LinearCone.coneDecompCosts_nonempty`,
  `LinearCone.le_of_mem_coneDecompCosts`, `LinearCone.bddBelow_coneDecompCosts`,
  `LinearCone.coneNormExt`, `LinearCone.coneNormExt_apply`,
  `LinearCone.coneNormExt_add_le`, `LinearCone.coneNormExt_smul`,
  `LinearCone.coneNormExt_le_add`, `LinearCone.exists_decomp_lt_add`,
  `LinearCone.le_coneNormExt`, `LinearCone.normUniformSpace_coneNormExt_le`,
  `LinearCone.normTopology_coneNormExt_le`,
  `LinearCone.eq_zero_of_coneNormExt_eq_zero`, `LinearCone.coneNormExt_eq_zero_iff`,
  `LinearCone.coneAddGroupNormExt`, `LinearCone.coneNormExt_toSpan`.
* Equivalence under nonempty interior and positive-quadrant benchmark:
  `LinearCone.exists_coneNormExt_le_mul_of_nonempty_interior`,
  `LinearCone.normUniformSpace_coneNormExt_eq_of_nonempty_interior`,
  `LinearCone.normTopology_coneNormExt_eq_of_nonempty_interior`,
  `LinearCone.supSeminormFinTwo`, `LinearCone.quadrantSupSeminorm`,
  `LinearCone.eq_zero_of_quadrantSupSeminorm_eq_zero`,
  `LinearCone.quadrantSupSeminorm_interior_nonempty`,
  `LinearCone.normTopology_coneNormExt_quadrantSupSeminorm`,
  `LinearCone.coneNormExt_quadrantSupSeminorm_ne`.

## Source correspondence

* `Hypnorm.tex` (`arXiv:2508.17052v2`):
  * Proposition 2.20 (`\label{Prop: norm extension}`, Section 2.3, `Hypnorm.tex:565-587`,
    norm extension $\tilde{\mathbf{n}}$ on $\mathrm{span}(F)$):
    `LinearCone.coneDecompCosts`, `LinearCone.coneDecompCosts_nonempty`,
    `LinearCone.bddBelow_coneDecompCosts`, `LinearCone.coneNormExt`,
    `LinearCone.coneNormExt_add_le`, `LinearCone.coneNormExt_smul`,
    `LinearCone.le_coneNormExt`, `LinearCone.eq_zero_of_coneNormExt_eq_zero`,
    `LinearCone.coneNormExt_eq_zero_iff`, `LinearCone.coneAddGroupNormExt`.
  * Lemma 2.22 (`\label{Lemma: monotone norm implies norm can be extended}`, Section 2.3,
    `Hypnorm.tex:601-606`): `LinearCone.coneNormExt_toSpan`.
  * Lemma 3.32 (`\label{Lemma: equivilence of norm with extension norm}`, Section 3.3,
    `Hypnorm.tex:978-993`, generalized from Wick-rotation norms to arbitrary norms on
    `Algebra.GrothendieckAddGroup F`):
    `LinearCone.le_coneNormExt`, `LinearCone.exists_coneNormExt_le_mul_of_nonempty_interior`,
    `LinearCone.normUniformSpace_coneNormExt_eq_of_nonempty_interior`,
    `LinearCone.normTopology_coneNormExt_eq_of_nonempty_interior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052

namespace LinearCone

/-! ### Seminorm-Induced Uniformity and Topology on Real Vector Spaces -/

section NormTopology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The uniform structure on a real vector space `V` induced by a seminorm `n : Seminorm ℝ V`. -/
@[instance_reducible]
def normUniformSpace (n : Seminorm ℝ V) : UniformSpace V :=
  n.toSeminormedAddCommGroup.toUniformSpace

theorem normUniformSpace_def (n : Seminorm ℝ V) :
    normUniformSpace n = n.toSeminormedAddCommGroup.toUniformSpace :=
  rfl

/-- The topology on a real vector space `V` induced by a seminorm `n : Seminorm ℝ V`. -/
@[instance_reducible]
def normTopology (n : Seminorm ℝ V) : TopologicalSpace V :=
  (normUniformSpace n).toTopologicalSpace

theorem normTopology_def (n : Seminorm ℝ V) :
    normTopology n = (normUniformSpace n).toTopologicalSpace :=
  rfl

/-- The underlying topology of `normUniformSpace n` is `normTopology n`. -/
@[simp]
theorem toTopologicalSpace_normUniformSpace (n : Seminorm ℝ V) :
    (normUniformSpace n).toTopologicalSpace = normTopology n :=
  rfl

private lemma pseudoMetric_dist_eq (n : Seminorm ℝ V) (y x : V) :
    @dist V n.toSeminormedAddCommGroup.toDist y x = n (y - x) :=
  @dist_eq_norm V n.toSeminormedAddCommGroup y x

/-- Addition and negation on `V` are uniformly continuous with respect to `normUniformSpace n`. -/
theorem isUniformAddGroup_normUniformSpace (n : Seminorm ℝ V) :
    @IsUniformAddGroup V (normUniformSpace n) _ :=
  n.toSeminormedAddCommGroup.to_isUniformAddGroup

/-- Endowing `V` with `normTopology n` makes `V` a topological additive group. -/
theorem isTopologicalAddGroup_normTopology (n : Seminorm ℝ V) :
    @IsTopologicalAddGroup V (normTopology n) _ :=
  @IsUniformAddGroup.isTopologicalAddGroup V (normUniformSpace n) _
    (isUniformAddGroup_normUniformSpace n)

/-- A seminorm `n : Seminorm ℝ V` is uniformly continuous with respect to `normUniformSpace n`. -/
theorem uniformContinuous_normUniformSpace (n : Seminorm ℝ V) :
    @UniformContinuous V ℝ (normUniformSpace n) _ n := by
  let p : PseudoMetricSpace V := n.toSeminormedAddCommGroup.toPseudoMetricSpace
  have hiff := @Metric.uniformContinuous_iff V ℝ p Real.pseudoMetricSpace n
  refine hiff.mpr fun ε hε ↦ ⟨ε, hε, fun {x y} hxy ↦ ?_⟩
  change @dist V n.toSeminormedAddCommGroup.toDist x y < ε at hxy
  rw [pseudoMetric_dist_eq] at hxy
  rw [Real.dist_eq]
  exact (n.norm_sub_map_le_sub x y).trans_lt hxy

/-- A seminorm `n : Seminorm ℝ V` is continuous with respect to `normTopology n`. -/
theorem continuous_normTopology (n : Seminorm ℝ V) :
    @Continuous V ℝ (normTopology n) _ n :=
  @UniformContinuous.continuous V ℝ (normUniformSpace n) _ n
    (uniformContinuous_normUniformSpace n)

/-- Neighborhood characterization in `normTopology n` via open `n`-balls. -/
theorem mem_nhds_normTopology_iff {n : Seminorm ℝ V} {s : Set V} {x : V} :
    s ∈ @nhds V (normTopology n) x ↔ ∃ r : ℝ, 0 < r ∧ {y : V | n (y - x) < r} ⊆ s := by
  let p : PseudoMetricSpace V := n.toSeminormedAddCommGroup.toPseudoMetricSpace
  rw [show @nhds V (normTopology n) x = @nhds V p.toUniformSpace.toTopologicalSpace x from rfl,
    @Metric.mem_nhds_iff V p]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  have hball : @Metric.ball V p x r = {y : V | n (y - x) < r} := by
    ext y
    change @dist V n.toSeminormedAddCommGroup.toDist y x < r ↔ n (y - x) < r
    rw [pseudoMetric_dist_eq]
  rw [hball]

/-- Origin neighborhood characterization in `normTopology n` via open `n`-balls at `0`. -/
theorem mem_nhds_zero_normTopology_iff {n : Seminorm ℝ V} {s : Set V} :
    s ∈ @nhds V (normTopology n) 0 ↔ ∃ r : ℝ, 0 < r ∧ {y : V | n y < r} ⊆ s := by
  simp only [mem_nhds_normTopology_iff, sub_zero]

/-- Openness characterization in `normTopology n` via open `n`-balls. -/
theorem isOpen_normTopology_iff {n : Seminorm ℝ V} {U : Set V} :
    (normTopology n).IsOpen U ↔ ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ {y : V | n (y - x) < r} ⊆ U := by
  change @IsOpen V (normTopology n) U ↔ _
  rw [@isOpen_iff_mem_nhds V (normTopology n) U]
  simp only [mem_nhds_normTopology_iff]

/-- Every open seminorm ball `{y : V | n (y - x) < r}` is open in `normTopology n`. -/
theorem isOpen_lt_normTopology (n : Seminorm ℝ V) (x : V) (r : ℝ) :
    (normTopology n).IsOpen {y : V | n (y - x) < r} := by
  rw [isOpen_normTopology_iff]
  intro y hy
  have hy' : n (y - x) < r := hy
  refine ⟨r - n (y - x), sub_pos.mpr hy', fun z hz ↦ ?_⟩
  have hz' : n (z - y) < r - n (y - x) := hz
  have htri : n (z - x) ≤ n (z - y) + n (y - x) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add n (z - y) (y - x)
  change n (z - x) < r
  linarith

/-- Interior membership characterization in `normTopology n` via open `n`-balls. -/
theorem mem_interior_normTopology_iff {n : Seminorm ℝ V} {S : Set V} {x : V} :
    x ∈ @interior V (normTopology n) S ↔ ∃ r : ℝ, 0 < r ∧ {y : V | n (y - x) < r} ⊆ S := by
  rw [@mem_interior_iff_mem_nhds V (normTopology n), mem_nhds_normTopology_iff]

/-- Sequential convergence in `normTopology n` in `ε`-`N` seminorm form. -/
theorem tendsto_atTop_normTopology_iff {n : Seminorm ℝ V} {u : ℕ → V} {x : V} :
    Filter.Tendsto u Filter.atTop (@nhds V (normTopology n) x) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, n (u k - x) < ε := by
  let p : PseudoMetricSpace V := n.toSeminormedAddCommGroup.toPseudoMetricSpace
  rw [show @nhds V (normTopology n) x = @nhds V p.toUniformSpace.toTopologicalSpace x from rfl,
    @Metric.tendsto_atTop V ℕ p _ _ u x]
  simp only [ge_iff_le]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ forall₂_congr fun k _ ↦ ?_
  change @dist V n.toSeminormedAddCommGroup.toDist (u k) x < ε ↔ n (u k - x) < ε
  rw [pseudoMetric_dist_eq]

/-- Cauchy sequence characterization in `normUniformSpace n` in `ε`-`N` seminorm form. -/
theorem cauchySeq_normUniformSpace_iff {n : Seminorm ℝ V} {u : ℕ → V} :
    @CauchySeq V ℕ (normUniformSpace n) _ u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, n (u j - u k) < ε := by
  let p : PseudoMetricSpace V := n.toSeminormedAddCommGroup.toPseudoMetricSpace
  rw [show normUniformSpace n = p.toUniformSpace from rfl, @Metric.cauchySeq_iff V ℕ p _]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦
    forall₂_congr fun j _ ↦ forall₂_congr fun k _ ↦ ?_
  change @dist V n.toSeminormedAddCommGroup.toDist (u j) (u k) < ε ↔ n (u j - u k) < ε
  rw [pseudoMetric_dist_eq]

/-- Scalar multiplication `ℝ × V → V` is jointly continuous when `V` carries `normTopology n`. -/
theorem continuousSMul_normTopology (n : Seminorm ℝ V) :
    @ContinuousSMul ℝ V _ _ (normTopology n) := by
  let tV : TopologicalSpace V := normTopology n
  refine @ContinuousSMul.mk ℝ V _ _ tV ?_
  rw [@continuous_iff_continuousAt (ℝ × V) V (@instTopologicalSpaceProd ℝ V _ tV) tV]
  rintro ⟨r₀, x₀⟩
  rw [ContinuousAt, @Filter.tendsto_def]
  intro s hs
  rw [mem_nhds_normTopology_iff] at hs
  obtain ⟨ε, hε, hball⟩ := hs
  let δ₁ : ℝ := min 1 ((ε / 2) / (n x₀ + 1))
  have hnx₀_pos : 0 < n x₀ + 1 := add_pos_of_nonneg_of_pos (apply_nonneg n x₀) one_pos
  have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos (half_pos hε) hnx₀_pos)
  let δ₂ : ℝ := (ε / 2) / (|r₀| + 1)
  have hr₀_pos : 0 < |r₀| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg r₀) one_pos
  have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hε) hr₀_pos
  have hU₁ : Metric.ball r₀ δ₁ ∈ nhds r₀ := Metric.ball_mem_nhds r₀ hδ₁_pos
  have hU₂ : {x : V | n (x - x₀) < δ₂} ∈ @nhds V tV x₀ :=
    mem_nhds_normTopology_iff.mpr ⟨δ₂, hδ₂_pos, Set.Subset.rfl⟩
  rw [@nhds_prod_eq ℝ V _ tV]
  refine Filter.mem_of_superset (Filter.prod_mem_prod hU₁ hU₂) ?_
  rintro ⟨r, x⟩ ⟨hr, hx⟩
  apply hball
  change n (r • x - r₀ • x₀) < ε
  have hdecomp : r • x - r₀ • x₀ = r • (x - x₀) + (r - r₀) • x₀ := by
    rw [smul_sub, sub_smul]
    abel
  have hr_lt_one : |r - r₀| < 1 :=
    (Metric.mem_ball.mp hr).trans_le (min_le_left _ _)
  have hr_lt_div : |r - r₀| < (ε / 2) / (n x₀ + 1) :=
    (Metric.mem_ball.mp hr).trans_le (min_le_right _ _)
  have habs_r : |r| ≤ |r₀| + 1 := by
    have htri : |r| - |r₀| ≤ |r - r₀| := abs_sub_abs_le_abs_sub r r₀
    linarith
  have hterm₁ : |r| * n (x - x₀) < ε / 2 := by
    have h₁ : |r| * n (x - x₀) ≤ (|r₀| + 1) * n (x - x₀) :=
      mul_le_mul_of_nonneg_right habs_r (apply_nonneg n (x - x₀))
    have h₂ : (|r₀| + 1) * n (x - x₀) < ε / 2 := by
      have hx' : n (x - x₀) < (ε / 2) / (|r₀| + 1) := hx
      exact (lt_div_iff₀' hr₀_pos).mp hx'
    exact h₁.trans_lt h₂
  have hterm₂ : |r - r₀| * n x₀ < ε / 2 := by
    have h₁ : |r - r₀| * n x₀ ≤ |r - r₀| * (n x₀ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    have h₂ : |r - r₀| * (n x₀ + 1) < ε / 2 := (lt_div_iff₀ hnx₀_pos).mp hr_lt_div
    exact h₁.trans_lt h₂
  calc
    n (r • x - r₀ • x₀) = n (r • (x - x₀) + (r - r₀) • x₀) := congrArg n hdecomp
    _ ≤ n (r • (x - x₀)) + n ((r - r₀) • x₀) := map_add_le_add n _ _
    _ = |r| * n (x - x₀) + |r - r₀| * n x₀ := by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add hterm₁ hterm₂
    _ = ε := add_halves ε

/-- If `n₂ x ≤ C * n₁ x` for all `x` (with `0 ≤ C`), then `normUniformSpace n₁` is finer than
`normUniformSpace n₂` (`normUniformSpace n₁ ≤ normUniformSpace n₂`). -/
theorem normUniformSpace_le_of_le_mul {n₁ n₂ : Seminorm ℝ V} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, n₂ x ≤ C * n₁ x) :
    normUniformSpace n₁ ≤ normUniformSpace n₂ := by
  let p₁ : PseudoMetricSpace V := n₁.toSeminormedAddCommGroup.toPseudoMetricSpace
  let p₂ : PseudoMetricSpace V := n₂.toSeminormedAddCommGroup.toPseudoMetricSpace
  rw [le_iff_uniformContinuous_id]
  have hiff := @Metric.uniformContinuous_iff V V p₁ p₂ id
  refine hiff.mpr fun ε hε ↦ ?_
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · refine ⟨1, one_pos, fun {x y} _ ↦ ?_⟩
    change @dist V n₂.toSeminormedAddCommGroup.toDist x y < ε
    rw [pseudoMetric_dist_eq]
    have h0 : n₂ (x - y) ≤ 0 := by simpa only [zero_mul] using hle (x - y)
    exact h0.trans_lt hε
  · refine ⟨ε / C, div_pos hε hC_pos, fun {x y} hxy ↦ ?_⟩
    change @dist V n₁.toSeminormedAddCommGroup.toDist x y < ε / C at hxy
    change @dist V n₂.toSeminormedAddCommGroup.toDist x y < ε
    rw [pseudoMetric_dist_eq] at hxy ⊢
    exact (hle (x - y)).trans_lt ((lt_div_iff₀' hC_pos).mp hxy)

/-- If `n₂ x ≤ C * n₁ x` for all `x` (with `0 ≤ C`), then `normTopology n₁` is finer than
`normTopology n₂` (`normTopology n₁ ≤ normTopology n₂`). -/
theorem normTopology_le_of_le_mul {n₁ n₂ : Seminorm ℝ V} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, n₂ x ≤ C * n₁ x) :
    normTopology n₁ ≤ normTopology n₂ :=
  UniformSpace.toTopologicalSpace_mono (normUniformSpace_le_of_le_mul hC hle)

/-- Two mutually linearly bounded seminorms induce the same `UniformSpace` structure. -/
theorem normUniformSpace_eq_of_equiv {n₁ n₂ : Seminorm ℝ V} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hle₁ : ∀ x, n₂ x ≤ C₁ * n₁ x) (hle₂ : ∀ x, n₁ x ≤ C₂ * n₂ x) :
    normUniformSpace n₁ = normUniformSpace n₂ :=
  le_antisymm (normUniformSpace_le_of_le_mul hC₁ hle₁) (normUniformSpace_le_of_le_mul hC₂ hle₂)

/-- Two mutually linearly bounded seminorms induce the same `TopologicalSpace` structure. -/
theorem normTopology_eq_of_equiv {n₁ n₂ : Seminorm ℝ V} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hle₁ : ∀ x, n₂ x ≤ C₁ * n₁ x) (hle₂ : ∀ x, n₁ x ≤ C₂ * n₂ x) :
    normTopology n₁ = normTopology n₂ :=
  congrArg (@UniformSpace.toTopologicalSpace V)
    (normUniformSpace_eq_of_equiv hC₁ hC₂ hle₁ hle₂)

/-- When `n : Seminorm ℝ V` is definite (`∀ x, n x = 0 → x = 0`), `normTopology n` is Hausdorff
(`T2Space`). -/
theorem t2Space_normTopology_of_eq_zero {n : Seminorm ℝ V} (hn : ∀ x, n x = 0 → x = 0) :
    @T2Space V (normTopology n) := by
  refine @T2Space.mk V (normTopology n) fun {x y} hne ↦ ?_
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hn_pos : 0 < n (x - y) :=
    lt_of_le_of_ne (apply_nonneg n (x - y)) fun h0 ↦ hsub_ne (hn (x - y) h0.symm)
  let r : ℝ := n (x - y) / 2
  have hr_pos : 0 < r := half_pos hn_pos
  refine ⟨{z : V | n (z - x) < r}, {z : V | n (z - y) < r},
    isOpen_lt_normTopology n x r, isOpen_lt_normTopology n y r, ?_, ?_, ?_⟩
  · change n (x - x) < r
    simpa only [sub_self, map_zero] using hr_pos
  · change n (y - y) < r
    simpa only [sub_self, map_zero] using hr_pos
  · rw [Set.disjoint_left]
    intro z hzx hzy
    have hzx' : n (x - z) < r := by
      have h : n (z - x) < r := hzx
      rwa [map_sub_rev] at h
    have hzy' : n (z - y) < r := hzy
    have htri : n (x - y) ≤ n (x - z) + n (z - y) := by
      simpa only [sub_add_sub_cancel] using map_add_le_add n (x - z) (z - y)
    have hsum : n (x - z) + n (z - y) < n (x - y) := by
      calc
        n (x - z) + n (z - y) < r + r := add_lt_add hzx' hzy'
        _ = n (x - y) := add_halves (n (x - y))
    exact (htri.trans_lt hsum).false

end NormTopology

/-! ### Cone Norm Extension $\tilde{\mathbf{n}}$ and Agreement on the Cone -/

section ConeNormExtension

variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- The set of decomposition costs `{n (toSpan ℝ u) + n (toSpan ℝ v) | x = toSpan ℝ u - toSpan ℝ v}`
over pairs `u, v : F` representing `x : Algebra.GrothendieckAddGroup F`. -/
def coneDecompCosts (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) : Set ℝ :=
  {c : ℝ | ∃ u v : F, x = toSpan ℝ u - toSpan ℝ v ∧ c = n (toSpan ℝ u) + n (toSpan ℝ v)}

theorem coneDecompCosts_def (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) :
    coneDecompCosts n x =
      {c : ℝ | ∃ u v : F, x = toSpan ℝ u - toSpan ℝ v ∧ c = n (toSpan ℝ u) + n (toSpan ℝ v)} :=
  rfl

@[simp, grind =]
theorem mem_coneDecompCosts {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    {x : Algebra.GrothendieckAddGroup F} {c : ℝ} :
    c ∈ coneDecompCosts n x ↔
      ∃ u v : F, x = toSpan ℝ u - toSpan ℝ v ∧ c = n (toSpan ℝ u) + n (toSpan ℝ v) :=
  Iff.rfl

/-- Because `Set.range (toSpan ℝ)` generates `Algebra.GrothendieckAddGroup F` by differences,
`coneDecompCosts n x` is nonempty for every `x`. -/
theorem coneDecompCosts_nonempty (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) :
    (coneDecompCosts n x).Nonempty := by
  obtain ⟨u, v, hx⟩ := exists_toSpan_sub ℝ x
  exact ⟨n (toSpan ℝ u) + n (toSpan ℝ v), u, v, hx, rfl⟩

/-- Every decomposition cost `c ∈ coneDecompCosts n x` dominates `n x` by subadditivity of `n`. -/
theorem le_of_mem_coneDecompCosts (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    {x : Algebra.GrothendieckAddGroup F} {c : ℝ} (hc : c ∈ coneDecompCosts n x) :
    n x ≤ c := by
  obtain ⟨u, v, rfl, rfl⟩ := hc
  exact map_sub_le_add n (toSpan ℝ u) (toSpan ℝ v)

/-- `coneDecompCosts n x` is bounded below by `n x`. -/
theorem bddBelow_coneDecompCosts (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) :
    BddBelow (coneDecompCosts n x) :=
  ⟨n x, fun _ hc ↦ le_of_mem_coneDecompCosts n hc⟩

private lemma sInf_coneDecompCosts_zero (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    sInf (coneDecompCosts n 0) = 0 := by
  refine le_antisymm ?_ ?_
  · have hmem : (0 : ℝ) ∈ coneDecompCosts n 0 := by
      refine ⟨0, 0, ?_, ?_⟩
      · rw [toSpan_zero, sub_self]
      · rw [toSpan_zero, map_zero, add_zero]
    exact csInf_le (bddBelow_coneDecompCosts n 0) hmem
  · simpa only [map_zero] using
      le_csInf (coneDecompCosts_nonempty n 0) fun _ hc ↦ le_of_mem_coneDecompCosts n hc

private lemma sInf_coneDecompCosts_add_le (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x y : Algebra.GrothendieckAddGroup F) :
    sInf (coneDecompCosts n (x + y)) ≤
      sInf (coneDecompCosts n x) + sInf (coneDecompCosts n y) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨cx, ⟨u₁, v₁, hx, rfl⟩, hcx⟩ :=
    exists_lt_of_csInf_lt (coneDecompCosts_nonempty n x)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨cy, ⟨u₂, v₂, hy, rfl⟩, hcy⟩ :=
    exists_lt_of_csInf_lt (coneDecompCosts_nonempty n y)
      (lt_add_of_pos_right _ (half_pos hε))
  have hxy : x + y = toSpan ℝ (u₁ + u₂) - toSpan ℝ (v₁ + v₂) := by
    rw [hx, hy, toSpan_add, toSpan_add]
    abel
  have hmem :
      n (toSpan ℝ (u₁ + u₂)) + n (toSpan ℝ (v₁ + v₂)) ∈ coneDecompCosts n (x + y) :=
    ⟨u₁ + u₂, v₁ + v₂, hxy, rfl⟩
  have hle₁ : n (toSpan ℝ (u₁ + u₂)) ≤ n (toSpan ℝ u₁) + n (toSpan ℝ u₂) := by
    rw [toSpan_add]
    exact map_add_le_add n _ _
  have hle₂ : n (toSpan ℝ (v₁ + v₂)) ≤ n (toSpan ℝ v₁) + n (toSpan ℝ v₂) := by
    rw [toSpan_add]
    exact map_add_le_add n _ _
  have hcsInf :
      sInf (coneDecompCosts n (x + y)) ≤ n (toSpan ℝ (u₁ + u₂)) + n (toSpan ℝ (v₁ + v₂)) :=
    csInf_le (bddBelow_coneDecompCosts n (x + y)) hmem
  linarith

private lemma sInf_coneDecompCosts_smul_le (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (r : ℝ) (x : Algebra.GrothendieckAddGroup F) :
    sInf (coneDecompCosts n (r • x)) ≤ ‖r‖ * sInf (coneDecompCosts n x) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hnr_pos : 0 < -r := neg_pos.mpr hr
    have hnorm : ‖r‖ = -r := by
      rw [Real.norm_eq_abs, abs_of_neg hr]
    rw [hnorm, ← div_le_iff₀' hnr_pos]
    refine le_csInf (coneDecompCosts_nonempty n x) fun c hc ↦ ?_
    obtain ⟨u, v, hx, rfl⟩ := hc
    let rNeg : Nonneg ℝ := ⟨-r, hnr_pos.le⟩
    have hrx : r • x = toSpan ℝ (rNeg • v) - toSpan ℝ (rNeg • u) := by
      have hneg : r • x = (-r) • (toSpan ℝ v - toSpan ℝ u) := by
        rw [hx, smul_sub, smul_sub, neg_smul, neg_smul]
        abel
      rw [hneg, smul_sub, smul_toSpan_of_nonneg hnr_pos.le, smul_toSpan_of_nonneg hnr_pos.le]
    have hcost :
        n (toSpan ℝ (rNeg • v)) + n (toSpan ℝ (rNeg • u)) =
          (-r) * (n (toSpan ℝ u) + n (toSpan ℝ v)) := by
      rw [← coe_smul_toSpan, ← coe_smul_toSpan, map_smul_eq_mul, map_smul_eq_mul]
      change ‖-r‖ * n (toSpan ℝ v) + ‖-r‖ * n (toSpan ℝ u) = _
      rw [Real.norm_of_nonneg hnr_pos.le]
      ring
    rw [div_le_iff₀' hnr_pos, ← hcost]
    exact csInf_le (bddBelow_coneDecompCosts n (r • x)) ⟨rNeg • v, rNeg • u, hrx, rfl⟩
  · rw [zero_smul, norm_zero, zero_mul, sInf_coneDecompCosts_zero]
  · have hnorm : ‖r‖ = r := Real.norm_of_nonneg hr.le
    rw [hnorm, ← div_le_iff₀' hr]
    refine le_csInf (coneDecompCosts_nonempty n x) fun c hc ↦ ?_
    obtain ⟨u, v, hx, rfl⟩ := hc
    let rPos : Nonneg ℝ := ⟨r, hr.le⟩
    have hrx : r • x = toSpan ℝ (rPos • u) - toSpan ℝ (rPos • v) := by
      rw [hx, smul_sub, smul_toSpan_of_nonneg hr.le, smul_toSpan_of_nonneg hr.le]
    have hcost :
        n (toSpan ℝ (rPos • u)) + n (toSpan ℝ (rPos • v)) =
          r * (n (toSpan ℝ u) + n (toSpan ℝ v)) := by
      rw [← coe_smul_toSpan, ← coe_smul_toSpan, map_smul_eq_mul, map_smul_eq_mul]
      change ‖r‖ * n (toSpan ℝ u) + ‖r‖ * n (toSpan ℝ v) = _
      rw [Real.norm_of_nonneg hr.le]
      ring
    rw [div_le_iff₀' hr, ← hcost]
    exact csInf_le (bddBelow_coneDecompCosts n (r • x)) ⟨rPos • u, rPos • v, hrx, rfl⟩

/-- The cone norm extension $\tilde{\mathbf{n}}$ on `Algebra.GrothendieckAddGroup F` associated to
a seminorm `n`, defined by $\tilde{\mathbf{n}}(x) = \inf \{n(u) + n(v) : x = u - v,\; u, v \in F\}$.
-/
noncomputable def coneNormExt (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    Seminorm ℝ (Algebra.GrothendieckAddGroup F) :=
  Seminorm.ofSMulLE (fun x ↦ sInf (coneDecompCosts n x))
    (by exact sInf_coneDecompCosts_zero n)
    (by exact sInf_coneDecompCosts_add_le n)
    (by exact sInf_coneDecompCosts_smul_le n)

/-- Evaluating `coneNormExt n` at `x` returns `sInf (coneDecompCosts n x)`. -/
theorem coneNormExt_apply (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) :
    coneNormExt n x = sInf (coneDecompCosts n x) :=
  rfl

/-- Subadditivity (triangle inequality) for `coneNormExt n`. -/
theorem coneNormExt_add_le (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x y : Algebra.GrothendieckAddGroup F) :
    coneNormExt n (x + y) ≤ coneNormExt n x + coneNormExt n y :=
  map_add_le_add (coneNormExt n) x y

/-- Absolute `ℝ`-homogeneity of `coneNormExt n`: `coneNormExt n (r • x) = |r| * coneNormExt n x`. -/
theorem coneNormExt_smul (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (r : ℝ) (x : Algebra.GrothendieckAddGroup F) :
    coneNormExt n (r • x) = |r| * coneNormExt n x := by
  rw [map_smul_eq_mul, Real.norm_eq_abs]

/-- Upper bound on `coneNormExt n x` from any decomposition `x = toSpan ℝ u - toSpan ℝ v`. -/
theorem coneNormExt_le_add (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    {u v : F} {x : Algebra.GrothendieckAddGroup F} (hx : x = toSpan ℝ u - toSpan ℝ v) :
    coneNormExt n x ≤ n (toSpan ℝ u) + n (toSpan ℝ v) :=
  csInf_le (bddBelow_coneDecompCosts n x) ⟨u, v, hx, rfl⟩

/-- Every `x` admits a cone decomposition `x = toSpan ℝ u - toSpan ℝ v` with cost strictly within
`ε > 0` of `coneNormExt n x`. -/
theorem exists_decomp_lt_add (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : F, x = toSpan ℝ u - toSpan ℝ v ∧
      n (toSpan ℝ u) + n (toSpan ℝ v) < coneNormExt n x + ε := by
  obtain ⟨c, ⟨u, v, hx, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (coneDecompCosts_nonempty n x)
      (lt_add_of_pos_right (coneNormExt n x) hε)
  exact ⟨u, v, hx, hc⟩

/-- The cone norm extension dominates the original seminorm everywhere: `n x ≤ coneNormExt n x`. -/
theorem le_coneNormExt (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (x : Algebra.GrothendieckAddGroup F) :
    n x ≤ coneNormExt n x :=
  le_csInf (coneDecompCosts_nonempty n x) fun _ hc ↦ le_of_mem_coneDecompCosts n hc

/-- `normUniformSpace (coneNormExt n)` is finer than `normUniformSpace n`. -/
theorem normUniformSpace_coneNormExt_le (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    normUniformSpace (coneNormExt n) ≤ normUniformSpace n :=
  normUniformSpace_le_of_le_mul zero_le_one fun x ↦ by
    simpa only [one_mul] using le_coneNormExt n x

/-- `normTopology (coneNormExt n)` is finer than `normTopology n`. -/
theorem normTopology_coneNormExt_le (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    normTopology (coneNormExt n) ≤ normTopology n :=
  normTopology_le_of_le_mul zero_le_one fun x ↦ by
    simpa only [one_mul] using le_coneNormExt n x

/-- Definiteness of `coneNormExt n`: if `n` separates zero (`∀ x, n x = 0 → x = 0`), then
`coneNormExt n x = 0` implies `x = 0`. -/
theorem eq_zero_of_coneNormExt_eq_zero {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0) {x : Algebra.GrothendieckAddGroup F}
    (hx : coneNormExt n x = 0) :
    x = 0 :=
  hn x (le_antisymm ((le_coneNormExt n x).trans hx.le) (apply_nonneg n x))

/-- When `n` is definite (`∀ x, n x = 0 → x = 0`), `coneNormExt n x = 0 ↔ x = 0`. -/
theorem coneNormExt_eq_zero_iff {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0) {x : Algebra.GrothendieckAddGroup F} :
    coneNormExt n x = 0 ↔ x = 0 :=
  ⟨eq_zero_of_coneNormExt_eq_zero hn, fun h ↦ h ▸ map_zero (coneNormExt n)⟩

/-- Bundled `AddGroupNorm` structure on `Algebra.GrothendieckAddGroup F` induced by `coneNormExt n`
whenever `n` is definite. -/
noncomputable def coneAddGroupNormExt (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (hn : ∀ x, n x = 0 → x = 0) :
    AddGroupNorm (Algebra.GrothendieckAddGroup F) :=
  { (coneNormExt n).toAddGroupSeminorm with
    eq_zero_of_map_eq_zero' := fun _ hx ↦ eq_zero_of_coneNormExt_eq_zero hn hx }

theorem coneAddGroupNormExt_def (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (hn : ∀ x, n x = 0 → x = 0) :
    (coneAddGroupNormExt n hn).toAddGroupSeminorm = (coneNormExt n).toAddGroupSeminorm :=
  rfl

@[simp, grind =]
theorem coneAddGroupNormExt_apply (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F))
    (hn : ∀ x, n x = 0 → x = 0) (x : Algebra.GrothendieckAddGroup F) :
    coneAddGroupNormExt n hn x = coneNormExt n x :=
  rfl

/-- `coneNormExt n` agrees identically with `n` on the image of `toSpan ℝ`. -/
@[simp, grind =]
theorem coneNormExt_toSpan (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) (u : F) :
    coneNormExt n (toSpan ℝ u) = n (toSpan ℝ u) := by
  refine le_antisymm ?_ (le_coneNormExt n (toSpan ℝ u))
  have hdecomp : toSpan ℝ u = toSpan ℝ u - toSpan ℝ (0 : F) := by
    rw [toSpan_zero, sub_zero]
  simpa only [toSpan_zero, map_zero, add_zero] using coneNormExt_le_add n hdecomp

/-! ### Equivalence of $\tilde{\mathbf{n}}$ and $\mathbf{n}$ under Nonempty Interior -/

/-- If `n` is a norm on `Algebra.GrothendieckAddGroup F` such that `Set.range (toSpan ℝ)` has
nonempty interior in `normTopology n`, then `coneNormExt n` is bounded above by `K * n` for some
constant `K > 0`. -/
theorem exists_coneNormExt_le_mul_of_nonempty_interior
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0)
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Algebra.GrothendieckAddGroup F, coneNormExt n x ≤ K * n x := by
  obtain ⟨s, hs⟩ := hint
  rw [mem_interior_normTopology_iff] at hs
  obtain ⟨δ, hδ, hball⟩ := hs
  have hK_pos : 0 < 2 * n s / δ + 1 :=
    add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg zero_le_two (apply_nonneg n s)) hδ.le) one_pos
  refine ⟨2 * n s / δ + 1, hK_pos, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx_ne
  · rw [map_zero, map_zero, mul_zero]
  · have hnx_ne : n x ≠ 0 := mt (hn x) hx_ne
    have hnx_pos : 0 < n x := lt_of_le_of_ne (apply_nonneg n x) hnx_ne.symm
    let ε : ℝ := δ / (2 * n x)
    have hε_pos : 0 < ε := div_pos hδ (mul_pos two_pos hnx_pos)
    have hnεx : n (ε • x) = δ / 2 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hε_pos.le]
      calc
        (δ / (2 * n x)) * n x = δ * n x / (2 * n x) := div_mul_eq_mul_div _ _ _
        _ = δ / 2 := mul_div_mul_right δ 2 hnx_ne
    have hhalf_lt : δ / 2 < δ := half_lt_self hδ
    have hy_pos_mem : s + ε • x ∈ Set.range (toSpan ℝ (F := F)) := by
      apply hball
      change n (s + ε • x - s) < δ
      rw [add_sub_cancel_left, hnεx]
      exact hhalf_lt
    have hy_neg_mem : s - ε • x ∈ Set.range (toSpan ℝ (F := F)) := by
      apply hball
      change n (s - ε • x - s) < δ
      have hsub : s - ε • x - s = -(ε • x) := by abel
      rw [hsub, map_neg_eq_map, hnεx]
      exact hhalf_lt
    obtain ⟨yPos, hyPos⟩ := hy_pos_mem
    obtain ⟨yNeg, hyNeg⟩ := hy_neg_mem
    have h2ε_pos : 0 < 2 * ε := mul_pos two_pos hε_pos
    let c : Nonneg ℝ := ⟨(2 * ε)⁻¹, inv_nonneg.mpr h2ε_pos.le⟩
    let u : F := c • yPos
    let v : F := c • yNeg
    have hu : toSpan ℝ u = (2 * ε)⁻¹ • (s + ε • x) := by
      rw [← coe_smul_toSpan, hyPos]
    have hv : toSpan ℝ v = (2 * ε)⁻¹ • (s - ε • x) := by
      rw [← coe_smul_toSpan, hyNeg]
    have hx_decomp : x = toSpan ℝ u - toSpan ℝ v := by
      rw [hu, hv, ← smul_sub]
      have hdiff : s + ε • x - (s - ε • x) = (2 * ε) • x := by
        rw [two_mul, add_smul]
        abel
      rw [hdiff, smul_smul, inv_mul_cancel₀ h2ε_pos.ne', one_smul]
    have hcost_le :
        n (toSpan ℝ u) + n (toSpan ℝ v) ≤ (2 * ε)⁻¹ * (2 * n s + 2 * (ε * n x)) := by
      rw [hu, hv, map_smul_eq_mul, map_smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr h2ε_pos.le), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2ε_pos.le)
      have h₁ : n (s + ε • x) ≤ n s + ε * n x := by
        refine (map_add_le_add n s (ε • x)).trans ?_
        rw [map_smul_eq_mul, Real.norm_of_nonneg hε_pos.le]
      have h₂ : n (s - ε • x) ≤ n s + ε * n x := by
        refine (map_sub_le_add n s (ε • x)).trans ?_
        rw [map_smul_eq_mul, Real.norm_of_nonneg hε_pos.le]
      linarith
    have hrhs_eq : (2 * ε)⁻¹ * (2 * n s + 2 * (ε * n x)) = (2 * n s / δ + 1) * n x := by
      have h2ε_eq : 2 * ε = δ / n x := by
        change 2 * (δ / (2 * n x)) = δ / n x
        field_simp [hnx_ne]
      have hεnx : 2 * (ε * n x) = δ := by
        calc
          2 * (ε * n x) = (2 * ε) * n x := (mul_assoc 2 ε (n x)).symm
          _ = (δ / n x) * n x := by rw [h2ε_eq]
          _ = δ := div_mul_cancel₀ δ hnx_ne
      rw [h2ε_eq, hεnx]
      field_simp [hδ.ne', hnx_ne]
    exact (coneNormExt_le_add n hx_decomp).trans (hcost_le.trans_eq hrhs_eq)

/-- When `n` is a norm on `Algebra.GrothendieckAddGroup F` and `Set.range (toSpan ℝ)` has nonempty
`normTopology n`-interior, `coneNormExt n` and `n` induce the exact same `UniformSpace`. -/
theorem normUniformSpace_coneNormExt_eq_of_nonempty_interior
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0)
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normUniformSpace (coneNormExt n) = normUniformSpace n := by
  obtain ⟨K, hK, hle⟩ := exists_coneNormExt_le_mul_of_nonempty_interior hn hint
  exact normUniformSpace_eq_of_equiv zero_le_one hK.le
    (fun x ↦ by simpa only [one_mul] using le_coneNormExt n x) hle

/-- When `n` is a norm on `Algebra.GrothendieckAddGroup F` and `Set.range (toSpan ℝ)` has nonempty
`normTopology n`-interior, `coneNormExt n` and `n` induce the exact same `TopologicalSpace`. -/
theorem normTopology_coneNormExt_eq_of_nonempty_interior
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0)
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normTopology (coneNormExt n) = normTopology n :=
  congrArg (@UniformSpace.toTopologicalSpace (Algebra.GrothendieckAddGroup F))
    (normUniformSpace_coneNormExt_eq_of_nonempty_interior hn hint)

end ConeNormExtension

/-! ### Canonical Intended-Domain Benchmarks -/

section Benchmarks

/-- The $\ell^\infty$ seminorm `f ↦ max |f 0| |f 1|` on `Fin 2 → ℝ`. -/
def supSeminormFinTwo : Seminorm ℝ (Fin 2 → ℝ) :=
  Seminorm.of (fun f ↦ max |f 0| |f 1|)
    (fun f g ↦ max_le
      ((abs_add_le (f 0) (g 0)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le (f 1) (g 1)).trans (add_le_add (le_max_right _ _) (le_max_right _ _))))
    (fun r f ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
        mul_max_of_nonneg _ _ (abs_nonneg r)])

theorem supSeminormFinTwo_def (f : Fin 2 → ℝ) :
    supSeminormFinTwo f = max |f 0| |f 1| :=
  rfl

@[simp, grind =]
theorem supSeminormFinTwo_apply (f : Fin 2 → ℝ) :
    supSeminormFinTwo f = max |f 0| |f 1| :=
  rfl

/-- Pullback of `supSeminormFinTwo` to the Grothendieck span of the positive quadrant
`PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
noncomputable def quadrantSupSeminorm :
    Seminorm ℝ (Algebra.GrothendieckAddGroup (PointedCone.positive ℝ (Fin 2 → ℝ))) :=
  supSeminormFinTwo.comp (positiveOrthantSpanLinearEquiv ℝ (Fin 2)).toLinearMap

theorem quadrantSupSeminorm_def :
    quadrantSupSeminorm =
      supSeminormFinTwo.comp (positiveOrthantSpanLinearEquiv ℝ (Fin 2)).toLinearMap :=
  rfl

@[simp, grind =]
theorem quadrantSupSeminorm_apply
    (z : Algebra.GrothendieckAddGroup (PointedCone.positive ℝ (Fin 2 → ℝ))) :
    quadrantSupSeminorm z =
      supSeminormFinTwo (positiveOrthantSpanLinearEquiv ℝ (Fin 2) z) :=
  rfl

/-- `quadrantSupSeminorm` is definite on the Grothendieck span of the positive quadrant in `ℝ²`. -/
theorem eq_zero_of_quadrantSupSeminorm_eq_zero
    (z : Algebra.GrothendieckAddGroup (PointedCone.positive ℝ (Fin 2 → ℝ)))
    (hz : quadrantSupSeminorm z = 0) :
    z = 0 := by
  let e := positiveOrthantSpanLinearEquiv ℝ (Fin 2)
  apply e.injective
  rw [map_zero]
  ext i
  have hmax : max |e z 0| |e z 1| = 0 := hz
  fin_cases i
  · exact abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax.le) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax.le) (abs_nonneg _))

/-- The positive quadrant has nonempty interior in `normTopology quadrantSupSeminorm`, witnessed by
the interior point `(1, 1)` with radius `1`. -/
theorem quadrantSupSeminorm_interior_nonempty :
    (@interior (Algebra.GrothendieckAddGroup (PointedCone.positive ℝ (Fin 2 → ℝ)))
      (normTopology quadrantSupSeminorm)
      (Set.range (toSpan ℝ (F := PointedCone.positive ℝ (Fin 2 → ℝ))))).Nonempty := by
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨(positiveOrthantSpanLinearEquiv ℝ (Fin 2)).symm ones, ?_⟩
  rw [mem_interior_normTopology_iff]
  refine ⟨1, one_pos, fun y hy ↦ ?_⟩
  let fy : Fin 2 → ℝ := positiveOrthantSpanLinearEquiv ℝ (Fin 2) y
  have hy' :
      quadrantSupSeminorm (y - (positiveOrthantSpanLinearEquiv ℝ (Fin 2)).symm ones) < 1 :=
    hy
  have hmax : max |(fy - ones) 0| |(fy - ones) 1| < 1 := by
    simpa only [quadrantSupSeminorm_apply, map_sub, LinearEquiv.apply_symm_apply,
      supSeminormFinTwo_apply, fy] using hy'
  have hy_nonneg : ∀ i : Fin 2, 0 ≤ fy i := fun i ↦ by
    fin_cases i
    · change 0 ≤ fy 0
      have h0 : |fy 0 - 1| < 1 := (le_max_left _ _).trans_lt hmax
      linarith [(abs_lt.mp h0).1]
    · change 0 ≤ fy 1
      have h1 : |fy 1 - 1| < 1 := (le_max_right _ _).trans_lt hmax
      linarith [(abs_lt.mp h1).1]
  let yC : PointedCone.positive ℝ (Fin 2 → ℝ) := ⟨fy, hy_nonneg⟩
  refine ⟨yC, ?_⟩
  apply (positiveOrthantSpanLinearEquiv ℝ (Fin 2)).injective
  simp only [positiveOrthantSpanLinearEquiv_toSpan, yC, fy]

/-- Concrete instantiation of `normTopology_coneNormExt_eq_of_nonempty_interior` on the positive
quadrant in `ℝ²`: `coneNormExt quadrantSupSeminorm` and `quadrantSupSeminorm` induce identical
topologies. -/
theorem normTopology_coneNormExt_quadrantSupSeminorm :
    normTopology (coneNormExt quadrantSupSeminorm) = normTopology quadrantSupSeminorm :=
  normTopology_coneNormExt_eq_of_nonempty_interior
    eq_zero_of_quadrantSupSeminorm_eq_zero quadrantSupSeminorm_interior_nonempty

/-- Even though `coneNormExt quadrantSupSeminorm` agrees with `quadrantSupSeminorm` on the positive
quadrant and induces the same norm topology, the two norms are strictly distinct on the span: at
`(1, -1)`, `quadrantSupSeminorm` takes the value `1` whereas `coneNormExt quadrantSupSeminorm` takes
the value `2`. -/
theorem coneNormExt_quadrantSupSeminorm_ne :
    coneNormExt quadrantSupSeminorm ≠ quadrantSupSeminorm := by
  intro heq
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let z := (positiveOrthantSpanLinearEquiv ℝ (Fin 2)).symm f
  have hval : quadrantSupSeminorm z = 1 := by
    dsimp only [z, f]
    rw [quadrantSupSeminorm_apply, LinearEquiv.apply_symm_apply, supSeminormFinTwo_apply]
    norm_num
  have hge2 : (2 : ℝ) ≤ coneNormExt quadrantSupSeminorm z := by
    refine le_csInf (coneDecompCosts_nonempty quadrantSupSeminorm z) ?_
    rintro c ⟨u, v, hz, rfl⟩
    have huv : (u : Fin 2 → ℝ) - (v : Fin 2 → ℝ) = f := by
      have happ := congrArg (positiveOrthantSpanLinearEquiv ℝ (Fin 2)) hz.symm
      simpa only [map_sub, positiveOrthantSpanLinearEquiv_toSpan, LinearEquiv.apply_symm_apply,
        z] using happ
    have hu0 : 1 ≤ (u : Fin 2 → ℝ) 0 := by
      have h0 : (u : Fin 2 → ℝ) 0 - (v : Fin 2 → ℝ) 0 = 1 := by
        simpa only [Pi.sub_apply, ↓reduceIte, f] using congrFun huv 0
      have hv0 : 0 ≤ (v : Fin 2 → ℝ) 0 := v.2 0
      linarith
    have hv1 : 1 ≤ (v : Fin 2 → ℝ) 1 := by
      have h1 : (u : Fin 2 → ℝ) 1 - (v : Fin 2 → ℝ) 1 = -1 := by
        simpa only [Pi.sub_apply, one_ne_zero, ↓reduceIte, f] using congrFun huv 1
      have hu1 : 0 ≤ (u : Fin 2 → ℝ) 1 := u.2 1
      linarith
    have hnu : 1 ≤ quadrantSupSeminorm (toSpan ℝ u) := by
      simp only [quadrantSupSeminorm_apply, positiveOrthantSpanLinearEquiv_toSpan,
        supSeminormFinTwo_apply]
      exact (hu0.trans (le_abs_self _)).trans (le_max_left _ _)
    have hnv : 1 ≤ quadrantSupSeminorm (toSpan ℝ v) := by
      simp only [quadrantSupSeminorm_apply, positiveOrthantSpanLinearEquiv_toSpan,
        supSeminormFinTwo_apply]
      exact (hv1.trans (le_abs_self _)).trans (le_max_right _ _)
    linarith
  have h12 : (2 : ℝ) ≤ 1 := by
    calc
      (2 : ℝ) ≤ coneNormExt quadrantSupSeminorm z := hge2
      _ = quadrantSupSeminorm z := DFunLike.congr_fun heq z
      _ = 1 := hval
  linarith

end Benchmarks

end LinearCone

end Papers.arxiv_2508_17052
