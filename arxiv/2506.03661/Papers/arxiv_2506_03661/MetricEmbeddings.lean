module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloi Tanguy, "Explicit Universal and
   Approximate-Universal Kernels on Compact Metric Spaces", arXiv:2506.03661,
   https://arxiv.org/abs/2506.03661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Metric Embeddings into $\ell^2$ and Finite-Dimensional Approximations

This module formalizes under standard Lean axioms the metric-space embeddings into $\ell^2$ and
their finite-dimensional covering and truncation approximations used to construct universal and
approximately universal kernels on compact metric spaces.

Given a compact metric space $\mathcal{X}$, we formalize:
1. Countable metric bases $(x_n)_{n \in \mathbb{N}}$ of $\mathcal{X}$ and the scaled distance-map
   embedding $\varphi : \mathcal{X} \to \ell^2$, proving that $\varphi$ is $1$-Lipschitz, injective
   when $(x_n)$ is a metric basis, a homeomorphism onto its range $V = \varphi(\mathcal{X})$, and
   bounded in $\ell^2$ norm by $\mathrm{diam}(\mathcal{X})$.
2. Finite $\eta$-cover embeddings $\hat\varphi : \mathcal{X} \to \mathbb{R}^J$ into Euclidean space
   and the greedy geometric-series splitting lemma partitioning $\sum_{n=0}^\infty q^{-n}$ across
   $J$ infinite index fibers according to prescribed weights $(\lambda_1, \dots, \lambda_J)$.
3. Voronoi-adapted balanced metric bases $(x_n)$ paired with balanced fiber assignments
   $\beta : \mathbb{N} \to \{0, \dots, J-1\}$, the linear isometry $B : \mathbb{R}^J \to \ell^2$,
   and the joint compact carrier $W = \varphi(\mathcal{X}) \cup (B \circ \hat\varphi)(\mathcal{X})$
   with uniform approximation bound $\|\varphi(x) - B(\hat\varphi(x))\|_{\ell^2} \le \eta$,
   diameter bound $\mathrm{diam}(W) \le 2\,\mathrm{diam}(\mathcal{X})$, and radius bound
   $\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$.
4. Truncated embeddings $\varphi_t : \mathcal{X} \to \mathbb{R}^N$, the zero-padding linear
   isometry $B_t : \mathbb{R}^N \to \ell^2$, and the joint compact carrier
   $W_t = \varphi(\mathcal{X}) \cup (B_t \circ \varphi_t)(\mathcal{X})$ with truncation error
   $\|\varphi(x) - B_t(\varphi_t(x))\|_{\ell^2} \le \mathrm{diam}(\mathcal{X}) / q^N$, diameter
   bound $\mathrm{diam}(W_t) \le 2\,\mathrm{diam}(\mathcal{X})$, and radius bound
   $\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$.

## Main declarations

* `Papers.arxiv_2506_03661.IsMetricBasis`, `Papers.arxiv_2506_03661.exists_isMetricBasis`:
  countable metric basis predicate and existence on nonempty compact metric spaces.
* `Papers.arxiv_2506_03661.phiScale`, `Papers.arxiv_2506_03661.ell2Embed`,
  `Papers.arxiv_2506_03661.ell2EmbedHomeomorph`: normalized distance-sequence injection
  $\varphi : \mathcal{X} \to \ell^2$ and induced homeomorphism onto its range.
* `Papers.arxiv_2506_03661.IsEtaCover`, `Papers.arxiv_2506_03661.hatPhi`:
  finite $\eta$-cover predicate and normalized Euclidean distance map
  $\hat\varphi : \mathcal{X} \to \mathbb{R}^J$.
* `Papers.arxiv_2506_03661.exists_powerSeries_split`: greedy partitioning of the geometric
  series $\sum_{n=0}^\infty q^{-n}$ into $J$ infinite subseries with prescribed weights.
* `Papers.arxiv_2506_03661.exists_adapted_basis`: existence of a Voronoi-adapted metric basis
  with evenly balanced geometric weights.
* `Papers.arxiv_2506_03661.bScale`, `Papers.arxiv_2506_03661.embedRJToEll2`,
  `Papers.arxiv_2506_03661.discretizedJointSet`: linear isometric embedding
  $B : \mathbb{R}^J \to \ell^2$, joint compact set $W$, and $\ell^2$ approximation bounds.
* `Papers.arxiv_2506_03661.phiTrunc`, `Papers.arxiv_2506_03661.padIsometry`,
  `Papers.arxiv_2506_03661.truncatedJointSet`: truncated Euclidean distance map
  $\varphi_t : \mathcal{X} \to \mathbb{R}^N$, zero-padding linear isometry
  $B_t : \mathbb{R}^N \to \ell^2$, joint compact set $W_t$, and truncation error bounds.

## Source correspondence

* `sections/univ_kernel.tex`, Section 2.2 (`prop:inj_X_l2`, Section 2.3 `thm:univ_kernel_X`
  homeomorphism step): `IsMetricBasis`, `phiScale`, `ell2Embed`, `lipschitzWith_one_ell2Embed`,
  `injective_ell2Embed`, `ell2EmbedHomeomorph`, `norm_ell2Embed_le_diam`.
* `sections/approx_univ_kernels.tex`, Section 3.2 (`eqn:embed_X_RJ`, `lemma:split_power_series`,
  `prop:adapted_basis`, `prop:B_isometry`): `IsEtaCover`, `hatPhi`, `lipschitzWith_one_hatPhi`,
  `exists_powerSeries_split`, `exists_adapted_basis`, `bScale`, `embedRJToEll2`.
* `sections/approx_univ_kernels.tex`, Section 3.3 (`prop:approx_l2` and `R_W ≤ D_X`):
  `discretizedJointSet`, `norm_ell2Embed_sub_embedRJToEll2_hatPhi_le`,
  `diam_discretizedJointSet_le`, `norm_mem_discretizedJointSet_le`.
* `sections/approx_univ_kernels.tex`, Section 3.4 (`prop:approx_l2_truncation` and `R_W ≤ D_X`):
  `phiTrunc`, `lipschitzWith_phiTrunc`, `padIsometry`, `truncatedJointSet`,
  `norm_ell2Embed_sub_padIsometry_phiTrunc_le`, `diam_truncatedJointSet_le`,
  `norm_mem_truncatedJointSet_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2506_03661

/-! ### Private $\ell^2$ and Geometric-Series Helpers -/

private theorem memℓp_two_of_summable_sq {f : ℕ → ℝ} (hf : Summable fun n : ℕ ↦ (f n) ^ 2) :
    Memℓp f 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  exact hf.congr fun n ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem summable_sq_ell2 (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun n : ℕ ↦ (f n) ^ 2 :=
  (lp.summable_inner (𝕜 := ℝ) f f).congr fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem norm_sq_ell2 (f : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑' n : ℕ, (f n) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq]

private theorem hasSum_geom_inv_pow {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦ 1 / q ^ n) (q / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hgeom := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq0).mpr hq)
  have hval : (1 - 1 / q)⁻¹ = q / (q - 1) := by field_simp [hq0.ne', hq1.ne']
  rw [← hval]
  exact hgeom.congr_fun fun _ ↦ by rw [one_div_pow]

private theorem hasSum_geom_inv_even_pow {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦ 1 / q ^ (2 * n)) (q ^ 2 / (q ^ 2 - 1)) :=
  (hasSum_geom_inv_pow (one_lt_pow₀ hq two_ne_zero)).congr_fun fun _ ↦ by rw [pow_mul]

private theorem mul_sub_one_sum_inv_pow {q : ℝ} (hq : q ≠ 0) (N : ℕ) :
    (q - 1) * (∑ n ∈ Finset.range N, (1 / q ^ n)) = q - q / q ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hqN : q ^ N ≠ 0 := pow_ne_zero N hq
    field_simp [hq, hqN]
    ring

/-! ### Section 1: Countable Metric Basis and Injection $\varphi : \mathcal{X} \to \ell^2$ -/

/-- A sequence `xSeq : ℕ → X` is a countable metric basis of `X` if every point of `X` can be
approximated within any positive distance tolerance `ε > 0` by some term of `xSeq`. -/
def IsMetricBasis {X : Type*} [MetricSpace X] (xSeq : ℕ → X) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, dist x (xSeq n) ≤ ε

/-- Unfolding characterization of `IsMetricBasis`. -/
theorem isMetricBasis_def {X : Type*} [MetricSpace X] (xSeq : ℕ → X) :
    IsMetricBasis xSeq ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, dist x (xSeq n) ≤ ε := by
  rfl

/-- A sequence in a metric space is a countable metric basis if and only if its range is dense. -/
@[simp, grind =]
theorem isMetricBasis_iff_denseRange {X : Type*} [MetricSpace X] (xSeq : ℕ → X) :
    IsMetricBasis xSeq ↔ DenseRange xSeq := by
  rw [isMetricBasis_def, Metric.denseRange_iff]
  constructor
  · intro h x ε hε
    obtain ⟨n, hn⟩ := h x (ε / 2) (half_pos hε)
    exact ⟨n, by linarith⟩
  · intro h x ε hε
    obtain ⟨n, hn⟩ := h x ε hε
    exact ⟨n, hn.le⟩

/-- Every nonempty compact metric space admits a countable metric basis. -/
theorem exists_isMetricBasis (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ xSeq : ℕ → X, IsMetricBasis xSeq := by
  simpa only [isMetricBasis_iff_denseRange] using TopologicalSpace.exists_dense_seq X

/-- Normalization factor $c_\varphi(q) = \sqrt{q^2 - 1} / q$ for the distance-sequence embedding
into $\ell^2$. -/
noncomputable def phiScale (q : ℝ) : ℝ :=
  Real.sqrt (q ^ 2 - 1) / q

/-- Definitional unfolding of `phiScale`. -/
theorem phiScale_def (q : ℝ) : phiScale q = Real.sqrt (q ^ 2 - 1) / q := by
  rfl

/-- For `1 < q`, the normalization factor `phiScale q` is strictly positive. -/
theorem phiScale_pos {q : ℝ} (hq : 1 < q) : 0 < phiScale q := by
  rw [phiScale_def]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_pow₀ hq two_ne_zero)))
    (zero_lt_one.trans hq)

/-- For `1 ≤ q`, the normalization factor `phiScale q` is nonnegative. -/
theorem phiScale_nonneg {q : ℝ} (hq : 1 ≤ q) : 0 ≤ phiScale q := by
  rw [phiScale_def]
  exact div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hq)

/-- For `1 ≤ q`, `(phiScale q) ^ 2 = (q ^ 2 - 1) / q ^ 2`. -/
theorem phiScale_sq {q : ℝ} (hq : 1 ≤ q) :
    phiScale q ^ 2 = (q ^ 2 - 1) / q ^ 2 := by
  rw [phiScale_def, div_pow, Real.sq_sqrt (by nlinarith)]

private theorem hasSum_phiScale_sq_div_pow {q : ℝ} (hq : 1 < q) :
    HasSum (fun n : ℕ ↦ phiScale q ^ 2 / q ^ (2 * n)) 1 := by
  have hval : phiScale q ^ 2 * (q ^ 2 / (q ^ 2 - 1)) = 1 := by
    rw [phiScale_sq hq.le]
    have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_one.trans hq).ne'
    have hq2 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq two_ne_zero)).ne'
    field_simp [hq0, hq2]
  rw [← hval]
  exact ((hasSum_geom_inv_even_pow hq).mul_left (phiScale q ^ 2)).congr_fun fun _ ↦ by ring

/-- For `1 < q`, the squared normalization factor cancels the geometric series
$\sum_{n=0}^\infty (1 / q^2)^n$. -/
theorem phiScale_sq_mul_geom {q : ℝ} (hq : 1 < q) :
    phiScale q ^ 2 * (∑' n : ℕ, (1 / q ^ 2) ^ n) = 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 / q ^ 2) ^ n) (q ^ 2 / (q ^ 2 - 1)) :=
    (hasSum_geom_inv_even_pow hq).congr_fun fun _ ↦ by rw [one_div_pow, pow_mul]
  rw [hgeom.tsum_eq, phiScale_sq hq.le]
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_one.trans hq).ne'
  have hq2 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq two_ne_zero)).ne'
  field_simp [hq0, hq2]

/-- For `1 < q`, the series $\sum_{n=0}^\infty c_\varphi(q)^2 / q^{2n}$ sums to `1`. -/
theorem tsum_phiScale_sq_div_pow {q : ℝ} (hq : 1 < q) :
    (∑' n : ℕ, phiScale q ^ 2 / q ^ (2 * n)) = 1 :=
  (hasSum_phiScale_sq_div_pow hq).tsum_eq

private theorem memℓp_ell2EmbedAux {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (x : X) :
    Memℓp (fun n : ℕ ↦ phiScale q * dist x (xSeq n) / q ^ n) 2 := by
  refine memℓp_two_of_summable_sq ?_
  have hsum : Summable (fun n : ℕ ↦
      Metric.diam (Set.univ : Set X) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n))) :=
    (hasSum_phiScale_sq_div_pow hq).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum
  have hdist : dist x (xSeq n) ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hdist_sq : dist x (xSeq n) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
    sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr hdist
  have hrew : (phiScale q * dist x (xSeq n) / q ^ n) ^ 2 =
      dist x (xSeq n) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)) := by rw [pow_mul]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hdist_sq (by positivity)

/-- Normalized distance-sequence embedding $\varphi : \mathcal{X} \to \ell^2$ on a compact metric
space $\mathcal{X}$, mapping $x \in \mathcal{X}$ to $(c_\varphi(q)\,d(x, x_n) / q^n)_{n \in
\mathbb{N}}$. -/
noncomputable def ell2Embed {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (x : X) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ phiScale q * dist x (xSeq n) / q ^ n, memℓp_ell2EmbedAux xSeq hq x⟩

/-- Coordinate formula for `ell2Embed`. -/
@[simp, grind =]
theorem ell2Embed_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (x : X) (n : ℕ) :
    ell2Embed xSeq hq x n = phiScale q * dist x (xSeq n) / q ^ n := by
  rfl

/-- The embedding `ell2Embed xSeq hq` is $1$-Lipschitz from `X` into $\ell^2$. -/
theorem lipschitzWith_one_ell2Embed {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) :
    LipschitzWith 1 (ell2Embed xSeq hq) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) dist_nonneg, norm_sq_ell2]
  have hsum : HasSum (fun n : ℕ ↦ dist x y ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)))
      (dist x y ^ 2) := by
    simpa only [mul_one] using (hasSum_phiScale_sq_div_pow hq).mul_left (dist x y ^ 2)
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_sq_ell2 (ell2Embed xSeq hq x - ell2Embed xSeq hq y)) hsum.summable
    |>.trans_eq hsum.tsum_eq
  simp only [lp.coeFn_sub, Pi.sub_apply, ell2Embed_apply]
  have hrew : (phiScale q * dist x (xSeq n) / q ^ n - phiScale q * dist y (xSeq n) / q ^ n) ^ 2 =
      (dist x (xSeq n) - dist y (xSeq n)) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)) := by
    rw [pow_mul]; ring
  rw [hrew]
  have habs : (dist x (xSeq n) - dist y (xSeq n)) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg _) dist_nonneg |>.mpr (abs_dist_sub_le x y (xSeq n))
  exact mul_le_mul_of_nonneg_right habs (by positivity)

/-- The embedding `ell2Embed xSeq hq` is continuous. -/
theorem continuous_ell2Embed {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) :
    Continuous (ell2Embed xSeq hq) := by
  exact (lipschitzWith_one_ell2Embed xSeq hq).continuous

/-- The diameter of the range of `ell2Embed xSeq hq` is at most the diameter of `X`. -/
theorem diam_range_ell2Embed_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) :
    Metric.diam (Set.range (ell2Embed xSeq hq)) ≤ Metric.diam (Set.univ : Set X) := by
  rw [← Set.image_univ]
  simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_one_ell2Embed xSeq hq).diam_image_le Set.univ isCompact_univ.isBounded

/-- When `xSeq` is a countable metric basis of `X`, `ell2Embed xSeq hq` is injective. -/
theorem injective_ell2Embed {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) :
    Function.Injective (ell2Embed xSeq hq) := by
  intro x y hxy
  by_contra hne
  have hd : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨n, hn⟩ := hb x (dist x y / 3) (by linarith)
  have hcoord : ell2Embed xSeq hq x n = ell2Embed xSeq hq y n :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v n) hxy
  simp only [ell2Embed_apply] at hcoord
  have hq0 : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) n
  have hc : 0 < phiScale q := phiScale_pos hq
  have hdist_eq : dist x (xSeq n) = dist y (xSeq n) :=
    mul_left_cancel₀ hc.ne' ((div_left_inj₀ hq0.ne').mp hcoord)
  have htri : dist x y ≤ dist x (xSeq n) + dist (xSeq n) y := dist_triangle x (xSeq n) y
  rw [dist_comm (xSeq n) y, ← hdist_eq] at htri
  linarith

/-- When `xSeq` is a countable metric basis of `X`, `ell2Embed xSeq hq` is a closed topological
embedding. -/
theorem isClosedEmbedding_ell2Embed {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) :
    Topology.IsClosedEmbedding (ell2Embed xSeq hq) := by
  exact (continuous_ell2Embed xSeq hq).isClosedEmbedding (injective_ell2Embed hb hq)

/-- Homeomorphism between a compact metric space `X` and its image `Set.range (ell2Embed xSeq hq)`
in $\ell^2$, induced by a countable metric basis `xSeq`. -/
noncomputable def ell2EmbedHomeomorph {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) :
    X ≃ₜ Set.range (ell2Embed xSeq hq) :=
  (isClosedEmbedding_ell2Embed hb hq).isEmbedding.toHomeomorph

/-- Underlying point value of `ell2EmbedHomeomorph`. -/
@[simp, grind =]
theorem ell2EmbedHomeomorph_apply_coe {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) (x : X) :
    ((ell2EmbedHomeomorph hb hq x : Set.range (ell2Embed xSeq hq)) : lp (fun _ : ℕ ↦ ℝ) 2) =
      ell2Embed xSeq hq x := by
  rfl

/-- Inverse evaluation of `ell2EmbedHomeomorph` on `ell2Embed xSeq hq x`. -/
@[simp, grind =]
theorem ell2EmbedHomeomorph_symm_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) (x : X) :
    (ell2EmbedHomeomorph hb hq).symm ⟨ell2Embed xSeq hq x, ⟨x, rfl⟩⟩ = x := by
  exact (isClosedEmbedding_ell2Embed hb hq).isEmbedding.toHomeomorph_symm_apply x

/-- Every point `x : X` embeds under `ell2Embed` with $\ell^2$ norm at most `diam(X)`. -/
theorem norm_ell2Embed_le_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (x : X) :
    ‖ell2Embed xSeq hq x‖ ≤ Metric.diam (Set.univ : Set X) := by
  rw [← sq_le_sq₀ (norm_nonneg _) Metric.diam_nonneg, norm_sq_ell2]
  have hsum : HasSum (fun n : ℕ ↦
      Metric.diam (Set.univ : Set X) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)))
      (Metric.diam (Set.univ : Set X) ^ 2) := by
    simpa only [mul_one] using
      (hasSum_phiScale_sq_div_pow hq).mul_left (Metric.diam (Set.univ : Set X) ^ 2)
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_sq_ell2 (ell2Embed xSeq hq x)) hsum.summable |>.trans_eq hsum.tsum_eq
  simp only [ell2Embed_apply]
  have hrew : (phiScale q * dist x (xSeq n) / q ^ n) ^ 2 =
      dist x (xSeq n) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)) := by rw [pow_mul]; ring
  rw [hrew]
  have hdist : dist x (xSeq n) ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hdist_sq : dist x (xSeq n) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
    sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr hdist
  exact mul_le_mul_of_nonneg_right hdist_sq (by positivity)

/-! ### Section 2: Finite $\eta$-Cover Embedding $\hat\varphi$ and Geometric Series Splitting -/

/-- A finite family `y : Fin J → X` is an `η`-cover of `X` with distinct centers if `y` is
injective and closed balls of radius `η` around `y j` cover `X`. -/
def IsEtaCover {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) (η : ℝ) : Prop :=
  Function.Injective y ∧ ∀ x : X, ∃ j : Fin J, dist x (y j) ≤ η

/-- Unfolding characterization of `IsEtaCover`. -/
theorem isEtaCover_def {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) (η : ℝ) :
    IsEtaCover y η ↔ Function.Injective y ∧ ∀ x : X, ∃ j : Fin J, dist x (y j) ≤ η := by
  rfl

/-- Normalized finite-cover distance map $\hat\varphi : \mathcal{X} \to \mathbb{R}^J$, sending $x$
to $(d(x, y_j) / \sqrt{J})_{j \in \mathrm{Fin}\,J}$ in `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def hatPhi {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) (x : X) :
    EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 (fun j : Fin J ↦ dist x (y j) / Real.sqrt (J : ℝ))

/-- Definitional unfolding of `hatPhi`. -/
theorem hatPhi_def {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) (x : X) :
    hatPhi y x = WithLp.toLp 2 (fun j : Fin J ↦ dist x (y j) / Real.sqrt (J : ℝ)) := by
  rfl

/-- Coordinate formula for `hatPhi`. -/
@[simp, grind =]
theorem hatPhi_apply {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) (x : X) (j : Fin J) :
    (hatPhi y x).ofLp j = dist x (y j) / Real.sqrt (J : ℝ) := by
  rfl

/-- The finite-cover distance map `hatPhi y` is $1$-Lipschitz into `EuclideanSpace ℝ (Fin J)`. -/
theorem lipschitzWith_one_hatPhi {X : Type*} [MetricSpace X] {J : ℕ} (y : Fin J → X) :
    LipschitzWith 1 (hatPhi y) := by
  refine LipschitzWith.mk_one fun x x' ↦ ?_
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) dist_nonneg, EuclideanSpace.real_norm_sq_eq]
  rcases eq_or_ne J 0 with rfl | hJ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact sq_nonneg _
  · have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
    calc
      ∑ j : Fin J, ((hatPhi y x - hatPhi y x').ofLp j) ^ 2
          = ∑ j : Fin J, (dist x (y j) - dist x' (y j)) ^ 2 / (J : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [PiLp.sub_apply, hatPhi_apply]
            rw [← sub_div, div_pow, Real.sq_sqrt hJpos.le]
      _ ≤ ∑ _j : Fin J, dist x x' ^ 2 / (J : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have habs : (dist x (y j) - dist x' (y j)) ^ 2 ≤ dist x x' ^ 2 := by
              rw [← sq_abs]
              exact sq_le_sq₀ (abs_nonneg _) dist_nonneg |>.mpr (abs_dist_sub_le x x' (y j))
            exact div_le_div_of_nonneg_right habs hJpos.le
      _ = dist x x' ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hJpos.ne']

/-- Explicit Euclidean inner product of `hatPhi y x` and `hatPhi y x'` for `0 < J`. -/
theorem inner_hatPhi_eq {X : Type*} [MetricSpace X] {J : ℕ} (hJ : 0 < J) (y : Fin J → X)
    (x x' : X) :
    ⟪hatPhi y x, hatPhi y x'⟫_ℝ =
      (1 / (J : ℝ)) * ∑ j : Fin J, dist x (y j) * dist x' (y j) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (hatPhi y x').ofLp j * (hatPhi y x).ofLp j =
    1 / (J : ℝ) * (dist x (y j) * dist x' (y j))
  rw [hatPhi_apply, hatPhi_apply, div_mul_div_comm, Real.mul_self_sqrt hJpos.le]
  ring

/-- Explicit squared Euclidean distance between `hatPhi y x` and `hatPhi y x'` for `0 < J`. -/
theorem norm_hatPhi_sub_sq_eq {X : Type*} [MetricSpace X] {J : ℕ} (hJ : 0 < J) (y : Fin J → X)
    (x x' : X) :
    ‖hatPhi y x - hatPhi y x'‖ ^ 2 =
      (1 / (J : ℝ)) * ∑ j : Fin J, (dist x (y j) - dist x' (y j)) ^ 2 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((hatPhi y x - hatPhi y x').ofLp j) ^ 2 =
    1 / (J : ℝ) * (dist x (y j) - dist x' (y j)) ^ 2
  simp only [PiLp.sub_apply, hatPhi_apply]
  rw [← sub_div, div_pow, Real.sq_sqrt hJpos.le]
  ring

/-- On a compact metric space `X`, the Euclidean norm of `hatPhi y x` is at most `diam(X)`. -/
theorem norm_hatPhi_le_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (y : Fin J → X) (x : X) :
    ‖hatPhi y x‖ ≤ Metric.diam (Set.univ : Set X) := by
  rw [← sq_le_sq₀ (norm_nonneg _) Metric.diam_nonneg, EuclideanSpace.real_norm_sq_eq]
  rcases eq_or_ne J 0 with rfl | hJ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact sq_nonneg _
  · have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
    calc
      ∑ j : Fin J, ((hatPhi y x).ofLp j) ^ 2
          = ∑ j : Fin J, dist x (y j) ^ 2 / (J : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hatPhi_apply, div_pow, Real.sq_sqrt hJpos.le]
      _ ≤ ∑ _j : Fin J, Metric.diam (Set.univ : Set X) ^ 2 / (J : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdist : dist x (y j) ≤ Metric.diam (Set.univ : Set X) :=
              Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
            have hsq : dist x (y j) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
              sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr hdist
            exact div_le_div_of_nonneg_right hsq hJpos.le
      _ = Metric.diam (Set.univ : Set X) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hJpos.ne']

private noncomputable def powerSeriesCand {J n : ℕ} (prev : Fin n → Fin J) (q : ℝ)
    (lam : Fin J → ℝ) : Finset (Fin J) :=
  @Finset.filter (Fin J)
    (fun j ↦
      (∑ k : Fin n, if prev k = j then 1 / q ^ (k : ℕ) else 0) + 1 / q ^ n <
        lam j * (q / (q - 1)))
    (Classical.decPred _) Finset.univ

private theorem mem_powerSeriesCand {J n : ℕ} {prev : Fin n → Fin J} {q : ℝ}
    {lam : Fin J → ℝ} {j : Fin J} :
    j ∈ powerSeriesCand prev q lam ↔
      (∑ k : Fin n, if prev k = j then 1 / q ^ (k : ℕ) else 0) + 1 / q ^ n <
        lam j * (q / (q - 1)) := by
  unfold powerSeriesCand
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

private noncomputable def powerSeriesPrefix {J : ℕ} (hJ : 2 ≤ J) (q : ℝ) (lam : Fin J → ℝ) :
    (n : ℕ) → Fin n → Fin J
  | 0 => Fin.elim0
  | n + 1 =>
    let prev := powerSeriesPrefix hJ q lam n
    let cand := powerSeriesCand prev q lam
    let next : Fin J :=
      @dite (Fin J) cand.Nonempty (Classical.dec _)
        (fun h ↦ cand.min' h) (fun _ ↦ ⟨0, by omega⟩)
    Fin.snoc prev next

private noncomputable def greedyAlpha {J : ℕ} (hJ : 2 ≤ J) (q : ℝ) (lam : Fin J → ℝ) (n : ℕ) :
    Fin J :=
  powerSeriesPrefix hJ q lam (n + 1) (Fin.last n)

private theorem powerSeriesPrefix_eq_greedyAlpha {J : ℕ} (hJ : 2 ≤ J) (q : ℝ)
    (lam : Fin J → ℝ) :
    ∀ (N : ℕ) (k : Fin N), powerSeriesPrefix hJ q lam N k = greedyAlpha hJ q lam (k : ℕ)
  | 0, k => Fin.elim0 k
  | N + 1, k => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rfl
    · dsimp only [powerSeriesPrefix]
      rw [Fin.snoc_castSucc, powerSeriesPrefix_eq_greedyAlpha hJ q lam N i, Fin.val_castSucc]

private theorem greedyAlpha_partial_lt {J : ℕ} (hJ : 2 ≤ J) {q : ℝ} (hq1 : 1 < q)
    (hqJ : q < 1 + 1 / ((J : ℝ) - 1)) {lam : Fin J → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_sum : ∑ j : Fin J, lam j = 1) :
    ∀ (N : ℕ) (j : Fin J),
      (∑ n ∈ Finset.range N, if greedyAlpha hJ q lam n = j then 1 / q ^ n else 0) <
        lam j * (q / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqsub : 0 < q - 1 := sub_pos.mpr hq1
  have hS : 0 < q / (q - 1) := div_pos hq0 hqsub
  have hJ1 : 0 < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.ofNat_le_cast.mpr hJ
    linarith
  intro N
  induction N with
  | zero =>
    intro j
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_pos (hlam_pos j) hS
  | succ N ih =>
    let α := greedyAlpha hJ q lam
    let S := q / (q - 1)
    let cand := powerSeriesCand (powerSeriesPrefix hJ q lam N) q lam
    have hsum_eq : ∀ j : Fin J,
        (∑ k : Fin N, if powerSeriesPrefix hJ q lam N k = j then 1 / q ^ (k : ℕ) else 0) =
          ∑ n ∈ Finset.range N, if α n = j then 1 / q ^ n else 0 := by
      intro j
      have hcongr : (∑ k : Fin N,
          if powerSeriesPrefix hJ q lam N k = j then 1 / q ^ (k : ℕ) else 0) =
          ∑ k : Fin N, if α (k : ℕ) = j then 1 / q ^ (k : ℕ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [powerSeriesPrefix_eq_greedyAlpha]
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun n ↦ if α n = j then 1 / q ^ n else 0) N]
    have hcand : cand.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ j : Fin J,
          lam j * S ≤ (∑ n ∈ Finset.range N, if α n = j then 1 / q ^ n else 0) + 1 / q ^ N := by
        intro j
        have hj : j ∉ cand := by rw [hempty]; exact Finset.notMem_empty j
        rw [mem_powerSeriesCand, not_lt, hsum_eq j] at hj
        exact hj
      have hsum_le : ∑ j : Fin J, lam j * S ≤
          ∑ j : Fin J, ((∑ n ∈ Finset.range N, if α n = j then 1 / q ^ n else 0) + 1 / q ^ N) :=
        Finset.sum_le_sum fun j _ ↦ hge j
      have hlhs : ∑ j : Fin J, lam j * S = S := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
      have hrhs : ∑ j : Fin J,
          ((∑ n ∈ Finset.range N, if α n = j then 1 / q ^ n else 0) + 1 / q ^ N) =
          (∑ n ∈ Finset.range N, 1 / q ^ n) + (J : ℝ) / q ^ N := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have hpart : ∑ x ∈ Finset.range N, ∑ y : Fin J,
            (if α x = y then 1 / q ^ x else 0) = ∑ x ∈ Finset.range N, 1 / q ^ x :=
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hpart]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hlhs, hrhs] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le hqsub.le
      have hS_cancel : (q - 1) * S = q := by dsimp only [S]; field_simp [hqsub.ne']
      rw [hS_cancel, mul_add, mul_sub_one_sum_inv_pow hq0.ne' N] at hmul
      have hqN : 0 < q ^ N := pow_pos hq0 N
      have hnum : q ≤ (q - 1) * (J : ℝ) := by
        have hdiv : q / q ^ N ≤ (q - 1) * ((J : ℝ) / q ^ N) := by linarith
        rw [← mul_div_assoc] at hdiv
        exact (div_le_div_iff_of_pos_right hqN).mp hdiv
      have h1 : 1 ≤ (q - 1) * ((J : ℝ) - 1) := by linarith
      have h2 : 1 / ((J : ℝ) - 1) ≤ q - 1 := (div_le_iff₀ hJ1).mpr h1
      linarith
    have hαN : α N = cand.min' hcand := by
      change powerSeriesPrefix hJ q lam (N + 1) (Fin.last N) = cand.min' hcand
      dsimp only [powerSeriesPrefix]
      rw [Fin.snoc_last]
      split_ifs with h
      · rfl
      · exact (h hcand).elim
    intro j
    rw [Finset.sum_range_succ]
    split_ifs with hEq
    · have hmem : j ∈ cand := by
        rw [← hEq]
        change α N ∈ cand
        rw [hαN]
        exact Finset.min'_mem cand hcand
      rw [mem_powerSeriesCand, hsum_eq j] at hmem
      exact hmem
    · rw [add_zero]
      exact ih j

/-- Equivalence between a subtype `tsum` over a singleton fiber `β ⁻¹' {j}` and an indicator
`tsum` over the ambient index type. -/
theorem tsum_preimage_singleton_eq_ite {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {ι J : Type*} [DecidableEq J] (β : ι → J) (f : ι → α) (j : J) :
    (∑' n : β ⁻¹' {j}, f (n : ι)) = ∑' n : ι, if β n = j then f n else 0 := by
  rw [_root_.tsum_subtype (β ⁻¹' {j}) f]
  refine tsum_congr fun n ↦ ?_
  by_cases h : β n = j <;> simp [Set.indicator, h]

/-- Greedy geometric-series splitting: for `2 ≤ J`, `1 < q < 1 + 1 / (J - 1)`, and positive
weights `lam : Fin J → ℝ` in `(0, 1)` summing to `1`, there exists `α : ℕ → Fin J` with infinite
fibers such that each fiber subseries sums to `lam j * (q / (q - 1))`. -/
theorem exists_powerSeries_split {J : ℕ} (hJ : 2 ≤ J) {q : ℝ} (hq1 : 1 < q)
    (hqJ : q < 1 + 1 / ((J : ℝ) - 1)) {lam : Fin J → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_lt : ∀ j, lam j < 1) (hlam_sum : ∑ j : Fin J, lam j = 1) :
    ∃ α : ℕ → Fin J,
      (∀ j : Fin J, (α ⁻¹' {j}).Infinite) ∧
      ∀ j : Fin J, (∑' n : ℕ, if α n = j then 1 / q ^ n else 0) = lam j * (q / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let α := greedyAlpha hJ q lam
  let S := q / (q - 1)
  have hpart := greedyAlpha_partial_lt hJ hq1 hqJ hlam_pos hlam_sum
  have hsummable : ∀ j : Fin J, Summable (fun n : ℕ ↦ if α n = j then 1 / q ^ n else 0) := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ ?_)
      (hasSum_geom_inv_pow hq1).summable
    split_ifs
    · exact le_rfl
    · positivity
  have htsum_le : ∀ j : Fin J,
      (∑' n : ℕ, if α n = j then 1 / q ^ n else 0) ≤ lam j * S := by
    intro j
    refine (hsummable j).tsum_le_of_sum_le fun s ↦ ?_
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hmono : ∑ n ∈ s, (if α n = j then 1 / q ^ n else 0) ≤
        ∑ n ∈ Finset.range (s.sup id + 1), (if α n = j then 1 / q ^ n else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> positivity
    exact hmono.trans (hpart (s.sup id + 1) j).le
  have hsum_all : ∑ j : Fin J, (∑' n : ℕ, if α n = j then 1 / q ^ n else 0) =
      ∑ j : Fin J, lam j * S := by
    have htot : HasSum (fun n : ℕ ↦ ∑ j : Fin J, if α n = j then 1 / q ^ n else 0)
        (∑ j : Fin J, ∑' n : ℕ, if α n = j then 1 / q ^ n else 0) :=
      hasSum_sum fun j _ ↦ (hsummable j).hasSum
    have htot' : HasSum (fun n : ℕ ↦ ∑ j : Fin J, if α n = j then 1 / q ^ n else 0) S :=
      (hasSum_geom_inv_pow hq1).congr_fun fun _ ↦ by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [htot.unique htot', ← Finset.sum_mul, hlam_sum, one_mul]
  have htsum_eq : ∀ j : Fin J,
      (∑' n : ℕ, if α n = j then 1 / q ^ n else 0) = lam j * S := fun j ↦
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun k _ ↦ htsum_le k)).mp hsum_all j
      (Finset.mem_univ j)
  have hinf : ∀ j : Fin J, (α ⁻¹' {j}).Infinite := by
    intro j hfin
    have hbound : lam j < 1 := hlam_lt j
    let M : ℕ := hfin.toFinset.sup id + 1
    have hzero : ∀ n ∉ Finset.range M, (if α n = j then 1 / q ^ n else 0) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hnot : α n ≠ j := fun hEq ↦ by
        have hle : n ≤ hfin.toFinset.sup id :=
          Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hEq)
        omega
      rw [ite_eq_right hnot]
    have htrunc : (∑' n : ℕ, if α n = j then 1 / q ^ n else 0) =
        ∑ n ∈ Finset.range M, if α n = j then 1 / q ^ n else 0 := tsum_eq_sum hzero
    have hstrict := hpart M j
    have hlt_one : lam j * S < S := mul_lt_of_lt_one_left (div_pos hq0 (sub_pos.mpr hq1)) hbound
    linarith [htsum_eq j, htrunc, hstrict, hlt_one]
  exact ⟨α, hinf, htsum_eq⟩

/-- Subtype-series form of `exists_powerSeries_split`. -/
theorem exists_powerSeries_split_subtype {J : ℕ} (hJ : 2 ≤ J) {q : ℝ} (hq1 : 1 < q)
    (hqJ : q < 1 + 1 / ((J : ℝ) - 1)) {lam : Fin J → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam_lt : ∀ j, lam j < 1) (hlam_sum : ∑ j : Fin J, lam j = 1) :
    ∃ α : ℕ → Fin J,
      (∀ j : Fin J, (α ⁻¹' {j}).Infinite) ∧
      ∀ j : Fin J, (∑' n : α ⁻¹' {j}, 1 / q ^ (n : ℕ)) = lam j * (q / (q - 1)) := by
  obtain ⟨α, hinf, hsum⟩ := exists_powerSeries_split hJ hq1 hqJ hlam_pos hlam_lt hlam_sum
  refine ⟨α, hinf, fun j ↦ ?_⟩
  rw [tsum_preimage_singleton_eq_ite α (fun n : ℕ ↦ 1 / q ^ n) j, hsum j]

/-! ### Section 3: Adapted Balanced Basis, Isometry $B : \mathbb{R}^J \to \ell^2$, and $W$ -/

private noncomputable def nearestCenterIdx {X : Type*} [MetricSpace X] {J : ℕ} (hJ : 0 < J)
    (y : Fin J → X) (x : X) : Fin J := by
  classical
  have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩
  let dmin : ℝ := Finset.univ.inf' hne (fun m : Fin J ↦ dist x (y m))
  let mins : Finset (Fin J) := Finset.univ.filter (fun m : Fin J ↦ dist x (y m) ≤ dmin)
  have hmins : mins.Nonempty := by
    obtain ⟨m, hm_univ, hm_eq⟩ := Finset.exists_mem_eq_inf' hne (fun m : Fin J ↦ dist x (y m))
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_univ, hm_eq.symm.le⟩⟩
  exact mins.min' hmins

private theorem dist_nearestCenterIdx_le {X : Type*} [MetricSpace X] {J : ℕ} (hJ : 0 < J)
    (y : Fin J → X) (x : X) (m : Fin J) :
    dist x (y (nearestCenterIdx hJ y x)) ≤ dist x (y m) := by
  classical
  have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩
  let dmin : ℝ := Finset.univ.inf' hne (fun k : Fin J ↦ dist x (y k))
  let mins : Finset (Fin J) := Finset.univ.filter (fun k : Fin J ↦ dist x (y k) ≤ dmin)
  have hmins : mins.Nonempty := by
    obtain ⟨k, hk_univ, hk_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k : Fin J ↦ dist x (y k))
    exact ⟨k, Finset.mem_filter.mpr ⟨hk_univ, hk_eq.symm.le⟩⟩
  have hmem : nearestCenterIdx hJ y x ∈ mins := Finset.min'_mem mins hmins
  exact (Finset.mem_filter.mp hmem).2.trans
    (Finset.inf'_le (fun k : Fin J ↦ dist x (y k)) (Finset.mem_univ m))

private theorem nearestCenterIdx_center {X : Type*} [MetricSpace X] {J : ℕ} (hJ : 0 < J)
    {y : Fin J → X} (hy : Function.Injective y) (j : Fin J) :
    nearestCenterIdx hJ y (y j) = j := by
  have hle := dist_nearestCenterIdx_le hJ y (y j) j
  rw [dist_self] at hle
  exact hy (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Existence of a Voronoi-adapted countable metric basis: for `2 ≤ J`, distinct points
`y : Fin J → X` in a compact metric space `X`, and `1 < q < √(1 + 1 / (J - 1))`, there exist a
countable metric basis `xSeq : ℕ → X` and an infinite-fiber assignment `β : ℕ → Fin J` such that
`y (β n)` is a nearest center to `xSeq n` for every `n` and the even-power geometric series splits
evenly across the `J` fibers of `β`. -/
theorem exists_adapted_basis {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 2 ≤ J) {y : Fin J → X} (hy : Function.Injective y)
    {q : ℝ} (hq1 : 1 < q) (hqJ : q < Real.sqrt (1 + 1 / ((J : ℝ) - 1))) :
    ∃ (xSeq : ℕ → X) (β : ℕ → Fin J),
      IsMetricBasis xSeq ∧
      (∀ j : Fin J, (β ⁻¹' {j}).Infinite) ∧
      (∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j)) ∧
      ∀ j : Fin J,
        (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) =
          (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)) := by
  have hJ0 : 0 < J := by omega
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ0
  have hJ1 : 0 < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.ofNat_le_cast.mpr hJ
    linarith
  have hq2_gt : 1 < q ^ 2 := one_lt_pow₀ hq1 two_ne_zero
  have hrad_nonneg : 0 ≤ 1 + 1 / ((J : ℝ) - 1) := by positivity
  have hq2_lt : q ^ 2 < 1 + 1 / ((J : ℝ) - 1) := by
    have hsq := sq_lt_sq₀ (zero_le_one.trans hq1.le) (Real.sqrt_nonneg _) |>.mpr hqJ
    rwa [Real.sq_sqrt hrad_nonneg] at hsq
  have hlam_pos : ∀ _j : Fin J, 0 < (1 / (J : ℝ)) := fun _ ↦ by positivity
  have hlam_lt : ∀ _j : Fin J, (1 / (J : ℝ)) < 1 := fun _ ↦ (div_lt_one hJpos).mpr (by linarith)
  have hlam_sum : ∑ _j : Fin J, (1 / (J : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hJpos.ne']
  obtain ⟨β, hβ_inf, hβ_sum⟩ :=
    exists_powerSeries_split hJ hq2_gt hq2_lt hlam_pos hlam_lt hlam_sum
  let cell : Fin J → Set X := fun j ↦ {x : X | nearestCenterIdx hJ0 y x = j}
  have hz_exists : ∀ j : Fin J, ∃ z : ℕ → cell j, DenseRange z := fun j ↦ by
    have : Nonempty (cell j) := ⟨⟨y j, nearestCenterIdx_center hJ0 hy j⟩⟩
    exact TopologicalSpace.exists_dense_seq (cell j)
  choose z hz_dense using hz_exists
  let ω : (j : Fin J) → ↥(β ⁻¹' {j}) ≃ ℕ := fun j ↦
    (@Nat.Subtype.orderIsoOfNat (β ⁻¹' {j}) (hβ_inf j).to_subtype).toEquiv.symm
  let xSeq : ℕ → X := fun n ↦ (z (β n) (ω (β n) ⟨n, rfl⟩) : X)
  have hxSeq_apply : ∀ (j : Fin J) (m : ↥(β ⁻¹' {j})), xSeq (m : ℕ) = (z j (ω j m) : X) := by
    rintro j ⟨n, hn⟩
    have hj : β n = j := hn
    subst hj
    rfl
  refine ⟨xSeq, β, ?_, hβ_inf, ?_, ?_⟩
  · rw [isMetricBasis_def]
    intro x ε hε
    let j0 : Fin J := nearestCenterIdx hJ0 y x
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (hz_dense j0) ⟨x, rfl⟩ ε hε
    let m : ↥(β ⁻¹' {j0}) := (ω j0).symm k
    refine ⟨(m : ℕ), ?_⟩
    rw [hxSeq_apply j0 m, (ω j0).apply_symm_apply k]
    exact hk.le
  · intro n j
    have hcell : nearestCenterIdx hJ0 y (xSeq n) = β n :=
      (z (β n) (ω (β n) ⟨n, rfl⟩)).2
    rw [← hcell]
    exact dist_nearestCenterIdx_le hJ0 y (xSeq n) j
  · intro j
    rw [← hβ_sum j]
    exact tsum_congr fun _ ↦ by rw [pow_mul]

/-- Subtype-series formulation of `exists_adapted_basis`, expressing the balanced geometric-series
identity directly over each fiber subtype `β ⁻¹' {j}`. -/
theorem exists_adapted_basis_subtype {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 2 ≤ J) {y : Fin J → X} (hy : Function.Injective y)
    {q : ℝ} (hq1 : 1 < q) (hqJ : q < Real.sqrt (1 + 1 / ((J : ℝ) - 1))) :
    ∃ (xSeq : ℕ → X) (β : ℕ → Fin J),
      IsMetricBasis xSeq ∧
      (∀ j : Fin J, (β ⁻¹' {j}).Infinite) ∧
      (∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j)) ∧
      ∀ j : Fin J,
        (∑' n : β ⁻¹' {j}, 1 / q ^ (2 * (n : ℕ))) =
          (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)) := by
  obtain ⟨xSeq, β, hb, hinf, hnear, hsum⟩ := exists_adapted_basis hJ hy hq1 hqJ
  refine ⟨xSeq, β, hb, hinf, hnear, fun j ↦ ?_⟩
  rw [tsum_preimage_singleton_eq_ite β (fun n : ℕ ↦ 1 / q ^ (2 * n)) j, hsum j]

/-- Normalization factor $c_B(J, q) = \sqrt{J (q^2 - 1)} / q$ for the linear isometry
$B : \mathbb{R}^J \to \ell^2$. -/
noncomputable def bScale (J : ℕ) (q : ℝ) : ℝ :=
  Real.sqrt ((J : ℝ) * (q ^ 2 - 1)) / q

/-- Definitional unfolding of `bScale`. -/
theorem bScale_def (J : ℕ) (q : ℝ) :
    bScale J q = Real.sqrt ((J : ℝ) * (q ^ 2 - 1)) / q := by
  rfl

/-- For `1 ≤ q`, `(bScale J q) ^ 2 = J * (q ^ 2 - 1) / q ^ 2`. -/
theorem bScale_sq (J : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    bScale J q ^ 2 = (J : ℝ) * (q ^ 2 - 1) / q ^ 2 := by
  rw [bScale_def, div_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg J) (by nlinarith))]

/-- Relation $c_B(J, q) / \sqrt{J} = c_\varphi(q)$ for `0 < J`. -/
theorem bScale_div_sqrt_eq_phiScale {J : ℕ} (hJ : 0 < J) (q : ℝ) :
    bScale J q / Real.sqrt (J : ℝ) = phiScale q := by
  have hsqrt : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ)).ne'
  rw [bScale_def, phiScale_def, Real.sqrt_mul (Nat.cast_nonneg J)]
  field_simp [hsqrt]

private theorem hasSum_embedRJToEll2Aux {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (u : EuclideanSpace ℝ (Fin J)) :
    HasSum (fun n : ℕ ↦ (bScale J q * u.ofLp (β n) / q ^ n) ^ 2) (‖u‖ ^ 2) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 (zero_lt_one.trans hq1).ne'
  have hq2 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).ne'
  have hfib_summable : ∀ j : Fin J,
      Summable (fun n : ℕ ↦ if β n = j then 1 / q ^ (2 * n) else 0) := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ ?_)
      (hasSum_geom_inv_even_pow hq1).summable
    split_ifs
    · exact le_rfl
    · positivity
  have hfib_hasSum : ∀ j : Fin J,
      HasSum (fun n : ℕ ↦ (u.ofLp j) ^ 2 * bScale J q ^ 2 *
        (if β n = j then 1 / q ^ (2 * n) else 0)) ((u.ofLp j) ^ 2) := by
    intro j
    have hs := (hfib_summable j).hasSum.mul_left ((u.ofLp j) ^ 2 * bScale J q ^ 2)
    have hcancel : (u.ofLp j) ^ 2 * bScale J q ^ 2 *
        (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (u.ofLp j) ^ 2 := by
      rw [hβ j, bScale_sq J hq1.le]
      field_simp [hJpos.ne', hq0, hq2]
    rwa [hcancel] at hs
  have htot := hasSum_sum (s := (Finset.univ : Finset (Fin J))) fun j _ ↦ hfib_hasSum j
  rw [← EuclideanSpace.real_norm_sq_eq u] at htot
  refine htot.congr_fun fun n ↦ ?_
  have hpt : ∑ j : Fin J, (u.ofLp j) ^ 2 * bScale J q ^ 2 *
      (if β n = j then 1 / q ^ (2 * n) else 0) =
      (u.ofLp (β n)) ^ 2 * bScale J q ^ 2 * (1 / q ^ (2 * n)) := by
    trans ∑ j : Fin J, if β n = j then
        (u.ofLp j) ^ 2 * bScale J q ^ 2 * (1 / q ^ (2 * n)) else 0
    · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hpt, pow_mul]
  ring

/-- Linear isometric embedding $B : \mathbb{R}^J \to \ell^2$ associated with a balanced index
assignment $\beta : \mathbb{N} \to \mathrm{Fin}\,J$, mapping $u \in \mathbb{R}^J$ to
$(c_B(J, q)\,u_{\beta(n)} / q^n)_{n \in \mathbb{N}}$. -/
noncomputable def embedRJToEll2 {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    EuclideanSpace ℝ (Fin J) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun n : ℕ ↦ bScale J q * u.ofLp (β n) / q ^ n,
    memℓp_two_of_summable_sq (hasSum_embedRJToEll2Aux hJ hq1 β hβ u).summable⟩
  map_add' u v := by
    ext n
    change bScale J q * (u + v).ofLp (β n) / q ^ n =
      bScale J q * u.ofLp (β n) / q ^ n + bScale J q * v.ofLp (β n) / q ^ n
    simp only [PiLp.add_apply]; ring
  map_smul' c u := by
    ext n
    change bScale J q * (c • u).ofLp (β n) / q ^ n = c * (bScale J q * u.ofLp (β n) / q ^ n)
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  norm_map' u := by
    have hsq : ‖(⟨fun n : ℕ ↦ bScale J q * u.ofLp (β n) / q ^ n,
        memℓp_two_of_summable_sq (hasSum_embedRJToEll2Aux hJ hq1 β hβ u).summable⟩ :
        lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_ell2]
      exact (hasSum_embedRJToEll2Aux hJ hq1 β hβ u).tsum_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate formula for `embedRJToEll2`. -/
@[simp, grind =]
theorem embedRJToEll2_apply {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (u : EuclideanSpace ℝ (Fin J)) (n : ℕ) :
    embedRJToEll2 hJ hq1 β hβ u n = bScale J q * u.ofLp (β n) / q ^ n := by
  rfl

/-- `embedRJToEll2` preserves metric distances as an isometry from `EuclideanSpace ℝ (Fin J)` into
$\ell^2$. -/
theorem isometry_embedRJToEll2 {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    Isometry (embedRJToEll2 hJ hq1 β hβ) := by
  exact (embedRJToEll2 hJ hq1 β hβ).isometry

/-- `embedRJToEll2` preserves inner products between `EuclideanSpace ℝ (Fin J)` and $\ell^2$. -/
theorem inner_embedRJToEll2_eq {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (u v : EuclideanSpace ℝ (Fin J)) :
    ⟪embedRJToEll2 hJ hq1 β hβ u, embedRJToEll2 hJ hq1 β hβ v⟫_ℝ = ⟪u, v⟫_ℝ := by
  exact (embedRJToEll2 hJ hq1 β hβ).inner_map_map u v

/-- `embedRJToEll2` preserves norms of differences. -/
@[simp]
theorem norm_embedRJToEll2_sub_eq {J : ℕ} (hJ : 0 < J) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (u v : EuclideanSpace ℝ (Fin J)) :
    ‖embedRJToEll2 hJ hq1 β hβ u - embedRJToEll2 hJ hq1 β hβ v‖ = ‖u - v‖ := by
  rw [← map_sub, LinearIsometry.norm_map]

/-- Joint subset $W = \varphi(\mathcal{X}) \cup (B \circ \hat\varphi)(\mathcal{X}) \subset \ell^2$
combining the exact distance-sequence embedding and its finite-cover approximation. -/
noncomputable def discretizedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Set.range (ell2Embed xSeq hq1) ∪ Set.range (embedRJToEll2 hJ hq1 β hβ ∘ hatPhi y)

/-- Definitional unfolding of `discretizedJointSet`. -/
theorem discretizedJointSet_def {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    discretizedJointSet hJ y xSeq hq1 β hβ =
      Set.range (ell2Embed xSeq hq1) ∪ Set.range (embedRJToEll2 hJ hq1 β hβ ∘ hatPhi y) := by
  rfl

/-- Every embedded point `ell2Embed xSeq hq1 x` belongs to `discretizedJointSet`. -/
theorem ell2Embed_mem_discretizedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (x : X) :
    ell2Embed xSeq hq1 x ∈ discretizedJointSet hJ y xSeq hq1 β hβ := by
  exact Or.inl ⟨x, rfl⟩

/-- Every finite-cover embedded point `embedRJToEll2 hJ hq1 β hβ (hatPhi y x)` belongs to
`discretizedJointSet`. -/
theorem embedRJToEll2_hatPhi_mem_discretizedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (x : X) :
    embedRJToEll2 hJ hq1 β hβ (hatPhi y x) ∈ discretizedJointSet hJ y xSeq hq1 β hβ := by
  exact Or.inr ⟨x, rfl⟩

/-- The joint carrier `discretizedJointSet` is a compact subset of $\ell^2$. -/
theorem isCompact_discretizedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    IsCompact (discretizedJointSet hJ y xSeq hq1 β hβ) := by
  refine (isCompact_range (continuous_ell2Embed xSeq hq1)).union ?_
  exact isCompact_range
    ((embedRJToEll2 hJ hq1 β hβ).continuous.comp (lipschitzWith_one_hatPhi y).continuous)

/-- The joint carrier `discretizedJointSet` is nonempty. -/
theorem discretizedJointSet_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    (discretizedJointSet hJ y xSeq hq1 β hβ).Nonempty := by
  exact ⟨ell2Embed xSeq hq1 (y ⟨0, hJ⟩),
    ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ (y ⟨0, hJ⟩)⟩

/-- Uniform $\ell^2$ approximation bound: when `y` is an `η`-cover of `X` and `y (β n)` is a
nearest center to `xSeq n` for every `n`, $\|\varphi(x) - B(\hat\varphi(x))\|_{\ell^2} \le \eta$
for all $x \in \mathcal{X}$. -/
theorem norm_ell2Embed_sub_embedRJToEll2_hatPhi_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (x : X) :
    ‖ell2Embed xSeq hq1 x - embedRJToEll2 hJ hq1 β hβ (hatPhi y x)‖ ≤ η := by
  have hη : 0 ≤ η := by
    obtain ⟨j, hj⟩ := hcov.2 (y ⟨0, hJ⟩)
    exact dist_nonneg.trans hj
  rw [← sq_le_sq₀ (norm_nonneg _) hη, norm_sq_ell2]
  have hsum : HasSum (fun n : ℕ ↦ η ^ 2 * (phiScale q ^ 2 / q ^ (2 * n))) (η ^ 2) := by
    simpa only [mul_one] using (hasSum_phiScale_sq_div_pow hq1).mul_left (η ^ 2)
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_sq_ell2 (ell2Embed xSeq hq1 x - embedRJToEll2 hJ hq1 β hβ (hatPhi y x)))
    hsum.summable |>.trans_eq hsum.tsum_eq
  simp only [lp.coeFn_sub, Pi.sub_apply, ell2Embed_apply, embedRJToEll2_apply, hatPhi_apply]
  have hcoord : phiScale q * dist x (xSeq n) / q ^ n -
      bScale J q * (dist x (y (β n)) / Real.sqrt (J : ℝ)) / q ^ n =
      phiScale q * (dist x (xSeq n) - dist x (y (β n))) / q ^ n := by
    have hb := bScale_div_sqrt_eq_phiScale hJ q
    calc
      phiScale q * dist x (xSeq n) / q ^ n -
          bScale J q * (dist x (y (β n)) / Real.sqrt (J : ℝ)) / q ^ n
          = phiScale q * dist x (xSeq n) / q ^ n -
              (bScale J q / Real.sqrt (J : ℝ)) * dist x (y (β n)) / q ^ n := by ring
      _ = phiScale q * (dist x (xSeq n) - dist x (y (β n))) / q ^ n := by rw [hb]; ring
  rw [hcoord]
  have hrew : (phiScale q * (dist x (xSeq n) - dist x (y (β n))) / q ^ n) ^ 2 =
      (dist x (xSeq n) - dist x (y (β n))) ^ 2 * (phiScale q ^ 2 / q ^ (2 * n)) := by
    rw [pow_mul]; ring
  rw [hrew]
  obtain ⟨j, hj⟩ := hcov.2 (xSeq n)
  have hdist_β : dist (xSeq n) (y (β n)) ≤ η := (hnear n j).trans hj
  have habs : |dist x (xSeq n) - dist x (y (β n))| ≤ η := by
    have htri := abs_dist_sub_le (xSeq n) (y (β n)) x
    rw [dist_comm (xSeq n) x, dist_comm (y (β n)) x] at htri
    exact htri.trans hdist_β
  have hsq : (dist x (xSeq n) - dist x (y (β n))) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg _) hη |>.mpr habs
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Radius bound on `discretizedJointSet`: every $w \in W$ satisfies
$\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$. -/
theorem norm_mem_discretizedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {w : lp (fun _ : ℕ ↦ ℝ) 2} (hw : w ∈ discretizedJointSet hJ y xSeq hq1 β hβ) :
    ‖w‖ ≤ Metric.diam (Set.univ : Set X) := by
  rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact norm_ell2Embed_le_diam xSeq hq1 x
  · simp only [Function.comp_apply, LinearIsometry.norm_map]
    exact norm_hatPhi_le_diam y x

/-- Diameter bound on `discretizedJointSet`:
$\mathrm{diam}(W) \le 2\,\mathrm{diam}(\mathcal{X})$. -/
theorem diam_discretizedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    Metric.diam (discretizedJointSet hJ y xSeq hq1 β hβ) ≤
      2 * Metric.diam (Set.univ : Set X) := by
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two Metric.diam_nonneg) ?_
  intro u hu v hv
  rw [dist_eq_norm]
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    _ ≤ Metric.diam (Set.univ : Set X) + Metric.diam (Set.univ : Set X) :=
      add_le_add (norm_mem_discretizedJointSet_le hJ y xSeq hq1 β hβ hu)
        (norm_mem_discretizedJointSet_le hJ y xSeq hq1 β hβ hv)
    _ = 2 * Metric.diam (Set.univ : Set X) := by ring

/-! ### Section 4: Truncated Embedding $\varphi_t$, Padding Isometry $B_t$, and Truncation Error -/

/-- Truncated Euclidean distance-sequence map $\varphi_t : \mathcal{X} \to \mathbb{R}^N$, sending
$x$ to $(c_\varphi(q)\,d(x, x_n) / q^n)_{n \in \mathrm{Fin}\,N}$. -/
noncomputable def phiTrunc {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) (q : ℝ) (x : X) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦ phiScale q * dist x (xSeq n) / q ^ (n : ℕ))

/-- Definitional unfolding of `phiTrunc`. -/
theorem phiTrunc_def {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) (q : ℝ) (x : X) :
    phiTrunc xSeq N q x =
      WithLp.toLp 2 (fun n : Fin N ↦ phiScale q * dist x (xSeq n) / q ^ (n : ℕ)) := by
  rfl

/-- Coordinate formula for `phiTrunc`. -/
@[simp, grind =]
theorem phiTrunc_apply {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) (q : ℝ) (x : X) (n : Fin N) :
    (phiTrunc xSeq N q x).ofLp n = phiScale q * dist x (xSeq n) / q ^ (n : ℕ) := by
  rfl

/-- Explicit Euclidean inner product of `phiTrunc xSeq N q x` and `phiTrunc xSeq N q y`. -/
theorem inner_phiTrunc_eq {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) (q : ℝ) (x y : X) :
    ⟪phiTrunc xSeq N q x, phiTrunc xSeq N q y⟫_ℝ =
      ∑ n : Fin N, phiScale q ^ 2 * dist x (xSeq n) * dist y (xSeq n) / q ^ (2 * (n : ℕ)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (phiTrunc xSeq N q y).ofLp n * (phiTrunc xSeq N q x).ofLp n =
    phiScale q ^ 2 * dist x (xSeq n) * dist y (xSeq n) / q ^ (2 * (n : ℕ))
  rw [phiTrunc_apply, phiTrunc_apply, pow_mul]
  ring

/-- Explicit squared Euclidean distance between `phiTrunc xSeq N q x` and `phiTrunc xSeq N q y`. -/
theorem norm_phiTrunc_sub_sq_eq {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) (q : ℝ) (x y : X) :
    ‖phiTrunc xSeq N q x - phiTrunc xSeq N q y‖ ^ 2 =
      ∑ n : Fin N,
        phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 / q ^ (2 * (n : ℕ)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ((phiTrunc xSeq N q x - phiTrunc xSeq N q y).ofLp n) ^ 2 =
    phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 / q ^ (2 * (n : ℕ))
  simp only [PiLp.sub_apply, phiTrunc_apply]
  rw [pow_mul]
  ring

private theorem sum_phiScale_sq_div_pow_fin (N : ℕ) {q : ℝ} (hq : 1 < q) :
    (∑ n : Fin N, phiScale q ^ 2 / q ^ (2 * (n : ℕ))) = 1 - (q ^ (2 * N))⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ phiScale q ^ 2 / q ^ (2 * n)) N]
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hq20 : q ^ 2 ≠ 0 := (zero_lt_one.trans hq2).ne'
  have hq2sub : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr hq2).ne'
  have hrew : ∑ n ∈ Finset.range N, phiScale q ^ 2 / q ^ (2 * n) =
      phiScale q ^ 2 * ∑ n ∈ Finset.range N, 1 / (q ^ 2) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_mul]; ring
  rw [hrew, phiScale_sq hq.le]
  have hgeom := mul_sub_one_sum_inv_pow hq20 N
  have hsum : ∑ n ∈ Finset.range N, 1 / (q ^ 2) ^ n =
      (q ^ 2 - q ^ 2 / (q ^ 2) ^ N) / (q ^ 2 - 1) :=
    (eq_div_iff_mul_eq hq2sub).mpr (by linarith [hgeom])
  rw [hsum, ← pow_mul]
  have hq2N : q ^ (2 * N) ≠ 0 := pow_ne_zero (2 * N) (zero_lt_one.trans hq).ne'
  field_simp [hq20, hq2sub, hq2N]

/-- For `1 < q`, the truncated distance map `phiTrunc xSeq N q` is $\sqrt{1 - q^{-2N}}$-Lipschitz
from `X` into `EuclideanSpace ℝ (Fin N)`. -/
theorem lipschitzWith_phiTrunc {X : Type*} [MetricSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    LipschitzWith ⟨Real.sqrt (1 - (q ^ (2 * N))⁻¹), Real.sqrt_nonneg _⟩
      (phiTrunc xSeq N q) := by
  have h1 : 0 ≤ 1 - (q ^ (2 * N))⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (phiTrunc xSeq N q x) (phiTrunc xSeq N q y) ≤
    Real.sqrt (1 - (q ^ (2 * N))⁻¹) * dist x y
  rw [dist_eq_norm]
  have hrhs_nn : 0 ≤ Real.sqrt (1 - (q ^ (2 * N))⁻¹) * dist x y :=
    mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, norm_phiTrunc_sub_sq_eq, mul_pow, Real.sq_sqrt h1]
  calc
    ∑ n : Fin N, phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 / q ^ (2 * (n : ℕ))
        ≤ ∑ n : Fin N, dist x y ^ 2 * (phiScale q ^ 2 / q ^ (2 * (n : ℕ))) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have habs : (dist x (xSeq n) - dist y (xSeq n)) ^ 2 ≤ dist x y ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq₀ (abs_nonneg _) dist_nonneg |>.mpr (abs_dist_sub_le x y (xSeq n))
          have hrew : phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 /
              q ^ (2 * (n : ℕ)) =
              (dist x (xSeq n) - dist y (xSeq n)) ^ 2 *
                (phiScale q ^ 2 / q ^ (2 * (n : ℕ))) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right habs (by positivity)
    _ = (1 - (q ^ (2 * N))⁻¹) * dist x y ^ 2 := by
          rw [← Finset.mul_sum, sum_phiScale_sq_div_pow_fin N hq, mul_comm]

/-- On a compact metric space `X` with `1 < q`, the Euclidean norm of `phiTrunc xSeq N q x` is at
most `diam(X)`. -/
theorem norm_phiTrunc_le_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    ‖phiTrunc xSeq N q x‖ ≤ Metric.diam (Set.univ : Set X) := by
  rw [← sq_le_sq₀ (norm_nonneg _) Metric.diam_nonneg, EuclideanSpace.real_norm_sq_eq]
  have hle1 : 1 - (q ^ (2 * N))⁻¹ ≤ 1 := sub_le_self _ (by positivity)
  calc
    ∑ n : Fin N, ((phiTrunc xSeq N q x).ofLp n) ^ 2
        = ∑ n : Fin N, dist x (xSeq n) ^ 2 * (phiScale q ^ 2 / q ^ (2 * (n : ℕ))) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [phiTrunc_apply, pow_mul]; ring
    _ ≤ ∑ n : Fin N,
        Metric.diam (Set.univ : Set X) ^ 2 * (phiScale q ^ 2 / q ^ (2 * (n : ℕ))) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hdist : dist x (xSeq n) ≤ Metric.diam (Set.univ : Set X) :=
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
          have hsq : dist x (xSeq n) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
            sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr hdist
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Metric.diam (Set.univ : Set X) ^ 2 * (1 - (q ^ (2 * N))⁻¹) := by
          rw [← Finset.mul_sum, sum_phiScale_sq_div_pow_fin N hq]
    _ ≤ Metric.diam (Set.univ : Set X) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
    _ = Metric.diam (Set.univ : Set X) ^ 2 := mul_one _

private theorem hasSum_padIsometryAux (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun n : ℕ ↦ (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2) (‖u‖ ^ 2) := by
  have hzero : ∀ n ∉ Finset.range N, (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2 = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [dite_eq_right hn, sq, mul_zero]
  have hsum : HasSum (fun n : ℕ ↦ (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2)
      (∑ n ∈ Finset.range N, (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hval : ∑ n ∈ Finset.range N, (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ (if h : n < N then u.ofLp ⟨n, h⟩ else 0) ^ 2) N]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt]
  rwa [hval] at hsum

/-- Zero-padding linear isometry $B_t : \mathbb{R}^N \to \ell^2$, extending a vector
$(u_0, \dots, u_{N-1}) \in \mathbb{R}^N$ by zeros at all coordinates $n \ge N$. -/
noncomputable def padIsometry (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun n : ℕ ↦ if h : n < N then u.ofLp ⟨n, h⟩ else 0,
    memℓp_two_of_summable_sq (hasSum_padIsometryAux N u).summable⟩
  map_add' u v := by
    ext n
    change (if h : n < N then (u + v).ofLp ⟨n, h⟩ else 0) =
      (if h : n < N then u.ofLp ⟨n, h⟩ else 0) + (if h : n < N then v.ofLp ⟨n, h⟩ else 0)
    split_ifs with h
    · rfl
    · simp
  map_smul' c u := by
    ext n
    change (if h : n < N then (c • u).ofLp ⟨n, h⟩ else 0) =
      c * (if h : n < N then u.ofLp ⟨n, h⟩ else 0)
    split_ifs with h
    · rfl
    · simp
  norm_map' u := by
    have hsq : ‖(⟨fun n : ℕ ↦ if h : n < N then u.ofLp ⟨n, h⟩ else 0,
        memℓp_two_of_summable_sq (hasSum_padIsometryAux N u).summable⟩ :
        lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_ell2]
      exact (hasSum_padIsometryAux N u).tsum_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Full coordinate formula for `padIsometry`. -/
theorem padIsometry_apply (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    padIsometry N u n = if h : n < N then u.ofLp ⟨n, h⟩ else 0 := by
  rfl

/-- For `n < N`, `padIsometry N u` returns the `n`-th coordinate of `u`. -/
@[simp, grind =]
theorem padIsometry_apply_lt {N n : ℕ} (h : n < N) (u : EuclideanSpace ℝ (Fin N)) :
    padIsometry N u n = u.ofLp ⟨n, h⟩ := by
  rw [padIsometry_apply, dite_eq_left h]

/-- For `N ≤ n`, `padIsometry N u` vanishes at coordinate `n`. -/
@[simp, grind =]
theorem padIsometry_apply_ge {N n : ℕ} (h : N ≤ n) (u : EuclideanSpace ℝ (Fin N)) :
    padIsometry N u n = 0 := by
  rw [padIsometry_apply, dite_eq_right (not_lt.mpr h)]

/-- `padIsometry N` preserves inner products between `EuclideanSpace ℝ (Fin N)` and $\ell^2$. -/
theorem inner_padIsometry_eq (N : ℕ) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪padIsometry N u, padIsometry N v⟫_ℝ = ⟪u, v⟫_ℝ := by
  exact (padIsometry N).inner_map_map u v

/-- `padIsometry N` preserves norms of differences. -/
@[simp]
theorem norm_padIsometry_sub_eq (N : ℕ) (u v : EuclideanSpace ℝ (Fin N)) :
    ‖padIsometry N u - padIsometry N v‖ = ‖u - v‖ := by
  rw [← map_sub, LinearIsometry.norm_map]

/-- Joint subset $W_t = \varphi(\mathcal{X}) \cup (B_t \circ \varphi_t)(\mathcal{X}) \subset \ell^2$
combining the exact distance-sequence embedding and its zero-padded `N`-term truncation. -/
noncomputable def truncatedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Set.range (ell2Embed xSeq hq) ∪ Set.range (padIsometry N ∘ phiTrunc xSeq N q)

/-- Definitional unfolding of `truncatedJointSet`. -/
theorem truncatedJointSet_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    truncatedJointSet xSeq N hq =
      Set.range (ell2Embed xSeq hq) ∪ Set.range (padIsometry N ∘ phiTrunc xSeq N q) := by
  rfl

/-- Every embedded point `ell2Embed xSeq hq x` belongs to `truncatedJointSet`. -/
theorem ell2Embed_mem_truncatedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    ell2Embed xSeq hq x ∈ truncatedJointSet xSeq N hq := by
  exact Or.inl ⟨x, rfl⟩

/-- Every zero-padded truncated point `padIsometry N (phiTrunc xSeq N q x)` belongs to
`truncatedJointSet`. -/
theorem padIsometry_phiTrunc_mem_truncatedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    padIsometry N (phiTrunc xSeq N q x) ∈ truncatedJointSet xSeq N hq := by
  exact Or.inr ⟨x, rfl⟩

/-- The joint carrier `truncatedJointSet` is a compact subset of $\ell^2$. -/
theorem isCompact_truncatedJointSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    IsCompact (truncatedJointSet xSeq N hq) := by
  refine (isCompact_range (continuous_ell2Embed xSeq hq)).union ?_
  exact isCompact_range
    ((padIsometry N).continuous.comp (lipschitzWith_phiTrunc xSeq N hq).continuous)

/-- On a nonempty compact metric space `X`, `truncatedJointSet` is nonempty. -/
theorem truncatedJointSet_nonempty {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    (truncatedJointSet xSeq N hq).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨ell2Embed xSeq hq x₀, ell2Embed_mem_truncatedJointSet xSeq N hq x₀⟩

/-- Uniform $\ell^2$ truncation error bound: for all $x \in \mathcal{X}$,
$\|\varphi(x) - B_t(\varphi_t(x))\|_{\ell^2} \le \mathrm{diam}(\mathcal{X}) / q^N$. -/
theorem norm_ell2Embed_sub_padIsometry_phiTrunc_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    ‖ell2Embed xSeq hq x - padIsometry N (phiTrunc xSeq N q x)‖ ≤
      Metric.diam (Set.univ : Set X) / q ^ N := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrhs_nn : 0 ≤ Metric.diam (Set.univ : Set X) / q ^ N :=
    div_nonneg Metric.diam_nonneg (pow_nonneg hq0.le N)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, norm_sq_ell2]
  let diff := ell2Embed xSeq hq x - padIsometry N (phiTrunc xSeq N q x)
  have hsplit := (summable_sq_ell2 diff).sum_add_tsum_nat_add N
  have hhead : ∑ n ∈ Finset.range N, (diff n) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    simp only [diff, lp.coeFn_sub, Pi.sub_apply, ell2Embed_apply, padIsometry_apply_lt hn,
      phiTrunc_apply, sub_self, zero_pow two_ne_zero]
  rw [← hsplit, hhead, zero_add]
  have htail_sum : HasSum (fun k : ℕ ↦
      (Metric.diam (Set.univ : Set X) / q ^ N) ^ 2 * (phiScale q ^ 2 / q ^ (2 * k)))
      ((Metric.diam (Set.univ : Set X) / q ^ N) ^ 2) := by
    simpa only [mul_one] using
      (hasSum_phiScale_sq_div_pow hq).mul_left ((Metric.diam (Set.univ : Set X) / q ^ N) ^ 2)
  have htail_summable : Summable (fun k : ℕ ↦ (diff (k + N)) ^ 2) :=
    (summable_nat_add_iff N).mpr (summable_sq_ell2 diff)
  refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_summable htail_sum.summable
    |>.trans_eq htail_sum.tsum_eq
  have hge : N ≤ k + N := Nat.le_add_left N k
  simp only [diff, lp.coeFn_sub, Pi.sub_apply, ell2Embed_apply, padIsometry_apply_ge hge, sub_zero]
  have hdist : dist x (xSeq (k + N)) ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hdist_sq : dist x (xSeq (k + N)) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
    sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr hdist
  have hrew : (phiScale q * dist x (xSeq (k + N)) / q ^ (k + N)) ^ 2 =
      (dist x (xSeq (k + N)) ^ 2 / q ^ (2 * N)) * (phiScale q ^ 2 / q ^ (2 * k)) := by
    rw [pow_add, pow_mul, pow_mul]; ring
  have hrhs_rew : (Metric.diam (Set.univ : Set X) / q ^ N) ^ 2 *
      (phiScale q ^ 2 / q ^ (2 * k)) =
      (Metric.diam (Set.univ : Set X) ^ 2 / q ^ (2 * N)) * (phiScale q ^ 2 / q ^ (2 * k)) := by
    rw [div_pow, ← pow_mul, mul_comm N 2]
  rw [hrew, hrhs_rew]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist_sq (by positivity))
    (by positivity)

/-- Radius bound on `truncatedJointSet`: every $w \in W_t$ satisfies
$\|w\|_{\ell^2} \le \mathrm{diam}(\mathcal{X})$. -/
theorem norm_mem_truncatedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {w : lp (fun _ : ℕ ↦ ℝ) 2} (hw : w ∈ truncatedJointSet xSeq N hq) :
    ‖w‖ ≤ Metric.diam (Set.univ : Set X) := by
  rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact norm_ell2Embed_le_diam xSeq hq x
  · simp only [Function.comp_apply, LinearIsometry.norm_map]
    exact norm_phiTrunc_le_diam xSeq N hq x

/-- Diameter bound on `truncatedJointSet`:
$\mathrm{diam}(W_t) \le 2\,\mathrm{diam}(\mathcal{X})$. -/
theorem diam_truncatedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    Metric.diam (truncatedJointSet xSeq N hq) ≤ 2 * Metric.diam (Set.univ : Set X) := by
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg zero_le_two Metric.diam_nonneg) ?_
  intro u hu v hv
  rw [dist_eq_norm]
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    _ ≤ Metric.diam (Set.univ : Set X) + Metric.diam (Set.univ : Set X) :=
      add_le_add (norm_mem_truncatedJointSet_le xSeq N hq hu)
        (norm_mem_truncatedJointSet_le xSeq N hq hv)
    _ = 2 * Metric.diam (Set.univ : Set X) := by ring

end Papers.arxiv_2506_03661
