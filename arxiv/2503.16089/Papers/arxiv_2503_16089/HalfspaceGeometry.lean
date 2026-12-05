module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2503_16089.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.Convex.Differentiability

/-!
# Geometry and Subgradients of Limit $\ell_p$-Halfspaces

Geometric and convex-analytic properties of limit $\ell_p$-halfspaces
$\widetilde{H}^p_{x, v}$ and $\ell_p$-norm subdifferentials in $\mathbb{R}^d$
for *Query-Efficient Fixpoints of $\ell_p$-Contractions*
(Haslebacher, Lill, Schnider, Weber, TheoretiCS 2026):

1. **Axis-aligned halfspaces (Lemma 3.5)**: for $1 \le p < \infty$ and
   $v = c \cdot e_i$ ($c \neq 0$), $\widetilde{H}^p_{x, v} = \widetilde{H}^2_{x, v}$
   with explicit coordinate sign characterization; for $p = \infty$,
   $\widetilde{H}^2_{x, v} \subseteq \widetilde{H}^\infty_{x, v}$ with a
   strict inclusion witness in dimension $2$.
2. **Rays and frontier structure (Lemma 3.6)**: for all $1 \le p$,
   $\widetilde{H}^p_{x, v}$ is a union of open rays from $x$; for $1 < p < \infty$
   and $v \neq 0$, its frontier is characterized by global minimization of
   $t \mapsto \|x + t v - z\|_p$ and is a union of lines through $x$.
3. **Subdifferential characterization (Lemma 4.5)**: `lpNormSubdiff` wraps
   `TauCeti.subdifferential`, is nonempty for $1 \le p$, and satisfies
   $z \in \widetilde{H}^p_{x, v} \iff \exists u \in \partial \|z - x\|_p,$
   $\langle u, v \rangle \ge 0$.
4. **Explicit subdifferentials & rounding transfer (Obs. A.1, A.2, 4.6, Lemma 4.4)**:
   gradient formula and singleton subdifferential for $1 < p < \infty$, convex hull
   of signed unit vectors for $p = \infty$, coordinate sign interval characterization
   for $p = 1$, and the $\ell_1$ coordinate-rounding halfspace transfer lemma.
5. **Angle bounds & unit-cube containment (Lemma A.3, Lemma 3.7, Corollary 3.8)**:
   subgradient angle bound $\measuredangle(u, z) \le \pi/2 - \sqrt{1/d}$, inner/outer
   cone bounds for $\widetilde{H}^p_{x, v}$, and containment of $[0, 1]^d$ in
   $\widetilde{H}^p_{x, -x}$ (and exclusion from $\widetilde{H}^p_{x, x}$) when
   $2d < \|x\|_2$.

## Main declarations

* `Papers.arxiv_2503_16089.mem_limitHalfspace_single_iff`,
  `Papers.arxiv_2503_16089.limitHalfspace_single_eq_two`,
  `Papers.arxiv_2503_16089.limitHalfspace_eq_two_of_mem_sphere_axis`,
  `Papers.arxiv_2503_16089.limitHalfspace_two_subset_top_single`,
  `Papers.arxiv_2503_16089.exists_mem_limitHalfspace_top_notMem_two_single`,
  `Papers.arxiv_2503_16089.limitHalfspace_two_ssubset_top_single`.
* `Papers.arxiv_2503_16089.mem_limitHalfspace_add_smul_iff`,
  `Papers.arxiv_2503_16089.limitHalfspace_eq_iUnion_ray`,
  `Papers.arxiv_2503_16089.mem_frontier_limitHalfspace_iff`,
  `Papers.arxiv_2503_16089.frontier_limitHalfspace_mem_line`,
  `Papers.arxiv_2503_16089.self_mem_frontier_limitHalfspace`.
* `Papers.arxiv_2503_16089.lpNormSubdiff`, `Papers.arxiv_2503_16089.lpNormSubdiff_def`,
  `Papers.arxiv_2503_16089.mem_lpNormSubdiff_iff`,
  `Papers.arxiv_2503_16089.inner_self_eq_lpNorm_of_mem_lpNormSubdiff`,
  `Papers.arxiv_2503_16089.lpNormSubdiff_nonempty`,
  `Papers.arxiv_2503_16089.mem_limitHalfspace_iff_exists_mem_lpNormSubdiff`.
* `Papers.arxiv_2503_16089.lpNormGrad`, `Papers.arxiv_2503_16089.lpNormGrad_def`,
  `Papers.arxiv_2503_16089.lpNormGrad_apply`,
  `Papers.arxiv_2503_16089.hasGradientAt_lpNorm`,
  `Papers.arxiv_2503_16089.differentiableAt_lpNorm`,
  `Papers.arxiv_2503_16089.inner_lpNormGrad_self`,
  `Papers.arxiv_2503_16089.lpNorm_lpNormGrad_conj`,
  `Papers.arxiv_2503_16089.lpNormSubdiff_of_one_lt_lt_top_eq_singleton`,
  `Papers.arxiv_2503_16089.lpNormSubdiff_top_eq_convexHull`,
  `Papers.arxiv_2503_16089.inner_and_lpNorm_one_of_mem_lpNormSubdiff_top`,
  `Papers.arxiv_2503_16089.mem_lpNormSubdiff_one_iff`,
  `Papers.arxiv_2503_16089.inner_and_lpNorm_top_of_mem_lpNormSubdiff_one`,
  `Papers.arxiv_2503_16089.mem_limitHalfspace_one_of_sign_mono`.
* `Papers.arxiv_2503_16089.angle_le_of_mem_lpNormSubdiff`,
  `Papers.arxiv_2503_16089.angle_le_of_mem_limitHalfspace`,
  `Papers.arxiv_2503_16089.mem_limitHalfspace_of_angle_le`,
  `Papers.arxiv_2503_16089.angle_sub_neg_lt_of_mem_unitCube`,
  `Papers.arxiv_2503_16089.unitCube_subset_limitHalfspace_neg`,
  `Papers.arxiv_2503_16089.notMem_limitHalfspace_of_mem_unitCube_of_two_mul_lt_norm`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Sections 3.2, 4.2,
and Appendix A.1:
Lemma 3.5,
Lemma 3.6,
Lemma 4.5,
Observation A.1,
Observation A.2,
Observation 4.6,
Lemma 4.4 coordinate-rounding step
(`mem_limitHalfspace_one_of_sign_mono`),
Lemma A.3,
Lemma 3.7, and
Corollary 3.8.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2503_16089

/-! ### 1. Axis-Aligned Halfspaces -/

section AxisAligned

private lemma single_ofLp_apply {d : ℕ} (i j : Fin d) (a : ℝ) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma lpNorm_one_single {d : ℕ} (i : Fin d) (a : ℝ) :
    lpNorm 1 (EuclideanSpace.single i a) = |a| := by
  rw [lpNorm_one_eq_sum_abs]
  simp only [single_ofLp_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma abs_le_forall_pos_sub_mul_iff {a c : ℝ} (hc : c ≠ 0) :
    (∀ eps : ℝ, 0 < eps → |a| ≤ |a - eps * c|) ↔ (0 < c → a ≤ 0) ∧ (c < 0 → 0 ≤ a) := by
  constructor
  · intro h
    refine ⟨fun hcpos ↦ ?_, fun hcneg ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      have hbad := h (a / c) (div_pos hgt hcpos)
      rw [div_mul_cancel₀ _ hc, sub_self, abs_zero, abs_of_pos hgt] at hbad; linarith
    · by_contra hlt; push Not at hlt
      have hbad := h (a / c) (div_pos_of_neg_of_neg hlt hcneg)
      rw [div_mul_cancel₀ _ hc, sub_self, abs_zero, abs_of_neg hlt] at hbad; linarith
  · rintro ⟨hpos, hneg⟩ eps heps
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · have ha := hneg hcneg
      rw [abs_of_nonneg ha, abs_of_nonneg (by nlinarith)]; nlinarith
    · have ha := hpos hcpos
      rw [abs_of_nonpos ha, abs_of_nonpos (by nlinarith)]; nlinarith

/-- Coordinate characterization of `limitHalfspace p x (c • EuclideanSpace.single i 1)` for
`1 ≤ p < ⊤` and `c ≠ 0`. -/
theorem mem_limitHalfspace_single_iff {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} {i : Fin d} {c : ℝ} (hc : c ≠ 0) :
    z ∈ limitHalfspace p x (c • EuclideanSpace.single i (1 : ℝ)) ↔
      (0 < c → x.ofLp i ≤ z.ofLp i) ∧ (c < 0 → z.ofLp i ≤ x.ofLp i) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [mem_limitHalfspace_iff]
  have hiff : ∀ eps : ℝ,
      (lpNorm p (x - z) ≤ lpNorm p (x - eps • (c • EuclideanSpace.single i (1 : ℝ)) - z)) ↔
        |x.ofLp i - z.ofLp i| ≤ |x.ofLp i - z.ofLp i - eps * c| := fun eps ↦ by
    rw [← Real.rpow_le_rpow_iff (lpNorm_nonneg p _) (lpNorm_nonneg p _) hp_pos,
      lpNorm_rpow_eq_sum hp hp_top, lpNorm_rpow_eq_sum hp hp_top]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        |(x - eps • (c • EuclideanSpace.single i (1 : ℝ)) - z).ofLp j| ^ p.toReal =
        ∑ j ∈ Finset.univ.erase i, |(x - z).ofLp j| ^ p.toReal := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      change |x.ofLp j - eps * (c * (EuclideanSpace.single i (1 : ℝ)).ofLp j) - z.ofLp j| ^ _ = _
      rw [single_ofLp_apply]; simp [hne]
    have hcoord_i : (x - eps • (c • EuclideanSpace.single i (1 : ℝ)) - z).ofLp i =
        x.ofLp i - z.ofLp i - eps * c := by
      change x.ofLp i - eps * (c * (EuclideanSpace.single i (1 : ℝ)).ofLp i) - z.ofLp i = _
      rw [single_ofLp_apply, ite_eq_left rfl]; ring
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |(x - z).ofLp j| ^ p.toReal)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun j ↦ |(x - eps • (c • EuclideanSpace.single i (1 : ℝ)) - z).ofLp j| ^ p.toReal)
        (Finset.mem_univ i),
      hrest, add_le_add_iff_right, hcoord_i, show (x - z).ofLp i = x.ofLp i - z.ofLp i from rfl,
      Real.rpow_le_rpow_iff (abs_nonneg _) (abs_nonneg _) hp_pos]
  simp_rw [hiff, abs_le_forall_pos_sub_mul_iff hc, sub_nonpos, sub_nonneg]

/-- For `1 ≤ p < ⊤` and any axis-aligned direction `c • EuclideanSpace.single i 1` (`c ≠ 0`),
the limit $\ell_p$-halfspace coincides with the Euclidean limit halfspace `limitHalfspace 2`. -/
theorem limitHalfspace_single_eq_two {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) {c : ℝ} (hc : c ≠ 0) :
    limitHalfspace p x (c • EuclideanSpace.single i (1 : ℝ)) =
      limitHalfspace 2 x (c • EuclideanSpace.single i (1 : ℝ)) := by
  ext z
  rw [mem_limitHalfspace_single_iff hp hp_top hc,
    mem_limitHalfspace_single_iff one_le_two (by norm_num) hc]

/-- Specialization of `limitHalfspace_single_eq_two` to unit vectors `v ∈ Metric.sphere 0 1`
parallel to a coordinate axis. -/
theorem limitHalfspace_eq_two_of_mem_sphere_axis {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (haxis : ∃ (i : Fin d) (c : ℝ), v = c • EuclideanSpace.single i (1 : ℝ)) :
    limitHalfspace p x v = limitHalfspace 2 x v := by
  obtain ⟨i, c, rfl⟩ := haxis
  have hc : c ≠ 0 := fun hc0 ↦ by subst hc0; simp at hv
  exact limitHalfspace_single_eq_two hp hp_top x i hc

/-- For `p = ⊤` and an axis-aligned direction `c • EuclideanSpace.single i 1`, the Euclidean
halfspace is contained in `limitHalfspace ⊤`. -/
theorem limitHalfspace_two_subset_top_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (c : ℝ) :
    limitHalfspace 2 x (c • EuclideanSpace.single i (1 : ℝ)) ⊆
      limitHalfspace ⊤ x (c • EuclideanSpace.single i (1 : ℝ)) := by
  intro z hz
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, mem_limitHalfspace_iff]; intro eps _; simp
  rw [mem_limitHalfspace_iff]
  intro eps heps
  have hi_le : |x.ofLp i - z.ofLp i| ≤ |x.ofLp i - z.ofLp i - eps * c| := by
    have h2 := (mem_limitHalfspace_single_iff one_le_two (by norm_num) hc).mp hz
    exact (abs_le_forall_pos_sub_mul_iff hc).mpr
      ⟨fun hcpos ↦ sub_nonpos.mpr (h2.1 hcpos), fun hcneg ↦ sub_nonneg.mpr (h2.2 hcneg)⟩
      eps heps
  refine (lpNorm_top_le_iff (lpNorm_nonneg ⊤ _) (x - z)).mpr fun j ↦
    le_trans ?_ (abs_ofLp_le_lpNorm_top (x - eps • (c • EuclideanSpace.single i (1 : ℝ)) - z) j)
  change |x.ofLp j - z.ofLp j| ≤
    |x.ofLp j - eps * (c * (EuclideanSpace.single i (1 : ℝ)).ofLp j) - z.ofLp j|
  rw [single_ofLp_apply]
  split_ifs with hji
  · subst hji
    simpa only [show x.ofLp j - eps * (c * 1) - z.ofLp j = x.ofLp j - z.ofLp j - eps * c by ring]
      using hi_le
  · ring_nf; rfl

/-- Strict-inclusion witness in dimension `2` for `p = ⊤`: `(-1, 2)` belongs to
`limitHalfspace ⊤ 0 (EuclideanSpace.single 0 1)` but not to
`limitHalfspace 2 0 (EuclideanSpace.single 0 1)`. -/
theorem exists_mem_limitHalfspace_top_notMem_two_single :
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 2]
    z ∈ limitHalfspace ⊤ x v ∧ z ∉ limitHalfspace 2 x v := by
  intro x v z
  have htop : z ∈ limitHalfspace ⊤ x v := by
    rw [mem_limitHalfspace_iff]; intro eps _
    have hnorm_xz : lpNorm ⊤ (x - z) = 2 := by
      rw [lpNorm_top_eq_sup' (by norm_num)]
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j <;> simp [x, z]
      · simpa [x, z] using Finset.le_sup' (fun j : Fin 2 ↦ |(x - z).ofLp j|)
          (Finset.mem_univ (1 : Fin 2))
    rw [hnorm_xz]
    refine le_trans ?_ (abs_ofLp_le_lpNorm_top (x - eps • v - z) 1)
    have hcoord1 : (x - eps • v - z).ofLp 1 = -2 := by
      change x.ofLp 1 - eps * (EuclideanSpace.single 0 (1 : ℝ)).ofLp 1 - z.ofLp 1 = -2
      simp [EuclideanSpace.single, x, z]
    rw [hcoord1]; norm_num
  have hnot2 : z ∉ limitHalfspace 2 x v := by
    rw [mem_limitHalfspace_two_iff, sub_zero]
    have hinner : ⟪v, z⟫_ℝ = -1 := by
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; simp [z]
    linarith
  exact ⟨htop, hnot2⟩

/-- In dimension `2`, `limitHalfspace 2 0 (EuclideanSpace.single 0 1)` is a strict subset of
`limitHalfspace ⊤ 0 (EuclideanSpace.single 0 1)`. -/
theorem limitHalfspace_two_ssubset_top_single :
    limitHalfspace 2 (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) ⊂
      limitHalfspace ⊤ (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simpa using limitHalfspace_two_subset_top_single (0 : EuclideanSpace ℝ (Fin 2)) 0 1
  intro hsub
  have hw := exists_mem_limitHalfspace_top_notMem_two_single
  exact hw.2 (hsub hw.1)

end AxisAligned

/-! ### 2. Ray and Frontier Structure of Limit Halfspaces -/

section StructureHalfspace

/-- For all `1 ≤ p`, scaling `z - x` by `δ > 0` preserves membership in `limitHalfspace p x v`. -/
theorem mem_limitHalfspace_add_smul_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ) :
    x + δ • (z - x) ∈ limitHalfspace p x v ↔ z ∈ limitHalfspace p x v := by
  rw [mem_limitHalfspace_iff, mem_limitHalfspace_iff]
  have hsub1 : x - (x + δ • (z - x)) = δ • (x - z) := by
    rw [sub_add_cancel_left, ← smul_neg, neg_sub]
  have hsub2 : ∀ eps : ℝ, x - eps • v - (x + δ • (z - x)) = δ • (x - (eps / δ) • v - z) :=
    fun eps ↦ by
    apply PiLp.ext; intro i
    change x.ofLp i - eps * v.ofLp i - (x.ofLp i + δ * (z.ofLp i - x.ofLp i)) =
      δ * (x.ofLp i - (eps / δ) * v.ofLp i - z.ofLp i)
    field_simp; ring
  constructor
  · intro h eps heps
    have hle := h (eps * δ) (mul_pos heps hδ)
    rw [hsub1, hsub2, mul_div_cancel_right₀ _ hδ.ne', lpNorm_smul hp, lpNorm_smul hp,
      abs_of_pos hδ] at hle
    exact le_of_mul_le_mul_left hle hδ
  · intro h eps heps
    rw [hsub1, hsub2, lpNorm_smul hp, lpNorm_smul hp, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (h (eps / δ) (div_pos heps hδ)) hδ.le

/-- Every limit $\ell_p$-halfspace (`1 ≤ p`) is a union of open rays originating at `x`. -/
theorem limitHalfspace_eq_iUnion_ray {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    limitHalfspace p x v = ⋃ z ∈ limitHalfspace p x v, openRayFrom x (z - x) := by
  ext y
  simp only [Set.mem_iUnion, exists_prop, mem_openRayFrom_iff]
  exact ⟨fun hy ↦ ⟨y, hy, 1, zero_lt_one, by simp⟩,
    fun ⟨z, hz, δ, hδ, hy⟩ ↦ hy ▸ (mem_limitHalfspace_add_smul_iff hp hδ).mpr hz⟩

private lemma strictConvexOn_abs_rpow {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ q) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  simp only [smul_eq_mul]
  rcases ne_or_eq |x| |y| with hne | heq
  · have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    calc |a * x + b * y| ^ q ≤ (a * |x| + b * |y|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) htri hq0.le
      _ < a * |x| ^ q + b * |y| ^ q := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hq).2 (Set.mem_Ici.mpr (abs_nonneg x))
              (Set.mem_Ici.mpr (abs_nonneg y)) hne ha hb hab
  · have hyx : y = -x := by linarith [(abs_eq_abs.mp heq).resolve_left hxy]
    have hx0 : 0 < |x| := abs_pos.mpr fun hx ↦ hxy (by simp [hx, hyx])
    have hab_lt : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt : |a * x + b * y| < |x| := by
      rw [hyx, show a * x + b * (-x) = (a - b) * x by ring, abs_mul]
      simpa using mul_lt_mul_of_pos_right hab_lt hx0
    calc |a * x + b * y| ^ q < |x| ^ q := Real.rpow_lt_rpow (abs_nonneg _) hlt hq0
      _ = a * |x| ^ q + b * |y| ^ q := by rw [← heq, ← add_mul, hab, one_mul]

private lemma strictConvexOn_line_rpow {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x z : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ lpNorm p (x + t • v - z) ^ p.toReal) := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hfn_eq : (fun t : ℝ ↦ lpNorm p (x + t • v - z) ^ p.toReal) =
      fun t : ℝ ↦ ∑ i : Fin d, |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal := by
    ext t; rw [lpNorm_rpow_eq_sum hp.le hp_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |x.ofLp i + t * v.ofLp i - z.ofLp i| ^ p.toReal =
      |(x.ofLp i - z.ofLp i) + t * v.ofLp i| ^ p.toReal
    congr 2; ring
  rw [hfn_eq]
  have hconv_coord : ∀ i : Fin d,
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) := fun i ↦
    ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hlin : (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i =
          a * ((x - z).ofLp i + t₁ * v.ofLp i) + b * ((x - z).ofLp i + t₂ * v.ofLp i) := by
        calc (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i
            = (a + b) * (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i := by rw [hab, one_mul]
          _ = a * ((x - z).ofLp i + t₁ * v.ofLp i) + b * ((x - z).ofLp i + t₂ * v.ofLp i) := by ring
      rw [hlin]
      simpa only [smul_eq_mul] using
        (strictConvexOn_abs_rpow hp_real).convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hstrict_coord : ∀ i : Fin d, v.ofLp i ≠ 0 →
      StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) :=
    fun i hi ↦ ⟨convex_univ, fun t₁ _ t₂ _ hne a b ha hb hab ↦ by
      have hne' : (x - z).ofLp i + t₁ * v.ofLp i ≠ (x - z).ofLp i + t₂ * v.ofLp i := fun heq ↦
        hne (mul_right_cancel₀ hi (by linarith))
      simp only [smul_eq_mul]
      have hlin : (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i =
          a * ((x - z).ofLp i + t₁ * v.ofLp i) + b * ((x - z).ofLp i + t₂ * v.ofLp i) := by
        calc (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i
            = (a + b) * (x - z).ofLp i + (a * t₁ + b * t₂) * v.ofLp i := by rw [hab, one_mul]
          _ = a * ((x - z).ofLp i + t₁ * v.ofLp i) + b * ((x - z).ofLp i + t₂ * v.ofLp i) := by ring
      rw [hlin]
      simpa only [smul_eq_mul] using
        (strictConvexOn_abs_rpow hp_real).2 (Set.mem_univ _) (Set.mem_univ _) hne' ha hb hab⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, v.ofLp i ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hv (PiLp.ext hnone)
  have hsum_eq : (fun t : ℝ ↦ ∑ i : Fin d, |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) =
      (fun t : ℝ ↦ |(x - z).ofLp i₀ + t * v.ofLp i₀| ^ p.toReal) +
        (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase i₀,
          |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) := by
    ext t
    exact (Finset.add_sum_erase Finset.univ
      (fun i ↦ |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) (Finset.mem_univ i₀)).symm
  have hconv_erase : ConvexOn ℝ Set.univ
      (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, |(x - z).ofLp i + t * v.ofLp i| ^ p.toReal) := by
    induction (Finset.univ.erase i₀) using Finset.induction with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert i s hi hs => simp_rw [Finset.sum_insert hi]; exact (hconv_coord i).add hs
  rw [hsum_eq]
  exact (hstrict_coord i₀ hi₀).add_convexOn hconv_erase

/-- For `1 < p < ⊤` and `v ≠ 0`, a point `z` lies on the frontier of `limitHalfspace p x v` if
and only if `x - z` minimizes `lpNorm p (x + t • v - z)` over all `t : ℝ`. -/
theorem mem_frontier_limitHalfspace_iff {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    z ∈ frontier (limitHalfspace p x v) ↔
      ∀ t : ℝ, lpNorm p (x - z) ≤ lpNorm p (x + t • v - z) := by
  have hfront_eq : frontier (limitHalfspace p x v) =
      limitHalfspace p x v \ interior (limitHalfspace p x v) := by
    rw [frontier, (isClosed_limitHalfspace hp.le x v).closure_eq]
  rw [hfront_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hz, hz_nint⟩ t
    by_contra hlt; push Not at hlt
    have ht_pos : 0 < t := by
      rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · have hmem := (mem_limitHalfspace_iff.mp hz) (-t) (neg_pos.mpr ht_neg)
        rw [neg_smul, sub_neg_eq_add] at hmem; linarith
      · simp at hlt
      · exact ht_pos
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {z' | lpNorm p (x + t • v - z') < lpNorm p (x - z')}
    have hU_open : IsOpen U := isOpen_lt
      ((continuous_lpNorm hp.le).comp (continuous_const.sub continuous_id))
      ((continuous_lpNorm hp.le).comp (continuous_const.sub continuous_id))
    have hU_sub : U ⊆ limitHalfspace p x v := fun z' hz' ↦ by
      rw [mem_limitHalfspace_iff]; intro eps heps
      let a : ℝ := t / (t + eps)
      let b : ℝ := eps / (t + eps)
      have ha : 0 < a := div_pos ht_pos (by linarith)
      have hb : 0 < b := div_pos heps (by linarith)
      have hcomb : x - z' = a • (x - eps • v - z') + b • (x + t • v - z') := by
        have hden : t + eps ≠ 0 := by linarith
        apply PiLp.ext; intro i
        change x.ofLp i - z'.ofLp i =
          a * (x.ofLp i - eps * v.ofLp i - z'.ofLp i) +
            b * (x.ofLp i + t * v.ofLp i - z'.ofLp i)
        simp only [a, b]; field_simp; ring
      have htri : lpNorm p (x - z') ≤
          a * lpNorm p (x - eps • v - z') + b * lpNorm p (x + t • v - z') := by
        calc lpNorm p (x - z')
            = lpNorm p (a • (x - eps • v - z') + b • (x + t • v - z')) := by rw [hcomb]
          _ ≤ lpNorm p (a • (x - eps • v - z')) + lpNorm p (b • (x + t • v - z')) :=
              lpNorm_add_le hp.le _ _
          _ = a * lpNorm p (x - eps • v - z') + b * lpNorm p (x + t • v - z') := by
              rw [lpNorm_smul hp.le, lpNorm_smul hp.le, abs_of_pos ha, abs_of_pos hb]
      have hlt' : lpNorm p (x + t • v - z') < lpNorm p (x - z') := hz'
      have hab : a + b = 1 := by simp only [a, b]; field_simp
      by_contra hbad; push Not at hbad
      have h1 : b * lpNorm p (x + t • v - z') < b * lpNorm p (x - z') :=
        mul_lt_mul_of_pos_left hlt' hb
      have h2 : a * lpNorm p (x - eps • v - z') < a * lpNorm p (x - z') :=
        mul_lt_mul_of_pos_left hbad ha
      have h3 : a * lpNorm p (x - z') + b * lpNorm p (x - z') = lpNorm p (x - z') := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact hz_nint (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hU_open.mem_nhds (by exact hlt)) hU_sub))
  · intro hmin
    have hz : z ∈ limitHalfspace p x v := by
      rw [mem_limitHalfspace_iff]; intro eps _
      simpa only [neg_smul, sub_eq_add_neg] using hmin (-eps)
    refine ⟨hz, fun hz_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let δ : ℝ := r / (2 * ‖v‖)
    have hδ_pos : 0 < δ := by positivity
    let z' : EuclideanSpace ℝ (Fin d) := z - δ • v
    have hz'_ball : z' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, show z' - z = -(δ • v) by simp [z'], norm_neg,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc δ * ‖v‖ = r / 2 := by simp only [δ]; field_simp
        _ < r := half_lt_self hr
    have hδ_le : lpNorm p (x + δ • v - z) ≤ lpNorm p (x - z) := by
      have h1 := (mem_limitHalfspace_iff.mp (interior_subset (hball hz'_ball))) δ hδ_pos
      rwa [show x - z' = x + δ • v - z by simp only [z']; abel,
        show x - δ • v - z' = x - z by simp only [z']; abel] at h1
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
    have hstrict := strictConvexOn_line_rpow hp hp_top x z hv
    have heq_δ : lpNorm p (x + δ • v - z) ^ p.toReal = lpNorm p (x - z) ^ p.toReal :=
      le_antisymm (Real.rpow_le_rpow (lpNorm_nonneg p _) hδ_le hp_pos.le)
        (Real.rpow_le_rpow (lpNorm_nonneg p _) (hmin δ) hp_pos.le)
    have hconv_lt := hstrict.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ) hδ_pos.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, zero_smul, add_zero] at hconv_lt
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * δ = δ / 2 by ring, heq_δ] at hconv_lt
    have hmid_le := Real.rpow_le_rpow (lpNorm_nonneg p _) (hmin (δ / 2)) hp_pos.le
    linarith

/-- For `1 < p < ⊤` and `v ≠ 0`, the frontier of `limitHalfspace p x v` is closed under lines
through `x`. -/
theorem frontier_limitHalfspace_mem_line {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (hz : z ∈ frontier (limitHalfspace p x v)) (δ : ℝ) :
    x + δ • (z - x) ∈ frontier (limitHalfspace p x v) := by
  rw [mem_frontier_limitHalfspace_iff hp hp_top hv] at hz ⊢
  intro t
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [zero_smul, add_zero, sub_self, lpNorm_zero]; exact lpNorm_nonneg p _
  · have h1 : x - (x + δ • (z - x)) = δ • (x - z) := by
      rw [sub_add_cancel_left, ← smul_neg, neg_sub]
    have h2 : x + t • v - (x + δ • (z - x)) = δ • (x + (t / δ) • v - z) := by
      apply PiLp.ext; intro i
      change x.ofLp i + t * v.ofLp i - (x.ofLp i + δ * (z.ofLp i - x.ofLp i)) =
        δ * (x.ofLp i + (t / δ) * v.ofLp i - z.ofLp i)
      field_simp; ring
    rw [h1, h2, lpNorm_smul hp.le, lpNorm_smul hp.le]
    exact mul_le_mul_of_nonneg_left (hz (t / δ)) (abs_nonneg δ)

/-- For `1 < p < ⊤` and `v ≠ 0`, the base point `x` lies on the frontier of
`limitHalfspace p x v`. -/
theorem self_mem_frontier_limitHalfspace {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    x ∈ frontier (limitHalfspace p x v) := by
  rw [mem_frontier_limitHalfspace_iff hp hp_top hv]
  intro t; rw [sub_self, lpNorm_zero]; exact lpNorm_nonneg p _

end StructureHalfspace

/-! ### 3. Subdifferential API and Containment Characterization -/

section Subdifferential

/-- The inner-product subdifferential of `lpNorm p` at `z`. -/
def lpNormSubdiff (p : ℝ≥0∞) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun y ↦ (lpNorm p y : EReal)) z

lemma lpNormSubdiff_def (p : ℝ≥0∞) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    lpNormSubdiff p z =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun y ↦ (lpNorm p y : EReal)) z := by rfl

lemma mem_lpNormSubdiff_iff {p : ℝ≥0∞} {d : ℕ}
    {z u : EuclideanSpace ℝ (Fin d)} :
    u ∈ lpNormSubdiff p z ↔
      ∀ y : EuclideanSpace ℝ (Fin d), lpNorm p z + ⟪u, y - z⟫_ℝ ≤ lpNorm p y := by
  rw [lpNormSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- For `1 ≤ p`, every subgradient `u ∈ lpNormSubdiff p z` satisfies `⟪u, z⟫_ℝ = lpNorm p z`. -/
theorem inner_self_eq_lpNorm_of_mem_lpNormSubdiff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {z u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ lpNormSubdiff p z) :
    ⟪u, z⟫_ℝ = lpNorm p z := by
  have h0 := (mem_lpNormSubdiff_iff.mp hu) 0
  simp only [lpNorm_zero, zero_sub, inner_neg_right] at h0
  have h2 := (mem_lpNormSubdiff_iff.mp hu) ((2 : ℝ) • z)
  rw [show (2 : ℝ) • z - z = z by module, lpNorm_smul hp,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

private lemma exists_mem_lpNormSubdiff_of_openBall_lt {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {z w : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hwz : 0 < ⟪w, z⟫_ℝ)
    (hball : ∀ y ∈ lpOpenBall p 0 (lpNorm p z), ⟪w, y⟫_ℝ < ⟪w, z⟫_ℝ) :
    ∃ α : ℝ, 0 < α ∧ α • w ∈ lpNormSubdiff p z := by
  let r : ℝ := lpNorm p z
  have hr : 0 < r := (lpNorm_pos_iff hp).mpr hz
  let α : ℝ := r / ⟪w, z⟫_ℝ
  have hα : 0 < α := div_pos hr hwz
  let u : EuclideanSpace ℝ (Fin d) := α • w
  refine ⟨α, hα, mem_lpNormSubdiff_iff.mpr fun y ↦ ?_⟩
  have huz : ⟪u, z⟫_ℝ = r := by
    dsimp only [u]; rw [real_inner_smul_left, div_mul_cancel₀ _ hwz.ne']
  have huy : ⟪u, y⟫_ℝ ≤ lpNorm p y := by
    by_cases hy : y = 0
    · subst hy; simp [lpNorm_zero]
    · have hy_pos : 0 < lpNorm p y := (lpNorm_pos_iff hp).mpr hy
      by_contra hlt; push Not at hlt
      have huy_pos : 0 < ⟪u, y⟫_ℝ := hy_pos.trans hlt
      let s : ℝ := (r / lpNorm p y) * ((1 + lpNorm p y / ⟪u, y⟫_ℝ) / 2)
      have hmid_lt : (1 + lpNorm p y / ⟪u, y⟫_ℝ) / 2 < 1 := by
        have : lpNorm p y / ⟪u, y⟫_ℝ < 1 := (div_lt_one huy_pos).mpr hlt
        linarith
      have hs_pos : 0 < s := mul_pos (div_pos hr hy_pos) (by positivity)
      have hs_ball : s • y ∈ lpOpenBall p 0 r := by
        rw [mem_lpOpenBall_iff, sub_zero, lpNorm_smul hp, abs_of_pos hs_pos]
        calc s * lpNorm p y = r * ((1 + lpNorm p y / ⟪u, y⟫_ℝ) / 2) := by
              simp only [s]; field_simp
          _ < r * 1 := mul_lt_mul_of_pos_left hmid_lt hr
          _ = r := mul_one r
      have hus : ⟪u, s • y⟫_ℝ < r := by
        calc ⟪u, s • y⟫_ℝ = α * ⟪w, s • y⟫_ℝ := by simp only [u, real_inner_smul_left]
          _ < α * ⟪w, z⟫_ℝ := mul_lt_mul_of_pos_left (hball (s • y) hs_ball) hα
          _ = r := div_mul_cancel₀ _ hwz.ne'
      rw [real_inner_smul_right] at hus
      have hus' : s * ⟪u, y⟫_ℝ = r * ((⟪u, y⟫_ℝ / lpNorm p y + 1) / 2) := by
        simp only [s]; field_simp
      have hge : 1 < (⟪u, y⟫_ℝ / lpNorm p y + 1) / 2 := by
        have : 1 < ⟪u, y⟫_ℝ / lpNorm p y := (one_lt_div hy_pos).mpr hlt
        linarith
      nlinarith
  rw [inner_sub_right, huz]
  change r + (⟪u, y⟫_ℝ - r) ≤ lpNorm p y
  linarith

/-- For `1 ≤ p`, `lpNormSubdiff p z` is nonempty at every `z`. -/
theorem lpNormSubdiff_nonempty {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) : (lpNormSubdiff p z).Nonempty := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, mem_lpNormSubdiff_iff.mpr fun y ↦ by simp [lpNorm_zero, lpNorm_nonneg]⟩
  · have hz_not : z ∉ lpOpenBall p 0 (lpNorm p z) := by
      rw [mem_lpOpenBall_iff, sub_zero]; exact lt_irrefl _
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_lpOpenBall hp 0 (lpNorm p z))
      (isOpen_lpOpenBall hp 0 (lpNorm p z)) hz_not
    let w : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hfw : ∀ y, f y = ⟪w, y⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    have hwz : 0 < ⟪w, z⟫_ℝ := by
      simpa [hfw] using hf 0 (self_mem_lpOpenBall 0 ((lpNorm_pos_iff hp).mpr hz))
    obtain ⟨α, _, hu⟩ := exists_mem_lpNormSubdiff_of_openBall_lt hp hz hwz
      fun y hy ↦ by simpa [hfw] using hf y hy
    exact ⟨α • w, hu⟩

/-- For all `1 ≤ p`, `z ∈ limitHalfspace p x v` if and only if there exists
`u ∈ lpNormSubdiff p (z - x)` with `0 ≤ ⟪u, v⟫_ℝ`. -/
theorem mem_limitHalfspace_iff_exists_mem_lpNormSubdiff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} :
    z ∈ limitHalfspace p x v ↔ ∃ u ∈ lpNormSubdiff p (z - x), 0 ≤ ⟪u, v⟫_ℝ := by
  constructor
  · intro hz
    by_cases hzx : z = x
    · subst hzx
      exact ⟨0, mem_lpNormSubdiff_iff.mpr fun y ↦ by simp [lpNorm_zero, lpNorm_nonneg], by simp⟩
    by_cases hv : v = 0
    · subst hv; obtain ⟨u, hu⟩ := lpNormSubdiff_nonempty hp (z - x); exact ⟨u, hu, by simp⟩
    have hd : 0 < d := by
      by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
      subst hd0; exact hv (Subsingleton.elim v 0)
    let r : ℝ := lpNorm p (x - z)
    have hr : 0 < r := (lpNorm_pos_iff hp).mpr (sub_ne_zero.mpr (Ne.symm hzx))
    have hR_conv : Convex ℝ (openRayFrom x (-v)) := by
      rw [openRayFrom_def]
      rintro y₁ ⟨t₁, ht₁, rfl⟩ y₂ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa using ht₂
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
      · calc a • (x + t₁ • (-v)) + b • (x + t₂ • (-v))
            = (a + b) • x + (a * t₁ + b * t₂) • (-v) := by
              simp only [smul_add, smul_smul]; module
          _ = x + (a * t₁ + b * t₂) • (-v) := by rw [hab, one_smul]
    have hdisj : Disjoint (lpOpenBall p z r) (openRayFrom x (-v)) := by
      rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
      have hinter := (mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty hp hv).mp hz
      rwa [interior_lpClosedBall hp hd z r] at hinter
    obtain ⟨f, c, hf_lt, hf_ge⟩ := geometric_hahn_banach_open (convex_lpOpenBall hp z r)
      (isOpen_lpOpenBall hp z r) hR_conv hdisj
    let w : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hfw : ∀ y, f y = ⟪w, y⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    have hw_ray : ∀ t : ℝ, 0 < t → c ≤ ⟪w, x⟫_ℝ - t * ⟪w, v⟫_ℝ := fun t ht ↦ by
      have hmem := hf_ge (x + t • (-v)) (mem_openRayFrom_iff.mpr ⟨t, ht, rfl⟩)
      simpa only [hfw, inner_add_right, inner_smul_right, inner_neg_right, mul_neg,
        ← sub_eq_add_neg] using hmem
    have hwv : ⟪w, v⟫_ℝ ≤ 0 := by
      by_contra hpos; push Not at hpos
      let t : ℝ := max 1 ((⟪w, x⟫_ℝ - c + 1) / ⟪w, v⟫_ℝ)
      have hbad := hw_ray t (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hmul : ⟪w, x⟫_ℝ - c + 1 ≤ t * ⟪w, v⟫_ℝ := (div_le_iff₀ hpos).mp (le_max_right _ _)
      linarith
    have hcx : c ≤ ⟪w, x⟫_ℝ := by
      by_contra hlt; push Not at hlt
      let t : ℝ := (c - ⟪w, x⟫_ℝ) / (2 * (1 + |⟪w, v⟫_ℝ|))
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
      have hbad := hw_ray t ht_pos
      have ht_bound : t * (-⟪w, v⟫_ℝ) ≤ (c - ⟪w, x⟫_ℝ) / 2 := by
        calc t * (-⟪w, v⟫_ℝ) ≤ t * (1 + |⟪w, v⟫_ℝ|) :=
              mul_le_mul_of_nonneg_left (by linarith [neg_le_abs ⟪w, v⟫_ℝ]) ht_pos.le
          _ = (c - ⟪w, x⟫_ℝ) / 2 := by simp only [t]; field_simp
      linarith
    have hnw_pos : 0 < ⟪-w, z - x⟫_ℝ := by
      have hz_lt : ⟪w, z⟫_ℝ < c := by
        simpa only [hfw] using hf_lt z (self_mem_lpOpenBall z hr)
      rw [inner_neg_left, inner_sub_right]; linarith
    have hball : ∀ y ∈ lpOpenBall p 0 (lpNorm p (z - x)), ⟪-w, y⟫_ℝ < ⟪-w, z - x⟫_ℝ := by
      intro y hy
      have hy' : z - y ∈ lpOpenBall p z r := by
        rw [mem_lpOpenBall_iff, show z - y - z = -y by abel, lpNorm_neg]
        rw [mem_lpOpenBall_iff, sub_zero, lpNorm_sub_comm] at hy
        exact hy
      have hlt : ⟪w, z - y⟫_ℝ < ⟪w, x⟫_ℝ :=
        lt_of_lt_of_le (by simpa only [hfw] using hf_lt (z - y) hy') hcx
      simp only [inner_neg_left, inner_sub_right] at hlt ⊢
      linarith
    obtain ⟨α, hα, hu⟩ := exists_mem_lpNormSubdiff_of_openBall_lt hp (sub_ne_zero.mpr hzx)
      hnw_pos hball
    refine ⟨α • (-w), hu, ?_⟩
    rw [real_inner_smul_left, inner_neg_left]
    exact mul_nonneg hα.le (neg_nonneg.mpr hwv)
  · rintro ⟨u, hu, huv⟩
    rw [mem_limitHalfspace_iff]; intro eps heps
    have hsub := (mem_lpNormSubdiff_iff.mp hu) (z - x + eps • v)
    rw [add_sub_cancel_left, real_inner_smul_right, lpNorm_sub_comm,
      show z - x + eps • v = -(x - eps • v - z) by abel, lpNorm_neg] at hsub
    nlinarith [mul_nonneg heps.le huv]

end Subdifferential

/-! ### 4. Subdifferential Characterizations and Rounding Transfer -/

section SubdifferentialCases

/-- Candidate $\ell_p$-gradient at `z` for `1 < p < ⊤` with `‖z‖_p = 1`:
`(i ↦ |z_i|^{p - 1} \mathrm{sign}(z_i))`. -/
def lpNormGrad (p : ℝ≥0∞) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ |z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i))

lemma lpNormGrad_def (p : ℝ≥0∞) {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    lpNormGrad p z =
      WithLp.toLp 2 (fun i ↦ |z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i)) := by rfl

lemma lpNormGrad_apply (p : ℝ≥0∞) {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (lpNormGrad p z).ofLp i = |z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i) := by rfl

private lemma real_sign_mul_self (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |t| ^ (q - 1) * Real.sign t) t := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] (fun s : ℝ ↦ (-s) ^ q) := by
      filter_upwards [Iio_mem_nhds ht] with s (hs : s < 0); rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-t) ^ (q - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_pos.mpr ht).ne')).comp t
        (hasDerivAt_neg t)
    rw [abs_of_neg ht, Real.sign_of_neg ht]
    simpa [mul_assoc] using hd.congr_of_eventuallyEq hev
  · simp only [abs_zero, Real.zero_rpow hqm1.ne', Real.sign_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    let δ : ℝ := c ^ (1 / (q - 1))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.rpow_pos_of_pos hc _)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hq).ne', sub_zero,
      smul_eq_mul, mul_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) q)]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp [(zero_lt_one.trans hq).ne']
    · have hhpos : 0 < |h| := abs_pos.mpr hh0
      have hpow_le : |h| ^ (q - 1) ≤ c := by
        have hlt := Real.rpow_lt_rpow (abs_nonneg h) hh hqm1
        have hδ_pow : δ ^ (q - 1) = c := by
          simp only [δ, ← Real.rpow_mul hc.le, one_div_mul_cancel hqm1.ne', Real.rpow_one]
        exact hδ_pow ▸ hlt.le
      calc |h| ^ q = |h| ^ (q - 1 + 1) := by ring_nf
        _ = |h| ^ (q - 1) * |h| := Real.rpow_add_one hhpos.ne' (q - 1)
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right hpow_le hhpos.le
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ q) := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s); rw [abs_of_pos hs]
    rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

private lemma convexOn_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ) :
    ConvexOn ℝ Set.univ (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    exact (lpNorm_add_le hp _ _).trans_eq
      (by rw [lpNorm_smul hp, lpNorm_smul hp, abs_of_nonneg ha, abs_of_nonneg hb])⟩

/-- For `1 < p < ⊤` and `lpNorm p z = 1`, `lpNorm p` has gradient
`lpNormGrad p z` at `z`. -/
theorem hasGradientAt_lpNorm {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) :
    HasGradientAt (lpNorm p) (lpNormGrad p z) z := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  let S : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i : Fin d, |y.ofLp i| ^ p.toReal
  have hS_deriv : HasFDerivAt S
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (p.toReal • lpNormGrad p z)) z := by
    have hcoord : ∀ i : Fin d,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ |y.ofLp i| ^ p.toReal)
          ((p.toReal * |z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i)) •
            (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) z := fun i ↦ by
      have hcomp := (hasDerivAt_abs_rpow hp_real (z.ofLp i)).comp_hasFDerivAt z
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using hcomp
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i
    convert hsum using 1
    ext y
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul, PiLp.inner_apply, PiLp.smul_apply, lpNormGrad_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hSz : S z = 1 := by
    change ∑ i : Fin d, |z.ofLp i| ^ p.toReal = 1
    rw [← lpNorm_rpow_eq_sum hp.le hp_top z, hz, Real.one_rpow]
  have hrpow := hS_deriv.rpow_const (p := 1 / p.toReal) (Or.inl (by rw [hSz]; exact one_ne_zero))
  have hlp_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦ S y ^ (1 / p.toReal)) = lpNorm p :=
    funext fun y ↦ (lpNorm_eq_sum_rpow hp.le hp_top y).symm
  rw [hlp_eq, hSz, Real.one_rpow, mul_one, ← map_smul, smul_smul,
    one_div_mul_cancel hp_pos.ne', one_smul] at hrpow
  exact hasGradientAt_iff_hasFDerivAt.mpr hrpow

/-- For `1 < p < ⊤` and `lpNorm p z = 1`, `lpNorm p` is
differentiable at `z`. -/
theorem differentiableAt_lpNorm {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) :
    DifferentiableAt ℝ (lpNorm p) z :=
  (hasGradientAt_lpNorm hp hp_top hz).differentiableAt

/-- For `1 < p < ⊤` and `lpNorm p z = 1`,
`⟪lpNormGrad p z, z⟫_ℝ = 1`. -/
theorem inner_lpNormGrad_self {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) :
    ⟪lpNormGrad p z, z⟫_ℝ = 1 := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hqm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_real
  calc ⟪lpNormGrad p z, z⟫_ℝ
      = ∑ i : Fin d, z.ofLp i * (|z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i)) := by
        simp only [PiLp.inner_apply, lpNormGrad_apply, RCLike.inner_apply, conj_trivial]
    _ = ∑ i : Fin d, |z.ofLp i| ^ p.toReal := Finset.sum_congr rfl fun i _ ↦ by
        rw [show z.ofLp i * (|z.ofLp i| ^ (p.toReal - 1) * Real.sign (z.ofLp i)) =
            |z.ofLp i| ^ (p.toReal - 1) * (Real.sign (z.ofLp i) * z.ofLp i) by ring,
          real_sign_mul_self]
        by_cases hzi : z.ofLp i = 0
        · simp [hzi, Real.zero_rpow hqm1.ne', Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_add_one (abs_pos.mpr hzi).ne', sub_add_cancel]
    _ = lpNorm p z ^ p.toReal := (lpNorm_rpow_eq_sum hp.le hp_top z).symm
    _ = 1 := by rw [hz, Real.one_rpow]

/-- For `1 < p < ⊤` and `lpNorm p z = 1`, the conjugate
$\ell_{p/(p-1)}$-norm of `lpNormGrad p z` equals `1`. -/
theorem lpNorm_lpNormGrad_conj {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {d : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) :
    lpNorm (ENNReal.ofReal (p.toReal / (p.toReal - 1))) (lpNormGrad p z) = 1 := by
  have hp_real : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hqm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_real
  have hq_gt_one : 1 < p.toReal / (p.toReal - 1) := (one_lt_div hqm1).mpr (by linarith)
  let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
  have hq_toReal : q.toReal = p.toReal / (p.toReal - 1) :=
    ENNReal.toReal_ofReal (zero_le_one.trans hq_gt_one.le)
  rw [lpNorm_eq_sum_rpow (ENNReal.one_le_ofReal.mpr hq_gt_one.le) ENNReal.ofReal_ne_top, hq_toReal]
  have hsum : ∑ i : Fin d, |(lpNormGrad p z).ofLp i| ^ (p.toReal / (p.toReal - 1)) = 1 := by
    calc ∑ i : Fin d, |(lpNormGrad p z).ofLp i| ^ (p.toReal / (p.toReal - 1))
        = ∑ i : Fin d, |z.ofLp i| ^ p.toReal := Finset.sum_congr rfl fun i _ ↦ by
          rw [lpNormGrad_apply]
          by_cases hzi : z.ofLp i = 0
          · simp [hzi, Real.zero_rpow hqm1.ne',
              Real.zero_rpow (div_pos (zero_lt_one.trans hp_real) hqm1).ne',
              Real.zero_rpow (zero_lt_one.trans hp_real).ne']
          · have hsign : |Real.sign (z.ofLp i)| = 1 := by
              rcases Real.sign_apply_eq_of_ne_zero (z.ofLp i) hzi with hs | hs <;> simp [hs]
            rw [abs_mul, hsign, mul_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne']
      _ = lpNorm p z ^ p.toReal := (lpNorm_rpow_eq_sum hp.le hp_top z).symm
      _ = 1 := by rw [hz, Real.one_rpow]
  rw [hsum, Real.one_rpow]

/-- For `1 < p < ⊤` and `lpNorm p z = 1`,
`lpNormSubdiff p z = {lpNormGrad p z}`. -/
theorem lpNormSubdiff_of_one_lt_lt_top_eq_singleton {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) :
    lpNormSubdiff p z = {lpNormGrad p z} := by
  have hgrad := hasGradientAt_lpNorm hp hp_top hz
  have hdiff := hgrad.differentiableAt
  ext u
  constructor
  · intro hu
    rw [lpNormSubdiff_def] at hu
    have htoReal : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((lpNorm p y : EReal)).toReal) = lpNorm p :=
      funext fun (y : EuclideanSpace ℝ (Fin d)) ↦ EReal.toReal_coe (lpNorm p y)
    have heq := TauCeti.gradient_toReal_eq_of_mem_subdifferential hu
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (htoReal.symm ▸ hdiff)
    rw [htoReal, hgrad.gradient] at heq
    exact heq.symm
  · rintro rfl
    rw [mem_lpNormSubdiff_iff]; intro y
    have hle := (convexOn_lpNorm hp.le d).inner_gradient_sub_le hdiff y
    rw [hgrad.gradient] at hle; linarith

private lemma mem_lpNormSubdiff_top_iff {d : ℕ} {z u : EuclideanSpace ℝ (Fin d)}
    (hz : lpNorm ⊤ z = 1) :
    u ∈ lpNormSubdiff ⊤ z ↔ ⟪u, z⟫_ℝ = 1 ∧ lpNorm 1 u ≤ 1 := by
  constructor
  · intro hu
    have hinner : ⟪u, z⟫_ℝ = 1 := by
      simpa [hz] using inner_self_eq_lpNorm_of_mem_lpNormSubdiff le_top hu
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ Real.sign (u.ofLp i))
    have hy_top : lpNorm ⊤ y ≤ 1 := (lpNorm_top_le_iff zero_le_one y).mpr fun i ↦ by
      change |Real.sign (u.ofLp i)| ≤ 1
      rcases Real.sign_apply_eq (u.ofLp i) with hs | hs | hs <;> simp [hs]
    have huy : ⟪u, y⟫_ℝ = lpNorm 1 u := by
      rw [lpNorm_one_eq_sum_abs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ real_sign_mul_self (u.ofLp i)
    have hsub := (mem_lpNormSubdiff_iff.mp hu) y
    rw [hz, inner_sub_right, hinner, huy] at hsub
    exact ⟨hinner, by linarith⟩
  · rintro ⟨hinner, hu1⟩
    rw [mem_lpNormSubdiff_iff]; intro y
    have huy : ⟪u, y⟫_ℝ ≤ lpNorm ⊤ y := by
      calc ⟪u, y⟫_ℝ = ∑ i : Fin d, y.ofLp i * u.ofLp i := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        _ ≤ ∑ i : Fin d, |y.ofLp i| * |u.ofLp i| := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ i : Fin d, lpNorm ⊤ y * |u.ofLp i| := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (abs_ofLp_le_lpNorm_top y i) (abs_nonneg _)
        _ = lpNorm ⊤ y * lpNorm 1 u := by rw [← Finset.mul_sum, lpNorm_one_eq_sum_abs]
        _ ≤ lpNorm ⊤ y * 1 := mul_le_mul_of_nonneg_left hu1 (lpNorm_nonneg ⊤ y)
        _ = lpNorm ⊤ y := mul_one _
    rw [hz, inner_sub_right, hinner]; linarith

/-- For `lpNorm ⊤ z = 1`, `lpNormSubdiff ⊤ z` is the convex hull of the
signed standard basis vectors `±e_i` corresponding to coordinates achieving `z_i = ±1`. -/
theorem lpNormSubdiff_top_eq_convexHull {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : lpNorm ⊤ z = 1) :
    lpNormSubdiff ⊤ z =
      convexHull ℝ
        ({-EuclideanSpace.single i (1 : ℝ) | (i : Fin d) (_ : z.ofLp i = -1)} ∪
          {EuclideanSpace.single i (1 : ℝ) | (i : Fin d) (_ : z.ofLp i = 1)}) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {-EuclideanSpace.single i (1 : ℝ) | (i : Fin d) (_ : z.ofLp i = -1)} ∪
      {EuclideanSpace.single i (1 : ℝ) | (i : Fin d) (_ : z.ofLp i = 1)}
  have hS_sub : S ⊆ lpNormSubdiff ⊤ z := by
    rintro w (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> rw [mem_lpNormSubdiff_top_iff hz]
    · exact ⟨by rw [inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_one, one_mul, hi, neg_neg], by rw [lpNorm_neg, lpNorm_one_single, abs_one]⟩
    · exact ⟨by rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, hi],
        by rw [lpNorm_one_single, abs_one]⟩
  have hconv_sub : Convex ℝ (lpNormSubdiff ⊤ z) := by
    rw [lpNormSubdiff_def]; exact TauCeti.convex_subdifferential _ _ _
  refine Subset.antisymm ?_ (convexHull_min hS_sub hconv_sub)
  intro u hu
  obtain ⟨hinner, hu1⟩ := (mem_lpNormSubdiff_top_iff hz).mp hu
  have hdot_le : ∀ i : Fin d, u.ofLp i * z.ofLp i ≤ |u.ofLp i| := fun i ↦ by
    calc u.ofLp i * z.ofLp i ≤ |u.ofLp i| * |z.ofLp i| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |u.ofLp i| * 1 :=
          mul_le_mul_of_nonneg_left (hz ▸ abs_ofLp_le_lpNorm_top z i) (abs_nonneg _)
      _ = |u.ofLp i| := mul_one _
  have hinner' : ∑ i : Fin d, u.ofLp i * z.ofLp i = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hinner
  have hu_sum1 : ∑ i : Fin d, |u.ofLp i| = 1 := by
    rw [← lpNorm_one_eq_sum_abs]
    have h1_le : 1 ≤ lpNorm 1 u := by
      rw [← hinner', lpNorm_one_eq_sum_abs]; exact Finset.sum_le_sum fun i _ ↦ hdot_le i
    exact le_antisymm hu1 h1_le
  have hterm_eq : ∀ i : Fin d, u.ofLp i * z.ofLp i = |u.ofLp i| := fun i ↦ by
    have hsum_diff : ∑ j : Fin d, (|u.ofLp j| - u.ofLp j * z.ofLp j) = 0 := by
      rw [Finset.sum_sub_distrib, hu_sum1, hinner', sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_nonneg.mpr (hdot_le j)).mp hsum_diff i (Finset.mem_univ i)
    linarith
  have hd : 0 < d := by
    by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0; rw [Subsingleton.elim z 0, lpNorm_zero] at hz; exact one_ne_zero hz.symm
  have hS_ne : S.Nonempty := by
    have htop_eq := lpNorm_top_eq_sup' hd z; rw [hz] at htop_eq
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun i : Fin d ↦ |z.ofLp i|)
    have habs : |z.ofLp i₀| = 1 := (htop_eq.trans hi₀).symm
    rcases abs_eq zero_le_one |>.mp habs with hpos | hneg
    · exact ⟨EuclideanSpace.single i₀ 1, Or.inr ⟨i₀, hpos, rfl⟩⟩
    · exact ⟨-EuclideanSpace.single i₀ 1, Or.inl ⟨i₀, hneg, rfl⟩⟩
  obtain ⟨w₀, hw₀⟩ := hS_ne
  classical
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if 0 < u.ofLp i then EuclideanSpace.single i (1 : ℝ)
    else if u.ofLp i < 0 then -EuclideanSpace.single i (1 : ℝ)
    else w₀
  have hw_mem : ∀ i : Fin d, w i ∈ S := fun i ↦ by
    dsimp only [w]; split_ifs with hpos hneg
    · exact Or.inr ⟨i, mul_left_cancel₀ hpos.ne'
        (by rw [hterm_eq i, abs_of_pos hpos, mul_one]), rfl⟩
    · exact Or.inl ⟨i, mul_left_cancel₀ hneg.ne
        (by rw [hterm_eq i, abs_of_neg hneg]; ring), rfl⟩
    · exact hw₀
  have hu_eq : u = ∑ i : Fin d, |u.ofLp i| • w i := by
    apply PiLp.ext; intro j
    have hsum_coord : (∑ i : Fin d, |u.ofLp i| • w i).ofLp j =
        ∑ i : Fin d, |u.ofLp i| * (w i).ofLp j := by
      rw [WithLp.ofLp_sum]; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum_coord]
    have hterm : ∀ i : Fin d, |u.ofLp i| * (w i).ofLp j =
        u.ofLp i * (EuclideanSpace.single i (1 : ℝ)).ofLp j := fun i ↦ by
      dsimp only [w]
      rcases lt_trichotomy (u.ofLp i) 0 with hneg | h0 | hpos
      · rw [ite_eq_right hneg.not_gt, ite_eq_left hneg, abs_of_neg hneg, PiLp.neg_apply]; ring
      · simp [h0]
      · rw [ite_eq_left hpos, abs_of_pos hpos]
    simp_rw [hterm]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  rw [hu_eq]
  exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ abs_nonneg _) hu_sum1
    fun i _ ↦ subset_convexHull ℝ S (hw_mem i)

/-- For `lpNorm ⊤ z = 1` and `u ∈ lpNormSubdiff ⊤ z`,
`⟪u, z⟫_ℝ = 1` and `lpNorm 1 u = 1`. -/
theorem inner_and_lpNorm_one_of_mem_lpNormSubdiff_top {d : ℕ}
    {z u : EuclideanSpace ℝ (Fin d)} (hz : lpNorm ⊤ z = 1) (hu : u ∈ lpNormSubdiff ⊤ z) :
    ⟪u, z⟫_ℝ = 1 ∧ lpNorm 1 u = 1 := by
  obtain ⟨hinner, hu1⟩ := (mem_lpNormSubdiff_top_iff hz).mp hu
  refine ⟨hinner, le_antisymm hu1 ?_⟩
  calc (1 : ℝ) = ⟪u, z⟫_ℝ := hinner.symm
    _ = ∑ i : Fin d, z.ofLp i * u.ofLp i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    _ ≤ ∑ i : Fin d, |z.ofLp i| * |u.ofLp i| := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ ∑ i : Fin d, 1 * |u.ofLp i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hz ▸ abs_ofLp_le_lpNorm_top z i) (abs_nonneg _)
    _ = lpNorm 1 u := by simp [lpNorm_one_eq_sum_abs]

/-- Characterization of `lpNormSubdiff 1 z` by coordinatewise signs and
`[-1, 1]` intervals. -/
theorem mem_lpNormSubdiff_one_iff {d : ℕ} {z u : EuclideanSpace ℝ (Fin d)} :
    u ∈ lpNormSubdiff 1 z ↔
      ∀ i : Fin d,
        (0 < z.ofLp i → u.ofLp i = 1) ∧
          (z.ofLp i < 0 → u.ofLp i = -1) ∧
          (z.ofLp i = 0 → u.ofLp i ∈ Set.Icc (-1) 1) := by
  constructor
  · intro hu
    have hIcc : ∀ i : Fin d, u.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      have hplus := (mem_lpNormSubdiff_iff.mp hu) (z + EuclideanSpace.single i (1 : ℝ))
      have hminus := (mem_lpNormSubdiff_iff.mp hu) (z - EuclideanSpace.single i (1 : ℝ))
      rw [add_sub_cancel_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hplus
      rw [sub_sub_cancel_left, inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial,
        one_mul] at hminus
      have htri_plus : lpNorm 1 (z + EuclideanSpace.single i (1 : ℝ)) ≤ lpNorm 1 z + 1 :=
        (lpNorm_add_le le_rfl z (EuclideanSpace.single i 1)).trans_eq
          (by rw [lpNorm_one_single, abs_one])
      have htri_minus : lpNorm 1 (z - EuclideanSpace.single i (1 : ℝ)) ≤ lpNorm 1 z + 1 :=
        (lpNorm_sub_le le_rfl z (EuclideanSpace.single i 1)).trans_eq
          (by rw [lpNorm_one_single, abs_one])
      exact ⟨by linarith, by linarith⟩
    have hinner' : ∑ i : Fin d, z.ofLp i * u.ofLp i = ∑ i : Fin d, |z.ofLp i| := by
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, lpNorm_one_eq_sum_abs]
        using inner_self_eq_lpNorm_of_mem_lpNormSubdiff le_rfl hu
    have hle_coord : ∀ i : Fin d, z.ofLp i * u.ofLp i ≤ |z.ofLp i| := fun i ↦ by
      calc z.ofLp i * u.ofLp i ≤ |z.ofLp i| * |u.ofLp i| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |z.ofLp i| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr (hIcc i)) (abs_nonneg _)
        _ = |z.ofLp i| := mul_one _
    have hsum_zero : ∑ i : Fin d, (|z.ofLp i| - z.ofLp i * u.ofLp i) = 0 := by
      rw [Finset.sum_sub_distrib, hinner', sub_self]
    have heq_coord : ∀ i : Fin d, z.ofLp i * u.ofLp i = |z.ofLp i| := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sub_nonneg.mpr (hle_coord j)).mp hsum_zero i (Finset.mem_univ i)
      linarith
    intro i
    exact ⟨fun hpos ↦ mul_left_cancel₀ hpos.ne' (by rw [heq_coord i, abs_of_pos hpos, mul_one]),
      fun hneg ↦ mul_left_cancel₀ hneg.ne (by rw [heq_coord i, abs_of_neg hneg]; ring),
      fun _ ↦ hIcc i⟩
  · intro hcoord
    rw [mem_lpNormSubdiff_iff]; intro y
    have hIcc : ∀ i : Fin d, |u.ofLp i| ≤ 1 := fun i ↦ by
      rcases lt_trichotomy (z.ofLp i) 0 with hneg | h0 | hpos
      · rw [(hcoord i).2.1 hneg]; norm_num
      · exact abs_le.mpr ((hcoord i).2.2 h0)
      · rw [(hcoord i).1 hpos]; norm_num
    have hinner : ⟪u, z⟫_ℝ = lpNorm 1 z := by
      rw [lpNorm_one_eq_sum_abs]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy (z.ofLp i) 0 with hneg | h0 | hpos
      · rw [(hcoord i).2.1 hneg, abs_of_neg hneg]; ring
      · simp [h0]
      · rw [(hcoord i).1 hpos, abs_of_pos hpos, mul_one]
    have huy : ⟪u, y⟫_ℝ ≤ lpNorm 1 y := by
      rw [lpNorm_one_eq_sum_abs]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc y.ofLp i * u.ofLp i ≤ |y.ofLp i| * |u.ofLp i| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |y.ofLp i| * 1 := mul_le_mul_of_nonneg_left (hIcc i) (abs_nonneg _)
        _ = |y.ofLp i| := mul_one _
    rw [inner_sub_right, hinner]; linarith

/-- For `lpNorm 1 z = 1` and `u ∈ lpNormSubdiff 1 z`,
`⟪u, z⟫_ℝ = 1` and `lpNorm ⊤ u = 1`. -/
theorem inner_and_lpNorm_top_of_mem_lpNormSubdiff_one {d : ℕ}
    {z u : EuclideanSpace ℝ (Fin d)} (hz : lpNorm 1 z = 1) (hu : u ∈ lpNormSubdiff 1 z) :
    ⟪u, z⟫_ℝ = 1 ∧ lpNorm ⊤ u = 1 := by
  have hinner : ⟪u, z⟫_ℝ = 1 := by
    simpa [hz] using inner_self_eq_lpNorm_of_mem_lpNormSubdiff le_rfl hu
  have hcoord := mem_lpNormSubdiff_one_iff.mp hu
  have hle : lpNorm ⊤ u ≤ 1 := (lpNorm_top_le_iff zero_le_one u).mpr fun i ↦ by
    rcases lt_trichotomy (z.ofLp i) 0 with hneg | h0 | hpos
    · rw [(hcoord i).2.1 hneg]; norm_num
    · exact abs_le.mpr ((hcoord i).2.2 h0)
    · rw [(hcoord i).1 hpos]; norm_num
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, z.ofLp i ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hz0 : lpNorm 1 z = 0 := by simp [lpNorm_one_eq_sum_abs, hnone]
    linarith
  have hi₀_abs : |u.ofLp i₀| = 1 := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · rw [(hcoord i₀).2.1 hneg]; norm_num
    · rw [(hcoord i₀).1 hpos]; norm_num
  exact ⟨hinner, le_antisymm hle (hi₀_abs ▸ abs_ofLp_le_lpNorm_top u i₀)⟩

/-- Coordinate-rounding transfer for $\ell_1$-halfspaces: if every
non-zero coordinate sign of `z - c'` agrees with `z - c`, then
`z ∈ limitHalfspace 1 c v → z ∈ limitHalfspace 1 c' v`. -/
theorem mem_limitHalfspace_one_of_sign_mono {d : ℕ} {c c' v z : EuclideanSpace ℝ (Fin d)}
    (hsign : ∀ i : Fin d, (0 < z i - c' i → 0 < z i - c i) ∧ (z i - c' i < 0 → z i - c i < 0))
    (hz : z ∈ limitHalfspace 1 c v) :
    z ∈ limitHalfspace 1 c' v := by
  obtain ⟨u, hu, huv⟩ := (mem_limitHalfspace_iff_exists_mem_lpNormSubdiff le_rfl).mp hz
  have hcu := mem_lpNormSubdiff_one_iff.mp hu
  refine (mem_limitHalfspace_iff_exists_mem_lpNormSubdiff le_rfl).mpr ⟨u, ?_, huv⟩
  refine mem_lpNormSubdiff_one_iff.mpr fun i ↦ ?_
  have hIcc : u.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases lt_trichotomy ((z - c).ofLp i) 0 with hneg | h0 | hpos
    · rw [(hcu i).2.1 hneg]; exact ⟨by norm_num, by norm_num⟩
    · exact (hcu i).2.2 h0
    · rw [(hcu i).1 hpos]; exact ⟨by norm_num, by norm_num⟩
  exact ⟨fun hpos ↦ (hcu i).1 ((hsign i).1 hpos),
    fun hneg ↦ (hcu i).2.1 ((hsign i).2 hneg), fun _ ↦ hIcc⟩

end SubdifferentialCases

/-! ### 5. Angle Bounds and Unit-Cube Containment -/

section AngleAndCube

private lemma norm_le_sqrt_card_mul_lpNorm_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * lpNorm ⊤ x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg d) (lpNorm_nonneg ⊤ x)),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, |x.ofLp i| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sq_abs (x.ofLp i)).symm
    _ ≤ ∑ _i : Fin d, lpNorm ⊤ x ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_lpNorm_top x i) 2
    _ = d * lpNorm ⊤ x ^ 2 := by simp

private lemma norm_le_sqrt_card_mul_lpNorm {q : ℝ≥0∞} (hq : 2 ≤ q) (hq_top : q ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * lpNorm q x := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Subsingleton.elim x 0]
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1_le_d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_ge : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq
  let r : ℝ := q.toReal / 2
  have hr : 1 ≤ r := by simp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hconv := (convexOn_rpow hr).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin d ↦ (1 : ℝ) / d) (p := fun i : Fin d ↦ |x.ofLp i| ^ 2)
    (fun _ _ ↦ by positivity) (by simp [hd_pos.ne']) (fun _ _ ↦ Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hpow_eq : ∑ i : Fin d, ((|x.ofLp i| ^ 2) ^ r) = lpNorm q x ^ q.toReal := by
    rw [lpNorm_rpow_eq_sum hq1 hq_top x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast |x.ofLp i| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; simp only [r]; ring
  rw [hpow_eq] at hconv
  have hdiv_le : ((1 : ℝ) / d * ∑ i : Fin d, |x.ofLp i| ^ 2) ≤
      ((1 : ℝ) / d * lpNorm q x ^ q.toReal) ^ (1 / r) := by
    calc (1 : ℝ) / d * ∑ i : Fin d, |x.ofLp i| ^ 2
        = (((1 : ℝ) / d * ∑ i : Fin d, |x.ofLp i| ^ 2) ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((1 : ℝ) / d * lpNorm q x ^ q.toReal) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hconv (one_div_pos.mpr hr_pos).le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg q x) _),
    ← Real.rpow_mul (lpNorm_nonneg q x), show q.toReal * (1 / r) = 2 by simp only [r]; field_simp,
    Real.rpow_two] at hdiv_le
  have h1r_le : ((1 : ℝ) / d) ^ (1 / r) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hd_pos).mpr h1_le_d) (one_div_pos.mpr hr_pos).le
  have hsq : ‖x‖ ^ 2 ≤ d * lpNorm q x ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum_eq : ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, |x.ofLp i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (x.ofLp i)).symm
    rw [hsum_eq]
    have h1 := hdiv_le.trans (mul_le_of_le_one_left (sq_nonneg _) h1r_le)
    rw [one_div, inv_mul_le_iff₀ hd_pos] at h1
    exact h1
  rw [← sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg d) (lpNorm_nonneg q x)),
    mul_pow, Real.sq_sqrt hd_pos.le]
  exact hsq

/-- For `1 ≤ p`, `lpNorm p z = 1`, and `u ∈ lpNormSubdiff p z`, the angle between
`u` and `z` satisfies `InnerProductGeometry.angle u z ≤ Real.pi / 2 - Real.sqrt (1 / d)`. -/
theorem angle_le_of_mem_lpNormSubdiff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {z u : EuclideanSpace ℝ (Fin d)} (hz : lpNorm p z = 1) (hu : u ∈ lpNormSubdiff p z) :
    InnerProductGeometry.angle u z ≤ Real.pi / 2 - Real.sqrt (1 / (d : ℝ)) := by
  have hd : 0 < d := by
    by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0; rw [Subsingleton.elim z 0, lpNorm_zero] at hz; exact one_ne_zero hz.symm
  have h_inner_and_prod : ⟪u, z⟫_ℝ = 1 ∧ ‖u‖ * ‖z‖ ≤ Real.sqrt d := by
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain ⟨hi, htop⟩ := inner_and_lpNorm_top_of_mem_lpNormSubdiff_one hz hu
      have hz2 : ‖z‖ ≤ 1 := (lpNorm_two_eq_norm z).symm.trans_le
        ((lpNorm_antitone le_rfl one_le_two z).trans_eq hz)
      have hu2 : ‖u‖ ≤ Real.sqrt d := by
        simpa only [htop, mul_one] using norm_le_sqrt_card_mul_lpNorm_top u
      exact ⟨hi, (mul_le_mul hu2 hz2 (norm_nonneg z) (Real.sqrt_nonneg d)).trans_eq (mul_one _)⟩
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨hi, h1⟩ := inner_and_lpNorm_one_of_mem_lpNormSubdiff_top hz hu
      have hu2 : ‖u‖ ≤ 1 := (lpNorm_two_eq_norm u).symm.trans_le
        ((lpNorm_antitone le_rfl one_le_two u).trans_eq h1)
      have hz2 : ‖z‖ ≤ Real.sqrt d := by
        simpa only [hz, mul_one] using norm_le_sqrt_card_mul_lpNorm_top z
      exact ⟨hi, (mul_le_mul hu2 hz2 (norm_nonneg z) zero_le_one).trans_eq (one_mul _)⟩
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      have hu_eq : u = lpNormGrad p z := by
        rwa [lpNormSubdiff_of_one_lt_lt_top_eq_singleton hp_gt hp_top hz, Set.mem_singleton_iff]
          at hu
      subst hu_eq
      refine ⟨inner_lpNormGrad_self hp_gt hp_top hz, ?_⟩
      have hq_norm := lpNorm_lpNormGrad_conj hp_gt hp_top hz
      have hp_real : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt
      have hqm1 : 0 < p.toReal - 1 := sub_pos.mpr hp_real
      let q : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 1))
      have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
      rcases le_or_gt p 2 with hp2 | hp2
      · have hz2 : ‖z‖ ≤ 1 := (lpNorm_two_eq_norm z).symm.trans_le
          ((lpNorm_antitone hp hp2 z).trans_eq hz)
        have hp_real_le : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
        have hq2 : 2 ≤ q := by
          have h2_le_q : 2 ≤ p.toReal / (p.toReal - 1) := by rw [le_div_iff₀ hqm1]; linarith
          simpa only [q, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2_le_q
        have hu2 : ‖lpNormGrad p z‖ ≤ Real.sqrt d := by
          have h := norm_le_sqrt_card_mul_lpNorm hq2 hq_top (lpNormGrad p z)
          change ‖lpNormGrad p z‖ ≤ Real.sqrt d * lpNorm q (lpNormGrad p z) at h
          rwa [hq_norm, mul_one] at h
        exact (mul_le_mul hu2 hz2 (norm_nonneg z) (Real.sqrt_nonneg d)).trans_eq (mul_one _)
      · have hp2_le : 2 ≤ p := hp2.le
        have hp_real_gt : 2 < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).mpr hp2
        have hq_gt_one : 1 < p.toReal / (p.toReal - 1) := (one_lt_div hqm1).mpr (by linarith)
        have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hq_gt_one.le
        have hq_le2 : q ≤ 2 := by
          have hq_real_le : p.toReal / (p.toReal - 1) ≤ 2 := by rw [div_le_iff₀ hqm1]; linarith
          simpa only [q, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq_real_le
        have hu2 : ‖lpNormGrad p z‖ ≤ 1 := by
          calc ‖lpNormGrad p z‖ = lpNorm 2 (lpNormGrad p z) := (lpNorm_two_eq_norm _).symm
            _ ≤ lpNorm q (lpNormGrad p z) := lpNorm_antitone hq1 hq_le2 _
            _ = 1 := hq_norm
        have hz2 : ‖z‖ ≤ Real.sqrt d := by
          simpa only [hz, mul_one] using norm_le_sqrt_card_mul_lpNorm hp2_le hp_top z
        exact (mul_le_mul hu2 hz2 (norm_nonneg z) zero_le_one).trans_eq (one_mul _)
  obtain ⟨hinner, hprod⟩ := h_inner_and_prod
  have hprod_pos : 0 < ‖u‖ * ‖z‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖u‖ = 0 ∨ ‖z‖ = 0 := mul_eq_zero.mp (le_antisymm hle (by positivity))
    rcases h0 with hu0 | hz0
    · rw [norm_eq_zero.mp hu0, inner_zero_left] at hinner; norm_num at hinner
    · rw [norm_eq_zero.mp hz0, inner_zero_right] at hinner; norm_num at hinner
  have hcos : Real.sqrt (1 / (d : ℝ)) ≤ Real.cos (InnerProductGeometry.angle u z) := by
    rw [InnerProductGeometry.cos_angle, hinner, Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact one_div_le_one_div_of_le hprod_pos hprod
  have hangle_le : InnerProductGeometry.angle u z ≤ Real.pi / 2 := by
    rw [InnerProductGeometry.angle, Real.arccos_le_pi_div_two, hinner]
    exact div_nonneg zero_le_one hprod_pos.le
  have hsin := Real.sin_le (by linarith : 0 ≤ Real.pi / 2 - InnerProductGeometry.angle u z)
  rw [Real.sin_pi_div_two_sub] at hsin
  linarith

/-- For `1 ≤ p`, every point `z ∈ limitHalfspace p x v` satisfies
`InnerProductGeometry.angle (z - x) v ≤ Real.pi - Real.sqrt (1 / d)`. -/
theorem angle_le_of_mem_limitHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ limitHalfspace p x v) :
    InnerProductGeometry.angle (z - x) v ≤ Real.pi - Real.sqrt (1 / (d : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [InnerProductGeometry.angle_le_pi]
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hsqrt_le : Real.sqrt (1 / (d : ℝ)) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hd)).mpr (by exact_mod_cast hd)
    calc Real.sqrt (1 / (d : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
      _ ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  by_cases hzx : z = x
  · rw [hzx, sub_self, InnerProductGeometry.angle_zero_left]; linarith
  have hnorm_pos : 0 < lpNorm p (z - x) := (lpNorm_pos_iff hp).mpr (sub_ne_zero.mpr hzx)
  let δ : ℝ := (lpNorm p (z - x))⁻¹
  have hδ : 0 < δ := inv_pos.mpr hnorm_pos
  let z' : EuclideanSpace ℝ (Fin d) := x + δ • (z - x)
  have hz'_mem : z' ∈ limitHalfspace p x v := (mem_limitHalfspace_add_smul_iff hp hδ).mpr hz
  have hz'_norm : lpNorm p (z' - x) = 1 := by
    rw [show z' - x = δ • (z - x) by simp [z'], lpNorm_smul hp, abs_of_pos hδ]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  obtain ⟨u, hu, huv⟩ := (mem_limitHalfspace_iff_exists_mem_lpNormSubdiff hp).mp hz'_mem
  have hang1 :
      InnerProductGeometry.angle (z - x) u ≤ Real.pi / 2 - Real.sqrt (1 / (d : ℝ)) := by
    rw [InnerProductGeometry.angle_comm,
      ← InnerProductGeometry.angle_smul_right_of_pos u (z - x) hδ,
      show δ • (z - x) = z' - x by simp [z']]
    exact angle_le_of_mem_lpNormSubdiff hp hz'_norm hu
  have hang2 : InnerProductGeometry.angle u v ≤ Real.pi / 2 := by
    rw [InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
    exact div_nonneg huv (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  exact (InnerProductGeometry.angle_le_angle_add_angle (z - x) u v).trans (by linarith)

/-- For `1 ≤ p`, any point `z` with
`InnerProductGeometry.angle (z - x) v ≤ Real.sqrt (1 / d)` belongs to `limitHalfspace p x v`. -/
theorem mem_limitHalfspace_of_angle_le {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)}
    (hangle : InnerProductGeometry.angle (z - x) v ≤ Real.sqrt (1 / (d : ℝ))) :
    z ∈ limitHalfspace p x v := by
  by_cases hzx : z = x
  · rw [hzx]; exact self_mem_limitHalfspace p x v
  by_cases hv : v = 0
  · subst hv; rw [mem_limitHalfspace_iff]; intro eps _; simp
  have hnorm_pos : 0 < lpNorm p (z - x) := (lpNorm_pos_iff hp).mpr (sub_ne_zero.mpr hzx)
  let δ : ℝ := (lpNorm p (z - x))⁻¹
  have hδ : 0 < δ := inv_pos.mpr hnorm_pos
  let z' : EuclideanSpace ℝ (Fin d) := x + δ • (z - x)
  have hz'_norm : lpNorm p (z' - x) = 1 := by
    rw [show z' - x = δ • (z - x) by simp [z'], lpNorm_smul hp, abs_of_pos hδ]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  obtain ⟨u, hu⟩ := lpNormSubdiff_nonempty hp (z' - x)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 := inner_self_eq_lpNorm_of_mem_lpNormSubdiff hp hu
    rw [hu0, inner_zero_left, hz'_norm] at h1; norm_num at h1
  have hang1 : InnerProductGeometry.angle u (z' - x) ≤ Real.pi / 2 - Real.sqrt (1 / (d : ℝ)) :=
    angle_le_of_mem_lpNormSubdiff hp hz'_norm hu
  have hang2 : InnerProductGeometry.angle (z' - x) v ≤ Real.sqrt (1 / (d : ℝ)) := by
    rwa [show z' - x = δ • (z - x) by simp [z'],
      InnerProductGeometry.angle_smul_left_of_pos _ _ hδ]
  have hang_uv : InnerProductGeometry.angle u v ≤ Real.pi / 2 :=
    (InnerProductGeometry.angle_le_angle_add_angle u (z' - x) v).trans (by linarith)
  have huv_nonneg : 0 ≤ ⟪u, v⟫_ℝ := by
    rw [InnerProductGeometry.angle, Real.arccos_le_pi_div_two] at hang_uv
    have hprod_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hv)
    exact (div_nonneg_iff.mp hang_uv).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr hprod_pos))
  exact (mem_limitHalfspace_add_smul_iff hp hδ).mp
    ((mem_limitHalfspace_iff_exists_mem_lpNormSubdiff hp).mpr ⟨u, hu, huv_nonneg⟩)

/-- Strict angle bound: if `2 * d < ‖x‖` and `z ∈ unitCube d`, then
`InnerProductGeometry.angle (z - x) (-x) < Real.sqrt (1 / d)`. -/
theorem angle_sub_neg_lt_of_mem_unitCube {d : ℕ} {x z : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * (d : ℝ) < ‖x‖) (hz : z ∈ unitCube d) :
    InnerProductGeometry.angle (z - x) (-x) < Real.sqrt (1 / (d : ℝ)) := by
  have hd : 0 < d := by
    by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0; simp [Subsingleton.elim x 0] at hx
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx_pos : 0 < ‖x‖ := by linarith [show (0 : ℝ) ≤ 2 * d by positivity]
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hz_norm : ‖z‖ ≤ Real.sqrt d := by
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, (z i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hzi := mem_unitCube_iff.mp hz i; nlinarith [hzi.1, hzi.2]
      _ = d := by simp
  have hsqrt_le_d : Real.sqrt d ≤ (d : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hd_pos.le, by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]⟩
  have hzx_ne : z - x ≠ 0 := fun h0 ↦ by
    have hzx : z = x := sub_eq_zero.mp h0; subst hzx; linarith
  have hinner_pos : 0 < ⟪z - x, -x⟫_ℝ := by
    rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪z, x⟫_ℝ ≤ ‖z‖ * ‖x‖ := real_inner_le_norm z x
    nlinarith
  have hang_nonneg : 0 ≤ InnerProductGeometry.angle (z - x) (-x) :=
    InnerProductGeometry.angle_nonneg _ _
  have hang_lt_pi2 : InnerProductGeometry.angle (z - x) (-x) < Real.pi / 2 := by
    rw [InnerProductGeometry.angle, Real.arccos_lt_pi_div_two]
    exact div_pos hinner_pos
      (mul_pos (norm_pos_iff.mpr hzx_ne) (norm_pos_iff.mpr (neg_ne_zero.mpr hx0)))
  have hsin_eq : Real.sin (InnerProductGeometry.angle (z - x) (-x)) ≤ ‖z‖ / ‖x‖ := by
    have hadd : (z - x) + (-z) = -x := by abel
    have hsin := InnerProductGeometry.sin_angle_add hzx_ne (by rw [hadd]; exact neg_ne_zero.mpr hx0)
    rw [hadd, norm_neg] at hsin
    rw [hsin]
    have hsqrt_le : √(⟪z - x, z - x⟫_ℝ * ⟪-z, -z⟫_ℝ - ⟪z - x, -z⟫_ℝ * ⟪z - x, -z⟫_ℝ) ≤
        ‖z - x‖ * ‖z‖ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
      rw [real_inner_self_eq_norm_sq, inner_neg_neg, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ⟪z - x, -z⟫_ℝ]
    have hden_pos : 0 < ‖z - x‖ * ‖x‖ := mul_pos (norm_pos_iff.mpr hzx_ne) hx_pos
    calc √(⟪z - x, z - x⟫_ℝ * ⟪-z, -z⟫_ℝ - ⟪z - x, -z⟫_ℝ * ⟪z - x, -z⟫_ℝ) / (‖z - x‖ * ‖x‖)
        ≤ (‖z - x‖ * ‖z‖) / (‖z - x‖ * ‖x‖) := div_le_div_of_nonneg_right hsqrt_le hden_pos.le
      _ = ‖z‖ / ‖x‖ := mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hzx_ne)
  have hsin_lt : Real.sin (InnerProductGeometry.angle (z - x) (-x)) < 1 / (2 * Real.sqrt d) := by
    have hdiv_lt : ‖z‖ / ‖x‖ < Real.sqrt d / (2 * d) := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
      · rw [← hz0, zero_div]; positivity
      · calc ‖z‖ / ‖x‖ ≤ Real.sqrt d / ‖x‖ := div_le_div_of_nonneg_right hz_norm hx_pos.le
          _ < Real.sqrt d / (2 * d) :=
              div_lt_div_of_pos_left (Real.sqrt_pos.mpr hd_pos) (by positivity) hx
    have hsimp : Real.sqrt d / (2 * (d : ℝ)) = 1 / (2 * Real.sqrt d) := by
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      field_simp [Real.sqrt_ne_zero'.mpr hd_pos]; nlinarith
    exact hsin_eq.trans_lt (hdiv_lt.trans_eq hsimp)
  have hjordan := Real.mul_le_sin hang_nonneg hang_lt_pi2.le
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hsqrt_inv : Real.sqrt (1 / (d : ℝ)) = 1 / Real.sqrt d := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  calc InnerProductGeometry.angle (z - x) (-x)
      = (Real.pi / 2) * (2 / Real.pi * InnerProductGeometry.angle (z - x) (-x)) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * Real.sin (InnerProductGeometry.angle (z - x) (-x)) :=
        mul_le_mul_of_nonneg_left hjordan (by positivity)
    _ < (Real.pi / 2) * (1 / (2 * Real.sqrt d)) :=
        mul_lt_mul_of_pos_left hsin_lt Real.pi_div_two_pos
    _ = (Real.pi / 4) * Real.sqrt (1 / (d : ℝ)) := by rw [hsqrt_inv]; ring
    _ < 1 * Real.sqrt (1 / (d : ℝ)) :=
        mul_lt_mul_of_pos_right hpi4 (Real.sqrt_pos.mpr (by positivity))
    _ = Real.sqrt (1 / (d : ℝ)) := one_mul _

/-- For `1 ≤ p` and `2 * d < ‖x‖`, the unit cube `[0, 1]^d` is contained in
`limitHalfspace p x (-x)`. -/
theorem unitCube_subset_limitHalfspace_neg {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * (d : ℝ) < ‖x‖) :
    unitCube d ⊆ limitHalfspace p x (-x) := fun _ hz ↦
  mem_limitHalfspace_of_angle_le hp (angle_sub_neg_lt_of_mem_unitCube hx hz).le

/-- Exclusion counterpart to unit-cube containment in negative radial halfspaces: for `1 ≤ p` and
`2 * d < ‖x‖`, no point `z ∈ unitCube d` lies in `limitHalfspace p x x`. -/
theorem notMem_limitHalfspace_of_mem_unitCube_of_two_mul_lt_norm {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} (hx : 2 * (d : ℝ) < ‖x‖) (hz : z ∈ unitCube d) :
    z ∉ limitHalfspace p x x := by
  intro hz_mem
  have h1 := angle_le_of_mem_limitHalfspace hp hz_mem
  have h2 := angle_sub_neg_lt_of_mem_unitCube hx hz
  rw [← neg_neg x, InnerProductGeometry.angle_neg_right, neg_neg] at h1
  linarith

end AngleAndCube

end Papers.arxiv_2503_16089
