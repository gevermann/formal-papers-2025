module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang,
   Chenfanfu Jiang, "VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection",
   arXiv:2512.12984 (v2), https://arxiv.org/abs/2512.12984. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2512_12984.LossFormulations
public import Papers.arxiv_2512_12984.SphereRefinement
public import Papers.arxiv_2512_12984.VolumetricMeshing
public import Papers.arxiv_2512_12984.VoronoiSurface

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

/-!
# VoroLight Implicit Shape Level-Set Fields and End-to-End Pipeline Witnesses

Formalization of the analytic implicit shape benchmarks (*Implicit Shape Level-Set Field*) of
*VoroLight* on `EuclideanSpace ℝ (Fin 3)`, together with a joint non-degenerate end-to-end witness
connecting Stage I (`VoronoiSurface`), Stage II (`SphereRefinement`), and Stage III
(`VolumetricMeshing` and `LossFormulations`):

- **Taubin heart implicit field (`sec/4_experiments.tex`)**:
  $F(x, y, z) = (x^2 + \frac{9}{4} y^2 + z^2 - 1)^3 - x^2 z^3 - \frac{9}{80} y^2 z^3$,
  with $C^\infty$ smoothness (`contDiff_taubinHeart`), bilateral coordinate reflection symmetries
  (`taubinHeart_neg_x`, `taubinHeart_neg_y`), interior negativity at the origin
  (`taubinHeart_origin`), exact zero-level poles (`taubinHeart_z_poles`, `taubinHeart_x_poles`,
  `taubinHeart_y_poles`), and coercivity/compactness of both the sublevel domain $\{F \le 0\}$ and
  zero level-set surface $\{F = 0\}$ inside $\overline{B}(0, \sqrt{6})$
  (`norm_sq_le_of_taubinHeart_nonpos`, `isCompact_taubinHeart_sublevel`,
  `isCompact_taubinHeart_zeroSet`).
- **Cube–sphere cavity SDF (`sec/4_experiments.tex`)**:
  $F(x, y, z) = \max(F_{\mathrm{cube}}(x, y, z), -F_{\mathrm{sphere}}(x, y, z))$ with
  $F_{\mathrm{cube}}(x, y, z) = \|(|x|, |y|, |z|)\|_\infty - a$ and
  $F_{\mathrm{sphere}}(x, y, z) = \sqrt{x^2 + y^2 + z^2} - r$, exact interior/sublevel CSG
  characterizations (`cubeSphereCavitySDF_lt_zero_iff`, `cubeSphereCavitySDF_le_zero_iff`), global
  $1$-Lipschitz continuity (`lipschitzWith_cubeSphereCavitySDF`), nonemptiness/emptiness phase
  thresholds (`nonempty_cubeSphereCavity_interior`, `empty_cubeSphereCavity_interior`), and
  sublevel compactness (`isCompact_cubeSphereCavity_sublevel`).
- **Joint non-degenerate 3D pipeline witness (`vorolight_joint_pipeline_witness`)**:
  explicit non-degenerate regular tetrahedral surface mesh in $\mathbb{R}^3$ (`4` affinely
  independent vertices, `4` triangular faces, positive face offsets $\delta_f = \sqrt{3} / 6$,
  unit face normals) simultaneously realizing nonsingular Stage I Voronoi vertex recovery, exact
  zero Stage II sphere loss (`sphereLoss = 0`) with Delaunay face-intersection pairs and convex-hull
  Voronoi face reconstruction, and interface-safe Stage III deep interior generator insertion
  preserving the Stage II separating Voronoi surface identically with zero CVT energy.

## Main declarations

- `Papers.arxiv_2512_12984.taubinHeart`,
  `Papers.arxiv_2512_12984.contDiff_taubinHeart`,
  `Papers.arxiv_2512_12984.taubinHeart_neg_x`,
  `Papers.arxiv_2512_12984.taubinHeart_neg_y`,
  `Papers.arxiv_2512_12984.taubinHeart_origin`,
  `Papers.arxiv_2512_12984.taubinHeart_z_poles`,
  `Papers.arxiv_2512_12984.norm_sq_le_of_taubinHeart_nonpos`,
  `Papers.arxiv_2512_12984.isCompact_taubinHeart_sublevel`,
  `Papers.arxiv_2512_12984.isCompact_taubinHeart_zeroSet`
- `Papers.arxiv_2512_12984.cubeSDF`,
  `Papers.arxiv_2512_12984.sphereSDF`,
  `Papers.arxiv_2512_12984.cubeSphereCavitySDF`,
  `Papers.arxiv_2512_12984.cubeSDF_eq_piLp_top_norm`,
  `Papers.arxiv_2512_12984.sphereSDF_eq_sqrt`,
  `Papers.arxiv_2512_12984.cubeSphereCavitySDF_lt_zero_iff`,
  `Papers.arxiv_2512_12984.cubeSphereCavitySDF_le_zero_iff`,
  `Papers.arxiv_2512_12984.lipschitzWith_cubeSphereCavitySDF`,
  `Papers.arxiv_2512_12984.nonempty_cubeSphereCavity_interior`,
  `Papers.arxiv_2512_12984.empty_cubeSphereCavity_interior`,
  `Papers.arxiv_2512_12984.isCompact_cubeSphereCavity_sublevel`
- `Papers.arxiv_2512_12984.tetVertex`,
  `Papers.arxiv_2512_12984.tetFaceSphereMesh`,
  `Papers.arxiv_2512_12984.vorolight_joint_pipeline_witness`

## Source correspondence

- `sec/4_experiments.tex` (`\label{sec:experiments}`,
  *Implicit Shape Level-Set Field*)
- `sec/3_method.tex`
-/

@[expose] public section

open scoped Affine EuclideanSpace Real RealInnerProductSpace
open EuclideanGeometry PaperLib

namespace Papers.arxiv_2512_12984

/-! ### Private Helpers -/

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl

private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma toLp_ofLp_apply (v : Fin 3 → ℝ) (j : Fin 3) :
    (WithLp.toLp 2 v).ofLp j = v j := rfl

/-! ### 1. Taubin Heart Implicit Level-Set Field -/

/-- The Taubin heart implicit surface polynomial
$F(x, y, z) = (x^2 + \frac{9}{4} y^2 + z^2 - 1)^3 - x^2 z^3 - \frac{9}{80} y^2 z^3$
evaluated on `p : EuclideanSpace ℝ (Fin 3)` (`x = p 0`, `y = p 1`, `z = p 2`). -/
noncomputable def taubinHeart (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 ^ 2 + (9 / 4 : ℝ) * p 1 ^ 2 + p 2 ^ 2 - 1) ^ 3 -
    p 0 ^ 2 * p 2 ^ 3 - (9 / 80 : ℝ) * p 1 ^ 2 * p 2 ^ 3

/-- Definitional unfolding of `taubinHeart`. -/
lemma taubinHeart_def (p : EuclideanSpace ℝ (Fin 3)) :
    taubinHeart p =
      (p 0 ^ 2 + (9 / 4 : ℝ) * p 1 ^ 2 + p 2 ^ 2 - 1) ^ 3 -
        p 0 ^ 2 * p 2 ^ 3 - (9 / 80 : ℝ) * p 1 ^ 2 * p 2 ^ 3 :=
  rfl

/-- Coordinate evaluation of `taubinHeart`. -/
@[simp, grind =]
lemma taubinHeart_apply (x y z : ℝ) :
    taubinHeart (WithLp.toLp 2 ![x, y, z]) =
      (x ^ 2 + (9 / 4 : ℝ) * y ^ 2 + z ^ 2 - 1) ^ 3 -
        x ^ 2 * z ^ 3 - (9 / 80 : ℝ) * y ^ 2 * z ^ 3 := by
  rw [taubinHeart_def]
  simp only [vec3_zero, vec3_one, vec3_two]

/-- The Taubin heart implicit function `taubinHeart` is $C^\infty$-smooth on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_taubinHeart : ContDiff ℝ ⊤ taubinHeart := by
  have hproj : ∀ j : Fin 3, ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff
  have hx := hproj 0
  have hy := hproj 1
  have hz := hproj 2
  have hq : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦
      p 0 ^ 2 + (9 / 4 : ℝ) * p 1 ^ 2 + p 2 ^ 2 - 1) :=
    (((hx.pow 2).add (contDiff_const.mul (hy.pow 2))).add (hz.pow 2)).sub contDiff_const
  have ht1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 ^ 2 * p 2 ^ 3) :=
    (hx.pow 2).mul (hz.pow 3)
  have ht2 : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (9 / 80 : ℝ) * p 1 ^ 2 * p 2 ^ 3) :=
    (contDiff_const.mul (hy.pow 2)).mul (hz.pow 3)
  exact ((hq.pow 3).sub ht1).sub ht2

/-- Reflection symmetry of `taubinHeart` across the $yz$-plane ($x \mapsto -x$). -/
theorem taubinHeart_neg_x (x y z : ℝ) :
    taubinHeart (WithLp.toLp 2 ![-x, y, z]) = taubinHeart (WithLp.toLp 2 ![x, y, z]) := by
  rw [taubinHeart_apply, taubinHeart_apply]
  ring

/-- Reflection symmetry of `taubinHeart` across the $xz$-plane ($y \mapsto -y$). -/
theorem taubinHeart_neg_y (x y z : ℝ) :
    taubinHeart (WithLp.toLp 2 ![x, -y, z]) = taubinHeart (WithLp.toLp 2 ![x, y, z]) := by
  rw [taubinHeart_apply, taubinHeart_apply]
  ring

/-- Strict interior sign of `taubinHeart` at the origin: $F(0, 0, 0) = -1 < 0$. -/
@[simp]
theorem taubinHeart_origin : taubinHeart (0 : EuclideanSpace ℝ (Fin 3)) = -1 := by
  rw [taubinHeart_def]
  simp only [PiLp.zero_apply]
  norm_num

/-- The vertical poles `(0, 0, 1)` and `(0, 0, -1)` lie on the zero level set of `taubinHeart`. -/
theorem taubinHeart_z_poles :
    taubinHeart (WithLp.toLp 2 ![0, 0, 1]) = 0 ∧
      taubinHeart (WithLp.toLp 2 ![0, 0, -1]) = 0 := by
  rw [taubinHeart_apply, taubinHeart_apply]
  norm_num

/-- The horizontal $x$-poles `(1, 0, 0)` and `(-1, 0, 0)` lie on the zero level set of
`taubinHeart`. -/
theorem taubinHeart_x_poles :
    taubinHeart (WithLp.toLp 2 ![1, 0, 0]) = 0 ∧
      taubinHeart (WithLp.toLp 2 ![-1, 0, 0]) = 0 := by
  rw [taubinHeart_apply, taubinHeart_apply]
  norm_num

/-- The horizontal $y$-poles `(0, 2/3, 0)` and `(0, -2/3, 0)` lie on the zero level set of
`taubinHeart`. -/
theorem taubinHeart_y_poles :
    taubinHeart (WithLp.toLp 2 ![0, (2 / 3 : ℝ), 0]) = 0 ∧
      taubinHeart (WithLp.toLp 2 ![0, -(2 / 3 : ℝ), 0]) = 0 := by
  rw [taubinHeart_apply, taubinHeart_apply]
  norm_num

/-- Coercivity bound for the Taubin heart: every point `p` with `taubinHeart p ≤ 0` satisfies
`‖p‖ ^ 2 ≤ 6` (and hence `‖p‖ ≤ √6`). -/
theorem norm_sq_le_of_taubinHeart_nonpos {p : EuclideanSpace ℝ (Fin 3)}
    (hp : taubinHeart p ≤ 0) : ‖p‖ ^ 2 ≤ 6 := by
  set x : ℝ := p 0
  set y : ℝ := p 1
  set z : ℝ := p 2
  set Q : ℝ := x ^ 2 + (9 / 4 : ℝ) * y ^ 2 + z ^ 2
  have hQ_nonneg : 0 ≤ Q := by positivity
  have hle_Q : ‖p‖ ^ 2 ≤ Q := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hy : y ^ 2 ≤ (9 / 4 : ℝ) * y ^ 2 := by nlinarith [sq_nonneg y]
    change x ^ 2 + y ^ 2 + z ^ 2 ≤ x ^ 2 + (9 / 4 : ℝ) * y ^ 2 + z ^ 2
    linarith
  suffices hQ6 : Q ≤ 6 from hle_Q.trans hQ6
  by_contra! hQ_gt
  set t : ℝ := Q - 6
  have ht_pos : 0 < t := sub_pos.mpr hQ_gt
  have hQm1_gt : 5 < Q - 1 := by linarith
  have hQm1_pos : 0 < Q - 1 := by linarith
  have hcube_pos : 0 < (Q - 1) ^ 3 := pow_pos hQm1_pos 3
  have hp' : (Q - 1) ^ 3 ≤ (x ^ 2 + (9 / 80 : ℝ) * y ^ 2) * z ^ 3 := by
    rw [taubinHeart_def] at hp
    change (Q - 1) ^ 3 - x ^ 2 * z ^ 3 - (9 / 80 : ℝ) * y ^ 2 * z ^ 3 ≤ 0 at hp
    linarith
  have hxy_nonneg : 0 ≤ x ^ 2 + (9 / 80 : ℝ) * y ^ 2 := by positivity
  have hz_pos : 0 < z := by
    by_contra! hz_le
    have hz3_le : z ^ 3 ≤ 0 := by nlinarith [sq_nonneg z]
    have hprod_le : (x ^ 2 + (9 / 80 : ℝ) * y ^ 2) * z ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxy_nonneg hz3_le
    linarith
  have hz3_pos : 0 < z ^ 3 := pow_pos hz_pos 3
  have hxy_le_Q : x ^ 2 + (9 / 80 : ℝ) * y ^ 2 ≤ Q := by
    have hy : (9 / 80 : ℝ) * y ^ 2 ≤ (9 / 4 : ℝ) * y ^ 2 := by nlinarith [sq_nonneg y]
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    change x ^ 2 + (9 / 80 : ℝ) * y ^ 2 ≤ x ^ 2 + (9 / 4 : ℝ) * y ^ 2 + z ^ 2
    linarith
  have hcube_le_Qz3 : (Q - 1) ^ 3 ≤ Q * z ^ 3 :=
    hp'.trans (mul_le_mul_of_nonneg_right hxy_le_Q hz3_pos.le)
  have hsq_le : ((Q - 1) ^ 3) ^ 2 ≤ (Q * z ^ 3) ^ 2 :=
    pow_le_pow_left₀ hcube_pos.le hcube_le_Qz3 2
  have hz2_le_Q : z ^ 2 ≤ Q := by
    have hxy : 0 ≤ x ^ 2 + (9 / 4 : ℝ) * y ^ 2 := by positivity
    change z ^ 2 ≤ x ^ 2 + (9 / 4 : ℝ) * y ^ 2 + z ^ 2
    linarith
  have hz6_le_Q3 : (z ^ 2) ^ 3 ≤ Q ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg z) hz2_le_Q 3
  have hpow6_le_pow5 : (Q - 1) ^ 6 ≤ Q ^ 5 := by
    have h1 : (Q - 1) ^ 6 = ((Q - 1) ^ 3) ^ 2 := by ring
    have h2 : (Q * z ^ 3) ^ 2 = Q ^ 2 * (z ^ 2) ^ 3 := by ring
    have h3 : Q ^ 2 * (z ^ 2) ^ 3 ≤ Q ^ 2 * Q ^ 3 :=
      mul_le_mul_of_nonneg_left hz6_le_Q3 (sq_nonneg Q)
    have h4 : Q ^ 2 * Q ^ 3 = Q ^ 5 := by ring
    linarith
  have hdiff : (t + 5) ^ 6 - (t + 6) ^ 5 =
      t ^ 6 + 29 * t ^ 5 + 345 * t ^ 4 + 2140 * t ^ 3 +
        7215 * t ^ 2 + 12270 * t + 7849 := by
    ring
  have hdiff_pos : 0 < (t + 5) ^ 6 - (t + 6) ^ 5 := by
    rw [hdiff]
    positivity
  have hQ_eq : Q = t + 6 := by dsimp [t]; ring
  have hQm1_eq : Q - 1 = t + 5 := by dsimp [t]; ring
  rw [hQm1_eq, hQ_eq] at hpow6_le_pow5
  linarith

/-- The sublevel region $\{p \in \mathbb{R}^3 \mid F(p) \le 0\}$ bounded by the Taubin heart
surface is contained in the closed ball $\overline{B}(0, \sqrt{6})$. -/
theorem taubinHeart_sublevel_subset_closedBall :
    {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p ≤ 0} ⊆ Metric.closedBall 0 (Real.sqrt 6) := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (norm_sq_le_of_taubinHeart_nonpos hp)

/-- The sublevel solid $\{p \in \mathbb{R}^3 \mid F(p) \le 0\}$ of the Taubin heart is compact
and nonempty in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_taubinHeart_sublevel :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p ≤ 0} ∧
      {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p ≤ 0}.Nonempty := by
  refine ⟨?_, ⟨0, by simp⟩⟩
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p ≤ 0} :=
    isClosed_le contDiff_taubinHeart.continuous continuous_const
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 6)).of_isClosed_subset
    hclosed taubinHeart_sublevel_subset_closedBall

/-- The Taubin heart zero-level surface $\{p \in \mathbb{R}^3 \mid F(p) = 0\}$ is compact and
nonempty in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_taubinHeart_zeroSet :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p = 0} ∧
      {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p = 0}.Nonempty := by
  refine ⟨?_, ⟨WithLp.toLp 2 ![0, 0, 1], taubinHeart_z_poles.1⟩⟩
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p = 0} :=
    isClosed_eq contDiff_taubinHeart.continuous continuous_const
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | taubinHeart p = 0} ⊆
      Metric.closedBall 0 (Real.sqrt 6) :=
    fun _ hp ↦ taubinHeart_sublevel_subset_closedBall (le_of_eq hp)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 6)).of_isClosed_subset
    hclosed hsub

/-! ### 2. Cube–Sphere Cavity Signed Distance Field -/

/-- Axis-aligned cube signed distance field
$F_{\mathrm{cube}}(x, y, z) = \|(|x|, |y|, |z|)\|_\infty - a$. -/
noncomputable def cubeSDF (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (max |p 0| |p 1|) |p 2| - a

/-- Definitional unfolding of `cubeSDF`. -/
lemma cubeSDF_def (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSDF a p = max (max |p 0| |p 1|) |p 2| - a :=
  rfl

/-- Agreement of the $\ell_\infty$ term in `cubeSDF` with the `PiLp ⊤` norm of
`(|p 0|, |p 1|, |p 2|)`. -/
theorem cubeSDF_eq_piLp_top_norm (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSDF a p =
      ‖(WithLp.toLp ⊤ ![|p 0|, |p 1|, |p 2|] : PiLp ⊤ (fun _ : Fin 3 ↦ ℝ))‖ - a := by
  rw [cubeSDF_def, PiLp.norm_eq_ciSup]
  have hsup : (⨆ i : Fin 3, ‖(![|p 0|, |p 1|, |p 2|] : Fin 3 → ℝ) i‖) =
      max (max |p 0| |p 1|) |p 2| := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
    · intro i
      fin_cases i <;> simp [Real.norm_eq_abs]
    · intro w hw
      rcases lt_max_iff.mp hw with hw01 | hw2
      · rcases lt_max_iff.mp hw01 with hw0 | hw1
        · exact ⟨0, by simpa [Real.norm_eq_abs] using hw0⟩
        · exact ⟨1, by simpa [Real.norm_eq_abs] using hw1⟩
      · exact ⟨2, by simpa [Real.norm_eq_abs] using hw2⟩
  rw [hsup]

/-- Sphere signed distance field $F_{\mathrm{sphere}}(x, y, z) = \sqrt{x^2 + y^2 + z^2} - r$. -/
noncomputable def sphereSDF (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p‖ - r

/-- Definitional unfolding of `sphereSDF`. -/
lemma sphereSDF_def (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphereSDF r p = ‖p‖ - r :=
  rfl

/-- Explicit coordinate radical formula $F_{\mathrm{sphere}}(x, y, z) = \sqrt{x^2 + y^2 + z^2} - r$
on `EuclideanSpace ℝ (Fin 3)`. -/
theorem sphereSDF_eq_sqrt (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphereSDF r p = Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - r := by
  rw [sphereSDF_def, norm_eq_sqrt_real_inner, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, ← sq, add_assoc]

/-- CSG difference signed distance field
$F(x, y, z) = \max(F_{\mathrm{cube}}(x, y, z), -F_{\mathrm{sphere}}(x, y, z))$
for a cube of half-side $a$ with a spherical cavity of radius $r$. -/
noncomputable def cubeSphereCavitySDF (a r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (cubeSDF a p) (-sphereSDF r p)

/-- Definitional unfolding of `cubeSphereCavitySDF`. -/
lemma cubeSphereCavitySDF_def (a r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSphereCavitySDF a r p = max (cubeSDF a p) (-sphereSDF r p) :=
  rfl

/-- Strict interior characterization of `cubeSDF`: `cubeSDF a p < 0` iff `|p j| < a` for all
`j : Fin 3`. -/
@[simp, grind =]
theorem cubeSDF_lt_zero_iff (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSDF a p < 0 ↔ ∀ j : Fin 3, |p j| < a := by
  rw [cubeSDF_def, sub_neg, max_lt_iff, max_lt_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

/-- Closed sublevel characterization of `cubeSDF`: `cubeSDF a p ≤ 0` iff `|p j| ≤ a` for all
`j : Fin 3`. -/
@[simp, grind =]
theorem cubeSDF_le_zero_iff (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSDF a p ≤ 0 ↔ ∀ j : Fin 3, |p j| ≤ a := by
  rw [cubeSDF_def, sub_nonpos, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

/-- Strict interior characterization of `sphereSDF`: `sphereSDF r p < 0` iff
`p ∈ Metric.ball 0 r`. -/
@[simp, grind =]
theorem sphereSDF_lt_zero_iff (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphereSDF r p < 0 ↔ p ∈ Metric.ball 0 r := by
  rw [sphereSDF_def, sub_neg, Metric.mem_ball, dist_zero_right]

/-- Closed sublevel characterization of `sphereSDF`: `sphereSDF r p ≤ 0` iff
`p ∈ Metric.closedBall 0 r`. -/
@[simp, grind =]
theorem sphereSDF_le_zero_iff (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sphereSDF r p ≤ 0 ↔ p ∈ Metric.closedBall 0 r := by
  rw [sphereSDF_def, sub_nonpos, Metric.mem_closedBall, dist_zero_right]

/-- Strict CSG interior characterization of `cubeSphereCavitySDF`: `cubeSphereCavitySDF a r p < 0`
iff `p` lies strictly inside the open cube `(-a, a)³` and strictly outside the closed ball
`Metric.closedBall 0 r`. -/
@[simp, grind =]
theorem cubeSphereCavitySDF_lt_zero_iff (a r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSphereCavitySDF a r p < 0 ↔
      (∀ j : Fin 3, |p j| < a) ∧ p ∉ Metric.closedBall 0 r := by
  rw [cubeSphereCavitySDF_def, max_lt_iff, neg_lt_zero, sphereSDF_def, sub_pos,
    Metric.mem_closedBall, dist_zero_right, not_le, cubeSDF_lt_zero_iff]

/-- Closed CSG sublevel characterization of `cubeSphereCavitySDF`: `cubeSphereCavitySDF a r p ≤ 0`
iff `p` lies in the closed cube `[-a, a]³` and outside the open ball `Metric.ball 0 r`. -/
@[simp, grind =]
theorem cubeSphereCavitySDF_le_zero_iff (a r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cubeSphereCavitySDF a r p ≤ 0 ↔
      (∀ j : Fin 3, |p j| ≤ a) ∧ p ∉ Metric.ball 0 r := by
  rw [cubeSphereCavitySDF_def, max_le_iff, neg_nonpos, sphereSDF_def, sub_nonneg,
    Metric.mem_ball, dist_zero_right, not_lt, cubeSDF_le_zero_iff]

private lemma abs_coord_sub_abs_coord_le_norm (p q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    |p j| - |q j| ≤ ‖p - q‖ := by
  have h1 : |p j| - |q j| ≤ |p j - q j| := abs_sub_abs_le_abs_sub (p j) (q j)
  have h2 : |p j - q j| ≤ ‖p - q‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) j
  exact h1.trans h2

/-- Global `1`-Lipschitz property of `cubeSDF a`. -/
theorem lipschitzWith_cubeSDF (a : ℝ) : LipschitzWith 1 (cubeSDF a) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hside : ∀ u v : EuclideanSpace ℝ (Fin 3), cubeSDF a u - cubeSDF a v ≤ dist u v := by
    intro u v
    rw [cubeSDF_def, cubeSDF_def, dist_eq_norm]
    have h0 : |u 0| ≤ max (max |v 0| |v 1|) |v 2| + ‖u - v‖ := by
      have hsub := abs_coord_sub_abs_coord_le_norm u v 0
      linarith [le_trans (le_max_left |v 0| |v 1|) (le_max_left (max |v 0| |v 1|) |v 2|)]
    have h1 : |u 1| ≤ max (max |v 0| |v 1|) |v 2| + ‖u - v‖ := by
      have hsub := abs_coord_sub_abs_coord_le_norm u v 1
      linarith [le_trans (le_max_right |v 0| |v 1|) (le_max_left (max |v 0| |v 1|) |v 2|)]
    have h2 : |u 2| ≤ max (max |v 0| |v 1|) |v 2| + ‖u - v‖ := by
      have hsub := abs_coord_sub_abs_coord_le_norm u v 2
      linarith [le_max_right (max |v 0| |v 1|) |v 2|]
    have hmax : max (max |u 0| |u 1|) |u 2| ≤ max (max |v 0| |v 1|) |v 2| + ‖u - v‖ :=
      max_le (max_le h0 h1) h2
    linarith
  exact ⟨hside p q, by rw [dist_comm]; exact hside q p⟩

/-- Global `1`-Lipschitz property of `sphereSDF r`. -/
theorem lipschitzWith_sphereSDF (r : ℝ) : LipschitzWith 1 (sphereSDF r) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, sphereSDF_def, sphereSDF_def, Real.dist_eq, dist_eq_norm]
  have hsub : ‖p‖ - r - (‖q‖ - r) = ‖p‖ - ‖q‖ := by ring
  rw [hsub]
  exact abs_norm_sub_norm_le p q

/-- Global `1`-Lipschitz property of the CSG composition `cubeSphereCavitySDF a r` on
`EuclideanSpace ℝ (Fin 3)` (exact eikonal gradient bound `|∇F| ≤ 1`). -/
theorem lipschitzWith_cubeSphereCavitySDF (a r : ℝ) :
    LipschitzWith 1 (cubeSphereCavitySDF a r) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hc := (lipschitzWith_cubeSDF a).dist_le_mul p q
  have hs := (lipschitzWith_sphereSDF r).dist_le_mul p q
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff] at hc hs
  rw [cubeSphereCavitySDF_def, cubeSphereCavitySDF_def]
  have h1c : cubeSDF a p ≤ cubeSDF a q + dist p q := by linarith [hc.1]
  have h1s : -sphereSDF r p ≤ -sphereSDF r q + dist p q := by linarith [hs.2]
  have h2c : cubeSDF a q ≤ cubeSDF a p + dist p q := by linarith [hc.2]
  have h2s : -sphereSDF r q ≤ -sphereSDF r p + dist p q := by linarith [hs.1]
  have h1 : max (cubeSDF a p) (-sphereSDF r p) ≤
      max (cubeSDF a q) (-sphereSDF r q) + dist p q :=
    max_le
      (h1c.trans (add_le_add_left (le_max_left (cubeSDF a q) (-sphereSDF r q)) (dist p q)))
      (h1s.trans (add_le_add_left (le_max_right (cubeSDF a q) (-sphereSDF r q)) (dist p q)))
  have h2 : max (cubeSDF a q) (-sphereSDF r q) ≤
      max (cubeSDF a p) (-sphereSDF r p) + dist p q :=
    max_le
      (h2c.trans (add_le_add_left (le_max_left (cubeSDF a p) (-sphereSDF r p)) (dist p q)))
      (h2s.trans (add_le_add_left (le_max_right (cubeSDF a p) (-sphereSDF r p)) (dist p q)))
  exact ⟨by linarith, by linarith⟩

/-- Nonemptiness of the strict CSG interior `{p | cubeSphereCavitySDF a r p < 0}` whenever
`0 ≤ r` and `r < a`. -/
theorem nonempty_cubeSphereCavity_interior {a r : ℝ} (hr : 0 ≤ r) (hra : r < a) :
    {p : EuclideanSpace ℝ (Fin 3) | cubeSphereCavitySDF a r p < 0}.Nonempty := by
  refine ⟨WithLp.toLp 2 ![(r + a) / 2, 0, 0], ?_⟩
  rw [Set.mem_ofPred_eq, cubeSphereCavitySDF_lt_zero_iff]
  have hpos : 0 < (r + a) / 2 := by linarith
  have ha_pos : 0 < a := by linarith
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [abs_of_pos hpos, ha_pos]
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sqrt_real_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [vec3_zero, vec3_one, vec3_two, star_trivial, ← sq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq hpos.le]
    linarith

/-- Emptiness threshold of the strict CSG interior `{p | cubeSphereCavitySDF a r p < 0}`: when
`0 ≤ a` and `√3 * a ≤ r`, the spherical cavity encloses the entire open cube `(-a, a)³`. -/
theorem empty_cubeSphereCavity_interior {a r : ℝ} (ha : 0 ≤ a) (har : Real.sqrt 3 * a ≤ r) :
    {p : EuclideanSpace ℝ (Fin 3) | cubeSphereCavitySDF a r p < 0} = ∅ := by
  ext p
  simp only [Set.mem_ofPred_eq, cubeSphereCavitySDF_lt_zero_iff, Metric.mem_closedBall,
    dist_zero_right, not_le, Set.mem_empty_iff_false, iff_false, not_and]
  intro hcube
  have hsq : ‖p‖ ^ 2 ≤ 3 * a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : p 0 ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hcube 0]
    have h1 : p 1 ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1), hcube 1]
    have h2 : p 2 ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 2), hcube 2]
    linarith
  have hnorm : ‖p‖ ≤ Real.sqrt 3 * a := by
    have hsq' : ‖p‖ ^ 2 ≤ (Real.sqrt 3 * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hsq
    nlinarith [norm_nonneg p, mul_nonneg (Real.sqrt_nonneg 3) ha]
  linarith

/-- Compactness of the closed sublevel solid `{p | cubeSphereCavitySDF a r p ≤ 0}` for all
`a r : ℝ`. -/
theorem isCompact_cubeSphereCavity_sublevel (a r : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 3) | cubeSphereCavitySDF a r p ≤ 0} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 3) | cubeSphereCavitySDF a r p ≤ 0} :=
    isClosed_le (lipschitzWith_cubeSphereCavitySDF a r).continuous continuous_const
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | cubeSphereCavitySDF a r p ≤ 0} ⊆
      Metric.closedBall 0 (Real.sqrt 3 * max a 0) := by
    intro p hp
    rw [Set.mem_ofPred_eq, cubeSphereCavitySDF_le_zero_iff] at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    set M : ℝ := max a 0
    have hM_nonneg : 0 ≤ M := le_max_right a 0
    have hsq : ‖p‖ ^ 2 ≤ 3 * M ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : p 0 ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (p 0), (hp.1 0).trans (le_max_left a 0)]
      have h1 : p 1 ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (p 1), (hp.1 1).trans (le_max_left a 0)]
      have h2 : p 2 ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (p 2), (hp.1 2).trans (le_max_left a 0)]
      linarith
    have hsq' : ‖p‖ ^ 2 ≤ (Real.sqrt 3 * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hsq
    nlinarith [norm_nonneg p, mul_nonneg (Real.sqrt_nonneg 3) hM_nonneg]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (Real.sqrt 3 * max a 0)).of_isClosed_subset hclosed hsub

/-! ### 3. Joint Non-Degenerate Intended-Domain Pipeline Witness -/

/-- Canonical regular tetrahedron vertices in `EuclideanSpace ℝ (Fin 3)` centered at the origin:
$v_0 = (1, 1, 1)$, $v_1 = (1, -1, -1)$, $v_2 = (-1, 1, -1)$, $v_3 = (-1, -1, 1)$. -/
noncomputable def tetVertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 1, 1]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, -1, -1]
  | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 1, -1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![-1, -1, 1]

private lemma tetVertex_zero : tetVertex 0 = WithLp.toLp 2 ![1, 1, 1] := rfl
private lemma tetVertex_one : tetVertex 1 = WithLp.toLp 2 ![1, -1, -1] := rfl
private lemma tetVertex_two : tetVertex 2 = WithLp.toLp 2 ![-1, 1, -1] := rfl
private lemma tetVertex_three : tetVertex 3 = WithLp.toLp 2 ![-1, -1, 1] := rfl

private lemma tetVertex_eval (i : Fin 4) (j : Fin 3) :
    tetVertex i j =
      (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma tetVertex_norm_sq (i : Fin 4) : ‖tetVertex i‖ ^ 2 = 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change tetVertex i 0 ^ 2 + tetVertex i 1 ^ 2 + tetVertex i 2 ^ 2 = 3
  simp only [tetVertex_eval]
  fin_cases i <;> norm_num

private lemma tetVertex_norm (i : Fin 4) : ‖tetVertex i‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg (tetVertex i)), tetVertex_norm_sq i]

private lemma tetVertex_inner_self (i : Fin 4) : ⟪tetVertex i, tetVertex i⟫ = 3 := by
  rw [real_inner_self_eq_norm_sq, tetVertex_norm_sq i]

private lemma tetVertex_inner_ne {i j : Fin 4} (hij : i ≠ j) :
    ⟪tetVertex i, tetVertex j⟫ = -1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  change tetVertex j 0 * tetVertex i 0 + tetVertex j 1 * tetVertex i 1 +
    tetVertex j 2 * tetVertex i 2 = -1
  simp only [tetVertex_eval]
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | norm_num

/-- The four regular tetrahedron vertices `tetVertex` are affinely independent in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem affineIndependent_tetVertex : AffineIndependent ℝ tetVertex := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ tetVertex 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    decide
  rw [huniv] at hg
  have hsum :
      (∑ x ∈ ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} : Finset {x : Fin 4 // x ≠ 0}),
        g x • (tetVertex x -ᵥ tetVertex 0)) =
      g ⟨1, by decide⟩ • (tetVertex 1 -ᵥ tetVertex 0) +
        g ⟨2, by decide⟩ • (tetVertex 2 -ᵥ tetVertex 0) +
        g ⟨3, by decide⟩ • (tetVertex 3 -ᵥ tetVertex 0) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  rw [hsum] at hg
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hg
  have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hg
  have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hg
  simp only [tetVertex_zero, tetVertex_one, tetVertex_two, tetVertex_three,
    vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul] at h0 h1 h2
  have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  have hg3 : g ⟨3, by decide⟩ = 0 := by linarith
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact False.elim (hi rfl)
  · exact hg1
  · exact hg2
  · exact hg3

/-- Closed regular tetrahedral `FaceSphereMesh` in `EuclideanSpace ℝ (Fin 3)` with `4` vertices
(`tetVertex`) and `4` triangular faces (`Finset.univ.erase f`), face centroids `-(1/3) v_f`,
unit outward normals `(1/√3) v_f`, offsets `δ_f = √3 / 6`, and vertex spheres of radius
`√(11/4)`. -/
noncomputable def tetFaceSphereMesh : FaceSphereMesh (Fin 4) (Fin 4) where
  faceVerts f := Finset.univ.erase f
  faceCentroid f := (-1 / 3 : ℝ) • tetVertex f
  faceNormal f := (1 / Real.sqrt 3 : ℝ) • tetVertex f
  faceOffset _ := Real.sqrt 3 / 6
  sphereCenter := tetVertex
  sphereRadius _ := Real.sqrt (11 / 4)

private lemma tetMesh_intersectionPoint_zero (f : Fin 4) :
    tetFaceSphereMesh.intersectionPoint f 0 = (-1 / 6 : ℝ) • tetVertex f := by
  rw [FaceSphereMesh.intersectionPoint_zero, faceIntersectionPos_def]
  change (-1 / 3 : ℝ) • tetVertex f +
    (Real.sqrt 3 / 6 : ℝ) • ((1 / Real.sqrt 3 : ℝ) • tetVertex f) = (-1 / 6 : ℝ) • tetVertex f
  have hsqrt : (Real.sqrt 3 / 6 : ℝ) * (1 / Real.sqrt 3) = 1 / 6 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  rw [smul_smul, hsqrt, ← add_smul]
  norm_num

private lemma tetMesh_intersectionPoint_one (f : Fin 4) :
    tetFaceSphereMesh.intersectionPoint f 1 = (-1 / 2 : ℝ) • tetVertex f := by
  rw [FaceSphereMesh.intersectionPoint_one, faceIntersectionNeg_def]
  change (-1 / 3 : ℝ) • tetVertex f -
    (Real.sqrt 3 / 6 : ℝ) • ((1 / Real.sqrt 3 : ℝ) • tetVertex f) = (-1 / 2 : ℝ) • tetVertex f
  have hsqrt : (Real.sqrt 3 / 6 : ℝ) * (1 / Real.sqrt 3) = 1 / 6 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  rw [smul_smul, hsqrt, ← sub_smul]
  norm_num

private lemma norm_smul_tetVertex_sub_sq (α : ℝ) (f i : Fin 4) :
    ‖α • tetVertex f - tetVertex i‖ ^ 2 =
      3 * α ^ 2 - 2 * α * ⟪tetVertex f, tetVertex i⟫ + 3 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tetVertex_norm_sq f,
    tetVertex_norm_sq i, real_inner_smul_left]
  ring

/-- Joint non-degenerate intended-domain pipeline witness for *VoroLight*: on the closed
3D regular tetrahedral surface mesh (`tetFaceSphereMesh`, `4` affinely independent vertices, `4`
triangular faces), Stages I, II, and III simultaneously satisfy:
1. **Stage I**: `AffineIndependent ℝ tetVertex`, `IsUnit (voroVertexMatrix tetVertex).det`, and
   `voroVertex3D tetVertex = 0` equidistant (`√3`) from all four surface generators;
2. **Stage II**: `0 < tetFaceSphereMesh.intersectionPairsCount` (`= 12`), positive face offsets and
   unit face normals, exact vanishing sphere loss
   `tetFaceSphereMesh.sphereLoss defaultExclusionMargin = 0`, Delaunay pair separation of all
   four symmetric intersection-point pairs, and containment of every triangular face's convex hull
   inside its shared Voronoi bisector face; and
3. **Stage III**: interface-safe insertion of deep interior generator `0` into the Stage II
   interior site set `G₁` preserving `Metric.voronoiInterface G₁ G₂` identically, keeping the
   interior Voronoi cell disjoint from every exterior generator cell in `G₂`, and achieving zero
   Stage III CVT loss `stageIIILoss defaultStageWeights ... = 0`. -/
theorem vorolight_joint_pipeline_witness :
    AffineIndependent ℝ tetVertex ∧
    IsUnit (voroVertexMatrix tetVertex).det ∧
    voroVertex3D tetVertex = 0 ∧
    (∀ i : Fin 4, dist (voroVertex3D tetVertex) (tetVertex i) = Real.sqrt 3) ∧
    0 < tetFaceSphereMesh.intersectionPairsCount ∧
    (∀ f : Fin 4, (tetFaceSphereMesh.faceVerts f).card = 3) ∧
    (∀ f : Fin 4, tetFaceSphereMesh.faceOffset f ≠ 0) ∧
    (∀ f : Fin 4, ‖tetFaceSphereMesh.faceNormal f‖ = 1) ∧
    tetFaceSphereMesh.sphereLoss defaultExclusionMargin = 0 ∧
    (∀ f : Fin 4,
      Metric.IsDelaunayPair tetFaceSphereMesh.intersectionSiteSet
        (tetFaceSphereMesh.intersectionPoint f 0)
        (tetFaceSphereMesh.intersectionPoint f 1)) ∧
    (∀ f : Fin 4,
      convexHull ℝ
        (tetFaceSphereMesh.sphereCenter '' (tetFaceSphereMesh.faceVerts f : Set (Fin 4))) ⊆
        Metric.voronoiCell tetFaceSphereMesh.intersectionSiteSet
          (tetFaceSphereMesh.intersectionPoint f 0) ∩
        Metric.voronoiCell tetFaceSphereMesh.intersectionSiteSet
          (tetFaceSphereMesh.intersectionPoint f 1)) ∧
    (let G₁ : Finset (EuclideanSpace ℝ (Fin 3)) :=
      Finset.univ.image (fun f : Fin 4 ↦ tetFaceSphereMesh.intersectionPoint f 0)
     let G₂ : Finset (EuclideanSpace ℝ (Fin 3)) :=
      Finset.univ.image (fun f : Fin 4 ↦ tetFaceSphereMesh.intersectionPoint f 1)
     Metric.IsInterfaceSafe (G₁ : Set _) (G₂ : Set _) {(0 : EuclideanSpace ℝ (Fin 3))} ∧
     Metric.voronoiInterface ((G₁ : Set _) ∪ {(0 : EuclideanSpace ℝ (Fin 3))}) (G₂ : Set _) =
       Metric.voronoiInterface (G₁ : Set _) (G₂ : Set _) ∧
     (∀ g₂ ∈ G₂,
       Disjoint
         (Metric.voronoiCell (volumetricGenerators {(0 : EuclideanSpace ℝ (Fin 3))}
           (G₁ : Set _) (G₂ : Set _)) 0)
         (Metric.voronoiCell (volumetricGenerators {(0 : EuclideanSpace ℝ (Fin 3))}
           (G₁ : Set _) (G₂ : Set _)) g₂)) ∧
     stageIIILoss defaultStageWeights
       (volumetricCVTLoss (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0) (Real.sqrt 3 / 2)) = 0) := by
  have haff : AffineIndependent ℝ tetVertex := affineIndependent_tetVertex
  have hdet : (voroVertexMatrix tetVertex).det ≠ 0 :=
    (voroVertex3D_nonsingular_iff_affineIndependent tetVertex).mpr haff
  have hunit : IsUnit (voroVertexMatrix tetVertex).det := IsUnit.mk0 _ hdet
  have hv0 : voroVertex3D tetVertex = 0 := by
    refine ((voroVertex3D_eq_iff hdet 0).mpr fun i ↦ ?_).symm
    rw [zero_sub, zero_sub, norm_neg, norm_neg, tetVertex_norm_sq i, tetVertex_norm_sq 0]
  have hdist : ∀ i : Fin 4, dist (voroVertex3D tetVertex) (tetVertex i) = Real.sqrt 3 := by
    intro i
    rw [hv0, dist_zero_left, tetVertex_norm i]
  have hcard : ∀ f : Fin 4, (tetFaceSphereMesh.faceVerts f).card = 3 := by
    intro f
    change (Finset.univ.erase f).card = 3
    rw [Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_fin]
  have hpairs : 0 < tetFaceSphereMesh.intersectionPairsCount := by
    rw [FaceSphereMesh.intersectionPairsCount_def]
    simp only [hcard, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    norm_num
  have hδ : ∀ f : Fin 4, tetFaceSphereMesh.faceOffset f ≠ 0 := by
    intro _
    change Real.sqrt 3 / 6 ≠ 0
    positivity
  have hn : ∀ f : Fin 4, ‖tetFaceSphereMesh.faceNormal f‖ = 1 := by
    intro f
    change ‖(1 / Real.sqrt 3 : ℝ) • tetVertex f‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), tetVertex_norm f, one_div_mul_cancel]
    positivity
  have hint : tetFaceSphereMesh.intersectionLoss = 0 := by
    rw [tetFaceSphereMesh.intersectionLoss_eq_zero_iff hpairs]
    intro f i hi k
    have hfi : f ≠ i := by
      intro h
      subst h
      exact Finset.notMem_erase f Finset.univ hi
    have hrad : (tetFaceSphereMesh.sphereRadius i) ^ 2 = 11 / 4 := by
      change (Real.sqrt (11 / 4)) ^ 2 = 11 / 4
      exact Real.sq_sqrt (by norm_num)
    have hk0 : powerDist (tetFaceSphereMesh.intersectionPoint f 0)
        (tetFaceSphereMesh.sphereCenter i) (tetFaceSphereMesh.sphereRadius i) = 0 := by
      rw [powerDist_def, tetMesh_intersectionPoint_zero f]
      change ‖(-1 / 6 : ℝ) • tetVertex f - tetVertex i‖ ^ 2 -
        (tetFaceSphereMesh.sphereRadius i) ^ 2 = 0
      rw [norm_smul_tetVertex_sub_sq, tetVertex_inner_ne hfi, hrad]
      norm_num
    have hk1 : powerDist (tetFaceSphereMesh.intersectionPoint f 1)
        (tetFaceSphereMesh.sphereCenter i) (tetFaceSphereMesh.sphereRadius i) = 0 := by
      rw [powerDist_def, tetMesh_intersectionPoint_one f]
      change ‖(-1 / 2 : ℝ) • tetVertex f - tetVertex i‖ ^ 2 -
        (tetFaceSphereMesh.sphereRadius i) ^ 2 = 0
      rw [norm_smul_tetVertex_sub_sq, tetVertex_inner_ne hfi, hrad]
      norm_num
    fin_cases k
    · exact hk0
    · exact hk1
  have hexcl : tetFaceSphereMesh.exclusionLoss defaultExclusionMargin = 0 := by
    rw [tetFaceSphereMesh.exclusionLoss_eq_zero_iff]
    intro f i hi k
    have hfi : f = i := by
      by_contra hne
      exact hi (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i⟩)
    subst hfi
    have hrad : (tetFaceSphereMesh.sphereRadius f) ^ 2 = 11 / 4 := by
      change (Real.sqrt (11 / 4)) ^ 2 = 11 / 4
      exact Real.sq_sqrt (by norm_num)
    have hm_le : defaultExclusionMargin ≤ 4 / 3 := by
      rw [defaultExclusionMargin_def]
      norm_num
    have hk0 : defaultExclusionMargin ≤ powerDist (tetFaceSphereMesh.intersectionPoint f 0)
        (tetFaceSphereMesh.sphereCenter f) (tetFaceSphereMesh.sphereRadius f) := by
      rw [powerDist_def, tetMesh_intersectionPoint_zero f]
      change defaultExclusionMargin ≤ ‖(-1 / 6 : ℝ) • tetVertex f - tetVertex f‖ ^ 2 -
        (tetFaceSphereMesh.sphereRadius f) ^ 2
      rw [norm_smul_tetVertex_sub_sq, tetVertex_inner_self f, hrad]
      linarith
    have hk1 : defaultExclusionMargin ≤ powerDist (tetFaceSphereMesh.intersectionPoint f 1)
        (tetFaceSphereMesh.sphereCenter f) (tetFaceSphereMesh.sphereRadius f) := by
      rw [powerDist_def, tetMesh_intersectionPoint_one f]
      change defaultExclusionMargin ≤ ‖(-1 / 2 : ℝ) • tetVertex f - tetVertex f‖ ^ 2 -
        (tetFaceSphereMesh.sphereRadius f) ^ 2
      rw [norm_smul_tetVertex_sub_sq, tetVertex_inner_self f, hrad]
      linarith
    fin_cases k
    · exact hk0
    · exact hk1
  have hsphere : tetFaceSphereMesh.sphereLoss defaultExclusionMargin = 0 := by
    rw [tetFaceSphereMesh.sphereLoss_def, hint, hexcl, add_zero]
  have hdel : ∀ f : Fin 4,
      Metric.IsDelaunayPair tetFaceSphereMesh.intersectionSiteSet
        (tetFaceSphereMesh.intersectionPoint f 0)
        (tetFaceSphereMesh.intersectionPoint f 1) := by
    intro f
    have hne : (tetFaceSphereMesh.faceVerts f).Nonempty :=
      Finset.card_pos.mp (by rw [hcard f]; decide)
    exact isDelaunayPair_faceIntersection_of_sphereLoss_eq_zero tetFaceSphereMesh
      hint hexcl defaultExclusionMargin_pos hne (hδ f) (hn f)
  have hconv : ∀ f : Fin 4,
      convexHull ℝ
        (tetFaceSphereMesh.sphereCenter '' (tetFaceSphereMesh.faceVerts f : Set (Fin 4))) ⊆
        Metric.voronoiCell tetFaceSphereMesh.intersectionSiteSet
          (tetFaceSphereMesh.intersectionPoint f 0) ∩
        Metric.voronoiCell tetFaceSphereMesh.intersectionSiteSet
          (tetFaceSphereMesh.intersectionPoint f 1) :=
    fun f ↦ convexHull_faceVerts_subset_voronoiFace tetFaceSphereMesh
      hint hexcl defaultExclusionMargin_pos f
  refine ⟨haff, hunit, hv0, hdist, hpairs, hcard, hδ, hn, hsphere, hdel, hconv, ?_⟩
  dsimp only
  set G₁ : Finset (EuclideanSpace ℝ (Fin 3)) :=
    Finset.univ.image (fun f : Fin 4 ↦ tetFaceSphereMesh.intersectionPoint f 0)
  set G₂ : Finset (EuclideanSpace ℝ (Fin 3)) :=
    Finset.univ.image (fun f : Fin 4 ↦ tetFaceSphereMesh.intersectionPoint f 1)
  have hG₁ : G₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hG₂ : G₂.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hsafe :
      Metric.IsInterfaceSafe (G₁ : Set _) (G₂ : Set _) {(0 : EuclideanSpace ℝ (Fin 3))} := by
    rw [Metric.isInterfaceSafe_iff]
    intro x hx c hc
    obtain rfl : c = 0 := Set.mem_singleton_iff.mp hc
    rw [Metric.mem_voronoiInterface_iff] at hx
    rcases hx with ⟨g₁, -, g₂, hg₂, -, hx₂⟩
    have hg₂' : g₂ ∈ G₂ := Finset.mem_coe.mp hg₂
    rw [Finset.mem_image] at hg₂'
    rcases hg₂' with ⟨f, -, rfl⟩
    let g₁' : EuclideanSpace ℝ (Fin 3) := tetFaceSphereMesh.intersectionPoint f 0
    have hg₁' : g₁' ∈ (G₁ : Set _) ∪ (G₂ : Set _) :=
      Set.mem_union_left _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f)))
    refine ⟨g₁', hg₁', ?_⟩
    have hle : dist x (tetFaceSphereMesh.intersectionPoint f 1) ≤ dist x g₁' :=
      (Metric.mem_voronoiCell_iff.mp hx₂) g₁' hg₁'
    have hle_sq : ‖x - (-1 / 2 : ℝ) • tetVertex f‖ ^ 2 ≤ ‖x - (-1 / 6 : ℝ) • tetVertex f‖ ^ 2 := by
      have hle' := hle
      rw [tetMesh_intersectionPoint_one f] at hle'
      dsimp only [g₁'] at hle'
      rw [tetMesh_intersectionPoint_zero f, dist_eq_norm, dist_eq_norm] at hle'
      exact sq_le_sq' (by linarith [norm_nonneg (x - (-1 / 2 : ℝ) • tetVertex f)]) hle'
    have hexp_half :
        ‖x - (-1 / 2 : ℝ) • tetVertex f‖ ^ 2 = ‖x‖ ^ 2 + ⟪x, tetVertex f⟫ + 3 / 4 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tetVertex_norm_sq f,
        real_inner_smul_right]
      ring
    have hexp_sixth :
        ‖x - (-1 / 6 : ℝ) • tetVertex f‖ ^ 2 =
          ‖x‖ ^ 2 + (1 / 3 : ℝ) * ⟪x, tetVertex f⟫ + 1 / 12 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tetVertex_norm_sq f,
        real_inner_smul_right]
      ring
    have hlt_sq : ‖x - g₁'‖ ^ 2 < ‖x - 0‖ ^ 2 := by
      dsimp only [g₁']
      rw [tetMesh_intersectionPoint_zero f, sub_zero, hexp_sixth]
      linarith
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (x - g₁'), norm_nonneg (x - 0)]
  have hside : ∀ c ∈ ({(0 : EuclideanSpace ℝ (Fin 3))} : Set _),
      G₁.inf' hG₁ (dist c) < G₂.inf' hG₂ (dist c) := by
    intro c hc
    obtain rfl : c = 0 := Set.mem_singleton_iff.mp hc
    have hinf1 : G₁.inf' hG₁ (dist (0 : EuclideanSpace ℝ (Fin 3))) ≤ Real.sqrt 3 / 6 := by
      have hmem : tetFaceSphereMesh.intersectionPoint 0 0 ∈ G₁ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have hle := Finset.inf'_le (dist (0 : EuclideanSpace ℝ (Fin 3))) hmem
      have hd : dist (0 : EuclideanSpace ℝ (Fin 3)) (tetFaceSphereMesh.intersectionPoint 0 0) =
          Real.sqrt 3 / 6 := by
        rw [tetMesh_intersectionPoint_zero 0, dist_zero_left, norm_smul,
          Real.norm_eq_abs, tetVertex_norm 0]
        norm_num
        ring
      linarith
    have hinf2 : Real.sqrt 3 / 2 ≤ G₂.inf' hG₂ (dist (0 : EuclideanSpace ℝ (Fin 3))) := by
      refine Finset.le_inf' hG₂ (dist (0 : EuclideanSpace ℝ (Fin 3))) fun g hg ↦ ?_
      rw [Finset.mem_image] at hg
      rcases hg with ⟨f, -, rfl⟩
      rw [tetMesh_intersectionPoint_one f, dist_zero_left, norm_smul,
        Real.norm_eq_abs, tetVertex_norm f]
      norm_num
      linarith
    have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
    linarith
  obtain ⟨hiface, hdisj⟩ := stageIII_preserves_surface_interface hG₁ hG₂ hsafe hside
  refine ⟨hsafe, hiface, fun g₂ hg₂ ↦ hdisj 0 (Set.mem_singleton 0) g₂ hg₂, ?_⟩
  rw [stageIIILoss_def, volumetricCVTLoss_def]
  simp

end Papers.arxiv_2512_12984
