module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Arya, Justin Curry, "Kan
   Approximations of the Persistent Homology Transform", arXiv:2507.22816,
   https://arxiv.org/abs/2507.22816. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Constructible Shapes, Sphere Metrics, and Directional Sublevel Nesting

This module develops the geometric foundations for the Persistent Homology Transform (PHT) and its
angular reparameterization under standard Lean axioms, following Shreya Arya and Justin Curry,
*Kan Approximations of the Persistent Homology Transform* (`arXiv:2507.22816`).

We formalize:
1. Ambient Euclidean space $\mathbb{R}^d$, the closed unit ball $\mathbb{D}^d$, the unit sphere
   $\mathbb{S}^{d-1}$, directional height functions $h_v(x) = x \cdot v$, directional sublevel sets
   $M_{v, t} = \{x \in M \mid x \cdot v \le t\}$, rescaling bounds on $\mathbb{D}^d$, the angular
   change of coordinates between $\Theta = [-\pi, 0]$ and $\mathbb{I} = [-1, 1]$, and the subtype
   homeomorphism bridging sublevels on $M$ with ambient sublevels $M_{v, t}$.
2. Definable and constructible subsets $\mathcal{CS}(\mathbb{R}^d)$ over an arbitrary geometric
   o-minimal structure expanding the real ordered field, together with Boolean/sublevel closure
   properties, compactness, constructibility of balls, spheres, and singletons, and non-compactness
   of $\mathbb{R}^d$ in positive dimension.
3. The Euclidean chordal distance $d_2(v, w) = \|v - w\|_2$ and geodesic distance
   $d_g(v, w) = \arccos(v \cdot w)$ on $\mathbb{S}^{d-1}$, the chord-arc identity
   $d_2(v, w) = 2 \sin(d_g(v, w) / 2)$, the comparison $\sin(d_g(v, w)) \le d_2(v, w)$ (strict for
   distinct directions and $1 < \sqrt{2}$ at orthogonal directions), and the dedicated metric space
   carrier `GeodesicSphere d` homeomorphic to `SphereDir d`.
4. The spherical arccos inequality $|\arccos(x \cdot v) - \arccos(x \cdot w)| \le d_g(v, w)$ for
   $\|x\| \le 1$, directional sublevel nesting under $d_2$ and $d_g$, a concrete non-converse
   witness for $d_2$ on $\mathbb{D}^2$, the exact characterization of angular sublevel inclusion on
   $\mathbb{D}^d$, the sharp repaired converse to geodesic sublevel nesting, and two concrete
   counterexamples on $\mathbb{D}^2$ witnessing the boundary omissions in the unguarded converse.

## Main declarations

- `Papers.arxiv_2507_22816.Euclid`, `Papers.arxiv_2507_22816.unitClosedBall`,
  `Papers.arxiv_2507_22816.unitSphere`, `Papers.arxiv_2507_22816.SphereDir`: Euclidean space,
  closed unit ball $\mathbb{D}^d$, and unit direction sphere $\mathbb{S}^{d-1}$.
- `Papers.arxiv_2507_22816.heightFun`, `Papers.arxiv_2507_22816.heightSublevel`,
  `Papers.arxiv_2507_22816.sublevelSubtypeHomeomorph`: directional height functions, sublevel
  sets, and subtype homeomorphisms.
- `Papers.arxiv_2507_22816.IsDefinableEuclid`, `Papers.arxiv_2507_22816.IsConstructible`,
  `Papers.arxiv_2507_22816.constructibleSets`: constructible sets $\mathcal{CS}(\mathbb{R}^d)$
  and closure under unions, intersections, and directional height sublevels.
- `Papers.arxiv_2507_22816.euclidSphereDist`, `Papers.arxiv_2507_22816.geodesicSphereDist`,
  `Papers.arxiv_2507_22816.GeodesicSphere`, `Papers.arxiv_2507_22816.geodesicSphereHomeomorph`:
  Euclidean and geodesic metrics on $\mathbb{S}^{d-1}$ and their topological equivalence.
- `Papers.arxiv_2507_22816.abs_arccos_inner_sub_le`,
  `Papers.arxiv_2507_22816.heightSublevel_subset_of_euclidSphereDist`,
  `Papers.arxiv_2507_22816.heightSublevel_cos_subset_of_geodesicSphereDist`,
  `Papers.arxiv_2507_22816.unitClosedBall_heightSublevel_cos_subset_iff`,
  `Papers.arxiv_2507_22816.geodesicSphereDist_converse_repaired`: arccos triangle inequality,
  sublevel nesting lemmas, and sharp converse on $\mathbb{D}^d$.

## Source correspondence

- Section 2.1, Definition 2.1: `IsDefinableEuclid`, `IsConstructible`,
  `constructibleSets`, `IsConstructible.heightSublevel`, `isConstructible_unitClosedBall`,
  `isConstructible_unitSphere`, `not_isConstructible_univ`.
- Section 2.4: `unitClosedBall`,
  `unitSphere`, `SphereDir`, `heightFun`, `heightSublevel`, `heightSublevel_one_eq_self`,
  `heightSublevel_cos_zero_eq_self`, `sublevelSubtypeHomeomorph`.
- Section 2.5 & Remark 4.11: `euclidSphereDist`,
  `geodesicSphereDist`, `GeodesicSphere`, `euclidSphereDist_eq_two_sin_half`,
  `sin_geodesicSphereDist_le_euclidSphereDist`, `sin_geodesicSphereDist_lt_euclidSphereDist`.
- Section 2.7: `heightSublevel_subset_of_euclidSphereDist`,
  `exists_heightSublevel_subset_lt_euclidSphereDist`,
  `heightSublevel_cos_subset_of_geodesicSphereDist`,
  `unitClosedBall_heightSublevel_cos_subset_iff`, `geodesicSphereDist_converse_repaired`.
- Appendix B, Lemma B.1: `abs_arccos_inner_sub_le`.

## Formalization Notes

- In Section 2.7, Lemma 2.14 (`\label{lem:d_g lipschitz converse}`, `arXiv:2507.22816`), the
  converse statement on $M = \mathbb{D}^d$ asserts for arbitrary $v, w \in \mathbb{S}^{d-1}$ and
  $\theta \in [-\pi, 0]$ that the smallest $\phi$ in absolute value satisfying
  $M_{v, \cos \phi} \subseteq M_{w, \cos \theta}$ is $\phi = \theta - \arccos(v \cdot w)$. Two
  boundary conditions are needed: (1) when $\theta < \arccos(v \cdot w) - \pi$, $\theta - d_g(v, w)$
  leaves $[-\pi, 0]$ and in fact no $\phi \in \mathbb{R}$ satisfies
  $M_{v, \cos \phi} \subseteq M_{w, \cos \theta}$
  (`not_exists_heightSublevel_cos_subset_neg_two_pi_div_three`); and (2) at $\theta = 0$,
  $M_{w, \cos 0} = \mathbb{D}^d$ so $\phi = 0$ already satisfies the inclusion with
  $|0| = 0 < |0 - d_g(v, w)|$ whenever $v \ne w$ (`exists_smaller_abs_phi_at_theta_zero`). Both
  regimes are characterized in `unitClosedBall_heightSublevel_cos_subset_iff` and repaired in
  `geodesicSphereDist_converse_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2507_22816

open Set
open scoped RealInnerProductSpace

noncomputable section

/-! ### Ambient Euclidean Space, Unit Closed Ball, and Unit Direction Sphere -/

/-- Standard $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the $L^2$ inner product
and norm. -/
abbrev Euclid (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The closed unit ball $\mathbb{D}^d = \{x \in \mathbb{R}^d \mid \|x\|_2 \le 1\}$. -/
def unitClosedBall (d : ℕ) : Set (Euclid d) := Metric.closedBall 0 1
lemma unitClosedBall_def (d : ℕ) : unitClosedBall d = Metric.closedBall 0 1 := rfl

/-- Membership in `unitClosedBall d` is equivalent to having Euclidean norm at most $1$. -/
@[simp, grind =]
lemma mem_unitClosedBall_iff {d : ℕ} {x : Euclid d} : x ∈ unitClosedBall d ↔ ‖x‖ ≤ 1 := by
  simp [unitClosedBall]

lemma neg_mem_unitClosedBall {d : ℕ} {x : Euclid d} (hx : x ∈ unitClosedBall d) :
    -x ∈ unitClosedBall d := by simpa using hx

lemma isCompact_unitClosedBall (d : ℕ) : IsCompact (unitClosedBall d) := isCompact_closedBall 0 1

/-- The unit sphere $\mathbb{S}^{d-1} = \{v \in \mathbb{R}^d \mid \|v\|_2 = 1\}$. -/
def unitSphere (d : ℕ) : Set (Euclid d) := Metric.sphere 0 1
lemma unitSphere_def (d : ℕ) : unitSphere d = Metric.sphere 0 1 := rfl

/-- Membership in `unitSphere d` is equivalent to having Euclidean norm equal to $1$. -/
@[simp, grind =]
lemma mem_unitSphere_iff {d : ℕ} {x : Euclid d} : x ∈ unitSphere d ↔ ‖x‖ = 1 := by
  simp [unitSphere]

lemma unitSphere_subset_unitClosedBall (d : ℕ) : unitSphere d ⊆ unitClosedBall d :=
  Metric.sphere_subset_closedBall

lemma isCompact_unitSphere (d : ℕ) : IsCompact (unitSphere d) := isCompact_sphere 0 1

/-- The subtype of unit direction vectors $v \in \mathbb{S}^{d-1} \subseteq \mathbb{R}^d$. -/
abbrev SphereDir (d : ℕ) : Type := ↥(unitSphere d)

/-- Every direction in `SphereDir d` has Euclidean norm $1$. -/
@[simp]
lemma norm_sphereDir {d : ℕ} (v : SphereDir d) : ‖(v : Euclid d)‖ = 1 := mem_unitSphere_iff.mp v.2

/-- Every direction in `SphereDir d` is nonzero in $\mathbb{R}^d$. -/
@[simp]
lemma sphereDir_ne_zero {d : ℕ} (v : SphereDir d) : (v : Euclid d) ≠ 0 := by
  intro h; have hn := norm_sphereDir v; rw [h, norm_zero] at hn; norm_num at hn

/-- The Euclidean inner product of a unit direction with itself is $1$. -/
lemma inner_sphereDir_self {d : ℕ} (v : SphereDir d) :
    @inner ℝ (Euclid d) _ (v : Euclid d) (v : Euclid d) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphereDir, one_pow]

lemma sphereDir_mem_unitClosedBall {d : ℕ} (v : SphereDir d) :
    (v : Euclid d) ∈ unitClosedBall d := unitSphere_subset_unitClosedBall d v.2

/-- Cauchy--Schwarz bound on the inner product of two unit directions. -/
lemma abs_inner_sphereDir_le_one {d : ℕ} (v w : SphereDir d) :
    |@inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d)| ≤ 1 := by
  calc |⟪(v : Euclid d), (w : Euclid d)⟫|
      ≤ ‖(v : Euclid d)‖ * ‖(w : Euclid d)‖ := abs_real_inner_le_norm _ _
    _ = 1 := by simp

lemma neg_one_le_inner_sphereDir {d : ℕ} (v w : SphereDir d) :
    -1 ≤ @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) :=
  (abs_le.mp (abs_inner_sphereDir_le_one v w)).1
lemma inner_sphereDir_le_one {d : ℕ} (v w : SphereDir d) :
    @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) ≤ 1 :=
  (abs_le.mp (abs_inner_sphereDir_le_one v w)).2

/-- The unit sphere `SphereDir d` is nonempty whenever $d \ne 0$. -/
theorem nonempty_sphereDir (d : ℕ) [NeZero d] : Nonempty (SphereDir d) := by
  classical
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e₀ : Euclid d := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  refine ⟨⟨e₀, ?_⟩⟩; rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2]
  have hsum : (∑ i : Fin d, ‖(WithLp.ofLp e₀) i‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro j _ hj; simp [e₀, hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  rw [hsum, Real.sqrt_one]

/-- Nonemptiness of `SphereDir d` whenever `d ≠ 0`. -/
instance instNonemptySphereDir (d : ℕ) [NeZero d] : Nonempty (SphereDir d) := nonempty_sphereDir d
/-- Compactness of `SphereDir d` in the Euclidean subspace topology. -/
instance instCompactSpaceSphereDir (d : ℕ) : CompactSpace (SphereDir d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitSphere d)
theorem compactSpace_sphereDir (d : ℕ) : CompactSpace (SphereDir d) := inferInstance

/-- Standard first coordinate unit vector $(1, 0) \in \mathbb{S}^1$. -/
def stdSphereDirX : SphereDir 2 :=
  ⟨WithLp.toLp 2 ![1, 0], by rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp⟩

lemma stdSphereDirX_def : (stdSphereDirX : Euclid 2) = WithLp.toLp 2 ![1, 0] := rfl
@[simp] lemma stdSphereDirX_apply_zero : WithLp.ofLp (stdSphereDirX : Euclid 2) 0 = 1 := rfl
@[simp] lemma stdSphereDirX_apply_one : WithLp.ofLp (stdSphereDirX : Euclid 2) 1 = 0 := rfl

/-- Standard second coordinate unit vector $(0, 1) \in \mathbb{S}^1$. -/
def stdSphereDirY : SphereDir 2 :=
  ⟨WithLp.toLp 2 ![0, 1], by rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp⟩

lemma stdSphereDirY_def : (stdSphereDirY : Euclid 2) = WithLp.toLp 2 ![0, 1] := rfl
@[simp] lemma stdSphereDirY_apply_zero : WithLp.ofLp (stdSphereDirY : Euclid 2) 0 = 0 := rfl
@[simp] lemma stdSphereDirY_apply_one : WithLp.ofLp (stdSphereDirY : Euclid 2) 1 = 1 := rfl

lemma inner_stdSphereDirX_stdSphereDirY :
    @inner ℝ (Euclid 2) _ (stdSphereDirX : Euclid 2) (stdSphereDirY : Euclid 2) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

/-! ### Height Functions, Rescaling Bounds, Angular Coordinates, and Sublevel Sets -/

/-- Directional height function $h_v(x) = x \cdot v$ in direction $v \in \mathbb{R}^d$. -/
def heightFun {d : ℕ} (v : Euclid d) (x : Euclid d) : ℝ := @inner ℝ (Euclid d) _ x v
lemma heightFun_def {d : ℕ} (v : Euclid d) :
    heightFun v = fun x ↦ @inner ℝ (Euclid d) _ x v := rfl

@[simp, grind =]
lemma heightFun_apply {d : ℕ} (v x : Euclid d) : heightFun v x = @inner ℝ (Euclid d) _ x v := rfl

/-- For every fixed direction $v$, the height function $h_v : \mathbb{R}^d \to \mathbb{R}$ is
continuous. -/
@[continuity, fun_prop]
theorem continuous_heightFun {d : ℕ} (v : Euclid d) : Continuous (heightFun v) :=
  Continuous.inner continuous_id continuous_const

/-- Cauchy--Schwarz variation bound for directional height functions at a fixed point $x$. -/
lemma abs_heightFun_sub_le {d : ℕ} (v w x : Euclid d) :
    |heightFun v x - heightFun w x| ≤ ‖x‖ * ‖v - w‖ := by
  rw [heightFun_apply, heightFun_apply, ← inner_sub_right]; exact abs_real_inner_le_norm x (v - w)

/-- Directional sublevel set $M_{v, t} = \{x \in M \mid h_v(x) \le t\}$. -/
def heightSublevel {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ) : Set (Euclid d) :=
  {x ∈ M | heightFun v x ≤ t}
lemma heightSublevel_def {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ) :
    heightSublevel M v t = {x ∈ M | heightFun v x ≤ t} := rfl

@[simp, grind =]
lemma mem_heightSublevel_iff {d : ℕ} {M : Set (Euclid d)} {v : Euclid d} {t : ℝ} {x : Euclid d} :
    x ∈ heightSublevel M v t ↔ x ∈ M ∧ heightFun v x ≤ t := Iff.rfl

lemma heightSublevel_subset {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ) :
    heightSublevel M v t ⊆ M := fun _ hx ↦ hx.1

lemma heightSublevel_mono {d : ℕ} {M : Set (Euclid d)} {v : Euclid d} {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : heightSublevel M v t₁ ⊆ heightSublevel M v t₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans ht⟩

private lemma strictMonoOn_cos_Icc_neg_pi_zero : StrictMonoOn Real.cos (Set.Icc (-Real.pi) 0) := by
  intro φ hφ θ hθ hlt
  simpa only [Real.cos_neg] using Real.strictAntiOn_cos
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    (neg_lt_neg hlt)

private lemma cos_le_cos_iff_of_mem_Icc_neg_pi_zero {φ θ : ℝ} (hφ : φ ∈ Set.Icc (-Real.pi) 0)
    (hθ : θ ∈ Set.Icc (-Real.pi) 0) : Real.cos φ ≤ Real.cos θ ↔ φ ≤ θ :=
  strictMonoOn_cos_Icc_neg_pi_zero.le_iff_le hφ hθ

/-- Angular monotonicity of directional sublevel sets for $\varphi \le \theta$ in $[-\pi, 0]$. -/
theorem heightSublevel_cos_mono {d : ℕ} {M : Set (Euclid d)} {v : Euclid d} {φ θ : ℝ}
    (hφ : φ ∈ Set.Icc (-Real.pi) 0) (hθ : θ ∈ Set.Icc (-Real.pi) 0) (h : φ ≤ θ) :
    heightSublevel M v (Real.cos φ) ⊆ heightSublevel M v (Real.cos θ) :=
  heightSublevel_mono ((cos_le_cos_iff_of_mem_Icc_neg_pi_zero hφ hθ).mpr h)

/-- Every point $x \in \mathbb{D}^d$ has directional height in $[-1, 1]$ along any unit vector. -/
theorem abs_heightFun_le_one_of_mem_unitClosedBall {d : ℕ} {x : Euclid d}
    (hx : x ∈ unitClosedBall d) (v : SphereDir d) : |heightFun (v : Euclid d) x| ≤ 1 := by
  calc |⟪x, (v : Euclid d)⟫|
      ≤ ‖x‖ * ‖(v : Euclid d)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (mem_unitClosedBall_iff.mp hx) (norm_sphereDir v).le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma heightFun_mem_Icc_of_mem_unitClosedBall {d : ℕ} {x : Euclid d}
    (hx : x ∈ unitClosedBall d) (v : SphereDir d) :
    heightFun (v : Euclid d) x ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_heightFun_le_one_of_mem_unitClosedBall hx v)

/-- For any shape $M \subseteq \mathbb{D}^d$ and unit direction $v$, the sublevel set at height $1$
is all of $M$. -/
theorem heightSublevel_one_eq_self {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
    (v : SphereDir d) : heightSublevel M (v : Euclid d) 1 = M := by
  ext x; simp only [mem_heightSublevel_iff, and_iff_left_iff_imp]
  exact fun hx ↦ (heightFun_mem_Icc_of_mem_unitClosedBall (hM hx) v).2

/-- For any shape $M \subseteq \mathbb{D}^d$ and unit direction $v$, the angular sublevel set at
$\theta = 0$ ($\cos 0 = 1$) is all of $M$. -/
theorem heightSublevel_cos_zero_eq_self {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
    (v : SphereDir d) : heightSublevel M (v : Euclid d) (Real.cos 0) = M := by
  rw [Real.cos_zero]; exact heightSublevel_one_eq_self hM v

/-- Canonical homeomorphism between the sublevel subtype on $M$ and the ambient sublevel subtype
`↥(heightSublevel M v t)`. -/
def sublevelSubtypeHomeomorph {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ) :
    {x : ↥M | heightFun v (x : Euclid d) ≤ t} ≃ₜ ↥(heightSublevel M v t) where
  toFun x := ⟨x.1.1, by exact ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, by exact y.2.1⟩, by exact y.2.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma sublevelSubtypeHomeomorph_coe {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ)
    (x : {x : ↥M | heightFun v (x : Euclid d) ≤ t}) :
    ((sublevelSubtypeHomeomorph M v t x : ↥(heightSublevel M v t)) : Euclid d) = x.1.1 := rfl

lemma sublevelSubtypeHomeomorph_symm_coe {d : ℕ} (M : Set (Euclid d)) (v : Euclid d) (t : ℝ)
    (y : ↥(heightSublevel M v t)) :
    (((sublevelSubtypeHomeomorph M v t).symm y : {x : ↥M | heightFun v (x : Euclid d) ≤ t}).1 :
      Euclid d) = y.1 := rfl

/-! ### O-Minimal Definable and Constructible Subsets $\mathcal{CS}(\mathbb{R}^d)$ -/

/-- A subset $M \subseteq \mathbb{R}^d$ (`Euclid d`) is definable in an o-minimal structure $D$ on
$\mathbb{R}$ if its coordinate image under `WithLp.ofLp` belongs to `D.definableSets d`. -/
def IsDefinableEuclid (D : Real.OMinimalStructure) {d : ℕ} (M : Set (Euclid d)) : Prop :=
  D.IsDefinable (WithLp.ofLp '' M)

lemma isDefinableEuclid_def (D : Real.OMinimalStructure) {d : ℕ} (M : Set (Euclid d)) :
    IsDefinableEuclid D M = D.IsDefinable (WithLp.ofLp '' M) := rfl

@[simp, grind =]
lemma isDefinableEuclid_iff {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)} :
    IsDefinableEuclid D M ↔ D.IsDefinable (WithLp.ofLp '' M) := Iff.rfl

private lemma ofLp_image_eq_preimage_toLp {d : ℕ} (M : Set (Euclid d)) :
    WithLp.ofLp '' M = WithLp.toLp 2 ⁻¹' M := by
  ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩⟩

lemma isDefinableEuclid_iff_preimage {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)} :
    IsDefinableEuclid D M ↔ D.IsDefinable (WithLp.toLp 2 ⁻¹' M) := by
  rw [isDefinableEuclid_iff, ofLp_image_eq_preimage_toLp]

theorem IsDefinableEuclid.empty (D : Real.OMinimalStructure) (d : ℕ) :
    IsDefinableEuclid D (∅ : Set (Euclid d)) :=
  isDefinableEuclid_iff_preimage.mpr (Real.OMinimalStructure.IsDefinable.empty D d)

theorem IsDefinableEuclid.univ (D : Real.OMinimalStructure) (d : ℕ) :
    IsDefinableEuclid D (Set.univ : Set (Euclid d)) :=
  isDefinableEuclid_iff_preimage.mpr (Real.OMinimalStructure.IsDefinable.univ D d)

theorem IsDefinableEuclid.compl {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)}
    (hM : IsDefinableEuclid D M) : IsDefinableEuclid D Mᶜ :=
  isDefinableEuclid_iff_preimage.mpr (isDefinableEuclid_iff_preimage.mp hM).compl

theorem IsDefinableEuclid.union {D : Real.OMinimalStructure} {d : ℕ} {M N : Set (Euclid d)}
    (hM : IsDefinableEuclid D M) (hN : IsDefinableEuclid D N) : IsDefinableEuclid D (M ∪ N) :=
  isDefinableEuclid_iff_preimage.mpr
    ((isDefinableEuclid_iff_preimage.mp hM).union (isDefinableEuclid_iff_preimage.mp hN))

theorem IsDefinableEuclid.inter {D : Real.OMinimalStructure} {d : ℕ} {M N : Set (Euclid d)}
    (hM : IsDefinableEuclid D M) (hN : IsDefinableEuclid D N) : IsDefinableEuclid D (M ∩ N) :=
  isDefinableEuclid_iff_preimage.mpr
    ((isDefinableEuclid_iff_preimage.mp hM).inter (isDefinableEuclid_iff_preimage.mp hN))

/-- Every closed linear half-space $\{x \in \mathbb{R}^d \mid h_v(x) \le t\}$ is definable in any
o-minimal structure $D$ expanding the real ordered field. -/
theorem isDefinableEuclid_heightHalfspace (D : Real.OMinimalStructure) {d : ℕ} (v : Euclid d)
    (t : ℝ) : IsDefinableEuclid D {x : Euclid d | heightFun v x ≤ t} := by
  rw [isDefinableEuclid_iff_preimage]
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ i : Fin d, MvPolynomial.C (WithLp.ofLp v i) * MvPolynomial.X i
  refine (Real.OMinimalStructure.IsDefinable.poly_le D P (MvPolynomial.C t)).of_eq ?_
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, heightFun_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, P, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

/-- A subset $M \subseteq \mathbb{R}^d$ is *constructible* in an o-minimal structure $D$ if it is
both $D$-definable and compact. -/
def IsConstructible (D : Real.OMinimalStructure) {d : ℕ} (M : Set (Euclid d)) : Prop :=
  IsDefinableEuclid D M ∧ IsCompact M

lemma isConstructible_def (D : Real.OMinimalStructure) {d : ℕ} (M : Set (Euclid d)) :
    IsConstructible D M = (IsDefinableEuclid D M ∧ IsCompact M) := rfl

@[simp, grind =]
lemma isConstructible_iff {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)} :
    IsConstructible D M ↔ IsDefinableEuclid D M ∧ IsCompact M := Iff.rfl

/-- The collection $\mathcal{CS}(\mathbb{R}^d)$ of constructible subsets of $\mathbb{R}^d$ with
respect to an o-minimal structure $D$. -/
def constructibleSets (D : Real.OMinimalStructure) (d : ℕ) : Set (Set (Euclid d)) :=
  {M | IsConstructible D M}

lemma constructibleSets_def (D : Real.OMinimalStructure) (d : ℕ) :
    constructibleSets D d = {M | IsConstructible D M} := rfl

@[simp, grind =]
lemma mem_constructibleSets_iff {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)} :
    M ∈ constructibleSets D d ↔ IsConstructible D M := Iff.rfl

lemma constructibleSets_mono {D₁ D₂ : Real.OMinimalStructure} (h : D₁ ≤ D₂) (d : ℕ) :
    constructibleSets D₁ d ⊆ constructibleSets D₂ d := fun _ hM ↦ ⟨h d hM.1, hM.2⟩

/-- The empty subset of $\mathbb{R}^d$ is constructible in every o-minimal structure $D$. -/
theorem IsConstructible.empty (D : Real.OMinimalStructure) (d : ℕ) :
    IsConstructible D (∅ : Set (Euclid d)) := ⟨IsDefinableEuclid.empty D d, isCompact_empty⟩

/-- Constructible sets in $\mathbb{R}^d$ are closed under binary union. -/
theorem IsConstructible.union {D : Real.OMinimalStructure} {d : ℕ} {M N : Set (Euclid d)}
    (hM : IsConstructible D M) (hN : IsConstructible D N) : IsConstructible D (M ∪ N) :=
  ⟨hM.1.union hN.1, hM.2.union hN.2⟩

/-- Constructible sets in $\mathbb{R}^d$ are closed under binary intersection. -/
theorem IsConstructible.inter {D : Real.OMinimalStructure} {d : ℕ} {M N : Set (Euclid d)}
    (hM : IsConstructible D M) (hN : IsConstructible D N) : IsConstructible D (M ∩ N) :=
  ⟨hM.1.inter hN.1, hM.2.inter hN.2⟩

/-- Every directional height sublevel set $M_{v, t}$ of a constructible set $M$ is constructible. -/
theorem IsConstructible.heightSublevel {D : Real.OMinimalStructure} {d : ℕ} {M : Set (Euclid d)}
    (hM : IsConstructible D M) (v : Euclid d) (t : ℝ) :
    IsConstructible D (Papers.arxiv_2507_22816.heightSublevel M v t) := by
  change IsConstructible D (M ∩ {x | heightFun v x ≤ t})
  exact ⟨hM.1.inter (isDefinableEuclid_heightHalfspace D v t),
    hM.2.inter_right (isClosed_le (continuous_heightFun v) continuous_const)⟩

/-- The closed unit ball $\mathbb{D}^d$ is constructible in every o-minimal structure $D$
(including `Real.semialgebraicOMinimalStructure`). -/
theorem isConstructible_unitClosedBall (D : Real.OMinimalStructure) (d : ℕ) :
    IsConstructible D (unitClosedBall d) := by
  refine ⟨?_, isCompact_unitClosedBall d⟩
  rw [isDefinableEuclid_iff_preimage]
  let P : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.X i ^ 2
  refine (Real.OMinimalStructure.IsDefinable.poly_le D P 1).of_eq ?_
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_unitClosedBall_iff, P, map_sum, map_pow,
    map_one, MvPolynomial.eval_X]
  have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ)
      (WithLp.toLp 2 y)
  rw [← hnorm, sq_le_one_iff₀ (norm_nonneg _)]

/-- The unit sphere $\mathbb{S}^{d-1}$ is constructible in every o-minimal structure $D$
(including `Real.semialgebraicOMinimalStructure`). -/
theorem isConstructible_unitSphere (D : Real.OMinimalStructure) (d : ℕ) :
    IsConstructible D (unitSphere d) := by
  refine ⟨?_, isCompact_unitSphere d⟩
  rw [isDefinableEuclid_iff_preimage]
  let P : MvPolynomial (Fin d) ℝ := (∑ i : Fin d, MvPolynomial.X i ^ 2) - 1
  refine (Real.OMinimalStructure.IsDefinable.poly_zero D P).of_eq ?_
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_unitSphere_iff, P, map_sub, map_sum, map_pow,
    map_one, MvPolynomial.eval_X, sub_eq_zero]
  have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ)
      (WithLp.toLp 2 y)
  rw [← hnorm, sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 y)]), Or.inl⟩

/-- Every singleton $\{p\} \subseteq \mathbb{R}^d$ is constructible in every o-minimal structure
$D$. -/
theorem isConstructible_singleton (D : Real.OMinimalStructure) {d : ℕ} (p : Euclid d) :
    IsConstructible D ({p} : Set (Euclid d)) := by
  refine ⟨?_, isCompact_singleton⟩
  rw [isDefinableEuclid_iff_preimage]
  refine (D.isDefinable_pi_Icc (WithLp.ofLp p) (WithLp.ofLp p)).of_eq ?_
  ext y
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.Icc_self, Set.mem_singleton_iff,
    Set.mem_preimage]
  exact ⟨fun h ↦ by rw [funext h], fun h i ↦ congrFun (congrArg WithLp.ofLp h) i⟩

/-- In positive dimension $d \ge 1$, the ambient space $\mathbb{R}^d$ is definable but not
constructible because it is unbounded and hence non-compact. -/
theorem not_isConstructible_univ (D : Real.OMinimalStructure) {d : ℕ} [NeZero d] :
    ¬ IsConstructible D (Set.univ : Set (Euclid d)) := by
  intro h
  obtain ⟨e₀⟩ := nonempty_sphereDir d
  obtain ⟨R, hR⟩ := h.2.isBounded.subset_closedBall (0 : Euclid d)
  let c : ℝ := max R 0 + 1
  have hc_pos : 0 < c := by positivity
  have hmem : c • (e₀ : Euclid d) ∈ Metric.closedBall (0 : Euclid d) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
    norm_sphereDir, mul_one] at hmem
  linarith [le_max_left R 0]

/-! ### Euclidean ($d_2$) and Geodesic ($d_g$) Metrics on $\mathbb{S}^{d-1}$ -/

/-- The Euclidean chordal distance $d_2(v, w) = \|v - w\|_2$ on $\mathbb{S}^{d-1}$. -/
def euclidSphereDist {d : ℕ} (v w : SphereDir d) : ℝ := dist v w
lemma euclidSphereDist_def {d : ℕ} (v w : SphereDir d) : euclidSphereDist v w = dist v w := rfl

@[simp]
lemma euclidSphereDist_eq_norm_sub {d : ℕ} (v w : SphereDir d) :
    euclidSphereDist v w = ‖(v : Euclid d) - (w : Euclid d)‖ := by
  rw [euclidSphereDist, Subtype.dist_eq, dist_eq_norm]

lemma euclidSphereDist_nonneg {d : ℕ} (v w : SphereDir d) : 0 ≤ euclidSphereDist v w := dist_nonneg
lemma euclidSphereDist_self {d : ℕ} (v : SphereDir d) : euclidSphereDist v v = 0 := dist_self v
lemma euclidSphereDist_comm {d : ℕ} (v w : SphereDir d) :
    euclidSphereDist v w = euclidSphereDist w v := dist_comm v w
lemma euclidSphereDist_triangle {d : ℕ} (u v w : SphereDir d) :
    euclidSphereDist u w ≤ euclidSphereDist u v + euclidSphereDist v w := dist_triangle u v w

lemma euclidSphereDist_sq_eq {d : ℕ} (v w : SphereDir d) :
    euclidSphereDist v w ^ 2 = 2 - 2 * @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) := by
  rw [euclidSphereDist_eq_norm_sub, norm_sub_sq_real, norm_sphereDir, norm_sphereDir]; ring

/-- The round (geodesic) distance $d_g(v, w) = \arccos(v \cdot w)$ on $\mathbb{S}^{d-1}$. -/
noncomputable def geodesicSphereDist {d : ℕ} (v w : SphereDir d) : ℝ :=
  Real.arccos (@inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d))

lemma geodesicSphereDist_def {d : ℕ} (v w : SphereDir d) :
    geodesicSphereDist v w =
      Real.arccos (@inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d)) := rfl

/-- On unit directions, `geodesicSphereDist` coincides with `InnerProductGeometry.angle`. -/
theorem geodesicSphereDist_eq_angle {d : ℕ} (v w : SphereDir d) :
    geodesicSphereDist v w = InnerProductGeometry.angle (v : Euclid d) (w : Euclid d) := by
  rw [geodesicSphereDist, InnerProductGeometry.angle, norm_sphereDir, norm_sphereDir, mul_one,
    div_one]

lemma cos_geodesicSphereDist {d : ℕ} (v w : SphereDir d) :
    Real.cos (geodesicSphereDist v w) = @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) :=
  Real.cos_arccos (neg_one_le_inner_sphereDir v w) (inner_sphereDir_le_one v w)

theorem geodesicSphereDist_nonneg {d : ℕ} (v w : SphereDir d) : 0 ≤ geodesicSphereDist v w :=
  Real.arccos_nonneg _
theorem geodesicSphereDist_le_pi {d : ℕ} (v w : SphereDir d) : geodesicSphereDist v w ≤ Real.pi :=
  Real.arccos_le_pi _

@[simp]
theorem geodesicSphereDist_self {d : ℕ} (v : SphereDir d) : geodesicSphereDist v v = 0 := by
  rw [geodesicSphereDist, inner_sphereDir_self, Real.arccos_one]

theorem geodesicSphereDist_comm {d : ℕ} (v w : SphereDir d) :
    geodesicSphereDist v w = geodesicSphereDist w v := by
  rw [geodesicSphereDist_eq_angle, geodesicSphereDist_eq_angle, InnerProductGeometry.angle_comm]

/-- Zero-locus characterization for geodesic distance on $\mathbb{S}^{d-1}$. -/
theorem geodesicSphereDist_eq_zero_iff {d : ℕ} {v w : SphereDir d} :
    geodesicSphereDist v w = 0 ↔ v = w := by
  rw [geodesicSphereDist_eq_angle]
  refine ⟨fun h ↦ Subtype.ext (InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq h
    (by rw [norm_sphereDir, norm_sphereDir])), ?_⟩
  rintro rfl; exact InnerProductGeometry.angle_self (sphereDir_ne_zero v)

/-- Antipodal characterization $d_g(v, w) = \pi \iff v = -w$ on $\mathbb{S}^{d-1}$. -/
theorem geodesicSphereDist_eq_pi_iff {d : ℕ} {v w : SphereDir d} :
    geodesicSphereDist v w = Real.pi ↔ (v : Euclid d) = -(w : Euclid d) := by
  rw [geodesicSphereDist_eq_angle]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, r, hr_neg, hw⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    have hr_norm : |r| = 1 := by
      have hn := norm_sphereDir w
      rwa [hw, norm_smul, Real.norm_eq_abs, norm_sphereDir, mul_one] at hn
    rw [hw, show r = -1 by linarith [abs_of_neg hr_neg], neg_one_smul, neg_neg]
  · rw [h, InnerProductGeometry.angle_neg_self_of_ne_zero (sphereDir_ne_zero w)]

/-- Triangle inequality for the geodesic distance on $\mathbb{S}^{d-1}$. -/
theorem geodesicSphereDist_triangle {d : ℕ} (u v w : SphereDir d) :
    geodesicSphereDist u w ≤ geodesicSphereDist u v + geodesicSphereDist v w := by
  simp only [geodesicSphereDist_eq_angle]; exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- Chord-arc formula $d_2(v, w) = 2 \sin(d_g(v, w) / 2)$ on $\mathbb{S}^{d-1}$. -/
theorem euclidSphereDist_eq_two_sin_half {d : ℕ} (v w : SphereDir d) :
    euclidSphereDist v w = 2 * Real.sin (geodesicSphereDist v w / 2) := by
  have hsin_nonneg : 0 ≤ 2 * Real.sin (geodesicSphereDist v w / 2) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (geodesicSphereDist_nonneg v w) zero_le_two)
      (by linarith [geodesicSphereDist_le_pi v w, Real.pi_pos]))
  rw [← sq_eq_sq₀ (euclidSphereDist_nonneg v w) hsin_nonneg, euclidSphereDist_sq_eq,
    ← cos_geodesicSphereDist]
  nth_rw 1 [show geodesicSphereDist v w = 2 * (geodesicSphereDist v w / 2) by ring]
  rw [Real.cos_two_mul, mul_pow]; norm_num
  linarith [Real.sin_sq_add_cos_sq (geodesicSphereDist v w / 2)]

/-- Euclidean chord length never exceeds geodesic arc length on $\mathbb{S}^{d-1}$. -/
theorem euclidSphereDist_le_geodesicSphereDist {d : ℕ} (v w : SphereDir d) :
    euclidSphereDist v w ≤ geodesicSphereDist v w := by
  rw [euclidSphereDist_eq_two_sin_half]
  linarith [Real.sin_le (div_nonneg (geodesicSphereDist_nonneg v w) zero_le_two)]

/-- Stability-constant comparison $\sin(d_g(v, w)) \le d_2(v, w)$ for all $v, w \in
\mathbb{S}^{d-1}$, relating perpendicular projection distance to Euclidean chord length. -/
theorem sin_geodesicSphereDist_le_euclidSphereDist {d : ℕ} {v w : SphereDir d} :
    Real.sin (geodesicSphereDist v w) ≤ euclidSphereDist v w := by
  have hsin : 0 ≤ Real.sin (geodesicSphereDist v w / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (geodesicSphereDist_nonneg v w) zero_le_two)
      (by linarith [geodesicSphereDist_le_pi v w, Real.pi_pos])
  rw [euclidSphereDist_eq_two_sin_half]
  nth_rw 1 [show geodesicSphereDist v w = 2 * (geodesicSphereDist v w / 2) by ring]
  rw [Real.sin_two_mul]; nlinarith [Real.cos_le_one (geodesicSphereDist v w / 2)]

/-- Strict inequality $\sin(d_g(v, w)) < d_2(v, w)$ for every pair of distinct unit directions
($d_g(v, w) > 0$). -/
theorem sin_geodesicSphereDist_lt_euclidSphereDist {d : ℕ} {v w : SphereDir d}
    (h : 0 < geodesicSphereDist v w) :
    Real.sin (geodesicSphereDist v w) < euclidSphereDist v w := by
  have hhalf_pos : 0 < geodesicSphereDist v w / 2 := half_pos h
  have hhalf_lt_pi : geodesicSphereDist v w / 2 < Real.pi := by
    linarith [geodesicSphereDist_le_pi v w, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (geodesicSphereDist v w / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt_pi
  have hcos_lt : Real.cos (geodesicSphereDist v w / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hhalf_pos.le, hhalf_lt_pi.le⟩ hhalf_pos
  rw [euclidSphereDist_eq_two_sin_half]
  nth_rw 1 [show geodesicSphereDist v w = 2 * (geodesicSphereDist v w / 2) by ring]
  rw [Real.sin_two_mul]; nlinarith

/-- Orthogonal unit directions have geodesic distance $\pi / 2$. -/
lemma geodesicSphereDist_of_inner_eq_zero {d : ℕ} {v w : SphereDir d}
    (h : @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) = 0) :
    geodesicSphereDist v w = Real.pi / 2 := by rw [geodesicSphereDist, h, Real.arccos_zero]

/-- At orthogonal unit directions ($v \cdot w = 0$), $\sin(d_g(v, w)) = 1$. -/
lemma sin_geodesicSphereDist_of_inner_eq_zero {d : ℕ} {v w : SphereDir d}
    (h : @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) = 0) :
    Real.sin (geodesicSphereDist v w) = 1 := by
  rw [geodesicSphereDist_of_inner_eq_zero h, Real.sin_pi_div_two]

/-- At orthogonal unit directions ($v \cdot w = 0$), $d_2(v, w) = \sqrt{2}$. -/
lemma euclidSphereDist_of_inner_eq_zero {d : ℕ} {v w : SphereDir d}
    (h : @inner ℝ (Euclid d) _ (v : Euclid d) (w : Euclid d) = 0) :
    euclidSphereDist v w = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (euclidSphereDist_nonneg v w) (Real.sqrt_nonneg 2), euclidSphereDist_sq_eq, h,
    mul_zero, sub_zero, Real.sq_sqrt zero_le_two]

/-- Dedicated type copy of $\mathbb{S}^{d-1}$ carrying the geodesic metric $d_g$. -/
@[ext]
structure GeodesicSphere (d : ℕ) where
  /-- Underlying unit direction in `SphereDir d`. -/
  toSphereDir : SphereDir d

/-- Canonical bijection between `GeodesicSphere d` and `SphereDir d`. -/
def geodesicSphereEquiv (d : ℕ) : GeodesicSphere d ≃ SphereDir d where
  toFun := GeodesicSphere.toSphereDir
  invFun := GeodesicSphere.mk
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp]
lemma geodesicSphereEquiv_apply {d : ℕ} (v : GeodesicSphere d) :
    geodesicSphereEquiv d v = v.toSphereDir := rfl

@[simp]
lemma geodesicSphereEquiv_symm_apply {d : ℕ} (v : SphereDir d) :
    (geodesicSphereEquiv d).symm v = ⟨v⟩ := rfl

/-- Metric space structure on `GeodesicSphere d` induced by `geodesicSphereDist`. -/
instance instMetricSpaceGeodesicSphere (d : ℕ) : MetricSpace (GeodesicSphere d) where
  dist v w := geodesicSphereDist v.toSphereDir w.toSphereDir
  dist_self v := by exact geodesicSphereDist_self v.toSphereDir
  dist_comm v w := by exact geodesicSphereDist_comm v.toSphereDir w.toSphereDir
  dist_triangle u v w := by
    exact geodesicSphereDist_triangle u.toSphereDir v.toSphereDir w.toSphereDir
  eq_of_dist_eq_zero h := by exact GeodesicSphere.ext (geodesicSphereDist_eq_zero_iff.mp h)

@[simp]
lemma dist_geodesicSphere {d : ℕ} (v w : GeodesicSphere d) :
    dist v w = geodesicSphereDist v.toSphereDir w.toSphereDir := rfl

/-- The geodesic and Euclidean metrics induce the same topology on $\mathbb{S}^{d-1}$. -/
def geodesicSphereHomeomorph (d : ℕ) : GeodesicSphere d ≃ₜ SphereDir d where
  toEquiv := geodesicSphereEquiv d
  continuous_toFun := by
    rw [Metric.continuous_iff]
    exact fun v ε hε ↦ ⟨ε, hε, fun w hw ↦
      (euclidSphereDist_le_geodesicSphereDist w.toSphereDir v.toSphereDir).trans_lt hw⟩
  continuous_invFun := by
    rw [Metric.continuous_iff]; intro v ε hε
    have hcont : Continuous (fun w : SphereDir d ↦ geodesicSphereDist w v) :=
      Real.continuous_arccos.comp (Continuous.inner continuous_subtype_val continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩; have hlt := hball hw
    rwa [Real.dist_eq, geodesicSphereDist_self, sub_zero,
      abs_of_nonneg (geodesicSphereDist_nonneg w v)] at hlt

/-- Compactness of `GeodesicSphere d`. -/
instance instCompactSpaceGeodesicSphere (d : ℕ) : CompactSpace (GeodesicSphere d) :=
  (geodesicSphereHomeomorph d).symm.compactSpace

/-- Nonemptiness of `GeodesicSphere d` whenever `d ≠ 0`. -/
instance instNonemptyGeodesicSphere (d : ℕ) [NeZero d] : Nonempty (GeodesicSphere d) :=
  (geodesicSphereEquiv d).nonempty

/-! ### Geodesic Arccos Inequality and Sublevel Nesting Relations -/

private def hemisphereLift {d : ℕ} (y : Euclid d) (t : ℝ) : Euclid (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp y) t)

private lemma inner_hemisphereLift {d : ℕ} (y₁ y₂ : Euclid d) (t₁ t₂ : ℝ) :
    @inner ℝ (Euclid (d + 1)) _ (hemisphereLift y₁ t₁) (hemisphereLift y₂ t₂) =
      @inner ℝ (Euclid d) _ y₁ y₂ + t₂ * t₁ := by
  rw [hemisphereLift, hemisphereLift, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma norm_hemisphereLift_eq_one {d : ℕ} {y : Euclid d} {t : ℝ}
    (h : ‖y‖ ^ 2 + t ^ 2 = 1) : ‖hemisphereLift y t‖ = 1 := by
  have hsq : ‖hemisphereLift y t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_hemisphereLift, real_inner_self_eq_norm_sq]; linarith
  nlinarith [norm_nonneg (hemisphereLift y t)]

/-- Spherical arccos Lipschitz inequality: for any $x \in \mathbb{R}^d$ with $\|x\|_2 \le 1$ and any
two unit directions $v, w \in \mathbb{S}^{d-1}$,
$|\arccos(x \cdot v) - \arccos(x \cdot w)| \le \arccos(v \cdot w)$. -/
theorem abs_arccos_inner_sub_le {d : ℕ} {x : Euclid d} (hx : ‖x‖ ≤ 1) (v w : SphereDir d) :
    |Real.arccos (heightFun (v : Euclid d) x) - Real.arccos (heightFun (w : Euclid d) x)| ≤
      geodesicSphereDist v w := by
  have hx_sq : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  let X : Euclid (d + 1) := hemisphereLift x (Real.sqrt (1 - ‖x‖ ^ 2))
  let V : Euclid (d + 1) := hemisphereLift (v : Euclid d) 0
  let W : Euclid (d + 1) := hemisphereLift (w : Euclid d) 0
  have hX : ‖X‖ = 1 := norm_hemisphereLift_eq_one (by rw [Real.sq_sqrt hx_sq]; ring)
  have hV : ‖V‖ = 1 := norm_hemisphereLift_eq_one (by simp [norm_sphereDir])
  have hW : ‖W‖ = 1 := norm_hemisphereLift_eq_one (by simp [norm_sphereDir])
  have hangXV : InnerProductGeometry.angle X V = Real.arccos (heightFun (v : Euclid d) x) := by
    simp [X, V, InnerProductGeometry.angle, hX, hV, inner_hemisphereLift, heightFun]
  have hangXW : InnerProductGeometry.angle X W = Real.arccos (heightFun (w : Euclid d) x) := by
    simp [X, W, InnerProductGeometry.angle, hX, hW, inner_hemisphereLift, heightFun]
  have hangVW : InnerProductGeometry.angle V W = geodesicSphereDist v w := by
    simp [V, W, InnerProductGeometry.angle, hV, hW, inner_hemisphereLift, geodesicSphereDist]
  have h1 := InnerProductGeometry.angle_le_angle_add_angle X W V
  have h2 := InnerProductGeometry.angle_le_angle_add_angle X V W
  rw [InnerProductGeometry.angle_comm W V] at h1; rw [hangXV, hangXW, hangVW] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform height variation bound $|h_v(x) - h_w(x)| \le d_2(v, w)$ for $x \in \mathbb{D}^d$. -/
lemma abs_heightFun_sub_le_euclidSphereDist {d : ℕ} {x : Euclid d} (hx : x ∈ unitClosedBall d)
    (v w : SphereDir d) :
    |heightFun (v : Euclid d) x - heightFun (w : Euclid d) x| ≤ euclidSphereDist v w := by
  calc |heightFun (v : Euclid d) x - heightFun (w : Euclid d) x|
      ≤ ‖x‖ * ‖(v : Euclid d) - (w : Euclid d)‖ := abs_heightFun_sub_le _ _ _
    _ ≤ 1 * euclidSphereDist v w := by
        rw [euclidSphereDist_eq_norm_sub]
        exact mul_le_mul_of_nonneg_right (mem_unitClosedBall_iff.mp hx) (norm_nonneg _)
    _ = euclidSphereDist v w := one_mul _

/-- Directional sublevel nesting with respect to the Euclidean sphere metric $d_2$: for
$M \subseteq \mathbb{D}^d$, $t + d_2(v, w) \le s$ implies $M_{v, t} \subseteq M_{w, s}$. -/
theorem heightSublevel_subset_of_euclidSphereDist {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (v w : SphereDir d) {t s : ℝ}
    (hts : t + euclidSphereDist v w ≤ s) :
    heightSublevel M (v : Euclid d) t ⊆ heightSublevel M (w : Euclid d) s := by
  intro x hx
  have hdiff := (abs_le.mp (abs_heightFun_sub_le_euclidSphereDist (hM hx.1) w v)).2
  rw [euclidSphereDist_comm] at hdiff
  exact ⟨hx.1, by linarith [hx.2]⟩

/-- Non-converse witness for Euclidean sublevel nesting: on $M = \mathbb{D}^2$, there exist unit
directions $v, w \in \mathbb{S}^1$ and heights $t, s \in [-1, 1]$ with $s < 1$ such that
$M_{v, t} \subseteq M_{w, s}$ while $s - t < d_2(v, w)$. -/
theorem exists_heightSublevel_subset_lt_euclidSphereDist :
    ∃ (v w : SphereDir 2) (t s : ℝ),
      t ∈ Set.Icc (-1 : ℝ) 1 ∧ s ∈ Set.Icc (-1 : ℝ) 1 ∧ s < 1 ∧
      heightSublevel (unitClosedBall 2) (v : Euclid 2) t ⊆
        heightSublevel (unitClosedBall 2) (w : Euclid 2) s ∧
      s - t < euclidSphereDist v w := by
  let w : SphereDir 2 := ⟨WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2], by
    rw [mem_unitSphere_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num⟩
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨stdSphereDirX, w, 0, Real.sqrt 3 / 2, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩
  · intro x hx
    have hnorm : (WithLp.ofLp x 0) ^ 2 + (WithLp.ofLp x 1) ^ 2 ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [mem_unitClosedBall_iff.mp hx.1, norm_nonneg x]
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs] at hsq
    have hx0 : WithLp.ofLp x 0 ≤ 0 := by
      have hv := hx.2; rw [heightFun_apply, PiLp.inner_apply, Fin.sum_univ_two] at hv
      simpa [stdSphereDirX] using hv
    have hx1 : WithLp.ofLp x 1 ≤ 1 := by nlinarith [sq_nonneg (WithLp.ofLp x 0)]
    refine ⟨hx.1, ?_⟩
    rw [heightFun_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    nlinarith
  · have hdist : euclidSphereDist stdSphereDirX w = 1 := by
      rw [← sq_eq_sq₀ (euclidSphereDist_nonneg _ _) zero_le_one, euclidSphereDist_sq_eq,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [stdSphereDirX, w]; norm_num
    rw [hdist]; linarith

/-- Directional sublevel nesting with respect to the geodesic sphere metric $d_g$: for
$M \subseteq \mathbb{D}^d$ and angles $\varphi, \theta \in [-\pi, 0]$, $\varphi + d_g(v, w) \le
\theta$ implies $M_{v, \cos \varphi} \subseteq M_{w, \cos \theta}$. -/
theorem heightSublevel_cos_subset_of_geodesicSphereDist {d : ℕ} {M : Set (Euclid d)}
    (hM : M ⊆ unitClosedBall d) (v w : SphereDir d) {φ θ : ℝ}
    (hφ : φ ∈ Set.Icc (-Real.pi) 0) (hθ : θ ∈ Set.Icc (-Real.pi) 0)
    (hφθ : φ + geodesicSphereDist v w ≤ θ) :
    heightSublevel M (v : Euclid d) (Real.cos φ) ⊆
      heightSublevel M (w : Euclid d) (Real.cos θ) := by
  intro x hx
  have hx_norm : ‖x‖ ≤ 1 := mem_unitClosedBall_iff.mp (hM hx.1)
  have harc_v : -φ ≤ Real.arccos (heightFun (v : Euclid d) x) := by
    have hle := Real.antitone_arccos hx.2
    rwa [← Real.cos_neg φ, Real.arccos_cos (by linarith [hφ.2]) (by linarith [hφ.1])] at hle
  have htri := (abs_sub_le_iff.mp (abs_arccos_inner_sub_le hx_norm v w)).1
  have hw_Icc := heightFun_mem_Icc_of_mem_unitClosedBall (hM hx.1) w
  have hcos_le : Real.cos (Real.arccos (heightFun (w : Euclid d) x)) ≤ Real.cos (-θ) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (by linarith)
  exact ⟨hx.1, by rwa [Real.cos_arccos hw_Icc.1 hw_Icc.2, Real.cos_neg] at hcos_le⟩

/-! ### Exact Characterization of Angular Sublevel Inclusion, Repaired Converse, and Errata -/

/-- Exact characterization of angular sublevel inclusion on the closed unit ball $\mathbb{D}^d$:
for any $v, w \in \mathbb{S}^{d-1}$ and $\varphi, \theta \in [-\pi, 0]$,
$(\mathbb{D}^d)_{v, \cos \varphi} \subseteq (\mathbb{D}^d)_{w, \cos \theta}$ holds if and only if
either $\theta = 0$ (so $(\mathbb{D}^d)_{w, \cos 0} = \mathbb{D}^d$) or
$\varphi + d_g(v, w) \le \theta$. -/
theorem unitClosedBall_heightSublevel_cos_subset_iff {d : ℕ} (v w : SphereDir d) {φ θ : ℝ}
    (hφ : φ ∈ Set.Icc (-Real.pi) 0) (hθ : θ ∈ Set.Icc (-Real.pi) 0) :
    heightSublevel (unitClosedBall d) (v : Euclid d) (Real.cos φ) ⊆
      heightSublevel (unitClosedBall d) (w : Euclid d) (Real.cos θ) ↔
      θ = 0 ∨ φ + geodesicSphereDist v w ≤ θ := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ ?_⟩
  · by_cases hθ0 : θ = 0
    · exact Or.inl hθ0
    · refine Or.inr ?_
      have hcosθ_lt_one : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact strictMonoOn_cos_Icc_neg_pi_zero hθ ⟨by linarith [Real.pi_pos], le_rfl⟩
          (lt_of_le_of_ne hθ.2 hθ0)
      by_contra hnot; push Not at hnot
      let γ := geodesicSphereDist v w
      by_cases hvw : v = w
      · subst hvw
        let x : Euclid d := Real.cos φ • (v : Euclid d)
        have hx_ball : x ∈ unitClosedBall d := by
          rw [mem_unitClosedBall_iff, norm_smul, Real.norm_eq_abs, norm_sphereDir, mul_one]
          exact Real.abs_cos_le_one φ
        have hxw := (hsub ⟨hx_ball, by simp [x, heightFun, real_inner_smul_left]⟩).2
        simp only [x, heightFun_apply, real_inner_smul_left, inner_sphereDir_self, mul_one] at hxw
        simp only [geodesicSphereDist_self, add_zero] at hnot
        linarith [(cos_le_cos_iff_of_mem_Icc_neg_pi_zero hφ hθ).mp hxw]
      · by_cases hanti : (v : Euclid d) = -(w : Euclid d)
        · have hw_in : (w : Euclid d) ∈
              heightSublevel (unitClosedBall d) (v : Euclid d) (Real.cos φ) :=
            ⟨sphereDir_mem_unitClosedBall w, by
              rw [heightFun_apply, hanti, inner_neg_right, inner_sphereDir_self]
              exact Real.neg_one_le_cos φ⟩
          have h1 := (hsub hw_in).2; rw [heightFun_apply, inner_sphereDir_self] at h1; linarith
        · have hγ_pos : 0 < γ := lt_of_le_of_ne (geodesicSphereDist_nonneg v w)
            (Ne.symm (mt geodesicSphereDist_eq_zero_iff.mp hvw))
          have hγ_lt_pi : γ < Real.pi := lt_of_le_of_ne (geodesicSphereDist_le_pi v w)
            (mt geodesicSphereDist_eq_pi_iff.mp hanti)
          by_cases hsum_pos : 0 < φ + γ
          · have hw_in : (w : Euclid d) ∈
                heightSublevel (unitClosedBall d) (v : Euclid d) (Real.cos φ) :=
              ⟨sphereDir_mem_unitClosedBall w, by
                rw [heightFun_apply, real_inner_comm, ← cos_geodesicSphereDist, ← Real.cos_neg φ]
                exact (Real.strictAntiOn_cos ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
                  ⟨hγ_pos.le, hγ_lt_pi.le⟩ (by linarith)).le⟩
            have h1 := (hsub hw_in).2; rw [heightFun_apply, inner_sphereDir_self] at h1; linarith
          · push Not at hsum_pos
            have hsin_ne : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_lt_pi).ne'
            obtain ⟨u, huv, huu, hw_decomp⟩ :
                ∃ u : Euclid d, ⟪u, (v : Euclid d)⟫ = 0 ∧ ⟪u, u⟫ = 1 ∧
                  (w : Euclid d) = Real.cos γ • (v : Euclid d) + Real.sin γ • u := by
              let p : Euclid d := (w : Euclid d) - Real.cos γ • (v : Euclid d)
              have hvw_cos : ⟪(v : Euclid d), (w : Euclid d)⟫ = Real.cos γ :=
                (cos_geodesicSphereDist v w).symm
              have hwv_cos : ⟪(w : Euclid d), (v : Euclid d)⟫ = Real.cos γ := by
                rw [real_inner_comm, hvw_cos]
              have hpv : ⟪p, (v : Euclid d)⟫ = 0 := by
                dsimp [p]
                rw [inner_sub_left, real_inner_smul_left, inner_sphereDir_self, hwv_cos]; ring
              have hpp : ⟪p, p⟫ = Real.sin γ ^ 2 := by
                dsimp [p]
                rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
                  real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
                  inner_sphereDir_self, inner_sphereDir_self, hvw_cos, hwv_cos]
                linarith [Real.sin_sq_add_cos_sq γ]
              refine ⟨(Real.sin γ)⁻¹ • p, by rw [real_inner_smul_left, hpv, mul_zero],
                by rw [real_inner_smul_left, real_inner_smul_right, hpp]; field_simp,
                by dsimp [p]; rw [smul_smul, mul_inv_cancel₀ hsin_ne, one_smul, add_sub_cancel]⟩
            have hvu : ⟪(v : Euclid d), u⟫ = 0 := by rw [real_inner_comm, huv]
            let x : Euclid d := Real.cos φ • (v : Euclid d) + Real.sin (-φ) • u
            have hxx : ⟪x, x⟫ = 1 := by
              dsimp [x]; rw [inner_add_left, inner_add_right, inner_add_right]
              simp only [real_inner_smul_left, real_inner_smul_right, inner_sphereDir_self, huu,
                huv, hvu, mul_zero, add_zero, zero_add, mul_one]
              have hsc := Real.sin_sq_add_cos_sq (-φ); rw [Real.cos_neg] at hsc; linarith
            have hx_ball : x ∈ unitClosedBall d := by
              rw [mem_unitClosedBall_iff]
              have hsq : ‖x‖ ^ 2 = 1 := by rwa [← real_inner_self_eq_norm_sq]
              nlinarith [norm_nonneg x]
            have hxv : heightFun (v : Euclid d) x ≤ Real.cos φ := by
              rw [heightFun_apply]; dsimp [x]
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sphereDir_self,
                huv]; linarith
            have hxw : heightFun (w : Euclid d) x = Real.cos (φ + γ) := by
              rw [heightFun_apply, hw_decomp]; dsimp [x]
              rw [inner_add_left, inner_add_right, inner_add_right]
              simp only [real_inner_smul_left, real_inner_smul_right, inner_sphereDir_self, huu,
                huv, hvu, mul_zero, add_zero, zero_add, mul_one, Real.sin_neg]
              rw [Real.cos_add]; ring
            have hle := (hsub ⟨hx_ball, hxv⟩).2; rw [hxw] at hle
            linarith [(cos_le_cos_iff_of_mem_Icc_neg_pi_zero ⟨by linarith [hθ.1], hsum_pos⟩ hθ).mp
              hle]
  · rcases h with rfl | hle
    · rw [heightSublevel_cos_zero_eq_self Subset.rfl w]; exact heightSublevel_subset _ _ _
    · exact heightSublevel_cos_subset_of_geodesicSphereDist Subset.rfl v w hφ hθ hle

/-- Sharp repaired converse to geodesic sublevel nesting on $M = \mathbb{D}^d$: when
$\theta \in [-\pi, 0)$ satisfies $d_g(v, w) - \pi \le \theta$, the angle
$\varphi_0 = \theta - d_g(v, w)$ lies in $[-\pi, 0]$, satisfies
$(\mathbb{D}^d)_{v, \cos \varphi_0} \subseteq (\mathbb{D}^d)_{w, \cos \theta}$, and has minimal
absolute value $|\varphi_0| \le |\varphi|$ (equivalently maximal value $\varphi \le \varphi_0$)
among all $\varphi \in [-\pi, 0]$ satisfying that inclusion. -/
theorem geodesicSphereDist_converse_repaired {d : ℕ} (v w : SphereDir d) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) 0) (hθ_neg : θ < 0)
    (hθ_low : geodesicSphereDist v w - Real.pi ≤ θ) :
    let φ₀ := θ - geodesicSphereDist v w
    φ₀ ∈ Set.Icc (-Real.pi) 0 ∧
      heightSublevel (unitClosedBall d) (v : Euclid d) (Real.cos φ₀) ⊆
        heightSublevel (unitClosedBall d) (w : Euclid d) (Real.cos θ) ∧
      ∀ φ ∈ Set.Icc (-Real.pi) 0,
        heightSublevel (unitClosedBall d) (v : Euclid d) (Real.cos φ) ⊆
          heightSublevel (unitClosedBall d) (w : Euclid d) (Real.cos θ) →
        φ ≤ φ₀ ∧ |φ₀| ≤ |φ| := by
  dsimp only
  have hφ₀ : θ - geodesicSphereDist v w ∈ Set.Icc (-Real.pi) 0 :=
    ⟨by linarith, by linarith [geodesicSphereDist_nonneg v w, hθ.2]⟩
  refine ⟨hφ₀, heightSublevel_cos_subset_of_geodesicSphereDist Subset.rfl v w hφ₀ hθ (by linarith),
    fun φ hφ hsub ↦ ?_⟩
  rcases (unitClosedBall_heightSublevel_cos_subset_iff v w hφ hθ).mp hsub with rfl | hle
  · exact False.elim (lt_irrefl (0 : ℝ) hθ_neg)
  · refine ⟨by linarith, by rw [abs_of_nonpos hφ₀.2, abs_of_nonpos hφ.2]; linarith⟩

/-- Concrete erratum counterexample on $\mathbb{D}^2$ (`v = (1, 0)`, `w = (0, 1)`,
$\theta = -2\pi / 3 \in [-\pi, 0]$): $\theta - d_g(v, w) = -7\pi / 6 \notin [-\pi, 0]$, and in fact
no $\varphi \in \mathbb{R}$ satisfies $(\mathbb{D}^2)_{v, \cos \varphi} \subseteq
(\mathbb{D}^2)_{w, \cos(-2\pi / 3)}$. -/
theorem not_exists_heightSublevel_cos_subset_neg_two_pi_div_three :
    (-2 * Real.pi / 3 : ℝ) ∈ Set.Icc (-Real.pi) 0 ∧
      (-2 * Real.pi / 3 - geodesicSphereDist stdSphereDirX stdSphereDirY) = -7 * Real.pi / 6 ∧
      (-2 * Real.pi / 3 - geodesicSphereDist stdSphereDirX stdSphereDirY) ∉
        Set.Icc (-Real.pi) 0 ∧
      ¬ ∃ φ : ℝ,
        heightSublevel (unitClosedBall 2) (stdSphereDirX : Euclid 2) (Real.cos φ) ⊆
          heightSublevel (unitClosedBall 2) (stdSphereDirY : Euclid 2)
            (Real.cos (-2 * Real.pi / 3)) := by
  have hdist : geodesicSphereDist stdSphereDirX stdSphereDirY = Real.pi / 2 :=
    geodesicSphereDist_of_inner_eq_zero inner_stdSphereDirX_stdSphereDirY
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : -2 * Real.pi / 3 - geodesicSphereDist stdSphereDirX stdSphereDirY =
      -7 * Real.pi / 6 := by rw [hdist]; ring
  refine ⟨⟨by linarith, by linarith⟩, hdiff,
    by rw [hdiff, Set.mem_Icc]; exact fun hmem ↦ by linarith [hmem.1], ?_⟩
  rintro ⟨φ, hsub⟩
  let x : Euclid 2 := -(stdSphereDirX : Euclid 2)
  have hx_in : x ∈ heightSublevel (unitClosedBall 2) (stdSphereDirX : Euclid 2) (Real.cos φ) :=
    ⟨neg_mem_unitClosedBall (sphereDir_mem_unitClosedBall stdSphereDirX), by
      rw [heightFun_apply]; dsimp [x]; rw [inner_neg_left, inner_sphereDir_self]
      exact Real.neg_one_le_cos φ⟩
  have hxw := (hsub hx_in).2
  have hxw_zero : heightFun (stdSphereDirY : Euclid 2) x = 0 := by
    rw [heightFun_apply]; dsimp [x]; rw [inner_neg_left, inner_stdSphereDirX_stdSphereDirY]; ring
  have hcos_neg : Real.cos (-2 * Real.pi / 3) < 0 := by
    rw [← Real.cos_neg (-2 * Real.pi / 3), show -(-2 * Real.pi / 3) = 2 * Real.pi / 3 by ring,
      ← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  linarith

/-- Concrete erratum counterexample on $\mathbb{D}^2$ (`v = (1, 0)`, `w = (0, 1)`,
$\theta = 0 \in [-\pi, 0]$): $\varphi = 0 \in [-\pi, 0]$ already satisfies
$(\mathbb{D}^2)_{v, \cos 0} \subseteq (\mathbb{D}^2)_{w, \cos 0}$ with strictly smaller absolute
value $|0| = 0 < \pi / 2 = |0 - d_g(v, w)|$. -/
theorem exists_smaller_abs_phi_at_theta_zero :
    (0 : ℝ) ∈ Set.Icc (-Real.pi) 0 ∧
      heightSublevel (unitClosedBall 2) (stdSphereDirX : Euclid 2) (Real.cos 0) ⊆
        heightSublevel (unitClosedBall 2) (stdSphereDirY : Euclid 2) (Real.cos 0) ∧
      |(0 : ℝ)| < |0 - geodesicSphereDist stdSphereDirX stdSphereDirY| := by
  have hdist : geodesicSphereDist stdSphereDirX stdSphereDirY = Real.pi / 2 :=
    geodesicSphereDist_of_inner_eq_zero inner_stdSphereDirX_stdSphereDirY
  refine ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ?_, ?_⟩
  · rw [heightSublevel_cos_zero_eq_self Subset.rfl stdSphereDirX,
      heightSublevel_cos_zero_eq_self Subset.rfl stdSphereDirY]
  · rw [hdist, zero_sub, abs_neg, abs_zero, abs_of_pos (half_pos Real.pi_pos)]
    exact half_pos Real.pi_pos

end

end Papers.arxiv_2507_22816
