module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SignMomentum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_11236.HorosphericalConvexity

/-!
# Curvature-Independent Regret Bounds for Riemannian Online Gradient Descent

Formalization of the Riemannian Online Gradient Descent (ROGD) algorithm and its
curvature-independent static regret guarantees on Hadamard manifolds from
Sahinoglu–Shahrampour (`arXiv:2509.11236v1`, Sections II-A and III):

* `rogdProj`: Chebyshev nearest-point projection `P_X : M → M` onto a nonempty complete
  geodesically convex feasible set `X ⊆ M` (Assumption 3.1, `theoretical.tex:6-11`), with
  feasibility, non-expansiveness, and comparator distance contraction.
* `IsBoundedDiameter`: diameter bound `d(x, y) ≤ D` on `X` (Assumption 3.1).
* `rogdUnproj`, `rogdStep`, `rogdIterate`: the ROGD algorithm (Algorithm 1,
  `theoretical.tex:27-45`) and `staticRegret` (reusing `Optimization.staticRegret` over rounds
  `1, ..., T`, `prelim.tex:5-8`, `theoretical.tex:60`).
* `rogd_hconvex_step`, `rogd_hconvex_regret_const`, `rogd_hconvex_regret_sqrt` (plus global
  Lipschitz corollaries `rogd_hconvex_regret_const_global`, `rogd_hconvex_regret_sqrt_global`):
  Theorem 3.3 (`theoretical.tex:53-70`), establishing `O(η⁻¹ + η T)` regret
  for fixed step size `η > 0` and `((D^2 + L^2) / 2) √T` (`O(√T)`) regret for `η = 1 / √T`.
* `rogd_stronglyHConvex_step`, `rogd_stronglyHConvex_regret_harmonic`,
  `rogd_stronglyHConvex_regret_log`: Theorem 3.5 (`theoretical.tex:81-111`),
  establishing `(L^2 / (2μ))(1 + log T)` (`O(log T)`) regret for
  `μ`-strongly `h-convex` losses with step size `η_t = 1 / (μ t)` under open-neighborhood
  Lipschitzness on `U_t ⊇ X`.
* `not_rogd_stronglyHConvex_global_lipschitz`,
  `not_rogd_stronglyHConvex_global_lipschitz_euclidean`: impossibility results showing that on any
  nontrivial Hadamard manifold (in particular `EuclideanSpace ℝ (Fin 2)`), no loss sequence
  satisfies both global Lipschitz continuity and `μ`-strong `h-convexity`.
* `rogd_euclidean_joint_witness`, `rogd_stronglyHConvex_euclidean_joint_witness`,
  `rogd_stronglyHConvex_hyperbolic_joint_witness`: joint non-vacuity instantiations of Theorems 3.3
  and 3.5 on the unit ball in `EuclideanSpace ℝ (Fin 2)` and on the negatively curved hyperbolic
  plane `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (sectional curvature `-1 < 0`).

## Main declarations
* `rogdProj`, `rogdProj_def`, `rogdProj_mem`, `dist_rogdProj_le`,
  `dist_rogdProj_sq_add_dist_sq_le`, `dist_rogdProj_le_of_mem`, `dist_rogdProj_le_dist`.
* `IsBoundedDiameter`, `isBoundedDiameter_def`, `isBoundedDiameter_iff`,
  `dist_sq_le_sq_of_isBoundedDiameter`.
* `rogdUnproj`, `rogdUnproj_def`, `rogdStep`, `rogdStep_def`, `rogdIterate`,
  `rogdIterate_zero`, `rogdIterate_one`, `rogdIterate_succ_of_one_le`, `rogdIterate_mem`,
  `staticRegret`, `staticRegret_def`.
* `rogd_hconvex_step`, `rogd_hconvex_regret_const`, `rogd_hconvex_regret_sqrt`,
  `rogd_hconvex_regret_const_global`, `rogd_hconvex_regret_sqrt_global`.
* `rogd_stronglyHConvex_step`, `harmonicSum_le_one_add_log`,
  `rogd_stronglyHConvex_regret_harmonic`, `rogd_stronglyHConvex_regret_log`,
  `not_rogd_stronglyHConvex_global_lipschitz`,
  `not_rogd_stronglyHConvex_global_lipschitz_euclidean`.
* `rogd_euclidean_joint_witness`, `rogd_stronglyHConvex_euclidean_joint_witness`,
  `rogd_stronglyHConvex_hyperbolic_joint_witness`.

## Source correspondence
* `prelim.tex` (`arXiv:2509.11236v1`):
  * Section II-A (`prelim.tex:4-19`): `staticRegret`.
* `theoretical.tex` (`arXiv:2509.11236v1`):
  * Assumption 3.1 (`theoretical.tex:6-11`): `IsBoundedDiameter`, `rogdProj`,
    `dist_rogdProj_le_of_mem`, `dist_rogdProj_le_dist`.
  * Assumption 3.2 (`theoretical.tex:16-19`): open-neighborhood `L`-Lipschitz
    hypothesis on `f t` (`∃ U, IsOpen U ∧ X ⊆ U ∧ ...`).
  * Algorithm 1 (`theoretical.tex:27-45`): `rogdUnproj`, `rogdStep`,
    `rogdIterate`.
  * Theorem 3.3 (`theoretical.tex:53-70`): `rogd_hconvex_step`,
    `rogd_hconvex_regret_const`, `rogd_hconvex_regret_sqrt`,
    `rogd_hconvex_regret_const_global`, `rogd_hconvex_regret_sqrt_global`.
  * Theorem 3.5 (`theoretical.tex:81-111`):
    `rogd_stronglyHConvex_step`, `rogd_stronglyHConvex_regret_harmonic`,
    `rogd_stronglyHConvex_regret_log`.

## Formalization notes
* **Open-neighborhood Lipschitz localization of Assumption 3.2 (`theoretical.tex:16-19, 81-83`)**:
  On any nontrivial Hadamard manifold `M`, no function can be simultaneously globally
  `L`-Lipschitz on all of `M` and `μ`-strongly `h-convex` (`not_isStronglyHConvex_and_lipschitz`,
  `not_rogd_stronglyHConvex_global_lipschitz`), because `μ`-strong `h-convexity` forces quadratic
  growth `(μ / 2) d(z, x)^2 - O(1)` on all of `M`. Hence Theorem 3.5 would be vacuous under a
  global Lipschitz hypothesis. Since the proof only requires `‖grad f_t(x_t)‖ ≤ L` along the
  iterates `x_t ∈ X`, Theorems 3.3 and 3.5 are stated with `L`-Lipschitzness on an open
  neighborhood `U_t ⊇ X` (`norm_mgradient_le_of_lipschitzOn`), yielding the exact regret bounds on
  non-vacuous instances such as `f_t(x) = (1 / 2) d(x, p)^2` on `X = closedBall p 1 ⊆ ball p 2` in
  both Euclidean space (`rogd_stronglyHConvex_euclidean_joint_witness`) and the negatively curved
  hyperbolic plane (`rogd_stronglyHConvex_hyperbolic_joint_witness`).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Finset Function Manifold Metric Set TauCeti
open TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2509_11236

section FeasibleSet

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- **Assumption 3.1 diameter bound** (`theoretical.tex:8`):
a subset `S ⊆ X` has diameter bounded by `D` when `d(x, y) ≤ D` for all `x, y ∈ S`. -/
def IsBoundedDiameter (S : Set X) (D : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D

omit [TauCeti.IsCATZeroSpace X] in
/-- Unfolding lemma for `IsBoundedDiameter`. -/
theorem isBoundedDiameter_def (S : Set X) (D : ℝ) :
    IsBoundedDiameter S D = (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) := by
  unfold IsBoundedDiameter
  rfl

omit [TauCeti.IsCATZeroSpace X] in
/-- Logical characterization of `IsBoundedDiameter`. -/
theorem isBoundedDiameter_iff {S : Set X} {D : ℝ} :
    IsBoundedDiameter S D ↔ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D := by
  unfold IsBoundedDiameter
  exact Iff.rfl

omit [TauCeti.IsCATZeroSpace X] in
/-- Squared distance bound `d(x, y)^2 ≤ D^2` from `IsBoundedDiameter S D` with `0 ≤ D`. -/
theorem dist_sq_le_sq_of_isBoundedDiameter {S : Set X} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : IsBoundedDiameter S D) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ^ 2 ≤ D ^ 2 := by
  have h := hdiam x hx y hy
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Nearest-point projection `P_S : X → X` onto a nonempty complete geodesically convex subset
`S ⊆ X` (`theoretical.tex:11`). -/
def rogdProj {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) : X :=
  Metric.catZeroProj hS_ne hS_comp hS_conv z

/-- Unfolding lemma for `rogdProj`. -/
theorem rogdProj_def {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) :
    rogdProj hS_ne hS_comp hS_conv z = Metric.catZeroProj hS_ne hS_comp hS_conv z := by
  unfold rogdProj
  rfl

/-- `rogdProj` lands in the feasible set `S`. -/
theorem rogdProj_mem {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) :
    rogdProj hS_ne hS_comp hS_conv z ∈ S :=
  Metric.catZeroProj_mem hS_ne hS_comp hS_conv z

/-- `rogdProj` minimizes distance to `z` over `S`. -/
theorem dist_rogdProj_le {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) {y : X} (hy : y ∈ S) :
    dist z (rogdProj hS_ne hS_comp hS_conv z) ≤ dist z y :=
  Metric.dist_catZeroProj_le hS_ne hS_comp hS_conv z hy

/-- CAT(0) obtuse-angle inequality for `rogdProj`:
`d(z, P_S(z))^2 + d(P_S(z), y)^2 ≤ d(z, y)^2` for all `y ∈ S`. -/
theorem dist_rogdProj_sq_add_dist_sq_le {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) {y : X} (hy : y ∈ S) :
    dist z (rogdProj hS_ne hS_comp hS_conv z) ^ 2 +
      dist (rogdProj hS_ne hS_comp hS_conv z) y ^ 2 ≤ dist z y ^ 2 :=
  Metric.dist_catZeroProj_sq_add_dist_sq_le hS_ne hS_comp hS_conv z hy

/-- Projection onto `S` does not increase distance to any feasible point `y ∈ S`
(`theoretical.tex:66, 101`). -/
theorem dist_rogdProj_le_of_mem {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z : X) {y : X} (hy : y ∈ S) :
    dist (rogdProj hS_ne hS_comp hS_conv z) y ≤ dist z y := by
  have hsq := dist_rogdProj_sq_add_dist_sq_le hS_ne hS_comp hS_conv z hy
  nlinarith [sq_nonneg (dist z (rogdProj hS_ne hS_comp hS_conv z)),
    dist_nonneg (x := rogdProj hS_ne hS_comp hS_conv z) (y := y),
    dist_nonneg (x := z) (y := y)]

/-- `rogdProj` is globally `1`-Lipschitz (`theoretical.tex:11`). -/
theorem dist_rogdProj_le_dist {S : Set X} (hS_ne : S.Nonempty) (hS_comp : IsComplete S)
    (hS_conv : Metric.IsGeodesicallyConvex S) (z y : X) :
    dist (rogdProj hS_ne hS_comp hS_conv z) (rogdProj hS_ne hS_comp hS_conv y) ≤ dist z y := by
  simpa only [rogdProj_def, NNReal.coe_one, one_mul] using
    (Metric.lipschitzWith_one_catZeroProj hS_ne hS_comp hS_conv).dist_le_mul z y

end FeasibleSet

section ROGD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unprojected Riemannian gradient step `x̃ = Exp_x(-η grad f(x))` (`theoretical.tex:38`). -/
def rogdUnproj (f : M → ℝ) (η : ℝ) (x : M) : M :=
  riemannianExp I M x (-η • mgradient I f x)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `rogdUnproj`. -/
theorem rogdUnproj_def (f : M → ℝ) (η : ℝ) (x : M) :
    rogdUnproj I M f η x = riemannianExp I M x (-η • mgradient I f x) := by
  unfold rogdUnproj
  rfl

/-- Single projected Riemannian Online Gradient Descent step
`x_{t+1} = P_X(Exp_{x_t}(-η_t grad f_t(x_t)))` (Algorithm 1, `theoretical.tex:37-38`). -/
def rogdStep {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : M → ℝ) (η : ℝ) (x : M) : M :=
  let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  rogdProj hX_ne hX_comp hX_conv (rogdUnproj I M f η x)

/-- Unfolding lemma for `rogdStep`. -/
theorem rogdStep_def {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : M → ℝ) (η : ℝ) (x : M) :
    let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
    rogdStep I M hX_ne hX_comp hX_conv f η x =
      rogdProj hX_ne hX_comp hX_conv (rogdUnproj I M f η x) := by
  unfold rogdStep
  rfl

/-- Sequence of iterates `(x_t)_{t ≥ 1}` produced by **Algorithm 1 (ROGD)**
(`theoretical.tex:27-45`) starting from `x₁` with step-size schedule `η`
(`x_0 = x_1 = x₁`, and `x_{t+1} = rogdStep (f_t) (η_t) x_t` for `t ≥ 1`). -/
def rogdIterate {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : ℕ → M → ℝ) (η : ℕ → ℝ) (x₁ : M) :
    ℕ → M
  | 0 => x₁
  | 1 => x₁
  | t + 2 =>
      rogdStep I M hX_ne hX_comp hX_conv (f (t + 1)) (η (t + 1))
        (rogdIterate hX_ne hX_comp hX_conv f η x₁ (t + 1))

@[simp]
theorem rogdIterate_zero {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : ℕ → M → ℝ) (η : ℕ → ℝ) (x₁ : M) :
    rogdIterate I M hX_ne hX_comp hX_conv f η x₁ 0 = x₁ := by
  unfold rogdIterate
  rfl

@[simp]
theorem rogdIterate_one {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : ℕ → M → ℝ) (η : ℕ → ℝ) (x₁ : M) :
    rogdIterate I M hX_ne hX_comp hX_conv f η x₁ 1 = x₁ := by
  unfold rogdIterate
  rfl

theorem rogdIterate_succ_of_one_le {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : ℕ → M → ℝ) (η : ℕ → ℝ) (x₁ : M)
    {t : ℕ} (ht : 1 ≤ t) :
    rogdIterate I M hX_ne hX_comp hX_conv f η x₁ (t + 1) =
      rogdStep I M hX_ne hX_comp hX_conv (f t) (η t)
        (rogdIterate I M hX_ne hX_comp hX_conv f η x₁ t) := by
  rcases t with _ | k
  · omega
  · rfl

/-- Every ROGD iterate `x_t` remains in the feasible set `X` when `x₁ ∈ X`
(`theoretical.tex:47`). -/
theorem rogdIterate_mem {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) (f : ℕ → M → ℝ) (η : ℕ → ℝ) {x₁ : M}
    (hx₁ : x₁ ∈ X) (t : ℕ) :
    rogdIterate I M hX_ne hX_comp hX_conv f η x₁ t ∈ X := by
  let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  match t with
  | 0 => exact hx₁
  | 1 => exact hx₁
  | _ + 2 => exact rogdProj_mem hX_ne hX_comp hX_conv _

/-- Static regret `Regret_T = ∑_{t=1}^{T} (f_t(x_t) - f_t(x^*))` over `T` rounds against a
comparator `x^*` (`prelim.tex:5-8`, `theoretical.tex:60`), reusing `Optimization.staticRegret`. -/
public abbrev staticRegret (M : Type*) (f : ℕ → M → ℝ) (x : ℕ → M) (xStar : M) (T : ℕ) :
    ℝ :=
  Optimization.staticRegret f x xStar T

omit [MetricSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `staticRegret`. -/
theorem staticRegret_def (f : ℕ → M → ℝ) (x : ℕ → M) (xStar : M) (T : ℕ) :
    staticRegret M f x xStar T = ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t xStar) :=
  Optimization.staticRegret_def f x xStar T

private lemma sum_Icc_one_sub (g : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 (m + 1), (g t - g (t + 1)) = g 1 - g (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- **Per-step descent inequality for `h-convex` objectives** (`theoretical.tex:58-66`):
for `η > 0`, `f` differentiable and `h-convex`, and `x^* ∈ X`,
`f(x) - f(x^*) ≤ (1 / (2η))(d(x, x^*)^2 - d(x_+, x^*)^2) + (η / 2) ‖grad f(x)‖^2`. -/
theorem rogd_hconvex_step {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {f : M → ℝ} (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    (hf_conv : IsHConvex I M f) {η : ℝ} (hη : 0 < η) (x : M) {xStar : M} (hxStar : xStar ∈ X) :
    f x - f xStar ≤
      (1 / (2 * η)) *
        (dist x xStar ^ 2 - dist (rogdStep I M hX_ne hX_comp hX_conv f η x) xStar ^ 2) +
      (η / 2) * ‖mgradient I f x‖ ^ 2 := by
  set g : TangentSpace I x := mgradient I f x
  set xtilde : M := rogdUnproj I M f η x
  set xnext : M := rogdStep I M hX_ne hX_comp hX_conv f η x
  have hsupp : scaledBusemann I M x g xStar ≤ f xStar - f x :=
    hf_conv.grad_support I M hf_diff x xStar
  have hhom : scaledBusemann I M x (η • g) xStar = η * scaledBusemann I M x g xStar :=
    scaledBusemann_smul_nonneg I M x g xStar hη.le
  have hbus : -scaledBusemann I M x (η • g) xStar ≤
      (dist xtilde x ^ 2 + dist xStar x ^ 2 - dist xStar xtilde ^ 2) / 2 := by
    have hneg_smul : -(η • g) = -η • g := (neg_smul η g).symm
    have hraw := neg_scaledBusemann_le I M x xStar (η • g)
    rwa [hneg_smul, ← rogdUnproj_def I M f η x] at hraw
  have hdist_step : dist xtilde x = η * ‖g‖ := by
    dsimp [xtilde]
    rw [rogdUnproj_def, dist_comm, IsHadamardManifold.dist_riemannianExp, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hη]
  have hproj_contr : dist xStar xnext ^ 2 ≤ dist xStar xtilde ^ 2 := by
    let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
    have h1 : dist xnext xStar ≤ dist xtilde xStar :=
      dist_rogdProj_le_of_mem hX_ne hX_comp hX_conv xtilde hxStar
    rw [dist_comm xnext xStar, dist_comm xtilde xStar] at h1
    nlinarith [dist_nonneg (x := xStar) (y := xnext), dist_nonneg (x := xStar) (y := xtilde)]
  rw [hdist_step, dist_comm xStar x] at hbus
  have hdiv : (-scaledBusemann I M x (η • g) xStar) / η ≤
      ((η * ‖g‖) ^ 2 + dist x xStar ^ 2 - dist xnext xStar ^ 2) / (2 * η) := by
    have hnum : -scaledBusemann I M x (η • g) xStar ≤
        ((η * ‖g‖) ^ 2 + dist x xStar ^ 2 - dist xnext xStar ^ 2) / 2 := by
      rw [dist_comm xnext xStar]
      linarith
    have h1 := div_le_div_of_nonneg_right hnum hη.le
    have h2 : (((η * ‖g‖) ^ 2 + dist x xStar ^ 2 - dist xnext xStar ^ 2) / 2) / η =
        ((η * ‖g‖) ^ 2 + dist x xStar ^ 2 - dist xnext xStar ^ 2) / (2 * η) := by
      ring
    linarith
  have hratio : -scaledBusemann I M x g xStar = (-scaledBusemann I M x (η • g) xStar) / η := by
    rw [hhom]
    field_simp [hη.ne']
  have hsplit : ((η * ‖g‖) ^ 2 + dist x xStar ^ 2 - dist xnext xStar ^ 2) / (2 * η) =
      (1 / (2 * η)) * (dist x xStar ^ 2 - dist xnext xStar ^ 2) + (η / 2) * ‖g‖ ^ 2 := by
    field_simp [hη.ne']
    ring
  linarith

/-- **Theorem 3.3 (`theoretical.tex:53-70`) — Fixed step-size regret bound
under open-neighborhood Lipschitzness**: under Assumption 3.1 and local `L`-Lipschitzness on
open neighborhoods `U_t ⊇ X`, if `f_t` is differentiable and `h-convex` for every
`t ∈ Finset.Icc 1 T`, then ROGD with constant step size `η > 0` satisfies
`Regret_T ≤ d(x_1, x^*)^2 / (2η) + η L^2 T / 2 ≤ D^2 / (2η) + η L^2 T / 2`. -/
theorem rogd_hconvex_regret_const {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : IsBoundedDiameter X D) {L : ℝ} (hL : 0 ≤ L) {f : ℕ → M → ℝ} {T : ℕ}
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∃ U : Set M, IsOpen U ∧ X ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsHConvex I M (f t))
    {η : ℝ} (hη : 0 < η) {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f (rogdIterate I M hX_ne hX_comp hX_conv f (fun _ ↦ η) x₁) xStar T ≤
      D ^ 2 / (2 * η) + η * L ^ 2 * T / 2 := by
  cases T with
  | zero =>
    rw [staticRegret_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    positivity
  | succ m =>
    set x : ℕ → M := rogdIterate I M hX_ne hX_comp hX_conv f (fun _ ↦ η) x₁
    have hstep (t : ℕ) (ht : t ∈ Finset.Icc 1 (m + 1)) :
        f t (x t) - f t xStar ≤
          (1 / (2 * η)) * (dist (x t) xStar ^ 2 - dist (x (t + 1)) xStar ^ 2) +
          η * L ^ 2 / 2 := by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have h1 := rogd_hconvex_step I M hX_ne hX_comp hX_conv
        (hf_diff t ht) (hf_conv t ht) hη (x t) hxStar
      obtain ⟨U, hU_open, hXU, hU_lip⟩ := hf_lip t ht
      have hx_mem : x t ∈ X := rogdIterate_mem I M hX_ne hX_comp hX_conv f (fun _ ↦ η) hx₁ t
      have hgrad : ‖mgradient I (f t) (x t)‖ ≤ L :=
        norm_mgradient_le_of_lipschitzOn I M hL hU_open (hXU hx_mem) (hf_diff t ht (x t)) hU_lip
      have hgrad_sq : (η / 2) * ‖mgradient I (f t) (x t)‖ ^ 2 ≤ η * L ^ 2 / 2 := by
        have hsq : ‖mgradient I (f t) (x t)‖ ^ 2 ≤ L ^ 2 := by
          nlinarith [norm_nonneg (mgradient I (f t) (x t))]
        nlinarith
      have hx_succ : x (t + 1) = rogdStep I M hX_ne hX_comp hX_conv (f t) η (x t) :=
        rogdIterate_succ_of_one_le I M hX_ne hX_comp hX_conv f (fun _ ↦ η) x₁ ht1
      rw [← hx_succ] at h1
      linarith
    have hsum : staticRegret M f x xStar (m + 1) ≤
        ∑ t ∈ Finset.Icc 1 (m + 1),
          ((1 / (2 * η)) * (dist (x t) xStar ^ 2 - dist (x (t + 1)) xStar ^ 2) +
            η * L ^ 2 / 2) := by
      rw [staticRegret_def]
      exact Finset.sum_le_sum hstep
    have htele :
        ∑ t ∈ Finset.Icc 1 (m + 1),
          (1 / (2 * η)) * (dist (x t) xStar ^ 2 - dist (x (t + 1)) xStar ^ 2) =
        (1 / (2 * η)) * (dist (x 1) xStar ^ 2 - dist (x (m + 2)) xStar ^ 2) := by
      rw [← Finset.mul_sum, sum_Icc_one_sub (fun t ↦ dist (x t) xStar ^ 2) m]
    have hdist_le : (1 / (2 * η)) * (dist (x 1) xStar ^ 2 - dist (x (m + 2)) xStar ^ 2) ≤
        D ^ 2 / (2 * η) := by
      have h1_eq : x 1 = x₁ :=
        rogdIterate_one I M hX_ne hX_comp hX_conv f (fun _ ↦ η) x₁
      have h0 : dist (x 1) xStar ^ 2 ≤ D ^ 2 := by
        rw [h1_eq]
        exact dist_sq_le_sq_of_isBoundedDiameter hD hdiam hx₁ hxStar
      have hT : 0 ≤ dist (x (m + 2)) xStar ^ 2 := sq_nonneg _
      have hpos : 0 ≤ 1 / (2 * η) := by positivity
      calc
        (1 / (2 * η)) * (dist (x 1) xStar ^ 2 - dist (x (m + 2)) xStar ^ 2) ≤
            (1 / (2 * η)) * D ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = D ^ 2 / (2 * η) := by ring
    rw [Finset.sum_add_distrib, htele, Finset.sum_const, Nat.card_Icc,
      show m + 1 + 1 - 1 = m + 1 by omega, nsmul_eq_mul] at hsum
    have hconst : ((m + 1 : ℕ) : ℝ) * (η * L ^ 2 / 2) =
        η * L ^ 2 * ((m + 1 : ℕ) : ℝ) / 2 := by ring
    linarith

/-- **Theorem 3.3 (`theoretical.tex:54-55`) — `O(√T)` regret specialization
under open-neighborhood Lipschitzness**: setting `η = 1 / √T` for `T ≥ 1` yields
`Regret_T ≤ ((D^2 + L^2) / 2) √T`. -/
theorem rogd_hconvex_regret_sqrt {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : IsBoundedDiameter X D) {L : ℝ} (hL : 0 ≤ L) {f : ℕ → M → ℝ} {T : ℕ}
    (hT : 1 ≤ T)
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∃ U : Set M, IsOpen U ∧ X ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsHConvex I M (f t))
    {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f
        (rogdIterate I M hX_ne hX_comp hX_conv f (fun _ ↦ 1 / Real.sqrt T) x₁)
        xStar T ≤
      ((D ^ 2 + L ^ 2) / 2) * Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη : 0 < 1 / Real.sqrt T := one_div_pos.mpr hsqrt_pos
  have hreg := rogd_hconvex_regret_const I M hX_ne hX_comp hX_conv hD hdiam hL
    hf_diff hf_lip hf_conv hη hx₁ hxStar
  have hsqrt_sq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  have hid : D ^ 2 / (2 * (1 / Real.sqrt T)) + (1 / Real.sqrt T) * L ^ 2 * T / 2 =
      ((D ^ 2 + L ^ 2) / 2) * Real.sqrt T := by
    have h1 : D ^ 2 / (2 * (1 / Real.sqrt T)) = (D ^ 2 / 2) * Real.sqrt T := by
      field_simp [hsqrt_pos.ne']
    have h2 : (1 / Real.sqrt T) * L ^ 2 * T / 2 = (L ^ 2 / 2) * Real.sqrt T := by
      calc
        (1 / Real.sqrt T) * L ^ 2 * T / 2 =
            (1 / Real.sqrt T) * L ^ 2 * (Real.sqrt T * Real.sqrt T) / 2 := by rw [hsqrt_sq]
        _ = (L ^ 2 / 2) * Real.sqrt T := by field_simp [hsqrt_pos.ne']
    linarith
  linarith

/-- Global `L`-Lipschitz corollary of Theorem 3.3 (`rogd_hconvex_regret_const`), obtained by taking
`U = Set.univ`. -/
theorem rogd_hconvex_regret_const_global {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : IsBoundedDiameter X D) {L : ℝ} (hL : 0 ≤ L) {f : ℕ → M → ℝ} {T : ℕ}
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∀ x y : M, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsHConvex I M (f t))
    {η : ℝ} (hη : 0 < η) {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f (rogdIterate I M hX_ne hX_comp hX_conv f (fun _ ↦ η) x₁) xStar T ≤
      D ^ 2 / (2 * η) + η * L ^ 2 * T / 2 :=
  rogd_hconvex_regret_const I M hX_ne hX_comp hX_conv hD hdiam hL hf_diff
    (fun t ht ↦ ⟨Set.univ, isOpen_univ, subset_univ X, fun x _ y _ ↦ hf_lip t ht x y⟩)
    hf_conv hη hx₁ hxStar

/-- Global `L`-Lipschitz `O(√T)` corollary of Theorem 3.3 (`rogd_hconvex_regret_sqrt`), obtained by
taking `U = Set.univ`. -/
theorem rogd_hconvex_regret_sqrt_global {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : IsBoundedDiameter X D) {L : ℝ} (hL : 0 ≤ L) {f : ℕ → M → ℝ} {T : ℕ}
    (hT : 1 ≤ T)
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∀ x y : M, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsHConvex I M (f t))
    {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f
        (rogdIterate I M hX_ne hX_comp hX_conv f (fun _ ↦ 1 / Real.sqrt T) x₁)
        xStar T ≤
      ((D ^ 2 + L ^ 2) / 2) * Real.sqrt T :=
  rogd_hconvex_regret_sqrt I M hX_ne hX_comp hX_conv hD hdiam hL hT hf_diff
    (fun t ht ↦ ⟨Set.univ, isOpen_univ, subset_univ X, fun x _ y _ ↦ hf_lip t ht x y⟩)
    hf_conv hx₁ hxStar

/-- **Per-step descent inequality for `μ`-strongly `h-convex` objectives**
(`theoretical.tex:85-101`): for `μ > 0`, `0 < η ≤ 1 / μ`, `f` differentiable and
`μ`-strongly `h-convex`, and `x^* ∈ X`,
`f(x) - f(x^*) ≤ (η / 2) ‖grad f(x)‖^2 + (1 / (2η) - μ / 2) d(x^*, x)^2 -`
`(1 / (2η)) d(x^*, x_+)^2`. -/
theorem rogd_stronglyHConvex_step {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {f : M → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf_diff : MDifferentiable I 𝓘(ℝ) f) (hf_conv : IsStronglyHConvex I M μ f)
    {η : ℝ} (hη : 0 < η) (hημ : η ≤ 1 / μ) (x : M) {xStar : M} (hxStar : xStar ∈ X) :
    f x - f xStar ≤
      (η / 2) * ‖mgradient I f x‖ ^ 2 +
      (1 / (2 * η) - μ / 2) * dist xStar x ^ 2 -
      (1 / (2 * η)) * dist xStar (rogdStep I M hX_ne hX_comp hX_conv f η x) ^ 2 := by
  set g : TangentSpace I x := mgradient I f x
  set xtilde : M := rogdUnproj I M f η x
  set x' : M := riemannianExp I M x (-(1 / μ) • g)
  set xnext : M := rogdStep I M hX_ne hX_comp hX_conv f η x
  have hsupp : -(1 / (2 * μ)) * ‖g‖ ^ 2 + (μ / 2) * dist x' xStar ^ 2 ≤ f xStar - f x := by
    simpa only [stronglyHConvexQuadratic_def, x', g] using
      hf_conv.grad_support I M hf_diff x xStar
  have hproj_contr : dist xStar xnext ^ 2 ≤ dist xStar xtilde ^ 2 := by
    let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
    have h1 : dist xnext xStar ≤ dist xtilde xStar :=
      dist_rogdProj_le_of_mem hX_ne hX_comp hX_conv xtilde hxStar
    rw [dist_comm xnext xStar, dist_comm xtilde xStar] at h1
    nlinarith [dist_nonneg (x := xStar) (y := xnext), dist_nonneg (x := xStar) (y := xtilde)]
  have hpos_coef : 0 ≤ 1 / (2 * η) := by positivity
  by_cases hg : g = 0
  · have hnorm0 : ‖g‖ = 0 := by rw [hg, norm_zero]
    have hxtilde_eq : xtilde = x := by
      dsimp [xtilde]
      rw [rogdUnproj_def]
      change riemannianExp I M x (-η • g) = x
      rw [hg, smul_zero, riemannianExp_zero]
    have hx'_eq : x' = x := by
      dsimp [x']
      rw [hg, smul_zero, riemannianExp_zero]
    rw [hnorm0, hx'_eq, dist_comm x xStar] at hsupp
    rw [hxtilde_eq] at hproj_contr
    have hdrop : (1 / (2 * η)) * dist xStar xnext ^ 2 ≤ (1 / (2 * η)) * dist xStar x ^ 2 :=
      mul_le_mul_of_nonneg_left hproj_contr hpos_coef
    rw [hnorm0]
    linarith
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hstew := stewart_ineq_riemannianExp I M xStar x (-g) hη.le hημ
    dsimp only at hstew
    have hxtilde_neg : riemannianExp I M x (η • (-g)) = xtilde := by
      dsimp [xtilde]
      rw [rogdUnproj_def, smul_neg, neg_smul]
    have hx'_neg : riemannianExp I M x ((1 / μ) • (-g)) = x' := by
      dsimp [x']
      rw [smul_neg, neg_smul]
    rw [hxtilde_neg, hx'_neg] at hstew
    have hd_xxtilde : dist xtilde x = η * ‖g‖ := by
      rw [← hxtilde_neg, dist_comm, IsHadamardManifold.dist_riemannianExp, norm_smul,
        Real.norm_of_nonneg hη.le, norm_neg]
    have hd_xx' : dist x x' = (1 / μ) * ‖g‖ := by
      rw [← hx'_neg, IsHadamardManifold.dist_riemannianExp, norm_smul,
        Real.norm_of_nonneg (one_div_pos.mpr hμ).le, norm_neg]
    have hd_xtilde_x' : dist xtilde x' = (1 / μ - η) * ‖g‖ := by
      rw [← hxtilde_neg, ← hx'_neg, dist_riemannianExp_smul_eq,
        abs_of_nonpos (sub_nonpos.mpr hημ), neg_sub, norm_neg]
    rw [hd_xxtilde, hd_xx', hd_xtilde_x'] at hstew
    have hstew_fac :
        ((dist xtilde xStar ^ 2 + (η * ‖g‖) * ((1 / μ - η) * ‖g‖)) * (1 / μ)) * ‖g‖ ≤
          (dist xStar x ^ 2 * (1 / μ - η) + dist xStar x' ^ 2 * η) * ‖g‖ := by
      linarith
    have hstew_div :
        (dist xtilde xStar ^ 2 + (η * ‖g‖) * ((1 / μ - η) * ‖g‖)) * (1 / μ) ≤
          dist xStar x ^ 2 * (1 / μ - η) + dist xStar x' ^ 2 * η :=
      le_of_mul_le_mul_right hstew_fac hg_pos
    have hscale : 0 < μ / (2 * η) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstew_div hscale.le
    have hlhs_id :
        (μ / (2 * η)) * ((dist xtilde xStar ^ 2 + (η * ‖g‖) * ((1 / μ - η) * ‖g‖)) * (1 / μ)) =
          (1 / (2 * η)) * dist xStar xtilde ^ 2 + (1 / (2 * μ) - η / 2) * ‖g‖ ^ 2 := by
      rw [dist_comm xtilde xStar]
      field_simp [hμ.ne', hη.ne']
    have hrhs_id :
        (μ / (2 * η)) * (dist xStar x ^ 2 * (1 / μ - η) + dist xStar x' ^ 2 * η) =
          (1 / (2 * η) - μ / 2) * dist xStar x ^ 2 + (μ / 2) * dist x' xStar ^ 2 := by
      rw [dist_comm xStar x']
      field_simp [hμ.ne', hη.ne']
    have hdrop : (1 / (2 * η)) * dist xStar xnext ^ 2 ≤ (1 / (2 * η)) * dist xStar xtilde ^ 2 :=
      mul_le_mul_of_nonneg_left hproj_contr hpos_coef
    linarith

/-- Harmonic sum bound `∑_{t=1}^{T} 1 / t ≤ 1 + log T` for `T ≥ 1` (`theoretical.tex:109`). -/
theorem harmonicSum_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ)) ≤ 1 + Real.log T := by
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hih := ih hm1
    have hk_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hk1_pos : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hstep_log :
        (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 := by push_cast; ring
      rw [hcast1, hcast2]
      have halg : 1 - ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) = 1 / ((m : ℝ) + 1 + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- **Theorem 3.5 (`theoretical.tex:81-111`) — Harmonic regret bound
under open-neighborhood Lipschitzness**: under Assumption 3.1 and local `L`-Lipschitzness on open
neighborhoods `U_t ⊇ X`, if `f_t` is differentiable and `μ`-strongly `h-convex` (`μ > 0`) for
every `t ∈ Finset.Icc 1 T`, then ROGD with step size `η_t = 1 / (μ t)` satisfies
`Regret_T ≤ (L^2 / (2μ)) ∑_{t=1}^T 1/t`. -/
theorem rogd_stronglyHConvex_regret_harmonic {X : Set M} (hX_ne : X.Nonempty)
    (hX_comp : IsComplete X) (hX_conv : Metric.IsGeodesicallyConvex X) {L : ℝ} (hL : 0 ≤ L)
    {μ : ℝ} (hμ : 0 < μ) {f : ℕ → M → ℝ} {T : ℕ}
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∃ U : Set M, IsOpen U ∧ X ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsStronglyHConvex I M μ (f t))
    {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f
        (rogdIterate I M hX_ne hX_comp hX_conv f
          (fun t ↦ 1 / (μ * (t : ℝ))) x₁) xStar T ≤
      (L ^ 2 / (2 * μ)) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) := by
  set η : ℕ → ℝ := fun t ↦ 1 / (μ * (t : ℝ))
  set x : ℕ → M := rogdIterate I M hX_ne hX_comp hX_conv f η x₁
  cases T with
  | zero =>
    rw [staticRegret_def, Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.sum_empty, mul_zero, le_refl]
  | succ m =>
    have hstep (t : ℕ) (ht : t ∈ Finset.Icc 1 (m + 1)) :
        f t (x t) - f t xStar ≤
          ((L ^ 2 / (2 * μ)) * ((1 : ℝ) / (t : ℝ))) +
          ((μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x t) ^ 2 -
            (μ * (t : ℝ) / 2) * dist xStar (x (t + 1)) ^ 2) := by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have h1_le_t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hη_pos : 0 < η t := one_div_pos.mpr (mul_pos hμ ht_pos)
      have hη_le : η t ≤ 1 / μ := by
        dsimp [η]
        rw [div_le_div_iff₀ (mul_pos hμ ht_pos) hμ]
        nlinarith
      have h1 := rogd_stronglyHConvex_step I M hX_ne hX_comp hX_conv hμ
        (hf_diff t ht) (hf_conv t ht) hη_pos hη_le (x t) hxStar
      obtain ⟨U, hU_open, hXU, hU_lip⟩ := hf_lip t ht
      have hx_mem : x t ∈ X := rogdIterate_mem I M hX_ne hX_comp hX_conv f η hx₁ t
      have hgrad : ‖mgradient I (f t) (x t)‖ ≤ L :=
        norm_mgradient_le_of_lipschitzOn I M hL hU_open (hXU hx_mem) (hf_diff t ht (x t)) hU_lip
      have hgrad_sq : (η t / 2) * ‖mgradient I (f t) (x t)‖ ^ 2 ≤
          (L ^ 2 / (2 * μ)) * ((1 : ℝ) / (t : ℝ)) := by
        have hsq : ‖mgradient I (f t) (x t)‖ ^ 2 ≤ L ^ 2 := by
          nlinarith [norm_nonneg (mgradient I (f t) (x t))]
        have hid : (η t / 2) * L ^ 2 = (L ^ 2 / (2 * μ)) * ((1 : ℝ) / (t : ℝ)) := by
          dsimp [η]
          field_simp [hμ.ne', ht_pos.ne']
        calc
          (η t / 2) * ‖mgradient I (f t) (x t)‖ ^ 2 ≤ (η t / 2) * L ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (L ^ 2 / (2 * μ)) * ((1 : ℝ) / (t : ℝ)) := hid
      have hc1 : 1 / (2 * η t) - μ / 2 = μ * ((t - 1 : ℕ) : ℝ) / 2 := by
        dsimp [η]
        rw [Nat.cast_sub ht1]
        field_simp [hμ.ne', ht_pos.ne']
        ring
      have hc2 : 1 / (2 * η t) = μ * (t : ℝ) / 2 := by
        dsimp [η]
        field_simp [hμ.ne', ht_pos.ne']
      have hx_succ : x (t + 1) = rogdStep I M hX_ne hX_comp hX_conv (f t) (η t) (x t) :=
        rogdIterate_succ_of_one_le I M hX_ne hX_comp hX_conv f η x₁ ht1
      rw [← hx_succ, hc1, hc2] at h1
      linarith
    have hsum : staticRegret M f x xStar (m + 1) ≤
        ∑ t ∈ Finset.Icc 1 (m + 1),
          (((L ^ 2 / (2 * μ)) * ((1 : ℝ) / (t : ℝ))) +
            ((μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x t) ^ 2 -
              (μ * (t : ℝ) / 2) * dist xStar (x (t + 1)) ^ 2)) := by
      rw [staticRegret_def]
      exact Finset.sum_le_sum hstep
    have htele :
        ∑ t ∈ Finset.Icc 1 (m + 1),
          ((μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x t) ^ 2 -
            (μ * (t : ℝ) / 2) * dist xStar (x (t + 1)) ^ 2) =
        (μ * ((1 - 1 : ℕ) : ℝ) / 2) * dist xStar (x 1) ^ 2 -
          (μ * ((m + 2 - 1 : ℕ) : ℝ) / 2) * dist xStar (x (m + 2)) ^ 2 :=
      sum_Icc_one_sub (fun t ↦ (μ * ((t - 1 : ℕ) : ℝ) / 2) * dist xStar (x t) ^ 2) m
    have htele_le :
        (μ * ((1 - 1 : ℕ) : ℝ) / 2) * dist xStar (x 1) ^ 2 -
          (μ * ((m + 2 - 1 : ℕ) : ℝ) / 2) * dist xStar (x (m + 2)) ^ 2 ≤ 0 := by
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, zero_mul, zero_sub, neg_nonpos]
      positivity
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele] at hsum
    linarith

/-- **Theorem 3.5 (`theoretical.tex:81-111`) — `O(log T)` regret bound
under open-neighborhood Lipschitzness**: under Assumption 3.1 and local `L`-Lipschitzness on open
neighborhoods `U_t ⊇ X`, if `f_t` is differentiable and `μ`-strongly `h-convex` (`μ > 0`) for
every `t ∈ Finset.Icc 1 T` with `T ≥ 1`, then ROGD with step size `η_t = 1 / (μ t)` satisfies
`Regret_T ≤ (L^2 / (2μ))(1 + log T)`. -/
theorem rogd_stronglyHConvex_regret_log {X : Set M} (hX_ne : X.Nonempty) (hX_comp : IsComplete X)
    (hX_conv : Metric.IsGeodesicallyConvex X) {L : ℝ} (hL : 0 ≤ L) {μ : ℝ} (hμ : 0 < μ)
    {f : ℕ → M → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hf_diff : ∀ t ∈ Finset.Icc 1 T, MDifferentiable I 𝓘(ℝ) (f t))
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∃ U : Set M, IsOpen U ∧ X ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsStronglyHConvex I M μ (f t))
    {x₁ xStar : M} (hx₁ : x₁ ∈ X) (hxStar : xStar ∈ X) :
    staticRegret M f
        (rogdIterate I M hX_ne hX_comp hX_conv f
          (fun t ↦ 1 / (μ * (t : ℝ))) x₁) xStar T ≤
      (L ^ 2 / (2 * μ)) * (1 + Real.log T) := by
  have hharm := rogd_stronglyHConvex_regret_harmonic I M hX_ne hX_comp hX_conv hL hμ
    hf_diff hf_lip hf_conv hx₁ hxStar
  have hlog := harmonicSum_le_one_add_log hT
  have hcoef : 0 ≤ L ^ 2 / (2 * μ) := by positivity
  calc
    staticRegret M f
        (rogdIterate I M hX_ne hX_comp hX_conv f
          (fun t ↦ 1 / (μ * (t : ℝ))) x₁) xStar T ≤
      (L ^ 2 / (2 * μ)) * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) := hharm
    _ ≤ (L ^ 2 / (2 * μ)) * (1 + Real.log T) := mul_le_mul_of_nonneg_left hlog hcoef

/-- **Incompatibility of global Lipschitzness and strong `h-convexity` in Theorem 3.5**:
on any nontrivial Hadamard manifold `M`, for `T ≥ 1`, no loss sequence `f` satisfies
both global `L`-Lipschitz continuity and `μ`-strong `h-convexity` across
`t ∈ Finset.Icc 1 T`. -/
theorem not_rogd_stronglyHConvex_global_lipschitz [Nontrivial M]
    {L μ : ℝ} {f : ℕ → M → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∀ x y : M, |f t x - f t y| ≤ L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T, IsStronglyHConvex I M μ (f t)) : False :=
  have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  not_isStronglyHConvex_and_lipschitz I M (hf_conv 1 h1) (hf_lip 1 h1)

end ROGD

section JointWitness

/-- Concrete 2D Euclidean specialization of `not_rogd_stronglyHConvex_global_lipschitz`:
for `T ≥ 1`, `EuclideanSpace ℝ (Fin 2)` admits no loss sequence satisfying both global
`L`-Lipschitz continuity and `μ`-strong `h-convexity`. -/
theorem not_rogd_stronglyHConvex_global_lipschitz_euclidean
    {L μ : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hf_lip : ∀ t ∈ Finset.Icc 1 T, ∀ x y : EuclideanSpace ℝ (Fin 2), |f t x - f t y| ≤
      L * dist x y)
    (hf_conv : ∀ t ∈ Finset.Icc 1 T,
      IsStronglyHConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) μ (f t)) :
    False :=
  not_rogd_stronglyHConvex_global_lipschitz 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) hT hf_lip hf_conv

private lemma isBoundedDiameter_closedBall_one {M : Type*} [MetricSpace M] (p : M) :
    IsBoundedDiameter (Metric.closedBall p 1) 2 := by
  intro x hx y hy
  rw [Metric.mem_closedBall] at hx hy
  calc
    dist x y ≤ dist x p + dist p y := dist_triangle x p y
    _ = dist x p + dist y p := by rw [dist_comm p y]
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

/-- Concrete joint non-vacuity check for Theorem 3.3 (`rogd_hconvex_regret_sqrt_global`) on
`EuclideanSpace ℝ (Fin 2)` with feasible set `X = closedBall 0 1` (diameter `D = 2`) and nonzero
`1`-Lipschitz `h-convex` linear loss `f_t(x) = ⟪a, x⟫` (`‖a‖ = 1`), yielding the explicit bound
`((2^2 + 1^2) / 2) √T`. -/
theorem rogd_euclidean_joint_witness (T : ℕ) (hT : 1 ≤ T) :
    let E := EuclideanSpace ℝ (Fin 2)
    let I := 𝓘(ℝ, E)
    let X : Set E := Metric.closedBall (0 : E) 1
    let a : E := WithLp.toLp 2 ![1, 0]
    let f : ℕ → E → ℝ := fun _ x ↦ inner ℝ a x
    have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hX_comp : IsComplete X := Metric.isClosed_closedBall.isComplete
    have hX_conv : Metric.IsGeodesicallyConvex X := Metric.isGeodesicallyConvex_closedBall 0 1
    staticRegret E f
      (rogdIterate I E hX_ne hX_comp hX_conv f (fun _ ↦ 1 / Real.sqrt T) 0)
      0 T ≤ ((2 ^ 2 + 1 ^ 2) / 2) * Real.sqrt T := by
  intro E I X a f hX_ne hX_comp hX_conv
  have ha_norm : ‖a‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [a]
  refine rogd_hconvex_regret_sqrt_global I E hX_ne hX_comp hX_conv (D := 2) (by norm_num)
    (isBoundedDiameter_closedBall_one (0 : E)) (L := 1) zero_le_one hT
    (fun _ _ ↦ ((innerSL ℝ a).contMDiff.of_le le_top).mdifferentiable one_ne_zero)
    (fun _ _ x y ↦ ?_)
    (fun _ _ ↦ isHConvex_inner a)
    (Metric.mem_closedBall_self zero_le_one)
    (Metric.mem_closedBall_self zero_le_one)
  dsimp [f]
  rw [← inner_sub_right]
  calc
    |inner ℝ a (x - y)| ≤ ‖a‖ * ‖x - y‖ := abs_real_inner_le_norm a (x - y)
    _ = 1 * dist x y := by rw [ha_norm, dist_eq_norm]

private lemma half_dist_sq_lipschitzOn_ball_two {M : Type*} [MetricSpace M] (p : M) :
    ∀ x ∈ Metric.ball p 2, ∀ y ∈ Metric.ball p 2,
      |(1 / 2 : ℝ) * dist x p ^ 2 - (1 / 2 : ℝ) * dist y p ^ 2| ≤ 2 * dist x y := by
  intro x hx y hy
  have hx_lt : dist x p < 2 := Metric.mem_ball.mp hx
  have hy_lt : dist y p < 2 := Metric.mem_ball.mp hy
  have hfact : (1 / 2 : ℝ) * dist x p ^ 2 - (1 / 2 : ℝ) * dist y p ^ 2 =
      ((1 / 2 : ℝ) * (dist x p + dist y p)) * (dist x p - dist y p) := by ring
  rw [hfact, abs_mul]
  have hsum_nonneg : 0 ≤ (1 / 2 : ℝ) * (dist x p + dist y p) :=
    mul_nonneg (by norm_num) (add_nonneg dist_nonneg dist_nonneg)
  rw [abs_of_nonneg hsum_nonneg]
  have hsum_le : (1 / 2 : ℝ) * (dist x p + dist y p) ≤ 2 := by linarith
  have hdiff_le : |dist x p - dist y p| ≤ dist x y := abs_dist_sub_le x y p
  exact mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by norm_num)

private lemma half_dist_sq_mdifferentiable_fin2 :
    MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * dist x 0 ^ 2) :=
  (contMDiff_half_dist_sq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    0).mdifferentiable (by decide)

private lemma half_dist_sq_stronglyHConvex_fin2 :
    IsStronglyHConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * dist x 0 ^ 2) :=
  isStronglyHConvex_half_dist_sq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0

/-- Concrete joint non-vacuity check for Theorem 3.5 (`rogd_stronglyHConvex_regret_log`) on
`EuclideanSpace ℝ (Fin 2)` with feasible set `X = closedBall 0 1`, open Lipschitz neighborhood
`U = ball 0 2` (`L = 2`), `1`-strongly `h-convex` half-squared distance loss
`f_t(x) = (1 / 2) d(x, 0)^2`, `x₁ = (1, 0) ∈ X`, and comparator `x^* = 0 ∈ X` (`x₁ ≠ x^*`):
verifies that all localized Theorem 3.5 hypotheses hold jointly and yield the logarithmic regret
bound `(2^2 / (2 * 1)) * (1 + log T)`. -/
theorem rogd_stronglyHConvex_euclidean_joint_witness (T : ℕ) (hT : 1 ≤ T) :
    let E := EuclideanSpace ℝ (Fin 2)
    let I := 𝓘(ℝ, E)
    let X : Set E := Metric.closedBall (0 : E) 1
    let f : ℕ → E → ℝ := fun _ x ↦ (1 / 2 : ℝ) * dist x 0 ^ 2
    let x₁ : E := WithLp.toLp 2 ![1, 0]
    have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hX_comp : IsComplete X := Metric.isClosed_closedBall.isComplete
    have hX_conv : Metric.IsGeodesicallyConvex X := Metric.isGeodesicallyConvex_closedBall 0 1
    x₁ ≠ 0 ∧ x₁ ∈ X ∧ (0 : E) ∈ X ∧
      staticRegret E f
        (rogdIterate I E hX_ne hX_comp hX_conv f
          (fun t ↦ 1 / (1 * (t : ℝ))) x₁)
        0 T ≤ (2 ^ 2 / (2 * 1)) * (1 + Real.log T) := by
  intro E I X f x₁ hX_ne hX_comp hX_conv
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [x₁]
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₁_norm
    norm_num at hx₁_norm
  have hx₁_mem : x₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx₁_norm.le
  have hxStar_mem : (0 : E) ∈ X := Metric.mem_closedBall_self zero_le_one
  refine ⟨hx₁_ne, hx₁_mem, hxStar_mem, ?_⟩
  exact rogd_stronglyHConvex_regret_log I E hX_ne hX_comp hX_conv (L := 2) (by norm_num) (μ := 1)
    one_pos hT
    (fun _ _ ↦ half_dist_sq_mdifferentiable_fin2)
    (fun _ _ ↦ ⟨Metric.ball (0 : E) 2, Metric.isOpen_ball,
      Metric.closedBall_subset_ball (by norm_num), half_dist_sq_lipschitzOn_ball_two (0 : E)⟩)
    (fun _ _ ↦ half_dist_sq_stronglyHConvex_fin2)
    hx₁_mem hxStar_mem

/-- Curved hyperbolic joint non-vacuity check for both Theorem 3.5
(`rogd_stronglyHConvex_regret_log`)
and Theorem 3.3 (`rogd_hconvex_regret_sqrt`) on the negatively curved Hadamard manifold
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (sectional curvature `-1 < 0`), with feasible set
`X = closedBall p 1`, open Lipschitz neighborhood `U = ball p 2` (`L = 2`), half-squared distance
loss `f_t(x) = (1 / 2) d(x, p)^2`, unit-step initial iterate `x₁ = Exp_p(w)` (`d(x₁, p) = 1`),
and comparator `p ∈ X`. -/
theorem rogd_stronglyHConvex_hyperbolic_joint_witness (T : ℕ) (hT : 1 ≤ T) :
    let M := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    let _ : MetricSpace M := MetricSpace.ofRiemannianMetric J M
    let _ : CompleteSpace M := UpperHalfSpace.completeSpace_of_riemannianMetric
    let _ : IsHadamardManifold J M := isHadamardManifold_upperHalfSpace
    let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold J M
    let p : M := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    let e₀ : TangentSpace J p := (tangentSpaceCastModel J p).symm (WithLp.toLp 2 (0, 1))
    let w : TangentSpace J p := ‖e₀‖⁻¹ • e₀
    let x₁ : M := riemannianExp J M p w
    let X : Set M := Metric.closedBall p 1
    let f : ℕ → M → ℝ := fun _ x ↦ (1 / 2 : ℝ) * dist x p ^ 2
    have hX_ne : X.Nonempty := ⟨p, Metric.mem_closedBall_self zero_le_one⟩
    have hX_comp : IsComplete X := Metric.isClosed_closedBall.isComplete
    have hX_conv : Metric.IsGeodesicallyConvex X := Metric.isGeodesicallyConvex_closedBall p 1
    x₁ ≠ p ∧ x₁ ∈ X ∧ p ∈ X ∧
      (∃ u v : TangentSpace J p, LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection J M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) p u v = -1 ∧
        (leviCivitaConnection J M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection J) p u v < 0) ∧
      staticRegret M f
        (rogdIterate J M hX_ne hX_comp hX_conv f (fun t ↦ 1 / (1 * (t : ℝ))) x₁)
        p T ≤ (2 ^ 2 / (2 * 1)) * (1 + Real.log T) ∧
      staticRegret M f
        (rogdIterate J M hX_ne hX_comp hX_conv f (fun _ ↦ 1 / Real.sqrt T) x₁)
        p T ≤ ((2 ^ 2 + 2 ^ 2) / 2) * Real.sqrt T := by
  intro M J _ _ _ _ p e₀ w x₁ X f hX_ne hX_comp hX_conv
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hmap := congrArg (tangentSpaceCastModel J p) h0
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, e₀] at hmap
    have hsnd := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) ↦ z.snd) hmap
    simp only [WithLp.toLp_snd, WithLp.zero_snd] at hsnd
    norm_num at hsnd
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
  have hx₁_dist : dist x₁ p = 1 := by
    dsimp [x₁]
    rw [dist_comm, IsHadamardManifold.dist_riemannianExp, hw_norm]
  have hx₁_ne : x₁ ≠ p := by
    intro h
    rw [h, dist_self] at hx₁_dist
    norm_num at hx₁_dist
  have hx₁_mem : x₁ ∈ X := Metric.mem_closedBall.mpr hx₁_dist.le
  have hp_mem : p ∈ X := Metric.mem_closedBall_self zero_le_one
  have hf_diff : MDifferentiable J 𝓘(ℝ) (fun x : M ↦ (1 / 2 : ℝ) * dist x p ^ 2) :=
    (contMDiff_half_dist_sq J M p).mdifferentiable (by decide)
  have hf_lip : ∀ t ∈ Finset.Icc 1 T, ∃ U : Set M, IsOpen U ∧ X ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f t x - f t y| ≤ 2 * dist x y := fun _ _ ↦
    ⟨Metric.ball p 2, Metric.isOpen_ball, Metric.closedBall_subset_ball (by norm_num),
      half_dist_sq_lipschitzOn_ball_two p⟩
  refine ⟨hx₁_ne, hx₁_mem, hp_mem, upperHalfSpace_fin_one_hadamard_curved_witness.2, ?_, ?_⟩
  · exact rogd_stronglyHConvex_regret_log J M hX_ne hX_comp hX_conv (L := 2) (by norm_num) (μ := 1)
      one_pos hT (fun _ _ ↦ hf_diff) hf_lip
      (fun _ _ ↦ isStronglyHConvex_half_dist_sq J M p) hx₁_mem hp_mem
  · exact rogd_hconvex_regret_sqrt J M hX_ne hX_comp hX_conv (D := 2) (by norm_num)
      (isBoundedDiameter_closedBall_one p) (L := 2) (by norm_num) hT
      (fun _ _ ↦ hf_diff) hf_lip (fun _ _ ↦ isHConvex_half_dist_sq J M p) hx₁_mem hp_mem

end JointWitness

end Papers.arxiv_2509_11236
