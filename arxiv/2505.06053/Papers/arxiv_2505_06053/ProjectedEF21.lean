module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.AlgorithmDefs

/-!
# Projected-EF21 Dynamics, Oracles, Descent, and Distortion Contraction

Formalization of the dynamics, oracle assumptions, one-step projected descent lemma, and gradient
distortion contraction from Appendix C ("Convergence Upper Bound for EF21 in Smooth Convex
Setting") of `arXiv:2505.06053v1` (Lyapunov recursion and Theorem C.1
convergence rates live in `ProjectedEF21Rates.lean`):

1. **Projected-EF21 dynamics and smooth convex oracles**: Euclidean projection operator predicate
   `IsEuclideanProjOn` (with variational characterization and bridge to `Optimization.metricProj`),
   Projected-EF21 one-step update `projEF21Step` and iterate trajectory `projEF21Iter`,
   constrained $L$-smooth convex oracle predicate `IsLSmoothConvexOn`, quadratic-mean smoothness
   constant `projEF21QuadMeanL`, Remark C.2 comparing arithmetic and quadratic means of $L_i$, and
   smoothness/convexity of the distributed objective `distAverage`.
2. **One-step projected descent lemma**: average gradient distortion
   `projEF21Distortion`, the three-point projection inequality `IsEuclideanProjOn.three_point_ineq`,
   and the one-step descent inequality `projEF21_one_step_descent`.
3. **Distortion contraction**: per-worker and averaged gradient
   distortion contraction (`projEF21Distortion_worker_step_le`, `projEF21Distortion_step_le`).

All declarations live in `namespace Papers.arxiv_2505_06053`.

## Main declarations

- **Euclidean projection and Projected-EF21 dynamics**:
  `IsEuclideanProjOn`, `isEuclideanProjOn_def`, `isEuclideanProjOn_iff`, `isEuclideanProjOn_univ`,
  `isEuclideanProjOn_metricProj`, `IsEuclideanProjOn.eq_metricProj`,
  `IsEuclideanProjOn.three_point_ineq`, `projEF21Step`, `projEF21Step_def`, `projEF21Step_x`,
  `projEF21Step_v`, `projEF21Iter`, `projEF21Iter_zero`, `projEF21Iter_succ`, `projEF21Iter_x_mem`.
- **Constrained $L$-smooth oracles, convexity, and quadratic-mean smoothness**:
  `IsLSmoothOn`, `isLSmoothOn_def`, `isLSmoothOn_iff`, `distAverage_isLSmoothOn`,
  `distAverage_isLSmoothConvexOn`, `IsLSmoothConvexOn`, `isLSmoothConvexOn_def`,
  `isLSmoothConvexOn_iff`, `IsLSmoothConvexOn.isLSmoothOn`, `IsLSmoothConvexOn.convexOn`,
  `projEF21QuadMeanL`, `projEF21QuadMeanL_def`, `projEF21_arithMean_le_quadMeanL`,
  `IsLSmoothConvexOn.distAverage`.
- **One-step descent and distortion contraction**:
  `projEF21Distortion`, `projEF21Distortion_def`, `projEF21Distortion_nonneg`,
  `norm_ef21AvgEst_sub_sq_le_projEF21Distortion`, `projEF21_one_step_descent`,
  `projEF21Distortion_worker_step_le`, `projEF21Distortion_step_le`.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`, Appendix C, lines 669–740):

- `\label{eq:Proj_EF21_Proj}` (lines 671–678): `IsEuclideanProjOn`, `projEF21Step`,
  `projEF21Iter`.
- Remark C.2 (lines 691–693): `projEF21QuadMeanL`, `projEF21_arithMean_le_quadMeanL`,
  `distAverage_isLSmoothOn`, `distAverage_isLSmoothConvexOn`, `IsLSmoothConvexOn.distAverage`.
- `\label{eq:HC_descent}` (lines 700–727): `IsEuclideanProjOn.three_point_ineq`,
  `projEF21_one_step_descent`.
- `\label{eq:ef21_recursion}` (lines 728–739): `projEF21Distortion_worker_step_le`,
  `projEF21Distortion_step_le`.
-/

@[expose] public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Euclidean projection, Projected-EF21 dynamics, and smooth convex oracles -/

section EuclideanProjection

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational characterization of a Euclidean projection operator $\Pi_{\mathcal{X}} : E \to E$
onto $\mathcal{X} \subseteq E$: for every $y \in E$, $\Pi_{\mathcal{X}}(y) \in \mathcal{X}$ and
$\langle y - \Pi_{\mathcal{X}}(y), z - \Pi_{\mathcal{X}}(y) \rangle \le 0$ for all
$z \in \mathcal{X}$. -/
def IsEuclideanProjOn (X : Set E) (proj : E → E) : Prop :=
  ∀ y : E, proj y ∈ X ∧ ∀ z ∈ X, ⟪y - proj y, z - proj y⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsEuclideanProjOn`. -/
theorem isEuclideanProjOn_def (X : Set E) (proj : E → E) :
    IsEuclideanProjOn X proj =
      (∀ y : E, proj y ∈ X ∧ ∀ z ∈ X, ⟪y - proj y, z - proj y⟫_ℝ ≤ 0) := rfl

@[simp, grind =] theorem isEuclideanProjOn_iff {X : Set E} {proj : E → E} :
    IsEuclideanProjOn X proj ↔
      ∀ y : E, proj y ∈ X ∧ ∀ z ∈ X, ⟪y - proj y, z - proj y⟫_ℝ ≤ 0 := Iff.rfl

/-- Every point in the image of a Euclidean projection onto $X$ belongs to $X$. -/
theorem IsEuclideanProjOn.mem {X : Set E} {proj : E → E}
    (h : IsEuclideanProjOn X proj) (y : E) : proj y ∈ X := (h y).1

/-- Obtuse-angle variational inequality for a Euclidean projection onto $X$. -/
theorem IsEuclideanProjOn.inner_le_zero {X : Set E} {proj : E → E}
    (h : IsEuclideanProjOn X proj) (y : E) {z : E} (hz : z ∈ X) :
    ⟪y - proj y, z - proj y⟫_ℝ ≤ 0 := (h y).2 z hz

/-- The identity map is a Euclidean projection onto `Set.univ`. -/
theorem isEuclideanProjOn_univ : IsEuclideanProjOn (Set.univ : Set E) id :=
  fun y ↦ ⟨Set.mem_univ y, fun z _ ↦ by simp⟩

/-- Three-point variational inequality for a projected step
$x^{t+1} = \Pi_{\mathcal{X}}(x^t - \gamma v^t)$ with $\gamma > 0$ and reference point
$z \in \mathcal{X}$ (`arXiv:2505.06053v1`, Appendix C, lines 702–704):
$\langle v, x^{t+1} - x \rangle + \frac{1}{2\gamma} \|x^{t+1} - x\|^2 \le
  \frac{1}{2\gamma} \|x - z\|^2 - \frac{1}{2\gamma} \|x^{t+1} - z\|^2 + \langle v, z - x \rangle$.
-/
theorem IsEuclideanProjOn.three_point_ineq {X : Set E} {proj : E → E}
    (hproj : IsEuclideanProjOn X proj) (x v : E) {γ : ℝ} (hγ : 0 < γ) {z : E} (hz : z ∈ X) :
    let xNext := proj (x - γ • v)
    ⟪v, xNext - x⟫_ℝ + (2 * γ)⁻¹ * ‖xNext - x‖ ^ 2 ≤
      (2 * γ)⁻¹ * ‖x - z‖ ^ 2 - (2 * γ)⁻¹ * ‖xNext - z‖ ^ 2 + ⟪v, z - x⟫_ℝ := by
  intro xNext
  have hvi : ⟪(x - γ • v) - xNext, z - xNext⟫_ℝ ≤ 0 := hproj.inner_le_zero (x - γ • v) hz
  have hsplit : ⟪(x - γ • v) - xNext, z - xNext⟫_ℝ =
      ⟪x - xNext, z - xNext⟫_ℝ - γ * (⟪v, z - x⟫_ℝ - ⟪v, xNext - x⟫_ℝ) := by
    rw [show (x - γ • v) - xNext = (x - xNext) - γ • v by abel,
      inner_sub_left, real_inner_smul_left,
      show ⟪v, z - xNext⟫_ℝ = ⟪v, z - x⟫_ℝ - ⟪v, xNext - x⟫_ℝ by
        rw [show z - xNext = (z - x) - (xNext - x) by abel, inner_sub_right]]
  have hcos : 2 * ⟪x - xNext, z - xNext⟫_ℝ =
      ‖xNext - x‖ ^ 2 + ‖xNext - z‖ ^ 2 - ‖x - z‖ ^ 2 := by
    have hns := norm_sub_sq_real (x - xNext) (z - xNext)
    rw [show (x - xNext) - (z - xNext) = x - z by abel,
      norm_sub_rev x xNext, norm_sub_rev z xNext] at hns
    linarith
  have hcomb : 2 * γ * (⟪v, xNext - x⟫_ℝ - ⟪v, z - x⟫_ℝ) + ‖xNext - x‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - ‖xNext - z‖ ^ 2 := by linarith
  have h2γ : 0 < 2 * γ := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb h2γ.le
  have hlhs : (2 * γ * (⟪v, xNext - x⟫_ℝ - ⟪v, z - x⟫_ℝ) + ‖xNext - x‖ ^ 2) / (2 * γ) =
      ⟪v, xNext - x⟫_ℝ - ⟪v, z - x⟫_ℝ + (2 * γ)⁻¹ * ‖xNext - x‖ ^ 2 := by
    field_simp [h2γ.ne']
  have hrhs : (‖x - z‖ ^ 2 - ‖xNext - z‖ ^ 2) / (2 * γ) =
      (2 * γ)⁻¹ * ‖x - z‖ ^ 2 - (2 * γ)⁻¹ * ‖xNext - z‖ ^ 2 := by
    field_simp [h2γ.ne']
  linarith

end EuclideanProjection

section MetricProjBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a nonempty closed convex set $X \subseteq H$ in a complete real inner product space,
`Optimization.metricProj X` satisfies `IsEuclideanProjOn X`. -/
theorem isEuclideanProjOn_metricProj {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) : IsEuclideanProjOn X (metricProj X) :=
  fun y ↦ ⟨metricProj_mem hne hclosed hconv y,
    fun _ hz ↦ inner_sub_metricProj_le_zero hne hclosed hconv y hz⟩

/-- Any operator satisfying `IsEuclideanProjOn X` on a closed convex subset $X \subseteq H$ of a
complete real inner product space coincides with `Optimization.metricProj X`. -/
theorem IsEuclideanProjOn.eq_metricProj {X : Set H} {proj : H → H}
    (h : IsEuclideanProjOn X proj) (hclosed : IsClosed X) (hconv : Convex ℝ X) (y : H) :
    proj y = metricProj X y :=
  (eq_metricProj_iff ⟨proj y, h.mem y⟩ hclosed hconv).mpr (h y)

end MetricProjBridge

section ProjEF21Dynamics

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single iteration of `Projected-EF21` (`\label{eq:Proj_EF21_Proj}`, lines 671–678):
$x^{t+1} = \Pi_{\mathcal{X}}(x^t - \gamma v^t)$ where $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$,
followed by $v_i^{t+1} = v_i^t + \mathcal{C}_i(\nabla f_i(x^{t+1}) - v_i^t)$. -/
noncomputable def projEF21Step (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s : EF21State n E) : EF21State n E :=
  let xNext := proj (s.x - γ • ef21AvgEst s)
  ⟨xNext, fun i ↦ s.v i + C i (gradF i xNext - s.v i)⟩

/-- Definitional unfolding of `projEF21Step`. -/
theorem projEF21Step_def (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s : EF21State n E) :
    projEF21Step n γ proj C gradF s =
      ⟨proj (s.x - γ • ef21AvgEst s),
        fun i ↦ s.v i + C i (gradF i (proj (s.x - γ • ef21AvgEst s)) - s.v i)⟩ := rfl

@[simp, grind =] theorem projEF21Step_x (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s : EF21State n E) :
    (projEF21Step n γ proj C gradF s).x = proj (s.x - γ • ef21AvgEst s) := rfl

@[simp, grind =] theorem projEF21Step_v (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s : EF21State n E) (i : Fin n) :
    (projEF21Step n γ proj C gradF s).v i =
      s.v i + C i (gradF i (projEF21Step n γ proj C gradF s).x - s.v i) := rfl

/-- State trajectory $(x^t, v^t)$ of `Projected-EF21` starting from initial state `s0`. -/
noncomputable def projEF21Iter (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s0 : EF21State n E) : ℕ → EF21State n E
  | 0 => s0
  | t + 1 => projEF21Step n γ proj C gradF (projEF21Iter n γ proj C gradF s0 t)

@[simp, grind =] theorem projEF21Iter_zero (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s0 : EF21State n E) :
    projEF21Iter n γ proj C gradF s0 0 = s0 := rfl

@[simp, grind =] theorem projEF21Iter_succ (n : ℕ) (γ : ℝ) (proj : E → E) (C : Fin n → E → E)
    (gradF : Fin n → E → E) (s0 : EF21State n E) (t : ℕ) :
    projEF21Iter n γ proj C gradF s0 (t + 1) =
      projEF21Step n γ proj C gradF (projEF21Iter n γ proj C gradF s0 t) := rfl

/-- When `proj` is a Euclidean projection onto $X$, every `projEF21Step` model update belongs to
$X$. -/
theorem projEF21Step_x_mem {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} {proj : F → F} (hproj : IsEuclideanProjOn X proj)
    (n : ℕ) (γ : ℝ) (C : Fin n → F → F) (gradF : Fin n → F → F) (s : EF21State n F) :
    (projEF21Step n γ proj C gradF s).x ∈ X :=
  hproj.mem _

/-- When `proj` is a Euclidean projection onto $X$ and $x^0 \in X$, every iterate $x^t$ of
`projEF21Iter` belongs to $X$. -/
theorem projEF21Iter_x_mem {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} {proj : F → F} (hproj : IsEuclideanProjOn X proj)
    (n : ℕ) (γ : ℝ) (C : Fin n → F → F) (gradF : Fin n → F → F) {s0 : EF21State n F}
    (hx0 : s0.x ∈ X) (t : ℕ) :
    (projEF21Iter n γ proj C gradF s0 t).x ∈ X := by
  induction t with
  | zero => exact hx0
  | succ m _ => exact hproj.mem _

end ProjEF21Dynamics

section SmoothConvexOracles

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constrained $L$-smoothness of $(f, \nabla f)$ on $\mathcal{X} \subseteq E$ (without requiring
$f$ itself to be convex): $0 \le L$, $\nabla f$ is $L$-Lipschitz on $\mathcal{X}$, and for all
$x, y \in \mathcal{X}$ the quadratic upper bound
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ holds. -/
def IsLSmoothOn (X : Set E) (L : ℝ) (f : E → ℝ) (gradF : E → E) : Prop :=
  0 ≤ L ∧
  (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
  (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)

/-- Definitional unfolding of `IsLSmoothOn`. -/
theorem isLSmoothOn_def (X : Set E) (L : ℝ) (f : E → ℝ) (gradF : E → E) :
    IsLSmoothOn X L f gradF =
      (0 ≤ L ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)) := rfl

@[simp, grind =] theorem isLSmoothOn_iff {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E} :
    IsLSmoothOn X L f gradF ↔
      0 ≤ L ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := Iff.rfl

/-- Nonnegativity of the smoothness constant $L$. -/
theorem IsLSmoothOn.nonneg {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothOn X L f gradF) : 0 ≤ L := h.1

/-- $L$-Lipschitz gradient bound on $X$. -/
theorem IsLSmoothOn.norm_grad_sub_le {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothOn X L f gradF) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖gradF x - gradF y‖ ≤ L * ‖x - y‖ := h.2.1 x hx y hy

/-- Smoothness quadratic upper bound
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ on $X$. -/
theorem IsLSmoothOn.smooth_upper {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothOn X L f gradF) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := h.2.2 x hx y hy

/-- Constrained $L$-smoothness and convexity of $(f, \nabla f)$ on $\mathcal{X} \subseteq E$:
$0 \le L$, $\nabla f$ is $L$-Lipschitz on $\mathcal{X}$, and for all $x, y \in \mathcal{X}$ the
first-order convexity lower bound $f(x) + \langle \nabla f(x), y - x \rangle \le f(y)$ and the
$L$-smoothness quadratic upper bound
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ hold. -/
def IsLSmoothConvexOn (X : Set E) (L : ℝ) (f : E → ℝ) (gradF : E → E) : Prop :=
  0 ≤ L ∧
  (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
  (∀ x ∈ X, ∀ y ∈ X, f x + ⟪gradF x, y - x⟫_ℝ ≤ f y) ∧
  (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)

/-- Definitional unfolding of `IsLSmoothConvexOn`. -/
theorem isLSmoothConvexOn_def (X : Set E) (L : ℝ) (f : E → ℝ) (gradF : E → E) :
    IsLSmoothConvexOn X L f gradF =
      (0 ≤ L ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, f x + ⟪gradF x, y - x⟫_ℝ ≤ f y) ∧
      (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2)) := rfl

@[simp, grind =] theorem isLSmoothConvexOn_iff {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E} :
    IsLSmoothConvexOn X L f gradF ↔
      0 ≤ L ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) ∧
      (∀ x ∈ X, ∀ y ∈ X, f x + ⟪gradF x, y - x⟫_ℝ ≤ f y) ∧
      (∀ x ∈ X, ∀ y ∈ X, f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) := Iff.rfl

/-- Forget convexity to extract `IsLSmoothOn` from `IsLSmoothConvexOn`. -/
theorem IsLSmoothConvexOn.isLSmoothOn {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) : IsLSmoothOn X L f gradF :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Nonnegativity of the smoothness constant $L$. -/
theorem IsLSmoothConvexOn.nonneg {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) : 0 ≤ L := h.1

/-- $L$-Lipschitz gradient bound on $X$. -/
theorem IsLSmoothConvexOn.norm_grad_sub_le {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ‖gradF x - gradF y‖ ≤ L * ‖x - y‖ := h.2.1 x hx y hy

/-- First-order convexity inequality $f(x) + \langle \nabla f(x), y - x \rangle \le f(y)$ on $X$. -/
theorem IsLSmoothConvexOn.convex_ineq {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f x + ⟪gradF x, y - x⟫_ℝ ≤ f y := h.2.2.1 x hx y hy

/-- Smoothness quadratic upper bound
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ on $X$. -/
theorem IsLSmoothConvexOn.smooth_upper {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := h.2.2.2 x hx y hy

/-- At every $x \in X$, $\nabla f(x)$ belongs to the constrained subdifferential
`Optimization.subdiffOn X f x`. -/
theorem IsLSmoothConvexOn.mem_subdiffOn {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (h : IsLSmoothConvexOn X L f gradF) {x : E} (hx : x ∈ X) :
    gradF x ∈ subdiffOn X f x :=
  (mem_subdiffOn_iff hx).mpr fun _ hy ↦ h.convex_ineq hx hy

/-- Any function satisfying `IsLSmoothConvexOn` on a convex set $X$ is convex on $X$
(`ConvexOn ℝ X f`). -/
theorem IsLSmoothConvexOn.convexOn {X : Set E} {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hX : Convex ℝ X) (h : IsLSmoothConvexOn X L f gradF) : ConvexOn ℝ X f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w : E := a • x + b • y
  have hw : w ∈ X := hX hx hy ha hb hab
  have hinner : a * ⟪gradF w, x - w⟫_ℝ + b * ⟪gradF w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = w - (a + b) • w by dsimp [w]; module, hab, one_smul,
      sub_self, inner_zero_right]
  nlinarith [mul_le_mul_of_nonneg_left (h.convex_ineq hw hx) ha,
    mul_le_mul_of_nonneg_left (h.convex_ineq hw hy) hb,
    show a * f w + b * f w = f w by rw [← add_mul, hab, one_mul]]

/-- Quadratic-mean smoothness constant $L = \sqrt{\frac{1}{n} \sum_{i=1}^n L_i^2}$
(`arXiv:2505.06053v1`, Theorem C.1, line 688). -/
noncomputable def projEF21QuadMeanL (n : ℕ) (L : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2)

/-- Definitional unfolding of `projEF21QuadMeanL`. -/
theorem projEF21QuadMeanL_def (n : ℕ) (L : Fin n → ℝ) :
    projEF21QuadMeanL n L = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2) := rfl

/-- Nonnegativity of `projEF21QuadMeanL`. -/
theorem projEF21QuadMeanL_nonneg (n : ℕ) (L : Fin n → ℝ) :
    0 ≤ projEF21QuadMeanL n L := Real.sqrt_nonneg _

/-- Square of `projEF21QuadMeanL`: $L^2 = \frac{1}{n} \sum_{i=1}^n L_i^2$. -/
@[simp, grind =] theorem sq_projEF21QuadMeanL (n : ℕ) (L : Fin n → ℝ) :
    (projEF21QuadMeanL n L) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (sum_nonneg fun i _ ↦ sq_nonneg (L i)))

private lemma sq_avg_le_avg_sq {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set μ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, a i
  have h0 : 0 ≤ ∑ i : Fin n, (a i - μ) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin n, (a i - μ) ^ 2 = (∑ i : Fin n, a i ^ 2) - (n : ℝ) * μ ^ 2 := by
    have hterm : ∀ i : Fin n, (a i - μ) ^ 2 = a i ^ 2 - 2 * μ * a i + μ ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul]
    have hsum : ∑ i : Fin n, a i = (n : ℝ) * μ := by
      dsimp [μ]; rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [hsum]; ring
  have hmul : (n : ℝ) * μ ^ 2 ≤ ∑ i : Fin n, a i ^ 2 := by linarith
  calc μ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * μ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ 2 :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)

/-- **Remark C.2 (`arXiv:2505.06053v1`, line 692)**: the arithmetic mean
$\overline{L} = \frac{1}{n} \sum_{i=1}^n L_i$ is always bounded above by the quadratic mean
$L = \sqrt{\frac{1}{n} \sum_{i=1}^n L_i^2}$ when $0 < n$. -/
theorem projEF21_arithMean_le_quadMeanL {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, L i ≤ projEF21QuadMeanL n L :=
  Real.le_sqrt_of_sq_le (sq_avg_le_avg_sq hn L)

/-- If $0 < n$ and each local objective $(f_i, \nabla f_i)$ is $L_i$-smooth on $X$ (without
requiring individual $f_i$ convexity), then the distributed average
`(distAverage n f, fun x ↦ (n : ℝ)⁻¹ • ∑ i, gradF i x)` is $L$-smooth on $X$ with
$L = \sqrt{\frac{1}{n} \sum_{i=1}^n L_i^2}$ (`arXiv:2505.06053v1`, line 698). -/
theorem distAverage_isLSmoothOn {n : ℕ} (hn : 0 < n) {X : Set E} {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i)) :
    IsLSmoothOn X (projEF21QuadMeanL n L) (distAverage n f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x) := by
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hL_le : (n : ℝ)⁻¹ * ∑ i : Fin n, L i ≤ projEF21QuadMeanL n L :=
    projEF21_arithMean_le_quadMeanL hn L
  refine ⟨projEF21QuadMeanL_nonneg n L, ?_, ?_⟩
  · intro x hx y hy
    rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg hn_nonneg]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradF i x - gradF i y)‖
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - gradF i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le univ _) hn_nonneg
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf i).norm_grad_sub_le hx hy) hn_nonneg
      _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) * ‖x - y‖ := by rw [← sum_mul, mul_assoc]
      _ ≤ projEF21QuadMeanL n L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
  · intro x hx y hy
    simp only [distAverage_apply]
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, f i y ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, f i x +
          ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ +
          ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) / 2 * ‖y - x‖ ^ 2 := by
      have h1 : ∑ i : Fin n, f i y ≤
          ∑ i : Fin n, (f i x + ⟪gradF i x, y - x⟫_ℝ + L i / 2 * ‖y - x‖ ^ 2) :=
        sum_le_sum fun i _ ↦ (hf i).smooth_upper hx hy
      have hsum_eq : ∑ i : Fin n, (f i x + ⟪gradF i x, y - x⟫_ℝ + L i / 2 * ‖y - x‖ ^ 2) =
          (∑ i : Fin n, f i x) + (∑ i : Fin n, ⟪gradF i x, y - x⟫_ℝ) +
            (∑ i : Fin n, L i) / 2 * ‖y - x‖ ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_div]
      rw [hsum_eq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_nonneg
      rw [real_inner_smul_left, sum_inner]
      linarith
    have hquad : ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) / 2 * ‖y - x‖ ^ 2 ≤
        projEF21QuadMeanL n L / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith

/-- Combining individual $L_i$-smoothness with convexity of the distributed average
`distAverage n f` yields `IsLSmoothConvexOn X (projEF21QuadMeanL n L)` for the distributed
average. -/
theorem distAverage_isLSmoothConvexOn {n : ℕ} (hn : 0 < n) {X : Set E}
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y) :
    IsLSmoothConvexOn X (projEF21QuadMeanL n L) (distAverage n f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x) :=
  have hs := distAverage_isLSmoothOn hn hf
  ⟨hs.1, hs.2.1, hfAvg, hs.2.2⟩

/-- If $0 < n$ and each local objective $(f_i, \nabla f_i)$ is $L_i$-smooth and convex on $X$,
then their distributed average `(distAverage n f, fun x ↦ (n : ℝ)⁻¹ • ∑ i, gradF i x)` is
$L$-smooth and convex on $X$ with $L = \sqrt{\frac{1}{n} \sum_{i=1}^n L_i^2}$
(`arXiv:2505.06053v1`, line 698). -/
theorem IsLSmoothConvexOn.distAverage {n : ℕ} (hn : 0 < n) {X : Set E} {L : Fin n → ℝ}
    {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothConvexOn X (L i) (f i) (gradF i)) :
    IsLSmoothConvexOn X (projEF21QuadMeanL n L) (distAverage n f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x) := by
  refine distAverage_isLSmoothConvexOn hn (fun i ↦ (hf i).isLSmoothOn) fun x hx y hy ↦ ?_
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  simp only [distAverage_apply]
  rw [real_inner_smul_left, sum_inner, ← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf i).convex_ineq hx hy) hn_nonneg

end SmoothConvexOracles

/-! ### 2. Average gradient distortion and one-step projected descent -/

section OneStepDescent

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Average squared gradient distortion
$V_t = \frac{1}{n} \sum_{i=1}^n \|v_i^t - \nabla f_i(x^t)\|^2$ across the $n$ workers
(`arXiv:2505.06053v1`, line 728). -/
noncomputable def projEF21Distortion {n : ℕ} (gradF : Fin n → E → E) (s : EF21State n E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖s.v i - gradF i s.x‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `projEF21Distortion`. -/
theorem projEF21Distortion_def {n : ℕ} (gradF : Fin n → E → E) (s : EF21State n E) :
    projEF21Distortion gradF s = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖s.v i - gradF i s.x‖ ^ 2 := rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `projEF21Distortion`. -/
theorem projEF21Distortion_nonneg {n : ℕ} (gradF : Fin n → E → E) (s : EF21State n E) :
    0 ≤ projEF21Distortion gradF s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Convexity of $\|\cdot\|^2$ bounds the squared error of the aggregated estimator
$\|v^t - \nabla f(x^t)\|^2$ by the average worker distortion $V_t$ (`arXiv:2505.06053v1`,
lines 717–718). -/
theorem norm_ef21AvgEst_sub_sq_le_projEF21Distortion {n : ℕ} (hn : 0 < n)
    (gradF : Fin n → E → E) (s : EF21State n E) :
    ‖ef21AvgEst s - (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i s.x‖ ^ 2 ≤
      projEF21Distortion gradF s := by
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [ef21AvgEst_def, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg hn_nonneg]
  have hnorm : (n : ℝ)⁻¹ * ‖∑ i : Fin n, (s.v i - gradF i s.x)‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖s.v i - gradF i s.x‖ :=
    mul_le_mul_of_nonneg_left (norm_sum_le univ _) hn_nonneg
  have hsq : ((n : ℝ)⁻¹ * ‖∑ i : Fin n, (s.v i - gradF i s.x)‖) ^ 2 ≤
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖s.v i - gradF i s.x‖) ^ 2 :=
    sq_le_sq'
      (by linarith [mul_nonneg hn_nonneg (norm_nonneg (∑ i : Fin n, (s.v i - gradF i s.x)))])
      hnorm
  exact hsq.trans (sq_avg_le_avg_sq hn (fun i ↦ ‖s.v i - gradF i s.x‖))

/-- **One-step Projected-EF21 descent lemma (`\label{eq:HC_descent}`, lines 700–727)**:
for any $\lambda \in [0, 1]$, step size $\gamma > 0$, reference point $x_* \in \mathcal{X}$,
$L_i$-smooth local objectives $(f_i, \nabla f_i)$, and convex distributed average $f$ on a convex
set $\mathcal{X}$,
$f(x^{t+1}) - f(x_*) \le (1 - \lambda)(f(x^t) - f(x_*)) +
  \frac{\lambda^2 \|x^t - x_*\|^2}{\gamma} + \frac{\gamma}{2} V_t -
  \left(\frac{1}{2\gamma} - \frac{L}{2}\right) \|x^{t+1} - x^t\|^2$. -/
theorem projEF21_one_step_descent {n : ℕ} (hn : 0 < n) {X : Set E} (hX : Convex ℝ X)
    {proj : E → E} (hproj : IsEuclideanProjOn X proj) (C : Fin n → E → E)
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    (hfAvg_conv : ∀ x ∈ X, ∀ y ∈ X,
      distAverage n f x + ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x, y - x⟫_ℝ ≤ distAverage n f y)
    {s : EF21State n E} (hsx : s.x ∈ X) {xStar : E} (hxStar : xStar ∈ X)
    {γ : ℝ} (hγ : 0 < γ) {lam : ℝ} (hlam : lam ∈ Set.Icc 0 1) :
    let s' := projEF21Step n γ proj C gradF s
    distAverage n f s'.x - distAverage n f xStar ≤
      (1 - lam) * (distAverage n f s.x - distAverage n f xStar) +
        lam ^ 2 * ‖s.x - xStar‖ ^ 2 / γ + γ / 2 * projEF21Distortion gradF s -
        ((2 * γ)⁻¹ - projEF21QuadMeanL n L / 2) * ‖s'.x - s.x‖ ^ 2 := by
  intro s'
  have hfAvg := distAverage_isLSmoothConvexOn hn hf hfAvg_conv
  set fAvg := distAverage n f
  set gradAvg : E → E := fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x
  set Lbar := projEF21QuadMeanL n L
  set v := ef21AvgEst s
  have hs'x : s'.x ∈ X := hproj.mem _
  set z : E := (1 - lam) • s.x + lam • xStar
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hz : z ∈ X := hX hsx hxStar h1lam hlam.1 (sub_add_cancel 1 lam)
  -- Step 1: Smoothness upper bound at s'.x from s.x (line 701)
  have hsmooth : fAvg s'.x ≤ fAvg s.x + ⟪gradAvg s.x, s'.x - s.x⟫_ℝ +
      Lbar / 2 * ‖s'.x - s.x‖ ^ 2 := hfAvg.smooth_upper hsx hs'x
  -- Step 2: Three-point projection inequality at z ∈ X (lines 702–704)
  have h3pt : ⟪v, s'.x - s.x⟫_ℝ + (2 * γ)⁻¹ * ‖s'.x - s.x‖ ^ 2 ≤
      (2 * γ)⁻¹ * ‖s.x - z‖ ^ 2 - (2 * γ)⁻¹ * ‖s'.x - z‖ ^ 2 + ⟪v, z - s.x⟫_ℝ :=
    hproj.three_point_ineq s.x v hγ hz
  -- Step 3: Algebraic inner-product rearrangement (lines 708–709)
  have hrearr : ⟪gradAvg s.x, s'.x - s.x⟫_ℝ =
      ⟪v, s'.x - s.x⟫_ℝ + ⟪gradAvg s.x, z - s.x⟫_ℝ - ⟪v, z - s.x⟫_ℝ +
        ⟪gradAvg s.x - v, s'.x - z⟫_ℝ := by
    have h1 : ⟪gradAvg s.x - v, s'.x - z⟫_ℝ =
        ⟪gradAvg s.x, s'.x - s.x⟫_ℝ - ⟪gradAvg s.x, z - s.x⟫_ℝ -
          (⟪v, s'.x - s.x⟫_ℝ - ⟪v, z - s.x⟫_ℝ) := by
      rw [show s'.x - z = (s'.x - s.x) - (z - s.x) by abel,
        inner_sub_left, inner_sub_right (gradAvg s.x) (s'.x - s.x) (z - s.x),
        inner_sub_right v (s'.x - s.x) (z - s.x)]
    linarith
  -- Step 4: Young's inequality on ⟪gradAvg s.x - v, s'.x - z⟫_ℝ (lines 710–712)
  have hyoung : ⟪gradAvg s.x - v, s'.x - z⟫_ℝ ≤
      γ / 2 * ‖v - gradAvg s.x‖ ^ 2 + (2 * γ)⁻¹ * ‖s'.x - z‖ ^ 2 := by
    have hcs : ⟪gradAvg s.x - v, s'.x - z⟫_ℝ ≤ ‖v - gradAvg s.x‖ * ‖s'.x - z‖ := by
      rw [norm_sub_rev v (gradAvg s.x)]
      exact real_inner_le_norm (gradAvg s.x - v) (s'.x - z)
    have hsq : 0 ≤ (γ * ‖v - gradAvg s.x‖ - ‖s'.x - z‖) ^ 2 / (2 * γ) := by positivity
    have hid : γ / 2 * ‖v - gradAvg s.x‖ ^ 2 + (2 * γ)⁻¹ * ‖s'.x - z‖ ^ 2 -
        ‖v - gradAvg s.x‖ * ‖s'.x - z‖ =
        (γ * ‖v - gradAvg s.x‖ - ‖s'.x - z‖) ^ 2 / (2 * γ) := by
      field_simp [hγ.ne']; ring
    linarith
  -- Step 5: Convexity of fAvg from s.x to z and from (1 - lam) • s.x + lam • xStar (lines 717–723)
  have hconv_xz : fAvg s.x + ⟪gradAvg s.x, z - s.x⟫_ℝ ≤ fAvg z := hfAvg.convex_ineq hsx hz
  have hconv_z : fAvg z ≤ (1 - lam) * fAvg s.x + lam * fAvg xStar := by
    have h := (hfAvg.convexOn hX).2 hsx hxStar h1lam hlam.1 (sub_add_cancel 1 lam)
    simpa only [smul_eq_mul] using h
  -- Step 6: Distance identity ‖s.x - z‖^2 = lam^2 * ‖s.x - xStar‖^2 (line 724)
  have hxz_norm : ‖s.x - z‖ ^ 2 = lam ^ 2 * ‖s.x - xStar‖ ^ 2 := by
    have hsub : s.x - z = lam • (s.x - xStar) := by dsimp [z]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hlam.1, mul_pow]
  have hxz_div : (2 * γ)⁻¹ * ‖s.x - z‖ ^ 2 ≤ lam ^ 2 * ‖s.x - xStar‖ ^ 2 / γ := by
    rw [hxz_norm]
    have hpos : 0 ≤ lam ^ 2 * ‖s.x - xStar‖ ^ 2 / (2 * γ) := by positivity
    have heq : lam ^ 2 * ‖s.x - xStar‖ ^ 2 / γ - (2 * γ)⁻¹ * (lam ^ 2 * ‖s.x - xStar‖ ^ 2) =
        lam ^ 2 * ‖s.x - xStar‖ ^ 2 / (2 * γ) := by field_simp [hγ.ne']; ring
    linarith
  -- Step 7: Distortion bound ‖v - gradAvg s.x‖ ^ 2 ≤ projEF21Distortion gradF s (line 718)
  have hdist : γ / 2 * ‖v - gradAvg s.x‖ ^ 2 ≤ γ / 2 * projEF21Distortion gradF s :=
    mul_le_mul_of_nonneg_left (norm_ef21AvgEst_sub_sq_le_projEF21Distortion hn gradF s)
      (by positivity)
  linarith

end OneStepDescent

/-! ### 3. Distortion contraction -/

section DistortionAndLyapunov

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-worker gradient distortion contraction (`arXiv:2505.06053v1`, lines 729–735):
for any worker $i$ with $\delta$-contractive compressor $\mathcal{C}_i$ and $L_i$-smooth
objective $(f_i, \nabla f_i)$ on $\mathcal{X}$,
$\|v_i^{t+1} - \nabla f_i(x^{t+1})\|^2 \le
  \left(1 - \frac{\delta}{2}\right) \|v_i^t - \nabla f_i(x^t)\|^2 +
  \frac{3 L_i^2}{\delta} \|x^{t+1} - x^t\|^2$. -/
theorem projEF21Distortion_worker_step_le {n : ℕ} {X : Set E} {proj : E → E}
    (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    {s : EF21State n E} (hsx : s.x ∈ X) (γ : ℝ) (i : Fin n)
    (hCi : IsContractiveCompressor δ (C i))
    (hfi : IsLSmoothOn X (L i) (f i) (gradF i)) :
    let s' := projEF21Step n γ proj C gradF s
    ‖s'.v i - gradF i s'.x‖ ^ 2 ≤
      (1 - δ / 2) * ‖s.v i - gradF i s.x‖ ^ 2 +
        3 * L i ^ 2 / δ * ‖s'.x - s.x‖ ^ 2 := by
  intro s'
  have hs'x : s'.x ∈ X := hproj.mem _
  have hδ_pos : 0 < δ := hCi.delta_pos
  set u : E := gradF i s.x - s.v i
  set w : E := gradF i s'.x - gradF i s.x
  have hrew : ‖s'.v i - gradF i s'.x‖ ^ 2 = ‖u + w - C i (u + w)‖ ^ 2 := by
    have hvec : s'.v i - gradF i s'.x = -((u + w) - C i (u + w)) := by
      have huw : u + w = gradF i s'.x - s.v i := by dsimp [u, w]; abel
      rw [huw]; dsimp [s']; abel
    rw [hvec, norm_neg]
  have hpert := hCi.norm_add_sub_sq_le u w
  have hu_norm : ‖u‖ = ‖s.v i - gradF i s.x‖ := norm_sub_rev (gradF i s.x) (s.v i)
  have hw_norm : ‖w‖ ^ 2 ≤ L i ^ 2 * ‖s'.x - s.x‖ ^ 2 := by
    have hlip := hfi.norm_grad_sub_le hs'x hsx
    have hsq := sq_le_sq' (by linarith [norm_nonneg w]) hlip
    simpa only [mul_pow] using hsq
  have hcoeff : 2 * (1 - δ) / δ ≤ 3 / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ_pos.le
  have h1δ_nonneg : 0 ≤ 2 * (1 - δ) / δ :=
    div_nonneg (mul_nonneg zero_le_two hCi.one_sub_delta_nonneg) hδ_pos.le
  have hterm2 : (2 * (1 - δ) / δ) * ‖w‖ ^ 2 ≤ 3 * L i ^ 2 / δ * ‖s'.x - s.x‖ ^ 2 := by
    calc (2 * (1 - δ) / δ) * ‖w‖ ^ 2
      _ ≤ (3 / δ) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ ≤ (3 / δ) * (L i ^ 2 * ‖s'.x - s.x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_norm (by positivity)
      _ = 3 * L i ^ 2 / δ * ‖s'.x - s.x‖ ^ 2 := by ring
  rw [hrew]
  rw [hu_norm] at hpert
  linarith

/-- **Averaged gradient distortion contraction (`\label{eq:ef21_recursion}`, lines 736–739)**:
$V_{t+1} \le \left(1 - \frac{\delta}{2}\right) V_t + \frac{3 L^2}{\delta} \|x^{t+1} - x^t\|^2$
where $L = \sqrt{\frac{1}{n} \sum_{i=1}^n L_i^2}$. -/
theorem projEF21Distortion_step_le {n : ℕ} {X : Set E} {proj : E → E}
    (hproj : IsEuclideanProjOn X proj) {δ : ℝ} {C : Fin n → E → E}
    (hC : ∀ i : Fin n, IsContractiveCompressor δ (C i))
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hf : ∀ i : Fin n, IsLSmoothOn X (L i) (f i) (gradF i))
    {s : EF21State n E} (hsx : s.x ∈ X) (γ : ℝ) :
    let s' := projEF21Step n γ proj C gradF s
    projEF21Distortion gradF s' ≤
      (1 - δ / 2) * projEF21Distortion gradF s +
        3 * (projEF21QuadMeanL n L) ^ 2 / δ * ‖s'.x - s.x‖ ^ 2 := by
  intro s'
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [projEF21Distortion_def, projEF21Distortion_def, sq_projEF21QuadMeanL]
  have hsum : ∑ i : Fin n, ‖s'.v i - gradF i s'.x‖ ^ 2 ≤
      ∑ i : Fin n, ((1 - δ / 2) * ‖s.v i - gradF i s.x‖ ^ 2 +
        3 * L i ^ 2 / δ * ‖s'.x - s.x‖ ^ 2) :=
    sum_le_sum fun i _ ↦ projEF21Distortion_worker_step_le hproj hsx γ i (hC i) (hf i)
  have hmul := mul_le_mul_of_nonneg_left hsum hn_nonneg
  rw [sum_add_distrib, ← mul_sum] at hmul
  have hrew : ∑ i : Fin n, 3 * L i ^ 2 / δ * ‖s'.x - s.x‖ ^ 2 =
      3 * (∑ i : Fin n, L i ^ 2) / δ * ‖s'.x - s.x‖ ^ 2 := by
    rw [← sum_mul, ← sum_div, ← mul_sum]
  rw [hrew] at hmul
  have hrhs : (n : ℝ)⁻¹ * ((1 - δ / 2) * (∑ i : Fin n, ‖s.v i - gradF i s.x‖ ^ 2) +
        3 * (∑ i : Fin n, L i ^ 2) / δ * ‖s'.x - s.x‖ ^ 2) =
      (1 - δ / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖s.v i - gradF i s.x‖ ^ 2) +
        3 * ((n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2) / δ * ‖s'.x - s.x‖ ^ 2 := by ring
  linarith

end DistortionAndLyapunov

end Papers.arxiv_2505_06053
