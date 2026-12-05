module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bekir Danış, "General contractions in new
   type perturbed metric spaces", arXiv:2505.22681 (v1), https://arxiv.org/abs/2505.22681v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbed and New Type Perturbed Metric Spaces and Kannan Contractions

Foundational definitions and basic API for perturbed metric spaces, new type perturbed metric
spaces, sequential convergence, Cauchyness, completeness, continuity in the exact metric, and
new type perturbed Kannan mappings.

## Main declarations

- `Papers.arxiv_2505_22681.IsPerturbedMetric`: Jleli–Samet perturbed metric spaces $(X, D, P)$
  with exact metric $d(x, y) = D(x, y) - P(x, y)$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedMetric`: new type perturbed metric spaces
  $(X, D, P)$ with positive lower bound $c > 0$ on $P$ and exact metric
  $d(x, y) = D(x, y) / P(x, y)$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedConvergent`,
  `Papers.arxiv_2505_22681.IsNewTypePerturbedCauchy`,
  `Papers.arxiv_2505_22681.IsNewTypePerturbedComplete`,
  `Papers.arxiv_2505_22681.IsNewTypePerturbedContinuous`: topological and uniform notions in
  the exact metric $d = D / P$.
- `Papers.arxiv_2505_22681.IsNewTypePerturbedKannan`: new type perturbed Kannan contraction
  mappings $D(Tx, Ty) \le \alpha (D(x, Tx) + D(y, Ty))$ with $0 \le \alpha < 1/2$.

## Source correspondence

- `tex.tex` (`arXiv:2505.22681v1`):
  - Section 1, Definition 1.1 (`tex.tex:47-51`): `IsPerturbedMetric`, `isPerturbedMetric_def`,
    `isPerturbedMetric_iff`, `IsPerturbedMetric.metricSpace`.
  - Section 1, Definition 1.2 (`tex.tex:55-59`): `IsNewTypePerturbedMetric`,
    `isNewTypePerturbedMetric_def`, `isNewTypePerturbedMetric_iff`,
    `IsNewTypePerturbedMetric.metricSpace`, `IsNewTypePerturbedMetric.ofMetricSpace`.
  - Section 1, Definition 1.3 (`tex.tex:63-74`): `IsNewTypePerturbedConvergent`,
    `IsNewTypePerturbedCauchy`, `IsNewTypePerturbedComplete`, `IsNewTypePerturbedContinuous`.
  - Section 2, Definition 2.1 (`tex.tex:97-101`): `IsNewTypePerturbedKannan`,
    `isNewTypePerturbedKannan_def`, `isNewTypePerturbedKannan_iff`,
    `IsNewTypePerturbedKannan.step_bound`, `IsNewTypePerturbedKannan.iterate_bound`.

## Formalization Notes

None in the definitions in this module; see `README.md#formalization-notes` for Theorem 2.2.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2505_22681

/-! ### Perturbed Metric Spaces (Definition 1.1) -/

section PerturbedMetric

variable {X : Type*}

/-- A pair of nonnegative functions $D, P : X \times X \to [0, \infty)$ on a nonempty type $X$
makes $D$ a *perturbed metric* on $X$ with respect to $P$ if $d(x, y) = D(x, y) - P(x, y)$ defines a
metric on $X$. -/
def IsPerturbedMetric (D P : X → X → ℝ) : Prop :=
  Nonempty X ∧
    (∀ x y : X, 0 ≤ D x y) ∧
    (∀ x y : X, 0 ≤ P x y) ∧
    ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y - P x y

/-- Definitional unfolding of `IsPerturbedMetric`. -/
lemma isPerturbedMetric_def (D P : X → X → ℝ) :
    IsPerturbedMetric D P =
      (Nonempty X ∧
        (∀ x y : X, 0 ≤ D x y) ∧
        (∀ x y : X, 0 ≤ P x y) ∧
        ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y - P x y) := by
  unfold IsPerturbedMetric
  rfl

/-- Characterization of `IsPerturbedMetric`. -/
@[simp]
lemma isPerturbedMetric_iff {D P : X → X → ℝ} :
    IsPerturbedMetric D P ↔
      Nonempty X ∧
        (∀ x y : X, 0 ≤ D x y) ∧
        (∀ x y : X, 0 ≤ P x y) ∧
        ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y - P x y := by
  unfold IsPerturbedMetric
  rfl

/-- Underlying nonemptiness witness of a perturbed metric space. -/
lemma IsPerturbedMetric.nonempty {D P : X → X → ℝ} (h : IsPerturbedMetric D P) : Nonempty X :=
  h.1

/-- Nonnegativity of $D$ in a perturbed metric space. -/
lemma IsPerturbedMetric.D_nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    0 ≤ D x y :=
  h.2.1 x y

/-- Nonnegativity of $P$ in a perturbed metric space. -/
lemma IsPerturbedMetric.P_nonneg {D P : X → X → ℝ} (h : IsPerturbedMetric D P) (x y : X) :
    0 ≤ P x y :=
  h.2.2.1 x y

/-- The exact metric $d(x, y) = D(x, y) - P(x, y)$ associated with a perturbed metric space. -/
@[instance_reducible]
noncomputable def IsPerturbedMetric.metricSpace {D P : X → X → ℝ}
    (h : IsPerturbedMetric D P) : MetricSpace X :=
  h.2.2.2.choose

/-- Distance formula $d(x, y) = D(x, y) - P(x, y)$ for the exact metric of `IsPerturbedMetric`. -/
@[simp]
lemma IsPerturbedMetric.dist_metricSpace {D P : X → X → ℝ} (h : IsPerturbedMetric D P)
    (x y : X) : h.metricSpace.dist x y = D x y - P x y :=
  h.2.2.2.choose_spec x y

end PerturbedMetric

/-! ### New Type Perturbed Metric Spaces (Definition 1.2) -/

section NewTypePerturbedMetric

variable {X : Type*}

/-- A pair of functions $D, P : X \times X \to \mathbb{R}$ on a nonempty type $X$ makes $D$ a
*new type perturbed metric* on $X$ with respect to $P$ if $D$ is nonnegative, there exists $c > 0$
such that $c \le P(x, y)$ for all $x, y \in X$, and $d(x, y) = D(x, y) / P(x, y)$ defines a
metric on $X$. -/
def IsNewTypePerturbedMetric (D P : X → X → ℝ) : Prop :=
  Nonempty X ∧
    (∀ x y : X, 0 ≤ D x y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x y : X, c ≤ P x y) ∧
    ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y / P x y

/-- Definitional unfolding of `IsNewTypePerturbedMetric`. -/
lemma isNewTypePerturbedMetric_def (D P : X → X → ℝ) :
    IsNewTypePerturbedMetric D P =
      (Nonempty X ∧
        (∀ x y : X, 0 ≤ D x y) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x y : X, c ≤ P x y) ∧
        ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y / P x y) := by
  unfold IsNewTypePerturbedMetric
  rfl

/-- Characterization of `IsNewTypePerturbedMetric`. -/
@[simp]
lemma isNewTypePerturbedMetric_iff {D P : X → X → ℝ} :
    IsNewTypePerturbedMetric D P ↔
      Nonempty X ∧
        (∀ x y : X, 0 ≤ D x y) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ x y : X, c ≤ P x y) ∧
        ∃ m : MetricSpace X, ∀ x y : X, m.dist x y = D x y / P x y := by
  unfold IsNewTypePerturbedMetric
  rfl

/-- Underlying nonemptiness witness of a new type perturbed metric space. -/
lemma IsNewTypePerturbedMetric.nonempty {D P : X → X → ℝ} (h : IsNewTypePerturbedMetric D P) :
    Nonempty X :=
  h.1

/-- Nonnegativity of $D$ in a new type perturbed metric space. -/
lemma IsNewTypePerturbedMetric.D_nonneg {D P : X → X → ℝ} (h : IsNewTypePerturbedMetric D P)
    (x y : X) : 0 ≤ D x y :=
  h.2.1 x y

/-- Existence of a positive lower bound $c > 0$ for $P$ in a new type perturbed metric space. -/
lemma IsNewTypePerturbedMetric.exists_lower_bound {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) : ∃ c : ℝ, 0 < c ∧ ∀ x y : X, c ≤ P x y :=
  h.2.2.1

/-- Strict positivity of $P(x, y)$ in a new type perturbed metric space. -/
lemma IsNewTypePerturbedMetric.P_pos {D P : X → X → ℝ} (h : IsNewTypePerturbedMetric D P)
    (x y : X) : 0 < P x y := by
  obtain ⟨c, hc, hP⟩ := h.exists_lower_bound
  exact hc.trans_le (hP x y)

/-- The exact metric $d(x, y) = D(x, y) / P(x, y)$ associated with a new type perturbed metric
space. -/
@[instance_reducible]
noncomputable def IsNewTypePerturbedMetric.metricSpace {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) : MetricSpace X :=
  h.2.2.2.choose

/-- Distance formula $d(x, y) = D(x, y) / P(x, y)$ for the exact metric. -/
@[simp]
lemma IsNewTypePerturbedMetric.dist_metricSpace {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) (x y : X) :
    h.metricSpace.dist x y = D x y / P x y :=
  h.2.2.2.choose_spec x y

/-- In a new type perturbed metric space, $D(x, y) = P(x, y) \cdot d(x, y)$. -/
lemma IsNewTypePerturbedMetric.D_eq_P_mul_dist {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) (x y : X) :
    D x y = P x y * h.metricSpace.dist x y := by
  rw [h.dist_metricSpace, mul_div_cancel₀ _ (h.P_pos x y).ne']

/-- Vanishing of $D(x, y)$ is equivalent to equality $x = y$. -/
lemma IsNewTypePerturbedMetric.D_eq_zero_iff {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) (x y : X) :
    D x y = 0 ↔ x = y := by
  rw [h.D_eq_P_mul_dist, mul_eq_zero, or_iff_right (h.P_pos x y).ne']
  exact @dist_eq_zero X h.metricSpace x y

/-- Self-perturbation vanishes: $D(x, x) = 0$. -/
lemma IsNewTypePerturbedMetric.D_self {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) (x : X) :
    D x x = 0 :=
  (h.D_eq_zero_iff x x).mpr rfl

/-- Upper bound $d(x, y) \le D(x, y) / c$ when $P \ge c > 0$. -/
lemma IsNewTypePerturbedMetric.dist_le_div {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) {c : ℝ} (hc : 0 < c) (hP : ∀ u v : X, c ≤ P u v)
    (x y : X) : h.metricSpace.dist x y ≤ D x y / c := by
  rw [h.dist_metricSpace]
  exact div_le_div_of_nonneg_left (h.D_nonneg x y) hc (hP x y)

/-- Lower bound $c \cdot d(x, y) \le D(x, y)$ when $P \ge c$. -/
lemma IsNewTypePerturbedMetric.mul_dist_le_D {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) {c : ℝ} (hP : ∀ u v : X, c ≤ P u v)
    (x y : X) : c * h.metricSpace.dist x y ≤ D x y := by
  rw [h.D_eq_P_mul_dist]
  exact mul_le_mul_of_nonneg_right (hP x y) (@dist_nonneg X h.metricSpace.toPseudoMetricSpace x y)

/-- Construct a `IsNewTypePerturbedMetric` from an existing `MetricSpace` structure by setting
$D(x, y) = P(x, y) \cdot d(x, y)$. -/
lemma IsNewTypePerturbedMetric.ofMetricSpace [m : MetricSpace X] [Nonempty X]
    {P : X → X → ℝ} {c : ℝ} (hc : 0 < c) (hP : ∀ x y : X, c ≤ P x y) :
    IsNewTypePerturbedMetric (fun x y ↦ P x y * dist x y) P := by
  refine ⟨‹Nonempty X›, fun x y ↦ mul_nonneg (hc.le.trans (hP x y)) dist_nonneg, ⟨c, hc, hP⟩,
    m, fun x y ↦ ?_⟩
  exact (mul_div_cancel_left₀ _ (hc.trans_le (hP x y)).ne').symm

/-- When `IsNewTypePerturbedMetric` is built from an existing `[MetricSpace X]`, its induced
exact metric coincides with the original `MetricSpace X` instance. -/
lemma IsNewTypePerturbedMetric.metricSpace_ofMetricSpace [m : MetricSpace X] [Nonempty X]
    {P : X → X → ℝ} {c : ℝ} (hc : 0 < c) (hP : ∀ x y : X, c ≤ P x y) :
    (IsNewTypePerturbedMetric.ofMetricSpace hc hP).metricSpace = m := by
  apply MetricSpace.ext
  ext x y
  rw [dist_metricSpace, mul_div_cancel_left₀ _ (hc.trans_le (hP x y)).ne']

end NewTypePerturbedMetric

/-! ### Topological and Uniform Concepts in New Type Perturbed Metric Spaces (Definition 1.3) -/

section TopologicalNotions

variable {X : Type*} {D P : X → X → ℝ}

/-- Definition 1.3(a): a sequence $(x_n)_{n \in \mathbb{N}}$ is *new type perturbed convergent*
to $l \in X$ in $(X, D, P)$ if it converges to $l$ in the exact metric space $(X, d)$. -/
def IsNewTypePerturbedConvergent (h : IsNewTypePerturbedMetric D P) (x : ℕ → X) (l : X) : Prop :=
  @Tendsto ℕ X x atTop (@nhds X h.metricSpace.toUniformSpace.toTopologicalSpace l)

/-- Characterization of `IsNewTypePerturbedConvergent`. -/
@[simp]
lemma isNewTypePerturbedConvergent_iff (h : IsNewTypePerturbedMetric D P) (x : ℕ → X) (l : X) :
    IsNewTypePerturbedConvergent h x l ↔
      @Tendsto ℕ X x atTop (@nhds X h.metricSpace.toUniformSpace.toTopologicalSpace l) := by
  unfold IsNewTypePerturbedConvergent
  rfl

/-- Definition 1.3(b): a sequence $(x_n)_{n \in \mathbb{N}}$ is *new type perturbed Cauchy* in
$(X, D, P)$ if it is a Cauchy sequence in the exact metric space $(X, d)$. -/
def IsNewTypePerturbedCauchy (h : IsNewTypePerturbedMetric D P) (x : ℕ → X) : Prop :=
  @CauchySeq X ℕ h.metricSpace.toUniformSpace _ x

/-- Characterization of `IsNewTypePerturbedCauchy`. -/
@[simp]
lemma isNewTypePerturbedCauchy_iff (h : IsNewTypePerturbedMetric D P) (x : ℕ → X) :
    IsNewTypePerturbedCauchy h x ↔ @CauchySeq X ℕ h.metricSpace.toUniformSpace _ x := by
  unfold IsNewTypePerturbedCauchy
  rfl

/-- Definition 1.3(c): $(X, D, P)$ is a *complete new type perturbed metric space* if $X$ is
complete with respect to the exact metric $d$. -/
def IsNewTypePerturbedComplete (h : IsNewTypePerturbedMetric D P) : Prop :=
  @CompleteSpace X h.metricSpace.toUniformSpace

/-- Characterization of `IsNewTypePerturbedComplete`. -/
@[simp]
lemma isNewTypePerturbedComplete_iff (h : IsNewTypePerturbedMetric D P) :
    IsNewTypePerturbedComplete h ↔ @CompleteSpace X h.metricSpace.toUniformSpace := by
  unfold IsNewTypePerturbedComplete
  rfl

/-- Definition 1.3(d): $T : X \to X$ is a *new type perturbed continuous* mapping if it is
continuous with respect to the exact metric $d$. -/
def IsNewTypePerturbedContinuous (h : IsNewTypePerturbedMetric D P) (T : X → X) : Prop :=
  @Continuous X X
    h.metricSpace.toUniformSpace.toTopologicalSpace
    h.metricSpace.toUniformSpace.toTopologicalSpace T

/-- Characterization of `IsNewTypePerturbedContinuous`. -/
@[simp]
lemma isNewTypePerturbedContinuous_iff (h : IsNewTypePerturbedMetric D P) (T : X → X) :
    IsNewTypePerturbedContinuous h T ↔
      @Continuous X X
        h.metricSpace.toUniformSpace.toTopologicalSpace
        h.metricSpace.toUniformSpace.toTopologicalSpace T := by
  unfold IsNewTypePerturbedContinuous
  rfl

end TopologicalNotions

/-! ### New Type Perturbed Kannan Mappings (Definition 2.1) -/

section PerturbedKannan

variable {X : Type*}

/-- Definition 2.1 (`\eqref{eq1}`): a self-mapping $T : X \to X$ is a *new type perturbed Kannan
mapping* with constant $\alpha \in [0, 1/2)$ if $D(Tx, Ty) \le \alpha (D(x, Tx) + D(y, Ty))$ for all
$x, y \in X$. -/
def IsNewTypePerturbedKannan (D : X → X → ℝ) (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 / 2 ∧ ∀ x y : X, D (T x) (T y) ≤ α * (D x (T x) + D y (T y))

/-- Definitional unfolding of `IsNewTypePerturbedKannan`. -/
lemma isNewTypePerturbedKannan_def (D : X → X → ℝ) (α : ℝ) (T : X → X) :
    IsNewTypePerturbedKannan D α T =
      (0 ≤ α ∧ α < 1 / 2 ∧ ∀ x y : X, D (T x) (T y) ≤ α * (D x (T x) + D y (T y))) := by
  unfold IsNewTypePerturbedKannan
  rfl

/-- Characterization of `IsNewTypePerturbedKannan`. -/
@[simp]
lemma isNewTypePerturbedKannan_iff {D : X → X → ℝ} {α : ℝ} {T : X → X} :
    IsNewTypePerturbedKannan D α T ↔
      0 ≤ α ∧ α < 1 / 2 ∧ ∀ x y : X, D (T x) (T y) ≤ α * (D x (T x) + D y (T y)) := by
  unfold IsNewTypePerturbedKannan
  rfl

/-- One-step Picard contraction bound (`\eqref{eq2}`): for any new type perturbed Kannan mapping
$T$ with parameter $\alpha \in [0, 1/2)$, $D(Tx, T^2 x) \le \frac{\alpha}{1 - \alpha} D(x, Tx)$. -/
theorem IsNewTypePerturbedKannan.step_bound {D : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsNewTypePerturbedKannan D α T) (x : X) :
    D (T x) (T (T x)) ≤ α / (1 - α) * D x (T x) := by
  have h1α : 0 < 1 - α := by linarith [hT.2.1]
  have hstep := hT.2.2 x (T x)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
  linarith

/-- Iterated Picard step bound (`\eqref{eq2}`): along any Picard sequence $x_n = T^{[n]} x_0$,
$D(x_n, x_{n+1}) \le \left(\frac{\alpha}{1 - \alpha}\right)^n D(x_0, T x_0)$. -/
theorem IsNewTypePerturbedKannan.iterate_bound {D : X → X → ℝ} {α : ℝ} {T : X → X}
    (hT : IsNewTypePerturbedKannan D α T) (x₀ : X) (n : ℕ) :
    D (T^[n] x₀) (T^[n + 1] x₀) ≤ (α / (1 - α)) ^ n * D x₀ (T x₀) := by
  have h1α : 0 < 1 - α := by linarith [hT.2.1]
  have hβ₀ : 0 ≤ α / (1 - α) := div_nonneg hT.1 h1α.le
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : T^[k + 1] x₀ = T (T^[k] x₀) := Function.iterate_succ_apply' T k x₀
    have hstep2 : T^[k + 2] x₀ = T (T (T^[k] x₀)) := by
      rw [Function.iterate_succ_apply' T (k + 1) x₀, hstep]
    rw [hstep, hstep2]
    calc D (T (T^[k] x₀)) (T (T (T^[k] x₀)))
        ≤ α / (1 - α) * D (T^[k] x₀) (T (T^[k] x₀)) := hT.step_bound (T^[k] x₀)
      _ = α / (1 - α) * D (T^[k] x₀) (T^[k + 1] x₀) := by rw [← hstep]
      _ ≤ α / (1 - α) * ((α / (1 - α)) ^ k * D x₀ (T x₀)) :=
          mul_le_mul_of_nonneg_left ih hβ₀
      _ = (α / (1 - α)) ^ (k + 1) * D x₀ (T x₀) := by ring

end PerturbedKannan

end Papers.arxiv_2505_22681
