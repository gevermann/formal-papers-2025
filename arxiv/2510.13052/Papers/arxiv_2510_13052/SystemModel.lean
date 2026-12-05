module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Time-Varying Optimization for Streaming Data Via Temporal Weighting",
   arXiv:2510.13052 (v1), https://arxiv.org/abs/2510.13052v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13052.Auxiliary
public import Mathlib.Order.LiminfLimsup

/-!
# System Model, Standing Assumptions, and Global Minimizer Bound

This module formalizes Section 2, Assumptions 1–2, and Appendix Lemma 2 of Abrar, Michelusi, and
Larsson (`arXiv:2510.13052v1`).

## Main declarations

* `Papers.arxiv_2510_13052.weightedObjective`: time-varying weighted objective
  `F_t(w) = ∑ i ∈ Icc 1 t, a_i(t) * f_i(w)`.
* `Papers.arxiv_2510_13052.IsTemporalWeightSchedule`: nonnegativity and simplex normalization of
  temporal weights `a_i(t)`.
* `Papers.arxiv_2510_13052.innerGradStep`, `Papers.arxiv_2510_13052.innerGradIter`,
  `Papers.arxiv_2510_13052.outerIterate`: inner and outer gradient descent iterates
  `w_{t,k}` and `w_t`.
* `Papers.arxiv_2510_13052.IsSmoothStronglyConvexLossSeq`: standing `L`-smoothness and
  `μ`-strong convexity assumption.
* `Papers.arxiv_2510_13052.sampleMinimizer`, `Papers.arxiv_2510_13052.globalMinimizer`:
  unique global minimizers `w*_t` and `w̄*_t` on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2510_13052.HasBoundedSampleMinimizers`: uniform bound `‖w*_t‖ ≤ C`.
* `Papers.arxiv_2510_13052.trackingError`, `Papers.arxiv_2510_13052.asymptoticTrackingError`:
  instantaneous tracking error `TE(t) = ‖w_t - w̄*_t‖` and asymptotic tracking error
  `ATE = limsup_{t → ∞} TE(t)`.
* `norm_globalMinimizer_sq_le`: Appendix Lemma 2, `‖w̄*_t‖^2 ≤ (L / μ) * C^2`.

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`):
  - Section 2, Equations `(2)`–`(4)`: `weightedObjective`,
    `IsTemporalWeightSchedule`, `innerGradStep`, `innerGradIter`, `outerIterate`,
    `trackingError`, `asymptoticTrackingError`.
  - Section 3: `IsSmoothStronglyConvexLossSeq`,
    `weightedObjective_hasLipschitzGrad`, `weightedObjective_strongConvexOn`.
  - Section 3: `HasBoundedSampleMinimizers`.
  - Appendix Lemma 2: `norm_globalMinimizer_sq_le`,
    `norm_globalMinimizer_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

section ObjectiveAndSchedule

/-- Time-varying weighted objective at round `t`:
`F_t(w) = ∑ i ∈ Finset.Icc 1 t, a i t * f i w`. -/
def weightedObjective {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ → ℕ → ℝ)
    (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, a i t * f i w

theorem weightedObjective_def {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ → ℕ → ℝ) :
    weightedObjective f a = fun t w ↦ ∑ i ∈ Finset.Icc 1 t, a i t * f i w :=
  rfl

@[simp]
theorem weightedObjective_apply {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ → ℕ → ℝ)
    (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    weightedObjective f a t w = ∑ i ∈ Finset.Icc 1 t, a i t * f i w :=
  rfl

theorem weightedObjective_zero {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ → ℕ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    weightedObjective f a 0 w = 0 := by
  simp [weightedObjective]

theorem weightedObjective_one {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (a : ℕ → ℕ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    weightedObjective f a 1 w = a 1 1 * f 1 w := by
  simp [weightedObjective]

/-- Valid temporal weight schedule: for every `t ≥ 1`, weights `a i t` for `1 ≤ i ≤ t` lie in
`[0, 1]` and sum to `1`. -/
def IsTemporalWeightSchedule (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    (∀ i ∈ Finset.Icc 1 t, 0 ≤ a i t ∧ a i t ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a i t = 1

theorem isTemporalWeightSchedule_def (a : ℕ → ℕ → ℝ) :
    IsTemporalWeightSchedule a =
      ∀ t : ℕ, 1 ≤ t →
        (∀ i ∈ Finset.Icc 1 t, 0 ≤ a i t ∧ a i t ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a i t = 1 :=
  rfl

@[simp]
theorem isTemporalWeightSchedule_iff {a : ℕ → ℕ → ℝ} :
    IsTemporalWeightSchedule a ↔
      ∀ t : ℕ, 1 ≤ t →
        (∀ i ∈ Finset.Icc 1 t, 0 ≤ a i t ∧ a i t ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 t, a i t = 1 :=
  Iff.rfl

theorem IsTemporalWeightSchedule.nonneg {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    {t i : ℕ} (ht : 1 ≤ t) (hi : i ∈ Finset.Icc 1 t) : 0 ≤ a i t :=
  ((ha t ht).1 i hi).1

theorem IsTemporalWeightSchedule.le_one {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    {t i : ℕ} (ht : 1 ≤ t) (hi : i ∈ Finset.Icc 1 t) : a i t ≤ 1 :=
  ((ha t ht).1 i hi).2

theorem IsTemporalWeightSchedule.sum_eq_one {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    {t : ℕ} (ht : 1 ≤ t) : ∑ i ∈ Finset.Icc 1 t, a i t = 1 :=
  (ha t ht).2

end ObjectiveAndSchedule

section GradientDescent

/-- One inner gradient descent update at outer round `t` using objective `F_{t+1}`:
`w ↦ w - η • gradient (F_{t+1}) w`. -/
noncomputable def innerGradStep {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - η • gradient (weightedObjective f a (t + 1)) w

theorem innerGradStep_def {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ) :
    innerGradStep f a η t =
      fun w ↦ w - η • gradient (weightedObjective f a (t + 1)) w :=
  rfl

@[simp]
theorem innerGradStep_apply {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    innerGradStep f a η t w = w - η • gradient (weightedObjective f a (t + 1)) w :=
  rfl

/-- `k`-th inner gradient descent iterate `w_{t,k}` starting from `w_{t,0} = w`. -/
noncomputable def innerGradIter {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t k : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (innerGradStep f a η t)^[k] w

theorem innerGradIter_def {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t k : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    innerGradIter f a η t k w = (innerGradStep f a η t)^[k] w :=
  rfl

@[simp]
theorem innerGradIter_zero {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    innerGradIter f a η t 0 w = w :=
  rfl

@[simp]
theorem innerGradIter_succ {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t k : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    innerGradIter f a η t (k + 1) w =
      innerGradStep f a η t (innerGradIter f a η t k w) :=
  Function.iterate_succ_apply' (innerGradStep f a η t) k w

/-- Outer model iterate sequence `w_t` initialized at `w_0 = w₀` and updated via `E` inner
gradient descent steps per time step: `w_{t+1} = w_{t,E}`. -/
noncomputable def outerIterate {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => innerGradIter f a η t E (outerIterate f a η E w₀ t)

@[simp]
theorem outerIterate_zero {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    outerIterate f a η E w₀ 0 = w₀ :=
  rfl

@[simp]
theorem outerIterate_succ {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    outerIterate f a η E w₀ (t + 1) =
      innerGradIter f a η t E (outerIterate f a η E w₀ t) :=
  rfl

end GradientDescent

section StandingAssumptions

/-- Assumption 1: `0 < μ`, `0 < L`, and every sample loss `f t`
(`t ≥ 1`) is `L`-smooth and `μ`-strongly convex on `Set.univ`. -/
def IsSmoothStronglyConvexLossSeq {d : ℕ} (μ L : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ ∀ t : ℕ, 1 ≤ t →
    TauCeti.HasLipschitzGrad L (f t) (gradient (f t)) ∧ StrongConvexOn univ μ (f t)

theorem isSmoothStronglyConvexLossSeq_def {d : ℕ} (μ L : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothStronglyConvexLossSeq μ L f =
      (0 < μ ∧ 0 < L ∧ ∀ t : ℕ, 1 ≤ t →
        TauCeti.HasLipschitzGrad L (f t) (gradient (f t)) ∧ StrongConvexOn univ μ (f t)) :=
  rfl

@[simp]
theorem isSmoothStronglyConvexLossSeq_iff {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothStronglyConvexLossSeq μ L f ↔
      0 < μ ∧ 0 < L ∧ ∀ t : ℕ, 1 ≤ t →
        TauCeti.HasLipschitzGrad L (f t) (gradient (f t)) ∧ StrongConvexOn univ μ (f t) :=
  Iff.rfl

theorem IsSmoothStronglyConvexLossSeq.μ_pos {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f) :
    0 < μ :=
  hf.1

theorem IsSmoothStronglyConvexLossSeq.L_pos {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f) :
    0 < L :=
  hf.2.1

theorem IsSmoothStronglyConvexLossSeq.hasLipschitzGrad {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) :
    TauCeti.HasLipschitzGrad L (f t) (gradient (f t)) :=
  (hf.2.2 t ht).1

theorem IsSmoothStronglyConvexLossSeq.strongConvexOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) :
    StrongConvexOn univ μ (f t) :=
  (hf.2.2 t ht).2

theorem IsSmoothStronglyConvexLossSeq.differentiableAt {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) (w : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (f t) w :=
  ((hf.hasLipschitzGrad ht).hasFDerivAt w).differentiableAt

/-- Gradient of the weighted objective `F_t` as a weighted sum of sample gradients. -/
theorem weightedObjective_gradient_eq_sum {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (a : ℕ → ℕ → ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (weightedObjective f a t) w =
      ∑ i ∈ Finset.Icc 1 t, a i t • gradient (f i) w := by
  have hdiff : ∀ i ∈ Finset.Icc 1 t, ∀ z : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ (f i) z :=
    fun i hi z ↦ hf.differentiableAt (Finset.mem_Icc.mp hi).1 z
  exact gradient_sum (Finset.Icc 1 t) hdiff w

/-- Expanded sample-gradient form of the inner gradient step (`\eqref{local_GD_1}`). -/
theorem innerGradStep_eq_sum {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (t : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    innerGradStep f a η t w =
      w - η • ∑ i ∈ Finset.Icc 1 (t + 1), a i (t + 1) • gradient (f i) w := by
  rw [innerGradStep_apply, weightedObjective_gradient_eq_sum hf a (t + 1)]

/-- The weighted objective `F_t` inherits `L`-smoothness for all `t ≥ 1`. -/
theorem weightedObjective_hasLipschitzGrad {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t) :
    TauCeti.HasLipschitzGrad L (weightedObjective f a t)
      (gradient (weightedObjective f a t)) := by
  have hsum := hasLipschitzGrad_sum (Finset.Icc 1 t) hf.L_pos.le
    (fun _ hi ↦ ha.nonneg ht hi) (ha.sum_eq_one ht)
    (fun _ hi ↦ hf.hasLipschitzGrad (Finset.mem_Icc.mp hi).1)
  refine ⟨hsum.nonneg, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [weightedObjective_gradient_eq_sum hf a t w]
    exact hsum.hasFDerivAt w
  · rw [weightedObjective_gradient_eq_sum hf a t x, weightedObjective_gradient_eq_sum hf a t y]
    exact hsum.lipschitz x y

/-- The weighted objective `F_t` inherits `μ`-strong convexity on `Set.univ` for all `t ≥ 1`. -/
theorem weightedObjective_strongConvexOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t) :
    StrongConvexOn univ μ (weightedObjective f a t) :=
  strongConvexOn_sum (Finset.Icc 1 t) (fun _ hi ↦ ha.nonneg ht hi) (ha.sum_eq_one ht)
    (fun _ hi ↦ hf.strongConvexOn (Finset.mem_Icc.mp hi).1)

/-- Canonical global minimizer `w*_t = argmin_{w ∈ ℝ^d} f_t(w)` of the `t`-th sample loss. -/
noncomputable def sampleMinimizer {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (fun w ↦ IsMinOn (f t) univ w)

theorem sampleMinimizer_isMinOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (f t) univ (sampleMinimizer f t) := by
  obtain ⟨wStar, hwStar, _⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hf.μ_pos (hf.strongConvexOn ht)
  exact Classical.epsilon_spec ⟨wStar, hwStar⟩

theorem sampleMinimizer_eq_of_isMinOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) {w : EuclideanSpace ℝ (Fin d)} (hw : IsMinOn (f t) univ w) :
    w = sampleMinimizer f t := by
  obtain ⟨wStar, _, huniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hf.μ_pos (hf.strongConvexOn ht)
  exact (huniq w hw).trans (huniq (sampleMinimizer f t) (sampleMinimizer_isMinOn hf ht)).symm

theorem gradient_sampleMinimizer_eq_zero {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {t : ℕ} (ht : 1 ≤ t) :
    gradient (f t) (sampleMinimizer f t) = 0 :=
  (hf.hasLipschitzGrad ht).grad_eq_zero_of_isMin (sampleMinimizer_isMinOn hf ht)

/-- Canonical global minimizer `w̄*_t = argmin_{w ∈ ℝ^d} F_t(w)` of the time-varying weighted
objective at round `t`. -/
noncomputable def globalMinimizer {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (fun w ↦ IsMinOn (weightedObjective f a t) univ w)

theorem globalMinimizer_isMinOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (weightedObjective f a t) univ (globalMinimizer f a t) := by
  obtain ⟨wStar, hwStar, _⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hf.μ_pos (weightedObjective_strongConvexOn hf ha ht)
  exact Classical.epsilon_spec ⟨wStar, hwStar⟩

theorem globalMinimizer_eq_of_isMinOn {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t)
    {w : EuclideanSpace ℝ (Fin d)} (hw : IsMinOn (weightedObjective f a t) univ w) :
    w = globalMinimizer f a t := by
  obtain ⟨wStar, _, huniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hf.μ_pos (weightedObjective_strongConvexOn hf ha ht)
  exact (huniq w hw).trans
    (huniq (globalMinimizer f a t) (globalMinimizer_isMinOn hf ha ht)).symm

theorem gradient_globalMinimizer_eq_zero {d : ℕ} {μ L : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t) :
    gradient (weightedObjective f a t) (globalMinimizer f a t) = 0 :=
  (weightedObjective_hasLipschitzGrad hf ha ht).grad_eq_zero_of_isMin
    (globalMinimizer_isMinOn hf ha ht)

/-- Assumption 2: there exists `C > 0` such that the sample
minimizers satisfy `‖w*_t‖ ≤ C` for all `t ≥ 1`. -/
def HasBoundedSampleMinimizers {d : ℕ} (C : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < C ∧ ∀ t : ℕ, 1 ≤ t → ‖sampleMinimizer f t‖ ≤ C

theorem hasBoundedSampleMinimizers_def {d : ℕ} (C : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedSampleMinimizers C f = (0 < C ∧ ∀ t : ℕ, 1 ≤ t → ‖sampleMinimizer f t‖ ≤ C) :=
  rfl

@[simp]
theorem hasBoundedSampleMinimizers_iff {d : ℕ} {C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasBoundedSampleMinimizers C f ↔ 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ‖sampleMinimizer f t‖ ≤ C :=
  Iff.rfl

theorem HasBoundedSampleMinimizers.C_pos {d : ℕ} {C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hb : HasBoundedSampleMinimizers C f) :
    0 < C :=
  hb.1

theorem HasBoundedSampleMinimizers.norm_sampleMinimizer_le {d : ℕ} {C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hb : HasBoundedSampleMinimizers C f)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖sampleMinimizer f t‖ ≤ C :=
  hb.2 t ht

theorem hasBoundedSampleMinimizers_iff_exists_isMinOn {d : ℕ} {μ L C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f) :
    HasBoundedSampleMinimizers C f ↔
      0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∃ wStar, IsMinOn (f t) univ wStar ∧ ‖wStar‖ ≤ C := by
  refine ⟨fun hb ↦ ⟨hb.C_pos, fun t ht ↦ ⟨sampleMinimizer f t, sampleMinimizer_isMinOn hf ht,
      hb.norm_sampleMinimizer_le ht⟩⟩, fun ⟨hC, hex⟩ ↦ ⟨hC, fun t ht ↦ ?_⟩⟩
  obtain ⟨wStar, hwMin, hwNorm⟩ := hex t ht
  rw [← sampleMinimizer_eq_of_isMinOn hf ht hwMin]
  exact hwNorm

end StandingAssumptions

section TrackingErrorAndMinimizerBound

/-- Instantaneous tracking error `TE(t) = ‖w_t - w̄*_t‖` (Equation `(4)`). -/
noncomputable def trackingError {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ‖outerIterate f a η E w₀ t - globalMinimizer f a t‖

theorem trackingError_def {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    trackingError f a η E w₀ =
      fun t ↦ ‖outerIterate f a η E w₀ t - globalMinimizer f a t‖ :=
  rfl

@[simp]
theorem trackingError_apply {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    trackingError f a η E w₀ t = ‖outerIterate f a η E w₀ t - globalMinimizer f a t‖ :=
  rfl

theorem trackingError_nonneg {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ trackingError f a η E w₀ t :=
  norm_nonneg _

/-- Asymptotic tracking error `ATE = limsup_{t → ∞} ‖w_t - w̄*_t‖` (Section 2). -/
noncomputable def asymptoticTrackingError {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limsup (fun t : ℕ ↦ trackingError f a η E w₀ t) atTop

theorem asymptoticTrackingError_def {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℕ → ℕ → ℝ) (η : ℝ) (E : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f a η E w₀ =
      limsup (fun t : ℕ ↦ trackingError f a η E w₀ t) atTop :=
  rfl

/-- **Uniform bound on global minimizers**: under
Assumptions 1 and 2, every time-varying global minimizer `w̄*_t` (`t ≥ 1`) satisfies
`‖w̄*_t‖^2 ≤ (L / μ) * C^2`. -/
theorem norm_globalMinimizer_sq_le {d : ℕ} {μ L C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hb : HasBoundedSampleMinimizers C f) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer f a t‖ ^ 2 ≤ (L / μ) * C ^ 2 := by
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := hf.L_pos
  have hsc := (weightedObjective_strongConvexOn hf ha ht).half_mul_norm_sub_sq_le_of_isMin
    (globalMinimizer_isMinOn hf ha ht) 0
  rw [zero_sub, norm_neg] at hsc
  have h0_bound : weightedObjective f a t 0 ≤
      weightedObjective f a t (globalMinimizer f a t) + L / 2 * C ^ 2 := by
    calc
      weightedObjective f a t 0 = ∑ i ∈ Finset.Icc 1 t, a i t * f i 0 := rfl
      _ ≤ ∑ i ∈ Finset.Icc 1 t, a i t * (f i (sampleMinimizer f i) + L / 2 * C ^ 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hfi0 := (hf.hasLipschitzGrad hi1).sub_le_half_mul_norm_sub_sq_of_isMin
            (sampleMinimizer_isMinOn hf hi1) 0
          rw [zero_sub, norm_neg] at hfi0
          have hnorm_sq : ‖sampleMinimizer f i‖ ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hb.C_pos]
            exact hb.norm_sampleMinimizer_le hi1
          have hstep : f i 0 ≤ f i (sampleMinimizer f i) + L / 2 * C ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_left hstep (ha.nonneg ht hi)
      _ = (∑ i ∈ Finset.Icc 1 t, a i t * f i (sampleMinimizer f i)) +
            (∑ i ∈ Finset.Icc 1 t, a i t) * (L / 2 * C ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ i ∈ Finset.Icc 1 t, a i t * f i (sampleMinimizer f i)) + L / 2 * C ^ 2 := by
          rw [ha.sum_eq_one ht, one_mul]
      _ ≤ (∑ i ∈ Finset.Icc 1 t, a i t * f i (globalMinimizer f a t)) + L / 2 * C ^ 2 := by
          refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) le_rfl
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hmin := (sampleMinimizer_isMinOn hf hi1) (mem_univ (globalMinimizer f a t))
          exact mul_le_mul_of_nonneg_left hmin (ha.nonneg ht hi)
      _ = weightedObjective f a t (globalMinimizer f a t) + L / 2 * C ^ 2 := rfl
  have hmul : μ * ‖globalMinimizer f a t‖ ^ 2 ≤ L * C ^ 2 := by linarith
  calc
    ‖globalMinimizer f a t‖ ^ 2 ≤ (L * C ^ 2) / μ := (le_div_iff₀' hμ).mpr hmul
    _ = (L / μ) * C ^ 2 := by ring

/-- Square-root form of Appendix Lemma 2:
`‖w̄*_t‖ ≤ √(L / μ) * C`. -/
theorem norm_globalMinimizer_le {d : ℕ} {μ L C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a)
    (hb : HasBoundedSampleMinimizers C f) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer f a t‖ ≤ Real.sqrt (L / μ) * C := by
  have hsq := norm_globalMinimizer_sq_le hf ha hb ht
  have hrhs : (L / μ) * C ^ 2 = (Real.sqrt (L / μ) * C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hf.L_pos.le hf.μ_pos.le)]
  rw [hrhs] at hsq
  have hnonneg : 0 ≤ Real.sqrt (L / μ) * C :=
    mul_nonneg (Real.sqrt_nonneg _) hb.C_pos.le
  nlinarith [norm_nonneg (globalMinimizer f a t)]

end TrackingErrorAndMinimizerBound

end Papers.arxiv_2510_13052

end
