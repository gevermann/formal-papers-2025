module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Perceptron Algorithm and Novikoff Convergence

This module formalizes binary linear and affine separability, the pass-based Perceptron learning
algorithm, Novikoff's mistake bound and finite-termination theorem for linearly separable
datasets, its extension to affinely separable datasets via the homogeneous lift `x ↦ (x, 1)`, a
counterexample showing that strict inequality `< 0` in the misclassification check causes
premature termination from zero initialization, and the Min–Max and Standard feature scalers.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2510_18862

open scoped InnerProductSpace

public section

/-! ### Binary Labeling, Separability, and Hyperplane Distance -/

/-- A labeling function `f` on a finite dataset `S` in `ℝ^D` is binary if it takes values in
`{-1, 1}` on every point of `S`. -/
def IsBinaryLabeling {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ x ∈ S, f x = -1 ∨ f x = 1

/-- Characterization of `IsBinaryLabeling`. -/
@[simp]
theorem isBinaryLabeling_iff {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsBinaryLabeling S f ↔ ∀ x ∈ S, f x = -1 ∨ f x = 1 := by rfl

/-- Every binary label satisfies `f x ^ 2 = 1`. -/
theorem IsBinaryLabeling.sq_eq_one {D : ℕ} {S : Finset (EuclideanSpace ℝ (Fin D))}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsBinaryLabeling S f)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ S) : f x ^ 2 = 1 := by
  rcases hf x hx with h | h <;> rw [h] <;> norm_num

/-- A finite dataset `S` with labeling `f` is affinely separable if there exist a weight vector
`w` and bias `b` such that `⟪w, x⟫_ℝ + b < 0` on `f⁻¹(-1) ∩ S` and `⟪w, x⟫_ℝ + b > 0` on
`f⁻¹(1) ∩ S`. -/
def IsAffinelySeparable {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∃ (w : EuclideanSpace ℝ (Fin D)) (b : ℝ),
    (∀ x ∈ S, f x = -1 → ⟪w, x⟫_ℝ + b < 0) ∧
    (∀ x ∈ S, f x = 1 → ⟪w, x⟫_ℝ + b > 0)

/-- Characterization of `IsAffinelySeparable`. -/
@[simp]
theorem isAffinelySeparable_iff {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsAffinelySeparable S f ↔
      ∃ (w : EuclideanSpace ℝ (Fin D)) (b : ℝ),
        (∀ x ∈ S, f x = -1 → ⟪w, x⟫_ℝ + b < 0) ∧
        (∀ x ∈ S, f x = 1 → ⟪w, x⟫_ℝ + b > 0) := by rfl

/-- A finite dataset `S` with labeling `f` is linearly separable if it is separated by a linear
hyperplane through the origin (`b = 0`). -/
def IsLinearlySeparable {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin D),
    (∀ x ∈ S, f x = -1 → ⟪w, x⟫_ℝ < 0) ∧
    (∀ x ∈ S, f x = 1 → ⟪w, x⟫_ℝ > 0)

/-- Characterization of `IsLinearlySeparable`. -/
@[simp]
theorem isLinearlySeparable_iff {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D)))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsLinearlySeparable S f ↔
      ∃ w : EuclideanSpace ℝ (Fin D),
        (∀ x ∈ S, f x = -1 → ⟪w, x⟫_ℝ < 0) ∧
        (∀ x ∈ S, f x = 1 → ⟪w, x⟫_ℝ > 0) := by rfl

/-- Every linearly separable dataset is affinely separable with zero bias. -/
theorem IsLinearlySeparable.toAffinelySeparable {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (h : IsLinearlySeparable S f) : IsAffinelySeparable S f := by
  rcases h with ⟨w, hneg, hpos⟩
  exact ⟨w, 0, fun x hx hf ↦ by simpa using hneg x hx hf,
    fun x hx hf ↦ by simpa using hpos x hx hf⟩

/-- Under a binary labeling, affine separability is equivalent to strict positivity of
`f x * (⟪w, x⟫_ℝ + b)` on `S`. -/
theorem isAffinelySeparable_iff_pos_mul {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsBinaryLabeling S f) :
    IsAffinelySeparable S f ↔
      ∃ (w : EuclideanSpace ℝ (Fin D)) (b : ℝ), ∀ x ∈ S, 0 < f x * (⟪w, x⟫_ℝ + b) := by
  constructor
  · rintro ⟨w, b, hneg, hpos⟩
    refine ⟨w, b, fun x hx ↦ ?_⟩
    rcases hf x hx with h | h
    · rw [h]; linarith [hneg x hx h]
    · rw [h]; linarith [hpos x hx h]
  · rintro ⟨w, b, hmul⟩
    refine ⟨w, b, fun x hx h ↦ ?_, fun x hx h ↦ ?_⟩
    · have h1 := hmul x hx; rw [h] at h1; linarith
    · have h1 := hmul x hx; rw [h] at h1; linarith

/-- Under a binary labeling, linear separability is equivalent to strict positivity of
`f x * ⟪w, x⟫_ℝ` on `S`. -/
theorem isLinearlySeparable_iff_pos_mul {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : IsBinaryLabeling S f) :
    IsLinearlySeparable S f ↔
      ∃ w : EuclideanSpace ℝ (Fin D), ∀ x ∈ S, 0 < f x * ⟪w, x⟫_ℝ := by
  constructor
  · rintro ⟨w, hneg, hpos⟩
    refine ⟨w, fun x hx ↦ ?_⟩
    rcases hf x hx with h | h
    · rw [h]; linarith [hneg x hx h]
    · rw [h]; linarith [hpos x hx h]
  · rintro ⟨w, hmul⟩
    refine ⟨w, fun x hx h ↦ ?_, fun x hx h ↦ ?_⟩
    · have h1 := hmul x hx; rw [h] at h1; linarith
    · have h1 := hmul x hx; rw [h] at h1; linarith

/-- The linear hyperplane orthogonal to `u` in `ℝ^D`. -/
def linearHyperplane {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    Set (EuclideanSpace ℝ (Fin D)) :=
  {y | ⟪u, y⟫_ℝ = 0}

/-- Membership characterization for `linearHyperplane`. -/
@[simp]
theorem mem_linearHyperplane_iff {D : ℕ} (u y : EuclideanSpace ℝ (Fin D)) :
    y ∈ linearHyperplane u ↔ ⟪u, y⟫_ℝ = 0 := by rfl

/-- Orthogonal decomposition of `x` along a unit normal vector `u` and `linearHyperplane u`:
`x = ⟪u, x⟫_ℝ • u + (x - ⟪u, x⟫_ℝ • u)`. -/
theorem orthogonal_decomp_hyperplane {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin D)) :
    x = ⟪u, x⟫_ℝ • u + (x - ⟪u, x⟫_ℝ • u) ∧
      x - ⟪u, x⟫_ℝ • u ∈ linearHyperplane u := by
  refine ⟨by abel, ?_⟩
  rw [mem_linearHyperplane_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- The Euclidean distance from `x` to the linear hyperplane orthogonal to a unit vector `u`
equals `|⟪u, x⟫_ℝ|`. -/
theorem dist_hyperplane_eq {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin D)) :
    Metric.infDist x (linearHyperplane u) = |⟪u, x⟫_ℝ| := by
  have hproj : x - ⟪u, x⟫_ℝ • u ∈ linearHyperplane u := (orthogonal_decomp_hyperplane hu x).2
  apply le_antisymm
  · calc Metric.infDist x (linearHyperplane u)
        ≤ dist x (x - ⟪u, x⟫_ℝ • u) := Metric.infDist_le_dist_of_mem hproj
      _ = ‖⟪u, x⟫_ℝ • u‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ = |⟪u, x⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  · refine (Metric.le_infDist ⟨_, hproj⟩).mpr fun y hy ↦ ?_
    have hy0 : ⟪u, y⟫_ℝ = 0 := hy
    have hcs : |⟪u, x - y⟫_ℝ| ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
    rwa [inner_sub_right, hy0, sub_zero, hu, one_mul, ← dist_eq_norm] at hcs

/-- For a correctly classified point `x` with binary label `f x ∈ {-1, 1}`, the signed margin
`f x * ⟪u, x⟫_ℝ` equals `|⟪u, x⟫_ℝ|` and the distance to `linearHyperplane u`. -/
theorem signed_margin_eq_dist_hyperplane {D : ℕ} {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : f x = -1 ∨ f x = 1) (hpos : 0 < f x * ⟪u, x⟫_ℝ) :
    f x * ⟪u, x⟫_ℝ = |⟪u, x⟫_ℝ| ∧
      f x * ⟪u, x⟫_ℝ = Metric.infDist x (linearHyperplane u) := by
  have habs : f x * ⟪u, x⟫_ℝ = |⟪u, x⟫_ℝ| := by
    rcases hf with h | h <;> rw [h] at hpos ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  exact ⟨habs, habs.trans (dist_hyperplane_eq hu x).symm⟩

/-- Every nonempty linearly separable binary-labeled finite dataset admits a unit separating
vector with a strictly positive margin. -/
theorem exists_unit_separator_with_margin {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hne : S.Nonempty) (hf : IsBinaryLabeling S f) (hsep : IsLinearlySeparable S f) :
    ∃ (u : EuclideanSpace ℝ (Fin D)) (d : ℝ),
      ‖u‖ = 1 ∧ 0 < d ∧ ∀ x ∈ S, d ≤ f x * ⟪u, x⟫_ℝ := by
  obtain ⟨w, hw⟩ := (isLinearlySeparable_iff_pos_mul hf).mp hsep
  have ⟨x₀, hx₀⟩ := hne
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hpos := hw x₀ hx₀; simp [h0] at hpos
  let u : EuclideanSpace ℝ (Fin D) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm), inv_mul_cancel₀ hwnorm.ne']
  let d : ℝ := S.inf' hne fun x ↦ f x * ⟪u, x⟫_ℝ
  have hd_pos : 0 < d := by
    refine (Finset.lt_inf'_iff _).mpr fun x hx ↦ ?_
    change 0 < f x * ⟪‖w‖⁻¹ • w, x⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real]
    have : f x * (‖w‖⁻¹ * ⟪w, x⟫_ℝ) = ‖w‖⁻¹ * (f x * ⟪w, x⟫_ℝ) := by ring
    rw [this]
    exact mul_pos (inv_pos.mpr hwnorm) (hw x hx)
  exact ⟨u, d, hu, hd_pos, fun x hx ↦ Finset.inf'_le (fun y ↦ f y * ⟪u, y⟫_ℝ) hx⟩

/-! ### Pass-Based Perceptron Algorithm and Strict-Inequality Counterexample -/

/-- Single affine perceptron update step on sample `x`: if `(⟪w, x⟫_ℝ + b) * f x ≤ 0`, update
`(w, b, m) ↦ (w + f x • x, b + f x, m + 1)`; otherwise leave `(w, b, m)` unchanged. -/
noncomputable def perceptronStep {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (state : EuclideanSpace ℝ (Fin D) × ℝ × ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) × ℝ × ℕ := by
  classical
  exact if (⟪state.1, x⟫_ℝ + state.2.1) * f x ≤ 0 then
    (state.1 + f x • x, state.2.1 + f x, state.2.2 + 1)
  else state

/-- Affine perceptron step when the sample is misclassified (`(⟪w, x⟫_ℝ + b) * f x ≤ 0`). -/
theorem perceptronStep_of_nonpos {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w x : EuclideanSpace ℝ (Fin D)) (b : ℝ) (m : ℕ) (h : (⟪w, x⟫_ℝ + b) * f x ≤ 0) :
    perceptronStep f (w, b, m) x = (w + f x • x, b + f x, m + 1) := by
  classical
  change (if (⟪w, x⟫_ℝ + b) * f x ≤ 0 then (w + f x • x, b + f x, m + 1) else (w, b, m)) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Affine perceptron step when the sample is strictly correctly classified. -/
theorem perceptronStep_of_pos {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w x : EuclideanSpace ℝ (Fin D)) (b : ℝ) (m : ℕ) (h : 0 < (⟪w, x⟫_ℝ + b) * f x) :
    perceptronStep f (w, b, m) x = (w, b, m) := by
  classical
  change (if (⟪w, x⟫_ℝ + b) * f x ≤ 0 then (w + f x • x, b + f x, m + 1) else (w, b, m)) = _
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

/-- One complete pass of the affine perceptron algorithm over `L` starting from `(w, b, 0)`. -/
noncomputable def perceptronPass {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    EuclideanSpace ℝ (Fin D) × ℝ × ℕ :=
  L.foldl (perceptronStep f) (w, b, 0)

/-- Unfolding lemma for `perceptronPass`. -/
theorem perceptronPass_def {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    perceptronPass f L w b = L.foldl (perceptronStep f) (w, b, 0) := by rfl

/-- On the empty list, an affine perceptron pass performs no updates. -/
@[simp]
theorem perceptronPass_nil {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) : perceptronPass f [] w b = (w, b, 0) := by rfl

/-- Iterated passes of the affine perceptron algorithm starting from `(0, 0)`, freezing once a
complete pass records `0` mistakes. Pass index `k` yields the state after `k + 1` passes. -/
noncomputable def perceptronIter {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) : ℕ → EuclideanSpace ℝ (Fin D) × ℝ × ℕ
  | 0 => perceptronPass f L 0 0
  | k + 1 =>
    let st := perceptronIter f L k
    if st.2.2 = 0 then st else perceptronPass f L st.1 st.2.1

/-- First pass (`k = 0`) of `perceptronIter`. -/
@[simp]
theorem perceptronIter_zero {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) :
    perceptronIter f L 0 = perceptronPass f L 0 0 := by rfl

/-- Step recurrence for `perceptronIter`. -/
theorem perceptronIter_succ {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (k : ℕ) :
    perceptronIter f L (k + 1) =
      let st := perceptronIter f L k
      if st.2.2 = 0 then st else perceptronPass f L st.1 st.2.1 := by rfl

/-- Single linear (zero-bias) perceptron update step on sample `x`: if `⟪w, x⟫_ℝ * f x ≤ 0`,
update `(w, m) ↦ (w + f x • x, m + 1)`; otherwise leave `(w, m)` unchanged. -/
noncomputable def linearPerceptronStep {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (state : EuclideanSpace ℝ (Fin D) × ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) × ℕ := by
  classical
  exact if ⟪state.1, x⟫_ℝ * f x ≤ 0 then (state.1 + f x • x, state.2 + 1) else state

/-- Linear perceptron step when the sample is misclassified (`⟪w, x⟫_ℝ * f x ≤ 0`). -/
theorem linearPerceptronStep_of_nonpos {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w x : EuclideanSpace ℝ (Fin D)) (m : ℕ) (h : ⟪w, x⟫_ℝ * f x ≤ 0) :
    linearPerceptronStep f (w, m) x = (w + f x • x, m + 1) := by
  classical
  change (if ⟪w, x⟫_ℝ * f x ≤ 0 then (w + f x • x, m + 1) else (w, m)) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Linear perceptron step when the sample is strictly correctly classified. -/
theorem linearPerceptronStep_of_pos {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w x : EuclideanSpace ℝ (Fin D)) (m : ℕ) (h : 0 < ⟪w, x⟫_ℝ * f x) :
    linearPerceptronStep f (w, m) x = (w, m) := by
  classical
  change (if ⟪w, x⟫_ℝ * f x ≤ 0 then (w + f x • x, m + 1) else (w, m)) = _
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

/-- One complete pass of the linear (zero-bias) perceptron algorithm over `L` from `(w, 0)`. -/
noncomputable def linearPerceptronPass {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) × ℕ :=
  L.foldl (linearPerceptronStep f) (w, 0)

/-- Unfolding lemma for `linearPerceptronPass`. -/
theorem linearPerceptronPass_def {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) :
    linearPerceptronPass f L w = L.foldl (linearPerceptronStep f) (w, 0) := by rfl

/-- On the empty list, a linear perceptron pass performs no updates. -/
@[simp]
theorem linearPerceptronPass_nil {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) : linearPerceptronPass f [] w = (w, 0) := by rfl

private theorem foldl_linearPerceptronStep_le {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (m : ℕ) :
    m ≤ (L.foldl (linearPerceptronStep f) (w, m)).2 := by
  induction L generalizing w m with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases h : ⟪w, x⟫_ℝ * f x ≤ 0
    · rw [linearPerceptronStep_of_nonpos f w x m h]
      exact Nat.le_trans (Nat.le_succ m) (ih (w + f x • x) (m + 1))
    · rw [linearPerceptronStep_of_pos f w x m (lt_of_not_ge h)]
      exact ih w m

private theorem foldl_linearPerceptronStep_eq {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (m : ℕ)
    (hm : (L.foldl (linearPerceptronStep f) (w, m)).2 = m) :
    L.foldl (linearPerceptronStep f) (w, m) = (w, m) ∧ ∀ x ∈ L, 0 < ⟪w, x⟫_ℝ * f x := by
  induction L generalizing w m with
  | nil => exact ⟨rfl, fun _ hx ↦ by cases hx⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at hm ⊢
    by_cases h : ⟪w, x⟫_ℝ * f x ≤ 0
    · rw [linearPerceptronStep_of_nonpos f w x m h] at hm
      have := foldl_linearPerceptronStep_le f xs (w + f x • x) (m + 1); omega
    · have hpos : 0 < ⟪w, x⟫_ℝ * f x := lt_of_not_ge h
      rw [linearPerceptronStep_of_pos f w x m hpos] at hm ⊢
      obtain ⟨heq, hall⟩ := ih w m hm
      exact ⟨heq, fun y hy ↦ (List.mem_cons.mp hy).elim (fun hxy ↦ hxy ▸ hpos) (hall y)⟩

/-- If a complete linear perceptron pass records zero mistakes, the weight is unchanged and every
point in `L` is strictly correctly classified. -/
theorem linearPerceptronPass_zero_mistakes {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {L : List (EuclideanSpace ℝ (Fin D))} {w : EuclideanSpace ℝ (Fin D)}
    (hm : (linearPerceptronPass f L w).2 = 0) :
    linearPerceptronPass f L w = (w, 0) ∧ ∀ x ∈ L, 0 < f x * ⟪w, x⟫_ℝ := by
  obtain ⟨heq, hall⟩ := foldl_linearPerceptronStep_eq f L w 0 hm
  exact ⟨heq, fun x hx ↦ by simpa [mul_comm] using hall x hx⟩

/-- Iterated passes of the linear (zero-bias) perceptron algorithm starting from `w = 0`, freezing
once a complete pass records `0` mistakes. -/
noncomputable def linearPerceptronIter {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) : ℕ → EuclideanSpace ℝ (Fin D) × ℕ
  | 0 => linearPerceptronPass f L 0
  | k + 1 =>
    let st := linearPerceptronIter f L k
    if st.2 = 0 then st else linearPerceptronPass f L st.1

/-- First pass (`k = 0`) of `linearPerceptronIter`. -/
@[simp]
theorem linearPerceptronIter_zero {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) :
    linearPerceptronIter f L 0 = linearPerceptronPass f L 0 := by rfl

/-- Step recurrence for `linearPerceptronIter`. -/
theorem linearPerceptronIter_succ {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (k : ℕ) :
    linearPerceptronIter f L (k + 1) =
      let st := linearPerceptronIter f L k
      if st.2 = 0 then st else linearPerceptronPass f L st.1 := by rfl

/-- Whenever `linearPerceptronIter` reaches mistake count `0`, its weight strictly classifies
every sample in `L`. -/
theorem linearPerceptronIter_classifies_of_zero {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {L : List (EuclideanSpace ℝ (Fin D))} {k : ℕ} (hm : (linearPerceptronIter f L k).2 = 0) :
    ∀ x ∈ L, 0 < f x * ⟪(linearPerceptronIter f L k).1, x⟫_ℝ := by
  induction k with
  | zero =>
    rw [linearPerceptronIter_zero] at hm ⊢
    obtain ⟨heq, hall⟩ := linearPerceptronPass_zero_mistakes hm
    rw [heq]; exact hall
  | succ k ih =>
    rw [linearPerceptronIter_succ] at hm ⊢
    dsimp only at hm ⊢
    split_ifs at hm ⊢ with hk
    · exact ih hk
    · obtain ⟨heq, hall⟩ := linearPerceptronPass_zero_mistakes hm
      rw [heq]; exact hall

/-- Cumulative weight updates performed by `linearPerceptronIter` through pass `k`. -/
noncomputable def linearPerceptronTotalUpdates {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) : ℕ → ℕ
  | 0 => (linearPerceptronPass f L 0).2
  | k + 1 =>
    linearPerceptronTotalUpdates f L k +
      if (linearPerceptronIter f L k).2 = 0 then 0 else (linearPerceptronIter f L (k + 1)).2

/-- Cumulative updates after the first pass (`k = 0`). -/
@[simp]
theorem linearPerceptronTotalUpdates_zero {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) :
    linearPerceptronTotalUpdates f L 0 = (linearPerceptronPass f L 0).2 := by rfl

/-- Step recurrence for `linearPerceptronTotalUpdates`. -/
theorem linearPerceptronTotalUpdates_succ {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (k : ℕ) :
    linearPerceptronTotalUpdates f L (k + 1) =
      linearPerceptronTotalUpdates f L k +
        if (linearPerceptronIter f L k).2 = 0 then 0
        else (linearPerceptronIter f L (k + 1)).2 := by rfl

/-- Strict-inequality single perceptron step, updating only when `(⟪w, x⟫_ℝ + b) * f x < 0`. -/
noncomputable def strictPerceptronStep {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (state : EuclideanSpace ℝ (Fin D) × ℝ × ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) × ℝ × ℕ := by
  classical
  exact if (⟪state.1, x⟫_ℝ + state.2.1) * f x < 0 then
    (state.1 + f x • x, state.2.1 + f x, state.2.2 + 1)
  else state

/-- Strict-inequality pass of the affine perceptron algorithm over `L` using `< 0`. -/
noncomputable def strictPerceptronPass {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    EuclideanSpace ℝ (Fin D) × ℝ × ℕ :=
  L.foldl (strictPerceptronStep f) (w, b, 0)

/-- Unfolding lemma for `strictPerceptronPass`. -/
theorem strictPerceptronPass_def {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    strictPerceptronPass f L w b = L.foldl (strictPerceptronStep f) (w, b, 0) := by rfl

/-- Counterexample showing that strict inequality `< 0` in the misclassification test causes
premature termination from `(0, 0)` with `m = 0` on a linearly separable singleton dataset while
failing to separate it. -/
theorem strictPerceptronPass_erratum_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    let S : Finset (EuclideanSpace ℝ (Fin 1)) := {x₀}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    S.Nonempty ∧ IsBinaryLabeling S f ∧ IsLinearlySeparable S f ∧
      strictPerceptronPass f [x₀] 0 0 = (0, 0, 0) ∧
      ¬ (0 < (⟪(0 : EuclideanSpace ℝ (Fin 1)), x₀⟫_ℝ + 0) * f x₀) := by
  intro x₀ S f
  refine ⟨⟨x₀, Finset.mem_singleton_self x₀⟩, fun _ _ ↦ Or.inr rfl, ?_, ?_, by simp [f]⟩
  · refine ⟨x₀, fun _ _ hneg ↦ by norm_num [f] at hneg, fun x hx _ ↦ ?_⟩
    rw [Finset.mem_singleton.mp hx]
    change 0 < ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ
    rw [EuclideanSpace.inner_single_left]; simp
  · rw [strictPerceptronPass_def, List.foldl_cons, List.foldl_nil]
    classical
    change (if (⟪(0 : EuclideanSpace ℝ (Fin 1)), x₀⟫_ℝ + 0) * f x₀ < 0 then _ else _) = _
    have h0 : ¬ ((⟪(0 : EuclideanSpace ℝ (Fin 1)), x₀⟫_ℝ + 0) * f x₀ < 0) := by simp [f]
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt h0

/-! ### Novikoff's Perceptron Convergence Theorem -/

private theorem perceptron_update_invariants {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {R d : ℝ} {u w x : EuclideanSpace ℝ (Fin D)}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hmargin : ∀ y ∈ S, d ≤ f y * ⟪u, y⟫_ℝ)
    (hxS : x ∈ S) (hmis : f x * ⟪w, x⟫_ℝ ≤ 0) :
    ⟪w, u⟫_ℝ + d ≤ ⟪w + f x • x, u⟫_ℝ ∧ ‖w + f x • x‖ ^ 2 ≤ ‖w‖ ^ 2 + R ^ 2 := by
  have hxR : ‖x‖ ≤ R := by
    have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R := hS hxS
    simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  have hxsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hfsq : f x ^ 2 = 1 := hf.sq_eq_one hxS
  constructor
  · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm u x]
    linarith [hmargin x hxS]
  · rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w (f x • x),
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hfsq, one_mul]
    linarith

private theorem novikoff_bound_of_invariants {D : ℕ} {R d : ℝ} {u w : EuclideanSpace ℝ (Fin D)}
    {M : ℕ} (hu : ‖u‖ = 1) (hd : 0 < d) (h1 : (M : ℝ) * d ≤ ⟪w, u⟫_ℝ)
    (h2 : ‖w‖ ^ 2 ≤ (M : ℝ) * R ^ 2) : (M : ℝ) ≤ R ^ 2 / d ^ 2 := by
  have hcs : |⟪w, u⟫_ℝ| ≤ ‖w‖ * ‖u‖ := abs_real_inner_le_norm w u
  rw [hu, mul_one] at hcs
  have h3 : (M : ℝ) * d ≤ ‖w‖ := le_trans h1 (le_trans (le_abs_self _) hcs)
  have hMd_nn : 0 ≤ (M : ℝ) * d := mul_nonneg (Nat.cast_nonneg M) hd.le
  have hsq : ((M : ℝ) * d) ^ 2 ≤ (M : ℝ) * R ^ 2 :=
    le_trans (by nlinarith [norm_nonneg w]) h2
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) M) with hM0 | hMpos
  · rw [← hM0]; positivity
  · rw [le_div_iff₀ (sq_pos_of_pos hd)]
    exact le_of_mul_le_mul_left (by linarith : (M : ℝ) * ((M : ℝ) * d ^ 2) ≤ (M : ℝ) * R ^ 2) hMpos

/-- Novikoff's mistake bound: for any valid linear perceptron update sequence `w` on a binary
labeled dataset `S ⊆ closedBall 0 R` with unit separator `u` and margin `d > 0`, every step
satisfies `⟪w k, u⟫_ℝ ≥ k * d` and `‖w k‖ ^ 2 ≤ k * R ^ 2`, and `M ≤ R ^ 2 / d ^ 2`. -/
theorem perceptron_mistake_bound {D : ℕ} {S : Finset (EuclideanSpace ℝ (Fin D))}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {R d : ℝ} {u : EuclideanSpace ℝ (Fin D)}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hu : ‖u‖ = 1) (hd : 0 < d)
    (hmargin : ∀ x ∈ S, d ≤ f x * ⟪u, x⟫_ℝ)
    (M : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin D)) (hw0 : w 0 = 0)
    (hstep : ∀ k < M, ∃ x ∈ S, f x * ⟪w k, x⟫_ℝ ≤ 0 ∧ w (k + 1) = w k + f x • x) :
    (∀ k ≤ M, (k : ℝ) * d ≤ ⟪w k, u⟫_ℝ) ∧
      (∀ k ≤ M, ‖w k‖ ^ 2 ≤ (k : ℝ) * R ^ 2) ∧
      (M : ℝ) ≤ R ^ 2 / d ^ 2 := by
  have hinv : ∀ k ≤ M, (k : ℝ) * d ≤ ⟪w k, u⟫_ℝ ∧ ‖w k‖ ^ 2 ≤ (k : ℝ) * R ^ 2 := by
    intro k hk
    induction k with
    | zero => simp [hw0]
    | succ k ih =>
      obtain ⟨x, hxS, hmis, hwk⟩ := hstep k (Nat.lt_of_succ_le hk)
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hu', hn'⟩ := perceptron_update_invariants hS hf hmargin hxS hmis
      rw [hwk]; push_cast
      exact ⟨by linarith, by linarith⟩
  exact ⟨fun k hk ↦ (hinv k hk).1, fun k hk ↦ (hinv k hk).2,
    novikoff_bound_of_invariants hu hd (hinv M le_rfl).1 (hinv M le_rfl).2⟩

private theorem foldl_linearPerceptronStep_invariants {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {R d : ℝ} {u : EuclideanSpace ℝ (Fin D)}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hmargin : ∀ x ∈ S, d ≤ f x * ⟪u, x⟫_ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (hL : ∀ x ∈ L, x ∈ S)
    (w : EuclideanSpace ℝ (Fin D)) (m : ℕ) :
    let res := L.foldl (linearPerceptronStep f) (w, m)
    ⟪w, u⟫_ℝ - (m : ℝ) * d ≤ ⟪res.1, u⟫_ℝ - (res.2 : ℝ) * d ∧
      ‖res.1‖ ^ 2 - (res.2 : ℝ) * R ^ 2 ≤ ‖w‖ ^ 2 - (m : ℝ) * R ^ 2 := by
  induction L generalizing w m with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep :
        let st := linearPerceptronStep f (w, m) x
        ⟪w, u⟫_ℝ - (m : ℝ) * d ≤ ⟪st.1, u⟫_ℝ - (st.2 : ℝ) * d ∧
          ‖st.1‖ ^ 2 - (st.2 : ℝ) * R ^ 2 ≤ ‖w‖ ^ 2 - (m : ℝ) * R ^ 2 := by
      dsimp only
      by_cases h : ⟪w, x⟫_ℝ * f x ≤ 0
      · rw [linearPerceptronStep_of_nonpos f w x m h]
        obtain ⟨h1, h2⟩ := perceptron_update_invariants hS hf hmargin
          (hL x (List.mem_cons_self ..)) (by simpa [mul_comm] using h)
        push_cast; exact ⟨by linarith, by linarith⟩
      · rw [linearPerceptronStep_of_pos f w x m (lt_of_not_ge h)]
        exact ⟨le_rfl, le_rfl⟩
    set st := linearPerceptronStep f (w, m) x
    have hrest := ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) st.1 st.2
    exact ⟨le_trans hstep.1 hrest.1, le_trans hrest.2 hstep.2⟩

private theorem linearPerceptronIter_invariants {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {R d : ℝ} {u : EuclideanSpace ℝ (Fin D)}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hmargin : ∀ x ∈ S, d ≤ f x * ⟪u, x⟫_ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (hL : ∀ x ∈ L, x ∈ S) (k : ℕ) :
    (linearPerceptronTotalUpdates f L k : ℝ) * d ≤ ⟪(linearPerceptronIter f L k).1, u⟫_ℝ ∧
      ‖(linearPerceptronIter f L k).1‖ ^ 2 ≤ (linearPerceptronTotalUpdates f L k : ℝ) * R ^ 2 := by
  induction k with
  | zero =>
    have h0 := foldl_linearPerceptronStep_invariants hS hf hmargin L hL 0 0
    simp only [Nat.cast_zero, zero_mul, sub_zero, inner_zero_left, norm_zero, sq, mul_zero] at h0
    rw [linearPerceptronIter_zero, linearPerceptronTotalUpdates_zero, linearPerceptronPass_def]
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  | succ k ih =>
    rw [linearPerceptronIter_succ, linearPerceptronTotalUpdates_succ]
    dsimp only
    split_ifs with hk
    · simpa [hk] using ih
    · have hp := foldl_linearPerceptronStep_invariants hS hf hmargin L hL
        (linearPerceptronIter f L k).1 0
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hp
      have hsucc : (linearPerceptronIter f L (k + 1)).2 =
          (linearPerceptronPass f L (linearPerceptronIter f L k).1).2 := by
        rw [linearPerceptronIter_succ]
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [hsucc, linearPerceptronPass_def]; push_cast
      exact ⟨by linarith [ih.1, hp.1], by linarith [ih.2, hp.2]⟩

/-- Quantitative finite-termination theorem for the pass-based linear perceptron algorithm: given
a unit separator `u` with margin `d > 0`, the algorithm stops with `m = 0`, classifies every point
of `S`, and performs at most `R ^ 2 / d ^ 2` total updates. -/
theorem perceptron_linear_terminates_with_bound {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {R d : ℝ} {u : EuclideanSpace ℝ (Fin D)} {L : List (EuclideanSpace ℝ (Fin D))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hu : ‖u‖ = 1) (hd : 0 < d)
    (hmargin : ∀ x ∈ S, d ≤ f x * ⟪u, x⟫_ℝ) (hL : ∀ x, x ∈ L ↔ x ∈ S) :
    ∃ k : ℕ, (linearPerceptronIter f L k).2 = 0 ∧
      (∀ x ∈ S, 0 < f x * ⟪(linearPerceptronIter f L k).1, x⟫_ℝ) ∧
      (linearPerceptronTotalUpdates f L k : ℝ) ≤ R ^ 2 / d ^ 2 := by
  have hbound : ∀ k : ℕ, (linearPerceptronTotalUpdates f L k : ℝ) ≤ R ^ 2 / d ^ 2 := fun k ↦ by
    have ⟨h1, h2⟩ := linearPerceptronIter_invariants hS hf hmargin L (fun x hx ↦ (hL x).mp hx) k
    exact novikoff_bound_of_invariants hu hd h1 h2
  let N : ℕ := ⌊R ^ 2 / d ^ 2⌋₊
  have hex : ∃ k ≤ N, (linearPerceptronIter f L k).2 = 0 := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k ≤ N, k + 1 ≤ linearPerceptronTotalUpdates f L k := by
      intro k hk
      induction k with
      | zero =>
        have h0 := hall 0 (Nat.zero_le N)
        rw [linearPerceptronTotalUpdates_zero]; rw [linearPerceptronIter_zero] at h0; omega
      | succ k ih =>
        have hkN := Nat.le_of_succ_le hk
        have hprev := ih hkN
        have hk0 := hall k hkN
        have hks := hall (k + 1) hk
        rw [linearPerceptronTotalUpdates_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]; omega
    have hcast : ((N : ℝ) + 1) ≤ (linearPerceptronTotalUpdates f L N : ℝ) := by
      exact_mod_cast hgrow N le_rfl
    linarith [hbound N, Nat.lt_floor_add_one (R ^ 2 / d ^ 2)]
  obtain ⟨k, _, hm0⟩ := hex
  exact ⟨k, hm0, fun x hx ↦ linearPerceptronIter_classifies_of_zero hm0 x ((hL x).mpr hx),
    hbound k⟩

/-- Finite-termination theorem for the linear perceptron algorithm on any linearly separable
binary-labeled finite dataset `S ⊆ closedBall 0 R`. -/
theorem perceptron_linear_terminates {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {R : ℝ} {L : List (EuclideanSpace ℝ (Fin D))}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hf : IsBinaryLabeling S f) (hsep : IsLinearlySeparable S f)
    (hL : ∀ x, x ∈ L ↔ x ∈ S) :
    ∃ k : ℕ, (linearPerceptronIter f L k).2 = 0 ∧
      ∀ x ∈ S, 0 < f x * ⟪(linearPerceptronIter f L k).1, x⟫_ℝ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hLnil : L = [] := by
      cases L with
      | nil => rfl
      | cons x _ => exact absurd ((hL x).mp (List.mem_cons_self ..)) (Finset.notMem_empty x)
    subst hLnil
    exact ⟨0, by simp, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
  · obtain ⟨u, d, hu, hd, hmargin⟩ := exists_unit_separator_with_margin hne hf hsep
    obtain ⟨k, hm0, hcls, _⟩ := perceptron_linear_terminates_with_bound hS hf hu hd hmargin hL
    exact ⟨k, hm0, hcls⟩

/-! ### Homogeneous Embedding and Affine Perceptron Convergence -/

/-- Augment `(w, b)` into `ℝ^{D + 1}` via `Fin.snoc`. -/
def affineAugment {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.snoc w.ofLp b)

/-- Unfolding lemma for `affineAugment`. -/
theorem affineAugment_def {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    affineAugment w b = WithLp.toLp 2 (Fin.snoc w.ofLp b) := by rfl

/-- First `D` coordinates of `affineAugment`. -/
@[simp]
theorem affineAugment_castSucc {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) (i : Fin D) :
    (affineAugment w b).ofLp i.castSucc = w.ofLp i := by
  rw [affineAugment_def, WithLp.ofLp_toLp, Fin.snoc_castSucc]

/-- Final coordinate of `affineAugment`. -/
@[simp]
theorem affineAugment_last {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    (affineAugment w b).ofLp (Fin.last D) = b := by
  rw [affineAugment_def, WithLp.ofLp_toLp, Fin.snoc_last]

/-- Homogeneous embedding `x ↦ (x, 1)` from `ℝ^D` into `ℝ^{D + 1}`. -/
def affineLift {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 1)

/-- Unfolding lemma for `affineLift`. -/
theorem affineLift_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    affineLift x = WithLp.toLp 2 (Fin.snoc x.ofLp 1) := by rfl

/-- Projection onto the first `D` coordinates, left inverse to `affineLift`. -/
def affineProj {D : ℕ} (y : EuclideanSpace ℝ (Fin (D + 1))) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (Fin.init y.ofLp)

/-- `affineProj` is a left inverse to `affineLift`. -/
@[simp]
theorem affineProj_affineLift {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    affineProj (affineLift x) = x := by
  ext i
  simp [affineProj, affineLift, Fin.init_def]

/-- The homogeneous lift `affineLift` is injective. -/
theorem affineLift_injective {D : ℕ} : Function.Injective (@affineLift D) :=
  Function.LeftInverse.injective affineProj_affineLift

/-- The homogeneous lift packaged as an embedding `ℝ^D ↪ ℝ^{D + 1}`. -/
def affineLiftEmb {D : ℕ} : EuclideanSpace ℝ (Fin D) ↪ EuclideanSpace ℝ (Fin (D + 1)) :=
  ⟨affineLift, affineLift_injective⟩

/-- Evaluation of `affineLiftEmb`. -/
@[simp]
theorem affineLiftEmb_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    affineLiftEmb x = affineLift x := by rfl

/-- Inner product identity for the homogeneous lift:
`⟪(w, b), (x, 1)⟫_ℝ = ⟪w, x⟫_ℝ + b`. -/
theorem inner_affineLift {D : ℕ} (w x : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    ⟪WithLp.toLp 2 (Fin.snoc w.ofLp b), affineLift x⟫_ℝ = ⟪w, x⟫_ℝ + b := by
  simp only [affineLift_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Squared norm of the homogeneous lift: `‖(x, 1)‖ ^ 2 = ‖x‖ ^ 2 + 1`. -/
theorem norm_sq_affineLift {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ‖affineLift x‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  have h := inner_affineLift x x 1
  rwa [← affineLift_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h

/-- If `(S, f)` is affinely separable and contained in `closedBall 0 R`, then its homogeneous
lift `S.map affineLiftEmb` with label `f ∘ affineProj` is linearly separable in `ℝ^{D + 1}` and
contained in `closedBall 0 (Real.sqrt (R ^ 2 + 1))`. -/
theorem isLinearlySeparable_affineLift {D : ℕ} {S : Finset (EuclideanSpace ℝ (Fin D))}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {R : ℝ}
    (hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R)
    (hsep : IsAffinelySeparable S f) :
    IsLinearlySeparable (S.map affineLiftEmb) (f ∘ affineProj) ∧
      ((S.map affineLiftEmb : Finset (EuclideanSpace ℝ (Fin (D + 1)))) :
        Set (EuclideanSpace ℝ (Fin (D + 1)))) ⊆
        Metric.closedBall 0 (Real.sqrt (R ^ 2 + 1)) := by
  constructor
  · rcases hsep with ⟨w, b, hneg, hpos⟩
    refine ⟨affineAugment w b, ?_, ?_⟩
    · intro y hy hfy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      simp only [affineLiftEmb_apply, Function.comp_apply, affineProj_affineLift] at hfy ⊢
      rw [affineAugment_def, inner_affineLift]; exact hneg x hx hfy
    · intro y hy hfy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      simp only [affineLiftEmb_apply, Function.comp_apply, affineProj_affineLift] at hfy ⊢
      rw [affineAugment_def, inner_affineLift]; exact hpos x hx hfy
  · intro y hy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    simp only [affineLiftEmb_apply, Metric.mem_closedBall, dist_zero_right]
    have hxR : ‖x‖ ≤ R := by
      have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R := hS hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    have hlift : ‖affineLift x‖ ^ 2 ≤ R ^ 2 + 1 := by
      rw [norm_sq_affineLift]; nlinarith [norm_nonneg x]
    exact Real.le_sqrt_of_sq_le hlift

private theorem foldl_perceptronStep_affineLift_comm {D : ℕ}
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (L : List (EuclideanSpace ℝ (Fin D)))
    (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) (m : ℕ) :
    (L.map affineLift).foldl (linearPerceptronStep (f ∘ affineProj)) (affineAugment w b, m) =
      (affineAugment (L.foldl (perceptronStep f) (w, b, m)).1
        (L.foldl (perceptronStep f) (w, b, m)).2.1,
        (L.foldl (perceptronStep f) (w, b, m)).2.2) := by
  induction L generalizing w b m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hinner : ⟪affineAugment w b, affineLift x⟫_ℝ = ⟪w, x⟫_ℝ + b := by
      rw [affineAugment_def, inner_affineLift]
    have hlabel : (f ∘ affineProj) (affineLift x) = f x := by simp [Function.comp]
    have hupd : affineAugment w b + f x • affineLift x = affineAugment (w + f x • x) (b + f x) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [affineLift_def, affineAugment_def]
    by_cases h : (⟪w, x⟫_ℝ + b) * f x ≤ 0
    · have h' : ⟪affineAugment w b, affineLift x⟫_ℝ * (f ∘ affineProj) (affineLift x) ≤ 0 := by
        rw [hinner, hlabel]; exact h
      rw [perceptronStep_of_nonpos f w x b m h,
        linearPerceptronStep_of_nonpos (f ∘ affineProj) (affineAugment w b) (affineLift x) m h',
        hlabel, hupd]
      exact ih (w + f x • x) (b + f x) (m + 1)
    · have hpos : 0 < (⟪w, x⟫_ℝ + b) * f x := lt_of_not_ge h
      have hpos' :
          0 < ⟪affineAugment w b, affineLift x⟫_ℝ * (f ∘ affineProj) (affineLift x) := by
        rw [hinner, hlabel]; exact hpos
      rw [perceptronStep_of_pos f w x b m hpos,
        linearPerceptronStep_of_pos (f ∘ affineProj) (affineAugment w b) (affineLift x) m hpos']
      exact ih w b m

/-- One affine perceptron pass on `L` corresponds identically to one linear perceptron pass on
`L.map affineLift` with augmented weight `(w, b)`. -/
theorem perceptronPass_affineLift_comm {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (w : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    linearPerceptronPass (f ∘ affineProj) (L.map affineLift) (affineAugment w b) =
      (affineAugment (perceptronPass f L w b).1 (perceptronPass f L w b).2.1,
        (perceptronPass f L w b).2.2) :=
  foldl_perceptronStep_affineLift_comm f L w b 0

/-- Iterated affine perceptron passes on `L` correspond identically to iterated linear perceptron
passes on `L.map affineLift`. -/
theorem perceptronIter_affineLift_comm {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (L : List (EuclideanSpace ℝ (Fin D))) (k : ℕ) :
    linearPerceptronIter (f ∘ affineProj) (L.map affineLift) k =
      (affineAugment (perceptronIter f L k).1 (perceptronIter f L k).2.1,
        (perceptronIter f L k).2.2) := by
  have hzero : affineAugment (0 : EuclideanSpace ℝ (Fin D)) 0 = 0 := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  induction k with
  | zero =>
    rw [linearPerceptronIter_zero, perceptronIter_zero, ← hzero]
    exact perceptronPass_affineLift_comm f L 0 0
  | succ k ih =>
    rw [linearPerceptronIter_succ, perceptronIter_succ]; dsimp only; rw [ih]
    split_ifs with hm
    · rfl
    · exact perceptronPass_affineLift_comm f L (perceptronIter f L k).1 (perceptronIter f L k).2.1

/-- Finite-termination theorem for the affine perceptron algorithm on any affinely separable
binary-labeled finite dataset `S`. -/
theorem perceptron_affine_terminates {D : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin D))} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {L : List (EuclideanSpace ℝ (Fin D))}
    (hf : IsBinaryLabeling S f) (hsep : IsAffinelySeparable S f)
    (hL : ∀ x, x ∈ L ↔ x ∈ S) :
    ∃ k : ℕ, (perceptronIter f L k).2.2 = 0 ∧
      ∀ x ∈ S,
        0 < f x * (⟪(perceptronIter f L k).1, x⟫_ℝ + (perceptronIter f L k).2.1) := by
  let R : ℝ := ∑ x ∈ S, ‖x‖
  have hS : (S : Set (EuclideanSpace ℝ (Fin D))) ⊆ Metric.closedBall 0 R := fun x hx ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact Finset.single_le_sum (fun y _ ↦ norm_nonneg y) (Finset.mem_coe.mp hx)
  obtain ⟨hsep', hS'⟩ := isLinearlySeparable_affineLift hS hsep
  have hf' : IsBinaryLabeling (S.map affineLiftEmb) (f ∘ affineProj) := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; simpa [Function.comp] using hf x hx
  have hL' : ∀ y, y ∈ L.map affineLift ↔ y ∈ S.map affineLiftEmb := fun y ↦ by
    simp only [List.mem_map, Finset.mem_map, affineLiftEmb_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, (hL x).mp hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, (hL x).mpr hx, h⟩⟩
  obtain ⟨k, hm0, hcls⟩ := perceptron_linear_terminates hS' hf' hsep' hL'
  have hcomm := perceptronIter_affineLift_comm f L k
  refine ⟨k, ?_, fun x hx ↦ ?_⟩
  · simpa [hcomm] using hm0
  · have hx' := hcls (affineLift x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [hcomm] at hx'
    simpa [Function.comp, affineAugment_def, inner_affineLift] using hx'

/-! ### Feature Normalization Scalers -/

/-- Minimum value of a nonempty feature column `x : Fin N → ℝ`. -/
noncomputable def featureMin {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) x

/-- Maximum value of a nonempty feature column `x : Fin N → ℝ`. -/
noncomputable def featureMax {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) x

/-- Min–Max scaler mapping a feature column `x` via `(x i - x_min) / (x_max - x_min)`. -/
noncomputable def minMaxScale {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (x i - featureMin hN x) / (featureMax hN x - featureMin hN x)

/-- Pointwise evaluation formula for `minMaxScale`. -/
@[simp]
theorem minMaxScale_apply {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (i : Fin N) :
    minMaxScale hN x i = (x i - featureMin hN x) / (featureMax hN x - featureMin hN x) := by rfl

/-- Every entry of `minMaxScale hN x` lies in `[0, 1]` when `featureMin hN x < featureMax hN x`. -/
theorem minMaxScale_mem_Icc {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hspread : featureMin hN x < featureMax hN x) (i : Fin N) :
    minMaxScale hN x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hmin : featureMin hN x ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
  have hmax : x i ≤ featureMax hN x := Finset.le_sup' x (Finset.mem_univ i)
  have hden : 0 < featureMax hN x - featureMin hN x := sub_pos.mpr hspread
  rw [Set.mem_Icc, minMaxScale_apply]
  exact ⟨div_nonneg (sub_nonneg.mpr hmin) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- `minMaxScale` attains `0` at a minimizing index. -/
theorem minMaxScale_attains_zero {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ∃ i : Fin N, minMaxScale hN x i = 0 := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) x
  refine ⟨i, ?_⟩
  rw [minMaxScale_apply]
  change (x i - Finset.univ.inf' _ x) / _ = 0
  rw [← hi, sub_self, zero_div]

/-- `minMaxScale` attains `1` at a maximizing index when `featureMin hN x < featureMax hN x`. -/
theorem minMaxScale_attains_one {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hspread : featureMin hN x < featureMax hN x) :
    ∃ i : Fin N, minMaxScale hN x i = 1 := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) x
  refine ⟨i, ?_⟩
  rw [minMaxScale_apply]
  have hmax : x i = featureMax hN x := hi.symm
  rw [hmax, div_self (sub_ne_zero.mpr hspread.ne')]

/-- Empirical mean of a feature column `x : Fin N → ℝ`. -/
noncomputable def featureMean {N : ℕ} (x : Fin N → ℝ) : ℝ := (∑ i : Fin N, x i) / N

/-- Unfolding lemma for `featureMean`. -/
theorem featureMean_def {N : ℕ} (x : Fin N → ℝ) :
    featureMean x = (∑ i : Fin N, x i) / N := by rfl

/-- Empirical (population) variance of a feature column `x : Fin N → ℝ`. -/
noncomputable def featureVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (x i - featureMean x) ^ 2) / N

/-- Unfolding lemma for `featureVariance`. -/
theorem featureVariance_def {N : ℕ} (x : Fin N → ℝ) :
    featureVariance x = (∑ i : Fin N, (x i - featureMean x) ^ 2) / N := by rfl

/-- Empirical (population) standard deviation of a feature column `x : Fin N → ℝ`. -/
noncomputable def featureStd {N : ℕ} (x : Fin N → ℝ) : ℝ := Real.sqrt (featureVariance x)

/-- Unfolding lemma for `featureStd`. -/
theorem featureStd_def {N : ℕ} (x : Fin N → ℝ) :
    featureStd x = Real.sqrt (featureVariance x) := by rfl

/-- Standard scaler mapping a feature column `x` via `(x i - μ) / σ`. -/
noncomputable def standardScale {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (x i - featureMean x) / featureStd x

/-- Pointwise evaluation formula for `standardScale`. -/
@[simp]
theorem standardScale_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    standardScale x i = (x i - featureMean x) / featureStd x := by rfl

/-- The standardized feature column has mean `0` whenever `0 < N`. -/
theorem featureMean_standardScale {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    featureMean (standardScale x) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [featureMean_def]
  simp only [standardScale_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [featureMean_def, mul_div_cancel₀ _ hNne, sub_self, zero_div, zero_div]

/-- The standardized feature column has variance `1` whenever `0 < N` and `0 < featureStd x`. -/
theorem featureVariance_standardScale {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hσ : 0 < featureStd x) : featureVariance (standardScale x) = 1 := by
  have hvar_pos : 0 < featureVariance x := Real.sqrt_pos.mp (by rwa [← featureStd_def])
  have hσsq : featureStd x ^ 2 = featureVariance x := by
    rw [featureStd_def]; exact Real.sq_sqrt hvar_pos.le
  rw [featureVariance_def, featureMean_standardScale hN x]
  simp only [sub_zero, standardScale_apply, div_pow, ← Finset.sum_div]
  rw [div_right_comm, ← featureVariance_def, hσsq, div_self hvar_pos.ne']

/-- The standardized feature column has standard deviation `1` when `0 < N` and
`0 < featureStd x`. -/
theorem featureStd_standardScale {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hσ : 0 < featureStd x) : featureStd (standardScale x) = 1 := by
  rw [featureStd_def, featureVariance_standardScale hN hσ, Real.sqrt_one]

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Three non-collinear nonzero points in `ℝ^2`: `(1, 0)`, `(-1, 0)`, and `(0, 1)`. -/
def affineWitnessPoint : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]

private theorem affineWitnessPoint_injective : Function.Injective affineWitnessPoint := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso
       have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
       norm_num [affineWitnessPoint] at h0)

/-- The concrete three-point dataset `{(1, 0), (-1, 0), (0, 1)}` in `ℝ^2`. -/
def affineWitnessSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.map ⟨affineWitnessPoint, affineWitnessPoint_injective⟩

/-- List enumeration of `affineWitnessSet`. -/
def affineWitnessList : List (EuclideanSpace ℝ (Fin 2)) :=
  (List.finRange 3).map affineWitnessPoint

/-- Binary labeling on `ℝ^2` assigning `-1` when the second coordinate equals `1` and `1`
otherwise. -/
noncomputable def affineWitnessLabel (x : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if x.ofLp 1 = 1 then -1 else 1

/-- Non-vacuity witness on `{(1, 0), (-1, 0), (0, 1)}` in `ℝ^2`: the dataset has cardinality `3`,
is binary-labeled and affinely separable, is not linearly separable, and the affine perceptron
algorithm terminates in finitely many passes with a strict affine separator. -/
theorem affineWitness_nonvacuous :
    affineWitnessSet.card = 3 ∧
      IsBinaryLabeling affineWitnessSet affineWitnessLabel ∧
      IsAffinelySeparable affineWitnessSet affineWitnessLabel ∧
      ¬ IsLinearlySeparable affineWitnessSet affineWitnessLabel ∧
      ∃ k : ℕ, (perceptronIter affineWitnessLabel affineWitnessList k).2.2 = 0 ∧
        ∀ x ∈ affineWitnessSet,
          0 < affineWitnessLabel x *
            (⟪(perceptronIter affineWitnessLabel affineWitnessList k).1, x⟫_ℝ +
              (perceptronIter affineWitnessLabel affineWitnessList k).2.1) := by
  have hcard : affineWitnessSet.card = 3 := by simp [affineWitnessSet]
  have hf : IsBinaryLabeling affineWitnessSet affineWitnessLabel := fun x _ ↦ by
    classical
    change (if x.ofLp 1 = 1 then (-1 : ℝ) else 1) = -1 ∨
      (if x.ofLp 1 = 1 then (-1 : ℝ) else 1) = 1
    split_ifs <;> simp
  have hlbl0 : affineWitnessLabel (affineWitnessPoint 0) = 1 := by
    classical
    change (if (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 1 = 1 then (-1 : ℝ) else 1) = 1
    norm_num
  have hlbl1 : affineWitnessLabel (affineWitnessPoint 1) = 1 := by
    classical
    change (if (WithLp.toLp 2 (![-1, 0] : Fin 2 → ℝ)).ofLp 1 = 1 then (-1 : ℝ) else 1) = 1
    norm_num
  have hlbl2 : affineWitnessLabel (affineWitnessPoint 2) = -1 := by
    classical
    change (if (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).ofLp 1 = 1 then (-1 : ℝ) else 1) = -1
    norm_num
  have haff : IsAffinelySeparable affineWitnessSet affineWitnessLabel := by
    refine ⟨WithLp.toLp 2 ![0, -2], 1, ?_, ?_⟩
    · intro x hx hfx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      fin_cases i
      · simp [hlbl0] at hfx; norm_num at hfx
      · simp [hlbl1] at hfx; norm_num at hfx
      · simp [affineWitnessPoint, PiLp.inner_apply, Fin.sum_univ_two]
    · intro x hx hfx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      fin_cases i
      · simp [affineWitnessPoint, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [affineWitnessPoint, PiLp.inner_apply, Fin.sum_univ_two]
      · simp [hlbl2] at hfx; norm_num at hfx
  have hnotlin : ¬ IsLinearlySeparable affineWitnessSet affineWitnessLabel := by
    rintro ⟨w, _, hpos⟩
    have h0 : 0 < ⟪w, affineWitnessPoint 0⟫_ℝ :=
      hpos _ (Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩) hlbl0
    have h1 : 0 < ⟪w, affineWitnessPoint 1⟫_ℝ :=
      hpos _ (Finset.mem_map.mpr ⟨1, Finset.mem_univ 1, rfl⟩) hlbl1
    simp only [affineWitnessPoint, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    linarith
  have hL : ∀ x, x ∈ affineWitnessList ↔ x ∈ affineWitnessSet := fun x ↦ by
    simp [affineWitnessList, affineWitnessSet]
  exact ⟨hcard, hf, haff, hnotlin, perceptron_affine_terminates hf haff hL⟩

end

end Papers.arxiv_2510_18862
