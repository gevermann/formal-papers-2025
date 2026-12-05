module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olov Schavemaker, "Separating balls with
   partly random hyperplanes with a view to partly random neural networks", arXiv:2505.10470,
   https://arxiv.org/abs/2505.10470. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Setting: Hyperplanes, Ball Separation, Projective Cones, and Sampling Measures

This module formalizes the geometric, projective, and probabilistic setting of Olov Schavemaker,
*"Separating balls with partly random hyperplanes with a view to partly random neural networks"*
(`arXiv:2505.10470`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2505.10470».hyperplane`, `Papers.«arxiv-2505.10470».Separates`: Euclidean
  hyperplanes `H[w; b]` and strict separation of two open Euclidean balls `B[c, r]` and `B[x, p]`,
  with exact interval characterizations, bias bounds, existence criteria, and tangent-ball
  uniqueness at `δ = 0`.
- `Papers.«arxiv-2505.10470».coneVertex`, `Papers.«arxiv-2505.10470».coneParamQ`: the vertex
  `v = (p / (p + r)) • c + (r / (p + r)) • x` and beta parameter
  `Q = 1 - ((p + r) / (p + r + δ)) ^ 2` of the double cone tangent to both balls.
- `Papers.«arxiv-2505.10470».projHyperplane`, `Papers.«arxiv-2505.10470».ProjSeparates`: the
  projective hyperplane parametrization `H[a, v]` on `ℙ ℝ (EuclideanSpace ℝ (Fin n))` and its
  uniqueness and equivalence with `H[w; b]`.
- `Papers.«arxiv-2505.10470».projAngle`, `Papers.«arxiv-2505.10470».doubleCone`: the projective
  angle metric `measuredangle` on `ℙ ℝ (EuclideanSpace ℝ (Fin n))`, double cones `C[ε, α]`,
  cone duality, and equivalence between cone membership and ball separation.
- `Papers.«arxiv-2505.10470».weightMeasure`, `Papers.«arxiv-2505.10470».biasMeasure`,
  `Papers.«arxiv-2505.10470».jointMeasure`: the uniform spherical weight measure on `sphere 0 1`,
  the uniform bias measure on `[-k, k]`, and their product measure.

## Source correspondence

Formalized from `sampta2025arxiv.tex`, Sections 2–5:
- Section 2 (`\label{sec:setting}`): `hyperplane`, `Separates`, `coneVertex`,
  `tangent_separates_unique`, `weightMeasure`, `biasMeasure`, `jointMeasure`.
- Section 3 (`\label{sec:random_biases}`): `projHyperplane`, `projHyperplane_eq_iff`,
  `projHyperplane_mk_eq_hyperplane`, `ProjSeparates`, `projSeparates_mk_iff`.
- Section 4 (`\label{sec:random_weights}`): `coneParamQ`, `projAngle`, `doubleCone`,
  `forall_mem_doubleCone_projAngle_lt_iff`,
  `not_forall_mem_doubleCone_projAngle_lt_boundary`, `mem_doubleCone_iff_abs_inner_ge`,
  `separates_inner_coneVertex_iff`.
- Section 5 (`\label{sec:fully_random}`): `pos_of_norm_sub_eq`.

## Formalization notes

- In Section 4 (`sampta2025arxiv.tex`, lines 243–257), the strict-angle dual cone
  `{ω ∈ P^{n-1} : ∀ ℓ ∈ C[a, α], measuredangle(ℓ, ω) < π/2}` is identified with the closed
  double cone `C[a, π/2 - α]`, whereas boundary lines with `measuredangle(ω, a) = π/2 - α`
  admit lines `ℓ ∈ C[a, α]` at right angle `π/2`. We prove the exact open-cone equivalence
  `forall_mem_doubleCone_projAngle_lt_iff` and the boundary counterexample
  `not_forall_mem_doubleCone_projAngle_lt_boundary`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2505_10470

/-! ### 1. Hyperplanes and Ball Separation -/

section Hyperplanes

/-- The affine hyperplane `H[w; b] = {u | ⟪w, u⟫_ℝ = b}` in `EuclideanSpace ℝ (Fin n)`. -/
def hyperplane {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ⟪w, u⟫_ℝ = b}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    hyperplane w b = {u | ⟪w, u⟫_ℝ = b} :=
  rfl

/-- Membership in `hyperplane w b` is `⟪w, u⟫_ℝ = b`. -/
@[simp]
theorem mem_hyperplane_iff {n : ℕ} {w u : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    u ∈ hyperplane w b ↔ ⟪w, u⟫_ℝ = b :=
  Iff.rfl

/-- Negating both weight and bias leaves the hyperplane unchanged: `H[-w; -b] = H[w; b]`. -/
theorem hyperplane_neg_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    hyperplane (-w) (-b) = hyperplane w b := by
  ext u
  simp

/-- A hyperplane `H[w; b]` strictly separates open balls `Metric.ball c r` and `Metric.ball x p`
when `u ↦ ⟪w, u⟫_ℝ - b` is strictly positive on one ball and strictly negative on the other. -/
def Separates {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) : Prop :=
  ((∀ u ∈ Metric.ball c r, 0 < ⟪w, u⟫_ℝ - b) ∧
    (∀ u ∈ Metric.ball x p, ⟪w, u⟫_ℝ - b < 0)) ∨
  ((∀ u ∈ Metric.ball c r, ⟪w, u⟫_ℝ - b < 0) ∧
    (∀ u ∈ Metric.ball x p, 0 < ⟪w, u⟫_ℝ - b))

/-- Definitional unfolding of `Separates`. -/
theorem separates_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    Separates w b c r x p ↔
      ((∀ u ∈ Metric.ball c r, 0 < ⟪w, u⟫_ℝ - b) ∧
        (∀ u ∈ Metric.ball x p, ⟪w, u⟫_ℝ - b < 0)) ∨
      ((∀ u ∈ Metric.ball c r, ⟪w, u⟫_ℝ - b < 0) ∧
        (∀ u ∈ Metric.ball x p, 0 < ⟪w, u⟫_ℝ - b)) :=
  Iff.rfl

/-- Separation is symmetric in the two balls `(c, r)` and `(x, p)`. -/
theorem separates_comm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    Separates w b c r x p ↔ Separates w b x p c r := by
  rw [separates_def, separates_def]
  tauto

/-- Negating both weight and bias preserves ball separation. -/
@[simp]
theorem separates_neg_neg {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    Separates (-w) (-b) c r x p ↔ Separates w b c r x p := by
  simp only [separates_def, inner_neg_left]
  have hneg : ∀ z : ℝ, -z - -b = -(z - b) := fun z ↦ by ring
  simp_rw [hneg, neg_pos, neg_lt_zero]
  tauto

private lemma forall_ball_gt_iff_le {n : ℕ} {w c : EuclideanSpace ℝ (Fin n)} {b r : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) :
    (∀ u ∈ Metric.ball c r, 0 < ⟪w, u⟫_ℝ - b) ↔ b ≤ ⟪w, c⟫_ℝ - r := by
  constructor
  · intro h
    have hc : b < ⟪w, c⟫_ℝ := sub_pos.mp (h c (Metric.mem_ball_self hr))
    by_contra hlt
    push Not at hlt
    let t : ℝ := (⟪w, c⟫_ℝ - b + r) / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have htr : t < r := by dsimp [t]; linarith
    have htb : ⟪w, c⟫_ℝ - b < t := by dsimp [t]; linarith
    let u : EuclideanSpace ℝ (Fin n) := c - t • w
    have hu_ball : u ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u - c = -(t • w) := by simp [u]
      rw [hsub, norm_neg, norm_smul, hw, mul_one, Real.norm_of_nonneg ht0.le]
      exact htr
    have hwu : ⟪w, u⟫_ℝ = ⟪w, c⟫_ℝ - t := by
      simp [u, inner_sub_right, real_inner_smul_right, hw]
    exact absurd (h u hu_ball) (not_lt.mpr (by linarith))
  · intro hb u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hcs : ⟪w, c - u⟫_ℝ ≤ ‖w‖ * ‖c - u‖ := real_inner_le_norm w (c - u)
    rw [hw, one_mul, norm_sub_rev, inner_sub_right] at hcs
    linarith

private lemma forall_ball_lt_iff_ge {n : ℕ} {w c : EuclideanSpace ℝ (Fin n)} {b r : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) :
    (∀ u ∈ Metric.ball c r, ⟪w, u⟫_ℝ - b < 0) ↔ ⟪w, c⟫_ℝ + r ≤ b := by
  have h := forall_ball_gt_iff_le (w := -w) (c := c) (b := -b) (by simp [hw]) hr
  have hiff : (∀ u ∈ Metric.ball c r, ⟪w, u⟫_ℝ - b < 0) ↔
      (∀ u ∈ Metric.ball c r, 0 < ⟪-w, u⟫_ℝ - -b) :=
    forall₂_congr fun u _ ↦ by rw [inner_neg_left]; constructor <;> intro hu <;> linarith
  rw [hiff, h, inner_neg_left]
  constructor <;> intro hb <;> linarith

/-- Exact bias-interval characterization of ball separation for a unit weight vector `w`. -/
theorem separates_iff_mem_Icc_of_norm_eq_one {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) :
    Separates w b c r x p ↔
      b ∈ Set.Icc (⟪w, c⟫_ℝ + r) (⟪w, x⟫_ℝ - p) ∨
        b ∈ Set.Icc (⟪w, x⟫_ℝ + p) (⟪w, c⟫_ℝ - r) := by
  rw [separates_def, forall_ball_gt_iff_le hw hr, forall_ball_lt_iff_ge hw hp,
    forall_ball_lt_iff_ge hw hr, forall_ball_gt_iff_le hw hp]
  simp only [Set.mem_Icc]
  tauto

/-- Directional interval characterization of separation when `⟪w, c⟫_ℝ < ⟪w, x⟫_ℝ`. -/
theorem separates_iff_mem_Icc_of_lt {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hcx : ⟪w, c⟫_ℝ < ⟪w, x⟫_ℝ) :
    Separates w b c r x p ↔ b ∈ Set.Icc (⟪w, c⟫_ℝ + r) (⟪w, x⟫_ℝ - p) := by
  rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp, or_iff_left_iff_imp]
  rintro ⟨h1, h2⟩
  linarith

/-- Directional interval characterization of separation when `⟪w, x⟫_ℝ < ⟪w, c⟫_ℝ`. -/
theorem separates_iff_mem_Icc_of_gt {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hxc : ⟪w, x⟫_ℝ < ⟪w, c⟫_ℝ) :
    Separates w b c r x p ↔ b ∈ Set.Icc (⟪w, x⟫_ℝ + p) (⟪w, c⟫_ℝ - r) := by
  rw [separates_comm, separates_iff_mem_Icc_of_lt hw hp hr hxc]

/-- Every separating bias for a unit weight vector satisfies `|b| ≤ max ‖c‖ ‖x‖`. -/
theorem abs_le_of_separates {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p k : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hk : max ‖c‖ ‖x‖ ≤ k)
    (hsep : Separates w b c r x p) : |b| ≤ k := by
  have hwc : |⟪w, c⟫_ℝ| ≤ k :=
    (abs_real_inner_le_norm w c).trans (by rw [hw, one_mul]; exact (le_max_left _ _).trans hk)
  have hwx : |⟪w, x⟫_ℝ| ≤ k :=
    (abs_real_inner_le_norm w x).trans (by rw [hw, one_mul]; exact (le_max_right _ _).trans hk)
  obtain ⟨hc1, hc2⟩ := abs_le.mp hwc
  obtain ⟨hx1, hx2⟩ := abs_le.mp hwx
  rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp] at hsep
  rw [abs_le]
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every separating bias for a unit weight vector lies in `Set.Icc (-k) k` when
`max ‖c‖ ‖x‖ ≤ k`. -/
theorem mem_Icc_of_separates {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p k : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hk : max ‖c‖ ‖x‖ ≤ k)
    (hsep : Separates w b c r x p) : b ∈ Set.Icc (-k) k :=
  abs_le.mp (abs_le_of_separates hw hr hp hk hsep)

/-- Existence of a separating bias for a unit weight `w` holds if and only if
`p + r ≤ |⟪w, x - c⟫_ℝ|`. -/
theorem exists_separates_iff_abs_inner_ge {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {r p : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) :
    (∃ b : ℝ, Separates w b c r x p) ↔ p + r ≤ |⟪w, x - c⟫_ℝ| := by
  have hex : ∀ a d : ℝ, (∃ b : ℝ, a ≤ b ∧ b ≤ d) ↔ a ≤ d :=
    fun a d ↦ ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2, fun h ↦ ⟨a, le_rfl, h⟩⟩
  simp_rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp, Set.mem_Icc, exists_or, hex,
    inner_sub_right, le_abs]
  constructor <;> rintro (h | h) <;> (first | (left; linarith) | (right; linarith))

/-- Restricting the bias search to `Set.Icc (-k) k` does not change separation existence when
`max ‖c‖ ‖x‖ ≤ k`. -/
theorem exists_mem_Icc_separates_iff {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {r p k : ℝ}
    (hw : ‖w‖ = 1) (hr : 0 < r) (hp : 0 < p) (hk : max ‖c‖ ‖x‖ ≤ k) :
    (∃ b ∈ Set.Icc (-k) k, Separates w b c r x p) ↔ (∃ b : ℝ, Separates w b c r x p) :=
  ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, mem_Icc_of_separates hw hr hp hk hb, hb⟩⟩

/-- The vertex `v = (p / (p + r)) • c + (r / (p + r)) • x` of the double cone touching
`Metric.ball c r` and `Metric.ball x p`. -/
def coneVertex {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (r p : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (p / (p + r)) • c + (r / (p + r)) • x

/-- Definitional unfolding of `coneVertex`. -/
theorem coneVertex_def {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (r p : ℝ) :
    coneVertex c x r p = (p / (p + r)) • c + (r / (p + r)) • x :=
  rfl

/-- Symmetry of `coneVertex` under swapping `(c, r)` and `(x, p)`. -/
theorem coneVertex_comm {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) (r p : ℝ) :
    coneVertex x c p r = coneVertex c x r p := by
  rw [coneVertex_def, coneVertex_def, add_comm r p, add_comm]

/-- The beta parameter `Q = 1 - ((p + r) / (p + r + δ)) ^ 2`. -/
def coneParamQ (r p δ : ℝ) : ℝ :=
  1 - ((p + r) / (p + r + δ)) ^ 2

/-- Definitional unfolding of `coneParamQ`. -/
theorem coneParamQ_def (r p δ : ℝ) :
    coneParamQ r p δ = 1 - ((p + r) / (p + r + δ)) ^ 2 :=
  rfl

/-- Offset from `coneVertex c x r p` to `c`. -/
theorem sub_coneVertex_left {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) {r p : ℝ}
    (hpr : p + r ≠ 0) :
    c - coneVertex c x r p = (r / (p + r)) • (c - x) := by
  ext i
  simp only [coneVertex_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Offset from `coneVertex c x r p` to `x`. -/
theorem sub_coneVertex_right {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) {r p : ℝ}
    (hpr : p + r ≠ 0) :
    x - coneVertex c x r p = (p / (p + r)) • (x - c) := by
  ext i
  simp only [coneVertex_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The norm of `coneVertex c x r p` is bounded by `k` whenever `max ‖c‖ ‖x‖ ≤ k`. -/
theorem norm_coneVertex_le {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r p k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hk : max ‖c‖ ‖x‖ ≤ k) :
    ‖coneVertex c x r p‖ ≤ k := by
  have hpr : 0 < p + r := by linarith
  have hc : ‖c‖ ≤ k := (le_max_left _ _).trans hk
  have hx : ‖x‖ ≤ k := (le_max_right _ _).trans hk
  rw [coneVertex_def]
  calc ‖(p / (p + r)) • c + (r / (p + r)) • x‖
      ≤ ‖(p / (p + r)) • c‖ + ‖(r / (p + r)) • x‖ := norm_add_le _ _
    _ = (p / (p + r)) * ‖c‖ + (r / (p + r)) * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ (p / (p + r)) * k + (r / (p + r)) * k := by gcongr
    _ = k := by field_simp

private lemma tangent_separates_unique_aux {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hcx : ‖c - x‖ = p + r) (hw : ‖w‖ = 1)
    (h1 : ⟪w, c⟫_ℝ + r ≤ b) (h2 : b ≤ ⟪w, x⟫_ℝ - p) :
    hyperplane w b = {u | ⟪c - x, u - coneVertex c x r p⟫_ℝ = 0} := by
  have hpr : 0 < p + r := by linarith
  have hcs : ⟪w, x - c⟫_ℝ ≤ p + r :=
    (real_inner_le_norm w (x - c)).trans (by rw [hw, one_mul, norm_sub_rev, hcx])
  have hinner : ⟪w, x - c⟫_ℝ = p + r := by rw [inner_sub_right] at hcs ⊢; linarith
  have hxc : ⟪w, x⟫_ℝ = ⟪w, c⟫_ℝ + (p + r) := by rw [inner_sub_right] at hinner; linarith
  have hbv : ⟪w, coneVertex c x r p⟫_ℝ = ⟪w, c⟫_ℝ + r := by
    simp only [coneVertex_def, inner_add_right, real_inner_smul_right, hxc]
    field_simp
    ring
  have hb : b = ⟪w, coneVertex c x r p⟫_ℝ := by linarith
  have hw_eq : w = (p + r)⁻¹ • (x - c) := by
    rw [← sub_eq_zero, ← norm_eq_zero,
      ← sq_eq_zero_iff (a := ‖w - (p + r)⁻¹ • (x - c)‖),
      norm_sub_pow_two_real, hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpr.le),
      norm_sub_rev, hcx, real_inner_smul_right, hinner]
    field_simp
    ring
  ext u
  rw [mem_hyperplane_iff, Set.mem_ofPred_eq, hb, ← sub_eq_zero, ← inner_sub_right, hw_eq,
    real_inner_smul_left, mul_eq_zero, inv_eq_zero, or_iff_right hpr.ne',
    ← neg_sub c x, inner_neg_left, neg_eq_zero]

/-- For tangent balls (`‖c - x‖ = p + r`), the unique separating hyperplane is orthogonal to
`c - x` and passes through `coneVertex c x r p`. -/
theorem tangent_separates_unique {n : ℕ}
    {w c x : EuclideanSpace ℝ (Fin n)} {b r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hcx : ‖c - x‖ = p + r)
    (hw : ‖w‖ = 1) (hsep : Separates w b c r x p) :
    hyperplane w b = {u | ⟪c - x, u - coneVertex c x r p⟫_ℝ = 0} := by
  rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp] at hsep
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact tangent_separates_unique_aux hr hp hcx hw h1 h2
  · have hxc : ‖x - c‖ = r + p := by rw [norm_sub_rev, hcx, add_comm]
    rw [tangent_separates_unique_aux hp hr hxc hw h1 h2, coneVertex_comm]
    ext u
    simp only [Set.mem_ofPred_eq, ← neg_sub c x, inner_neg_left, neg_eq_zero]

/-- The canonical normal `(p + r)⁻¹ • (x - c)` and bias `⟪w, coneVertex c x r p⟫_ℝ` separate
tangent balls (`‖c - x‖ = p + r`). -/
theorem separates_tangent_canonical {n : ℕ}
    {c x : EuclideanSpace ℝ (Fin n)} {r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hcx : ‖c - x‖ = p + r) :
    Separates ((p + r)⁻¹ • (x - c))
      ⟪(p + r)⁻¹ • (x - c), coneVertex c x r p⟫_ℝ c r x p := by
  have hpr : 0 < p + r := by linarith
  set w : EuclideanSpace ℝ (Fin n) := (p + r)⁻¹ • (x - c)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpr.le), norm_sub_rev, hcx,
      inv_mul_cancel₀ hpr.ne']
  rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp]
  left
  have hww : ⟪x - c, x - c⟫_ℝ = (p + r) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev, hcx]
  have hwc : ⟪w, c⟫_ℝ - ⟪w, coneVertex c x r p⟫_ℝ = -r := by
    rw [← inner_sub_right, sub_coneVertex_left c x hpr.ne', real_inner_smul_left,
      real_inner_smul_right, ← neg_sub x c, inner_neg_right, hww]
    field_simp
  have hwx : ⟪w, x⟫_ℝ - ⟪w, coneVertex c x r p⟫_ℝ = p := by
    rw [← inner_sub_right, sub_coneVertex_right c x hpr.ne', real_inner_smul_left,
      real_inner_smul_right, hww]
    field_simp
  exact ⟨by linarith, by linarith⟩

end Hyperplanes

/-! ### 2. Projective Space and the Second Hyperplane Parametrization -/

section ProjectiveHyperplanes

/-- The projective hyperplane `H[a, v] = {u | u - v ∈ a.submoduleᗮ}` in
`EuclideanSpace ℝ (Fin n)`. -/
def projHyperplane {n : ℕ} (a : Projectivization ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | u - v ∈ a.submoduleᗮ}

/-- Definitional unfolding of `projHyperplane`. -/
theorem projHyperplane_def {n : ℕ} (a : Projectivization ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    projHyperplane a v = {u | u - v ∈ a.submoduleᗮ} :=
  rfl

/-- Membership in `projHyperplane a v` is `u - v ∈ a.submoduleᗮ`. -/
@[simp]
theorem mem_projHyperplane_iff {n : ℕ} (a : Projectivization ℝ (EuclideanSpace ℝ (Fin n)))
    (v u : EuclideanSpace ℝ (Fin n)) :
    u ∈ projHyperplane a v ↔ u - v ∈ a.submoduleᗮ :=
  Iff.rfl

private lemma orthogonal_le_of_projHyperplane_eq {n : ℕ}
    {a₁ a₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n)}
    (h : projHyperplane a₁ v₁ = projHyperplane a₂ v₂) :
    a₁.submoduleᗮ ≤ a₂.submoduleᗮ := by
  have hv₁ : v₁ - v₂ ∈ a₂.submoduleᗮ := by
    have hv₁_mem : v₁ ∈ projHyperplane a₁ v₁ := by simp
    simpa [h] using hv₁_mem
  intro z hz
  have hmem : v₁ + z ∈ projHyperplane a₁ v₁ := by simpa using hz
  rw [h, mem_projHyperplane_iff] at hmem
  have hzeq : (v₁ + z - v₂) - (v₁ - v₂) = z := by abel
  simpa [hzeq] using a₂.submoduleᗮ.sub_mem hmem hv₁

/-- Uniqueness of the projective hyperplane parametrization `H[a, v]` for `v ∈ a.submodule`. -/
theorem projHyperplane_eq_iff {n : ℕ}
    {a₁ a₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin n)}
    (hv₁ : v₁ ∈ a₁.submodule) (hv₂ : v₂ ∈ a₂.submodule) :
    projHyperplane a₁ v₁ = projHyperplane a₂ v₂ ↔ a₁ = a₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have horth : a₁.submoduleᗮ = a₂.submoduleᗮ :=
      le_antisymm (orthogonal_le_of_projHyperplane_eq h)
        (orthogonal_le_of_projHyperplane_eq h.symm)
    have hsub : a₁.submodule = a₂.submodule := by
      calc a₁.submodule = a₁.submoduleᗮᗮ := a₁.submodule.orthogonal_orthogonal.symm
        _ = a₂.submoduleᗮᗮ := by rw [horth]
        _ = a₂.submodule := a₂.submodule.orthogonal_orthogonal
    have ha : a₁ = a₂ := Projectivization.submodule_injective hsub
    refine ⟨ha, ?_⟩
    subst ha
    have hv₁₂ : v₁ - v₂ ∈ a₁.submoduleᗮ := by
      have hv₁_mem : v₁ ∈ projHyperplane a₁ v₁ := by simp
      simpa [h] using hv₁_mem
    have hbot : v₁ - v₂ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [← a₁.submodule.inf_orthogonal_eq_bot]
      exact ⟨a₁.submodule.sub_mem hv₁ hv₂, hv₁₂⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma ne_zero_of_norm_eq_one {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)

/-- Bridge between projective hyperplanes `H[wℝ, v]` and `hyperplane w ⟪w, v⟫_ℝ`. -/
theorem projHyperplane_mk_eq_hyperplane {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    projHyperplane
        (Projectivization.mk ℝ w (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))) v =
      hyperplane w ⟪w, v⟫_ℝ := by
  ext u
  rw [mem_projHyperplane_iff, Projectivization.submodule_mk,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero,
    mem_hyperplane_iff]

/-- Orthogonal projection form of the projective hyperplane bridge for any `v`:
`H[wℝ, ⟪w, v⟫_ℝ • w] = H[w; ⟪w, v⟫_ℝ]`. -/
theorem projHyperplane_mk_smul_eq_hyperplane {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    projHyperplane
        (Projectivization.mk ℝ w (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)))
        (⟪w, v⟫_ℝ • w) =
      hyperplane w ⟪w, v⟫_ℝ := by
  rw [projHyperplane_mk_eq_hyperplane w hw (⟪w, v⟫_ℝ • w), real_inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hw, mul_one]

private lemma separates_smul_smul {n : ℕ} {w c x : EuclideanSpace ℝ (Fin n)} {b r p t : ℝ}
    (ht : t ≠ 0) :
    Separates (t • w) (t * b) c r x p ↔ Separates w b c r x p := by
  suffices hpos : ∀ {s : ℝ} (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)) (d : ℝ),
      Separates (s • u) (s * d) c r x p ↔ Separates u d c r x p by
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have heq : (t • w) = (-t) • (-w) ∧ (t * b) = (-t) * (-b) := by
        simp [neg_smul, smul_neg]
      rw [heq.1, heq.2, hpos (neg_pos.mpr ht_neg), separates_neg_neg]
    · exact hpos ht_pos w b
  intro s hs u d
  simp only [separates_def, real_inner_smul_left]
  have h1 : ∀ z : ℝ, (0 < s * z - s * d) ↔ (0 < z - d) := fun z ↦ by
    have hz : s * z - s * d = s * (z - d) := by ring
    rw [hz, mul_pos_iff_of_pos_left hs]
  have h2 : ∀ z : ℝ, (s * z - s * d < 0) ↔ (z - d < 0) := fun z ↦ by
    have hz : s * z - s * d = -(s * (d - z)) := by ring
    rw [hz, neg_lt_zero, mul_pos_iff_of_pos_left hs]
    constructor <;> intro h <;> linarith
  simp_rw [h1, h2]

/-- Intrinsic ball separation by a projective hyperplane `H[a, v]`. -/
def ProjSeparates {n : ℕ} (a : Projectivization ℝ (EuclideanSpace ℝ (Fin n)))
    (v c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) : Prop :=
  Separates a.rep ⟪a.rep, v⟫_ℝ c r x p

/-- Definitional unfolding of `ProjSeparates`. -/
theorem projSeparates_def {n : ℕ} (a : Projectivization ℝ (EuclideanSpace ℝ (Fin n)))
    (v c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    ProjSeparates a v c r x p ↔ Separates a.rep ⟪a.rep, v⟫_ℝ c r x p :=
  Iff.rfl

/-- `ProjSeparates a v` is independent of the choice of nonzero vector `w ∈ a.submodule`. -/
theorem projSeparates_eq_of_mem_submodule {n : ℕ}
    {a : Projectivization ℝ (EuclideanSpace ℝ (Fin n))}
    {w v c x : EuclideanSpace ℝ (Fin n)} {r p : ℝ}
    (hw : w ∈ a.submodule) (hw0 : w ≠ 0) :
    ProjSeparates a v c r x p ↔ Separates w ⟪w, v⟫_ℝ c r x p := by
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨t, rfl⟩
  have ht : t ≠ 0 := fun h ↦ hw0 (by rw [h, zero_smul])
  rw [projSeparates_def, real_inner_smul_left, separates_smul_smul ht]

/-- Characterization of `ProjSeparates` on a projective point `Projectivization.mk ℝ w hw0`. -/
theorem projSeparates_mk_iff {n : ℕ}
    {w v c x : EuclideanSpace ℝ (Fin n)} (hw0 : w ≠ 0) {r p : ℝ} :
    ProjSeparates (Projectivization.mk ℝ w hw0) v c r x p ↔
      Separates w ⟪w, v⟫_ℝ c r x p := by
  rw [projSeparates_eq_of_mem_submodule _ hw0]
  rw [Projectivization.submodule_mk]
  exact Submodule.mem_span_singleton_self w

/-- Characterization of `ProjSeparates` with projected point `⟪w, v⟫_ℝ • w` for unit `w`. -/
theorem projSeparates_mk_smul_iff {n : ℕ}
    {w v c x : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) (hw0 : w ≠ 0) {r p : ℝ} :
    ProjSeparates (Projectivization.mk ℝ w hw0) (⟪w, v⟫_ℝ • w) c r x p ↔
      Separates w ⟪w, v⟫_ℝ c r x p := by
  rw [projSeparates_mk_iff hw0, real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hw,
    mul_one]

end ProjectiveHyperplanes

/-! ### 3. Projective Angle Metric and Double Cones -/

section ProjectiveCones

/-- Lift a scale-invariant binary function on nonzero vectors to `Projectivization K V`. -/
def projectivizationLift₂ {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : {v : V // v ≠ 0} → {v : V // v ≠ 0} → α)
    (hf : ∀ (u₁ v₁ u₂ v₂ : {v : V // v ≠ 0}) (s t : K),
      (u₁ : V) = s • (v₁ : V) → (u₂ : V) = t • (v₂ : V) → f u₁ u₂ = f v₁ v₂)
    (x y : Projectivization K V) : α :=
  Quotient.lift₂ f
    (by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨⟨s, -⟩, rfl⟩ ⟨⟨t, -⟩, rfl⟩
      exact hf ⟨_, hu₁⟩ ⟨v₁, hv₁⟩ ⟨_, hu₂⟩ ⟨v₂, hv₂⟩ s t rfl rfl)
    x y

/-- Evaluation of `projectivizationLift₂` on representatives constructed via
`Projectivization.mk`. -/
@[simp]
theorem projectivizationLift₂_mk {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : {v : V // v ≠ 0} → {v : V // v ≠ 0} → α)
    (hf : ∀ (u₁ v₁ u₂ v₂ : {v : V // v ≠ 0}) (s t : K),
      (u₁ : V) = s • (v₁ : V) → (u₂ : V) = t • (v₂ : V) → f u₁ u₂ = f v₁ v₂)
    (u v : V) (hu : u ≠ 0) (hv : v ≠ 0) :
    projectivizationLift₂ f hf (Projectivization.mk K u hu) (Projectivization.mk K v hv) =
      f ⟨u, hu⟩ ⟨v, hv⟩ :=
  rfl

/-- Evaluation of `projectivizationLift₂` on canonical representatives `.rep`. -/
theorem projectivizationLift₂_eq_rep {K V α : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : {v : V // v ≠ 0} → {v : V // v ≠ 0} → α)
    (hf : ∀ (u₁ v₁ u₂ v₂ : {v : V // v ≠ 0}) (s t : K),
      (u₁ : V) = s • (v₁ : V) → (u₂ : V) = t • (v₂ : V) → f u₁ u₂ = f v₁ v₂)
    (x y : Projectivization K V) :
    projectivizationLift₂ f hf x y = f ⟨x.rep, x.rep_ne_zero⟩ ⟨y.rep, y.rep_ne_zero⟩ := by
  conv_lhs => rw [← x.mk_rep, ← y.mk_rep]
  rfl

private lemma min_angle_smul_left {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ≠ 0) :
    min (InnerProductGeometry.angle (s • u) v)
        (Real.pi - InnerProductGeometry.angle (s • u) v) =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · rw [InnerProductGeometry.angle_smul_left_of_neg u v hs_neg,
      InnerProductGeometry.angle_neg_left, sub_sub_cancel, min_comm]
  · rw [InnerProductGeometry.angle_smul_left_of_pos u v hs_pos]

private lemma min_angle_smul_right {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ≠ 0) :
    min (InnerProductGeometry.angle u (t • v))
        (Real.pi - InnerProductGeometry.angle u (t • v)) =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by
  simp_rw [InnerProductGeometry.angle_comm u]
  exact min_angle_smul_left v u ht

/-- The unoriented angle metric `measuredangle(ℓ₁, ℓ₂) ∈ [0, π / 2]` between two lines
`ℓ₁, ℓ₂ ∈ ℙ ℝ (EuclideanSpace ℝ (Fin n))`. -/
def projAngle {n : ℕ} (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  projectivizationLift₂
    (fun u v ↦ min (InnerProductGeometry.angle u.1 v.1)
      (Real.pi - InnerProductGeometry.angle u.1 v.1))
    (fun u₁ v₁ u₂ v₂ s t hu hv ↦ by
      have hs : s ≠ 0 := fun h ↦ u₁.2 (by simpa [h] using hu)
      have ht : t ≠ 0 := fun h ↦ u₂.2 (by simpa [h] using hv)
      rw [hu, hv, min_angle_smul_left _ _ hs, min_angle_smul_right _ _ ht])
    ℓ₁ ℓ₂

/-- Evaluation of `projAngle` on `Projectivization.mk`. -/
@[simp]
theorem projAngle_mk {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) (hv : v ≠ 0) :
    projAngle (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) :=
  rfl

/-- Evaluation of `projAngle` using canonical representatives `.rep`. -/
theorem projAngle_eq_rep {n : ℕ} (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ₁ ℓ₂ =
      min (InnerProductGeometry.angle ℓ₁.rep ℓ₂.rep)
        (Real.pi - InnerProductGeometry.angle ℓ₁.rep ℓ₂.rep) :=
  projectivizationLift₂_eq_rep _ _ ℓ₁ ℓ₂

/-- For unit vectors `u` and `v`, `projAngle [u] [v] = Real.arccos |⟪u, v⟫_ℝ|`. -/
theorem projAngle_eq_arccos_abs_inner {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
    (hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)) :
    projAngle (Projectivization.mk ℝ u hu0) (Projectivization.mk ℝ v hv0) =
      Real.arccos |⟪u, v⟫_ℝ| := by
  rw [projAngle_mk]
  set θ : ℝ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv]
  rcases le_total 0 (Real.cos θ) with hpos | hneg
  · have hθ_half : θ ≤ Real.pi / 2 := by
      by_contra hlt
      push Not at hlt
      have hneg' : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hlt (hθpi.trans_lt (by linarith [Real.pi_pos]))
      linarith
    rw [abs_of_nonneg hpos, Real.arccos_cos hθ0 hθpi, min_eq_left (by linarith)]
  · have hθ_half : Real.pi / 2 ≤ θ := by
      by_contra hlt
      push Not at hlt
      have hpos' : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    rw [abs_of_nonpos hneg, ← Real.cos_pi_sub,
      Real.arccos_cos (sub_nonneg.mpr hθpi) (sub_le_self Real.pi hθ0),
      min_eq_right (by linarith)]

/-- Nonnegativity of `projAngle`. -/
theorem projAngle_nonneg {n : ℕ} (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ projAngle ℓ₁ ℓ₂ := by
  rw [projAngle_eq_rep]
  exact le_min (InnerProductGeometry.angle_nonneg _ _)
    (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _))

/-- Upper bound `projAngle ℓ₁ ℓ₂ ≤ Real.pi / 2`. -/
theorem projAngle_le_pi_div_two {n : ℕ}
    (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ₁ ℓ₂ ≤ Real.pi / 2 := by
  rw [projAngle_eq_rep]
  rcases le_total (InnerProductGeometry.angle ℓ₁.rep ℓ₂.rep) (Real.pi / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Symmetry of `projAngle`. -/
theorem projAngle_comm {n : ℕ} (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ₁ ℓ₂ = projAngle ℓ₂ ℓ₁ := by
  rw [projAngle_eq_rep, projAngle_eq_rep, InnerProductGeometry.angle_comm]

/-- `projAngle ℓ ℓ = 0`. -/
@[simp]
theorem projAngle_self {n : ℕ} (ℓ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ ℓ = 0 := by
  rw [projAngle_eq_rep, InnerProductGeometry.angle_self ℓ.rep_ne_zero, sub_zero]
  exact min_eq_left Real.pi_pos.le

/-- Definiteness of `projAngle`: `projAngle ℓ₁ ℓ₂ = 0 ↔ ℓ₁ = ℓ₂`. -/
theorem projAngle_eq_zero_iff {n : ℕ}
    (ℓ₁ ℓ₂ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ₁ ℓ₂ = 0 ↔ ℓ₁ = ℓ₂ := by
  induction ℓ₁ using Projectivization.ind with | h u hu =>
  induction ℓ₂ using Projectivization.ind with | h v hv =>
  have h1 : 0 ≤ InnerProductGeometry.angle u v := InnerProductGeometry.angle_nonneg u v
  have h2 : 0 ≤ Real.pi - InnerProductGeometry.angle u v :=
    sub_nonneg.mpr (InnerProductGeometry.angle_le_pi u v)
  have hmin : min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) = 0 ↔
      InnerProductGeometry.angle u v = 0 ∨ InnerProductGeometry.angle u v = Real.pi := by
    rw [min_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> [exact Or.inl h; exact Or.inr (sub_eq_zero.mp h).symm]
    · rintro (h | h)
      · exact Or.inl ⟨h, by linarith [Real.pi_pos]⟩
      · exact Or.inr ⟨sub_eq_zero.mpr h.symm, by linarith [Real.pi_pos]⟩
  rw [projAngle_mk, hmin, InnerProductGeometry.angle_eq_zero_iff,
    InnerProductGeometry.angle_eq_pi_iff, eq_comm (a := Projectivization.mk ℝ u hu),
    Projectivization.mk_eq_mk_iff']
  constructor
  · rintro (⟨-, r, -, rfl⟩ | ⟨-, r, -, rfl⟩) <;> exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h ↦ hv (by rw [h, zero_smul])
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
    · exact Or.inr ⟨hu, r, hr_neg, rfl⟩
    · exact Or.inl ⟨hu, r, hr_pos, rfl⟩

/-- Triangle inequality for `projAngle`: `projAngle ℓ₁ ℓ₃ ≤ projAngle ℓ₁ ℓ₂ + projAngle ℓ₂ ℓ₃`. -/
theorem projAngle_triangle {n : ℕ}
    (ℓ₁ ℓ₂ ℓ₃ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    projAngle ℓ₁ ℓ₃ ≤ projAngle ℓ₁ ℓ₂ + projAngle ℓ₂ ℓ₃ := by
  rw [projAngle_eq_rep, projAngle_eq_rep, projAngle_eq_rep]
  set u₁ := ℓ₁.rep
  set u₂ := ℓ₂.rep
  set u₃ := ℓ₃.rep
  rcases min_cases (InnerProductGeometry.angle u₁ u₂)
      (Real.pi - InnerProductGeometry.angle u₁ u₂) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
    rcases min_cases (InnerProductGeometry.angle u₂ u₃)
      (Real.pi - InnerProductGeometry.angle u₂ u₃) with ⟨h23, _⟩ | ⟨h23, _⟩ <;>
    rw [h12, h23]
  · exact (min_le_left _ _).trans (InnerProductGeometry.angle_le_angle_add_angle u₁ u₂ u₃)
  · have htri := InnerProductGeometry.angle_le_angle_add_angle u₁ u₂ (-u₃)
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right] at htri
    exact (min_le_right _ _).trans htri
  · have htri := InnerProductGeometry.angle_le_angle_add_angle (-u₁) u₂ u₃
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_left] at htri
    exact (min_le_right _ _).trans htri
  · have htri := InnerProductGeometry.angle_le_angle_add_angle (-u₁) u₂ (-u₃)
    rw [InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_neg_right] at htri
    exact (min_le_left _ _).trans htri

/-- The closed double cone `C[ε, α] = {ℓ | projAngle ℓ ε ≤ α}` in
`ℙ ℝ (EuclideanSpace ℝ (Fin n))`. -/
def doubleCone {n : ℕ} (ε : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    Set (Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :=
  {ℓ | projAngle ℓ ε ≤ α}

/-- Definitional unfolding of `doubleCone`. -/
theorem doubleCone_def {n : ℕ} (ε : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) (α : ℝ) :
    doubleCone ε α = {ℓ | projAngle ℓ ε ≤ α} :=
  rfl

/-- Membership in `doubleCone ε α` is `projAngle ℓ ε ≤ α`. -/
@[simp]
theorem mem_doubleCone_iff {n : ℕ}
    {ε ℓ : Projectivization ℝ (EuclideanSpace ℝ (Fin n))} {α : ℝ} :
    ℓ ∈ doubleCone ε α ↔ projAngle ℓ ε ≤ α :=
  Iff.rfl

/-- Non-strict cone duality: if `ω ∈ doubleCone a (Real.pi / 2 - α)`, then every
`ℓ ∈ doubleCone a α` makes angle at most `Real.pi / 2` with `ω`. -/
theorem forall_mem_doubleCone_projAngle_le {n : ℕ} {α : ℝ}
    {a ω : Projectivization ℝ (EuclideanSpace ℝ (Fin n))}
    (hω : ω ∈ doubleCone a (Real.pi / 2 - α)) :
    ∀ ℓ ∈ doubleCone a α, projAngle ℓ ω ≤ Real.pi / 2 := by
  intro ℓ hℓ
  rw [mem_doubleCone_iff] at hω hℓ
  calc projAngle ℓ ω ≤ projAngle ℓ a + projAngle a ω := projAngle_triangle ℓ a ω
    _ = projAngle ℓ a + projAngle ω a := by rw [projAngle_comm a ω]
    _ ≤ α + (Real.pi / 2 - α) := add_le_add hℓ hω
    _ = Real.pi / 2 := by ring

private lemma exists_unit_rep_inner_nonneg {n : ℕ}
    (a ω : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1),
      Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu) = a ∧
      Projectivization.mk ℝ v (ne_zero_of_norm_eq_one hv) = ω ∧
      0 ≤ ⟪u, v⟫_ℝ := by
  have hunit : ∀ p : Projectivization ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1),
        Projectivization.mk ℝ w (ne_zero_of_norm_eq_one hw) = p := fun p ↦ by
    refine ⟨‖p.rep‖⁻¹ • p.rep, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.rep_ne_zero)]
    · conv_rhs => rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ p.rep _ p.rep_ne_zero).mpr ⟨‖p.rep‖⁻¹, rfl⟩
  obtain ⟨u, hu, ha⟩ := hunit a
  obtain ⟨v₀, hv₀, hω₀⟩ := hunit ω
  rcases le_total 0 ⟪u, v₀⟫_ℝ with hpos | hneg
  · exact ⟨u, v₀, hu, hv₀, ha, hω₀, hpos⟩
  · refine ⟨u, -v₀, hu, by simp [hv₀], ha, ?_, by simp [inner_neg_right, hneg]⟩
    rw [← hω₀]
    exact (Projectivization.mk_eq_mk_iff' ℝ (-v₀) v₀ _ _).mpr ⟨-1, by simp⟩

/-- Strict cone duality for `α ∈ Set.Ioo 0 (Real.pi / 2)`: every line in
`doubleCone a α` has projective angle strictly less than `Real.pi / 2` with `ω` if and only if
`projAngle ω a < Real.pi / 2 - α`. -/
theorem forall_mem_doubleCone_projAngle_lt_iff {n : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (Real.pi / 2))
    (a ω : Projectivization ℝ (EuclideanSpace ℝ (Fin n))) :
    (∀ ℓ ∈ doubleCone a α, projAngle ℓ ω < Real.pi / 2) ↔
      projAngle ω a < Real.pi / 2 - α := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    obtain ⟨u, v, hu, hv, rfl, rfl, huv⟩ := exists_unit_rep_inner_nonneg a ω
    set θ : ℝ := Real.arccos ⟪u, v⟫_ℝ
    have huv_le : ⟪u, v⟫_ℝ ≤ 1 :=
      (real_inner_le_norm u v).trans (by rw [hu, hv, mul_one])
    have hθ_half : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr huv
    have hcos : Real.cos θ = ⟪u, v⟫_ℝ := Real.cos_arccos (by linarith) huv_le
    have hangle_eq :
        projAngle (Projectivization.mk ℝ v (ne_zero_of_norm_eq_one hv))
          (Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu)) = θ := by
      rw [projAngle_eq_arccos_abs_inner hv hu, real_inner_comm, abs_of_nonneg huv]
    rw [hangle_eq] at hle
    have hθ_pos : 0 < θ := by linarith [hα.2]
    rcases eq_or_lt_of_le hθ_half with hθ_eq | hθ_lt
    · have ha_mem : Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu) ∈
          doubleCone (Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu)) α := by
        rw [mem_doubleCone_iff, projAngle_self]
        exact hα.1.le
      have hlt := h _ ha_mem
      rw [projAngle_comm, hangle_eq, hθ_eq] at hlt
      exact lt_irrefl _ hlt
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
      set z : EuclideanSpace ℝ (Fin n) := (Real.sin θ)⁻¹ • (u - Real.cos θ • v)
      have hz_norm : ‖z‖ = 1 := by
        have hsq : ‖u - Real.cos θ • v‖ ^ 2 = Real.sin θ ^ 2 := by
          rw [norm_sub_pow_two_real, real_inner_smul_right, ← hcos, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs, hu, hv, Real.sin_sq]
          ring
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
          (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq, inv_mul_cancel₀ hsin_pos.ne']
      have hzu : ⟪z, u⟫_ℝ = Real.cos (Real.pi / 2 - θ) := by
        have hvu : ⟪v, u⟫_ℝ = Real.cos θ := by rw [real_inner_comm, hcos]
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
          inner_self_eq_one_of_norm_eq_one hu, hvu, Real.cos_pi_div_two_sub]
        have h1 : 1 - Real.cos θ * Real.cos θ = Real.sin θ * Real.sin θ := by
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, inv_mul_cancel_left₀ hsin_pos.ne']
      have hzv : ⟪z, v⟫_ℝ = 0 := by
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hcos,
          inner_self_eq_one_of_norm_eq_one hv]
        ring
      set ℓ := Projectivization.mk ℝ z (ne_zero_of_norm_eq_one hz_norm)
      have hℓ_mem : ℓ ∈ doubleCone (Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu)) α := by
        rw [mem_doubleCone_iff, projAngle_eq_arccos_abs_inner hz_norm hu, hzu,
          abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩),
          Real.arccos_cos (by linarith) (by linarith)]
        linarith
      have hℓ_lt := h ℓ hℓ_mem
      rw [projAngle_eq_arccos_abs_inner hz_norm hv, hzv, abs_zero, Real.arccos_zero] at hℓ_lt
      exact lt_irrefl _ hℓ_lt
  · intro hω ℓ hℓ
    rw [mem_doubleCone_iff] at hℓ
    calc projAngle ℓ ω ≤ projAngle ℓ a + projAngle a ω := projAngle_triangle ℓ a ω
      _ = projAngle ℓ a + projAngle ω a := by rw [projAngle_comm a ω]
      _ < α + (Real.pi / 2 - α) := add_lt_add_of_le_of_lt hℓ hω
      _ = Real.pi / 2 := by ring

/-- Boundary counterexample showing that the strict-angle cone-duality set is strictly smaller than
the closed double cone `doubleCone a (Real.pi / 2 - α)`: in `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`,
for `α = Real.pi / 2 - Real.arccos (3 / 5)`, the boundary line `ω = [(3 / 5, 4 / 5)]` belongs to
`doubleCone a (Real.pi / 2 - α)` yet fails `∀ ℓ ∈ doubleCone a α, projAngle ℓ ω < Real.pi / 2`. -/
theorem not_forall_mem_doubleCone_projAngle_lt_boundary :
    ∃ (a ω : Projectivization ℝ (EuclideanSpace ℝ (Fin 2))) (α : ℝ),
      α ∈ Set.Ioo 0 (Real.pi / 2) ∧
        ω ∈ doubleCone a (Real.pi / 2 - α) ∧
        ¬ (∀ ℓ ∈ doubleCone a α, projAngle ℓ ω < Real.pi / 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 4 / 5]
  have hu : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [u]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [v]
  let a := Projectivization.mk ℝ u (ne_zero_of_norm_eq_one hu)
  let ω := Projectivization.mk ℝ v (ne_zero_of_norm_eq_one hv)
  have hvu : |⟪v, u⟫_ℝ| = 3 / 5 := by
    have hinner : ⟪v, u⟫_ℝ = 3 / 5 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [v, u]
    rw [hinner]
    norm_num
  have hangle : projAngle ω a = Real.arccos (3 / 5) := by
    rw [projAngle_eq_arccos_abs_inner hv hu, hvu]
  have harc_pos : 0 < Real.arccos (3 / 5) := Real.arccos_pos.mpr (by norm_num)
  have harc_lt : Real.arccos (3 / 5) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hα : Real.pi / 2 - Real.arccos (3 / 5) ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  refine ⟨a, ω, Real.pi / 2 - Real.arccos (3 / 5), hα, ?_, ?_⟩
  · rw [mem_doubleCone_iff, hangle]
    linarith
  · rw [forall_mem_doubleCone_projAngle_lt_iff hα a ω, hangle]
    linarith

/-- Characterization of membership in `doubleCone` via `|⟪w, u₀⟫_ℝ|` for unit vectors and
angles `θ ∈ Set.Icc 0 Real.pi`. -/
theorem mem_doubleCone_iff_abs_inner_ge {n : ℕ}
    {u₀ w : EuclideanSpace ℝ (Fin n)} {θ : ℝ}
    (hu₀ : ‖u₀‖ = 1) (hw : ‖w‖ = 1) (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hu₀0 : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀]; exact one_ne_zero))
    (hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)) :
    Projectivization.mk ℝ w hw0 ∈ doubleCone (Projectivization.mk ℝ u₀ hu₀0) θ ↔
      Real.cos θ ≤ |⟪w, u₀⟫_ℝ| := by
  rw [mem_doubleCone_iff, projAngle_eq_arccos_abs_inner hw hu₀]
  have habs_le : |⟪w, u₀⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm w u₀).trans (by rw [hw, hu₀, mul_one])
  have harc : Real.arccos |⟪w, u₀⟫_ℝ| ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge hθ harc,
    Real.cos_arccos (by linarith [abs_nonneg ⟪w, u₀⟫_ℝ]) habs_le]

/-- The normalized axis vector `‖x - c‖⁻¹ • (x - c)` is nonzero when `‖c - x‖ = p + r + δ` with
`0 < r`, `0 < p`, `0 < δ`. -/
theorem unitAxis_ne_zero {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ) :
    ‖x - c‖⁻¹ • (x - c) ≠ 0 := by
  have hden : 0 < p + r + δ := by linarith
  have hnorm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  refine smul_ne_zero (inv_ne_zero (by rw [hnorm]; exact hden.ne')) ?_
  intro hzero
  rw [hzero, norm_zero] at hnorm
  linarith

/-- Bridge between separation by `H[w; ⟪w, coneVertex c x r p⟫_ℝ]` and the inner-product
threshold `(p + r) / (p + r + δ) ≤ |⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ|`. -/
theorem separates_inner_coneVertex_iff_abs_inner_ge {n : ℕ}
    {c x w : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hw : ‖w‖ = 1) :
    Separates w ⟪w, coneVertex c x r p⟫_ℝ c r x p ↔
      (p + r) / (p + r + δ) ≤ |⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| := by
  have hpr : 0 < p + r := by linarith
  have hden : 0 < p + r + δ := by linarith
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  set ω₀ : EuclideanSpace ℝ (Fin n) := ‖x - c‖⁻¹ • (x - c)
  have hxc_eq : x - c = (p + r + δ) • ω₀ := by
    simp only [ω₀, hxc_norm, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
  have hcv : c - coneVertex c x r p = -((r * (p + r + δ)) / (p + r)) • ω₀ := by
    rw [sub_coneVertex_left c x hpr.ne', ← neg_sub x c, hxc_eq, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring
  have hxv : x - coneVertex c x r p = ((p * (p + r + δ)) / (p + r)) • ω₀ := by
    rw [sub_coneVertex_right c x hpr.ne', hxc_eq, smul_smul]
    congr 1; ring
  have hinner_c :
      ⟪w, c⟫_ℝ - ⟪w, coneVertex c x r p⟫_ℝ = -((r * (p + r + δ)) / (p + r)) * ⟪w, ω₀⟫_ℝ := by
    rw [← inner_sub_right, hcv, real_inner_smul_right]
  have hinner_x :
      ⟪w, x⟫_ℝ - ⟪w, coneVertex c x r p⟫_ℝ = ((p * (p + r + δ)) / (p + r)) * ⟪w, ω₀⟫_ℝ := by
    rw [← inner_sub_right, hxv, real_inner_smul_right]
  have hscale : ∀ {a K y : ℝ}, 0 < K → a / K = (p + r) / (p + r + δ) →
      (a ≤ K * y ↔ (p + r) / (p + r + δ) ≤ y) := fun hK hdiv ↦ by
    rw [← div_le_iff₀' hK, hdiv]
  have hKr : 0 < (r * (p + r + δ)) / (p + r) := by positivity
  have hKp : 0 < (p * (p + r + δ)) / (p + r) := by positivity
  have hdr : r / ((r * (p + r + δ)) / (p + r)) = (p + r) / (p + r + δ) := by field_simp
  have hdp : p / ((p * (p + r + δ)) / (p + r)) = (p + r) / (p + r + δ) := by field_simp
  rw [separates_iff_mem_Icc_of_norm_eq_one hw hr hp, Set.mem_Icc, Set.mem_Icc]
  have h1 : (⟪w, c⟫_ℝ + r ≤ ⟪w, coneVertex c x r p⟫_ℝ) ↔ (p + r) / (p + r + δ) ≤ ⟪w, ω₀⟫_ℝ := by
    rw [← hscale hKr hdr]; constructor <;> intro h <;> linarith
  have h2 : (⟪w, coneVertex c x r p⟫_ℝ ≤ ⟪w, x⟫_ℝ - p) ↔ (p + r) / (p + r + δ) ≤ ⟪w, ω₀⟫_ℝ := by
    rw [← hscale hKp hdp]; constructor <;> intro h <;> linarith
  have h3 : (⟪w, x⟫_ℝ + p ≤ ⟪w, coneVertex c x r p⟫_ℝ) ↔ (p + r) / (p + r + δ) ≤ -⟪w, ω₀⟫_ℝ := by
    rw [← hscale hKp hdp]; constructor <;> intro h <;> linarith
  have h4 : (⟪w, coneVertex c x r p⟫_ℝ ≤ ⟪w, c⟫_ℝ - r) ↔ (p + r) / (p + r + δ) ≤ -⟪w, ω₀⟫_ℝ := by
    rw [← hscale hKr hdr]; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4, and_self, and_self, ← le_abs]

/-- Bridge between separation by `H[w; ⟪w, coneVertex c x r p⟫_ℝ]` and double-cone membership
`Projectivization.mk ℝ w hw0 ∈ doubleCone a (Real.pi / 2 - φ)`. -/
theorem separates_inner_coneVertex_iff {n : ℕ}
    {c x w : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hw : ‖w‖ = 1)
    (hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))
    (hω₀0 : ‖x - c‖⁻¹ • (x - c) ≠ 0 := unitAxis_ne_zero hr hp hδ hcx) :
    Separates w ⟪w, coneVertex c x r p⟫_ℝ c r x p ↔
      Projectivization.mk ℝ w hw0 ∈
        doubleCone (Projectivization.mk ℝ (‖x - c‖⁻¹ • (x - c)) hω₀0)
          (Real.pi / 2 - Real.arcsin ((p + r) / (p + r + δ))) := by
  have hden : 0 < p + r + δ := by linarith
  have hs_pos : 0 < (p + r) / (p + r + δ) := by positivity
  have hs_lt : (p + r) / (p + r + δ) < 1 := (div_lt_one hden).mpr (by linarith)
  set φ : ℝ := Real.arcsin ((p + r) / (p + r + δ))
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hs_pos
  have hφ_lt : φ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs_lt
  have hθ : Real.pi / 2 - φ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hω₀_norm : ‖‖x - c‖⁻¹ • (x - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_sub_rev, hcx,
      inv_mul_cancel₀ hden.ne']
  rw [separates_inner_coneVertex_iff_abs_inner_ge hr hp hδ hcx hw,
    mem_doubleCone_iff_abs_inner_ge hω₀_norm hw hθ hω₀0 hw0,
    Real.cos_pi_div_two_sub, Real.sin_arcsin (by linarith) hs_lt.le]

/-- Existence of a separating bias for unit `w` is equivalent to separation using the cone vertex
bias `⟪w, coneVertex c x r p⟫_ℝ`. -/
theorem exists_separates_iff_separates_coneVertex {n : ℕ}
    {c x w : EuclideanSpace ℝ (Fin n)} {r p δ : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hw : ‖w‖ = 1) :
    (∃ b : ℝ, Separates w b c r x p) ↔
      Separates w ⟪w, coneVertex c x r p⟫_ℝ c r x p := by
  have hden : 0 < p + r + δ := by linarith
  have hxc_norm : ‖x - c‖ = p + r + δ := by rw [norm_sub_rev, hcx]
  have hxc_pos : 0 < ‖x - c‖ := by linarith
  have habs : |⟪w, x - c⟫_ℝ| = (p + r + δ) * |⟪w, ‖x - c‖⁻¹ • (x - c)⟫_ℝ| := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hxc_pos), hxc_norm]
    field_simp
  rw [exists_separates_iff_abs_inner_ge hw hr hp,
    separates_inner_coneVertex_iff_abs_inner_ge hr hp hδ hcx hw, habs, div_le_iff₀' hden]

/-- Bounded-bias separation existence `(∃ b ∈ Set.Icc (-k) k, Separates w b c r x p)` is
equivalent to separation at `⟪w, coneVertex c x r p⟫_ℝ` when `max ‖c‖ ‖x‖ ≤ k`. -/
theorem exists_mem_Icc_separates_iff_separates_coneVertex {n : ℕ}
    {c x w : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) (hw : ‖w‖ = 1) :
    (∃ b ∈ Set.Icc (-k) k, Separates w b c r x p) ↔
      Separates w ⟪w, coneVertex c x r p⟫_ℝ c r x p := by
  rw [exists_mem_Icc_separates_iff hw hr hp hk,
    exists_separates_iff_separates_coneVertex hr hp hδ hcx hw]

/-- Trigonometric identity `cos (arcsin ((p + r) / (p + r + δ))) ^ 2 = coneParamQ r p δ`. -/
theorem cos_sq_arcsin_eq_coneParamQ {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    Real.cos (Real.arcsin ((p + r) / (p + r + δ))) ^ 2 = coneParamQ r p δ := by
  have hden : 0 < p + r + δ := by linarith
  have hsq : 0 ≤ 1 - ((p + r) / (p + r + δ)) ^ 2 := by
    nlinarith [div_nonneg (by linarith : 0 ≤ p + r) hden.le,
      (div_le_one hden).mpr (by linarith : p + r ≤ p + r + δ)]
  rw [Real.cos_arcsin, Real.sq_sqrt hsq, coneParamQ_def]

end ProjectiveCones

/-! ### 4. Canonical Sampling Measures -/

section Measures

/-- Uniform probability measure on the unit sphere `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin n)`. -/
def weightMeasure (n : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `weightMeasure`. -/
theorem weightMeasure_def (n : ℕ) :
    weightMeasure n = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- Uniform probability measure on `[-k, k]` (represented via `TauCeti.Probability.uniformMeasure`
on `Set.Ioc (-k) k`). -/
def biasMeasure (k : ℝ) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-k) k

/-- Definitional unfolding of `biasMeasure`. -/
theorem biasMeasure_def (k : ℝ) :
    biasMeasure k = TauCeti.Probability.uniformMeasure (-k) k :=
  rfl

/-- Joint product measure of independent uniform weight and uniform bias. -/
def jointMeasure (n : ℕ) (k : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ) :=
  (weightMeasure n).prod (biasMeasure k)

/-- Definitional unfolding of `jointMeasure`. -/
theorem jointMeasure_def (n : ℕ) (k : ℝ) :
    jointMeasure n k = (weightMeasure n).prod (biasMeasure k) :=
  rfl

/-- `biasMeasure k` agrees with Lebesgue measure conditioned on the closed interval
`Set.Icc (-k) k`. -/
theorem biasMeasure_eq_cond_Icc (k : ℝ) :
    biasMeasure k = ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-k) k) :=
  ProbabilityTheory.uniformMeasure_eq_cond_Icc (-k) k

/-- For `2 ≤ n`, `weightMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_weightMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (weightMeasure n) := by
  have hn0 : 0 < n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn0⟩ (1 : ℝ), 0, by simp⟩⟩
  rw [weightMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure

/-- For `0 < k`, `biasMeasure k` is a probability measure. -/
theorem isProbabilityMeasure_biasMeasure {k : ℝ} (hk : 0 < k) :
    IsProbabilityMeasure (biasMeasure k) := by
  rw [biasMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- For `2 ≤ n` and `0 < k`, `jointMeasure n k` is a probability measure. -/
theorem isProbabilityMeasure_jointMeasure {n : ℕ} {k : ℝ} (hn : 2 ≤ n) (hk : 0 < k) :
    IsProbabilityMeasure (jointMeasure n k) := by
  have : IsProbabilityMeasure (weightMeasure n) := isProbabilityMeasure_weightMeasure hn
  have : IsProbabilityMeasure (biasMeasure k) := isProbabilityMeasure_biasMeasure hk
  rw [jointMeasure_def]
  infer_instance

/-- From `0 < r`, `0 < p`, `0 < δ`, `‖c - x‖ = p + r + δ`, and `max ‖c‖ ‖x‖ ≤ k`, deduce
`0 < max ‖c‖ ‖x‖`, `0 < k`, and `‖c - x‖ ≤ 2 * k`. -/
theorem pos_of_norm_sub_eq {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r p δ k : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) (hcx : ‖c - x‖ = p + r + δ)
    (hk : max ‖c‖ ‖x‖ ≤ k) :
    0 < max ‖c‖ ‖x‖ ∧ 0 < k ∧ ‖c - x‖ ≤ 2 * k := by
  have hle_sum : ‖c - x‖ ≤ ‖c‖ + ‖x‖ := norm_sub_le c x
  have h1 : ‖c‖ ≤ max ‖c‖ ‖x‖ := le_max_left _ _
  have h2 : ‖x‖ ≤ max ‖c‖ ‖x‖ := le_max_right _ _
  have hmax_pos : 0 < max ‖c‖ ‖x‖ := by linarith
  exact ⟨hmax_pos, lt_of_lt_of_le hmax_pos hk, by linarith⟩

end Measures

end Papers.arxiv_2505_10470
