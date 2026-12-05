module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Coordinate Geometry, Hölder Seminorms, and Constants on the Euclidean Upper Half-Space

This module establishes the coordinate-splitting infrastructure for the Euclidean upper half-space
`upperHalfSpace n` inside `EuclideanSpace ℝ (Fin n)`, the Hölder continuity class `MemHolderClass`,
quantity equivalence `AreEquivalentQuantities`, the four `ℝ≥0∞`-valued Hölder seminorms on the
upper half-space and its boundary, the sharp harmonic gradient constants from harmonic function
theory (`harmonicSchwarzConst`, `khavinsonHalfSpaceConst`, `liuGradientFactor`), the two-sided
Gautschi inequality for the Gamma function, and shared analytic inequalities.

## Main declarations

* `Papers.arxiv_2501_15315.lastCoord`, `Papers.arxiv_2501_15315.initCoords`,
  `Papers.arxiv_2501_15315.halfSpacePoint`, `Papers.arxiv_2501_15315.lastBasisVec`: coordinate
  decomposition
  `x = (x', xₙ)` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2501_15315.upperHalfSpace`, `Papers.arxiv_2501_15315.closedUpperHalfSpace`: open
  and closed
  Euclidean upper half-spaces `{x | 0 < lastCoord x}` and `{x | 0 ≤ lastCoord x}`.
* `Papers.arxiv_2501_15315.halfSpaceSplitEquiv`,
  `Papers.arxiv_2501_15315.boundaryHyperplaneEquiv`: linear
  isometric equivalences identifying `EuclideanSpace ℝ (Fin n)` with
  `WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)` and `EuclideanSpace ℝ (Fin (n - 1))` with the
  bounding hyperplane `(ℝ ∙ lastBasisVec n)ᗮ`.
* `Papers.arxiv_2501_15315.deriv_halfSpacePoint_eq_lineDeriv`,
  `Papers.arxiv_2501_15315.lineDeriv_eq_inner_gradient`: directional derivative and vertical partial
  derivative identities.
* `Papers.arxiv_2501_15315.MemHolderClass`, `Papers.arxiv_2501_15315.AreEquivalentQuantities`:
  the Hölder
  class `Λ^α(E)` and equivalence of `ℝ≥0∞`-valued quantities on a family.
* `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm1`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm2`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm3`,
  `Papers.arxiv_2501_15315.halfSpaceHolderSeminorm4`:
  the interior, boundary, vertical-difference, and vertical-growth Hölder seminorms.
* `Papers.arxiv_2501_15315.harmonicSchwarzConst`, `Papers.arxiv_2501_15315.khavinsonHalfSpaceConst`,
  `Papers.arxiv_2501_15315.liuGradientFactor`, `Papers.arxiv_2501_15315.liuGradientFactor_zero`:
  gradient
  constants `Kₙ`, `Mₙ`, and `Nₙ(x)`.
* `Papers.arxiv_2501_15315.gautschi_inequality`, `Papers.arxiv_2501_15315.gautschi_inequality_Icc`,
  `Papers.arxiv_2501_15315.rpow_le_gamma_add_one_div_gamma_add`,
  `Papers.arxiv_2501_15315.gamma_add_one_div_gamma_add_le_add_rpow`,
  `Papers.arxiv_2501_15315.gamma_add_one_div_gamma_add_le_add_one_rpow`: Gautschi inequalities
  for `Γ`.
* `Papers.arxiv_2501_15315.harmonicSchwarzConst_eq_gamma`,
  `Papers.arxiv_2501_15315.one_le_harmonicSchwarzConst`,
  `Papers.arxiv_2501_15315.harmonicSchwarzConst_le_sqrt`: Gamma representation and `1 ≤ Kₙ ≤ √(n
  + 2)`.
* `Papers.arxiv_2501_15315.mul_sqrt_add_inv_sub_one_sq_mem_Ioo_and_eq`,
  `Papers.arxiv_2501_15315.two_div_mul_sqrt_add_inv_sub_one_sq_le`,
  `Papers.arxiv_2501_15315.integral_abs_mul_add_cos_le`: quadratic parameter identity,
  rationalized upper
  bound, and periodic cosine integral inequality.

## Source correspondence

* Section 1 of `arXiv:2501.15315v1`: definitions of `Λ^α(E)`, quantity equivalence, and the
  seminorms `‖U‖₁`, `‖U‖₂`, `‖U‖₃`, `‖U‖₄` (with `\label{TH.MAIN}`).
* Section 2 of `arXiv:2501.15315v1`: definitions of `Mₙ`, `Nₙ(x)`, `Kₙ`, the Gautschi bound on
  `Kₙ`, and the algebraic inequalities in the proof of `\label{TH.MAIN.2}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Coordinate splitting and the Euclidean upper half-space -/

/-- The last coordinate `xₙ` of a point `x ∈ ℝⁿ`, equal to `0` when `n = 0`. -/
def lastCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0

/-- Defining formula for `lastCoord`. -/
theorem lastCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord x = if h : 0 < n then x ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := by
  rw [lastCoord]

/-- For `1 ≤ n`, `lastCoord x` is the `(n - 1)`-th coordinate of `x`. -/
theorem lastCoord_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord x = x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simp [lastCoord_def, Nat.lt_of_lt_of_le zero_lt_one hn]

/-- The initial `(n - 1)` coordinates `x' ∈ ℝⁿ⁻¹` of a point `x ∈ ℝⁿ`. -/
def initCoords {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩

/-- Defining formula for `initCoords`. -/
theorem initCoords_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    initCoords x = WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩ := by rw [initCoords]

@[simp, grind =]
theorem initCoords_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    initCoords x i = x ⟨i.1, by omega⟩ := by rw [initCoords]

/-- Assembles horizontal coordinates `x' ∈ ℝⁿ⁻¹` and vertical coordinate `xn ∈ ℝ` into a point
`(x', xn) ∈ ℝⁿ`. -/
def halfSpacePoint {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn

/-- Defining formula for `halfSpacePoint`. -/
theorem halfSpacePoint_def {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    halfSpacePoint x' xn =
      WithLp.toLp 2 fun i : Fin n ↦ if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn := by
  rw [halfSpacePoint]

@[simp, grind =]
theorem halfSpacePoint_apply {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) (i : Fin n) :
    halfSpacePoint x' xn i = if h : i.1 < n - 1 then x' ⟨i.1, h⟩ else xn := by
  rw [halfSpacePoint]

/-- The vertical unit basis vector `eₙ = (0, 1) ∈ ℝⁿ`. -/
def lastBasisVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := halfSpacePoint 0 1

/-- Defining formula for `lastBasisVec`. -/
theorem lastBasisVec_def (n : ℕ) : lastBasisVec n = halfSpacePoint 0 1 := by rw [lastBasisVec]

/-- The open Euclidean upper half-space `ℝⁿ₊ = {x ∈ ℝⁿ | 0 < xₙ}`. -/
def upperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < lastCoord x}

/-- Defining formula for `upperHalfSpace`. -/
theorem upperHalfSpace_def (n : ℕ) : upperHalfSpace n = {x | 0 < lastCoord x} := by
  rw [upperHalfSpace]

/-- The closed Euclidean upper half-space `cl(ℝⁿ₊) = {x ∈ ℝⁿ | 0 ≤ xₙ}`. -/
def closedUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ lastCoord x}

/-- Defining formula for `closedUpperHalfSpace`. -/
theorem closedUpperHalfSpace_def (n : ℕ) : closedUpperHalfSpace n = {x | 0 ≤ lastCoord x} := by
  rw [closedUpperHalfSpace]

@[simp, grind =]
theorem initCoords_halfSpacePoint {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    initCoords (halfSpacePoint x' xn) = x' := by ext i; simp [i.2]

@[simp, grind =]
theorem lastCoord_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    lastCoord (halfSpacePoint x' xn) = xn := by rw [lastCoord_of_one_le hn]; simp

@[simp, grind =]
theorem halfSpacePoint_initCoords_lastCoord {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfSpacePoint (initCoords x) (lastCoord x) = x := by
  rw [lastCoord_of_one_le hn]
  ext i
  simp only [halfSpacePoint_apply, initCoords_apply]
  split_ifs with h
  · rfl
  · have hi : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [hi]

@[simp, grind =]
theorem halfSpacePoint_zero_zero {n : ℕ} :
    halfSpacePoint (0 : EuclideanSpace ℝ (Fin (n - 1))) 0 = (0 : EuclideanSpace ℝ (Fin n)) := by
  ext i; simp

@[grind =]
theorem halfSpacePoint_add {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ) :
    halfSpacePoint (x' + y') (xn + yn) = halfSpacePoint x' xn + halfSpacePoint y' yn := by
  ext i; simp only [halfSpacePoint_apply, PiLp.add_apply]; split_ifs <;> rfl

@[grind =]
theorem halfSpacePoint_sub {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ) :
    halfSpacePoint (x' - y') (xn - yn) = halfSpacePoint x' xn - halfSpacePoint y' yn := by
  ext i; simp only [halfSpacePoint_apply, PiLp.sub_apply]; split_ifs <;> rfl

@[grind =]
theorem halfSpacePoint_neg {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    halfSpacePoint (-x') (-xn) = -halfSpacePoint x' xn := by
  ext i; simp only [halfSpacePoint_apply, PiLp.neg_apply]; split_ifs <;> rfl

@[grind =]
theorem halfSpacePoint_smul {n : ℕ} (c : ℝ) (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    halfSpacePoint (c • x') (c * xn) = c • halfSpacePoint x' xn := by
  ext i; simp only [halfSpacePoint_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> rfl

@[simp, grind =]
theorem initCoords_zero {n : ℕ} : initCoords (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext i; simp

@[simp, grind =]
theorem initCoords_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    initCoords (x + y) = initCoords x + initCoords y := by ext i; simp

@[simp, grind =]
theorem initCoords_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    initCoords (x - y) = initCoords x - initCoords y := by ext i; simp

@[simp, grind =]
theorem initCoords_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (-x) = -initCoords x := by ext i; simp

@[simp, grind =]
theorem initCoords_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    initCoords (c • x) = c • initCoords x := by ext i; simp

@[simp, grind =]
theorem lastCoord_zero {n : ℕ} : lastCoord (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [lastCoord_def]

@[simp, grind =]
theorem lastCoord_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    lastCoord (x + y) = lastCoord x + lastCoord y := by
  simp only [lastCoord_def]; split_ifs <;> simp

@[simp, grind =]
theorem lastCoord_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    lastCoord (x - y) = lastCoord x - lastCoord y := by
  simp only [lastCoord_def]; split_ifs <;> simp

@[simp, grind =]
theorem lastCoord_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (-x) = -lastCoord x := by
  simp only [lastCoord_def]; split_ifs <;> simp

@[simp, grind =]
theorem lastCoord_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord (c • x) = c * lastCoord x := by
  simp only [lastCoord_def]; split_ifs <;> simp

/-- Pythagorean identity `‖(x', xₙ)‖² = ‖x'‖² + xₙ²` in dimension `n ≥ 1`. -/
theorem norm_sq_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    ‖halfSpacePoint x' xn‖ ^ 2 = ‖x'‖ ^ 2 + xn ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc]

@[simp, grind =]
theorem norm_halfSpacePoint_zero {n : ℕ} (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖halfSpacePoint x' 0‖ = ‖x'‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_halfSpacePoint hn]
    ring

@[simp, grind =]
theorem norm_zero_halfSpacePoint {n : ℕ} (hn : 1 ≤ n) (xn : ℝ) :
    ‖halfSpacePoint (0 : EuclideanSpace ℝ (Fin (n - 1))) xn‖ = |xn| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_halfSpacePoint hn, norm_zero, sq_abs]
  ring

@[simp, grind =]
theorem dist_halfSpacePoint_zero {n : ℕ} (x' y' : EuclideanSpace ℝ (Fin (n - 1))) :
    dist (halfSpacePoint x' 0) (halfSpacePoint y' 0) = dist x' y' := by
  rw [dist_eq_norm, ← halfSpacePoint_sub, sub_self, norm_halfSpacePoint_zero, dist_eq_norm]

@[simp, grind =]
theorem dist_halfSpacePoint_same_fst {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ) :
    dist (halfSpacePoint x' xn) (halfSpacePoint x' yn) = |xn - yn| := by
  rw [dist_eq_norm, ← halfSpacePoint_sub, sub_self, norm_zero_halfSpacePoint hn]

@[simp, grind =]
theorem norm_lastBasisVec {n : ℕ} (hn : 1 ≤ n) : ‖lastBasisVec n‖ = 1 := by
  rw [lastBasisVec_def, norm_zero_halfSpacePoint hn, abs_one]

@[simp, grind =]
theorem inner_halfSpacePoint {n : ℕ} (hn : 1 ≤ n)
    (x' y' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ) :
    ⟪halfSpacePoint x' xn, halfSpacePoint y' yn⟫ = ⟪x', y'⟫ + xn * yn := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, mul_comm]

@[simp, grind =]
theorem inner_lastBasisVec_left {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪lastBasisVec n, x⟫ = lastCoord x := by
  conv_lhs => rw [← halfSpacePoint_initCoords_lastCoord hn x, lastBasisVec_def]
  rw [inner_halfSpacePoint hn, inner_zero_left, zero_add, one_mul]

@[simp, grind =]
theorem inner_lastBasisVec_right {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, lastBasisVec n⟫ = lastCoord x := by
  rw [real_inner_comm, inner_lastBasisVec_left hn]

/-- The absolute value of the last coordinate is bounded by the Euclidean norm. -/
theorem abs_lastCoord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    |lastCoord x| ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lastCoord_def]
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    conv_rhs => rw [← halfSpacePoint_initCoords_lastCoord hn x]
    rw [norm_sq_halfSpacePoint hn]
    linarith [sq_nonneg ‖initCoords x‖]

/-- The Euclidean norm of the initial `(n - 1)` coordinates is bounded by `‖x‖`. -/
theorem norm_initCoords_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖initCoords x‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    conv_rhs => rw [← halfSpacePoint_initCoords_lastCoord hn x]
    rw [norm_sq_halfSpacePoint hn]
    linarith [sq_nonneg (lastCoord x)]

/-- Linear isometric equivalence splitting `ℝⁿ` (`n ≥ 1`) as the `L²` product `ℝⁿ⁻¹ ×₂ ℝ`. -/
def halfSpaceSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun p := halfSpacePoint p.fst p.snd
  invFun x := WithLp.toLp 2 (initCoords x, lastCoord x)
  map_add' p q := by rw [WithLp.add_fst, WithLp.add_snd, halfSpacePoint_add]
  map_smul' c p := by
    rw [WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul, halfSpacePoint_smul, RingHom.id_apply]
  left_inv p := (WithLp.ofLp_injective 2) (by ext <;> simp [hn])
  right_inv x := halfSpacePoint_initCoords_lastCoord hn x
  norm_map' p := by
    change ‖halfSpacePoint p.fst p.snd‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_halfSpacePoint hn,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem halfSpaceSplitEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) :
    halfSpaceSplitEquiv hn p = halfSpacePoint p.fst p.snd := by rw [halfSpaceSplitEquiv]; rfl

@[simp, grind =]
theorem halfSpaceSplitEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (halfSpaceSplitEquiv hn).symm x = WithLp.toLp 2 (initCoords x, lastCoord x) := by
  rw [halfSpaceSplitEquiv]; rfl

/-- Linear isometric equivalence identifying `ℝⁿ⁻¹` with the orthogonal complement
`(ℝ ∙ lastBasisVec n)ᗮ` of `eₙ` in `ℝⁿ` (`n ≥ 1`). -/
def boundaryHyperplaneEquiv {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ lastBasisVec n)ᗮ where
  toFun x' := ⟨halfSpacePoint x' 0, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_lastBasisVec_left hn,
      lastCoord_halfSpacePoint hn]⟩
  invFun y := initCoords y.1
  map_add' x' y' := by ext : 1; simpa using halfSpacePoint_add x' y' 0 0
  map_smul' c x' := by ext : 1; simpa using halfSpacePoint_smul c x' 0
  left_inv x' := initCoords_halfSpacePoint x' 0
  right_inv y := by
    ext : 1
    have hy : lastCoord y.1 = 0 := by
      rw [← inner_lastBasisVec_left hn]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    simpa [hy] using halfSpacePoint_initCoords_lastCoord hn y.1
  norm_map' x' := norm_halfSpacePoint_zero x'

@[simp, grind =]
theorem boundaryHyperplaneEquiv_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    ((boundaryHyperplaneEquiv hn x' : (ℝ ∙ lastBasisVec n)ᗮ) : EuclideanSpace ℝ (Fin n)) =
      halfSpacePoint x' 0 := by rw [boundaryHyperplaneEquiv]; rfl

@[simp, grind =]
theorem boundaryHyperplaneEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (y : (ℝ ∙ lastBasisVec n)ᗮ) :
    (boundaryHyperplaneEquiv hn).symm y = initCoords y.1 := by rw [boundaryHyperplaneEquiv]; rfl

/-! ### Topological and calculus properties of the upper half-space -/

@[simp, grind =]
theorem mem_upperHalfSpace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ upperHalfSpace n ↔ 0 < lastCoord x := by rw [upperHalfSpace_def, Set.mem_ofPred_eq]

@[simp, grind =]
theorem mem_closedUpperHalfSpace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedUpperHalfSpace n ↔ 0 ≤ lastCoord x := by
  rw [closedUpperHalfSpace_def, Set.mem_ofPred_eq]

/-- A split point `(x', x_n)` lies in the open upper half-space iff `0 < x_n`. -/
@[grind =]
theorem halfSpacePoint_mem_upperHalfSpace_iff {n : ℕ} (hn : 1 ≤ n)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} {xn : ℝ} :
    halfSpacePoint x' xn ∈ upperHalfSpace n ↔ 0 < xn := by simp [hn]

/-- A split point `(x', x_n)` lies in the closed upper half-space iff `0 ≤ x_n`. -/
@[grind =]
theorem halfSpacePoint_mem_closedUpperHalfSpace_iff {n : ℕ} (hn : 1 ≤ n)
    {x' : EuclideanSpace ℝ (Fin (n - 1))} {xn : ℝ} :
    halfSpacePoint x' xn ∈ closedUpperHalfSpace n ↔ 0 ≤ xn := by simp [hn]

/-- `lastCoord` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_lastCoord {n : ℕ} : Continuous (lastCoord (n := n)) := by
  unfold lastCoord
  split_ifs with h
  · exact PiLp.continuous_apply 2 _ _
  · exact continuous_const

/-- `initCoords` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_initCoords {n : ℕ} : Continuous (initCoords (n := n)) := by
  unfold initCoords
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact PiLp.continuous_apply 2 _ _

/-- `halfSpacePoint` is jointly continuous in `(x', xₙ)`. -/
theorem continuous_halfSpacePoint {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ halfSpacePoint p.1 p.2) := by
  unfold halfSpacePoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  split_ifs with h
  · exact (PiLp.continuous_apply 2 (fun _ : Fin (n - 1) ↦ ℝ) ⟨i.1, h⟩).comp continuous_fst
  · exact continuous_snd

@[fun_prop]
private theorem continuous_halfSpacePoint_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin (n - 1))} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ halfSpacePoint (f a) (g a)) :=
  continuous_halfSpacePoint.comp (hf.prodMk hg)

/-- The upper half-space `upperHalfSpace n` is open. -/
theorem isOpen_upperHalfSpace (n : ℕ) : IsOpen (upperHalfSpace n) := by
  rw [upperHalfSpace_def]
  exact isOpen_lt continuous_const continuous_lastCoord

/-- The closed upper half-space `closedUpperHalfSpace n` is closed. -/
theorem isClosed_closedUpperHalfSpace (n : ℕ) : IsClosed (closedUpperHalfSpace n) := by
  rw [closedUpperHalfSpace_def]
  exact isClosed_le continuous_const continuous_lastCoord

/-- `upperHalfSpace n` is contained in `closedUpperHalfSpace n`. -/
theorem upperHalfSpace_subset_closedUpperHalfSpace (n : ℕ) :
    upperHalfSpace n ⊆ closedUpperHalfSpace n :=
  fun _ hx ↦ mem_closedUpperHalfSpace_iff.mpr (le_of_lt (mem_upperHalfSpace_iff.mp hx))

/-- For `1 ≤ n`, the closure of `upperHalfSpace n` is `closedUpperHalfSpace n`. -/
theorem closure_upperHalfSpace {n : ℕ} (hn : 1 ≤ n) :
    closure (upperHalfSpace n) = closedUpperHalfSpace n := by
  refine Subset.antisymm
    (closure_minimal (upperHalfSpace_subset_closedUpperHalfSpace n)
      (isClosed_closedUpperHalfSpace n))
    fun x hx ↦ ?_
  have htend : Tendsto (fun t : ℝ ↦ x + t • lastBasisVec n) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • lastBasisVec n) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [mem_upperHalfSpace_iff, lastCoord_add, lastCoord_smul, lastBasisVec_def,
    lastCoord_halfSpacePoint hn, mul_one]
  have hx0 : 0 ≤ lastCoord x := mem_closedUpperHalfSpace_iff.mp hx
  linarith

/-- For `1 ≤ n`, the topological frontier of `upperHalfSpace n` is `{x | lastCoord x = 0}`. -/
theorem frontier_upperHalfSpace {n : ℕ} (hn : 1 ≤ n) :
    frontier (upperHalfSpace n) = {x | lastCoord x = 0} := by
  rw [frontier, closure_upperHalfSpace hn, (isOpen_upperHalfSpace n).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_closedUpperHalfSpace_iff, mem_upperHalfSpace_iff, not_lt,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- For `1 ≤ n`, `t ↦ halfSpacePoint x' t` has derivative `lastBasisVec n` at `xn`. -/
theorem hasDerivAt_halfSpacePoint_right {n : ℕ} (hn : 1 ≤ n)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) :
    HasDerivAt (fun t : ℝ ↦ halfSpacePoint x' t) (lastBasisVec n) xn := by
  let v : EuclideanSpace ℝ (Fin n) := halfSpaceSplitEquiv hn (WithLp.toLp 2 (0, 1))
  have hv : v = lastBasisVec n := by simp [v, lastBasisVec_def]
  have hlin : (fun t : ℝ ↦ halfSpacePoint x' t) =
      fun t : ℝ ↦ halfSpacePoint x' 0 + t • v := by
    ext t : 1
    simp [v, ← halfSpacePoint_smul, ← halfSpacePoint_add]
  rw [hlin, ← hv]
  simpa using ((hasDerivAt_id xn).smul_const v).const_add (halfSpacePoint x' 0)

/-- Differentiating `t ↦ U (halfSpacePoint x' t)` at `xn` equals the directional derivative of `U`
at `halfSpacePoint x' xn` along `lastBasisVec n`. -/
theorem deriv_halfSpacePoint_eq_lineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → F} {x' : EuclideanSpace ℝ (Fin (n - 1))} {xn : ℝ}
    (hn : 1 ≤ n) (hU : DifferentiableAt ℝ U (halfSpacePoint x' xn)) :
    deriv (fun t ↦ U (halfSpacePoint x' t)) xn =
      lineDeriv ℝ U (halfSpacePoint x' xn) (lastBasisVec n) := by
  have hd : HasDerivAt (fun t ↦ U (halfSpacePoint x' t))
      (fderiv ℝ U (halfSpacePoint x' xn) (lastBasisVec n)) xn :=
    hU.hasFDerivAt.comp_hasDerivAt xn (hasDerivAt_halfSpacePoint_right hn x' xn)
  rw [hd.deriv, hU.lineDeriv_eq_fderiv]

/-- For a real-valued function `U` differentiable at `x`, its directional derivative along `ℓ`
is the inner product `⟪gradient U x, ℓ⟫_ℝ`. -/
theorem lineDeriv_eq_inner_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} {x ℓ : E} (hU : DifferentiableAt ℝ U x) :
    lineDeriv ℝ U x ℓ = ⟪gradient U x, ℓ⟫ := by
  rw [hU.lineDeriv_eq_fderiv, inner_gradient_left]

/-! ### Hölder class, quantity equivalence, seminorms, and gradient constants -/

/-- Membership in the Hölder (Lipschitz) class `Λ^α(E)`: there exists `C : ℝ` such that
`‖f x - f y‖ ≤ C * ‖x - y‖ ^ α` for all `x, y ∈ E`. -/
def MemHolderClass (α : ℝ) {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (E : Set X) : Prop :=
  ∃ C : ℝ, ∀ x ∈ E, ∀ y ∈ E, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α

/-- Defining formula for `MemHolderClass`. -/
theorem memHolderClass_def (α : ℝ) {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (f : X → Y) (E : Set X) :
    MemHolderClass α f E = (∃ C : ℝ, ∀ x ∈ E, ∀ y ∈ E, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α) := by
  rw [MemHolderClass]

@[simp, grind =]
theorem memHolderClass_iff {α : ℝ} {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {f : X → Y} {E : Set X} :
    MemHolderClass α f E ↔ ∃ C : ℝ, ∀ x ∈ E, ∀ y ∈ E, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by
  rw [MemHolderClass]

/-- For `0 ≤ α`, `MemHolderClass α f E` is equivalent to `HolderOnWith C α.toNNReal f E` for some
nonnegative constant `C : ℝ≥0`. -/
theorem memHolderClass_iff_exists_holderOnWith {α : ℝ} {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {f : X → Y} {E : Set X} (hα : 0 ≤ α) :
    MemHolderClass α f E ↔ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal f E := by
  rw [memHolderClass_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.toNNReal, fun x hx y hy ↦ ?_⟩
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal α hα,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (x - y)) hα, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((hC x hx y hy).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.rpow_nonneg (norm_nonneg _) α)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    simpa [dist_eq_norm, Real.coe_toNNReal α hα] using hC.dist_le hx hy

/-- Equivalence of two `ℝ≥0∞`-valued quantities `A` and `B` on a family `S`: there exist positive
real constants `C₁, C₂ > 0` such that `A f ≤ C₁ * B f` and `B f ≤ C₂ * A f` for all `f ∈ S`. -/
def AreEquivalentQuantities {α : Type*} (S : Set α) (A B : α → ℝ≥0∞) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ f ∈ S, A f ≤ ENNReal.ofReal C₁ * B f ∧ B f ≤ ENNReal.ofReal C₂ * A f

/-- Defining formula for `AreEquivalentQuantities`. -/
theorem areEquivalentQuantities_def {α : Type*} (S : Set α) (A B : α → ℝ≥0∞) :
    AreEquivalentQuantities S A B =
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ f ∈ S, A f ≤ ENNReal.ofReal C₁ * B f ∧ B f ≤ ENNReal.ofReal C₂ * A f) := by
  rw [AreEquivalentQuantities]

@[simp, grind =]
theorem areEquivalentQuantities_iff {α : Type*} {S : Set α} {A B : α → ℝ≥0∞} :
    AreEquivalentQuantities S A B ↔
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
        ∀ f ∈ S, A f ≤ ENNReal.ofReal C₁ * B f ∧ B f ≤ ENNReal.ofReal C₂ * A f := by
  rw [AreEquivalentQuantities]

/-- `AreEquivalentQuantities` is reflexive on any set `S`. -/
theorem AreEquivalentQuantities.refl {α : Type*} (S : Set α) (A : α → ℝ≥0∞) :
    AreEquivalentQuantities S A A :=
  ⟨1, one_pos, 1, one_pos, fun _ _ ↦ by simp⟩

/-- `AreEquivalentQuantities` is symmetric on `S`. -/
theorem AreEquivalentQuantities.symm {α : Type*} {S : Set α} {A B : α → ℝ≥0∞}
    (h : AreEquivalentQuantities S A B) : AreEquivalentQuantities S B A := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, hS⟩
  exact ⟨C₂, hC₂, C₁, hC₁, fun f hf ↦ (hS f hf).symm⟩

/-- Symmetry equivalence for `AreEquivalentQuantities`. -/
theorem areEquivalentQuantities_comm {α : Type*} {S : Set α} {A B : α → ℝ≥0∞} :
    AreEquivalentQuantities S A B ↔ AreEquivalentQuantities S B A :=
  ⟨AreEquivalentQuantities.symm, AreEquivalentQuantities.symm⟩

/-- `AreEquivalentQuantities` is transitive on `S`. -/
theorem AreEquivalentQuantities.trans {α : Type*} {S : Set α} {A B D : α → ℝ≥0∞}
    (hAB : AreEquivalentQuantities S A B) (hBD : AreEquivalentQuantities S B D) :
    AreEquivalentQuantities S A D := by
  rcases hAB with ⟨C₁, hC₁, C₂, hC₂, h₁⟩
  rcases hBD with ⟨C₁', hC₁', C₂', hC₂', h₂⟩
  refine ⟨C₁ * C₁', mul_pos hC₁ hC₁', C₂' * C₂, mul_pos hC₂' hC₂, fun f hf ↦ ?_⟩
  obtain ⟨hab, hba⟩ := h₁ f hf
  obtain ⟨hbd, hdb⟩ := h₂ f hf
  constructor
  · calc
      A f ≤ ENNReal.ofReal C₁ * B f := hab
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₁' * D f) := by gcongr
      _ = ENNReal.ofReal (C₁ * C₁') * D f := by
        rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  · calc
      D f ≤ ENNReal.ofReal C₂' * B f := hdb
      _ ≤ ENNReal.ofReal C₂' * (ENNReal.ofReal C₂ * A f) := by gcongr
      _ = ENNReal.ofReal (C₂' * C₂) * A f := by
        rw [ENNReal.ofReal_mul hC₂'.le, mul_assoc]

section Seminorms

variable {F : Type*} [SeminormedAddCommGroup F]

/-- The interior `α`-Hölder seminorm `‖U‖₁ = sup_{x, y ∈ ℝⁿ₊, x ≠ y} ‖U x - U y‖ / ‖x - y‖ ^ α`. -/
def halfSpaceHolderSeminorm1 (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ upperHalfSpace n)
    (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ upperHalfSpace n) (_ : x ≠ y),
    ENNReal.ofReal (‖U x - U y‖ / ‖x - y‖ ^ α)

/-- Defining formula for `halfSpaceHolderSeminorm1`. -/
theorem halfSpaceHolderSeminorm1_def (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm1 n α U =
      ⨆ (x : EuclideanSpace ℝ (Fin n)) (_ : x ∈ upperHalfSpace n)
        (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ upperHalfSpace n) (_ : x ≠ y),
        ENNReal.ofReal (‖U x - U y‖ / ‖x - y‖ ^ α) := by
  rw [halfSpaceHolderSeminorm1]

/-- The boundary `α`-Hölder seminorm
`‖U‖₂ = sup_{x', y' ∈ ℝⁿ⁻¹, x' ≠ y'} ‖U(x', 0) - U(y', 0)‖ / ‖x' - y'‖ ^ α`. -/
def halfSpaceHolderSeminorm2 (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (y' : EuclideanSpace ℝ (Fin (n - 1))) (_ : x' ≠ y'),
    ENNReal.ofReal (‖U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)‖ / ‖x' - y'‖ ^ α)

/-- Defining formula for `halfSpaceHolderSeminorm2`. -/
theorem halfSpaceHolderSeminorm2_def (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm2 n α U =
      ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (y' : EuclideanSpace ℝ (Fin (n - 1))) (_ : x' ≠ y'),
        ENNReal.ofReal (‖U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)‖ / ‖x' - y'‖ ^ α) := by
  rw [halfSpaceHolderSeminorm2]

/-- The vertical `α`-Hölder seminorm
`‖U‖₃ = sup_{x' ∈ ℝⁿ⁻¹, xₙ, yₙ > 0, xₙ ≠ yₙ} ‖U(x', xₙ) - U(x', yₙ)‖ / |xₙ - yₙ| ^ α`. -/
def halfSpaceHolderSeminorm3 (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) (_ : 0 < xn) (yn : ℝ) (_ : 0 < yn)
    (_ : xn ≠ yn),
    ENNReal.ofReal (‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ / |xn - yn| ^ α)

/-- Defining formula for `halfSpaceHolderSeminorm3`. -/
theorem halfSpaceHolderSeminorm3_def (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm3 n α U =
      ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) (_ : 0 < xn) (yn : ℝ) (_ : 0 < yn)
        (_ : xn ≠ yn),
        ENNReal.ofReal (‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ / |xn - yn| ^ α) := by
  rw [halfSpaceHolderSeminorm3]

/-- The auxiliary vertical seminorm
`‖U‖₄ = sup_{x' ∈ ℝⁿ⁻¹, 0 < xₙ < yₙ} ‖U(x', xₙ) - U(x', yₙ)‖ / yₙ ^ α`. -/
def halfSpaceHolderSeminorm4 (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) : ℝ≥0∞ :=
  ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) (_ : 0 < xn) (yn : ℝ) (_ : xn < yn),
    ENNReal.ofReal (‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ / yn ^ α)

/-- Defining formula for `halfSpaceHolderSeminorm4`. -/
theorem halfSpaceHolderSeminorm4_def (n : ℕ) (α : ℝ) (U : EuclideanSpace ℝ (Fin n) → F) :
    halfSpaceHolderSeminorm4 n α U =
      ⨆ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn : ℝ) (_ : 0 < xn) (yn : ℝ) (_ : xn < yn),
        ENNReal.ofReal (‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ / yn ^ α) := by
  rw [halfSpaceHolderSeminorm4]

/-- For `0 ≤ C`, `halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal C` holds iff `U` satisfies the
`α`-Hölder bound with constant `C` across all pairs in `upperHalfSpace n`. -/
theorem halfSpaceHolderSeminorm1_le_ofReal_iff {n : ℕ} {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → F} (hC : 0 ≤ C) :
    halfSpaceHolderSeminorm1 n α U ≤ ENNReal.ofReal C ↔
      ∀ x ∈ upperHalfSpace n, ∀ y ∈ upperHalfSpace n, ‖U x - U y‖ ≤ C * ‖x - y‖ ^ α := by
  simp only [halfSpaceHolderSeminorm1_def, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  constructor
  · intro h x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg le_rfl α)
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) α)).mp (h x hx y hy hxy)
  · intro h x hx y hy hxy
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) α)).mpr (h x hx y hy)

/-- For `0 ≤ C`, `halfSpaceHolderSeminorm2 n α U ≤ ENNReal.ofReal C` holds iff `x' ↦ U(x', 0)`
satisfies the `α`-Hölder bound with constant `C` across all pairs in `ℝⁿ⁻¹`. -/
theorem halfSpaceHolderSeminorm2_le_ofReal_iff {n : ℕ} {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → F} (hC : 0 ≤ C) :
    halfSpaceHolderSeminorm2 n α U ≤ ENNReal.ofReal C ↔
      ∀ x' y' : EuclideanSpace ℝ (Fin (n - 1)),
        ‖U (halfSpacePoint x' 0) - U (halfSpacePoint y' 0)‖ ≤ C * ‖x' - y'‖ ^ α := by
  simp only [halfSpaceHolderSeminorm2_def, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  constructor
  · intro h x' y'
    rcases eq_or_ne x' y' with rfl | hxy
    · simp only [sub_self, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg le_rfl α)
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) α)).mp (h x' y' hxy)
  · intro h x' y' hxy
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) α)).mpr (h x' y')

/-- For `0 ≤ C`, `halfSpaceHolderSeminorm3 n α U ≤ ENNReal.ofReal C` holds iff `U` satisfies the
vertical `α`-Hölder bound with constant `C` along every vertical half-line. -/
theorem halfSpaceHolderSeminorm3_le_ofReal_iff {n : ℕ} {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → F} (hC : 0 ≤ C) :
    halfSpaceHolderSeminorm3 n α U ≤ ENNReal.ofReal C ↔
      ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ), 0 < xn → 0 < yn →
        ‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ ≤ C * |xn - yn| ^ α := by
  simp only [halfSpaceHolderSeminorm3_def, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  constructor
  · intro h x' xn yn hxn hyn
    rcases eq_or_ne xn yn with rfl | hne
    · simp only [sub_self, norm_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg le_rfl α)
    · have hpos : 0 < |xn - yn| ^ α := Real.rpow_pos_of_pos (abs_sub_pos.mpr hne) α
      exact (div_le_iff₀ hpos).mp (h x' xn hxn yn hyn hne)
  · intro h x' xn hxn yn hyn hne
    have hpos : 0 < |xn - yn| ^ α := Real.rpow_pos_of_pos (abs_sub_pos.mpr hne) α
    exact (div_le_iff₀ hpos).mpr (h x' xn yn hxn hyn)

/-- For `0 ≤ C`, `halfSpaceHolderSeminorm4 n α U ≤ ENNReal.ofReal C` holds iff
`‖U(x', xₙ) - U(x', yₙ)‖ ≤ C * yₙ ^ α` for all `x'` and `0 < xₙ < yₙ`. -/
theorem halfSpaceHolderSeminorm4_le_ofReal_iff {n : ℕ} {α C : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → F} (hC : 0 ≤ C) :
    halfSpaceHolderSeminorm4 n α U ≤ ENNReal.ofReal C ↔
      ∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (xn yn : ℝ), 0 < xn → xn < yn →
        ‖U (halfSpacePoint x' xn) - U (halfSpacePoint x' yn)‖ ≤ C * yn ^ α := by
  simp only [halfSpaceHolderSeminorm4_def, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hC]
  constructor
  · intro h x' xn yn hxn hlt
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hxn.trans hlt) α)).mp (h x' xn hxn yn hlt)
  · intro h x' xn hxn yn hlt
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hxn.trans hlt) α)).mpr (h x' xn yn hxn hlt)

end Seminorms

/-- The harmonic Schwarz constant `Kₙ = 2 mₙ₋₁(𝔹ⁿ⁻¹) / mₙ(𝔹ⁿ)`. -/
def harmonicSchwarzConst (n : ℕ) : ℝ :=
  2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Defining formula for `harmonicSchwarzConst`. -/
theorem harmonicSchwarzConst_def (n : ℕ) :
    harmonicSchwarzConst n =
      2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [harmonicSchwarzConst]

/-- The Kresin–Maz'ya sharp half-space Khavinson constant
`Mₙ = 4 (n - 1)^((n - 1)/2) / n^(n/2) * (mₙ₋₁(𝔹ⁿ⁻¹) / mₙ(𝔹ⁿ))`. -/
def khavinsonHalfSpaceConst (n : ℕ) : ℝ :=
  4 * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Defining formula for `khavinsonHalfSpaceConst`. -/
theorem khavinsonHalfSpaceConst_def (n : ℕ) :
    khavinsonHalfSpaceConst n =
      4 * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((n : ℝ) / 2) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rw [khavinsonHalfSpaceConst]

/-- Liu's sharp unit-ball Khavinson gradient factor `Nₙ(x)`. -/
def liuGradientFactor (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
    (((n : ℝ) - 1) / (‖x‖ + 1)) *
    ∫ t in Ioo (-1 : ℝ) 1,
      |t - ((n : ℝ) - 2) / (n : ℝ) * ‖x‖| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
        (1 - 2 * t * ‖x‖ + ‖x‖ ^ 2) ^ ((n : ℝ) / 2 - 1)

/-- Defining formula for `liuGradientFactor`. -/
theorem liuGradientFactor_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    liuGradientFactor n x =
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        (((n : ℝ) - 1) / (‖x‖ + 1)) *
        ∫ t in Ioo (-1 : ℝ) 1,
          |t - ((n : ℝ) - 2) / (n : ℝ) * ‖x‖| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
            (1 - 2 * t * ‖x‖ + ‖x‖ ^ 2) ^ ((n : ℝ) / 2 - 1) := by
  rw [liuGradientFactor]

/-- At the origin `x = 0`, Liu's gradient factor `Nₙ(0)` reduces to `harmonicSchwarzConst n` for
`2 ≤ n`. -/
theorem liuGradientFactor_zero {n : ℕ} (hn : 2 ≤ n) :
    liuGradientFactor n 0 = harmonicSchwarzConst n := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  set p : ℝ := (n : ℝ) / 2 - 3 / 2
  have hp1 : p + 1 = ((n : ℝ) - 1) / 2 := by
    dsimp [p]
    ring
  have hp : -1 < p := by linarith
  let φ : ℝ → ℝ := fun t ↦ 1 - t ^ 2
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ p
  let f : ℝ → ℝ := fun t ↦ |t| * (1 - t ^ 2) ^ p
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [φ, mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt (1 - u), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · calc
          Real.sqrt (1 - u) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
          _ = 1 := Real.sqrt_one
      · rw [Real.sq_sqrt (by linarith)]
        ring
  have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (-2 * t) (Ioo 0 1) t := by
    intro t _
    have hd : HasDerivAt φ (0 - 2 * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    simpa [φ] using hd.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hsq : a ^ 2 = b ^ 2 := by dsimp [φ] at hab; linarith
    exact (sq_eq_sq₀ ha.1.le hb.1.le).mp hsq
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hp)
    exact (hrpow.mono_set Ioo_subset_Ioc_self).const_mul (1 / 2)
  have hf_eq_on : EqOn (fun t ↦ |-2 * t| • g (φ t)) f (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hneg : -2 * t < 0 := by linarith [ht.1]
    simp only [g, φ, f, smul_eq_mul, abs_of_neg hneg, abs_of_pos ht.1]
    ring
  have hf_int01 : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    have hjac_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hφ_deriv hφ_inj g).mp (hφ_img.symm ▸ hg_int)
    exact hjac_int.congr_fun hf_eq_on measurableSet_Ioo
  have hIoo01 : ∫ t in Ioo (0 : ℝ) 1, f t = 1 / ((n : ℝ) - 1) := by
    have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj g
    rw [hφ_img, setIntegral_congr_fun measurableSet_Ioo hf_eq_on] at hjac
    rw [← hjac, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp),
      Real.zero_rpow (by linarith), Real.one_rpow, sub_zero, hp1]
    field_simp [hn1.ne']
  have hint_01 : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hf_int01
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by simp [f]
  have hint_neg10 : IntervalIntegrable f volume (-1) 0 :=
    (IntervalIntegrable.iff_comp_neg (f := f) (a := -1) (b := 0)).mpr
      (by simpa only [neg_neg, neg_zero, hf_even] using hint_01.symm)
  have h_neg10 : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := 1)
    simpa only [neg_zero, hf_even] using hcomp.symm
  have h_full : ∫ t in Ioo (-1 : ℝ) 1, f t = 2 / ((n : ℝ) - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hint_neg10 hint_01, h_neg10,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hIoo01]
    ring
  rw [liuGradientFactor_def, harmonicSchwarzConst_def, norm_zero]
  have hcongr : ∫ t in Ioo (-1 : ℝ) 1,
      |t - ((n : ℝ) - 2) / (n : ℝ) * 0| * (1 - t ^ 2) ^ p /
        (1 - 2 * t * 0 + 0 ^ 2) ^ ((n : ℝ) / 2 - 1) = ∫ t in Ioo (-1 : ℝ) 1, f t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp [f]
  rw [show (n : ℝ) / 2 - 3 / 2 = p from rfl, hcongr, h_full]
  field_simp [hn1.ne']
  ring

/-! ### Gautschi inequality and harmonic Schwarz constant bounds -/

/-- Lower **Gautschi inequality** on `s ∈ [0, 1]`: for `0 < x`,
`x ^ (1 - s) ≤ Γ(x + 1) / Γ(x + s)`. -/
theorem rpow_le_gamma_add_one_div_gamma_add {x s : ℝ} (hx : 0 < x)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    x ^ (1 - s) ≤ Real.Gamma (x + 1) / Real.Gamma (x + s) := by
  have hxs : 0 < x + s := add_pos_of_pos_of_nonneg hx hs.1
  have hx1 : 0 < x + 1 := by linarith
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hconv := Real.convexOn_log_Gamma.2 hx hx1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hcomb : (1 - s) * x + s * (x + 1) = x + s := by ring
  rw [hcomb] at hconv
  have hgx_eq : Real.log (Real.Gamma x) = Real.log (Real.Gamma (x + 1)) - Real.log x := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hgx.ne']
    ring
  rw [hgx_eq] at hconv
  have hlog : (1 - s) * Real.log x ≤
      Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma (x + s)) := by
    linarith
  rw [← Real.log_rpow hx, ← Real.log_div hgx1.ne' hgxs.ne'] at hlog
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx _) (div_pos hgx1 hgxs)).mp hlog

/-- Sharp upper **Gautschi inequality** on `s ∈ [0, 1]`: for `0 < x`,
`Γ(x + 1) / Γ(x + s) ≤ (x + s) ^ (1 - s)`. -/
theorem gamma_add_one_div_gamma_add_le_add_rpow {x s : ℝ} (hx : 0 < x)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + s) ^ (1 - s) := by
  have hxs : 0 < x + s := add_pos_of_pos_of_nonneg hx hs.1
  have hxs1 : 0 < x + s + 1 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hgxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos hxs
  have hgx1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hconv := Real.convexOn_log_Gamma.2 hxs hxs1 hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hcomb : s * (x + s) + (1 - s) * (x + s + 1) = x + 1 := by ring
  rw [hcomb] at hconv
  have hfeq : Real.log (Real.Gamma (x + s + 1)) =
      Real.log (x + s) + Real.log (Real.Gamma (x + s)) := by
    rw [Real.Gamma_add_one hxs.ne', Real.log_mul hxs.ne' hgxs.ne']
  rw [hfeq] at hconv
  have hlog : Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma (x + s)) ≤
      (1 - s) * Real.log (x + s) := by
    linarith
  rw [← Real.log_rpow hxs, ← Real.log_div hgx1.ne' hgxs.ne'] at hlog
  exact (Real.log_le_log_iff (div_pos hgx1 hgxs) (Real.rpow_pos_of_pos hxs _)).mp hlog

/-- Upper **Gautschi inequality** in standard `(x + 1) ^ (1 - s)` form on `s ∈ [0, 1]`. -/
theorem gamma_add_one_div_gamma_add_le_add_one_rpow {x s : ℝ} (hx : 0 < x)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) := by
  refine (gamma_add_one_div_gamma_add_le_add_rpow hx hs).trans ?_
  exact Real.rpow_le_rpow (add_nonneg hx.le hs.1) (by linarith [hs.2]) (sub_nonneg.mpr hs.2)

/-- Two-sided **Gautschi inequality** for `0 < x` and `s ∈ [0, 1]`. -/
theorem gautschi_inequality_Icc {x s : ℝ} (hx : 0 < x) (hs : s ∈ Icc (0 : ℝ) 1) :
    x ^ (1 - s) ≤ Real.Gamma (x + 1) / Real.Gamma (x + s) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) :=
  ⟨rpow_le_gamma_add_one_div_gamma_add hx hs, gamma_add_one_div_gamma_add_le_add_one_rpow hx hs⟩

/-- Two-sided **Gautschi inequality** for `0 < x` and `s ∈ (0, 1)`. -/
theorem gautschi_inequality {x s : ℝ} (hx : 0 < x) (hs : s ∈ Ioo (0 : ℝ) 1) :
    x ^ (1 - s) ≤ Real.Gamma (x + 1) / Real.Gamma (x + s) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + s) ≤ (x + 1) ^ (1 - s) :=
  gautschi_inequality_Icc hx (Ioo_subset_Icc_self hs)

/-- Gamma-function representation of `harmonicSchwarzConst n` for `1 ≤ n`:
`Kₙ = (2 / π^(1/2)) * (Γ(n/2 + 1) / Γ(n/2 + 1/2))`. -/
theorem harmonicSchwarzConst_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    harmonicSchwarzConst n =
      2 / Real.pi ^ ((1 : ℝ) / 2) *
        (Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2 + 1 / 2)) := by
  rw [harmonicSchwarzConst_def, TauCeti.volume_real_unitBall, TauCeti.volume_real_unitBall,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_sub hn, Nat.cast_one]
  have hsub : ((n : ℝ) - 1) / 2 + 1 = (n : ℝ) / 2 + 1 / 2 := by ring
  have hπ : Real.pi ^ ((n : ℝ) / 2) =
      Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have hg1 : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma ((n : ℝ) / 2 + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hπ1 : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hπ2 : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hsub, hπ]
  field_simp

/-- For every `1 ≤ n`, `1 ≤ harmonicSchwarzConst n`. -/
theorem one_le_harmonicSchwarzConst {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ harmonicSchwarzConst n := by
  rw [harmonicSchwarzConst_eq_gamma hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hg32 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.pi ^ ((1 : ℝ) / 2) := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    have hg1 : Real.Gamma ((1 : ℝ) / 2 + 1 / 2) = 1 := by norm_num
    rw [Nat.cast_one, hg32, hg1]
    field_simp [(Real.rpow_pos_of_pos Real.pi_pos ((1 : ℝ) / 2)).ne']
    rfl
  · have hx : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hg := rpow_le_gamma_add_one_div_gamma_add (s := 1 / 2)
      (show (0 : ℝ) < (n : ℝ) / 2 by linarith) ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ≤ ((n : ℝ) / 2) ^ (1 - (1 / 2 : ℝ)) :=
      Real.one_le_rpow hx (by norm_num)
    have hrec : (1 : ℝ) ≤ Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2 + 1 / 2) :=
      h1.trans hg
    have hπlt : Real.pi ^ ((1 : ℝ) / 2) < 2 := by
      rw [← Real.sqrt_eq_rpow]
      calc
        Real.sqrt Real.pi < Real.sqrt (2 ^ 2) :=
          Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have h2 : 1 ≤ 2 / Real.pi ^ ((1 : ℝ) / 2) :=
      (one_le_div (Real.rpow_pos_of_pos Real.pi_pos _)).mpr hπlt.le
    nlinarith

/-- For every `1 ≤ n`, `harmonicSchwarzConst n ≤ (n + 2) ^ (1 / 2)`. -/
theorem harmonicSchwarzConst_le_sqrt {n : ℕ} (hn : 1 ≤ n) :
    harmonicSchwarzConst n ≤ ((n : ℝ) + 2) ^ ((1 : ℝ) / 2) := by
  rw [harmonicSchwarzConst_eq_gamma hn]
  have hx : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hg := gamma_add_one_div_gamma_add_le_add_one_rpow hx
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  have hsub : (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 := by norm_num
  rw [hsub] at hg
  have hstep1 : 2 / Real.pi ^ ((1 : ℝ) / 2) *
      (Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2 + 1 / 2)) ≤
      2 / Real.pi ^ ((1 : ℝ) / 2) * ((n : ℝ) / 2 + 1) ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  refine hstep1.trans ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h2pi : 2 ≤ Real.pi := Real.two_le_pi
  have hdiv : 2 ^ 2 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  nlinarith

/-! ### Shared algebraic and periodic integral inequalities -/

private theorem mul_rpow_one_add_inv_sub_one_mul_add_one {x : ℝ} (hx : 0 < x) :
    let s := (1 + x⁻¹) ^ ((1 : ℝ) / 2)
    1 < s ∧ x * (s - 1) * (s + 1) = 1 := by
  intro s
  have hs_nonneg : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hs_sq : s ^ 2 = 1 + x⁻¹ := by
    dsimp [s]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine ⟨by nlinarith [inv_pos.mpr hx], ?_⟩
  calc
    x * (s - 1) * (s + 1) = x * (s ^ 2 - 1) := by ring
    _ = x * x⁻¹ := by rw [hs_sq]; ring
    _ = 1 := mul_inv_cancel₀ hx.ne'

/-- For `0 < K`, the parameter `γ = K * ((1 + K⁻¹) ^ (1 / 2) - 1) ^ 2` lies in `(0, 1)` and solves
`2 * γ * K / (1 - γ) ^ 2 = 1 / 2`. -/
theorem mul_sqrt_add_inv_sub_one_sq_mem_Ioo_and_eq {K : ℝ} (hK : 0 < K) :
    let γ := K * ((1 + K⁻¹) ^ ((1 : ℝ) / 2) - 1) ^ 2
    γ ∈ Ioo 0 1 ∧ 2 * γ * K / (1 - γ) ^ 2 = 1 / 2 := by
  intro γ
  set s : ℝ := (1 + K⁻¹) ^ ((1 : ℝ) / 2)
  obtain ⟨hs_gt, hKs⟩ := mul_rpow_one_add_inv_sub_one_mul_add_one hK
  have hs_pos : 0 < s + 1 := by linarith
  have hγ_eq : γ = (s - 1) / (s + 1) := by
    dsimp [γ]
    rw [eq_div_iff hs_pos.ne']
    calc
      K * (s - 1) ^ 2 * (s + 1) = (K * (s - 1) * (s + 1)) * (s - 1) := by ring
      _ = s - 1 := by rw [hKs, one_mul]
  refine ⟨by rw [hγ_eq, mem_Ioo]; exact ⟨div_pos (by linarith) hs_pos,
    (div_lt_one hs_pos).mpr (by linarith)⟩, ?_⟩
  have h1γ : 1 - γ = 2 / (s + 1) := by rw [hγ_eq]; field_simp [hs_pos.ne']; ring
  have hsub_ne : s - 1 ≠ 0 := by linarith
  have hK_eq : K = 1 / ((s - 1) * (s + 1)) := by
    rw [eq_div_iff (mul_ne_zero hsub_ne hs_pos.ne')]; linarith [hKs]
  rw [h1γ, hγ_eq, hK_eq]
  field_simp [hs_pos.ne', hsub_ne]

/-- For every `1 ≤ x`, `2 / (x * ((1 + x⁻¹) ^ (1 / 2) - 1) ^ 2) ≤ 13 * x`. -/
theorem two_div_mul_sqrt_add_inv_sub_one_sq_le {x : ℝ} (hx : 1 ≤ x) :
    2 / (x * ((1 + x⁻¹) ^ ((1 : ℝ) / 2) - 1) ^ 2) ≤ 13 * x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set s : ℝ := (1 + x⁻¹) ^ ((1 : ℝ) / 2)
  obtain ⟨hs_gt, hxs⟩ := mul_rpow_one_add_inv_sub_one_mul_add_one hx0
  have hs_sq : s ^ 2 = 1 + x⁻¹ := by
    dsimp [s]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have hs_le : s ≤ 3 / 2 := by nlinarith [inv_le_one_of_one_le₀ hx]
  have hs_add_pos : 0 < s + 1 := by linarith
  have hdenom : x * (s - 1) ^ 2 = 1 / (x * (s + 1) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hx0.ne' (pow_ne_zero 2 hs_add_pos.ne'))]
    calc
      x * (s - 1) ^ 2 * (x * (s + 1) ^ 2) = (x * (s - 1) * (s + 1)) ^ 2 := by ring
      _ = 1 := by rw [hxs]; norm_num
  change 2 / (x * (s - 1) ^ 2) ≤ 13 * x
  rw [hdenom, div_div_eq_mul_div, div_one]
  nlinarith

/-- Periodic shift invariance for `∫_{-π}^π |c + A * cos(θ - α)| dθ`. -/
private theorem integral_abs_add_cos_sub (A c α : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, |c + A * Real.cos (θ - α)| =
      ∫ θ in (-Real.pi)..Real.pi, |c + A * Real.cos θ| := by
  let g : ℝ → ℝ := fun θ ↦ |c + A * Real.cos θ|
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by simp [g, Real.cos_periodic θ]
  change (∫ θ in (-Real.pi)..Real.pi, g (θ - α)) = ∫ θ in (-Real.pi)..Real.pi, g θ
  rw [intervalIntegral.integral_comp_sub_right g α]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi - α) (-Real.pi)
  have h1 : -Real.pi - α + 2 * Real.pi = Real.pi - α := by ring
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [h1, h2] at hshift

/-- 1D periodic convexity inequality: for `|c| ≤ 1`,
`∫_{-π}^π |c * B + A * cos(θ - α)| dθ ≤ ∫_{-π}^π |B + A * cos θ| dθ`. -/
theorem integral_abs_mul_add_cos_le {A B c α : ℝ} (hc : |c| ≤ 1) :
    ∫ θ in (-Real.pi)..Real.pi, |c * B + A * Real.cos (θ - α)| ≤
      ∫ θ in (-Real.pi)..Real.pi, |B + A * Real.cos θ| := by
  rw [integral_abs_add_cos_sub A (c * B) α]
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have hw1 : 0 ≤ (1 + c) / 2 := by linarith
  have hw2 : 0 ≤ (1 - c) / 2 := by linarith
  have hnegB : ∫ θ in (-Real.pi)..Real.pi, |-B + A * Real.cos θ| =
      ∫ θ in (-Real.pi)..Real.pi, |B + A * Real.cos θ| := by
    rw [← integral_abs_add_cos_sub A (-B) Real.pi]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_sub_pi, ← abs_neg]
    ring_nf
  have hp : ∀ θ : ℝ, |c * B + A * Real.cos θ| ≤
      (1 + c) / 2 * |B + A * Real.cos θ| + (1 - c) / 2 * |-B + A * Real.cos θ| := by
    intro θ
    have hid : c * B + A * Real.cos θ =
        (1 + c) / 2 * (B + A * Real.cos θ) + (1 - c) / 2 * (-B + A * Real.cos θ) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
  have hint_lhs : IntervalIntegrable (fun θ ↦ |c * B + A * Real.cos θ|)
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint1 : IntervalIntegrable (fun θ ↦ |B + A * Real.cos θ|)
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun θ ↦ |-B + A * Real.cos θ|)
      volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs
    ((hint1.const_mul ((1 + c) / 2)).add (hint2.const_mul ((1 - c) / 2))) fun θ _ ↦ hp θ
  rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hnegB] at hmono
  linarith

end Papers.arxiv_2501_15315
