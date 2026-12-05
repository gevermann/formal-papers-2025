module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Geometry.Neuromanifold.Activation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperrectangles, Coordinate Restrictions, and Interval Bound Propagation

This module provides the hyperrectangle (`Box`) and interval bound propagation (IBP) foundations
for the formalization of Yizhak Yisrael Elboher, Omri Isac, Guy Katz, Tobias Ladner, and Haoze Wu,
*Abstraction-Based Proof Production in Formal Verification of Neural Networks* (`arXiv:2506.09455`),
Sections 2 and 4 (`eq:bounds-computation`, `prop:neuron-merging`, `eq:rednn`).

## Main definitions

* `Papers.arxiv_2506_09455.Box`: a nonempty axis-aligned hyperrectangle `[lower, upper]` in
  `ℝⁿ`, equipped with `SetLike` membership matching `Set.Icc lower upper`.
* `Papers.arxiv_2506_09455.restrictVec`: restriction of a vector `Fin n → ℝ` to a `Finset` of
  coordinates in strictly increasing (lexicographic) order via `Finset.orderEmbOfFin`.
* `Papers.arxiv_2506_09455.Box.add`: Minkowski sum of hyperrectangles.
* `Papers.arxiv_2506_09455.Box.restrict`: coordinate projection of a hyperrectangle to a subset
  of coordinates.
* `Papers.arxiv_2506_09455.Box.ibpMul` and `Box.ibpAffine`: interval bound propagation for
  matrix-vector multiplication and affine maps.
* `Papers.arxiv_2506_09455.Box.mapMonotone`: interval bound propagation through a monotone
  coordinatewise activation function.
* `Papers.arxiv_2506_09455.relu`: the scalar ReLU activation `t ↦ max 0 t`, bridged to
  `TauCeti.Neuromanifold.reluActivation`.

## Main results

* `Papers.arxiv_2506_09455.mulVec_split_bucket`: splits `W *ᵥ v` into kept (`Bᶜ`) and merged
  (`B`) coordinate submatrix products.
* `Papers.arxiv_2506_09455.Box.coe_add`: the carrier of `B₁.add B₂` equals the pointwise
  Minkowski sum `(B₁ : Set _) + (B₂ : Set _)`.
* `Papers.arxiv_2506_09455.Box.coe_restrict`: the carrier of `B.restrict S` equals the exact
  coordinate-projection image `restrictVec S '' (B : Set _)`.
* `Papers.arxiv_2506_09455.Box.mulVec_mem_ibpMul`,
  `Papers.arxiv_2506_09455.Box.exists_mem_mulVec_eq_ibpMul_lower`, and
  `Papers.arxiv_2506_09455.Box.exists_mem_mulVec_eq_ibpMul_upper`: soundness and coordinatewise
  tightness of affine IBP.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix
open scoped Pointwise

/-! ### Coordinatewise activations and ReLU -/

/-- Coordinatewise application of a scalar activation function `σ : ℝ → ℝ` to a vector in `ℝⁿ`. -/
def applyAct {n : ℕ} (σ : ℝ → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ σ (v i)

/-- Coordinate evaluation of `applyAct`. -/
theorem applyAct_apply {n : ℕ} (σ : ℝ → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    applyAct σ v i = σ (v i) := by rfl

/-- Applying the identity activation coordinatewise is the identity map. -/
@[simp]
theorem applyAct_id {n : ℕ} (v : Fin n → ℝ) : applyAct id v = v := by rfl

/-- The scalar ReLU activation function `t ↦ max 0 t`. -/
def relu (t : ℝ) : ℝ := max 0 t

/-- Evaluating `relu` at a real number `t`. -/
theorem relu_eq (t : ℝ) : relu t = max 0 t := by rfl

/-- `relu` is nonnegative. -/
theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t

/-- `relu` is monotone. -/
theorem relu_monotone : Monotone relu := fun _ _ h ↦ max_le_max_left 0 h

/-- `relu t = t` for `0 ≤ t`. -/
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht

/-- `relu t = 0` for `t ≤ 0`. -/
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht

/-- Coordinatewise `relu` agrees with `TauCeti.Neuromanifold.reluActivation`. -/
theorem applyAct_relu_eq_tauCeti {n : ℕ} (v : Fin n → ℝ) :
    applyAct relu v = TauCeti.Neuromanifold.reluActivation () v := by
  funext i
  rw [applyAct_apply, relu_eq, TauCeti.Neuromanifold.reluActivation_apply]

/-! ### Lexicographic coordinate restriction and matrix splitting -/

/-- Restrict a vector `v : Fin n → ℝ` to the coordinates in `S : Finset (Fin n)` in strictly
increasing (lexicographic) order. -/
def restrictVec {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ) : Fin S.card → ℝ :=
  fun j ↦ v (S.orderEmbOfFin rfl j)

/-- Coordinate evaluation of `restrictVec`. -/
theorem restrictVec_apply {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ) (j : Fin S.card) :
    restrictVec S v j = v (S.orderEmbOfFin rfl j) := by rfl

/-- `restrictVec` distributes over vector addition. -/
@[simp]
theorem restrictVec_add {n : ℕ} (S : Finset (Fin n)) (u v : Fin n → ℝ) :
    restrictVec S (u + v) = restrictVec S u + restrictVec S v := by rfl

/-- `restrictVec` preserves the zero vector. -/
@[simp]
theorem restrictVec_zero {n : ℕ} (S : Finset (Fin n)) :
    restrictVec S (0 : Fin n → ℝ) = 0 := by rfl

/-- `restrictVec` commutes with coordinatewise activations. -/
theorem restrictVec_applyAct {n : ℕ} (S : Finset (Fin n)) (σ : ℝ → ℝ) (v : Fin n → ℝ) :
    restrictVec S (applyAct σ v) = applyAct σ (restrictVec S v) := by rfl

/-- Select the rows of a matrix `W` indexed by `S` in strictly increasing order
(`W_{(S, ·)}` in `prop:neuron-merging`). -/
def restrictRows {m n : ℕ} (S : Finset (Fin m)) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin S.card) (Fin n) ℝ :=
  W.submatrix (S.orderEmbOfFin rfl) id

/-- Entry evaluation of `restrictRows`. -/
theorem restrictRows_apply {m n : ℕ} (S : Finset (Fin m)) (W : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin S.card) (j : Fin n) :
    restrictRows S W i j = W (S.orderEmbOfFin rfl i) j := by rfl

/-- Select the columns of a matrix `W` indexed by `S` in strictly increasing order
(`W_{(·, S)}` in `prop:neuron-merging`). -/
def restrictCols {m n : ℕ} (S : Finset (Fin n)) (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin S.card) ℝ :=
  W.submatrix id (S.orderEmbOfFin rfl)

/-- Entry evaluation of `restrictCols`. -/
theorem restrictCols_apply {m n : ℕ} (S : Finset (Fin n)) (W : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin S.card) :
    restrictCols S W i j = W i (S.orderEmbOfFin rfl j) := by rfl

/-- Row restriction commutes with matrix-vector multiplication. -/
theorem restrictVec_mulVec {m n : ℕ} (S : Finset (Fin m)) (W : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    restrictVec S (W *ᵥ v) = restrictRows S W *ᵥ v := by
  funext i
  simp only [restrictVec_apply, restrictRows_apply, mulVec, dotProduct]

/-- Helper lemma: summing over `Fin S.card` via `S.orderEmbOfFin rfl` equals summing over `S`. -/
private theorem sum_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ j : Fin S.card, f (S.orderEmbOfFin rfl j) = ∑ j ∈ S, f j := by
  refine Finset.sum_bij (fun j _ ↦ S.orderEmbOfFin rfl j)
    (fun j _ ↦ Finset.orderEmbOfFin_mem S rfl j)
    (fun j₁ _ j₂ _ h ↦ (S.orderEmbOfFin rfl).injective h) ?_ (fun _ _ ↦ rfl)
  intro x hx
  have hrange : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  rcases hrange with ⟨j, rfl⟩
  exact ⟨j, Finset.mem_univ j, rfl⟩

/-- Splitting a matrix-vector product `W *ᵥ v` along a merge bucket `B` and its complement `Bᶜ`:
`W *ᵥ v = W_{(·, Bᶜ)} *ᵥ v_{Bᶜ} + W_{(·, B)} *ᵥ v_B`. -/
theorem mulVec_split_bucket {m n : ℕ} (B : Finset (Fin n)) (W : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    W *ᵥ v =
      restrictCols Bᶜ W *ᵥ restrictVec Bᶜ v + restrictCols B W *ᵥ restrictVec B v := by
  funext i
  simp only [Pi.add_apply, mulVec, dotProduct, restrictCols_apply, restrictVec_apply]
  rw [sum_orderEmbOfFin Bᶜ (fun j ↦ W i j * v j),
    sum_orderEmbOfFin B (fun j ↦ W i j * v j)]
  exact (Finset.sum_compl_add_sum B (fun j ↦ W i j * v j)).symm

/-! ### Nonempty hyperrectangles (`Box`) -/

/-- A nonempty axis-aligned hyperrectangle `[lower, upper] ⊆ ℝⁿ`. -/
@[ext]
structure Box (n : ℕ) where
  /-- Coordinatewise lower bounds. -/
  lower : Fin n → ℝ
  /-- Coordinatewise upper bounds. -/
  upper : Fin n → ℝ
  /-- Nonemptiness invariant: `lower ≤ upper` coordinatewise. -/
  lower_le : lower ≤ upper

namespace Box

instance (n : ℕ) : SetLike (Box n) (Fin n → ℝ) where
  coe B := Set.Icc B.lower B.upper
  coe_injective B₁ B₂ h := by
    have h' : Set.Icc B₁.lower B₁.upper = Set.Icc B₂.lower B₂.upper := h
    have h₁ : B₁.lower = B₂.lower := by
      have h1 : B₁.lower ∈ Set.Icc B₂.lower B₂.upper := h' ▸ ⟨le_rfl, B₁.lower_le⟩
      have h2 : B₂.lower ∈ Set.Icc B₁.lower B₁.upper := h'.symm ▸ ⟨le_rfl, B₂.lower_le⟩
      exact le_antisymm h2.1 h1.1
    have h₂ : B₁.upper = B₂.upper := by
      have h1 : B₁.upper ∈ Set.Icc B₂.lower B₂.upper := h' ▸ ⟨B₁.lower_le, le_rfl⟩
      have h2 : B₂.upper ∈ Set.Icc B₁.lower B₁.upper := h'.symm ▸ ⟨B₂.lower_le, le_rfl⟩
      exact le_antisymm h1.2 h2.2
    exact Box.ext h₁ h₂

/-- Membership in a `Box` is equivalent to coordinatewise `lower ≤ x ∧ x ≤ upper`. -/
theorem mem_iff {n : ℕ} {B : Box n} {x : Fin n → ℝ} :
    x ∈ B ↔ B.lower ≤ x ∧ x ≤ B.upper := Iff.rfl

/-- Coordinatewise characterization of membership in a `Box`. -/
theorem mem_iff_forall {n : ℕ} {B : Box n} {x : Fin n → ℝ} :
    x ∈ B ↔ ∀ i : Fin n, B.lower i ≤ x i ∧ x i ≤ B.upper i := by
  simp only [mem_iff, Pi.le_def, forall_and]

/-- The lower corner belongs to the box. -/
theorem lower_mem {n : ℕ} (B : Box n) : B.lower ∈ B := ⟨le_rfl, B.lower_le⟩

/-- The upper corner belongs to the box. -/
theorem upper_mem {n : ℕ} (B : Box n) : B.upper ∈ B := ⟨B.lower_le, le_rfl⟩

/-- Every `Box` is nonempty as a set. -/
theorem nonempty {n : ℕ} (B : Box n) : (B : Set (Fin n → ℝ)).Nonempty := ⟨B.lower, B.lower_mem⟩

/-- The singleton box `{v} = [v, v]`. -/
def singleton {n : ℕ} (v : Fin n → ℝ) : Box n where
  lower := v
  upper := v
  lower_le := le_rfl

/-- Lower bound of `Box.singleton`. -/
@[simp]
theorem singleton_lower {n : ℕ} (v : Fin n → ℝ) : (singleton v).lower = v := by rfl

/-- Upper bound of `Box.singleton`. -/
@[simp]
theorem singleton_upper {n : ℕ} (v : Fin n → ℝ) : (singleton v).upper = v := by rfl

/-- The carrier of `Box.singleton v` is `{v}`. -/
@[simp]
theorem coe_singleton {n : ℕ} (v : Fin n → ℝ) :
    (singleton v : Set (Fin n → ℝ)) = {v} := by
  ext x
  simp only [SetLike.mem_coe, mem_iff, singleton_lower, singleton_upper, Set.mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- The zero singleton box `[0, 0] = {0}`. -/
def zero (n : ℕ) : Box n where
  lower := 0
  upper := 0
  lower_le := le_rfl

/-- Lower bound of `Box.zero`. -/
@[simp]
theorem zero_lower (n : ℕ) : (zero n).lower = 0 := by rfl

/-- Upper bound of `Box.zero`. -/
@[simp]
theorem zero_upper (n : ℕ) : (zero n).upper = 0 := by rfl

/-- The carrier of `Box.zero n` is `{0}`. -/
@[simp]
theorem coe_zero (n : ℕ) : (zero n : Set (Fin n → ℝ)) = {0} :=
  coe_singleton (0 : Fin n → ℝ)

instance (n : ℕ) : Inhabited (Box n) := ⟨zero n⟩

/-- Minkowski sum of two hyperrectangles: `[l₁, u₁] ⊕ [l₂, u₂] = [l₁ + l₂, u₁ + u₂]`. -/
def add {n : ℕ} (B₁ B₂ : Box n) : Box n where
  lower := B₁.lower + B₂.lower
  upper := B₁.upper + B₂.upper
  lower_le i := add_le_add (B₁.lower_le i) (B₂.lower_le i)

/-- Lower bound of `Box.add`. -/
@[simp]
theorem add_lower {n : ℕ} (B₁ B₂ : Box n) : (B₁.add B₂).lower = B₁.lower + B₂.lower := by rfl

/-- Upper bound of `Box.add`. -/
@[simp]
theorem add_upper {n : ℕ} (B₁ B₂ : Box n) : (B₁.add B₂).upper = B₁.upper + B₂.upper := by rfl

/-- Adding the zero box on the left is the identity. -/
@[simp]
theorem zero_add {n : ℕ} (B : Box n) : (zero n).add B = B := by
  ext i <;> simp

/-- Adding the zero box on the right is the identity. -/
@[simp]
theorem add_zero {n : ℕ} (B : Box n) : B.add (zero n) = B := by
  ext i <;> simp

/-- The carrier of `B₁.add B₂` equals the pointwise Minkowski sum `(B₁ : Set _) + (B₂ : Set _)`. -/
theorem coe_add {n : ℕ} (B₁ B₂ : Box n) :
    (B₁.add B₂ : Set (Fin n → ℝ)) = (B₁ : Set (Fin n → ℝ)) + (B₂ : Set (Fin n → ℝ)) := by
  ext z
  simp only [SetLike.mem_coe, mem_iff, add_lower, add_upper, Set.mem_add]
  constructor
  · intro ⟨hlo, hhi⟩
    let x : Fin n → ℝ := fun i ↦ min (B₁.upper i) (max (B₁.lower i) (z i - B₂.lower i))
    refine ⟨x, ?_, z - x, ?_, by simp⟩
    · constructor
      · intro i
        exact le_min (B₁.lower_le i) (le_max_left _ _)
      · intro i
        exact min_le_left _ _
    · constructor
      · intro i
        have h1 : B₁.lower i + B₂.lower i ≤ z i := hlo i
        have h2 : x i ≤ max (B₁.lower i) (z i - B₂.lower i) := min_le_right _ _
        have h3 : max (B₁.lower i) (z i - B₂.lower i) = z i - B₂.lower i :=
          max_eq_right (by linarith)
        simp only [Pi.sub_apply]
        linarith
      · intro i
        have h1 : z i ≤ B₁.upper i + B₂.upper i := hhi i
        have h2 : B₂.lower i ≤ B₂.upper i := B₂.lower_le i
        simp only [Pi.sub_apply]
        by_cases hc : B₁.upper i ≤ max (B₁.lower i) (z i - B₂.lower i)
        · have hx : x i = B₁.upper i := min_eq_left hc
          linarith
        · have hx : x i = max (B₁.lower i) (z i - B₂.lower i) := min_eq_right (le_of_not_ge hc)
          have h3 : z i - B₂.lower i ≤ max (B₁.lower i) (z i - B₂.lower i) := le_max_right _ _
          linarith
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨fun i ↦ add_le_add (hx.1 i) (hy.1 i), fun i ↦ add_le_add (hx.2 i) (hy.2 i)⟩

/-- Coordinate projection of a hyperrectangle to a subset of coordinates `S`. -/
def restrict {n : ℕ} (S : Finset (Fin n)) (B : Box n) : Box S.card where
  lower := restrictVec S B.lower
  upper := restrictVec S B.upper
  lower_le j := B.lower_le (S.orderEmbOfFin rfl j)

/-- Lower bound of `Box.restrict`. -/
@[simp]
theorem restrict_lower {n : ℕ} (S : Finset (Fin n)) (B : Box n) :
    (B.restrict S).lower = restrictVec S B.lower := by rfl

/-- Upper bound of `Box.restrict`. -/
@[simp]
theorem restrict_upper {n : ℕ} (S : Finset (Fin n)) (B : Box n) :
    (B.restrict S).upper = restrictVec S B.upper := by rfl

/-- The carrier of `B.restrict S` equals the exact projection image `restrictVec S '' B`. -/
theorem coe_restrict {n : ℕ} (S : Finset (Fin n)) (B : Box n) :
    (B.restrict S : Set (Fin S.card → ℝ)) = restrictVec S '' (B : Set (Fin n → ℝ)) := by
  ext w
  simp only [SetLike.mem_coe, mem_iff, restrict_lower, restrict_upper, Set.mem_image]
  constructor
  · intro ⟨hlo, hhi⟩
    classical
    let emb := S.orderEmbOfFin rfl
    refine ⟨fun i ↦ if h : ∃ j : Fin S.card, emb j = i then w h.choose else B.lower i, ?_, ?_⟩
    · constructor
      · intro i
        dsimp only
        split_ifs with h
        · have h1 := hlo h.choose
          rw [restrictVec_apply, h.choose_spec] at h1
          exact h1
        · exact le_rfl
      · intro i
        dsimp only
        split_ifs with h
        · have h1 := hhi h.choose
          rw [restrictVec_apply, h.choose_spec] at h1
          exact h1
        · exact B.lower_le i
    · funext j
      rw [restrictVec_apply]
      split_ifs with h
      · have hj : h.choose = j := emb.injective h.choose_spec
        rw [hj]
      · exact False.elim (h ⟨j, rfl⟩)
  · rintro ⟨v, ⟨hvlo, hvhi⟩, rfl⟩
    exact ⟨fun j ↦ hvlo (S.orderEmbOfFin rfl j), fun j ↦ hvhi (S.orderEmbOfFin rfl j)⟩

/-- Helper inequality: positive/negative weight decomposition bounds a single product `w * x`. -/
private theorem mul_le_ibp_term {w l x u : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    max w 0 * l + min w 0 * u ≤ w * x ∧ w * x ≤ max w 0 * u + min w 0 * l := by
  by_cases hw : 0 ≤ w
  · rw [max_eq_left hw, min_eq_right hw]
    constructor <;> nlinarith
  · push Not at hw
    have hw' : w ≤ 0 := le_of_lt hw
    rw [max_eq_right hw', min_eq_left hw']
    constructor <;> nlinarith

/-- Interval bound propagation (IBP) for matrix-vector multiplication `W *ᵥ B`. -/
def ibpMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Box n) : Box m where
  lower i := ∑ j : Fin n, (max (W i j) 0 * B.lower j + min (W i j) 0 * B.upper j)
  upper i := ∑ j : Fin n, (max (W i j) 0 * B.upper j + min (W i j) 0 * B.lower j)
  lower_le i := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := mul_le_ibp_term (w := W i j) (le_rfl : B.lower j ≤ B.lower j) (B.lower_le j)
    exact le_trans h.1 h.2

/-- Lower bound of `Box.ibpMul`. -/
@[simp]
theorem ibpMul_lower {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Box n) (i : Fin m) :
    (B.ibpMul W).lower i =
      ∑ j : Fin n, (max (W i j) 0 * B.lower j + min (W i j) 0 * B.upper j) := by rfl

/-- Upper bound of `Box.ibpMul`. -/
@[simp]
theorem ibpMul_upper {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Box n) (i : Fin m) :
    (B.ibpMul W).upper i =
      ∑ j : Fin n, (max (W i j) 0 * B.upper j + min (W i j) 0 * B.lower j) := by rfl

/-- Soundness of affine matrix IBP: if `v ∈ B`, then `W *ᵥ v ∈ B.ibpMul W`. -/
theorem mulVec_mem_ibpMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) {B : Box n}
    {v : Fin n → ℝ} (hv : v ∈ B) :
    W *ᵥ v ∈ B.ibpMul W := by
  rw [mem_iff]
  constructor
  · intro i
    simp only [ibpMul_lower, mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ (mul_le_ibp_term (hv.1 j) (hv.2 j)).1
  · intro i
    simp only [ibpMul_upper, mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ (mul_le_ibp_term (hv.1 j) (hv.2 j)).2

/-- Set-level soundness of matrix IBP: `(W *ᵥ ·) '' B ⊆ B.ibpMul W`. -/
theorem image_mulVec_subset_ibpMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Box n) :
    (fun v ↦ W *ᵥ v) '' (B : Set (Fin n → ℝ)) ⊆ (B.ibpMul W : Set (Fin m → ℝ)) := by
  rintro _ ⟨v, hv, rfl⟩
  exact mulVec_mem_ibpMul W hv

/-- Coordinatewise tightness of `ibpMul` lower bound: for each row `i`, there is a corner
`v ∈ B` attaining `(W *ᵥ v) i = (B.ibpMul W).lower i`. -/
theorem exists_mem_mulVec_eq_ibpMul_lower {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Box n) (i : Fin m) :
    ∃ v ∈ B, (W *ᵥ v) i = (B.ibpMul W).lower i := by
  classical
  refine ⟨fun j ↦ if 0 ≤ W i j then B.lower j else B.upper j, ?_, ?_⟩
  · constructor <;> intro j <;> dsimp only <;> split_ifs
    · exact le_rfl
    · exact B.lower_le j
    · exact B.lower_le j
    · exact le_rfl
  · simp only [mulVec, dotProduct, ibpMul_lower]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hw
    · rw [max_eq_left hw, min_eq_right hw]
      ring
    · push Not at hw
      have hw' : W i j ≤ 0 := le_of_lt hw
      rw [max_eq_right hw', min_eq_left hw']
      ring

/-- Coordinatewise tightness of `ibpMul` upper bound: for each row `i`, there is a corner
`v ∈ B` attaining `(W *ᵥ v) i = (B.ibpMul W).upper i`. -/
theorem exists_mem_mulVec_eq_ibpMul_upper {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Box n) (i : Fin m) :
    ∃ v ∈ B, (W *ᵥ v) i = (B.ibpMul W).upper i := by
  classical
  refine ⟨fun j ↦ if 0 ≤ W i j then B.upper j else B.lower j, ?_, ?_⟩
  · constructor <;> intro j <;> dsimp only <;> split_ifs
    · exact B.lower_le j
    · exact le_rfl
    · exact le_rfl
    · exact B.lower_le j
  · simp only [mulVec, dotProduct, ibpMul_upper]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hw
    · rw [max_eq_left hw, min_eq_right hw]
      ring
    · push Not at hw
      have hw' : W i j ≤ 0 := le_of_lt hw
      rw [max_eq_right hw', min_eq_left hw']
      ring

/-- Interval bound propagation for an affine transformation `v ↦ W *ᵥ v + b`. -/
def ibpAffine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Box n) : Box m :=
  (B.ibpMul W).add (singleton b)

/-- Lower bound of `Box.ibpAffine`. -/
@[simp]
theorem ibpAffine_lower {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Box n) :
    (B.ibpAffine W b).lower = (B.ibpMul W).lower + b := by rfl

/-- Upper bound of `Box.ibpAffine`. -/
@[simp]
theorem ibpAffine_upper {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Box n) :
    (B.ibpAffine W b).upper = (B.ibpMul W).upper + b := by rfl

/-- Soundness of affine IBP: if `v ∈ B`, then `W *ᵥ v + b ∈ B.ibpAffine W b`. -/
theorem affine_mem_ibpAffine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {B : Box n} {v : Fin n → ℝ} (hv : v ∈ B) :
    W *ᵥ v + b ∈ B.ibpAffine W b := by
  have hmem : W *ᵥ v + b ∈
      (B.ibpMul W : Set (Fin m → ℝ)) + (singleton b : Set (Fin m → ℝ)) :=
    Set.add_mem_add (mulVec_mem_ibpMul W hv) (⟨le_rfl, le_rfl⟩ : b ∈ singleton b)
  rw [← coe_add] at hmem
  exact hmem

/-- Monotonicity of `ibpMul` with respect to box inclusion. -/
theorem ibpMul_subset_ibpMul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) {B₁ B₂ : Box n}
    (h : (B₁ : Set (Fin n → ℝ)) ⊆ (B₂ : Set (Fin n → ℝ))) :
    (B₁.ibpMul W : Set (Fin m → ℝ)) ⊆ (B₂.ibpMul W : Set (Fin m → ℝ)) := by
  have hlo : B₂.lower ≤ B₁.lower := (h B₁.lower_mem).1
  have hhi : B₁.upper ≤ B₂.upper := (h B₁.upper_mem).2
  intro y hy
  constructor
  · intro i
    refine le_trans ?_ (hy.1 i)
    simp only [ibpMul_lower]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : max (W i j) 0 * B₂.lower j ≤ max (W i j) 0 * B₁.lower j :=
      mul_le_mul_of_nonneg_left (hlo j) (le_max_right _ _)
    have h2 : min (W i j) 0 * B₂.upper j ≤ min (W i j) 0 * B₁.upper j :=
      mul_le_mul_of_nonpos_left (hhi j) (min_le_right _ _)
    linarith
  · intro i
    refine le_trans (hy.2 i) ?_
    simp only [ibpMul_upper]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : max (W i j) 0 * B₁.upper j ≤ max (W i j) 0 * B₂.upper j :=
      mul_le_mul_of_nonneg_left (hhi j) (le_max_right _ _)
    have h2 : min (W i j) 0 * B₁.lower j ≤ min (W i j) 0 * B₂.lower j :=
      mul_le_mul_of_nonpos_left (hlo j) (min_le_right _ _)
    linarith

/-- Interval bound propagation through a monotone coordinatewise activation `σ : ℝ → ℝ`. -/
def mapMonotone {n : ℕ} (σ : ℝ → ℝ) (hσ : Monotone σ) (B : Box n) : Box n where
  lower := applyAct σ B.lower
  upper := applyAct σ B.upper
  lower_le i := hσ (B.lower_le i)

/-- Lower bound of `Box.mapMonotone`. -/
@[simp]
theorem mapMonotone_lower {n : ℕ} (σ : ℝ → ℝ) (hσ : Monotone σ) (B : Box n) :
    (B.mapMonotone σ hσ).lower = applyAct σ B.lower := by rfl

/-- Upper bound of `Box.mapMonotone`. -/
@[simp]
theorem mapMonotone_upper {n : ℕ} (σ : ℝ → ℝ) (hσ : Monotone σ) (B : Box n) :
    (B.mapMonotone σ hσ).upper = applyAct σ B.upper := by rfl

/-- Soundness of monotone activation IBP: if `v ∈ B`, then `applyAct σ v ∈ B.mapMonotone σ hσ`. -/
theorem applyAct_mem_mapMonotone {n : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ) {B : Box n}
    {v : Fin n → ℝ} (hv : v ∈ B) :
    applyAct σ v ∈ B.mapMonotone σ hσ :=
  ⟨fun i ↦ hσ (hv.1 i), fun i ↦ hσ (hv.2 i)⟩

/-- Set-level soundness of monotone activation IBP. -/
theorem image_applyAct_subset_mapMonotone {n : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ) (B : Box n) :
    applyAct σ '' (B : Set (Fin n → ℝ)) ⊆ (B.mapMonotone σ hσ : Set (Fin n → ℝ)) := by
  rintro _ ⟨v, hv, rfl⟩
  exact applyAct_mem_mapMonotone hσ hv

end Box

end Papers.arxiv_2506_09455
