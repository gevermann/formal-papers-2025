module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Dieter Richter, "More about solutions
   of quadratic equations", arXiv:2506.20429 (v1), https://arxiv.org/abs/2506.20429v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular Accompanying Variables for Quadratic Equations

Formalization of the real quadratic baseline and the method of circular accompanying variables on
$\mathbb{R}^2$ from Wolf-Dieter Richter, *More about solutions of quadratic equations*
(`arXiv:2506.20429v1`).

## Main declarations

- `Vec2`, `vec2`, `unitVec`, `imagVec`, `eq_coord_smul_unitVec_add_imagVec`: planar Euclidean
  vector space $\mathbb{R}^2$ with canonical orthonormal basis $(1, 0)^T$ and $(0, 1)^T$.
- `realQuadratic`, `realRootPos`, `realRootNeg`, `realQuadratic_pos_of_discrim_neg`,
  `realQuadratic_eq_zero_iff`, `realQuadratic_pos_outside_roots`,
  `realQuadratic_neg_between_roots`: real quadratic polynomial $x^2 + p x + q$, its roots when
  $p^2 / 4 - q \ge 0$, and its sign behavior.
- `circularMul`, `circularSq`, `euclidCircle`, `euclidCircle_eq_sphere`,
  `circularMul_mem_euclidCircle`, `circularMul_mem_euclidCircle_one`: circular vector
  multiplication $\circledast$ on $\mathbb{R}^2$, algebraic laws, and invariance of Euclidean
  circles.
- `circularQuadratic`, `circularRootPos`, `circularRootNeg`,
  `circularQuadratic_eq_zero_iff_of_discrim_neg`,
  `circularQuadratic_eq_zero_iff_of_discrim_nonneg`, `circularQuadratic_polar_iff`,
  `circularQuadratic_mem_euclidCircle`: solution theory and polar representation for the circular
  quadratic equation $z^{\circledast 2} \oplus p \cdot z \oplus q \cdot \mathbf{1} = \mathfrak{o}$.

## Source correspondence

- Real quadratic baseline (`pos1`, `01`, `nonneg`, `Lsg1`): `realQuadratic`, `realRootPos`,
  `realRootNeg`, `realQuadratic_pos_of_discrim_neg`, `realQuadratic_ne_zero_of_discrim_neg`,
  `realQuadratic_eq_zero_iff`, `realQuadratic_pos_outside_roots`,
  `realQuadratic_neg_between_roots`.
- Circular multiplication and Euclidean circles (`Mult1`, `Quad1`, `I1`, `I`): `circularMul`,
  `circularSq`, `unitVec`, `imagVec`, `imagVec_circularSq`, `circularMul_imagVec`,
  `euclidCircle`, `circularMul_mem_euclidCircle`, `circularMul_mem_euclidCircle_one`.
- Circular quadratic equation and polar representation (`02`, `Th1`, `Lsg2`, `Lsg3`, `A`, `B`,
  `Th2`, `Los`): `circularQuadratic`, `circularQuadratic_eq_zero_iff_system`,
  `circularRootPos`, `circularRootNeg`, `circularQuadratic_eq_zero_iff_of_discrim_neg`,
  `circularQuadratic_eq_zero_iff_of_discrim_nonneg`, `circularQuadratic_polar_iff`,
  `circularQuadratic_mem_euclidCircle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20429

section PlanarVectorSpace

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar vector $(x, y)^T \in \mathbb{R}^2$ from Cartesian coordinates. -/
def vec2 (x y : ℝ) : Vec2 := !₂[x, y]

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

/-- Coordinate extensionality on `Vec2`. -/
@[scoped ext]
theorem vec2_ext {z₁ z₂ : Vec2} (h0 : z₁ 0 = z₂ 0) (h1 : z₁ 1 = z₂ 1) : z₁ = z₂ :=
  PiLp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- Injectivity of `vec2` in both coordinates. -/
theorem vec2_injective {x₁ y₁ x₂ y₂ : ℝ} (h : vec2 x₁ y₁ = vec2 x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congrArg (fun z ↦ z 0) h, by simpa using congrArg (fun z ↦ z 1) h⟩

/-- Equivalence between equality of `vec2` constructors and coordinatewise equality. -/
@[simp, grind =]
theorem vec2_inj {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨vec2_injective, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- Componentwise addition of planar vectors constructed via `vec2`. -/
@[simp, grind =]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by ext <;> simp

/-- Scalar multiplication of a planar vector constructed via `vec2`. -/
@[simp, grind =]
theorem smul_vec2 (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by ext <;> simp

/-- Componentwise subtraction of planar vectors constructed via `vec2`. -/
@[simp, grind =]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext <;> simp

/-- Componentwise negation of a planar vector constructed via `vec2`. -/
@[simp, grind =]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by ext <;> simp

/-- Identification of `vec2 0 0` with the zero vector in `Vec2`. -/
@[simp]
theorem vec2_zero_zero : vec2 0 0 = 0 := by ext <;> rfl

/-- First standard basis vector $(1, 0)^T \in \mathbb{R}^2$. -/
def unitVec : Vec2 := vec2 1 0

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def : unitVec = vec2 1 0 := rfl

/-- First coordinate of `unitVec`. -/
@[simp, grind =]
theorem unitVec_zero : unitVec 0 = 1 := rfl

/-- Second coordinate of `unitVec`. -/
@[simp, grind =]
theorem unitVec_one : unitVec 1 = 0 := rfl

/-- Second standard basis vector $(0, 1)^T \in \mathbb{R}^2$. -/
def imagVec : Vec2 := vec2 0 1

/-- Definitional unfolding of `imagVec`. -/
theorem imagVec_def : imagVec = vec2 0 1 := rfl

/-- First coordinate of `imagVec`. -/
@[simp, grind =]
theorem imagVec_zero : imagVec 0 = 0 := rfl

/-- Second coordinate of `imagVec`. -/
@[simp, grind =]
theorem imagVec_one : imagVec 1 = 1 := rfl

/-- Canonical basis decomposition $z = z_0 \mathbf{1} + z_1 I\!I$ in $\mathbb{R}^2$. -/
theorem eq_coord_smul_unitVec_add_imagVec (z : Vec2) :
    z = (z 0) • unitVec + (z 1) • imagVec := by ext <;> simp

/-- The first standard basis vector `unitVec` has Euclidean norm $1$. -/
@[simp]
theorem norm_unitVec : ‖unitVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

/-- The second standard basis vector `imagVec` has Euclidean norm $1$. -/
@[simp]
theorem norm_imagVec : ‖imagVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp

/-- The standard basis vectors `unitVec` and `imagVec` are orthogonal. -/
@[simp]
theorem inner_unitVec_imagVec : inner ℝ unitVec imagVec = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

end PlanarVectorSpace

section RealQuadratic

/-- Monic real quadratic polynomial $f(x) = x^2 + p x + q$. -/
def realQuadratic (p q x : ℝ) : ℝ := x ^ 2 + p * x + q

/-- Definitional unfolding of `realQuadratic`. -/
theorem realQuadratic_def (p q x : ℝ) : realQuadratic p q x = x ^ 2 + p * x + q := rfl

/-- Completing-the-square identity $x^2 + p x + q = (x + p / 2)^2 + (q - p^2 / 4)$. -/
theorem realQuadratic_eq_add_sq (p q x : ℝ) :
    realQuadratic p q x = (x + p / 2) ^ 2 + (q - p ^ 2 / 4) := by
  rw [realQuadratic_def]; ring

/-- Larger real root $-p / 2 + \sqrt{p^2 / 4 - q}$ when $p^2 / 4 - q \ge 0$. -/
noncomputable def realRootPos (p q : ℝ) : ℝ := -p / 2 + Real.sqrt (p ^ 2 / 4 - q)

/-- Definitional unfolding of `realRootPos`. -/
theorem realRootPos_def (p q : ℝ) :
    realRootPos p q = -p / 2 + Real.sqrt (p ^ 2 / 4 - q) := rfl

/-- Smaller real root $-p / 2 - \sqrt{p^2 / 4 - q}$ when $p^2 / 4 - q \ge 0$. -/
noncomputable def realRootNeg (p q : ℝ) : ℝ := -p / 2 - Real.sqrt (p ^ 2 / 4 - q)

/-- Definitional unfolding of `realRootNeg`. -/
theorem realRootNeg_def (p q : ℝ) :
    realRootNeg p q = -p / 2 - Real.sqrt (p ^ 2 / 4 - q) := rfl

/-- Vieta sum identity for `realRootPos` and `realRootNeg`. -/
theorem realRootPos_add_realRootNeg (p q : ℝ) :
    realRootPos p q + realRootNeg p q = -p := by
  rw [realRootPos_def, realRootNeg_def]; ring

/-- Vieta product identity for `realRootPos` and `realRootNeg` under $p^2 / 4 - q \ge 0$. -/
theorem realRootPos_mul_realRootNeg {p q : ℝ} (h : p ^ 2 / 4 - q ≥ 0) :
    realRootPos p q * realRootNeg p q = q := by
  rw [realRootPos_def, realRootNeg_def]
  have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 = p ^ 2 / 4 - q := Real.sq_sqrt h
  linear_combination -hsq

/-- Ordering `realRootNeg p q ≤ realRootPos p q` for the two real roots. -/
theorem realRootNeg_le_realRootPos (p q : ℝ) : realRootNeg p q ≤ realRootPos p q := by
  rw [realRootNeg_def, realRootPos_def]
  linarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]

/-- Linear factorization of `realQuadratic` over its real roots when $p^2 / 4 - q \ge 0$. -/
theorem realQuadratic_eq_mul_roots {p q : ℝ} (h : p ^ 2 / 4 - q ≥ 0) (x : ℝ) :
    realQuadratic p q x = (x - realRootPos p q) * (x - realRootNeg p q) := by
  rw [realQuadratic_def, realRootPos_def, realRootNeg_def]
  have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 = p ^ 2 / 4 - q := Real.sq_sqrt h
  linear_combination hsq

/-- Strict positivity of $x^2 + p x + q$ for all $x \in \mathbb{R}$ when $q - p^2 / 4 > 0$. -/
theorem realQuadratic_pos_of_discrim_neg {p q : ℝ} (h : q - p ^ 2 / 4 > 0) :
    ∀ x : ℝ, 0 < realQuadratic p q x := by
  intro x
  rw [realQuadratic_eq_add_sq]
  linarith [sq_nonneg (x + p / 2)]

/-- Nonvanishing of $x^2 + p x + q$ on $\mathbb{R}$ when $q - p^2 / 4 > 0$. -/
theorem realQuadratic_ne_zero_of_discrim_neg {p q : ℝ} (h : q - p ^ 2 / 4 > 0) :
    ∀ x : ℝ, realQuadratic p q x ≠ 0 :=
  fun x ↦ (realQuadratic_pos_of_discrim_neg h x).ne'

/-- Characterization of real zeros of $x^2 + p x + q$ when $p^2 / 4 - q \ge 0$. -/
theorem realQuadratic_eq_zero_iff {p q : ℝ} (h : p ^ 2 / 4 - q ≥ 0) (x : ℝ) :
    realQuadratic p q x = 0 ↔ x = realRootPos p q ∨ x = realRootNeg p q := by
  rw [realQuadratic_eq_mul_roots h x, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Strict positivity of $x^2 + p x + q$ outside the closed interval between its real roots. -/
theorem realQuadratic_pos_outside_roots {p q : ℝ} (h : p ^ 2 / 4 - q ≥ 0) {x : ℝ}
    (hx : x < realRootNeg p q ∨ realRootPos p q < x) : 0 < realQuadratic p q x := by
  rw [realQuadratic_eq_mul_roots h x]
  have hle : realRootNeg p q ≤ realRootPos p q := realRootNeg_le_realRootPos p q
  rcases hx with hx | hx
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

/-- Strict negativity of $x^2 + p x + q$ strictly between its real roots. -/
theorem realQuadratic_neg_between_roots {p q : ℝ} (h : p ^ 2 / 4 - q ≥ 0) {x : ℝ}
    (hx₁ : realRootNeg p q < x) (hx₂ : x < realRootPos p q) : realQuadratic p q x < 0 := by
  rw [realQuadratic_eq_mul_roots h x]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

end RealQuadratic

section CircularMultiplication

/-- Circular vector-valued multiplication $\circledast$ on $\mathbb{R}^2$. -/
def circularMul (z₁ z₂ : Vec2) : Vec2 :=
  vec2 (z₁ 0 * z₂ 0 - z₁ 1 * z₂ 1) (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0)

/-- Definitional unfolding of `circularMul`. -/
theorem circularMul_def (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ = vec2 (z₁ 0 * z₂ 0 - z₁ 1 * z₂ 1) (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) :=
  rfl

/-- First coordinate of the circular product `circularMul z₁ z₂`. -/
@[simp, grind =]
theorem circularMul_apply_zero (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ 0 = z₁ 0 * z₂ 0 - z₁ 1 * z₂ 1 :=
  rfl

/-- Second coordinate of the circular product `circularMul z₁ z₂`. -/
@[simp, grind =]
theorem circularMul_apply_one (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ 1 = z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0 :=
  rfl

/-- Coordinate form of `circularMul` applied to `vec2` constructors. -/
theorem circularMul_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    circularMul (vec2 x₁ y₁) (vec2 x₂ y₂) =
      vec2 (x₁ * x₂ - y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by ext <;> simp

/-- Basis expansion of the circular product `circularMul z₁ z₂`. -/
theorem circularMul_eq_basis (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ =
      (z₁ 0 * z₂ 0 - z₁ 1 * z₂ 1) • unitVec + (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) • imagVec := by
  ext <;> simp

/-- Circular squaring $z^{\circledast 2} = z \circledast z$ on $\mathbb{R}^2$. -/
def circularSq (z : Vec2) : Vec2 := circularMul z z

/-- Definitional unfolding of `circularSq`. -/
theorem circularSq_def (z : Vec2) : circularSq z = circularMul z z := rfl

/-- First coordinate of the circular square `circularSq z`. -/
@[simp, grind =]
theorem circularSq_apply_zero (z : Vec2) : circularSq z 0 = z 0 ^ 2 - z 1 ^ 2 := by
  rw [circularSq_def, circularMul_apply_zero]; ring

/-- Second coordinate of the circular square `circularSq z`. -/
@[simp, grind =]
theorem circularSq_apply_one (z : Vec2) : circularSq z 1 = 2 * z 0 * z 1 := by
  rw [circularSq_def, circularMul_apply_one]; ring

/-- Explicit coordinate formula $z^{\circledast 2} = (x^2 - y^2, 2 x y)^T$. -/
theorem circularSq_eq (z : Vec2) :
    circularSq z = vec2 (z 0 ^ 2 - z 1 ^ 2) (2 * z 0 * z 1) := by ext <;> simp

/-- Left identity law $\mathbf{1} \circledast z = z$. -/
@[simp, grind =]
theorem unitVec_circularMul (z : Vec2) : circularMul unitVec z = z := by ext <;> simp

/-- Right identity law $z \circledast \mathbf{1} = z$. -/
@[simp, grind =]
theorem circularMul_unitVec (z : Vec2) : circularMul z unitVec = z := by ext <;> simp

/-- Left zero absorption law $\mathfrak{o} \circledast z = \mathfrak{o}$. -/
@[simp, grind =]
theorem zero_circularMul (z : Vec2) : circularMul 0 z = 0 := by ext <;> simp

/-- Right zero absorption law $z \circledast \mathfrak{o} = \mathfrak{o}$. -/
@[simp, grind =]
theorem circularMul_zero (z : Vec2) : circularMul z 0 = 0 := by ext <;> simp

/-- Commutativity $z_1 \circledast z_2 = z_2 \circledast z_1$ of circular multiplication. -/
theorem circularMul_comm (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ = circularMul z₂ z₁ := by ext <;> simp <;> ring

/-- Associativity $(z_1 \circledast z_2) \circledast z_3 = z_1 \circledast (z_2 \circledast z_3)$.
-/
theorem circularMul_assoc (z₁ z₂ z₃ : Vec2) :
    circularMul (circularMul z₁ z₂) z₃ = circularMul z₁ (circularMul z₂ z₃) := by
  ext <;> simp <;> ring

/-- Left distributivity of circular multiplication over vector addition. -/
theorem circularMul_add (z₁ z₂ z₃ : Vec2) :
    circularMul z₁ (z₂ + z₃) = circularMul z₁ z₂ + circularMul z₁ z₃ := by
  ext <;> simp <;> ring

/-- Right distributivity of circular multiplication over vector addition. -/
theorem add_circularMul (z₁ z₂ z₃ : Vec2) :
    circularMul (z₁ + z₂) z₃ = circularMul z₁ z₃ + circularMul z₂ z₃ := by
  ext <;> simp <;> ring

/-- Left compatibility of circular multiplication with real scalar multiplication. -/
theorem smul_circularMul (c : ℝ) (z₁ z₂ : Vec2) :
    circularMul (c • z₁) z₂ = c • circularMul z₁ z₂ := by ext <;> simp <;> ring

/-- Right compatibility of circular multiplication with real scalar multiplication. -/
theorem circularMul_smul (c : ℝ) (z₁ z₂ : Vec2) :
    circularMul z₁ (c • z₂) = c • circularMul z₁ z₂ := by ext <;> simp <;> ring

/-- Left sign compatibility of circular multiplication with negation. -/
theorem neg_circularMul (z₁ z₂ : Vec2) :
    circularMul (-z₁) z₂ = -circularMul z₁ z₂ := by ext <;> simp <;> ring

/-- Right sign compatibility of circular multiplication with negation. -/
theorem circularMul_neg (z₁ z₂ : Vec2) :
    circularMul z₁ (-z₂) = -circularMul z₁ z₂ := by ext <;> simp <;> ring

/-- Fundamental identity $I\!I^{\circledast 2} = -\mathbf{1}$. -/
theorem imagVec_circularSq : circularSq imagVec = -unitVec := by ext <;> simp

/-- Right circular multiplication by $I\!I = (0, 1)^T$ acts as a quarter-turn rotation. -/
theorem circularMul_imagVec (x y : ℝ) :
    circularMul (vec2 x y) imagVec = vec2 (-y) x := by ext <;> simp

/-- Left circular multiplication by $I\!I = (0, 1)^T$ acts as a quarter-turn rotation. -/
theorem imagVec_circularMul (x y : ℝ) :
    circularMul imagVec (vec2 x y) = vec2 (-y) x := by ext <;> simp

/-- Quadratic homogeneity $(c \cdot z)^{\circledast 2} = c^2 \cdot z^{\circledast 2}$. -/
theorem circularSq_smul (c : ℝ) (z : Vec2) :
    circularSq (c • z) = (c ^ 2) • circularSq z := by ext <;> simp <;> ring

/-- Evenness $(-z)^{\circledast 2} = z^{\circledast 2}$ of circular squaring. -/
theorem circularSq_neg (z : Vec2) : circularSq (-z) = circularSq z := by ext <;> simp

/-- Polar double-angle formula for circular squaring. -/
theorem circularSq_polar (r φ : ℝ) :
    circularSq (vec2 (r * Real.cos φ) (r * Real.sin φ)) =
      vec2 (r ^ 2 * Real.cos (2 * φ)) (r ^ 2 * Real.sin (2 * φ)) := by
  ext
  · simp only [circularSq_apply_zero, vec2_zero, vec2_one, Real.cos_two_mul]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq φ
  · simp only [circularSq_apply_one, vec2_zero, vec2_one, Real.sin_two_mul]
    ring

/-- Euclidean circle $C(r) = \{(x, y)^T \in \mathbb{R}^2 : x^2 + y^2 = r^2\}$. -/
def euclidCircle (r : ℝ) : Set Vec2 := {z | z 0 ^ 2 + z 1 ^ 2 = r ^ 2}

/-- Definitional unfolding of `euclidCircle`. -/
theorem euclidCircle_def (r : ℝ) :
    euclidCircle r = {z : Vec2 | z 0 ^ 2 + z 1 ^ 2 = r ^ 2} :=
  rfl

/-- Coordinate membership characterization for `euclidCircle r`. -/
@[simp, grind =]
theorem mem_euclidCircle_iff (r : ℝ) (z : Vec2) :
    z ∈ euclidCircle r ↔ z 0 ^ 2 + z 1 ^ 2 = r ^ 2 :=
  Iff.rfl

/-- Identification of `euclidCircle r` with the metric sphere of radius `r ≥ 0` around `0`. -/
theorem euclidCircle_eq_sphere (r : ℝ) (hr : 0 ≤ r) :
    euclidCircle r = Metric.sphere (0 : Vec2) r := by
  ext z
  simp [EuclideanSpace.sphere_zero_eq r hr, Fin.sum_univ_two]

/-- Multiplicativity of radii under circular multiplication: $z_1 \in C(r_1)$ and
$z_2 \in C(r_2)$ imply $z_1 \circledast z_2 \in C(r_1 r_2)$. -/
theorem circularMul_mem_euclidCircle {z₁ z₂ : Vec2} {r₁ r₂ : ℝ}
    (hz₁ : z₁ ∈ euclidCircle r₁) (hz₂ : z₂ ∈ euclidCircle r₂) :
    circularMul z₁ z₂ ∈ euclidCircle (r₁ * r₂) := by
  rw [mem_euclidCircle_iff] at hz₁ hz₂ ⊢
  simp only [circularMul_apply_zero, circularMul_apply_one]
  calc
    (z₁ 0 * z₂ 0 - z₁ 1 * z₂ 1) ^ 2 + (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) ^ 2
      = (z₁ 0 ^ 2 + z₁ 1 ^ 2) * (z₂ 0 ^ 2 + z₂ 1 ^ 2) := by ring
    _ = r₁ ^ 2 * r₂ ^ 2 := by rw [hz₁, hz₂]
    _ = (r₁ * r₂) ^ 2 := by ring

/-- Action of the unit circle $C(1)$ on $C(r_1)$: if $z_1 \in C(r_1)$ and $z_2 \in C(1)$, then
$z_1 \circledast z_2 \in C(r_1)$. -/
theorem circularMul_mem_euclidCircle_one {z₁ z₂ : Vec2} {r₁ : ℝ}
    (hz₁ : z₁ ∈ euclidCircle r₁) (hz₂ : z₂ ∈ euclidCircle 1) :
    circularMul z₁ z₂ ∈ euclidCircle r₁ := by
  simpa using circularMul_mem_euclidCircle hz₁ hz₂

/-- Multiplicativity of the Euclidean norm under circular multiplication. -/
theorem norm_circularMul (z₁ z₂ : Vec2) :
    ‖circularMul z₁ z₂‖ = ‖z₁‖ * ‖z₂‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [circularMul_apply_zero, circularMul_apply_one]
  ring

/-- Absence of nonzero zero divisors for circular multiplication. -/
theorem circularMul_eq_zero_iff (z₁ z₂ : Vec2) :
    circularMul z₁ z₂ = 0 ↔ z₁ = 0 ∨ z₂ = 0 := by
  constructor
  · intro h
    have hnorm : ‖circularMul z₁ z₂‖ = 0 := by simp [h]
    rw [norm_circularMul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm
    exact hnorm
  · rintro (rfl | rfl)
    · exact zero_circularMul z₂
    · exact circularMul_zero z₁

/-- Polar coordinate parameterization lies on the Euclidean circle $C(r)$. -/
theorem polar_mem_euclidCircle (r φ : ℝ) :
    vec2 (r * Real.cos φ) (r * Real.sin φ) ∈ euclidCircle r := by
  rw [mem_euclidCircle_iff, vec2_zero, vec2_one]
  calc
    (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
      = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

end CircularMultiplication

section CircularQuadratic

/-- Circular quadratic polynomial $f_{\circledast}(z) = z^{\circledast 2} \oplus p \cdot z \oplus
q \cdot \mathbf{1}$ on $\mathbb{R}^2$. -/
def circularQuadratic (p q : ℝ) (z : Vec2) : Vec2 :=
  circularSq z + p • z + q • unitVec

/-- Definitional unfolding of `circularQuadratic`. -/
theorem circularQuadratic_def (p q : ℝ) (z : Vec2) :
    circularQuadratic p q z = circularSq z + p • z + q • unitVec :=
  rfl

/-- First coordinate of `circularQuadratic p q z`. -/
@[simp, grind =]
theorem circularQuadratic_apply_zero (p q : ℝ) (z : Vec2) :
    circularQuadratic p q z 0 = z 0 ^ 2 - z 1 ^ 2 + p * z 0 + q := by
  rw [circularQuadratic_def]
  simp

/-- Second coordinate of `circularQuadratic p q z`. -/
@[simp, grind =]
theorem circularQuadratic_apply_one (p q : ℝ) (z : Vec2) :
    circularQuadratic p q z 1 = 2 * z 0 * z 1 + p * z 1 := by
  rw [circularQuadratic_def]
  simp

/-- Equivalence between $f_{\circledast}(z) = \mathfrak{o}$ and the coupled real system
$x^2 - y^2 + p x + q = 0$, $2 x y + p y = 0$. -/
theorem circularQuadratic_eq_zero_iff_system (p q : ℝ) (z : Vec2) :
    circularQuadratic p q z = 0 ↔
      z 0 ^ 2 - z 1 ^ 2 + p * z 0 + q = 0 ∧ 2 * z 0 * z 1 + p * z 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w ↦ w 0) h, by simpa using congrArg (fun w ↦ w 1) h⟩
  · rintro ⟨h0, h1⟩
    ext
    · simpa using h0
    · simpa using h1

/-- Restriction of $f_{\circledast}$ to the first coordinate axis recovers `realQuadratic`. -/
theorem circularQuadratic_smul_unitVec (p q x : ℝ) :
    circularQuadratic p q (x • unitVec) = (realQuadratic p q x) • unitVec := by
  ext
  · simp [realQuadratic_def]
  · simp

/-- First circular solution $-\frac{p}{2}\mathbf{1} + \sqrt{q - \frac{p^2}{4}} I\!I$ when
$q - p^2 / 4 > 0$. -/
noncomputable def circularRootPos (p q : ℝ) : Vec2 :=
  (-p / 2) • unitVec + Real.sqrt (q - p ^ 2 / 4) • imagVec

/-- Definitional unfolding of `circularRootPos`. -/
theorem circularRootPos_def (p q : ℝ) :
    circularRootPos p q = (-p / 2) • unitVec + Real.sqrt (q - p ^ 2 / 4) • imagVec :=
  rfl

/-- First coordinate of `circularRootPos p q`. -/
@[simp, grind =]
theorem circularRootPos_apply_zero (p q : ℝ) : circularRootPos p q 0 = -p / 2 := by
  rw [circularRootPos_def]; simp

/-- Second coordinate of `circularRootPos p q`. -/
@[simp, grind =]
theorem circularRootPos_apply_one (p q : ℝ) :
    circularRootPos p q 1 = Real.sqrt (q - p ^ 2 / 4) := by
  rw [circularRootPos_def]; simp

/-- Second circular solution $-\frac{p}{2}\mathbf{1} - \sqrt{q - \frac{p^2}{4}} I\!I$ when
$q - p^2 / 4 > 0$. -/
noncomputable def circularRootNeg (p q : ℝ) : Vec2 :=
  (-p / 2) • unitVec - Real.sqrt (q - p ^ 2 / 4) • imagVec

/-- Definitional unfolding of `circularRootNeg`. -/
theorem circularRootNeg_def (p q : ℝ) :
    circularRootNeg p q = (-p / 2) • unitVec - Real.sqrt (q - p ^ 2 / 4) • imagVec :=
  rfl

/-- First coordinate of `circularRootNeg p q`. -/
@[simp, grind =]
theorem circularRootNeg_apply_zero (p q : ℝ) : circularRootNeg p q 0 = -p / 2 := by
  rw [circularRootNeg_def]; simp

/-- Second coordinate of `circularRootNeg p q`. -/
@[simp, grind =]
theorem circularRootNeg_apply_one (p q : ℝ) :
    circularRootNeg p q 1 = -Real.sqrt (q - p ^ 2 / 4) := by
  rw [circularRootNeg_def]; simp

/-- Distinctness of the two circular solutions `circularRootPos` and `circularRootNeg` when
$q - p^2 / 4 > 0$. -/
theorem circularRootPos_ne_circularRootNeg {p q : ℝ} (hq : q - p ^ 2 / 4 > 0) :
    circularRootPos p q ≠ circularRootNeg p q := by
  intro h
  have h1 : circularRootPos p q 1 = circularRootNeg p q 1 := congrArg (fun w ↦ w 1) h
  simp only [circularRootPos_apply_one, circularRootNeg_apply_one] at h1
  linarith [Real.sqrt_pos.mpr hq]

/-- Membership of `circularRootPos p q` in the Euclidean circle $C(\sqrt{q})$ when
$q - p^2 / 4 > 0$. -/
theorem circularRootPos_mem_euclidCircle {p q : ℝ} (hq : q - p ^ 2 / 4 > 0) :
    circularRootPos p q ∈ euclidCircle (Real.sqrt q) := by
  have hq_pos : 0 < q := by nlinarith [sq_nonneg p]
  rw [mem_euclidCircle_iff, circularRootPos_apply_zero, circularRootPos_apply_one,
    Real.sq_sqrt hq.le, Real.sq_sqrt hq_pos.le]
  ring

/-- Membership of `circularRootNeg p q` in the Euclidean circle $C(\sqrt{q})$ when
$q - p^2 / 4 > 0$. -/
theorem circularRootNeg_mem_euclidCircle {p q : ℝ} (hq : q - p ^ 2 / 4 > 0) :
    circularRootNeg p q ∈ euclidCircle (Real.sqrt q) := by
  have hq_pos : 0 < q := by nlinarith [sq_nonneg p]
  rw [mem_euclidCircle_iff, circularRootNeg_apply_zero, circularRootNeg_apply_one, neg_sq,
    Real.sq_sqrt hq.le, Real.sq_sqrt hq_pos.le]
  ring

/-- Solution characterization for $f_{\circledast}(z) = \mathfrak{o}$ when $q - p^2 / 4 > 0$:
the solutions are precisely $z_{1/2} = -\frac{p}{2}\mathbf{1} \pm \sqrt{q - \frac{p^2}{4}} I\!I$. -/
theorem circularQuadratic_eq_zero_iff_of_discrim_neg {p q : ℝ} (hq : q - p ^ 2 / 4 > 0)
    (z : Vec2) :
    circularQuadratic p q z = 0 ↔ z = circularRootPos p q ∨ z = circularRootNeg p q := by
  rw [circularQuadratic_eq_zero_iff_system]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : z 1 * (2 * z 0 + p) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp hfac with hz1 | h2x
    · exfalso
      apply realQuadratic_ne_zero_of_discrim_neg hq (z 0)
      rw [realQuadratic_def]
      linear_combination h1 + z 1 * hz1
    · have hz0 : z 0 = -p / 2 := by linarith
      rw [hz0] at h1
      have hy_sq : z 1 ^ 2 = Real.sqrt (q - p ^ 2 / 4) ^ 2 := by
        rw [Real.sq_sqrt hq.le]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
      · left; ext <;> simp [hz0, hy]
      · right; ext <;> simp [hz0, hy]
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · simp only [circularRootPos_apply_zero, circularRootPos_apply_one]
        rw [Real.sq_sqrt hq.le]; ring
      · simp only [circularRootPos_apply_zero, circularRootPos_apply_one]; ring
    · refine ⟨?_, ?_⟩
      · simp only [circularRootNeg_apply_zero, circularRootNeg_apply_one]
        rw [neg_sq, Real.sq_sqrt hq.le]; ring
      · simp only [circularRootNeg_apply_zero, circularRootNeg_apply_one]; ring

/-- Solution characterization for $f_{\circledast}(z) = \mathfrak{o}$ when $p^2 / 4 - q \ge 0$:
the solutions are $(x_{1/2}, 0)^T = x_{1/2} \mathbf{1}$ where $x_{1/2}$ are the real roots. -/
theorem circularQuadratic_eq_zero_iff_of_discrim_nonneg {p q : ℝ} (hq : p ^ 2 / 4 - q ≥ 0)
    (z : Vec2) :
    circularQuadratic p q z = 0 ↔
      z = (realRootPos p q) • unitVec ∨ z = (realRootNeg p q) • unitVec := by
  rw [circularQuadratic_eq_zero_iff_system]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : z 1 * (2 * z 0 + p) = 0 := by linear_combination h2
    have hz1 : z 1 = 0 := by
      rcases mul_eq_zero.mp hfac with hz1 | h2x
      · exact hz1
      · have hz0 : z 0 = -p / 2 := by linarith
        rw [hz0] at h1
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (z 1)))
    have hreal : realQuadratic p q (z 0) = 0 := by
      rw [realQuadratic_def]; linear_combination h1 + z 1 * hz1
    rcases (realQuadratic_eq_zero_iff hq (z 0)).mp hreal with hx | hx
    · left; ext <;> simp [hx, hz1]
    · right; ext <;> simp [hx, hz1]
  · rintro (rfl | rfl)
    · have hreal := (realQuadratic_eq_zero_iff hq (realRootPos p q)).mpr (Or.inl rfl)
      rw [realQuadratic_def] at hreal
      refine ⟨?_, ?_⟩ <;> simp [hreal]
    · have hreal := (realQuadratic_eq_zero_iff hq (realRootNeg p q)).mpr (Or.inr rfl)
      rw [realQuadratic_def] at hreal
      refine ⟨?_, ?_⟩ <;> simp [hreal]

/-- Polar coordinate representation of solutions to $f_{\circledast}(z) = \mathfrak{o}$ when
$q - p^2 / 4 > 0$: with $z = (r \cos \varphi, r \sin \varphi)^T$ and $r \ge 0$,
$f_{\circledast}(z) = \mathfrak{o}$ if and only if $r = \sqrt{q}$,
$\cos \varphi = -\frac{p}{2\sqrt{q}}$, and $\sin \varphi = \pm \sqrt{1 - \frac{p^2}{4 q}}$. -/
theorem circularQuadratic_polar_iff {p q r φ : ℝ} (hq : q - p ^ 2 / 4 > 0) (hr : 0 ≤ r)
    {z : Vec2} (hz : z = vec2 (r * Real.cos φ) (r * Real.sin φ)) :
    circularQuadratic p q z = 0 ↔
      r = Real.sqrt q ∧ Real.cos φ = -p / (2 * Real.sqrt q) ∧
        (Real.sin φ = Real.sqrt (1 - p ^ 2 / (4 * q)) ∨
          Real.sin φ = -Real.sqrt (1 - p ^ 2 / (4 * q))) := by
  have hq_pos : 0 < q := by nlinarith [sq_nonneg p]
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_ne : Real.sqrt q ≠ 0 := hsqrt_pos.ne'
  have hsqrt_prod :
      Real.sqrt q * Real.sqrt (1 - p ^ 2 / (4 * q)) = Real.sqrt (q - p ^ 2 / 4) := by
    rw [← Real.sqrt_mul hq_pos.le]; congr 1; field_simp
  rw [circularQuadratic_eq_zero_iff_of_discrim_neg hq z]
  constructor
  · intro hsol
    have hcos_prod : r * Real.cos φ = -p / 2 := by
      rcases hsol with rfl | rfl <;> simpa using (congrArg (fun w ↦ w 0) hz).symm
    have hsin_sq : (r * Real.sin φ) ^ 2 = q - p ^ 2 / 4 := by
      rcases hsol with rfl | rfl
      · have h1 : r * Real.sin φ = Real.sqrt (q - p ^ 2 / 4) := by
          simpa using (congrArg (fun w ↦ w 1) hz).symm
        rw [h1, Real.sq_sqrt hq.le]
      · have h1 : r * Real.sin φ = -Real.sqrt (q - p ^ 2 / 4) := by
          simpa using (congrArg (fun w ↦ w 1) hz).symm
        rw [h1, neg_sq, Real.sq_sqrt hq.le]
    have hr_sq : r ^ 2 = q := by
      calc
        r ^ 2 = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 := by ring
        _ = (-p / 2) ^ 2 + (q - p ^ 2 / 4) := by rw [hcos_prod, hsin_sq]
        _ = q := by ring
    have hr_eq : r = Real.sqrt q := (Real.sqrt_sq hr).symm.trans (congrArg Real.sqrt hr_sq)
    have hcos_eq : Real.cos φ = -p / (2 * Real.sqrt q) := by
      rw [hr_eq] at hcos_prod; field_simp; linarith
    refine ⟨hr_eq, hcos_eq, ?_⟩
    rcases hsol with rfl | rfl
    · left
      have h1 : Real.sqrt q * Real.sin φ = Real.sqrt q * Real.sqrt (1 - p ^ 2 / (4 * q)) := by
        rw [hsqrt_prod, ← hr_eq]; simpa using (congrArg (fun w ↦ w 1) hz).symm
      exact mul_left_cancel₀ hsqrt_ne h1
    · right
      have h1 : Real.sqrt q * Real.sin φ = Real.sqrt q * (-Real.sqrt (1 - p ^ 2 / (4 * q))) := by
        rw [mul_neg, hsqrt_prod, ← hr_eq]; simpa using (congrArg (fun w ↦ w 1) hz).symm
      exact mul_left_cancel₀ hsqrt_ne h1
  · rintro ⟨hr_eq, hcos_eq, hsin_eq⟩
    have hx : Real.sqrt q * Real.cos φ = -p / 2 := by rw [hcos_eq]; field_simp
    rcases hsin_eq with hsin | hsin
    · left; rw [hz]; ext <;> simp [hr_eq, hx, hsin, hsqrt_prod]
    · right; rw [hz]; ext <;> simp [hr_eq, hx, hsin, hsqrt_prod]

/-- Every solution $z$ of $f_{\circledast}(z) = \mathfrak{o}$ under $q - p^2 / 4 > 0$ lies on the
Euclidean circle $C(\sqrt{q})$. -/
theorem circularQuadratic_mem_euclidCircle {p q : ℝ} (hq : q - p ^ 2 / 4 > 0) {z : Vec2}
    (hz : circularQuadratic p q z = 0) : z ∈ euclidCircle (Real.sqrt q) := by
  rcases (circularQuadratic_eq_zero_iff_of_discrim_neg hq z).mp hz with rfl | rfl
  · exact circularRootPos_mem_euclidCircle hq
  · exact circularRootNeg_mem_euclidCircle hq

/-- Benchmark sanity check: $z^{\circledast 2} \oplus \mathbf{1} = \mathfrak{o}$ has solutions
$\pm I\!I = (0, \pm 1)^T$ on the unit circle $C(1)$. -/
theorem circularQuadratic_zero_one_eq_zero_iff (z : Vec2) :
    circularQuadratic 0 1 z = 0 ↔ z = imagVec ∨ z = -imagVec := by
  have hq : (1 : ℝ) - 0 ^ 2 / 4 > 0 := by norm_num
  rw [circularQuadratic_eq_zero_iff_of_discrim_neg hq z]
  have hpos : circularRootPos 0 1 = imagVec := by ext <;> simp
  have hneg : circularRootNeg 0 1 = -imagVec := by ext <;> simp
  rw [hpos, hneg]

/-- Benchmark sanity check: $z^{\circledast 2} \oplus 2 \cdot z \oplus 5 \cdot \mathbf{1} =
\mathfrak{o}$ has non-axis solutions $(-1, \pm 2)^T \in C(\sqrt{5})$. -/
theorem circularQuadratic_two_five_eq_zero_iff (z : Vec2) :
    circularQuadratic 2 5 z = 0 ↔ z = vec2 (-1) 2 ∨ z = vec2 (-1) (-2) := by
  have hq : (5 : ℝ) - 2 ^ 2 / 4 > 0 := by norm_num
  rw [circularQuadratic_eq_zero_iff_of_discrim_neg hq z]
  have hsqrt : Real.sqrt (5 - 2 ^ 2 / 4) = 2 := by
    have : (5 : ℝ) - 2 ^ 2 / 4 = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hpos : circularRootPos 2 5 = vec2 (-1) 2 := by ext <;> simp [hsqrt]
  have hneg : circularRootNeg 2 5 = vec2 (-1) (-2) := by ext <;> simp [hsqrt]
  rw [hpos, hneg]

/-- Benchmark sanity check: $z^{\circledast 2} \oplus (-5) \cdot z \oplus 6 \cdot \mathbf{1} =
\mathfrak{o}$ has axis solutions $(3, 0)^T$ and $(2, 0)^T$. -/
theorem circularQuadratic_neg_five_six_eq_zero_iff (z : Vec2) :
    circularQuadratic (-5) 6 z = 0 ↔ z = vec2 3 0 ∨ z = vec2 2 0 := by
  have hq : (-5 : ℝ) ^ 2 / 4 - 6 ≥ 0 := by norm_num
  rw [circularQuadratic_eq_zero_iff_of_discrim_nonneg hq z]
  have hsqrt : Real.sqrt ((-5 : ℝ) ^ 2 / 4 - 6) = 1 / 2 := by
    have : (-5 : ℝ) ^ 2 / 4 - 6 = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hpos : (realRootPos (-5) 6) • unitVec = vec2 3 0 := by
    ext
    · simp only [smul_vec2, unitVec_def, mul_one, vec2_zero]; rw [realRootPos_def, hsqrt]; norm_num
    · simp
  have hneg : (realRootNeg (-5) 6) • unitVec = vec2 2 0 := by
    ext
    · simp only [smul_vec2, unitVec_def, mul_one, vec2_zero]; rw [realRootNeg_def, hsqrt]; norm_num
    · simp
  rw [hpos, hneg]

end CircularQuadratic

end Papers.arxiv_2506_20429

end
