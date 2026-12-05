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

public import Papers.arxiv_2506_20429.CircularVariables
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Accompanying Variables and Vector Algebras

Formalization of the hyperbolic accompanying variable method, the four-root solution theory for
hyperbolic quadratic equations, and the vector-space algebraic structures $\mathfrak{C}$ and
$\mathfrak{H}$ on $\mathbb{R}^2$ from Wolf-Dieter Richter, *More about solutions of quadratic
equations* (`arXiv:2506.20429v1`).

## Main declarations

- `hyperbolicCone`, `hyperbolicMul`, `hyperbolicSq`, `hypHalfCircle`,
  `hypHalfCircle_subset_hyperbolicCone`, `hyperbolicMul_mem_hypHalfCircle`,
  `hyperbolicMul_mem_hypHalfCircle_one`: hyperbolic cone $\{(x, y)^T \in \mathbb{R}^2 : |y| < x\}$,
  hyperbolic vector multiplication $\textcircled{h}$ on $\mathbb{R}^2$, algebraic laws, and
  invariance of hyperbolic half-circles $C_h^+(r)$.
- `hyperbolicQuadratic`, `hyperbolicRoot1`, `hyperbolicRoot2`, `hyperbolicRoot3`,
  `hyperbolicRoot4`, `hyperbolicQuadratic_ne_zero_of_discrim_neg`,
  `hyperbolicQuadratic_eq_zero_iff_of_discrim_nonneg`,
  `hyperbolicQuadratic_roots_mem_hyperbolicCone`,
  `hyperbolicQuadratic_roots_mem_hyperbolicCone_iff`: solution characterization and sharp cone
  membership for the hyperbolic quadratic equation $z^{\textcircled{h} 2} \oplus p \cdot z \oplus
  q \cdot \mathbf{1} = \mathfrak{o}$.
- `CircularPlane`, `CircularPlane.I`, `circularPlane_imag_sq`, `circularPlaneAlgEquivComplex`,
  `circularPlane_algebraMap_not_surjective`, `realAlgEquivCircularPlaneRange`,
  `circularPlane_range_ne_top`: commutative field structure $\mathfrak{C}$ on $\mathbb{R}^2$ under
  circular multiplication, its canonical $\mathbb{R}$-algebra isomorphism with $\mathbb{C}$, and
  isomorphism of $\mathbb{R}$ onto a proper subalgebra of $\mathfrak{C}$.
- `HyperbolicPlane`, `HyperbolicPlane.J`, `hyperbolicPlane_imag_sq`,
  `hyperbolicPlane_zero_divisor`, `hyperbolicPlaneAlgEquivQuadratic`,
  `exists_joint_circular_and_hyperbolic_witnesses`: commutative $\mathbb{R}$-algebra structure
  $\mathfrak{H}$ on $\mathbb{R}^2$ under hyperbolic multiplication, zero divisors, canonical
  $\mathbb{R}$-algebra isomorphism with `QuadraticAlgebra ℝ 1 0`, and non-vacuity witnesses.

## Source correspondence

- Hyperbolic multiplication and hyperbolic half-circles (`HypSpace`, `HypProd`, `HypQuad`,
  `HypImag`): `hyperbolicCone`, `hyperbolicMul`, `hyperbolicSq`, `imagVec_hyperbolicSq`,
  `hypHalfCircle`, `hypHalfCircle_subset_hyperbolicCone`, `hyperbolicMul_mem_hypHalfCircle`,
  `hyperbolicMul_mem_hypHalfCircle_one`.
- Hyperbolic quadratic equation (`03`, `AA`, `BB`): `hyperbolicQuadratic`,
  `hyperbolicQuadratic_eq_zero_iff_system`, `hyperbolicRoot1`, `hyperbolicRoot2`,
  `hyperbolicRoot3`, `hyperbolicRoot4`, `hyperbolicQuadratic_ne_zero_of_discrim_neg`,
  `hyperbolicQuadratic_eq_zero_iff_of_discrim_nonneg`,
  `hyperbolicQuadratic_roots_mem_hyperbolicCone`,
  `hyperbolicQuadratic_roots_mem_hyperbolicCone_iff`.
- Vector-space complex and hyperbolic algebras: `CircularPlane`, `CircularPlane.I`,
  `circularPlane_imag_sq`, `circularPlaneAlgEquivComplex`,
  `circularPlane_algebraMap_not_surjective`, `realAlgEquivCircularPlaneRange`,
  `circularPlane_range_ne_top`, `HyperbolicPlane`, `HyperbolicPlane.J`,
  `hyperbolicPlane_imag_sq`, `hyperbolicPlane_zero_divisor`, `hyperbolicPlaneAlgEquivQuadratic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20429

section HyperbolicMultiplication

/-- Hyperbolic cone $\{(x, y)^T \in \mathbb{R}^2 : |y| < x\}$. -/
def hyperbolicCone : Set Vec2 := {z | |z 1| < z 0}

/-- Definitional unfolding of `hyperbolicCone`. -/
theorem hyperbolicCone_def : hyperbolicCone = {z : Vec2 | |z 1| < z 0} := rfl

/-- Coordinate membership characterization for `hyperbolicCone`. -/
@[simp, grind =]
theorem mem_hyperbolicCone_iff (z : Vec2) : z ∈ hyperbolicCone ↔ |z 1| < z 0 := Iff.rfl

/-- Every vector in `hyperbolicCone` has strictly positive first coordinate. -/
theorem pos_of_mem_hyperbolicCone {z : Vec2} (hz : z ∈ hyperbolicCone) : 0 < z 0 :=
  lt_of_le_of_lt (abs_nonneg (z 1)) hz

/-- Hyperbolic vector-valued multiplication $\textcircled{h}$ on $\mathbb{R}^2$. -/
def hyperbolicMul (z₁ z₂ : Vec2) : Vec2 :=
  vec2 (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1) (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0)

/-- Definitional unfolding of `hyperbolicMul`. -/
theorem hyperbolicMul_def (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ z₂ = vec2 (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1) (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) := rfl

/-- First coordinate of the hyperbolic product `hyperbolicMul z₁ z₂`. -/
@[simp, grind =]
theorem hyperbolicMul_apply_zero (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ z₂ 0 = z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1 := rfl

/-- Second coordinate of the hyperbolic product `hyperbolicMul z₁ z₂`. -/
@[simp, grind =]
theorem hyperbolicMul_apply_one (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ z₂ 1 = z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0 := rfl

/-- Coordinate form of `hyperbolicMul` applied to `vec2` constructors. -/
theorem hyperbolicMul_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    hyperbolicMul (vec2 x₁ y₁) (vec2 x₂ y₂) =
      vec2 (x₁ * x₂ + y₁ * y₂) (x₁ * y₂ + y₁ * x₂) := by ext <;> simp

/-- Basis expansion of the hyperbolic product `hyperbolicMul z₁ z₂`. -/
theorem hyperbolicMul_eq_basis (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ z₂ =
      (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1) • unitVec + (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) • imagVec := by
  ext <;> simp

/-- Hyperbolic squaring $z^{\textcircled{h} 2} = z \textcircled{h} z$ on $\mathbb{R}^2$. -/
def hyperbolicSq (z : Vec2) : Vec2 := hyperbolicMul z z

/-- Definitional unfolding of `hyperbolicSq`. -/
theorem hyperbolicSq_def (z : Vec2) : hyperbolicSq z = hyperbolicMul z z := rfl

/-- First coordinate of the hyperbolic square `hyperbolicSq z`. -/
@[simp, grind =]
theorem hyperbolicSq_apply_zero (z : Vec2) : hyperbolicSq z 0 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [hyperbolicSq_def, hyperbolicMul_apply_zero]; ring

/-- Second coordinate of the hyperbolic square `hyperbolicSq z`. -/
@[simp, grind =]
theorem hyperbolicSq_apply_one (z : Vec2) : hyperbolicSq z 1 = 2 * z 0 * z 1 := by
  rw [hyperbolicSq_def, hyperbolicMul_apply_one]; ring

/-- Explicit coordinate formula $z^{\textcircled{h} 2} = (x^2 + y^2, 2 x y)^T$. -/
theorem hyperbolicSq_eq (z : Vec2) :
    hyperbolicSq z = vec2 (z 0 ^ 2 + z 1 ^ 2) (2 * z 0 * z 1) := by ext <;> simp

/-- Left identity law $\mathbf{1} \textcircled{h} z = z$. -/
@[simp, grind =]
theorem unitVec_hyperbolicMul (z : Vec2) : hyperbolicMul unitVec z = z := by ext <;> simp

/-- Right identity law $z \textcircled{h} \mathbf{1} = z$. -/
@[simp, grind =]
theorem hyperbolicMul_unitVec (z : Vec2) : hyperbolicMul z unitVec = z := by ext <;> simp

/-- Left zero absorption law $\mathfrak{o} \textcircled{h} z = \mathfrak{o}$. -/
@[simp, grind =]
theorem zero_hyperbolicMul (z : Vec2) : hyperbolicMul 0 z = 0 := by ext <;> simp

/-- Right zero absorption law $z \textcircled{h} \mathfrak{o} = \mathfrak{o}$. -/
@[simp, grind =]
theorem hyperbolicMul_zero (z : Vec2) : hyperbolicMul z 0 = 0 := by ext <;> simp

/-- Commutativity $z_1 \textcircled{h} z_2 = z_2 \textcircled{h} z_1$. -/
theorem hyperbolicMul_comm (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ z₂ = hyperbolicMul z₂ z₁ := by ext <;> simp <;> ring

/-- Associativity $(z_1 \textcircled{h} z_2) \textcircled{h} z_3 = z_1 \textcircled{h} (z_2
\textcircled{h} z_3)$. -/
theorem hyperbolicMul_assoc (z₁ z₂ z₃ : Vec2) :
    hyperbolicMul (hyperbolicMul z₁ z₂) z₃ = hyperbolicMul z₁ (hyperbolicMul z₂ z₃) := by
  ext <;> simp <;> ring

/-- Left distributivity of hyperbolic multiplication over vector addition. -/
theorem hyperbolicMul_add (z₁ z₂ z₃ : Vec2) :
    hyperbolicMul z₁ (z₂ + z₃) = hyperbolicMul z₁ z₂ + hyperbolicMul z₁ z₃ := by
  ext <;> simp <;> ring

/-- Right distributivity of hyperbolic multiplication over vector addition. -/
theorem add_hyperbolicMul (z₁ z₂ z₃ : Vec2) :
    hyperbolicMul (z₁ + z₂) z₃ = hyperbolicMul z₁ z₃ + hyperbolicMul z₂ z₃ := by
  ext <;> simp <;> ring

/-- Left compatibility of hyperbolic multiplication with real scalar multiplication. -/
theorem smul_hyperbolicMul (c : ℝ) (z₁ z₂ : Vec2) :
    hyperbolicMul (c • z₁) z₂ = c • hyperbolicMul z₁ z₂ := by ext <;> simp <;> ring

/-- Right compatibility of hyperbolic multiplication with real scalar multiplication. -/
theorem hyperbolicMul_smul (c : ℝ) (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ (c • z₂) = c • hyperbolicMul z₁ z₂ := by ext <;> simp <;> ring

/-- Left sign compatibility of hyperbolic multiplication with negation. -/
theorem neg_hyperbolicMul (z₁ z₂ : Vec2) :
    hyperbolicMul (-z₁) z₂ = -hyperbolicMul z₁ z₂ := by ext <;> simp <;> ring

/-- Right sign compatibility of hyperbolic multiplication with negation. -/
theorem hyperbolicMul_neg (z₁ z₂ : Vec2) :
    hyperbolicMul z₁ (-z₂) = -hyperbolicMul z₁ z₂ := by ext <;> simp <;> ring

/-- Fundamental hyperbolic identity $I\!I^{\textcircled{h} 2} = \mathbf{1}$. -/
theorem imagVec_hyperbolicSq : hyperbolicSq imagVec = unitVec := by ext <;> simp

/-- Right hyperbolic multiplication by $I\!I = (0, 1)^T$ swaps coordinates. -/
theorem hyperbolicMul_imagVec (x y : ℝ) :
    hyperbolicMul (vec2 x y) imagVec = vec2 y x := by ext <;> simp

/-- Left hyperbolic multiplication by $I\!I = (0, 1)^T$ swaps coordinates. -/
theorem imagVec_hyperbolicMul (x y : ℝ) :
    hyperbolicMul imagVec (vec2 x y) = vec2 y x := by ext <;> simp

/-- Quadratic homogeneity $(c \cdot z)^{\textcircled{h} 2} = c^2 \cdot z^{\textcircled{h} 2}$. -/
theorem hyperbolicSq_smul (c : ℝ) (z : Vec2) :
    hyperbolicSq (c • z) = (c ^ 2) • hyperbolicSq z := by ext <;> simp <;> ring

/-- Evenness $(-z)^{\textcircled{h} 2} = z^{\textcircled{h} 2}$ of hyperbolic squaring. -/
theorem hyperbolicSq_neg (z : Vec2) : hyperbolicSq (-z) = hyperbolicSq z := by ext <;> simp

/-- Hyperbolic half-circle $C_h^+(r) = \{(x, y)^T \in \mathbb{R}^2 : x > 0, x^2 - y^2 = r^2\}$.
-/
def hypHalfCircle (r : ℝ) : Set Vec2 := {z | 0 < z 0 ∧ z 0 ^ 2 - z 1 ^ 2 = r ^ 2}

/-- Definitional unfolding of `hypHalfCircle`. -/
theorem hypHalfCircle_def (r : ℝ) :
    hypHalfCircle r = {z : Vec2 | 0 < z 0 ∧ z 0 ^ 2 - z 1 ^ 2 = r ^ 2} := rfl

/-- Coordinate membership characterization for `hypHalfCircle r`. -/
@[simp, grind =]
theorem mem_hypHalfCircle_iff (r : ℝ) (z : Vec2) :
    z ∈ hypHalfCircle r ↔ 0 < z 0 ∧ z 0 ^ 2 - z 1 ^ 2 = r ^ 2 := Iff.rfl

/-- The first basis vector $\mathbf{1}$ lies on the unit hyperbolic half-circle $C_h^+(1)$. -/
theorem unitVec_mem_hypHalfCircle_one : unitVec ∈ hypHalfCircle 1 := by
  rw [mem_hypHalfCircle_iff]; norm_num

/-- Positive scaling maps $C_h^+(r)$ into $C_h^+(c r)$. -/
theorem smul_mem_hypHalfCircle {z : Vec2} {r c : ℝ} (hc : 0 < c)
    (hz : z ∈ hypHalfCircle r) : c • z ∈ hypHalfCircle (c * r) := by
  rw [mem_hypHalfCircle_iff] at hz ⊢
  refine ⟨mul_pos hc hz.1, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul]
  calc
    (c * z 0) ^ 2 - (c * z 1) ^ 2 = c ^ 2 * (z 0 ^ 2 - z 1 ^ 2) := by ring
    _ = c ^ 2 * r ^ 2 := by rw [hz.2]
    _ = (c * r) ^ 2 := by ring

/-- Inclusion $C_h^+(r) \subseteq \{z : |z_1| < z_0\}$ of every positive-radius hyperbolic
half-circle inside the hyperbolic cone. -/
theorem hypHalfCircle_subset_hyperbolicCone {r : ℝ} (hr : 0 < r) :
    hypHalfCircle r ⊆ hyperbolicCone := by
  intro z hz
  rw [mem_hypHalfCircle_iff] at hz
  rw [mem_hyperbolicCone_iff]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsq : z 1 ^ 2 < z 0 ^ 2 := by linarith
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hz.1.le)

/-- Multiplicativity of hyperbolic radii under $\textcircled{h}$: if $z_1 \in C_h^+(r_1)$ and
$z_2 \in C_h^+(r_2)$ with $r_1, r_2 > 0$, then $z_1 \textcircled{h} z_2 \in C_h^+(r_1 r_2)$. -/
theorem hyperbolicMul_mem_hypHalfCircle {z₁ z₂ : Vec2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hz₁ : z₁ ∈ hypHalfCircle r₁) (hz₂ : z₂ ∈ hypHalfCircle r₂) :
    hyperbolicMul z₁ z₂ ∈ hypHalfCircle (r₁ * r₂) := by
  rw [mem_hypHalfCircle_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hx₁, hd₁⟩
  rcases hz₂ with ⟨hx₂, hd₂⟩
  have hprod : 0 < z₁ 0 * z₂ 0 := mul_pos hx₁ hx₂
  have hterm1 : 0 < r₁ ^ 2 * z₂ 0 ^ 2 := mul_pos (sq_pos_of_pos hr₁) (sq_pos_of_pos hx₂)
  have hterm2 : 0 ≤ z₁ 1 ^ 2 * r₂ ^ 2 := mul_nonneg (sq_nonneg _) (sq_pos_of_pos hr₂).le
  have hid : (z₁ 0 * z₂ 0) ^ 2 - (z₁ 1 * z₂ 1) ^ 2 =
      (z₁ 0 ^ 2 - z₁ 1 ^ 2) * z₂ 0 ^ 2 + z₁ 1 ^ 2 * (z₂ 0 ^ 2 - z₂ 1 ^ 2) := by ring
  rw [hd₁, hd₂] at hid
  have hsq : (z₁ 1 * z₂ 1) ^ 2 < (z₁ 0 * z₂ 0) ^ 2 := by linarith
  have habs := abs_lt_of_sq_lt_sq' hsq hprod.le
  refine ⟨?_, ?_⟩
  · simp only [hyperbolicMul_apply_zero]; linarith [habs.1]
  · simp only [hyperbolicMul_apply_zero, hyperbolicMul_apply_one]
    calc
      (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1) ^ 2 - (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) ^ 2
        = (z₁ 0 ^ 2 - z₁ 1 ^ 2) * (z₂ 0 ^ 2 - z₂ 1 ^ 2) := by ring
      _ = r₁ ^ 2 * r₂ ^ 2 := by rw [hd₁, hd₂]
      _ = (r₁ * r₂) ^ 2 := by ring

/-- Action of the unit hyperbolic half-circle $C_h^+(1)$ on $C_h^+(r_1)$: if $z_1 \in C_h^+(r_1)$
and $z_2 \in C_h^+(1)$, then $z_1 \textcircled{h} z_2 \in C_h^+(r_1)$. -/
theorem hyperbolicMul_mem_hypHalfCircle_one {z₁ z₂ : Vec2} {r₁ : ℝ}
    (hz₁ : z₁ ∈ hypHalfCircle r₁) (hz₂ : z₂ ∈ hypHalfCircle 1) :
    hyperbolicMul z₁ z₂ ∈ hypHalfCircle r₁ := by
  rw [mem_hypHalfCircle_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hx₁, hd₁⟩
  rcases hz₂ with ⟨hx₂, hd₂⟩
  have hprod : 0 < z₁ 0 * z₂ 0 := mul_pos hx₁ hx₂
  have hterm1 : 0 < z₁ 0 ^ 2 * (1 : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hx₁) (by norm_num)
  have hterm2 : 0 ≤ r₁ ^ 2 * z₂ 1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hid : (z₁ 0 * z₂ 0) ^ 2 - (z₁ 1 * z₂ 1) ^ 2 =
      z₁ 0 ^ 2 * (z₂ 0 ^ 2 - z₂ 1 ^ 2) + (z₁ 0 ^ 2 - z₁ 1 ^ 2) * z₂ 1 ^ 2 := by ring
  rw [hd₁, hd₂] at hid
  have hsq : (z₁ 1 * z₂ 1) ^ 2 < (z₁ 0 * z₂ 0) ^ 2 := by linarith
  have habs := abs_lt_of_sq_lt_sq' hsq hprod.le
  refine ⟨?_, ?_⟩
  · simp only [hyperbolicMul_apply_zero]; linarith [habs.1]
  · simp only [hyperbolicMul_apply_zero, hyperbolicMul_apply_one]
    calc
      (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1) ^ 2 - (z₁ 0 * z₂ 1 + z₁ 1 * z₂ 0) ^ 2
        = (z₁ 0 ^ 2 - z₁ 1 ^ 2) * (z₂ 0 ^ 2 - z₂ 1 ^ 2) := by ring
      _ = r₁ ^ 2 * 1 ^ 2 := by rw [hd₁, hd₂]
      _ = r₁ ^ 2 := by ring

/-- Closure of `hyperbolicCone` under hyperbolic multiplication. -/
theorem hyperbolicMul_mem_hyperbolicCone {z₁ z₂ : Vec2} (hz₁ : z₁ ∈ hyperbolicCone)
    (hz₂ : z₂ ∈ hyperbolicCone) : hyperbolicMul z₁ z₂ ∈ hyperbolicCone := by
  rw [mem_hyperbolicCone_iff] at hz₁ hz₂ ⊢
  obtain ⟨h1a, h1b⟩ := abs_lt.mp hz₁
  obtain ⟨h2a, h2b⟩ := abs_lt.mp hz₂
  have hpos : 0 < (z₁ 0 - z₁ 1) * (z₂ 0 - z₂ 1) := mul_pos (by linarith) (by linarith)
  have hneg : 0 < (z₁ 0 + z₁ 1) * (z₂ 0 + z₂ 1) := mul_pos (by linarith) (by linarith)
  rw [abs_lt]
  refine ⟨?_, ?_⟩ <;> simp only [hyperbolicMul_apply_zero, hyperbolicMul_apply_one] <;> linarith

end HyperbolicMultiplication

section HyperbolicQuadratic

/-- Hyperbolic quadratic polynomial $f_{\textcircled{h}}(z) = z^{\textcircled{h} 2} \oplus p \cdot
z \oplus q \cdot \mathbf{1}$ on $\mathbb{R}^2$. -/
def hyperbolicQuadratic (p q : ℝ) (z : Vec2) : Vec2 :=
  hyperbolicSq z + p • z + q • unitVec

/-- Definitional unfolding of `hyperbolicQuadratic`. -/
theorem hyperbolicQuadratic_def (p q : ℝ) (z : Vec2) :
    hyperbolicQuadratic p q z = hyperbolicSq z + p • z + q • unitVec := rfl

/-- First coordinate of `hyperbolicQuadratic p q z`. -/
@[simp, grind =]
theorem hyperbolicQuadratic_apply_zero (p q : ℝ) (z : Vec2) :
    hyperbolicQuadratic p q z 0 = z 0 ^ 2 + z 1 ^ 2 + p * z 0 + q := by
  rw [hyperbolicQuadratic_def]; simp

/-- Second coordinate of `hyperbolicQuadratic p q z`. -/
@[simp, grind =]
theorem hyperbolicQuadratic_apply_one (p q : ℝ) (z : Vec2) :
    hyperbolicQuadratic p q z 1 = 2 * z 0 * z 1 + p * z 1 := by
  rw [hyperbolicQuadratic_def]; simp

/-- Equivalence between $f_{\textcircled{h}}(z) = \mathfrak{o}$ and the coupled real system
$x^2 + y^2 + p x + q = 0$, $2 x y + p y = 0$. -/
theorem hyperbolicQuadratic_eq_zero_iff_system (p q : ℝ) (z : Vec2) :
    hyperbolicQuadratic p q z = 0 ↔
      z 0 ^ 2 + z 1 ^ 2 + p * z 0 + q = 0 ∧ 2 * z 0 * z 1 + p * z 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w ↦ w 0) h, by simpa using congrArg (fun w ↦ w 1) h⟩
  · rintro ⟨h0, h1⟩
    ext
    · simpa using h0
    · simpa using h1

/-- Restriction of $f_{\textcircled{h}}$ to the first coordinate axis recovers `realQuadratic`. -/
theorem hyperbolicQuadratic_smul_unitVec (p q x : ℝ) :
    hyperbolicQuadratic p q (x • unitVec) = (realQuadratic p q x) • unitVec := by
  ext
  · simp [realQuadratic_def]
  · simp

/-- First hyperbolic solution $z_1 = x_1 \cdot \mathbf{1}$ along the first axis. -/
noncomputable def hyperbolicRoot1 (p q : ℝ) : Vec2 := (realRootPos p q) • unitVec

/-- Definitional unfolding of `hyperbolicRoot1`. -/
theorem hyperbolicRoot1_def (p q : ℝ) :
    hyperbolicRoot1 p q = (realRootPos p q) • unitVec := rfl

/-- First coordinate of `hyperbolicRoot1 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot1_apply_zero (p q : ℝ) : hyperbolicRoot1 p q 0 = realRootPos p q := by
  rw [hyperbolicRoot1_def]; simp

/-- Second coordinate of `hyperbolicRoot1 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot1_apply_one (p q : ℝ) : hyperbolicRoot1 p q 1 = 0 := by
  rw [hyperbolicRoot1_def]; simp

/-- Second hyperbolic solution $z_2 = x_2 \cdot \mathbf{1}$ along the first axis. -/
noncomputable def hyperbolicRoot2 (p q : ℝ) : Vec2 := (realRootNeg p q) • unitVec

/-- Definitional unfolding of `hyperbolicRoot2`. -/
theorem hyperbolicRoot2_def (p q : ℝ) :
    hyperbolicRoot2 p q = (realRootNeg p q) • unitVec := rfl

/-- First coordinate of `hyperbolicRoot2 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot2_apply_zero (p q : ℝ) : hyperbolicRoot2 p q 0 = realRootNeg p q := by
  rw [hyperbolicRoot2_def]; simp

/-- Second coordinate of `hyperbolicRoot2 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot2_apply_one (p q : ℝ) : hyperbolicRoot2 p q 1 = 0 := by
  rw [hyperbolicRoot2_def]; simp

/-- Third hyperbolic solution $z_3 = -\frac{p}{2}\mathbf{1} + \sqrt{\frac{p^2}{4} - q}\, I\!I$.
-/
noncomputable def hyperbolicRoot3 (p q : ℝ) : Vec2 :=
  (-p / 2) • unitVec + Real.sqrt (p ^ 2 / 4 - q) • imagVec

/-- Definitional unfolding of `hyperbolicRoot3`. -/
theorem hyperbolicRoot3_def (p q : ℝ) :
    hyperbolicRoot3 p q = (-p / 2) • unitVec + Real.sqrt (p ^ 2 / 4 - q) • imagVec := rfl

/-- First coordinate of `hyperbolicRoot3 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot3_apply_zero (p q : ℝ) : hyperbolicRoot3 p q 0 = -p / 2 := by
  rw [hyperbolicRoot3_def]; simp

/-- Second coordinate of `hyperbolicRoot3 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot3_apply_one (p q : ℝ) :
    hyperbolicRoot3 p q 1 = Real.sqrt (p ^ 2 / 4 - q) := by
  rw [hyperbolicRoot3_def]; simp

/-- Fourth hyperbolic solution $z_4 = -\frac{p}{2}\mathbf{1} - \sqrt{\frac{p^2}{4} - q}\, I\!I$.
-/
noncomputable def hyperbolicRoot4 (p q : ℝ) : Vec2 :=
  (-p / 2) • unitVec - Real.sqrt (p ^ 2 / 4 - q) • imagVec

/-- Definitional unfolding of `hyperbolicRoot4`. -/
theorem hyperbolicRoot4_def (p q : ℝ) :
    hyperbolicRoot4 p q = (-p / 2) • unitVec - Real.sqrt (p ^ 2 / 4 - q) • imagVec := rfl

/-- First coordinate of `hyperbolicRoot4 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot4_apply_zero (p q : ℝ) : hyperbolicRoot4 p q 0 = -p / 2 := by
  rw [hyperbolicRoot4_def]; simp

/-- Second coordinate of `hyperbolicRoot4 p q`. -/
@[simp, grind =]
theorem hyperbolicRoot4_apply_one (p q : ℝ) :
    hyperbolicRoot4 p q 1 = -Real.sqrt (p ^ 2 / 4 - q) := by
  rw [hyperbolicRoot4_def]; simp

/-- Nonexistence of solutions to $f_{\textcircled{h}}(z) = \mathfrak{o}$ when $q - p^2 / 4 > 0$.
-/
theorem hyperbolicQuadratic_ne_zero_of_discrim_neg {p q : ℝ} (hq : q - p ^ 2 / 4 > 0) :
    ∀ z : Vec2, hyperbolicQuadratic p q z ≠ 0 := by
  intro z hz
  rw [hyperbolicQuadratic_eq_zero_iff_system] at hz
  have hid : z 0 ^ 2 + z 1 ^ 2 + p * z 0 + q =
      (z 0 + p / 2) ^ 2 + z 1 ^ 2 + (q - p ^ 2 / 4) := by ring
  linarith [hz.1, sq_nonneg (z 0 + p / 2), sq_nonneg (z 1)]

/-- Four-root solution characterization for $f_{\textcircled{h}}(z) = \mathfrak{o}$ when
$p^2 / 4 - q \ge 0$: the solutions are $z_1, z_2, z_3, z_4$. -/
theorem hyperbolicQuadratic_eq_zero_iff_of_discrim_nonneg {p q : ℝ} (hq : p ^ 2 / 4 - q ≥ 0)
    (z : Vec2) :
    hyperbolicQuadratic p q z = 0 ↔
      z = hyperbolicRoot1 p q ∨ z = hyperbolicRoot2 p q ∨
        z = hyperbolicRoot3 p q ∨ z = hyperbolicRoot4 p q := by
  rw [hyperbolicQuadratic_eq_zero_iff_system]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : z 1 * (2 * z 0 + p) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp hfac with hz1 | h2x
    · have hreal : realQuadratic p q (z 0) = 0 := by
        rw [realQuadratic_def]; linear_combination h1 - z 1 * hz1
      rcases (realQuadratic_eq_zero_iff hq (z 0)).mp hreal with hx | hx
      · left; ext <;> simp [hx, hz1]
      · right; left; ext <;> simp [hx, hz1]
    · have hz0 : z 0 = -p / 2 := by linarith
      rw [hz0] at h1
      have hy_sq : z 1 ^ 2 = Real.sqrt (p ^ 2 / 4 - q) ^ 2 := by
        rw [Real.sq_sqrt hq]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
      · right; right; left; ext <;> simp [hz0, hy]
      · right; right; right; ext <;> simp [hz0, hy]
  · rintro (rfl | rfl | rfl | rfl)
    · have hreal := (realQuadratic_eq_zero_iff hq (realRootPos p q)).mpr (Or.inl rfl)
      rw [realQuadratic_def] at hreal
      refine ⟨?_, ?_⟩ <;> simp [hreal]
    · have hreal := (realQuadratic_eq_zero_iff hq (realRootNeg p q)).mpr (Or.inr rfl)
      rw [realQuadratic_def] at hreal
      refine ⟨?_, ?_⟩ <;> simp [hreal]
    · refine ⟨?_, ?_⟩
      · simp only [hyperbolicRoot3_apply_zero, hyperbolicRoot3_apply_one]
        rw [Real.sq_sqrt hq]; ring
      · simp only [hyperbolicRoot3_apply_zero, hyperbolicRoot3_apply_one]; ring
    · refine ⟨?_, ?_⟩
      · simp only [hyperbolicRoot4_apply_zero, hyperbolicRoot4_apply_one]
        rw [neg_sq, Real.sq_sqrt hq]; ring
      · simp only [hyperbolicRoot4_apply_zero, hyperbolicRoot4_apply_one]; ring

/-- Membership of `hyperbolicRoot1 p q` in $C_h^+(x_1)$ when $p < 0$. -/
theorem hyperbolicRoot1_mem_hypHalfCircle {p q : ℝ} (hp : p < 0) :
    hyperbolicRoot1 p q ∈ hypHalfCircle (realRootPos p q) := by
  rw [mem_hypHalfCircle_iff]
  refine ⟨?_, by simp⟩
  rw [hyperbolicRoot1_apply_zero, realRootPos_def]
  linarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]

/-- Membership of `hyperbolicRoot2 p q` in $C_h^+(x_2)$ when $p < 0$, $0 < q$, and
$p^2 / 4 - q \ge 0$. -/
theorem hyperbolicRoot2_mem_hypHalfCircle {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hdisc : p ^ 2 / 4 - q ≥ 0) :
    hyperbolicRoot2 p q ∈ hypHalfCircle (realRootNeg p q) := by
  rw [mem_hypHalfCircle_iff]
  have hpos1 : 0 < realRootPos p q := by
    rw [realRootPos_def]; linarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]
  have hmul : realRootPos p q * realRootNeg p q = q := realRootPos_mul_realRootNeg hdisc
  simp only [hyperbolicRoot2_apply_zero, hyperbolicRoot2_apply_one]
  refine ⟨by nlinarith, by ring⟩

/-- Membership of `hyperbolicRoot3 p q` in $C_h^+(\sqrt{q})$ when $p < 0$, $0 < q$, and
$p^2 / 4 - q \ge 0$. -/
theorem hyperbolicRoot3_mem_hypHalfCircle {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hdisc : p ^ 2 / 4 - q ≥ 0) :
    hyperbolicRoot3 p q ∈ hypHalfCircle (Real.sqrt q) := by
  rw [mem_hypHalfCircle_iff]
  simp only [hyperbolicRoot3_apply_zero, hyperbolicRoot3_apply_one]
  refine ⟨by linarith, ?_⟩
  rw [Real.sq_sqrt hdisc, Real.sq_sqrt hq.le]; ring

/-- Membership of `hyperbolicRoot4 p q` in $C_h^+(\sqrt{q})$ when $p < 0$, $0 < q$, and
$p^2 / 4 - q \ge 0$. -/
theorem hyperbolicRoot4_mem_hypHalfCircle {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hdisc : p ^ 2 / 4 - q ≥ 0) :
    hyperbolicRoot4 p q ∈ hypHalfCircle (Real.sqrt q) := by
  rw [mem_hypHalfCircle_iff]
  simp only [hyperbolicRoot4_apply_zero, hyperbolicRoot4_apply_one, neg_sq]
  refine ⟨by linarith, ?_⟩
  rw [Real.sq_sqrt hdisc, Real.sq_sqrt hq.le]; ring

/-- Placement of all four hyperbolic solutions inside their respective hyperbolic half-circles and
inside `hyperbolicCone` when $p < 0$, $0 < q$, and $p^2 / 4 - q \ge 0$. -/
theorem hyperbolicQuadratic_roots_mem_hyperbolicCone {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hdisc : p ^ 2 / 4 - q ≥ 0) :
    hyperbolicRoot1 p q ∈ hypHalfCircle (realRootPos p q) ∩ hyperbolicCone ∧
      hyperbolicRoot2 p q ∈ hypHalfCircle (realRootNeg p q) ∩ hyperbolicCone ∧
      hyperbolicRoot3 p q ∈ hypHalfCircle (Real.sqrt q) ∩ hyperbolicCone ∧
      hyperbolicRoot4 p q ∈ hypHalfCircle (Real.sqrt q) ∩ hyperbolicCone := by
  have h1 := hyperbolicRoot1_mem_hypHalfCircle (q := q) hp
  have h2 := hyperbolicRoot2_mem_hypHalfCircle hp hq hdisc
  have h3 := hyperbolicRoot3_mem_hypHalfCircle hp hq hdisc
  have h4 := hyperbolicRoot4_mem_hypHalfCircle hp hq hdisc
  have hr1 : 0 < realRootPos p q := by simpa using ((mem_hypHalfCircle_iff _ _).mp h1).1
  have hr2 : 0 < realRootNeg p q := by simpa using ((mem_hypHalfCircle_iff _ _).mp h2).1
  have hrq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  refine ⟨⟨h1, hypHalfCircle_subset_hyperbolicCone hr1 h1⟩,
    ⟨h2, hypHalfCircle_subset_hyperbolicCone hr2 h2⟩,
    ⟨h3, hypHalfCircle_subset_hyperbolicCone hrq h3⟩,
    ⟨h4, hypHalfCircle_subset_hyperbolicCone hrq h4⟩⟩

/-- Sharp characterization of cone membership for all four hyperbolic roots when
$p^2 / 4 - q \ge 0$: all four roots belong to `hyperbolicCone` if and only if $p < 0$ and
$0 < q$. -/
theorem hyperbolicQuadratic_roots_mem_hyperbolicCone_iff {p q : ℝ} (hdisc : p ^ 2 / 4 - q ≥ 0) :
    (hyperbolicRoot1 p q ∈ hyperbolicCone ∧
      hyperbolicRoot2 p q ∈ hyperbolicCone ∧
      hyperbolicRoot3 p q ∈ hyperbolicCone ∧
      hyperbolicRoot4 p q ∈ hyperbolicCone) ↔ p < 0 ∧ 0 < q := by
  constructor
  · rintro ⟨_, _, h3, _⟩
    rw [mem_hyperbolicCone_iff, hyperbolicRoot3_apply_zero, hyperbolicRoot3_apply_one,
      abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    have hp : p < 0 := by linarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]
    have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 < (-p / 2) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (p ^ 2 / 4 - q)]
    rw [Real.sq_sqrt hdisc] at hsq
    have hhalf : (-p / 2) ^ 2 = p ^ 2 / 4 := by ring
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨h1, h2, h3, h4⟩ := hyperbolicQuadratic_roots_mem_hyperbolicCone hp hq hdisc
    exact ⟨h1.2, h2.2, h3.2, h4.2⟩

/-- Pairwise distinctness of the four hyperbolic roots when $p^2 / 4 - q > 0$. -/
theorem hyperbolicQuadratic_roots_pairwise_ne {p q : ℝ} (hdisc : p ^ 2 / 4 - q > 0) :
    hyperbolicRoot1 p q ≠ hyperbolicRoot2 p q ∧
      hyperbolicRoot1 p q ≠ hyperbolicRoot3 p q ∧
      hyperbolicRoot1 p q ≠ hyperbolicRoot4 p q ∧
      hyperbolicRoot2 p q ≠ hyperbolicRoot3 p q ∧
      hyperbolicRoot2 p q ≠ hyperbolicRoot4 p q ∧
      hyperbolicRoot3 p q ≠ hyperbolicRoot4 p q := by
  have hs : 0 < Real.sqrt (p ^ 2 / 4 - q) := Real.sqrt_pos.mpr hdisc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have h0 := congrArg (fun w ↦ w 0) h
    simp only [hyperbolicRoot1_apply_zero, hyperbolicRoot2_apply_zero, realRootPos_def,
      realRootNeg_def] at h0
    linarith
  · have h1 := congrArg (fun w ↦ w 1) h
    simp only [hyperbolicRoot1_apply_one, hyperbolicRoot3_apply_one] at h1; linarith
  · have h1 := congrArg (fun w ↦ w 1) h
    simp only [hyperbolicRoot1_apply_one, hyperbolicRoot4_apply_one] at h1; linarith
  · have h1 := congrArg (fun w ↦ w 1) h
    simp only [hyperbolicRoot2_apply_one, hyperbolicRoot3_apply_one] at h1; linarith
  · have h1 := congrArg (fun w ↦ w 1) h
    simp only [hyperbolicRoot2_apply_one, hyperbolicRoot4_apply_one] at h1; linarith
  · have h1 := congrArg (fun w ↦ w 1) h
    simp only [hyperbolicRoot3_apply_one, hyperbolicRoot4_apply_one] at h1; linarith

end HyperbolicQuadratic

section VectorAlgebras

/-- Vector-space complex plane $\mathfrak{C} = (\mathbb{R}^2, \oplus, \circledast, \cdot,
\mathfrak{o}, \mathbf{1}, I\!I)$. -/
@[ext]
structure CircularPlane : Type where
  /-- Underlying planar vector in `Vec2`. -/
  toVec : Vec2

namespace CircularPlane

/-- Additive identity $\mathfrak{o} = (0, 0)^T$ of `CircularPlane`. -/
instance : Zero CircularPlane := ⟨⟨0⟩⟩

/-- Multiplicative identity $\mathbf{1} = (1, 0)^T$ of `CircularPlane`. -/
instance : One CircularPlane := ⟨⟨unitVec⟩⟩

/-- Vector addition $\oplus$ on `CircularPlane`. -/
instance : Add CircularPlane := ⟨fun z₁ z₂ ↦ ⟨z₁.toVec + z₂.toVec⟩⟩

/-- Additive negation on `CircularPlane`. -/
instance : Neg CircularPlane := ⟨fun z ↦ ⟨-z.toVec⟩⟩

/-- Vector subtraction on `CircularPlane`. -/
instance : Sub CircularPlane := ⟨fun z₁ z₂ ↦ ⟨z₁.toVec - z₂.toVec⟩⟩

/-- Circular vector multiplication $\circledast$ on `CircularPlane`. -/
instance : Mul CircularPlane := ⟨fun z₁ z₂ ↦ ⟨circularMul z₁.toVec z₂.toVec⟩⟩

/-- Real scalar multiplication on `CircularPlane`. -/
instance : SMul ℝ CircularPlane := ⟨fun r z ↦ ⟨r • z.toVec⟩⟩

/-- Natural number cast into `CircularPlane`. -/
instance : NatCast CircularPlane := ⟨fun n ↦ ⟨(n : ℝ) • unitVec⟩⟩

/-- Integer cast into `CircularPlane`. -/
instance : IntCast CircularPlane := ⟨fun n ↦ ⟨(n : ℝ) • unitVec⟩⟩

/-- Underlying vector of `0 : CircularPlane`. -/
@[simp] theorem zero_toVec : (0 : CircularPlane).toVec = 0 := rfl

/-- Underlying vector of `1 : CircularPlane`. -/
@[simp] theorem one_toVec : (1 : CircularPlane).toVec = unitVec := rfl

/-- Underlying vector of `z₁ + z₂` in `CircularPlane`. -/
@[simp] theorem add_toVec (z₁ z₂ : CircularPlane) :
    (z₁ + z₂).toVec = z₁.toVec + z₂.toVec := rfl

/-- Underlying vector of `-z` in `CircularPlane`. -/
@[simp] theorem neg_toVec (z : CircularPlane) : (-z).toVec = -z.toVec := rfl

/-- Underlying vector of `z₁ - z₂` in `CircularPlane`. -/
@[simp] theorem sub_toVec (z₁ z₂ : CircularPlane) :
    (z₁ - z₂).toVec = z₁.toVec - z₂.toVec := rfl

/-- Underlying vector of `z₁ * z₂` in `CircularPlane`. -/
@[simp] theorem mul_toVec (z₁ z₂ : CircularPlane) :
    (z₁ * z₂).toVec = circularMul z₁.toVec z₂.toVec := rfl

/-- Underlying vector of `r • z` in `CircularPlane`. -/
@[simp] theorem smul_toVec (r : ℝ) (z : CircularPlane) : (r • z).toVec = r • z.toVec := rfl

/-- Underlying vector of `(n : ℕ)` cast into `CircularPlane`. -/
@[simp] theorem natCast_toVec (n : ℕ) : (n : CircularPlane).toVec = (n : ℝ) • unitVec := rfl

/-- Underlying vector of `(n : ℤ)` cast into `CircularPlane`. -/
@[simp] theorem intCast_toVec (n : ℤ) : (n : CircularPlane).toVec = (n : ℝ) • unitVec := rfl

/-- Commutative ring structure on `CircularPlane`. -/
instance instCommRing : CommRing CircularPlane where
  add_assoc z₁ z₂ z₃ := by ext <;> simp <;> ring
  zero_add z := by ext <;> simp
  add_zero z := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel z := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg z₁ z₂ := by ext <;> simp [sub_eq_add_neg]
  add_comm z₁ z₂ := by ext <;> simp <;> ring
  left_distrib z₁ z₂ z₃ := by ext <;> simp <;> ring
  right_distrib z₁ z₂ z₃ := by ext <;> simp <;> ring
  zero_mul z := by ext <;> simp
  mul_zero z := by ext <;> simp
  mul_assoc z₁ z₂ z₃ := by ext <;> simp <;> ring
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp [add_smul]
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq, add_smul]
  mul_comm z₁ z₂ := by ext <;> simp <;> ring

/-- Multiplicative inverse on `CircularPlane`. -/
noncomputable instance : Inv CircularPlane where
  inv z :=
    let d := z.toVec 0 ^ 2 + z.toVec 1 ^ 2
    ⟨vec2 (z.toVec 0 / d) (-z.toVec 1 / d)⟩

/-- Division on `CircularPlane`. -/
noncomputable instance : Div CircularPlane := ⟨fun z₁ z₂ ↦ z₁ * z₂⁻¹⟩

/-- Nonnegative rational cast into `CircularPlane`. -/
noncomputable instance : NNRatCast CircularPlane := ⟨fun q ↦ ⟨(q : ℝ) • unitVec⟩⟩

/-- Rational cast into `CircularPlane`. -/
noncomputable instance : RatCast CircularPlane := ⟨fun q ↦ ⟨(q : ℝ) • unitVec⟩⟩

/-- Underlying vector of `z⁻¹` in `CircularPlane`. -/
@[simp] theorem inv_toVec (z : CircularPlane) :
    z⁻¹.toVec =
      vec2 (z.toVec 0 / (z.toVec 0 ^ 2 + z.toVec 1 ^ 2))
        (-z.toVec 1 / (z.toVec 0 ^ 2 + z.toVec 1 ^ 2)) := rfl

/-- Underlying vector of `(q : ℚ≥0)` cast into `CircularPlane`. -/
@[simp] theorem nnratCast_toVec (q : ℚ≥0) :
    (q : CircularPlane).toVec = (q : ℝ) • unitVec := rfl

/-- Underlying vector of `(q : ℚ)` cast into `CircularPlane`. -/
@[simp] theorem ratCast_toVec (q : ℚ) :
    (q : CircularPlane).toVec = (q : ℝ) • unitVec := rfl

private theorem div_unitVec (a b : ℝ) :
    (⟨a • unitVec⟩ : CircularPlane) / ⟨b • unitVec⟩ = ⟨(a / b) • unitVec⟩ := by
  change (⟨a • unitVec⟩ : CircularPlane) * ⟨b • unitVec⟩⁻¹ = ⟨(a / b) • unitVec⟩
  ext
  · simp only [mul_toVec, circularMul_apply_zero, inv_toVec, smul_vec2, unitVec_def, mul_one,
      mul_zero, vec2_zero, vec2_one, neg_zero, zero_div, sub_zero]
    by_cases hb : b = 0
    · simp [hb]
    · field_simp; ring
  · simp

/-- Commutative field structure on `CircularPlane`. -/
noncomputable instance instField : Field CircularPlane where
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun z ↦ z.toVec 0) h; simp at h0⟩
  mul_inv_cancel z hz := by
    have hd : z.toVec 0 ^ 2 + z.toVec 1 ^ 2 ≠ 0 := by
      intro hd0
      have h0 : z.toVec 0 = 0 := sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg (z.toVec 1)]) (sq_nonneg (z.toVec 0)))
      have h1 : z.toVec 1 = 0 := sq_eq_zero_iff.mp
        (le_antisymm (by linarith [sq_nonneg (z.toVec 0)]) (sq_nonneg (z.toVec 1)))
      exact hz (by ext <;> simp [h0, h1])
    ext
    · simp only [mul_toVec, circularMul_apply_zero, inv_toVec, vec2_zero, vec2_one, one_toVec,
        unitVec_zero]
      field_simp; ring
    · simp only [mul_toVec, circularMul_apply_one, inv_toVec, vec2_zero, vec2_one, one_toVec,
        unitVec_one]
      ring
  inv_zero := by ext <;> simp
  nnqsmul q z := ⟨(q : ℝ) • z.toVec⟩
  qsmul q z := ⟨(q : ℝ) • z.toVec⟩
  nnratCast_def q := by
    have hnum : (q.num : CircularPlane) = ⟨(q.num : ℝ) • unitVec⟩ := rfl
    have hden : (q.den : CircularPlane) = ⟨(q.den : ℝ) • unitVec⟩ := rfl
    rw [hnum, hden, div_unitVec]
    ext <;> simp [NNRat.cast_def]
  ratCast_def q := by
    have hnum : (q.num : CircularPlane) = ⟨(q.num : ℝ) • unitVec⟩ := rfl
    have hden : (q.den : CircularPlane) = ⟨(q.den : ℝ) • unitVec⟩ := rfl
    rw [hnum, hden, div_unitVec]
    ext <;> simp [Rat.cast_def]
  nnqsmul_def q z := by
    change (⟨(q : ℝ) • z.toVec⟩ : CircularPlane) = (q : CircularPlane) * z
    ext <;> simp
  qsmul_def q z := by
    change (⟨(q : ℝ) • z.toVec⟩ : CircularPlane) = (q : CircularPlane) * z
    ext <;> simp

/-- Real vector space module structure on `CircularPlane`. -/
instance instModuleReal : Module ℝ CircularPlane where
  one_smul z := by ext <;> simp
  mul_smul r₁ r₂ z := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r z₁ z₂ := by ext <;> simp
  add_smul r₁ r₂ z := by ext <;> simp [add_smul]
  zero_smul z := by ext <;> simp

/-- Real algebra structure on `CircularPlane` via $r \mapsto r \cdot \mathbf{1}$. -/
instance instAlgebraReal : Algebra ℝ CircularPlane where
  algebraMap :=
    { toFun r := ⟨r • unitVec⟩
      map_one' := by ext <;> simp
      map_mul' r₁ r₂ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' r₁ r₂ := by ext <;> simp [add_smul] }
  commutes' r z := mul_comm _ z
  smul_def' r z := by ext <;> simp

/-- Underlying vector of `algebraMap ℝ CircularPlane r`. -/
@[simp] theorem algebraMap_toVec (r : ℝ) :
    (algebraMap ℝ CircularPlane r).toVec = r • unitVec := rfl

/-- Imaginary unit vector $I\!I = (0, 1)^T$ in `CircularPlane`. -/
def I : CircularPlane := ⟨imagVec⟩

/-- Underlying vector of `CircularPlane.I`. -/
@[simp] theorem I_toVec : I.toVec = imagVec := rfl

end CircularPlane

/-- Fundamental identity $I\!I^2 = -\mathbf{1}$ in `CircularPlane`. -/
theorem circularPlane_imag_sq : CircularPlane.I ^ 2 = -1 := by ext <;> simp [sq]

/-- Equivalence between `circularQuadratic p q` and $z^2 + p z + q$ in `CircularPlane`. -/
theorem circularQuadratic_eq_circularPlane (p q : ℝ) (z : CircularPlane) :
    (⟨circularQuadratic p q z.toVec⟩ : CircularPlane) = z ^ 2 + p • z + q • 1 := by
  ext <;> simp [circularQuadratic_def, circularSq_def, sq]

/-- Canonical $\mathbb{R}$-algebra isomorphism `CircularPlane ≃ₐ[ℝ] ℂ`. -/
noncomputable def circularPlaneAlgEquivComplex : CircularPlane ≃ₐ[ℝ] ℂ where
  toFun z := ⟨z.toVec 0, z.toVec 1⟩
  invFun w := ⟨vec2 w.re w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by apply Complex.ext <;> simp
  map_mul' z₁ z₂ := by apply Complex.ext <;> simp
  map_add' z₁ z₂ := by apply Complex.ext <;> simp
  commutes' r := by apply Complex.ext <;> simp

/-- Evaluation of `circularPlaneAlgEquivComplex` on `z : CircularPlane`. -/
@[simp] theorem circularPlaneAlgEquivComplex_apply (z : CircularPlane) :
    circularPlaneAlgEquivComplex z = ⟨z.toVec 0, z.toVec 1⟩ := rfl

/-- Evaluation of `circularPlaneAlgEquivComplex.symm` on `w : ℂ`. -/
@[simp] theorem circularPlaneAlgEquivComplex_symm_apply (w : ℂ) :
    circularPlaneAlgEquivComplex.symm w = ⟨vec2 w.re w.im⟩ := rfl

/-- Real part of `circularPlaneAlgEquivComplex z`. -/
theorem circularPlaneAlgEquivComplex_re (z : CircularPlane) :
    (circularPlaneAlgEquivComplex z).re = z.toVec 0 := rfl

/-- Imaginary part of `circularPlaneAlgEquivComplex z`. -/
theorem circularPlaneAlgEquivComplex_im (z : CircularPlane) :
    (circularPlaneAlgEquivComplex z).im = z.toVec 1 := rfl

/-- `circularPlaneAlgEquivComplex` sends `CircularPlane.I` to `Complex.I`. -/
theorem circularPlaneAlgEquivComplex_I :
    circularPlaneAlgEquivComplex CircularPlane.I = Complex.I := by
  apply Complex.ext <;> simp

/-- `circularPlaneAlgEquivComplex.symm` sends `Complex.I` to `CircularPlane.I`. -/
theorem circularPlaneAlgEquivComplex_symm_I :
    circularPlaneAlgEquivComplex.symm Complex.I = CircularPlane.I := by ext <;> simp

/-- Injectivity of the canonical real embedding `algebraMap ℝ CircularPlane`. -/
theorem circularPlane_algebraMap_injective :
    Function.Injective (algebraMap ℝ CircularPlane) := by
  intro r₁ r₂ h
  have h0 := congrArg (fun z ↦ z.toVec 0) h; simpa using h0

/-- The imaginary unit `CircularPlane.I` does not lie in `Set.range (algebraMap ℝ CircularPlane)`.
-/
theorem circularPlane_I_notMem_range_algebraMap :
    CircularPlane.I ∉ Set.range (algebraMap ℝ CircularPlane) := by
  rintro ⟨r, hr⟩
  have h1 := congrArg (fun z ↦ z.toVec 1) hr; simp at h1

/-- Non-surjectivity of `algebraMap ℝ CircularPlane`: $\mathbb{R}$ embeds as a proper subalgebra
of $\mathfrak{C}$. -/
theorem circularPlane_algebraMap_not_surjective :
    ¬ Function.Surjective (algebraMap ℝ CircularPlane) :=
  fun hsurj ↦ circularPlane_I_notMem_range_algebraMap (hsurj CircularPlane.I)

/-- Canonical $\mathbb{R}$-algebra isomorphism between $\mathbb{R}$ and the image subalgebra
`(Algebra.ofId ℝ CircularPlane).range` inside `CircularPlane`. -/
noncomputable def realAlgEquivCircularPlaneRange :
    ℝ ≃ₐ[ℝ] (Algebra.ofId ℝ CircularPlane).range :=
  AlgEquiv.ofInjective (Algebra.ofId ℝ CircularPlane) circularPlane_algebraMap_injective

/-- Properness of the embedded copy `(Algebra.ofId ℝ CircularPlane).range` of $\mathbb{R}$
inside `CircularPlane`: $\mathbb{R}$ is isomorphic to a proper subalgebra (and subspace) of
$\mathfrak{C}$. -/
theorem circularPlane_range_ne_top : (Algebra.ofId ℝ CircularPlane).range ≠ ⊤ := by
  intro htop
  have hmem : CircularPlane.I ∈ (Algebra.ofId ℝ CircularPlane).range := by
    rw [htop]
    trivial
  rw [AlgHom.mem_range] at hmem
  exact circularPlane_I_notMem_range_algebraMap hmem

/-- Vector-space hyperbolic plane $\mathfrak{H} = (\mathbb{R}^2, \oplus, \textcircled{h}, \cdot,
\mathfrak{o}, \mathbf{1}, I\!I)$. -/
@[ext]
structure HyperbolicPlane : Type where
  /-- Underlying planar vector in `Vec2`. -/
  toVec : Vec2

namespace HyperbolicPlane

/-- Additive identity $\mathfrak{o} = (0, 0)^T$ of `HyperbolicPlane`. -/
instance : Zero HyperbolicPlane := ⟨⟨0⟩⟩

/-- Multiplicative identity $\mathbf{1} = (1, 0)^T$ of `HyperbolicPlane`. -/
instance : One HyperbolicPlane := ⟨⟨unitVec⟩⟩

/-- Vector addition $\oplus$ on `HyperbolicPlane`. -/
instance : Add HyperbolicPlane := ⟨fun z₁ z₂ ↦ ⟨z₁.toVec + z₂.toVec⟩⟩

/-- Additive negation on `HyperbolicPlane`. -/
instance : Neg HyperbolicPlane := ⟨fun z ↦ ⟨-z.toVec⟩⟩

/-- Vector subtraction on `HyperbolicPlane`. -/
instance : Sub HyperbolicPlane := ⟨fun z₁ z₂ ↦ ⟨z₁.toVec - z₂.toVec⟩⟩

/-- Hyperbolic vector multiplication $\textcircled{h}$ on `HyperbolicPlane`. -/
instance : Mul HyperbolicPlane := ⟨fun z₁ z₂ ↦ ⟨hyperbolicMul z₁.toVec z₂.toVec⟩⟩

/-- Real scalar multiplication on `HyperbolicPlane`. -/
instance : SMul ℝ HyperbolicPlane := ⟨fun r z ↦ ⟨r • z.toVec⟩⟩

/-- Natural number cast into `HyperbolicPlane`. -/
instance : NatCast HyperbolicPlane := ⟨fun n ↦ ⟨(n : ℝ) • unitVec⟩⟩

/-- Integer cast into `HyperbolicPlane`. -/
instance : IntCast HyperbolicPlane := ⟨fun n ↦ ⟨(n : ℝ) • unitVec⟩⟩

/-- Underlying vector of `0 : HyperbolicPlane`. -/
@[simp] theorem zero_toVec : (0 : HyperbolicPlane).toVec = 0 := rfl

/-- Underlying vector of `1 : HyperbolicPlane`. -/
@[simp] theorem one_toVec : (1 : HyperbolicPlane).toVec = unitVec := rfl

/-- Underlying vector of `z₁ + z₂` in `HyperbolicPlane`. -/
@[simp] theorem add_toVec (z₁ z₂ : HyperbolicPlane) :
    (z₁ + z₂).toVec = z₁.toVec + z₂.toVec := rfl

/-- Underlying vector of `-z` in `HyperbolicPlane`. -/
@[simp] theorem neg_toVec (z : HyperbolicPlane) : (-z).toVec = -z.toVec := rfl

/-- Underlying vector of `z₁ - z₂` in `HyperbolicPlane`. -/
@[simp] theorem sub_toVec (z₁ z₂ : HyperbolicPlane) :
    (z₁ - z₂).toVec = z₁.toVec - z₂.toVec := rfl

/-- Underlying vector of `z₁ * z₂` in `HyperbolicPlane`. -/
@[simp] theorem mul_toVec (z₁ z₂ : HyperbolicPlane) :
    (z₁ * z₂).toVec = hyperbolicMul z₁.toVec z₂.toVec := rfl

/-- Underlying vector of `r • z` in `HyperbolicPlane`. -/
@[simp] theorem smul_toVec (r : ℝ) (z : HyperbolicPlane) : (r • z).toVec = r • z.toVec := rfl

/-- Underlying vector of `(n : ℕ)` cast into `HyperbolicPlane`. -/
@[simp] theorem natCast_toVec (n : ℕ) : (n : HyperbolicPlane).toVec = (n : ℝ) • unitVec := rfl

/-- Underlying vector of `(n : ℤ)` cast into `HyperbolicPlane`. -/
@[simp] theorem intCast_toVec (n : ℤ) : (n : HyperbolicPlane).toVec = (n : ℝ) • unitVec := rfl

/-- Commutative ring structure on `HyperbolicPlane`. -/
instance instCommRing : CommRing HyperbolicPlane where
  add_assoc z₁ z₂ z₃ := by ext <;> simp <;> ring
  zero_add z := by ext <;> simp
  add_zero z := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel z := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg z₁ z₂ := by ext <;> simp [sub_eq_add_neg]
  add_comm z₁ z₂ := by ext <;> simp <;> ring
  left_distrib z₁ z₂ z₃ := by ext <;> simp <;> ring
  right_distrib z₁ z₂ z₃ := by ext <;> simp <;> ring
  zero_mul z := by ext <;> simp
  mul_zero z := by ext <;> simp
  mul_assoc z₁ z₂ z₃ := by ext <;> simp <;> ring
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp [add_smul]
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq, add_smul]
  mul_comm z₁ z₂ := by ext <;> simp <;> ring

/-- Real vector space module structure on `HyperbolicPlane`. -/
instance instModuleReal : Module ℝ HyperbolicPlane where
  one_smul z := by ext <;> simp
  mul_smul r₁ r₂ z := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r z₁ z₂ := by ext <;> simp
  add_smul r₁ r₂ z := by ext <;> simp [add_smul]
  zero_smul z := by ext <;> simp

/-- Real algebra structure on `HyperbolicPlane` via $r \mapsto r \cdot \mathbf{1}$. -/
instance instAlgebraReal : Algebra ℝ HyperbolicPlane where
  algebraMap :=
    { toFun r := ⟨r • unitVec⟩
      map_one' := by ext <;> simp
      map_mul' r₁ r₂ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' r₁ r₂ := by ext <;> simp [add_smul] }
  commutes' r z := mul_comm _ z
  smul_def' r z := by ext <;> simp

/-- Underlying vector of `algebraMap ℝ HyperbolicPlane r`. -/
@[simp] theorem algebraMap_toVec (r : ℝ) :
    (algebraMap ℝ HyperbolicPlane r).toVec = r • unitVec := rfl

/-- Hyperbolic unit vector $I\!I = (0, 1)^T$ in `HyperbolicPlane`. -/
def J : HyperbolicPlane := ⟨imagVec⟩

/-- Underlying vector of `HyperbolicPlane.J`. -/
@[simp] theorem J_toVec : J.toVec = imagVec := rfl

end HyperbolicPlane

/-- Fundamental identity $I\!I^2 = \mathbf{1}$ in `HyperbolicPlane`. -/
theorem hyperbolicPlane_imag_sq : HyperbolicPlane.J ^ 2 = 1 := by ext <;> simp [sq]

/-- Zero-divisor identity $(I\!I - \mathbf{1}) \cdot (I\!I + \mathbf{1}) = \mathfrak{o}$ in
`HyperbolicPlane`. -/
theorem hyperbolicPlane_zero_divisor :
    (HyperbolicPlane.J - 1) * (HyperbolicPlane.J + 1) = 0 := by ext <;> simp

/-- Equivalence between `hyperbolicQuadratic p q` and $z^2 + p z + q$ in `HyperbolicPlane`. -/
theorem hyperbolicQuadratic_eq_hyperbolicPlane (p q : ℝ) (z : HyperbolicPlane) :
    (⟨hyperbolicQuadratic p q z.toVec⟩ : HyperbolicPlane) = z ^ 2 + p • z + q • 1 := by
  ext <;> simp [hyperbolicQuadratic_def, hyperbolicSq_def, sq]

/-- Canonical $\mathbb{R}$-algebra isomorphism `HyperbolicPlane ≃ₐ[ℝ] QuadraticAlgebra ℝ 1 0`.
-/
noncomputable def hyperbolicPlaneAlgEquivQuadratic :
    HyperbolicPlane ≃ₐ[ℝ] QuadraticAlgebra ℝ 1 0 where
  toFun z := ⟨z.toVec 0, z.toVec 1⟩
  invFun w := ⟨vec2 w.re w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  map_mul' z₁ z₂ := by ext <;> simp
  map_add' z₁ z₂ := by ext <;> simp
  commutes' r := by rw [QuadraticAlgebra.algebraMap_eq]; ext <;> simp

/-- Evaluation of `hyperbolicPlaneAlgEquivQuadratic` on `z : HyperbolicPlane`. -/
@[simp] theorem hyperbolicPlaneAlgEquivQuadratic_apply (z : HyperbolicPlane) :
    hyperbolicPlaneAlgEquivQuadratic z = ⟨z.toVec 0, z.toVec 1⟩ := rfl

/-- Evaluation of `hyperbolicPlaneAlgEquivQuadratic.symm` on `w : QuadraticAlgebra ℝ 1 0`. -/
@[simp] theorem hyperbolicPlaneAlgEquivQuadratic_symm_apply (w : QuadraticAlgebra ℝ 1 0) :
    hyperbolicPlaneAlgEquivQuadratic.symm w = ⟨vec2 w.re w.im⟩ := rfl

/-- First coordinate of `hyperbolicPlaneAlgEquivQuadratic z`. -/
theorem hyperbolicPlaneAlgEquivQuadratic_re (z : HyperbolicPlane) :
    (hyperbolicPlaneAlgEquivQuadratic z).re = z.toVec 0 := rfl

/-- Second coordinate of `hyperbolicPlaneAlgEquivQuadratic z`. -/
theorem hyperbolicPlaneAlgEquivQuadratic_im (z : HyperbolicPlane) :
    (hyperbolicPlaneAlgEquivQuadratic z).im = z.toVec 1 := rfl

/-- `hyperbolicPlaneAlgEquivQuadratic` sends `HyperbolicPlane.J` to `QuadraticAlgebra.omega`. -/
theorem hyperbolicPlaneAlgEquivQuadratic_J :
    hyperbolicPlaneAlgEquivQuadratic HyperbolicPlane.J = QuadraticAlgebra.omega := by
  ext <;> simp

/-- `hyperbolicPlaneAlgEquivQuadratic.symm` sends `QuadraticAlgebra.omega` to
`HyperbolicPlane.J`. -/
theorem hyperbolicPlaneAlgEquivQuadratic_symm_omega :
    hyperbolicPlaneAlgEquivQuadratic.symm QuadraticAlgebra.omega = HyperbolicPlane.J := by
  ext <;> simp

/-- Injectivity of the canonical real embedding `algebraMap ℝ HyperbolicPlane`. -/
theorem hyperbolicPlane_algebraMap_injective :
    Function.Injective (algebraMap ℝ HyperbolicPlane) := by
  intro r₁ r₂ h
  have h0 := congrArg (fun z ↦ z.toVec 0) h; simpa using h0

/-- Non-surjectivity of `algebraMap ℝ HyperbolicPlane`: $\mathbb{R}$ embeds as a proper
subalgebra of $\mathfrak{H}$. -/
theorem hyperbolicPlane_algebraMap_not_surjective :
    ¬ Function.Surjective (algebraMap ℝ HyperbolicPlane) := by
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj HyperbolicPlane.J
  have h1 := congrArg (fun z ↦ z.toVec 1) hr; simp at h1

end VectorAlgebras

section NonVacuityWitnesses

/-- Benchmark sanity check: $z^{\textcircled{h} 2} \oplus (-5) \cdot z \oplus 4 \cdot \mathbf{1}
= \mathfrak{o}$ has four distinct solutions $(4, 0)^T$, $(1, 0)^T$, $(5/2, 3/2)^T$, and
$(5/2, -3/2)^T$. -/
theorem hyperbolicQuadratic_neg_five_four_eq_zero_iff (z : Vec2) :
    hyperbolicQuadratic (-5) 4 z = 0 ↔
      z = vec2 4 0 ∨ z = vec2 1 0 ∨ z = vec2 (5 / 2) (3 / 2) ∨ z = vec2 (5 / 2) (-3 / 2) := by
  have hdisc : (-5 : ℝ) ^ 2 / 4 - 4 ≥ 0 := by norm_num
  rw [hyperbolicQuadratic_eq_zero_iff_of_discrim_nonneg hdisc z]
  have hsqrt : Real.sqrt ((-5 : ℝ) ^ 2 / 4 - 4) = 3 / 2 := by
    have hsq : (-5 : ℝ) ^ 2 / 4 - 4 = (3 / 2) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hr1 : hyperbolicRoot1 (-5) 4 = vec2 4 0 := by
    ext
    · simp only [hyperbolicRoot1_apply_zero, realRootPos_def, hsqrt, vec2_zero]; norm_num
    · simp
  have hr2 : hyperbolicRoot2 (-5) 4 = vec2 1 0 := by
    ext
    · simp only [hyperbolicRoot2_apply_zero, realRootNeg_def, hsqrt, vec2_zero]; norm_num
    · simp
  have hr3 : hyperbolicRoot3 (-5) 4 = vec2 (5 / 2) (3 / 2) := by
    rw [hyperbolicRoot3_def, hsqrt]; ext <;> simp
  have hr4 : hyperbolicRoot4 (-5) 4 = vec2 (5 / 2) (-3 / 2) := by
    rw [hyperbolicRoot4_def, hsqrt]; ext
    · simp
    · simp; ring
  rw [hr1, hr2, hr3, hr4]

/-- Joint intended-domain non-vacuity witnesses across both positive-discriminant and
negative-discriminant regimes: for $(p_1, q_1) = (-5, 4)$ there are four distinct hyperbolic
solutions in `hyperbolicCone` and zero non-real circular solutions, while for $(p_2, q_2) = (2, 5)$
there are two distinct non-real circular solutions on `euclidCircle (Real.sqrt 5)` and zero
hyperbolic solutions. -/
theorem exists_joint_circular_and_hyperbolic_witnesses :
    ∃ (p₁ q₁ p₂ q₂ : ℝ) (z₁ z₂ z₃ z₄ w₁ w₂ : Vec2),
      (p₁ < 0 ∧ 0 < q₁ ∧ p₁ ^ 2 / 4 - q₁ > 0) ∧
      (z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₁ ≠ z₄ ∧ z₂ ≠ z₃ ∧ z₂ ≠ z₄ ∧ z₃ ≠ z₄) ∧
      (hyperbolicQuadratic p₁ q₁ z₁ = 0 ∧ hyperbolicQuadratic p₁ q₁ z₂ = 0 ∧
        hyperbolicQuadratic p₁ q₁ z₃ = 0 ∧ hyperbolicQuadratic p₁ q₁ z₄ = 0) ∧
      (z₁ ∈ hyperbolicCone ∧ z₂ ∈ hyperbolicCone ∧
        z₃ ∈ hyperbolicCone ∧ z₄ ∈ hyperbolicCone) ∧
      (∀ z : Vec2, circularQuadratic p₁ q₁ z = 0 → z 1 = 0) ∧
      (q₂ - p₂ ^ 2 / 4 > 0) ∧
      (w₁ ≠ w₂ ∧ w₁ 1 ≠ 0 ∧ w₂ 1 ≠ 0) ∧
      (circularQuadratic p₂ q₂ w₁ = 0 ∧ circularQuadratic p₂ q₂ w₂ = 0) ∧
      (w₁ ∈ euclidCircle (Real.sqrt q₂) ∧ w₂ ∈ euclidCircle (Real.sqrt q₂)) ∧
      (∀ z : Vec2, hyperbolicQuadratic p₂ q₂ z ≠ 0) := by
  refine ⟨-5, 4, 2, 5, vec2 4 0, vec2 1 0, vec2 (5 / 2) (3 / 2), vec2 (5 / 2) (-3 / 2),
    vec2 (-1) 2, vec2 (-1) (-2), ?_⟩
  have hdisc1_pos : (-5 : ℝ) ^ 2 / 4 - 4 > 0 := by norm_num
  have hdisc2_neg : (5 : ℝ) - 2 ^ 2 / 4 > 0 := by norm_num
  refine ⟨⟨by norm_num, by norm_num, hdisc1_pos⟩, ?_, ?_, ?_, ?_, hdisc2_neg, ?_, ?_, ?_,
    hyperbolicQuadratic_ne_zero_of_discrim_neg hdisc2_neg⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrArg (fun w ↦ w 0) h; simp at h0
    · intro h; have h0 := congrArg (fun w ↦ w 0) h; simp at h0; linarith
    · intro h; have h0 := congrArg (fun w ↦ w 0) h; simp at h0; linarith
    · intro h; have h0 := congrArg (fun w ↦ w 0) h; simp at h0; linarith
    · intro h; have h0 := congrArg (fun w ↦ w 0) h; simp at h0; linarith
    · intro h; have h1 := congrArg (fun w ↦ w 1) h; simp at h1; linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [hyperbolicQuadratic_neg_five_four_eq_zero_iff] <;> simp
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_hyperbolicCone_iff] <;> simp <;> norm_num
  · intro z hz
    rw [circularQuadratic_eq_zero_iff_of_discrim_nonneg hdisc1_pos.le z] at hz
    rcases hz with rfl | rfl <;> simp
  · refine ⟨?_, by simp, by simp⟩
    intro h
    have h1 := congrArg (fun w ↦ w 1) h; simp at h1; linarith
  · refine ⟨?_, ?_⟩ <;> rw [circularQuadratic_two_five_eq_zero_iff] <;> simp
  · refine ⟨?_, ?_⟩ <;> rw [mem_euclidCircle_iff, Real.sq_sqrt (by norm_num)] <;> simp <;> norm_num

end NonVacuityWitnesses

end Papers.arxiv_2506_20429

end
