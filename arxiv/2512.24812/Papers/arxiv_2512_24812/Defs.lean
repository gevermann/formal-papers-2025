module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Four Collapsing One-Dimensional Particles: Model and Spherical Billiard Domains

Core carriers, two-particle inelastic scattering, four-particle relative collision matrices,
geometric $\mathfrak{b}$-to-$\mathfrak{b}$ algorithm, and spherical billiard domains for
Roberto Castorrini and Théophile Dolmaire, *Four collapsing one-dimensional particles: a dynamical
system approach of the spherical billiard reduction*, `arXiv:2512.24812v2` (under standard Lean
axioms).

## Main declarations

- **Three-dimensional Euclidean helpers**: `CollisionType`, `BranchSymbol`, `BranchSymbol.swap13`,
  `Vec3`, `vec3Mk`, `euclidCross`, `matAct`, `norm_sq_eq_sum`, `inner_eq_sum`.
- **Two-particle scattering and four-particle relative dynamics**: `restitutionAlpha`,
  `scatterVel`, `relDiff`, `freeTransportPos`, `scatterFourVel`, `collMatrixA`, `collMatrixB`,
  `collMatrixC`, `collMatrix`, `revMatrixJ`, `relDiff_scatterFourVel`,
  `collMatrixA_mul_collMatrixC`.
- **Spherical parameterization and algorithmic $\mathfrak{b}$-to-$\mathfrak{b}$ map**:
  `basisEx`, `basisEy`, `basisEz`, `contactBasis`, `initPosAngle`, `initVelAngle`, `velCosPhi`,
  `algoStep`, `algoBToB`, `algoSphericalBToB`.
- **Billiard domains and regular loci**: `quadrantCone`, `openQuadrantCone`, `billiardDomainX`,
  `posBilliardDomainX`, `regularBilliardLocus`, `strictRegularBilliardLocus`.

## Source correspondence

- Section 2.1: `\label{EQUATScattering}` (`scatterVel`),
  `\label{EQUATFreeTransp}` (`freeTransportPos`), `\label{EQUATCollision__Law_}` and
  `\label{EQUATCollision_Matri}` (`collMatrixA`, `collMatrixB`, `collMatrixC`, `collMatrix`),
  `\label{EQUATDefinAlpha}` (`restitutionAlpha`).
- Section 2.3: `\label{EQUATParamInitiaDataAngle}`
  (`initPosAngle`, `initVelAngle`) and Definition 2.1 `\label{DEFIN_Map_b_2_b__P__}`
  (`algoStep`, `algoBToB`, `algoSphericalBToB`).
- Section 3: Definition 3.2
  `\label{EQUATDefinDomai_X_P_}` (`billiardDomainX`, `regularBilliardLocus`,
  `strictRegularBilliardLocus`).
- Section 4: `\label{EQUATDefin__J__}` (`revMatrixJ`).
- Section 6: velocity-angle cosine (`velCosPhi`).

## Formalization Notes

None in the definitions of this module.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_24812

/-- Adjacent-pair binary collision types $\mathfrak{a}$, $\mathfrak{b}$, $\mathfrak{c}$ for four
ordered particles on a line, corresponding to pairs $(1, 2)$, $(2, 3)$, and $(3, 4)$. -/
inductive CollisionType : Type
  | a | b | c
  deriving DecidableEq, Repr

/-- Finite enumeration of the three adjacent-pair binary collision types. -/
instance instFintypeCollisionType : Fintype CollisionType where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Ternary symbolic alphabet $\{1, 2, 3\}$ indexing the three linear branches $P_1$, $P_2$, $P_3$
of the $\mathfrak{b}$-to-$\mathfrak{b}$ mapping. -/
inductive BranchSymbol : Type
  | one | two | three
  deriving DecidableEq, Repr

/-- Finite enumeration of the three symbolic branches. -/
instance instFintypeBranchSymbol : Fintype BranchSymbol where
  elems := {.one, .two, .three}
  complete x := by cases x <;> simp

/-- Particle-reversal involution on `BranchSymbol` exchanging `one` ($\mathfrak{ab}$) and `three`
($\mathfrak{cb}$) while fixing `two` ($\mathfrak{acb} / \mathfrak{cab}$). -/
def BranchSymbol.swap13 : BranchSymbol → BranchSymbol
  | .one => .three | .two => .two | .three => .one
@[simp, grind =] theorem BranchSymbol.swap13_one : BranchSymbol.one.swap13 = .three := rfl
@[simp, grind =] theorem BranchSymbol.swap13_two : BranchSymbol.two.swap13 = .two := rfl
@[simp, grind =] theorem BranchSymbol.swap13_three : BranchSymbol.three.swap13 = .one := rfl
@[simp, grind =] theorem BranchSymbol.swap13_swap13 (s : BranchSymbol) : s.swap13.swap13 = s := by
  cases s <;> rfl

noncomputable section

/-! ### Three-dimensional Euclidean space helpers -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$ equipped with the $L^2$ inner product
and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)
/-- Construct a vector $(x, y, z) \in \mathbb{R}^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3Mk (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
theorem vec3Mk_def (x y z : ℝ) : vec3Mk x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp] theorem ofLp_vec3Mk (x y z : ℝ) : (vec3Mk x y z).ofLp = ![x, y, z] := rfl
@[simp, grind =] theorem vec3Mk_apply_zero (x y z : ℝ) : vec3Mk x y z 0 = x := rfl
@[simp, grind =] theorem vec3Mk_apply_one (x y z : ℝ) : vec3Mk x y z 1 = y := rfl
@[simp, grind =] theorem vec3Mk_apply_two (x y z : ℝ) : vec3Mk x y z 2 = z := rfl
/-- Coordinatewise extensionality for vectors in `EuclideanSpace ℝ (Fin 3)`. -/
theorem vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` is built from its three coordinates. -/
theorem vec3_eq_vec3Mk (u : EuclideanSpace ℝ (Fin 3)) : u = vec3Mk (u 0) (u 1) (u 2) :=
  vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_zero : vec3Mk 0 0 0 = 0 := vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_neg (x y z : ℝ) : -vec3Mk x y z = vec3Mk (-x) (-y) (-z) :=
  vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk x₁ y₁ z₁ + vec3Mk x₂ y₂ z₂ = vec3Mk (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Mk x₁ y₁ z₁ - vec3Mk x₂ y₂ z₂ = vec3Mk (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_smul (c x y z : ℝ) :
    c • vec3Mk x y z = vec3Mk (c * x) (c * y) (c * z) := vec3_ext rfl rfl rfl
@[simp, grind =] theorem vec3Mk_eq_zero_iff (x y z : ℝ) :
    vec3Mk x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hx, hy, hz⟩ ↦ by simp [hx, hy, hz]⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h

/-- Squared Euclidean norm in $\mathbb{R}^3$ as the sum of squared coordinates. -/
theorem norm_sq_eq_sum (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Real Euclidean inner product in $\mathbb{R}^3$ as the sum of coordinate products. -/
theorem inner_eq_sum (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Euclidean cross product $u \wedge v$ on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)
theorem euclidCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl

/-- Explicit coordinate formula for `euclidCross`. -/
theorem euclidCross_eq_vec3Mk (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v =
      vec3Mk (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := rfl
@[simp, grind =] theorem euclidCross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem euclidCross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem euclidCross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
@[simp, grind =] theorem euclidCross_self (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u u = 0 := by apply vec3_ext <;> simp <;> ring

/-- Anticommutativity of the Euclidean cross product. -/
theorem euclidCross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross v u = -euclidCross u v := by apply vec3_ext <;> simp <;> ring
@[simp, grind =] theorem euclidCross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (-u) v = -euclidCross u v := by apply vec3_ext <;> simp <;> ring
@[simp, grind =] theorem euclidCross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (-v) = -euclidCross u v := by apply vec3_ext <;> simp <;> ring
@[simp, grind =] theorem euclidCross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (c • u) v = c • euclidCross u v := by apply vec3_ext <;> simp <;> ring
@[simp, grind =] theorem euclidCross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u (c • v) = c • euclidCross u v := by apply vec3_ext <;> simp <;> ring
@[simp, grind =] theorem inner_self_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, euclidCross u v⟫ = 0 := by
  rw [inner_eq_sum]; simp only [euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two]; ring
@[simp, grind =] theorem inner_euclidCross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, euclidCross u v⟫ = 0 := by
  rw [inner_eq_sum]; simp only [euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two]; ring

/-- Action of a $3 \times 3$ real matrix on `EuclideanSpace ℝ (Fin 3)`. -/
def matAct (M : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (M *ᵥ u.ofLp)
theorem matAct_def (M : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M u = WithLp.toLp 2 (M *ᵥ u.ofLp) := rfl
@[simp] theorem ofLp_matAct (M : Matrix (Fin 3) (Fin 3) ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (matAct M u).ofLp = M *ᵥ u.ofLp := rfl
@[simp, grind =] theorem matAct_apply_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M u 0 = M 0 0 * u 0 + M 0 1 * u 1 + M 0 2 * u 2 := by
  simp [matAct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem matAct_apply_one (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M u 1 = M 1 0 * u 0 + M 1 1 * u 1 + M 1 2 * u 2 := by
  simp [matAct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem matAct_apply_two (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M u 2 = M 2 0 * u 0 + M 2 1 * u 1 + M 2 2 * u 2 := by
  simp [matAct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp, grind =] theorem matAct_one (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (1 : Matrix (Fin 3) (Fin 3) ℝ) u = u := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_mul (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (M * N) u = matAct M (matAct N u) := by ext i; simp [matAct, Matrix.mulVec_mulVec]
@[simp, grind =] theorem matAct_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matAct M 0 = 0 := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_zero_left (u : EuclideanSpace ℝ (Fin 3)) :
    matAct (0 : Matrix (Fin 3) (Fin 3) ℝ) u = 0 := by ext i; simp [matAct]
@[simp, grind =] theorem matAct_neg (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M (-u) = -matAct M u := by ext i; simp [matAct, Matrix.mulVec_neg]
@[simp, grind =] theorem matAct_add (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    matAct M (u + v) = matAct M u + matAct M v := by ext i; simp [matAct, Matrix.mulVec_add]
@[simp, grind =] theorem matAct_sub (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    matAct M (u - v) = matAct M u - matAct M v := by ext i; simp [matAct, Matrix.mulVec_sub]
@[simp, grind =] theorem matAct_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    matAct M (a • u) = a • matAct M u := by ext i; simp [matAct, Matrix.mulVec_smul]

/-- Linearity of `matAct` on linear combinations $a u + b v$. -/
@[grind =] theorem matAct_linear_comb (M : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    matAct M (a • u + b • v) = a • matAct M u + b • matAct M v := by
  rw [matAct_add, matAct_smul, matAct_smul]

/-- A matrix with nonzero determinant maps nonzero vectors in $\mathbb{R}^3$ to nonzero vectors. -/
theorem matAct_ne_zero_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hM : M.det ≠ 0) (hu : u ≠ 0) :
    matAct M u ≠ 0 := by
  intro h0
  have hInv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hu0 : u = 0 := by
    calc
      u = matAct (M⁻¹ * M) u := by rw [hInv, matAct_one]
      _ = matAct M⁻¹ (matAct M u) := matAct_mul M⁻¹ M u
      _ = 0 := by rw [h0, matAct_zero]
  exact hu hu0

/-! ### Two-particle inelastic scattering and four-particle relative coordinates -/

/-- Auxiliary restitution parameter $\alpha = (r + 1) / 2$. -/
def restitutionAlpha (r : ℝ) : ℝ := (r + 1) / 2

theorem restitutionAlpha_def (r : ℝ) : restitutionAlpha r = (r + 1) / 2 := rfl

/-- Positivity of $\alpha = (r + 1) / 2$ whenever $-1 < r$. -/
theorem restitutionAlpha_pos {r : ℝ} (hr : -1 < r) : 0 < restitutionAlpha r := by
  rw [restitutionAlpha_def]; linarith

/-- Nonnegativity of $\alpha = (r + 1) / 2$ whenever $-1 \leq r$. -/
theorem restitutionAlpha_nonneg {r : ℝ} (hr : -1 ≤ r) : 0 ≤ restitutionAlpha r := by
  rw [restitutionAlpha_def]; linarith

@[simp, grind =] theorem restitutionAlpha_one : restitutionAlpha 1 = 1 := by
  norm_num [restitutionAlpha]
@[simp, grind =] theorem restitutionAlpha_zero : restitutionAlpha 0 = 1 / 2 := by
  norm_num [restitutionAlpha]

/-- Post-collisional velocity pair $(v', v_*')$ for two identical one-dimensional particles
colliding with restitution coefficient $r$ and pre-collisional velocities $(v, v_*)$. -/
def scatterVel (r v vStar : ℝ) : ℝ × ℝ :=
  ((1 - r) / 2 * v + (1 + r) / 2 * vStar, (1 + r) / 2 * v + (1 - r) / 2 * vStar)

theorem scatterVel_def (r v vStar : ℝ) :
    scatterVel r v vStar =
      ((1 - r) / 2 * v + (1 + r) / 2 * vStar, (1 + r) / 2 * v + (1 - r) / 2 * vStar) := rfl
@[simp, grind =] theorem scatterVel_fst (r v vStar : ℝ) :
    (scatterVel r v vStar).1 = (1 - r) / 2 * v + (1 + r) / 2 * vStar := rfl
@[simp, grind =] theorem scatterVel_snd (r v vStar : ℝ) :
    (scatterVel r v vStar).2 = (1 + r) / 2 * v + (1 - r) / 2 * vStar := rfl

/-- Difference form of the first post-collisional velocity: $v' = v - \frac{1 + r}{2}(v - v_*)$. -/
theorem scatterVel_fst_eq_sub (r v vStar : ℝ) :
    (scatterVel r v vStar).1 = v - (1 + r) / 2 * (v - vStar) := by rw [scatterVel_fst]; ring

/-- Difference form of the second post-collisional velocity:
$v_*' = v_* + \frac{1 + r}{2}(v - v_*)$. -/
theorem scatterVel_snd_eq_add (r v vStar : ℝ) :
    (scatterVel r v vStar).2 = vStar + (1 + r) / 2 * (v - vStar) := by rw [scatterVel_snd]; ring

/-- Momentum conservation in a binary collision: $v' + v_*' = v + v_*$. -/
@[grind =] theorem scatterVel_add (r v vStar : ℝ) :
    (scatterVel r v vStar).1 + (scatterVel r v vStar).2 = v + vStar := by
  rw [scatterVel_fst, scatterVel_snd]; ring

/-- Relative-velocity reflection and contraction: $v' - v_*' = -r (v - v_*)$. -/
@[grind =] theorem scatterVel_sub (r v vStar : ℝ) :
    (scatterVel r v vStar).1 - (scatterVel r v vStar).2 = -r * (v - vStar) := by
  rw [scatterVel_fst, scatterVel_snd]; ring

/-- Exact kinetic-energy change in a binary collision with restitution coefficient $r$:
$\frac{v'^2 + v_*'^2}{2} - \frac{v^2 + v_*^2}{2} = -\frac{1 - r^2}{4}(v - v_*)^2$. -/
theorem scatterVel_kinetic_energy_sub (r v vStar : ℝ) :
    ((scatterVel r v vStar).1 ^ 2 + (scatterVel r v vStar).2 ^ 2) / 2 - (v ^ 2 + vStar ^ 2) / 2 =
      -(1 - r ^ 2) / 4 * (v - vStar) ^ 2 := by rw [scatterVel_fst, scatterVel_snd]; ring

/-- Kinetic-energy dissipation in a binary collision when $r \in [0, 1]$. -/
theorem scatterVel_kinetic_energy_nonpos {r : ℝ} (hr : r ∈ Set.Icc 0 1) (v vStar : ℝ) :
    ((scatterVel r v vStar).1 ^ 2 + (scatterVel r v vStar).2 ^ 2) / 2 -
        (v ^ 2 + vStar ^ 2) / 2 ≤ 0 := by
  rw [scatterVel_kinetic_energy_sub]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hsq : 0 ≤ (v - vStar) ^ 2 := sq_nonneg (v - vStar); nlinarith

@[simp, grind =] theorem scatterVel_one (v vStar : ℝ) : scatterVel 1 v vStar = (vStar, v) := by
  ext <;> simp [scatterVel]

/-- Conservation of kinetic energy in the elastic regime $r = 1$. -/
theorem scatterVel_one_kinetic_energy (v vStar : ℝ) :
    ((scatterVel 1 v vStar).1 ^ 2 + (scatterVel 1 v vStar).2 ^ 2) / 2 =
      (v ^ 2 + vStar ^ 2) / 2 := by simp [add_comm]

/-- Coalescence of post-collisional velocities in the sticky regime $r = 0$. -/
theorem scatterVel_zero_fst_eq_snd (v vStar : ℝ) :
    (scatterVel 0 v vStar).1 = (scatterVel 0 v vStar).2 := by simp [scatterVel]

/-- Relative coordinate vector $(x_2 - x_1, x_3 - x_2, x_4 - x_3) \in \mathbb{R}^3$ of a
four-particle configuration $x : \mathrm{Fin}\,4 \to \mathbb{R}$. -/
def relDiff (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (x 1 - x 0) (x 2 - x 1) (x 3 - x 2)

theorem relDiff_def (x : Fin 4 → ℝ) : relDiff x = vec3Mk (x 1 - x 0) (x 2 - x 1) (x 3 - x 2) := rfl
@[simp, grind =] theorem relDiff_apply_zero (x : Fin 4 → ℝ) : relDiff x 0 = x 1 - x 0 := rfl
@[simp, grind =] theorem relDiff_apply_one (x : Fin 4 → ℝ) : relDiff x 1 = x 2 - x 1 := rfl
@[simp, grind =] theorem relDiff_apply_two (x : Fin 4 → ℝ) : relDiff x 2 = x 3 - x 2 := rfl

/-- Four particles on $\mathbb{R}$ are ordered $x_0 \leq x_1 \leq x_2 \leq x_3$ if and only if all
three relative coordinates of `relDiff x` are nonnegative. -/
theorem monotone_iff_relDiff_nonneg (x : Fin 4 → ℝ) :
    Monotone x ↔ ∀ i : Fin 3, 0 ≤ relDiff x i := by
  refine ⟨fun hx i ↦ by fin_cases i <;> exact sub_nonneg.mpr (hx (by decide)), fun h i j hij ↦ ?_⟩
  have h0 : x 0 ≤ x 1 := sub_nonneg.mp (h 0)
  have h1 : x 1 ≤ x 2 := sub_nonneg.mp (h 1)
  have h2 : x 2 ≤ x 3 := sub_nonneg.mp (h 2)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Free inertial transport $p(t) = p + (t - t_0) q$ of the relative position vector between
consecutive collisions. -/
def freeTransportPos (p q : EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p + (t - t₀) • q

theorem freeTransportPos_def (p q : EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) :
    freeTransportPos p q t₀ t = p + (t - t₀) • q := rfl
@[simp, grind =] theorem freeTransportPos_self (p q : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) :
    freeTransportPos p q t₀ t₀ = p := by simp [freeTransportPos]

/-- Additivity of free inertial transport across intermediate times. -/
theorem freeTransportPos_trans (p q : EuclideanSpace ℝ (Fin 3)) (t₀ t₁ t₂ : ℝ) :
    freeTransportPos (freeTransportPos p q t₀ t₁) q t₁ t₂ = freeTransportPos p q t₀ t₂ := by
  apply vec3_ext <;> simp [freeTransportPos] <;> ring

/-- Four-particle velocity update for a binary collision of type `ct` with restitution coefficient
$r$, applying `scatterVel r` to the colliding adjacent pair and fixing the two spectators. -/
def scatterFourVel (r : ℝ) : CollisionType → (Fin 4 → ℝ) → (Fin 4 → ℝ)
  | .a, v => ![(scatterVel r (v 0) (v 1)).1, (scatterVel r (v 0) (v 1)).2, v 2, v 3]
  | .b, v => ![v 0, (scatterVel r (v 1) (v 2)).1, (scatterVel r (v 1) (v 2)).2, v 3]
  | .c, v => ![v 0, v 1, (scatterVel r (v 2) (v 3)).1, (scatterVel r (v 2) (v 3)).2]

@[simp, grind =] theorem scatterFourVel_a (r : ℝ) (v : Fin 4 → ℝ) :
    scatterFourVel r .a v =
      ![(scatterVel r (v 0) (v 1)).1, (scatterVel r (v 0) (v 1)).2, v 2, v 3] := rfl
@[simp, grind =] theorem scatterFourVel_b (r : ℝ) (v : Fin 4 → ℝ) :
    scatterFourVel r .b v =
      ![v 0, (scatterVel r (v 1) (v 2)).1, (scatterVel r (v 1) (v 2)).2, v 3] := rfl
@[simp, grind =] theorem scatterFourVel_c (r : ℝ) (v : Fin 4 → ℝ) :
    scatterFourVel r .c v =
      ![v 0, v 1, (scatterVel r (v 2) (v 3)).1, (scatterVel r (v 2) (v 3)).2] := rfl

/-- Relative-velocity collision matrix $A$ for collisions of type $\mathfrak{a}$ (pair $(1, 2)$). -/
def collMatrixA (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-r, 0, 0], ![restitutionAlpha r, 1, 0], ![0, 0, 1]]
theorem collMatrixA_def (r : ℝ) :
    collMatrixA r = Matrix.of ![![-r, 0, 0], ![restitutionAlpha r, 1, 0], ![0, 0, 1]] := rfl

/-- Relative-velocity collision matrix $B$ for collisions of type $\mathfrak{b}$ (pair $(2, 3)$). -/
def collMatrixB (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, restitutionAlpha r, 0], ![0, -r, 0], ![0, restitutionAlpha r, 1]]
theorem collMatrixB_def (r : ℝ) :
    collMatrixB r =
      Matrix.of ![![1, restitutionAlpha r, 0], ![0, -r, 0], ![0, restitutionAlpha r, 1]] := rfl

/-- Relative-velocity collision matrix $C$ for collisions of type $\mathfrak{c}$ (pair $(3, 4)$). -/
def collMatrixC (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, restitutionAlpha r], ![0, 0, -r]]
theorem collMatrixC_def (r : ℝ) :
    collMatrixC r = Matrix.of ![![1, 0, 0], ![0, 1, restitutionAlpha r], ![0, 0, -r]] := rfl

/-- Relative-velocity collision matrix associated with a binary collision type. -/
def collMatrix (r : ℝ) : CollisionType → Matrix (Fin 3) (Fin 3) ℝ
  | .a => collMatrixA r | .b => collMatrixB r | .c => collMatrixC r
theorem collMatrix_def (r : ℝ) (ct : CollisionType) :
    collMatrix r ct =
      match ct with | .a => collMatrixA r | .b => collMatrixB r | .c => collMatrixC r := rfl
@[simp, grind =] theorem collMatrix_a (r : ℝ) : collMatrix r .a = collMatrixA r := rfl
@[simp, grind =] theorem collMatrix_b (r : ℝ) : collMatrix r .b = collMatrixB r := rfl
@[simp, grind =] theorem collMatrix_c (r : ℝ) : collMatrix r .c = collMatrixC r := rfl

/-- Matricial form of the four-particle binary collision law in relative velocities:
$\mathrm{relDiff}(\mathrm{scatterFourVel}\,r\,ct\,v) = K_{ct}\,\mathrm{relDiff}(v)$. -/
@[simp, grind =] theorem relDiff_scatterFourVel (r : ℝ) (ct : CollisionType) (v : Fin 4 → ℝ) :
    relDiff (scatterFourVel r ct v) = matAct (collMatrix r ct) (relDiff v) := by
  cases ct <;>
    (apply vec3_ext <;>
      simp [relDiff, scatterFourVel, scatterVel, collMatrix, collMatrixA, collMatrixB,
        collMatrixC, restitutionAlpha] <;> ring)

/-- Commutativity of the collision matrices $A$ and $C$ corresponding to simultaneous disjoint
binary collisions of pairs $(1, 2)$ and $(3, 4)$. -/
theorem collMatrixA_mul_collMatrixC (r : ℝ) :
    collMatrixA r * collMatrixC r = collMatrixC r * collMatrixA r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [collMatrixA, collMatrixC, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =] theorem det_collMatrixA (r : ℝ) : (collMatrixA r).det = -r := by
  simp [collMatrixA, Matrix.det_fin_three]
@[simp, grind =] theorem det_collMatrixB (r : ℝ) : (collMatrixB r).det = -r := by
  simp [collMatrixB, Matrix.det_fin_three]
@[simp, grind =] theorem det_collMatrixC (r : ℝ) : (collMatrixC r).det = -r := by
  simp [collMatrixC, Matrix.det_fin_three]
@[simp, grind =] theorem det_collMatrix (r : ℝ) (ct : CollisionType) :
    (collMatrix r ct).det = -r := by cases ct <;> simp

/-- Order-reversal involution matrix $J$ exchanging the first and third relative coordinates. -/
def revMatrixJ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

theorem revMatrixJ_def : revMatrixJ = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := rfl
@[simp, grind =] theorem revMatrixJ_mul_self : revMatrixJ * revMatrixJ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [revMatrixJ, Matrix.mul_apply, Fin.sum_univ_three]
@[simp, grind =] theorem transpose_revMatrixJ : revMatrixJ.transpose = revMatrixJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [revMatrixJ]
@[simp, grind =] theorem det_revMatrixJ : revMatrixJ.det = -1 := by
  simp [revMatrixJ, Matrix.det_fin_three]
@[simp, grind =] theorem matAct_revMatrixJ_vec3Mk (x y z : ℝ) :
    matAct revMatrixJ (vec3Mk x y z) = vec3Mk z y x := by apply vec3_ext <;> simp [revMatrixJ]

/-- Conjugating $A$ by $J$ yields $C$. -/
@[simp, grind =] theorem revMatrixJ_conj_collMatrixA (r : ℝ) :
    revMatrixJ * collMatrixA r * revMatrixJ = collMatrixC r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ, collMatrixA, collMatrixC, Matrix.mul_apply, Fin.sum_univ_three]

/-- Conjugating $C$ by $J$ yields $A$. -/
@[simp, grind =] theorem revMatrixJ_conj_collMatrixC (r : ℝ) :
    revMatrixJ * collMatrixC r * revMatrixJ = collMatrixA r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ, collMatrixA, collMatrixC, Matrix.mul_apply, Fin.sum_univ_three]

/-- Conjugating $B$ by $J$ fixes $B$. -/
@[simp, grind =] theorem revMatrixJ_conj_collMatrixB (r : ℝ) :
    revMatrixJ * collMatrixB r * revMatrixJ = collMatrixB r := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [revMatrixJ, collMatrixB, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Spherical parameterization and algorithmic $\mathfrak{b}$-to-$\mathfrak{b}$ map -/

/-- First canonical basis vector $e_x = (1, 0, 0) \in \mathbb{R}^3$. -/
def basisEx : EuclideanSpace ℝ (Fin 3) := vec3Mk 1 0 0
theorem basisEx_def : basisEx = vec3Mk 1 0 0 := rfl
/-- Second canonical basis vector $e_y = (0, 1, 0) \in \mathbb{R}^3$. -/
def basisEy : EuclideanSpace ℝ (Fin 3) := vec3Mk 0 1 0
theorem basisEy_def : basisEy = vec3Mk 0 1 0 := rfl
/-- Third canonical basis vector $e_z = (0, 0, 1) \in \mathbb{R}^3$. -/
def basisEz : EuclideanSpace ℝ (Fin 3) := vec3Mk 0 0 1
theorem basisEz_def : basisEz = vec3Mk 0 0 1 := rfl

/-- Canonical normal vector $e_x, e_y, e_z$ to the collision hyperplane $\{p_i = 0\}$ associated
with a binary collision type. -/
def contactBasis : CollisionType → EuclideanSpace ℝ (Fin 3)
  | .a => basisEx | .b => basisEy | .c => basisEz
@[simp, grind =] theorem contactBasis_a : contactBasis .a = basisEx := rfl
@[simp, grind =] theorem contactBasis_b : contactBasis .b = basisEy := rfl
@[simp, grind =] theorem contactBasis_c : contactBasis .c = basisEz := rfl

/-- Normalized initial relative position $p_0(\theta) = (\sin\theta, 0, \cos\theta)$ right after a
collision of type $\mathfrak{b}$. -/
def initPosAngle (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3Mk (Real.sin θ) 0 (Real.cos θ)
theorem initPosAngle_def (θ : ℝ) : initPosAngle θ = vec3Mk (Real.sin θ) 0 (Real.cos θ) := rfl

/-- Normalized initial relative velocity
$q_0(\theta, \varphi) = (\cos\varphi\cos\theta, \sin\varphi, -\cos\varphi\sin\theta)$ tangent to
$\mathbb{S}^2$ at `initPosAngle θ`. -/
def initVelAngle (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3Mk (Real.cos φ * Real.cos θ) (Real.sin φ) (-Real.cos φ * Real.sin θ)
theorem initVelAngle_def (θ φ : ℝ) : initVelAngle θ φ =
    vec3Mk (Real.cos φ * Real.cos θ) (Real.sin φ) (-Real.cos φ * Real.sin θ) := rfl
@[simp, grind =] theorem norm_initPosAngle (θ : ℝ) : ‖initPosAngle θ‖ = 1 := by
  have hsq : ‖initPosAngle θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum]; simp [initPosAngle, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (initPosAngle θ)]
@[simp, grind =] theorem norm_initVelAngle (θ φ : ℝ) : ‖initVelAngle θ φ‖ = 1 := by
  have hsq : ‖initVelAngle θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum]; simp only [initVelAngle, vec3Mk_apply_zero, vec3Mk_apply_one,
      vec3Mk_apply_two]
    calc
      (Real.cos φ * Real.cos θ) ^ 2 + Real.sin φ ^ 2 + (-Real.cos φ * Real.sin θ) ^ 2 =
          Real.cos φ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.sin φ ^ 2 := by ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (initVelAngle θ φ)]
@[simp, grind =] theorem inner_initPosAngle_initVelAngle (θ φ : ℝ) :
    ⟪initPosAngle θ, initVelAngle θ φ⟫ = 0 := by
  rw [inner_eq_sum]; simp only [initPosAngle, initVelAngle, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two]; ring

/-- Cross product $p_0(\theta) \wedge q_0(\theta, \varphi)$ of the angular initial position and
velocity vectors. -/
theorem euclidCross_initPosAngle_initVelAngle (θ φ : ℝ) :
    euclidCross (initPosAngle θ) (initVelAngle θ φ) =
      vec3Mk (-Real.sin φ * Real.cos θ) (Real.cos φ) (Real.sin φ * Real.sin θ) := by
  apply vec3_ext <;> simp only [euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two, initPosAngle, initVelAngle, vec3Mk_apply_zero, vec3Mk_apply_one,
    vec3Mk_apply_two]
  · ring
  · calc
      Real.cos θ * (Real.cos φ * Real.cos θ) - Real.sin θ * (-Real.cos φ * Real.sin θ) =
          Real.cos φ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = Real.cos φ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · ring

/-- Cosine of the post-collisional velocity angle $\varphi \in [0, \pi]$ associated with a
quadrant-oriented plane normal $u = (x, y, z) \in \mathbb{R}^3$:
$\cos\varphi = -\frac{y \sqrt{x^2 + z^2}}{\|(-xy, x^2 + z^2, -yz)\|}$. -/
def velCosPhi (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -u 1 * Real.sqrt (u 0 ^ 2 + u 2 ^ 2) / ‖vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2)‖
theorem velCosPhi_def (u : EuclideanSpace ℝ (Fin 3)) : velCosPhi u =
    -u 1 * Real.sqrt (u 0 ^ 2 + u 2 ^ 2) /
      ‖vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2)‖ := rfl

private lemma norm_velAux_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2)‖ =
      Real.sqrt (u 0 ^ 2 + u 2 ^ 2) * ‖u‖ := by
  have h0 : 0 ≤ Real.sqrt (u 0 ^ 2 + u 2 ^ 2) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  have hsq : ‖vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2)‖ ^ 2 =
      (Real.sqrt (u 0 ^ 2 + u 2 ^ 2) * ‖u‖) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq_sum]
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring
  nlinarith [norm_nonneg (vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2))]

/-- Whenever $(u_0, u_2) \neq (0, 0)$, the velocity-angle cosine simplifies to $-u_1 / \|u\|$. -/
theorem velCosPhi_eq_neg_div_norm {u : EuclideanSpace ℝ (Fin 3)}
    (hu : 0 < u 0 ^ 2 + u 2 ^ 2) : velCosPhi u = -u 1 / ‖u‖ := by
  rw [velCosPhi_def, norm_velAux_eq]
  rw [mul_comm (-u 1), mul_div_mul_left (-u 1) ‖u‖ (Real.sqrt_pos.mpr hu).ne']
@[simp, grind =] theorem velCosPhi_neg (u : EuclideanSpace ℝ (Fin 3)) :
    velCosPhi (-u) = -velCosPhi u := by
  rw [velCosPhi_def, velCosPhi_def, norm_velAux_eq, norm_velAux_eq]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, even_two.neg_pow, norm_neg]; ring

/-- Single collision transition step of the geometric $\mathfrak{b}$-to-$\mathfrak{b}$ algorithm,
returning `none` in the degenerate grazing/triple-collision case $q \cdot v = 0$. -/
def algoStep (r : ℝ) (ct : CollisionType) (u : EuclideanSpace ℝ (Fin 3)) :
    Option (CollisionType × EuclideanSpace ℝ (Fin 3)) :=
  let p := euclidCross u (contactBasis ct); let q := euclidCross p u
  let v := u - ⟪u, contactBasis ct⟫ • contactBasis ct; let s := ⟪q, v⟫
  match ct with
  | .a =>
      if 0 < s then some (.b, euclidCross (matAct (collMatrixB r) q) (euclidCross basisEy u))
      else if s < 0 then some (.c, euclidCross (matAct (collMatrixC r) q) (euclidCross basisEz u))
      else none
  | .b =>
      if 0 < s then some (.c, euclidCross (matAct (collMatrixC r) q) (euclidCross basisEz u))
      else if s < 0 then some (.a, euclidCross (matAct (collMatrixA r) q) (euclidCross basisEx u))
      else none
  | .c =>
      if 0 < s then some (.a, euclidCross (matAct (collMatrixA r) q) (euclidCross basisEx u))
      else if s < 0 then some (.b, euclidCross (matAct (collMatrixB r) q) (euclidCross basisEy u))
      else none

theorem algoStep_def (r : ℝ) (ct : CollisionType) (u : EuclideanSpace ℝ (Fin 3)) :
    algoStep r ct u =
      let p := euclidCross u (contactBasis ct); let q := euclidCross p u
      let v := u - ⟪u, contactBasis ct⟫ • contactBasis ct; let s := ⟪q, v⟫
      match ct with
      | .a =>
          if 0 < s then some (.b, euclidCross (matAct (collMatrixB r) q) (euclidCross basisEy u))
          else if s < 0 then
            some (.c, euclidCross (matAct (collMatrixC r) q) (euclidCross basisEz u))
          else none
      | .b =>
          if 0 < s then some (.c, euclidCross (matAct (collMatrixC r) q) (euclidCross basisEz u))
          else if s < 0 then
            some (.a, euclidCross (matAct (collMatrixA r) q) (euclidCross basisEx u))
          else none
      | .c =>
          if 0 < s then some (.a, euclidCross (matAct (collMatrixA r) q) (euclidCross basisEx u))
          else if s < 0 then
            some (.b, euclidCross (matAct (collMatrixB r) q) (euclidCross basisEy u))
          else none := rfl

/-- Complete geometric $\mathfrak{b}$-to-$\mathfrak{b}$ algorithm returning the sequence of
intermediate collisions ($\mathfrak{ab}$, $\mathfrak{cb}$, $\mathfrak{acb}$, or $\mathfrak{cab}$)
together with the resulting unnormalized plane normal vector $u'$. -/
def algoBToB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Option (List CollisionType × EuclideanSpace ℝ (Fin 3)) :=
  let u₀ := if u 0 < 0 then -u else u
  match algoStep r .b u₀ with
  | none => none
  | some (c₁, u₁) =>
      match algoStep r c₁ u₁ with
      | none => none
      | some (.b, u₂) => some ([c₁, .b], u₂)
      | some (c₂, u₂) =>
          match algoStep r c₂ u₂ with
          | some (.b, u₃) => some ([c₁, c₂, .b], u₃)
          | _ => none

theorem algoBToB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    algoBToB r u =
      let u₀ := if u 0 < 0 then -u else u
      match algoStep r .b u₀ with
      | none => none
      | some (c₁, u₁) =>
          match algoStep r c₁ u₁ with
          | none => none
          | some (.b, u₂) => some ([c₁, .b], u₂)
          | some (c₂, u₂) =>
              match algoStep r c₂ u₂ with
              | some (.b, u₃) => some ([c₁, c₂, .b], u₃)
              | _ => none := rfl

/-- Normalized output $u' / \|u'\| \in \mathbb{S}^2$ of the geometric
$\mathfrak{b}$-to-$\mathfrak{b}$ algorithm `algoBToB`. -/
def algoSphericalBToB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Option (EuclideanSpace ℝ (Fin 3)) := (algoBToB r u).map fun (_, u') ↦ ‖u'‖⁻¹ • u'

theorem algoSphericalBToB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    algoSphericalBToB r u = (algoBToB r u).map fun (_, u') ↦ ‖u'‖⁻¹ • u' := rfl

/-! ### Billiard domains, collision matrices $P_1, P_2, P_3, P_4$, and branch cones -/

/-- Closed positive-first-coordinate quadrant cone $\{u \in \mathbb{R}^3 \mid 0 \leq u_0 \wedge
u_2 \leq 0\}$. -/
def quadrantCone : Set (EuclideanSpace ℝ (Fin 3)) := { u | 0 ≤ u 0 ∧ u 2 ≤ 0 }

theorem quadrantCone_def :
    quadrantCone = { u : EuclideanSpace ℝ (Fin 3) | 0 ≤ u 0 ∧ u 2 ≤ 0 } := rfl
@[simp, grind =] theorem mem_quadrantCone_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ quadrantCone ↔ 0 ≤ u 0 ∧ u 2 ≤ 0 := Iff.rfl

/-- Open positive-first-coordinate quadrant cone $\{u \in \mathbb{R}^3 \mid 0 < u_0 \wedge
u_2 < 0\}$. -/
def openQuadrantCone : Set (EuclideanSpace ℝ (Fin 3)) := { u | 0 < u 0 ∧ u 2 < 0 }

theorem openQuadrantCone_def :
    openQuadrantCone = { u : EuclideanSpace ℝ (Fin 3) | 0 < u 0 ∧ u 2 < 0 } := rfl
@[simp, grind =] theorem mem_openQuadrantCone_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ openQuadrantCone ↔ 0 < u 0 ∧ u 2 < 0 := Iff.rfl
/-- The open quadrant cone is contained in the closed quadrant cone. -/
theorem openQuadrantCone_subset_quadrantCone : openQuadrantCone ⊆ quadrantCone :=
  fun _ ⟨hx, hz⟩ ↦ ⟨hx.le, hz.le⟩

/-- Compact spherical billiard domain
$X = \mathbb{S}^2 \cap \big(\{x \geq 0, z \leq 0\} \cup \{x \leq 0, z \geq 0\}\big)$. -/
def billiardDomainX : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere 0 1 ∩ ({ u | 0 ≤ u 0 ∧ u 2 ≤ 0 } ∪ { u | u 0 ≤ 0 ∧ 0 ≤ u 2 })
theorem billiardDomainX_def :
    billiardDomainX = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      ({ u | 0 ≤ u 0 ∧ u 2 ≤ 0 } ∪ { u | u 0 ≤ 0 ∧ 0 ≤ u 2 }) := rfl
@[simp, grind =] theorem mem_billiardDomainX_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ billiardDomainX ↔ ‖u‖ = 1 ∧ ((0 ≤ u 0 ∧ u 2 ≤ 0) ∨ (u 0 ≤ 0 ∧ 0 ≤ u 2)) := by
  simp [billiardDomainX]

/-- Positive-quadrant spherical billiard domain $X_+ = \mathbb{S}^2 \cap \{x \geq 0, z \leq 0\}$. -/
def posBilliardDomainX : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1 ∩ quadrantCone
theorem posBilliardDomainX_def :
    posBilliardDomainX = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ quadrantCone := rfl
@[simp, grind =] theorem mem_posBilliardDomainX_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ posBilliardDomainX ↔ ‖u‖ = 1 ∧ 0 ≤ u 0 ∧ u 2 ≤ 0 := by simp [posBilliardDomainX]

/-- The positive-quadrant spherical domain is contained in `billiardDomainX`. -/
theorem posBilliardDomainX_subset_billiardDomainX : posBilliardDomainX ⊆ billiardDomainX :=
  fun _ ⟨hn, hq⟩ ↦ ⟨hn, Or.inl hq⟩
@[grind =] theorem neg_mem_billiardDomainX_iff (u : EuclideanSpace ℝ (Fin 3)) :
    -u ∈ billiardDomainX ↔ u ∈ billiardDomainX := by
  simp only [mem_billiardDomainX_iff, norm_neg, WithLp.ofLp_neg, Pi.neg_apply,
    Left.nonneg_neg_iff, Left.neg_nonpos_iff]; tauto

/-- Regular locus of `billiardDomainX` away from triple-collision boundaries
$x = 0$, $z = 0$, $\alpha y - x = 0$, and $\alpha y - z = 0$. -/
def regularBilliardLocus (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u ∈ billiardDomainX | u 0 ≠ 0 ∧ u 2 ≠ 0 ∧
      restitutionAlpha r * u 1 - u 0 ≠ 0 ∧ restitutionAlpha r * u 1 - u 2 ≠ 0 }

theorem regularBilliardLocus_def (r : ℝ) :
    regularBilliardLocus r = { u ∈ billiardDomainX | u 0 ≠ 0 ∧ u 2 ≠ 0 ∧
      restitutionAlpha r * u 1 - u 0 ≠ 0 ∧ restitutionAlpha r * u 1 - u 2 ≠ 0 } := rfl
@[simp, grind =] theorem mem_regularBilliardLocus_iff (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ regularBilliardLocus r ↔ u ∈ billiardDomainX ∧ u 0 ≠ 0 ∧ u 2 ≠ 0 ∧
      restitutionAlpha r * u 1 - u 0 ≠ 0 ∧ restitutionAlpha r * u 1 - u 2 ≠ 0 := Iff.rfl

/-- Strictly regular locus of `billiardDomainX` where additionally $u_1 \neq 0$ (excluding
simultaneous $\mathfrak{a}$-$\mathfrak{c}$ collisions). -/
def strictRegularBilliardLocus (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u ∈ regularBilliardLocus r | u 1 ≠ 0 }

theorem strictRegularBilliardLocus_def (r : ℝ) :
    strictRegularBilliardLocus r = { u ∈ regularBilliardLocus r | u 1 ≠ 0 } := rfl
@[simp, grind =] theorem mem_strictRegularBilliardLocus_iff (r : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ strictRegularBilliardLocus r ↔ u ∈ regularBilliardLocus r ∧ u 1 ≠ 0 := Iff.rfl


end

end Papers.arxiv_2512_24812
