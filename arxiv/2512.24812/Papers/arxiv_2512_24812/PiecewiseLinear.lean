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

public import Papers.arxiv_2512_24812.BilliardMap

/-!
# Piecewise Projective Equivalence of the $\mathfrak{b}$-to-$\mathfrak{b}$ Map

Derivation of the piecewise linear representation of the spherical $\mathfrak{b}$-to-$\mathfrak{b}$
billiard map across all four binary-collision blocks ($\mathfrak{ab}$, $\mathfrak{acb}$,
$\mathfrak{cb}$, $\mathfrak{cab}$) and analysis of the simultaneous $\mathfrak{a}$-$\mathfrak{c}$
collision hyperplane $y = 0$ for Roberto Castorrini and Théophile Dolmaire, `arXiv:2512.24812v2`
(under standard Lean axioms).

## Main declarations

- **Free-flight collision times and first-collision selection**: `euclidCross_basisEy`,
  `euclidCross_euclidCross_basisEy`, `inner_initVel_projB`, `freeFlightTimeX`, `freeFlightTimeZ`,
  `freeFlightTimeX_sub_freeFlightTimeZ`, `freeFlight_quad_discriminant`,
  `freeFlightTimeX_lt_freeFlightTimeZ_of_gt_threshold`,
  `freeFlightTimeZ_lt_freeFlightTimeX_of_gt_threshold`.
- **Scaling covariance and particle-reversal symmetry**: `CollisionType.swapAC`, `particleRev`,
  `algoStep_smul_of_pos`, `algoStep_particleRev`, `algoBToB_particleRev_of_mem_openQuadrantCone`.
- **Piecewise projective equivalence**: `scaleFactorAB`, `scaleFactorACB`, `scaleFactorCB`,
  `scaleFactorCAB`, `algoBToB_eq_ab_of_mem_branchCone_one`, `algoBToB_eq_acb`,
  `algoBToB_eq_cb_of_mem_branchCone_three`, `algoBToB_eq_cab`,
  `algoBToB_eq_none_of_coord_one_eq_zero`,
  `exists_mem_regularBilliardLocus_algoSphericalBToB_eq_none`,
  `orientVec_mem_branchCone_of_mem_regularBilliardLocus`,
  `sphericalBToB_eq_of_mem_regularBilliardLocus`,
  `algoBToB_of_mem_strictRegularBilliardLocus`, `algoSphericalBToB_eq_sphericalBToB`,
  `algoBToB_projBToB_eq_of_mem_strictRegularBilliardLocus`.

## Source correspondence

- Section 3: piecewise projective equivalence.

## Formalization Notes

- **Simultaneous $\mathfrak{a}$-$\mathfrak{c}$ collision hyperplane $y = 0$ in Section 3**:
  Equation `(3.9)` omits $y \neq 0$; when $y = 0$,
  $q(0) \cdot v(0) = -y(x^2 + z^2) = 0$ so `algoBToB` returns `none`
  (`exists_mem_regularBilliardLocus_algoSphericalBToB_eq_none`). Adding $y \neq 0$
  (`strictRegularBilliardLocus`) gives `algoSphericalBToB r u = some (sphericalBToB r u)`
  (`algoSphericalBToB_eq_sphericalBToB`), while $A C = C A$ gives $P_2 = P_4$ so `sphericalBToB`
  extends smoothly across $\{y = 0\} \cap \{x > 0, z < 0\} \subseteq
  \mathrm{branchCone}(r, 2)$ (`sphericalBToB_eq_of_mem_regularBilliardLocus`).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_24812

/-- Involution on `CollisionType` exchanging outer-pair collisions $\mathfrak{a}$ and $\mathfrak{c}$
while fixing the central collision $\mathfrak{b}$. -/
def CollisionType.swapAC : CollisionType → CollisionType
  | .a => .c | .b => .b | .c => .a

@[simp, grind =] theorem CollisionType.swapAC_a : CollisionType.a.swapAC = .c := rfl
@[simp, grind =] theorem CollisionType.swapAC_b : CollisionType.b.swapAC = .b := rfl
@[simp, grind =] theorem CollisionType.swapAC_c : CollisionType.c.swapAC = .a := rfl
@[simp, grind =] theorem CollisionType.swapAC_swapAC (ct : CollisionType) :
    ct.swapAC.swapAC = ct := by cases ct <;> rfl

noncomputable section

/-! ### Particle-reversal symmetry and free-flight collision times -/

/-- Proper orthogonal particle-reversal symmetry $(x, y, z) \mapsto (-z, -y, -x)$ preserving the
open quadrant cone $\{x > 0, z < 0\}$ while exchanging the $y > 0$ and $y < 0$ collision regimes. -/
def particleRev (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := matAct (-revMatrixJ) u
theorem particleRev_def (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u = matAct (-revMatrixJ) u := rfl
@[simp, grind =] theorem particleRev_vec3Mk (x y z : ℝ) :
    particleRev (vec3Mk x y z) = vec3Mk (-z) (-y) (-x) := by
  apply vec3_ext <;> simp [particleRev, revMatrixJ_def]
@[simp, grind =] theorem particleRev_apply_zero (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u 0 = -u 2 := by rw [vec3_eq_vec3Mk u, particleRev_vec3Mk]; rfl
@[simp, grind =] theorem particleRev_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u 1 = -u 1 := by rw [vec3_eq_vec3Mk u, particleRev_vec3Mk]; rfl
@[simp, grind =] theorem particleRev_apply_two (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u 2 = -u 0 := by rw [vec3_eq_vec3Mk u, particleRev_vec3Mk]; rfl
@[simp, grind =] theorem particleRev_particleRev (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev (particleRev u) = u := by apply vec3_ext <;> simp
@[simp, grind =] theorem particleRev_zero : particleRev 0 = 0 := by simp [particleRev]
@[simp, grind =] theorem particleRev_neg (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev (-u) = -particleRev u := by simp [particleRev]
@[simp, grind =] theorem particleRev_add (u v : EuclideanSpace ℝ (Fin 3)) :
    particleRev (u + v) = particleRev u + particleRev v := by simp [particleRev, matAct_add]
@[simp, grind =] theorem particleRev_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev (c • u) = c • particleRev u := by simp [particleRev, matAct_smul]
@[simp, grind =] theorem norm_particleRev (u : EuclideanSpace ℝ (Fin 3)) :
    ‖particleRev u‖ = ‖u‖ := by
  have hsq : ‖particleRev u‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_sq_eq_sum, norm_sq_eq_sum]; simp; ring
  nlinarith [norm_nonneg (particleRev u), norm_nonneg u]

/-- As an element of $\mathrm{SO}(3)$ ($\det(-J) = 1$), `particleRev` preserves Euclidean cross
products. -/
@[simp, grind =] theorem particleRev_euclidCross (u v : EuclideanSpace ℝ (Fin 3)) :
    particleRev (euclidCross u v) = euclidCross (particleRev u) (particleRev v) := by
  apply vec3_ext <;> simp

/-- Orthogonality of `particleRev` with respect to the Euclidean inner product. -/
@[simp, grind =] theorem inner_particleRev (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪particleRev u, particleRev v⟫ = ⟪u, v⟫ := by rw [inner_eq_sum, inner_eq_sum]; simp; ring

@[simp, grind =] theorem particleRev_contactBasis (ct : CollisionType) :
    particleRev (contactBasis ct) = -contactBasis ct.swapAC := by
  cases ct <;> (apply vec3_ext <;> simp [basisEx_def, basisEy_def, basisEz_def])

/-- Equivariance of the binary collision matrices under `particleRev`. -/
@[simp, grind =] theorem particleRev_matAct_collMatrix (r : ℝ) (ct : CollisionType)
    (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev (matAct (collMatrix r ct) u) =
      matAct (collMatrix r ct.swapAC) (particleRev u) := by
  cases ct <;> (apply vec3_ext <;>
    simp [particleRev_def, revMatrixJ_def, collMatrixA_def, collMatrixB_def, collMatrixC_def])

/-- Equivariance of the $\mathfrak{b}$-to-$\mathfrak{b}$ branch matrices under `particleRev`. -/
@[simp, grind =] theorem particleRev_matAct_bToBMatrix (r : ℝ) (s : BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev (matAct (bToBMatrix r s) u) =
      matAct (bToBMatrix r s.swap13) (particleRev u) := by
  cases s <;> (apply vec3_ext <;>
    simp only [particleRev_def, revMatrixJ_def, bToBMatrix_one, bToBMatrix_two, bToBMatrix_three,
      BranchSymbol.swap13_one, BranchSymbol.swap13_two, BranchSymbol.swap13_three,
      bToBMatrix1_def, bToBMatrix2_def, bToBMatrix3_def, matAct_apply_zero, matAct_apply_one,
      matAct_apply_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val] <;> ring)

@[grind =] theorem particleRev_mem_openQuadrantCone_iff (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u ∈ openQuadrantCone ↔ u ∈ openQuadrantCone := by
  simp only [mem_openQuadrantCone_iff, particleRev_apply_zero, particleRev_apply_two]
  exact ⟨fun ⟨h0, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp, grind =] theorem particleRev_mem_branchCone_iff (r : ℝ) (s : BranchSymbol)
    (u : EuclideanSpace ℝ (Fin 3)) :
    particleRev u ∈ branchCone r s ↔ u ∈ branchCone r s.swap13 := by
  cases s <;>
    simp only [mem_branchCone_one_iff, mem_branchCone_two_iff, mem_branchCone_three_iff,
      BranchSymbol.swap13_one, BranchSymbol.swap13_two, BranchSymbol.swap13_three,
      particleRev_apply_zero, particleRev_apply_one, particleRev_apply_two] <;>
    exact ⟨fun ⟨h0, h2, h1, hα⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨h0, h2, h1, hα⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Post-$\mathfrak{b}$ initial position direction $u \wedge e_y = (-u_2, 0, u_0)$ spanning
$u^\perp \cap \{y = 0\}$. -/
@[simp, grind =] theorem euclidCross_basisEy (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross u basisEy = vec3Mk (-u 2) 0 (u 0) := by apply vec3_ext <;> simp [basisEy_def]

/-- Post-$\mathfrak{b}$ initial relative velocity direction
$(u \wedge e_y) \wedge u = (-u_0 u_1, u_0^2 + u_2^2, -u_1 u_2)$. -/
@[grind =] theorem euclidCross_euclidCross_basisEy (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (euclidCross u basisEy) u =
      vec3Mk (-u 0 * u 1) (u 0 ^ 2 + u 2 ^ 2) (-u 1 * u 2) := by
  rw [euclidCross_basisEy]; apply vec3_ext <;> simp <;> ring

/-- Scalar product $q(0) \cdot v(0) = -u_1 (u_0^2 + u_2^2)$ governing the first collision after a
type-$\mathfrak{b}$ contact, where $p(0) = u \wedge e_y$, $q(0) = p(0) \wedge u$, and
$v(0) = u - (u \cdot e_y) e_y$. -/
theorem inner_initVel_projB (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross (euclidCross u basisEy) u, u - ⟪u, basisEy⟫ • basisEy⟫ =
      -u 1 * (u 0 ^ 2 + u 2 ^ 2) := by
  rw [euclidCross_euclidCross_basisEy, inner_eq_sum, inner_eq_sum, basisEy_def]
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Free-flight intersection time $t_x = \frac{-u_2}{u_0 u_1 + \lambda (-u_2)}$ at which the ray
$t \mapsto p(0) + t (q(0) - \lambda p(0))$ meets $\{x = 0\}$ (type $\mathfrak{a}$). -/
def freeFlightTimeX (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : ℝ :=
  -u 2 / (u 0 * u 1 + lam * (-u 2))
theorem freeFlightTimeX_def (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    freeFlightTimeX u lam = -u 2 / (u 0 * u 1 + lam * (-u 2)) := rfl

/-- Free-flight intersection time $t_z = \frac{u_0}{u_1 u_2 + \lambda u_0}$ at which the ray
$t \mapsto p(0) + t (q(0) - \lambda p(0))$ meets $\{z = 0\}$ (type $\mathfrak{c}$). -/
def freeFlightTimeZ (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : ℝ :=
  u 0 / (u 1 * u 2 + lam * u 0)
theorem freeFlightTimeZ_def (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    freeFlightTimeZ u lam = u 0 / (u 1 * u 2 + lam * u 0) := rfl
@[simp, grind =] theorem freeFlightTimeX_particleRev (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    freeFlightTimeX (particleRev u) lam = freeFlightTimeZ u lam := by
  rw [freeFlightTimeX_def, freeFlightTimeZ_def]; simp; ring
@[simp, grind =] theorem freeFlightTimeZ_particleRev (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    freeFlightTimeZ (particleRev u) lam = freeFlightTimeX u lam := by
  rw [freeFlightTimeZ_def, freeFlightTimeX_def]; simp; ring

/-- When $u_0 u_1 + \lambda (-u_2) \neq 0$, the inertial trajectory
$t \mapsto p(0) + t (q(0) - \lambda p(0))$ reaches $\{x = 0\}$ at `freeFlightTimeX u lam`. -/
theorem freeTransportPos_apply_zero_freeFlightTimeX {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hden : u 0 * u 1 + lam * (-u 2) ≠ 0) :
    freeTransportPos (euclidCross u basisEy)
      (euclidCross (euclidCross u basisEy) u - lam • euclidCross u basisEy)
      0 (freeFlightTimeX u lam) 0 = 0 := by
  rw [freeTransportPos_def, euclidCross_euclidCross_basisEy, euclidCross_basisEy,
    freeFlightTimeX_def, sub_zero, vec3Mk_smul, vec3Mk_sub, vec3Mk_smul, vec3Mk_add,
    vec3Mk_apply_zero]
  have hrew : -u 0 * u 1 - lam * (-u 2) = -(u 0 * u 1 + lam * (-u 2)) := by ring
  rw [hrew, mul_neg, div_mul_cancel₀ (-u 2) hden]; ring

/-- When $u_1 u_2 + \lambda u_0 \neq 0$, the inertial trajectory
$t \mapsto p(0) + t (q(0) - \lambda p(0))$ reaches $\{z = 0\}$ at `freeFlightTimeZ u lam`. -/
theorem freeTransportPos_apply_two_freeFlightTimeZ {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hden : u 1 * u 2 + lam * u 0 ≠ 0) :
    freeTransportPos (euclidCross u basisEy)
      (euclidCross (euclidCross u basisEy) u - lam • euclidCross u basisEy)
      0 (freeFlightTimeZ u lam) 2 = 0 := by
  rw [freeTransportPos_def, euclidCross_euclidCross_basisEy, euclidCross_basisEy,
    freeFlightTimeZ_def, sub_zero, vec3Mk_smul, vec3Mk_sub, vec3Mk_smul, vec3Mk_add,
    vec3Mk_apply_two]
  have hrew : -u 1 * u 2 - lam * u 0 = -(u 1 * u 2 + lam * u 0) := by ring
  rw [hrew, mul_neg, div_mul_cancel₀ (u 0) hden]; ring

/-- Difference formula for the free-flight collision times $t_x - t_z$ with explicit quadratic
denominator in $\lambda$. -/
theorem freeFlightTimeX_sub_freeFlightTimeZ {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hx : u 0 * u 1 + lam * (-u 2) ≠ 0) (hz : u 1 * u 2 + lam * u 0 ≠ 0) :
    freeFlightTimeX u lam - freeFlightTimeZ u lam =
      u 1 * (u 0 ^ 2 + u 2 ^ 2) /
        (-u 0 * (-u 2) * lam ^ 2 + (u 1 * u 2 ^ 2 - u 0 ^ 2 * u 1) * lam +
          u 0 * u 1 ^ 2 * (-u 2)) := by
  have hfac :
      -u 0 * (-u 2) * lam ^ 2 + (u 1 * u 2 ^ 2 - u 0 ^ 2 * u 1) * lam +
          u 0 * u 1 ^ 2 * (-u 2) =
        -((u 0 * u 1 + lam * (-u 2)) * (u 1 * u 2 + lam * u 0)) := by ring
  rw [freeFlightTimeX_def, freeFlightTimeZ_def, div_sub_div _ _ hx hz, hfac, div_neg, ← neg_div]
  congr 1; ring

/-- The discriminant of the quadratic denominator
$-u_0(-u_2)\lambda^2 + (u_1 u_2^2 - u_0^2 u_1)\lambda + u_0 u_1^2(-u_2)$ in $\lambda$ is the
perfect square $u_1^2 (u_0^2 + u_2^2)^2$. -/
theorem freeFlight_quad_discriminant (u : EuclideanSpace ℝ (Fin 3)) :
    (u 1 * u 2 ^ 2 - u 0 ^ 2 * u 1) ^ 2 -
        4 * (-u 0 * (-u 2)) * (u 0 * u 1 ^ 2 * (-u 2)) =
      u 1 ^ 2 * (u 0 ^ 2 + u 2 ^ 2) ^ 2 := by ring

/-- For $u \in \mathrm{openQuadrantCone}$, $0 < u_1$, and $0 < \lambda$, the $\{x = 0\}$
intersection time `freeFlightTimeX u lam` is strictly positive. -/
theorem freeFlightTimeX_pos_of_pos {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hu : u ∈ openQuadrantCone) (hy : 0 < u 1) (hlam : 0 < lam) :
    0 < freeFlightTimeX u lam := by
  rw [mem_openQuadrantCone_iff] at hu; rw [freeFlightTimeX_def]
  exact div_pos (neg_pos.mpr hu.2) (by nlinarith [hu.1, hu.2])

/-- For $u \in \mathrm{openQuadrantCone}$ and $0 < u_1$, if $\lambda < u_1 (-u_2) / u_0$, then the
$\{z = 0\}$ intersection time `freeFlightTimeZ u lam` is strictly negative. -/
theorem freeFlightTimeZ_neg_of_lt_threshold {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hu : u ∈ openQuadrantCone) (hlam : lam < u 1 * (-u 2) / u 0) :
    freeFlightTimeZ u lam < 0 := by
  rw [mem_openQuadrantCone_iff] at hu; rw [freeFlightTimeZ_def]
  have hmul : lam * u 0 < u 1 * (-u 2) := (lt_div_iff₀ hu.1).mp hlam
  exact div_neg_of_pos_of_neg hu.1 (by linarith)

/-- For $u \in \mathrm{openQuadrantCone}$, $0 < u_1$, and $u_1 (-u_2) / u_0 < \lambda$, both
collision times are positive and $0 < t_x < t_z$, so collision $\mathfrak{a}$ precedes
$\mathfrak{c}$. -/
theorem freeFlightTimeX_lt_freeFlightTimeZ_of_gt_threshold {u : EuclideanSpace ℝ (Fin 3)}
    {lam : ℝ} (hu : u ∈ openQuadrantCone) (hy : 0 < u 1) (hlam : u 1 * (-u 2) / u 0 < lam) :
    0 < freeFlightTimeX u lam ∧ freeFlightTimeX u lam < freeFlightTimeZ u lam := by
  rw [mem_openQuadrantCone_iff] at hu
  have hlam_pos : 0 < lam := (div_pos (mul_pos hy (neg_pos.mpr hu.2)) hu.1).trans hlam
  have hdx : 0 < u 0 * u 1 + lam * (-u 2) := by nlinarith [hu.1, hu.2]
  have hdz : 0 < u 1 * u 2 + lam * u 0 := by
    have := (div_lt_iff₀ hu.1).mp hlam; linarith
  refine ⟨freeFlightTimeX_pos_of_pos hu hy hlam_pos, sub_neg.mp ?_⟩
  rw [freeFlightTimeX_def, freeFlightTimeZ_def, div_sub_div _ _ hdx.ne' hdz.ne']
  have hnum : -u 2 * (u 1 * u 2 + lam * u 0) - (u 0 * u 1 + lam * (-u 2)) * u 0 =
      -(u 1 * (u 0 ^ 2 + u 2 ^ 2)) := by ring
  rw [hnum]; exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos hy (by nlinarith [sq_pos_of_pos hu.1, sq_nonneg (u 2)])))
    (mul_pos hdx hdz)

/-- For $u \in \mathrm{openQuadrantCone}$, $u_1 < 0$, and $0 < \lambda$, the $\{z = 0\}$
intersection time `freeFlightTimeZ u lam` is strictly positive. -/
theorem freeFlightTimeZ_pos_of_neg {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hu : u ∈ openQuadrantCone) (hy : u 1 < 0) (hlam : 0 < lam) :
    0 < freeFlightTimeZ u lam := by
  rw [← freeFlightTimeX_particleRev]
  exact freeFlightTimeX_pos_of_pos ((particleRev_mem_openQuadrantCone_iff u).mpr hu)
    (by simp [hy]) hlam

/-- For $u \in \mathrm{openQuadrantCone}$ and $u_1 < 0$, if $\lambda < u_0 u_1 / u_2$, then the
$\{x = 0\}$ intersection time `freeFlightTimeX u lam` is strictly negative. -/
theorem freeFlightTimeX_neg_of_lt_threshold {u : EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hu : u ∈ openQuadrantCone) (hlam : lam < u 0 * u 1 / u 2) :
    freeFlightTimeX u lam < 0 := by
  rw [← freeFlightTimeZ_particleRev]
  refine freeFlightTimeZ_neg_of_lt_threshold ((particleRev_mem_openQuadrantCone_iff u).mpr hu) ?_
  rwa [show (particleRev u) 1 * -(particleRev u) 2 / (particleRev u) 0 = u 0 * u 1 / u 2 by
    simp; ring]

/-- For $u \in \mathrm{openQuadrantCone}$, $u_1 < 0$, and $u_0 u_1 / u_2 < \lambda$, both collision
times are positive and $0 < t_z < t_x$, so collision $\mathfrak{c}$ precedes $\mathfrak{a}$. -/
theorem freeFlightTimeZ_lt_freeFlightTimeX_of_gt_threshold {u : EuclideanSpace ℝ (Fin 3)}
    {lam : ℝ} (hu : u ∈ openQuadrantCone) (hy : u 1 < 0) (hlam : u 0 * u 1 / u 2 < lam) :
    0 < freeFlightTimeZ u lam ∧ freeFlightTimeZ u lam < freeFlightTimeX u lam := by
  have hthresh : (particleRev u) 1 * -(particleRev u) 2 / (particleRev u) 0 < lam := by
    rwa [show (particleRev u) 1 * -(particleRev u) 2 / (particleRev u) 0 = u 0 * u 1 / u 2 by
      simp; ring]
  simpa using freeFlightTimeX_lt_freeFlightTimeZ_of_gt_threshold
    ((particleRev_mem_openQuadrantCone_iff u).mpr hu) (by simp [hy]) hthresh

/-! ### Scaling covariance and reversal equivariance of `algoStep` and `algoBToB` -/

private lemma algoStep_inner_smul (ct : CollisionType) (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross (euclidCross (c • u) (contactBasis ct)) (c • u),
        c • u - ⟪c • u, contactBasis ct⟫ • contactBasis ct⟫ =
      c ^ 3 * ⟪euclidCross (euclidCross u (contactBasis ct)) u,
        u - ⟪u, contactBasis ct⟫ • contactBasis ct⟫ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, inner_eq_sum]
  cases ct <;> simp [basisEx_def, basisEy_def, basisEz_def] <;> ring

private lemma algoStep_out_smul (r : ℝ) (ct ct' : CollisionType) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (matAct (collMatrix r ct')
        (euclidCross (euclidCross (c • u) (contactBasis ct)) (c • u)))
        (euclidCross (contactBasis ct') (c • u)) =
      c ^ 3 • euclidCross (matAct (collMatrix r ct')
        (euclidCross (euclidCross u (contactBasis ct)) u))
        (euclidCross (contactBasis ct') u) := by
  cases ct <;> cases ct' <;>
    (apply vec3_ext <;>
      simp only [collMatrix_a, collMatrix_b, collMatrix_c, collMatrixA_def, collMatrixB_def,
        collMatrixC_def, contactBasis_a, contactBasis_b, contactBasis_c, basisEx_def, basisEy_def,
        basisEz_def, euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two,
        matAct_apply_zero, matAct_apply_one, matAct_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one,
        vec3Mk_apply_two, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val] <;> ring)

/-- Cubic positive-homogeneity of a single geometric collision step `algoStep`: for $0 < c$,
scaling the input normal vector by $c$ scales the output normal vector by $c^3$. -/
theorem algoStep_smul_of_pos (r : ℝ) (ct : CollisionType) {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin 3)) :
    algoStep r ct (c • u) = (algoStep r ct u).map fun x ↦ (x.1, c ^ 3 • x.2) := by
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  rw [algoStep_def, algoStep_def]; dsimp only; rw [algoStep_inner_smul]
  cases ct <;> split_ifs <;> try (exfalso; nlinarith)
  · simpa using congrArg (fun v ↦ some (CollisionType.b, v)) (algoStep_out_smul r .a .b c u)
  · simpa using congrArg (fun v ↦ some (CollisionType.c, v)) (algoStep_out_smul r .a .c c u)
  · rfl
  · simpa using congrArg (fun v ↦ some (CollisionType.c, v)) (algoStep_out_smul r .b .c c u)
  · simpa using congrArg (fun v ↦ some (CollisionType.a, v)) (algoStep_out_smul r .b .a c u)
  · rfl
  · simpa using congrArg (fun v ↦ some (CollisionType.a, v)) (algoStep_out_smul r .c .a c u)
  · simpa using congrArg (fun v ↦ some (CollisionType.b, v)) (algoStep_out_smul r .c .b c u)
  · rfl

private lemma algoStep_inner_particleRev (ct : CollisionType) (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪euclidCross (euclidCross (particleRev u) (contactBasis ct.swapAC)) (particleRev u),
        particleRev u - ⟪particleRev u, contactBasis ct.swapAC⟫ • contactBasis ct.swapAC⟫ =
      -⟪euclidCross (euclidCross u (contactBasis ct)) u,
        u - ⟪u, contactBasis ct⟫ • contactBasis ct⟫ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, inner_eq_sum]
  cases ct <;> simp [basisEx_def, basisEy_def, basisEz_def]

private lemma algoStep_out_particleRev (r : ℝ) (ct ct' : CollisionType)
    (u : EuclideanSpace ℝ (Fin 3)) :
    euclidCross (matAct (collMatrix r ct'.swapAC)
        (euclidCross (euclidCross (particleRev u) (contactBasis ct.swapAC)) (particleRev u)))
        (euclidCross (contactBasis ct'.swapAC) (particleRev u)) =
      particleRev (euclidCross (matAct (collMatrix r ct')
        (euclidCross (euclidCross u (contactBasis ct)) u))
        (euclidCross (contactBasis ct') u)) := by
  cases ct <;> cases ct' <;>
    (apply vec3_ext <;>
      simp only [CollisionType.swapAC_a, CollisionType.swapAC_b, CollisionType.swapAC_c,
        collMatrix_a, collMatrix_b, collMatrix_c, collMatrixA_def, collMatrixB_def, collMatrixC_def,
        contactBasis_a, contactBasis_b, contactBasis_c, basisEx_def, basisEy_def, basisEz_def,
        particleRev_apply_zero, particleRev_apply_one, particleRev_apply_two,
        euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two,
        matAct_apply_zero, matAct_apply_one, matAct_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one,
        vec3Mk_apply_two, Matrix.of_apply, Matrix.cons_val] <;> ring)

/-- Symmetry of a single geometric collision step `algoStep` under `particleRev` and
`CollisionType.swapAC`. -/
theorem algoStep_particleRev (r : ℝ) (ct : CollisionType) (u : EuclideanSpace ℝ (Fin 3)) :
    algoStep r ct.swapAC (particleRev u) =
      (algoStep r ct u).map fun x ↦ (x.1.swapAC, particleRev x.2) := by
  have hin := algoStep_inner_particleRev ct u
  cases ct <;>
    (simp only [CollisionType.swapAC_a, CollisionType.swapAC_b, CollisionType.swapAC_c] at hin ⊢;
     rw [algoStep_def, algoStep_def]; dsimp only; rw [hin];
     split_ifs <;> try (exfalso; linarith))
  · simpa using congrArg (fun v ↦ some (CollisionType.a, v)) (algoStep_out_particleRev r .a .c u)
  · simpa using congrArg (fun v ↦ some (CollisionType.b, v)) (algoStep_out_particleRev r .a .b u)
  · rfl
  · simpa using congrArg (fun v ↦ some (CollisionType.c, v)) (algoStep_out_particleRev r .b .a u)
  · simpa using congrArg (fun v ↦ some (CollisionType.a, v)) (algoStep_out_particleRev r .b .c u)
  · rfl
  · simpa using congrArg (fun v ↦ some (CollisionType.b, v)) (algoStep_out_particleRev r .c .b u)
  · simpa using congrArg (fun v ↦ some (CollisionType.c, v)) (algoStep_out_particleRev r .c .a u)
  · rfl

/-- Symmetry of `algoBToB` under `particleRev` on `openQuadrantCone`, exchanging collision words
$\mathfrak{ab} \leftrightarrow \mathfrak{cb}$ and $\mathfrak{acb} \leftrightarrow
\mathfrak{cab}$. -/
theorem algoBToB_particleRev_of_mem_openQuadrantCone (r : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ openQuadrantCone) :
    algoBToB r (particleRev u) =
      (algoBToB r u).map fun x ↦ (x.1.map CollisionType.swapAC, particleRev x.2) := by
  have huR : particleRev u ∈ openQuadrantCone := (particleRev_mem_openQuadrantCone_iff u).mpr hu
  rw [algoBToB_def, algoBToB_def]; simp only [hu.1.not_gt, huR.1.not_gt, ↓reduceIte]
  have hstep1 := algoStep_particleRev r .b u
  simp only [CollisionType.swapAC_b] at hstep1; rw [hstep1]
  rcases algoStep r .b u with _ | ⟨c₁, u₁⟩; · rfl
  simp only [Option.map_some]; rw [algoStep_particleRev r c₁ u₁]
  rcases algoStep r c₁ u₁ with _ | ⟨c₂, u₂⟩; · rfl
  cases c₂ <;> simp only [Option.map_some, CollisionType.swapAC_a, CollisionType.swapAC_b,
      CollisionType.swapAC_c, List.map_cons, List.map_nil]
  · have h3 := algoStep_particleRev r .a u₂; simp only [CollisionType.swapAC_a] at h3; rw [h3]
    rcases algoStep r .a u₂ with _ | ⟨c₃, u₃⟩; · rfl
    cases c₃ <;> rfl
  · have h3 := algoStep_particleRev r .c u₂; simp only [CollisionType.swapAC_c] at h3; rw [h3]
    rcases algoStep r .c u₂ with _ | ⟨c₃, u₃⟩; · rfl
    cases c₃ <;> rfl

/-! ### Explicit collision branches and piecewise projective equivalence -/

/-- First collision step from $\mathfrak{b}$ when $u \in \mathrm{openQuadrantCone}$ and $0 < u_1$:
the next collision is $\mathfrak{a}$ and the unnormalized plane normal equals
$(u_0 u_1) (u_0 - \alpha u_1, -r u_1, -r u_2)$ with positive scalar factor $0 < u_0 u_1$. -/
theorem algoStep_b_of_coord_one_pos (r : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ openQuadrantCone) (hy : 0 < u 1) :
    0 < u 0 * u 1 ∧
      algoStep r .b u =
        some (.a, (u 0 * u 1) • vec3Mk (u 0 - restitutionAlpha r * u 1) (-r * u 1) (-r * u 2)) := by
  rw [mem_openQuadrantCone_iff] at hu; refine ⟨mul_pos hu.1 hy, ?_⟩
  have hs : -u 1 * (u 0 ^ 2 + u 2 ^ 2) < 0 :=
    by nlinarith [sq_pos_of_pos hu.1, sq_nonneg (u 2)]
  rw [algoStep_def]; dsimp only [contactBasis_b]
  rw [inner_initVel_projB, euclidCross_euclidCross_basisEy]; split_ifs <;> try linarith
  congr 1; refine Prod.ext rfl ?_; apply vec3_ext <;> simp [collMatrixA_def, basisEx_def] <;> ring

/-- First collision step from $\mathfrak{b}$ when $u \in \mathrm{openQuadrantCone}$ and $u_1 < 0$:
the next collision is $\mathfrak{c}$ and the unnormalized plane normal equals
$(u_1 u_2) (-r u_0, -r u_1, u_2 - \alpha u_1)$ with positive scalar factor $0 < u_1 u_2$. -/
theorem algoStep_b_of_coord_one_neg (r : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ openQuadrantCone) (hy : u 1 < 0) :
    0 < u 1 * u 2 ∧
      algoStep r .b u =
        some (.c, (u 1 * u 2) • vec3Mk (-r * u 0) (-r * u 1) (u 2 - restitutionAlpha r * u 1)) := by
  rw [mem_openQuadrantCone_iff] at hu; refine ⟨mul_pos_of_neg_of_neg hy hu.2, ?_⟩
  have hstep := (algoStep_b_of_coord_one_pos r ((particleRev_mem_openQuadrantCone_iff u).mpr hu)
    (by simp [hy])).2
  have hrev := algoStep_particleRev r .b (particleRev u)
  simp only [CollisionType.swapAC_b, particleRev_particleRev] at hrev
  rw [hrev, hstep]; simp only [Option.map_some, CollisionType.swapAC_a]
  congr 1; refine Prod.ext rfl ?_
  apply vec3_ext <;>
    simp only [particleRev_vec3Mk, particleRev_apply_zero, particleRev_apply_one,
      particleRev_apply_two, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_one,
      vec3Mk_apply_two] <;> ring

/-- Positive scalar factor $r u_0^3 u_1^4 (\alpha u_1 - u_0)$ relating `algoBToB` to $P_1 u$. -/
def scaleFactorAB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r * u 0 ^ 3 * u 1 ^ 4 * (restitutionAlpha r * u 1 - u 0)
theorem scaleFactorAB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    scaleFactorAB r u = r * u 0 ^ 3 * u 1 ^ 4 * (restitutionAlpha r * u 1 - u 0) := rfl

/-- Positive scalar factor $r^7 u_0^9 u_1^{10} (-u_2)^3 (u_0 - \alpha u_1)^3 (\alpha u_1 - u_2)$
relating `algoBToB` to $P_2 u$ on the $\mathfrak{acb}$ branch. -/
def scaleFactorACB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r ^ 7 * u 0 ^ 9 * u 1 ^ 10 * (-u 2) ^ 3 * (u 0 - restitutionAlpha r * u 1) ^ 3 *
    (restitutionAlpha r * u 1 - u 2)
theorem scaleFactorACB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    scaleFactorACB r u =
      r ^ 7 * u 0 ^ 9 * u 1 ^ 10 * (-u 2) ^ 3 * (u 0 - restitutionAlpha r * u 1) ^ 3 *
        (restitutionAlpha r * u 1 - u 2) := rfl

/-- Positive scalar factor $r (-u_2)^3 u_1^4 (u_2 - \alpha u_1)$ relating `algoBToB` to $P_3 u$. -/
def scaleFactorCB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r * (-u 2) ^ 3 * u 1 ^ 4 * (u 2 - restitutionAlpha r * u 1)
theorem scaleFactorCB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    scaleFactorCB r u = r * (-u 2) ^ 3 * u 1 ^ 4 * (u 2 - restitutionAlpha r * u 1) := rfl

/-- Positive scalar factor $r^7 u_0^3 u_1^{10} (-u_2)^9 (\alpha u_1 - u_2)^3 (u_0 - \alpha u_1)$
relating `algoBToB` to $P_4 u = P_2 u$ on the $\mathfrak{cab}$ branch. -/
def scaleFactorCAB (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r ^ 7 * u 0 ^ 3 * u 1 ^ 10 * (-u 2) ^ 9 * (restitutionAlpha r * u 1 - u 2) ^ 3 *
    (u 0 - restitutionAlpha r * u 1)
theorem scaleFactorCAB_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    scaleFactorCAB r u =
      r ^ 7 * u 0 ^ 3 * u 1 ^ 10 * (-u 2) ^ 9 * (restitutionAlpha r * u 1 - u 2) ^ 3 *
        (u 0 - restitutionAlpha r * u 1) := rfl

private lemma algoStep_a_inner_eq (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    let u₁ := vec3Mk (u 0 - restitutionAlpha r * u 1) (-r * u 1) (-r * u 2)
    ⟪euclidCross (euclidCross u₁ (contactBasis .a)) u₁,
        u₁ - ⟪u₁, contactBasis .a⟫ • contactBasis .a⟫ =
      r ^ 2 * (u 1 ^ 2 + u 2 ^ 2) * (restitutionAlpha r * u 1 - u 0) := by
  dsimp only; rw [inner_eq_sum, inner_eq_sum]
  simp only [contactBasis_a, basisEx_def, euclidCross_apply_zero, euclidCross_apply_one,
    euclidCross_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma algoStep_a_branch_ab {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hy : 0 < u 1) (hα : 0 < restitutionAlpha r * u 1 - u 0) :
    algoStep r .a (vec3Mk (u 0 - restitutionAlpha r * u 1) (-r * u 1) (-r * u 2)) =
      some (.b, (r * u 1 * (restitutionAlpha r * u 1 - u 0)) • matAct (bToBMatrix1 r) u) := by
  have hs_pos : 0 < r ^ 2 * (u 1 ^ 2 + u 2 ^ 2) * (restitutionAlpha r * u 1 - u 0) :=
    mul_pos (mul_pos (sq_pos_of_pos hr) (by nlinarith [sq_pos_of_pos hy, sq_nonneg (u 2)])) hα
  rw [algoStep_def]; dsimp only; rw [algoStep_a_inner_eq r u, matAct_bToBMatrix1]
  simp only [hs_pos, ↓reduceIte]; congr 1; refine Prod.ext rfl ?_
  apply vec3_ext <;>
    simp only [collMatrixB_def, basisEx_def, basisEy_def, euclidCross_apply_zero,
      euclidCross_apply_one, euclidCross_apply_two, matAct_apply_zero, matAct_apply_one,
      matAct_apply_two, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
      contactBasis_a, Matrix.of_apply, Matrix.cons_val] <;> ring

private lemma algoStep_a_branch_ac {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hy : 0 < u 1) (hα : restitutionAlpha r * u 1 - u 0 < 0) :
    algoStep r .a (vec3Mk (u 0 - restitutionAlpha r * u 1) (-r * u 1) (-r * u 2)) =
      some (.c, (r ^ 2 * (-u 2) * (u 0 - restitutionAlpha r * u 1)) •
        vec3Mk (restitutionAlpha r * u 1 - u 0) (r * u 1) (restitutionAlpha r * u 1 - u 2)) := by
  have hs_neg : r ^ 2 * (u 1 ^ 2 + u 2 ^ 2) * (restitutionAlpha r * u 1 - u 0) < 0 :=
    mul_neg_of_pos_of_neg
      (mul_pos (sq_pos_of_pos hr) (by nlinarith [sq_pos_of_pos hy, sq_nonneg (u 2)])) hα
  rw [algoStep_def]; dsimp only; rw [algoStep_a_inner_eq r u]
  simp only [hs_neg.not_gt, hs_neg, ↓reduceIte]; congr 1; refine Prod.ext rfl ?_
  apply vec3_ext <;>
    simp only [collMatrixC_def, basisEx_def, basisEz_def, euclidCross_apply_zero,
      euclidCross_apply_one, euclidCross_apply_two, matAct_apply_zero, matAct_apply_one,
      matAct_apply_two, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
      contactBasis_a, Matrix.of_apply, Matrix.cons_val] <;> ring

private lemma algoStep_c_branch_acb {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hz : u 2 < 0) (hy : 0 < u 1) (hα : restitutionAlpha r * u 1 - u 0 < 0) :
    algoStep r .c
        (vec3Mk (restitutionAlpha r * u 1 - u 0) (r * u 1) (restitutionAlpha r * u 1 - u 2)) =
      some (.b, (r * u 1 * (restitutionAlpha r * u 1 - u 2)) • matAct (bToBMatrix2 r) u) := by
  set u₂ := vec3Mk (restitutionAlpha r * u 1 - u 0) (r * u 1) (restitutionAlpha r * u 1 - u 2)
  have hαz : 0 < restitutionAlpha r * u 1 - u 2 := by
    have := restitutionAlpha_pos (by linarith : -1 < r); nlinarith
  have hs_eq : ⟪euclidCross (euclidCross u₂ (contactBasis .c)) u₂,
      u₂ - ⟪u₂, contactBasis .c⟫ • contactBasis .c⟫ =
      -(((u 0 - restitutionAlpha r * u 1) ^ 2 + r ^ 2 * u 1 ^ 2) *
        (restitutionAlpha r * u 1 - u 2)) := by
    rw [inner_eq_sum, inner_eq_sum]
    simp only [u₂, contactBasis_c, basisEz_def, euclidCross_apply_zero, euclidCross_apply_one,
      euclidCross_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hs_neg : -(((u 0 - restitutionAlpha r * u 1) ^ 2 + r ^ 2 * u 1 ^ 2) *
      (restitutionAlpha r * u 1 - u 2)) < 0 :=
    neg_neg_of_pos (mul_pos (by nlinarith [sq_pos_of_pos (by linarith : 0 < u 0 -
      restitutionAlpha r * u 1), sq_nonneg (r * u 1)]) hαz)
  rw [algoStep_def]; dsimp only; rw [hs_eq, matAct_bToBMatrix2]
  simp only [hs_neg.not_gt, hs_neg, ↓reduceIte]; congr 1; refine Prod.ext rfl ?_
  apply vec3_ext <;> simp [u₂, collMatrixB_def, basisEz_def, basisEy_def] <;> ring

/-- On `branchCone r .one` ($\{x > 0, z < 0, y > 0, \alpha y - x > 0\}$) with $0 < r$, `algoBToB`
follows the two-collision sequence $[\mathfrak{a}, \mathfrak{b}]$ and returns
`scaleFactorAB r u • matAct (bToBMatrix1 r) u` with `0 < scaleFactorAB r u`. -/
theorem algoBToB_eq_ab_of_mem_branchCone_one {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ branchCone r .one) :
    0 < scaleFactorAB r u ∧
      algoBToB r u = some ([.a, .b], scaleFactorAB r u • matAct (bToBMatrix1 r) u) := by
  rcases (mem_branchCone_one_iff r u).mp hu with ⟨hx, hz, hy, hα⟩
  refine ⟨by rw [scaleFactorAB_def]; positivity, ?_⟩
  obtain ⟨hc₁, hstep1⟩ := algoStep_b_of_coord_one_pos r ⟨hx, hz⟩ hy
  rw [algoBToB_def]; simp only [hx.not_gt, ↓reduceIte, hstep1]
  rw [algoStep_smul_of_pos r .a hc₁, algoStep_a_branch_ab hr hy hα]
  simp only [Option.map_some, smul_smul, scaleFactorAB_def]; congr 2; congr 1; ring

/-- When $0 < r$, $u \in \mathrm{openQuadrantCone}$, $0 < u_1$, and $\alpha u_1 - u_0 < 0$,
`algoBToB` follows $[\mathfrak{a}, \mathfrak{c}, \mathfrak{b}]$ and returns
`scaleFactorACB r u • matAct (bToBMatrix2 r) u` with `0 < scaleFactorACB r u`. -/
theorem algoBToB_eq_acb {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ openQuadrantCone) (hy : 0 < u 1)
    (hα : restitutionAlpha r * u 1 - u 0 < 0) :
    0 < scaleFactorACB r u ∧
      algoBToB r u = some ([.a, .c, .b], scaleFactorACB r u • matAct (bToBMatrix2 r) u) := by
  rcases (mem_openQuadrantCone_iff u).mp hu with ⟨hx, hz⟩
  have hα_pos : 0 < restitutionAlpha r := restitutionAlpha_pos (by linarith)
  have hαz : 0 < restitutionAlpha r * u 1 - u 2 := by nlinarith
  have hxα : 0 < u 0 - restitutionAlpha r * u 1 := by linarith
  have hz_pos : 0 < -u 2 := neg_pos.mpr hz
  obtain ⟨hc₁, hstep1⟩ := algoStep_b_of_coord_one_pos r ⟨hx, hz⟩ hy
  refine ⟨by rw [scaleFactorACB_def]; positivity, ?_⟩
  rw [algoBToB_def]; simp only [hx.not_gt, ↓reduceIte, hstep1]
  rw [algoStep_smul_of_pos r .a hc₁, algoStep_a_branch_ac hr hy hα]; simp only [Option.map_some,
    smul_smul]
  rw [algoStep_smul_of_pos r .c (by positivity), algoStep_c_branch_acb hr hz hy hα]
  simp only [Option.map_some, smul_smul, scaleFactorACB_def]; congr 2; congr 1; ring

/-- On `branchCone r .three` ($\{x > 0, z < 0, y < 0, \alpha y - z < 0\}$) with $0 < r$, `algoBToB`
follows $[\mathfrak{c}, \mathfrak{b}]$ and returns `scaleFactorCB r u • matAct (bToBMatrix3 r) u`
with `0 < scaleFactorCB r u`. -/
theorem algoBToB_eq_cb_of_mem_branchCone_three {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ branchCone r .three) :
    0 < scaleFactorCB r u ∧
      algoBToB r u = some ([.c, .b], scaleFactorCB r u • matAct (bToBMatrix3 r) u) := by
  have huR : particleRev u ∈ branchCone r .one := by
    rw [particleRev_mem_branchCone_iff, BranchSymbol.swap13_one]; exact hu
  obtain ⟨hposR, habR⟩ := algoBToB_eq_ab_of_mem_branchCone_one hr huR
  have hsc : scaleFactorCB r u = scaleFactorAB r (particleRev u) := by
    rw [scaleFactorCB_def, scaleFactorAB_def]; simp; ring
  refine ⟨hsc ▸ hposR, ?_⟩
  have hrev := algoBToB_particleRev_of_mem_openQuadrantCone r
    (branchCone_subset_openQuadrantCone r .one huR)
  rw [particleRev_particleRev, habR] at hrev
  simpa only [Option.map_some, List.map_cons, List.map_nil, CollisionType.swapAC_a,
    CollisionType.swapAC_b, particleRev_smul, ← bToBMatrix_one, particleRev_matAct_bToBMatrix,
    BranchSymbol.swap13_one, bToBMatrix_three, particleRev_particleRev, ← hsc] using hrev

/-- When $0 < r$, $u \in \mathrm{openQuadrantCone}$, $u_1 < 0$, and $0 < \alpha u_1 - u_2$,
`algoBToB` follows $[\mathfrak{c}, \mathfrak{a}, \mathfrak{b}]$ and returns
`scaleFactorCAB r u • matAct (bToBMatrix2 r) u` with `0 < scaleFactorCAB r u`. -/
theorem algoBToB_eq_cab {r : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < r) (hu : u ∈ openQuadrantCone) (hy : u 1 < 0)
    (hα : 0 < restitutionAlpha r * u 1 - u 2) :
    0 < scaleFactorCAB r u ∧
      algoBToB r u = some ([.c, .a, .b], scaleFactorCAB r u • matAct (bToBMatrix2 r) u) := by
  have huR : particleRev u ∈ openQuadrantCone := (particleRev_mem_openQuadrantCone_iff u).mpr hu
  have hαR : restitutionAlpha r * (particleRev u) 1 - (particleRev u) 0 < 0 := by simp; linarith
  obtain ⟨hposR, hacbR⟩ := algoBToB_eq_acb hr huR (by simp [hy]) hαR
  have hsc : scaleFactorCAB r u = scaleFactorACB r (particleRev u) := by
    rw [scaleFactorCAB_def, scaleFactorACB_def]; simp; ring
  refine ⟨hsc ▸ hposR, ?_⟩
  have hp2 : particleRev (matAct (bToBMatrix2 r) (particleRev u)) = matAct (bToBMatrix2 r) u := by
    rw [← bToBMatrix_two, particleRev_matAct_bToBMatrix, BranchSymbol.swap13_two,
      particleRev_particleRev]
  have hrev := algoBToB_particleRev_of_mem_openQuadrantCone r huR
  rw [particleRev_particleRev, hacbR] at hrev
  simpa only [Option.map_some, List.map_cons, List.map_nil, CollisionType.swapAC_a,
    CollisionType.swapAC_b, CollisionType.swapAC_c, particleRev_smul, hp2, ← hsc] using hrev

/-- Whenever $u_1 = 0$, $q(0) \cdot v(0) = 0$ and `algoStep r .b u` returns `none`. -/
@[simp, grind =] theorem algoStep_b_eq_none_of_coord_one_eq_zero (r : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hy : u 1 = 0) : algoStep r .b u = none := by
  rw [algoStep_def]; dsimp only [contactBasis_b]; rw [inner_initVel_projB, hy]; simp

/-- Whenever $u_1 = 0$, `algoBToB r u` returns `none` (simultaneous disjoint $\mathfrak{a}$ and
$\mathfrak{c}$ collisions). -/
@[simp, grind =] theorem algoBToB_eq_none_of_coord_one_eq_zero (r : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hy : u 1 = 0) : algoBToB r u = none := by
  rw [algoBToB_def]
  have hy₀ : (if u 0 < 0 then -u else u) 1 = 0 := by split_ifs <;> simp [hy]
  simp [algoStep_b_eq_none_of_coord_one_eq_zero r hy₀]

/-- Whenever $u_1 = 0$, `algoSphericalBToB r u` returns `none`. -/
@[simp, grind =] theorem algoSphericalBToB_eq_none_of_coord_one_eq_zero (r : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hy : u 1 = 0) : algoSphericalBToB r u = none := by
  rw [algoSphericalBToB_def, algoBToB_eq_none_of_coord_one_eq_zero r hy]; rfl

/-- Every vector in `openQuadrantCone` with $u_1 = 0$ lies in `branchCone r .two`. -/
theorem mem_branchCone_two_of_coord_one_eq_zero (r : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ openQuadrantCone) (hy : u 1 = 0) : u ∈ branchCone r .two := by
  rcases (mem_openQuadrantCone_iff u).mp hu with ⟨hx, hz⟩
  rw [mem_branchCone_two_iff, hy]; exact ⟨hx, hz, by linarith, by linarith⟩

/-- Explicit unit-sphere witness in `regularBilliardLocus r` on $u_1 = 0$ for which
`algoSphericalBToB r u = none` while `orientVec u ∈ branchCone r .two`. -/
theorem exists_mem_regularBilliardLocus_algoSphericalBToB_eq_none (r : ℝ) :
    ∃ u ∈ regularBilliardLocus r,
      u 1 = 0 ∧ orientVec u ∈ branchCone r .two ∧ algoSphericalBToB r u = none := by
  let s := Real.sqrt 2 / 2
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two
  refine ⟨vec3Mk s 0 (-s), ?_, rfl, ?_, algoSphericalBToB_eq_none_of_coord_one_eq_zero r rfl⟩
  · have hsq : ‖vec3Mk s 0 (-s)‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum]; simp only [s, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      calc (Real.sqrt 2 / 2) ^ 2 + 0 ^ 2 + (-(Real.sqrt 2 / 2)) ^ 2
        _ = Real.sqrt 2 ^ 2 / 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt (by positivity)]; norm_num
    have hnorm : ‖vec3Mk s 0 (-s)‖ = 1 := by nlinarith [norm_nonneg (vec3Mk s 0 (-s))]
    rw [mem_regularBilliardLocus_iff, mem_billiardDomainX_iff]
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, hnorm, true_and]
    exact ⟨Or.inl ⟨hs_pos.le, by linarith⟩, hs_pos.ne', by linarith, by linarith, by linarith⟩
  · rw [orientVec_eq_self_of_pos hs_pos]
    exact mem_branchCone_two_of_coord_one_eq_zero r ⟨hs_pos, neg_lt_zero.mpr hs_pos⟩ rfl

/-- When $-1 < r$, `⋃ s, branchCone r s` equals `openQuadrantCone` minus the two switching planes
$\alpha u_1 - u_0 = 0$ and $\alpha u_1 - u_2 = 0$. -/
theorem mem_iUnion_branchCone_iff {r : ℝ} (hr : -1 < r) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ (⋃ s : BranchSymbol, branchCone r s) ↔
      u ∈ openQuadrantCone ∧
        restitutionAlpha r * u 1 - u 0 ≠ 0 ∧ restitutionAlpha r * u 1 - u 2 ≠ 0 := by
  have hα : 0 < restitutionAlpha r := restitutionAlpha_pos hr
  rw [Set.mem_iUnion]; refine ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩; refine ⟨branchCone_subset_openQuadrantCone r s hs, ?_⟩; cases s
    · exact ⟨hs.2.2.2.ne',
        (by nlinarith [hs.2.1, hs.2.2.1] : 0 < restitutionAlpha r * u 1 - u 2).ne'⟩
    · exact ⟨hs.2.2.1.ne, hs.2.2.2.ne'⟩
    · exact ⟨(by nlinarith [hs.1, hs.2.2.1] : restitutionAlpha r * u 1 - u 0 < 0).ne, hs.2.2.2.ne⟩
  · rintro ⟨⟨hx, hz⟩, hαx, hαz⟩
    rcases lt_trichotomy (u 1) 0 with hy | hy | hy
    · rcases lt_or_gt_of_ne hαz with hlt | hgt
      · exact ⟨.three, hx, hz, hy, hlt⟩
      · exact ⟨.two, hx, hz, by nlinarith, hgt⟩
    · exact ⟨.two, mem_branchCone_two_of_coord_one_eq_zero r ⟨hx, hz⟩ hy⟩
    · rcases lt_or_gt_of_ne hαx with hlt | hgt
      · exact ⟨.two, hx, hz, hlt, by nlinarith⟩
      · exact ⟨.one, hx, hz, hy, hgt⟩

/-- For $-1 < r$ and $u \in \mathrm{regularBilliardLocus}\,r$, `orientVec u` belongs to
`branchCone r (branchOf r u)`. -/
theorem orientVec_mem_branchCone_of_mem_regularBilliardLocus {r : ℝ} (hr : -1 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ regularBilliardLocus r) :
    orientVec u ∈ branchCone r (branchOf r u) := by
  rcases (mem_regularBilliardLocus_iff r u).mp hu with ⟨huX, hx0, hz0, hαx, hαz⟩
  rcases (mem_posBilliardDomainX_iff _).mp (orientVec_mem_posBilliardDomainX huX) with ⟨_, hox, hoz⟩
  have hdich : orientVec u = u ∨ orientVec u = -u := by
    rw [orientVec_eq_ite_of_ne_zero hx0]; split_ifs <;> simp
  have hmem : orientVec u ∈ openQuadrantCone ∧
      (restitutionAlpha r * (orientVec u) 1 - (orientVec u) 0 ≠ 0 ∧
        restitutionAlpha r * (orientVec u) 1 - (orientVec u) 2 ≠ 0) := by
    rcases hdich with h | h <;> rw [h] at hox hoz ⊢
    · exact ⟨⟨lt_of_le_of_ne hox hx0.symm, lt_of_le_of_ne hoz hz0⟩, hαx, hαz⟩
    · simp only [WithLp.ofLp_neg, Pi.neg_apply] at hox hoz ⊢
      exact ⟨⟨lt_of_le_of_ne hox (neg_ne_zero.mpr hx0).symm,
        lt_of_le_of_ne hoz (neg_ne_zero.mpr hz0)⟩,
        fun h0 ↦ hαx (by linarith), fun h0 ↦ hαz (by linarith)⟩
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ((mem_iUnion_branchCone_iff hr (orientVec u)).mpr hmem)
  have hbs : branchOf r u = s := by
    rw [← branchOf_orientVec]; exact branchOf_eq_of_mem_branchCone hs
  rwa [hbs]

/-- On `regularBilliardLocus r` (for $-1 < r$), `sphericalBToB r u` equals the normalized linear
action of `bToBMatrix r (branchOf r u)` on `orientVec u`. -/
theorem sphericalBToB_eq_of_mem_regularBilliardLocus {r : ℝ} (hr : -1 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ regularBilliardLocus r) :
    sphericalBToB r u =
      ‖matAct (bToBMatrix r (branchOf r u)) (orientVec u)‖⁻¹ •
        matAct (bToBMatrix r (branchOf r u)) (orientVec u) := by
  have hcone := orientVec_mem_branchCone_of_mem_regularBilliardLocus hr hu
  rw [← sphericalBToB_orientVec, sphericalBToB_def, piecewiseBToB_eq_matAct_of_mem_branchCone hcone]

/-- For $0 < r$ and $u \in \mathrm{strictRegularBilliardLocus}\,r$, `algoBToB r u` terminates along
one of $[\mathfrak{a}, \mathfrak{b}]$, $[\mathfrak{c}, \mathfrak{b}]$,
$[\mathfrak{a}, \mathfrak{c}, \mathfrak{b}]$, or $[\mathfrak{c}, \mathfrak{a}, \mathfrak{b}]$ and
returns a positive real scalar multiple of `piecewiseBToB r u`. -/
theorem algoBToB_of_mem_strictRegularBilliardLocus {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ strictRegularBilliardLocus r) :
    ∃ (collSeq : List CollisionType) (c : ℝ),
      collSeq ∈ ({[.a, .b], [.c, .b], [.a, .c, .b], [.c, .a, .b]} : Set (List CollisionType)) ∧
        0 < c ∧ algoBToB r u = some (collSeq, c • piecewiseBToB r u) := by
  rcases (mem_strictRegularBilliardLocus_iff r u).mp hu with ⟨huReg, hy0⟩
  have hx0 : u 0 ≠ 0 := ((mem_regularBilliardLocus_iff r u).mp huReg).2.1
  set u₀ := orientVec u
  have hcone : u₀ ∈ branchCone r (branchOf r u) :=
    orientVec_mem_branchCone_of_mem_regularBilliardLocus (by linarith) huReg
  have halgo_orient : algoBToB r u = algoBToB r u₀ := by
    have hu₀_pos : 0 < u₀ 0 := (branchCone_subset_openQuadrantCone r _ hcone).1
    have hu₀_ite : (if u 0 < 0 then -u else u) = u₀ := (orientVec_eq_ite_of_ne_zero hx0).symm
    rw [algoBToB_def, algoBToB_def, hu₀_ite]; simp only [hu₀_pos.not_gt, ↓reduceIte]
  have hy₀ : u₀ 1 ≠ 0 := by
    dsimp only [u₀]; rw [orientVec_eq_ite_of_ne_zero hx0]; split_ifs <;> simp [hy0]
  rw [halgo_orient, ← piecewiseBToB_orientVec, piecewiseBToB_eq_matAct_of_mem_branchCone hcone]
  rcases s_eq : branchOf r u with _ | _ | _ <;> rw [s_eq] at hcone
  · obtain ⟨hc, hab⟩ := algoBToB_eq_ab_of_mem_branchCone_one hr hcone
    exact ⟨[.a, .b], scaleFactorAB r u₀, by simp, hc, by simpa [bToBMatrix_one] using hab⟩
  · rcases (mem_branchCone_two_iff r u₀).mp hcone with ⟨hx, hz, hαx, hαz⟩
    rcases lt_or_gt_of_ne hy₀ with hy_neg | hy_pos
    · obtain ⟨hc, hcab⟩ := algoBToB_eq_cab hr ⟨hx, hz⟩ hy_neg hαz
      exact ⟨[.c, .a, .b], scaleFactorCAB r u₀, by simp, hc, by simpa [bToBMatrix_two] using hcab⟩
    · obtain ⟨hc, hacb⟩ := algoBToB_eq_acb hr ⟨hx, hz⟩ hy_pos hαx
      exact ⟨[.a, .c, .b], scaleFactorACB r u₀, by simp, hc, by simpa [bToBMatrix_two] using hacb⟩
  · obtain ⟨hc, hcb⟩ := algoBToB_eq_cb_of_mem_branchCone_three hr hcone
    exact ⟨[.c, .b], scaleFactorCB r u₀, by simp, hc, by simpa [bToBMatrix_three] using hcb⟩

/-- For $0 < r$ and every $u \in \mathrm{strictRegularBilliardLocus}\,r$, the normalized geometric
$\mathfrak{b}$-to-$\mathfrak{b}$ algorithm `algoSphericalBToB` coincides with `sphericalBToB`. -/
theorem algoSphericalBToB_eq_sphericalBToB {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ strictRegularBilliardLocus r) :
    algoSphericalBToB r u = some (sphericalBToB r u) := by
  obtain ⟨collSeq, c, _, hc, halgo⟩ := algoBToB_of_mem_strictRegularBilliardLocus hr hu
  rw [algoSphericalBToB_def, halgo, Option.map_some, sphericalBToB_def]; dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; congr 1; field_simp [hc.ne']

/-- Projective action equivalence: for $0 < r$ and $u \in \mathrm{strictRegularBilliardLocus}\,r$,
`algoBToB r u` produces a nonzero vector $u'$ (`0 < ‖u'‖`) whose projective class in
$\mathbb{P}_2(\mathbb{R})$ equals `projBToB r hr.ne' (Projectivization.mk ℝ u hu_ne)`. -/
theorem algoBToB_projBToB_eq_of_mem_strictRegularBilliardLocus {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ strictRegularBilliardLocus r) :
    ∃ collSeq u',
      algoBToB r u = some (collSeq, u') ∧ 0 < ‖u'‖ ∧
        ∀ (hu' : u' ≠ 0) (hu_ne : u ≠ 0),
          Projectivization.mk ℝ u' hu' = projBToB r hr.ne' (Projectivization.mk ℝ u hu_ne) := by
  obtain ⟨collSeq, c, _, hc, halgo⟩ := algoBToB_of_mem_strictRegularBilliardLocus hr hu
  have hu_norm := (mem_billiardDomainX_iff u).mp ((mem_regularBilliardLocus_iff r u).mp hu.1).1 |>.1
  have hu_ne₀ : u ≠ 0 := by rw [← norm_pos_iff, hu_norm]; exact zero_lt_one
  have hu'_pos : 0 < ‖c • piecewiseBToB r u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_pos hc (norm_pos_iff.mpr (piecewiseBToB_ne_zero hr.ne' hu_ne₀))
  refine ⟨collSeq, c • piecewiseBToB r u, halgo, hu'_pos, fun _ _ ↦ ?_⟩
  rw [projBToB_mk, Projectivization.mk_eq_mk_iff']; exact ⟨c, rfl⟩


end

end Papers.arxiv_2512_24812
