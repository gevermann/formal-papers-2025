module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ellipsoid Pair Geometry, Inertial Parameters, and Spin-Spin Resonances

Formalization of Section 2 (Assumptions A, B, and C; Definitions 1 and 2) and
the Section 3 preamble (normalized masses, principal moments of inertia, oblateness and flattening
constraints, and nondimensional parameters) of Adrián P. Bustamante, Alessandra Celletti, and
Christoph Lhotka, *The dynamics of the spin-spin problem in Celestial Mechanics*
(`CNSNS_2024.tex`, `arXiv:2510.21953`).

## Main declarations

- **Single triaxial ellipsoid (`TriaxialEllipsoid`)**:
  - `Papers.arxiv_2510_21953.TriaxialEllipsoid`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.solidSet`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.zero_mem_solidSet`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.neg_mem_solidSet`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.convex_solidSet`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.isCompact_solidSet`: homogeneous triaxial ellipsoid
    with semiaxes $\mathsf{a} \ge \mathsf{b} \ge \mathsf{c} > 0$ and its compact, convex,
    centrally symmetric solid in $\mathbb{R}^3$.
  - `Papers.arxiv_2510_21953.TriaxialEllipsoid.inertiaA`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.inertiaB`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.inertiaC`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.oblatenessD`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.flatteningQ`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.IsStrictlyTriaxial`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos`,
    `Papers.arxiv_2510_21953.TriaxialEllipsoid.ofInertia`: principal moments $A \le B \le C$,
    equatorial oblateness $d = B - A$, flattening $q = 2C - B - A$, inertial bounds, and exact
    inverse construction from $(M, C, d, q)$.
- **Normalized binary ellipsoid pair (`BinaryEllipsoids`)**:
  - `Papers.arxiv_2510_21953.BinaryEllipsoids`, `Papers.arxiv_2510_21953.BinaryEllipsoids.M₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.M₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.C₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.C₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.d₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.d₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.q₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.q₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.reducedMass`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.gravConst`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.meanMotion`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.lambda₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.lambda₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.sigma₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.sigma₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.qHat₁`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.qHat₂`,
    `Papers.arxiv_2510_21953.BinaryEllipsoids.inertiaC₁_mul_sigma₂_eq`: normalized two-body units
    $M_1 + M_2 = 1$, $C_1 + C_2 = 1$, Kepler's third law, normalized constraints, and
    nondimensional parameters $(\lambda_j, \sigma_j, \hat{q}_j)$ with $C_1 \sigma_2 = C_2 \sigma_1$.
  - `Papers.arxiv_2510_21953.patroclusMenoetius`, `Papers.arxiv_2510_21953.symmetricBinary`,
    `Papers.arxiv_2510_21953.asymmetricErratumBinary`: concrete non-degenerate binary systems.
- **Physical assumptions and spin-orbit / spin-spin resonances**:
  - `Papers.arxiv_2510_21953.IsSpinAxisPerpPlane`,
    `Papers.arxiv_2510_21953.IsSpinAxisAlongShortestAxis`,
    `Papers.arxiv_2510_21953.longestAxis_mem_orbitalPlane_of_assumptions_AB`,
    `Papers.arxiv_2510_21953.IsBarycentricKeplerOrbit`: Assumptions A, B, and C in $\mathbb{R}^3$
    with
    a joint circular Keplerian witness for `patroclusMenoetius`.
  - `Papers.arxiv_2510_21953.IsPeriodicSpinOrbitResonance`,
    `Papers.arxiv_2510_21953.IsSpinOrbitResonance`,
    `Papers.arxiv_2510_21953.IsPeriodicSpinSpinResonance`,
    `Papers.arxiv_2510_21953.IsSpinSpinResonance`,
    `Papers.arxiv_2510_21953.isSpinOrbitResonance_of_bdd_resonantAngle`,
    `Papers.arxiv_2510_21953.IsPeriodicSpinOrbitResonance.isSpinOrbitResonance`: periodic and
    asymptotic mean-rotation-rate spin-orbit and spin-spin resonances, implications from bounded
    resonant angles and continuous periodic motions, and concrete `1:1` and `3:2` witnesses.

## Source correspondence

Corresponds to `CNSNS_2024.tex`:
- Section 2: Assumptions A, B, and C (lines 180–190, 268), Definition 1
  (lines 206–210), and Definition 2 (`\label{def:res2}`, lines 214–219).
- Section 3 preamble (`\label{sec:equations}`, lines 224–251, 358–364) & Section 5.1.1 (line 579):
  normalized units, Kepler's third law, principal moments and normalized inertial constraints,
  nondimensional parameters $(\lambda_j, \sigma_j, \hat{q}_j)$, and Patroclus–Menoetius parameters.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_21953

/-! ### 1. Triaxial Ellipsoids, Solid Geometry, and Moments of Inertia -/

/-- A homogeneous rigid triaxial ellipsoid with mass $M > 0$ and ordered semiaxes
$\mathsf{a} \ge \mathsf{b} \ge \mathsf{c} > 0$. -/
@[ext]
structure TriaxialEllipsoid where
  /-- Mass $M > 0$ of the ellipsoid. -/
  mass : ℝ
  /-- Longest physical semiaxis $\mathsf{a}$. -/
  a : ℝ
  /-- Intermediate physical semiaxis $\mathsf{b}$. -/
  b : ℝ
  /-- Shortest physical semiaxis $\mathsf{c}$. -/
  c : ℝ
  /-- Strict positivity of mass. -/
  mass_pos : 0 < mass
  /-- Strict positivity of the shortest semiaxis. -/
  c_pos : 0 < c
  /-- Ordering $\mathsf{c} \le \mathsf{b}$. -/
  c_le_b : c ≤ b
  /-- Ordering $\mathsf{b} \le \mathsf{a}$. -/
  b_le_a : b ≤ a

namespace TriaxialEllipsoid

/-- Strict positivity of the intermediate semiaxis $\mathsf{b}$. -/
theorem b_pos (E : TriaxialEllipsoid) : 0 < E.b := lt_of_lt_of_le E.c_pos E.c_le_b
/-- Strict positivity of the longest semiaxis $\mathsf{a}$. -/
theorem a_pos (E : TriaxialEllipsoid) : 0 < E.a := lt_of_lt_of_le E.b_pos E.b_le_a
/-- Ordering $\mathsf{c} \le \mathsf{a}$. -/
theorem c_le_a (E : TriaxialEllipsoid) : E.c ≤ E.a := le_trans E.c_le_b E.b_le_a

/-- Standard basis vector in $\mathbb{R}^3$ along coordinate `i`. -/
def basisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
/-- Definitional expansion of `TriaxialEllipsoid.basisVec`. -/
theorem basisVec_def (i : Fin 3) : basisVec i = EuclideanSpace.single i (1 : ℝ) := rfl
/-- Evaluation of `basisVec` at a coordinate index. -/
@[simp, grind =]
theorem basisVec_apply (i j : Fin 3) : basisVec i j = if i = j then (1 : ℝ) else 0 := by
  simp [basisVec, EuclideanSpace.single, PiLp.single_apply, eq_comm]
/-- Inner product of two standard basis vectors in $\mathbb{R}^3$. -/
@[simp]
theorem inner_basisVec (i j : Fin 3) :
    ⟪basisVec i, basisVec j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
  simp [basisVec, EuclideanSpace.inner_single_left]

/-- The solid 3D ellipsoid body
$\{x \in \mathbb{R}^3 : x_0^2 / \mathsf{a}^2 + x_1^2 / \mathsf{b}^2 + x_2^2 / \mathsf{c}^2 \le 1\}$.
-/
def solidSet (E : TriaxialEllipsoid) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.b ^ 2 + x 2 ^ 2 / E.c ^ 2 ≤ 1}
/-- Definitional expansion of `TriaxialEllipsoid.solidSet`. -/
theorem solidSet_def (E : TriaxialEllipsoid) :
    E.solidSet = {x | x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.b ^ 2 + x 2 ^ 2 / E.c ^ 2 ≤ 1} := rfl
/-- Membership characterization for `TriaxialEllipsoid.solidSet`. -/
@[simp, grind =]
theorem mem_solidSet_iff (E : TriaxialEllipsoid) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ E.solidSet ↔ x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.b ^ 2 + x 2 ^ 2 / E.c ^ 2 ≤ 1 := Iff.rfl

/-- The origin `0` belongs to `E.solidSet`. -/
theorem zero_mem_solidSet (E : TriaxialEllipsoid) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ E.solidSet := by simp [mem_solidSet_iff]
/-- Central symmetry: if `x ∈ E.solidSet`, then `-x ∈ E.solidSet`. -/
theorem neg_mem_solidSet {E : TriaxialEllipsoid} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ E.solidSet) : -x ∈ E.solidSet := by simpa [mem_solidSet_iff] using hx

private lemma sq_div_convex_comb_le {s t u v d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hd : 0 < d) :
    (s * u + t * v) ^ 2 / d ≤ s * (u ^ 2 / d) + t * (v ^ 2 / d) := by
  have hsq : (s * u + t * v) ^ 2 ≤ s * u ^ 2 + t * v ^ 2 := by
    have hdiff : s * u ^ 2 + t * v ^ 2 - (s * u + t * v) ^ 2 = s * t * (u - v) ^ 2 := by
      calc s * u ^ 2 + t * v ^ 2 - (s * u + t * v) ^ 2
          = (s + t) * (s * u ^ 2 + t * v ^ 2) - (s * u + t * v) ^ 2 := by rw [hst, one_mul]
        _ = s * t * (u - v) ^ 2 := by ring
    linarith [show 0 ≤ s * t * (u - v) ^ 2 by positivity]
  have hdiv := div_le_div_of_nonneg_right hsq hd.le
  linarith [show (s * u ^ 2 + t * v ^ 2) / d = s * (u ^ 2 / d) + t * (v ^ 2 / d) by ring]

/-- The solid ellipsoid `E.solidSet` is convex in $\mathbb{R}^3$. -/
theorem convex_solidSet (E : TriaxialEllipsoid) : Convex ℝ E.solidSet := by
  intro x hx y hy s t hs ht hst
  rw [mem_solidSet_iff] at hx hy ⊢
  have h0 := sq_div_convex_comb_le hs ht hst (sq_pos_of_pos E.a_pos) (u := x 0) (v := y 0)
  have h1 := sq_div_convex_comb_le hs ht hst (sq_pos_of_pos E.b_pos) (u := x 1) (v := y 1)
  have h2 := sq_div_convex_comb_le hs ht hst (sq_pos_of_pos E.c_pos) (u := x 2) (v := y 2)
  have hcomb : s * (x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.b ^ 2 + x 2 ^ 2 / E.c ^ 2) +
      t * (y 0 ^ 2 / E.a ^ 2 + y 1 ^ 2 / E.b ^ 2 + y 2 ^ 2 / E.c ^ 2) ≤ s * 1 + t * 1 :=
    add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The solid ellipsoid `E.solidSet` is closed in $\mathbb{R}^3$. -/
theorem isClosed_solidSet (E : TriaxialEllipsoid) : IsClosed E.solidSet := by
  rw [solidSet_def]
  have hc (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.b ^ 2 + x 2 ^ 2 / E.c ^ 2 :=
    ((((hc 0).pow 2).div_const _).add (((hc 1).pow 2).div_const _)).add
      (((hc 2).pow 2).div_const _)
  exact isClosed_le hcont continuous_const

/-- The solid ellipsoid is contained in the closed ball of radius $\mathsf{a}$. -/
theorem solidSet_subset_closedBall (E : TriaxialEllipsoid) :
    E.solidSet ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) E.a := by
  intro x hx
  rw [mem_solidSet_iff] at hx
  rw [mem_closedBall, dist_zero_right]
  have ha2 : 0 < E.a ^ 2 := sq_pos_of_pos E.a_pos
  have hx1 : x 1 ^ 2 / E.a ^ 2 ≤ x 1 ^ 2 / E.b ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos E.b_pos)
      (by nlinarith [E.b_pos, E.b_le_a])
  have hx2 : x 2 ^ 2 / E.a ^ 2 ≤ x 2 ^ 2 / E.c ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos E.c_pos)
      (by nlinarith [E.c_pos, E.c_le_a])
  have hsum : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / E.a ^ 2 ≤ 1 := by
    linarith [show (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / E.a ^ 2 =
      x 0 ^ 2 / E.a ^ 2 + x 1 ^ 2 / E.a ^ 2 + x 2 ^ 2 / E.a ^ 2 by ring]
  have hnorm_sq : ‖x‖ ^ 2 ≤ E.a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact (div_le_one ha2).mp hsum
  exact le_of_sq_le_sq hnorm_sq E.a_pos.le

/-- The closed ball of radius $\mathsf{c}$ is contained in `E.solidSet`. -/
theorem closedBall_subset_solidSet (E : TriaxialEllipsoid) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) E.c ⊆ E.solidSet := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  rw [mem_solidSet_iff]
  have hc2 : 0 < E.c ^ 2 := sq_pos_of_pos E.c_pos
  have hx0 : x 0 ^ 2 / E.a ^ 2 ≤ x 0 ^ 2 / E.c ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hc2 (by nlinarith [E.c_pos, E.c_le_a])
  have hx1 : x 1 ^ 2 / E.b ^ 2 ≤ x 1 ^ 2 / E.c ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hc2 (by nlinarith [E.c_pos, E.c_le_b])
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ E.c ^ 2 := by
    rw [← hnorm]; exact sq_le_sq' (by linarith [norm_nonneg x]) hx
  have hdiv : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / E.c ^ 2 ≤ 1 := (div_le_one hc2).mpr hnorm_sq
  linarith [show (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / E.c ^ 2 =
    x 0 ^ 2 / E.c ^ 2 + x 1 ^ 2 / E.c ^ 2 + x 2 ^ 2 / E.c ^ 2 by ring]

/-- The solid ellipsoid `E.solidSet` is compact in $\mathbb{R}^3$. -/
theorem isCompact_solidSet (E : TriaxialEllipsoid) : IsCompact E.solidSet :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) E.a).of_isClosed_subset
    E.isClosed_solidSet E.solidSet_subset_closedBall

/-- Semiaxis endpoints $\mathsf{a} e_0, \mathsf{b} e_1, \mathsf{c} e_2$ lie in `E.solidSet`. -/
theorem axis_endpoints_mem_solidSet (E : TriaxialEllipsoid) :
    E.a • basisVec 0 ∈ E.solidSet ∧ E.b • basisVec 1 ∈ E.solidSet ∧
      E.c • basisVec 2 ∈ E.solidSet := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mem_solidSet_iff, E.a_pos.ne', E.b_pos.ne', E.c_pos.ne']

/-- Principal moment of inertia $A = \frac{M}{5}(\mathsf{b}^2 + \mathsf{c}^2)$. -/
def inertiaA (E : TriaxialEllipsoid) : ℝ := E.mass / 5 * (E.b ^ 2 + E.c ^ 2)
/-- Principal moment of inertia $B = \frac{M}{5}(\mathsf{a}^2 + \mathsf{c}^2)$. -/
def inertiaB (E : TriaxialEllipsoid) : ℝ := E.mass / 5 * (E.a ^ 2 + E.c ^ 2)
/-- Principal moment of inertia $C = \frac{M}{5}(\mathsf{a}^2 + \mathsf{b}^2)$. -/
def inertiaC (E : TriaxialEllipsoid) : ℝ := E.mass / 5 * (E.a ^ 2 + E.b ^ 2)
/-- Equatorial oblateness $d = B - A$. -/
def oblatenessD (E : TriaxialEllipsoid) : ℝ := E.inertiaB - E.inertiaA
/-- Flattening $q = 2C - B - A$. -/
def flatteningQ (E : TriaxialEllipsoid) : ℝ := 2 * E.inertiaC - E.inertiaB - E.inertiaA

/-- Definitional expansion of `TriaxialEllipsoid.inertiaA`. -/
theorem inertiaA_def (E : TriaxialEllipsoid) :
    E.inertiaA = E.mass / 5 * (E.b ^ 2 + E.c ^ 2) := rfl
/-- Definitional expansion of `TriaxialEllipsoid.inertiaB`. -/
theorem inertiaB_def (E : TriaxialEllipsoid) :
    E.inertiaB = E.mass / 5 * (E.a ^ 2 + E.c ^ 2) := rfl
/-- Definitional expansion of `TriaxialEllipsoid.inertiaC`. -/
theorem inertiaC_def (E : TriaxialEllipsoid) :
    E.inertiaC = E.mass / 5 * (E.a ^ 2 + E.b ^ 2) := rfl
/-- Definitional expansion of `TriaxialEllipsoid.oblatenessD`. -/
theorem oblatenessD_def (E : TriaxialEllipsoid) : E.oblatenessD = E.inertiaB - E.inertiaA := rfl
/-- Definitional expansion of `TriaxialEllipsoid.flatteningQ`. -/
theorem flatteningQ_def (E : TriaxialEllipsoid) :
    E.flatteningQ = 2 * E.inertiaC - E.inertiaB - E.inertiaA := rfl

/-- Evaluation of `inertiaA` on a `TriaxialEllipsoid.mk` literal. -/
@[simp] theorem inertiaA_mk (m a b c : ℝ) (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) : (mk m a b c hm hc hcb hba).inertiaA = m / 5 * (b ^ 2 + c ^ 2) := rfl
/-- Evaluation of `inertiaB` on a `TriaxialEllipsoid.mk` literal. -/
@[simp] theorem inertiaB_mk (m a b c : ℝ) (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) : (mk m a b c hm hc hcb hba).inertiaB = m / 5 * (a ^ 2 + c ^ 2) := rfl
/-- Evaluation of `inertiaC` on a `TriaxialEllipsoid.mk` literal. -/
@[simp] theorem inertiaC_mk (m a b c : ℝ) (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) : (mk m a b c hm hc hcb hba).inertiaC = m / 5 * (a ^ 2 + b ^ 2) := rfl
/-- Evaluation of `oblatenessD` on a `TriaxialEllipsoid.mk` literal. -/
@[simp] theorem oblatenessD_mk (m a b c : ℝ) (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) : (mk m a b c hm hc hcb hba).oblatenessD = m / 5 * (a ^ 2 - b ^ 2) := by
  rw [oblatenessD_def, inertiaB_mk, inertiaA_mk]; ring
/-- Evaluation of `flatteningQ` on a `TriaxialEllipsoid.mk` literal. -/
@[simp] theorem flatteningQ_mk (m a b c : ℝ) (hm : 0 < m) (hc : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) :
    (mk m a b c hm hc hcb hba).flatteningQ = m / 5 * (a ^ 2 + b ^ 2 - 2 * c ^ 2) := by
  rw [flatteningQ_def, inertiaC_mk, inertiaB_mk, inertiaA_mk]; ring

/-- Semiaxis expansion $d = \frac{M}{5}(\mathsf{a}^2 - \mathsf{b}^2)$. -/
theorem oblatenessD_eq (E : TriaxialEllipsoid) :
    E.oblatenessD = E.mass / 5 * (E.a ^ 2 - E.b ^ 2) := by
  rw [oblatenessD_def, inertiaB_def, inertiaA_def]; ring

/-- Semiaxis expansion $q = \frac{M}{5}(\mathsf{a}^2 + \mathsf{b}^2 - 2\mathsf{c}^2)$. -/
theorem flatteningQ_eq (E : TriaxialEllipsoid) :
    E.flatteningQ = E.mass / 5 * (E.a ^ 2 + E.b ^ 2 - 2 * E.c ^ 2) := by
  rw [flatteningQ_def, inertiaC_def, inertiaB_def, inertiaA_def]; ring

/-- Strict positivity $0 < A$. -/
theorem inertiaA_pos (E : TriaxialEllipsoid) : 0 < E.inertiaA := by
  rw [inertiaA_def]; have := E.mass_pos; have := E.b_pos; have := E.c_pos; positivity

/-- Ordering $A \le B$. -/
theorem inertiaA_le_inertiaB (E : TriaxialEllipsoid) : E.inertiaA ≤ E.inertiaB := by
  rw [inertiaA_def, inertiaB_def]
  have hm : 0 ≤ E.mass / 5 := by linarith [E.mass_pos]
  have hsq : E.b ^ 2 ≤ E.a ^ 2 := by nlinarith [E.b_pos, E.b_le_a]
  nlinarith

/-- Ordering $B \le C$. -/
theorem inertiaB_le_inertiaC (E : TriaxialEllipsoid) : E.inertiaB ≤ E.inertiaC := by
  rw [inertiaB_def, inertiaC_def]
  have hm : 0 ≤ E.mass / 5 := by linarith [E.mass_pos]
  have hsq : E.c ^ 2 ≤ E.b ^ 2 := by nlinarith [E.c_pos, E.c_le_b]
  nlinarith

/-- Strict positivity $0 < C$. -/
theorem inertiaC_pos (E : TriaxialEllipsoid) : 0 < E.inertiaC :=
  lt_of_lt_of_le E.inertiaA_pos (le_trans E.inertiaA_le_inertiaB E.inertiaB_le_inertiaC)
/-- Nonnegativity $0 \le d$. -/
theorem oblatenessD_nonneg (E : TriaxialEllipsoid) : 0 ≤ E.oblatenessD :=
  sub_nonneg.mpr E.inertiaA_le_inertiaB
/-- Bound $d \le C$. -/
theorem oblatenessD_le_inertiaC (E : TriaxialEllipsoid) : E.oblatenessD ≤ E.inertiaC := by
  rw [oblatenessD_def]; linarith [E.inertiaA_pos, E.inertiaB_le_inertiaC]
/-- Bound $d \le q$. -/
theorem oblatenessD_le_flatteningQ (E : TriaxialEllipsoid) : E.oblatenessD ≤ E.flatteningQ := by
  rw [oblatenessD_def, flatteningQ_def]; linarith [E.inertiaB_le_inertiaC]
/-- Strict bound $q < C$ for every ellipsoid with $\mathsf{c} > 0$. -/
theorem flatteningQ_lt_inertiaC (E : TriaxialEllipsoid) : E.flatteningQ < E.inertiaC := by
  rw [flatteningQ_eq, inertiaC_def]
  have hm : 0 < E.mass / 5 := by linarith [E.mass_pos]
  have hc2 : 0 < 2 * E.c ^ 2 := by positivity [E.c_pos]
  nlinarith
/-- Bound $q \le 2C$. -/
theorem flatteningQ_le_two_mul_inertiaC (E : TriaxialEllipsoid) :
    E.flatteningQ ≤ 2 * E.inertiaC := by linarith [E.flatteningQ_lt_inertiaC, E.inertiaC_pos]

/-- Mass-semiaxis identity $M \mathsf{a}^2 = \frac{5}{2}(C + d)$. -/
theorem mass_mul_a_sq_eq (E : TriaxialEllipsoid) :
    E.mass * E.a ^ 2 = (5 / 2 : ℝ) * (E.inertiaC + E.oblatenessD) := by
  rw [inertiaC_def, oblatenessD_eq]; ring
/-- Mass-semiaxis identity $M \mathsf{b}^2 = \frac{5}{2}(C - d)$. -/
theorem mass_mul_b_sq_eq (E : TriaxialEllipsoid) :
    E.mass * E.b ^ 2 = (5 / 2 : ℝ) * (E.inertiaC - E.oblatenessD) := by
  rw [inertiaC_def, oblatenessD_eq]; ring
/-- Mass-semiaxis identity $M \mathsf{c}^2 = \frac{5}{2}(C - q)$. -/
theorem mass_mul_c_sq_eq (E : TriaxialEllipsoid) :
    E.mass * E.c ^ 2 = (5 / 2 : ℝ) * (E.inertiaC - E.flatteningQ) := by
  rw [inertiaC_def, flatteningQ_eq]; ring
/-- Mass-semiaxis upper bound $M \mathsf{a}^2 \le 5C$. -/
theorem mass_mul_a_sq_le_five_mul_inertiaC (E : TriaxialEllipsoid) :
    E.mass * E.a ^ 2 ≤ 5 * E.inertiaC := by
  rw [E.mass_mul_a_sq_eq]; linarith [E.oblatenessD_le_inertiaC]

/-- Equatorial non-axisymmetry $\mathsf{b} < \mathsf{a}$. -/
def IsStrictlyTriaxial (E : TriaxialEllipsoid) : Prop := E.b < E.a
/-- Definitional expansion of `TriaxialEllipsoid.IsStrictlyTriaxial`. -/
theorem isStrictlyTriaxial_def (E : TriaxialEllipsoid) : E.IsStrictlyTriaxial = (E.b < E.a) := rfl
/-- Characterization of `TriaxialEllipsoid.IsStrictlyTriaxial`. -/
@[simp, grind =]
theorem isStrictlyTriaxial_iff (E : TriaxialEllipsoid) : E.IsStrictlyTriaxial ↔ E.b < E.a := Iff.rfl
/-- Strict triaxiality $\mathsf{b} < \mathsf{a}$ is equivalent to $0 < d$. -/
theorem isStrictlyTriaxial_iff_oblatenessD_pos (E : TriaxialEllipsoid) :
    E.IsStrictlyTriaxial ↔ 0 < E.oblatenessD := by
  rw [isStrictlyTriaxial_iff, oblatenessD_eq]
  have hm : 0 < E.mass / 5 := by linarith [E.mass_pos]
  rw [mul_pos_iff_of_pos_left hm, sub_pos, sq_lt_sq₀ E.b_pos.le E.a_pos.le]

/-- Constructs a `TriaxialEllipsoid` from mass $M > 0$, polar moment $C$, oblateness $d$, and
flattening $q$ satisfying $0 \le d \le q < C$. -/
def ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : TriaxialEllipsoid where
  mass := mass
  a := Real.sqrt (5 * (C + d) / (2 * mass))
  b := Real.sqrt (5 * (C - d) / (2 * mass))
  c := Real.sqrt (5 * (C - q) / (2 * mass))
  mass_pos := hm
  c_pos := Real.sqrt_pos.mpr (by have : 0 < C - q := sub_pos.mpr hqC; positivity)
  c_le_b := Real.sqrt_le_sqrt (by gcongr)
  b_le_a := Real.sqrt_le_sqrt (by gcongr; linarith)

/-- Mass recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem mass_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).mass = mass := rfl
/-- Squared longest semiaxis of `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem a_sq_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).a ^ 2 = 5 * (C + d) / (2 * mass) := by
  refine Real.sq_sqrt ?_; have hCd : 0 ≤ C + d := by linarith
  positivity
/-- Squared intermediate semiaxis of `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem b_sq_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).b ^ 2 = 5 * (C - d) / (2 * mass) := by
  refine Real.sq_sqrt ?_; have hCd : 0 ≤ C - d := by linarith
  positivity
/-- Squared shortest semiaxis of `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem c_sq_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).c ^ 2 = 5 * (C - q) / (2 * mass) := by
  refine Real.sq_sqrt ?_; have hCq : 0 ≤ C - q := by linarith
  positivity
/-- Polar moment $C$ recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem inertiaC_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).inertiaC = C := by
  rw [inertiaC_def, mass_ofInertia, a_sq_ofInertia, b_sq_ofInertia]; field_simp [hm.ne']; ring
/-- Oblateness $d$ recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem oblatenessD_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).oblatenessD = d := by
  rw [oblatenessD_eq, mass_ofInertia, a_sq_ofInertia, b_sq_ofInertia]; field_simp [hm.ne']; ring
/-- Flattening $q$ recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem flatteningQ_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).flatteningQ = q := by
  rw [flatteningQ_eq, mass_ofInertia, a_sq_ofInertia, b_sq_ofInertia, c_sq_ofInertia]
  field_simp [hm.ne']; ring
/-- Principal moment $A$ recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem inertiaA_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).inertiaA = C - (q + d) / 2 := by
  rw [inertiaA_def, mass_ofInertia, b_sq_ofInertia, c_sq_ofInertia]; field_simp [hm.ne']; ring
/-- Principal moment $B$ recovery for `TriaxialEllipsoid.ofInertia`. -/
@[simp] theorem inertiaB_ofInertia (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d) (hdq : d ≤ q)
    (hqC : q < C) : (ofInertia mass C d q hm hd hdq hqC).inertiaB = C - (q - d) / 2 := by
  rw [inertiaB_def, mass_ofInertia, a_sq_ofInertia, c_sq_ofInertia]; field_simp [hm.ne']; ring
/-- Strict triaxiality characterization for `TriaxialEllipsoid.ofInertia`. -/
theorem isStrictlyTriaxial_ofInertia_iff (mass C d q : ℝ) (hm : 0 < mass) (hd : 0 ≤ d)
    (hdq : d ≤ q) (hqC : q < C) :
    (ofInertia mass C d q hm hd hdq hqC).IsStrictlyTriaxial ↔ 0 < d := by
  rw [isStrictlyTriaxial_iff_oblatenessD_pos, oblatenessD_ofInertia]

/-- Round-trip reconstruction: `ofInertia` applied to $(M, C, d, q)$ of `E` recovers `E`. -/
theorem ofInertia_inertia (E : TriaxialEllipsoid) :
    ofInertia E.mass E.inertiaC E.oblatenessD E.flatteningQ E.mass_pos E.oblatenessD_nonneg
      E.oblatenessD_le_flatteningQ E.flatteningQ_lt_inertiaC = E := by
  have ha : E.inertiaC + E.oblatenessD = 2 / 5 * (E.mass * E.a ^ 2) := by
    linarith [E.mass_mul_a_sq_eq]
  have hb : E.inertiaC - E.oblatenessD = 2 / 5 * (E.mass * E.b ^ 2) := by
    linarith [E.mass_mul_b_sq_eq]
  have hc : E.inertiaC - E.flatteningQ = 2 / 5 * (E.mass * E.c ^ 2) := by
    linarith [E.mass_mul_c_sq_eq]
  ext <;> dsimp [ofInertia]
  · rw [ha, show 5 * (2 / 5 * (E.mass * E.a ^ 2)) / (2 * E.mass) = E.a ^ 2 by
      field_simp [E.mass_pos.ne'], Real.sqrt_sq E.a_pos.le]
  · rw [hb, show 5 * (2 / 5 * (E.mass * E.b ^ 2)) / (2 * E.mass) = E.b ^ 2 by
      field_simp [E.mass_pos.ne'], Real.sqrt_sq E.b_pos.le]
  · rw [hc, show 5 * (2 / 5 * (E.mass * E.c ^ 2)) / (2 * E.mass) = E.c ^ 2 by
      field_simp [E.mass_pos.ne'], Real.sqrt_sq E.c_pos.le]

end TriaxialEllipsoid

/-! ### 2. Normalized Binary Ellipsoids and Nondimensional Parameters -/

/-- A binary pair of triaxial ellipsoids $\mathcal{E}_1, \mathcal{E}_2$ in normalized units
$M_1 + M_2 = 1$, $C_1 + C_2 = 1$. -/
@[ext]
structure BinaryEllipsoids where
  /-- Primary ellipsoid $\mathcal{E}_1$. -/
  primary : TriaxialEllipsoid
  /-- Secondary ellipsoid $\mathcal{E}_2$. -/
  secondary : TriaxialEllipsoid
  /-- Normalized total mass $M_1 + M_2 = 1$. -/
  mass_add_eq_one : primary.mass + secondary.mass = 1
  /-- Normalized total polar moment of inertia $C_1 + C_2 = 1$. -/
  inertiaC_add_eq_one : primary.inertiaC + secondary.inertiaC = 1

namespace BinaryEllipsoids

/-- Normalized mass $M_1$ of the primary ellipsoid. -/
def M₁ (P : BinaryEllipsoids) : ℝ := P.primary.mass
/-- Normalized mass $M_2$ of the secondary ellipsoid. -/
def M₂ (P : BinaryEllipsoids) : ℝ := P.secondary.mass
/-- Normalized polar moment $C_1$ of the primary ellipsoid. -/
def C₁ (P : BinaryEllipsoids) : ℝ := P.primary.inertiaC
/-- Normalized polar moment $C_2$ of the secondary ellipsoid. -/
def C₂ (P : BinaryEllipsoids) : ℝ := P.secondary.inertiaC
/-- Equatorial oblateness $d_1 = B_1 - A_1$ of the primary ellipsoid. -/
def d₁ (P : BinaryEllipsoids) : ℝ := P.primary.oblatenessD
/-- Equatorial oblateness $d_2 = B_2 - A_2$ of the secondary ellipsoid. -/
def d₂ (P : BinaryEllipsoids) : ℝ := P.secondary.oblatenessD
/-- Flattening $q_1 = 2C_1 - B_1 - A_1$ of the primary ellipsoid. -/
def q₁ (P : BinaryEllipsoids) : ℝ := P.primary.flatteningQ
/-- Flattening $q_2 = 2C_2 - B_2 - A_2$ of the secondary ellipsoid. -/
def q₂ (P : BinaryEllipsoids) : ℝ := P.secondary.flatteningQ
/-- Reduced mass $\mu = M_1 M_2$ in normalized total-mass units $M_1 + M_2 = 1$. -/
def reducedMass (P : BinaryEllipsoids) : ℝ := P.M₁ * P.M₂
/-- Normalized gravitational constant $G = a^3 / (M_1 + M_2)$ for orbital period $\tau = 2\pi$. -/
def gravConst (P : BinaryEllipsoids) (a : ℝ) : ℝ := a ^ 3 / (P.M₁ + P.M₂)
/-- Orbital mean motion $n = \sqrt{G (M_1 + M_2) / a^3}$ for semimajor axis $a$. -/
def meanMotion (P : BinaryEllipsoids) (a : ℝ) : ℝ :=
  Real.sqrt (P.gravConst a * (P.M₁ + P.M₂) / a ^ 3)

/-- Definitional expansion of `BinaryEllipsoids.M₁`. -/
theorem M₁_def (P : BinaryEllipsoids) : P.M₁ = P.primary.mass := rfl
/-- Definitional expansion of `BinaryEllipsoids.M₂`. -/
theorem M₂_def (P : BinaryEllipsoids) : P.M₂ = P.secondary.mass := rfl
/-- Definitional expansion of `BinaryEllipsoids.C₁`. -/
theorem C₁_def (P : BinaryEllipsoids) : P.C₁ = P.primary.inertiaC := rfl
/-- Definitional expansion of `BinaryEllipsoids.C₂`. -/
theorem C₂_def (P : BinaryEllipsoids) : P.C₂ = P.secondary.inertiaC := rfl
/-- Definitional expansion of `BinaryEllipsoids.d₁`. -/
theorem d₁_def (P : BinaryEllipsoids) : P.d₁ = P.primary.oblatenessD := rfl
/-- Definitional expansion of `BinaryEllipsoids.d₂`. -/
theorem d₂_def (P : BinaryEllipsoids) : P.d₂ = P.secondary.oblatenessD := rfl
/-- Definitional expansion of `BinaryEllipsoids.q₁`. -/
theorem q₁_def (P : BinaryEllipsoids) : P.q₁ = P.primary.flatteningQ := rfl
/-- Definitional expansion of `BinaryEllipsoids.q₂`. -/
theorem q₂_def (P : BinaryEllipsoids) : P.q₂ = P.secondary.flatteningQ := rfl
/-- Definitional expansion of `BinaryEllipsoids.reducedMass`. -/
theorem reducedMass_def (P : BinaryEllipsoids) : P.reducedMass = P.M₁ * P.M₂ := rfl
/-- Definitional expansion of `BinaryEllipsoids.gravConst`. -/
theorem gravConst_def (P : BinaryEllipsoids) (a : ℝ) :
    P.gravConst a = a ^ 3 / (P.M₁ + P.M₂) := rfl
/-- Definitional expansion of `BinaryEllipsoids.meanMotion`. -/
theorem meanMotion_def (P : BinaryEllipsoids) (a : ℝ) :
    P.meanMotion a = Real.sqrt (P.gravConst a * (P.M₁ + P.M₂) / a ^ 3) := rfl

/-- Sum of normalized masses $M_1 + M_2 = 1$. -/
@[simp, grind =] theorem M₁_add_M₂ (P : BinaryEllipsoids) : P.M₁ + P.M₂ = 1 := P.mass_add_eq_one
/-- Sum of normalized polar moments $C_1 + C_2 = 1$. -/
@[simp, grind =] theorem C₁_add_C₂ (P : BinaryEllipsoids) : P.C₁ + P.C₂ = 1 :=
  P.inertiaC_add_eq_one

/-- Strict positivity $0 < M_1$. -/
theorem M₁_pos (P : BinaryEllipsoids) : 0 < P.M₁ := P.primary.mass_pos
/-- Strict positivity $0 < M_2$. -/
theorem M₂_pos (P : BinaryEllipsoids) : 0 < P.M₂ := P.secondary.mass_pos
/-- Strict positivity $0 < C_1$. -/
theorem C₁_pos (P : BinaryEllipsoids) : 0 < P.C₁ := P.primary.inertiaC_pos
/-- Strict positivity $0 < C_2$. -/
theorem C₂_pos (P : BinaryEllipsoids) : 0 < P.C₂ := P.secondary.inertiaC_pos

/-- Positivity and upper bounds $0 < M_j < 1$ and $0 < C_j < 1$. -/
theorem mass_and_inertia_pos_lt_one (P : BinaryEllipsoids) :
    (0 < P.M₁ ∧ P.M₁ < 1) ∧ (0 < P.M₂ ∧ P.M₂ < 1) ∧
      (0 < P.C₁ ∧ P.C₁ < 1) ∧ (0 < P.C₂ ∧ P.C₂ < 1) := by
  refine ⟨⟨P.M₁_pos, ?_⟩, ⟨P.M₂_pos, ?_⟩, ⟨P.C₁_pos, ?_⟩, ⟨P.C₂_pos, ?_⟩⟩ <;>
    linarith [P.M₁_pos, P.M₂_pos, P.C₁_pos, P.C₂_pos, P.M₁_add_M₂, P.C₁_add_C₂]

/-- Normalized bound $C_1 \le 1$. -/
theorem C₁_le_one (P : BinaryEllipsoids) : P.C₁ ≤ 1 := P.mass_and_inertia_pos_lt_one.2.2.1.2.le
/-- Normalized bound $C_2 \le 1$. -/
theorem C₂_le_one (P : BinaryEllipsoids) : P.C₂ ≤ 1 := P.mass_and_inertia_pos_lt_one.2.2.2.2.le

/-- Normalized inertial constraints for the primary body $\mathcal{E}_1$:
$0 \le d_1 \le C_1 \le 1$, $d_1 \le q_1 \le 2C_1 \le 2$, and
$M_1 \mathsf{a}_1^2 = \frac{5}{2}(C_1 + d_1) \le 5C_1 \le 5$. -/
theorem primary_inertia_bounds (P : BinaryEllipsoids) :
    0 ≤ P.d₁ ∧ P.d₁ ≤ P.C₁ ∧ P.C₁ ≤ 1 ∧
      P.d₁ ≤ P.q₁ ∧ P.q₁ ≤ 2 * P.C₁ ∧ 2 * P.C₁ ≤ 2 ∧
      P.M₁ * P.primary.a ^ 2 = (5 / 2 : ℝ) * (P.C₁ + P.d₁) ∧
      (5 / 2 : ℝ) * (P.C₁ + P.d₁) ≤ 5 * P.C₁ ∧ 5 * P.C₁ ≤ 5 := by
  have hdC : P.d₁ ≤ P.C₁ := P.primary.oblatenessD_le_inertiaC
  refine ⟨P.primary.oblatenessD_nonneg, hdC, P.C₁_le_one,
    P.primary.oblatenessD_le_flatteningQ, P.primary.flatteningQ_le_two_mul_inertiaC,
    by linarith [P.C₁_le_one], P.primary.mass_mul_a_sq_eq, by linarith, by linarith [P.C₁_le_one]⟩

/-- Normalized inertial constraints for the secondary body $\mathcal{E}_2$:
$0 \le d_2 \le C_2 \le 1$, $d_2 \le q_2 \le 2C_2 \le 2$, and
$M_2 \mathsf{a}_2^2 = \frac{5}{2}(C_2 + d_2) \le 5C_2 \le 5$. -/
theorem secondary_inertia_bounds (P : BinaryEllipsoids) :
    0 ≤ P.d₂ ∧ P.d₂ ≤ P.C₂ ∧ P.C₂ ≤ 1 ∧
      P.d₂ ≤ P.q₂ ∧ P.q₂ ≤ 2 * P.C₂ ∧ 2 * P.C₂ ≤ 2 ∧
      P.M₂ * P.secondary.a ^ 2 = (5 / 2 : ℝ) * (P.C₂ + P.d₂) ∧
      (5 / 2 : ℝ) * (P.C₂ + P.d₂) ≤ 5 * P.C₂ ∧ 5 * P.C₂ ≤ 5 := by
  have hdC : P.d₂ ≤ P.C₂ := P.secondary.oblatenessD_le_inertiaC
  refine ⟨P.secondary.oblatenessD_nonneg, hdC, P.C₂_le_one,
    P.secondary.oblatenessD_le_flatteningQ, P.secondary.flatteningQ_le_two_mul_inertiaC,
    by linarith [P.C₂_le_one], P.secondary.mass_mul_a_sq_eq, by linarith, by linarith [P.C₂_le_one]⟩

/-- Strict upper bound $M_1 < 1$. -/
theorem M₁_lt_one (P : BinaryEllipsoids) : P.M₁ < 1 := P.mass_and_inertia_pos_lt_one.1.2
/-- Strict upper bound $M_2 < 1$. -/
theorem M₂_lt_one (P : BinaryEllipsoids) : P.M₂ < 1 := P.mass_and_inertia_pos_lt_one.2.1.2
/-- Strict upper bound $C_1 < 1$. -/
theorem C₁_lt_one (P : BinaryEllipsoids) : P.C₁ < 1 := P.mass_and_inertia_pos_lt_one.2.2.1.2
/-- Strict upper bound $C_2 < 1$. -/
theorem C₂_lt_one (P : BinaryEllipsoids) : P.C₂ < 1 := P.mass_and_inertia_pos_lt_one.2.2.2.2
/-- Normalized bound $0 \le d_1$. -/
theorem d₁_nonneg (P : BinaryEllipsoids) : 0 ≤ P.d₁ := P.primary.oblatenessD_nonneg
/-- Normalized bound $0 \le d_2$. -/
theorem d₂_nonneg (P : BinaryEllipsoids) : 0 ≤ P.d₂ := P.secondary.oblatenessD_nonneg
/-- Normalized bound $d_1 \le C_1$. -/
theorem d₁_le_C₁ (P : BinaryEllipsoids) : P.d₁ ≤ P.C₁ := P.primary.oblatenessD_le_inertiaC
/-- Normalized bound $d_2 \le C_2$. -/
theorem d₂_le_C₂ (P : BinaryEllipsoids) : P.d₂ ≤ P.C₂ := P.secondary.oblatenessD_le_inertiaC
/-- Normalized bound $d_1 \le q_1$. -/
theorem d₁_le_q₁ (P : BinaryEllipsoids) : P.d₁ ≤ P.q₁ := P.primary.oblatenessD_le_flatteningQ
/-- Normalized bound $d_2 \le q_2$. -/
theorem d₂_le_q₂ (P : BinaryEllipsoids) : P.d₂ ≤ P.q₂ := P.secondary.oblatenessD_le_flatteningQ
/-- Normalized bound $q_1 \le 2 C_1$. -/
theorem q₁_le_two_mul_C₁ (P : BinaryEllipsoids) : P.q₁ ≤ 2 * P.C₁ :=
  P.primary.flatteningQ_le_two_mul_inertiaC
/-- Normalized bound $q_2 \le 2 C_2$. -/
theorem q₂_le_two_mul_C₂ (P : BinaryEllipsoids) : P.q₂ ≤ 2 * P.C₂ :=
  P.secondary.flatteningQ_le_two_mul_inertiaC
/-- Normalized mass-semiaxis identity $M_1 \mathsf{a}_1^2 = \frac{5}{2}(C_1 + d_1)$. -/
theorem M₁_mul_a₁_sq_eq (P : BinaryEllipsoids) :
    P.M₁ * P.primary.a ^ 2 = (5 / 2 : ℝ) * (P.C₁ + P.d₁) := P.primary.mass_mul_a_sq_eq
/-- Normalized mass-semiaxis identity $M_2 \mathsf{a}_2^2 = \frac{5}{2}(C_2 + d_2)$. -/
theorem M₂_mul_a₂_sq_eq (P : BinaryEllipsoids) :
    P.M₂ * P.secondary.a ^ 2 = (5 / 2 : ℝ) * (P.C₂ + P.d₂) := P.secondary.mass_mul_a_sq_eq
/-- Normalized bound $M_1 \mathsf{a}_1^2 \le 5 C_1$. -/
theorem M₁_mul_a₁_sq_le_five_mul_C₁ (P : BinaryEllipsoids) :
    P.M₁ * P.primary.a ^ 2 ≤ 5 * P.C₁ := P.primary.mass_mul_a_sq_le_five_mul_inertiaC
/-- Normalized bound $M_2 \mathsf{a}_2^2 \le 5 C_2$. -/
theorem M₂_mul_a₂_sq_le_five_mul_C₂ (P : BinaryEllipsoids) :
    P.M₂ * P.secondary.a ^ 2 ≤ 5 * P.C₂ := P.secondary.mass_mul_a_sq_le_five_mul_inertiaC

/-- Strict positivity $0 < \mu$ of the reduced mass. -/
theorem reducedMass_pos (P : BinaryEllipsoids) : 0 < P.reducedMass :=
  mul_pos P.M₁_pos P.M₂_pos

/-- Reduced mass satisfies $\mu = M_1 M_2 / (M_1 + M_2)$ and $\mu \le 1/4$. -/
theorem reducedMass_eq_div_and_le (P : BinaryEllipsoids) :
    P.reducedMass = P.M₁ * P.M₂ / (P.M₁ + P.M₂) ∧ P.reducedMass ≤ 1 / 4 := by
  refine ⟨by rw [reducedMass_def, P.M₁_add_M₂, div_one], ?_⟩
  have hsq : 0 ≤ (P.M₁ - P.M₂) ^ 2 := sq_nonneg _
  have hsum := P.M₁_add_M₂
  rw [reducedMass_def]; nlinarith

/-- Normalized gravitational constant identity $G = a^3$. -/
@[simp] theorem gravConst_eq (P : BinaryEllipsoids) (a : ℝ) : P.gravConst a = a ^ 3 := by
  rw [gravConst_def, P.M₁_add_M₂, div_one]

/-- Normalized mean motion equals $1$ whenever $a \neq 0$. -/
@[simp] theorem meanMotion_eq_one (P : BinaryEllipsoids) {a : ℝ} (ha : a ≠ 0) :
    P.meanMotion a = 1 := by
  rw [meanMotion_def, P.gravConst_eq, P.M₁_add_M₂, mul_one, div_self (pow_ne_zero 3 ha),
    Real.sqrt_one]

/-- Kepler's third law in normalized units ($\tau = 2\pi$): $G(M_1 + M_2)(\tau/(2\pi))^2 = a^3$
implies $G = P.\mathrm{gravConst}\ a = a^3$ and mean motion $1$. -/
theorem kepler_third_law (P : BinaryEllipsoids) {G a : ℝ} (ha : a ≠ 0)
    (hK : G * (P.M₁ + P.M₂) * ((2 * Real.pi) / (2 * Real.pi)) ^ 2 = a ^ 3) :
    G = P.gravConst a ∧ G = a ^ 3 ∧ Real.sqrt (G * (P.M₁ + P.M₂) / a ^ 3) = 1 := by
  rw [div_self Real.two_pi_pos.ne', one_pow, mul_one, P.M₁_add_M₂, mul_one] at hK
  refine ⟨by rw [P.gravConst_eq, hK], hK, ?_⟩
  rw [hK, P.M₁_add_M₂, mul_one, div_self (pow_ne_zero 3 ha), Real.sqrt_one]

/-- Nondimensional parameter $\lambda_1 = 3 \frac{\mu}{M_1} \frac{d_1}{C_1}$. -/
def lambda₁ (P : BinaryEllipsoids) : ℝ := 3 * (P.reducedMass / P.M₁) * (P.d₁ / P.C₁)
/-- Nondimensional parameter $\lambda_2 = 3 \frac{\mu}{M_2} \frac{d_2}{C_2}$. -/
def lambda₂ (P : BinaryEllipsoids) : ℝ := 3 * (P.reducedMass / P.M₂) * (P.d₂ / P.C₂)
/-- Nondimensional parameter $\sigma_1 = \frac{1}{3} \frac{C_1}{\mu a^2}$. -/
def sigma₁ (P : BinaryEllipsoids) (a : ℝ) : ℝ := (1 / 3 : ℝ) * (P.C₁ / (P.reducedMass * a ^ 2))
/-- Nondimensional parameter $\sigma_2 = \frac{1}{3} \frac{C_2}{\mu a^2}$. -/
def sigma₂ (P : BinaryEllipsoids) (a : ℝ) : ℝ := (1 / 3 : ℝ) * (P.C₂ / (P.reducedMass * a ^ 2))
/-- Nondimensional parameter $\hat{q}_1 = \frac{q_1}{M_1 a^2}$. -/
def qHat₁ (P : BinaryEllipsoids) (a : ℝ) : ℝ := P.q₁ / (P.M₁ * a ^ 2)
/-- Nondimensional parameter $\hat{q}_2 = \frac{q_2}{M_2 a^2}$. -/
def qHat₂ (P : BinaryEllipsoids) (a : ℝ) : ℝ := P.q₂ / (P.M₂ * a ^ 2)

/-- Definitional expansion of `BinaryEllipsoids.lambda₁`. -/
theorem lambda₁_def (P : BinaryEllipsoids) :
    P.lambda₁ = 3 * (P.reducedMass / P.M₁) * (P.d₁ / P.C₁) := rfl
/-- Definitional expansion of `BinaryEllipsoids.lambda₂`. -/
theorem lambda₂_def (P : BinaryEllipsoids) :
    P.lambda₂ = 3 * (P.reducedMass / P.M₂) * (P.d₂ / P.C₂) := rfl
/-- Definitional expansion of `BinaryEllipsoids.sigma₁`. -/
theorem sigma₁_def (P : BinaryEllipsoids) (a : ℝ) :
    P.sigma₁ a = (1 / 3 : ℝ) * (P.C₁ / (P.reducedMass * a ^ 2)) := rfl
/-- Definitional expansion of `BinaryEllipsoids.sigma₂`. -/
theorem sigma₂_def (P : BinaryEllipsoids) (a : ℝ) :
    P.sigma₂ a = (1 / 3 : ℝ) * (P.C₂ / (P.reducedMass * a ^ 2)) := rfl
/-- Definitional expansion of `BinaryEllipsoids.qHat₁`. -/
theorem qHat₁_def (P : BinaryEllipsoids) (a : ℝ) : P.qHat₁ a = P.q₁ / (P.M₁ * a ^ 2) := rfl
/-- Definitional expansion of `BinaryEllipsoids.qHat₂`. -/
theorem qHat₂_def (P : BinaryEllipsoids) (a : ℝ) : P.qHat₂ a = P.q₂ / (P.M₂ * a ^ 2) := rfl

/-- Simplified formula $\lambda_1 = 3 M_2 (d_1 / C_1)$. -/
theorem lambda₁_eq (P : BinaryEllipsoids) : P.lambda₁ = 3 * P.M₂ * (P.d₁ / P.C₁) := by
  rw [lambda₁_def, reducedMass_def]; field_simp [P.M₁_pos.ne']
/-- Simplified formula $\lambda_2 = 3 M_1 (d_2 / C_2)$. -/
theorem lambda₂_eq (P : BinaryEllipsoids) : P.lambda₂ = 3 * P.M₁ * (P.d₂ / P.C₂) := by
  rw [lambda₂_def, reducedMass_def]; field_simp [P.M₂_pos.ne']

/-- Nonnegativity of $\lambda_1, \lambda_2, \hat{q}_1, \hat{q}_2$ and positivity of
$\sigma_1, \sigma_2$ for $a \neq 0$. -/
theorem nondimensional_signs (P : BinaryEllipsoids) {a : ℝ} (ha : a ≠ 0) :
    0 ≤ P.lambda₁ ∧ 0 ≤ P.lambda₂ ∧ 0 < P.sigma₁ a ∧ 0 < P.sigma₂ a ∧
      0 ≤ P.qHat₁ a ∧ 0 ≤ P.qHat₂ a := by
  rw [P.lambda₁_eq, P.lambda₂_eq, sigma₁_def, sigma₂_def, qHat₁_def, qHat₂_def]
  have hd1 := P.primary_inertia_bounds.1
  have hd2 := P.secondary_inertia_bounds.1
  have hq1 := le_trans hd1 P.primary_inertia_bounds.2.2.2.1
  have hq2 := le_trans hd2 P.secondary_inertia_bounds.2.2.2.1
  have hμa : 0 < P.reducedMass * a ^ 2 := mul_pos P.reducedMass_pos (sq_pos_of_ne_zero ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) P.M₂_pos.le) (div_nonneg hd1 P.C₁_pos.le)
  · exact mul_nonneg (mul_nonneg (by norm_num) P.M₁_pos.le) (div_nonneg hd2 P.C₂_pos.le)
  · exact mul_pos (by norm_num) (div_pos P.C₁_pos hμa)
  · exact mul_pos (by norm_num) (div_pos P.C₂_pos hμa)
  · exact div_nonneg hq1 (mul_nonneg P.M₁_pos.le (sq_nonneg a))
  · exact div_nonneg hq2 (mul_nonneg P.M₂_pos.le (sq_nonneg a))

/-- Strict positivity $0 < \lambda_1$ iff the primary is strictly triaxial, and $0 < \lambda_2$
iff the secondary is strictly triaxial. -/
theorem lambda_pos_iff (P : BinaryEllipsoids) :
    (0 < P.lambda₁ ↔ P.primary.IsStrictlyTriaxial) ∧
      (0 < P.lambda₂ ↔ P.secondary.IsStrictlyTriaxial) := by
  rw [P.lambda₁_eq, P.lambda₂_eq, TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos,
    TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos, ← d₁_def, ← d₂_def]
  have hm1 : 0 < 3 * P.M₂ := by linarith [P.M₂_pos]
  have hm2 : 0 < 3 * P.M₁ := by linarith [P.M₁_pos]
  exact ⟨by rw [mul_pos_iff_of_pos_left hm1, div_pos_iff_of_pos_right P.C₁_pos],
    by rw [mul_pos_iff_of_pos_left hm2, div_pos_iff_of_pos_right P.C₂_pos]⟩

/-- Coupling constraint $C_1 \sigma_2 = C_2 \sigma_1$ relating the nondimensional parameters. -/
theorem inertiaC₁_mul_sigma₂_eq (P : BinaryEllipsoids) (a : ℝ) :
    P.C₁ * P.sigma₂ a = P.C₂ * P.sigma₁ a := by rw [sigma₁_def, sigma₂_def]; ring

/-- Sum identity $\sigma_1 + \sigma_2 = \frac{1}{3 \mu a^2}$. -/
theorem sigma₁_add_sigma₂ (P : BinaryEllipsoids) (a : ℝ) :
    P.sigma₁ a + P.sigma₂ a = 1 / (3 * P.reducedMass * a ^ 2) := by
  rw [sigma₁_def, sigma₂_def]
  calc (1 / 3 : ℝ) * (P.C₁ / (P.reducedMass * a ^ 2)) +
        (1 / 3 : ℝ) * (P.C₂ / (P.reducedMass * a ^ 2))
        = (P.C₁ + P.C₂) / (3 * P.reducedMass * a ^ 2) := by ring
    _ = 1 / (3 * P.reducedMass * a ^ 2) := by rw [P.C₁_add_C₂]

end BinaryEllipsoids

/-! ### 3. Concrete Non-Degenerate Binary Ellipsoid Witnesses -/

/-- Binary asteroid Patroclus–Menoetius with normalized parameters $M_1 = 0.56$, $M_2 = 0.44$,
$C_1 = 0.6$, $C_2 = 0.4$, $d_1 = 0.0482$, $d_2 = 0.0321$, $q_1 = 0.2226$, $q_2 = 0.1443$. -/
def patroclusMenoetius : BinaryEllipsoids where
  primary := TriaxialEllipsoid.ofInertia (56 / 100) (6 / 10) (482 / 10000) (2226 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  secondary := TriaxialEllipsoid.ofInertia (44 / 100) (4 / 10) (321 / 10000) (1443 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  mass_add_eq_one := by simp only [TriaxialEllipsoid.mass_ofInertia]; norm_num
  inertiaC_add_eq_one := by simp only [TriaxialEllipsoid.inertiaC_ofInertia]; norm_num

/-- Exact primary mass of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_M₁ : patroclusMenoetius.M₁ = 56 / 100 := rfl
/-- Exact secondary mass of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_M₂ : patroclusMenoetius.M₂ = 44 / 100 := rfl
/-- Exact primary polar moment of inertia of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_C₁ : patroclusMenoetius.C₁ = 6 / 10 := by
  simp [BinaryEllipsoids.C₁_def, patroclusMenoetius]
/-- Exact secondary polar moment of inertia of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_C₂ : patroclusMenoetius.C₂ = 4 / 10 := by
  simp [BinaryEllipsoids.C₂_def, patroclusMenoetius]
/-- Exact primary oblateness of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_d₁ : patroclusMenoetius.d₁ = 482 / 10000 := by
  simp [BinaryEllipsoids.d₁_def, patroclusMenoetius]
/-- Exact secondary oblateness of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_d₂ : patroclusMenoetius.d₂ = 321 / 10000 := by
  simp [BinaryEllipsoids.d₂_def, patroclusMenoetius]
/-- Exact primary flattening of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_q₁ : patroclusMenoetius.q₁ = 2226 / 10000 := by
  simp [BinaryEllipsoids.q₁_def, patroclusMenoetius]
/-- Exact secondary flattening of `patroclusMenoetius`. -/
@[simp] theorem patroclusMenoetius_q₂ : patroclusMenoetius.q₂ = 1443 / 10000 := by
  simp [BinaryEllipsoids.q₂_def, patroclusMenoetius]

/-- Exact reduced mass, nondimensional couplings at $a = 18.2$, and strict triaxiality of
`patroclusMenoetius`. -/
theorem patroclusMenoetius_params :
    patroclusMenoetius.reducedMass = 154 / 625 ∧
      patroclusMenoetius.primary.IsStrictlyTriaxial ∧
      patroclusMenoetius.secondary.IsStrictlyTriaxial ∧
      patroclusMenoetius.lambda₁ = 2651 / 25000 ∧
      patroclusMenoetius.lambda₂ = 6741 / 50000 ∧
      0 < patroclusMenoetius.sigma₁ (182 / 10) ∧
      0 < patroclusMenoetius.qHat₁ (182 / 10) ∧
      patroclusMenoetius.meanMotion (182 / 10) = 1 := by
  have ht1 : patroclusMenoetius.primary.IsStrictlyTriaxial := by
    rw [TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos, ← BinaryEllipsoids.d₁_def,
      patroclusMenoetius_d₁]; norm_num
  have ht2 : patroclusMenoetius.secondary.IsStrictlyTriaxial := by
    rw [TriaxialEllipsoid.isStrictlyTriaxial_iff_oblatenessD_pos, ← BinaryEllipsoids.d₂_def,
      patroclusMenoetius_d₂]; norm_num
  have hs := patroclusMenoetius.nondimensional_signs (a := 182 / 10) (by norm_num)
  have hq1 : 0 < patroclusMenoetius.qHat₁ (182 / 10) := by
    rw [BinaryEllipsoids.qHat₁_def]
    simp only [patroclusMenoetius_q₁, patroclusMenoetius_M₁]
    norm_num
  refine ⟨by rw [BinaryEllipsoids.reducedMass_def]; norm_num, ht1, ht2, ?_, ?_, hs.2.2.1, hq1,
    patroclusMenoetius.meanMotion_eq_one (by norm_num)⟩
  · rw [patroclusMenoetius.lambda₁_eq]
    simp only [patroclusMenoetius_M₂, patroclusMenoetius_d₁, patroclusMenoetius_C₁]
    norm_num
  · rw [patroclusMenoetius.lambda₂_eq]
    simp only [patroclusMenoetius_M₁, patroclusMenoetius_d₂, patroclusMenoetius_C₂]
    norm_num

/-- Symmetric strictly triaxial binary with $M_1 = M_2 = 1/2$ and semiaxes $(2, 1, 1/2)$. -/
def symmetricBinary : BinaryEllipsoids where
  primary := {
    mass := 1 / 2, a := 2, b := 1, c := 1 / 2
    mass_pos := by norm_num, c_pos := by norm_num, c_le_b := by norm_num, b_le_a := by norm_num
  }
  secondary := {
    mass := 1 / 2, a := 2, b := 1, c := 1 / 2
    mass_pos := by norm_num, c_pos := by norm_num, c_le_b := by norm_num, b_le_a := by norm_num
  }
  mass_add_eq_one := by norm_num
  inertiaC_add_eq_one := by simp only [TriaxialEllipsoid.inertiaC_def]; norm_num

/-- Exact inertial parameters and strict triaxiality of `symmetricBinary`. -/
theorem symmetricBinary_params :
    symmetricBinary.M₁ = 1 / 2 ∧ symmetricBinary.M₂ = 1 / 2 ∧
      symmetricBinary.C₁ = 1 / 2 ∧ symmetricBinary.C₂ = 1 / 2 ∧
      symmetricBinary.d₁ = 3 / 10 ∧ symmetricBinary.d₂ = 3 / 10 ∧
      symmetricBinary.q₁ = 9 / 20 ∧ symmetricBinary.q₂ = 9 / 20 ∧
      symmetricBinary.primary.IsStrictlyTriaxial ∧
      symmetricBinary.secondary.IsStrictlyTriaxial := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BinaryEllipsoids.C₁_def, BinaryEllipsoids.C₂_def, BinaryEllipsoids.d₁_def,
      BinaryEllipsoids.d₂_def, BinaryEllipsoids.q₁_def, BinaryEllipsoids.q₂_def,
      TriaxialEllipsoid.inertiaC_def, TriaxialEllipsoid.oblatenessD_eq,
      TriaxialEllipsoid.flatteningQ_eq, TriaxialEllipsoid.isStrictlyTriaxial_iff,
      symmetricBinary] <;> norm_num

/-- Asymmetric strictly triaxial binary with $M_1 = 17/32$, $M_2 = 15/32$, primary semiaxes
$(1, 1/2, 1/4)$, and secondary semiaxes $(3, 1/2, 1/4)$. -/
def asymmetricErratumBinary : BinaryEllipsoids where
  primary := {
    mass := 17 / 32, a := 1, b := 1 / 2, c := 1 / 4
    mass_pos := by norm_num, c_pos := by norm_num, c_le_b := by norm_num, b_le_a := by norm_num
  }
  secondary := {
    mass := 15 / 32, a := 3, b := 1 / 2, c := 1 / 4
    mass_pos := by norm_num, c_pos := by norm_num, c_le_b := by norm_num, b_le_a := by norm_num
  }
  mass_add_eq_one := by norm_num
  inertiaC_add_eq_one := by simp only [TriaxialEllipsoid.inertiaC_def]; norm_num

/-- Exact inertial parameters, asymmetry, and strict triaxiality of `asymmetricErratumBinary`. -/
theorem asymmetricErratumBinary_params :
    asymmetricErratumBinary.M₁ = 17 / 32 ∧ asymmetricErratumBinary.M₂ = 15 / 32 ∧
      asymmetricErratumBinary.C₁ = 17 / 128 ∧ asymmetricErratumBinary.C₂ = 111 / 128 ∧
      asymmetricErratumBinary.d₁ = 51 / 640 ∧ asymmetricErratumBinary.d₂ = 105 / 128 ∧
      asymmetricErratumBinary.q₁ = 153 / 1280 ∧ asymmetricErratumBinary.q₂ = 219 / 256 ∧
      asymmetricErratumBinary.M₁ ≠ asymmetricErratumBinary.M₂ ∧
      asymmetricErratumBinary.C₁ ≠ asymmetricErratumBinary.C₂ ∧
      asymmetricErratumBinary.primary.IsStrictlyTriaxial ∧
      asymmetricErratumBinary.secondary.IsStrictlyTriaxial := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BinaryEllipsoids.M₁_def, BinaryEllipsoids.M₂_def, BinaryEllipsoids.C₁_def,
      BinaryEllipsoids.C₂_def, BinaryEllipsoids.d₁_def, BinaryEllipsoids.d₂_def,
      BinaryEllipsoids.q₁_def, BinaryEllipsoids.q₂_def, TriaxialEllipsoid.inertiaC_def,
      TriaxialEllipsoid.oblatenessD_eq, TriaxialEllipsoid.flatteningQ_eq,
      TriaxialEllipsoid.isStrictlyTriaxial_iff, asymmetricErratumBinary] <;> norm_num

/-- Sharpness witness: an oblate spheroid with $\mathsf{a} = \mathsf{b} > \mathsf{c}$ fails
strict triaxiality and has zero equatorial oblateness. -/
theorem not_isStrictlyTriaxial_oblateSpheroid :
    let E : TriaxialEllipsoid := {
      mass := 1, a := 2, b := 2, c := 1
      mass_pos := by norm_num, c_pos := by norm_num, c_le_b := by norm_num, b_le_a := by norm_num
    }
    ¬ E.IsStrictlyTriaxial ∧ E.oblatenessD = 0 := by
  intro E
  exact ⟨by simp [TriaxialEllipsoid.isStrictlyTriaxial_iff, E],
    by simp [TriaxialEllipsoid.oblatenessD_eq, E]⟩

/-! ### 4. Section 2 Physical Assumptions A, B, and C -/

/-- The orbital plane orthogonal to a normal vector `nOrb : EuclideanSpace ℝ (Fin 3)`. -/
def orbitalPlane (nOrb : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ nOrb)ᗮ

/-- Characterization of membership in `orbitalPlane nOrb`. -/
@[simp, grind =]
theorem mem_orbitalPlane_iff (nOrb v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ orbitalPlane nOrb ↔ ⟪v, nOrb⟫_ℝ = 0 := by
  rw [orbitalPlane, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- **Assumption A**: the spin axis `s t` is perpendicular to the orbital plane (parallel to
`nOrb`) at all times `t`. -/
def IsSpinAxisPerpPlane (nOrb : EuclideanSpace ℝ (Fin 3))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop := ∀ t : ℝ, s t ∈ ℝ ∙ nOrb
/-- Definitional expansion of `IsSpinAxisPerpPlane`. -/
theorem isSpinAxisPerpPlane_def (nOrb : EuclideanSpace ℝ (Fin 3))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSpinAxisPerpPlane nOrb s = ∀ t : ℝ, s t ∈ ℝ ∙ nOrb := rfl
/-- Characterization of `IsSpinAxisPerpPlane`. -/
@[simp, grind =]
theorem isSpinAxisPerpPlane_iff (nOrb : EuclideanSpace ℝ (Fin 3))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSpinAxisPerpPlane nOrb s ↔ ∀ t : ℝ, s t ∈ ℝ ∙ nOrb := Iff.rfl

/-- **Assumption B**: for a rigid attitude path `R`, the shortest physical axis direction
`R t (basisVec 2)` coincides with the spin axis `s t` at all times `t`. -/
def IsSpinAxisAlongShortestAxis
    (R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, R t (TriaxialEllipsoid.basisVec 2) ∈ ℝ ∙ s t
/-- Definitional expansion of `IsSpinAxisAlongShortestAxis`. -/
theorem isSpinAxisAlongShortestAxis_def
    (R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSpinAxisAlongShortestAxis R s = ∀ t : ℝ, R t (TriaxialEllipsoid.basisVec 2) ∈ ℝ ∙ s t := rfl
/-- Characterization of `IsSpinAxisAlongShortestAxis`. -/
@[simp, grind =]
theorem isSpinAxisAlongShortestAxis_iff
    (R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (s : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSpinAxisAlongShortestAxis R s ↔ ∀ t : ℝ, R t (TriaxialEllipsoid.basisVec 2) ∈ ℝ ∙ s t :=
  Iff.rfl

/-- Under Assumptions A and B, the longest physical axis `R t (basisVec 0)` and intermediate axis
`R t (basisVec 1)` both lie in `orbitalPlane nOrb` at all times `t`. -/
theorem longestAxis_mem_orbitalPlane_of_assumptions_AB
    {nOrb : EuclideanSpace ℝ (Fin 3)}
    {R : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))}
    {s : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : IsSpinAxisPerpPlane nOrb s) (hB : IsSpinAxisAlongShortestAxis R s) (t : ℝ) :
    R t (TriaxialEllipsoid.basisVec 0) ∈ orbitalPlane nOrb ∧
      R t (TriaxialEllipsoid.basisVec 1) ∈ orbitalPlane nOrb := by
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hB t)
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hA t)
  have h2 : R t (TriaxialEllipsoid.basisVec 2) = (α * β) • nOrb := by
    rw [← hα, ← hβ, smul_smul]
  have hnorm2 : ‖R t (TriaxialEllipsoid.basisVec 2)‖ = 1 := by
    rw [(R t).norm_map]; exact EuclideanSpace.orthonormal_single.1 2
  have hcoeff : α * β ≠ 0 := by
    intro hc; rw [h2, hc, zero_smul, norm_zero] at hnorm2; exact zero_ne_one hnorm2
  have hinner (i : Fin 3) (hi : i ≠ 2) : ⟪R t (TriaxialEllipsoid.basisVec i), nOrb⟫_ℝ = 0 := by
    have horth : ⟪R t (TriaxialEllipsoid.basisVec i),
        R t (TriaxialEllipsoid.basisVec 2)⟫_ℝ = 0 := by
      rw [(R t).inner_map_map]; exact EuclideanSpace.orthonormal_single.2 hi
    rw [h2, inner_smul_right] at horth
    exact (mul_eq_zero.mp horth).resolve_left hcoeff
  rw [mem_orbitalPlane_iff, mem_orbitalPlane_iff]
  exact ⟨hinner 0 (by decide), hinner 1 (by decide)⟩

/-- Planar motion of a trajectory `r` inside `orbitalPlane nOrb`. -/
def IsPlanarMotion (nOrb : EuclideanSpace ℝ (Fin 3))
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop := ∀ t : ℝ, r t ∈ orbitalPlane nOrb
/-- Definitional expansion of `IsPlanarMotion`. -/
theorem isPlanarMotion_def (nOrb : EuclideanSpace ℝ (Fin 3))
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPlanarMotion nOrb r = ∀ t : ℝ, r t ∈ orbitalPlane nOrb := rfl
/-- Characterization of `IsPlanarMotion`. -/
@[simp, grind =]
theorem isPlanarMotion_iff (nOrb : EuclideanSpace ℝ (Fin 3))
    (r : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPlanarMotion nOrb r ↔ ∀ t : ℝ, r t ∈ orbitalPlane nOrb := Iff.rfl

/-- **Assumption C**: the centers of mass `r₁, r₂` move on coplanar Keplerian orbits in
`orbitalPlane nOrb` with common focus at the barycenter `0`, semimajor axis `a > 0`, eccentricity
`0 ≤ e < 1`, and true anomaly `f`. -/
def IsBarycentricKeplerOrbit (P : BinaryEllipsoids) (nOrb : EuclideanSpace ℝ (Fin 3))
    (a e : ℝ) (r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) : Prop :=
  0 < a ∧ 0 ≤ e ∧ e < 1 ∧
    IsPlanarMotion nOrb r₁ ∧ IsPlanarMotion nOrb r₂ ∧
    (∀ t : ℝ, P.M₁ • r₁ t + P.M₂ • r₂ t = 0) ∧
    (∀ t : ℝ, r₂ t - r₁ t ≠ 0) ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ deriv (fun u ↦ r₂ u - r₁ u) s)
      (-(P.gravConst a * (P.M₁ + P.M₂) / ‖r₂ t - r₁ t‖ ^ 3) • (r₂ t - r₁ t)) t) ∧
    (∀ t : ℝ, ‖r₂ t - r₁ t‖ * (1 + e * Real.cos (f t)) = a * (1 - e ^ 2))

/-- Definitional expansion of `IsBarycentricKeplerOrbit`. -/
theorem isBarycentricKeplerOrbit_def (P : BinaryEllipsoids) (nOrb : EuclideanSpace ℝ (Fin 3))
    (a e : ℝ) (r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) :
    IsBarycentricKeplerOrbit P nOrb a e r₁ r₂ f =
      (0 < a ∧ 0 ≤ e ∧ e < 1 ∧
        IsPlanarMotion nOrb r₁ ∧ IsPlanarMotion nOrb r₂ ∧
        (∀ t : ℝ, P.M₁ • r₁ t + P.M₂ • r₂ t = 0) ∧
        (∀ t : ℝ, r₂ t - r₁ t ≠ 0) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ deriv (fun u ↦ r₂ u - r₁ u) s)
          (-(P.gravConst a * (P.M₁ + P.M₂) / ‖r₂ t - r₁ t‖ ^ 3) • (r₂ t - r₁ t)) t) ∧
        (∀ t : ℝ, ‖r₂ t - r₁ t‖ * (1 + e * Real.cos (f t)) = a * (1 - e ^ 2))) := rfl

/-- Characterization of `IsBarycentricKeplerOrbit`. -/
@[simp, grind =]
theorem isBarycentricKeplerOrbit_iff (P : BinaryEllipsoids) (nOrb : EuclideanSpace ℝ (Fin 3))
    (a e : ℝ) (r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) :
    IsBarycentricKeplerOrbit P nOrb a e r₁ r₂ f ↔
      0 < a ∧ 0 ≤ e ∧ e < 1 ∧
        IsPlanarMotion nOrb r₁ ∧ IsPlanarMotion nOrb r₂ ∧
        (∀ t : ℝ, P.M₁ • r₁ t + P.M₂ • r₂ t = 0) ∧
        (∀ t : ℝ, r₂ t - r₁ t ≠ 0) ∧
        (∀ t : ℝ, HasDerivAt (fun s ↦ deriv (fun u ↦ r₂ u - r₁ u) s)
          (-(P.gravConst a * (P.M₁ + P.M₂) / ‖r₂ t - r₁ t‖ ^ 3) • (r₂ t - r₁ t)) t) ∧
        (∀ t : ℝ, ‖r₂ t - r₁ t‖ * (1 + e * Real.cos (f t)) = a * (1 - e ^ 2)) := Iff.rfl

/-- Barycentric decomposition: $M_1 \vec{r}_1 + M_2 \vec{r}_2 = \vec{0}$ and
$\vec{r} = \vec{r}_2 - \vec{r}_1$ imply $\vec{r}_1 = -M_2 \vec{r}$ and $\vec{r}_2 = M_1 \vec{r}$.
-/
theorem barycentric_rel_positions (P : BinaryEllipsoids)
    {r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (hb : P.M₁ • r₁ + P.M₂ • r₂ = 0) :
    r₁ = -P.M₂ • (r₂ - r₁) ∧ r₂ = P.M₁ • (r₂ - r₁) := by
  have h1 : (P.M₁ + P.M₂) • r₁ = r₁ := by rw [P.M₁_add_M₂, one_smul]
  have h2 : (P.M₁ + P.M₂) • r₂ = r₂ := by rw [P.M₁_add_M₂, one_smul]
  constructor
  · calc r₁ = (P.M₁ + P.M₂) • r₁ - (P.M₁ • r₁ + P.M₂ • r₂) := by rw [h1, hb, sub_zero]
      _ = -P.M₂ • (r₂ - r₁) := by rw [add_smul, smul_sub, neg_smul]; module
  · calc r₂ = (P.M₁ + P.M₂) • r₂ - (P.M₁ • r₁ + P.M₂ • r₂) := by rw [h2, hb, sub_zero]
      _ = P.M₁ • (r₂ - r₁) := by rw [add_smul, smul_sub]; module

/-- Under Assumption C, both ellipsoids trace coplanar conics with common focus at `0` and
semimajor axes $M_2 a$ and $M_1 a$. -/
theorem barycentric_kepler_focus_radii {P : BinaryEllipsoids} {nOrb : EuclideanSpace ℝ (Fin 3)}
    {a e : ℝ} {r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ}
    (hC : IsBarycentricKeplerOrbit P nOrb a e r₁ r₂ f) (t : ℝ) :
    ‖r₁ t‖ * (1 + e * Real.cos (f t)) = (P.M₂ * a) * (1 - e ^ 2) ∧
      ‖r₂ t‖ * (1 + e * Real.cos (f t)) = (P.M₁ * a) * (1 - e ^ 2) := by
  rcases hC with ⟨_, _, _, _, _, hb, _, _, hf⟩
  obtain ⟨hr1, hr2⟩ := barycentric_rel_positions P (hb t)
  have h1 : ‖r₁ t‖ = P.M₂ * ‖r₂ t - r₁ t‖ := by
    nth_rw 1 [hr1]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos P.M₂_pos]
  have h2 : ‖r₂ t‖ = P.M₁ * ‖r₂ t - r₁ t‖ := by
    nth_rw 1 [hr2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.M₁_pos]
  exact ⟨by rw [h1, mul_assoc, hf t]; ring, by rw [h2, mul_assoc, hf t]; ring⟩

private def rotZFun (α : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.cos α * x 0 - Real.sin α * x 1
    | 1 => Real.sin α * x 0 + Real.cos α * x 1
    | 2 => x 2
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring

private def rotZ (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let eqv := LinearEquiv.ofLinearMap (rotZFun α) (rotZFun (-α))
    (by
      ext x i
      have hsc := Real.sin_sq_add_cos_sq α
      fin_cases i
      · dsimp [rotZFun]; simp only [Real.cos_neg, Real.sin_neg]; linear_combination x 0 * hsc
      · dsimp [rotZFun]; simp only [Real.cos_neg, Real.sin_neg]; linear_combination x 1 * hsc
      · dsimp [rotZFun])
    (by
      ext x i
      have hsc := Real.sin_sq_add_cos_sq α
      fin_cases i
      · dsimp [rotZFun]; simp only [Real.cos_neg, Real.sin_neg]; linear_combination x 0 * hsc
      · dsimp [rotZFun]; simp only [Real.cos_neg, Real.sin_neg]; linear_combination x 1 * hsc
      · dsimp [rotZFun])
  { eqv with
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      have hsc := Real.sin_sq_add_cos_sq α
      dsimp [eqv, rotZFun]
      calc (Real.cos α * x 0 - Real.sin α * x 1) ^ 2 +
            (Real.sin α * x 0 + Real.cos α * x 1) ^ 2 + x 2 ^ 2
          = (Real.sin α ^ 2 + Real.cos α ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hsc, one_mul] }

private lemma rotZ_basisVec_two (α : ℝ) :
    rotZ α (TriaxialEllipsoid.basisVec 2) = TriaxialEllipsoid.basisVec 2 := by
  ext i
  fin_cases i <;>
    simp [rotZ, LinearEquiv.coe_ofLinearMap, rotZFun, TriaxialEllipsoid.basisVec_apply]

private lemma circular_orbit_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (a * Real.cos s) • TriaxialEllipsoid.basisVec 0 +
        (a * Real.sin s) • TriaxialEllipsoid.basisVec 1)
      ((-a * Real.sin t) • TriaxialEllipsoid.basisVec 0 +
        (a * Real.cos t) • TriaxialEllipsoid.basisVec 1) t := by
  have hd0 : HasDerivAt (fun s ↦ a * Real.cos s) (-a * Real.sin t) t := by
    simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul a
  have hd1 : HasDerivAt (fun s ↦ a * Real.sin s) (a * Real.cos t) t := by
    simpa using (Real.hasDerivAt_sin t).const_mul a
  exact (hd0.smul_const (TriaxialEllipsoid.basisVec 0)).add
    (hd1.smul_const (TriaxialEllipsoid.basisVec 1))

/-- Joint non-vacuity witness for Section 2: `patroclusMenoetius` admits concrete planar
attitudes and a circular Keplerian orbit (`a = 182 / 10`, `e = 0`) satisfying Assumptions A, B,
and C simultaneously. -/
theorem patroclusMenoetius_assumptions_ABC_witness :
    let nOrb := TriaxialEllipsoid.basisVec 2
    ∃ (R₁ R₂ : ℝ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
      (s r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsSpinAxisPerpPlane nOrb s ∧
      IsSpinAxisAlongShortestAxis R₁ s ∧ IsSpinAxisAlongShortestAxis R₂ s ∧
      IsBarycentricKeplerOrbit patroclusMenoetius nOrb (182 / 10) 0 r₁ r₂ id := by
  intro nOrb
  let a : ℝ := 182 / 10
  let rRel : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    (a * Real.cos t) • TriaxialEllipsoid.basisVec 0 +
      (a * Real.sin t) • TriaxialEllipsoid.basisVec 1
  refine ⟨rotZ, rotZ, fun _ ↦ nOrb, fun t ↦ -patroclusMenoetius.M₂ • rRel t,
    fun t ↦ patroclusMenoetius.M₁ • rRel t, ?_, ?_, ?_, ?_⟩
  · intro t; exact Submodule.subset_span (Set.mem_singleton nOrb)
  · intro t; rw [rotZ_basisVec_two]; exact Submodule.subset_span (Set.mem_singleton nOrb)
  · intro t; rw [rotZ_basisVec_two]; exact Submodule.subset_span (Set.mem_singleton nOrb)
  · have ha_pos : 0 < a := by norm_num [a]
    have hrel : ∀ t : ℝ, patroclusMenoetius.M₁ • rRel t - -patroclusMenoetius.M₂ • rRel t =
        rRel t := fun t ↦ by
      rw [neg_smul, sub_neg_eq_add, ← add_smul, patroclusMenoetius.M₁_add_M₂, one_smul]
    have hnorm : ∀ t : ℝ, ‖rRel t‖ = a := fun t ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) ha_pos.le, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      have hsc := Real.sin_sq_add_cos_sq t
      simp only [rRel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        TriaxialEllipsoid.basisVec_apply]
      calc ((a * Real.cos t * if (0 : Fin 3) = 0 then 1 else 0) +
              a * Real.sin t * if (1 : Fin 3) = 0 then 1 else 0) ^ 2 +
            ((a * Real.cos t * if (0 : Fin 3) = 1 then 1 else 0) +
              a * Real.sin t * if (1 : Fin 3) = 1 then 1 else 0) ^ 2 +
            ((a * Real.cos t * if (0 : Fin 3) = 2 then 1 else 0) +
              a * Real.sin t * if (1 : Fin 3) = 2 then 1 else 0) ^ 2
          = a ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
              simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero,
                add_zero, zero_add]
              ring
        _ = a ^ 2 := by rw [hsc, mul_one]
    refine ⟨ha_pos, le_rfl, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; rw [mem_orbitalPlane_iff]; simp [rRel, nOrb, inner_smul_left, inner_add_left]
    · intro t; rw [mem_orbitalPlane_iff]; simp [rRel, nOrb, inner_smul_left, inner_add_left]
    · intro t
      rw [smul_smul, smul_smul, ← add_smul]
      simp [mul_comm]
    · intro t h0; rw [hrel t] at h0; have hn := hnorm t; rw [h0, norm_zero] at hn
      exact ha_pos.ne' hn.symm
    · intro t
      have hsub : (fun u ↦ patroclusMenoetius.M₁ • rRel u -
          -patroclusMenoetius.M₂ • rRel u) = rRel := funext hrel
      rw [hsub]
      simp_rw [hrel t]
      rw [hnorm t, patroclusMenoetius.gravConst_eq, patroclusMenoetius.M₁_add_M₂, mul_one,
        div_self (pow_ne_zero 3 ha_pos.ne'), neg_one_smul]
      have hderiv_fun : deriv rRel = fun s ↦
          (-a * Real.sin s) • TriaxialEllipsoid.basisVec 0 +
            (a * Real.cos s) • TriaxialEllipsoid.basisVec 1 := by
        ext s i
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (circular_orbit_hasDerivAt a s).deriv
      rw [hderiv_fun]
      have hd0 : HasDerivAt (fun s ↦ -a * Real.sin s) (-(a * Real.cos t)) t := by
        simpa [neg_mul] using (Real.hasDerivAt_sin t).const_mul (-a)
      have hd1 : HasDerivAt (fun s ↦ a * Real.cos s) (-(a * Real.sin t)) t := by
        simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul a
      convert (hd0.smul_const (TriaxialEllipsoid.basisVec 0)).add
        (hd1.smul_const (TriaxialEllipsoid.basisVec 1)) using 1
      dsimp [rRel]; rw [neg_add, ← neg_smul, ← neg_smul]
    · intro t; rw [hrel t, hnorm t]; ring

/-! ### 5. Spin-Orbit and Spin-Spin Resonances (Definitions 1 & 2) -/

/-- Exact periodic $m:n$ spin-orbit resonance: $m \neq 0$, $n \neq 0$, and
$\theta(t + n \tau) = \theta(t) + 2 \pi m$ for all $t \in \mathbb{R}$. -/
def IsPeriodicSpinOrbitResonance (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) : Prop :=
  m ≠ 0 ∧ n ≠ 0 ∧ ∀ t : ℝ, θ (t + (n : ℝ) * τ) = θ t + (m : ℝ) * (2 * Real.pi)
/-- Definitional expansion of `IsPeriodicSpinOrbitResonance`. -/
theorem isPeriodicSpinOrbitResonance_def (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) :
    IsPeriodicSpinOrbitResonance τ θ m n =
      (m ≠ 0 ∧ n ≠ 0 ∧ ∀ t : ℝ, θ (t + (n : ℝ) * τ) = θ t + (m : ℝ) * (2 * Real.pi)) := rfl
/-- Characterization of `IsPeriodicSpinOrbitResonance`. -/
@[simp, grind =]
theorem isPeriodicSpinOrbitResonance_iff (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) :
    IsPeriodicSpinOrbitResonance τ θ m n ↔
      m ≠ 0 ∧ n ≠ 0 ∧ ∀ t : ℝ, θ (t + (n : ℝ) * τ) = θ t + (m : ℝ) * (2 * Real.pi) := Iff.rfl

/-- Asymptotic $m:n$ spin-orbit resonance (Definition 1): $\tau \neq 0$, $m \neq 0$, $n \neq 0$,
and $\lim_{t \to +\infty} \theta(t)/t = (m/n)(2\pi/\tau)$. -/
def IsSpinOrbitResonance (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) : Prop :=
  τ ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧
    Tendsto (fun t : ℝ ↦ θ t / t) atTop (nhds (((m : ℝ) / n) * (2 * Real.pi / τ)))
/-- Definitional expansion of `IsSpinOrbitResonance`. -/
theorem isSpinOrbitResonance_def (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) :
    IsSpinOrbitResonance τ θ m n =
      (τ ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧
        Tendsto (fun t : ℝ ↦ θ t / t) atTop (nhds (((m : ℝ) / n) * (2 * Real.pi / τ)))) := rfl
/-- Characterization of `IsSpinOrbitResonance`. -/
@[simp, grind =]
theorem isSpinOrbitResonance_iff (τ : ℝ) (θ : ℝ → ℝ) (m n : ℤ) :
    IsSpinOrbitResonance τ θ m n ↔
      τ ≠ 0 ∧ m ≠ 0 ∧ n ≠ 0 ∧
        Tendsto (fun t : ℝ ↦ θ t / t) atTop (nhds (((m : ℝ) / n) * (2 * Real.pi / τ))) := Iff.rfl

/-- Exact periodic $(m_1:n_1, m_2:n_2)$ spin-spin resonance for two bodies. -/
def IsPeriodicSpinSpinResonance (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) : Prop :=
  IsPeriodicSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsPeriodicSpinOrbitResonance τ θ₂ m₂ n₂
/-- Definitional expansion of `IsPeriodicSpinSpinResonance`. -/
theorem isPeriodicSpinSpinResonance_def (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) :
    IsPeriodicSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂ =
      (IsPeriodicSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsPeriodicSpinOrbitResonance τ θ₂ m₂ n₂) := rfl
/-- Characterization of `IsPeriodicSpinSpinResonance`. -/
@[simp, grind =]
theorem isPeriodicSpinSpinResonance_iff (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) :
    IsPeriodicSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂ ↔
      IsPeriodicSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsPeriodicSpinOrbitResonance τ θ₂ m₂ n₂ := Iff.rfl

/-- Asymptotic $(m_1:n_1, m_2:n_2)$ spin-spin resonance (Definition 2): the two
ellipsoids are respectively in $m_1:n_1$ and $m_2:n_2$ spin-orbit resonance. -/
def IsSpinSpinResonance (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) : Prop :=
  IsSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsSpinOrbitResonance τ θ₂ m₂ n₂
/-- Definitional expansion of `IsSpinSpinResonance`. -/
theorem isSpinSpinResonance_def (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) :
    IsSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂ =
      (IsSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsSpinOrbitResonance τ θ₂ m₂ n₂) := rfl
/-- Characterization of `IsSpinSpinResonance`. -/
@[simp, grind =]
theorem isSpinSpinResonance_iff (τ : ℝ) (θ₁ θ₂ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℤ) :
    IsSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂ ↔
      IsSpinOrbitResonance τ θ₁ m₁ n₁ ∧ IsSpinOrbitResonance τ θ₂ m₂ n₂ := Iff.rfl

/-- Zero orbital period never realizes a spin-orbit resonance (guard against `/ 0`). -/
theorem not_isSpinOrbitResonance_zero_period (θ : ℝ → ℝ) (m n : ℤ) :
    ¬ IsSpinOrbitResonance 0 θ m n := fun h ↦ h.1 rfl

/-- Uniqueness of the spin-orbit resonance ratio $m / n$. -/
theorem ratio_eq_of_isSpinOrbitResonance {τ : ℝ} {θ : ℝ → ℝ} {m₁ n₁ m₂ n₂ : ℤ}
    (h₁ : IsSpinOrbitResonance τ θ m₁ n₁) (h₂ : IsSpinOrbitResonance τ θ m₂ n₂) :
    (m₁ : ℝ) / n₁ = (m₂ : ℝ) / n₂ := by
  have heq : ((m₁ : ℝ) / n₁) * (2 * Real.pi / τ) = ((m₂ : ℝ) / n₂) * (2 * Real.pi / τ) :=
    tendsto_nhds_unique h₁.2.2.2 h₂.2.2.2
  exact mul_right_cancel₀ (div_ne_zero Real.two_pi_pos.ne' h₁.1) heq

private lemma tendsto_div_of_abs_sub_le {θ : ℝ → ℝ} {L B : ℝ}
    (hbound : ∀ t : ℝ, 1 ≤ t → |θ t / t - L| ≤ B / t) :
    Tendsto (fun t : ℝ ↦ θ t / t) atTop (nhds L) := by
  have hpos : Tendsto (fun t : ℝ ↦ B / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -B / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : ∀ᶠ t : ℝ in atTop, -B / t ≤ θ t / t - L :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ by
      have hneg_eq : -B / t = -(B / t) := by ring
      linarith [(abs_le.mp (hbound t ht)).1]⟩
  have hhigh : ∀ᶠ t : ℝ in atTop, θ t / t - L ≤ B / t :=
    eventually_atTop.mpr ⟨1, fun t ht ↦ (abs_le.mp (hbound t ht)).2⟩
  simpa using (tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpos hlow hhigh).add_const L

/-- Bounded resonant angle $\varphi(t) = 2\theta(t) - 2(m/n)t$ implies $m:n$ spin-orbit
resonance for normalized orbital period $\tau = 2\pi$. -/
theorem isSpinOrbitResonance_of_bdd_resonantAngle {θ : ℝ → ℝ} {m n : ℤ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, |2 * θ t - 2 * ((m : ℝ) / n) * t| ≤ C) :
    IsSpinOrbitResonance (2 * Real.pi) θ m n := by
  refine ⟨Real.two_pi_pos.ne', hm, hn, ?_⟩
  obtain ⟨C, hC⟩ := hbdd
  have htarget : ((m : ℝ) / n) * (2 * Real.pi / (2 * Real.pi)) = (m : ℝ) / n := by
    rw [div_self Real.two_pi_pos.ne', mul_one]
  rw [htarget]
  refine tendsto_div_of_abs_sub_le (B := C / 2) fun t ht ↦ ?_
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have herr : θ t / t - (m : ℝ) / n = (2 * θ t - 2 * ((m : ℝ) / n) * t) / (2 * t) := by
    field_simp [ht0.ne']
  rw [herr, abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
  have hdiv := div_le_div_of_nonneg_right (hC t) (by positivity : 0 ≤ 2 * t)
  linarith [show C / (2 * t) = (C / 2) / t by ring]

/-- Bounded resonant angles for both bodies imply $(m_1:n_1, m_2:n_2)$ spin-spin resonance for
normalized orbital period $\tau = 2\pi$. -/
theorem isSpinSpinResonance_of_bdd_resonantAngles {θ₁ θ₂ : ℝ → ℝ} {m₁ n₁ m₂ n₂ : ℤ}
    (hm₁ : m₁ ≠ 0) (hn₁ : n₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hbdd₁ : ∃ C₁ : ℝ, ∀ t : ℝ, |2 * θ₁ t - 2 * ((m₁ : ℝ) / n₁) * t| ≤ C₁)
    (hbdd₂ : ∃ C₂ : ℝ, ∀ t : ℝ, |2 * θ₂ t - 2 * ((m₂ : ℝ) / n₂) * t| ≤ C₂) :
    IsSpinSpinResonance (2 * Real.pi) θ₁ θ₂ m₁ n₁ m₂ n₂ :=
  ⟨isSpinOrbitResonance_of_bdd_resonantAngle hm₁ hn₁ hbdd₁,
    isSpinOrbitResonance_of_bdd_resonantAngle hm₂ hn₂ hbdd₂⟩

private lemma periodic_shift_nat {θ : ℝ → ℝ} {T Δ : ℝ} (hstep : ∀ t : ℝ, θ (t + T) = θ t + Δ) :
    ∀ (k : ℕ) (r : ℝ), θ (r + (k : ℝ) * T) = θ r + (k : ℝ) * Δ
  | 0, r => by simp
  | k + 1, r => by
    have ih := periodic_shift_nat hstep k r
    have heq : r + ((k + 1 : ℕ) : ℝ) * T = (r + (k : ℝ) * T) + T := by push_cast; ring
    rw [heq, hstep, ih]; push_cast; ring

/-- Every continuous periodic $m:n$ spin-orbit motion with $0 < n \tau$ lies in asymptotic
$m:n$ spin-orbit resonance. -/
theorem IsPeriodicSpinOrbitResonance.isSpinOrbitResonance {τ : ℝ} {θ : ℝ → ℝ} {m n : ℤ}
    (hres : IsPeriodicSpinOrbitResonance τ θ m n) (hcont : Continuous θ)
    (hpos : 0 < (n : ℝ) * τ) :
    IsSpinOrbitResonance τ θ m n := by
  rcases hres with ⟨hm, hn, hstep⟩
  have htau : τ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ⟨htau, hm, hn, ?_⟩
  let T : ℝ := (n : ℝ) * τ
  let Δ : ℝ := (m : ℝ) * (2 * Real.pi)
  have hratio : ((m : ℝ) / n) * (2 * Real.pi / τ) = Δ / T := by
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    dsimp [T, Δ]; field_simp [hnR, htau]
  rw [hratio]
  obtain ⟨r₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hpos.le⟩ hcont.abs.continuousOn
  refine tendsto_div_of_abs_sub_le (B := |θ r₀| + T * |Δ / T|) fun t ht1 ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let k : ℕ := Nat.floor (t / T)
  let r : ℝ := t - (k : ℝ) * T
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]; linarith [(le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg ht_pos.le hpos.le))]
  have hr_le : r ≤ T := by
    dsimp [r]; linarith [(div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (t / T))]
  have hθt : θ t = θ r + (k : ℝ) * Δ := by
    rw [show t = r + (k : ℝ) * T by dsimp [r]; ring]
    exact periodic_shift_nat hstep k r
  have hkΔ : (k : ℝ) * Δ = (t - r) * (Δ / T) := by
    have hkT : (k : ℝ) * T = t - r := by dsimp [r]; ring
    rw [← hkT, mul_assoc, mul_div_cancel₀ _ hpos.ne']
  have herr : θ t / t - Δ / T = (θ r - r * (Δ / T)) / t := by
    rw [hθt, hkΔ]; field_simp [ht_pos.ne']; ring
  rw [herr, abs_div, abs_of_pos ht_pos]
  refine div_le_div_of_nonneg_right ?_ ht_pos.le
  calc |θ r - r * (Δ / T)| ≤ |θ r| + |r * (Δ / T)| := abs_sub _ _
    _ = |θ r| + r * |Δ / T| := by rw [abs_mul, abs_of_nonneg hr_nonneg]
    _ ≤ |θ r₀| + T * |Δ / T| :=
      add_le_add (hmax ⟨hr_nonneg, hr_le⟩) (mul_le_mul_of_nonneg_right hr_le (abs_nonneg _))

/-- Every continuous periodic $(m_1:n_1, m_2:n_2)$ spin-spin motion with $0 < n_1 \tau$ and
$0 < n_2 \tau$ lies in asymptotic $(m_1:n_1, m_2:n_2)$ spin-spin resonance. -/
theorem IsPeriodicSpinSpinResonance.isSpinSpinResonance {τ : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    {m₁ n₁ m₂ n₂ : ℤ} (hres : IsPeriodicSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂)
    (hc₁ : Continuous θ₁) (hc₂ : Continuous θ₂)
    (hp₁ : 0 < (n₁ : ℝ) * τ) (hp₂ : 0 < (n₂ : ℝ) * τ) :
    IsSpinSpinResonance τ θ₁ θ₂ m₁ n₁ m₂ n₂ :=
  ⟨hres.1.isSpinOrbitResonance hc₁ hp₁, hres.2.isSpinOrbitResonance hc₂ hp₂⟩

/-- Positive periodic and asymptotic `1:1` witness: $\theta(t) = t$ at $\tau = 2\pi$. -/
theorem isSpinOrbitResonance_one_one_witness :
    IsPeriodicSpinOrbitResonance (2 * Real.pi) id 1 1 ∧
      IsSpinOrbitResonance (2 * Real.pi) id 1 1 := by
  have hper : IsPeriodicSpinOrbitResonance (2 * Real.pi) id 1 1 :=
    ⟨one_ne_zero, one_ne_zero, fun t ↦ by simp⟩
  exact ⟨hper, hper.isSpinOrbitResonance continuous_id (by simpa using Real.two_pi_pos)⟩

/-- Positive librational and non-periodic `1:1` witness: $\theta(t) = t + \sin(t / 2)$. -/
theorem isSpinOrbitResonance_one_one_libration_witness :
    let θ : ℝ → ℝ := fun t ↦ t + Real.sin (t / 2)
    IsSpinOrbitResonance (2 * Real.pi) θ 1 1 ∧
      ¬ IsPeriodicSpinOrbitResonance (2 * Real.pi) θ 1 1 := by
  intro θ
  refine ⟨?_, ?_⟩
  · refine isSpinOrbitResonance_of_bdd_resonantAngle one_ne_zero one_ne_zero ⟨2, fun t ↦ ?_⟩
    have hdiff : 2 * θ t - 2 * ((1 : ℤ) / (1 : ℤ) : ℝ) * t = 2 * Real.sin (t / 2) := by
      dsimp [θ]; norm_num; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [Real.abs_sin_le_one (t / 2)]
  · intro hper
    have hpi := hper.2.2 Real.pi
    dsimp [θ] at hpi
    push_cast at hpi
    have h1 : Real.pi + 1 * (2 * Real.pi) = 3 * Real.pi := by ring
    have h3 : (3 * Real.pi) / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, h3, Real.sin_add_pi, Real.sin_pi_div_two] at hpi
    linarith [Real.pi_pos]

/-- Positive periodic and asymptotic `3:2` witness: $\theta(t) = \frac{3}{2} t$ at $\tau = 2\pi$.
-/
theorem isSpinOrbitResonance_three_two_witness :
    let θ : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t
    IsPeriodicSpinOrbitResonance (2 * Real.pi) θ 3 2 ∧
      IsSpinOrbitResonance (2 * Real.pi) θ 3 2 := by
  intro θ
  have hper : IsPeriodicSpinOrbitResonance (2 * Real.pi) θ 3 2 :=
    ⟨by decide, by decide, fun t ↦ by dsimp [θ]; norm_num; ring⟩
  refine ⟨hper, hper.isSpinOrbitResonance (continuous_const.mul continuous_id) ?_⟩
  norm_num; exact Real.pi_pos

/-- Positive librational `3:2` witness: $\theta(t) = \frac{3}{2} t + \frac{1}{4}\cos t$. -/
theorem isSpinOrbitResonance_three_two_libration_witness :
    IsSpinOrbitResonance (2 * Real.pi) (fun t ↦ (3 / 2 : ℝ) * t + Real.cos t / 4) 3 2 := by
  refine isSpinOrbitResonance_of_bdd_resonantAngle (by decide) (by decide) ⟨1 / 2, fun t ↦ ?_⟩
  have hdiff : 2 * ((3 / 2 : ℝ) * t + Real.cos t / 4) - 2 * ((3 : ℤ) / (2 : ℤ) : ℝ) * t =
      Real.cos t / 2 := by norm_num; ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_cos_le_one t]

/-- Negative resonance witnesses for `1:1`, `3:2`, and zero spin. -/
theorem not_isSpinOrbitResonance_cross_witnesses :
    ¬ IsSpinOrbitResonance (2 * Real.pi) id 3 2 ∧
      ¬ IsSpinOrbitResonance (2 * Real.pi) (fun t ↦ (3 / 2 : ℝ) * t) 1 1 ∧
      ¬ IsSpinOrbitResonance (2 * Real.pi) (fun _ ↦ 0) 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h32
    have hrat := ratio_eq_of_isSpinOrbitResonance isSpinOrbitResonance_one_one_witness.2 h32
    norm_num at hrat
  · intro h11
    have hrat := ratio_eq_of_isSpinOrbitResonance isSpinOrbitResonance_three_two_witness.2 h11
    norm_num at hrat
  · intro h0
    have hlim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (nhds (((1 : ℤ) / (1 : ℤ) : ℝ) *
        (2 * Real.pi / (2 * Real.pi)))) := by simpa using h0.2.2.2
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [div_self Real.two_pi_pos.ne'] at heq
    norm_num at heq

/-- Positive and negative `(1:1, 1:1)`, `(3:2, 3:2)`, and `(1:1, 3:2)` spin-spin resonance
witnesses. -/
theorem isSpinSpinResonance_witnesses :
    IsSpinSpinResonance (2 * Real.pi) id id 1 1 1 1 ∧
      IsSpinSpinResonance (2 * Real.pi) (fun t ↦ (3 / 2 : ℝ) * t) (fun t ↦ (3 / 2 : ℝ) * t)
        3 2 3 2 ∧
      IsSpinSpinResonance (2 * Real.pi) id (fun t ↦ (3 / 2 : ℝ) * t) 1 1 3 2 ∧
      ¬ IsSpinSpinResonance (2 * Real.pi) id id 1 1 3 2 ∧
      ¬ IsSpinSpinResonance (2 * Real.pi) id (fun t ↦ (3 / 2 : ℝ) * t) 3 2 3 2 := by
  have h11 := isSpinOrbitResonance_one_one_witness.2
  have h32 := isSpinOrbitResonance_three_two_witness.2
  have hn32 := not_isSpinOrbitResonance_cross_witnesses.1
  exact ⟨⟨h11, h11⟩, ⟨h32, h32⟩, ⟨h11, h32⟩, fun h ↦ hn32 h.2, fun h ↦ hn32 h.1⟩

end Papers.arxiv_2510_21953
