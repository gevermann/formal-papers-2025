module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Andre, Venky P. Krishnan, Clifford
   Nolan, "Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear
   Trajectories", arXiv:2503.11323, https://arxiv.org/abs/2503.11323v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_11323.CanonicalRelation

/-!
# Non-Perpendicular Two-Line SAR Trajectories and Prolate Spheroidal System

Formalizes Section 4 (non-perpendicular linear trajectories, midpoint vs. center-formula
discrepancy, planar rigid coordinate alignment, and prolate spheroidal $3 \times 3$ homogeneous
system reduction) of Daniel Andre, Venkateswaran P. Krishnan, and Clifford Nolan, *Artefact Analysis
of Multistatic Three-Dimensional SAR Imaging with Two Linear Trajectories* (`arXiv:2503.11323v1`,
`JMIV.tex`):

1. **Non-perpendicular kinematic equations, focal midpoint, and center-formula discrepancy**:
   `NonPerpKinematicEqs` (`\label{Eq2.1}`–`\label{Eq2.3}`), `nonPerpKinematicEqs_zero_zero_iff`,
   midpoint `(s * δ + r, s, 0)` (`nonPerp_midpoint_foci`,
   `nonPerpEllipsoid_centralSymm_iff_eq_midpoint`), and counterexample
   `nonPerpEllipsoid_cos_center_counterexample` to `(s cos β + r, s, 0)` on `JMIV.tex:760`.
2. **Planar rigid coordinate alignment**: `nonPerpHalfFocalDist`, `nonPerpCoordChange`, focus
   alignment onto $(\pm D, 0, 0)$, and `NonPerpTransformedEqs` (`\label{Eq2.9}`–`\label{Eq2.11}`).
3. **Prolate spheroidal reduction and $3 \times 3$ homogeneous system**: `nonPerpDiffA`,
   `nonPerpDiffB`, `nonPerpDiffC`, $\rho = \rho'$, equations
   `\label{Eq2.23}` and `\label{Eq2.28}`, and `nonPerpSystemMatrix_mulVec_eq_zero`.

Determinant bounds, $\rho \ge \ln(5 + 8|\delta|)$ mirror-uniqueness, fast-time gating, and ROI
aperture design are proved in `Papers.arxiv_2503_11323.TimeGating`.

## Main declarations

* `Papers.arxiv_2503_11323.NonPerpKinematicEqs`,
  `Papers.arxiv_2503_11323.nonPerpKinematicEqs_iff_kinematicEquations`,
  `Papers.arxiv_2503_11323.nonPerpKinematicEqs_zero_zero_iff`,
  `Papers.arxiv_2503_11323.nonPerpEllipsoid_centralSymm_iff_eq_midpoint`,
  `Papers.arxiv_2503_11323.nonPerpEllipsoid_cos_center_counterexample`.
* `Papers.arxiv_2503_11323.nonPerpHalfFocalDist`, `Papers.arxiv_2503_11323.nonPerpCoordChange`,
  `Papers.arxiv_2503_11323.NonPerpTransformedEqs`,
  `Papers.arxiv_2503_11323.nonPerpKinematicEqs_iff_transformed`.
* `Papers.arxiv_2503_11323.nonPerpDiffA`, `Papers.arxiv_2503_11323.nonPerpDiffB`,
  `Papers.arxiv_2503_11323.nonPerpDiffC`, `Papers.arxiv_2503_11323.nonPerp_eq_2_23`,
  `Papers.arxiv_2503_11323.nonPerp_eq_2_28`, `Papers.arxiv_2503_11323.nonPerpSystemMatrix`,
  `Papers.arxiv_2503_11323.nonPerpSystemMatrix_mulVec_eq_zero`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`): §4 (lines 731, 747–926),
  `\label{Eq2.1}`–`\label{Eq2.4}`, `\label{Eq2.9}`–`\label{Eq2.12}`, `\label{Eq2.28}`.

## Formalization Notes

* `JMIV.tex` §4, line 760 (`arXiv:2503.11323v1`): writes $(s \cos \beta + r, s, 0)$ for the center
  of ellipsoid `\label{Eq2.4}` with foci $(2 s \cot \beta, 2 s, 0)$ and $(2 r, 0, 0)$; the true
  midpoint used in lines 767–768 is $(s \cot \beta + r, s, 0)$
  (`nonPerpEllipsoid_centralSymm_iff_eq_midpoint`, `nonPerpEllipsoid_cos_center_counterexample`).
-/

public section

namespace Papers.arxiv_2503_11323

open EuclideanGeometry Matrix Set

/-! ### 1. Non-perpendicular kinematic equations, ellipsoid midpoint, and center counterexample -/

/-- At $\beta = \pi / 2$, $\cot \beta = 0$ recovers `perpTxTrajectory` (`JMIV.tex` §4, line 731). -/
theorem nonPerp_txTrajectory_pi_div_two (s : ℝ) :
    txTrajectory (Real.cot (Real.pi / 2)) s = perpTxTrajectory s := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, txTrajectory_zero_slope]

/-- Explicit square-root coordinate form of the Section 4 kinematic and slow-time Doppler equations
(`JMIV.tex` eqs. `\label{Eq2.1}`–`\label{Eq2.3}`) with slope parameter $\delta = \cot \beta$. -/
structure NonPerpKinematicEqs (δ r s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $x$ avoids $\gamma_1(s) = (2 s \delta, 2 s, 0)$. -/
  x_ne_tx : x ≠ txTrajectory δ s
  /-- $x$ avoids $\gamma_2(r) = (2 r, 0, 0)$. -/
  x_ne_rx : x ≠ rxTrajectory r
  /-- $y$ avoids $\gamma_1(s) = (2 s \delta, 2 s, 0)$. -/
  y_ne_tx : y ≠ txTrajectory δ s
  /-- $y$ avoids $\gamma_2(r) = (2 r, 0, 0)$. -/
  y_ne_rx : y ≠ rxTrajectory r
  /-- Equal bistatic range sum. -/
  range_eq :
    √((x 0 - 2 * s * δ) ^ 2 + (x 1 - 2 * s) ^ 2 + x 2 ^ 2) +
        √((x 0 - 2 * r) ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
      √((y 0 - 2 * s * δ) ^ 2 + (y 1 - 2 * s) ^ 2 + y 2 ^ 2) +
        √((y 0 - 2 * r) ^ 2 + y 1 ^ 2 + y 2 ^ 2)
  /-- Equal transmitter slow-time Doppler ratio. -/
  tx_doppler_eq :
    (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) /
        √((x 0 - 2 * s * δ) ^ 2 + (x 1 - 2 * s) ^ 2 + x 2 ^ 2) =
      (δ * (y 0 - 2 * s * δ) + (y 1 - 2 * s)) /
        √((y 0 - 2 * s * δ) ^ 2 + (y 1 - 2 * s) ^ 2 + y 2 ^ 2)
  /-- Equal receiver slow-time Doppler ratio. -/
  rx_doppler_eq :
    (x 0 - 2 * r) / √((x 0 - 2 * r) ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
      (y 0 - 2 * r) / √((y 0 - 2 * r) ^ 2 + y 1 ^ 2 + y 2 ^ 2)

private lemma dist_txTrajectory_eq_sqrt (δ s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    dist z (txTrajectory δ s) = √((z 0 - 2 * s * δ) ^ 2 + (z 1 - 2 * s) ^ 2 + z 2 ^ 2) := by
  rw [dist_eq_sqrt_three]
  simp only [txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two, sub_zero]

private lemma dist_rxTrajectory_eq_sqrt (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    dist z (rxTrajectory r) = √((z 0 - 2 * r) ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  rw [dist_eq_sqrt_three]
  simp only [rxTrajectory_apply_zero, rxTrajectory_apply_one, rxTrajectory_apply_two, sub_zero]

/-- `NonPerpKinematicEqs` is equivalent to `KinematicEquations` (`\label{Eq2.1}`–`\label{Eq2.3}`).
-/
theorem nonPerpKinematicEqs_iff_kinematicEquations {δ r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    NonPerpKinematicEqs δ r s x y ↔ KinematicEquations δ r s x y := by
  rw [kinematicEquations_iff]
  simp only [bistaticRange_def, dist_txTrajectory_eq_sqrt, dist_rxTrajectory_eq_sqrt]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Reflexive solution $x = y$ of `NonPerpKinematicEqs`. -/
theorem NonPerpKinematicEqs.refl {δ r s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (htx : x ≠ txTrajectory δ s) (hrx : x ≠ rxTrajectory r) : NonPerpKinematicEqs δ r s x x :=
  nonPerpKinematicEqs_iff_kinematicEquations.mpr (KinematicEquations.refl htx hrx)

/-- Horizontal-mirror solution $x = R_0(y)$ of `NonPerpKinematicEqs`. -/
theorem NonPerpKinematicEqs.reflectZ_left {δ r s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (htx : y ≠ txTrajectory δ s) (hrx : y ≠ rxTrajectory r) :
    NonPerpKinematicEqs δ r s (reflectZ y) y :=
  nonPerpKinematicEqs_iff_kinematicEquations.mpr (KinematicEquations.reflectZ_left htx hrx)

/-- Co-located origin focus characterization (`r = 0`, `s = 0`): for all $\delta \in \mathbb{R}$,
`NonPerpKinematicEqs δ 0 0 x y` holds iff $x \ne 0$, $y \ne 0$, and $x = y$ or $x = R_0(y)$. -/
theorem nonPerpKinematicEqs_zero_zero_iff {δ : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    NonPerpKinematicEqs δ 0 0 x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ (x = y ∨ x = reflectZ y) := by
  have htx0 : txTrajectory δ 0 = 0 := by rw [txTrajectory_def]; simp
  have hrx0 : rxTrajectory 0 = 0 := by rw [rxTrajectory_def]; simp
  rw [nonPerpKinematicEqs_iff_kinematicEquations, kinematicEquations_iff]
  refine ⟨fun ⟨hx_tx, _, hy_tx, _, hrng, htx_d, hrx_d⟩ ↦ ?_, fun ⟨hx0, hy0, hxy⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := by rwa [htx0] at hx_tx
    have hy0 : y ≠ 0 := by rwa [htx0] at hy_tx
    rw [bistaticRange_def, bistaticRange_def, htx0, hrx0, dist_zero_right, dist_zero_right] at hrng
    simp only [htx0, hrx0, dist_zero_right, mul_zero, zero_mul, sub_zero] at htx_d hrx_d
    have hnorm : ‖x‖ = ‖y‖ := by linarith
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hc0 : x 0 = y 0 := (div_left_inj₀ hnx).mp (by rw [← hnorm] at hrx_d; exact hrx_d)
    have hc1 : x 1 = y 1 := by rw [← hnorm, hc0] at htx_d; linarith [(div_left_inj₀ hnx).mp htx_d]
    have hsq : x 2 ^ 2 = y 2 ^ 2 := by
      have hnsq := congrArg (· ^ 2) hnorm
      rw [norm_sq_eq_three, norm_sq_eq_three, hc0, hc1] at hnsq; linarith
    exact ⟨hx0, hy0, (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp
      (fun hc2 ↦ ext_iff_three.mpr ⟨hc0, hc1, hc2⟩)
      (fun hc2 ↦ ext_iff_three.mpr ⟨hc0, hc1, by simpa using hc2⟩)⟩
  · rcases hxy with rfl | rfl
    · exact kinematicEquations_iff.mp (KinematicEquations.refl (by rwa [htx0]) (by rwa [hrx0]))
    · exact kinematicEquations_iff.mp
        (KinematicEquations.reflectZ_left (by rwa [htx0]) (by rwa [hrx0]))

/-- Midpoint of $\gamma_1(s) = (2 s \delta, 2 s, 0)$ and $\gamma_2(r) = (2 r, 0, 0)$. -/
theorem nonPerp_midpoint_foci (δ r s : ℝ) :
    midpoint ℝ (txTrajectory δ s) (rxTrajectory r) = euclid3 (s * δ + r) s 0 := by
  rw [midpoint_eq_smul_add, txTrajectory_def, rxTrajectory_def, ext_iff_three]
  simp only [PiLp.smul_apply, PiLp.add_apply, euclid3_apply_zero, euclid3_apply_one,
    euclid3_apply_two, invOf_eq_inv, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩

/-- A non-degenerate Section 4 bistatic ellipsoid (`\label{Eq2.4}`,
`dist (txTrajectory (Real.cot β) s) (rxTrajectory r) < t`) is centrally symmetric about $m$ iff
$m = (s \cot \beta + r, s, 0)$. -/
theorem nonPerpEllipsoid_centralSymm_iff_eq_midpoint {β r s t : ℝ} {m : EuclideanSpace ℝ (Fin 3)}
    (hL : dist (txTrajectory (Real.cot β) s) (rxTrajectory r) < t) :
    (∀ x ∈ focalEllipsoid3D (txTrajectory (Real.cot β) s) (rxTrajectory r) t,
        (2 : ℝ) • m - x ∈ focalEllipsoid3D (txTrajectory (Real.cot β) s) (rxTrajectory r) t) ↔
      m = euclid3 (s * Real.cot β + r) s 0 := by
  rw [centralSymm_focalEllipsoid3D_iff_eq_midpoint hL, nonPerp_midpoint_foci]

/-- Counterexample to the `(s cos β + r, s, 0)` center expression in `JMIV.tex` §4, line 760: at
$\beta = \pi / 4$ ($\cot \beta = 1 > 0$), $s = 1$, $r = 0$, $t = 4$, and $x = (2, 0, 0)$, the
ellipsoid `\label{Eq2.4}` is non-degenerate and contains $x$, whereas $(2 : \mathbb{R}) \bullet
(1 \cdot \cos(\pi / 4) + 0, 1, 0) - x$ fails to lie on the ellipsoid. -/
theorem nonPerpEllipsoid_cos_center_counterexample :
    let β := Real.pi / 4
    let x := euclid3 2 0 0
    let mCos := euclid3 (1 * Real.cos β + 0) 1 0
    0 < Real.cot β ∧ dist (txTrajectory (Real.cot β) 1) (rxTrajectory 0) < 4 ∧
      x ∈ focalEllipsoid3D (txTrajectory (Real.cot β) 1) (rxTrajectory 0) 4 ∧
      (2 : ℝ) • mCos - x ∉ focalEllipsoid3D (txTrajectory (Real.cot β) 1) (rxTrajectory 0) 4 := by
  dsimp only
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hsqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : √2 < 2 := by nlinarith [hsqrt2_sq, Real.sqrt_nonneg 2]
  have hsqrt4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [hcot, dist_rxTrajectory_eq_sqrt, show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    simp only [txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [mem_focalEllipsoid3D_iff, hcot, dist_txTrajectory_eq_sqrt, dist_rxTrajectory_eq_sqrt]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]; norm_num [hsqrt4]
  · rw [mem_focalEllipsoid3D_iff, hcot, dist_txTrajectory_eq_sqrt, dist_rxTrajectory_eq_sqrt]
    simp only [PiLp.sub_apply, PiLp.smul_apply, euclid3_apply_zero, euclid3_apply_one,
      euclid3_apply_two, Real.cos_pi_div_four, smul_eq_mul]
    have hd1 : √((2 * (1 * (√2 / 2) + 0) - 2 - 2 * 1 * 1) ^ 2 + (2 * 1 - 0 - 2 * 1) ^ 2 +
        (2 * 0 - 0) ^ 2) = 4 - √2 := by
      rw [show (2 * (1 * (√2 / 2) + 0) - 2 - 2 * 1 * 1) ^ 2 + (2 * 1 - 0 - 2 * 1) ^ 2 +
        (2 * 0 - 0) ^ 2 = (4 - √2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have hd2 : √2 < √((2 * (1 * (√2 / 2) + 0) - 2 - 2 * 0) ^ 2 + (2 * 1 - 0) ^ 2 +
        (2 * 0 - 0) ^ 2) := by
      rw [show (2 * (1 * (√2 / 2) + 0) - 2 - 2 * 0) ^ 2 + (2 * 1 - 0) ^ 2 + (2 * 0 - 0) ^ 2 =
        10 - 4 * √2 by linear_combination hsqrt2_sq]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith

/-! ### 2. Planar rigid coordinate change and focus alignment (`\label{Eq2.9}`–`\label{Eq2.11}`) -/

/-- Half-interfocal distance $D = \sqrt{s^2 + (\delta s - r)^2}$ (`JMIV.tex` §4, line 777). -/
noncomputable def nonPerpHalfFocalDist (δ r s : ℝ) : ℝ := √(s ^ 2 + (δ * s - r) ^ 2)

theorem nonPerpHalfFocalDist_def (δ r s : ℝ) :
    nonPerpHalfFocalDist δ r s = √(s ^ 2 + (δ * s - r) ^ 2) := by rfl

/-- `nonPerpHalfFocalDist` is nonnegative. -/
theorem nonPerpHalfFocalDist_nonneg (δ r s : ℝ) : 0 ≤ nonPerpHalfFocalDist δ r s :=
  Real.sqrt_nonneg _

/-- `nonPerpHalfFocalDist δ r s` is strictly positive iff $(r, s) \ne (0, 0)$. -/
theorem nonPerpHalfFocalDist_pos_iff {δ r s : ℝ} :
    0 < nonPerpHalfFocalDist δ r s ↔ r ≠ 0 ∨ s ≠ 0 := by
  rw [nonPerpHalfFocalDist_def, Real.sqrt_pos]
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_contra! h; rcases h with ⟨rfl, rfl⟩; norm_num at hpos
  · rintro (hr | hs)
    · by_cases hs0 : s = 0
      · subst hs0; simpa only [sq, mul_zero, zero_add, zero_sub, neg_mul_neg] using
          mul_self_pos.mpr hr
      · positivity
    · positivity

/-- Interfocal distance identity `dist (txTrajectory δ s) (rxTrajectory r) = 2 * D`. -/
theorem nonPerp_dist_foci (δ r s : ℝ) :
    dist (txTrajectory δ s) (rxTrajectory r) = 2 * nonPerpHalfFocalDist δ r s := by
  rw [dist_rxTrajectory_eq_sqrt, nonPerpHalfFocalDist_def,
    show 2 * √(s ^ 2 + (δ * s - r) ^ 2) = √(4 * (s ^ 2 + (δ * s - r) ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
  simp only [txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two]; congr 1; ring

/-- Horizontal planar rigid coordinate change centering $(r + s \delta, s, 0)$ at the origin and
rotating by angle $\alpha$ (`JMIV.tex` §4, lines 767–769). -/
noncomputable def nonPerpCoordChange (δ r s α : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  horizontalRigidEquiv (r + s * δ) s α

theorem nonPerpCoordChange_def (δ r s α : ℝ) :
    nonPerpCoordChange δ r s α = horizontalRigidEquiv (r + s * δ) s α := by rfl

@[simp, grind =]
theorem nonPerpCoordChange_reflectZ (δ r s α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nonPerpCoordChange δ r s α (reflectZ x) = reflectZ (nonPerpCoordChange δ r s α x) :=
  horizontalRigidEquiv_reflectZ (r + s * δ) s α x

/-- For $r - s \delta = D \cos \alpha$ and $s = D \sin \alpha$, `nonPerpCoordChange` maps
$\gamma_2(r) = (2 r, 0, 0)$ to $(D, 0, 0)$. -/
theorem nonPerpCoordChange_rxTrajectory {D δ r s α : ℝ}
    (hu₁ : r - s * δ = D * Real.cos α) (hu₂ : s = D * Real.sin α) :
    nonPerpCoordChange δ r s α (rxTrajectory r) = euclid3 D 0 0 := by
  have hrx : rxTrajectory r = euclid3 ((r + s * δ) + (r - s * δ)) (s - s) 0 := by
    rw [ext_iff_three]
    simp only [rxTrajectory_apply_zero, rxTrajectory_apply_one, rxTrajectory_apply_two,
      euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]
    exact ⟨by ring, by ring, trivial⟩
  rw [nonPerpCoordChange_def, hrx]; exact horizontalRigidEquiv_posFocus hu₁ hu₂

/-- For $r - s \delta = D \cos \alpha$ and $s = D \sin \alpha$, `nonPerpCoordChange` maps
$\gamma_1(s) = (2 s \delta, 2 s, 0)$ to $(-D, 0, 0)$. -/
theorem nonPerpCoordChange_txTrajectory {D δ r s α : ℝ}
    (hu₁ : r - s * δ = D * Real.cos α) (hu₂ : s = D * Real.sin α) :
    nonPerpCoordChange δ r s α (txTrajectory δ s) = euclid3 (-D) 0 0 := by
  have htx : txTrajectory δ s = euclid3 ((r + s * δ) - (r - s * δ)) (s + s) 0 := by
    rw [ext_iff_three]
    simp only [txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two,
      euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]
    exact ⟨by ring, by ring, trivial⟩
  rw [nonPerpCoordChange_def, htx]; exact horizontalRigidEquiv_negFocus hu₁ hu₂

/-- Polar alignment angle $\alpha$ satisfying $r - s \delta = D \cos \alpha$ and $s = D \sin \alpha$
for $D = \text{nonPerpHalfFocalDist}\;\delta r s$ and all $\delta, r, s \in \mathbb{R}$. -/
theorem nonPerp_exists_polar_angle (δ r s : ℝ) :
    ∃ α : ℝ, r - s * δ = nonPerpHalfFocalDist δ r s * Real.cos α ∧
      s = nonPerpHalfFocalDist δ r s * Real.sin α := by
  have hD_eq : √((r - s * δ) ^ 2 + s ^ 2) = nonPerpHalfFocalDist δ r s := by
    rw [nonPerpHalfFocalDist_def]; congr 1; ring
  by_cases hrs : r = 0 ∧ s = 0
  · rcases hrs with ⟨rfl, rfl⟩
    exact ⟨0, by simp [nonPerpHalfFocalDist_def], by simp [nonPerpHalfFocalDist_def]⟩
  · obtain ⟨α, h1, h2⟩ := exists_cos_sin_of_hypot_pos
      (by rw [hD_eq, nonPerpHalfFocalDist_pos_iff]; tauto : 0 < √((r - s * δ) ^ 2 + s ^ 2))
    exact ⟨α, hD_eq ▸ h1, hD_eq ▸ h2⟩

/-- Transformed non-perpendicular kinematic equations in $(\tilde{x}, \tilde{y})$-coordinates with
foci at $(\pm D, 0, 0)$ (`JMIV.tex` eqs. `\label{Eq2.9}`–`\label{Eq2.11}`). -/
structure NonPerpTransformedEqs (D δ α : ℝ) (xTilde yTilde : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $\tilde{x}$ avoids $(-D, 0, 0)$. -/
  x_ne_negFocus : xTilde ≠ euclid3 (-D) 0 0
  /-- $\tilde{x}$ avoids $(D, 0, 0)$. -/
  x_ne_posFocus : xTilde ≠ euclid3 D 0 0
  /-- $\tilde{y}$ avoids $(-D, 0, 0)$. -/
  y_ne_negFocus : yTilde ≠ euclid3 (-D) 0 0
  /-- $\tilde{y}$ avoids $(D, 0, 0)$. -/
  y_ne_posFocus : yTilde ≠ euclid3 D 0 0
  /-- Transformed equal-range equation. -/
  range_eq : dist xTilde (euclid3 (-D) 0 0) + dist xTilde (euclid3 D 0 0) =
    dist yTilde (euclid3 (-D) 0 0) + dist yTilde (euclid3 D 0 0)
  /-- Transformed transmitter Doppler equation. -/
  tx_doppler_eq :
    (δ * (Real.cos α * xTilde 0 + Real.sin α * xTilde 1 + D * Real.cos α) +
        (-Real.sin α * xTilde 0 + Real.cos α * xTilde 1 - D * Real.sin α)) /
        dist xTilde (euclid3 (-D) 0 0) =
      (δ * (Real.cos α * yTilde 0 + Real.sin α * yTilde 1 + D * Real.cos α) +
        (-Real.sin α * yTilde 0 + Real.cos α * yTilde 1 - D * Real.sin α)) /
        dist yTilde (euclid3 (-D) 0 0)
  /-- Transformed receiver Doppler equation. -/
  rx_doppler_eq :
    (Real.cos α * xTilde 0 + Real.sin α * xTilde 1 - D * Real.cos α) / dist xTilde (euclid3 D 0 0) =
      (Real.cos α * yTilde 0 + Real.sin α * yTilde 1 - D * Real.cos α) /
        dist yTilde (euclid3 D 0 0)

/-- Equivalence between `NonPerpKinematicEqs` and `NonPerpTransformedEqs` under `nonPerpCoordChange`
(`JMIV.tex` eqs. `\label{Eq2.9}`–`\label{Eq2.11}`). -/
theorem nonPerpKinematicEqs_iff_transformed {D δ r s α : ℝ}
    (hu₁ : r - s * δ = D * Real.cos α) (hu₂ : s = D * Real.sin α)
    {x y : EuclideanSpace ℝ (Fin 3)} :
    NonPerpKinematicEqs δ r s x y ↔
      NonPerpTransformedEqs D δ α (nonPerpCoordChange δ r s α x)
        (nonPerpCoordChange δ r s α y) := by
  set e := nonPerpCoordChange δ r s α
  have htx_f : e (txTrajectory δ s) = euclid3 (-D) 0 0 := nonPerpCoordChange_txTrajectory hu₁ hu₂
  have hrx_f : e (rxTrajectory r) = euclid3 D 0 0 := nonPerpCoordChange_rxTrajectory hu₁ hu₂
  have hd_tx : ∀ z, dist z (txTrajectory δ s) = dist (e z) (euclid3 (-D) 0 0) := fun z ↦ by
    rw [← htx_f, e.dist_eq]
  have hd_rx : ∀ z, dist z (rxTrajectory r) = dist (e z) (euclid3 D 0 0) := fun z ↦ by
    rw [← hrx_f, e.dist_eq]
  have hne_tx : ∀ z, z ≠ txTrajectory δ s ↔ e z ≠ euclid3 (-D) 0 0 := fun z ↦ by
    rw [← htx_f, ne_eq, ne_eq, e.injective.eq_iff]
  have hne_rx : ∀ z, z ≠ rxTrajectory r ↔ e z ≠ euclid3 D 0 0 := fun z ↦ by
    rw [← hrx_f, ne_eq, ne_eq, e.injective.eq_iff]
  have hz0 : ∀ z, z 0 = (r + s * δ) + Real.cos α * (e z) 0 + Real.sin α * (e z) 1 := fun z ↦ by
    simpa only [e, nonPerpCoordChange_def, horizontalRigidEquiv_symm_apply_zero] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (e.symm_apply_apply z).symm
  have hz1 : ∀ z, z 1 = s - Real.sin α * (e z) 0 + Real.cos α * (e z) 1 := fun z ↦ by
    simpa only [e, nonPerpCoordChange_def, horizontalRigidEquiv_symm_apply_one] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (e.symm_apply_apply z).symm
  have hnum_tx : ∀ z, δ * (z 0 - 2 * s * δ) + (z 1 - 2 * s) =
      δ * (Real.cos α * (e z) 0 + Real.sin α * (e z) 1 + D * Real.cos α) +
        (-Real.sin α * (e z) 0 + Real.cos α * (e z) 1 - D * Real.sin α) := fun z ↦ by
    rw [hz0 z, hz1 z]; linear_combination δ * hu₁ - hu₂
  have hnum_rx : ∀ z, z 0 - 2 * r =
      Real.cos α * (e z) 0 + Real.sin α * (e z) 1 - D * Real.cos α := fun z ↦ by
    rw [hz0 z]; linear_combination -hu₁
  rw [nonPerpKinematicEqs_iff_kinematicEquations, kinematicEquations_iff]
  exact ⟨fun ⟨hx1, hx2, hy1, hy2, hrng, htx_d, hrx_d⟩ ↦
      ⟨(hne_tx x).mp hx1, (hne_rx x).mp hx2, (hne_tx y).mp hy1, (hne_rx y).mp hy2,
        by simpa only [bistaticRange_def, hd_tx, hd_rx] using hrng,
        by simpa only [hnum_tx, hd_tx] using htx_d, by simpa only [hnum_rx, hd_rx] using hrx_d⟩,
    fun ⟨hx1, hx2, hy1, hy2, hrng, htx_d, hrx_d⟩ ↦
      ⟨(hne_tx x).mpr hx1, (hne_rx x).mpr hx2, (hne_tx y).mpr hy1, (hne_rx y).mpr hy2,
        by simpa only [bistaticRange_def, hd_tx, hd_rx] using hrng,
        by simpa only [hnum_tx, hd_tx] using htx_d, by simpa only [hnum_rx, hd_rx] using hrx_d⟩⟩

/-! ### 3. Prolate spheroidal reduction and $3 \times 3$ homogeneous linear system -/

/-- Prolate angular difference $A = \cos \phi - \cos \phi'$ (`JMIV.tex` eq. `\label{Eq4.18}`). -/
noncomputable def nonPerpDiffA (φ φ' : ℝ) : ℝ := Real.cos φ - Real.cos φ'

/-- Prolate angular difference $B = \sin \phi \cos \theta - \sin \phi' \cos \theta'$ (`JMIV.tex` eq.
`\label{Eq4.18}`). -/
noncomputable def nonPerpDiffB (φ θ φ' θ' : ℝ) : ℝ :=
  Real.sin φ * Real.cos θ - Real.sin φ' * Real.cos θ'

/-- Prolate angular cross-term $C = \sin \phi' \cos \theta' \cos \phi - \sin \phi \cos \phi' \cos
\theta$ (`JMIV.tex` eq. `\label{Eq4.18}`). -/
noncomputable def nonPerpDiffC (φ θ φ' θ' : ℝ) : ℝ :=
  Real.sin φ' * Real.cos θ' * Real.cos φ - Real.sin φ * Real.cos φ' * Real.cos θ

theorem nonPerpDiffA_def (φ φ' : ℝ) : nonPerpDiffA φ φ' = Real.cos φ - Real.cos φ' := by rfl

theorem nonPerpDiffB_def (φ θ φ' θ' : ℝ) :
    nonPerpDiffB φ θ φ' θ' = Real.sin φ * Real.cos θ - Real.sin φ' * Real.cos θ' := by rfl

theorem nonPerpDiffC_def (φ θ φ' θ' : ℝ) :
    nonPerpDiffC φ θ φ' θ' =
      Real.sin φ' * Real.cos θ' * Real.cos φ - Real.sin φ * Real.cos φ' * Real.cos θ := by rfl

/-- Linear relation $C = \sin \phi' \cos \theta' A - B \cos \phi'$. -/
theorem nonPerpDiffC_eq (φ θ φ' θ' : ℝ) :
    nonPerpDiffC φ θ φ' θ' =
      Real.sin φ' * Real.cos θ' * nonPerpDiffA φ φ' - nonPerpDiffB φ θ φ' θ' * Real.cos φ' := by
  rw [nonPerpDiffA_def, nonPerpDiffB_def, nonPerpDiffC_def]; ring

/-- Equal-range reduction in prolate spheroidal coordinates (`JMIV.tex` §4, lines 805–813):
`NonPerpTransformedEqs` implies $\rho = \rho'$ whenever $D > 0$, $\rho > 0$, and $\rho' > 0$. -/
theorem nonPerp_rho_eq_of_transformed {D δ α ρ φ θ ρ' φ' θ' : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) : ρ = ρ' := by
  have hr := htrans.range_eq
  rw [dist_sum_prolateSpheroidal hD.le hρ.le, dist_sum_prolateSpheroidal hD.le hρ'.le] at hr
  exact Real.cosh_injOn hρ.le hρ'.le (mul_left_cancel₀ (by positivity : 2 * D ≠ 0) hr)

/-- Cross-multiplied transmitter Doppler equation in prolate coordinates. -/
theorem nonPerp_eq_2_23 {D δ α ρ φ θ ρ' φ' θ' : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) :
    nonPerpDiffA φ φ' * Real.sinh ρ * (δ * Real.cos α - Real.sin α) +
      nonPerpDiffB φ θ φ' θ' * Real.cosh ρ * (Real.cos α + δ * Real.sin α) -
      nonPerpDiffC φ θ φ' θ' * (Real.cos α + δ * Real.sin α) = 0 := by
  obtain rfl := nonPerp_rho_eq_of_transformed hD hρ hρ' htrans
  have hcosh_gt : 1 < Real.cosh ρ := Real.one_lt_cosh.mpr hρ.ne'
  have hd1 : 0 < D * (Real.cosh ρ + Real.cos φ) := mul_pos hD (by linarith [Real.neg_one_le_cos φ])
  have hd2 : 0 < D * (Real.cosh ρ + Real.cos φ') :=
    mul_pos hD (by linarith [Real.neg_one_le_cos φ'])
  have htx := htrans.tx_doppler_eq
  rw [dist_prolateSpheroidal_negFocus hD.le hρ.le, dist_prolateSpheroidal_negFocus hD.le hρ.le,
    prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one, prolateSpheroidal_apply_zero,
    prolateSpheroidal_apply_one, div_eq_div_iff hd1.ne' hd2.ne'] at htx
  apply mul_left_cancel₀ (mul_ne_zero (sq_pos_of_pos hD).ne' (Real.sinh_pos_iff.mpr hρ).ne')
  rw [mul_zero, nonPerpDiffA_def, nonPerpDiffB_def, nonPerpDiffC_def]
  linear_combination htx -
    D ^ 2 * (δ * Real.cos α - Real.sin α) * (Real.cos φ - Real.cos φ') * Real.cosh_sq_sub_sinh_sq ρ

/-- Cross-multiplied receiver Doppler equation in prolate coordinates. -/
theorem nonPerp_eq_2_28 {D δ α ρ φ θ ρ' φ' θ' : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) :
    nonPerpDiffA φ φ' * Real.sinh ρ * Real.cos α +
      Real.cosh ρ * Real.sin α * nonPerpDiffB φ θ φ' θ' +
      Real.sin α * nonPerpDiffC φ θ φ' θ' = 0 := by
  obtain rfl := nonPerp_rho_eq_of_transformed hD hρ hρ' htrans
  have hcosh_gt : 1 < Real.cosh ρ := Real.one_lt_cosh.mpr hρ.ne'
  have hd1 : 0 < D * (Real.cosh ρ - Real.cos φ) := mul_pos hD (by linarith [Real.cos_le_one φ])
  have hd2 : 0 < D * (Real.cosh ρ - Real.cos φ') := mul_pos hD (by linarith [Real.cos_le_one φ'])
  have hrx := htrans.rx_doppler_eq
  rw [dist_prolateSpheroidal_posFocus hD.le hρ.le, dist_prolateSpheroidal_posFocus hD.le hρ.le,
    prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one, prolateSpheroidal_apply_zero,
    prolateSpheroidal_apply_one, div_eq_div_iff hd1.ne' hd2.ne'] at hrx
  apply mul_left_cancel₀ (mul_ne_zero (sq_pos_of_pos hD).ne' (Real.sinh_pos_iff.mpr hρ).ne')
  rw [mul_zero, nonPerpDiffA_def, nonPerpDiffB_def, nonPerpDiffC_def]
  linear_combination hrx -
    D ^ 2 * Real.cos α * (Real.cos φ - Real.cos φ') * Real.cosh_sq_sub_sinh_sq ρ

/-- Coefficient matrix of the $3 \times 3$ homogeneous linear system in $(A, B, C)$ (`JMIV.tex` §4,
lines 919–925). -/
noncomputable def nonPerpSystemMatrix (δ α ρ φ' θ' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.sinh ρ * (δ * Real.cos α - Real.sin α)
    | 0, 1 => Real.cosh ρ * (Real.cos α + δ * Real.sin α) | 0, 2 => -(Real.cos α + δ * Real.sin α)
    | 1, 0 => Real.sinh ρ * Real.cos α | 1, 1 => Real.cosh ρ * Real.sin α | 1, 2 => Real.sin α
    | 2, 0 => Real.sin φ' * Real.cos θ' | 2, 1 => -Real.cos φ' | 2, 2 => -1

theorem nonPerpSystemMatrix_def (δ α ρ φ' θ' : ℝ) :
    nonPerpSystemMatrix δ α ρ φ' θ' = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.sinh ρ * (δ * Real.cos α - Real.sin α)
      | 0, 1 => Real.cosh ρ * (Real.cos α + δ * Real.sin α) | 0, 2 => -(Real.cos α + δ * Real.sin α)
      | 1, 0 => Real.sinh ρ * Real.cos α | 1, 1 => Real.cosh ρ * Real.sin α | 1, 2 => Real.sin α
      | 2, 0 => Real.sin φ' * Real.cos θ' | 2, 1 => -Real.cos φ' | 2, 2 => -1 := by rfl

/-- In prolate spheroidal coordinates, $(A, B, C)^T$ lies in the kernel of `nonPerpSystemMatrix`
(`JMIV.tex` §4, lines 918–926). -/
theorem nonPerpSystemMatrix_mulVec_eq_zero {D δ α ρ φ θ ρ' φ' θ' : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) :
    nonPerpSystemMatrix δ α ρ φ' θ' *ᵥ
      ![nonPerpDiffA φ φ', nonPerpDiffB φ θ φ' θ', nonPerpDiffC φ θ φ' θ'] = 0 := by
  have h0 := nonPerp_eq_2_23 hD hρ hρ' htrans
  have h1 := nonPerp_eq_2_28 hD hρ hρ' htrans
  have h2 := nonPerpDiffC_eq φ θ φ' θ'
  ext i; rw [nonPerpSystemMatrix_def]
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply] <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    change _ * nonPerpDiffA φ φ' + _ * nonPerpDiffB φ θ φ' θ' + _ * nonPerpDiffC φ θ φ' θ' = 0 <;>
    linarith

end Papers.arxiv_2503_11323
