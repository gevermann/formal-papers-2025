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
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Perpendicular Multistatic Trajectories, Prolate Spheroidal Reduction, and Bölker Injectivity

Formalizes Section 3 of Daniel Andre, Venkateswaran P. Krishnan, and Clifford Nolan, *Artefact
Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear Trajectories*
(`arXiv:2503.11323v1`, `JMIV.tex`, lines 384–627):

1. **Perpendicular kinematic surface equations**: coordinate square-root system `PerpKinematicEqs`,
   equivalence `perpKinematicEqs_iff_kinematicEquations_zero`, mirror invariance
   (`PerpKinematicEqs.refl`, `PerpKinematicEqs.reflectZ_left`), and origin case
   `perpKinematicEqs_zero_zero_iff`.
2. **Planar rigid coordinate change**: half-focal distance `perpHalfFocalDist`, isometric change of
   variables `perpCoordChange`, focus alignment (`perpCoordChange_rxTrajectory`,
   `perpCoordChange_perpTxTrajectory`), `PerpTransformedEqs`, and
   `perpKinematicEqs_iff_transformed`.
3. **Prolate spheroidal $3 \times 3$ reduction**: `perpDiffA`, `perpDiffB`, `perpDiffC`
   (`perpDiffC_eq`), `perp_rho_eq_of_transformed`, `perp_eq_3_21`, `perp_eq_3_22`,
   `perpSystemMatrix`, and `perpSystemMatrix_mulVec_eq_zero`.
4. **Determinant $\Delta$, $\rho > \ln 6$ gate, mirror-uniqueness, and $\pi_L$-injectivity**:
   `perpDetDelta`, `det_perpSystemMatrix_eq_neg_perpDetDelta`, `perpDetDelta_ge_exp_div`,
   `perp_exp_four_bound_pos`, `perpDetDelta_pos_of_log_six_lt`,
   `perpKinematicEqs_iff_eq_or_reflectZ`, `perpKinematicEqs_iff_eq_or_reflectZ_of_log_six_lt`,
   `perp_canonicalRelationOnROI_comp_iff`, `perp_projLeft_injective_on_lowerHalfSpace`, and
   `perp_canonicalRelationOnROI_comp_eq_diag`.
5. **Walkaway small-$\rho$ sharpness**: distinct lower-half-space artefact pair at `s = r > 0` and
   `ρ = log 2 < log 6` (`perp_walkaway_small_rho_artefact_exists`).

## Main declarations

* `Papers.arxiv_2503_11323.PerpKinematicEqs`,
  `Papers.arxiv_2503_11323.perpKinematicEqs_iff_kinematicEquations_zero`,
  `Papers.arxiv_2503_11323.perpKinematicEqs_zero_zero_iff`.
* `Papers.arxiv_2503_11323.perpHalfFocalDist`, `Papers.arxiv_2503_11323.perpCoordChange`,
  `Papers.arxiv_2503_11323.PerpTransformedEqs`,
  `Papers.arxiv_2503_11323.perpKinematicEqs_iff_transformed`.
* `Papers.arxiv_2503_11323.perpDiffA`, `Papers.arxiv_2503_11323.perpDiffB`,
  `Papers.arxiv_2503_11323.perpDiffC`, `Papers.arxiv_2503_11323.perp_rho_eq_of_transformed`,
  `Papers.arxiv_2503_11323.perp_eq_3_21`, `Papers.arxiv_2503_11323.perp_eq_3_22`,
  `Papers.arxiv_2503_11323.perpSystemMatrix`,
  `Papers.arxiv_2503_11323.perpSystemMatrix_mulVec_eq_zero`.
* `Papers.arxiv_2503_11323.perpDetDelta`,
  `Papers.arxiv_2503_11323.det_perpSystemMatrix_eq_neg_perpDetDelta`,
  `Papers.arxiv_2503_11323.perpDetDelta_ge_exp_div`,
  `Papers.arxiv_2503_11323.perp_exp_four_bound_pos`,
  `Papers.arxiv_2503_11323.perpDetDelta_pos_of_log_six_lt`,
  `Papers.arxiv_2503_11323.perpKinematicEqs_iff_eq_or_reflectZ`,
  `Papers.arxiv_2503_11323.perpKinematicEqs_iff_eq_or_reflectZ_of_log_six_lt`,
  `Papers.arxiv_2503_11323.perp_canonicalRelationOnROI_comp_iff`,
  `Papers.arxiv_2503_11323.perp_projLeft_injective_on_lowerHalfSpace`,
  `Papers.arxiv_2503_11323.perp_canonicalRelationOnROI_comp_eq_diag`,
  `Papers.arxiv_2503_11323.perp_walkaway_small_rho_artefact_exists`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`, §3, lines 384–627):
  - `\label{Eq1}`–`\label{Eq4}` (lines 391–404): `PerpKinematicEqs`,
    `perpKinematicEqs_iff_kinematicEquations_zero`, `PerpKinematicEqs.refl`,
    `PerpKinematicEqs.reflectZ_left`, `perpKinematicEqs_zero_zero_iff`.
  - `\label{Eq6}`, `\label{Eq16}` (lines 413–479):
    `perpHalfFocalDist`, `perpCoordChange`, `perpCoordChange_rxTrajectory`,
    `perpCoordChange_perpTxTrajectory`, `PerpTransformedEqs`, `perpKinematicEqs_iff_transformed`.
  - `\label{Eq20}`–`\label{Eq35}` (lines 498–601): `perpDiffA`, `perpDiffB`, `perpDiffC`,
    `perpDiffC_eq`, `perp_rho_eq_of_transformed`, `perp_eq_3_21`, `perp_eq_3_22`,
    `perpSystemMatrix`, `perpSystemMatrix_mulVec_eq_zero`.
  - Determinant $\Delta$, $\rho > \ln 6$ gate, mirror-uniqueness, and walkaway sharpness
    (lines 294, 602–627): `perpDetDelta`, `det_perpSystemMatrix_eq_neg_perpDetDelta`,
    `perpDetDelta_ge_exp_div`, `perp_exp_four_bound_pos`, `perpDetDelta_pos_of_log_six_lt`,
    `perpKinematicEqs_iff_eq_or_reflectZ`, `perpKinematicEqs_iff_eq_or_reflectZ_of_log_six_lt`,
    `perp_canonicalRelationOnROI_comp_iff`, `perp_projLeft_injective_on_lowerHalfSpace`,
    `perp_canonicalRelationOnROI_comp_eq_diag`, `perp_walkaway_small_rho_artefact_exists`.

## Formalization Notes

None in Section 3 (`JMIV.tex` line 608 explicitly notes that $\Delta$ equals the raw $3 \times 3$
determinant up to a negative sign, proved in `det_perpSystemMatrix_eq_neg_perpDetDelta`).
-/

public section

namespace Papers.arxiv_2503_11323

open Bundle EuclideanGeometry Set TauCeti TopologicalSpace
open scoped InnerProductSpace Manifold Matrix

/-! ### 1. Perpendicular kinematic surface equations and degenerate origin case -/

/-- Explicit altitude-zero kinematic and slow-time Doppler surface equations for perpendicular
transmitter `(0, 2 s, 0)` and receiver `(2 r, 0, 0)` trajectories. -/
structure PerpKinematicEqs (r s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Scatterer `x` avoids the perpendicular transmitter position `(0, 2 s, 0)`. -/
  x_ne_tx : x ≠ perpTxTrajectory s
  /-- Scatterer `x` avoids the receiver position `(2 r, 0, 0)`. -/
  x_ne_rx : x ≠ rxTrajectory r
  /-- Scatterer `y` avoids the perpendicular transmitter position `(0, 2 s, 0)`. -/
  y_ne_tx : y ≠ perpTxTrajectory s
  /-- Scatterer `y` avoids the receiver position `(2 r, 0, 0)`. -/
  y_ne_rx : y ≠ rxTrajectory r
  /-- Equal bistatic range sum in explicit Euclidean coordinates. -/
  range_eq :
    √((x 0 - 2 * r) ^ 2 + x 1 ^ 2 + x 2 ^ 2) + √(x 0 ^ 2 + (x 1 - 2 * s) ^ 2 + x 2 ^ 2) =
      √((y 0 - 2 * r) ^ 2 + y 1 ^ 2 + y 2 ^ 2) + √(y 0 ^ 2 + (y 1 - 2 * s) ^ 2 + y 2 ^ 2)
  /-- Equal receiver slow-time Doppler directional cosine. -/
  rx_doppler_eq :
    (x 0 - 2 * r) / √((x 0 - 2 * r) ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
      (y 0 - 2 * r) / √((y 0 - 2 * r) ^ 2 + y 1 ^ 2 + y 2 ^ 2)
  /-- Equal transmitter slow-time Doppler directional cosine. -/
  tx_doppler_eq :
    (x 1 - 2 * s) / √(x 0 ^ 2 + (x 1 - 2 * s) ^ 2 + x 2 ^ 2) =
      (y 1 - 2 * s) / √(y 0 ^ 2 + (y 1 - 2 * s) ^ 2 + y 2 ^ 2)

private lemma dist_rxTrajectory_eq_sqrt (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (rxTrajectory r) = √((x 0 - 2 * r) ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [dist_eq_sqrt_three]; simp

private lemma dist_perpTxTrajectory_eq_sqrt (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dist x (perpTxTrajectory s) = √(x 0 ^ 2 + (x 1 - 2 * s) ^ 2 + x 2 ^ 2) := by
  rw [dist_eq_sqrt_three]; simp

/-- Equivalence between `PerpKinematicEqs r s x y` and `KinematicEquations 0 r s x y`. -/
theorem perpKinematicEqs_iff_kinematicEquations_zero {r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    PerpKinematicEqs r s x y ↔ KinematicEquations 0 r s x y := by
  rw [kinematicEquations_iff]
  simp only [txTrajectory_zero_slope, bistaticRange_def, zero_mul, zero_add,
    dist_rxTrajectory_eq_sqrt, dist_perpTxTrajectory_eq_sqrt]
  exact ⟨fun ⟨hx1, hx2, hy1, hy2, hrng, hrx, htx⟩ ↦ ⟨hx1, hx2, hy1, hy2, by linarith, htx, hrx⟩,
    fun ⟨hx1, hx2, hy1, hy2, hrng, htx, hrx⟩ ↦ ⟨hx1, hx2, hy1, hy2, by linarith, hrx, htx⟩⟩

/-- Reflexive solution `x = y` of `PerpKinematicEqs`. -/
theorem PerpKinematicEqs.refl {r s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (htx : x ≠ perpTxTrajectory s) (hrx : x ≠ rxTrajectory r) : PerpKinematicEqs r s x x :=
  ⟨htx, hrx, htx, hrx, rfl, rfl, rfl⟩

/-- Horizontal-plane mirror solution `x = reflectZ y` of `PerpKinematicEqs`. -/
theorem PerpKinematicEqs.reflectZ_left {r s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (htx : y ≠ perpTxTrajectory s) (hrx : y ≠ rxTrajectory r) :
    PerpKinematicEqs r s (reflectZ y) y := by
  rw [perpKinematicEqs_iff_kinematicEquations_zero]
  exact KinematicEquations.reflectZ_left (by simpa using htx) hrx

/-- Exact characterization of `PerpKinematicEqs 0 0 x y` when both antennas sit at `(0, 0, 0)`. -/
theorem perpKinematicEqs_zero_zero_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    PerpKinematicEqs 0 0 x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ (x = y ∨ x = reflectZ y) := by
  have htx0 : perpTxTrajectory 0 = 0 := by rw [perpTxTrajectory_def]; simp
  have hrx0 : rxTrajectory 0 = 0 := by rw [rxTrajectory_def]; simp
  constructor
  · rintro ⟨hx_tx, -, hy_tx, -, hrng, hrx, htx⟩
    have hx : x ≠ 0 := by rwa [htx0] at hx_tx
    have hy : y ≠ 0 := by rwa [htx0] at hy_tx
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [mul_zero, sub_zero, ← norm_eq_sqrt_three] at hrng hrx htx
    have hnorm : ‖x‖ = ‖y‖ := by linarith
    have hx0 : x 0 = y 0 := (div_left_inj₀ hy_pos.ne').mp (by rwa [hnorm] at hrx)
    have hx1 : x 1 = y 1 := (div_left_inj₀ hy_pos.ne').mp (by rwa [hnorm] at htx)
    have hsq : x 2 ^ 2 = y 2 ^ 2 := by
      have hn2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := congrArg (· ^ 2) hnorm
      rw [norm_sq_eq_three, norm_sq_eq_three, hx0, hx1] at hn2; linarith
    refine ⟨hx, hy, (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp
      (fun hx2 ↦ ext_iff_three.mpr ⟨hx0, hx1, hx2⟩)
      (fun hx2 ↦ by rw [ext_iff_three]; simp [hx0, hx1, hx2])⟩
  · rintro ⟨hx, hy, rfl | rfl⟩
    · exact PerpKinematicEqs.refl (by rwa [htx0]) (by rwa [hrx0])
    · exact PerpKinematicEqs.reflectZ_left (by rwa [htx0]) (by rwa [hrx0])

/-! ### 2. Planar rigid coordinate change and focus alignment -/

/-- Half-interfocal distance $D = \sqrt{r^2 + s^2}$ for perpendicular trajectories. -/
noncomputable def perpHalfFocalDist (r s : ℝ) : ℝ := √(r ^ 2 + s ^ 2)

theorem perpHalfFocalDist_def (r s : ℝ) : perpHalfFocalDist r s = √(r ^ 2 + s ^ 2) := by rfl

/-- `perpHalfFocalDist r s` is always nonnegative. -/
theorem perpHalfFocalDist_nonneg (r s : ℝ) : 0 ≤ perpHalfFocalDist r s := by
  rw [perpHalfFocalDist_def]; exact Real.sqrt_nonneg _

/-- `perpHalfFocalDist r s` is strictly positive if and only if `(r, s) ≠ (0, 0)`. -/
theorem perpHalfFocalDist_pos_iff {r s : ℝ} : 0 < perpHalfFocalDist r s ↔ r ≠ 0 ∨ s ≠ 0 := by
  rw [perpHalfFocalDist_def, Real.sqrt_pos]
  refine ⟨fun hpos ↦ ?_, fun h ↦ by rcases h with hr | hs <;> positivity⟩
  by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; norm_num at hpos

/-- Horizontal planar rigid coordinate change centering `(r, s, 0)` and rotating `(x₀, x₁)` by
angle `α` while fixing `x₂`. -/
noncomputable def perpCoordChange (r s α : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  horizontalRigidEquiv r s α

theorem perpCoordChange_def (r s α : ℝ) :
    perpCoordChange r s α = horizontalRigidEquiv r s α := by rfl

@[simp, grind =] theorem perpCoordChange_apply_zero (r s α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    perpCoordChange r s α x 0 = Real.cos α * (x 0 - r) - Real.sin α * (x 1 - s) := by rfl
@[simp, grind =] theorem perpCoordChange_apply_one (r s α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    perpCoordChange r s α x 1 = Real.sin α * (x 0 - r) + Real.cos α * (x 1 - s) := by rfl
@[simp, grind =] theorem perpCoordChange_apply_two (r s α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    perpCoordChange r s α x 2 = x 2 := by rfl
@[simp, grind =] theorem perpCoordChange_symm_apply_zero (r s α : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (perpCoordChange r s α).symm y 0 = r + Real.cos α * y 0 + Real.sin α * y 1 := by rfl
@[simp, grind =] theorem perpCoordChange_symm_apply_one (r s α : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (perpCoordChange r s α).symm y 1 = s - Real.sin α * y 0 + Real.cos α * y 1 := by rfl
@[simp, grind =] theorem perpCoordChange_symm_apply_two (r s α : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (perpCoordChange r s α).symm y 2 = y 2 := by rfl

/-- `perpCoordChange` commutes with horizontal reflection `reflectZ`. -/
theorem perpCoordChange_reflectZ (r s α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    perpCoordChange r s α (reflectZ x) = reflectZ (perpCoordChange r s α x) :=
  horizontalRigidEquiv_reflectZ r s α x

/-- When `r = D * cos α` and `s = D * sin α`, `perpCoordChange r s α` maps `rxTrajectory r` to
`(D, 0, 0)`. -/
theorem perpCoordChange_rxTrajectory {D r s α : ℝ}
    (hr : r = D * Real.cos α) (hs : s = D * Real.sin α) :
    perpCoordChange r s α (rxTrajectory r) = euclid3 D 0 0 := by
  have hfocus : rxTrajectory r = euclid3 (r + r) (s - s) 0 := by
    rw [rxTrajectory_def, euclid3_eq_iff]; exact ⟨by ring, by ring, rfl⟩
  rw [perpCoordChange_def, hfocus]; exact horizontalRigidEquiv_posFocus hr hs

/-- When `r = D * cos α` and `s = D * sin α`, `perpCoordChange r s α` maps `perpTxTrajectory s` to
`(-D, 0, 0)`. -/
theorem perpCoordChange_perpTxTrajectory {D r s α : ℝ}
    (hr : r = D * Real.cos α) (hs : s = D * Real.sin α) :
    perpCoordChange r s α (perpTxTrajectory s) = euclid3 (-D) 0 0 := by
  have hfocus : perpTxTrajectory s = euclid3 (r - r) (s + s) 0 := by
    rw [perpTxTrajectory_def, euclid3_eq_iff]; exact ⟨by ring, by ring, rfl⟩
  rw [perpCoordChange_def, hfocus]; exact horizontalRigidEquiv_negFocus hr hs

private lemma bistaticRange_zero_eq_dist_foci_perpCoordChange {D r s α : ℝ}
    (hr : r = D * Real.cos α) (hs : s = D * Real.sin α) (x : EuclideanSpace ℝ (Fin 3)) :
    bistaticRange 0 s r x =
      dist (perpCoordChange r s α x) (euclid3 (-D) 0 0) +
        dist (perpCoordChange r s α x) (euclid3 D 0 0) := by
  rw [bistaticRange_def, txTrajectory_zero_slope,
    ← (perpCoordChange r s α).dist_eq x (perpTxTrajectory s),
    ← (perpCoordChange r s α).dist_eq x (rxTrajectory r),
    perpCoordChange_perpTxTrajectory hr hs, perpCoordChange_rxTrajectory hr hs]

/-- Transformed perpendicular kinematic and Doppler equations with canonical foci `(±D, 0, 0)`. -/
structure PerpTransformedEqs (D r s α : ℝ) (xt yt : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- Transformed point `xt` avoids the negative focus `(-D, 0, 0)`. -/
  x_ne_negFocus : xt ≠ euclid3 (-D) 0 0
  /-- Transformed point `xt` avoids the positive focus `(D, 0, 0)`. -/
  x_ne_posFocus : xt ≠ euclid3 D 0 0
  /-- Transformed point `yt` avoids the negative focus `(-D, 0, 0)`. -/
  y_ne_negFocus : yt ≠ euclid3 (-D) 0 0
  /-- Transformed point `yt` avoids the positive focus `(D, 0, 0)`. -/
  y_ne_posFocus : yt ≠ euclid3 D 0 0
  /-- Equal focal distance sum in transformed coordinates. -/
  range_eq :
    dist xt (euclid3 D 0 0) + dist xt (euclid3 (-D) 0 0) =
      dist yt (euclid3 D 0 0) + dist yt (euclid3 (-D) 0 0)
  /-- Transformed receiver Doppler equation at focus `(D, 0, 0)`. -/
  rx_doppler_eq :
    (Real.cos α * xt 0 + Real.sin α * xt 1 - r) / dist xt (euclid3 D 0 0) =
      (Real.cos α * yt 0 + Real.sin α * yt 1 - r) / dist yt (euclid3 D 0 0)
  /-- Transformed transmitter Doppler equation at focus `(-D, 0, 0)`. -/
  tx_doppler_eq :
    (-Real.sin α * xt 0 + Real.cos α * xt 1 - s) / dist xt (euclid3 (-D) 0 0) =
      (-Real.sin α * yt 0 + Real.cos α * yt 1 - s) / dist yt (euclid3 (-D) 0 0)

/-- Under `r = D * cos α` and `s = D * sin α`, `PerpKinematicEqs r s x y` is equivalent to
`PerpTransformedEqs` on `perpCoordChange r s α x` and `perpCoordChange r s α y`. -/
theorem perpKinematicEqs_iff_transformed {D r s α : ℝ}
    (hr : r = D * Real.cos α) (hs : s = D * Real.sin α) {x y : EuclideanSpace ℝ (Fin 3)} :
    PerpKinematicEqs r s x y ↔
      PerpTransformedEqs D r s α (perpCoordChange r s α x) (perpCoordChange r s α y) := by
  let e := perpCoordChange r s α
  have hne_tx : ∀ z, z ≠ perpTxTrajectory s ↔ e z ≠ euclid3 (-D) 0 0 := fun z ↦ by
    rw [← perpCoordChange_perpTxTrajectory hr hs]; exact e.injective.ne_iff.symm
  have hne_rx : ∀ z, z ≠ rxTrajectory r ↔ e z ≠ euclid3 D 0 0 := fun z ↦ by
    rw [← perpCoordChange_rxTrajectory hr hs]; exact e.injective.ne_iff.symm
  have hd_tx : ∀ z : EuclideanSpace ℝ (Fin 3),
      √(z 0 ^ 2 + (z 1 - 2 * s) ^ 2 + z 2 ^ 2) = dist (e z) (euclid3 (-D) 0 0) := fun z ↦ by
    rw [← dist_perpTxTrajectory_eq_sqrt, ← perpCoordChange_perpTxTrajectory hr hs]
    exact (e.dist_eq z (perpTxTrajectory s)).symm
  have hd_rx : ∀ z : EuclideanSpace ℝ (Fin 3),
      √((z 0 - 2 * r) ^ 2 + z 1 ^ 2 + z 2 ^ 2) = dist (e z) (euclid3 D 0 0) := fun z ↦ by
    rw [← dist_rxTrajectory_eq_sqrt, ← perpCoordChange_rxTrajectory hr hs]
    exact (e.dist_eq z (rxTrajectory r)).symm
  have hnum_rx : ∀ z, z 0 - 2 * r = Real.cos α * (e z) 0 + Real.sin α * (e z) 1 - r := fun z ↦ by
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (e.symm_apply_apply z)
    simp only [e, perpCoordChange_symm_apply_zero] at hz; linarith
  have hnum_tx : ∀ z, z 1 - 2 * s = -Real.sin α * (e z) 0 + Real.cos α * (e z) 1 - s := fun z ↦ by
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (e.symm_apply_apply z)
    simp only [e, perpCoordChange_symm_apply_one] at hz; linarith
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2, hrng, hrx, htx⟩
    rw [hd_rx x, hd_tx x, hd_rx y, hd_tx y] at hrng
    rw [hd_rx x, hd_rx y, hnum_rx x, hnum_rx y] at hrx
    rw [hd_tx x, hd_tx y, hnum_tx x, hnum_tx y] at htx
    exact ⟨(hne_tx x).mp hx1, (hne_rx x).mp hx2, (hne_tx y).mp hy1, (hne_rx y).mp hy2,
      hrng, hrx, htx⟩
  · rintro ⟨hx1, hx2, hy1, hy2, hrng, hrx, htx⟩
    rw [← hd_rx x, ← hd_tx x, ← hd_rx y, ← hd_tx y] at hrng
    rw [← hd_rx x, ← hd_rx y, ← hnum_rx x, ← hnum_rx y] at hrx
    rw [← hd_tx x, ← hd_tx y, ← hnum_tx x, ← hnum_tx y] at htx
    exact ⟨(hne_tx x).mpr hx1, (hne_rx x).mpr hx2, (hne_tx y).mpr hy1, (hne_rx y).mpr hy2,
      hrng, hrx, htx⟩

/-! ### 3. Prolate spheroidal reduction and homogeneous $3 \times 3$ linear system -/

/-- Colatitude cosine difference $A = \cos \varphi - \cos \varphi'$. -/
noncomputable def perpDiffA (φ φ' : ℝ) : ℝ := Real.cos φ - Real.cos φ'

/-- Transverse projection difference $B = \sin \varphi \cos \theta - \sin \varphi' \cos \theta'$. -/
noncomputable def perpDiffB (φ θ φ' θ' : ℝ) : ℝ :=
  Real.sin φ * Real.cos θ - Real.sin φ' * Real.cos θ'

/-- Mixed angular cross-term
$C = \sin \varphi' \cos \theta' \cos \varphi - \sin \varphi \cos \varphi' \cos \theta$. -/
noncomputable def perpDiffC (φ θ φ' θ' : ℝ) : ℝ :=
  Real.sin φ' * Real.cos θ' * Real.cos φ - Real.sin φ * Real.cos φ' * Real.cos θ

theorem perpDiffA_def (φ φ' : ℝ) : perpDiffA φ φ' = Real.cos φ - Real.cos φ' := by rfl
theorem perpDiffB_def (φ θ φ' θ' : ℝ) :
    perpDiffB φ θ φ' θ' = Real.sin φ * Real.cos θ - Real.sin φ' * Real.cos θ' := by rfl
theorem perpDiffC_def (φ θ φ' θ' : ℝ) :
    perpDiffC φ θ φ' θ' =
      Real.sin φ' * Real.cos θ' * Real.cos φ - Real.sin φ * Real.cos φ' * Real.cos θ := by rfl

/-- Linear identity $C = \sin \varphi' \cos \theta' A - B \cos \varphi'$. -/
theorem perpDiffC_eq (φ θ φ' θ' : ℝ) :
    perpDiffC φ θ φ' θ' =
      Real.sin φ' * Real.cos θ' * perpDiffA φ φ' - perpDiffB φ θ φ' θ' * Real.cos φ' := by
  rw [perpDiffA_def, perpDiffB_def, perpDiffC_def]; ring

private lemma cosh_sub_cos_pos {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : 0 < Real.cosh ρ - Real.cos φ := by
  have hgt : 1 < Real.cosh ρ := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ρ, Real.sinh_pos_iff.mpr hρ, Real.cosh_pos ρ]
  linarith [Real.cos_le_one φ]

private lemma cosh_add_cos_pos {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : 0 < Real.cosh ρ + Real.cos φ := by
  have hgt : 1 < Real.cosh ρ := by
    nlinarith [Real.cosh_sq_sub_sinh_sq ρ, Real.sinh_pos_iff.mpr hρ, Real.cosh_pos ρ]
  linarith [Real.neg_one_le_cos φ]

/-- Equal focal range sums in prolate spheroidal coordinates force `ρ = ρ'`. -/
theorem perp_rho_eq_of_transformed {D α ρ ρ' φ θ φ' θ' : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α
      (prolateSpheroidal D ρ φ θ) (prolateSpheroidal D ρ' φ' θ')) : ρ = ρ' := by
  have hrng := h.range_eq
  rw [add_comm, dist_sum_prolateSpheroidal hD.le hρ.le,
    add_comm (dist (prolateSpheroidal D ρ' φ' θ') (euclid3 D 0 0)),
    dist_sum_prolateSpheroidal hD.le hρ'.le] at hrng
  exact Real.cosh_injOn hρ.le hρ'.le (mul_left_cancel₀ (by positivity : 2 * D ≠ 0) hrng)

/-- First homogeneous prolate Doppler relation
$\cos \alpha \sinh \rho\, A + \sin \alpha \cosh \rho\, B + \sin \alpha\, C = 0$. -/
theorem perp_eq_3_21 {D α ρ ρ' φ θ φ' θ' : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α
      (prolateSpheroidal D ρ φ θ) (prolateSpheroidal D ρ' φ' θ')) :
    Real.cos α * Real.sinh ρ * perpDiffA φ φ' +
      Real.sin α * Real.cosh ρ * perpDiffB φ θ φ' θ' +
      Real.sin α * perpDiffC φ θ φ' θ' = 0 := by
  obtain rfl := perp_rho_eq_of_transformed hD hρ hρ' h
  have hrx := h.rx_doppler_eq
  rw [dist_prolateSpheroidal_posFocus hD.le hρ.le φ θ,
    dist_prolateSpheroidal_posFocus hD.le hρ.le φ' θ',
    div_eq_div_iff (mul_ne_zero hD.ne' (cosh_sub_cos_pos hρ φ).ne')
      (mul_ne_zero hD.ne' (cosh_sub_cos_pos hρ φ').ne')] at hrx
  simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one] at hrx
  have hprod : (D ^ 2 * Real.sinh ρ) *
      (Real.cos α * Real.sinh ρ * perpDiffA φ φ' +
        Real.sin α * Real.cosh ρ * perpDiffB φ θ φ' θ' +
        Real.sin α * perpDiffC φ θ φ' θ') = 0 := by
    rw [perpDiffA_def, perpDiffB_def, perpDiffC_def]
    linear_combination hrx -
      D ^ 2 * Real.cos α * (Real.cos φ - Real.cos φ') * Real.cosh_sq_sub_sinh_sq ρ
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD.ne') (Real.sinh_pos_iff.mpr hρ).ne')
    (by simpa using hprod)

/-- Second homogeneous prolate Doppler relation
$-\sin \alpha \sinh \rho\, A + \cos \alpha \cosh \rho\, B - \cos \alpha\, C = 0$. -/
theorem perp_eq_3_22 {D α ρ ρ' φ θ φ' θ' : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α
      (prolateSpheroidal D ρ φ θ) (prolateSpheroidal D ρ' φ' θ')) :
    -Real.sin α * Real.sinh ρ * perpDiffA φ φ' +
      Real.cos α * Real.cosh ρ * perpDiffB φ θ φ' θ' -
      Real.cos α * perpDiffC φ θ φ' θ' = 0 := by
  obtain rfl := perp_rho_eq_of_transformed hD hρ hρ' h
  have htx := h.tx_doppler_eq
  rw [dist_prolateSpheroidal_negFocus hD.le hρ.le φ θ,
    dist_prolateSpheroidal_negFocus hD.le hρ.le φ' θ',
    div_eq_div_iff (mul_ne_zero hD.ne' (cosh_add_cos_pos hρ φ).ne')
      (mul_ne_zero hD.ne' (cosh_add_cos_pos hρ φ').ne')] at htx
  simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one] at htx
  have hprod : (D ^ 2 * Real.sinh ρ) *
      (-Real.sin α * Real.sinh ρ * perpDiffA φ φ' +
        Real.cos α * Real.cosh ρ * perpDiffB φ θ φ' θ' -
        Real.cos α * perpDiffC φ θ φ' θ') = 0 := by
    rw [perpDiffA_def, perpDiffB_def, perpDiffC_def]
    linear_combination htx +
      D ^ 2 * Real.sin α * (Real.cos φ - Real.cos φ') * Real.cosh_sq_sub_sinh_sq ρ
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD.ne') (Real.sinh_pos_iff.mpr hρ).ne')
    (by simpa using hprod)

/-- Coefficient matrix of the homogeneous $3 \times 3$ system satisfied by `(A, B, C)`. -/
noncomputable def perpSystemMatrix (α ρ φ' θ' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos α * Real.sinh ρ
    | ⟨0, _⟩, ⟨1, _⟩ => Real.sin α * Real.cosh ρ
    | ⟨0, _⟩, ⟨2, _⟩ => Real.sin α
    | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin α * Real.sinh ρ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos α * Real.cosh ρ
    | ⟨1, _⟩, ⟨2, _⟩ => -Real.cos α
    | ⟨2, _⟩, ⟨0, _⟩ => Real.sin φ' * Real.cos θ'
    | ⟨2, _⟩, ⟨1, _⟩ => -Real.cos φ'
    | ⟨2, _⟩, ⟨2, _⟩ => -1

theorem perpSystemMatrix_def (α ρ φ' θ' : ℝ) :
    perpSystemMatrix α ρ φ' θ' = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => Real.cos α * Real.sinh ρ
      | ⟨0, _⟩, ⟨1, _⟩ => Real.sin α * Real.cosh ρ
      | ⟨0, _⟩, ⟨2, _⟩ => Real.sin α
      | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin α * Real.sinh ρ
      | ⟨1, _⟩, ⟨1, _⟩ => Real.cos α * Real.cosh ρ
      | ⟨1, _⟩, ⟨2, _⟩ => -Real.cos α
      | ⟨2, _⟩, ⟨0, _⟩ => Real.sin φ' * Real.cos θ'
      | ⟨2, _⟩, ⟨1, _⟩ => -Real.cos φ'
      | ⟨2, _⟩, ⟨2, _⟩ => -1 := by rfl

/-- Homogeneous matrix equation `perpSystemMatrix α ρ φ' θ' *ᵥ ![A, B, C] = 0` for any transformed
perpendicular solution pair in prolate spheroidal coordinates. -/
theorem perpSystemMatrix_mulVec_eq_zero {D α ρ ρ' φ θ φ' θ' : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α
      (prolateSpheroidal D ρ φ θ) (prolateSpheroidal D ρ' φ' θ')) :
    perpSystemMatrix α ρ φ' θ' *ᵥ
      ![perpDiffA φ φ', perpDiffB φ θ φ' θ', perpDiffC φ θ φ' θ'] = 0 := by
  have h1 := perp_eq_3_21 hD hρ hρ' h
  have h2 := perp_eq_3_22 hD hρ hρ' h
  have h3 := perpDiffC_eq φ θ φ' θ'
  rw [perpSystemMatrix_def]
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply] <;>
    linarith

/-! ### 4. Determinant $\Delta$, $\rho > \ln 6$ gate, mirror-uniqueness, and $\pi_L$-injectivity -/

/-- Sign-flipped determinant expression
$\Delta = \cosh \rho \sinh \rho + \sinh \rho \cos(2\alpha) \cos \varphi' +
\cosh \rho \sin(2\alpha) \sin \varphi' \cos \theta'$ of `perpSystemMatrix`. -/
noncomputable def perpDetDelta (α ρ φ' θ' : ℝ) : ℝ :=
  Real.cosh ρ * Real.sinh ρ +
    Real.sinh ρ * Real.cos (2 * α) * Real.cos φ' +
    Real.cosh ρ * Real.sin (2 * α) * Real.sin φ' * Real.cos θ'

theorem perpDetDelta_def (α ρ φ' θ' : ℝ) :
    perpDetDelta α ρ φ' θ' =
      Real.cosh ρ * Real.sinh ρ +
        Real.sinh ρ * Real.cos (2 * α) * Real.cos φ' +
        Real.cosh ρ * Real.sin (2 * α) * Real.sin φ' * Real.cos θ' := by rfl

/-- Exact determinant identity `(perpSystemMatrix α ρ φ' θ').det = -perpDetDelta α ρ φ' θ'`. -/
theorem det_perpSystemMatrix_eq_neg_perpDetDelta (α ρ φ' θ' : ℝ) :
    (perpSystemMatrix α ρ φ' θ').det = -perpDetDelta α ρ φ' θ' := by
  rw [perpSystemMatrix_def, Matrix.det_fin_three, perpDetDelta_def, Real.cos_two_mul,
    Real.sin_two_mul]
  dsimp only [Matrix.of_apply]
  linear_combination
    -(Real.cosh ρ * Real.sinh ρ - Real.sinh ρ * Real.cos φ') * Real.cos_sq_add_sin_sq α

/-- Lower bound $\Delta \ge \cosh \rho \sinh \rho - \sinh \rho - \cosh \rho$ for `0 ≤ ρ` and
exponential identity $(e^{4\rho} - 4 e^{3\rho} - 1) / (4 e^{2\rho})$. -/
theorem perpDetDelta_ge_exp_div {ρ : ℝ} (hρ : 0 ≤ ρ) (α φ' θ' : ℝ) :
    Real.cosh ρ * Real.sinh ρ - Real.sinh ρ - Real.cosh ρ ≤ perpDetDelta α ρ φ' θ' ∧
      Real.cosh ρ * Real.sinh ρ - Real.sinh ρ - Real.cosh ρ =
        (Real.exp (4 * ρ) - 4 * Real.exp (3 * ρ) - 1) / (4 * Real.exp (2 * ρ)) := by
  have hsinh : 0 ≤ Real.sinh ρ := by
    rcases eq_or_lt_of_le hρ with rfl | hpos; · simp
    exact (Real.sinh_pos_iff.mpr hpos).le
  have hcosh : 0 ≤ Real.cosh ρ := (Real.cosh_pos ρ).le
  have hb1 : -1 ≤ Real.cos (2 * α) * Real.cos φ' := neg_le_of_abs_le <| by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one
  have hb2 : -1 ≤ Real.sin (2 * α) * Real.sin φ' * Real.cos θ' := neg_le_of_abs_le <| by
    rw [abs_mul, abs_mul]
    have h12 : |Real.sin (2 * α)| * |Real.sin φ'| ≤ 1 := by
      simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one
    simpa using mul_le_mul h12 (Real.abs_cos_le_one _) (by positivity) zero_le_one
  refine ⟨by rw [perpDetDelta_def]; nlinarith, ?_⟩
  have he2 : Real.exp (2 * ρ) = Real.exp ρ * Real.exp ρ := by
    rw [show 2 * ρ = ρ + ρ by ring, Real.exp_add]
  have he3 : Real.exp (3 * ρ) = Real.exp (2 * ρ) * Real.exp ρ := by
    rw [show 3 * ρ = 2 * ρ + ρ by ring, Real.exp_add]
  have he4 : Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) := by
    rw [show 4 * ρ = 2 * ρ + 2 * ρ by ring, Real.exp_add]
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, he4, he3, he2]
  field_simp [(Real.exp_pos ρ).ne']; ring

/-- For `ρ > log 6`, the numerator $e^{4\rho} - 4 e^{3\rho} - 1$ is strictly positive. -/
theorem perp_exp_four_bound_pos {ρ : ℝ} (hρ : Real.log 6 < ρ) :
    0 < Real.exp (4 * ρ) - 4 * Real.exp (3 * ρ) - 1 := by
  have hρ_pos : 0 < ρ := lt_trans (Real.log_pos (by norm_num)) hρ
  have hexp_gt : 6 < Real.exp ρ := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 6)] using Real.exp_lt_exp.mpr hρ
  have hexp3_gt : 1 < Real.exp (3 * ρ) := Real.one_lt_exp_iff.mpr (by positivity)
  have he4 : Real.exp (4 * ρ) = Real.exp (3 * ρ) * Real.exp ρ := by
    rw [show 4 * ρ = 3 * ρ + ρ by ring, Real.exp_add]
  nlinarith

/-- For `ρ > log 6`, `perpDetDelta α ρ φ' θ'` is strictly positive for all angles `α, φ', θ'`. -/
theorem perpDetDelta_pos_of_log_six_lt {ρ : ℝ} (hρ : Real.log 6 < ρ) (α φ' θ' : ℝ) :
    0 < perpDetDelta α ρ φ' θ' := by
  have hρ_nonneg : 0 ≤ ρ := (lt_trans (Real.log_pos (by norm_num)) hρ).le
  obtain ⟨hge, heq⟩ := perpDetDelta_ge_exp_div hρ_nonneg α φ' θ'
  linarith [div_pos (perp_exp_four_bound_pos hρ) (by positivity : 0 < 4 * Real.exp (2 * ρ))]

/-- Equivalence between `log 6 < prolateRho D xt` and the bistatic range gate for `(r, s) ≠ 0`. -/
theorem perp_log_six_lt_prolateRho_iff {r s α : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0)
    (hr : r = perpHalfFocalDist r s * Real.cos α)
    (hs : s = perpHalfFocalDist r s * Real.sin α) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.log 6 < prolateRho (perpHalfFocalDist r s) (perpCoordChange r s α x) ↔
      2 * perpHalfFocalDist r s * Real.cosh (Real.log 6) < bistaticRange 0 s r x := by
  set D := perpHalfFocalDist r s
  have hD : 0 < D := perpHalfFocalDist_pos_iff.mpr hrs
  set xt := perpCoordChange r s α x
  have hlt_iff : Real.log 6 < prolateRho D xt ↔
      Real.cosh (Real.log 6) < Real.cosh (prolateRho D xt) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (Real.log_pos (by norm_num)),
      abs_of_nonneg (prolateRho_nonneg hD xt)]
  rw [hlt_iff, cosh_prolateRho hD xt, ← bistaticRange_zero_eq_dist_foci_perpCoordChange hr hs x,
    lt_div_iff₀ (by positivity : 0 < 2 * D)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Perpendicular mirror-uniqueness theorem: whenever `x` satisfies the bistatic range gate
`2 * perpHalfFocalDist r s * cosh (log 6) < bistaticRange 0 s r x`, `PerpKinematicEqs r s x y`
holds if and only if `x` avoids both antennas and `x = y` or `x = reflectZ y`. -/
theorem perpKinematicEqs_iff_eq_or_reflectZ {r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hgate : 2 * perpHalfFocalDist r s * Real.cosh (Real.log 6) < bistaticRange 0 s r x) :
    PerpKinematicEqs r s x y ↔
      x ≠ perpTxTrajectory s ∧ x ≠ rxTrajectory r ∧ (x = y ∨ x = reflectZ y) := by
  constructor
  · intro hkin
    refine ⟨hkin.x_ne_tx, hkin.x_ne_rx, ?_⟩
    by_cases hrs : r = 0 ∧ s = 0
    · rcases hrs with ⟨rfl, rfl⟩; exact (perpKinematicEqs_zero_zero_iff.mp hkin).2.2
    · have hrs' : r ≠ 0 ∨ s ≠ 0 := by tauto
      set D := perpHalfFocalDist r s
      have hD : 0 < D := perpHalfFocalDist_pos_iff.mpr hrs'
      obtain ⟨α, hr_raw, hs_raw⟩ := exists_cos_sin_of_ne_zero hrs'
      have hr : r = D * Real.cos α := by simpa [D, perpHalfFocalDist_def] using hr_raw
      have hs : s = D * Real.sin α := by simpa [D, perpHalfFocalDist_def] using hs_raw
      set e := perpCoordChange r s α; set xt := e x; set yt := e y
      have htrans : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α xt yt := by
        rw [← hr, ← hs]; exact (perpKinematicEqs_iff_transformed hr hs).mp hkin
      have hρ_gt : Real.log 6 < prolateRho D xt :=
        (perp_log_six_lt_prolateRho_iff hrs' hr hs x).mpr hgate
      have hρ_pos : 0 < prolateRho D xt := lt_trans (Real.log_pos (by norm_num)) hρ_gt
      have hxt_sum : 2 * D < dist xt (euclid3 (-D) 0 0) + dist xt (euclid3 D 0 0) :=
        (prolateRho_pos_iff hD).mp hρ_pos
      have hyt_sum : 2 * D < dist yt (euclid3 (-D) 0 0) + dist yt (euclid3 D 0 0) := by
        linarith [htrans.range_eq]
      have hρ'_pos : 0 < prolateRho D yt := (prolateRho_pos_iff hD).mpr hyt_sum
      obtain ⟨θ, -, hxt_eq⟩ := exists_prolateSpheroidal_eq hD hxt_sum
      obtain ⟨θ', -, hyt_eq⟩ := exists_prolateSpheroidal_eq hD hyt_sum
      set ρ := prolateRho D xt; set φ := prolatePhi D xt
      set ρ' := prolateRho D yt; set φ' := prolatePhi D yt
      have htp : PerpTransformedEqs D (D * Real.cos α) (D * Real.sin α) α
          (prolateSpheroidal D ρ φ θ) (prolateSpheroidal D ρ' φ' θ') := by rwa [hxt_eq, hyt_eq]
      have hρ_eq : ρ = ρ' := perp_rho_eq_of_transformed hD hρ_pos hρ'_pos htp
      have hdet_ne : (perpSystemMatrix α ρ φ' θ').det ≠ 0 := by
        rw [det_perpSystemMatrix_eq_neg_perpDetDelta]
        linarith [perpDetDelta_pos_of_log_six_lt hρ_gt α φ' θ']
      have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne
        (perpSystemMatrix_mulVec_eq_zero hD hρ_pos hρ'_pos htp)
      have hcos : Real.cos φ = Real.cos φ' :=
        sub_eq_zero.mp (by simpa [perpDiffA_def] using congrFun hv 0)
      have hsc : Real.sin φ * Real.cos θ = Real.sin φ' * Real.cos θ' :=
        sub_eq_zero.mp (by simpa [perpDiffB_def] using congrFun hv 1)
      have hor := prolateSpheroidal_eq_or_reflectZ (D := D) hρ_pos.le hρ'_pos.le
        (prolatePhi_mem_Icc hD xt) (prolatePhi_mem_Icc hD yt) (by rw [hρ_eq]) hcos hsc
      rw [hxt_eq, hyt_eq] at hor
      exact hor.imp (fun heq ↦ e.injective heq)
        (fun hrefl ↦ e.injective (by rwa [perpCoordChange_reflectZ]))
  · rintro ⟨hx_tx, hx_rx, rfl | rfl⟩
    · exact PerpKinematicEqs.refl hx_tx hx_rx
    · exact PerpKinematicEqs.reflectZ_left
        (fun hy ↦ hx_tx (by rw [hy, reflectZ_eq_self_iff.mpr (perpTxTrajectory_apply_two s)]))
        (fun hy ↦ hx_rx (by rw [hy, reflectZ_eq_self_iff.mpr (rxTrajectory_apply_two r)]))

/-- Explicit `prolateRho` formulation of perpendicular mirror-uniqueness for `r ≠ 0 ∨ s ≠ 0`. -/
theorem perpKinematicEqs_iff_eq_or_reflectZ_of_log_six_lt {r s α : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hrs : r ≠ 0 ∨ s ≠ 0)
    (hr : r = perpHalfFocalDist r s * Real.cos α)
    (hs : s = perpHalfFocalDist r s * Real.sin α)
    (hρ : Real.log 6 < prolateRho (perpHalfFocalDist r s) (perpCoordChange r s α x)) :
    PerpKinematicEqs r s x y ↔
      x ≠ perpTxTrajectory s ∧ x ≠ rxTrajectory r ∧ (x = y ∨ x = reflectZ y) :=
  perpKinematicEqs_iff_eq_or_reflectZ ((perp_log_six_lt_prolateRho_iff hrs hr hs x).mp hρ)

/-- Microlocal composition characterization for perpendicular trajectories ($\delta = 0$): under
the `ρ > log 6` range gate, `C_U^t ∘ C_U` splits strictly into the visible diagonal `z₂ = z₁` and
the horizontal cotangent mirror graph `z₂ = cotangentReflectZ z₁` restricted to `z₂.proj ∈ U`. -/
theorem perp_canonicalRelationOnROI_comp_iff {c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hgate : ∀ x ∈ U, ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax,
      2 * perpHalfFocalDist r s * Real.cosh (Real.log 6) < bistaticRange 0 s r x)
    {z₁ z₂ : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    (z₁, z₂) ∈ relComp
        (relTranspose (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U))
        (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U) ↔
      z₂.proj ∈ U ∧
        (∃ c : canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U, z₁ = projRight _ c) ∧
        (z₂ = z₁ ∨ z₂ = cotangentReflectZ z₁) := by
  set R := canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U
  constructor
  · intro hmem
    obtain ⟨c₁, _, -, hp⟩ := mem_relComp_transpose_self_iff.mp hmem
    rcases (mem_relComp_canonicalRelationOnROI_iff hc₀).mp hmem with
      ⟨hz₁U, hz₂U, s, hs, r, hr, ν, -, -, hkin, hz₁_cov, hz₂_cov⟩
    have hor := ((perpKinematicEqs_iff_eq_or_reflectZ (hgate z₁.proj hz₁U s hs r hr)).mp
      (perpKinematicEqs_iff_kinematicEquations_zero.mpr hkin)).2.2
    refine ⟨hz₂U, ⟨c₁, congrArg Prod.fst hp⟩, ?_⟩
    rcases hor with hproj_eq | hproj_refl
    · left; refine CotangentBundle.ext hproj_eq.symm fun v ↦ ?_
      let u : EuclideanSpace ℝ (Fin 3) := v
      change (z₂.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u =
        (z₁.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u
      rw [hz₂_cov, hz₁_cov, hproj_eq]
    · right
      have hproj_symm : z₂.proj = reflectZ z₁.proj := by rw [hproj_refl, reflectZ_apply_apply]
      have hz₁_mk : z₁ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z₁.proj
          (innerSL ℝ (bornSpaceCovec 0 c₀ s r z₁.proj ν)) :=
        CotangentBundle.ext rfl fun v ↦ DFunLike.congr_fun hz₁_cov v
      have hz₂_mk : z₂ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZ z₁.proj)
          (innerSL ℝ (reflectZ (bornSpaceCovec 0 c₀ s r z₁.proj ν))) := by
        refine CotangentBundle.ext hproj_symm fun v ↦ ?_
        let u : EuclideanSpace ℝ (Fin 3) := v
        change (z₂.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u =
          innerSL ℝ (reflectZ (bornSpaceCovec 0 c₀ s r z₁.proj ν)) u
        rw [hz₂_cov, hproj_symm, bornSpaceCovec_reflectZ]; rfl
      rw [hz₂_mk, hz₁_mk, cotangentReflectZ_mk_innerSL]
  · rintro ⟨hz₂U, ⟨c, rfl⟩, rfl | rfl⟩
    · exact mem_relComp_transpose_self_iff.mpr ⟨c, c, rfl, rfl⟩
    · have hdiag : (projRight R c, projRight R c) ∈ relComp (relTranspose R) R :=
        mem_relComp_transpose_self_iff.mpr ⟨c, c, rfl, rfl⟩
      rcases (mem_relComp_canonicalRelationOnROI_iff hc₀).mp hdiag with
        ⟨hz₁U, -, s, hs, r, hr, ν, hν, ht, hkin, hz₁_cov, -⟩
      rcases kinematicEquations_iff.mp hkin with ⟨htx₁, hrx₁, -, -, -, -, -⟩
      have htx₂ : reflectZ (projRight R c).proj ≠ txTrajectory 0 s := fun heq ↦ htx₁ <| by
        simpa [reflectZ_eq_self_iff.mpr (perpTxTrajectory_apply_two s)] using congrArg reflectZ heq
      have hrx₂ : reflectZ (projRight R c).proj ≠ rxTrajectory r := fun heq ↦ hrx₁ <| by
        simpa [reflectZ_eq_self_iff.mpr (rxTrajectory_apply_two r)] using congrArg reflectZ heq
      have hkin_refl : KinematicEquations 0 r s (projRight R c).proj
          (cotangentReflectZ (projRight R c)).proj := by
        rw [cotangentReflectZ_proj]
        simpa [reflectZ_apply_apply] using KinematicEquations.reflectZ_left htx₂ hrx₂
      have hz₁_mk : projRight R c = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (projRight R c).proj (innerSL ℝ (bornSpaceCovec 0 c₀ s r (projRight R c).proj ν)) :=
        CotangentBundle.ext rfl fun v ↦ DFunLike.congr_fun hz₁_cov v
      have hmk : cotangentReflectZ (projRight R c) =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZ (projRight R c).proj)
            (innerSL ℝ (reflectZ (bornSpaceCovec 0 c₀ s r (projRight R c).proj ν))) := by
        conv_lhs => rw [hz₁_mk]
        exact cotangentReflectZ_mk_innerSL _ _
      generalize hzr : cotangentReflectZ (projRight R c) = zr at hz₂U hkin_refl hmk ⊢
      subst hmk
      refine (mem_relComp_canonicalRelationOnROI_iff hc₀).mpr
        ⟨hz₁U, hz₂U, s, hs, r, hr, ν, hν, ht, hkin_refl, hz₁_cov, ?_⟩
      ext v
      change innerSL ℝ (reflectZ (bornSpaceCovec 0 c₀ s r (projRight R c).proj ν)) v =
        innerSL ℝ (bornSpaceCovec 0 c₀ s r (reflectZ (projRight R c).proj) ν) v
      rw [bornSpaceCovec_reflectZ]

/-- Global Bölker left-projection injectivity on the open lower half-space `U ⊆ {x | x 2 < 0}`
under the `ρ > log 6` bistatic range gate. -/
theorem perp_projLeft_injective_on_lowerHalfSpace {c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ {x | x 2 < 0})
    (hgate : ∀ x ∈ U, ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax,
      2 * perpHalfFocalDist r s * Real.cosh (Real.log 6) < bistaticRange 0 s r x) :
    Function.Injective (projLeft (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U)) := by
  intro c₁ c₂ hL
  have hmem : (projRight _ c₁, projRight _ c₂) ∈ relComp
      (relTranspose (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U))
      (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U) :=
    mem_relComp_transpose_self_iff.mpr ⟨c₁, c₂, hL, rfl⟩
  rcases (mem_relComp_canonicalRelationOnROI_iff hc₀).mp hmem with
    ⟨hx₁U, hx₂U, s, hs, r, hr, -, -, -, hkin, -, -⟩
  rw [projRight_apply] at hx₁U hx₂U; rw [projRight_apply, projRight_apply] at hkin
  have hor := ((perpKinematicEqs_iff_eq_or_reflectZ (hgate _ hx₁U s hs r hr)).mp
    (perpKinematicEqs_iff_kinematicEquations_zero.mpr hkin)).2.2
  exact eq_of_projLeft_eq_of_space_proj_eq hL
    (hor.resolve_right (ne_reflectZ_of_neg (hU hx₁U) (hU hx₂U)))

/-- Elimination of all off-diagonal imaging artefacts in the lower half-space `U ⊆ {x | x 2 < 0}`
for perpendicular trajectories under the `ρ > log 6` range gate. -/
theorem perp_canonicalRelationOnROI_comp_eq_diag {c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ {x | x 2 < 0})
    (hgate : ∀ x ∈ U, ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax,
      2 * perpHalfFocalDist r s * Real.cosh (Real.log 6) < bistaticRange 0 s r x) :
    relComp (relTranspose (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U))
        (canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U) =
      Set.range (fun c : canonicalRelationOnROI 0 c₀ sMin sMax rMin rMax T U ↦
        (projRight _ c, projRight _ c)) :=
  relComp_transpose_self_eq_diag_of_injective_projLeft
    (perp_projLeft_injective_on_lowerHalfSpace hc₀ hU hgate)

/-! ### 5. Walkaway small-$\rho$ lower-half-space artefact sharpness -/

private lemma dist_euclid3_focus_eq {a b c f m : ℝ} (hm : 0 ≤ m)
    (hsq : (a - f) ^ 2 + b ^ 2 + c ^ 2 = m ^ 2) :
    dist (euclid3 a b c) (euclid3 f 0 0) = m := by
  rw [dist_eq_sqrt_three]
  simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero]
  rw [hsq, Real.sqrt_sq hm]

/-- Sharpness of the large-$\rho$ condition (walkaway small-$\rho$ artefact): for every `r > 0`, at
`s = r` (`α = π / 4`, `ρ = log 2 < log 6`, where `sinh ρ = 3 / 4 < 1`), there exist two distinct
scatterers `x ≠ y` in the open lower half-space (`x 2 < 0` and `y 2 < 0`, so `x ≠ reflectZ y`)
satisfying `PerpKinematicEqs r r x y`. -/
theorem perp_walkaway_small_rho_artefact_exists {r : ℝ} (hr : 0 < r) :
    ∃ x y : EuclideanSpace ℝ (Fin 3),
      x 2 < 0 ∧ y 2 < 0 ∧ x ≠ y ∧ x ≠ reflectZ y ∧
        prolateRho (perpHalfFocalDist r r) (perpCoordChange r r (Real.pi / 4) x) = Real.log 2 ∧
        PerpKinematicEqs r r x y := by
  set D := perpHalfFocalDist r r
  have hD : 0 < D := perpHalfFocalDist_pos_iff.mpr (Or.inl hr.ne')
  have hsqrt2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD_eq : D = √2 * r := by
    rw [show D = √(r ^ 2 + r ^ 2) from rfl, show r ^ 2 + r ^ 2 = 2 * r ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
  have hr_cos : r = D * Real.cos (Real.pi / 4) := by
    rw [hD_eq, Real.cos_pi_div_four]; linear_combination -r / 2 * hsqrt2
  have hr_sin : r = D * Real.sin (Real.pi / 4) := by
    rw [hD_eq, Real.sin_pi_div_four]; linear_combination -r / 2 * hsqrt2
  set xt := euclid3 (3 * D / 4) (-9 * D / 16) (-3 * √31 * D / 80)
  set yt := euclid3 0 (-9 * D / 16) (-3 * √7 * D / 16)
  set e := perpCoordChange r r (Real.pi / 4)
  have h31 : √31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hxt2 : xt 2 < 0 := by
    have hpos : 0 < √31 := Real.sqrt_pos.mpr (by norm_num)
    simp only [xt, euclid3_apply_two]; nlinarith
  have hyt2 : yt 2 < 0 := by
    have hpos : 0 < √7 := Real.sqrt_pos.mpr (by norm_num)
    simp only [yt, euclid3_apply_two]; nlinarith
  have hne_z0 : ∀ {z F : EuclideanSpace ℝ (Fin 3)}, z 2 < 0 → F 2 = 0 → z ≠ F :=
    fun hz hF heq ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; linarith
  have hdx_pos : dist xt (euclid3 D 0 0) = 13 * D / 20 :=
    dist_euclid3_focus_eq (by positivity) (by linear_combination 9 * D ^ 2 / 6400 * h31)
  have hdx_neg : dist xt (euclid3 (-D) 0 0) = 37 * D / 20 :=
    dist_euclid3_focus_eq (by positivity) (by linear_combination 9 * D ^ 2 / 6400 * h31)
  have hdy_pos : dist yt (euclid3 D 0 0) = 5 * D / 4 :=
    dist_euclid3_focus_eq (by positivity) (by linear_combination 9 * D ^ 2 / 256 * h7)
  have hdy_neg : dist yt (euclid3 (-D) 0 0) = 5 * D / 4 :=
    dist_euclid3_focus_eq (by positivity) (by linear_combination 9 * D ^ 2 / 256 * h7)
  refine ⟨e.symm xt, e.symm yt, by simpa [e] using hxt2, by simpa [e] using hyt2, ?_,
    ne_reflectZ_of_neg (by simpa [e] using hxt2) (by simpa [e] using hyt2), ?_, ?_⟩
  · intro hxy
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (e.symm.injective hxy)
    simp only [xt, yt, euclid3_apply_zero] at hc0; linarith
  · have hcosh_log2 : Real.cosh (Real.log 2) = 5 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [e.apply_symm_apply, prolateRho_def, hdx_neg, hdx_pos]
    have hquot : (37 * D / 20 + 13 * D / 20) / (2 * D) = Real.cosh (Real.log 2) := by
      rw [hcosh_log2]; field_simp [hD.ne']; ring
    rw [hquot, Real.arcosh_cosh (Real.log_nonneg (by norm_num))]
  · rw [perpKinematicEqs_iff_transformed hr_cos hr_sin]
    change PerpTransformedEqs D r r (Real.pi / 4) (e (e.symm xt)) (e (e.symm yt))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    refine ⟨hne_z0 hxt2 rfl, hne_z0 hxt2 rfl, hne_z0 hyt2 rfl, hne_z0 hyt2 rfl,
      by rw [hdx_pos, hdx_neg, hdy_pos, hdy_neg]; ring, ?_, ?_⟩
    · rw [hdx_pos, hdy_pos, hr_cos, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [xt, yt, euclid3_apply_zero, euclid3_apply_one]; field_simp [hD.ne']; ring
    · rw [hdx_neg, hdy_neg, hr_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [xt, yt, euclid3_apply_zero, euclid3_apply_one]; field_simp [hD.ne']; ring

end Papers.arxiv_2503_11323
