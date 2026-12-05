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

public import Papers.arxiv_2503_11323.NonPerpendicular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Non-Perpendicular Determinant Bounds, Mirror Uniqueness, Time Gating, and ROI Design

Formalizes the second half of Section 4 (determinant $\Delta$, uniform $\rho \ge \ln(5 + 8|\delta|)$
threshold across all slopes $\delta \in \mathbb{R}$, coordinate and point mirror-uniqueness, and
fast-time gated canonical relations) together with the Section 1 converse ROI aperture and
temporal-window design theorem and four-angle joint non-vacuity of Daniel Andre, Venkateswaran P.
Krishnan, and Clifford Nolan, *Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with
Two Linear Trajectories* (`arXiv:2503.11323v1`, `JMIV.tex`):

1. **Determinant $\Delta$ and uniform $\rho \ge \ln(5 + 8|\delta|)$ positivity**:
   `nonPerpDetDelta`, `det_nonPerpSystemMatrix_eq`, trigonometric and exponential lower bounds
   `nonPerpDetDelta_ge_exp` and `nonPerpDetDelta_gt_exp_sub`, and `nonPerpDetDelta_pos_of_log_le`
   valid for all $\delta \in \mathbb{R}$ ($\delta > 0$, $\delta = 0$, and $\delta < 0$).
2. **Coordinate and point-level mirror uniqueness**:
   `nonPerp_coords_eq_of_transformed`, `nonPerpTransformedEqs_eq_or_reflectZ`,
   `nonPerpKinematicEqs_iff_eq_or_reflectZ` (covering all $(r, s) \in \mathbb{R}^2$ including
   $(0, 0)$), and arbitrary-altitude
   `nonPerp_kinematicEquationsAt_iff_eq_or_reflectHorizontalPlane`.
3. **Time-gated canonical relations, Bölker $\pi_L$-injectivity, ROI design, and four-angle
   non-vacuity**: `nonPerp_canonicalRelationOnROI_comp_iff`,
   `nonPerp_projLeft_injective_on_lowerHalfSpace`, `nonPerp_canonicalRelationOnROI_comp_eq_diag`,
   converse ROI aperture and temporal-window design `nonPerp_roi_aperture_design_artefact_free`
   (`JMIV.tex` §1 line 308), and `nonPerp_four_angles_joint_nonvacuity` across
   $\beta \in \{\pi / 6, \pi / 3, \pi / 2, 2\pi / 3\}$ ($30^\circ, 60^\circ, 90^\circ, 120^\circ$).

## Main declarations

* `Papers.arxiv_2503_11323.nonPerpDetDelta`,
  `Papers.arxiv_2503_11323.det_nonPerpSystemMatrix_eq`,
  `Papers.arxiv_2503_11323.nonPerpDetDelta_ge_exp`,
  `Papers.arxiv_2503_11323.nonPerpDetDelta_gt_exp_sub`,
  `Papers.arxiv_2503_11323.nonPerpDetDelta_pos_of_log_le`.
* `Papers.arxiv_2503_11323.nonPerp_coords_eq_of_transformed`,
  `Papers.arxiv_2503_11323.nonPerpTransformedEqs_eq_or_reflectZ`,
  `Papers.arxiv_2503_11323.nonPerpKinematicEqs_iff_eq_or_reflectZ`,
  `Papers.arxiv_2503_11323.nonPerp_kinematicEquationsAt_iff_eq_or_reflectHorizontalPlane`.
* `Papers.arxiv_2503_11323.nonPerp_canonicalRelationOnROI_comp_iff`,
  `Papers.arxiv_2503_11323.nonPerp_projLeft_injective_on_lowerHalfSpace`,
  `Papers.arxiv_2503_11323.nonPerp_canonicalRelationOnROI_comp_eq_diag`,
  `Papers.arxiv_2503_11323.nonPerp_roi_aperture_design_artefact_free`,
  `Papers.arxiv_2503_11323.nonPerp_four_angles_joint_nonvacuity`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`): §1 (line 308), §4 (lines
  927–958), §5 (line 1017), and §6 (line 1075).

## Formalization Notes

None in this module (note that in `JMIV.tex` §4 line 747 the prose remarks that changes are needed
for $\cot \beta < 0$, whereas using $|\delta| = |\cot \beta|$ yields uniform determinant and
mirror-uniqueness theorems over all $\delta \in \mathbb{R}$).
-/

public section

namespace Papers.arxiv_2503_11323

open Bundle EuclideanGeometry Matrix Set TauCeti TopologicalSpace
open scoped InnerProductSpace Manifold

private lemma dist_txTrajectory_eq_sqrt (δ s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    dist z (txTrajectory δ s) = √((z 0 - 2 * s * δ) ^ 2 + (z 1 - 2 * s) ^ 2 + z 2 ^ 2) := by
  rw [dist_eq_sqrt_three]
  simp only [txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two, sub_zero]

private lemma dist_rxTrajectory_eq_sqrt (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    dist z (rxTrajectory r) = √((z 0 - 2 * r) ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  rw [dist_eq_sqrt_three]
  simp only [rxTrajectory_apply_zero, rxTrajectory_apply_one, rxTrajectory_apply_two, sub_zero]

private lemma reflectZ_ne_of_two_eq_zero {p x : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0)
    (hx : x ≠ p) : reflectZ x ≠ p := fun heq ↦
  hx (by simpa only [reflectZ_apply_apply, reflectZ_eq_self_iff.mpr hp] using congrArg reflectZ heq)

/-! ### 1. Determinant $\Delta$ and uniform $\rho \ge \ln(5 + 8|\delta|)$ threshold -/

/-- Closed-form determinant expression $\Delta$ (`JMIV.tex` §4, lines 935–936). -/
noncomputable def nonPerpDetDelta (δ α ρ φ' θ' : ℝ) : ℝ :=
  Real.cosh ρ * Real.sinh ρ +
    Real.sinh ρ * Real.cos φ' * (δ * Real.sin (2 * α) + Real.cos (2 * α)) +
    Real.cosh ρ * Real.sin φ' * Real.cos θ' * (Real.sin (2 * α) + 2 * δ * Real.sin α ^ 2)

theorem nonPerpDetDelta_def (δ α ρ φ' θ' : ℝ) :
    nonPerpDetDelta δ α ρ φ' θ' =
      Real.cosh ρ * Real.sinh ρ +
        Real.sinh ρ * Real.cos φ' * (δ * Real.sin (2 * α) + Real.cos (2 * α)) +
        Real.cosh ρ * Real.sin φ' * Real.cos θ' *
          (Real.sin (2 * α) + 2 * δ * Real.sin α ^ 2) := by rfl

/-- Exact determinant formula `(nonPerpSystemMatrix δ α ρ φ' θ').det = nonPerpDetDelta δ α ρ φ' θ'`
(`JMIV.tex` §4, lines 935–936). -/
theorem det_nonPerpSystemMatrix_eq (δ α ρ φ' θ' : ℝ) :
    (nonPerpSystemMatrix δ α ρ φ' θ').det = nonPerpDetDelta δ α ρ φ' θ' := by
  rw [nonPerpSystemMatrix_def, nonPerpDetDelta_def, Matrix.det_fin_three]
  dsimp only [Matrix.of_apply]; rw [Real.sin_two_mul, Real.cos_two_mul']
  linear_combination Real.cosh ρ * Real.sinh ρ * Real.cos_sq_add_sin_sq α

private lemma neg_mul_le_of_abs_le {w a b M : ℝ} (hw : 0 ≤ w) (ha : |a| ≤ 1) (hb : |b| ≤ M) :
    -M * w ≤ w * a * b := by
  have hab : |a * b| ≤ M := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg b) ha).trans hb
  nlinarith [(abs_le.mp hab).1]

/-- Trigonometric lower bound and exact exponential expansion of `nonPerpDetDelta` for $\rho \ge 0$
and all $\delta \in \mathbb{R}$ (`JMIV.tex` §4, lines 943–947). -/
theorem nonPerpDetDelta_ge_exp {δ α ρ φ' θ' : ℝ} (hρ : 0 ≤ ρ) :
    Real.cosh ρ * Real.sinh ρ - (1 + |δ|) * Real.sinh ρ - (1 + 2 * |δ|) * Real.cosh ρ ≤
        nonPerpDetDelta δ α ρ φ' θ' ∧
      Real.cosh ρ * Real.sinh ρ - (1 + |δ|) * Real.sinh ρ - (1 + 2 * |δ|) * Real.cosh ρ =
        Real.exp (-2 * ρ) / 4 *
          (Real.exp (4 * ρ) - 1 - (4 + 6 * |δ|) * Real.exp (3 * ρ) - 2 * |δ| * Real.exp ρ) := by
  constructor
  · rw [nonPerpDetDelta_def]
    have hb1 : |δ * Real.sin (2 * α) + Real.cos (2 * α)| ≤ 1 + |δ| := by
      calc |δ * Real.sin (2 * α) + Real.cos (2 * α)|
          ≤ |δ| * |Real.sin (2 * α)| + |Real.cos (2 * α)| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |δ| * 1 + 1 := by gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = 1 + |δ| := by ring
    have hb2 : |Real.sin (2 * α) + 2 * δ * Real.sin α ^ 2| ≤ 1 + 2 * |δ| := by
      have hsq : Real.sin α ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)]
      have hterm : |2 * δ * Real.sin α ^ 2| = 2 * |δ| * Real.sin α ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg (Real.sin α))]
      calc |Real.sin (2 * α) + 2 * δ * Real.sin α ^ 2|
          ≤ |Real.sin (2 * α)| + 2 * |δ| * Real.sin α ^ 2 := by rw [← hterm]; exact abs_add_le _ _
        _ ≤ 1 + 2 * |δ| * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 1 + 2 * |δ| := by ring
    have hsc : |Real.sin φ' * Real.cos θ'| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one φ')).trans
        (Real.abs_cos_le_one θ')
    linarith [neg_mul_le_of_abs_le (Real.sinh_nonneg_iff.mpr hρ) (Real.abs_cos_le_one φ') hb1,
      neg_mul_le_of_abs_le (Real.cosh_pos ρ).le hsc hb2]
  · rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
      show (-2 : ℝ) * ρ = -((2 : ℕ) * ρ) by norm_num, Real.exp_neg, Real.exp_nat_mul,
      show (4 : ℝ) * ρ = (4 : ℕ) * ρ by norm_num, Real.exp_nat_mul,
      show (3 : ℝ) * ρ = (3 : ℕ) * ρ by norm_num, Real.exp_nat_mul]
    have he : Real.exp ρ ≠ 0 := Real.exp_ne_zero ρ
    field_simp [he]; ring

/-- Strict simplified exponential lower bound on $\Delta$ valid for all $\rho > 0$ and all $\delta
\in \mathbb{R}$ (`JMIV.tex` §4, lines 952–953). -/
theorem nonPerpDetDelta_gt_exp_sub {δ α ρ φ' θ' : ℝ} (hρ : 0 < ρ) :
    Real.exp ρ / 4 * (Real.exp ρ - (5 + 8 * |δ|)) < nonPerpDetDelta δ α ρ φ' θ' := by
  obtain ⟨hge, hexp⟩ := nonPerpDetDelta_ge_exp (δ := δ) (α := α) (φ' := φ') (θ' := θ') hρ.le
  have h1_lt : 1 < Real.exp (3 * ρ) := Real.one_lt_exp_iff.mpr (by positivity)
  have he_le : 2 * |δ| * Real.exp ρ ≤ 2 * |δ| * Real.exp (3 * ρ) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hid : Real.exp ρ / 4 * (Real.exp ρ - (5 + 8 * |δ|)) =
      Real.exp (-2 * ρ) / 4 * (Real.exp (4 * ρ) - (5 + 8 * |δ|) * Real.exp (3 * ρ)) := by
    rw [show (-2 : ℝ) * ρ = -((2 : ℕ) * ρ) by norm_num, Real.exp_neg, Real.exp_nat_mul,
      show (4 : ℝ) * ρ = (4 : ℕ) * ρ by norm_num, Real.exp_nat_mul,
      show (3 : ℝ) * ρ = (3 : ℕ) * ρ by norm_num, Real.exp_nat_mul]
    have he : Real.exp ρ ≠ 0 := Real.exp_ne_zero ρ
    field_simp [he]
  linarith [mul_lt_mul_of_pos_left
    (show Real.exp (4 * ρ) - (5 + 8 * |δ|) * Real.exp (3 * ρ) <
      Real.exp (4 * ρ) - 1 - (4 + 6 * |δ|) * Real.exp (3 * ρ) - 2 * |δ| * Real.exp ρ by linarith)
    (by positivity : 0 < Real.exp (-2 * ρ) / 4)]

/-- Whenever $\rho \ge \ln(5 + 8|\delta|)$, the system determinant $\Delta$ is strictly positive
(`JMIV.tex` §4, lines 953–955). -/
theorem nonPerpDetDelta_pos_of_log_le {δ α ρ φ' θ' : ℝ} (hρ : Real.log (5 + 8 * |δ|) ≤ ρ) :
    0 < nonPerpDetDelta δ α ρ φ' θ' := by
  have hlog_pos : 0 < Real.log (5 + 8 * |δ|) := Real.log_pos (by linarith [abs_nonneg δ])
  have hexp_ge : 5 + 8 * |δ| ≤ Real.exp ρ := by
    rw [← Real.exp_log (by positivity : 0 < 5 + 8 * |δ|)]; exact Real.exp_le_exp.mpr hρ
  exact lt_of_le_of_lt (mul_nonneg (by positivity) (by linarith))
    (nonPerpDetDelta_gt_exp_sub (lt_of_lt_of_le hlog_pos hρ))

/-! ### 2. Coordinate and point-level mirror uniqueness -/

private lemma nonPerp_diff_eq_zero_of_transformed {D δ α ρ φ θ ρ' φ' θ' : ℝ}
    (hD : 0 < D) (hρ : Real.log (5 + 8 * |δ|) ≤ ρ) (hρ' : 0 < ρ')
    (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) :
    ρ = ρ' ∧ Real.cos φ = Real.cos φ' ∧ Real.sin φ * Real.cos θ = Real.sin φ' * Real.cos θ' := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.log_pos (by linarith [abs_nonneg δ])) hρ
  set M := nonPerpSystemMatrix δ α ρ φ' θ'
  set v : Fin 3 → ℝ := ![nonPerpDiffA φ φ', nonPerpDiffB φ θ φ' θ', nonPerpDiffC φ θ φ' θ']
  have hv_ker : M *ᵥ v = 0 := nonPerpSystemMatrix_mulVec_eq_zero hD hρ_pos hρ' htrans
  have hdet_ne : M.det ≠ 0 :=
    (det_nonPerpSystemMatrix_eq δ α ρ φ' θ') ▸ (nonPerpDetDelta_pos_of_log_le hρ).ne'
  have hv_zero : v = 0 := by
    calc v = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne)]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = 0 := by rw [hv_ker, Matrix.mulVec_zero]
  exact ⟨nonPerp_rho_eq_of_transformed hD hρ_pos hρ' htrans,
    sub_eq_zero.mp (nonPerpDiffA_def φ φ' ▸ congrFun hv_zero 0),
    sub_eq_zero.mp (nonPerpDiffB_def φ θ φ' θ' ▸ congrFun hv_zero 1)⟩

/-- Prolate spheroidal coordinate recovery (`JMIV.tex` §4, line 955): for $\rho \ge \ln(5 +
8|\delta|)$, $\phi \in (0, \pi)$, $\phi' \in [0, \pi]$, and $\theta, \theta' \in [0, 2\pi]$,
`NonPerpTransformedEqs` implies $\rho = \rho'$, $\phi = \phi'$, and $\theta = \theta'$ or
$\theta' = 2\pi - \theta$. -/
theorem nonPerp_coords_eq_of_transformed {D δ α ρ φ θ ρ' φ' θ' : ℝ}
    (hD : 0 < D) (hρ : Real.log (5 + 8 * |δ|) ≤ ρ) (hρ' : 0 < ρ')
    (hφ : φ ∈ Ioo 0 Real.pi) (hφ' : φ' ∈ Icc 0 Real.pi)
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hθ' : θ' ∈ Icc 0 (2 * Real.pi))
    (htrans : NonPerpTransformedEqs D δ α (prolateSpheroidal D ρ φ θ)
      (prolateSpheroidal D ρ' φ' θ')) :
    ρ = ρ' ∧ φ = φ' ∧ (θ = θ' ∨ θ' = 2 * Real.pi - θ) := by
  obtain ⟨hρ_eq, hcos, hsin_cos⟩ := nonPerp_diff_eq_zero_of_transformed hD hρ hρ' htrans
  have hlog_pos : 0 < Real.log (5 + 8 * |δ|) := Real.log_pos (by linarith [abs_nonneg δ])
  obtain ⟨-, rfl⟩ := prolate_rho_phi_eq (lt_of_lt_of_le hlog_pos hρ).le hρ'.le
    ⟨hφ.1.le, hφ.2.le⟩ hφ' (congrArg Real.cosh hρ_eq) hcos
  exact ⟨hρ_eq, rfl, prolate_theta_eq_or_two_pi_sub hφ hθ hθ' hsin_cos⟩

/-- Coordinate-free mirror uniqueness for `NonPerpTransformedEqs` on $\mathbb{R}^3$ (including
points on the polar axis $\phi \in \{0, \pi\}$) whenever
$2 D \cosh(\ln(5 + 8|\delta|)) \le |\tilde{x} - (-D,0,0)| + |\tilde{x} - (D,0,0)|$. -/
theorem nonPerpTransformedEqs_eq_or_reflectZ {D δ α : ℝ} {xTilde yTilde : EuclideanSpace ℝ (Fin 3)}
    (hD : 0 < D) (hgate : 2 * D * Real.cosh (Real.log (5 + 8 * |δ|)) ≤
      dist xTilde (euclid3 (-D) 0 0) + dist xTilde (euclid3 D 0 0))
    (htrans : NonPerpTransformedEqs D δ α xTilde yTilde) :
    xTilde = yTilde ∨ xTilde = reflectZ yTilde := by
  have hlog_pos : 0 < Real.log (5 + 8 * |δ|) := Real.log_pos (by linarith [abs_nonneg δ])
  have hcosh_gt : 1 < Real.cosh (Real.log (5 + 8 * |δ|)) := Real.one_lt_cosh.mpr hlog_pos.ne'
  have hx_gt : 2 * D < dist xTilde (euclid3 (-D) 0 0) + dist xTilde (euclid3 D 0 0) :=
    lt_of_lt_of_le (by nlinarith) hgate
  have hy_gt : 2 * D < dist yTilde (euclid3 (-D) 0 0) + dist yTilde (euclid3 D 0 0) := by
    rwa [← htrans.range_eq]
  obtain ⟨θ, -, hx_eq⟩ := exists_prolateSpheroidal_eq hD hx_gt
  obtain ⟨θ', -, hy_eq⟩ := exists_prolateSpheroidal_eq hD hy_gt
  have hρ_nn : 0 ≤ prolateRho D xTilde := prolateRho_nonneg hD xTilde
  have hρ'_pos : 0 < prolateRho D yTilde := (prolateRho_pos_iff hD).mpr hy_gt
  have hρ_ge : Real.log (5 + 8 * |δ|) ≤ prolateRho D xTilde := by
    have hc : Real.cosh (Real.log (5 + 8 * |δ|)) ≤ Real.cosh (prolateRho D xTilde) := by
      rw [cosh_prolateRho hD xTilde]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    rwa [Real.cosh_le_cosh, abs_of_pos hlog_pos, abs_of_nonneg hρ_nn] at hc
  obtain ⟨hρ_eq, hcos, hsin_cos⟩ := nonPerp_diff_eq_zero_of_transformed hD hρ_ge hρ'_pos
    (by rwa [hx_eq, hy_eq] : NonPerpTransformedEqs D δ α _ _)
  have hres := prolateSpheroidal_eq_or_reflectZ (D := D) (θ := θ) (θ' := θ') hρ_nn hρ'_pos.le
    (prolatePhi_mem_Icc hD xTilde) (prolatePhi_mem_Icc hD yTilde)
    (congrArg Real.cosh hρ_eq) hcos hsin_cos
  rwa [hx_eq, hy_eq] at hres

/-- Point-level mirror uniqueness for `NonPerpKinematicEqs` (`JMIV.tex` §4, line 957): for all
$\delta, r, s \in \mathbb{R}$ (including $(r, s) = (0, 0)$), under the range gate
`2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤ bistaticRange δ s r x`,
`NonPerpKinematicEqs δ r s x y` holds iff $x$ avoids both antenna positions and $x = y$ or
$x = R_0(y)$. -/
theorem nonPerpKinematicEqs_iff_eq_or_reflectZ {δ r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hgate : 2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤
      bistaticRange δ s r x) :
    NonPerpKinematicEqs δ r s x y ↔
      x ≠ txTrajectory δ s ∧ x ≠ rxTrajectory r ∧ (x = y ∨ x = reflectZ y) := by
  refine ⟨fun hkin ↦ ⟨hkin.x_ne_tx, hkin.x_ne_rx, ?_⟩, ?_⟩
  · by_cases hrs : r = 0 ∧ s = 0
    · rcases hrs with ⟨rfl, rfl⟩; exact (nonPerpKinematicEqs_zero_zero_iff.mp hkin).2.2
    · have hD : 0 < nonPerpHalfFocalDist δ r s := nonPerpHalfFocalDist_pos_iff.mpr (by tauto)
      obtain ⟨α, hu₁, hu₂⟩ := nonPerp_exists_polar_angle δ r s
      set e := nonPerpCoordChange δ r s α
      have hgate' : 2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤
          dist (e x) (euclid3 (-nonPerpHalfFocalDist δ r s) 0 0) +
            dist (e x) (euclid3 (nonPerpHalfFocalDist δ r s) 0 0) := by
        rwa [← nonPerpCoordChange_txTrajectory hu₁ hu₂,
          ← nonPerpCoordChange_rxTrajectory hu₁ hu₂, e.dist_eq, e.dist_eq, ← bistaticRange_def]
      rcases nonPerpTransformedEqs_eq_or_reflectZ hD hgate'
          ((nonPerpKinematicEqs_iff_transformed hu₁ hu₂).mp hkin) with heq | hrefl
      · exact Or.inl (e.injective heq)
      · exact Or.inr (e.injective (by rwa [nonPerpCoordChange_reflectZ]))
  · rintro ⟨htx, hrx, rfl | rfl⟩
    · exact NonPerpKinematicEqs.refl htx hrx
    · exact NonPerpKinematicEqs.reflectZ_left
        (by simpa only [reflectZ_apply_apply] using
          reflectZ_ne_of_two_eq_zero (txTrajectory_apply_two δ s) htx)
        (by simpa only [reflectZ_apply_apply] using
          reflectZ_ne_of_two_eq_zero (rxTrajectory_apply_two r) hrx)

/-- Arbitrary-altitude mirror uniqueness for `KinematicEquationsAt` (`JMIV.tex` §3 line 389, §4
line 957): under the altitude-$h$ range gate, `KinematicEquationsAt δ h r s x y` holds iff $x$
avoids $\gamma_1(s)$ and $\gamma_2(r)$ and $x = y$ or $x = R_h(y)$. -/
theorem nonPerp_kinematicEquationsAt_iff_eq_or_reflectHorizontalPlane {δ h r s : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hgate : 2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤
      bistaticRangeAt δ h s r x) :
    KinematicEquationsAt δ h r s x y ↔
      x ≠ txTrajectoryAt δ h s ∧ x ≠ rxTrajectoryAt h r ∧
        (x = y ∨ x = reflectHorizontalPlane h y) := by
  rw [bistaticRangeAt_eq_bistaticRange_sub] at hgate
  rw [kinematicEquationsAt_iff_sub_height, ← nonPerpKinematicEqs_iff_kinematicEquations,
    nonPerpKinematicEqs_iff_eq_or_reflectZ hgate]
  have htx_iff : x - euclid3 0 0 h ≠ txTrajectory δ s ↔ x ≠ txTrajectoryAt δ h s := by
    refine not_congr ?_; rw [ext_iff_three, ext_iff_three]; simp [sub_eq_zero]
  have hrx_iff : x - euclid3 0 0 h ≠ rxTrajectory r ↔ x ≠ rxTrajectoryAt h r := by
    refine not_congr ?_; rw [ext_iff_three, ext_iff_three]; simp [sub_eq_zero]
  have hrefl_iff :
      x - euclid3 0 0 h = reflectZ (y - euclid3 0 0 h) ↔ x = reflectHorizontalPlane h y := by
    rw [ext_iff_three, ext_iff_three]
    simp only [PiLp.sub_apply, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero,
      reflectZ_apply_zero, reflectZ_apply_one, reflectZ_apply_two,
      reflectHorizontalPlane_apply_zero, reflectHorizontalPlane_apply_one,
      reflectHorizontalPlane_apply_two]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, by linarith⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, by linarith⟩⟩
  rw [htx_iff, hrx_iff, sub_left_inj, hrefl_iff]

/-! ### 3. Time-gated canonical relations, Bölker $\pi_L$-injectivity, and ROI design -/

private lemma cotangent_eq_mk_of_snd
    {z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hz : (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) = innerSL ℝ w) :
    z = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z.proj (innerSL ℝ w) :=
  CotangentBundle.ext rfl fun v ↦ DFunLike.congr_fun hz (v : EuclideanSpace ℝ (Fin 3))

/-- Exact characterization of $C_U^t \circ C_U$ under the Section 4 range gate (`JMIV.tex` §4,
line 957): $(z_1, z_2) \in C_U^t \circ C_U$ iff $z_1.\mathrm{proj} \in U$, $z_2$ lies in the image
of $\pi_R$, and $z_1 = z_2$ (diagonal) or $z_1 = \text{cotangentReflectZ}\;z_2$ (mirror artefact).
-/
theorem nonPerp_canonicalRelationOnROI_comp_iff {δ c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hgate : ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax, ∀ x ∈ U,
      2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤ bistaticRange δ s r x)
    {z₁ z₂ : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    (z₁, z₂) ∈ relComp (relTranspose (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
        (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U) ↔
      z₁.proj ∈ U ∧
        (∃ c : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U, projRight _ c = z₂) ∧
        (z₁ = z₂ ∨ z₁ = cotangentReflectZ z₂) := by
  set C := canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · obtain ⟨zM, -, hz₂_mem⟩ := mem_relComp_iff.mp hmem
    obtain ⟨hx₁U, -, s, hs, r, hr, ν, -, -, hkin, hz₁_cov, hz₂_cov⟩ :=
      (mem_relComp_canonicalRelationOnROI_iff hc₀).mp hmem
    have hkin' := (nonPerpKinematicEqs_iff_eq_or_reflectZ (hgate s hs r hr z₁.proj hx₁U)).mp
      (nonPerpKinematicEqs_iff_kinematicEquations.mpr hkin)
    have hz₁_mk := cotangent_eq_mk_of_snd hz₁_cov
    have hz₂_mk := cotangent_eq_mk_of_snd hz₂_cov
    refine ⟨hx₁U, ⟨⟨(zM, z₂), hz₂_mem⟩, projRight_apply _ _⟩, ?_⟩
    rcases hkin'.2.2 with hproj_eq | hproj_refl
    · left; rw [hz₁_mk, hz₂_mk, hproj_eq]
    · right; rw [hz₁_mk, hz₂_mk, cotangentReflectZ_mk_innerSL, hproj_refl, bornSpaceCovec_reflectZ]
  · rintro ⟨hz₁U, ⟨⟨⟨zM, z₂'⟩, hz₂_mem⟩, hpr⟩, hcases⟩
    obtain rfl : z₂' = z₂ := (projRight_apply _ ⟨(zM, z₂'), hz₂_mem⟩).symm.trans hpr
    have hdiag : (z₂', z₂') ∈ relComp (relTranspose C) C :=
      mem_relComp_iff.mpr ⟨zM, mem_relTranspose_iff.mpr hz₂_mem, hz₂_mem⟩
    rcases hcases with rfl | rfl
    · exact hdiag
    · obtain ⟨hz₂U, -, s, hs, r, hr, ν, hν, ht, hkin₂, hz₂_cov, -⟩ :=
        (mem_relComp_canonicalRelationOnROI_iff hc₀).mp hdiag
      obtain ⟨htx₂, hrx₂, -⟩ := kinematicEquations_iff.mp hkin₂
      have hmk : cotangentReflectZ z₂' = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (reflectZ z₂'.proj) (innerSL ℝ (reflectZ (bornSpaceCovec δ c₀ s r z₂'.proj ν))) := by
        rw [cotangent_eq_mk_of_snd hz₂_cov, cotangentReflectZ_mk_innerSL]
      refine (mem_relComp_canonicalRelationOnROI_iff hc₀).mpr ⟨hz₁U, hz₂U, s, hs, r, hr, ν, hν,
        by simpa only [cotangentReflectZ_proj, bistaticRange_reflectZ] using ht,
        by simpa only [cotangentReflectZ_proj] using KinematicEquations.reflectZ_left htx₂ hrx₂,
        ?_, hz₂_cov⟩
      rw [cotangentReflectZ_proj, bornSpaceCovec_reflectZ]; ext v
      exact congrArg
        (fun z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ↦
          (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v) hmk

/-- When the scene ROI $U$ lies strictly below the transceiver plane ($U \subseteq \{x_3 < 0\}$) and
satisfies the Section 4 range gate, $\pi_L \colon C_U \to T^*\mathcal{M}$ is globally injective
(`JMIV.tex` §1 line 308, §4 line 957). -/
theorem nonPerp_projLeft_injective_on_lowerHalfSpace {δ c₀ sMin sMax rMin rMax T : ℝ}
    (hc₀ : 0 < c₀) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ { x | x 2 < 0 })
    (hgate : ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax, ∀ x ∈ U,
      2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤ bistaticRange δ s r x) :
    Function.Injective (projLeft (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U)) := by
  intro c₁ c₂ hL
  obtain ⟨-, -, hkin⟩ := (projLeft_canonicalRelationOnROI_eq_iff hc₀).mp hL
  obtain ⟨hs, hr, -⟩ := mem_acquisitionManifold_iff.mp c₁.1.1.proj.2
  have hx₁U : c₁.1.2.proj ∈ U := ((mem_relComp_canonicalRelationOnROI_iff hc₀).mp
    (mem_relComp_iff.mpr ⟨c₁.1.1, mem_relTranspose_iff.mpr c₁.2, c₁.2⟩)).1
  have hx₂U : c₂.1.2.proj ∈ U := ((mem_relComp_canonicalRelationOnROI_iff hc₀).mp
    (mem_relComp_iff.mpr ⟨c₂.1.1, mem_relTranspose_iff.mpr c₂.2, c₂.2⟩)).1
  rcases ((nonPerpKinematicEqs_iff_eq_or_reflectZ
      (hgate (c₁.1.1.proj.1 0) hs (c₁.1.1.proj.1 1) hr c₁.1.2.proj hx₁U)).mp
      (nonPerpKinematicEqs_iff_kinematicEquations.mpr hkin)).2.2 with hx_eq | hx_refl
  · exact eq_of_projLeft_eq_of_space_proj_eq hL hx_eq
  · exact False.elim (ne_reflectZ_of_neg (hU hx₁U) (hU hx₂U) hx_refl)

/-- Under the lower-half-space ROI condition and Section 4 range gate, $C_U^t \circ C_U$ collapses
purely to the diagonal of $\pi_R(C_U)$, eliminating all imaging artefacts. -/
theorem nonPerp_canonicalRelationOnROI_comp_eq_diag {δ c₀ sMin sMax rMin rMax T : ℝ}
    (hc₀ : 0 < c₀) {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ { x | x 2 < 0 })
    (hgate : ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax, ∀ x ∈ U,
      2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤ bistaticRange δ s r x) :
    relComp (relTranspose (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
        (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U) =
      Set.range (fun c : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U ↦
        (projRight _ c, projRight _ c)) :=
  relComp_transpose_self_eq_diag_of_injective_projLeft
    (nonPerp_projLeft_injective_on_lowerHalfSpace hc₀ hU hgate)

private lemma dist_ge_of_two_le_neg {d : ℝ} (hd : 0 < d) {x p : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 ≤ -d) (hp : p 2 = 0) : d ≤ dist x p := by
  rw [dist_eq_sqrt_three, hp, sub_zero, ← Real.sqrt_sq hd.le]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0 - p 0), sq_nonneg (x 1 - p 1)])

private lemma nonPerpHalfFocalDist_le_of_abs_lt {δ r s ε : ℝ} (hε : 0 < ε)
    (hs : s ∈ Ioo (-ε) ε) (hr : r ∈ Ioo (-ε) ε) :
    nonPerpHalfFocalDist δ r s ≤ (|δ| + 2) * ε := by
  rw [nonPerpHalfFocalDist_def, ← Real.sqrt_sq (by positivity : 0 ≤ (|δ| + 2) * ε)]
  have hsub : |δ * s - r| ≤ (|δ| + 1) * ε := by
    calc |δ * s - r| ≤ |δ| * |s| + |r| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |δ| * ε + ε := add_le_add
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (abs_nonneg δ))
          (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
      _ = (|δ| + 1) * ε := by ring
  exact Real.sqrt_le_sqrt
    (by nlinarith [hs.1, hs.2, (abs_le.mp hsub).1, (abs_le.mp hsub).2, abs_nonneg δ, sq_nonneg ε])

private lemma bistaticRange_le_of_norm_le {δ r s ε R : ℝ} (hε : 0 < ε)
    (hs : s ∈ Ioo (-ε) ε) (hr : r ∈ Ioo (-ε) ε) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ R) :
    bistaticRange δ s r x ≤ 2 * R + 2 * ε * (|δ| + 2) := by
  rw [bistaticRange_def]
  have htx_norm : ‖txTrajectory δ s‖ ≤ 2 * ε * (|δ| + 1) := by
    rw [norm_eq_sqrt_three, txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two,
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ε * (|δ| + 1))]
    have hs_sq : s ^ 2 ≤ ε ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 : (2 * s * δ) ^ 2 + (2 * s) ^ 2 + 0 ^ 2 = 4 * s ^ 2 * (|δ| ^ 2 + 1) := by
      rw [sq_abs]; ring
    exact Real.sqrt_le_sqrt (by
      nlinarith [mul_le_mul_of_nonneg_right hs_sq (by positivity : 0 ≤ 4 * (|δ| ^ 2 + 1)),
        abs_nonneg δ, sq_nonneg ε])
  have hrx_norm : ‖rxTrajectory r‖ ≤ 2 * ε := by
    rw [norm_eq_sqrt_three, rxTrajectory_apply_zero, rxTrajectory_apply_one, rxTrajectory_apply_two,
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ε)]
    exact Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2])
  linarith [dist_eq_norm x (txTrajectory δ s) ▸ (norm_sub_le x _).trans (add_le_add hx htx_norm),
    dist_eq_norm x (rxTrajectory r) ▸ (norm_sub_le x _).trans (add_le_add hx hrx_norm)]

private lemma exists_lift_canonicalRelationOnROI {δ c₀ sMin sMax rMin rMax T s r : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hx : x ∈ U) (hs : s ∈ Ioo sMin sMax) (hr : r ∈ Ioo rMin rMax)
    (ht : bistaticRange δ s r x / c₀ ∈ Ioo 0 T)
    (htx : x ≠ txTrajectory δ s) (hrx : x ≠ rxTrajectory r) :
    ∃ c : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U,
      projRight _ c = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x
        (innerSL ℝ (bornSpaceCovec δ c₀ s r x 1)) := by
  let zX : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (innerSL ℝ (bornSpaceCovec δ c₀ s r x 1))
  obtain ⟨zM, -, hzM⟩ := mem_relComp_iff.mp ((mem_relComp_canonicalRelationOnROI_iff hc₀).mpr
    ⟨hx, hx, s, hs, r, hr, 1, one_ne_zero, ht, KinematicEquations.refl htx hrx, rfl, rfl⟩ :
    (zX, zX) ∈ relComp (relTranspose (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
      (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
  exact ⟨⟨(zM, zX), hzM⟩, projRight_apply _ _⟩

/-- Converse ROI aperture and temporal-window design theorem (`JMIV.tex` §1, line 308): for any wave
speed $c_0 > 0$, any slope $\delta \in \mathbb{R}$, and any nonempty bounded scene ROI $U$ strictly
separated below the transceiver plane ($\forall x \in U,\; x_3 \le -d < 0$ and $\|x\| \le R$), there
exist slow-time apertures $s_{\min} < s_{\max}$, $r_{\min} < r_{\max}$ and recording duration
$T > 0$ such that every $x \in U$ and $(s, r)$ in the aperture lifts into $C_U$, $C_U$ is nonempty,
$\pi_L \colon C_U \to T^*\mathcal{M}$ is globally injective, and $C_U^t \circ C_U$ reduces strictly
to the diagonal of $\pi_R(C_U)$. -/
theorem nonPerp_roi_aperture_design_artefact_free {δ c₀ : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU_ne : U.Nonempty)
    (hU_bdd : ∃ d > 0, ∃ R > 0, ∀ x ∈ U, x 2 ≤ -d ∧ ‖x‖ ≤ R) :
    ∃ sMin sMax rMin rMax T : ℝ, sMin < sMax ∧ rMin < rMax ∧ 0 < T ∧
      (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U).Nonempty ∧
      (∀ x ∈ U, ∀ s ∈ Ioo sMin sMax, ∀ r ∈ Ioo rMin rMax,
        ∃ c : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U,
          projRight _ c = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x
            (innerSL ℝ (bornSpaceCovec δ c₀ s r x 1))) ∧
      Function.Injective (projLeft (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U)) ∧
      relComp (relTranspose (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
          (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U) =
        Set.range (fun c : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U ↦
          (projRight _ c, projRight _ c)) := by
  obtain ⟨d, hd, R, hR, hU⟩ := hU_bdd
  set K := Real.cosh (Real.log (5 + 8 * |δ|))
  have hK : 0 < K := Real.cosh_pos _
  set ε := d / ((|δ| + 2) * K)
  have hε : 0 < ε := div_pos hd (by positivity)
  set T := (2 * R + 2 * ε * (|δ| + 2)) / c₀ + 1
  have hU_neg : U ⊆ { x | x 2 < 0 } := fun x hx ↦ by
    rw [Set.mem_ofPred_eq]; linarith [(hU x hx).1]
  have hgate : ∀ s ∈ Ioo (-ε) ε, ∀ r ∈ Ioo (-ε) ε, ∀ x ∈ U,
      2 * nonPerpHalfFocalDist δ r s * K ≤ bistaticRange δ s r x := by
    intro s hs r hr x hx
    have hD_le := nonPerpHalfFocalDist_le_of_abs_lt (δ := δ) hε hs hr
    have hd_tx := dist_ge_of_two_le_neg hd (hU x hx).1 (txTrajectory_apply_two δ s)
    have hd_rx := dist_ge_of_two_le_neg hd (hU x hx).1 (rxTrajectory_apply_two r)
    calc 2 * nonPerpHalfFocalDist δ r s * K ≤ 2 * ((|δ| + 2) * ε) * K := by gcongr
      _ = 2 * d := by dsimp only [ε]; field_simp [hK.ne', (show |δ| + 2 ≠ 0 by positivity)]
      _ ≤ bistaticRange δ s r x := by rw [bistaticRange_def]; linarith
  have hlift : ∀ x ∈ U, ∀ s ∈ Ioo (-ε) ε, ∀ r ∈ Ioo (-ε) ε,
      ∃ c : canonicalRelationOnROI δ c₀ (-ε) ε (-ε) ε T U,
        projRight _ c = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x
          (innerSL ℝ (bornSpaceCovec δ c₀ s r x 1)) := by
    intro x hx s hs r hr
    obtain ⟨hx2, hxR⟩ := hU x hx
    have hd_tx := dist_ge_of_two_le_neg hd hx2 (txTrajectory_apply_two δ s)
    have hd_rx := dist_ge_of_two_le_neg hd hx2 (rxTrajectory_apply_two r)
    have hdiv := div_le_div_of_nonneg_right
      (bistaticRange_le_of_norm_le (δ := δ) hε hs hr hxR) hc₀.le
    exact exists_lift_canonicalRelationOnROI hc₀ hx hs hr
      ⟨by rw [bistaticRange_def]; exact div_pos (by linarith) hc₀, by dsimp only [T]; linarith⟩
      (fun heq ↦ by rw [heq, dist_self] at hd_tx; linarith)
      (fun heq ↦ by rw [heq, dist_self] at hd_rx; linarith)
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨c₀_wit, -⟩ := hlift x₀ hx₀ 0 ⟨by linarith, hε⟩ 0 ⟨by linarith, hε⟩
  exact ⟨-ε, ε, -ε, ε, T, by linarith, by linarith, by positivity, ⟨c₀_wit.1, c₀_wit.2⟩, hlift,
    nonPerp_projLeft_injective_on_lowerHalfSpace hc₀ hU_neg hgate,
    nonPerp_canonicalRelationOnROI_comp_eq_diag hc₀ hU_neg hgate⟩

/-- Joint non-vacuity across all four §5 benchmark intersection angles
$\beta \in \{\pi / 6, \pi / 3, \pi / 2, 2\pi / 3\}$ ($30^\circ, 60^\circ, 90^\circ, 120^\circ$,
spanning $\delta > 0$, $\delta = 0$, and $\delta < 0$) at physical wave speed
$c_0 = 299792458\;\mathrm{m/s}$: on the explicit open 3D scene box
$U = (-1, 1) \times (-1, 1) \times (-6, -4) \subseteq \{x_3 < 0\}$ with aperture
$(-1/20, 1/20)^2$ and $T = 1$, $\sin \beta \ne 0$, $C_U$ is nonempty, and $\pi_L$ is globally
injective. -/
theorem nonPerp_four_angles_joint_nonvacuity {β : ℝ}
    (hβ : β ∈ ({Real.pi / 6, Real.pi / 3, Real.pi / 2, 2 * Real.pi / 3} : Set ℝ)) :
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      { x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 ∧ x 2 ∈ Ioo (-6) (-4) }
    Real.sin β ≠ 0 ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ { x | x 2 < 0 } ∧
      (canonicalRelationOnROI (Real.cot β) 299792458 (-1 / 20) (1 / 20) (-1 / 20) (1 / 20) 1
        U).Nonempty ∧
      Function.Injective (projLeft
        (canonicalRelationOnROI (Real.cot β) 299792458 (-1 / 20) (1 / 20) (-1 / 20) (1 / 20) 1
          U)) := by
  dsimp only
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    { x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 ∧ x 2 ∈ Ioo (-6) (-4) }
  have hsqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt : √3 < 2 := by nlinarith [hsqrt3_sq, Real.sqrt_nonneg 3]
  have hsqrt3_gt : 1 < √3 := by nlinarith [hsqrt3_sq, Real.sqrt_nonneg 3]
  have hβ_props : Real.sin β ≠ 0 ∧ |Real.cot β| ≤ 2 := by
    rcases hβ with rfl | rfl | rfl | rfl
    · refine ⟨by rw [Real.sin_pi_div_six]; norm_num, ?_⟩
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six,
        show √3 / 2 / (1 / 2) = √3 by ring, abs_of_nonneg (Real.sqrt_nonneg 3)]
      exact hsqrt3_lt.le
    · refine ⟨by rw [Real.sin_pi_div_three]; positivity, ?_⟩
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three,
        show (1 / 2) / (√3 / 2) = 1 / √3 by field_simp, abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · refine ⟨by rw [Real.sin_pi_div_two]; norm_num, ?_⟩
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, abs_zero]; norm_num
    · have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      refine ⟨by rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]; positivity, ?_⟩
      rw [Real.cot_eq_cos_div_sin, h23, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three,
        show -(1 / 2) / (√3 / 2) = -(1 / √3) by field_simp, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)))
  have hx₀_mem : euclid3 0 0 (-5) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      mem_Ioo]; norm_num
  have hU_sub : U ⊆ { x | x 2 < 0 } := fun x hx ↦ by rw [Set.mem_ofPred_eq]; linarith [hx.2.2.2]
  set δ := Real.cot β
  have hK_le : Real.cosh (Real.log (5 + 8 * |δ|)) ≤ 11 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity : 0 < 5 + 8 * |δ|)]
    linarith [hβ_props.2, inv_le_one_of_one_le₀ (by linarith [abs_nonneg δ] : 1 ≤ 5 + 8 * |δ|)]
  have hgate : ∀ s ∈ Ioo (-1 / 20 : ℝ) (1 / 20), ∀ r ∈ Ioo (-1 / 20 : ℝ) (1 / 20), ∀ x ∈ U,
      2 * nonPerpHalfFocalDist δ r s * Real.cosh (Real.log (5 + 8 * |δ|)) ≤
        bistaticRange δ s r x := by
    intro s hs r hr x hx
    have hD_le : nonPerpHalfFocalDist δ r s ≤ 1 / 5 :=
      (nonPerpHalfFocalDist_le_of_abs_lt (by norm_num) ⟨by linarith [hs.1], hs.2⟩
        ⟨by linarith [hr.1], hr.2⟩).trans (by linarith [hβ_props.2])
    have hd_tx := dist_ge_of_two_le_neg (d := 4) (by norm_num) hx.2.2.2.le
      (txTrajectory_apply_two δ s)
    have hd_rx := dist_ge_of_two_le_neg (d := 4) (by norm_num) hx.2.2.2.le
      (rxTrajectory_apply_two r)
    rw [bistaticRange_def]
    nlinarith [(Real.cosh_pos (Real.log (5 + 8 * |δ|))).le, nonPerpHalfFocalDist_nonneg δ r s]
  have hd0 : bistaticRange δ 0 0 (euclid3 0 0 (-5)) = 10 := by
    rw [bistaticRange_def, dist_txTrajectory_eq_sqrt, dist_rxTrajectory_eq_sqrt]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]
    have h25 : √25 = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h25]
  obtain ⟨c, -⟩ := exists_lift_canonicalRelationOnROI (δ := δ) (c₀ := 299792458)
    (sMin := -1 / 20) (sMax := 1 / 20) (rMin := -1 / 20) (rMax := 1 / 20) (T := 1)
    (by norm_num) hx₀_mem (s := 0) (by norm_num) (r := 0) (by norm_num) (by rw [hd0]; norm_num)
    (fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h)
    (fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h)
  exact ⟨hβ_props.1, hU_open, ⟨euclid3 0 0 (-5), hx₀_mem⟩, hU_sub, ⟨c.1, c.2⟩,
    nonPerp_projLeft_injective_on_lowerHalfSpace (by norm_num) hU_sub hgate⟩

end Papers.arxiv_2503_11323
