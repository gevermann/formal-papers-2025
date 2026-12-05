module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Two-Story Seismic Shear Frame Mechanics, Modal Damping, and Sensitivities

Formalization of the two-story seismic shear frame model (Section 5.2) and its analytical design
sensitivities (Appendix A.3) from Mordechay Buzaglo and Nicolò Pollini, *First-order equivalent
static loads for dynamic response structural optimization* (`arXiv:2508.07222v1`), proved under
standard Lean axioms.

## Main declarations

- **Cross-sectional and column stiffness mechanics**: `Papers.arxiv_2508_07222.circularArea`,
  `Papers.arxiv_2508_07222.circularMomentOfInertia`,
  `Papers.arxiv_2508_07222.shearColumnStiffness`,
  `Papers.arxiv_2508_07222.hasDerivAt_circularArea`,
  `Papers.arxiv_2508_07222.hasDerivAt_circularMomentOfInertia`,
  `Papers.arxiv_2508_07222.hasDerivAt_shearColumnStiffness`.
- **Global matrices, seismic load, drift, and volume objective**:
  `Papers.arxiv_2508_07222.shearStiffnessMatrix`,
  `Papers.arxiv_2508_07222.shearMassMatrix`,
  `Papers.arxiv_2508_07222.shearInfluenceVec`, `Papers.arxiv_2508_07222.seismicLoad`,
  `Papers.arxiv_2508_07222.shearDriftMatrix`, `Papers.arxiv_2508_07222.interStoryDrift`,
  `Papers.arxiv_2508_07222.shearVolumeObj`, `Papers.arxiv_2508_07222.shearDriftCon`,
  `Papers.arxiv_2508_07222.posDef_shearMassMatrix`,
  `Papers.arxiv_2508_07222.posDef_shearStiffnessMatrix`,
  `Papers.arxiv_2508_07222.strictConvexOn_shearVolumeObj`,
  `Papers.arxiv_2508_07222.contDiff_shearVolumeObj`, and Section 5.2 constants
  (`Papers.arxiv_2508_07222.shearMassVal`, `Papers.arxiv_2508_07222.shearYoungModulus`,
  `Papers.arxiv_2508_07222.shearStoryHeight`,
  `Papers.arxiv_2508_07222.shearDampingRatioVal`, `Papers.arxiv_2508_07222.shearXMin`,
  `Papers.arxiv_2508_07222.shearXMax`, `Papers.arxiv_2508_07222.shearDriftMax`).
- **Modal eigenproblem, natural frequencies, and Rayleigh damping**:
  `Papers.arxiv_2508_07222.shearDiscriminant`, `Papers.arxiv_2508_07222.shearFreqSq₁`,
  `Papers.arxiv_2508_07222.shearFreqSq₂`, `Papers.arxiv_2508_07222.shearOmega₁`,
  `Papers.arxiv_2508_07222.shearOmega₁_def`, `Papers.arxiv_2508_07222.shearOmega₂`,
  `Papers.arxiv_2508_07222.shearOmega₂_def`, `Papers.arxiv_2508_07222.shearMode₁`,
  `Papers.arxiv_2508_07222.shearMode₂`, `Papers.arxiv_2508_07222.shearOmega₁_pos`,
  `Papers.arxiv_2508_07222.shearOmega₁_lt_shearOmega₂`,
  `Papers.arxiv_2508_07222.shearOmega₁_sq`, `Papers.arxiv_2508_07222.shearOmega₂_sq`,
  `Papers.arxiv_2508_07222.isPencilEigenpair_shearMode₁`,
  `Papers.arxiv_2508_07222.isPencilEigenpair_shearMode₂`,
  `Papers.arxiv_2508_07222.shearMode₁_mass_norm`,
  `Papers.arxiv_2508_07222.shearMode₂_mass_norm`,
  `Papers.arxiv_2508_07222.shearMode_mass_ortho`,
  `Papers.arxiv_2508_07222.exists_shearEigenvec_iff`,
  `Papers.arxiv_2508_07222.exists_isPencilEigenpair_shear_iff`,
  `Papers.arxiv_2508_07222.rayleighDampingRatio`,
  `Papers.arxiv_2508_07222.rayleighAlphaM`, `Papers.arxiv_2508_07222.rayleighAlphaK`,
  `Papers.arxiv_2508_07222.existsUnique_rayleighCoeff`,
  `Papers.arxiv_2508_07222.shearDampingMatrix`,
  `Papers.arxiv_2508_07222.posDef_shearDampingMatrix`,
  `Papers.arxiv_2508_07222.posSemidef_shearDampingMatrix`, and pointwise smoothness
  (`ContDiffAt ℝ ⊤`) on `{x | 0 < x 0 ∧ 0 < x 1}`.
- **Sensitivities and Section 5.2 benchmark**:
  `Papers.arxiv_2508_07222.fderiv_interStoryDrift`,
  `Papers.arxiv_2508_07222.fderiv_shearMassMatrix`,
  `Papers.arxiv_2508_07222.fderiv_seismicLoad`,
  `Papers.arxiv_2508_07222.fderiv_shearStiffnessMatrix_zero`,
  `Papers.arxiv_2508_07222.fderiv_shearStiffnessMatrix_one`,
  `Papers.arxiv_2508_07222.fderiv_rayleighDampingMatrix_general`,
  `Papers.arxiv_2508_07222.fderiv_shearDampingMatrix`,
  `Papers.arxiv_2508_07222.fderiv_rayleighAlphaM`,
  `Papers.arxiv_2508_07222.fderiv_rayleighAlphaK`,
  `Papers.arxiv_2508_07222.fderiv_shearRayleighAlphaM`,
  `Papers.arxiv_2508_07222.fderiv_shearRayleighAlphaK`,
  `Papers.arxiv_2508_07222.fderiv_pencilFreq_eq`,
  `Papers.arxiv_2508_07222.fderiv_shearOmega₁`,
  `Papers.arxiv_2508_07222.fderiv_shearOmega₂`, and
  `Papers.arxiv_2508_07222.shearFrame_section5_2_benchmark`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2508.07222v1`),
Section 5.2 and Appendix A.3:
- `\label{eq:inertia_term}`,
  `\label{eq:stiffness_diff}`: cross-sectional area, moment of inertia, and column stiffness.
- `\label{eq:earthquakeforce}`,
  `\label{eq:dynoptform_example2}`: stiffness, mass, seismic load, drift, and volume objective.
- `\label{eq:damping_matrix}`,
  `\label{eq:rayleighcoeff}`: modal eigenproblem, natural frequencies, and Rayleigh damping.
- `\label{eq:driftsen}`, `\label{eq:omega_diff}`: analytical design sensitivities.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_07222

open Filter PaperLib Topology
open scoped Matrix

/-! ### 1. Cross-Sectional and Column Stiffness Mechanics -/

/-- Area $\pi d^2 / 4$ of a circular column cross-section of diameter $d$. -/
def circularArea (d : ℝ) : ℝ := Real.pi * d ^ 2 / 4
theorem circularArea_def (d : ℝ) : circularArea d = Real.pi * d ^ 2 / 4 := by
  unfold circularArea; rfl
@[simp, grind =] theorem circularArea_zero : circularArea 0 = 0 := by simp [circularArea_def]
@[simp, grind =] theorem circularArea_neg (d : ℝ) : circularArea (-d) = circularArea d := by
  rw [circularArea_def, circularArea_def]; ring

/-- Nonnegativity of `Papers.arxiv_2508_07222.circularArea`. -/
theorem circularArea_nonneg (d : ℝ) : 0 ≤ circularArea d := by rw [circularArea_def]; positivity

/-- Strict positivity of `Papers.arxiv_2508_07222.circularArea` for `0 < d`. -/
theorem circularArea_pos {d : ℝ} (hd : 0 < d) : 0 < circularArea d := by
  rw [circularArea_def]; positivity

/-- Smoothness of `Papers.arxiv_2508_07222.circularArea` on `ℝ`. -/
theorem contDiff_circularArea : ContDiff ℝ ⊤ circularArea := by
  rw [funext circularArea_def]; fun_prop

/-- Exact derivative $\frac{d}{dd}(\pi d^2 / 4) = \pi d / 2$ of
`Papers.arxiv_2508_07222.circularArea`. -/
theorem hasDerivAt_circularArea (d : ℝ) : HasDerivAt circularArea (Real.pi * d / 2) d := by
  rw [funext circularArea_def]
  convert ((hasDerivAt_pow 2 d).const_mul Real.pi).div_const 4 using 1; ring
@[simp, grind =] theorem deriv_circularArea (d : ℝ) : deriv circularArea d = Real.pi * d / 2 :=
  (hasDerivAt_circularArea d).deriv

/-- Area moment of inertia $I(d) = \pi d^4 / 64$ of a circular cross-section. -/
def circularMomentOfInertia (d : ℝ) : ℝ := Real.pi * d ^ 4 / 64
theorem circularMomentOfInertia_def (d : ℝ) :
    circularMomentOfInertia d = Real.pi * d ^ 4 / 64 := by
  unfold circularMomentOfInertia; rfl
@[simp, grind =] theorem circularMomentOfInertia_zero : circularMomentOfInertia 0 = 0 := by
  simp [circularMomentOfInertia_def]
@[simp, grind =] theorem circularMomentOfInertia_neg (d : ℝ) :
    circularMomentOfInertia (-d) = circularMomentOfInertia d := by
  rw [circularMomentOfInertia_def, circularMomentOfInertia_def]; ring

/-- Nonnegativity of `Papers.arxiv_2508_07222.circularMomentOfInertia`. -/
theorem circularMomentOfInertia_nonneg (d : ℝ) : 0 ≤ circularMomentOfInertia d := by
  rw [circularMomentOfInertia_def]; positivity

/-- Strict positivity of `Papers.arxiv_2508_07222.circularMomentOfInertia` for `0 < d`. -/
theorem circularMomentOfInertia_pos {d : ℝ} (hd : 0 < d) : 0 < circularMomentOfInertia d := by
  rw [circularMomentOfInertia_def]; positivity

/-- Smoothness of `Papers.arxiv_2508_07222.circularMomentOfInertia` on `ℝ`. -/
theorem contDiff_circularMomentOfInertia : ContDiff ℝ ⊤ circularMomentOfInertia := by
  rw [funext circularMomentOfInertia_def]; fun_prop

/-- Exact derivative $\frac{d}{dd}(\pi d^4 / 64) = \pi d^3 / 16$ of
`Papers.arxiv_2508_07222.circularMomentOfInertia`. -/
theorem hasDerivAt_circularMomentOfInertia (d : ℝ) :
    HasDerivAt circularMomentOfInertia (Real.pi * d ^ 3 / 16) d := by
  rw [funext circularMomentOfInertia_def]
  convert ((hasDerivAt_pow 4 d).const_mul Real.pi).div_const 64 using 1; ring
@[simp, grind =] theorem deriv_circularMomentOfInertia (d : ℝ) :
    deriv circularMomentOfInertia d = Real.pi * d ^ 3 / 16 :=
  (hasDerivAt_circularMomentOfInertia d).deriv

/-- Lateral bending stiffness $k(d) = 3 E I(d) / L^3$ of a circular shear-frame column. -/
def shearColumnStiffness (E L d : ℝ) : ℝ := 3 * E * circularMomentOfInertia d / L ^ 3
theorem shearColumnStiffness_def (E L d : ℝ) :
    shearColumnStiffness E L d = 3 * E * circularMomentOfInertia d / L ^ 3 := by
  unfold shearColumnStiffness; rfl
@[simp, grind =] theorem shearColumnStiffness_zero_diam (E L : ℝ) :
    shearColumnStiffness E L 0 = 0 := by simp [shearColumnStiffness_def]
@[simp, grind =] theorem shearColumnStiffness_zero_modulus (L d : ℝ) :
    shearColumnStiffness 0 L d = 0 := by simp [shearColumnStiffness_def]

/-- Nonnegativity of `Papers.arxiv_2508_07222.shearColumnStiffness` when `0 ≤ E` and `0 ≤ L`. -/
theorem shearColumnStiffness_nonneg {E L : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L) (d : ℝ) :
    0 ≤ shearColumnStiffness E L d := by
  rw [shearColumnStiffness_def]; have hI := circularMomentOfInertia_nonneg d; positivity

/-- Strict positivity of `Papers.arxiv_2508_07222.shearColumnStiffness` when `0 < E`, `0 < L`,
`0 < d`. -/
theorem shearColumnStiffness_pos {E L d : ℝ} (hE : 0 < E) (hL : 0 < L) (hd : 0 < d) :
    0 < shearColumnStiffness E L d := by
  rw [shearColumnStiffness_def]; have hI := circularMomentOfInertia_pos hd; positivity

/-- Smoothness of `Papers.arxiv_2508_07222.shearColumnStiffness E L` in diameter. -/
theorem contDiff_shearColumnStiffness (E L : ℝ) : ContDiff ℝ ⊤ (shearColumnStiffness E L) := by
  have hEq : shearColumnStiffness E L = fun d ↦ (3 * E / L ^ 3) * circularMomentOfInertia d := by
    ext d; rw [shearColumnStiffness_def]; ring
  rw [hEq]; exact contDiff_const.mul contDiff_circularMomentOfInertia

/-- Exact diameter derivative $\frac{\partial k}{\partial d} = \frac{3 E}{L^3} \frac{\pi d^3}{16}$
of `Papers.arxiv_2508_07222.shearColumnStiffness`. -/
theorem hasDerivAt_shearColumnStiffness (E L d : ℝ) :
    HasDerivAt (shearColumnStiffness E L) ((3 * E / L ^ 3) * (Real.pi * d ^ 3 / 16)) d := by
  have hEq : shearColumnStiffness E L = fun y ↦ (3 * E / L ^ 3) * circularMomentOfInertia y := by
    ext y; rw [shearColumnStiffness_def]; ring
  rw [hEq]; exact (hasDerivAt_circularMomentOfInertia d).const_mul (3 * E / L ^ 3)
@[simp, grind =] theorem deriv_shearColumnStiffness (E L d : ℝ) :
    deriv (shearColumnStiffness E L) d = (3 * E / L ^ 3) * (Real.pi * d ^ 3 / 16) :=
  (hasDerivAt_shearColumnStiffness E L d).deriv

/-! ### 2. Two-Story Shear Frame Global Matrices, Seismic Load, Drift, and Volume Objective -/

/-- Global $2 \times 2$ stiffness matrix $\mathbf{K}(\mathbf{x})$ of the two-story shear frame. -/
def shearStiffnessMatrix (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  Matrix.of ![![2 * k₁ + 2 * k₂, -2 * k₂], ![-2 * k₂, 2 * k₂]]
theorem shearStiffnessMatrix_def (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearStiffnessMatrix E₁ E₂ L₁ L₂ x =
      let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      Matrix.of ![![2 * k₁ + 2 * k₂, -2 * k₂], ![-2 * k₂, 2 * k₂]] := by
  unfold shearStiffnessMatrix; rfl
@[simp, grind =] theorem shearStiffnessMatrix_apply_zero_zero (E₁ E₂ L₁ L₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : shearStiffnessMatrix E₁ E₂ L₁ L₂ x 0 0 =
      2 * shearColumnStiffness E₁ L₁ (x 0) + 2 * shearColumnStiffness E₂ L₂ (x 1) := by
  simp [shearStiffnessMatrix_def]
@[simp, grind =] theorem shearStiffnessMatrix_apply_zero_one (E₁ E₂ L₁ L₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearStiffnessMatrix E₁ E₂ L₁ L₂ x 0 1 = -2 * shearColumnStiffness E₂ L₂ (x 1) := by
  simp [shearStiffnessMatrix_def]
@[simp, grind =] theorem shearStiffnessMatrix_apply_one_zero (E₁ E₂ L₁ L₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearStiffnessMatrix E₁ E₂ L₁ L₂ x 1 0 = -2 * shearColumnStiffness E₂ L₂ (x 1) := by
  simp [shearStiffnessMatrix_def]
@[simp, grind =] theorem shearStiffnessMatrix_apply_one_one (E₁ E₂ L₁ L₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shearStiffnessMatrix E₁ E₂ L₁ L₂ x 1 1 = 2 * shearColumnStiffness E₂ L₂ (x 1) := by
  simp [shearStiffnessMatrix_def]

/-- Quadratic-form identity
$v^\top \mathbf{K}(\mathbf{x}) v = 2 k_1 v_0^2 + 2 k_2 (v_1 - v_0)^2$. -/
theorem dotProduct_shearStiffnessMatrix_mulVec (E₁ E₂ L₁ L₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (shearStiffnessMatrix E₁ E₂ L₁ L₂ x *ᵥ v) =
      2 * shearColumnStiffness E₁ L₁ (x 0) * (v 0) ^ 2 +
        2 * shearColumnStiffness E₂ L₂ (x 1) * (v 1 - v 0) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, shearStiffnessMatrix_apply_zero_zero,
    shearStiffnessMatrix_apply_zero_one, shearStiffnessMatrix_apply_one_zero,
    shearStiffnessMatrix_apply_one_one]; ring

/-- Symmetry of `Papers.arxiv_2508_07222.shearStiffnessMatrix`. -/
theorem isSymm_shearStiffnessMatrix (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (shearStiffnessMatrix E₁ E₂ L₁ L₂ x).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Positive definiteness of `Papers.arxiv_2508_07222.shearStiffnessMatrix` for positive
parameters. -/
theorem posDef_shearStiffnessMatrix {E₁ E₂ L₁ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) : (shearStiffnessMatrix E₁ E₂ L₁ L₂ x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_shearStiffnessMatrix E₁ E₂ L₁ L₂ x), fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_shearStiffnessMatrix_mulVec]
  have hk₁ := shearColumnStiffness_pos hE₁ hL₁ hx₀; have hk₂ := shearColumnStiffness_pos hE₂ hL₂ hx₁
  by_cases hv₀ : v 0 = 0
  · have hv₁ : v 1 ≠ 0 := fun hv₁ ↦ hv (funext <| Fin.forall_fin_two.mpr ⟨hv₀, hv₁⟩)
    have hsq : 0 < (v 1 - v 0) ^ 2 := by rw [hv₀, sub_zero]; positivity
    nlinarith
  · nlinarith [sq_pos_of_ne_zero hv₀, sq_nonneg (v 1 - v 0)]

/-- Lumped $2 \times 2$ diagonal mass matrix $\mathbf{M} = \mathrm{diag}(m_1, m_2)$. -/
def shearMassMatrix (m₁ m₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![m₁, m₂]
theorem shearMassMatrix_def (m₁ m₂ : ℝ) : shearMassMatrix m₁ m₂ = Matrix.diagonal ![m₁, m₂] := by
  unfold shearMassMatrix; rfl
@[simp, grind =] theorem shearMassMatrix_apply_zero_zero (m₁ m₂ : ℝ) :
    shearMassMatrix m₁ m₂ 0 0 = m₁ := by simp [shearMassMatrix_def]
@[simp, grind =] theorem shearMassMatrix_apply_zero_one (m₁ m₂ : ℝ) :
    shearMassMatrix m₁ m₂ 0 1 = 0 := by simp [shearMassMatrix_def]
@[simp, grind =] theorem shearMassMatrix_apply_one_zero (m₁ m₂ : ℝ) :
    shearMassMatrix m₁ m₂ 1 0 = 0 := by simp [shearMassMatrix_def]
@[simp, grind =] theorem shearMassMatrix_apply_one_one (m₁ m₂ : ℝ) :
    shearMassMatrix m₁ m₂ 1 1 = m₂ := by simp [shearMassMatrix_def]

/-- Symmetry of `Papers.arxiv_2508_07222.shearMassMatrix`. -/
theorem isSymm_shearMassMatrix (m₁ m₂ : ℝ) : (shearMassMatrix m₁ m₂).IsSymm := by
  rw [shearMassMatrix_def]; exact Matrix.isSymm_diagonal ![m₁, m₂]

/-- Positive definiteness of `Papers.arxiv_2508_07222.shearMassMatrix` when `0 < m₁` and
`0 < m₂`. -/
theorem posDef_shearMassMatrix {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (shearMassMatrix m₁ m₂).PosDef := by
  rw [shearMassMatrix_def]; exact Matrix.PosDef.diagonal <| Fin.forall_fin_two.mpr ⟨hm₁, hm₂⟩

/-- Ground-acceleration influence vector $\mathbf{e} = [1, 1]^\top$. -/
def shearInfluenceVec : Fin 2 → ℝ := fun _ ↦ 1
theorem shearInfluenceVec_def : shearInfluenceVec = fun _ ↦ (1 : ℝ) := by
  unfold shearInfluenceVec; rfl
@[simp, grind =] theorem shearInfluenceVec_apply (i : Fin 2) : shearInfluenceVec i = 1 := by
  simp [shearInfluenceVec_def]

/-- Effective seismic excitation load $\mathbf{f}_g = -a_g (\mathbf{M} \mathbf{e})$. -/
def seismicLoad (m₁ m₂ ag : ℝ) : Fin 2 → ℝ := -(ag • (shearMassMatrix m₁ m₂ *ᵥ shearInfluenceVec))
theorem seismicLoad_def (m₁ m₂ ag : ℝ) :
    seismicLoad m₁ m₂ ag = -(ag • (shearMassMatrix m₁ m₂ *ᵥ shearInfluenceVec)) := by
  unfold seismicLoad; rfl

/-- Equivalent formulation $\mathbf{f}_g = -\mathbf{M}(a_g \mathbf{e})$. -/
theorem seismicLoad_eq_neg_mulVec_smul (m₁ m₂ ag : ℝ) :
    seismicLoad m₁ m₂ ag = -(shearMassMatrix m₁ m₂ *ᵥ (ag • shearInfluenceVec)) := by
  rw [seismicLoad_def, Matrix.mulVec_smul]
@[simp, grind =] theorem seismicLoad_apply_zero (m₁ m₂ ag : ℝ) :
    seismicLoad m₁ m₂ ag 0 = -(ag * m₁) := by
  simp [seismicLoad_def, shearMassMatrix_def, Matrix.mulVec_diagonal]
@[simp, grind =] theorem seismicLoad_apply_one (m₁ m₂ ag : ℝ) :
    seismicLoad m₁ m₂ ag 1 = -(ag * m₂) := by
  simp [seismicLoad_def, shearMassMatrix_def, Matrix.mulVec_diagonal]

/-- Inter-story drift transformation matrix $\mathbf{D}$. -/
def shearDriftMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1]]
theorem shearDriftMatrix_def : shearDriftMatrix = Matrix.of ![![1, 0], ![-1, 1]] := by
  unfold shearDriftMatrix; rfl
@[simp, grind =] theorem shearDriftMatrix_apply_zero_zero : shearDriftMatrix 0 0 = 1 := by
  simp [shearDriftMatrix_def]
@[simp, grind =] theorem shearDriftMatrix_apply_zero_one : shearDriftMatrix 0 1 = 0 := by
  simp [shearDriftMatrix_def]
@[simp, grind =] theorem shearDriftMatrix_apply_one_zero : shearDriftMatrix 1 0 = -1 := by
  simp [shearDriftMatrix_def]
@[simp, grind =] theorem shearDriftMatrix_apply_one_one : shearDriftMatrix 1 1 = 1 := by
  simp [shearDriftMatrix_def]

/-- Inter-story drift vector $\mathbf{d} = \mathbf{D} \mathbf{u}$. -/
def interStoryDrift (u : Fin 2 → ℝ) : Fin 2 → ℝ := shearDriftMatrix *ᵥ u
theorem interStoryDrift_def (u : Fin 2 → ℝ) : interStoryDrift u = shearDriftMatrix *ᵥ u := by
  unfold interStoryDrift; rfl
@[simp, grind =] theorem interStoryDrift_zero (u : Fin 2 → ℝ) : interStoryDrift u 0 = u 0 := by
  simp [interStoryDrift_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem interStoryDrift_one (u : Fin 2 → ℝ) :
    interStoryDrift u 1 = u 1 - u 0 := by
  simp only [interStoryDrift_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    shearDriftMatrix_apply_one_zero, shearDriftMatrix_apply_one_one]; ring

/-- Structural column volume objective $f_c(\mathbf{x}) = \sum_{i=1}^2 2 L_i \frac{\pi
x_i^2}{4}$. -/
def shearVolumeObj (L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, 2 * (![L₁, L₂] i) * circularArea (x i)
theorem shearVolumeObj_def (L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVolumeObj L₁ L₂ x = ∑ i : Fin 2, 2 * (![L₁, L₂] i) * circularArea (x i) := by
  unfold shearVolumeObj; rfl

/-- Expanded two-story sum form of `Papers.arxiv_2508_07222.shearVolumeObj`. -/
theorem shearVolumeObj_eq_add (L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVolumeObj L₁ L₂ x = 2 * L₁ * circularArea (x 0) + 2 * L₂ * circularArea (x 1) := by
  simp [shearVolumeObj_def, Fin.sum_univ_two]

/-- Strict convexity of `Papers.arxiv_2508_07222.shearVolumeObj L₁ L₂` when `0 < L₁` and
`0 < L₂`. -/
theorem strictConvexOn_shearVolumeObj {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    StrictConvexOn ℝ Set.univ (shearVolumeObj L₁ L₂) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * shearVolumeObj L₁ L₂ x + b * shearVolumeObj L₁ L₂ y -
      shearVolumeObj L₁ L₂ (a • x + b • y) =
      a * b * ((Real.pi * L₁ / 2) * (x 0 - y 0) ^ 2 + (Real.pi * L₂ / 2) * (x 1 - y 1) ^ 2) := by
    simp only [shearVolumeObj_eq_add, circularArea_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; rw [hb_eq]; ring
  have hpos : 0 < (Real.pi * L₁ / 2) * (x 0 - y 0) ^ 2 + (Real.pi * L₂ / 2) * (x 1 - y 1) ^ 2 := by
    by_cases h0 : x 0 = y 0
    · have h1 : x 1 ≠ y 1 := fun h1 ↦ hxy (by ext i; fin_cases i <;> assumption)
      have hsq : 0 < (x 1 - y 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1); positivity
    · have hsq : 0 < (x 0 - y 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0); positivity
  have hprod := mul_pos (mul_pos ha hb) hpos; simp only [smul_eq_mul]; linarith

/-- Smoothness (`ContDiff ℝ ⊤`) of `Papers.arxiv_2508_07222.shearVolumeObj L₁ L₂`. -/
theorem contDiff_shearVolumeObj (L₁ L₂ : ℝ) :
    ContDiff ℝ ⊤ (shearVolumeObj L₁ L₂) := by
  have heq : shearVolumeObj L₁ L₂ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      2 * L₁ * circularArea ((EuclideanSpace.proj (𝕜 := ℝ) 0) x) +
        2 * L₂ * circularArea ((EuclideanSpace.proj (𝕜 := ℝ) 1) x) := by
    ext x; exact shearVolumeObj_eq_add L₁ L₂ x
  rw [heq]
  exact (contDiff_const.mul (contDiff_circularArea.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).add
    (contDiff_const.mul (contDiff_circularArea.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

/-- Normalized inter-story drift constraint $g_i(\mathbf{u}) = |d_i(\mathbf{u})| / d_{\max} - 1$. -/
def shearDriftCon (dMax : ℝ) (i : Fin 2) (u : Fin 2 → ℝ) : ℝ := |interStoryDrift u i| / dMax - 1
theorem shearDriftCon_def (dMax : ℝ) (i : Fin 2) (u : Fin 2 → ℝ) :
    shearDriftCon dMax i u = |interStoryDrift u i| / dMax - 1 := by
  unfold shearDriftCon; rfl
@[simp] theorem shearDriftCon_le_zero_iff {dMax : ℝ} (hd : 0 < dMax) (i : Fin 2)
    (u : Fin 2 → ℝ) : shearDriftCon dMax i u ≤ 0 ↔ |interStoryDrift u i| ≤ dMax := by
  rw [shearDriftCon_def, sub_le_iff_le_add, zero_add, div_le_iff₀ hd, one_mul]

/-- Floor mass $m_1 = m_2 = 4000\text{ kg}$ in Section 5.2. -/
def shearMassVal : ℝ := 4000
theorem shearMassVal_def : shearMassVal = 4000 := by unfold shearMassVal; rfl
@[simp] theorem shearMassVal_pos : 0 < shearMassVal := by norm_num [shearMassVal_def]

/-- Young's modulus $E_1 = E_2 = 200 \times 10^9\text{ Pa}$ in Section 5.2. -/
def shearYoungModulus : ℝ := 200e9
theorem shearYoungModulus_def : shearYoungModulus = 200e9 := by unfold shearYoungModulus; rfl
@[simp] theorem shearYoungModulus_pos : 0 < shearYoungModulus := by norm_num [shearYoungModulus_def]

/-- Story column length $L_1 = L_2 = 3.5\text{ m}$ in Section 5.2. -/
def shearStoryHeight : ℝ := 3.5
theorem shearStoryHeight_def : shearStoryHeight = 3.5 := by unfold shearStoryHeight; rfl
@[simp] theorem shearStoryHeight_pos : 0 < shearStoryHeight := by norm_num [shearStoryHeight_def]

/-- Modal Rayleigh damping ratio $\xi = 0.05$ in Section 5.2. -/
def shearDampingRatioVal : ℝ := 0.05
theorem shearDampingRatioVal_def : shearDampingRatioVal = 0.05 := by
  unfold shearDampingRatioVal; rfl
@[simp] theorem shearDampingRatioVal_pos : 0 < shearDampingRatioVal := by
  norm_num [shearDampingRatioVal_def]

/-- Lower bound $x_{\min} = 0.001\text{ m}$ on column diameters in Section 5.2. -/
def shearXMin : ℝ := 0.001
theorem shearXMin_def : shearXMin = 0.001 := by unfold shearXMin; rfl
@[simp] theorem shearXMin_pos : 0 < shearXMin := by norm_num [shearXMin_def]

/-- Upper bound $x_{\max} = 0.5\text{ m}$ on column diameters in Section 5.2. -/
def shearXMax : ℝ := 0.5
theorem shearXMax_def : shearXMax = 0.5 := by unfold shearXMax; rfl
@[simp] theorem shearXMax_pos : 0 < shearXMax := by norm_num [shearXMax_def]
@[simp] theorem shearXMin_lt_shearXMax : shearXMin < shearXMax := by
  norm_num [shearXMin_def, shearXMax_def]

/-- Maximum allowable inter-story drift $d_{\max} = 0.1\text{ m}$ in Section 5.2. -/
def shearDriftMax : ℝ := 0.1
theorem shearDriftMax_def : shearDriftMax = 0.1 := by unfold shearDriftMax; rfl
@[simp] theorem shearDriftMax_pos : 0 < shearDriftMax := by norm_num [shearDriftMax_def]

/-! ### 3. Modal Generalized Eigenproblem, Natural Frequencies, and Rayleigh Damping -/

/-- Reduced characteristic discriminant $(k_1 m_2 + k_2 m_2 - k_2 m_1)^2 + 4 k_2^2 m_1 m_2$ of
$(\mathbf{K}(\mathbf{x}), \mathbf{M})$. -/
def shearDiscriminant (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  (k₁ * m₂ + k₂ * m₂ - k₂ * m₁) ^ 2 + 4 * k₂ ^ 2 * m₁ * m₂
theorem shearDiscriminant_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x =
      let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      (k₁ * m₂ + k₂ * m₂ - k₂ * m₁) ^ 2 + 4 * k₂ ^ 2 * m₁ * m₂ := by
  unfold shearDiscriminant; rfl

/-- Polynomial identity equating `Papers.arxiv_2508_07222.shearDiscriminant` to
$(k_1 m_2 + k_2 m_2 + k_2 m_1)^2 - 4 k_1 k_2 m_1 m_2$. -/
theorem shearDiscriminant_eq_sub (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x =
      let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      (k₁ * m₂ + k₂ * m₂ + k₂ * m₁) ^ 2 - 4 * k₁ * k₂ * m₁ * m₂ := by
  simp only [shearDiscriminant_def]; ring

/-- Strict positivity of `Papers.arxiv_2508_07222.shearDiscriminant` when
`0 < m₁, m₂, E₂, L₂, x 1`. -/
theorem shearDiscriminant_pos {m₁ m₂ E₂ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    0 < shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearDiscriminant_def]; have hk₂ := shearColumnStiffness_pos hE₂ hL₂ hx₁; positivity

/-- Fundamental squared natural frequency $\omega_1^2(\mathbf{x})$. -/
def shearFreqSq₁ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  (k₁ * m₂ + k₂ * m₂ + k₂ * m₁ - Real.sqrt (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x)) / (m₁ * m₂)
theorem shearFreqSq₁_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x =
      let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      (k₁ * m₂ + k₂ * m₂ + k₂ * m₁ - Real.sqrt (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x)) /
        (m₁ * m₂) := by
  unfold shearFreqSq₁; rfl

/-- Second squared natural frequency $\omega_2^2(\mathbf{x})$. -/
def shearFreqSq₂ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  (k₁ * m₂ + k₂ * m₂ + k₂ * m₁ + Real.sqrt (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x)) / (m₁ * m₂)
theorem shearFreqSq₂_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x =
      let k₁ := shearColumnStiffness E₁ L₁ (x 0); let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      (k₁ * m₂ + k₂ * m₂ + k₂ * m₁ + Real.sqrt (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x)) /
        (m₁ * m₂) := by
  unfold shearFreqSq₂; rfl

/-- Fundamental natural frequency $\omega_1(\mathbf{x})$. -/
def shearOmega₁ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x)
theorem shearOmega₁_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x = Real.sqrt (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x) := by
  unfold shearOmega₁; rfl

/-- Second natural frequency $\omega_2(\mathbf{x})$. -/
def shearOmega₂ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x)
theorem shearOmega₂_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x = Real.sqrt (shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x) := by
  unfold shearOmega₂; rfl

/-- First $\mathbf{M}$-normalized mode shape $\hat{\bm{\phi}}_1(\mathbf{x})$. -/
def shearMode₁ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  let lam := shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x; let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  let w : Fin 2 → ℝ := ![2 * k₂ - lam * m₂, 2 * k₂]
  (1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w
theorem shearMode₁_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x =
      let lam := shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x; let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      let w : Fin 2 → ℝ := ![2 * k₂ - lam * m₂, 2 * k₂]
      (1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w := by
  unfold shearMode₁; rfl

/-- Second $\mathbf{M}$-normalized mode shape $\hat{\bm{\phi}}_2(\mathbf{x})$. -/
def shearMode₂ (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  let lam := shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x; let k₂ := shearColumnStiffness E₂ L₂ (x 1)
  let w : Fin 2 → ℝ := ![2 * k₂ - lam * m₂, 2 * k₂]
  (1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w
theorem shearMode₂_def (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x =
      let lam := shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x; let k₂ := shearColumnStiffness E₂ L₂ (x 1)
      let w : Fin 2 → ℝ := ![2 * k₂ - lam * m₂, 2 * k₂]
      (1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w := by
  unfold shearMode₂; rfl

section ModalHelpers

variable {m₁ m₂ E₁ E₂ L₁ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}

/-- Strict ordering `shearFreqSq₁ < shearFreqSq₂`. -/
theorem shearFreqSq₁_lt_shearFreqSq₂ (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x < shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearFreqSq₁_def, shearFreqSq₂_def]
  have hsqrt := Real.sqrt_pos.mpr (shearDiscriminant_pos E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hm₁ hm₂)

private lemma shearCharPoly_factor (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (lam : ℝ) :
    (2 * shearColumnStiffness E₁ L₁ (x 0) + 2 * shearColumnStiffness E₂ L₂ (x 1) - lam * m₁) *
        (2 * shearColumnStiffness E₂ L₂ (x 1) - lam * m₂) -
        4 * shearColumnStiffness E₂ L₂ (x 1) ^ 2 =
      m₁ * m₂ * (lam - shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x) *
        (lam - shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x) := by
  set k₁ := shearColumnStiffness E₁ L₁ (x 0); set k₂ := shearColumnStiffness E₂ L₂ (x 1)
  have hm := (mul_pos hm₁ hm₂).ne'
  have hΔ_nn : 0 ≤ shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x := by
    rw [shearDiscriminant_def]; positivity
  have hsum : m₁ * m₂ * (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x +
      shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x) = 2 * (k₁ * m₂ + k₂ * m₂ + k₂ * m₁) := by
    rw [shearFreqSq₁_def, shearFreqSq₂_def]; field_simp [hm]; ring
  have hprod : m₁ * m₂ * (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x *
      shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x) = 4 * k₁ * k₂ := by
    rw [shearFreqSq₁_def, shearFreqSq₂_def]
    have hsq : Real.sqrt (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 =
        (k₁ * m₂ + k₂ * m₂ + k₂ * m₁) ^ 2 - 4 * k₁ * k₂ * m₁ * m₂ := by
      rw [Real.sq_sqrt hΔ_nn, shearDiscriminant_eq_sub]
    field_simp [hm]; linear_combination -hsq
  linear_combination lam * hsum - hprod

private def shearRawMode (m₂ E₂ L₂ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![2 * shearColumnStiffness E₂ L₂ (x 1) - lam * m₂, 2 * shearColumnStiffness E₂ L₂ (x 1)]

private lemma shearRawMode_mass_quad_pos (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) (lam : ℝ) :
    0 < shearRawMode m₂ E₂ L₂ lam x ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ shearRawMode m₂ E₂ L₂ lam x) := by
  have hk₂ := shearColumnStiffness_pos hE₂ hL₂ hx₁
  have heq : shearRawMode m₂ E₂ L₂ lam x ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearRawMode m₂ E₂ L₂ lam x) =
      m₁ * (2 * shearColumnStiffness E₂ L₂ (x 1) - lam * m₂) ^ 2 +
        4 * m₂ * shearColumnStiffness E₂ L₂ (x 1) ^ 2 := by
    simp only [shearRawMode, shearMassMatrix_def, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq]; positivity

private lemma shearRawMode_norm_eq_one (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) (lam : ℝ) :
    let w := shearRawMode m₂ E₂ L₂ lam x
    ((1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w) ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ ((1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w)) = 1 := by
  have hq := shearRawMode_mass_quad_pos hm₁ hm₂ hE₂ hL₂ hx₁ lam; dsimp only
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hq).ne']; exact (Real.sq_sqrt hq.le).symm

private lemma shearRawMode_mulVec_sub {lam : ℝ}
    (hchar : (2 * shearColumnStiffness E₁ L₁ (x 0) + 2 * shearColumnStiffness E₂ L₂ (x 1) -
        lam * m₁) * (2 * shearColumnStiffness E₂ L₂ (x 1) - lam * m₂) -
        4 * shearColumnStiffness E₂ L₂ (x 1) ^ 2 = 0) :
    (shearStiffnessMatrix E₁ E₂ L₁ L₂ x - lam • shearMassMatrix m₁ m₂) *ᵥ
      shearRawMode m₂ E₂ L₂ lam x = 0 := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, shearRawMode, shearStiffnessMatrix_apply_zero_zero,
      shearStiffnessMatrix_apply_zero_one, shearMassMatrix_apply_zero_zero,
      shearMassMatrix_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hchar
  · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, shearRawMode, shearStiffnessMatrix_apply_one_zero,
      shearStiffnessMatrix_apply_one_one, shearMassMatrix_apply_one_zero,
      shearMassMatrix_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact $\mathbf{M}$-normalization $\hat{\bm{\phi}}_1^\top \mathbf{M} \hat{\bm{\phi}}_1 = 1$. -/
theorem shearMode₁_mass_norm (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x) = 1 := by
  rw [shearMode₁_def]; exact shearRawMode_norm_eq_one hm₁ hm₂ hE₂ hL₂ hx₁ _

/-- Exact $\mathbf{M}$-normalization $\hat{\bm{\phi}}_2^\top \mathbf{M} \hat{\bm{\phi}}_2 = 1$. -/
theorem shearMode₂_mass_norm (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x) = 1 := by
  rw [shearMode₂_def]; exact shearRawMode_norm_eq_one hm₁ hm₂ hE₂ hL₂ hx₁ _

end ModalHelpers

section ModalPositiveDomain

variable {m₁ m₂ E₁ E₂ L₁ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
  (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
  (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)

include hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁

/-- Strict positivity of `Papers.arxiv_2508_07222.shearFreqSq₁` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem shearFreqSq₁_pos : 0 < shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearFreqSq₁_def]
  set k₁ := shearColumnStiffness E₁ L₁ (x 0); set k₂ := shearColumnStiffness E₂ L₂ (x 1)
  have hk₁ := shearColumnStiffness_pos hE₁ hL₁ hx₀; have hk₂ := shearColumnStiffness_pos hE₂ hL₂ hx₁
  have hB : 0 < k₁ * m₂ + k₂ * m₂ + k₂ * m₁ := by positivity
  have hΔ := shearDiscriminant_pos E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁
  have hlt : shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂ x < (k₁ * m₂ + k₂ * m₂ + k₂ * m₁) ^ 2 := by
    rw [shearDiscriminant_eq_sub]; have h4 : 0 < 4 * k₁ * k₂ * m₁ * m₂ := by positivity
    linarith
  exact div_pos (sub_pos.mpr ((Real.sqrt_lt_sqrt hΔ.le hlt).trans_eq (Real.sqrt_sq hB.le)))
    (mul_pos hm₁ hm₂)

/-- Strict positivity of `Papers.arxiv_2508_07222.shearFreqSq₂` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem shearFreqSq₂_pos : 0 < shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x :=
  (shearFreqSq₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).trans
    (shearFreqSq₁_lt_shearFreqSq₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

/-- Strict positivity `0 < shearOmega₁` of the fundamental natural frequency. -/
theorem shearOmega₁_pos : 0 < shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearOmega₁_def]; exact Real.sqrt_pos.mpr (shearFreqSq₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)

/-- Strict separation `shearOmega₁ < shearOmega₂` of the two natural frequencies. -/
theorem shearOmega₁_lt_shearOmega₂ :
    shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x < shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearOmega₁_def, shearOmega₂_def]
  exact Real.sqrt_lt_sqrt (shearFreqSq₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).le
    (shearFreqSq₁_lt_shearFreqSq₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

/-- Strict positivity `0 < shearOmega₂` of the second natural frequency. -/
theorem shearOmega₂_pos : 0 < shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x :=
  (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).trans
    (shearOmega₁_lt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)

/-- Exact identity `shearOmega₁ ^ 2 = shearFreqSq₁`. -/
theorem shearOmega₁_sq :
    (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 = shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearOmega₁_def]; exact Real.sq_sqrt (shearFreqSq₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).le

/-- Exact identity `shearOmega₂ ^ 2 = shearFreqSq₂`. -/
theorem shearOmega₂_sq :
    (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 = shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x := by
  rw [shearOmega₂_def]; exact Real.sq_sqrt (shearFreqSq₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).le

/-- Exact generalized eigenproblem $(\mathbf{K} - \omega_1^2 \mathbf{M}) \hat{\bm{\phi}}_1 = 0$. -/
theorem shearMode₁_eigenproblem :
    (shearStiffnessMatrix E₁ E₂ L₁ L₂ x -
      (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 • shearMassMatrix m₁ m₂) *ᵥ
        shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x = 0 := by
  rw [shearOmega₁_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁, shearMode₁_def]
  change _ *ᵥ ((1 / Real.sqrt _) • shearRawMode m₂ E₂ L₂ _ x) = 0
  rw [Matrix.mulVec_smul, shearRawMode_mulVec_sub (by
    rw [shearCharPoly_factor hm₁ hm₂ (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂ x)]; ring), smul_zero]

/-- Exact generalized eigenproblem $(\mathbf{K} - \omega_2^2 \mathbf{M}) \hat{\bm{\phi}}_2 = 0$. -/
theorem shearMode₂_eigenproblem :
    (shearStiffnessMatrix E₁ E₂ L₁ L₂ x -
      (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 • shearMassMatrix m₁ m₂) *ᵥ
        shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x = 0 := by
  rw [shearOmega₂_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁, shearMode₂_def]
  change _ *ᵥ ((1 / Real.sqrt _) • shearRawMode m₂ E₂ L₂ _ x) = 0
  rw [Matrix.mulVec_smul, shearRawMode_mulVec_sub (by
    rw [shearCharPoly_factor hm₁ hm₂ (shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂ x)]; ring), smul_zero]

/-- Generalized pencil eigenpair certificate `Matrix.IsPencilEigenpair` for mode 1. -/
theorem isPencilEigenpair_shearMode₁ :
    Matrix.IsPencilEigenpair (shearStiffnessMatrix E₁ E₂ L₁ L₂ x) (shearMassMatrix m₁ m₂)
      ((shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2) (shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x) := by
  have hn := shearMode₁_mass_norm E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁
  have he := shearMode₁_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact Matrix.isPencilEigenpair_iff.mpr ⟨fun h0 ↦ zero_ne_one (by rwa [h0, zero_dotProduct] at hn),
    by rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at he⟩

/-- Generalized pencil eigenpair certificate `Matrix.IsPencilEigenpair` for mode 2. -/
theorem isPencilEigenpair_shearMode₂ :
    Matrix.IsPencilEigenpair (shearStiffnessMatrix E₁ E₂ L₁ L₂ x) (shearMassMatrix m₁ m₂)
      ((shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2) (shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x) := by
  have hn := shearMode₂_mass_norm E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁
  have he := shearMode₂_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact Matrix.isPencilEigenpair_iff.mpr ⟨fun h0 ↦ zero_ne_one (by rwa [h0, zero_dotProduct] at hn),
    by rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at he⟩

/-- Exact $\mathbf{M}$-orthogonality $\hat{\bm{\phi}}_1^\top \mathbf{M} \hat{\bm{\phi}}_2 = 0$. -/
theorem shearMode_mass_ortho :
    shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x) = 0 := by
  set φ₁ := shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x; set φ₂ := shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x
  set K := shearStiffnessMatrix E₁ E₂ L₁ L₂ x; set M := shearMassMatrix m₁ m₂
  have h₁ := (isPencilEigenpair_shearMode₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).mulVec_eq
  have h₂ := (isPencilEigenpair_shearMode₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).mulVec_eq
  have hK : Kᵀ = K := isSymm_shearStiffnessMatrix E₁ E₂ L₁ L₂ x
  have hM : Mᵀ = M := isSymm_shearMassMatrix m₁ m₂
  have heq : (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 * (φ₁ ⬝ᵥ (M *ᵥ φ₂)) =
      (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 * (φ₁ ⬝ᵥ (M *ᵥ φ₂)) := by
    calc (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 * (φ₁ ⬝ᵥ (M *ᵥ φ₂))
      _ = φ₁ ⬝ᵥ (K *ᵥ φ₂) := by rw [h₂, dotProduct_smul, smul_eq_mul]
      _ = (K *ᵥ φ₁) ⬝ᵥ φ₂ := by rw [Matrix.dotProduct_mulVec, ← hK, Matrix.vecMul_transpose, hK]
      _ = (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 * (φ₁ ⬝ᵥ (M *ᵥ φ₂)) := by
          rw [h₁, smul_dotProduct, smul_eq_mul, dotProduct_comm (M *ᵥ φ₁),
            Matrix.dotProduct_mulVec, ← hM, Matrix.vecMul_transpose, hM, dotProduct_comm]
  have hlt : (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 < (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 := by
    rw [shearOmega₁_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁,
      shearOmega₂_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁]
    exact shearFreqSq₁_lt_shearFreqSq₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁
  have hdiff : ((shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 -
      (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2) * (φ₁ ⬝ᵥ (M *ᵥ φ₂)) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne')

/-- Every nonzero solution of $(\mathbf{K} - \lambda \mathbf{M}) v = 0$ satisfies
$\lambda = \omega_1^2$ or $\lambda = \omega_2^2$. -/
theorem eq_shearOmega_sq_of_eigenvec {lam : ℝ} {v : Fin 2 → ℝ}
    (heig : (shearStiffnessMatrix E₁ E₂ L₁ L₂ x - lam • shearMassMatrix m₁ m₂) *ᵥ v = 0)
    (hv : v ≠ 0) :
    lam = (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 ∨
      lam = (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 := by
  have hr₀ := congrFun heig 0; have hr₁ := congrFun heig 1
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, shearStiffnessMatrix_apply_zero_zero,
    shearStiffnessMatrix_apply_zero_one, shearMassMatrix_apply_zero_zero,
    shearMassMatrix_apply_zero_one] at hr₀
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, shearStiffnessMatrix_apply_one_zero,
    shearStiffnessMatrix_apply_one_one, shearMassMatrix_apply_one_zero,
    shearMassMatrix_apply_one_one] at hr₁
  set k₁ := shearColumnStiffness E₁ L₁ (x 0); set k₂ := shearColumnStiffness E₂ L₂ (x 1)
  have hdet_v₀ : ((2 * k₁ + 2 * k₂ - lam * m₁) * (2 * k₂ - lam * m₂) - 4 * k₂ ^ 2) * v 0 = 0 := by
    linear_combination (2 * k₂ - lam * m₂) * hr₀ + (2 * k₂) * hr₁
  have hdet_v₁ : ((2 * k₁ + 2 * k₂ - lam * m₁) * (2 * k₂ - lam * m₂) - 4 * k₂ ^ 2) * v 1 = 0 := by
    linear_combination (2 * k₂) * hr₀ + (2 * k₁ + 2 * k₂ - lam * m₁) * hr₁
  have hchar : (2 * k₁ + 2 * k₂ - lam * m₁) * (2 * k₂ - lam * m₂) - 4 * k₂ ^ 2 = 0 := by
    by_cases hv₀ : v 0 = 0
    · exact (mul_eq_zero.mp hdet_v₁).resolve_right fun hv₁ ↦
        hv (funext <| Fin.forall_fin_two.mpr ⟨hv₀, hv₁⟩)
    · exact (mul_eq_zero.mp hdet_v₀).resolve_right hv₀
  rw [shearCharPoly_factor hm₁ hm₂ lam] at hchar
  rw [shearOmega₁_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁,
    shearOmega₂_sq hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁]
  rcases mul_eq_zero.mp hchar with h1 | h2
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_pos hm₁ hm₂).ne'))
  · exact Or.inr (sub_eq_zero.mp h2)

/-- Complete characterization of generalized eigenvalues of
$(\mathbf{K}(\mathbf{x}), \mathbf{M})$. -/
theorem exists_shearEigenvec_iff {lam : ℝ} :
    (∃ v : Fin 2 → ℝ,
      (shearStiffnessMatrix E₁ E₂ L₁ L₂ x - lam • shearMassMatrix m₁ m₂) *ᵥ v = 0 ∧ v ≠ 0) ↔
      lam = (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 ∨
        lam = (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 := by
  refine ⟨fun ⟨v, heig, hv⟩ ↦
    eq_shearOmega_sq_of_eigenvec hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ heig hv, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x,
      shearMode₁_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁,
      (isPencilEigenpair_shearMode₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne_zero⟩
  · exact ⟨shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x,
      shearMode₂_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁,
      (isPencilEigenpair_shearMode₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne_zero⟩

/-- Complete `Matrix.IsPencilEigenpair` spectrum characterization for
$(\mathbf{K}(\mathbf{x}), \mathbf{M})$. -/
theorem exists_isPencilEigenpair_shear_iff {lam : ℝ} :
    (∃ v : Fin 2 → ℝ,
      Matrix.IsPencilEigenpair (shearStiffnessMatrix E₁ E₂ L₁ L₂ x) (shearMassMatrix m₁ m₂) lam v) ↔
      lam = (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 ∨
        lam = (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x) ^ 2 := by
  rw [← exists_shearEigenvec_iff hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁]
  exact exists_congr fun v ↦ by
    rw [Matrix.isPencilEigenpair_iff, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, and_comm]

end ModalPositiveDomain

/-- Modal Rayleigh damping ratio $\xi(\omega) = \frac{1}{2}(\alpha_M / \omega + \alpha_K
\omega)$. -/
def rayleighDampingRatio (αM αK ω : ℝ) : ℝ := (1 / 2) * (αM / ω + αK * ω)
theorem rayleighDampingRatio_def (αM αK ω : ℝ) :
    rayleighDampingRatio αM αK ω = (1 / 2) * (αM / ω + αK * ω) := by
  unfold rayleighDampingRatio; rfl

/-- Mass-proportional Rayleigh coefficient
$\alpha_M = 2 \xi \omega_1 \omega_2 / (\omega_1 + \omega_2)$. -/
def rayleighAlphaM (ξ ω₁ ω₂ : ℝ) : ℝ := 2 * ξ * (ω₁ * ω₂) / (ω₁ + ω₂)
theorem rayleighAlphaM_def (ξ ω₁ ω₂ : ℝ) :
    rayleighAlphaM ξ ω₁ ω₂ = 2 * ξ * (ω₁ * ω₂) / (ω₁ + ω₂) := by
  unfold rayleighAlphaM; rfl

/-- Stiffness-proportional Rayleigh coefficient $\alpha_K = 2 \xi / (\omega_1 + \omega_2)$. -/
def rayleighAlphaK (ξ ω₁ ω₂ : ℝ) : ℝ := 2 * ξ / (ω₁ + ω₂)
theorem rayleighAlphaK_def (ξ ω₁ ω₂ : ℝ) : rayleighAlphaK ξ ω₁ ω₂ = 2 * ξ / (ω₁ + ω₂) := by
  unfold rayleighAlphaK; rfl

/-- Necessary and sufficient characterization of the Rayleigh damping linear system at distinct
positive frequencies. -/
theorem rayleighDampingRatio_eq_iff {ξ ω₁ ω₂ αM αK : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂) :
    (rayleighDampingRatio αM αK ω₁ = ξ ∧ rayleighDampingRatio αM αK ω₂ = ξ) ↔
      αM = rayleighAlphaM ξ ω₁ ω₂ ∧ αK = rayleighAlphaK ξ ω₁ ω₂ := by
  have hsum_ne := (add_pos hω₁ hω₂).ne'; have hdiff_ne := sub_ne_zero.mpr hne
  have hω₁' := hω₁.ne'; have hω₂' := hω₂.ne'
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
  · rw [rayleighDampingRatio_def] at h₁ h₂
    have e₁ : αM + αK * ω₁ ^ 2 = 2 * ξ * ω₁ := by field_simp [hω₁'] at h₁; linarith
    have e₂ : αM + αK * ω₂ ^ 2 = 2 * ξ * ω₂ := by field_simp [hω₂'] at h₂; linarith
    have hK_prod : (αK * (ω₁ + ω₂) - 2 * ξ) * (ω₁ - ω₂) = 0 := by linear_combination e₁ - e₂
    have hK_lin : αK * (ω₁ + ω₂) = 2 * ξ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hK_prod).resolve_right hdiff_ne)
    refine ⟨?_, by rw [rayleighAlphaK_def, eq_div_iff hsum_ne]; exact hK_lin⟩
    rw [rayleighAlphaM_def, eq_div_iff hsum_ne]
    linear_combination (ω₁ + ω₂) * e₁ - ω₁ ^ 2 * hK_lin
  · rintro ⟨rfl, rfl⟩
    rw [rayleighDampingRatio_def, rayleighDampingRatio_def, rayleighAlphaM_def, rayleighAlphaK_def]
    exact ⟨by field_simp [hω₁', hsum_ne]; ring, by field_simp [hω₂', hsum_ne]⟩

/-- Existence and uniqueness of $(\alpha_M, \alpha_K)$ solving the Rayleigh damping system. -/
theorem existsUnique_rayleighCoeff {ξ ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂) :
    ∃! p : ℝ × ℝ, rayleighDampingRatio p.1 p.2 ω₁ = ξ ∧ rayleighDampingRatio p.1 p.2 ω₂ = ξ := by
  refine ⟨(rayleighAlphaM ξ ω₁ ω₂, rayleighAlphaK ξ ω₁ ω₂),
    (rayleighDampingRatio_eq_iff hω₁ hω₂ hne).mpr ⟨rfl, rfl⟩, fun p hp ↦ ?_⟩
  rcases (rayleighDampingRatio_eq_iff hω₁ hω₂ hne).mp hp with ⟨h1, h2⟩; exact Prod.ext h1 h2

/-- Global Rayleigh damping matrix
$\mathbf{C}_s(\mathbf{x}) = \alpha_M(\mathbf{x}) \mathbf{M} +
\alpha_K(\mathbf{x}) \mathbf{K}(\mathbf{x})$. -/
def shearDampingMatrix (m₁ m₂ E₁ E₂ L₁ L₂ ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let ω₁ := shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x; let ω₂ := shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x
  rayleighAlphaM ξ ω₁ ω₂ • shearMassMatrix m₁ m₂ +
    rayleighAlphaK ξ ω₁ ω₂ • shearStiffnessMatrix E₁ E₂ L₁ L₂ x
theorem shearDampingMatrix_def (m₁ m₂ E₁ E₂ L₁ L₂ ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x =
      let ω₁ := shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x; let ω₂ := shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x
      rayleighAlphaM ξ ω₁ ω₂ • shearMassMatrix m₁ m₂ +
        rayleighAlphaK ξ ω₁ ω₂ • shearStiffnessMatrix E₁ E₂ L₁ L₂ x := by
  unfold shearDampingMatrix; rfl

/-- Symmetry of `Papers.arxiv_2508_07222.shearDampingMatrix`. -/
theorem isSymm_shearDampingMatrix (m₁ m₂ E₁ E₂ L₁ L₂ ξ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x).IsSymm :=
  ((isSymm_shearMassMatrix m₁ m₂).smul _).add ((isSymm_shearStiffnessMatrix E₁ E₂ L₁ L₂ x).smul _)

private abbrev shearCoordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i

private lemma diffAt_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E} (h : ContDiffAt ℝ ⊤ f z) :
    DifferentiableAt ℝ f z := (h.of_le le_top).differentiableAt_one

private lemma contDiff_coord_stiffness (E L : ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ shearColumnStiffness E L (y i)) :=
  (contDiff_shearColumnStiffness E L).comp (shearCoordCLM i).contDiff

/-- Smoothness (`ContDiff ℝ ⊤`) of every entry `(a, b)` of
`Papers.arxiv_2508_07222.shearStiffnessMatrix`. -/
theorem contDiff_shearStiffnessMatrix_apply (E₁ E₂ L₁ L₂ : ℝ) (a b : Fin 2) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) := by
  have hk₁ := contDiff_coord_stiffness E₁ L₁ 0; have hk₂ := contDiff_coord_stiffness E₂ L₂ 1
  revert a b
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simpa only [shearStiffnessMatrix_apply_zero_zero] using
      (contDiff_const.mul hk₁).add (contDiff_const.mul hk₂)
  · simpa only [shearStiffnessMatrix_apply_zero_one] using contDiff_const.mul hk₂
  · simpa only [shearStiffnessMatrix_apply_one_zero] using contDiff_const.mul hk₂
  · simpa only [shearStiffnessMatrix_apply_one_one] using contDiff_const.mul hk₂

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of every entry `(a, b)` of
`Papers.arxiv_2508_07222.shearStiffnessMatrix`. -/
theorem contDiffAt_shearStiffnessMatrix_apply (E₁ E₂ L₁ L₂ : ℝ) (a b : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ⊤ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x :=
  (contDiff_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b).contDiffAt

section SmoothnessHelpers

variable {m₁ m₂ E₂ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}

private lemma contDiff_shearLinearCoeff (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      shearColumnStiffness E₁ L₁ (y 0) * m₂ + shearColumnStiffness E₂ L₂ (y 1) * m₂ +
        shearColumnStiffness E₂ L₂ (y 1) * m₁) :=
  (((contDiff_coord_stiffness E₁ L₁ 0).mul contDiff_const).add
    ((contDiff_coord_stiffness E₂ L₂ 1).mul contDiff_const)).add
    ((contDiff_coord_stiffness E₂ L₂ 1).mul contDiff_const)

private lemma contDiff_shearDiscriminant (m₁ m₂ E₁ E₂ L₁ L₂ : ℝ) :
    ContDiff ℝ ⊤ (shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂) := by
  rw [funext (shearDiscriminant_def m₁ m₂ E₁ E₂ L₁ L₂)]
  have hk₁ := contDiff_coord_stiffness E₁ L₁ 0; have hk₂ := contDiff_coord_stiffness E₂ L₂ 1
  exact (((hk₁.mul contDiff_const).add (hk₂.mul contDiff_const)).sub
    (hk₂.mul contDiff_const)).pow 2 |>.add
    (((contDiff_const.mul (hk₂.pow 2)).mul contDiff_const).mul contDiff_const)

private lemma contDiffAt_shearFreqSq₁ (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (shearFreqSq₁ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearFreqSq₁_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact (((contDiff_shearLinearCoeff m₁ m₂ E₁ E₂ L₁ L₂).contDiffAt (x := x)).sub
    (((contDiff_shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂).contDiffAt (x := x)).sqrt
      (shearDiscriminant_pos E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁).ne')).div
    contDiffAt_const (mul_pos hm₁ hm₂).ne'

private lemma contDiffAt_shearFreqSq₂ (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (shearFreqSq₂ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearFreqSq₂_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact (((contDiff_shearLinearCoeff m₁ m₂ E₁ E₂ L₁ L₂).contDiffAt (x := x)).add
    (((contDiff_shearDiscriminant m₁ m₂ E₁ E₂ L₁ L₂).contDiffAt (x := x)).sqrt
      (shearDiscriminant_pos E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁).ne')).div
    contDiffAt_const (mul_pos hm₁ hm₂).ne'

private lemma contDiffAt_normalizedRawMode {lam : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1)
    (hlam : ContDiffAt ℝ ⊤ lam x) :
    ContDiffAt ℝ ⊤ (fun y ↦
      let w := shearRawMode m₂ E₂ L₂ (lam y) y
      (1 / Real.sqrt (w ⬝ᵥ (shearMassMatrix m₁ m₂ *ᵥ w))) • w) x := by
  have hk₂ := (contDiff_coord_stiffness E₂ L₂ 1).contDiffAt (x := x)
  have hw₀ : ContDiffAt ℝ ⊤ (fun y ↦ 2 * shearColumnStiffness E₂ L₂ (y 1) - lam y * m₂) x :=
    (contDiffAt_const.mul hk₂).sub (hlam.mul contDiffAt_const)
  have hw₁ : ContDiffAt ℝ ⊤ (fun y ↦ 2 * shearColumnStiffness E₂ L₂ (y 1)) x :=
    contDiffAt_const.mul hk₂
  have hq_eq : (fun y ↦ shearRawMode m₂ E₂ L₂ (lam y) y ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearRawMode m₂ E₂ L₂ (lam y) y)) =
      fun y ↦ (2 * shearColumnStiffness E₂ L₂ (y 1) - lam y * m₂) *
          (m₁ * (2 * shearColumnStiffness E₂ L₂ (y 1) - lam y * m₂)) +
        (2 * shearColumnStiffness E₂ L₂ (y 1)) * (m₂ * (2 * shearColumnStiffness E₂ L₂ (y 1))) := by
    ext y; simp [shearRawMode, shearMassMatrix_def, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_two]
  have hq_cd : ContDiffAt ℝ ⊤ (fun y ↦ shearRawMode m₂ E₂ L₂ (lam y) y ⬝ᵥ
      (shearMassMatrix m₁ m₂ *ᵥ shearRawMode m₂ E₂ L₂ (lam y) y)) x := by
    rw [hq_eq]; exact (hw₀.mul (contDiffAt_const.mul hw₀)).add (hw₁.mul (contDiffAt_const.mul hw₁))
  have hq_pos := shearRawMode_mass_quad_pos hm₁ hm₂ hE₂ hL₂ hx₁ (lam x)
  have hscale := (contDiffAt_const (c := (1 : ℝ))).div (hq_cd.sqrt hq_pos.ne')
    (Real.sqrt_pos.mpr hq_pos).ne'
  exact contDiffAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hscale.mul hw₀, hscale.mul hw₁⟩)

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of `Papers.arxiv_2508_07222.shearMode₁` on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearMode₁ (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearMode₁_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact contDiffAt_normalizedRawMode hm₁ hm₂ hE₂ hL₂ hx₁
    (contDiffAt_shearFreqSq₁ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of `Papers.arxiv_2508_07222.shearMode₂` on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearMode₂ (E₁ L₁ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hE₂ : 0 < E₂) (hL₂ : 0 < L₂) (hx₁ : 0 < x 1) :
    ContDiffAt ℝ ⊤ (shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearMode₂_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact contDiffAt_normalizedRawMode hm₁ hm₂ hE₂ hL₂ hx₁
    (contDiffAt_shearFreqSq₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

end SmoothnessHelpers

section DampingPositiveDomain

variable {m₁ m₂ E₁ E₂ L₁ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
  (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
  (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)

include hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁

/-- Positive definiteness of `Papers.arxiv_2508_07222.shearDampingMatrix` when `0 < ξ`. -/
theorem posDef_shearDampingMatrix {ξ : ℝ} (hξ : 0 < ξ) :
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x).PosDef := by
  rw [shearDampingMatrix_def]
  have hω₁ := shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  have hω₂ := shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact ((posDef_shearMassMatrix hm₁ hm₂).smul (by rw [rayleighAlphaM_def]; positivity)).add
    ((posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).smul
      (by rw [rayleighAlphaK_def]; positivity))

/-- Positive semidefiniteness of `Papers.arxiv_2508_07222.shearDampingMatrix` when `0 ≤ ξ`. -/
theorem posSemidef_shearDampingMatrix {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ x).PosSemidef := by
  rw [shearDampingMatrix_def]
  have hω₁ := shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  have hω₂ := shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact ((posDef_shearMassMatrix hm₁ hm₂).posSemidef.smul
      (by rw [rayleighAlphaM_def]; positivity)).add
    ((posDef_shearStiffnessMatrix hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).posSemidef.smul
      (by rw [rayleighAlphaK_def]; positivity))

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of `Papers.arxiv_2508_07222.shearOmega₁` on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearOmega₁ : ContDiffAt ℝ ⊤ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearOmega₁_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact (contDiffAt_shearFreqSq₁ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁).sqrt
    (shearFreqSq₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne'

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of `Papers.arxiv_2508_07222.shearOmega₂` on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearOmega₂ : ContDiffAt ℝ ⊤ (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂) x := by
  rw [funext (shearOmega₂_def m₁ m₂ E₁ E₂ L₁ L₂)]
  exact (contDiffAt_shearFreqSq₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁).sqrt
    (shearFreqSq₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne'

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of $\alpha_M(\mathbf{x})$ on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_rayleighAlphaM (ξ : ℝ) :
    ContDiffAt ℝ ⊤ (fun y ↦ rayleighAlphaM ξ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ y)
      (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ y)) x := by
  simp only [rayleighAlphaM_def]
  have h₁ := contDiffAt_shearOmega₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  have h₂ := contDiffAt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact (contDiffAt_const.mul (h₁.mul h₂)).div (h₁.add h₂)
    (add_pos (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)
      (shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)).ne'

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of $\alpha_K(\mathbf{x})$ on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_rayleighAlphaK (ξ : ℝ) :
    ContDiffAt ℝ ⊤ (fun y ↦ rayleighAlphaK ξ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ y)
      (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ y)) x := by
  simp only [rayleighAlphaK_def]
  have h₁ := contDiffAt_shearOmega₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  have h₂ := contDiffAt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁
  exact contDiffAt_const.div (h₁.add h₂)
    (add_pos (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)
      (shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)).ne'

/-- Pointwise smoothness (`ContDiffAt ℝ ⊤`) of every entry `(a, b)` of
`Papers.arxiv_2508_07222.shearDampingMatrix` on `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem contDiffAt_shearDampingMatrix_apply (ξ : ℝ) (a b : Fin 2) :
    ContDiffAt ℝ ⊤ (fun y ↦ shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ y a b) x := by
  simp only [shearDampingMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffAt_rayleighAlphaM hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ).mul contDiffAt_const).add
    ((contDiffAt_rayleighAlphaK hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ).mul
      (contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x))

end DampingPositiveDomain

/-! ### 4. Appendix A.3 Sensitivities and Section 5.2 Benchmark Witness -/

/-- Partial sensitivity $\frac{\partial \mathbf{d}}{\partial x_i} = \mathbf{D}
\frac{\partial \mathbf{u}}{\partial x_i}$ of the drift vector. -/
theorem fderiv_interStoryDrift {u : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    fderiv ℝ (fun y ↦ interStoryDrift (u y)) x (EuclideanSpace.single i 1) =
      shearDriftMatrix *ᵥ (fderiv ℝ u x (EuclideanSpace.single i 1)) := by
  have hu_c : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ u y j) x := differentiableAt_pi.mp hu
  have hsub : HasFDerivAt (fun y ↦ u y 1 - u y 0)
      (fderiv ℝ (fun y ↦ u y 1) x - fderiv ℝ (fun y ↦ u y 0) x) x :=
    (hu_c 1).hasFDerivAt.sub (hu_c 0).hasFDerivAt
  have hd_c : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ interStoryDrift (u y) j) x :=
    Fin.forall_fin_two.mpr ⟨by simpa only [interStoryDrift_zero] using hu_c 0,
      by simpa only [interStoryDrift_one] using hsub.differentiableAt⟩
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [fderiv_pi hd_c, ContinuousLinearMap.pi_apply]
    simp [interStoryDrift_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, fderiv_pi hu_c]
  · rw [fderiv_pi hd_c, ContinuousLinearMap.pi_apply]
    simp only [interStoryDrift_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      shearDriftMatrix_apply_one_zero, shearDriftMatrix_apply_one_one, neg_one_mul, one_mul,
      hsub.fderiv, sub_apply, fderiv_pi hu_c, ContinuousLinearMap.pi_apply]; ring

/-- Identical vanishing $\frac{\partial \mathbf{M}}{\partial x_i} = \mathbf{0}$. -/
theorem fderiv_shearMassMatrix (m₁ m₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Matrix.of (fun a b ↦
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ shearMassMatrix m₁ m₂ a b) x
        (EuclideanSpace.single i 1)) = 0 := by ext a b; simp

/-- Identical vanishing $\frac{\partial \mathbf{f}_g}{\partial x_i} = \mathbf{0}$. -/
theorem fderiv_seismicLoad (m₁ m₂ ag : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ seismicLoad m₁ m₂ ag) x
      (EuclideanSpace.single i 1) = 0 := by simp

private lemma hasFDerivAt_coord_stiffness (E L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ shearColumnStiffness E L (y j))
      (((3 * E / L ^ 3) * (Real.pi * (x j) ^ 3 / 16)) • shearCoordCLM j) x :=
  HasDerivAt.comp_hasFDerivAt x
    (hasDerivAt_shearColumnStiffness E L (shearCoordCLM j x)) (shearCoordCLM j).hasFDerivAt

/-- Partial derivative $\frac{\partial k_j}{\partial x_i}$ of a story column stiffness. -/
theorem fderiv_shearColumnStiffness_coord (E L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j i : Fin 2) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ shearColumnStiffness E L (y j)) x
        (EuclideanSpace.single i 1) =
      if j = i then (3 * E / L ^ 3) * (Real.pi * (x j) ^ 3 / 16) else 0 := by
  rw [(hasFDerivAt_coord_stiffness E L x j).fderiv]
  simp only [smul_apply, shearCoordCLM, PiLp.proj_apply, PiLp.ofLp_single, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma fderiv_shearStiffnessMatrix_eq (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    let dk₁ := fderiv ℝ (fun y ↦ shearColumnStiffness E₁ L₁ (y 0)) x (EuclideanSpace.single i 1)
    let dk₂ := fderiv ℝ (fun y ↦ shearColumnStiffness E₂ L₂ (y 1)) x (EuclideanSpace.single i 1)
    Matrix.of (fun a b ↦
      fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x (EuclideanSpace.single i 1)) =
      Matrix.of ![![2 * dk₁ + 2 * dk₂, -2 * dk₂], ![-2 * dk₂, 2 * dk₂]] := by
  have hd₁ := hasFDerivAt_coord_stiffness E₁ L₁ x 0
  have hd₂ := hasFDerivAt_coord_stiffness E₂ L₂ x 1
  have h00 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      2 * shearColumnStiffness E₁ L₁ (y 0) + 2 * shearColumnStiffness E₂ L₂ (y 1)) _ x :=
    (hd₁.const_mul 2).add (hd₂.const_mul 2)
  have hneg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -2 * shearColumnStiffness E₂ L₂ (y 1)) _ x := hd₂.const_mul (-2)
  have hpos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      2 * shearColumnStiffness E₂ L₂ (y 1)) _ x := hd₂.const_mul 2
  ext a b; revert a b
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp [shearStiffnessMatrix_apply_zero_zero, h00.fderiv, hd₁.fderiv, hd₂.fderiv]
  · simp only [Matrix.of_apply, shearStiffnessMatrix_apply_zero_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hneg.fderiv, hd₂.fderiv, smul_apply, smul_eq_mul]
  · simp only [Matrix.of_apply, shearStiffnessMatrix_apply_one_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, hneg.fderiv, hd₂.fderiv, smul_apply, smul_eq_mul]
  · simp [shearStiffnessMatrix_apply_one_one, hpos.fderiv, hd₂.fderiv]

/-- Exact partial derivative matrix $\frac{\partial \mathbf{K}}{\partial x_1}$. -/
theorem fderiv_shearStiffnessMatrix_zero (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.of (fun a b ↦
      fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x (EuclideanSpace.single 0 1)) =
      Matrix.of ![![2 * ((3 * E₁ / L₁ ^ 3) * (Real.pi * (x 0) ^ 3 / 16)), 0], ![0, 0]] := by
  rw [fderiv_shearStiffnessMatrix_eq]; simp [fderiv_shearColumnStiffness_coord]

/-- Exact partial derivative matrix $\frac{\partial \mathbf{K}}{\partial x_2}$. -/
theorem fderiv_shearStiffnessMatrix_one (E₁ E₂ L₁ L₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.of (fun a b ↦
      fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x (EuclideanSpace.single 1 1)) =
      let dk₂ := (3 * E₂ / L₂ ^ 3) * (Real.pi * (x 1) ^ 3 / 16)
      Matrix.of ![![2 * dk₂, -2 * dk₂], ![-2 * dk₂, 2 * dk₂]] := by
  rw [fderiv_shearStiffnessMatrix_eq]; simp [fderiv_shearColumnStiffness_coord]

/-- General product-rule directional derivative of
$\alpha_M(\mathbf{x}) \mathbf{M}(\mathbf{x}) + \alpha_K(\mathbf{x}) \mathbf{K}(\mathbf{x})$. -/
theorem fderiv_rayleighDampingMatrix_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Type*} {αM αK : E → ℝ} {M K : E → Matrix ν ν ℝ} {z : E} (dir : E)
    (hαM : DifferentiableAt ℝ αM z) (hαK : DifferentiableAt ℝ αK z)
    (hM : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) z)
    (hK : ∀ a b, DifferentiableAt ℝ (fun y ↦ K y a b) z) :
    Matrix.of (fun a b ↦ fderiv ℝ (fun y ↦ (αM y • M y + αK y • K y) a b) z dir) =
      fderiv ℝ αM z dir • M z +
        αM z • Matrix.of (fun a b ↦ fderiv ℝ (fun y ↦ M y a b) z dir) +
        fderiv ℝ αK z dir • K z +
        αK z • Matrix.of (fun a b ↦ fderiv ℝ (fun y ↦ K y a b) z dir) := by
  ext a b
  have hd : HasFDerivAt (fun y ↦ αM y * M y a b + αK y * K y a b) _ z :=
    (hαM.hasFDerivAt.mul (hM a b).hasFDerivAt).add (hαK.hasFDerivAt.mul (hK a b).hasFDerivAt)
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd.fderiv,
    add_apply, smul_apply]; ring

/-- Directional derivative formula for $\alpha_M = 2 \xi \omega_1 \omega_2 / (\omega_1 +
\omega_2)$. -/
theorem fderiv_rayleighAlphaM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω₁ ω₂ : E → ℝ} {z : E} (ξ : ℝ) (dir : E)
    (hω₁ : DifferentiableAt ℝ ω₁ z) (hω₂ : DifferentiableAt ℝ ω₂ z) (hsum : ω₁ z + ω₂ z ≠ 0) :
    fderiv ℝ (fun y ↦ rayleighAlphaM ξ (ω₁ y) (ω₂ y)) z dir =
      ξ * (2 * (ω₂ z) ^ 2 / (ω₁ z + ω₂ z) ^ 2) * fderiv ℝ ω₁ z dir +
        ξ * (2 * (ω₁ z) ^ 2 / (ω₁ z + ω₂ z) ^ 2) * fderiv ℝ ω₂ z dir := by
  have hnum := (hω₁.hasFDerivAt.mul hω₂.hasFDerivAt).const_mul (2 * ξ)
  have hinv := HasDerivAt.comp_hasFDerivAt z (hasDerivAt_inv hsum)
    (hω₁.hasFDerivAt.add hω₂.hasFDerivAt)
  have hd : HasFDerivAt (fun y ↦ (2 * ξ * (ω₁ y * ω₂ y)) * (ω₁ y + ω₂ y)⁻¹) _ z := hnum.mul hinv
  have hEq : (fun y ↦ rayleighAlphaM ξ (ω₁ y) (ω₂ y)) =
      fun y ↦ (2 * ξ * (ω₁ y * ω₂ y)) * (ω₁ y + ω₂ y)⁻¹ := by
    ext y; rw [rayleighAlphaM_def, div_eq_mul_inv]
  rw [hEq, hd.fderiv]; simp only [add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hsum]; ring

/-- Directional derivative formula for $\alpha_K = 2 \xi / (\omega_1 + \omega_2)$. -/
theorem fderiv_rayleighAlphaK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω₁ ω₂ : E → ℝ} {z : E} (ξ : ℝ) (dir : E)
    (hω₁ : DifferentiableAt ℝ ω₁ z) (hω₂ : DifferentiableAt ℝ ω₂ z) (hsum : ω₁ z + ω₂ z ≠ 0) :
    fderiv ℝ (fun y ↦ rayleighAlphaK ξ (ω₁ y) (ω₂ y)) z dir =
      -ξ * (2 / (ω₁ z + ω₂ z) ^ 2) * fderiv ℝ ω₁ z dir -
        ξ * (2 / (ω₁ z + ω₂ z) ^ 2) * fderiv ℝ ω₂ z dir := by
  have hd : HasFDerivAt (fun y ↦ (2 * ξ) * (ω₁ y + ω₂ y)⁻¹) _ z :=
    (HasDerivAt.comp_hasFDerivAt z (hasDerivAt_inv hsum)
      (hω₁.hasFDerivAt.add hω₂.hasFDerivAt)).const_mul (2 * ξ)
  have hEq : (fun y ↦ rayleighAlphaK ξ (ω₁ y) (ω₂ y)) = fun y ↦ (2 * ξ) * (ω₁ y + ω₂ y)⁻¹ := by
    ext y; rw [rayleighAlphaK_def, div_eq_mul_inv]
  rw [hEq, hd.fderiv]; simp only [add_apply, smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hsum]; ring

/-- **General symmetric-pencil natural-frequency sensitivity theorem**:
for any symmetric matrix pencil $(\mathbf{K}(y), \mathbf{M}(y))$ and differentiable eigenpair
branch $(\omega(y), \bm{\phi}(y))$ with $(\mathbf{K}(y) - \omega(y)^2 \mathbf{M}(y))
\bm{\phi}(y) = 0$ near $z$, $\omega(z) \neq 0$, and $\bm{\phi}(z)^\top \mathbf{M}(z) \bm{\phi}(z)
= 1$, the directional derivative of $\omega$ equals
$\frac{\bm{\phi}(z)^\top (\mathbf{K}' - \omega(z)^2 \mathbf{M}') \bm{\phi}(z)}{2 \omega(z)}$. -/
theorem fderiv_pencilFreq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Type*} [Fintype ν] {K M : E → Matrix ν ν ℝ} {ω : E → ℝ} {φ : E → ν → ℝ}
    {z : E} (dir : E) (hK_symm : (K z).IsSymm) (hM_symm : (M z).IsSymm)
    (hK_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ K y a b) z)
    (hM_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ M y a b) z)
    (hω_diff : DifferentiableAt ℝ ω z) (hφ_diff : DifferentiableAt ℝ φ z) (hω_ne : ω z ≠ 0)
    (heig : ∀ᶠ y in 𝓝 z, (K y - (ω y) ^ 2 • M y) *ᵥ φ y = 0)
    (hnorm : φ z ⬝ᵥ (M z *ᵥ φ z) = 1) :
    let K' : Matrix ν ν ℝ := Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ K y a b) z dir
    let M' : Matrix ν ν ℝ := Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ M y a b) z dir
    fderiv ℝ ω z dir = (φ z ⬝ᵥ ((K' - (ω z) ^ 2 • M') *ᵥ φ z)) / (2 * ω z) := by
  let g : E → ℝ := fun y ↦ φ z ⬝ᵥ ((K y - (ω y * ω y) • M y) *ᵥ φ y)
  have hg_zero : HasFDerivAt g 0 z := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq
    (heig.mono fun y hy ↦ by simp [g, ← sq, hy])
  have hφ_c := differentiableAt_pi.mp hφ_diff
  have hω_sq := hω_diff.hasFDerivAt.mul hω_diff.hasFDerivAt
  let dTerm (a b : ν) : E →L[ℝ] ℝ :=
    (φ z a) • (φ z b • (fderiv ℝ (fun y ↦ K y a b) z -
        (M z a b • (ω z • fderiv ℝ ω z + ω z • fderiv ℝ ω z) +
          (ω z) ^ 2 • fderiv ℝ (fun y ↦ M y a b) z)) +
      (K z a b - (ω z) ^ 2 * M z a b) • fderiv ℝ (fun y ↦ φ y b) z)
  have hterm (a b : ν) : HasFDerivAt
      (fun y ↦ φ z a * ((K y a b - (ω y * ω y) * M y a b) * φ y b)) (dTerm a b) z := by
    have hraw : HasFDerivAt (fun y ↦ φ z a * ((K y a b - (ω y * ω y) * M y a b) * φ y b)) _ z :=
      (((hK_diff a b).hasFDerivAt.sub (hω_sq.mul (hM_diff a b).hasFDerivAt)).mul
        (hφ_c b).hasFDerivAt).const_mul (φ z a)
    have heq : fderiv ℝ (fun y ↦ φ z a * ((K y a b - (ω y * ω y) * M y a b) * φ y b)) z =
        dTerm a b := by
      rw [hraw.fderiv]; ext v
      simp only [dTerm, smul_apply, add_apply, sub_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      ring
    exact heq ▸ hraw.differentiableAt.hasFDerivAt
  have hg_sum : g = ∑ a : ν, ∑ b : ν,
      fun y ↦ φ z a * ((K y a b - (ω y * ω y) * M y a b) * φ y b) := by
    ext y; simp [g, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hg_fd : HasFDerivAt g (∑ a : ν, ∑ b : ν, dTerm a b) z := by
    rw [hg_sum]; exact HasFDerivAt.sum fun a _ ↦ HasFDerivAt.sum fun b _ ↦ hterm a b
  have h0_eval := DFunLike.congr_fun (hg_fd.unique hg_zero) dir
  simp only [dTerm, sum_apply, smul_apply, add_apply, sub_apply, zero_apply, smul_eq_mul]
    at h0_eval
  have hadj_zero : (∑ a : ν, ∑ b : ν,
      φ z a * ((K z a b - (ω z) ^ 2 * M z a b) * fderiv ℝ (fun y ↦ φ y b) z dir)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hb_row := congrFun heig.self_of_nhds b
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hb_row
    calc (∑ a : ν, φ z a * ((K z a b - (ω z) ^ 2 * M z a b) * fderiv ℝ (fun y ↦ φ y b) z dir))
      _ = (fderiv ℝ (fun y ↦ φ y b) z dir) * ∑ a : ν, (K z b a - (ω z) ^ 2 * M z b a) * φ z a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [show K z a b = K z b a from congr_fun₂ hK_symm.eq b a,
            show M z a b = M z b a from congr_fun₂ hM_symm.eq b a]; ring
      _ = 0 := by rw [hb_row, mul_zero]
  have hsplit : (∑ a : ν, ∑ b : ν,
      φ z a * (φ z b * (fderiv ℝ (fun y ↦ K y a b) z dir -
          (M z a b * (ω z * fderiv ℝ ω z dir + ω z * fderiv ℝ ω z dir) +
            (ω z) ^ 2 * fderiv ℝ (fun y ↦ M y a b) z dir)) +
        (K z a b - (ω z) ^ 2 * M z a b) * fderiv ℝ (fun y ↦ φ y b) z dir)) =
      (φ z ⬝ᵥ (((Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ K y a b) z dir) -
          (ω z) ^ 2 • Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ M y a b) z dir) *ᵥ φ z)) -
        (2 * ω z * fderiv ℝ ω z dir) * (φ z ⬝ᵥ (M z *ᵥ φ z)) +
      (∑ a : ν, ∑ b : ν,
        φ z a * ((K z a b - (ω z) ^ 2 * M z a b) * fderiv ℝ (fun y ↦ φ y b) z dir)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsplit, hadj_zero, add_zero, hnorm, mul_one, sub_eq_zero] at h0_eval
  rw [eq_div_iff (mul_ne_zero two_ne_zero hω_ne), mul_comm]; exact h0_eval.symm

private lemma isOpen_shearPosOrthant :
    IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 ∧ 0 < y 1} :=
  (isOpen_lt continuous_const (shearCoordCLM 0).continuous).inter
    (isOpen_lt continuous_const (shearCoordCLM 1).continuous)

section ShearSensitivities

variable {m₁ m₂ E₁ E₂ L₁ L₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
  (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
  (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hx₀ : 0 < x 0) (hx₁ : 0 < x 1)

include hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁

/-- Entrywise partial derivative of `Papers.arxiv_2508_07222.shearDampingMatrix` on
`{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem fderiv_shearDampingMatrix (ξ : ℝ) (i : Fin 2) :
    let αM := fun y ↦ rayleighAlphaM ξ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ y)
      (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ y)
    let αK := fun y ↦ rayleighAlphaK ξ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ y)
      (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ y)
    let dir := EuclideanSpace.single i (1 : ℝ)
    Matrix.of (fun a b ↦ fderiv ℝ (fun y ↦ shearDampingMatrix m₁ m₂ E₁ E₂ L₁ L₂ ξ y a b) x dir) =
      fderiv ℝ αM x dir • shearMassMatrix m₁ m₂ +
        fderiv ℝ αK x dir • shearStiffnessMatrix E₁ E₂ L₁ L₂ x +
        αK x • Matrix.of (fun a b ↦ fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x
          dir) := by
  have hαM := diffAt_of_contDiffAt (contDiffAt_rayleighAlphaM hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ)
  have hαK := diffAt_of_contDiffAt (contDiffAt_rayleighAlphaK hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁ ξ)
  have hK := fun a b ↦
    diffAt_of_contDiffAt (contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x)
  simpa only [shearDampingMatrix_def, fderiv_shearMassMatrix, smul_zero, add_zero] using
    fderiv_rayleighDampingMatrix_general (M := fun _ ↦ shearMassMatrix m₁ m₂)
      (EuclideanSpace.single i 1) hαM hαK (fun _ _ ↦ differentiableAt_const _) hK

/-- Partial derivative of $\alpha_M(\mathbf{x})$ for the two-story shear frame. -/
theorem fderiv_shearRayleighAlphaM (ξ : ℝ) (i : Fin 2) :
    let ω₁ := shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂; let ω₂ := shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂
    let dir := EuclideanSpace.single i (1 : ℝ)
    fderiv ℝ (fun y ↦ rayleighAlphaM ξ (ω₁ y) (ω₂ y)) x dir =
      ξ * (2 * (ω₂ x) ^ 2 / (ω₁ x + ω₂ x) ^ 2) * fderiv ℝ ω₁ x dir +
        ξ * (2 * (ω₁ x) ^ 2 / (ω₁ x + ω₂ x) ^ 2) * fderiv ℝ ω₂ x dir :=
  fderiv_rayleighAlphaM ξ (EuclideanSpace.single i 1)
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (add_pos (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)
      (shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)).ne'

/-- Partial derivative of $\alpha_K(\mathbf{x})$ for the two-story shear frame. -/
theorem fderiv_shearRayleighAlphaK (ξ : ℝ) (i : Fin 2) :
    let ω₁ := shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂; let ω₂ := shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂
    let dir := EuclideanSpace.single i (1 : ℝ)
    fderiv ℝ (fun y ↦ rayleighAlphaK ξ (ω₁ y) (ω₂ y)) x dir =
      -ξ * (2 / (ω₁ x + ω₂ x) ^ 2) * fderiv ℝ ω₁ x dir -
        ξ * (2 / (ω₁ x + ω₂ x) ^ 2) * fderiv ℝ ω₂ x dir :=
  fderiv_rayleighAlphaK ξ (EuclideanSpace.single i 1)
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (add_pos (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)
      (shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁)).ne'

/-- Partial sensitivity $\frac{\partial \omega_1}{\partial x_i}$. -/
theorem fderiv_shearOmega₁ (i : Fin 2) :
    let dir := EuclideanSpace.single i (1 : ℝ)
    let K' := Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x dir
    let M' := Matrix.of fun a b ↦
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ shearMassMatrix m₁ m₂ a b) x dir
    let ω₁ := shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂ x; let φ₁ := shearMode₁ m₁ m₂ E₁ E₂ L₁ L₂ x
    fderiv ℝ (shearOmega₁ m₁ m₂ E₁ E₂ L₁ L₂) x dir =
      (φ₁ ⬝ᵥ ((K' - ω₁ ^ 2 • M') *ᵥ φ₁)) / (2 * ω₁) :=
  fderiv_pencilFreq_eq (EuclideanSpace.single i 1)
    (isSymm_shearStiffnessMatrix E₁ E₂ L₁ L₂ x) (isSymm_shearMassMatrix m₁ m₂)
    (fun a b ↦ diffAt_of_contDiffAt (contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x))
    (fun _ _ ↦ differentiableAt_const _)
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₁ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (diffAt_of_contDiffAt (contDiffAt_shearMode₁ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁))
    (shearOmega₁_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne'
    (eventually_of_mem (isOpen_shearPosOrthant.mem_nhds ⟨hx₀, hx₁⟩) fun _ hy ↦
      shearMode₁_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hy.1 hy.2)
    (shearMode₁_mass_norm E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

/-- Partial sensitivity $\frac{\partial \omega_2}{\partial x_i}$. -/
theorem fderiv_shearOmega₂ (i : Fin 2) :
    let dir := EuclideanSpace.single i (1 : ℝ)
    let K' := Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ shearStiffnessMatrix E₁ E₂ L₁ L₂ y a b) x dir
    let M' := Matrix.of fun a b ↦
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ shearMassMatrix m₁ m₂ a b) x dir
    let ω₂ := shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂ x; let φ₂ := shearMode₂ m₁ m₂ E₁ E₂ L₁ L₂ x
    fderiv ℝ (shearOmega₂ m₁ m₂ E₁ E₂ L₁ L₂) x dir =
      (φ₂ ⬝ᵥ ((K' - ω₂ ^ 2 • M') *ᵥ φ₂)) / (2 * ω₂) :=
  fderiv_pencilFreq_eq (EuclideanSpace.single i 1)
    (isSymm_shearStiffnessMatrix E₁ E₂ L₁ L₂ x) (isSymm_shearMassMatrix m₁ m₂)
    (fun a b ↦ diffAt_of_contDiffAt (contDiffAt_shearStiffnessMatrix_apply E₁ E₂ L₁ L₂ a b x))
    (fun _ _ ↦ differentiableAt_const _)
    (diffAt_of_contDiffAt (contDiffAt_shearOmega₂ hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁))
    (diffAt_of_contDiffAt (contDiffAt_shearMode₂ E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁))
    (shearOmega₂_pos hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hx₀ hx₁).ne'
    (eventually_of_mem (isOpen_shearPosOrthant.mem_nhds ⟨hx₀, hx₁⟩) fun _ hy ↦
      shearMode₂_eigenproblem hm₁ hm₂ hE₁ hE₂ hL₁ hL₂ hy.1 hy.2)
    (shearMode₂_mass_norm E₁ L₁ hm₁ hm₂ hE₂ hL₂ hx₁)

end ShearSensitivities

/-- Concrete Section 5.2 steel shear-frame benchmark certificate at $x_1^0 = x_2^0 = 0.5\text{ m}$
(`shearXMax`), verifying box feasibility, positive definiteness of $\mathbf{M}$,
$\mathbf{K}(\mathbf{x}_0)$, and $\mathbf{C}_s(\mathbf{x}_0)$, strict modal frequency separation,
$\mathbf{M}$-orthonormal generalized eigenpairs, and exact $5\%$ Rayleigh damping on both modes. -/
theorem shearFrame_section5_2_benchmark :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMax, shearXMax]
    let M := shearMassMatrix shearMassVal shearMassVal
    let K := shearStiffnessMatrix shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀
    let C := shearDampingMatrix shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight shearDampingRatioVal x₀
    let ω₁ := shearOmega₁ shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀
    let ω₂ := shearOmega₂ shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀
    let φ₁ := shearMode₁ shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀
    let φ₂ := shearMode₂ shearMassVal shearMassVal shearYoungModulus shearYoungModulus
      shearStoryHeight shearStoryHeight x₀
    (∀ i : Fin 2, shearXMin ≤ x₀ i ∧ x₀ i ≤ shearXMax) ∧
      M.PosDef ∧ K.PosDef ∧ C.PosDef ∧ 0 < ω₁ ∧ ω₁ < ω₂ ∧
      Matrix.IsPencilEigenpair K M (ω₁ ^ 2) φ₁ ∧ Matrix.IsPencilEigenpair K M (ω₂ ^ 2) φ₂ ∧
      φ₁ ⬝ᵥ (M *ᵥ φ₁) = 1 ∧ φ₂ ⬝ᵥ (M *ᵥ φ₂) = 1 ∧ φ₁ ⬝ᵥ (M *ᵥ φ₂) = 0 ∧
      rayleighDampingRatio (rayleighAlphaM shearDampingRatioVal ω₁ ω₂)
        (rayleighAlphaK shearDampingRatioVal ω₁ ω₂) ω₁ = shearDampingRatioVal ∧
      rayleighDampingRatio (rayleighAlphaM shearDampingRatioVal ω₁ ω₂)
        (rayleighAlphaK shearDampingRatioVal ω₁ ω₂) ω₂ = shearDampingRatioVal := by
  dsimp only
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![shearXMax, shearXMax]
  have hx₀ : 0 < x₀ 0 := by simp [x₀]
  have hx₁ : 0 < x₀ 1 := by simp [x₀]
  have hm := shearMassVal_pos; have hE := shearYoungModulus_pos; have hL := shearStoryHeight_pos
  have hω₁ := shearOmega₁_pos hm hm hE hE hL hL hx₀ hx₁
  have hlt := shearOmega₁_lt_shearOmega₂ hm hm hE hE hL hL hx₀ hx₁
  have hray := (rayleighDampingRatio_eq_iff (ξ := shearDampingRatioVal) hω₁ (hω₁.trans hlt)
    hlt.ne).mpr ⟨rfl, rfl⟩
  exact ⟨Fin.forall_fin_two.mpr ⟨by simp [shearXMin_lt_shearXMax.le],
      by simp [shearXMin_lt_shearXMax.le]⟩,
    posDef_shearMassMatrix hm hm, posDef_shearStiffnessMatrix hE hE hL hL hx₀ hx₁,
    posDef_shearDampingMatrix hm hm hE hE hL hL hx₀ hx₁ shearDampingRatioVal_pos,
    hω₁, hlt, isPencilEigenpair_shearMode₁ hm hm hE hE hL hL hx₀ hx₁,
    isPencilEigenpair_shearMode₂ hm hm hE hE hL hL hx₀ hx₁,
    shearMode₁_mass_norm shearYoungModulus shearStoryHeight hm hm hE hL hx₁,
    shearMode₂_mass_norm shearYoungModulus shearStoryHeight hm hm hE hL hx₁,
    shearMode_mass_ortho hm hm hE hE hL hL hx₀ hx₁, hray.1, hray.2⟩

end Papers.arxiv_2508_07222
